"""Import Verilog into SMT via Yosys.

``VerilogModule`` imports a function from inputs and state to outputs and
updated state. ``VerilogModuleRel`` imports a relation between complete frames,
with separate initial-state, hierarchy, assumption and assertion predicates.
"""

import json
import os
import re
import shutil
import subprocess
from dataclasses import dataclass, field
from itertools import count
from pathlib import Path

import kdrag as kd
from kdrag import smt


def call_yosys_functional(mod_name, verilog_filename):
    # TODO: Maybe I need to do the /tmp/ shell game to avoid issues with yosys sandboxing
    directory, filename = os.path.split(verilog_filename)
    # clues about yosys processing for formal
    # https://github.com/YosysHQ/sby/blob/9675d158cea5b5289ef062297bff283788214a3b/sbysrc/sby_core.py#L1000
    yosys_command = f"""
    read_verilog -formal {filename};
    #hierarchy; 
    #proc; 
    #opt; 
    #memory -nordff -nomap; 
    #opt -fast;

    prep -top {mod_name};

    #clk2fflogic;
    
    
    async2sync;
    formalff -setundef -clk2ff -hierarchy; # -ff2anyinit not supported in functional smt?
    opt_clean;

    #dffunmap; 
    
    write_functional_smt2 functional_{mod_name}.smt2
    """
    subprocess.run(
        ["yowasp-yosys", "-p", yosys_command],
        cwd=directory,
        check=True,
        capture_output=True,
    )
    return open(os.path.join(directory, f"functional_{mod_name}.smt2"), "r").read()


def read_yosys_relational(
    filepath: str | Path,
    *sources: str | Path,
    top: str | None = None,
    executable: str | Path | None = None,
) -> str:
    """Run Yosys's relational SMT backend for a single-clock design.

    Each transition samples a clock cycle. ``async2sync`` lowers asynchronous
    reset to the corresponding sampled behavior. Datatype states keep
    inputs, registers and child instances explicit in the SMT model.
    """
    paths = [Path(source).absolute() for source in (filepath, *sources)]
    directory = paths[0].parent
    names = [os.path.relpath(path, directory) for path in paths]
    if any('"' in name or "\n" in name or "\r" in name for name in names):
        raise ValueError("Yosys source paths cannot contain quotes or line breaks")
    quoted = " ".join(f'"{name}"' for name in names)
    if top is not None and not re.fullmatch(r"[a-zA-Z_][a-zA-Z0-9_$]*", top):
        raise ValueError(f"expected a Verilog top-level identifier, got {top!r}")
    prepare = f"prep -top {top}" if top is not None else "prep"
    script = "; ".join(
        [
            f"read_verilog -formal -sv {quoted}",
            prepare,
            "async2sync",
            "dffunmap",
            "setundef -undriven -anyseq",
            "write_smt2 -stdt -wires",
        ]
    )
    executable = executable or shutil.which("yosys") or shutil.which("yowasp-yosys")
    if executable is None:
        raise FileNotFoundError("install yosys or yowasp-yosys")
    result = subprocess.run(
        [os.fspath(executable), "-Q", "-q", "-p", script],
        cwd=directory,
        capture_output=True,
        text=True,
        check=False,
    )
    if result.returncode:
        raise RuntimeError(
            f"Yosys exited with status {result.returncode}\n{result.stderr}"
        )
    return result.stdout


@dataclass
class VerilogModule:
    """
    Data defining a functional model of a verilog module as a (input, state) -> (output, state) function.
    The fields of the inputs are `<module_name>_Inputs_<wire_name>`
    The output of the transition function is a pair`trans_fun(inputs,state).first` is the output Struct
    and `trans_fun(inputs,state).second` is the state Struct
    The fields of the outputs are `<module_name>_Outputs_<wire_name>`

    """

    input_sort: smt.SortRef
    output_sort: smt.SortRef
    state_sort: smt.SortRef
    init_constrs: list[smt.ExprRef]
    trans_fun: smt.FuncDeclRef

    @classmethod
    def from_file(cls, mod_name, verilog_filename):
        smt2 = call_yosys_functional(mod_name, verilog_filename)
        initial_constraints = smt.parse_smt2_string(smt2)
        module_semantics = smt.Function(
            "module_semantics", smt.BoolSort(), smt.BoolSort()
        )
        smt2 = (
            smt2
            + f"""(assert (module_semantics  
        (exists 
            ((inputs {mod_name}_Inputs) 
             (state {mod_name}_State)
             (out (Pair {mod_name}_Outputs {mod_name}_State))) 
            (= out ({mod_name} inputs state)))))"""
        )
        constrs = smt.parse_smt2_string(
            smt2, decls={"module_semantics": module_semantics}
        )
        assert len(constrs) == len(initial_constraints) + 1
        mod_sem = constrs[-1]
        assert smt.is_app(mod_sem) and mod_sem.decl() == module_semantics
        (inputs, state, outs), out_eq_body = kd.utils.open_binder_unhygienic(
            mod_sem.arg(0)
        )
        assert smt.is_eq(out_eq_body) and outs.eq(out_eq_body.arg(0))
        body = out_eq_body.arg(1)
        trans_fun = kd.define(mod_name, [inputs, state], body)
        return VerilogModule(
            input_sort=inputs.sort(),
            output_sort=outs.sort(),
            state_sort=state.sort(),
            init_constrs=initial_constraints,
            trans_fun=trans_fun,
        )


_rel_namespaces = count()
_smt_token = re.compile(r';[^\n]*|"(?:[^"]|"")*"|\|([^|]*)\||([^\s();|"]+)')


def _namespace_yosys_smt2(text: str, prefix: str) -> str:
    # Yosys quotes its generated symbols. Rename them before Z3 sees any
    # datatype declarations, including declarations for child modules.
    names = {
        name
        for token in _smt_token.finditer(text)
        if (name := token.group(1)) is not None
    }

    def rename(token: re.Match[str]) -> str:
        quoted, bare = token.groups()
        name = bare if quoted is None else quoted
        return f"|{prefix}.smt.{name}|" if name in names else token[0]

    return _smt_token.sub(rename, text)


@dataclass
class VerilogModuleRel:
    """A sampled transition system from Yosys ``write_smt2``.

    ``initial`` includes the hierarchy constraints and both Yosys initial-state
    conditions. ``step`` includes the hierarchy constraints on both frames
    and marks the successor as noninitial. ``trans``, ``init`` and
    ``init_unconstr`` expose the original ``_t``, ``_is`` and ``_i``
    predicates. Assertions and assumptions are exposed separately.
    """

    name: str
    state_sort: smt.SortRef
    trans: smt.FuncDeclRef
    init: smt.FuncDeclRef
    init_unconstr: smt.FuncDeclRef
    asserts: smt.FuncDeclRef
    assumes: smt.FuncDeclRef
    wires: dict[str, smt.FuncDeclRef]
    invar: smt.FuncDeclRef
    initial: smt.FuncDeclRef
    step: smt.FuncDeclRef

    @classmethod
    def from_file(
        cls,
        name: str,
        wire_names: list[str],
        filepath: str | Path,
        *sources: str | Path,
        executable: str | Path | None = None,
    ):
        text = read_yosys_relational(
            filepath, *sources, top=name, executable=executable
        )
        return cls.from_smt2(name, wire_names, text)

    @classmethod
    def from_smt2(cls, name: str, wire_names: list[str], text: str):
        """Import Yosys definitions with a fresh state sort for this model."""
        if any("|" in symbol or "\\" in symbol for symbol in [name, *wire_names]):
            raise ValueError(
                "Yosys SMT symbols cannot contain vertical bars or backslashes"
            )
        probe = smt.FreshFunction(*([smt.BoolSort()] * (8 + len(wire_names))))
        exprs = [
            f"(|{name}_is| s)",
            f"(|{name}_i| s)",
            f"(|{name}_h| s)",
            f"(|{name}_h| n)",
            f"(|{name}_t| s n)",
            f"(|{name}_a| s)",
            f"(|{name}_u| s)",
        ]
        for wire in wire_names:
            value = f"(|{name}_n {wire}| s)"
            exprs.append(f"(= {value} {value})")
        # Parse one binder so its state sort and the parameters in every
        # imported body come from the same SMT-LIB declaration.
        query = f"(assert (forall ((s |{name}_s|) (n |{name}_s|)) ({probe.name()} {' '.join(exprs)})))"
        prefix = f"yosys.{name}.{next(_rel_namespaces)}"
        parsed = smt.parse_smt2_string(
            _namespace_yosys_smt2(f"{text}\n{query}", prefix),
            decls={probe.name(): probe},
        )
        if len(parsed) != 1:
            raise ValueError(
                "expected Yosys SMT definitions without top-level assertions"
            )
        binder = parsed[0]
        assert isinstance(binder, smt.QuantifierRef)
        (st, next_st), body = kd.utils.open_binder(binder)
        is_initial, initial, here, there, transition, asserts, assumes, *accessors = (
            body.children()
        )

        def define(label, term):
            return kd.define(f"{prefix}.{label}", st, term)

        return cls(
            name=name,
            state_sort=st.sort(),
            init=define("is", is_initial),
            init_unconstr=define("i", initial),
            trans=kd.define(f"{prefix}.t", [st, next_st], transition),
            asserts=define("a", asserts),
            assumes=define("u", assumes),
            wires={
                wire: define(f"wire.{wire}", accessor.arg(0))
                for wire, accessor in zip(wire_names, accessors, strict=True)
            },
            invar=define("h", here),
            initial=define("initial", smt.And(is_initial, initial, here)),
            step=kd.define(
                f"{prefix}.step",
                [st, next_st],
                smt.And(
                    here,
                    there,
                    transition,
                    smt.Not(smt.substitute(is_initial, (st, next_st))),
                ),
            ),
        )


@dataclass
class SmtModInfo:
    inputs: set = field(default_factory=set)
    outputs: set = field(default_factory=set)
    registers: set = field(default_factory=set)
    memories: dict = field(default_factory=dict)
    wires: set = field(default_factory=set)
    wsize: dict = field(default_factory=dict)
    clocks: dict = field(default_factory=dict)
    cells: dict = field(default_factory=dict)
    asserts: dict = field(default_factory=dict)
    assumes: dict = field(default_factory=dict)
    covers: dict = field(default_factory=dict)
    maximize: set = field(default_factory=set)
    minimize: set = field(default_factory=set)
    anyconsts: dict = field(default_factory=dict)
    anyseqs: dict = field(default_factory=dict)
    allconsts: dict = field(default_factory=dict)
    allseqs: dict = field(default_factory=dict)
    asize: dict = field(default_factory=dict)
    witness: list = field(default_factory=list)


def smt_metadata(filename):
    modinfo = {}
    curmod = None
    topmod = None
    with open(filename, encoding="utf-8") as f:
        for stmt in f:
            # extracted from
            # https://github.com/YosysHQ/yosys/blob/176131b50e349b401f11a21286385ae4006dbbca/backends/smt2/smtio.py#L534
            if not stmt.startswith("; yosys-smt2-"):
                continue

            fields = stmt.split()
            """
            if fields[1] == "yosys-smt2-solver-option":
                self.smt2_options[fields[2]] = fields[3]

            if fields[1] == "yosys-smt2-nomem":
                if self.logic is None:
                    self.logic_ax = False

            if fields[1] == "yosys-smt2-nobv":
                if self.logic is None:
                    self.logic_bv = False

            if fields[1] == "yosys-smt2-stdt":
                if self.logic is None:
                    self.logic_dt = True

            if fields[1] == "yosys-smt2-forall":
                if self.logic is None:
                    self.logic_qf = False
                self.forall = True
            """

            if fields[1] == "yosys-smt2-module":
                curmod = fields[2]
                modinfo[curmod] = SmtModInfo()

            if fields[1] == "yosys-smt2-topmod":
                topmod = fields[2]

            if curmod is None:
                continue

            if fields[1] == "yosys-smt2-cell":
                modinfo[curmod].cells[fields[3]] = fields[2]

            if fields[1] == "yosys-smt2-input":
                modinfo[curmod].inputs.add(fields[2])
                modinfo[curmod].wsize[fields[2]] = int(fields[3])

            if fields[1] == "yosys-smt2-output":
                modinfo[curmod].outputs.add(fields[2])
                modinfo[curmod].wsize[fields[2]] = int(fields[3])

            if fields[1] == "yosys-smt2-register":
                modinfo[curmod].registers.add(fields[2])
                modinfo[curmod].wsize[fields[2]] = int(fields[3])

            if fields[1] == "yosys-smt2-memory":
                modinfo[curmod].memories[fields[2]] = (
                    int(fields[3]),
                    int(fields[4]),
                    int(fields[5]),
                    int(fields[6]),
                    fields[7] == "async",
                )

            if fields[1] == "yosys-smt2-wire":
                modinfo[curmod].wires.add(fields[2])
                modinfo[curmod].wsize[fields[2]] = int(fields[3])

            if fields[1] == "yosys-smt2-clock":
                for edge in fields[3:]:
                    if fields[2] not in modinfo[curmod].clocks:
                        modinfo[curmod].clocks[fields[2]] = edge
                    elif modinfo[curmod].clocks[fields[2]] != edge:
                        modinfo[curmod].clocks[fields[2]] = "event"

            if fields[1] == "yosys-smt2-assert":
                if len(fields) > 4:
                    modinfo[curmod].asserts[f"{curmod}_a {fields[2]}"] = (
                        f"{fields[4]} ({fields[3]})"
                    )
                else:
                    modinfo[curmod].asserts[f"{curmod}_a {fields[2]}"] = fields[3]

            if fields[1] == "yosys-smt2-cover":
                if len(fields) > 4:
                    modinfo[curmod].covers[f"{curmod}_c {fields[2]}"] = (
                        f"{fields[4]} ({fields[3]})"
                    )
                else:
                    modinfo[curmod].covers[f"{curmod}_c {fields[2]}"] = fields[3]

            if fields[1] == "yosys-smt2-assume":
                if len(fields) > 4:
                    modinfo[curmod].assumes[f"{curmod}_u {fields[2]}"] = (
                        f"{fields[4]} ({fields[3]})"
                    )
                else:
                    modinfo[curmod].assumes[f"{curmod}_u {fields[2]}"] = fields[3]

            if fields[1] == "yosys-smt2-maximize":
                modinfo[curmod].maximize.add(fields[2])

            if fields[1] == "yosys-smt2-minimize":
                modinfo[curmod].minimize.add(fields[2])

            if fields[1] == "yosys-smt2-anyconst":
                modinfo[curmod].anyconsts[fields[2]] = (
                    fields[4],
                    None if len(fields) <= 5 else fields[5],
                )
                modinfo[curmod].asize[fields[2]] = int(fields[3])

            if fields[1] == "yosys-smt2-anyseq":
                modinfo[curmod].anyseqs[fields[2]] = (
                    fields[4],
                    None if len(fields) <= 5 else fields[5],
                )
                modinfo[curmod].asize[fields[2]] = int(fields[3])

            if fields[1] == "yosys-smt2-allconst":
                modinfo[curmod].allconsts[fields[2]] = (
                    fields[4],
                    None if len(fields) <= 5 else fields[5],
                )
                modinfo[curmod].asize[fields[2]] = int(fields[3])

            if fields[1] == "yosys-smt2-allseq":
                modinfo[curmod].allseqs[fields[2]] = (
                    fields[4],
                    None if len(fields) <= 5 else fields[5],
                )
                modinfo[curmod].asize[fields[2]] = int(fields[3])

            if fields[1] == "yosys-smt2-witness":
                data = json.loads(stmt.split(None, 2)[2])
                if data.get("type") in [
                    "cell",
                    "mem",
                    "posedge",
                    "negedge",
                    "input",
                    "reg",
                    "init",
                    "seq",
                    "blackbox",
                ]:
                    modinfo[curmod].witness.append(data)

    return topmod, modinfo
