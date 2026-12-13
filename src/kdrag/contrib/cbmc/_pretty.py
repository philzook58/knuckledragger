"""Text listing of a reflected function, block by block."""

from __future__ import annotations

from functools import cache
from pathlib import Path
from typing import TYPE_CHECKING

import kdrag as kd
from kdrag import smt

if TYPE_CHECKING:
    from . import Block, Function


@cache
def _source_lines(path: Path) -> list[str]:
    """The lines of a source file, or none if it cannot be read."""
    try:
        return path.read_text(encoding="utf-8", errors="replace").splitlines()
    except OSError:
        return []


def _source(block: Block) -> list[str]:
    """Distinct ``file:line  text`` entries for a block's instructions."""
    out = []
    for i in block.instructions:
        if i.line is None or not i.file or i.file.startswith("<"):
            continue
        entry = f"{Path(i.file).name}:{i.line}"
        lines = _source_lines(Path(i.file))
        if 0 < i.line <= len(lines):
            entry += f"  {lines[i.line - 1].strip()}"
        if entry not in out:
            out.append(entry)
    return out


def pretty_function(
    fn: Function,
    *,
    width: int = 80,
    show_goto: bool = False,
    show_equations: bool = True,
    pc: int | None = None,
) -> str:
    """Show every block of ``fn`` (or the block at ``pc``) with its C source.

    Each block lists its call target or CFG successors, its properties,
    optionally the raw GOTO, and its equation.
    """
    checks = {i.location_number: (event, i) for event, i in fn.properties.items()}
    sections = [f"{fn.name} (entry PC {fn.entry_pc})"]
    for block in fn.blocks.values() if pc is None else (fn.blocks[pc],):
        lines = [f"PC {block.pc}  {block.name}"]
        if block.callee is not None:
            lines.append(f"Calls {block.callee}")
        if block.successors:
            edge = "Resumes at" if block.callee is not None else "CFG successors"
            targets = ", ".join(
                f"PC {pc} {fn.blocks[pc].name}" for pc in block.successors
            )
            lines.append(f"{edge}: {targets}")
        lines += _source(block)
        for i in block.instructions:
            if i.location_number in checks:
                event, check = checks[i.location_number]
                note = check.comment or "assertion"
                lines.append(f"Check (failure event {event}): {note}")
        if show_goto:
            lines += [i.text for i in block.instructions]
        if show_equations:
            lines.append(kd.pretty_expr(smt.simplify(block.step.defn.thm), width=width))
        sections.append("\n".join(lines))
    return "\n\n".join(sections)
