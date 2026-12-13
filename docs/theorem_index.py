"""Render theorem statements and attach symbol search data."""

import ast
import json
from html import escape
from importlib import import_module
from pathlib import Path

from docutils import nodes
from sphinx.util.docutils import SphinxDirective

_SOURCE = "https://github.com/philzook58/knuckledragger/blob/main"
_ROOT = Path(__file__).resolve().parents[1]
# Packages whose public modules the theorem search lists, after kdrag.int.
_PACKAGES = [
    "kdrag.real",
    "kdrag.zf",
    "kdrag.contrib.junk_drawer.theories",
    "kdrag.contrib.analysis",
]


def theorem_modules() -> list[str]:
    """Integer theory and the public modules of `_PACKAGES`."""
    modules = ["kdrag.int"]
    for package in _PACKAGES:
        root = Path(import_module(package).__file__).parent
        for path in sorted(root.rglob("*.py")):
            parts = path.relative_to(root).with_suffix("").parts
            if path.name == "__init__.py" or not path.name.startswith("_"):
                modules.append(".".join((package, *parts)).removesuffix(".__init__"))
    return modules


def _lines(module) -> dict[str, int]:
    """Line of each top-level function or assignment in `module`'s source."""
    lines = {}
    for stmt in ast.parse(Path(module.__file__).read_text()).body:
        if isinstance(stmt, ast.FunctionDef):
            names = [stmt.name]
        elif isinstance(stmt, ast.Assign):
            names = [t.id for t in stmt.targets if isinstance(t, ast.Name)]
        elif isinstance(stmt, ast.AnnAssign) and isinstance(stmt.target, ast.Name):
            names = [stmt.target.id]
        else:
            continue
        for name in names:
            lines[name] = stmt.lineno
    return lines


def _proofs(module):
    """Public proofs bound in `module`, sorted by name."""
    from kdrag import Proof

    return [
        (name, proof)
        for name, proof in sorted(vars(module).items())
        if not name.startswith("_") and isinstance(proof, Proof)
    ]


class TheoremIndex(SphinxDirective):
    optional_arguments = 1

    def run(self):
        modules = [
            (module, _lines(module))
            for module in map(import_module, self.arguments or theorem_modules())
        ]
        # An imported proof is listed only where it is defined, if that module is listed.
        defined = {
            proof.thm.get_id()
            for module, lines in modules
            for name, proof in _proofs(module)
            if name in lines
        }
        rows = [
            row
            for module, lines in modules
            for row in self.statements(module, lines, defined)
        ]
        if not rows:
            return []
        table = nodes.table(classes=["theorem-table"])
        labels = ["Theorem", "Statement"]
        group = nodes.tgroup(cols=len(labels))
        for width in (24, 76):
            group += nodes.colspec(colwidth=width)
        header = nodes.row()
        for label in labels:
            header += nodes.entry("", nodes.paragraph(text=label))
        group += nodes.thead("", header)
        group += nodes.tbody("", *rows)
        table += group
        return [table]

    def statements(self, module, lines, defined):
        from kdrag import pretty_expr
        from kdrag.utils import decls

        module_name = module.__name__
        source = Path(module.__file__)
        self.env.note_dependency(str(source))
        source_url = f"{_SOURCE}/{source.relative_to(_ROOT).as_posix()}"
        entries = []
        for name, proof in _proofs(module):
            if name not in lines and proof.thm.get_id() in defined:
                continue
            qualified_name = f"{module_name}.{name}"
            entry = nodes.row(
                ids=[nodes.make_id(qualified_name)], classes=["theorem-entry"]
            )
            title = nodes.paragraph()
            url = f"{source_url}#L{lines[name]}" if name in lines else source_url
            display_name = qualified_name.removeprefix(
                "kdrag.contrib.junk_drawer.theories."
            ).removeprefix("kdrag.")
            title += nodes.reference(
                "", "", nodes.literal(text=display_name), refuri=url
            )
            if proof.admit:
                title += nodes.Text(" (admitted)")
            statement = pretty_expr(proof.thm, width=60)
            entry += nodes.entry("", title)
            symbols = sorted({str(decl.name()) for decl in decls(proof.thm)})
            data = escape(json.dumps([qualified_name, symbols]), quote=True)
            metadata = nodes.raw(
                "", f'<span hidden data-theorem="{data}"></span>', format="html"
            )
            entry += nodes.entry(
                "",
                nodes.paragraph(
                    "",
                    "",
                    nodes.literal(
                        text=statement,
                        classes=["theorem-formula"],
                    ),
                ),
                metadata,
            )
            self.state.document.note_explicit_target(entry)
            entries.append(entry)
        return entries
