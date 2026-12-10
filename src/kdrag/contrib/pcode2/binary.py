"""Load an executable or object file with cle, for ``reflect``."""

from collections.abc import Iterable
from dataclasses import dataclass

import cle
from elftools.elf.elffile import ELFFile
from elftools.elf.relocation import RelocationSection

from . import Program, reflect

_LANGIDS = {
    "AMD64": "x86:LE:64:default",
    "X86": "x86:LE:32:default",
    "AARCH64": "AARCH64:LE:64:v8A",
}


@dataclass(frozen=True)
class Binary:
    """Loaded bytes by address, labels, and the SLEIGH language."""

    image: dict[int, bytes]
    symbols: dict[str, int]
    langid: str

    def reflect(
        self, entries: Iterable[int | str], name: str, registers: Iterable[str] = ()
    ) -> Program:
        """``reflect`` the code reachable from ``entries``, which may be labels."""
        return reflect(
            self.image,
            self.langid,
            entries,
            name=name,
            registers=registers,
            symbols=self.symbols,
        )


def load_binary(path: str, langid: str | None = None) -> Binary:
    """Load ``path`` with cle, which also relocates x86-64 ``.o`` files.

    Labels include local ones such as ``.loop``, but not assembler-local
    ``.L`` labels, which do not reach the symbol table. The language is
    guessed from the ELF machine unless ``langid`` is given.
    """
    loader = cle.Loader(path, auto_load_libs=False)
    obj = loader.main_object
    if langid is None:
        arch = obj.arch.name
        langid = arch if ":" in arch else _LANGIDS.get(arch)
        if langid is None:
            raise NotImplementedError(f"no SLEIGH language for {arch}; pass langid")
    # cle silently skips relocations it does not support (all of RISC-V's).
    # The bytes would then not be the code that gets linked, so refuse.
    if getattr(obj, "is_relocatable", False):
        with open(path, "rb") as f:
            entries = sum(
                sec.num_relocations()
                for sec in ELFFile(f).iter_sections()
                if isinstance(sec, RelocationSection)
            )
        if entries > len(obj.relocs):
            raise NotImplementedError(
                f"{path}: cle applied {len(obj.relocs)} of {entries} relocations; "
                "link it into an executable first"
            )
    image = {start: bytes(data) for start, data in loader.memory.backers()}
    symbols = {
        sym.name: sym.rebased_addr
        for sym in obj.symbols
        # "$x"-style names are mapping symbols (RISC-V, ARM), not labels
        if sym.name and not sym.name.startswith("$") and not sym.is_import
    }
    return Binary(image, symbols, langid)
