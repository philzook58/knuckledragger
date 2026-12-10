"""Load an ELF executable's segments and symbols for ``reflect``."""

from dataclasses import dataclass

from elftools.elf.elffile import ELFFile
from elftools.elf.sections import SymbolTableSection

_LANGIDS = {
    ("EM_X86_64", 64): "x86:LE:64:default",
    ("EM_RISCV", 64): "RISCV:LE:64:default",
    ("EM_RISCV", 32): "RISCV:LE:32:default",
    ("EM_AARCH64", 64): "AARCH64:LE:64:v8A",
}


@dataclass(frozen=True)
class Elf:
    """Loaded bytes by address, function symbols, and the SLEIGH language."""

    image: dict[int, bytes]
    symbols: dict[str, int]
    langid: str
    entry: int


def load_elf(path: str) -> Elf:
    """Read the ``PT_LOAD`` segments (zero-filled to their memory size) and symbols.

    Code is reflected at its link addresses, so use an executable or a
    shared object, not a relocatable ``.o``.
    """
    with open(path, "rb") as f:
        elf = ELFFile(f)
        key = (elf["e_machine"], elf.elfclass)
        if key not in _LANGIDS:
            raise NotImplementedError(f"no SLEIGH language for {key}")
        image = {}
        for seg in elf.iter_segments():
            if seg["p_type"] == "PT_LOAD" and seg["p_memsz"] > 0:
                data = seg.data().ljust(seg["p_memsz"], b"\0")
                image[seg["p_vaddr"]] = data
        if not image:
            raise ValueError(f"{path} has no loadable segments (a relocatable .o?)")
        symbols = {}
        symtab = elf.get_section_by_name(".symtab")
        if isinstance(symtab, SymbolTableSection):
            for sym in symtab.iter_symbols():
                if sym["st_info"]["type"] == "STT_FUNC" and sym["st_value"]:
                    symbols[sym.name] = sym["st_value"]
        return Elf(image, symbols, _LANGIDS[key], elf["e_entry"])
