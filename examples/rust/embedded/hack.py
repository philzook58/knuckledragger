"""The Hack CPU of nand2tetris on a bare RISC-V board: no operating system, no allocator, no unsafe
code outside ``host.rs``. Run it with ``python examples/rust/embedded/hack.py``. It needs the target
``riscv32imac-unknown-none-elf`` and ``qemu-system-riscv32``.
"""

import subprocess
import sys
import tempfile
from pathlib import Path

from kdrag.contrib.rust import emit, runtime

HERE = Path(__file__).parent
sys.path.insert(0, str(HERE.parents[1] / "reflect2"))
import hack  # noqa: E402

HEAD = "#![no_std]\n#![no_main]\n#![allow(unused, non_snake_case, unused_parens, static_mut_refs)]\n"
APP = """
static mut ROM: [U16; 65536] = [U16::new(0); 65536];
static mut RAM: [U16; 65536] = [U16::new(0); 65536];
fn app() {
    // Max.asm
    let max = [0u16, 0xFC10, 1, 0xF4D0, 0xA, 0xE301, 1, 0xFC10, 0xC, 0xEA87, 0, 0xFC10, 2, 0xE308, 0xE, 0xEA87];
    let rom = Dense::new(unsafe { &mut ROM }).fill(0, &max);
    let mut ram = Dense::new(unsafe { &mut RAM });
    for (a, b, want) in [(3i16, 5i16, 5i16), (5, 3, 5), (30000, -30000, -30000)] {
        ram = ram.fill(0, &[a as u16, b as u16]);
        let s = run(&rom, HackCPU { a: 0.into(), d: 0.into(), pc: 0.into(), ram }, Int(14));
        let got = s.ram.select(2.into()).get() as i16;
        ram = s.ram;
        let _ = writeln!(Uart, "max({}, {}) = {}", a, b, got);
        assert_eq!(got, want); // The subtraction overflows in the last one, as it does on a Hack.
    }
}
"""


def source() -> str:
    safe = (
        "#[forbid(unsafe_code)]\nmod rt {\n"
        + runtime("static", std=False)
        + "}\nuse rt::*;\n"
    )
    code = emit(hack.run, heap="static", runtime=False)
    safe += (
        "#[forbid(unsafe_code)]\nmod gen {\nuse crate::rt::*;\n"
        + code
        + "}\nuse gen::*;\n"
    )
    return HEAD + safe + (HERE / "host.rs").read_text() + APP


def main() -> str:
    with tempfile.TemporaryDirectory() as folder:
        Path(folder, "main.rs").write_text(source())
        subprocess.run(
            [
                "rustc",
                "--edition",
                "2021",
                "--target",
                "riscv32imac-unknown-none-elf",
                "-C",
                "opt-level=s",
            ]
            + ["-C", "panic=abort", "-C", f"link-arg=-T{HERE / 'link.ld'}", "main.rs"],
            cwd=folder,
            check=True,
        )
        return subprocess.run(
            [
                "qemu-system-riscv32",
                "-machine",
                "virt",
                "-nographic",
                "-bios",
                "none",
                "-kernel",
                "main",
            ],
            cwd=folder,
            check=True,
            capture_output=True,
            text=True,
            timeout=30,
        ).stdout


if __name__ == "__main__":
    print(main())
