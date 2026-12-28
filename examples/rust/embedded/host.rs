// The board: qemu-system-riscv32 -machine virt. Only this part is unsafe.
use core::fmt::Write;
core::arch::global_asm!(".section .text.start", ".global _start", "_start: la sp, _stack", "la t0, _bss", "la t1, _bss_end", "1: bgeu t0, t1, 2f", "sw zero, 0(t0)", "addi t0, t0, 4", "j 1b", "2: call go");
struct Uart;
impl Write for Uart { fn write_str(&mut self, s: &str) -> core::fmt::Result { for b in s.bytes() { unsafe { (0x1000_0000 as *mut u8).write_volatile(b) } } Ok(()) } }
fn exit(code: u32) -> ! { unsafe { (0x10_0000 as *mut u32).write_volatile(code) } loop {} }
#[panic_handler] fn panic(info: &core::panic::PanicInfo) -> ! { let _ = writeln!(Uart, "{}", info); exit(0x3333 | 1 << 16) }
fn ticks() -> u64 { unsafe { (0x200_BFF8 as *const u64).read_volatile() } } // 10 MHz
#[no_mangle] extern "C" fn go() -> ! { app(); exit(0x5555) }
