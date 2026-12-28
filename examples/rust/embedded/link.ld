ENTRY(_start)
SECTIONS { . = 0x80000000; .text : { *(.text.start) *(.text .text.*) } .rodata : { *(.rodata .rodata.* .srodata .srodata.*) } .data : { *(.data .data.* .sdata .sdata.*) }
 .bss : ALIGN(16) { _bss = .; *(.bss .bss.* .sbss .sbss.*) *(COMMON) . = ALIGN(16); _bss_end = .; } . = ALIGN(16); . += 0x100000; _stack = .; /DISCARD/ : { *(.eh_frame*) } }
