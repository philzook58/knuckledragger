    .global tick
    .global reset

reset:
    mov $1, %rdi
    jmp tick
tick:
    cmp $12, %rdi
    je reset
    add $1, %rdi
    jmp tick
