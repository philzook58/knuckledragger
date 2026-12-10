#include <assert.h>

unsigned size = 7;
unsigned observed[4] = {9, 9, 9, 9};
unsigned caller_after[2];

unsigned count_up(unsigned n)
{
    unsigned i = 0;
    while (i < n)
        ++i;
    assert(i == n);
    return i;
}

unsigned observe_loop(unsigned n)
{
    unsigned i = 0;
    while (i < n && i < 4) {
        observed[i] = i * i;
        ++i;
    }
    return i;
}

static void update(unsigned *a, unsigned *b)
{
    *a += 4;
    *b += *a;
    size += *b;
}

unsigned call_case(_Bool alias)
{
    unsigned a = 2;
    unsigned b = 3;
    update(&a, alias ? &a : &b);
    caller_after[0] = a;
    caller_after[1] = b;
    return a + b;
}

#ifndef NATIVE_DRIVER
void fails_before_assume(void)
{
    __CPROVER_assert(0, "first");
    __CPROVER_assume(0);
    __CPROVER_assert(0, "unreachable");
}
#endif

struct pair { unsigned lo, hi; };

static struct pair make_pair(unsigned x)
{
    struct pair pair = {x, x + 2};
    pair.lo += 1;
    return pair;
}

unsigned aggregate_case(unsigned x)
{
    struct pair pair = make_pair(x);
    return pair.lo + pair.hi;
}

unsigned recursive_case(unsigned n)
{
    if (n == 0)
        return 0;
    return n + recursive_case(n - 1);
}

static unsigned parameter_address(unsigned x)
{
    update(&x, &x);
    return x;
}

unsigned parameter_case(unsigned x)
{
    return parameter_address(x);
}
