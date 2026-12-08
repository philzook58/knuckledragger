#include <assert.h>

static unsigned sum_bytes(const unsigned char *p, unsigned n)
__CPROVER_requires(__CPROVER_r_ok(p, n))
{
    unsigned sum = 0;
    for (unsigned i = 0; i < n; ++i)
        sum += p[i];
    return sum;
}

unsigned sum_two(const unsigned char *p, unsigned n,
                 const unsigned char *q, unsigned m)
__CPROVER_requires(__CPROVER_r_ok(p, n) && __CPROVER_r_ok(q, m))
{
    unsigned first = sum_bytes(p, n);
    unsigned second = sum_bytes(q, m);
    return first + second;
}

unsigned example(void)
{
    unsigned char data[] = {2, 5, 7};
    unsigned char more[] = {11, 13};
    unsigned total = sum_two(data, 3, more, 2);
    assert(total == 38);
    return total;
}
