#include <assert.h>

static unsigned sum_bytes(const unsigned char *p, unsigned n)
{
    unsigned sum = 0;
    for (unsigned i = 0; i < n; ++i)
        sum += p[i];
    return sum;
}

unsigned example(void)
{
    unsigned char data[] = {2, 5, 7};
    unsigned char more[] = {11, 13};
    unsigned first = sum_bytes(data, 3);
    unsigned second = sum_bytes(more, 2);
    unsigned total = first + second;
    assert(total == 38);
    return total;
}
