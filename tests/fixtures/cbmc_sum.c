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
    unsigned total = sum_bytes(data, 3);
    assert(total == 14);
    return total;
}
