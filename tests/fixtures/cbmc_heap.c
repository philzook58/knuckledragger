#include <stdlib.h>

static unsigned *box(unsigned value)
{
    unsigned *p = malloc(sizeof(*p));
    if (p)
        *p = value;
    return p;
}

unsigned heap_case(unsigned value)
{
    unsigned *p = box(value);
    if (!p)
        return 0;
    unsigned result = *p;
    free(p);
    return result;
}
