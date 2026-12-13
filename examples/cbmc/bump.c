#include <limits.h>

void bump(int *p)
__CPROVER_requires(__CPROVER_rw_ok(p, sizeof(int)) && *p < INT_MAX)
__CPROVER_assigns(*p)
__CPROVER_ensures(*p == __CPROVER_old(*p) + 1)
{
  *p = *p + 1;
}
