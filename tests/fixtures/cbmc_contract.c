#include <limits.h>

void bump(int *p)
__CPROVER_requires(__CPROVER_rw_ok(p, sizeof(int)) && *p < INT_MAX)
__CPROVER_assigns(*p)
__CPROVER_ensures(*p == __CPROVER_old(*p) + 1)
{
  *p = *p + 1;
}

void bump_wrong_ensures(int *p)
__CPROVER_requires(__CPROVER_rw_ok(p, sizeof(int)) && *p < INT_MAX)
__CPROVER_assigns(*p)
__CPROVER_ensures(*p == __CPROVER_old(*p))
{
  *p = *p + 1;
}

void bump_wrong_assigns(int *p, int *q)
__CPROVER_requires(__CPROVER_rw_ok(p, sizeof(int)) && __CPROVER_rw_ok(q, sizeof(int)) && *p < INT_MAX)
__CPROVER_assigns(*p)
{
  *p = *p + 1;
  *q = 0;
}
