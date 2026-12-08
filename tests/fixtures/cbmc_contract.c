void bump(int *p)
__CPROVER_requires(__CPROVER_rw_ok(p, sizeof(int)))
__CPROVER_ensures(*p == __CPROVER_old(*p) + 1)
{
  *p = *p + 1;
}

unsigned char *copy(unsigned char *dst, const unsigned char *src, unsigned long n)
__CPROVER_requires(__CPROVER_r_ok(src, n) && __CPROVER_w_ok(dst, n))
__CPROVER_ensures(__CPROVER_return_value == dst)
__CPROVER_ensures(__CPROVER_forall {
  unsigned long i; i < n ==> dst[i] == __CPROVER_old(src[i]) })
{
  for (unsigned long i = 0; i < n; i++)
    dst[i] = src[i];
  return dst;
}

void call_both(int *p, unsigned char *dst, const unsigned char *src)
{
  bump(p);
  copy(dst, src, 2);
}
