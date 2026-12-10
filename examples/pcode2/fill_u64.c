#include <stdint.h>

void fill_u64(uint64_t *a, uint64_t n, uint64_t v) {
  for (uint64_t i = 0; i < n; i++) a[i] = v;
}
