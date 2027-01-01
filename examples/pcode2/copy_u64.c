#include <stdint.h>

void copy_u64(uint64_t *d, const uint64_t *s, uint64_t n) {
  for (uint64_t i = 0; i < n; i++) d[i] = s[i];
}
