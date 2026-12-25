#include <stdint.h>
/*@ spec f(x) { requires: (x == #x) ensures: (ret == #x) } */
uintptr_t f(uintptr_t x) { return x; }
