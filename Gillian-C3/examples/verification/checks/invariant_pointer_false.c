/* The offset of #p p+ #i is another in each round. */
#include <stddef.h>

/*@ spec walk(p, n) {
  requires: (p == #p) * (n == long(#n)) * (0 <# #n) * (#n <# 1000) * UNDEFS(#p, #n)
  ensures:  (#n == 5)
} */
void walk(char *p, size_t n) {
  size_t i = 0;
  __builtin_annot("invariant: [[bind i, #i]] (i == long(#i)) * (0 <=# #i) * (#i <=# #n) * \
                   (p == #p) * (n == long(#n)) * UNDEFS(#p, #i) * UNDEFS(#p p+ #i, #n - #i)");
  while (i < n)
    i++;
}
