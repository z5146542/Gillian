#include <string.h>

/* need copies four bytes out of a, so that act's fix for the source is an array of
   four bytes of any content, and asserts them defined; call calls need. */
void need(unsigned char *a, unsigned char *b) {
  memcpy(b, a, 4);
  __builtin_annot("assert [[bind #c]] ARRAY(a, char, 4, #c) * ints_in(#c, 0, 255)");
}
void call(unsigned char *a, unsigned char *b) { need(a, b); }
