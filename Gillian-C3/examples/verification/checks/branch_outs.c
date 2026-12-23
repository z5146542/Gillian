/* A predicate folded over memory that one consume reads in two branches: each
   branch folds it with the bytes it read. The specification does not state the
   int16 element #t defined, so reading its two bytes as chars gives two
   branches: #t undefined, with two undefined bytes, and #t an integer, with its
   two bytes. Both paths of call_keep verify. */

/*@
  pred nounfold writable_memory(pointer, length; content) {
    (length == 0) * (content == []);
    (0 <# length) * ARRAY(pointer, char, length, content)
  }
*/

/*@ spec keep(p) {
  requires: (p == #p) * writable_memory(#p, 2, #c) * PERM(#p, Writable)
  ensures:  writable_memory(#p, 2, #c) * PERM(#p, Writable)
} */
void keep(char *p) {}

/*@ spec call_keep(p) {
  requires: (p == #p) * ARRAY(#p, int16, 1, [ #t ]) * PERM(#p, Writable)
  ensures:  writable_memory(#p, 2, #c) * PERM(#p, Writable)
} */
void call_keep(short *p) { keep((char *)p); }
