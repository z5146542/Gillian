/* One load through the argument, run by bi-abduction (act) on the transformers
   C stack (t_c). The fix the map offers for the missing block names the fresh
   location the map took for the location of the argument, and only the failed
   attempt knows that the two are one. At 9f4297c6 the retry starts from the
   state before the load, takes another fresh location and misses again, without
   end. With the engine of this tree the retry keeps what the failed attempt
   learned, finds the fixed block and ends; the precondition then names a block
   nothing ties to p, so l gets no specification. Gillian-C and gillian-c3 state
   the equation in the fix itself. */
int l(int *p) { return *p; }
