/* Definitions of the header's ASSUME and ASSERT, for concrete runs.

   In concrete mode the compiler admits the two as built-ins only in symbolic
   testing and verification (gilgen.ml, is_gil_func), so a program calling
   them has two undefined symbols and is refused at link time. Compiled with
   this file, the program links; the calls themselves are still compiled to
   GIL's assume and assert, which the concrete interpreter evaluates, so these
   bodies are never run. */

void ASSUME(int b) {}
void ASSERT(int b) {}
