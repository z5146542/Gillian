/* A load at the pointer chunk: the permission ([BiAbductionChecks.v]
   [m1_load]), then a pointer or an integer ([m4_load_ptr_chunk]). */
long ll(long *p) { return *p; }
