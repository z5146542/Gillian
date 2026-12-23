/* memcpy with no global variable: each window the move reads or writes misses
   its cells, with no permission before them, and no specification has a level
   too low to read the source or to write the destination. */
#include <string.h>

void copy(char *d, char *s) { memcpy(d, s, 4); }
