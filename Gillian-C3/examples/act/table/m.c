/* A copy between the arguments: the permission of the source ([BiAbductionChecks.v]
   [m10_move_absent]) and cells ([m12_move_cells]), then those of the destination
   ([m13_move_dst_absent], [m13_move_dst_cells]). */
#include <string.h>

void m(char *d, char *s) { memcpy(d, s, 4); }
