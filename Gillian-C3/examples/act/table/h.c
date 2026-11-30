/* free of the argument: the permission and the bound ([BiAbductionChecks.v]
   [m8_free_absent]), then the whole block as undefined bytes or a byte array. */
#include <stdlib.h>

void h(char *p) { free(p); }
