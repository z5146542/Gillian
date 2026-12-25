#include <stdlib.h>

int main() {
    int *x = malloc(sizeof(int));
    *x = 420;
    int *y = x;
    int z = *y;
    free(x);
    return 0;
}
