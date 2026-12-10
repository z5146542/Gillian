/* Globals: a scalar left to zero, one with an initialiser, an array, a const,
   a static long, a char array from a string, a struct; read, written, and
   written through a pointer. main returns 0, or the number of the first check
   that fails. */

int g_scalar;
int g_init = 42;
int g_arr[4] = {1, 2, 3};
const int g_const = 7;
static long g_long = -3;
char g_str[] = "abc";
struct pt {
  int x;
  int y;
} g_pt = {5, 6};

int main() {
  if (g_scalar != 0) return 1;
  if (g_init != 42) return 2;
  if (g_arr[2] != 3 || g_arr[3] != 0) return 3;
  if (g_const != 7) return 4;
  if (g_long != -3) return 5;
  if (g_str[2] != 'c' || g_str[3] != 0) return 6;
  if (g_pt.y != 6) return 7;
  g_scalar = 5;
  g_arr[3] = g_scalar + g_init;
  if (g_arr[3] != 47) return 8;
  int *p = &g_arr[1];
  *p = 20;
  if (g_arr[1] != 20) return 9;
  return 0;
}
