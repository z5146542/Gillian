/* Globals initialised with addresses: of a global, of an array's element, of
   a string literal and of a function; a struct with pointer fields, an array
   of pointers, a pointer to a pointer; a static pointer to a static. Each is
   read, followed and compared. main returns 0, or the number of the first
   check that fails. (The pointer to a pointer is compared, not followed: the
   front end refuses a pointer loaded through a pointer it loaded from a
   global, FINDINGS.md 2.26.) */

int g = 3;
int arr[4] = {10, 20, 30, 40};
int *p_g = &g;
int *p_arr2 = &arr[2];
const char *p_str = "xyz";
static int s = 9;
static int *p_s = &s;

int twice(int x) { return 2 * x; }
int (*p_fun)(int) = &twice;

struct holder {
  int *first;
  const char *name;
  int n;
} h = {&arr[1], "ab", 5};
int *ptrs[3] = {&g, &arr[3], 0};
int **pp = &p_g;

int main() {
  if (*p_g != 3) return 1;
  if (p_g != &g) return 2;
  if (*p_arr2 != 30 || p_arr2 != &arr[2]) return 3;
  if (p_arr2 - arr != 2) return 4;
  if (p_str[0] != 'x' || p_str[2] != 'z' || p_str[3] != 0) return 5;
  if (*p_s != 9 || p_s != &s) return 6;
  if (p_fun(4) != 8) return 7;
  if (*h.first != 20 || h.name[1] != 'b' || h.name[2] != 0) return 8;
  if (h.n != 5) return 9;
  if (*ptrs[0] != 3 || *ptrs[1] != 40 || ptrs[2] != 0) return 10;
  if (pp != &p_g) return 11;
  *p_g = 4;
  if (g != 4 || *ptrs[0] != 4) return 12;
  p_g = &arr[0];
  if (*p_g != 10 || *p_arr2 != 30) return 13;
  return 0;
}
