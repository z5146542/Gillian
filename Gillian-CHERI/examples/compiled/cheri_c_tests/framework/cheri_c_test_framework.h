/* The harness that cheri_c_test.h includes under TEST_CUSTOM_FRAMEWORK, in place of the suite's own runtime. That one handles the
   signal of a trap and goes on after it; here a trap ends the run. */
#include <assert.h>
#define DECLARE_TEST(name, desc) static const char test_##name##_desc[] = (desc);
#define DECLARE_TEST_FAULT DECLARE_TEST
#define BEGIN_TEST(name) int main(void) {
#define END_TEST return 0; }
