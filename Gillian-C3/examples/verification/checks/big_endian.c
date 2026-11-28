/* Run with --big-endian. A 16-bit integer whose two bytes are written one at a
   time, [hi] first, reads back as [hi * 256 + lo]: the memory stores the most
   significant byte first. Without the option the memory is little-endian, the
   read gives [lo * 256 + hi], and the postcondition fails. */

/*@ spec join(hi, lo) {
  requires: (hi == int(#hi)) * (lo == int(#lo)) *
            (0 <=# #hi) * (#hi <# 256) * (0 <=# #lo) * (#lo <# 256)
  ensures:  (ret == int(#r)) * (#r == (#hi * 256) + #lo)
} */
int join(unsigned char hi, unsigned char lo) {
    unsigned short x;
    unsigned char *b = (unsigned char *)&x;
    b[0] = hi;
    b[1] = lo;
    return x;
}
