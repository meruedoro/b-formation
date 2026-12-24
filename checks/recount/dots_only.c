/* Counts the tours that keep the rule from the 24 dots alone. It uses none of the package's turning formulas:
   doubled dots = integer points with x*x + y*y + z*z = 10; two dots are one quarter turn apart about an axis when
   they agree in that coordinate and the other two coordinates are perpendicular. The rule includes turns 23/24 and
   24/1. Written by GPT for the review of this repository. Prints 8848512. */
#include <stdio.h>
int p[24][3], a[24][24], n;
unsigned adj[24];
long long total;

static void visit(int v, unsigned left, int last, int first) {
    if (!left) { int b = a[v][0]; if (b && b != last && b != first) total++; return; }
    if (!(left & adj[0])) return;                    /* no free way home any more */
    for (unsigned m = left & adj[v]; m; m &= m - 1) {
        int w = __builtin_ctz(m), b = a[v][w];
        if (b != last) visit(w, left ^ (1u << w), b, first ? first : b);
    }
}

int main(void) {
    for (int x = -3; x <= 3; x++) for (int y = -3; y <= 3; y++) for (int z = -3; z <= 3; z++)
        if (x * x + y * y + z * z == 10) { p[n][0] = x; p[n][1] = y; p[n++][2] = z; }
    for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) for (int k = 0; k < 3; k++) {
        int h = (k + 1) % 3, l = (k + 2) % 3;
        if (p[i][k] == p[j][k] && p[i][h] * p[j][h] + p[i][l] * p[j][l] == 0) { a[i][j] = k + 1; adj[i] |= 1u << j; }
    }
    visit(0, (1u << n) - 2, 0, 0);
    printf("%lld\n", total);
}
