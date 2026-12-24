/* Second method for the axis-balance table: running tally by visited set (Held-Karp), weighted.
   Each step about axis x multiplies by X, about y by Y, about z by 1; all mod the prime P.
   Evaluated at 13 x 13 points (X, Y), the totals give the polynomials
   B(X,Y) = sum over rule days of X^nx Y^ny  and  B'(X,Y) (no closing check), read off by interpolation.
   Network built here from START by quarter turns (blade = spine d, bulge b).  Usage: m2w X Y          */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define P 2147483647ULL
typedef struct { int d[3], b[3]; } Blade;
static Blade BL[24]; static int NB = 0, NX[24][6];
static void rot(const int *v, int ax, int s, int *o) {
    int x = v[0], y = v[1], z = v[2];
    if (ax == 0) { o[0] = x; o[1] = -s * z; o[2] = s * y; }
    else if (ax == 1) { o[0] = s * z; o[1] = y; o[2] = -s * x; }
    else { o[0] = -s * y; o[1] = s * x; o[2] = z; }
}
static int find(const Blade *q) {
    for (int i = 0; i < NB; i++) if (!memcmp(&BL[i], q, sizeof(Blade))) return i;
    return -1;
}
int main(int argc, char **argv) {
    if (argc != 3) { fprintf(stderr, "usage: m2w X Y\n"); return 2; }
    uint64_t W[3] = { strtoull(argv[1], 0, 10) % P, strtoull(argv[2], 0, 10) % P, 1 };
    Blade st = {{0, 1, 0}, {1, 0, 0}}; BL[NB++] = st;
    for (int i = 0; i < NB; i++) for (int k = 0; k < 6; k++) {
        Blade q; rot(BL[i].d, k / 2, k % 2 ? -1 : 1, q.d); rot(BL[i].b, k / 2, k % 2 ? -1 : 1, q.b);
        if (find(&q) < 0) BL[NB++] = q;
    }
    for (int v = 0; v < 24; v++) for (int k = 0; k < 6; k++) {
        Blade q; rot(BL[v].d, k / 2, k % 2 ? -1 : 1, q.d); rot(BL[v].b, k / 2, k % 2 ? -1 : 1, q.b); NX[v][k] = find(&q);
    }
    const int n = 24, s = 0; const uint64_t nsets = 1ULL << (n - 2), full = nsets - 1;
    uint32_t *R = malloc(nsets * n * 3 * sizeof(uint32_t));
    if (!R) { fprintf(stderr, "out of memory (needs about 1.2 GB)\n"); return 1; }
    uint64_t B = 0, Bp = 0;
    for (int k1 = 0; k1 < 6; k1++) {
        int w1 = NX[s][k1], a1 = k1 / 2, to[24], back[24], nx = 2;
        for (int v = 0; v < n; v++) to[v] = v == s ? 0 : v == w1 ? 1 : nx++;
        for (int v = 0; v < n; v++) back[to[v]] = v;
        memset(R, 0, nsets * n * 3 * sizeof(uint32_t));
        R[(0 * n + 1) * 3 + a1] = (uint32_t)W[a1];
        for (uint64_t set = 0; set < nsets; set++) for (int u = 1; u < n; u++) {
            if (u >= 2 && !((set >> (u - 2)) & 1)) continue;
            uint32_t *r = &R[(set * n + u) * 3];
            if (!r[0] && !r[1] && !r[2]) continue;
            int v = back[u];
            for (int k = 0; k < 6; k++) {
                int w = to[NX[v][k]], c = k / 2;
                uint64_t sum = 0; for (int a = 0; a < 3; a++) if (a != c) sum += r[a];
                sum = sum % P * W[c] % P;
                if (set == full) {
                    if (w != 0) continue;
                    Bp = (Bp + sum) % P; if (c != a1) B = (B + sum) % P;
                    continue;
                }
                if (w < 2 || ((set >> (w - 2)) & 1)) continue;
                uint32_t *t = &R[((set | 1ULL << (w - 2)) * n + w) * 3 + c];
                *t = (uint32_t)((*t + sum) % P);
            }
        }
    }
    printf("%s %s %llu %llu\n", argv[1], argv[2], (unsigned long long)B, (unsigned long long)Bp);
    free(R); return 0;
}
