/* Fresh, self-contained listing of closed rule tours (rule inside; closing turn != last turn's axis).
   Own geometry: blade = (spine d, bulge b), doubled bend point P = 3d + b. Own quarter-turn code. Own arc-overlap test.
   Per tour: closing axis == first axis? axis shape over all 24 turns, retraces (pairs of the 24 arcs that share a
   stretch of circle), seam relation (axis of turn 23 == axis of turn 1?). Usage: fresh_list <first-step index 0..5> */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif
typedef struct { int d[3], b[3]; } Blade;
static Blade BL[24]; static int NB = 0;
static void rot(const int *v, int ax, int s, int *o) {      /* quarter turn about room axis ax, sign s */
    int x = v[0], y = v[1], z = v[2];
    if (ax == 0) { o[0] = x; o[1] = -s * z; o[2] = s * y; }
    else if (ax == 1) { o[0] = s * z; o[1] = y; o[2] = -s * x; }
    else { o[0] = -s * y; o[1] = s * x; o[2] = z; }
}
static int find(const Blade *q) {
    for (int i = 0; i < NB; i++) { int eq = 1; for (int c = 0; c < 3; c++) if (BL[i].d[c] != q->d[c] || BL[i].b[c] != q->b[c]) eq = 0; if (eq) return i; }
    return -1;
}
static int NX[24][6];
/* arc of move (node v, move k): axis, height, radius^2, start angle, signed sweep */
static int A_ax[24][6], A_h[24][6], A_r2[24][6]; static double A_th[24][6]; static int A_s[24][6];
static unsigned char OV[144][144];
static double ang(double u, double v) { double t = atan2(v, u) * 180.0 / M_PI; return t < 0 ? t + 360 : t; }
static int overlap(int m1, int m2) {
    int v1 = m1 / 6, k1 = m1 % 6, v2 = m2 / 6, k2 = m2 % 6;
    if (A_ax[v1][k1] != A_ax[v2][k2] || A_h[v1][k1] != A_h[v2][k2] || A_r2[v1][k1] != A_r2[v2][k2]) return 0;
    double lo1 = A_s[v1][k1] > 0 ? A_th[v1][k1] : A_th[v1][k1] - 90, lo2 = A_s[v2][k2] > 0 ? A_th[v2][k2] : A_th[v2][k2] - 90;
    for (int sh = -1; sh <= 1; sh++) {             /* intervals [lo, lo+90] on the circle, compare with wraps */
        double a = lo1, b = lo2 + 360 * sh;
        double lo = a > b ? a : b, hi = (a + 90 < b + 90) ? a + 90 : b + 90;
        if (hi - lo > 1e-9) return 1;
        a = lo1 + 360; lo = a > b ? a : b; hi = (a + 90 < b + 90) ? a + 90 : b + 90;
        if (hi - lo > 1e-9) return 1;
    }
    return 0;
}
static int S0;
static unsigned long long SH[2][25][25], RT[2][25][25][80], SEAM[2][2];   /* [closing==first][nx][ny] */
static int first_ax, cnt[3], moves[24];
static void dfs(int v, unsigned vis, int n, int last, int rt) {
    if (n == 23) {
        for (int k = 0; k < 6; k++) if (NX[v][k] == S0) {
            int a = k / 2; if (a == last) continue;
            int m = v * 6 + k, r = rt; for (int i = 0; i < n; i++) r += OV[m][moves[i]];
            int cf = (a == first_ax); cnt[a]++;
            SH[cf][cnt[0]][cnt[1]]++; RT[cf][cnt[0]][cnt[1]][r]++; SEAM[cf][last == first_ax]++;
            cnt[a]--;
        }
        return;
    }
    for (int k = 0; k < 6; k++) {
        int a = k / 2; if (a == last) continue;
        int w = NX[v][k]; if (vis >> w & 1) continue;
        int m = v * 6 + k, r = rt; for (int i = 0; i < n; i++) r += OV[m][moves[i]];
        moves[n] = m; cnt[a]++; dfs(w, vis | 1u << w, n + 1, a, r); cnt[a]--;
    }
}
int main(int argc, char **argv) {
    /* generate the 24 blades from START by closure under the six turns */
    Blade st = {{0, 1, 0}, {1, 0, 0}}; BL[NB++] = st;
    for (int i = 0; i < NB; i++) for (int k = 0; k < 6; k++) {
        Blade q; rot(BL[i].d, k / 2, k % 2 ? -1 : 1, q.d); rot(BL[i].b, k / 2, k % 2 ? -1 : 1, q.b);
        if (find(&q) < 0) BL[NB++] = q;
    }
    if (NB != 24) { printf("blades %d\n", NB); return 1; }
    S0 = 0;
    for (int v = 0; v < 24; v++) for (int k = 0; k < 6; k++) {
        int ax = k / 2, s = k % 2 ? -1 : 1; Blade q; rot(BL[v].d, ax, s, q.d); rot(BL[v].b, ax, s, q.b); NX[v][k] = find(&q);
        int P[3]; for (int c = 0; c < 3; c++) P[c] = 3 * BL[v].d[c] + BL[v].b[c];
        int u = P[(ax + 1) % 3], w = P[(ax + 2) % 3];          /* plane (y,z),(z,x),(x,y): turn is CCW for s=+1 */
        A_ax[v][k] = ax; A_h[v][k] = P[ax]; A_r2[v][k] = u * u + w * w; A_th[v][k] = ang(u, w); A_s[v][k] = s;
    }
    for (int i = 0; i < 144; i++) for (int j = 0; j < 144; j++) OV[i][j] = (i != j) && overlap(i, j);
    if (argc != 2) { fprintf(stderr, "usage: fresh_list FIRST_STEP(0-5)\n"); return 2; }
    int k0 = atoi(argv[1]); int w = NX[S0][k0]; first_ax = k0 / 2; moves[0] = S0 * 6 + k0; cnt[first_ax]++;
    dfs(w, 1u << S0 | 1u << w, 1, first_ax, 0);
    for (int cf = 0; cf < 2; cf++) {
        for (int x = 0; x < 25; x++) for (int y = 0; y < 25; y++) if (SH[cf][x][y]) {
            printf("S %d %d %d %d %llu", cf, x, y, 24 - x - y, SH[cf][x][y]);
            for (int r = 0; r < 80; r++) if (RT[cf][x][y][r]) printf(" %d:%llu", r, RT[cf][x][y][r]);
            printf("\n");
        }
        printf("SEAM %d %llu %llu\n", cf, SEAM[cf][0], SEAM[cf][1]);
    }
    return 0;
}
