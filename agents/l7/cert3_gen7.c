// L2 certificate generator v2: hitting-set search tree for "no D, |D| <= N-1, kills all C_L in G([n])",
// restricted to D that are down-closed for  y < x, y | x^6  (a WLOG proved in Lean, Erdos883/TreeCert2.lean).
// Semantics (must match Lean goT2): node (b, D, K) with cycle c avoiding D; for x in c (cycle order) with x notin K:
//   New = ({x} u pred(x)) \ D; if New meets K_cur or |New| > b: no subtree; else child (b-|New|, D u New, K_cur);
//   then K_cur += x.
// usage: cert_gen2 n m [cap]   (prints preorder cycles to stdout if EMIT is set; stats to stderr)
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
typedef unsigned long long u64x;
typedef unsigned __int128 u64;
static inline int ctz128(u64 x){ u64x lo=(u64x)x; return lo? __builtin_ctzll(lo) : 64+__builtin_ctzll((u64x)(x>>64)); }
static inline int pop128(u64 x){ return __builtin_popcountll((u64x)x)+__builtin_popcountll((u64x)(x>>64)); }
static int n, L; static u64 adj[129], P[129];
static u64x nodes; static long CAP = 100, steps, LIM; static int emit; static int ROT; static int WGT;
static int path[128], best[128], J;
static u64 gD, gK; static int gb;
static int gcd(int a, int b) { while (b) { int t = a % b; a = b; b = t; } return a; }
#define BIT(x) (((u64)1) << (x))
// cost of vertex v at current node: 1 if branching on it gives a live subtree
static int isfree(int v) {
  if (gK & BIT(v)) return 0;
  u64 nw = (BIT(v) | P[v]) & ~gD;
  if (nw & gK) return 0;
  if (pop128(nw) > gb) return 0;
  return 1;
}
static int fr[129];
static u64 UM; // units (coprime to 6): every odd cycle of G([1,n]) contains one
static u64 Rm[128];
// Rm[j] = vertices of G = allowed | {s} with a walk of exactly j edges to s inside G (necessary condition)
static void mkR(int s, u64 allowed) {
  u64 G = allowed | BIT(s); Rm[0] = BIT(s);
  for (int j = 1; j <= L; j++) { u64 r = 0, g = G;
    while (g) { int v = ctz128(g); g &= g - 1; if (adj[v] & Rm[j - 1]) r |= BIT(v); }
    Rm[j] = r; }
}
static int SCORE; static double BASE = 2.0; static int ncand; static double bestsc;
// score of a cycle in a given branch order: sum over live branches of BASE^(child budget)
static double score1(const int *t) {
  u64 Kc = gK; double sc = 0;
  for (int i = 0; i < L; i++) { int x = t[i]; if (Kc & BIT(x)) continue;
    u64 nw = (BIT(x) | P[x]) & ~gD; int p = pop128(nw);
    if (!(nw & Kc) && p <= gb) sc += pow(BASE, gb - p);
    Kc |= BIT(x); }
  return sc;
}
static double scorebest(const int *c, int *out) {
  double bs = 1e300;
  for (int dir = 0; dir < 2; dir++) for (int r = 0; r < L; r++) {
    int t[128]; for (int i = 0; i < L; i++) t[i] = dir ? c[(r - i + L) % L] : c[(r + i) % L];
    double sc = score1(t); if (sc < bs) { bs = sc; memcpy(out, t, sizeof(int) * L); } }
  return bs;
}
static int dfs(int s, int v, int len, u64 allowed, int cost) {
  if (++steps > LIM) return 0;
  if (len == L) { if ((adj[v] >> s) & 1) {
      if (!SCORE) { memcpy(best, path, sizeof(int) * L); return 1; }
      int t[128]; double sc = scorebest(path, t);
      if (sc < bestsc) { bestsc = sc; memcpy(best, t, sizeof(int) * L); }
      return ++ncand >= SCORE; }
    return 0; }
  u64 c = adj[v] & allowed & Rm[L - len];
  while (c) { int w = ctz128(c); c &= c - 1; int nc = cost + fr[w];
    if (nc > J) continue;
    path[len] = w;
    if (dfs(s, w, len + 1, allowed & ~BIT(w), nc)) return 1; }
  return 0;
}
static int SLACK;
static int findcycle(u64 alive) {
  int Jmax = L; int Jfirst = -1;
  for (int v = 1; v <= n; v++) fr[v] = (alive >> v & 1) ? isfree(v) : 0;
  if (WGT) { // weighted cost: a free vertex whose deletion is cheap (small New) costs more
    for (int v = 1; v <= n; v++) if (fr[v]) fr[v] = 1 + (gb - pop128((BIT(v) | P[v]) & ~gD)) / WGT;
    Jmax = L * (1 + gb / WGT);
  }
  ncand = 0; bestsc = 1e300;
  for (J = 0; J <= Jmax; J++) {
    steps = 0; LIM = (J == Jmax) ? (1L << 62) : CAP;
    u64 rem = alive;
    rem &= UM;
    while (rem) { int s = ctz128(rem); rem &= rem - 1;
      if (fr[s] > J) continue;
      u64 allowed = alive & ~(UM & ((BIT(s) << 1) - 1));
      path[0] = s; mkR(s, allowed);
      if (dfs(s, s, 1, allowed, fr[s])) return 1; }
    if (ncand > 0 && J >= Jfirst + SLACK) return 1;
    if (ncand > 0 && Jfirst < 0) Jfirst = J;
  }
  return ncand > 0;
}
static u64 full; static int PACK; static u64x packleaves;
static int packcyc[64][64];
// try to find b+1 cycles avoiding D whose free parts are pairwise disjoint; free vertices used are
// forbidden for later cycles. Uses capped search only (failure just means "branch normally").
static int trypack(int b, u64 D) {
  u64 used = 0; int cnt = 0;
  while (cnt <= b) {
    u64 alive = full & ~D & ~used;
    for (int v = 1; v <= n; v++) fr[v] = (alive >> v & 1) ? isfree(v) : 0;
    int ok = 0;
    for (J = 0; J <= L && !ok; J++) {
      steps = 0; LIM = PACK;
      u64 rem = alive;
      rem &= UM;
      while (rem && !ok) { int s0 = ctz128(rem); rem &= rem - 1;
        if (fr[s0] > J) continue;
        u64 allowed = alive & ~(UM & ((BIT(s0) << 1) - 1));
        path[0] = s0; mkR(s0, allowed);
        if (dfs(s0, s0, 1, allowed, fr[s0])) ok = 1; }
    }
    if (!ok) return 0;
    memcpy(packcyc[cnt], best, sizeof(int) * L);
    for (int i = 0; i < L; i++) if (fr[best[i]]) used |= BIT(best[i]);
    cnt++;
  }
  return 1;
}
static int solve(int b, u64 D, u64 K) { // returns 1 if killable
  nodes++;
  gD = D; gK = K; gb = b;
  if (PACK && b > 0 && trypack(b, D)) {
    packleaves++;
    if (emit) { printf("P\n"); for (int j = 0; j <= b; j++) { for (int i = 0; i < L; i++) printf("%d ", packcyc[j][i]); putchar('\n'); } }
    return 0;
  }
  gD = D; gK = K; gb = b;
  if (!findcycle(full & ~D)) return 1;
  int c[128]; memcpy(c, best, sizeof(int) * L);
  if (ROT && !SCORE) { // choose a rotation/reflection of the cycle (branch order) by a heuristic score
    int bestc[128]; long bs = -(1L << 60);
    for (int dir = 0; dir < 2; dir++) for (int r = 0; r < L; r++) {
      int t[128]; for (int i = 0; i < L; i++) t[i] = dir ? c[(r - i + L) % L] : c[(r + i) % L];
      long sc = 0; int pos = 0;
      for (int i = 0; i < L; i++) { int x = t[i]; if (!isfree(x)) continue;
        int w = b - pop128((BIT(x) | P[x]) & ~D); pos++;
        sc += (ROT == 1 ? 1 : -1) * (long)pos * w; }
      if (sc > bs) { bs = sc; memcpy(bestc, t, sizeof(int) * L); } }
    memcpy(c, bestc, sizeof(int) * L);
  }
  if (emit) { for (int i = 0; i < L; i++) printf("%d ", c[i]); putchar('\n'); }
  u64 Kc = K;
  for (int i = 0; i < L; i++) { int x = c[i];
    if (Kc & BIT(x)) continue;
    u64 nw = (BIT(x) | P[x]) & ~D;
    if (!(nw & Kc) && pop128(nw) <= b) {
      if (solve(b - pop128(nw), D | nw, Kc)) return 1;
    }
    Kc |= BIT(x); }
  return 0;
}
int main(int argc, char **argv) {
  n = atoi(argv[1]); int m = atoi(argv[2]); if (argc > 3) CAP = atol(argv[3]);
  emit = getenv("EMIT") != 0; if (getenv("SCORE")) SCORE = atoi(getenv("SCORE")); if (getenv("BASE")) BASE = atof(getenv("BASE")); if (getenv("SLACK")) SLACK = atoi(getenv("SLACK")); if (getenv("ROT")) ROT = atoi(getenv("ROT")); if (getenv("PACK")) PACK = atol(getenv("PACK")); if (getenv("WGT")) WGT = atoi(getenv("WGT")); int prec2 = getenv("PREC2") != 0; L = 2 * m + 1;
  int N = 0; for (int x = 1; x <= n; x++) if (gcd(x, 6) == 1) N++;
  full = 0; for (int x = 1; x <= n; x++) full |= BIT(x);
  UM = 0; for (int x = 1; x <= n; x++) if (gcd(x, 6) == 1) UM |= BIT(x);
  if (L % 2 == 0) { fprintf(stderr, "odd L only\n"); return 2; }
  for (int a = 1; a <= n; a++) { adj[a] = 0; P[a] = 0;
    for (int b = 1; b <= n; b++) if (a != b && gcd(a, b) == 1) adj[a] |= BIT(b);
    u64x a6 = 1; for (int t = 0; t < 6; t++) a6 *= a;
    for (int y = 1; y <= n; y++) { u64x y6 = 1; for (int t = 0; t < 6; t++) y6 *= y;
      if (y != a && a6 % y == 0 && (prec2 ? (y6 % a != 0 || y < a) : y < a)) P[a] |= BIT(y); } }
  if (getenv("DOM")) { // generalized domination: y dominates x iff N(x)\{y} subset N(y); orient by psi = 64*ncop + z
    int nc[129]; for (int z = 1; z <= n; z++) { nc[z] = 0; for (int a = 1; a <= n; a++) if (gcd(a, z) != 1) nc[z]++; }
    for (int x = 1; x <= n; x++) { P[x] = 0;
      for (int y = 1; y <= n; y++) { if (y == x) continue;
        if ((adj[x] & ~BIT(y) & ~adj[y]) != 0) continue;
        if (64 * nc[y] + y < 64 * nc[x] + x) P[x] |= BIT(y); } }
    // check transitivity
    int bad = 0; for (int x = 1; x <= n; x++) for (int y = 1; y <= n; y++) if (P[x] >> y & 1) if (P[y] & ~P[x]) bad++;
    fprintf(stderr, "DOM: nontransitive pairs=%d\n", bad);
    if (getenv("PDUMP")) for (int x = 1; x <= n; x++) { fprintf(stderr, "%d:", x); for (int y = 1; y <= n; y++) if (P[x] >> y & 1) fprintf(stderr, " %d", y); fprintf(stderr, "\n"); }
  }
  if (getenv("BUD")) N = atoi(getenv("BUD")) + 1;
  int r = solve(N - 1, 0, 0);
  fprintf(stderr, "n=%d m=%d bud=%d: %s nodes=%llu packleaves=%llu\n", n, m, N - 1, r ? "KILLABLE" : "none", nodes, packleaves);
  return r;
}
