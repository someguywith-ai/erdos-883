# P2 report: proof-grade finite-n criterion C(n)

(Transcribed by the lead from P2's hand-back, because P2's own write was refused. Code and raw outputs are in this folder: crit.c, crit_prod_src.c, validate.py, analyze.py, out/. Audited by Q1: see docs/STATE.md Update 25.)

## 0. Result

C(n) passes for every n in [6, 140316], with 0 failures.

- Mode E (exact pool counts): every n in [6, 3000].
- Mode P (product bounds): every n in [3001, 140316].
- Mode P alone fails only at n in {6-19, 25, 26, 35-39, 41-45} and {77-87, 90, 91, 92, 96, 97}. All of these pass in mode E.

Logical status by n-range (pending independent audit):

| n range | Status | Basis |
|---|---|---|
| n <= 5 | vacuous | floor(n/6) = 0 |
| 6-53 | proved twice | exhaustive hitting-set search (R3/R7, audited by S4) and C(n) mode E |
| 54-3000 | C(n), mode E | mode P also passes for n >= 98 |
| 3001-82557 | C(n), mode P | asymptotic certificate does not apply |
| 82558-140316 | C(n), mode P | also covered by the asymptotic certificate |
| >= 140317 | asymptotic certificate only | n0 = 81,578 (P1) |

Build and run: `gcc -O2 -march=native -o crit crit.c -lm`, then `TMW=64 ./crit E|P nlo nhi [verbose] [maxfail]`. With verbose=1 each leaf box is printed as `BOXD Dlo Dhi rlo rhi mlo mhi shape j t family n1 n2`.

## 1. The criterion C(n)

**Classes.** U = units (|U| = N), T = {3 mod 6} (|T| = NT), E = {2, 4 mod 6} (|E| = NE), S = {0 mod 6}. Mq = floor(n/6).

**Ranks.** U and T are each totally ordered by the key (rho_float(x), x). Rank 1 is the smallest. In mode E any total order is valid.

**Pool bounds** (each nondecreasing in both rank arguments).

Mode E:

- LEv(a,b) = min over distinct units u, u' with rank(u) >= a and rank(u') >= b of #{even x <= n : gcd(x, u u') = 1}.
- LT(a,b) = the same with x in T.
- LTT(a,b) = min over distinct tau, tau' in T (ranks >= a, b) of #{x in E coprime to tau tau'}.
- LTU(a,b) = min over tau in T (rank >= a) and u in U (rank >= b) of #{x in E coprime to tau u}.
- All are computed exactly by inclusion-exclusion plus 2D suffix minima.

Mode P (rho_a is the rho of the rank-a element, W2 = W2(n)):

- LEv = ceil( (n/2) rho_a rho_b - 2^(W2-1) - 1e-7 )
- LT = ceil( (n/6) rho_a rho_b - 2^(W2-1) - 1e-7 )
- LTT and LTU = ceil( (n/3) rho rho' - (2/3) 2^W2 - 1e-7 )

**Defect-partner thresholds.**

- X(k,r), a T-rank.
  - Mode E: the minimum, over units u of rank >= k, of the (r+1)-th largest T-rank coprime to u; 0 if no such element.
  - Mode P: ceil( (n/6) rho_k - 2^(W(n)-1) ) - r.
- Y(k), a U-rank.
  - Mode E: the minimum over units u of rank R >= k of max{ y <= R : (y-1) + #{v : y <= rank(v) < R, gcd(v,u) > 1} <= k-2 }.
  - Mode P: k - 1 - ( N - ceil( (n/3) rho_k - 2^W(n) ) ).

**Interleave.** For an ascending list x_1..x_L, IL(x) = (x_L, x_1, x_{L-1}, x_2, ...). Its last entry is x_{ceil(L/2)}.

**Model list M(shape, j, t; k0, r1, D1).** All entries are in rank terms. Write DE = min(D1, NE) and link(a,b) = max(0, LEv(a,b) - D1) + max(0, LT(a,b) - r1 - t).

- TU (needs X(k0, r1) >= 1 and 1 <= t <= NT - r1):
  - bridge chain b = IL(k0-j+1 .. k0);
  - block chain c = (X, IL(NT-r1-t+1 .. NT-r1-1));
  - demands: j-1 links on b, t-1 entries LTT(c_p, c_{p+1}) - DE, and the pad LTU(c_last, b_last) - DE.
- UU (needs j >= 2 and Y >= 1):
  - bridge chain b = IL(k0-j+1 .. k0-2, k0);
  - block chain c = IL(NT-r1-t+1 .. NT-r1);
  - demands: j-2 links on b, LTU(c_1, Y) - DE, t-1 LTT entries on c, and the pad.
- UU0 (t = 0, j = m+1): the chain (IL(k0-j+1 .. k0-2, k0), Y) with j-1 links, T-penalty r1.

Each model list has exactly m entries. It is **good** if its sorted entries satisfy lambda_(i) >= i.

**Boxes.** A box is [D0, D1] x [r0, r1] x [m0, m1] with k0 = D0 + r0 + 1. It passes if some option in one of three families gives a good list.

- Family A (j fixed, t varies): evaluate the model at t = m1 + 1 - j. Requires j <= k0, t <= NT - r1, and the smallest t >= 1 (>= 2 for TU when m0 < m1).
- Family B (t fixed, j varies): evaluate at j = m1 + 1 - t. Requires j <= k0, the smallest j >= 1 for TU and >= 2 for UU/UU0.
- Family C (single m; at the actual r, j = j0 + (r - r0) and t = t0 - (r - r0); w = r1 - r0): links on IL(b+1 .. b+j0) with T-penalty r0 + t0, where b = k0 - j0 (for UU, IL(b+1 .. b+j0-2, k0)); then the block (X or Y followed by IL(a+1 .. a+L)), where a = NT - r0 - t0 and L = t0 - w - 1 for TU, L = t0 - w for UU, with L >= 1; then the pad; then w copies of lambda_x = min( link(b+c, b+c+1), LTT(a+c', a+c'+1) - DE ), with c = max(1, floor(length of bridge list / 2)) and c' = max(1, floor(L/2)), indices clamped downward.

**C(n)** holds when the program's adaptive cover of R(n) = {(D, r, m) : D + r + 1 <= N, r <= NT, 1 <= m <= Mq} consists entirely of passing boxes. A single failing point is retried with every admissible j before it is recorded as a failure.

Speed-ups that do not affect soundness: coarse grouping (each chain is cut into 8 groups per pair type and every demand in a group takes the group's minimum bound; this only lowers entries), and a histogram Hall test.

## 2. Theorem: C(n) implies the statement at n

1. **Reduction** (monotonicity). Assume |A| = f(n) + 1. Then (D, r, m) lies in R(n), with D_E <= min(D, NE).
2. **Strategy.**
   - u* is the highest-rank element of U_A.
   - TU: bridges are the top j of U_A, in IL order with u* first. tau_def is the highest-rank element of T_A coprime to u*. The free block is the top t-1 of T_A minus {tau_def}.
   - UU: u' is the highest-rank element of U_A minus {u*} coprime to u*. The free bridges are the top j-2 of U_A minus {u*, u'}, in IL(free + u*) order. The block is the top t of T_A.
3. **Rank domination** (R1 Domination (i)-(ii), in exact rank form). In any k-subset of ranks, the i-th largest element has rank >= k - i + 1. So rank(u*) >= k >= k0, and every chain position has actual rank at least the model rank.
4. **Forced vertices** (R2 Lemma X). tau_def has rank >= X(k0, r1): at most r <= r1 of the coprime T elements are deleted. u' exists with rank >= y whenever (y-1) + #(non-coprime units in [y, R)) <= k - 2.
5. **Pool bounds.** The candidate set has size at least the class count minus deletions minus the block. The E-union-S pool and the T-minus-block pool are disjoint, so their bounds add.
6. **Position-wise domination.** The actual entry at each position is at least the model entry, because all bounds are monotone in rank.
7. **m-ranges** (Lemma 3.5(b) plus the last-element lemma). If y_i >= x_{s+i} with s = L - L', then the IL pairs of y dominate an injected sub-list of the IL pairs of x; H1(y) >= H1(x); and last(y) = y_{ceil(L'/2)} >= x_{ceil(L/2)} = last(x), since s + ceil(L'/2) = L - floor(L'/2) >= ceil(L/2).
8. **Family C** (Lemma D). j <= k and t <= NT - r hold automatically, and r + t = r0 + t0 is constant across the box. Bridges and block have fixed bottoms: bridge ranks >= b + i and block ranks >= a + i. The pairs that the length-J0 model also has dominate it. The remaining J - J0 pairs have both sockets at ranks >= b+c and b+c+1, so each is at least lambda_x. Hence the actual list dominates the model list plus w copies of lambda_x.
9. **Conclusion** (Lemma G, Lemma 3.3(a),(b)). An SDR exists, and cycle assembly gives C_{2m+1}. QED.

Because every bound depends only on ranks, the rho-only requirement of the Domination lemma is met automatically.

## 3. Floating point

- Mode E is integer-only; floating point only fixes the order.
- Mode P: each rho is a product of at most 7 doubles. With n <= 1.5e5 the error is below 1e-8, and ordering ties within 1e-15 are harmless; the 1e-7 margin covers both.
- W(n) and W2(n) are computed by exact search; restricting to the first 20 primes loses nothing (exchange argument).

## 4. Validation

validate.py (independent Python) samples adversarial sets A and checks defect-partner ranks, position-wise candidate counts against the model, the sorted Lemma G condition, a real SDR, and the assembled cycle. 0 violations in about 140,000 samples (mode P n = 54-1500; mode E n = 54-150).

Negative controls (deliberately broken builds): deletion penalty halved (15 flags); block ranks at r_lo instead of r_hi (2,169 flags); family-C extras inflated (2,415 flags). On [6, 53] the criterion agrees with R7's exhaustive search.

## 5. Caveats

- One C implementation (audited by Q1, who wrote an independent checker; no discrepancies).
- Lemma D and the last-element lemma are new.
- Family C is purely a speed-up for the strip region (D near 0, m near NT).
- Mode E covers only n <= 3000, because its tables are O(N^2).
- Mode P's slack at n = 77-97 is thin.
- Above 140316 the theorem rests on the asymptotic certificate and its hypotheses.
