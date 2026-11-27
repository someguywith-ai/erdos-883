# U3: Cell Lemma re-derived independently
(Transcribed by the lead from U3's hand-back; U3's own write was refused.)

Bottom line: the Cell Lemma is valid; S2/P1's constant C0=6 is conservative. n0 = 81,578 stands. At n0 the worst gap rises from 5.056 to 10.056 demands under U3's allowance; 81,577 still fails (-2.694).

## Theorem
Setting: window [lo, lo+l] cut into M cells of width w=l/M; cell value c_a = g(aw), g = model quantile (CRT atom included). Real window holds N sorted values z_1<=...<=z_N with
(H1) z_r >= g(l - (N-r)/q) (top-anchored);
(H0) w q >= 1, i.e. l q >= M (= P1's "N>=M");
(H2) 2 <= N <= floor(l q)+1.
Lambda = option's LB function, nondecreasing in the pair product. Real path has model shape: (B) bridge [u*]+IL(z_1..z_{N-1})+[z_N]; (F) full T-block either orientation or UU t=0 bridge; (L) bulk interleave only.
Claim: for every threshold v,
  #{real pairs with LB <= v} < q Mass(v) + q D + RUNS(v) + E,
with D = 2w for (B), w for (F),(L) (summed over windows = S2's (2nb+t)/M, nb/M for UU t=0, (j+t)/M bulk), E = 1 explicit, 2 bulk (S2 uses C0=6). Certified condition = P1's G_pv with C0=E.

## Proof (6 steps)
0. Reduce to worst real list: counts fall when real values rise => equality in (H1); Interleave(b) and last-element lemma => N = floor(lq)+1, bottom position s_1 in [0,1/q).
1. Index pairs: real pair m = (x_{ceil(m/2)}, x_{L-floor(m/2)}); chains = odd/even m; model counterparts A_a=(c_a,c_{K-1-a}), B_a=(c_a,c_{K-2-a}).
2. Domination: low+high positions of each real pair sum >= l - 2/q; with (H0) cell-index sums >= K-1 (chain 0), K-2 (chain 1); each real pair dominates the model pair in its chain with the same low cell.
3. Per-run count: within a maximal run of selected cells, <= ceil(|run| w q) < |run| w q + 1 low elements; summed => RUNS(v).
4. Interleave middle (real pairs whose low cell has no model counterpart): <= (L-1)-(K-1)wq+2 s_1 q, < 2wq for (B), < wq+1 for (F),(L); counted in full at every v => D and E.
5. End pairs dominated by model end pairs (weight u, one demand); needs (H0).
6. Sum steps 3-5; real count integer. QED.

## Comparison
D and RUNS terms identical to S2's. S2's proof correct; unstated point: rank-equal-cell hypothesis y_i >= v_{c(i)} needs N <= lq (harmless: strategy can drop lowest elements). P1's N>=M needed (= H0). Per-class rounding, bridge interior cells, interleave middle, odd lengths all inside D+RUNS+E; pad/defect demands are explicit weight-u items; tight-option extras are in RES, not the lemma; T class slightly < q leaves 8/3 slack under 4-element rank shift. RUNS computed exactly per (box,option,v) by p1core; "RUNS<=14" is a measurement, not used. (H2) is a strategy/box-cover obligation; fails only for 0<j<3/q, never produced by the grid.

## Numerics
Integer simulator on P1's model: n in {81,578, 100,000, 200,000} x M in {200,400,800} x 30 boxes incl. binding (3/5,0,19/20); worst (H1) lists at N*, N*-1, N*-7, random upward perturbations, true sieve values: 6,366 checks, 0 violations; max(count - q(Mass+D) - RUNS) = -2 (binding box -4.3..-4.7); sieve values satisfied (H1) always; dropping D gives up to +322. Abstract lemma with arbitrary g (random step functions + hill-climbing): ~2,800 instances, 0 violations, worst -1 vs E=1; dropping D gives +12.

## n0 (p1core exact, critical boxes, C0 = 1 explicit / 2 bulk)
| n | model | gap C0=6 | gap U3 |
| 81,578 | explicit | 5.056 | 10.056 |
| 81,578 | bulk | 19.80 | 23.80 |
| 81,577 | explicit | -7.694 | -2.694 (fails) |
Files: u3sim.py, u3lemma.py, u3lemma2.py, u3n0.py, out_*.
