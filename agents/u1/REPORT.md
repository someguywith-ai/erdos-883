# U1 audit of O3's strip theorem (Part A)
(Transcribed by the lead from U1's hand-back; U1's own write was refused.)

Verdict: CONFIRMED, given inherited inputs (CRT C=799, Lemma C, pool-count Lemma 1.6, Part B for n>=P7). Every step re-derived; own exact code (from the proof text, not strip_o3.py) reproduces every number. Scripts/outputs in this folder.

| Claim | Result | Verdict |
|---|---|---|
| 19 strip boxes, D<=q/20-1 | reproduced; P1 skips exactly these 19 | CONFIRMED |
| margin 863/3025 at 82,558 | same; also 2039/9625 (46,440), 22527/71500 (140,317, offset 2g), 8867/26125 (355,617) | CONFIRMED |
| slack at 82,558 / 81,578 | 1924.43 / 1887.63 demands; defect slack 0.14308 / 0.14291 | CONFIRMED |
| least n 46,440 | passes by 0.0042; 46,439 fails by 0.0211 | CONFIRMED-with-caveat (F1, F4) |
| one check at n0 covers all larger n | exact runs at 19 n from 81,578 to 1e9 both sides of every breakpoint; slack never below 81,578 value | CONFIRMED |
| four fixes to R5 | re-derived, correct | CONFIRMED |
| no gap strip/bulk/small-kappa | off-diagonal points fall in P1-certified boxes | CONFIRMED |
| real-A cycles | 21,704 instances n=54..3000 (r=k-1 or D<q/20; m=q,k-1,k,smaller): 0 failures; 30/30 corrupted cycles rejected | CONFIRMED (evidence) |

Flaws (all minor):
F1: Lemma A.2 "only one factor jumps at each breakpoint" false when two jump points sum to window size W; fix adds <=452 to the 906 discretisation term; no such pair at any n checked; 452 << 1,888 slack; n0 unaffected.
F2: "kappa_T<=1" fails at edge case k=q; cap kappa_T at 1; no numerical effect.
F3: a few integer points lie in no box (kappa just above 2, or rho_T just above 1), on the bulk side; harmless by direct argument; manuscript should say so.
F4: least-n figure has 0.004 demands of slack, convention-dependent; does not affect n0.
Real-A tests are weak stress (real slack >=6,486 / 11,686 vs model ~0 / 1,888 at 46,440 / 81,578).
