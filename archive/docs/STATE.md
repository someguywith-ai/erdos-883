# STATE (updated 2026-11-23)
> **CURRENT (Update 55+): Lean n ≤ 4800 (all m), m=1 all n; hand proof n ≥ 4801 (M1 [4801,81578], P1/L14+M3 n ≥ 81578), audited V4/V5. Full manuscript: docs/erdos883_full.pdf. Lines below are historical.**
> CURRENT n0 = 81,578 (P1, exact, M=400, 5-demand gap; earlier: 82,558 S2 M=200 thin; 140,317 R6 — see Updates 11,16,20,22). The 355,617 figure in the original dossier text below is SUPERSEDED (its (10/3)C and +9 terms were underived).

## Claim under test
Main theorem (conditional on items below): for all n >= 6 (finite criterion C(n) for n<=140,316 + asymptotic certificate n0=81,578 for n>=81,578; originally 355,617) -- CONDITIONAL, see manuscript Sec. 15 and |A| > f(n), G(A) contains every odd cycle C_{2m+1}, 1<=m<=floor(n/6).
Parameters: q=n/6, rho(x)=prod_{p|x,p>=5}(1-1/p), P0=31, eta=0.10, eps_tail<=4.64e-6, CRT constant C=799 (reproduced: src/crt_all.py).

## Status of inherited components
| Item | Status | Caveat |
|---|---|---|
| Theorem 1 (k=1, 5-lemma) | proved by hand + checked m<3000 | |
| Lemma 2 length identity |C|=2t+2j-eTU-eUU (earlier text had a typo; T4 verified by brute force) | proved by hand | |
| Lemma G sorted Hall | elementary | |
| Shift Lemma, Domination | argued by hand | need independent re-proof |
| Theorem R (Rankin) | proof sketch + float numerics | need interval arithmetic (T2b) |
| CRT cumulative bound C=799 | machine (integer) | OK |
| P-Bulk (0.0624q margin) | float machine check | need exact rational (T2a) |
| P-Defect (0.143q) | float machine check | U-U T-segment pads not checked (T1); exact (T2a) |
| n < n0 | only n<=48 exhaustive | finite-n sweep (T3) |
| Statement fidelity | UNVERIFIED | does the theorem match actual Erdős #883 text & literature status? (T4) |

## Task board
- T1 defect U-U pads  -> agents/t1
- T2a exact rational bulk+defect -> agents/t2a
- T2b interval-arith Rankin / tail -> agents/t2b
- T3 finite-n sweep, find n1 -> agents/t3
- T4 red-team audit + literature/status check -> agents/t4

## Rules
1. No claim of "proved" without a reproducible script + output in results/.
2. Report failures faithfully; a failing box is a finding, not something to patch silently.
3. Floating point results are evidence only. Proof-grade = Fraction / integer / mpmath.iv.

## Update 1 (T1, T2a, T2b reported)
- T2a: exact-rational bulk 3557/57000=0.062404 OK; strip 0.35444 OK; defect min LB = exactly 1/7 (dossier ">=0.1429" was float rounding). 0 failing.
- T2b (mpmath.iv): eps_tail(31,.10)<=4.6323e-6, (43,.08)<=1.4950e-6, f(1/2)<=1.4513e-6 stand (slack <0.5%, alpha-sensitive). f(d)<=d/10 on (0,1/2] now repaired via fixed alpha=70.
- T1: U-U pads (2*y*rt-dE, 2*rt*r3-dE) positive wherever t>=1 forced; Hall margin unchanged with 2 extra demands.
  BUT: "0 failing across whole grid" is FALSE literally: 41 boxes (P0=31) fail the pad check, all kappa_lo>=1.6 (dE~2). Needs a hand argument that t=0 is feasible there (U-U defect with t=0, no pads).
  MODEL HOLES (open, need proofs): (H1) marg() T-block window is [1-rh-t,1-rh] (heaviest end), not "lightest surviving T" as stated; literal lightest variant FAILS bulk (5 boxes P0=31, worst -0.0598 at (0.95,0,0.95)). (H2) defect.py rho*=Q_U(kappa) assumes lightest units already dropped; with Q_U(0) 359 boxes fail. (H3) swap argument needed to place defect endpoints in fixed windows.
  => Defect-edge placement + window choice is the weakest part of the proof so far.

## Update 2 (T4 red-team/literature)
- Literature: Q1 of #883 (coprime graph, T(n)=floor(n/2)+floor(n/3)-floor(n/6), all odd cycles of length <= n/3+1 i.e. m<=n/6) appears OPEN on erdosproblems.com (page not fetchable from sandbox; second-hand). Erdős–Sárközy 1997 proved length<=cn. Our claim = Q1 exactly. Unrefereed full-solution claims exist (creelie/erdos-sar Lean+Zenodo; wizardscurtain/erdos-883-ordered-weight-proof; JSP PRs #451,#4972,#5021) — NOT verified by us. Our only differentiator: explicit n0.
- Fixed our errors: README graph is COPRIME (gcd=1); Lemma 2 is |C|=2t+2j-eTU-eUU.
- Passed: f(n)=T(n) by ILP n<=60; rho(ab)>=rho(a)rho(b) safe direction; Shift/Lemma G/domination 0 failures in 20k random cases each; explicit cycle construction ~1400 adversarial cases n<=2000, 0 failures.
- Weaknesses ranked: overlap w/ other claims; n<n0 unverified; float arithmetic (now addressed by T2a/T2b); tail(rho<1/2)+strip only prose; bulk omits one pad pair.

## Update 3 (T5 sanity check of T1/T2a/T2b/T4)
- All audited numbers reproduce; nothing refuted. 3 CONFIRMED, 12 CONFIRMED-with-caveat, 1 re-run only (T2a strip/defect not re-implemented).
- T2a bulk: independent Fraction implementation matched on 201 boxes, 0 mismatches.
- T2b: independent mp.dps=50 gives 4.6319e-6 / 1.4948e-6 / 1.4512e-6 (match). Tail slack only 0.2-0.3%, alpha-sensitive. Brute-force check of rho<=1/2 tail is vacuous below n=37,182,145.
- T1: t=0 argument for kappa_lo>=1.6 holds numerically (margin >=0.185 on 3200 boxes). H1 = docstring/justification mismatch; H2 (defect vertex placement) and H3 (T-block placement) remain the REAL open risk.
- n0: formula reconstructs as margin*q > (10/3)C + 4^W + 9 + 3.5e-5 q, C=799, W(355617)=5. With margin rounded to 0.0624 -> exactly 355,617; unrounded margin 0.062404 -> 355,597. (Rounding was in the right direction? margin 0.0624 < 0.062404 so conservative: OK.)
- #883 listed open in teorth problems.yaml (to 2026-06-30). erdosproblems.com unreachable from sandbox.

## Update 4 (T3 finite-n sweep)
- 7,852 sampled n in [12,355,620]: only failure n=13. Exhaustive brute force n=6..41: 0 failures (n=42..47 not done). So below n0 the evidence is: n<=41 PROVED by exhaustion; 42..355,620 sampled (all n<3000 covered), not proved.
- WARNING (T3): rho-ordered adversary is NOT true worst case (hill-climb lowered slack). This undercuts Domination Lemma L5 as used in the bulk script -> top proof-level risk. T-link usage essential. U-U partner must be searched over all U.

## Update 5 (T5 audit of T3)  -- CORRECTS the Update 4 warning
- 30 sampled n re-run: reproduce exactly (n=13 fails; pipeline's sufficient condition only, n=13 is truly fine by brute force). Use n1=48 (n=42..47 no brute-force coverage); "n1=14" only means no failure found on a sampled/coarse-k sweep.
- brute.c validated: counts match C(n,f+1) at n=12,20,30; checks all m<=q; negative control (|A|=f) finds counterexamples at n=20. Exhaustive evidence stops at n<=41. Independent DFS builder n=14..200: 698 cases, all found (not exhaustive).
- Domination: T3's hill-climb used EXACT gamma (non-monotone in rho), so it is not a counterexample to the bulk script's rho-only LB. T5 tested the rho-only bound at n=100,200 (18 (k,r) settings x 40 competing configs): none worse. Verdict: bulk adversary model sound (empirically, not proved).
- H1 = docstring bug (code and pipeline delete the heaviest T in the quantile window; docstring says "lightest"). H2/H3 unaffected, still open.
- Remaining gaps: written proofs of Domination for rho-only LB, H2, H3; whether T vertices may serve as bridge links (legitimacy); sampled coverage 42..355,617; n=42..47.

## Update 6 (R2: T-link legitimacy, H2, H3) -- awaiting T6 audit
- (A) T-links: cycle simple, length 2m+1 by direct count; candidates disjoint from block/tau_def; pool count |T|rho(a)rho(b)-2^w-r-t (T has mass q). lb_check: 16,500 pairs 0 violations; sim_cycles: 1,529 instances n=50..3000, ~40k T-links, 0 failures. T-links not needed at real n<=3000 but without them the asymptotic grid fails 406 boxes.
- (B) H2 NOT a gap (rho*=Q_U(kappa) is a rigorous lower bound for the best-rho unit; "lightest" = misnomer). H3 was a real but repairable gap: forced vertices (tau_def,u') and pad partners were outside the Hall list. Fix = rank-shift lemma + explicit-defect Hall check: P0=31 eta=.10 h=0.05: 0 failing, worst margin 0.0632 at (0.55,0,0.95); h=0.025: 0 failing, worst 0.1072; strip 0.3555.
- Residual: kappa<0.05 skipped (handled by hand sketch), discrete j/x/y grids, m<mu not re-proved. UNAUDITED until T6.

## Update 7 (R1: Domination Lemma) -- awaiting T6 audit
- Domination holds for the rho-only LB: 0 violations in ~21k exact-rho adversary comparisons (4 seeds, n=600..6000) + hill-climb + forced-endpoint tests. Directions: adversary U = k lowest-rho units; best deletion = highest-rho T, D_E max; strategy takes top-j of U and top-t of T_A (light=high rho); code windows match. Monotone removal = remove LOWEST-rho elements (removing highest does NOT preserve domination). Strategy may depend on all of A.
- Strip: 20 strip boxes closed with corrected Shift Lemma (needs extras >= s+c); min margin after shift 0.202.
- EXTRA HYPOTHESES: (1) v(x)<=rho(x) for used vertices: automatic for n<3.7e7; above that need companion lemma for rho<1/2 vertices (NOT proved). (2) forced defect endpoints add s=2 demands via Shift; defect.py must use worst available endpoint rho, not Q_U(kappa) (cf. R2 explicit-defect check). (3) The (10/3)C term in n0 had NO derivation in docs; R1 replaced it by Lemma C (placeholder mass eps_n=eps+C/(6q)). Bulk margin at q=59,270: 0.0613. n0 crossover ~1.7-1.8e5 (lead only; only bulk number changed, defect/strip not rerun) => the 355,617 figure is NOT yet re-derived.

## Update 8 (R5: tail + strip proofs) -- awaiting T6 audit
- FALSE in earlier sketches: "f(d)<=d/10 suffices" (need ~f<=d/36; certified f/d<=2.9e-6 suffices); "partner rho>=0.9" (medians 0.73-0.84); "D<n f(d)" should be D<2n f(d); "2n f(d) demands" should be 4n f(d) (3.5e-5 q = 24*1.4513e-6 q already uses the right count => n0 unaffected); delta_D>0 even when D=0.
- Valid tail route needs both: atom at rho=1/2 covers large-prime tail Z1 (true rho>=1/2); Z2 (rho<1/2) needs discard + tail proposition; Z2 empty for n<37,182,145. Tail proved for all n>=n0 with explicit delta_0(n), alpha=70. eps_tail does not enter n0/margin (margin 0.0624035 for any atom up to 1e-3).
- Shift Lemma proved+tested. Strip proved for D<=q/20, any k<=q, any m. Continuum margin 257/715=0.3594 (8867/26125 with CRT atoms); slack 0.2465q at n0.
- OPEN: (10/3)C CRT shift not justified when D large; absorbing CRT error into atoms is valid, float scan suggests n0~1.4e5 (UNCERTIFIED). The "+9" in n0 formula unexplained (+1 costs ~96 in n0). Combined with R1: n0=355,617 NOT re-derived; true n0 likely lower (1.4e5-1.8e5) but needs rigorous rerun.

## Update 9 (R3: exhaustive n=42..47) -- awaiting T6 audit
- n=42..47 exhaustive (m=1..7, 0 failures). With T3: n=6..47 exhaustively verified. Method: complement D with |D|<=N-1 (N=#units) leaving no C_{2m+1}; search branches on a found cycle (D must hit it); false twins (equal radical) collapse branching. m=7 nodes ~0.8-2M per n (naive ~1e12 at n=47). Validated vs n=36,41 (T3) and 120 random tests vs independent brute force.
- Caveat: m=7 control timed out; no-symmetry rerun at n=36 not done. NOTE: method is fast enough that it may extend well beyond n=47 -> could shrink the unverified range substantially.

## Update 10 (R4: coverage in n) -- awaiting T6 audit
- Pipeline run unchanged on EVERY n in [3000,15502] (12,503 consecutive), 0 failures, coarse k-grid (~30 pts). With T3: every n in [14,15502] passes on the grid (n=13 pipeline-only failure). n in [15503,355620]: only T3's 579 samples. Cost 0.3-0.8 s/n (<=20k), ~18 s/n near 355k (Python overhead) -> full sweep infeasible here.
- Lemma G slack: min over 854 sampled n is 3 (n=14, = threshold); slack_min/q >= 0.25 everywhere (n=74), ~0.5q at large n (n=355,620: 30,187 = 0.509q). No fragile n (<0.02q, <0.1q) in sample. Interval argument inequality written, NOT proved.
- Large slack (0.5q) at big n makes an analytic all-n argument plausible: pipeline slack >> any O(2^w) perturbation. Needs proof.

## Update 11 (R6: rigorous n0) -- awaiting T6 audit
- n0 = 140,317 (exact Fraction check, h=0.05 grid, e=4^W=1024): least n with (M-3.5e-5)q >= 4^W+16. Binding: box (kappa,rho_T,mu)=(0.7,0,0.95) UU option, exact margin 0.04450599 (bulk 0.0478, strip 0.307); 4^W term = 98% of requirement. margin(q) pointwise nondecreasing => unique crossover.
- Variants (exact): 95,001 with adaptive box refinement; 84,590 with e=2^W2(n)=256.
- Itemised: CRT C=799 enters as placeholder atom at rho=1/2 (Lemma C), independent of D; dossier's (10/3)C and "+9" dropped (reserve 16 instead); incl-excl loss <=2^w<=4^W, no accumulation over positions; tail 24*eps2*q only needed for n>=3.7e7; strip never binding (slack>=0.11q).
- CONDITIONAL on: kappa<0.05 hand regime (skipped by all scripts); R1/R2/R5 lemmas unaudited; cell-allowance sketch; Rankin constants (T2b, audited by T5).
- Gap now: 55 <= n < 140,317 (R7 pushing exhaustive search; grid-sample evidence covers [14,15502] densely).

## Update 12 (T6 audit of R1-R6; corrections to earlier updates)
Verdicts: n0=140,317 CONFIRMED (own Fractions; W=5; 1039.9985 fails at 140,316, 1040.0060 ok at 140,317). Binding box (0.7,0,0.95) margin 19094549531/429033259200 CONFIRMED bit-identical (checks implementation, not modelling). Whole-grid worst: 224 critical boxes re-checked, full 12,180-box sweep starved of CPU (CONFIRMED-with-caveat). Atoms 533/799 CONFIRMED (own sieve). R3 hitting-set n=42,44 CONFIRMED vs own naive C (min killing set = N); false-twin logic read sound, no no-symmetry rerun. R2 cert_explicit (0.0632 / 0.1072) CONFIRMED; rank-shift 100k random 0 violations. R1 Domination CONFIRMED (4000 cases); Shift Lemma (extras>=s+c) CONFIRMED 200k cases (OLD form extras>=s FAILS in 110k). R4 CONFIRMED-with-caveat ("~30 k-grid" is really 52-56 points/n). Dropping (10/3)C: no false step found (atom sits inside each box's Hall margin) but CONFIRMED-with-caveat. margin(q) monotone: numerical only (140 checks), proof is a sketch.
CORRECTIONS to STATE.md: (i) Update 8's "tail proved for all n>=n0" is too strong: N0.md s8.2 leaves the Z2 case (u* or tau_def with rho<1/2, n>=3.7e7) OPEN. (ii) Update 11's "Conditional on" must ALSO include: Z2 companion lemma; RES=16 reserve is a guess (+1 in RES moves n0 by ~135); monotonicity in q is a sketch; R5's strip theorem was stated for n>=355,617 and is transferred to 140,317 without re-proof. (iii) R7's verified range is NOT yet "n>=55": out_54.txt has m=1..8 only, m=9 missing.
Ranked remaining gaps: 1 kappa<0.05 regime skipped by every script; 2 n in [55,140316] only grid-sample evidence (dense for [14,15502], sparse above); 3 cell allowance, 13-pt j grid, box cover, RES=16 are sketches/guesses; 4 Z2 lemma for n>=3.7e7; 5 Rankin constants only re-run + independent mp (not re-derived by hand); 6 monotonicity in q numerical only; 7 statement/literature status second-hand; other unrefereed claims exist.

## Update 13 (R7: exhaustive search extended) -- not yet independently audited
- n=42..53: ALL m=1..floor(n/6) exhaustively "none" (no deletion set of size <=N-1 kills every C_{2m+1}). With T3 + R3: every n in [6,53] exhaustively verified. n=54: m=1..8 done, m=9 UNVERIFIED (>70 CPU-min, killed at time-box; est >2e8 nodes). n=55,56: m=1..8 none, m=9 killed. => exhaustive range is [6,53]; gap is now 54 <= n < 140,317.
- kill2.c ~75x faster than kill.c (cycle search from parent's J; step cap 3000->100). Per-n wall: n=47 11s, 48 134s, 51 212s, 52 444s, 53 401s.
- Validation: reproduces R3 n=42..47; agrees with brute.c n=12..30; 120/120 random vs brute2; symmetry-off agrees n=18,22,24; controls at budget N killable 74/74 for m<=6 (n=12..48). CAVEAT: m=7 controls n=42..45 timed out, so no control for m>=7 (verdicts "none" at m>=7 rest on code validated at smaller m).

## Update 14 (S4: independent audit of R3/R7 exhaustive search)
- R3 (n=42..47) CONFIRMED; R7 (n=42..53) CONFIRMED. Hitting-set argument re-derived: f=n-N; twin collapse = within-class automorphism with frozen-prefix branching; kill2's DFS returns only genuine cycles; "no cycle" only from uncapped J==L exhaustive pass, so CAP=100 changes cycle choice not the verdict (a missed cycle => false KILLABLE, visible, never a false "none").
- Own implementation hs.c: reproduces "none" for every n=12..53, every m<=floor(n/6). 450 random-universe tests vs own brute force agree (m<=7). Verdicts unchanged with symmetry off (n=18..26), CAP=0 (n=30..40), CAP=3 (n=42).
- m>=7 controls now exist: budget-N killable for m=7 (n=42..53), m=8 (n=48..53), m=9,10 (n=54..64); D=units gives explicit 2-colouring n=12..64.
- Caveats: controls are essentially the "all units" set; twin collapse validated w/o symmetry only to n=26; brute force only m<=7; n=54..56 partial not audited. => Exhaustive range [6,53] stands. Gap 54<=n<140,317.

## Update 15 (S1: small-kappa regime) -- awaiting audit
- Verdict: no real hole in 0<kappa<0.05. Dossier hand sketch was mis-scaled (Theorem R gives k<=1.4e-33 q at rho*=0.2, not 0.6 q rho*) and covered only defect existence+pad; the rho*<0.2 branch is vacuous below 37,182,145 (all vertices have rho>=0.513 there).
- Replacement strategy: j=max(1,m+1-|T_A|)<=r+1<=k bridges, t=m+1-j T-vertices; tau_def = any T-vertex coprime to u*; bridges arbitrary; NO T-links. Covers k=1 and small k with no separate Theorem 1/B step.
- Hall list: bridge+defect demands LB>=q/2-D-e, at most q/200+3+r of them; rest is T-only interleave list. Exact Fractions (smallk_cert.py): margin 26/55=0.4727 at n0 (needs 0.1209); holds for all n>=24,218. Same proof reaches kappa<0.3 at n0.
- n>=37,182,145 conditional on R5 tail machinery (unaudited); Lemma S7 closes R5 s4.1 gap for u* with rho<1/2.
- Numerics: 648 explicit adversarial cycles k=1..0.049q, n=1,000..400,000, 0 failures, all satisfy Lemma G.
- Caveats: inherited inputs used as stated by authors; q-monotonicity sketch-level. UNAUDITED.

## Update 16 (S2: modelling sketches -> proofs; corrected n0) -- awaiting audit
- n0: 140,317 -> 82,558 via same exact pipeline. Steps: R6 code with e=4^W reproduces 140,317 bit-identically; fixing only item 5 (e=2^W2) gives 84,590 (full exact 12,180-box run; same n0 for RES 8..32); adding item 1's exact cell allowance gives 82,558 (full exact run + scan to 84,640 no failure; n=82,557 fails). Plateau thin (gap 0.1 demand); RES=16 is the largest RES still passing at 82,558. CONSERVATIVE choice: 84,590 if the new allowance argument is not trusted.
- (1) Cell allowance: old 2/M was incomplete (missed per-class rounding runs and the M-1-cell bridge interior). Cell Lemma gives exact allowance (2nb+t)/M+(runs+6)/q; runs<=14 (binding box 8). 300-instance integer test + per-box checks at n=84,590/100k/150k.
- (2) j grid: no maximisation claim needed; every grid j is a valid strategy => sound (margin jagged in j, irrelevant).
- (3) Box cover: all monotonicities listed; covers edges (kappa=2, rho_T=1, mu=1); "m below j" resolved by sub-list argument with t_act>=1; 1,610 float evals 0 violations. 456 boxes squeezed to corner (j=kl, t=1-rh) motivate a new tight-option rule.
- (4) RES: enumerated sum = 3 (t-penalty 1, tight-option extras 2); kept 16. n0 is a thin step function of RES, not 135/unit (corrects T6's remark).
- (5) omega(g)<=W2(n)<=min(2W,W(n^2)); 4^W valid but loose; its jump at 85,085 forced 140,317. Exact W2 breakpoints: 33,649; 187,891; 1,113,959; 7,159,295.
- OPEN: R5 strip theorem transferred to lower n; Z2 lemma n>=3.7e7; n in [55,82,557] only sample evidence (+S3 results pending); small-kappa now handled by S1 (unaudited). NOTE: S2's 82,558 uses the 12,180-box grid, not S1's small-kappa extension — audit should confirm S1+S2 compose.

## Update 17 (S3: finite-n coverage) -- awaiting audit
- T3 pipeline (exact integers) passes at EVERY n in [15503,140316] (124,814 values, gap-free, none sampled), 0 failures. With R4/T3: every n in [14,140316] passes on the pipeline's grid. C port (pipe_k.c) reproduces T3's Python on 117 n (every field; all-j worst_margin on 2,506 n) and R4's 12,503 records; ~0.1 s/n at 140k.
- slack_min >= 1308 (threshold 3); slack_min/q in [0.4915,0.5125] (lowest at n~135.7-136k). No fragile n; slack changes <=6 between adjacent n.
- Exhaustive in n ONLY. k-grid (54-58 pts), r grid (7), m grid (7), j candidates (5) as in T3. Extra: all k at 8 n up to 30,000; ~3,000 k at 8 n up to 140,316: 0 failures (dense-k slack min within 0.2% of grid); dense (r,m) at 11 n: 0 failures; dense k + dense (r,m) at n=20000, 60001: 0 failures. NOT proved for all (k,r,m).
- Option B partial (B_interval.md): proved monotone coprime counts in n and a swap lemma tolerating a replaced entries when slack>=a; NOT proved: slack over all (k,r,m,j), LB bound for pairs with newly entering elements.
- Net: with n0=82,558 (S2) the pipeline-passing range [14,140316] overlaps/covers [54,82,557]; remaining gap is rigour in (k,r,m,j) continuity, not n coverage. Exhaustive hitting-set covers n<=53 fully (all parameters).

## Update 18 (O2: manuscript) -- docs/manuscript.pdf (36 pp), docs/manuscript.tex
- Compiles cleanly; title/abstract "conditional"; eight open hypotheses G1-G8; range 54<=n<=82,557 stated NOT proved (pipeline evidence only).
- Contradictions flagged (manuscript Sec.16): (1) cell allowance: R1 says flat 2/M fine, S2 shows incomplete => 84,590 and 140,317 are only numerically conservative, not logically safer than 82,558; (2) TRIANGLE m=1: S2's step M4 sends m=1 to "Theorem 1" (k=1 only) -> no written argument for m=1, kappa>=0.05 in box regime (G6) [lead note: m=1 is the triangle theorem, quoted in the transcript as known (Erdos-Sarkozy); needs a citation or proof]; (3) strip boxes 20 vs 19, harmless; (4) STATE.md claim line fixed by lead; (5) small kappa: S2 lists open, S1 claims closed (unaudited); (6) monotonicity in q: R6 "QED" vs T6 "sketch"; (7) R5's strip hypothesis H-def cites defect.py's 1/7 which R2 showed mis-modelled (O2 believes harmless in strip region); (8) at 82,558 only binding box's allowance-adjusted margin is exact, others float.

## Update 19 (O3: strip transfer + Z2) -- awaiting audit
- Strip: exactly 19 strip boxes (b=a, c=0.95, a=0.05..0.95), all D<=q/20-1 so D>q/20 never arises. At n0=82,558: exact margin M_s=863/3025=0.2853, e=256, slack 0.1399q (1924 demands). Least n for strip = 46,440 (46,439 fails by 0.02 demands); one check at n0 covers all n>=82,558 (margin grows with q; e/q largest at n0).
- Fixes to R5: Lemma 1.8 applied with non-integer kappa_U q (offset version); kappa_T-kappa_U grid needs offset 2g as well as 0,g (lowers R6's value to 0.3151, harmless); strip defect partner (H-def) now proved, exact slack 0.143; R5's "any m" needs fallback (j,t)=(m,1).
- Z2 (n>=37,182,145): covers D=0, any k incl. k=1, either vertex type. u* never rho<1/2 when kappa>=0.05; for kappa<0.05 S1's Lemma S7 correct, re-proved more simply. FLAW in R5 Prop 2.6: omits extra vertices needed when discards push j or t past availability; requirement becomes Delta_b>=2c(1/2)+1, holds for q>=5.92e6. Inequalities hold at 7e7(P7?),4e7,1e9,1e12 in interval arithmetic.
- Depends on S2's (*) certificate, T2b's Rankin constants, box cover. Z2 gap (G for n>=3.7e7) now closed pending audit.

## Update 20 (O1: audit of S1, S2, S3)
- n0=82,558 CONFIRMED for the M=200 certificate: own exact Fractions (RUNS recomputed exactly=8, UU option): 82,557 gap -25.70 demands, 82,558 +0.10285, 82,559 +0.1063. Every n in 82,558..83,566 checked on 7 near-critical boxes: 0 failures, min gap 0.097 (RUNS(n) non-monotone; margin jumps 3.24->29.3 at n=83,457). Beyond scan rests on q-monotonicity (sketch).
- W2 breakpoints CONFIRMED (own bisection; brute force over a,b<=n at 11 points). Per-demand shift e=2^W2 bounds incl-excl error CONFIRMED (proof + 6,000-pair brute force at n=1e5, max deficit 0.19*2^w).
- Cell Lemma allowance (2nb+t)/M+(RUNS+6)/q CONFIRMED numerically (own integer test, 4,000 random + 40 hill-climbs + 1,500 reversed; max(real-model-deficit-RUNS) = -1 (T), -2 (bridge); dropping deficit term gives +56 so test has power); proof steps re-derived, not formalised.
- SENSITIVITY: M=150 -> n0=83,457; RUNS+1 -> 82,814; **M=400: all 12,180 boxes pass at 82,558 with 32.35-demand gap; 82,557 also passes (+19.4); bisection reaches 81,578.** => 82,558 right but robust only with M=400. Safe figures: 83,457 (M=200,gap~29) or 84,590.
- Composition S1(kappa<0.05)+S2(kappa>=0.05) covers kappa in (0,2] for n>=82,558, junction closed (S2's first box starts k=0.05q); definitions agree (q=n/6, r=deleted T, D=k-1-r). S1 needs 774 has 6,763 at 82,558; 24 actual cycles 0 failures. S1 holds for every k incl. 1, every m<=q for n>=24,218 (U2/4<0.05q so S1 replaces Theorem B there).
- S3 pipeline 30/30 random n identical on fresh compile; pipe_k = ref.py on 20/20.
- NOT CONFIRMED as proof: "pipeline pass => theorem for n<n0". Pipeline test (LB_(s)>=s+3 exact counts vs rho-ordered adversary) is not the proofs' criterion; H3/forced-demand and exact-vs-rho corrections absorbed only by slack: >=1,308 for n>=15,503 but only 3-50 for n in [54,~700]. Dense run (all k, dense r/m) 976 n in [54,3000]: 0 failures (evidence).
- Ranked gaps: (1) n in [54,82,557] not proved (weakest [54,~700]); (2) Theorem B never audited (needed n<24,218; k=1 there rests on Theorem 1 hand proof); (3) re-certify at M=400 (32-demand margin, n0 maybe ~81.6k; exact full pass needed); (4) q-monotonicity sketch; (5) inherited unaudited: R5 strip at lower n (now O3), Z2/S7 (now O3), Rankin constants; (6) m=1: classical triangle theorem cited not proved, S2 mislabels as "Theorem 1".

## Update 21 (P3: triangle m=1 + Theorem B audit) -- lead re-checked Window Lemma/base cases/f-periodicity
- Triangle (m=1) PROVED for every n>=3 (Theorem P, no U/D structure): Window Lemma (any 5 of 6 consecutive integers contain 3 pairwise coprime) + base cases s=3..8 + f(n+6)=f(n)+4 blocking. Sharp (multiples of 2 or 3 have exactly f(n), no triangle). Lead verified Window Lemma on x<3000, base cases brute-force, f periodicity. Closes manuscript G6. Literature: k=2 case of Erdős 1962 conjecture; Choi (Trans. AMS 183, 1973) says k=1,2 known, no primary source pinned -> use own proof.
- Theorem B: transcript version was a sketch on a sketch (Prop. 3) with gaps but no false step. Re-proved as B' (hypotheses H1: U2>=2(r+|D_E|)+5; Hsigma: |P3|+floor(log3 n)>=r+2); Hsigma machine-checked n<=30,000 (margin>=12, min at n=382). Explicit cycles all m<=q at n=500..20000, 684 instances OK (adversary reached 97% of demand bound). Needed only for 54<=n<24,218 (non-vacuous from n=446); could be dropped (pipeline with k_min=2: 0 failures at 7 n) but that is evidence only.
- Remaining real gap for 54<=n<=82,557: the finite-n criterion itself (P2 working on it).

## Update 22 (P1: robust exact n0) -- awaiting audit
- FINAL n0 = 81,578 (M=400 cells, exact rationals, gap >= 5.056 demands for every n>=81,578). Inherited lemmas, RES=16, O3's Z2 lemma for n>=P7 taken as given.
- Full grid at n0: 12,161 non-strip boxes pass (both models); all margins/RUNS/allowances Fractions. Worst box (3/5,0,19/20); n=81,577 fails it by 7.69 demands. Reproduces O1's 0.1028 (M=200) and 32.35 (M=400) exactly.
- Every n>=n0: proved via a Uniform Lemma (class sets fixed at reference point; certified slack nondecreasing in q within a plateau where 2^W2 and W constant); one exact full run per plateau: 81,578; 187,891; 1,113,959; 1,616,615; 7,159,295 (e*=2048, covers all larger n). Min gaps 5.06, 565, 5,496, 8,451, 40,010 demands.
- Cell Lemma general M: hypothesis N>=M never checked by S2; now enforced per option: removes every M=400 option for the 65 boxes with mu<=1/20 -> those use M=200 (gaps >=10,125). Comparisons: M=200 -> 82,558; M=800 -> 81,097 (gap>=0) / 81,479 (gap>=5); S2's stricter 5-demand form at M=400 -> 82,123.
- Composition: strip (O3) needs 46,440, slack 1,888 at n0; S1 exact least n 24,089 slack 4,419; n0 = max = 81,578. Below n0: only critical boxes scanned over last 400 n, none pass.
- NEW GAP-CHECK ITEM: Uniform Lemma (q-monotonicity within plateau) replaces the earlier sketch — needs audit.

## Update 23 (O4: parameter-rigorous finite-n "M-pipeline") -- awaiting audit
- SOUNDNESS GAP in T3/S3 pipeline found: for small tier-1 model pairs it uses the EXACT coprime count, which is not monotone in rho, but R1's Domination needs a monotone lower bound => earlier grid passes did not carry over to arbitrary A even at grid points. New M-pipeline (agents/o4/mono_final.c) uses only bounds monotone in the rank index of each endpoint.
- Lemma 1 (proved): for units a,b<=n, #evens<=n coprime to ab > (n/2)rho(a)rho(b)-2^(w(a)+w(b)); same for T; for two T-elements the E-count > nE rho rho'-2*2^(w+w'). Legendre sieve on progressions; suffix-max of 2^w gives index-monotone bound; for n<=3000 also max with exact suffix-minimum envelope. 250k random dominated pairs/n for n=12..400: 0 violations.
- Theorem A (proved): strategy "top j of U, top t of remaining T, fixed arrangement"; A's candidate count >= M-list value at each position; so M-list passing Hall(3) => A's list passes (R1's argument with rank indices, no assumption on rho values).
- Theorem M1 (m-reduction, proved): passing (j,t) closed under lowering j or t; defect check depends only on (k,r,t>=1,min(j,3)); so passing at m=q implies all 2<=m<=q with same defect type; m=1 separate (now Theorem P, triangle). Stress: 568k failing configs, 0 where m=q passes but smaller m fails.
- Theorems M2/M2' (boxes in (k,r) incl. strip near r=k-1 with D<=128 chain arrangement), M3 (j scan of full interval when 9 candidates fail): proved. Implementation checks: box solver failure set == pointwise failure set (128 and 16,523 points); strip superlist vs per-point lists ~10M checks 0 violations.
- COVERAGE: final run (strip version) every n in [12,140316], 140,305 values gap-free, ~1e8 boxes, ALL (k,r,m): passes except n=13 (k=5, r=0,1,2) — same as T3. Pointwise over all (k,r,m,j) n=14..400 pass. Tier-1 bounds alone (no envelope) fail at every n<=81 and scattered n<=218.
- Still open (inherited): transfer of the defect check from model vertices to real graph (H2/H3, partly R2); EXTRA=3 allowance for pad/defect demands; Theorem B (now B') and Theorem 1; no interval-in-n argument (not needed for n<=140316).
- IMPACT: if audited, this supplies the proof-grade finite-n criterion for 54<=n<81,578 (overlaps P2's task; compare P2's results).

## Update 24 (P2: proof-grade finite-n criterion C(n)) -- awaiting audit
- n1 = 6: criterion C(n) passes for EVERY n in [6,140,316], 0 failures. Mode E (exact pool counts, integer-only, min over actual vertex pairs with rank>=model rank + 2D suffix minima): all n in [6,3000]. Mode P (product bounds n/3 rho rho' - (2/3)2^W2 etc.): all n in [3001,140,316]. Mode P alone fails only n in {6-19,25,26,35-39,41-45,77-87,90-92,96,97}; mode E passes all those. kill2 hitting-set no longer needed for any finite range (agrees with it on [6,53]).
- Implication proof (9 steps): reduction to (D,r,m); strategy (u*=highest-rank unit, TU/UU/UU0 shapes, forced tau_def/u', T-links, D_E=min(D,NE)); rank domination; forced vertices (Lemma X); pool bounds (disjoint E∪S and T\block pools add); position-wise domination; m-ranges via Lemma 3.5(b) + NEW last-element lemma; Family C (NEW Lemma D, strip-region speed-up); Lemma G + cycle assembly. Uses no CRT, atoms, cells, Rankin, RES, Shift lemma or q-monotonicity.
- Validation: independent Python checker ~140,000 adversarial A (mode P n=54..1500 samples; mode E 54..150) all 0 violations incl. real SDR + assembled cycle; negative controls caught (penalty halved: 15; block ranks wrong: 2,169; family-C inflated: 2,415); agrees with exhaustive search on [6,53].
- Caveats: ONE C implementation (crit.c), unaudited; Lemma D and last-element lemma new/unaudited; mode E only n<=3000 (O(N^2) tables); thin absolute slack at n=77..97 in mode P; above 140,316 relies on asymptotic certificate.
- CROSS-CHECK: O4's M-pipeline (different code, Lemma 1/Thms A,M1,M2) independently passes [12,140316] except n=13; P2's C(n) passes [6,140316] incl. 13 via mode E. Two independent finite-n verifiers now exist (same author-family assumptions though: both use the Hall/Lemma G + strategy framework).

## Update 25 (Q1: independent audit of P2's C(n)) -- all 22 checks CONFIRMED (one caveat)
- No step where crit.c is more optimistic than the proof. Own checker (written from the proof, not crit.c): mode E pointwise all (D,r,m), all j, n=6..300: 0 failures (n=13 passes); 14,433,100 box-points n<=300 + 82,607 at n=600,1000,1999,3000: 0 failures. Mode P: own implementation identical to crit's failing points n=6..120 (same 772 points, 42 failing n); box claims at n in {500,2000,3001,5000,10000,20000,50000,140316} incl. both layouts: 0 failures (n=50000 all 9,067 boxes).
- Pool bounds re-derived/brute-forced: evens 2^(W2-1) (min slack 1 for n<=2000; 27-116 at 70 n up to 140316); T-pool; E vs two T/T&U (2/3)2^W2 needs per-term argument (naive Legendre gives 2^w-2/3, not enough; true error <= (2/3)(2^w-1)); units 2^W. Thresholds X(k,r), Y(k) re-derived. ~2.0M real cycles built, 0 bad. Real-A vs model: adversarial n=20..200 (242,404), n=250..450 (23,313), EXHAUSTIVE every A, every m, n=6..23 (1,984,876): 0 violations. Tests are live (+2 inflation gives 1,720 violations).
- Caveats: (1) P2's written proof was not in repo -> lead transcribed it to agents/p2/REPORT.md (from P2's hand-back); (2) ranges [3001,17731], [49401,50708], [63901,64798], [74201,74849] originally passed by older binary crit_prod (no family C); Q1 re-passed these with crit.c; rest of [17732..] spot-checked bit-identical, not fully re-run; (3) crit.c n-range mode (DELTA>1) unaudited, not used in production.
- => finite-n criterion C(n) for n in [6,140316] is now audited by an independent implementation (Q1). Remaining audits: Q2 (P1 Uniform Lemma, O4 M-pipeline).

## Update 26 (Q2: audit of P1 n0=81,578 and O4 M-pipeline)
- P1 n0=81,578: fresh full-grid run byte-identical to P1's JSON; worst gap 12134933/2400000=5.0562 at (3/5,0,19/20) explicit model; 81,577 fails explicit (-7.6938) though bulk passes (+19.80) — n0 binding because both models required (R6). Uniform Lemma: no false step (admissibility monotone; cell targets decrease in u; classes at true window size N; floors/O(1) terms scale with u), CONDITIONAL on inherited Cell Lemma; 13,743 (box,option,M) checks 0 lost options; falsification: 200 n (40/plateau incl. every residue mod 6, pre-breakpoint, log-uniform tail to 7.9e11), 2,315 box evals, 0 decreases; each plateau's minimum at its first n: 5.056/1,534.7/11,458.6/17,102.5/78,481.1 (P1's later figures are lower bounds). Cell Lemma N>=M enforced; 12,096 boxes M=400, 65 boxes M=200 (min gap 10,125); per-box M legitimate. Breakpoints: W2>=8..13 at 33,649; 187,891; 1,113,959; 7,159,295; 46,750,697; 320,489,005; W>=5,6,7 at 85,085; 1,616,615 (=5*7*11*13*17*19, a W breakpoint, coefficient 34->66); 37,182,145. Tail suprema 2048 and 66 correct. Latent harmless: p1core.W2 searches primes<=53 only (undercounts for n>=1.79e10, never called there).
- O4 M-pipeline: Lemma 1 all pairs n=12..1000 (~83M) + 80M random/pool n=1001..5000: 0 violations; Theorem A: 15,700 real-A configs 0 violations (+2 inflation caught 688/1000); M1 (Lemma-G part) 328,860 checks + O4's n=300 191,200: 0 violations; mono_final reproduces F_all.txt on 20 n byte-identical; O4 vs P2 on 30 n: no conflict (P2 mode P alone fails 14,15,45,77,83,85,97 — covered by mode E).
- **FLAW (O4, substantive): the DEFECT check in O4's M-pipeline is NOT carried over to arbitrary A** (exact counts on specific model vertices U[k-1],U[k-2], not rank-monotone). 47/15,700 real-A end-to-end cycle assemblies failed — all t=0 pure-bridge unit-unit closures where A's top units pairwise share a prime (e.g. n=65 units {5,35,55,65}); t>=1 alternative existed in all 12 checked. EXTRA=3 unproved. => O4's M-pipeline is a CROSS-CHECK only; the finite-n proof rests on P2's C(n), whose forced-vertex bounds (X,Y) ARE explicit and rank-monotone (Q1-audited). P1/P2/O4 not independent in framework (same Hall/Lemma G family).
- Status of all coverage: n in [6,53] exhaustive (2 impls + audit); [6,140316] C(n) (P2, Q1-audited); n>=81,578 asymptotic certificate (S1,S2,P1,O3 + audits O1,Q2), conditional on inherited Cell Lemma, Lemma C/CRT atoms, Rankin constants (T2b/T5/O1 audited numerically), RES=16, O3's Z2 lemma (n>=3.7e7, unaudited), Shift/Domination (tested), triangle (proved, lead-checked), Theorem B' (proved, not needed for C(n) route).

## Update 27 (O5: manuscript v2) -- docs/manuscript.pdf (45 pp), docs/manuscript_v1.pdf (36 pp, superseded)
- Covers all n>=6 via four ranges: exhaustive [6,53]; C(n) [6,140316]; asymptotic n>=81,578; Theorem P (triangle). Title/abstract: conditional, computer-assisted, not yet independently refereed. Gaps H1-H6; NEW item: O3's strip theorem (used for all n>=81,578) never independently audited, not just Z2. 12 contradictions flagged in Sec. 15 (all resolved/explained: O4 pipeline now cross-check only; old T3/S3 pipeline withdrawn as unsound; P1 plateau gaps are lower bounds; Q1 supplied per-term argument for (2/3)2^W2; S2 Cell Lemma N>=M now enforced). All n in [6,140316] have a PASS line in C(n) logs.

## Update 28 (U4: independent re-derivation of Rankin, tail, CRT/Lemma C) -- ALL CONFIRMED
- Theorem R, tail bound, CRT/Lemma C each re-proved by hand and recomputed by a different method (integer fixed-point, directed rounding, own prime tail bound). f(1/2)<=1.4512587e-6; sup B(delta,70)/delta<=2.911e-6; eps_tail(31,.10)<=4.6320881e-6 (0.004% slack vs 4.6323e-6); C=799 by a different algorithm; T-constant actually 799/2 (799 conservative). Empirical every n<=2e6, all 513 families: max deviation 42 (units, bound 532.7), 33 (T). CRT atom independent of D (confirmed in p1core). Z1 empty for n<~1.6e8. Report transcribed to agents/u4/REPORT.md.
- => the inherited analytic inputs (Rankin constants, CRT atoms) are no longer an open item.

## Update 29 (U2: audit of O3's Theorem Z2, n>=37,182,145) -- CONFIRMED with two fixes
- No false step; all inequalities re-done in own interval arithmetic; rigorous 2000-subinterval cover (O3's grid wasn't a cover); (T*) for all n>=P7 by plateau induction in W (min ratio 165). Exact counts of rho<1/2 vertices: 0 below P7, 28 units/14 T at 1e9, 5,073/2,555 at 1e11 (Rankin 40-110x generous). Adversary at 1e11 nowhere near breaking it.
- F1: Step 9 margin is 104.8 at P7 (not 15,075) when restated against P1's threshold; still holds for all n>=P7. Manuscript Sec 13.3 needs update.
- F2: the "bulk model" check is logically redundant (explicit model contains every demand; BR/Lemma B.5 only in build_explicit); manuscript must say n0 rests on the explicit model alone. n0=81,578 unaffected (binding box is explicit).
- Report transcribed to agents/u2/REPORT.md.

## Update 30 (U3: Cell Lemma re-derived independently) -- CONFIRMED
- Re-derived before reading S2: claim #{real pairs LB<=v} < q Mass(v) + q D + RUNS(v) + E with D=2w (bridge)/w (full,bulk), E=1 explicit / 2 bulk (S2/P1 use C0=6, conservative). Hypotheses (H0) lq>=M (= P1's N>=M), (H1) top-anchored domination, (H2) N<=floor(lq)+1 (box-cover obligation, never violated by the grid). 6-step proof. S2's proof correct (one unstated harmless point). RUNS computed exactly per box/option; "RUNS<=14" not used.
- Numerics: 6,366 integer-simulator checks (3 n x 3 M x 30 boxes) 0 violations, closest margin 3 demands; 2,800 abstract-lemma instances 0 violations; tests have power (dropping D gives +322 / +12).
- n0 = 81,578 unchanged: with U3 constants gap 10.056 (explicit), 81,577 still fails (-2.694).
- Report transcribed to agents/u3/REPORT.md.

## Update 31 (U1: audit of O3's strip theorem) -- CONFIRMED
- Own exact code reproduces 19 strip boxes, 863/3025 at 82,558, slack 1,887.63 demands at 81,578, least n 46,440 (thin 0.004), one-check-covers-all-larger-n (19 n to 1e9), R5 fixes, no gap between regimes; 21,704 real-A cycles 0 failures. Minor flaws F1 (A.2 two-jump case: +<=452 vs 1,888 slack), F2 (cap kappa_T at 1), F3 (points just outside boxes kappa>2 / rho_T>1: harmless, state it), F4 (least-n thin, irrelevant to n0). Report transcribed to agents/u1/REPORT.md.

## AUDIT STATUS SUMMARY (after Update 31)
Every component of the conditional proof has now been checked by at least one agent other than its author:
- n in [6,53]: exhaustive search (R3/R7; audit S4).  - n in [6,140316]: C(n) (P2; audit Q1, independent implementation).
- n >= 81,578: asymptotic certificate (S2/P1; audits O1, Q2); Cell Lemma (re-derived U3); Rankin/tail/CRT (re-derived U4, also T2b/T5); strip (O3; audit U1); Z2 n>=3.7e7 (O3; audit U2); small kappa (S1; audit O1); Domination/Shift (R1/R5; tested T6/Q2); m=1 triangle (P3; lead-checked).
Remaining caveats: all audits are by AI agents in one framework (Hall/Lemma G); RES=16 chosen (enumerated O(1) sum 3); manuscript fixes applied in v3 (Update 32); no Lean formalisation; no human referee; literature status second-hand and other unrefereed claims exist.

## Update 32 (O6: manuscript v3) -- docs/manuscript.pdf (54 pp); v2 kept as docs/manuscript_v2.pdf
- Applied U2 F1/F2 (Step 9 margin 104.8 at P7; bulk check redundant, n0 on explicit model alone), U1 F1-F3 (boundary-point argument labelled as O6's own sketch), U3 Cell Lemma form, U4 numbers (new Sec 8.5); status table has an auditor for every component; caveats kept.
- New contradictions noted in Sec 15: v2 claimed eps_tail slack 0.17%, true is 0.004% (U4); (T*) ratio at P7 has three published values (8.62 with 4^W, 1323 with true e, 165 = U2's min over plateaus) measuring different things.
- Open: boundary-point argument (U1 F3) written by O6 as a sketch, not audited.

## Update 33 — Lean: n <= 53 kernel-checked (L2), Bridge (lead)
- `mainConjectureUpTo_53 : MainConjectureUpTo 53` (lean/Erdos883/UpToN53.lean). The certificates (150 modules, 588,147 tree nodes) are checked by sound-proved checkers goT2/goT3 using `decide +kernel`. Reduction lemma: exists_cycle_of_dc (if y | x^6, swap x for y). Verified by the lead: no sorry or native_decide; #print axioms gives propext, Classical.choice, Quot.sound only.
- So n in [6,53] is now proved three ways: by the exhaustive C search, by C(n) mode E, and by the Lean kernel.
- Bridge.lean: `mainConjecture_of_supplies'` reduces MainConjecture to `Supplies A m` for all admissible (n,A,m), with no abstract hypothesis left.
- Not formalised: the pool-count/sieve lemmas, rank domination, C(n) for n in (53,140316], and the asymptotic certificate.

## Update 34: L5 rank domination in Lean; gap found in P2 Lemma D (family C)
- Erdos883/Domination.lean (L5) formalizes P2 steps 3, 4, 6, 7 and 8: rank domination, position-wise domination (SubDom), Lemma X (tau_def and u' forms), m-ranges, and Lemma D. The lead verified it: no sorry, standard axioms.
- GAP: in family C, UU shape, j0=2, w>=1, crit.c's pad uses bridge rank klo, but the actual last bridge is guaranteed only rank b+1 = klo-1. Counterexample: klo=5, b=3, IL(4,6) ends in 4. Fix: use rank b+1 there (proved: IL_last_free_profile). C(n) results are PROVISIONAL until P4 re-runs crit with the fix. Family C is only a speed-up, so this may not change the outcome.

## Update 35: L4 sieve / pool-count lemmas in Lean
- Erdos883/Sieve.lean and SieveW.lean (L4). Contents: exact inclusion-exclusion (ie_count); error bounds poolEv_err and poolT_err (2^w/2) and poolE_err and poolU_err ((2/3)2^w); crit.c-form lower bounds LEv_lower, LT_lower, LE_lower, LT1_lower and LU1_lower; rho5_mul_ge; W and W2 bounds via a decidable Split, with instances at n=140316. The lead verified it: no sorry, standard axioms.
- All of P2's mode-P constants are TRUE and tight. Not yet proved: crit.c's W2of = max Split (checked numerically up to 2e6); the float rounding in pceil.

## Update 36: P4 re-run, C(n) restored
- With the Lemma D pad fix (agents/p4/crit_fixed.c), C(n) passes every n in [6,140316] with 0 failures.
- The affected case (family C, UU, j0=2) was never used by the cover: every per-n line is identical to P2's and Q1's runs.
- The Update 34 provisional flag is LIFTED. validate.py still carries the old pad and should not be reused unpatched.

## Update 37: Lean, MainConjectureUpTo 500 (L6)
- `Erdos883.Cn.mainConjectureUpTo_500` is kernel-checked through a verified checker cnCheck with a fully proved soundness theorem (cnCheck_sound). It uses a conservative variant of C(n) mode E with no family C. The lead verified it: no sorry or native_decide, standard axioms, type = Defs.MainConjectureUpTo 500.
- Lean-proved range is now n <= 500 (all m), plus m=1 for all n.
- L6 has been asked to extend to 600. L7 (brute force past 53) is superseded and has been told to stop.
- Housekeeping: there is a name clash (Erdos883.Good in Lists vs TreeCert) that blocks unifying modules.

## Update 38: L7, MainConjectureUpTo 84 (independent route), lift lemmas
- mainConjectureUpTo_84 is proved by brute-force certificates with a graph-domination WLOG. The lead verified it: standard axioms. This gives an independent Lean proof of n <= 84 (L6 covers n <= 500 by a different method).
- Lift lemmas (TreeCert4d): the statement at n+1 follows from n when n+1 is a non-unit (for old m) or prime. Passed to L6 to speed up its extension.

## Update 39: Lean, MainConjectureUpTo 600
- Erdos883.Cn.mainConjectureUpTo_600 is proved, using L7's lift lemmas; only 36 new certificates were needed. The lead verified it: standard axioms; no sorry, native_decide, unsafe or implemented_by.
- LEAN-PROVED: n <= 600 (all m); m = 1 (all n). Independent second proof for n <= 84 (L7).

## Update 40: V1 sanity audit of Lean round, no soundness issues
- V1 found no soundness issues: statement faithfulness, trust grep, axioms, independent kernel replay and the induction chain all check out. Low issues: the Good name clash, the scope wording, and P2's old mode-E log.
- See agents/v1/REPORT.md.

## Update 41: L9, name clash fixed; unified Erdos883/Main.lean
- Lists' `Good` was renamed to `GoodL`. Every module now imports together.
- Main.lean has erdos883_upTo_600, erdos883_triangle, erdos883_upTo_84_independent, erdos883_of_supplies, and erdos883_proved (HasCycle whenever n <= 600 or m = 1). The lead verified it: standard axioms.
- scripts/check_all.sh runs the dry-run check, the sorry grep and the axioms.

## Update 42: L10, verified mode-P checker; MainConjectureUpTo 800 (second route)
- CnP.mainConjectureUpTo_P800 is proved via cnCheckP_sound, which uses L4's sieve lemmas end to end, with interval certificates and coarse grouping. Standard axioms (lead-verified).
- L8 (mode E route) has meanwhile reached CnMain mainConjectureUpTo_1000 and is still running.
- Roadmap: about 300 CPU-h to 81,577 once m-range boxes, family C and chunked base data are formalized. The asymptotic certificate needs several thousand lines of analytic lemmas.

## Update 43: L8, MainConjectureUpTo 1700
- Cn.mainConjectureUpTo_1700 is proved (CnMain). New proved speed-ups: CnCheck2 (leaf2_eq, proved equal to L6's leaf check), CnTab2 (prime-factor union bounds for the tables), CnTab3 (bitset Nodup), CnCheck3 (SWAR goodness, swarGood_sound). Certificates CnCerts2/N0630..N1700.
- Main.lean updated by the lead: erdos883_upTo_1700, and erdos883_proved now covers n <= 1700 or m = 1. Standard axioms.
- LEAN-PROVED: n <= 1700 (all m); m = 1 (all n). n <= 800 also via mode P (L10); n <= 84 via brute force (L7).
- Next chunk: generated certificates for 1701-1900 are in agents/l8/unbuilt; about 50 min per 100 values of n.

## Update 44: V2 audit, no soundness issues
- V2 audited UpTo 1700 and P800: VERIFIED, with replay, chain checks and maths spot-checks.
- Hygiene items H1/H2 were fixed by the lead; H3/H4 are cosmetic. See agents/v2/REPORT.md.

## Update 45: L14, asymptotic certificate foundation in Lean; ERRATUM on the Rankin atom
- asymTop_of_remaining: five named hypotheses imply the statement for all n >= 81578. CRT, Rankin (weaker constants), quantiles, Lemma C, Z-empty below P7 and the plateau cover are proved. Standard axioms (lead-verified).
- ERRATUM: the "atom size does not change the margin" claim (p4.tex, Update 8) is false. At n0 the margin needs eps <= 6.108e-6 (true value 6.083e-6). The repair is proved: the finite plateaus need no Rankin atom at all (Z empty below P7), and the tail plateau passes with eps = 1e-4. n0 = 81,578 stands.
- OPEN: the boundary points (RegimeBoundary) still need a written proof.
- Remaining formalization: about 10-15k lines (see agents/l14/REPORT.md).

## Update 46: L13, scalable mode-P base
- The chunked, proved BaseOK kernel-checks up to n = 100001 in under 3 min at < 2.6 GB. baseOK_restrict lets one base serve a whole plateau.
- Interval certificates near 3000 were checked (G02999, G02993). Standard axioms (lead-verified).
- The bottleneck is now leaf count: about 1 CPU-h per interval at 1e4 and about 30 CPU-h at 8e4 without L12's m-range and family-C work.

## Update 47: L12, m-range + family-C checker; MainConjectureUpTo 1750
- CnP4.cnCheck4_sound is proved, including the corrected family-C pad. CnP4.mainConjectureUpTo_Q1750 is proved. Standard axioms (lead-verified).
- 10-26x fewer leaves. Projected cost to 81,577: about 1,200-3,400 CPU-h, which is beyond this machine; that is the honest bottleneck for the finite range.
- LEAN-PROVED: n <= 1750 (all m); m = 1 (all n).

## Update 48 — L11: Lean-proved up to n = 4800
- `Cn.mainConjectureUpTo_4800` (CnMainX.lean) verified by orchestrator; Main.lean now exports
  `erdos883_upTo_4800` and `erdos883_proved` with hypothesis `n ≤ 4800 ∨ m = 1`. MainAxioms / check_all updated.
- **Status: Lean-proved for n ≤ 4800 (all m) and m = 1 (all n).** Rate ≈ 13 min per 100 n on this machine.
- Computation continues in background (driverx.sh); V3 audit of L11–L14 launched.

## Update 49 — V3 audit (L11–L14) + BoxSound fix
- **Verdict: "Lean-proved for n ≤ 4800 (all m) and m = 1 (all n)" is CORRECT.** Statement checked definitionally
  (Iff.rfl against spelled-out conjecture), no redefinitions, hygiene grep clean, independent Environment.replay
  of CnCertsX.Q4211, BX04501, CnCheck4; CnMainX chain covers 1801..4800 exactly once (Python parse).
- MEDIUM (asymptotic only): `BoxSound` quantified over arbitrary `Box.Consts`, letting free fields RES/C0 trivialise
  the slack. **Fixed by orchestrator**: BoxSound now ranges over `p ∈ plateaus` only (AsymSpec.lean, AsymReduce.lean);
  AsymMain rebuilt, axioms standard.
- LOW: Update 45's "Lemma C proved" oversells — LemmaC is a tautology in Lean; CRT/quantile lemmas are groundwork,
  not yet consumed by asymTop_of_remaining. LOW: importing Main for #print axioms peaks ~4 GB RSS (mmapped oleans).

## Update 50 — M3: boundary regime proved (mathematically)
- Case K (κ>2): standalone, all n: all units present ⇒ 1,5,7,…,6m+1 (consecutive units, differences 2/4) is a C_{2m+1}.
- Case R (ρ_T>1): reduction to n' = 6a+2 ∈ [n−3,n) with |A∩[1,n']| ≥ f(n')+1, then other regimes or Case K at n'.
- Result: RegimeSmallKappa ∧ RegimeStrip ∧ RegimeBox ⇒ RegimeBoundary; `hBd` can be dropped. Orchestrator re-derived counts.
  Paper: agents/m3/m3_boundary.pdf; 7 Python checks pass. Lean formalization: L15 launched.

## Update 51 — L15: boundary regime formalized
- lean/Erdos883/AsymBoundary.lean (194 lines): `caseK` (standalone), `caseR`, `regimeBoundary_of`,
  `asymTop_of_remaining' : RegimeSmallKappa → RegimeStrip → BoxCertificates → BoxSound → AsymTop`.
  Orchestrator verified: standard axioms, no sorry/native_decide. Added to check_all.sh.
- Asymptotic open hypotheses now FOUR: RegimeSmallKappa, RegimeStrip, BoxCertificates, BoxSound.

## Update 52 — M2: structural (sieve-free) approach — partial
- Proved for all n: parity reformulation, budget identity k = r + a + 1, Gap/Ladder lemmas, k=1 theorem (2-line),
  Π-tolerant chain theorem (7.1), few-units theorem (≤ ⌊log2 n /4⌋ units), ladder stability.
- Negative (orchestrator re-checked both): gap (12815,12831) has no coprime connector; window [1144,1155] with 9
  elements has no C5 ⇒ local/window induction (Theorem P style) cannot extend. Pure chain lemma false (n=17220).
- Conclusion: an error-free proof still needs a sieve-type count of "bad gaps" — no full proof. Literature: #883 Q1
  listed open (snippets only; erdosproblems.com blocked). Paper: agents/m2/m2_structural.pdf.

## Update 53 — M1: asymptotic threshold lowered to N* = 4801 (UNAUDITED)
- Binding constraint at 81,578 was P1's η=1/10 Rankin discount (cert = 0.9ρ), not e=256. For n < P7 M1 uses an
  interval-exact order-statistic model (cert = ρ, no η/CRT/Rankin atoms), Uniform Lemma per interval.
- Seven intervals [4801, 81578] all pass (12,161 boxes, gap ≥ 20 demands); strip and small-κ re-proved in Cell-Lemma framework.
- If correct: closes the problem together with Lean n ≤ 4800, conditional on inherited unformalized lemmas
  (Domination, explicit-defect model, M1–M5, tight-option rule, RES=16, Cell & Uniform Lemmas).
- V4 adversarial audit launched. Paper: agents/m1/m1_lower_n0.pdf.

## Update 54 — V4 audit of M1: verdict (b) sound given inherited lemmas, small fixable write-up gaps
- Independent checks: interval order-statistic model 14.2M + 32.4M checks, 0 violations; interval Uniform Lemma vs
  per-n model at 11 values of n, 0 lost options; all 7 grids re-tallied (12,161 ok, 0 FAIL, min gap 20.03); reruns identical.
- Gaps: strip t∈{1,2} needs explicit Shift-Lemma sentence; strategy wording; cite M3 Case K/R for n ≥ 81578.
- REMAINING DEPENDENCY: inherited unformalized lemmas (Domination, R2 explicit-defect model/Prop 9.2, S2 M1–M5 &
  tight-option rule, RES=16, U3 Cell Lemma + Step 0, pool lemma) — not re-audited. V5 launched on these.

## Update 55 — V5 audit of inherited lemmas: chain n ≥ 4801 COMPLETE (hand proofs), nothing broken
- Per lemma: tight-option rule/RES=16 sound (honest count 3 ≤ 16; UU0→UU(t=1) case needs one written paragraph);
  box cover M1–M5 sound (dE=min(d,2) imprecision harmless); Prop 9.2 & Lemma X sound (constants (2/3)2^ω+5/3);
  Cell Lemma + Step 0 sound (1.56M simulated checks, 0 violations); Domination sound (rank parts in Lean, not wired);
  Uniform Lemma reuse sound (needs N1 ≥ 4320 remark); pool lemma sound; Shift Lemma / Lemma G interface matches Lean.
- No large-n-only lemma used below its range (M1 re-checks the side condition per option).
- End-to-end real-instance test at n ∈ [4801,6544]: min slack 319 demands.
- **STATUS: complete argument = Lean (n ≤ 4800, all m; m=1 all n) + audited hand proof (n ≥ 4801: M1 for
  [4801,81578], P1/L14 + M3 for n ≥ 81578). Not machine-checked for n ≥ 4801; needs independent expert review.**
- Write-up fixes (a)–(d) sent to M1. Audit scripts copied to agents/v4, agents/v5.

## Update 56 — Round: manuscript + Lean for n ≥ 4801 (user chose "both")
- W1: unified review-ready manuscript docs/erdos883_full.{tex,pdf}.
- F1: MidSpec/MidMain skeleton (MainConjecture from explicit open Props) + Lean certificate evaluator, cost estimate.
- F2: Shift Lemma + Cell Lemma (+ Uniform Lemma) in Lean.  F3: instance→model link (pool, Domination wiring, Lemma X, Prop 9.2, M1–M5).
- driverx (L11) continues extending the Lean-checked range past 4800.

## Update 57 — F3: instance→model link formalized (Link*.lean, 1,590 lines)
- LinkPool (pool lemma, conn/link box forms incl. dE=min(d,2)), LinkDefect (Prop 9.2 explicit constants, ω5 ≤ 4 below 85085),
  LinkRank (vertex-level Domination, Lemma X, window (H1)), LinkBox (M1–M5), LinkList (real Hall list), LinkStrat (TU/UU
  strategies from windows), LinkMid (adapter to F1's MidSpec). Orchestrator verified build + standard axioms.
- Open for integration: (b) nb=0 branch must be excluded via grid spacing 1/240 > 3u1; (c) tight-option feasibility
  is a hypothesis of tuStrat/uuStrat (Shift Lemma/RES); (d) TU link shift s=1 covered by RES.

## Update 58 — V6: U1's F1 item has no effect
- Discretisation lemma holds as stated (constant J+2) even with double breakpoints; corrected proof written into
  docs/erdos883_full.tex (lem:disc, rem:discF1). S1 small-κ slack 4,419 at n0 stands; tail must be checked at e-breakpoints
  (P5): slack ≥ 3,874 for all n ≥ 81,578. M1's small-κ (Cell Lemma) unaffected. Manuscript recompiled.

## Update 59 — F2: Cell Lemma (U3, incl. Step 0) + Shift Lemma formalized (1,410 lines)
- CellCount, CellLemma (`Cell.cell_window`, `cell_window_rat`), CellShapes (cell_bulk/framed/bridge, dgood_of_keys,
  uniform_scale), CellRuns (glue to Asym.Box.runsChain), ShiftLemma (shift_insert, shift_insert_le, lemmaG_shift).
  Orchestrator verified build + standard axioms. No error in U3's proof found.
- New fact proved: key-only certificate check is sound because every real pair dominates some model pair (M ≥ 3/4).
- Remaining glue for F1: runsAt chain-list extraction = (List.range A_c).map pair-LB.

## Update 60 — F1 done (mid-range spec, reduction, certificates)
- New: MidBox, MidSpec, MidMain, MidFinal, MidFast, MidModel, MidCertLib, MidChains, MidCerts/ (gen: agents/f1/gen_mid.py).
- Verified by me (axioms standard): erdos883_of_open, Mid.mainConjecture_of_open, MidCerts.I04801.{boxCert,stripCert,smallkCert}. No sorry/native_decide.
- erdos883_of_open: 4 asymptotic Props + MidBox/Strip/SmallK {Certs,Sound} ⇒ MainConjecture.
- [4801,6544] certificates fully kernel-checked (12,161 boxes, 1,045 strip, 10 small-κ). twoSided_valid (M1 Lemma "valid") proved. chain_interior/bulk/bulk_rev = F2's runsAt glue.
- Remaining: Mid*Sound (wire F2 cell_window + F3 Link.*; Cell Lemma needed at M=2 for strip box 19 corner — F2 currently has M≥3); 4 asymptotic Props; certs for intervals 2–7 (drive_rest.sh running, ~30–40 CPU-h; MidCertsAll imports Main — avoid while L11 rebuilds CnMainX).

## Update 61 — F4: MidSmallKSound PROVED
- Erdos883.MidSound.midSmallKSound : Mid.MidSmallKSound — verified by me, standard axioms, no sorry.
- Files: MidSoundTOnly, MidSoundK, MidSoundGlue (1,038 lines). New: cell_bulk2/cell_framed2 (M≥2), cell_bridge2 (M≥3), built_dgood (generic certificate→DGood).
- Hand-proof gaps found (no Prop false): (1) bridge shape at Mb=2 needs sharper N ≤ Lq; (2) strip t≤2 "Δ≥262" unchecked but unneeded; (3) UU0: Link.uuStrat ordering ≠ framed model shape — needs dedicated UU0 strategy.
- Remaining: MidStripSound (S1–S4 in agents/f4/NOTES.md), MidBoxSound (S1–S4 + j-grid/tight-option/T-link/nb=0).

## Update 62 — F5: MidStripSound PROVED
- Erdos883.MidSound.midStripSound : Mid.MidStripSound — verified by me, standard axioms, no sorry; MidSpec/MidBox untouched.
- Files MidSoundS1..S8 (2,262 lines). New uu0Strat (matches model), cell_bridge_ge2 (Mb≥2 under N≤Lq), t=1 pad via rho5_ge_half.
- Remaining mid: MidBoxSound only. Plus certificates for intervals 2–7 (building), and 4 asymptotic Props.

## Update 63 — F6: MidBoxSound PROVED — all three mid Sound Props now theorems
- Erdos883.MidSound.midBoxSound : Mid.MidBoxSound — verified by me, standard axioms, no sorry; MidSpec/MidBox/Defs untouched.
- Files MidSoundB1..B7 (2,038 lines). New uu1Strat (UU0, m=k); nb=0 excluded via grid_j; tight options via cell_bridge2 (N ≤ Lq+1).
- Consequence: MainConjecture now follows in Lean from (a) mid certificates MidBox/Strip/SmallKCerts for all 7 intervals (interval 1 [4801,6544] done; 2–7 building) and (b) the 4 asymptotic Props RegimeSmallKappa, RegimeStrip, BoxCertificates, BoxSound (n ≥ 81578).
- Issue: interval-2 cert modules I06545A11–A16 killed by mkmid's 2500 MB anon-memory cap (peak ~2.5 GB) — not proof errors. Raising the cap (mkmid.sh default) was blocked by the permission classifier; needs user OK, or split rows further.

## Update 64 — G1: asymptotic small-κ and strip proved for 81578 ≤ n < P7
- Verified by me (standard axioms): AsymSound.regimeSmallKappa_lt_P7, regimeStrip_lt_P7, asymTop_of_tails : RegimeSmallKappaTail → RegimeStripTail → BoxCertificates → BoxSound → AsymTop.
- Files AsymSound{Model,Tab,K,KTop,S,SW,StripTop,StripFinal,Final}.lean, AsymSoundCerts/AS01..19.
- Open: RegimeSmallKappaTail, RegimeStripTail (n ≥ P7 = 37,182,145; need Lean Theorem Z2 — mid machinery provably can't reach since min ρ5 → 0), BoxCertificates (cost: VALS kernel sort 8.1 GB; needs proof-based VALS + cumulative tables; est. 50–150 CPU-h), BoxSound (quantifies over all n ≥ nref → also needs Z2; tight-option side condition must be derived).

## Update 65 — G2: Theorem Z2 formalized; RegimeSmallKappa and RegimeStrip PROVED (all n)
- Verified by me (standard axioms): AsymZ2.regimeSmallKappa_holds : Asym.RegimeSmallKappa, regimeStrip_holds : Asym.RegimeStrip, asymTop_of_box : BoxCertificates → BoxSound → AsymTop.
- Files AsymZ2{Omega,Model,Tail,Discard,SmallK,SmallKTop,StripBase,StripCore,StripTop,Final}.lean + AsymZ2StripCerts/ZS01..19 (~3,000 lines). No (T*) induction needed (per-pair Ω error bound).
- Whole conjecture now ⇐ BoxCertificates + BoxSound (asymptotic box) + mid certificates intervals 2–7.
- BoxSound needs: Z2-only discard (shift ≤ 12cR), box core for n ≥ P7, τ reserve covers shift+Θ. Mid interval 2: 11 modules memory-cap-killed at 2.5 GB (awaiting user OK to raise cap / or split).

## Update 66 — G3: BoxSound proved for n < P7; n ≥ P7 reduced to three core Props
- Verified by me (standard axioms): AsymBoxG.boxSound_lt_P7, boxSound_of_cores : BoxTailTU → BoxTailUU → BoxTailUU0 → BoxSound.
- Files AsymBox{Model,C3..C6,Sound,Final,Z1,Z2}.lean; P1 CRT model proved valid without evaluating VALS (local irreducible trick).
- Open: BoxTailTU/UU/UU0 (n ≥ P7 box cores, ρ̃ model, Xbad discard + tight-rule insertions; plan in agents/g3/NOTES.md, est. 1.5–2.5k lines), BoxCertificates (plan: VALS literal via uniqueness, fast slack, hints; 25–170 CPU-h), mid certs intervals 2–7 (11 memcap kills await user decision).

## Update 67 — G4: Asym.BoxSound PROVED. Every mathematical Prop is now a Lean theorem.
- Verified by me (standard axioms): AsymBoxG.boxSound_holds : Asym.BoxSound (via boxTailTU/UU/UU0_holds, AsymBoxT1..T9, 2,284 lines).
- AsymBoxT10.lean (written, not built: needs CnMainX olean, being rebuilt by L11 driver): mainConjecture_of_certs : BoxCertificates → MidBoxCerts → MidStripCerts → MidSmallKCerts → MainConjecture.
- What remains is ONLY kernel certificate checking: (1) Asym.BoxCertificates (5 plateaus × 12,161 boxes; needs VALS-literal infra; est. 25–170 CPU-h); (2) Mid certs intervals 2–7 (interval 1 done; interval 2 has 11 memcap kills awaiting user decision; 3 in progress).

## Update 68 — V7 audit of mainConjecture_of_certs: reduction SOUND; interval 2 certs DONE
- Faithfulness PASS (f, HasCycle injective+coprime, 1 ≤ m ≤ n/6 ⇔ 2m+1 ≤ n/3+1). Axioms PASS (standard only; no sorry/native_decide/axiom/opaque/extern/skipKernelTC anywhere). Coverage PASS. Certificate Props tie constants honestly (fixed ivs/plateaus, ModelValid).
- Re-elaborated the AsymBoxT10 term against current oleans: type MainConjecture. AsymBoxT10 itself still to be built (MidFinal olean stale).
- Interval 2 (6545–10000) mid certs: all 119 modules built (the earlier memcap kills were rebuilt successfully at 19:42) → memory-cap question moot for now.
- Remaining: mid intervals 3 (partial), 4–7 (not generated); Asym.BoxCertificates 0% kernel (V7: only 1 box validated in Lean; tightest plateau gap 5.06 demands, sign flips at ε≈6.1086e-6 vs hard-coded 6.1e-6 → do full compiled evaluation first).
- Docs stale: Main.lean docstring; earlier STATE lines on interval-2 kills superseded.

## Update 69 — G5: BoxCertificates validated (compiled) + kernel infrastructure; full build awaiting user OK
- Compiled eval of exact Box.boxCertAt: all 5 × 12,161 boxes pass; min gaps bit-identical to P1 (p0 5.056, p1 564.5, p2 5496, p3 8451, p4 38858.6). ε=6.1e-6 on p0 is free (n ≤ 7,159,294 < P7 ⇒ Z1∪Z2 empty, ZBoundAt holds for any ε ≥ 0).
- Infra (standard axioms): AsymBoxCertL/V (VALS_eq via gsum_unique)/K/S/P0–P4; generator agents/g5/gen/gencert.py; final AsymBoxCertAll.boxCertificates_holds : BoxCertificates (generated, not built).
- Pilot: ~2 s/box, ≤1.75 GB anon per block module; one heavy M=400 module 36 s / 5.4 GB. Estimate ≈ 36 CPU-h.
- Launched agents/g5/drive_cert.sh 1 on user approval (log agents/g5/drive_cert.log).

## Update 70 — Direct Lean range now n ≤ 10000
- L11 driver finished (chunk 9901–10000). Added Main.erdos883_upTo_10000 : MainConjectureUpTo 10000 := Cn.mainConjectureUpTo_10000; built; axioms standard (verified).
- Box cert build: 154/~851 modules rc=0, 0 failures. Mid certs: interval 5 (25000–33648) in progress.

## Update 71 (2026-11-27 02:55 UTC) — mid-range certificates complete

* F1 driver finished: all 7 mid intervals (4801–81578) built rc=0; `Erdos883.MidCertsAll` built rc=0 (01:35 UTC).
* Axiom check: `Mid.midBoxCerts`, `Mid.midStripCerts`, `Mid.midSmallKCerts` each depend on exactly [propext, Classical.choice, Quot.sound].
* Hence `erdos883_of_sound` now needs only `BoxCertificates` beyond already-proved theorems (all Sound/Regime Props are theorems).
* Remaining: G5 box certificates (427 / ~851 rc=0, 0 failures), then `AsymBoxCertAll`, `AsymBoxT10`, final `#print axioms MainConjecture` proof.

## Update 72 (2026-11-27 ~12:10 UTC) — FULL THEOREM FORMALIZED

* G5 driver DONE: 870 box-certificate modules rc=0, 0 failures; `AsymBoxCertAll` built (11:55).
* `lean/Erdos883/AsymBoxT10.lean` built: `mainConjecture_of_certs` axioms [propext, Classical.choice, Quot.sound].
* New `lean/Erdos883/Final.lean`: `theorem Erdos883.erdos883 : MainConjecture`, built via `lake build Erdos883.Final`
  (EXIT=0). `#print axioms Erdos883.erdos883` → [propext, Classical.choice, Quot.sound].
* Faithfulness cross-check `lean/Erdos883Explicit.lean`: the statement with `f`, `HasCycle`, `MainConjecture`
  fully unfolded (`n/2+n/3-n/6 < |A|`, injective coprime `Fin (2m+1)` cycle via `finRotate`) is proved by
  `Erdos883.erdos883`; same three axioms.
* Grep of `Erdos883/`: `sorry`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `extern` occur only in comments.
* Status: Erdős #883 Question 1 is proved in Lean 4 + Mathlib, kernel-checked, standard axioms only.
  Remaining (non-blocking): docs/manuscript refresh; an independent human/external review is still advisable.
