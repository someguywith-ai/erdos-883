# F4 notes — proving MidBoxSound / MidStripSound / MidSmallKSound

## Plan
Start with MidSmallKSound (self-contained: buildTOnly + Cell bulk + TU strategy + pool lemma).

## Progress
- [done] lean/Erdos883/MidSoundTOnly.lean (compiles, no sorry):
  * buildTOnly_eq (canonical form), massBelow_tonly, runsAt_tonly, slackPv_le
  * cell_bulk_two / cell_bulk2: bulk Cell Lemma for M >= 2 (M = 2 elementary, symmetric phi).
    => issue (e) for the BULK shape: M = 2 is fine (every real pair dominates the single model pair;
       count bound trivial since N-1 <= Lq).
  * tonly_dgood: slackPv(buildTOnly) >= need  ==>  real bulk list (q-scaled) is (q*need+e+21)-good.
  * goodList_of_split, dichotomy_of_dgood: Shift Lemma in count form -> Assembly.GoodList.
- [done] lean/Erdos883/MidSoundK.lean: Erdos883.MidSound.midSmallKSound : MidSmallKSound
  (axioms: propext, Classical.choice, Quot.sound). Uses smallk_core (S1 strategy via Link.tuStrat with
  t = min(m,|T_A|), τ_def from tu_partner_count + (iii), lower bounds via demand_lb_e, base list =
  interleave of the T-window (tonly_dgood, works for every admissible M >= 2), inserted <= j+1 <= r+2
  demands bounded by (ii)), and smallkSubG_spec.
- [done] lean/Erdos883/MidSoundGlue.lean (no sorry, std axioms): generic glue for strip/box
  * cell_framed2 : shape (F) for every M >= 2 (symmetric phi) -- covers Mt = 2 (strip box 19 corner).
  * cell_bridge2 : shape (B) for every M >= 3 (F2 needed M >= 4).
  * built_dgood  : for ANY Built b: need <= slackPv K0 b uw e, q*uw >= 1, count bound
      #{lam <= v} <= q*Mass_b(v) + #unit_b(v) + RUNS_b(v) + q*D_b + E, and key domination
      ==> DGood (q*need + e + 22 - E) (Λ.map (q*·)).  (massBelow_congr / runsAt_congr: the bound
      only depends on the keys below v.)  This is the whole certificate side of strip AND box.
  * okG_optMax   : okG (optMax l) = true -> ∃ g, some g ∈ l ∧ 0 ≤ g.

## Status at hand-back
MidSmallKSound PROVED (Erdos883.MidSound.midSmallKSound). MidStripSound, MidBoxSound NOT proved.

## Remaining work for MidStripSound (real side; all certificate-side glue exists)
 S1 buildWindows canonical form (like buildTOnly_eq): bridge items = framedLBs φB rs c (Mb-1) c_{Mb-1}
    (φB a b = pos0(3·a⁺b⁺ - d)), first/last unit-weight, interior weight bw, tag (0,(i-1)%2,(i-1)/2);
    T items = framedLBs phiT p tc Mt bend (orient=false) / flipped (orient=true, tag Ls-1-i);
    D = 2·nb/Mb + tl/Mt; Mass = bw·selB + tw·selT; #unit = 4 end indicators; RUNS = runCount_B + runCount_T
    (chain_interior / chain_bulk_rev of MidChains + runCount_eq_chains).
 S2 real strategies: TU t>=2 (Link.tuStrat, j = k), UU t>=1 (Link.uuStrat), UU0 t = 0 (NEW strategy needed,
    see issue 3), TU t = 1 (incl. t = 0 fallback (j,t) = (m,1)).
 S3 count bound = cell_bridge2 + cell_framed2 summed, E = 1; domination from their ∧-parts;
    then built_dgood + DGood.map_sub e + goodList_of_split.
 S4 sub-box selection from the instance (stripSubs membership) and stripSubG unpacking (okG_optMax).

## Mathematical findings (none falsifies a Prop; all are proof-level gaps of the hand proof / F2 lemmas)
 1. (e) M = 2: bulk (L) and framed (F) shapes are fine for M = 2 (proved: cell_bulk2, cell_framed2,
    symmetric φ: every real pair has its upper element at position >= w and lower >= 0).
    Bridge (B) with Mb = 3 is fine (cell_bridge2). Bridge (B) with Mb = 2 is NOT covered by the generic
    (H2) N <= Lq+1: the middle interior pair of IL(z_0..z_{N-2}) can sit u/2 below the cell boundary w
    when N = Lq+1 exactly, so key-only domination can fail. In the real strip instance N = k-1 <= kh·q - 1
    (resp. k-2 for UU), and with this sharper bound every interior pair dominates (c0,c1): a separate
    lemma `cell_bridge_two` with hypothesis (N:ℚ) ≤ L*q is needed (true, not yet written). Certificates
    use Mb = 12 everywhere, but MidStripSound quantifies over all admissible Mb ≥ 2.
 2. Strip t <= 2: hand proof uses "Δ ≥ G_pv q ≥ 262 demands (smallest strip gap)", a numerical fact NOT in
    the certificate (which only checks G_pv ≥ 0). Not needed: with RES = 16, C0 = 6 hedges, built_dgood
    gives Δ = 21 after subtracting e (E = 1), and the inserted pad has I ≥ q(2·(1/2)² - d) - e ≥ 1 using
    the REAL bound rho5 ≥ 1/2 (AsymZexc.rho5_ge_half, n < 37182145). Only t = 1 needs insertion
    (F works for N = t-1 >= 1).
 3. UU0 (t = 0): Link.uuStrat's bridge layout (top bridge first, then reversed IL of the rest, then u*)
    gives the real path [u'] ++ [z_top] ++ rev IL(z_0..z_{N-2}) ++ [u*], which is shape (B)+1 pair, NOT
    the model's (F) shape [y] ++ IL(c_0..c_{M-1}) ++ [rs] of buildWindows (uut0). Fix: a dedicated UU0
    strategy with w_i = IL(window of size j-2)_i for i <= j-3 and w_{j-2} = u* (UUStrategy is pure data).
 4. Small κ: the hand proof's (i)-(iii) suffice exactly as stated; no extra hypothesis needed
    (Δ = q(ρh+2u1) + 21 after e; inserted ≤ j+1 ≤ r+2; I from (ii) with e·q·u1 ≥ e).

## Remaining for MidBoxSound
 All of the strip items plus: real (j,t) vs the 13-point model j grid (tight-option rule, RES = 16 must
 absorb the extra demands; side condition sideOK), the T-link term pos0(pr - rh - t) (link_box with s = 1
 for TU), nb = 0 branch exclusion (glue item (b)), tight-option feasibility from sideOK (item (c)).
