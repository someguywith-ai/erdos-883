# L5 interface: rank domination, forced vertices, m-ranges, Lemma D  (FINAL, all proved)

File: `lean/Erdos883/Domination.lean`; build with `lake build Erdos883.Domination` (already built,
olean present). Imports `Erdos883.Lists`, `Erdos883.AssemblyCn`, `Mathlib.Data.Finset.Max`.
Namespace `Erdos883.Dom`. No sorry, no native_decide; axioms ⊆ {propext, Classical.choice, Quot.sound}.

Setting: `α` any `LinearOrder` (ℕ as "rank space", or units ordered by the (rho,x) key),
`V : Finset α` the universe (U or T). NOTE: Mathlib's `Finset.sort` is NOT built in this
project, so I define my own sort `srt` (core `List.mergeSort`).

## Definitions
```lean
def rk (V : Finset α) (x : α) : ℕ := (V.filter (· ≤ x)).card       -- 1-based rank, rank 1 = smallest
noncomputable def srt (S : Finset α) : List α                       -- ascending sort
noncomputable def topWin (S : Finset α) (K : ℕ) : List α := (srt S).drop (S.card - K)   -- top K, ascending
def modelWin (c K : ℕ) : List ℕ := (List.range K).map fun i => c - K + i + 1           -- (c-K+1,…,c)
def chainDem (g : β → β → γ) (c : List β) : List γ := List.zipWith g c c.tail          -- consecutive-pair demands
def SubDom (M A : List γ) : Prop := ∃ Z, Z.Sublist M ∧ List.Forall₂ (· ≤ ·) Z A       -- delete + raise
```
srt API: `length_srt`, `mem_srt`, `srt_nodup`, `srt_pairwise_le`, `srt_pairwise_lt`, `srt_lt`, `srt_le`,
`srt_getElem_mem`, `srt_last : (srt S)[S.card-1] = S.max' h`.
rk API: `rk_le_of_subset`, `rk_mono`, `rk_le_card`, `rk_pos`, `rk_lt_rk`, `rk_injOn`,
`card_rk_lt : (V.filter (rk V · < y)).card ≤ y - 1`, `rk_srt_self : rk S (srt S)[i] = i+1`,
`rk_Icc : x ≤ N → rk (Icc 1 N) x = x`.

## (a) Rank domination
- `rank_domination (hSV : S ⊆ V) (i) (hi : i < (srt S).length) : i + 1 ≤ rk V (srt S)[i]`
- `rank_domination_largest (hSV) (i) (1 ≤ i) (i ≤ S.card) : S.card - i + 1 ≤ rk V (srt S)[S.card - i]`
- `rank_domination_top (hSV) (hK : K ≤ S.card) (hc : c ≤ S.card) (i) (hi : i < K) :
    c - K + i + 1 ≤ rk V (srt S)[S.card - K + i]`
- `rank_domination_sdiff (hD : (V ∩ D).card ≤ r) (hK : K ≤ (V \ D).card) (i) (hi : i < K) :
    V.card - r - K + i + 1 ≤ rk V (srt (V \ D))[(V \ D).card - K + i]`
- `rk_max'_ge (hSV) (h : S.Nonempty) : S.card ≤ rk V (S.max' h)`          (rank u* ≥ k)
- `rk_lt_rk_max' (hSV) (h) (hx : x ∈ S.erase (S.max' h)) : rk V x < rk V (S.max' h)`
- windows: `length_topWin`, `topWin_pairwise_lt`, `topWin_subset`, `topWin_rk_pairwise` (ranks strictly increasing),
  `topWin_rank_domination (hSV) (hK) (hc) (i) (hi) : c - K + i + 1 ≤ rk V (topWin S K)[i]`,
  `topWin_forall₂ (hSV) (hK : K ≤ S.card) (hc : c ≤ S.card) :
     List.Forall₂ (· ≤ ·) (modelWin c K) ((topWin S K).map (rk V))`,
  `topWin_last (h) (0 < K) (K ≤ S.card) : (topWin S K)[K-1] = S.max' h`.

## (b) Position-wise domination / goodness transfer
- `chainDem_forall₂ (hg : ∀ a a' b b', a ≤ a' → b ≤ b' → g a b ≤ g a' b') :
    Forall₂ (·≤·) c c' → Forall₂ (·≤·) (chainDem g c) (chainDem g c')`
- `length_chainDem`, `getElem_chainDem : (chainDem g c)[k] = g c[k] c[k+1]`, `chainDem_cons_cons`, `chainDem_append_single`
- `SubDom.refl/of_forall₂/of_sublist/append/cons/drop_cons/trans`
- `SubDom.dgood : DGood Δ ↑M → SubDom M A → DGood Δ ↑A`, `SubDom.good`
- `good_append_replicate : DGood e ↑M → (e = 0 ∨ e ≤ lam) → Good ↑(M ++ replicate e lam)`
- `goodList_iff_good m lam : Assembly.GoodList m lam ↔ Good ↑((List.range m).map fun d => (lam d : ℤ))`
- `IL_map : IL (l.map f) = (IL l).map f`, `IL_forall₂`, `getElem_IL : (IL l)[k] = l[ilIdx l.length k]`
- template `bridge_chain_dom (hUA : UA ⊆ U) (hj : j ≤ UA.card) (hk : k₀ ≤ UA.card) (hg mono) :
    Forall₂ (·≤·) (chainDem g (IL (modelWin k₀ j))) (chainDem g ((IL (topWin UA j)).map (rk U)))`

## (c) Lemma X
- `lemmaX_tau (hCV : C ⊆ V) (hD : (C ∩ D).card ≤ r) (hx : r < (C.filter fun c => x ≤ rk V c).card) :
    ∃ h : (C \ D).Nonempty, x ≤ rk V ((C \ D).max' h)`
- `lemmaX_tau_card (hCV) (hD) (hc : c ≤ C.card) (hr : r < c) : ∃ h, c - r ≤ rk V ((C \ D).max' h)`   (mode P)
- `card_filter_rk_ge (hCV) y : C.card - (y-1) ≤ (C.filter fun c => y ≤ rk V c).card`
- `lemmaX_u' (hSV : S ⊆ V) (P) [DecidablePred P] (hR : ∀ s ∈ S, rk V s < R)
    (hy : (y-1) + (V.filter fun v => y ≤ rk V v ∧ rk V v < R ∧ ¬ P v).card < S.card) :
    ∃ h : (S.filter P).Nonempty, y ≤ rk V ((S.filter P).max' h)`
- `lemmaX_u'_card (hSV) P (hR) (he : (V.filter fun v => ¬ P v).card ≤ e) (hy : (y-1) + e < S.card) : …same…` (mode P)
- `lemmaX_u'_top (hUA : UA ⊆ U) (hne) P
    (hy : (y-1) + (U.filter fun v => y ≤ rk U v ∧ rk U v < rk U (UA.max' hne) ∧ ¬ P v).card + 2 ≤ UA.card) :
    ∃ h : ((UA.erase (UA.max' hne)).filter P).Nonempty, y ≤ rk U (((UA.erase (UA.max' hne)).filter P).max' h)`

## (d) m-ranges (step 7)
- `IL_dom_gen` (light positions 2q+1<n, heavy positions 2q<n ⇒ first n entries of IL dominate)
- `IL_dom_prefix_list (hx : x.Pairwise (·≤·)) (hlen : y.length + s = x.length) (hy : ∀ i hi, x[s+i] ≤ y[i]) (k) (hk : k < y.length) :
    (IL x)[k] ≤ (IL y)[k]`
- `chainDem_subDom_prefix (hg) (hlen : c'.length ≤ c.length) (h : ∀ k hk, c[k] ≤ c'[k]) : SubDom (chainDem g c) (chainDem g c')`
- `IL_mrange_chain (hg) (hp : Forall₂ (·≤·) p p') (hx sorted) (hlen) (hy) : SubDom (chainDem g (p ++ IL x)) (chainDem g (p' ++ IL y))`
- `IL_last_prefix_list (hx) (hlen) (hy) (hy0 : 0 < y.length) : (IL x)[x.length-1] ≤ (IL y)[y.length-1]`

## (e) Lemma D (step 8)
- `IL_dom_ext (hlen : x.length ≤ y.length) (hlo : ∀ q, 2q+1 < |x| → x[q] ≤ y[q]) (hhi : ∀ q, 2q < |x| → x[|x|-1-q] ≤ y[|y|-1-q]) k (hk : k < |x|) : (IL x)[k] ≤ (IL y)[k]`
- `IL_dom_ext_sorted` (y sorted, x[i] ≤ y[i] ∀ i < |x|)
- `IL_extra_pair (hg) (hy sorted) (1 ≤ J₀) k (J₀-1 ≤ k) (k+1 < |y|) (hlam1 : lam ≤ g y[p] y[p+1]) (hlam2 : lam ≤ g y[p+1] y[p]) :
    lam ≤ g (IL y)[k] (IL y)[k+1]`,  p = (J₀-1)/2
- `lemmaD_index : 1 ≤ J₀ → max 1 (J₀/2) ≤ (J₀-1)/2 + 1`   (P2's c = max(1,⌊J₀/2⌋) is ≤ p+1)
- `chainDem_extend (hg) (hc : c ≠ []) (hlen : |c| ≤ |c'|) (h : ∀ k < |c|, c[k] ≤ c'[k]) (hlam : ∀ k, k+1 < |c'| → |c|-1 ≤ k → lam ≤ g c'[k] c'[k+1]) :
    Forall₂ (·≤·) (chainDem g c ++ replicate (|c'| - |c|) lam) (chainDem g c')`
- `lemmaD_IL (hg) (hy sorted) (1 ≤ |x|) (|x| < |y|) (hlo) (hhi) (hlam1) (hlam2) :
    Forall₂ (·≤·) (chainDem g (IL x) ++ replicate (|y| - |x|) lam) (chainDem g (IL y))`, and `lemmaD_IL_sorted`
- `IL_last_ext (hy sorted) (0 < |x|) (|x| ≤ |y|) (hlo ∀ i < |x|) : (IL x)[|x|-1] ≤ (IL y)[|y|-1]`
- `IL_last_free_profile b (2 ≤ |y|) (hy : ∀ i, i+1 < |y| → b+1+i ≤ y[i]) : b + (|y|+1)/2 ≤ (IL y)[|y|-1]`

## !! Finding for L6: P2's family-C UU pad is unsound for j0 = 2, w ≥ 1
crit.c `eval_diag`/`eval_diag_coarse`, shape UU: pad `lbETU(cch[L-1], bch[Lb-1])` with `Lb = j0-1`.
For j0 = 2, `bch = [klo]`, but at δ = r - rlo = 1 the actual bridge chain is `IL(f, u*) = (u*, f)`
whose last element f has rank only ≥ b+1 = klo-1 (example: ranks U_A = 1..6, u*=6, u'=5, f=4,
klo=5). Fix: in family C, UU, j0 = 2, w ≥ 1, use bridge rank b+1 (= klo-1) in the pad
(`IL_last_free_profile`). For j0 ≥ 3 and for TU the pad claim holds. See REPORT.md.
