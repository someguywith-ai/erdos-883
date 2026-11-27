import Erdos883.MidSpec
import Erdos883.AsymBoundary

/-!
# Mid range: the proved reductions (F1)

Everything here is proved (no `sorry`, standard axioms). It does **not** import `Erdos883.Main`
(the statement up to `4800` enters as the hypothesis `hlow`); `MidFinal.lean` instantiates it
with `erdos883_upTo_4800`.

* `iv_cover`         : every `n ∈ [4801, 81578)` lies in one of M1's seven intervals.
* `ivConsts_ok`      : the constants `e = 2^{W₂(N₂)}`, `W = 4` of every interval are honest.
* `midNonBoundary_of`: the three mid regimes give every non-boundary instance at `N ∈ [4801, 81578)`.
* `midReduction_holds : MidReduction` — **`MainConjectureUpTo 4800` + the three mid regimes +
  `AsymTop` ⇒ `MainConjecture`**: reduction to `|A| = f(n)+1`, triangle case (Theorem P),
  boundary points by M3's Case K (unconditional) and Case R (`n' = 6⌊n/6⌋+2 ∈ [n-3, n)`, which
  lands in `n' ≤ 4800`, in the mid range, or above `81578`), box cover `exists_box`.
* `midRegimeBox_of`, `midRegimeStrip_of`, `midRegimeSmallKappa_of`: certificate + soundness ⇒
  regime (Lemma G and cycle assembly are proved).
* **`mainConjecture_of_open`**: `MainConjecture` from `MainConjectureUpTo 4800`, the four open
  asymptotic propositions of `asymTop_of_remaining'`, and the six open mid propositions
  `MidBoxCerts`, `MidBoxSound`, `MidStripCerts`, `MidStripSound`, `MidSmallKCerts`,
  `MidSmallKSound`.
-/

namespace Erdos883.Mid

open Finset Erdos883.Sieve Erdos883.Assembly Erdos883.Cn Erdos883.Asym

/-! ## Interval cover and constants -/

theorem iv_cover (n : ℕ) (h1 : NStar ≤ n) (h2 : n < n0) : ∃ I ∈ ivs, InIv I n := by
  unfold NStar at h1; unfold n0 at h2
  simp only [ivs, List.mem_cons, List.not_mem_nil, or_false, InIv, exists_eq_or_imp,
    exists_eq_left]
  omega

theorem not_split_6544 : ¬ Split 6544 7 := by decide +kernel
theorem not_split_33648 : ¬ Split 33648 8 := by decide +kernel
theorem not_split_81578 : ¬ Split 81578 9 := by decide +kernel
theorem prod5_gt : 81578 < ∏ i ∈ range 5, Sieve.L i := by decide +kernel

lemma not_split_mono {n N m : ℕ} (h : n ≤ N) (hs : ¬ Split N m) : ¬ Split n m := by
  rintro ⟨I, hI, h1, h2⟩
  exact hs ⟨I, hI, h1.trans h, h2.trans h⟩

lemma constsOK_of {N1 N2 e W w2 : ℕ} (hw2 : w2 ≤ 11) (hs : ¬ Split N2 (w2 + 1))
    (he : 2 ^ w2 ≤ e) (hN : N2 ≤ 81578) (hW : 4 ≤ W) : IvConstsOK ⟨N1, N2, e, W⟩ := by
  show (∀ a b : ℕ, a ≠ 0 → b ≠ 0 → a ≤ N2 → b ≤ N2 → 2 ^ omega5 (a * b) ≤ e) ∧
    (∀ a : ℕ, a ≠ 0 → a ≤ N2 → omega5 a ≤ W)
  refine ⟨fun a b ha hb haN hbN => ?_, fun a ha haN => ?_⟩
  · have := omega5_mul_lt_of_not_split N2 (w2 + 1) (by unfold Sieve.K; omega) hs a b ha hb haN hbN
    exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) he
  · have := omega5_lt_of_prod_gt 81578 5 (by unfold Sieve.K; omega) prod5_gt a ha (by omega)
    omega

theorem ivConsts_ok : ∀ I ∈ ivs, IvConstsOK I := by
  intro I hI
  simp only [ivs, List.mem_cons, List.not_mem_nil, or_false] at hI
  rcases hI with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact constsOK_of (w2 := 6) (by norm_num) not_split_6544 (by norm_num) (by norm_num) le_rfl
  · exact constsOK_of (w2 := 7) (by norm_num) (not_split_mono (by norm_num) not_split_33648)
      (by norm_num) (by norm_num) le_rfl
  · exact constsOK_of (w2 := 7) (by norm_num) (not_split_mono (by norm_num) not_split_33648)
      (by norm_num) (by norm_num) le_rfl
  · exact constsOK_of (w2 := 7) (by norm_num) (not_split_mono (by norm_num) not_split_33648)
      (by norm_num) (by norm_num) le_rfl
  · exact constsOK_of (w2 := 7) (by norm_num) not_split_33648 (by norm_num) (by norm_num) le_rfl
  · exact constsOK_of (w2 := 8) (by norm_num) (not_split_mono (by norm_num) not_split_81578)
      (by norm_num) (by norm_num) le_rfl
  · exact constsOK_of (w2 := 8) (by norm_num) not_split_81578 (by norm_num) le_rfl le_rfl

/-! ## Regimes from certificates -/

theorem midRegimeBox_of (hC : MidBoxCerts) (hS : MidBoxSound) : MidRegimeBox := by
  intro n h1 h2 A m hI hk hr ia ib ic hg hns hin
  obtain ⟨I, hIv, hn⟩ := iv_cover n h1 h2
  obtain ⟨mdl, hv, hp⟩ := hC I hIv
  exact hasCycle_of_supplies lemmaGStatement_holds
    (hS I hIv (ivConsts_ok I hIv) mdl hv ia ib ic hg hns (hp ia ib ic hg hns) n hn A m hI hk hr hin)

theorem midRegimeStrip_of (hC : MidStripCerts) (hS : MidStripSound) : MidRegimeStrip := by
  intro n h1 h2 A m hI hk hr ia ib ic hg hst hin
  obtain ⟨I, hIv, hn⟩ := iv_cover n h1 h2
  obtain ⟨mdl, hv, hp⟩ := hC I hIv
  have hia : 1 ≤ ia ∧ ia ≤ 19 := by
    obtain ⟨g1, -, -, g4, -⟩ := hg; obtain ⟨s1, -⟩ := hst; omega
  exact hasCycle_of_supplies lemmaGStatement_holds
    (hS I hIv (ivConsts_ok I hIv) mdl hv ia ib ic hg hst (hp ia hia.1 hia.2) n hn A m hI hk hr hin)

theorem midRegimeSmallKappa_of (hC : MidSmallKCerts) (hS : MidSmallKSound) :
    MidRegimeSmallKappa := by
  intro n h1 h2 A m hI hs
  obtain ⟨I, hIv, hn⟩ := iv_cover n h1 h2
  obtain ⟨mdl, hv, hp⟩ := hC I hIv
  exact hasCycle_of_supplies lemmaGStatement_holds
    (hS I hIv (ivConsts_ok I hIv) mdl hv hp n hn A m hI hs)

/-! ## The reduction -/

/-- Every non-boundary instance at `N ∈ [4801, 81578)` contains `C_{2m+1}`. -/
theorem midNonBoundary_of (hS : MidRegimeSmallKappa) (hSt : MidRegimeStrip) (hB : MidRegimeBox)
    {N : ℕ} (h1 : NStar ≤ N) (h2 : N < n0) (A : Finset ℕ) (m : ℕ) (hI : Inst N A m)
    (hk : 3 * kA A ≤ N) (hr : 6 * Rr N A ≤ N) : HasCycle A (2 * m + 1) := by
  have hN0 : 0 < N := by unfold NStar at h1; omega
  by_cases hsmall : 120 * kA A < N
  · exact hS N h1 h2 A m hI hsmall
  push Not at hsmall
  obtain ⟨ia, ib, ic, hg, hin⟩ := exists_box N A m hN0 hI hsmall hk hr
  by_cases hstrip : StripBox ia ib ic
  · exact hSt N h1 h2 A m hI hk hr ia ib ic hg hstrip hin
  · exact hB N h1 h2 A m hI hk hr ia ib ic hg hstrip hin

/-- The non-boundary statement at any `N`, given all three ranges. -/
theorem nonBoundary_all (hlow : MainConjectureUpTo 4800) (hS : MidRegimeSmallKappa)
    (hSt : MidRegimeStrip) (hB : MidRegimeBox) (hA : AsymTop) {N : ℕ} (A : Finset ℕ) (m : ℕ)
    (hI : Inst N A m) (hk : 3 * kA A ≤ N) (hr : 6 * Rr N A ≤ N) : HasCycle A (2 * m + 1) := by
  obtain ⟨hAs, hc, hm2, hmn⟩ := hI
  by_cases h1 : N ≤ 4800
  · exact hlow N h1 A hAs (by omega) m (by omega) hmn
  by_cases h2 : n0 ≤ N
  · exact hA N h2 A hAs (by omega) m (by omega) hmn
  exact midNonBoundary_of hS hSt hB (by unfold NStar; omega) (by omega) A m ⟨hAs, hc, hm2, hmn⟩ hk hr

/-- **The reduction**: `MainConjectureUpTo 4800` + mid regimes + `AsymTop` ⇒ `MainConjecture`. -/
theorem midReduction_holds : MidReduction := by
  intro hlow hS hSt hB hA n A hAs hc m hm1 hmn
  obtain ⟨A', hA'A, hA'c⟩ := exists_subset_card_eq (s := A) (n := f n + 1) (by omega)
  apply hasCycle_mono' hA'A
  have hA'sub : A' ⊆ Icc 1 n := hA'A.trans hAs
  rcases (show m = 1 ∨ 2 ≤ m by omega) with rfl | hm2
  · exact mainConjectureAt_one n A' hA'sub (by omega) hmn
  have hI : Inst n A' m := ⟨hA'sub, hA'c, hm2, hmn⟩
  by_cases hK : n < 3 * kA A'
  · exact caseK hI hK
  by_cases hR : n < 6 * Rr n A'
  · exact caseR hI hR (fun A'' hI'' hk hr => nonBoundary_all hlow hS hSt hB hA A'' m hI'' hk hr)
  push Not at hK hR
  exact nonBoundary_all hlow hS hSt hB hA A' m hI hK hR

/-! ## Main assembly -/

/-- **`MainConjecture` from the open propositions.** Asymptotic (`n ≥ 81578`): the four
hypotheses of `asymTop_of_remaining'`. Mid range (`4801 ≤ n < 81578`): certificates and
soundness for the box, strip and small-`κ` regimes. Low range: `hlow` (proved as
`erdos883_upTo_4800`, see `MidFinal.lean`). -/
theorem mainConjecture_of_open (hlow : MainConjectureUpTo 4800)
    (hAS : RegimeSmallKappa) (hASt : RegimeStrip) (hAc : BoxCertificates) (hAs : BoxSound)
    (hBC : MidBoxCerts) (hBS : MidBoxSound) (hSC : MidStripCerts) (hSS : MidStripSound)
    (hKC : MidSmallKCerts) (hKS : MidSmallKSound) : MainConjecture :=
  midReduction_holds hlow (midRegimeSmallKappa_of hKC hKS) (midRegimeStrip_of hSC hSS)
    (midRegimeBox_of hBC hBS) (asymTop_of_remaining' hAS hASt hAc hAs)

end Erdos883.Mid
