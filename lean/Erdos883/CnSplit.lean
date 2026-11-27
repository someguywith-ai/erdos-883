import Erdos883.CnCheck3

/-!
# C(n), agent L11: splitting one `chkM3` check into several kernel checks

`chkM3 n C m` walks the whole `(D, R)` split tree for `m` in one `decide +kernel`; for large `n`
the kernel then needs more than 3 GB for the largest `m`. Here a subtree is checked on its own box:
`chkB3 n C m D0 D1 r0 r1 l` runs `chkT3` (CnCheck3) on the explicit token list `l`, and
`BoxOK n m D0 D1 r0 r1` says that every large `A ⊆ [1, n]` with `D0 ≤ Dd n A ≤ D1`,
`r0 ≤ Rr n A ≤ r1` supplies `m`. Boxes are glued along `D` (`boxOK_splitD`) or `R`
(`boxOK_splitR`), and the full box gives `SuppAll n m` (`suppAll_of_boxOK`). The soundness is
`chkT3_sound`; nothing here is evaluated.
-/

namespace Erdos883
namespace Cn

open Finset Assembly

/-- `chkT3` on an explicit subtree `l` for the box `[D0, D1] × [r0, r1]`. -/
def chkB3 (n : ℕ) (C : Cert) (m D0 D1 r0 r1 : ℕ) (l : List ℕ) : Bool :=
  (chkT3 n C.uL.length C.ev C.tt C.eu C.nu C.et m (l.length + 1) D0 D1 r0 r1 l).isSome

/-- Every large `A` whose `(Dd, Rr)` lies in the box supplies `m`. -/
def BoxOK (n m D0 D1 r0 r1 : ℕ) : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 n → f n < A.card → D0 ≤ Dd n A → Dd n A ≤ D1 → r0 ≤ Rr n A →
    Rr n A ≤ r1 → Supplies A m

/-- Every large `A ⊆ [1, n]` supplies `m`. -/
def SuppAll (n m : ℕ) : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 n → f n < A.card → Supplies A m

theorem boxOK_of_chkB3 {n : ℕ} {C : Cert} (hv : validB n C.uL C.tL = true)
    (h1 : checkSufB (cntNC (lEv n)) (tget C.ev) C.uL 0 = true)
    (h2 : checkSufB (cntNC (lT n)) (tget C.tt) C.uL 0 = true)
    (h3 : checkSufB (cntNC (lE n)) (tget C.eu) C.uL 0 = true)
    (h4 : checkSufB (ncL n) (tget C.nu) C.uL 0 = true)
    (h5 : checkSufB (cntNC (lE n)) (tget C.et) C.tL 0 = true) {m D0 D1 r0 r1 : ℕ}
    {l : List ℕ} (h : chkB3 n C m D0 D1 r0 r1 l = true) : BoxOK n m D0 D1 r0 r1 := by
  intro A hA hcard hD0 hD1 hr0 hr1
  have hv' := valid_of_validB hv
  have ht : TabsOK n C.uL C.tL (tabsOf C.ev C.tt C.eu C.nu C.et) := tabsOK_of_parts h1 h2 h3 h4 h5
  simp only [chkB3, Option.isSome_iff_exists] at h
  obtain ⟨rest, hrest⟩ := h
  exact chkT3_sound hv' ht hA hcard m _ _ _ _ _ _ _ hrest hD0 hD1 hr0 hr1

theorem boxOK_splitD {n m D0 D1 r0 r1 mid : ℕ} (hl : BoxOK n m D0 mid r0 r1)
    (hr : BoxOK n m (mid + 1) D1 r0 r1) : BoxOK n m D0 D1 r0 r1 := by
  intro A hA hcard hD0 hD1 hr0 hr1
  by_cases hc : Dd n A ≤ mid
  · exact hl A hA hcard hD0 hc hr0 hr1
  · exact hr A hA hcard (by omega) hD1 hr0 hr1

theorem boxOK_splitR {n m D0 D1 r0 r1 mid : ℕ} (hl : BoxOK n m D0 D1 r0 mid)
    (hr : BoxOK n m D0 D1 (mid + 1) r1) : BoxOK n m D0 D1 r0 r1 := by
  intro A hA hcard hD0 hD1 hr0 hr1
  by_cases hc : Rr n A ≤ mid
  · exact hl A hA hcard hD0 hD1 hr0 hc
  · exact hr A hA hcard hD0 hD1 (by omega) hr1

/-- The full box: `Dd n A ≤ |uL| ≤ N` and `Rr n A ≤ (n + 3) / 6 ≤ R`. -/
theorem suppAll_of_boxOK {n m N R : ℕ} {C : Cert} (hv : validB n C.uL C.tL = true)
    (hN : C.uL.length ≤ N) (hR : (n + 3) / 6 ≤ R) (h : BoxOK n m 0 N 0 R) : SuppAll n m := by
  intro A hA hcard
  have hv' := valid_of_validB hv
  have hkc := key_count hA hcard
  have hSlen := S_length hv' hA (n := n) (uL := C.uL) (tL := C.tL)
  have hSle := S_length_le hv' (A := A)
  have hRle : Rr n A ≤ (n + 3) / 6 := by
    rw [← card_tts]; exact card_le_card sdiff_subset
  exact h A hA hcard (Nat.zero_le _) (by omega) (Nat.zero_le _) (by omega)

theorem suppAll_of_chkM3 {n : ℕ} {C : Cert} (hv : validB n C.uL C.tL = true)
    (h1 : checkSufB (cntNC (lEv n)) (tget C.ev) C.uL 0 = true)
    (h2 : checkSufB (cntNC (lT n)) (tget C.tt) C.uL 0 = true)
    (h3 : checkSufB (cntNC (lE n)) (tget C.eu) C.uL 0 = true)
    (h4 : checkSufB (ncL n) (tget C.nu) C.uL 0 = true)
    (h5 : checkSufB (cntNC (lE n)) (tget C.et) C.tL 0 = true) {m : ℕ}
    (hm : chkM3 n C m = true) : SuppAll n m :=
  supplies_of_chkM3 hv h1 h2 h3 h4 h5 hm

/-- The statement at `n` from `SuppAll n m` for every `1 ≤ m ≤ n / 6`. -/
theorem statement_of_suppAll {n : ℕ} (hm : ∀ m, 1 ≤ m → m ≤ n / 6 → SuppAll n m) :
    ∀ A : Finset ℕ, A ⊆ Icc 1 n → f n < A.card → ∀ m, 1 ≤ m → m ≤ n / 6 →
      HasCycle A (2 * m + 1) :=
  fun A hA hc m hm1 hm2 => hasCycle_of_supplies lemmaGStatement_cn (hm m hm1 hm2 A hA hc)

/-- The statement at `n` for a single `m` (the new top `m` when `6 ∣ n`). -/
theorem statement_one_suppAll {n m : ℕ} (hm : SuppAll n m) :
    ∀ A : Finset ℕ, A ⊆ Icc 1 n → f n < A.card → HasCycle A (2 * m + 1) :=
  fun A hA hc => hasCycle_of_supplies lemmaGStatement_cn (hm A hA hc)

end Cn
end Erdos883
