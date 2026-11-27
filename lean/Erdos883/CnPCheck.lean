import Erdos883.CnPRho
import Erdos883.SieveW
import Erdos883.CnCheck

/-!
# Mode P of C(n), agent L10: a verified checker with sieve (product-form) pool bounds

`cnCheckP nL nH C` checks one certificate `C` for **all** `n ∈ [nL, nH]` at once.

* Ranks: `C.uL`, `C.tL` list the units / `T`-elements of `[1, nH]` (any order; `validB`).
* `ρ` thresholds: packed tables `C.QU`, `C.QT` with `qv Q a / 2^32 ≤ ρ₅(x)` for every `x` of
  rank `≥ a` (`checkLo`, using the trial-division lower bound `rhoAB`).
* `ω` data: `C.W`, `C.W2` with `nH < ∏_{i ≤ W} L i` and `¬ Split nH (W2+1)` (agent L4's
  `omega5_lt_of_prod_gt`, `omega5_mul_lt_of_not_split`).
* Pool bounds (agent L4's `LEv_lower`, `LT_lower`, `LE_lower`, `LT1_lower`, `LU1_lower`), with
  the main term at the bottom `nE` of the relevant `n`-range and the errors at `nH`:
  `⌊(nE ρ_a ρ_b / 2 - 2^{W2-1})⌋` etc., computed exactly in `ℕ` (`lbEv`, `lbT`, `lbE`, `lt1`,
  `lu1`).
* Strategies and cover trees exactly as in agent L6's `cnCheck` (Erdos883/CnCheck.lean): single
  `m`, leaf boxes `[D0,D1] × [r0,r1]`, shapes TU / UU / UU0, families A/B. Agent L6's
  `exists_TU`, `exists_UU` are reused unchanged (applied to the rank lists filtered to `[1,n]`).

Main results: `leafP_sound`, `chkTP_sound`, `cnCheckP_sound`, `statement_of_cnCheckP`,
`statement_of_partsP`, `statement_one_mP`.
-/

namespace Erdos883
namespace CnP

open Finset Assembly Erdos883.Cn Erdos883.Sieve

/-! ## The bounds, in `ℕ` -/

def lbEv (nL W2 a b : ℕ) : ℕ := (nL * a * b - 2 ^ W2 * 2 ^ 64) / (2 * 2 ^ 64)
def lbT (nL W2 a b : ℕ) : ℕ := (nL * a * b - 3 * 2 ^ W2 * 2 ^ 64) / (6 * 2 ^ 64)
def lbE (nL W2 a b : ℕ) : ℕ := (nL * a * b - 2 * 2 ^ W2 * 2 ^ 64) / (3 * 2 ^ 64)
def lt1 (nL W a : ℕ) : ℕ := (nL * a - 3 * 2 ^ W * 2 ^ 32) / (6 * 2 ^ 32)
def lu1 (nL W a : ℕ) : ℕ := (nL * a - 2 * 2 ^ W * 2 ^ 32) / (3 * 2 ^ 32)

theorem floor_lb {P E D c : ℕ} (hD : 0 < D) (h : (P : ℚ) - E ≤ c * D) : (P - E) / D ≤ c := by
  apply Nat.div_le_of_le_mul
  rcases le_or_gt E P with hEP | hEP
  · have : ((P - E : ℕ) : ℚ) ≤ ((D * c : ℕ) : ℚ) := by
      rw [Nat.cast_sub hEP]; push_cast; linarith
    exact_mod_cast this
  · rw [Nat.sub_eq_zero_of_le hEP.le]; exact Nat.zero_le _

theorem cast_mono3 {nL n a b : ℕ} (h : nL ≤ n) : (nL : ℚ) * a * b ≤ n * a * b := by
  have : (nL : ℚ) ≤ n := by exact_mod_cast h
  have ha : (0 : ℚ) ≤ a := by positivity
  have hb : (0 : ℚ) ≤ b := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this ha) hb

theorem cast_mono2 {nL n a : ℕ} (h : nL ≤ n) : (nL : ℚ) * a ≤ n * a := by
  have : (nL : ℚ) ≤ n := by exact_mod_cast h
  exact mul_le_mul_of_nonneg_right this (by positivity)

section counts
variable {n nL u v W a b : ℕ}

theorem cntEv_ge (hnL : nL ≤ n) (hu0 : u ≠ 0) (hv0 : v ≠ 0) (hu : Nat.Coprime u 6)
    (hv : Nat.Coprime v 6) (ha : (a : ℚ) / 2 ^ 32 ≤ rho5 u) (hb : (b : ℚ) / 2 ^ 32 ≤ rho5 v)
    (hW : omega5 (u * v) ≤ W) :
    lbEv nL W a b ≤ ((Icc 1 n).filter fun x => Ev x ∧ Nat.Coprime x (u * v)).card := by
  have h := LEv_lower n u v W ((a : ℚ) / 2 ^ 32) ((b : ℚ) / 2 ^ 32) hu0 hv0 hu hv
    ⟨by positivity, ha⟩ ⟨by positivity, hb⟩ hW
  apply floor_lb (by positivity)
  have e : (n : ℚ) * a * b - 2 ^ W * 2 ^ 64 =
      ((n / 2 : ℚ) * (a / 2 ^ 32) * (b / 2 ^ 32) - 2 ^ W / 2) * (2 * 2 ^ 64) := by ring
  have h2 := mul_le_mul_of_nonneg_right h (show (0 : ℚ) ≤ 2 * 2 ^ 64 by positivity)
  have h3 := cast_mono3 (a := a) (b := b) hnL
  push_cast
  linarith

theorem cntT_ge (hnL : nL ≤ n) (hu0 : u ≠ 0) (hv0 : v ≠ 0) (hu : Nat.Coprime u 6)
    (hv : Nat.Coprime v 6) (ha : (a : ℚ) / 2 ^ 32 ≤ rho5 u) (hb : (b : ℚ) / 2 ^ 32 ≤ rho5 v)
    (hW : omega5 (u * v) ≤ W) :
    lbT nL W a b ≤ ((Icc 1 n).filter fun x => Tc x ∧ Nat.Coprime x (u * v)).card := by
  have h := LT_lower n u v W ((a : ℚ) / 2 ^ 32) ((b : ℚ) / 2 ^ 32) hu0 hv0 hu hv
    ⟨by positivity, ha⟩ ⟨by positivity, hb⟩ hW
  apply floor_lb (by positivity)
  have e : (n : ℚ) * a * b - 3 * 2 ^ W * 2 ^ 64 =
      ((n / 6 : ℚ) * (a / 2 ^ 32) * (b / 2 ^ 32) - 2 ^ W / 2) * (6 * 2 ^ 64) := by ring
  have h2 := mul_le_mul_of_nonneg_right h (show (0 : ℚ) ≤ 6 * 2 ^ 64 by positivity)
  have h3 := cast_mono3 (a := a) (b := b) hnL
  push_cast
  linarith

theorem cntE_ge (hnL : nL ≤ n) (hu0 : u ≠ 0) (hv0 : v ≠ 0) (hu : Nat.Coprime u 2)
    (hv : Nat.Coprime v 2) (ha : (a : ℚ) / 2 ^ 32 ≤ rho5 u) (hb : (b : ℚ) / 2 ^ 32 ≤ rho5 v)
    (hW : omega5 (u * v) ≤ W) :
    lbE nL W a b ≤ ((Icc 1 n).filter fun x => Ec x ∧ Nat.Coprime x (u * v)).card := by
  have h := LE_lower n u v W ((a : ℚ) / 2 ^ 32) ((b : ℚ) / 2 ^ 32) hu0 hv0 hu hv
    ⟨by positivity, ha⟩ ⟨by positivity, hb⟩ hW
  apply floor_lb (by positivity)
  have e : (n : ℚ) * a * b - 2 * 2 ^ W * 2 ^ 64 =
      ((n / 3 : ℚ) * (a / 2 ^ 32) * (b / 2 ^ 32) - 2 / 3 * 2 ^ W) * (3 * 2 ^ 64) := by ring
  have h2 := mul_le_mul_of_nonneg_right h (show (0 : ℚ) ≤ 3 * 2 ^ 64 by positivity)
  have h3 := cast_mono3 (a := a) (b := b) hnL
  push_cast
  linarith

theorem cntT1_ge (hnL : nL ≤ n) (hu0 : u ≠ 0) (hu : Nat.Coprime u 6)
    (ha : (a : ℚ) / 2 ^ 32 ≤ rho5 u) (hW : omega5 u ≤ W) :
    lt1 nL W a ≤ ((Icc 1 n).filter fun x => Tc x ∧ Nat.Coprime x u).card := by
  have h := LT1_lower n u W ((a : ℚ) / 2 ^ 32) hu0 hu ha hW
  apply floor_lb (by positivity)
  have e : (n : ℚ) * a - 3 * 2 ^ W * 2 ^ 32 =
      ((n / 6 : ℚ) * (a / 2 ^ 32) - 2 ^ W / 2) * (6 * 2 ^ 32) := by ring
  have h2 := mul_le_mul_of_nonneg_right h (show (0 : ℚ) ≤ 6 * 2 ^ 32 by positivity)
  have h3 := cast_mono2 (a := a) hnL
  push_cast
  linarith

theorem cntU1_ge (hnL : nL ≤ n) (hu0 : u ≠ 0)
    (ha : (a : ℚ) / 2 ^ 32 ≤ rho5 u) (hW : omega5 u ≤ W) :
    lu1 nL W a ≤ ((Icc 1 n).filter fun x => Uc x ∧ Nat.Coprime x u).card := by
  have h := LU1_lower n u W ((a : ℚ) / 2 ^ 32) hu0 ha hW
  apply floor_lb (by positivity)
  have e : (n : ℚ) * a - 2 * 2 ^ W * 2 ^ 32 =
      ((n / 3 : ℚ) * (a / 2 ^ 32) - 2 / 3 * 2 ^ W) * (3 * 2 ^ 32) := by ring
  have h2 := mul_le_mul_of_nonneg_right h (show (0 : ℚ) ≤ 3 * 2 ^ 32 by positivity)
  have h3 := cast_mono2 (a := a) hnL
  push_cast
  linarith

end counts

/-! ## Rank lists and thresholds -/

def qd (QU QT : ℕ) (p : Bool × ℕ) : ℕ := if p.1 then qv QT p.2 else qv QU p.2

def RhoOK (uL tL : List ℕ) (QU QT : ℕ) : Prop :=
  (∀ a x, x ∈ uL.drop a → (qv QU a : ℚ) / 2 ^ 32 ≤ rho5 x) ∧
    (∀ a x, x ∈ tL.drop a → (qv QT a : ℚ) / 2 ^ 32 ≤ rho5 x)

theorem qd_le {uL tL : List ℕ} {QU QT x : ℕ} {p : Bool × ℕ} (hR : RhoOK uL tL QU QT)
    (h : RelD uL tL x p) : (qd QU QT p : ℚ) / 2 ^ 32 ≤ rho5 x := by
  unfold RelD at h; unfold qd
  split_ifs at h ⊢
  · exact hR.2 _ _ h
  · exact hR.1 _ _ h

theorem cop6_of {x : ℕ} (h : x % 6 = 1 ∨ x % 6 = 5) : Nat.Coprime x 6 := by
  rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec]
  rcases h with h | h <;> rw [h] <;> rfl

theorem cop2_of {x : ℕ} (h : x % 2 = 1) : Nat.Coprime x 2 := by
  rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, h]; rfl

/-- Facts about an element described by a descriptor. -/
theorem relD_props {nH : ℕ} {uL tL : List ℕ} (hv : Valid nH uL tL) {x : ℕ} {p : Bool × ℕ}
    (h : RelD uL tL x p) :
    x ≠ 0 ∧ x ≤ nH ∧ Nat.Coprime x 2 ∧ (p.1 = false → Nat.Coprime x 6) := by
  unfold RelD at h
  split_ifs at h with hp
  · have := (hv.2.2.2 x).1 (List.mem_of_mem_drop h)
    simp only [tts, mem_filter, mem_Icc] at this
    exact ⟨by omega, this.1.2, cop2_of (by omega), fun h' => by simp [hp] at h'⟩
  · have := (hv.2.2.1 x).1 (List.mem_of_mem_drop h)
    simp only [uns, mem_filter, mem_Icc] at this
    exact ⟨by omega, this.1.2, cop2_of (by omega), fun _ => cop6_of this.2⟩

/-! ## The model and the generic demand bound -/

def modelP (nL W2 QU QT D1 pen tE : ℕ) (bm : ℕ → Bool × ℕ) (d : ℕ) : ℕ :=
  if d < tE then lbE nL W2 (qd QU QT (bm d)) (qd QU QT (bm (d + 1))) - D1
  else if (bm d).1 = false ∧ (bm (d + 1)).1 = false then
    (lbEv nL W2 (qd QU QT (bm d)) (qd QU QT (bm (d + 1))) - D1) +
      (lbT nL W2 (qd QU QT (bm d)) (qd QU QT (bm (d + 1))) - pen)
  else 0

theorem card_sub_le_inter {S0 C : Finset ℕ} (A : Finset ℕ) (h : S0 ⊆ C) :
    S0.card - (C \ A).card ≤ (S0 ∩ A).card := by
  have h1 : S0 \ A ⊆ C \ A := sdiff_subset_sdiff h le_rfl
  have h2 := card_le_card h1
  have h3 := card_sdiff_add_card_inter S0 A
  omega

theorem coprime_mul_iff' {x u v : ℕ} : Nat.Coprime x (u * v) ↔ Nat.Coprime u x ∧ Nat.Coprime x v := by
  rw [Nat.coprime_mul_iff_right, Nat.coprime_comm (n := x)]

/-- **Generic demand bound (product form).** -/
theorem modelP_le {n nL nH : ℕ} {uL tL : List ℕ} {QU QT W2 : ℕ} (hv : Valid nH uL tL)
    (hR : RhoOK uL tL QU QT)
    (hW2 : ∀ u v, u ≠ 0 → v ≠ 0 → u ≤ nH → v ≤ nH → omega5 (u * v) ≤ W2) (hnL : nL ≤ n)
    {A : Finset ℕ} (b : ℕ → ℕ) (bm : ℕ → Bool × ℕ) (tE : ℕ) (blk : Finset ℕ) {D1 pen : ℕ}
    (hD : Dd n A ≤ D1) (hpen : Rr n A + blk.card ≤ pen) (d : ℕ)
    (h0 : RelD uL tL (b d) (bm d)) (h1 : RelD uL tL (b (d + 1)) (bm (d + 1))) :
    modelP nL W2 QU QT D1 pen tE bm d ≤ (demand A b tE blk d).card := by
  obtain ⟨p0, p0n, p0c2, p0c6⟩ := relD_props hv h0
  obtain ⟨p1, p1n, p1c2, p1c6⟩ := relD_props hv h1
  have q0 := qd_le hR h0
  have q1 := qd_le hR h1
  have hW := hW2 _ _ p0 p1 p0n p1n
  unfold modelP demand PosClass
  by_cases hd : d < tE
  · rw [if_pos hd]
    simp only [if_pos hd]
    have hc := cntE_ge hnL p0 p1 p0c2 p1c2 q0 q1 hW (n := n)
    have hS0 : ((Icc 1 n).filter fun x => Ec x ∧ Nat.Coprime x (b d * b (d + 1))) ⊆ ens n := by
      intro x hx; rw [Finset.mem_filter] at hx; unfold ens; rw [Finset.mem_filter]
      exact ⟨hx.1, hx.2.1⟩
    have hsub : ((Icc 1 n).filter fun x => Ec x ∧ Nat.Coprime x (b d * b (d + 1))) ∩ A ⊆
        A.filter fun x => IsE x ∧ Nat.Coprime (b d) x ∧ Nat.Coprime x (b (d + 1)) := by
      intro x hx
      rw [Finset.mem_inter, Finset.mem_filter] at hx
      rw [Finset.mem_filter]
      exact ⟨hx.2, hx.1.2.1, coprime_mul_iff'.1 hx.1.2.2⟩
    have h2 := card_sub_le_inter A hS0
    have h3 := card_le_card hsub
    have hs : (ens n \ A).card ≤ Dd n A := card_le_card (sdiff_subset_sdiff (ens_subset_evs n) le_rfl)
    omega
  · rw [if_neg hd]
    simp only [if_neg hd]
    split_ifs with hU
    · obtain ⟨hU0, hU1⟩ := hU
      have c0 := p0c6 hU0
      have c1 := p1c6 hU1
      have hc1 := cntEv_ge hnL p0 p1 c0 c1 q0 q1 hW (n := n)
      have hc2 := cntT_ge hnL p0 p1 c0 c1 q0 q1 hW (n := n)
      generalize hS1 : ((Icc 1 n).filter fun x => Ev x ∧ Nat.Coprime x (b d * b (d + 1))) = S1 at hc1
      generalize hS2 : ((Icc 1 n).filter fun x => Tc x ∧ Nat.Coprime x (b d * b (d + 1))) = S2 at hc2
      have m1 : ∀ x, x ∈ S1 ↔ (x ∈ Icc 1 n ∧ Ev x ∧ Nat.Coprime x (b d * b (d + 1))) := by
        intro x; rw [← hS1, Finset.mem_filter]
      have m2 : ∀ x, x ∈ S2 ↔ (x ∈ Icc 1 n ∧ Tc x ∧ Nat.Coprime x (b d * b (d + 1))) := by
        intro x; rw [← hS2, Finset.mem_filter]
      have hS1e : S1 ⊆ evs n := by
        intro x hx; rw [m1] at hx; unfold evs; rw [Finset.mem_filter]
        unfold Ev at hx; exact ⟨hx.1, by omega⟩
      have hS2e : S2 \ blk ⊆ tts n := by
        intro x hx; rw [Finset.mem_sdiff, m2] at hx; unfold tts; rw [Finset.mem_filter]
        exact ⟨hx.1.1, hx.1.2.1⟩
      have hsub : (S1 ∩ A) ∪ ((S2 \ blk) ∩ A) ⊆ A.filter fun x => IsLink blk x ∧
          Nat.Coprime (b d) x ∧ Nat.Coprime x (b (d + 1)) := by
        intro x hx
        rw [Finset.mem_filter]
        rw [Finset.mem_union, Finset.mem_inter, Finset.mem_inter, Finset.mem_sdiff, m1, m2] at hx
        rcases hx with ⟨⟨-, h2, h3⟩, hA⟩ | ⟨⟨⟨-, h2, h3⟩, hb⟩, hA⟩
        · unfold Ev at h2; exact ⟨hA, Or.inl (by omega), coprime_mul_iff'.1 h3⟩
        · exact ⟨hA, Or.inr ⟨h2, hb⟩, coprime_mul_iff'.1 h3⟩
      have hdisj : Disjoint (S1 ∩ A) ((S2 \ blk) ∩ A) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_inter, m1] at hx1
        rw [Finset.mem_inter, Finset.mem_sdiff, m2] at hx2
        unfold Ev at hx1; unfold Tc at hx2
        omega
      have hc := card_le_card hsub
      rw [card_union_of_disjoint hdisj] at hc
      have e1 := card_sub_le_inter A hS1e
      have e2 := card_sub_le_inter A hS2e
      have e3 : S2.card - blk.card ≤ (S2 \ blk).card := le_card_sdiff blk S2
      have e4 : (tts n \ A).card = Rr n A := rfl
      unfold Dd at hD
      omega
    · exact Nat.zero_le _

/-! ## Moving between rank lists and descriptors -/

theorem relD_mono {uL tL uL' tL' : List ℕ} (hu : uL'.Sublist uL) (ht : tL'.Sublist tL)
    {x : ℕ} {p p' : Bool × ℕ} (h1 : p'.1 = p.1) (h2 : p'.2 ≤ p.2) (h : RelD uL' tL' x p) :
    RelD uL tL x p' := by
  unfold RelD at h ⊢
  rw [h1]
  split_ifs at h ⊢
  · exact mem_drop_of_le h2 ((ht.drop _).subset h)
  · exact mem_drop_of_le h2 ((hu.drop _).subset h)

theorem bmTU_mono {NT NT' r1 k0 j t X i : ℕ} (h : NT' ≤ NT) :
    (bmTU NT' r1 k0 j t X i).1 = (bmTU NT r1 k0 j t X i).1 ∧
      (bmTU NT' r1 k0 j t X i).2 ≤ (bmTU NT r1 k0 j t X i).2 := by
  unfold bmTU; split_ifs <;> simp <;> omega

theorem bmUU_mono {NT NT' r1 k0 j t Y i : ℕ} (h : NT' ≤ NT) :
    (bmUU NT' r1 k0 j t Y i).1 = (bmUU NT r1 k0 j t Y i).1 ∧
      (bmUU NT' r1 k0 j t Y i).2 ≤ (bmUU NT r1 k0 j t Y i).2 := by
  unfold bmUU; split_ifs <;> simp <;> omega

/-- Restricting rank lists for `[1, nH]` to `[1, n]`. -/
theorem valid_filter {n nH : ℕ} {uL tL : List ℕ} (hv : Valid nH uL tL) (hn : n ≤ nH) :
    Valid n (uL.filter fun x => decide (x ≤ n)) (tL.filter fun x => decide (x ≤ n)) := by
  refine ⟨hv.1.filter _, hv.2.1.filter _, fun x => ?_, fun x => ?_⟩
  · rw [List.mem_filter, hv.2.2.1 x]
    simp only [uns, mem_filter, mem_Icc, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨⟨h1, -⟩, h3⟩, h4⟩; exact ⟨⟨h1, h4⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨⟨h1, by omega⟩, h3⟩, h2⟩
  · rw [List.mem_filter, hv.2.2.2 x]
    simp only [tts, mem_filter, mem_Icc, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨⟨h1, -⟩, h3⟩, h4⟩; exact ⟨⟨h1, h4⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨⟨h1, by omega⟩, h3⟩, h2⟩

theorem card_uns_eq {n : ℕ} {uL : List ℕ} {tL : List ℕ} (hv : Valid n uL tL) :
    (uns n).card = uL.length := by
  rw [← List.toFinset_card_of_nodup hv.1]
  congr 1; ext x; rw [List.mem_toFinset, hv.2.2.1 x]

theorem hc_add_cop (C : Finset ℕ) (u : ℕ) :
    hc C u + (C.filter fun x => Nat.Coprime u x).card = C.card := by
  unfold hc
  have := Finset.card_filter_add_card_filter_not (s := C) (fun x => Nat.Coprime u x)
  omega

theorem tts_cop_eq (n u : ℕ) : ((Icc 1 n).filter fun x => Tc x ∧ Nat.Coprime x u) =
    (tts n).filter fun x => Nat.Coprime u x := by
  ext x; unfold tts Tc; rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3.symm⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3.symm⟩

theorem uns_cop_eq (n u : ℕ) : ((Icc 1 n).filter fun x => Uc x ∧ Nat.Coprime x u) =
    (uns n).filter fun x => Nat.Coprime u x := by
  ext x; unfold uns Uc; rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3.symm⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3.symm⟩

/-! ## Leaves -/

/-- One leaf box `[D0,D1] × [r0,r1]` (fixed `m`), option `(sh, j)`, for all `n ∈ [nL, nH]`
(`N` = number of units of `[1, nH]`). -/
def leafP (nL nH N W W2 QU QT : ℕ) (m D0 D1 r0 r1 sh j : ℕ) : Bool :=
  let NT := (nH + 3) / 6
  let nE := max nL (6 * r0 - 3)
  let NTL := (nE + 3) / 6
  let k0 := D0 + r0 + 1
  let D1' := min D1 (N - 1 - r0)
  let r1' := min r1 NT
  let t := m + 1 - j
  let q0 := qv QU (k0 - 1)
  if sh = 0 then
    decide (1 ≤ j ∧ j ≤ m ∧ j ≤ k0 ∧ t + r1' ≤ NTL ∧ 1 + r1' ≤ lt1 nE W q0) &&
      goodB3 m ((List.range m).map (modelP nE W2 QU QT D1' (r1' + t) t
        (bmTU NTL r1' k0 j t (lt1 nE W q0 - 1 - r1'))))
  else
    decide (2 ≤ j ∧ j ≤ m + 1 ∧ j ≤ k0 ∧ t + r1' ≤ NTL ∧ 2 + (N - lu1 nE W q0) ≤ k0) &&
      goodB3 m ((List.range m).map (modelP nE W2 QU QT D1' (r1' + t) (uuE t)
        (bmUU NTL r1' k0 j t (k0 - 2 - (N - lu1 nE W q0)))))

/-- Everything the leaf soundness needs about the certificate data. -/
structure DataOK (nH : ℕ) (uL tL : List ℕ) (W W2 QU QT : ℕ) : Prop where
  hv : Valid nH uL tL
  hR : RhoOK uL tL QU QT
  hW : ∀ u, u ≠ 0 → u ≤ nH → omega5 u ≤ W
  hW2 : ∀ u v, u ≠ 0 → v ≠ 0 → u ≤ nH → v ≤ nH → omega5 (u * v) ≤ W2

theorem leafP_sound {nL nH n : ℕ} {uL tL : List ℕ} {W W2 QU QT : ℕ}
    (hd : DataOK nH uL tL W W2 QU QT) (hnL : nL ≤ n) (hnH : n ≤ nH)
    {A : Finset ℕ} (hA : A ⊆ Icc 1 n) (hcard : f n < A.card)
    {m D0 D1 r0 r1 sh j : ℕ} (hD : D0 ≤ Dd n A ∧ Dd n A ≤ D1) (hr : r0 ≤ Rr n A ∧ Rr n A ≤ r1)
    (h : leafP nL nH uL.length W W2 QU QT m D0 D1 r0 r1 sh j = true) : Supplies A m := by
  have hv' := valid_filter hd.hv hnH
  set uL' := uL.filter fun x => decide (x ≤ n) with huL'
  set tL' := tL.filter fun x => decide (x ≤ n) with htL'
  have hsu : uL'.Sublist uL := List.filter_sublist
  have hst : tL'.Sublist tL := List.filter_sublist
  have hkc := key_count hA hcard
  have hSlen := S_length hv' hA (n := n) (uL := uL') (tL := tL')
  have hSle := S_length_le hv' (A := A)
  have hlen' : uL'.length ≤ uL.length := hsu.length_le
  have hRle : Rr n A ≤ (n + 3) / 6 := by
    rw [← card_tts]; exact card_le_card sdiff_subset
  have hRleH : (n + 3) / 6 ≤ (nH + 3) / 6 := Nat.div_le_div_right (by omega)
  have hD' : Dd n A ≤ min D1 (uL.length - 1 - r0) := by omega
  have hr' : Rr n A ≤ min r1 ((nH + 3) / 6) := by omega
  have hk0 : D0 + r0 + 1 ≤ Dd n A + Rr n A + 1 := by omega
  have hnE : max nL (6 * r0 - 3) ≤ n := by omega
  have hNTL : (max nL (6 * r0 - 3) + 3) / 6 ≤ (n + 3) / 6 := Nat.div_le_div_right (by omega)
  -- a unit of rank ≥ k0 - 1 in [1,n]
  have hex : ∃ x, x ∈ uL'.drop (D0 + r0 + 1 - 1) := by
    refine ⟨(uL'.drop (D0 + r0 + 1 - 1)).headD 0, ?_⟩
    have : 0 < (uL'.drop (D0 + r0 + 1 - 1)).length := by rw [List.length_drop]; omega
    cases hl : uL'.drop (D0 + r0 + 1 - 1) with
    | nil => rw [hl] at this; simp at this
    | cons y l => simp
  obtain ⟨x0, hx0⟩ := hex
  -- facts on units of rank ≥ k0 - 1
  have hunit : ∀ x ∈ uL'.drop (D0 + r0 + 1 - 1), x ≠ 0 ∧ x ≤ n ∧ Nat.Coprime x 6 ∧
      (qv QU (D0 + r0 + 1 - 1) : ℚ) / 2 ^ 32 ≤ rho5 x := by
    intro x hx
    have hxn : x ∈ uns n := (hv'.2.2.1 x).1 (List.mem_of_mem_drop hx)
    simp only [uns, mem_filter, mem_Icc] at hxn
    exact ⟨by omega, hxn.1.2, cop6_of hxn.2, hd.hR.1 _ _ ((hsu.drop _).subset hx)⟩
  unfold leafP at h
  simp only at h
  split_ifs at h with hsh
  · rw [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hj1, hjm, hjk, htN, hL⟩, hgood⟩ := h
    set nE := max nL (6 * r0 - 3)
    set L := lt1 nE W (qv QU (D0 + r0 + 1 - 1))
    have hLx : ∀ x ∈ uL'.drop (D0 + r0 + 1 - 1),
        L ≤ ((tts n).filter fun y => Nat.Coprime x y).card := by
      intro x hx
      obtain ⟨a1, a2, a3, a4⟩ := hunit x hx
      rw [← tts_cop_eq]
      exact cntT1_ge hnE a1 a3 a4 (hd.hW x a1 (by omega))
    have hLN : L ≤ (n + 3) / 6 := by
      have := hLx x0 hx0
      rw [← card_tts]; exact this.trans (card_le_card (filter_subset _ _))
    obtain ⟨S, hSt, hrel⟩ := exists_TU hv' hA hcard (r1 := min r1 ((nH + 3) / 6))
      (X := L - 1 - min r1 ((nH + 3) / 6)) (NCT := (n + 3) / 6 - L)
      (m := m) (j := j) (t := m + 1 - j)
      hk0 hr' hj1 (by omega) (by omega) hjk (by omega) (by omega)
      (fun x hx => by
        have := hc_add_cop (tts n) x
        have := hLx x hx
        have := card_tts n
        omega)
    refine Or.inl ⟨S, _, fun d hdm => ?_, goodList_of_goodB3 hgood⟩
    unfold TUStrategy.demands demandTU
    rw [hSt]
    have hb := block_card_le (m + 1 - j) S.τ
    have r0' := relD_mono hsu hst (bmTU_mono hNTL).1 (bmTU_mono hNTL).2 (hrel d (by omega))
    have r1'' := relD_mono hsu hst (bmTU_mono hNTL).1 (bmTU_mono hNTL).2 (hrel (d + 1) (by omega))
    exact modelP_le hd.hv hd.hR hd.hW2 hnE _ _ _ _ hD' (by omega) d r0' r1''
  · rw [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hj2, hjm, hjk, htN, hY⟩, hgood⟩ := h
    set nE := max nL (6 * r0 - 3)
    set LU := lu1 nE W (qv QU (D0 + r0 + 1 - 1))
    obtain ⟨S, hSt, hrel⟩ := exists_UU hv' hA hcard (r1 := min r1 ((nH + 3) / 6))
      (Y := D0 + r0 + 1 - 2 - (uL.length - LU)) (NCU := uL.length - LU)
      (m := m) (j := j) (t := m + 1 - j)
      hk0 hr' hj2 (by omega) hjk (by omega) (by omega)
      (fun x hx => by
        obtain ⟨a1, a2, a3, a4⟩ := hunit x hx
        have hc1 := cntU1_ge hnE a1 a4 (hd.hW x a1 (by omega)) (W := W)
        rw [uns_cop_eq] at hc1
        have hc2 := hc_add_cop (uns n) x
        have hc3 : ncU n x ≤ hc (uns n) x := hc_mono (erase_subset _ _) x
        have hc4 := card_uns_eq hv'
        omega)
    refine Or.inr ⟨S, _, fun d hdm => ?_, goodList_of_goodB3 hgood⟩
    unfold UUStrategy.demands demandUU
    rw [hSt]
    have hb := block_card_le (m + 1 - j) S.τ
    have r0' := relD_mono hsu hst (bmUU_mono hNTL).1 (bmUU_mono hNTL).2 (hrel d (by omega))
    have r1'' := relD_mono hsu hst (bmUU_mono hNTL).1 (bmUU_mono hNTL).2 (hrel (d + 1) (by omega))
    exact modelP_le hd.hv hd.hR hd.hW2 hnE _ _ _ _ hD' (by omega) d r0' r1''

/-! ## Cover trees (same serialization as `Cn.chkT`) -/

def chkTP (nL nH N W W2 QU QT : ℕ) (m : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0, _, _, _, _, _ => none
  | _ + 1, _, _, _, _, [] => none
  | fuel + 1, D0, D1, r0, r1, c :: rest =>
    if c = 0 then (if N < D0 + r0 + 1 ∨ (nH + 3) / 6 < r0 then some rest else none)
    else if c = 1 then
      match rest with
      | sh :: j :: rest' => if leafP nL nH N W W2 QU QT m D0 D1 r0 r1 sh j then some rest' else none
      | _ => none
    else if c = 2 then
      match rest with
      | mid :: rest' =>
        match chkTP nL nH N W W2 QU QT m fuel D0 mid r0 r1 rest' with
        | some rest'' => chkTP nL nH N W W2 QU QT m fuel (mid + 1) D1 r0 r1 rest''
        | none => none
      | _ => none
    else if c = 3 then
      match rest with
      | mid :: rest' =>
        match chkTP nL nH N W W2 QU QT m fuel D0 D1 r0 mid rest' with
        | some rest'' => chkTP nL nH N W W2 QU QT m fuel D0 D1 (mid + 1) r1 rest''
        | none => none
      | _ => none
    else none

theorem chkTP_sound {nL nH n : ℕ} {uL tL : List ℕ} {W W2 QU QT : ℕ}
    (hd : DataOK nH uL tL W W2 QU QT) (hnL : nL ≤ n) (hnH : n ≤ nH)
    {A : Finset ℕ} (hA : A ⊆ Icc 1 n) (hcard : f n < A.card) (m : ℕ) :
    ∀ (fuel D0 D1 r0 r1 : ℕ) (l rest : List ℕ),
      chkTP nL nH uL.length W W2 QU QT m fuel D0 D1 r0 r1 l = some rest →
      D0 ≤ Dd n A → Dd n A ≤ D1 → r0 ≤ Rr n A → Rr n A ≤ r1 → Supplies A m := by
  intro fuel
  induction fuel with
  | zero => intro D0 D1 r0 r1 l rest h; simp [chkTP] at h
  | succ fuel ih =>
    intro D0 D1 r0 r1 l rest h hD0 hD1 hr0 hr1
    cases l with
    | nil => simp [chkTP] at h
    | cons c rest0 =>
      simp only [chkTP] at h
      split_ifs at h with h0 h0' h1 h2 h3
      · exfalso
        have hv' := valid_filter hd.hv hnH
        have hkc := key_count hA hcard
        have hSlen := S_length hv' hA (n := n)
        have hSle := S_length_le hv' (A := A)
        have hlen' : (uL.filter fun x => decide (x ≤ n)).length ≤ uL.length :=
          List.filter_sublist.length_le
        have hRle : Rr n A ≤ (n + 3) / 6 := by
          rw [← card_tts]; exact card_le_card sdiff_subset
        have hRleH : (n + 3) / 6 ≤ (nH + 3) / 6 := Nat.div_le_div_right (by omega)
        omega
      · split at h
        · split_ifs at h with hl
          exact leafP_sound hd hnL hnH hA hcard ⟨hD0, hD1⟩ ⟨hr0, hr1⟩ hl
        · simp at h
      · split at h
        · rename_i mid rest'
          split at h
          · rename_i rest'' hl
            by_cases hc : Dd n A ≤ mid
            · exact ih _ _ _ _ _ _ hl hD0 hc hr0 hr1
            · exact ih _ _ _ _ _ _ h (by omega) hD1 hr0 hr1
          · simp at h
        · simp at h
      · split at h
        · rename_i mid rest'
          split at h
          · rename_i rest'' hl
            by_cases hc : Rr n A ≤ mid
            · exact ih _ _ _ _ _ _ hl hD0 hD1 hr0 hc
            · exact ih _ _ _ _ _ _ h hD0 hD1 (by omega) hr1
          · simp at h
        · simp at h

/-! ## Certificates and the checker -/

structure CertP where
  uL : List ℕ
  tL : List ℕ
  QU : ℕ
  QT : ℕ
  W : ℕ
  W2 : ℕ
  trees : List (List ℕ)

/-- The `n`-independent part: rank lists, `ρ` tables, `ω` data. -/
def baseP (nH : ℕ) (C : CertP) : Bool :=
  validB nH C.uL C.tL && checkLo C.QU C.uL 0 && checkLo C.QT C.tL 0 &&
    decide (C.W + 1 ≤ Sieve.K) && decide (nH < ∏ i ∈ range (C.W + 1), Sieve.L i) &&
    decide (C.W2 + 1 ≤ Sieve.K) && decide (¬ Split nH (C.W2 + 1))

theorem dataOK_of_baseP {nH : ℕ} {C : CertP} (h : baseP nH C = true) :
    DataOK nH C.uL C.tL C.W C.W2 C.QU C.QT := by
  simp only [baseP, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hv, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨valid_of_validB hv, ⟨fun a x hx => ?_, fun a x hx => ?_⟩, fun u hu0 hu => ?_,
    fun u v hu0 hv0 hu hv => ?_⟩
  · simpa using checkLo_sound C.QU C.uL 0 h1 a x hx
  · simpa using checkLo_sound C.QT C.tL 0 h2 a x hx
  · exact Nat.lt_succ_iff.1 (omega5_lt_of_prod_gt nH (C.W + 1) h3 h4 u hu0 hu)
  · exact Nat.lt_succ_iff.1 (omega5_mul_lt_of_not_split nH (C.W2 + 1) h5 h6 u v hu0 hv0 hu hv)

/-- Check of the tree for one `m` (main terms at `max nL (6m)`, since `6m ≤ n`). -/
def chkMP (nL nH : ℕ) (C : CertP) (m : ℕ) : Bool :=
  (chkTP (max nL (6 * m)) nH C.uL.length C.W C.W2 C.QU C.QT m
    ((C.trees.getD (m - 1) []).length + 1) 0 C.uL.length 0 ((nH + 3) / 6)
    (C.trees.getD (m - 1) [])).isSome

theorem supplies_of_chkMP {nL nH : ℕ} {C : CertP} (hd : DataOK nH C.uL C.tL C.W C.W2 C.QU C.QT)
    {m : ℕ} (hm : chkMP nL nH C m = true) {n : ℕ} (hnL : nL ≤ n) (hnH : n ≤ nH)
    (hm6 : 6 * m ≤ n) {A : Finset ℕ} (hA : A ⊆ Icc 1 n) (hcard : f n < A.card) :
    Supplies A m := by
  simp only [chkMP, Option.isSome_iff_exists] at hm
  obtain ⟨rest, hrest⟩ := hm
  have hv' := valid_filter hd.hv hnH
  have hkc := key_count hA hcard
  have hSlen := S_length hv' hA (n := n)
  have hSle := S_length_le hv' (A := A)
  have hlen' : (C.uL.filter fun x => decide (x ≤ n)).length ≤ C.uL.length :=
    List.filter_sublist.length_le
  have hRle : Rr n A ≤ (n + 3) / 6 := by
    rw [← card_tts]; exact card_le_card sdiff_subset
  have hRleH : (n + 3) / 6 ≤ (nH + 3) / 6 := Nat.div_le_div_right (by omega)
  exact chkTP_sound hd (show max nL (6 * m) ≤ n by omega) hnH hA hcard m _ _ _ _ _ _ _ hrest
    (Nat.zero_le _) (by omega) (Nat.zero_le _) (by omega)

/-- **The checker** (one certificate for every `n ∈ [nL, nH]`). -/
def cnCheckP (nL nH : ℕ) (C : CertP) : Bool :=
  baseP nH C && (List.range (nH / 6)).all fun i => chkMP nL nH C (i + 1)

/-- **Soundness of `cnCheckP`.** -/
theorem cnCheckP_sound {nL nH : ℕ} {C : CertP} (h : cnCheckP nL nH C = true) :
    ∀ n, nL ≤ n → n ≤ nH → ∀ A : Finset ℕ, A ⊆ Icc 1 n → f n < A.card →
      ∀ m, 1 ≤ m → m ≤ n / 6 → Supplies A m := by
  intro n hnL hnH A hA hcard m hm1 hm2
  simp only [cnCheckP, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have hmH : m ≤ nH / 6 := le_trans hm2 (Nat.div_le_div_right hnH)
  have := h.2 (m - 1) (by omega)
  rw [show m - 1 + 1 = m by omega] at this
  exact supplies_of_chkMP (dataOK_of_baseP h.1) this hnL hnH (by omega) hA hcard

theorem statement_of_cnCheckP {nL nH : ℕ} {C : CertP} (h : cnCheckP nL nH C = true) :
    ∀ n, nL ≤ n → n ≤ nH → ∀ A : Finset ℕ, A ⊆ Icc 1 n → f n < A.card →
      ∀ m, 1 ≤ m → m ≤ n / 6 → HasCycle A (2 * m + 1) :=
  fun n h1 h2 A hA hc m hm1 hm2 =>
    hasCycle_of_supplies lemmaGStatement_cn (cnCheckP_sound h n h1 h2 A hA hc m hm1 hm2)

/-- Split form: one kernel check for the base data and one per `m`. -/
theorem statement_of_partsP {nL nH : ℕ} {C : CertP} (hb : baseP nH C = true)
    (hm : ∀ m, 1 ≤ m → m ≤ nH / 6 → chkMP nL nH C m = true) :
    ∀ n, nL ≤ n → n ≤ nH → ∀ A : Finset ℕ, A ⊆ Icc 1 n → f n < A.card →
      ∀ m, 1 ≤ m → m ≤ n / 6 → HasCycle A (2 * m + 1) := by
  intro n hnL hnH A hA hcard m hm1 hm2
  have hmH : m ≤ nH / 6 := le_trans hm2 (Nat.div_le_div_right hnH)
  exact hasCycle_of_supplies lemmaGStatement_cn
    (supplies_of_chkMP (dataOK_of_baseP hb) (hm m hm1 hmH) hnL hnH (by omega) hA hcard)

/-- A single `m` at a single `n` (for the new top `m = n/6` when `6 ∣ n`). -/
theorem statement_one_mP {n m : ℕ} {C : CertP} (hb : baseP n C = true)
    (hm : chkMP n n C m = true) (hm6 : 6 * m ≤ n) :
    ∀ A : Finset ℕ, A ⊆ Icc 1 n → f n < A.card → HasCycle A (2 * m + 1) :=
  fun _ hA hcard => hasCycle_of_supplies lemmaGStatement_cn
    (supplies_of_chkMP (dataOK_of_baseP hb) hm le_rfl le_rfl hm6 hA hcard)

/-! ## Theorem-level splitting of cover trees (bounds kernel memory per declaration) -/

/-- Check of a subtree covering the box `[D0,D1] × [r0,r1]` for one `m`. -/
def chkBoxP (nL nH : ℕ) (C : CertP) (m D0 D1 r0 r1 : ℕ) (l : List ℕ) : Bool :=
  (chkTP (max nL (6 * m)) nH C.uL.length C.W C.W2 C.QU C.QT m (l.length + 1) D0 D1 r0 r1 l).isSome

/-- The box `[D0,D1] × [r0,r1]` (fixed `m`) is handled for every `n ∈ [nL, nH]`. -/
def BoxOK (nL nH : ℕ) (m D0 D1 r0 r1 : ℕ) : Prop :=
  ∀ n, nL ≤ n → n ≤ nH → 6 * m ≤ n → ∀ A : Finset ℕ, A ⊆ Icc 1 n → f n < A.card →
    D0 ≤ Dd n A → Dd n A ≤ D1 → r0 ≤ Rr n A → Rr n A ≤ r1 → Supplies A m

theorem boxOK_of_chk {nL nH : ℕ} {C : CertP} (hb : baseP nH C = true) {m D0 D1 r0 r1 : ℕ}
    {l : List ℕ} (h : chkBoxP nL nH C m D0 D1 r0 r1 l = true) : BoxOK nL nH m D0 D1 r0 r1 := by
  intro n hnL hnH hm6 A hA hcard h1 h2 h3 h4
  simp only [chkBoxP, Option.isSome_iff_exists] at h
  obtain ⟨rest, hrest⟩ := h
  exact chkTP_sound (dataOK_of_baseP hb) (show max nL (6 * m) ≤ n by omega) hnH hA hcard m
    _ _ _ _ _ _ _ hrest h1 h2 h3 h4

theorem boxOK_splitD {nL nH m D0 D1 r0 r1 : ℕ} (c : ℕ) (h1 : BoxOK nL nH m D0 c r0 r1)
    (h2 : BoxOK nL nH m (c + 1) D1 r0 r1) : BoxOK nL nH m D0 D1 r0 r1 := by
  intro n hnL hnH hm6 A hA hcard a1 a2 a3 a4
  by_cases hc : Dd n A ≤ c
  · exact h1 n hnL hnH hm6 A hA hcard a1 hc a3 a4
  · exact h2 n hnL hnH hm6 A hA hcard (by omega) a2 a3 a4

theorem boxOK_splitR {nL nH m D0 D1 r0 r1 : ℕ} (c : ℕ) (h1 : BoxOK nL nH m D0 D1 r0 c)
    (h2 : BoxOK nL nH m D0 D1 (c + 1) r1) : BoxOK nL nH m D0 D1 r0 r1 := by
  intro n hnL hnH hm6 A hA hcard a1 a2 a3 a4
  by_cases hc : Rr n A ≤ c
  · exact h1 n hnL hnH hm6 A hA hcard a1 a2 a3 hc
  · exact h2 n hnL hnH hm6 A hA hcard a1 a2 (by omega) a4

/-- The full box for `m` gives the statement for `m` at every `n ∈ [nL, nH]`. -/
theorem statement_of_boxOK {nL nH m : ℕ} {C : CertP} (hb : baseP nH C = true)
    (h : BoxOK nL nH m 0 C.uL.length 0 ((nH + 3) / 6)) :
    ∀ n, nL ≤ n → n ≤ nH → 6 * m ≤ n → ∀ A : Finset ℕ, A ⊆ Icc 1 n → f n < A.card →
      HasCycle A (2 * m + 1) := by
  intro n hnL hnH hm6 A hA hcard
  have hv' := valid_filter (dataOK_of_baseP hb).hv hnH
  have hkc := key_count hA hcard
  have hSlen := S_length hv' hA (n := n)
  have hSle := S_length_le hv' (A := A)
  have hlen' : (C.uL.filter fun x => decide (x ≤ n)).length ≤ C.uL.length :=
    List.filter_sublist.length_le
  have hRle : Rr n A ≤ (n + 3) / 6 := by
    rw [← card_tts]; exact card_le_card sdiff_subset
  have hRleH : (n + 3) / 6 ≤ (nH + 3) / 6 := Nat.div_le_div_right (by omega)
  exact hasCycle_of_supplies lemmaGStatement_cn
    (h n hnL hnH hm6 A hA hcard (Nat.zero_le _) (by omega) (Nat.zero_le _) (by omega))

/-- Assembling all `m` (each given as a statement for its `m`). -/
theorem statement_of_ms {nL nH : ℕ}
    (hm : ∀ m, 1 ≤ m → m ≤ nH / 6 → ∀ n, nL ≤ n → n ≤ nH → 6 * m ≤ n →
      ∀ A : Finset ℕ, A ⊆ Icc 1 n → f n < A.card → HasCycle A (2 * m + 1)) :
    ∀ n, nL ≤ n → n ≤ nH → ∀ A : Finset ℕ, A ⊆ Icc 1 n → f n < A.card →
      ∀ m, 1 ≤ m → m ≤ n / 6 → HasCycle A (2 * m + 1) := by
  intro n hnL hnH A hA hcard m hm1 hm2
  exact hm m hm1 (le_trans hm2 (Nat.div_le_div_right hnH)) n hnL hnH (by omega) A hA hcard

end CnP
end Erdos883
