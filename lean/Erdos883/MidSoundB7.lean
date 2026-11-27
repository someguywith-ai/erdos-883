import Erdos883.MidSoundB5
import Erdos883.MidSoundB6

/-!
# Mid-range box soundness (F6), part B7: **`MidBoxSound` is proved**

Unpacking `BoxPasses` (`bx_guards`, canonical forms), the grid fact `j ∈ (1/240) ℤ` (so the
rule `n_b = j iff j ≥ 3u₁` never switches: `3u₁ < 1/240` for `N₁ ≥ 4801`), the instance context
`BCtx`, and dispatch to `box_TU`, `box_UU`, `box_UU0`.
-/

namespace Erdos883.MidSound

open Finset Erdos883.Sieve Erdos883.Assembly Erdos883.Cn Erdos883.Asym Erdos883.Mid Erdos883.Link
open Erdos883.Cell Erdos883.Asym.Box

lemma options_jj {kind : Kind} {jj : ℕ} {o : Bool} (h : (kind, jj, o) ∈ Box.options) : jj ≤ 12 := by
  unfold Box.options at h
  simp only [List.mem_flatMap, List.mem_range, List.mem_map] at h
  simp at h
  omega

/-- `20 x` is an integer. -/
def Int20 (x : ℚ) : Prop := ∃ z : ℤ, x * 20 = z

lemma int20_nat (k : ℕ) : Int20 ((k : ℚ) / 20) := ⟨k, by push_cast; ring⟩
lemma int20_nat1 (k : ℕ) : Int20 ((k : ℚ) / 20 + 1 / 20) := ⟨k + 1, by push_cast; ring⟩
lemma int20_one : Int20 1 := ⟨20, by norm_num⟩
lemma int20_zero : Int20 0 := ⟨0, by norm_num⟩
lemma int20_min {x y : ℚ} (hx : Int20 x) (hy : Int20 y) : Int20 (min x y) := by
  rcases min_choice x y with h | h <;> rw [h] <;> assumption
lemma int20_max {x y : ℚ} (hx : Int20 x) (hy : Int20 y) : Int20 (max x y) := by
  rcases max_choice x y with h | h <;> rw [h] <;> assumption
lemma int20_sub {x y : ℚ} (hx : Int20 x) (hy : Int20 y) : Int20 (x - y) := by
  obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy
  exact ⟨a - b, by push_cast; linarith⟩
lemma int20_add {x y : ℚ} (hx : Int20 x) (hy : Int20 y) : Int20 (x + y) := by
  obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy
  exact ⟨a + b, by push_cast; linarith⟩

/-- Grid points: `j > 0 ⇒ j ≥ 1/240`. -/
lemma grid_j {jlo jhi : ℚ} (hlo : Int20 jlo) (hhi : Int20 jhi) (jj : ℕ)
    (hj : 0 < jlo + (jhi - jlo) * (jj : ℚ) / 12) : 1 / 240 ≤ jlo + (jhi - jlo) * (jj : ℚ) / 12 := by
  obtain ⟨a, ha⟩ := hlo; obtain ⟨b, hb⟩ := hhi
  have e : (jlo + (jhi - jlo) * (jj : ℚ) / 12) * 240 = ((12 * a + (b - a) * jj : ℤ) : ℚ) := by
    push_cast; rw [← ha, ← hb]; ring
  have hpos : (0 : ℚ) < ((12 * a + (b - a) * jj : ℤ) : ℚ) := by rw [← e]; positivity
  have h1 : (1 : ℚ) ≤ ((12 * a + (b - a) * jj : ℤ) : ℚ) := by
    have : (0 : ℤ) < 12 * a + (b - a) * jj := by exact_mod_cast hpos
    exact_mod_cast this
  linarith

lemma ivs_box : ∀ I ∈ ivs, 4801 ≤ I.N1 ∧ I.N2 < 37182145 ∧ I.W = 4 := by
  intro I hI
  simp only [ivs, List.mem_cons, List.mem_nil_iff, or_false] at hI
  rcases hI with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

lemma sideOK_spec {I : Iv} {b : Built} (h : sideOK I b = true) (hD : 0 ≤ b.D) :
    (I.e : ℚ) + 22 ≤ I.q1 / 5 - 2 := by
  unfold sideOK at h
  simp only [decide_eq_true_eq] at h
  have h0 : (0 : ℚ) ≤ (runsMax b : ℚ) := Nat.cast_nonneg _
  have hq1 : 0 ≤ I.q1 := by unfold Iv.q1; positivity
  have := mul_nonneg hq1 hD
  linarith

set_option maxHeartbeats 4000000 in
/-- **`MidBoxSound` is proved.** -/
theorem midBoxSound : MidBoxSound := by
  intro I hI hC mdl hV ia ib ic hGrid hNS hP n hn A m hInst h3k h6r hB
  obtain ⟨hN1, hN2, hW⟩ := ivs_box I hI
  obtain ⟨hAsub, hcard, hm2, hmn⟩ := hInst
  have hDr := Dd_eq hAsub hcard
  have hnpos : 0 < n := by have := hn.1; omega
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hB
  obtain ⟨hia1, hia39, hiba, hib19, hic19⟩ := hGrid
  obtain ⟨M, hMs, ⟨kind, jj, o⟩, hopt, hchk⟩ := hP
  have hjj := options_jj hopt
  have hM12 : 12 ≤ M := by
    simp only [Ms, List.mem_cons, List.mem_nil_iff, or_false] at hMs
    omega
  -- rational facts
  set q : ℚ := (n : ℚ) / 6 with hqdef
  have hnq : (0 : ℚ) < n := by exact_mod_cast hnpos
  have hq : 0 < q := by rw [hqdef]; positivity
  have hu1 : 0 < I.u1 := by
    unfold Iv.u1
    have : (0 : ℚ) < I.N1 := by exact_mod_cast (show 0 < I.N1 by omega)
    positivity
  have hu1s : I.u1 ≤ 6 / 4801 := by
    unfold Iv.u1
    have : (4801 : ℚ) ≤ I.N1 := by exact_mod_cast hN1
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) this
  have c5 : ((ia * n : ℕ) : ℚ) ≤ ((120 * kA A : ℕ) : ℚ) := by exact_mod_cast h1
  have c6 : ((120 * kA A : ℕ) : ℚ) ≤ (((ia + 1) * n : ℕ) : ℚ) := by exact_mod_cast h2
  have c7 : ((ib * n : ℕ) : ℚ) ≤ ((120 * Rr n A : ℕ) : ℚ) := by exact_mod_cast h3
  have c8 : ((120 * Rr n A : ℕ) : ℚ) ≤ (((ib + 1) * n : ℕ) : ℚ) := by exact_mod_cast h4
  have c9 : ((120 * m : ℕ) : ℚ) ≤ (((ic + 1) * n : ℕ) : ℚ) := by exact_mod_cast h6
  have c10 : ((6 * Rr n A : ℕ) : ℚ) ≤ (n : ℚ) := by exact_mod_cast h6r
  have c11 : ((Dd n A + Rr n A + 1 : ℕ) : ℚ) = (kA A : ℚ) := by exact_mod_cast hDr
  have cia : (1 : ℚ) ≤ ia := by exact_mod_cast hia1
  have cia39 : (ia : ℚ) ≤ 39 := by exact_mod_cast hia39
  have ciba : (ib : ℚ) ≤ ia := by exact_mod_cast hiba
  have cib19 : (ib : ℚ) ≤ 19 := by exact_mod_cast hib19
  push_cast at c5 c6 c7 c8 c9 c10 c11
  -- the box parameters
  set a : ℚ := (ia : ℚ) / 20 with ha
  set bb : ℚ := (ib : ℚ) / 20 with hbb
  set kh : ℚ := if a + 1 / 20 < 2 then a + 1 / 20 else 2 + I.u1 with hkh
  set rh : ℚ := min (min (bb + 1 / 20) kh) 1 with hrh
  set d : ℚ := kh - bb with hd
  set muh : ℚ := (ic : ℚ) / 20 + 1 / 20 with hmuh
  set jlo : ℚ := max 0 (muh - (1 - rh)) with hjlo
  set jhi : ℚ := min a muh with hjhi
  have hbp : boxBp I ia ib ic = (a, rh, min d 2, min (d - min d 2) 1, muh, jlo, jhi) := rfl
  have hkhge : a + 1 / 20 ≤ kh := by
    rw [hkh]; split_ifs with h
    · exact le_rfl
    · linarith
  have hkhle : kh ≤ 2 + I.u1 := by
    rw [hkh]; split_ifs with h
    · linarith
    · exact le_rfl
  have hdd : min d 2 + min (d - min d 2) 1 = d := by
    have : d ≤ 3 := by rw [hd]; linarith
    rcases le_total d 2 with h | h
    · rw [min_eq_left h, sub_self, min_eq_left (by norm_num : (0 : ℚ) ≤ 1)]; ring
    · rw [min_eq_right h, min_eq_left (by linarith)]; ring
  -- grid integrality
  have hrh20 : Int20 rh := by
    rw [hrh, hkh]
    split_ifs with h
    · exact int20_min (int20_min (int20_nat1 ib) (int20_nat1 ia)) int20_one
    · rw [min_eq_left (show bb + 1 / 20 ≤ 2 + I.u1 by rw [hbb]; linarith)]
      exact int20_min (int20_nat1 ib) int20_one
  have hmuh20 : Int20 muh := int20_nat1 ic
  have hjlo20 : Int20 jlo :=
    int20_max int20_zero (int20_sub hmuh20 (int20_sub int20_one hrh20))
  have hjhi20 : Int20 jhi := int20_min (int20_nat ia) hmuh20
  -- unpack the check
  unfold BoxPasses boxCheck boxCheckG at *
  rw [hbp] at hchk
  split at hchk
  · simp at hchk
  rename_i b hbx
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hsl, hside⟩ := hchk
  set c : Mid.Ctx := ⟨mdl, I.u1, M, I.THR⟩ with hc
  set j : ℚ := jlo + (jhi - jlo) * (jj : ℚ) / 12 with hjdef
  set t : ℚ := muh - j with htdef
  have hj3 : 0 < j → 3 * c.u ≤ j := by
    intro hj0
    have := grid_j hjlo20 hjhi20 jj hj0
    show 3 * I.u1 ≤ j
    linarith
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, p, hp, hbt⟩ := bx_guards hbx j t rfl rfl hj3 hu1
  have hj240 : 1 / 240 ≤ j := grid_j hjlo20 hjhi20 jj g5
  have hjkl : j ≤ a := by
    have : j ≤ jhi := by
      rw [hjdef]
      have : (jj : ℚ) ≤ 12 := by exact_mod_cast hjj
      have : (jhi - jlo) * (jj : ℚ) / 12 ≤ jhi - jlo := by
        have h0 : 0 ≤ jhi - jlo := by linarith
        rw [div_le_iff₀ (by norm_num)]; nlinarith
      linarith
    exact this.trans (min_le_left _ _)
  -- the instance context
  have hkl' : a * q ≤ (kA A : ℚ) := by rw [ha, hqdef]; nlinarith
  have hk2 : (kA A : ℚ) ≤ (a + 1 / 20) * q := by rw [ha, hqdef]; nlinarith
  have hrh' : (Rr n A : ℚ) ≤ rh * q := by
    rw [hrh, min_mul_of_nonneg _ _ hq.le, min_mul_of_nonneg _ _ hq.le]
    refine le_min (le_min ?_ ?_) ?_
    · rw [hbb, hqdef]; nlinarith
    · have : (Rr n A : ℚ) + 1 ≤ kA A := by linarith [show (0 : ℚ) ≤ Dd n A from Nat.cast_nonneg _]
      nlinarith
    · rw [hqdef]; linarith
  have hD' : (Dd n A : ℚ) ≤ d * q := by
    rw [hd]
    have : bb * q ≤ Rr n A := by rw [hbb, hqdef]; nlinarith
    nlinarith
  have hd0 : 0 ≤ d := by rw [hd, hbb]; linarith
  have hd3 : d ≤ 3 := by rw [hd]; have : 0 ≤ bb := by positivity
                         have : I.u1 ≤ 1 := by linarith
                         linarith
  have hTA : (1 - rh) * q - 1 / 3 ≤ ((A.filter IsT).card : ℚ) := by
    rw [filterT_eq hAsub]
    have h := card_TA n A
    have : (((tts n ∩ A).card + Rr n A : ℕ) : ℚ) = (tts n).card := by exact_mod_cast h
    push_cast at this
    have := card_T_ge n
    rw [hqdef] at hrh' ⊢
    nlinarith
  have H : BCtx I mdl n A a rh d :=
    { hC := hC, hW5 := by omega, hN1 := hN1, hN2 := hN2, hV := hV, hn := hn, hA := hAsub,
      hkl := hkl', hkl0 := by rw [ha]; linarith, hrh := hrh', hD := hD', hd0 := hd0, hd3 := hd3,
      hTA := hTA }
  have hTm : m + 1 - kA A ≤ (A.filter IsT).card := by
    rw [filterT_eq hAsub]
    have hsl := slack_identity (m := m) hAsub hcard
    have hTge := card_T_ge n
    have hmq : (m : ℚ) ≤ q := by
      have : ((n / 6 : ℕ) : ℚ) ≤ (n : ℚ) / 6 := Nat.cast_div_le
      have h' : (m : ℚ) ≤ ((n / 6 : ℕ) : ℚ) := by exact_mod_cast hmn
      linarith
    have hTm' : m ≤ (tts n).card := by
      have : (m : ℚ) < (tts n).card + 1 := by linarith
      exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
    omega
  have hmq : (m : ℚ) ≤ (j + t) * q := by
    rw [htdef, show j + (muh - j) = muh by ring, hmuh, hqdef]; nlinarith
  have hQU := hV.1
  have hQT := hV.2.2.1
  have hNMIN : c.NMIN = ((M : ℚ) + 2) * I.u1 := rfl
  have hxy : c.xy a rh = (mdl.QU a,
      (Xgrid.filter (fun x => decide (mdl.QU a - mdl.FT x - rh > I.THR))).getLast?,
      (Xgrid.filter (fun y => decide (a - mdl.FU y - 2 * (1 - mdl.QU a) > I.THR))).getLast?) := rfl
  have hM2 : 2 ≤ c.M := by show 2 ≤ M; omega
  cases kind with
  | TU =>
    simp only [if_true] at hp
    rw [hxy] at hp
    obtain ⟨hpX, hpP⟩ := getLast?_filter hp
    have hp0 := xgrid_nonneg hpX
    have hsur : I.THR < mdl.QU a - mdl.FT p - rh := by simpa using hpP
    rcases g3.lt_or_eq with ht0 | ht0
    · rw [bx_BF_eq c a rh _ _ j t Kind.TU p o g5 ht0 hM2 hQU hQT (hQU a) hp0, hdd] at hbt
      cases hbt
      exact box_TU H (M := M) (by omega) g6 (g7 ht0) g2 hjkl hj240 hm2 hmq hTm hp0 hsur o hsl
    · rw [← ht0, bxTail_TU0] at hbt
      cases hbt
  | UU =>
    simp only [reduceCtorEq, if_false] at hp
    rw [hxy] at hp
    obtain ⟨hpX, hpP⟩ := getLast?_filter hp
    have hp0 := xgrid_nonneg hpX
    have hsur : I.THR < a - mdl.FU p - 2 * (1 - mdl.QU a) := by simpa using hpP
    rcases g3.lt_or_eq with ht0 | ht0
    · rw [bx_BF_eq c a rh _ _ j t Kind.UU p o g5 ht0 hM2 hQU hQT (hQU a) hp0, hdd] at hbt
      cases hbt
      exact box_UU H (M := M) (by omega) g6 (g7 ht0) g2 hjkl hj240 hm2 hmq hTm hp0 hsur o hsl
    · rw [← ht0, bx_UU0_eq c a rh _ _ j p o g5 hM2 hQU (hQU a) hp0, hdd] at hbt
      cases hbt
      have hside' : (I.e : ℚ) + 22 ≤ I.q1 / 5 - 2 := by
        refine sideOK_spec hside ?_
        show (0 : ℚ) ≤ j / M + 0 / M
        have : (0 : ℚ) ≤ j / M := div_nonneg g5.le (Nat.cast_nonneg _)
        simpa using this
      have hmq' : (m : ℚ) ≤ j * q := by
        have := hmq; rw [← ht0, add_zero] at this; exact this
      exact box_UU0 H (M := M) (by omega) g6 hjkl hm2 hmq' hTm g4 hside' hp0 hsur hsl

end Erdos883.MidSound
