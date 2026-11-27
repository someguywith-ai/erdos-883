import Erdos883.AsymZ2StripCore
import Erdos883.MidSoundS8
import Erdos883.MidFast
import Erdos883.AsymSoundFinal
import Erdos883.Bridge

/-!
# Theorem Z2 (G2), part 8: the strip for `n ≥ P7` — certificate and assembly

* `stripSubZ` : the strip sub-box check for `n ≥ P7` (model `mdlZ`, `u = 6/P7`, threshold
  `thrZ`, slack `≥ needS`), evaluated at the **shifted** parameters `(κ_lo - d, κ_hi, ρ_lo,
  ρ_hi + d, d)` of the reduced set `A'` (`d = min(κ_hi - ρ_lo, 1/20) ≥ D/q`).
* `stripSubZ_spec` : what a passing check says.
* `stripSoundZ` : a passing check for the sub-box of an instance gives `Supplies`.
* `StripPassesZ ia` : all `55` sub-boxes of strip box `ia` pass (kernel checks in
  `AsymZ2StripCerts/*`), and `regimeStripTail_of_certs`.
-/

namespace Erdos883.AsymZ2

open Finset Erdos883.Sieve Erdos883.Assembly Erdos883.Cn Erdos883.Asym Erdos883.Mid Erdos883.Link
open Erdos883.Cell Erdos883.Asym.Box Erdos883.MidSound Erdos883.AsymSound

/-- Cell context for `n ≥ P7`. -/
def ctxZ (M : ℕ) (len : ℚ) : Option Mid.Ctx :=
  if 2 ≤ M ∧ M ≤ 400 ∧ ((M : ℚ) + 2 ≤ len * q1Z) then some ⟨mdlZ, uwZ, M, thrZ⟩ else none

/-- The certified slack minus the requirement (`fastSlack`, error `0`; the error `EZ·uwZ` is in
`needS`). -/
def slZ (b : Built) : ℚ := fastSlack b uwZ 0 - needS

/-- **The strip sub-box check for `n ≥ P7`** (parameters of the reduced set). -/
def stripSubZ (Mb Mt : ℕ) (kl kh rl rh d mulo : ℚ) : Bool :=
  let SH := 4 * uwZ
  let c0 : Mid.Ctx := ⟨mdlZ, uwZ, 400, thrZ⟩
  let (rs, x, y) := c0.xy kl rh
  let bwin : ℚ × ℚ := (kl - SH - kh, kl - SH)
  let twin : ℚ × ℚ := (rl - rh - SH, 1 - rh - SH)
  match ctxZ Mb (bwin.2 - bwin.1), ctxZ Mt (twin.2 - twin.1) with
  | some cb, some ct =>
    let mkW (tw : Option (ℚ × ℚ)) (uut0 : Bool) (q : ℚ) (o : Bool) : Built :=
      buildWindows cb ct rs q o bwin tw d 0 uut0
    let gTU := gList slZ x [false, true] (mkW (some twin) false)
    let gUU := gList slZ y [false, true] (mkW (some twin) false)
    let gUU0 := gList slZ y [false] (mkW none true)
    okG (optMax (gTU ++ gUU)) && (!decide (kh ≥ mulo) || okG (optMax (gTU ++ gUU0)))
  | _, _ => false

/-- Shifted sub-box parameters `(κ_lo - d, κ_hi, ρ_lo, ρ_hi + d, d)`. -/
def shiftSB (sb : ℚ × ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ × ℚ × ℚ :=
  let d := min (sb.2.1 - sb.2.2.1) Mid.H
  (sb.1 - d, sb.2.1, sb.2.2.1, sb.2.2.2 + d, d)

/-- One certificate: sub-box `i` of strip box `ia` with cell numbers `Mb, Mt`. -/
def stripOneZ (ia i Mb Mt : ℕ) : Bool :=
  match (stripSubs ia)[i]? with
  | some sb =>
    let s := shiftSB sb
    stripSubZ Mb Mt s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 (19 / 20)
  | none => false

/-- All sub-boxes of strip box `ia` pass. -/
def StripPassesZ (ia : ℕ) : Prop :=
  ∀ i, i < (stripSubs ia).length → ∃ Mb Mt, stripOneZ ia i Mb Mt = true

/-! ## Unpacking -/

def TUokZ (Mb Mt : ℕ) (kl kh rl rh d : ℚ) : Prop :=
  ∃ x : ℚ, ∃ o : Bool, 0 ≤ x ∧ thrZ < mdlZ.QU kl - mdlZ.FT x - rh ∧
    needS ≤ slackPv K0 (buildWindows ⟨mdlZ, uwZ, Mb, thrZ⟩ ⟨mdlZ, uwZ, Mt, thrZ⟩ (mdlZ.QU kl) x o
      (kl - 4 * uwZ - kh, kl - 4 * uwZ) (some (rl - rh - 4 * uwZ, 1 - rh - 4 * uwZ)) d 0 false) uwZ 0

def UUokZ (Mb Mt : ℕ) (kl kh rl rh d : ℚ) : Prop :=
  ∃ y : ℚ, ∃ o : Bool, 0 ≤ y ∧ thrZ < kl - mdlZ.FU y - 2 * (1 - mdlZ.QU kl) ∧
    needS ≤ slackPv K0 (buildWindows ⟨mdlZ, uwZ, Mb, thrZ⟩ ⟨mdlZ, uwZ, Mt, thrZ⟩ (mdlZ.QU kl) y o
      (kl - 4 * uwZ - kh, kl - 4 * uwZ) (some (rl - rh - 4 * uwZ, 1 - rh - 4 * uwZ)) d 0 false) uwZ 0

def UU0okZ (Mb Mt : ℕ) (kl kh rl rh d : ℚ) : Prop :=
  ∃ y : ℚ, 0 ≤ y ∧ thrZ < kl - mdlZ.FU y - 2 * (1 - mdlZ.QU kl) ∧
    needS ≤ slackPv K0 (buildWindows ⟨mdlZ, uwZ, Mb, thrZ⟩ ⟨mdlZ, uwZ, Mt, thrZ⟩ (mdlZ.QU kl) y false
      (kl - 4 * uwZ - kh, kl - 4 * uwZ) none d 0 true) uwZ 0

lemma slZ_le {b : Built} (h : 0 ≤ slZ b) : needS ≤ slackPv K0 b uwZ 0 := by
  unfold slZ at h
  have := fastSlack_le b uwZ 0
  linarith

theorem stripSubZ_spec {Mb Mt : ℕ} {kl kh rl rh d : ℚ}
    (h : stripSubZ Mb Mt kl kh rl rh d (19 / 20) = true) :
    (2 ≤ Mb ∧ (Mb : ℚ) + 2 ≤ ((kl - 4 * uwZ) - (kl - 4 * uwZ - kh)) * q1Z) ∧
    (2 ≤ Mt ∧ (Mt : ℚ) + 2 ≤ ((1 - rh - 4 * uwZ) - (rl - rh - 4 * uwZ)) * q1Z) ∧
    (TUokZ Mb Mt kl kh rl rh d ∨ UUokZ Mb Mt kl kh rl rh d) ∧
    (19 / 20 ≤ kh → TUokZ Mb Mt kl kh rl rh d ∨ UU0okZ Mb Mt kl kh rl rh d) := by
  unfold stripSubZ at h
  dsimp only at h
  have e : (⟨mdlZ, uwZ, 400, thrZ⟩ : Mid.Ctx).xy kl rh =
      (mdlZ.QU kl, (Xgrid.filter (fun x => decide (mdlZ.QU kl - mdlZ.FT x - rh > thrZ))).getLast?,
        (Xgrid.filter (fun y => decide (kl - mdlZ.FU y - 2 * (1 - mdlZ.QU kl) > thrZ))).getLast?) :=
    rfl
  rw [e] at h
  dsimp only at h
  generalize hx : (Xgrid.filter (fun x => decide (mdlZ.QU kl - mdlZ.FT x - rh > thrZ))).getLast? = X
    at h
  generalize hy : (Xgrid.filter (fun y => decide (kl - mdlZ.FU y - 2 * (1 - mdlZ.QU kl) > thrZ))).getLast?
    = Y at h
  split at h
  swap
  · simp at h
  rename_i cb ct hcb hct
  unfold ctxZ at hcb hct
  split_ifs at hcb with h1
  split_ifs at hct with h2
  cases hcb
  cases hct
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    not_le] at h
  obtain ⟨hA, hB⟩ := h
  refine ⟨⟨h1.1, h1.2.2⟩, ⟨h2.1, h2.2.2⟩, ?_, ?_⟩
  · obtain ⟨g, hg, hg0⟩ := okG_optMax hA
    rcases List.mem_append.1 hg with hg | hg
    · obtain ⟨x0, o, hx0, -, rfl⟩ := gList_mem hg
      rw [hx0] at hx
      obtain ⟨hxX, hxP⟩ := getLast?_filter hx
      left
      exact ⟨x0, o, xgrid_nonneg hxX, by simpa using hxP, slZ_le hg0⟩
    · obtain ⟨y0, o, hy0, -, rfl⟩ := gList_mem hg
      rw [hy0] at hy
      obtain ⟨hyX, hyP⟩ := getLast?_filter hy
      right
      exact ⟨y0, o, xgrid_nonneg hyX, by simpa using hyP, slZ_le hg0⟩
  · intro hkh
    rcases hB with hB | hB
    · exact absurd hkh (not_le.2 hB)
    obtain ⟨g, hg, hg0⟩ := okG_optMax hB
    rcases List.mem_append.1 hg with hg | hg
    · obtain ⟨x0, o, hx0, -, rfl⟩ := gList_mem hg
      rw [hx0] at hx
      obtain ⟨hxX, hxP⟩ := getLast?_filter hx
      left
      exact ⟨x0, o, xgrid_nonneg hxX, by simpa using hxP, slZ_le hg0⟩
    · obtain ⟨y0, o, hy0, ho, rfl⟩ := gList_mem hg
      rw [hy0] at hy
      obtain ⟨hyX, hyP⟩ := getLast?_filter hy
      simp only [List.mem_singleton] at ho
      subst ho
      right
      exact ⟨y0, xgrid_nonneg hyX, by simpa using hyP, slZ_le hg0⟩

/-! ## The reduced set as a strip instance -/

lemma mem_Ared_even {A : Finset ℕ} {D x : ℕ} (hx : x % 2 = 0) : x ∈ Ared A D ↔ x ∈ A := by
  rw [Ared, mem_sdiff, mem_sdiff, S0, mem_filter]
  constructor
  · rintro ⟨h, -⟩; exact h
  · intro h
    refine ⟨h, fun ⟨⟨_, hc⟩, _⟩ => ?_⟩
    unfold IsT IsU at hc; omega

lemma Dd_Ared (n : ℕ) (A : Finset ℕ) (D : ℕ) : Dd n (Ared A D) = Dd n A := by
  unfold Dd
  congr 1
  ext x
  simp only [mem_sdiff]
  constructor
  · rintro ⟨hx, h⟩; exact ⟨hx, fun hA => h ((mem_Ared_even (mem_evs.1 hx).2).2 hA)⟩
  · rintro ⟨hx, h⟩; exact ⟨hx, fun hA => h ((mem_Ared_even (mem_evs.1 hx).2).1 hA)⟩

set_option maxHeartbeats 4000000 in
/-- **Strip soundness for `n ≥ P7`** (one strip box, all instances, given its certificates). -/
theorem stripSoundZ {ia ib ic : ℕ} (hGrid : GridBox ia ib ic) (hStrip : StripBox ia ib ic)
    (hP : StripPassesZ ia) {n : ℕ} (hnP : 37182145 ≤ n) {A : Finset ℕ} {m : ℕ}
    (hInst : Inst n A m) (hB : InBox n A m ia ib ic) : Supplies A m := by
  classical
  obtain ⟨hib, hic⟩ := hStrip
  have hib' := hib.symm
  subst hib' hic
  obtain ⟨hAsub, hcard, hm2, hmn⟩ := hInst
  have hDr := Dd_eq hAsub hcard
  have hnpos : 0 < n := by omega
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hB
  have hia1 : 1 ≤ ia := hGrid.1
  have hia19 : ia ≤ 19 := hGrid.2.2.2.1
  obtain ⟨i, hi10, hi1, hi2⟩ := pick10 (10 * ia) (1200 * kA A) n
    (by nlinarith) (by nlinarith)
  obtain ⟨jj, hj10, hj1, hj2⟩ := pick10 (10 * ia) (1200 * Rr n A) n
    (by nlinarith) (by nlinarith)
  have hrk : Rr n A < kA A := by omega
  have hjji : jj ≤ i := by
    have : (10 * ia + jj) * n < (10 * ia + i + 1) * n := by
      calc (10 * ia + jj) * n ≤ 1200 * Rr n A := hj1
        _ < 1200 * kA A := by omega
        _ ≤ (10 * ia + i + 1) * n := hi2
    have := Nat.lt_of_mul_lt_mul_right this
    omega
  set a : ℚ := (ia : ℚ) / 20 with ha
  set kl : ℚ := a + 1 / 200 * (i : ℚ) with hkl
  set kh : ℚ := kl + 1 / 200 with hkh
  set rl : ℚ := a + 1 / 200 * (jj : ℚ) with hrl
  set rh : ℚ := min (min (min (rl + 1 / 200) kh) (a + Mid.H)) 1 with hrh
  have hmem : (kl, kh, rl, rh) ∈ stripSubs ia := by
    unfold stripSubs
    simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, decide_eq_true_eq]
    refine ⟨(i : ℚ), ?_, (jj : ℚ), ⟨?_, ?_⟩, rfl⟩
    · simp; exact hi10
    · simp; exact hj10
    have hH : Mid.H = 1 / 20 := rfl
    have : (jj : ℚ) ≤ i := by exact_mod_cast hjji
    have : (jj : ℚ) < 10 := by exact_mod_cast hj10
    rw [lt_min_iff, hH]
    constructor <;> linarith
  obtain ⟨idx, hidx⟩ := List.mem_iff_getElem?.1 hmem
  have hidxlt : idx < (stripSubs ia).length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at hidx
    exact absurd hidx (by simp)
  obtain ⟨Mb, Mt, hone⟩ := hP idx hidxlt
  unfold stripOneZ at hone
  rw [hidx] at hone
  set d := min (kh - rl) Mid.H with hddef
  have hsub : stripSubZ Mb Mt (kl - d) kh rl (rh + d) d (19 / 20) = true := hone
  obtain ⟨⟨hMb, hMbw⟩, ⟨hMt, hMtw⟩, hopt1, hopt2⟩ := stripSubZ_spec hsub
  rw [show (kl - d - 4 * uwZ) - (kl - d - 4 * uwZ - kh) = kh by ring] at hMbw
  rw [show (1 - (rh + d) - 4 * uwZ) - (rl - (rh + d) - 4 * uwZ) = 1 - rl by ring] at hMtw
  -- rational facts
  set q : ℚ := (n : ℚ) / 6 with hqdef
  have hnq : (37182145 : ℚ) ≤ n := by exact_mod_cast hnP
  have hq : 0 < q := by rw [hqdef]; positivity
  have hH : Mid.H = 1 / 20 := rfl
  have c1 : (((10 * ia + i) * n : ℕ) : ℚ) ≤ ((1200 * kA A : ℕ) : ℚ) := by exact_mod_cast hi1
  have c2 : ((1200 * kA A : ℕ) : ℚ) ≤ (((10 * ia + i + 1) * n : ℕ) : ℚ) := by exact_mod_cast hi2
  have c3 : (((10 * ia + jj) * n : ℕ) : ℚ) ≤ ((1200 * Rr n A : ℕ) : ℚ) := by exact_mod_cast hj1
  have c4 : ((1200 * Rr n A : ℕ) : ℚ) ≤ (((10 * ia + jj + 1) * n : ℕ) : ℚ) := by exact_mod_cast hj2
  have c5 : ((ia * n : ℕ) : ℚ) ≤ ((120 * kA A : ℕ) : ℚ) := by exact_mod_cast h1
  have c6 : ((120 * kA A : ℕ) : ℚ) ≤ (((ia + 1) * n : ℕ) : ℚ) := by exact_mod_cast h2
  have c7 : ((ia * n : ℕ) : ℚ) ≤ ((120 * Rr n A : ℕ) : ℚ) := by exact_mod_cast h3
  have c8 : ((120 * Rr n A : ℕ) : ℚ) ≤ (((ia + 1) * n : ℕ) : ℚ) := by exact_mod_cast h4
  have c9 : ((19 * n : ℕ) : ℚ) < ((120 * m : ℕ) : ℚ) := by exact_mod_cast h5
  have c11 : ((Dd n A + Rr n A + 1 : ℕ) : ℚ) = (kA A : ℚ) := by exact_mod_cast hDr
  have cia : (1 : ℚ) ≤ ia := by exact_mod_cast hia1
  have cia' : (ia : ℚ) ≤ 19 := by exact_mod_cast hia19
  push_cast at c1 c2 c3 c4 c5 c6 c7 c8 c9 c11
  have hkl' : kl * q ≤ (kA A : ℚ) := by rw [hkl, ha, hqdef]; nlinarith
  have hkh' : (kA A : ℚ) ≤ kh * q := by rw [hkh, hkl, ha, hqdef]; nlinarith
  have hrl' : rl * q ≤ (Rr n A : ℚ) := by rw [hrl, ha, hqdef]; nlinarith
  have hrh' : (Rr n A : ℚ) ≤ rh * q := by
    rw [hrh, min_mul_of_nonneg _ _ hq.le, min_mul_of_nonneg _ _ hq.le,
      min_mul_of_nonneg _ _ hq.le]
    refine le_min (le_min (le_min ?_ ?_) ?_) ?_
    · rw [hrl, ha, hqdef]; nlinarith
    · have : (Rr n A : ℚ) + 1 ≤ kA A := by linarith [show (0 : ℚ) ≤ Dd n A from Nat.cast_nonneg _]
      linarith
    · rw [ha, hH, hqdef]; nlinarith
    · rw [hqdef]; nlinarith
  have hD' : (Dd n A : ℚ) ≤ d * q := by
    rw [hddef, min_mul_of_nonneg _ _ hq.le]
    refine le_min ?_ ?_
    · nlinarith
    · rw [hH, hqdef]; nlinarith
  have hd0 : 0 ≤ d := by
    have : (jj : ℚ) ≤ i := by exact_mod_cast hjji
    rw [hddef, hH]; refine le_min ?_ (by norm_num)
    rw [hkh, hkl, hrl]; nlinarith
  have hd20 : d ≤ 1 / 20 := (min_le_right _ _).trans (by rw [hH])
  have hdk : d ≤ kh - rl := min_le_left _ _
  have hTA : (1 - rh) * q - 1 / 3 ≤ ((tts n ∩ A).card : ℚ) := by
    have h := card_TA n A
    have : (((tts n ∩ A).card + Rr n A : ℕ) : ℚ) = (tts n).card := by exact_mod_cast h
    push_cast at this
    have := card_T_ge n
    rw [hqdef] at hrh' ⊢
    nlinarith
  have c9' : 19 / 20 * q < m := by rw [hqdef]; linarith
  have hrl1 : 1 / 20 ≤ rl := by
    rw [hrl, ha]; have : (0 : ℚ) ≤ jj := Nat.cast_nonneg _; linarith
  clear c1 c2 c3 c4 c5 c6 c7 c8 c9
  -- the adaptive discard
  set D := Dd n A with hDdef
  set aT := (A.filter IsT).card with haT
  have hS0 : (S0 A).card = aT + kA A := S0_card A
  have hDS : D ≤ (S0 A).card := by omega
  set A' := Ared A D with hA'def
  have hA'A : A' ⊆ A := Ared_sub A D
  have hA'n : A' ⊆ Icc 1 n := hA'A.trans hAsub
  have hdc : (A'.filter IsT).card + (A'.filter IsU).card + D = aT + kA A := discard_card hDS
  have ha'a : (A'.filter IsT).card ≤ aT := card_le_card (filter_Ared_sub A D IsT)
  have hk'k : (A'.filter IsU).card ≤ kA A := card_le_card (filter_Ared_sub A D IsU)
  have hDA' : Dd n A' = D := Dd_Ared n A D
  have hTA' : (A'.filter IsT).card + Rr n A' = (tts n).card := by
    rw [filterT_eq hA'n]; exact card_TA n A'
  have hTAo : aT + Rr n A = (tts n).card := by rw [haT, filterT_eq hAsub]; exact card_TA n A
  have hkA' : kA A' = (A'.filter IsU).card := rfl
  have cdc : ((A'.filter IsT).card : ℚ) + (A'.filter IsU).card + D = aT + kA A := by
    exact_mod_cast hdc
  have cTA' : ((A'.filter IsT).card : ℚ) + Rr n A' = (tts n).card := by exact_mod_cast hTA'
  have cTAo : (aT : ℚ) + Rr n A = (tts n).card := by exact_mod_cast hTAo
  have ca'a : ((A'.filter IsT).card : ℚ) ≤ aT := by exact_mod_cast ha'a
  have ck'k : ((A'.filter IsU).card : ℚ) ≤ kA A := by exact_mod_cast hk'k
  have hTAeq : ((tts n ∩ A).card : ℚ) = aT := by rw [haT, filterT_eq hAsub]
  have hH' : SCtxZ n A' (kl - d) kh rl (rh + d) d Mb Mt :=
    { hnP := hnP, hA := hA'n
      hkl := by
        rw [hkA', show (kl - d) * (n / 6 : ℚ) = kl * q - d * q by rw [hqdef]; ring]
        linarith
      hkh := by rw [hkA', ← hqdef]; linarith
      hrl := by rw [← hqdef]; linarith
      hrh := by
        rw [show (rh + d) * (n / 6 : ℚ) = rh * q + d * q by rw [hqdef]; ring]
        linarith
      hD := by rw [hDA']; exact hD'
      hd0 := hd0, hd2 := by linarith
      hTA := by
        rw [← filterT_eq hA'n]
        rw [hTAeq] at hTA
        rw [show (1 - (rh + d)) * (n / 6 : ℚ) - 1 / 3 = ((1 - rh) * q - 1 / 3) - d * q by
          rw [hqdef]; ring]
        linarith
      hkl0 := by
        have : kh = rl + (kh - rl) := by ring
        have : kl = kh - 1 / 200 := by rw [hkh]; ring
        linarith
      hkeep := by
        intro y hy hc
        rw [hDA']
        exact kept_rcnt hAsub (mem_W0_of hy hc)
      hMb := hMb, hMbw := hMbw, hMt := hMt, hMtw := hMtw }
  have hI0 : 1 + 2 * cR * n + EZ * ((n : ℚ) / 6) * uwZ ≤ (n / 6) * (1 / 2 - d) := by
    have hn6 : (n : ℚ) = 6 * q := by rw [hqdef]; ring
    rw [← hqdef]
    have h9 : q * (9 / 20) ≤ q * (1 / 2 - d) := mul_le_mul_of_nonneg_left (by linarith) hq.le
    have e1 : EZ * q * uwZ = q * (92956 * 6 / 37182145) := by unfold EZ uwZ; ring
    rw [e1, hn6]
    unfold cR
    linarith
  refine supplies_mono hA'A ?_
  -- sizes
  have hk4 : 4 ≤ kA A' := by
    have : (4 : ℚ) < kA A' := by
      have h1 := hH'.hkl
      have h2 := hH'.hkl0
      have h3 : (1 / 100 : ℚ) * (n / 6) ≤ (kl - d) * (n / 6) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
      linarith
    exact_mod_cast this.le
  have hm3 : 3 ≤ m := by
    have : (3 : ℚ) < m := by linarith
    exact_mod_cast this.le
  have hTm : m + 1 - kA A' ≤ (A'.filter IsT).card := by
    have hTge := card_T_ge n
    have hmq : (m : ℚ) ≤ q := by
      have : ((n / 6 : ℕ) : ℚ) ≤ (n : ℚ) / 6 := Nat.cast_div_le
      have h' : (m : ℚ) ≤ ((n / 6 : ℕ) : ℚ) := by exact_mod_cast hmn
      linarith
    have hTm' : m ≤ (tts n).card := by
      have := card_T_le n
      have : (m : ℚ) < (tts n).card + 1 := by
        have := card_T_ge n
        linarith
      exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
    rw [hkA']
    omega
  by_cases hkm : kA A' ≤ m
  · rcases hopt1 with ⟨x, o, hx0, hsurx, hsl⟩ | ⟨y, o, hy0, hsury, hsl⟩
    · exact strip_TUZ hH' rfl rfl rfl rfl (m := m) (t := m + 1 - kA A') (by omega) (by omega)
        (by omega) (by omega) hTm hx0 hsurx o hsl hI0
    · exact strip_UUZ hH' rfl rfl rfl rfl (m := m) (t := m + 1 - kA A') (by omega) (by omega)
        (by omega) (by omega) hTm hy0 hsury o hsl
  · have hkh19 : 19 / 20 ≤ kh := by
      have : (m : ℚ) + 1 ≤ kA A' := by exact_mod_cast (show m + 1 ≤ kA A' by omega)
      have hk' := hH'.hkh
      have h19 : 19 / 20 * q < kh * q := by rw [← hqdef] at hk'; linarith
      exact (lt_of_mul_lt_mul_right h19 hq.le).le
    rcases hopt2 hkh19 with ⟨x, o, hx0, hsurx, hsl⟩ | ⟨y, hy0, hsury, hsl⟩
    · have hne : (A'.filter IsU).Nonempty := card_pos.1 (by rw [← hkA']; omega)
      have huA := mem_filter.1 (topEl_mem _ hne)
      have hrs5 := (hH'.ustar_val hne).1
      obtain ⟨τ, hτA, hτT, -, -⟩ :=
        partner_TUZ hnP huA.1 hA'n huA.2 hrs5 hH'.hrh hsurx
      have hT1 : 1 ≤ (A'.filter IsT).card := card_pos.2 ⟨τ, mem_filter.2 ⟨hτA, hτT⟩⟩
      exact strip_TUZ hH' rfl rfl rfl rfl (m := m) (t := 1) le_rfl (by omega) (by omega) (by omega)
        hT1 hx0 hsurx o hsl hI0
    · exact strip_UU0Z hH' rfl rfl (m := m) hm2 (by omega) hy0 hsury hsl

/-- **`RegimeStripTail` from the strip certificates.** -/
theorem regimeStripTail_of_certs (hP : ∀ ia, 1 ≤ ia → ia ≤ 19 → StripPassesZ ia) :
    Erdos883.AsymSound.RegimeStripTail := by
  intro n hn A m hI ia ib ic hG hS hB
  exact hasCycle_of_supplies lemmaGStatement_holds
    (stripSoundZ hG hS (hP ia hG.1 (by have := hG.2.2.2.1; have := hS.1; omega)) hn hI hB)

end Erdos883.AsymZ2
