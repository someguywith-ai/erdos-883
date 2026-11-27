import Erdos883.LinkList

/-!
# Link (F3), part 7: the real TU / UU strategies built from top windows

The strategy of manuscript §9.1 / P1's `build_explicit`, as `Assembly.TUStrategy` /
`Assembly.UUStrategy` data, with every socket an entry of a top window (`LinkRank.win`):

* TU (`tuStrat`): `u* = topEl U_A`; bridges `w 0 = ` top of the window `BW = win (U_A ∖ {u*}) (j-1)`,
  `w i = BW[ilIdx (j-2) (j-2-i)]` for `1 ≤ i ≤ j-2` (the interleave of the other `j-2` bridges,
  read from the `u*` end), `w (j-1) = u*`; block `τ 0 = τ_def`, `τ i = TB[ilIdx (t-1) (i-1)]`
  (or the reversed orientation) with `TB = win (T_A ∖ {τ_def}) (t-1)`.
  So the cycle reads `τ_def, IL(TB), pad, top bridge, IL(rest of BW), u*` — exactly P1's
  `seq = [x] + s1 + [bend]` and `bpath = [rs] + iseq(bx[:-1]) + [bx[-1]]` (read backwards).
* UU (`uuStrat`, `t ≥ 1` or `t = 0`): `u' = ` the partner, free bridges `win (U_A ∖ {u*, u'}) (j-2)`
  arranged the same way, block `τ i = TB[ilIdx t i]` (or reversed), `TB = win T_A t`.

The windows satisfy the Cell-Lemma hypotheses by `LinkRank.zwin_sorted`, `LinkRank.zwin_H1`,
and every demand bound by `LinkList.*.demand_lb`. The socket identities (`tu_w_*`, `tu_τ_*`, …) are
`rfl`-level and say which window entry sits at which socket.
-/

namespace Erdos883.Link

open Finset Erdos883.Sieve Erdos883.Assembly Erdos883.Cn Erdos883.Asym

/-! ## Interleave index injectivity -/

lemma ilIdx_inj {L a b : ℕ} (ha : a < L) (hb : b < L) (h : ilIdx L a = ilIdx L b) : a = b := by
  unfold ilIdx at h; split_ifs at h <;> omega

/-- Orientation map on `[0, N)`: identity or reversal. -/
def ori (orient : Bool) (N k : ℕ) : ℕ := if orient then N - 1 - k else k

lemma ori_lt {o : Bool} {N k : ℕ} (hk : k < N) : ori o N k < N := by
  unfold ori; split <;> omega

lemma ori_inj {o : Bool} {N a b : ℕ} (ha : a < N) (hb : b < N) (h : ori o N a = ori o N b) :
    a = b := by
  unfold ori at h; split at h <;> omega

/-- Entry `k` of a window (0 outside). -/
noncomputable def wget (S : Finset ℕ) (K k : ℕ) : ℕ := (win S K).getD k 0

lemma wget_eq {S : Finset ℕ} {K k : ℕ} (hk : k < (win S K).length) :
    wget S K k = (win S K)[k] := by unfold wget; rw [List.getD_eq_getElem _ _ hk]

lemma wget_mem {S : Finset ℕ} {K k : ℕ} (hK : K ≤ S.card) (hk : k < K) : wget S K k ∈ S := by
  have hk' : k < (win S K).length := by rw [length_win _ hK]; exact hk
  rw [wget_eq hk']; exact win_getElem_mem k hk'

lemma wget_inj {S : Finset ℕ} {K a b : ℕ} (hK : K ≤ S.card) (ha : a < K) (hb : b < K)
    (h : wget S K a = wget S K b) : a = b := by
  have ha' : a < (win S K).length := by rw [length_win _ hK]; exact ha
  have hb' : b < (win S K).length := by rw [length_win _ hK]; exact hb
  rw [wget_eq ha', wget_eq hb'] at h
  exact (List.Nodup.getElem_inj_iff (win_nodup S K)).1 h

lemma zwin_eq_wget (S : Finset ℕ) (K k : ℕ) : zwin S K k = rho5 (wget S K k) := rfl

/-! ## TU -/

/-- Bridges of the TU strategy (`w (j-1) = u*`, `w 0 =` top of `BW`). -/
noncomputable def tuW (BW : Finset ℕ) (ustar j : ℕ) (i : ℕ) : ℕ :=
  if i + 1 = j then ustar
  else if i = 0 then wget BW (j - 1) (j - 2)
  else wget BW (j - 1) (ilIdx (j - 2) (j - 2 - i))

/-- Block of the TU strategy (`τ 0 = τ_def`). -/
noncomputable def tuTau (TB : Finset ℕ) (τd t : ℕ) (orient : Bool) (i : ℕ) : ℕ :=
  if i = 0 then τd else wget TB (t - 1) (ilIdx (t - 1) (ori orient (t - 1) (i - 1)))

lemma tuW_mem {BW : Finset ℕ} {ustar j i : ℕ} (hj : 1 ≤ j) (hBW : j - 1 ≤ BW.card) (hi : i < j) :
    tuW BW ustar j i = ustar ∨ tuW BW ustar j i ∈ BW := by
  unfold tuW
  split_ifs with h1 h2
  · exact Or.inl rfl
  · exact Or.inr (wget_mem hBW (by omega))
  · exact Or.inr (wget_mem hBW (by have := ilIdx_lt (L := j - 2) (k := j - 2 - i) (by omega); omega))

/-- Window index of the non-`u*` bridge `w i` (`i + 1 < j`). -/
def bidx (j i : ℕ) : ℕ := if i = 0 then j - 2 else ilIdx (j - 2) (j - 2 - i)

lemma bidx_lt {j i : ℕ} (hi : i + 1 < j) : bidx j i < j - 1 := by
  unfold bidx; split_ifs with h
  · omega
  · have := ilIdx_lt (L := j - 2) (k := j - 2 - i) (by omega); omega

lemma bidx_inj {j a b : ℕ} (ha : a + 1 < j) (hb : b + 1 < j) (h : bidx j a = bidx j b) :
    a = b := by
  unfold bidx at h
  split_ifs at h with h1 h2 h2
  · omega
  · have := ilIdx_lt (L := j - 2) (k := j - 2 - b) (by omega); omega
  · have := ilIdx_lt (L := j - 2) (k := j - 2 - a) (by omega); omega
  · have := ilIdx_inj (by omega) (by omega) h; omega

lemma tuW_of_lt {BW : Finset ℕ} {ustar j i : ℕ} (hi : i + 1 < j) :
    tuW BW ustar j i = wget BW (j - 1) (bidx j i) := by
  unfold tuW bidx
  rw [ite_eq_right (by omega)]
  split_ifs <;> rfl

lemma tuW_inj {BW : Finset ℕ} {ustar j : ℕ} (hBW : j - 1 ≤ BW.card) (hu : ustar ∉ BW)
    {a b : ℕ} (ha : a < j) (hb : b < j) (h : tuW BW ustar j a = tuW BW ustar j b) : a = b := by
  have hlast : ∀ i, i + 1 = j → tuW BW ustar j i = ustar := fun i hi => by
    unfold tuW; rw [ite_eq_left hi]
  rcases Nat.lt_or_ge (a + 1) j with ha' | ha' <;> rcases Nat.lt_or_ge (b + 1) j with hb' | hb'
  · rw [tuW_of_lt ha', tuW_of_lt hb'] at h
    exact bidx_inj ha' hb' (wget_inj hBW (bidx_lt ha') (bidx_lt hb') h)
  · rw [tuW_of_lt ha', hlast b (by omega)] at h
    exact absurd (h ▸ wget_mem hBW (bidx_lt ha')) hu
  · rw [tuW_of_lt hb', hlast a (by omega)] at h
    exact absurd (h ▸ wget_mem hBW (bidx_lt hb')) hu
  · omega

lemma tuTau_mem {TB : Finset ℕ} {τd t : ℕ} {o : Bool} (hTB : t - 1 ≤ TB.card) {i : ℕ}
    (hi : i < t) : tuTau TB τd t o i = τd ∨ tuTau TB τd t o i ∈ TB := by
  unfold tuTau
  split_ifs with h
  · exact Or.inl rfl
  · exact Or.inr (wget_mem hTB (ilIdx_lt (ori_lt (by omega))))

lemma tuTau_inj {TB : Finset ℕ} {τd t : ℕ} {o : Bool} (hTB : t - 1 ≤ TB.card) (hτ : τd ∉ TB)
    {a b : ℕ} (ha : a < t) (hb : b < t) (h : tuTau TB τd t o a = tuTau TB τd t o b) : a = b := by
  unfold tuTau at h
  split_ifs at h with h1 h2 h2
  · omega
  · exact absurd (h ▸ wget_mem hTB (ilIdx_lt (ori_lt (by omega)))) hτ
  · exact absurd (h.symm ▸ wget_mem hTB (ilIdx_lt (ori_lt (by omega)))) hτ
  · have h' := wget_inj hTB (ilIdx_lt (ori_lt (by omega))) (ilIdx_lt (ori_lt (by omega))) h
    have h'' := ilIdx_inj (ori_lt (by omega)) (ori_lt (by omega)) h'
    have := ori_inj (by omega) (by omega) h''
    omega

/-- **The real TU strategy.** `UA = A ∩ U`, `u* = topEl UA`, `τ_def ∈ T_A` coprime to `u*`,
`t + j = m + 1`, window sizes feasible. -/
noncomputable def tuStrat {A : Finset ℕ} {m : ℕ} (hne : (A.filter IsU).Nonempty) (τd t j : ℕ)
    (orient : Bool) (ht : 1 ≤ t) (hj : 1 ≤ j) (hm : t + j = m + 1)
    (hτdA : τd ∈ A) (hτdT : IsT τd)
    (hdef : Nat.Coprime (topEl (A.filter IsU) hne) τd)
    (hBW : j - 1 ≤ ((A.filter IsU) \ {topEl (A.filter IsU) hne}).card)
    (hTB : t - 1 ≤ ((A.filter IsT) \ {τd}).card) : TUStrategy A m where
  t := t
  j := j
  τ := tuTau ((A.filter IsT) \ {τd}) τd t orient
  w := tuW ((A.filter IsU) \ {topEl (A.filter IsU) hne}) (topEl (A.filter IsU) hne) j
  ht := ht
  hj := hj
  hm := hm
  hτA := fun i hi => by
    rcases tuTau_mem (o := orient) (τd := τd) hTB hi with h | h
    · rw [h]; exact hτdA
    · exact (mem_filter.1 (mem_sdiff.1 h).1).1
  hτT := fun i hi => by
    rcases tuTau_mem (o := orient) (τd := τd) hTB hi with h | h
    · rw [h]; exact hτdT
    · exact (mem_filter.1 (mem_sdiff.1 h).1).2
  hτ := fun a ha b hb h => tuTau_inj hTB (by simp) ha hb h
  hwA := fun i hi => by
    rcases tuW_mem (ustar := topEl (A.filter IsU) hne) hj hBW hi with h | h
    · rw [h]; exact (mem_filter.1 (topEl_mem _ hne)).1
    · exact (mem_filter.1 (mem_sdiff.1 h).1).1
  hwU := fun i hi => by
    rcases tuW_mem (ustar := topEl (A.filter IsU) hne) hj hBW hi with h | h
    · rw [h]; exact (mem_filter.1 (topEl_mem _ hne)).2
    · exact (mem_filter.1 (mem_sdiff.1 h).1).2
  hw := fun a ha b hb h => tuW_inj hBW (by simp) ha hb h
  hdef := by
    show Nat.Coprime (tuW _ _ j (j - 1)) (tuTau _ τd t orient 0)
    unfold tuW tuTau
    rw [ite_eq_left (by omega), ite_eq_left rfl]
    exact hdef

/-! ### Socket identities (TU) -/

lemma tu_w_last {BW : Finset ℕ} {ustar j : ℕ} (hj : 1 ≤ j) : tuW BW ustar j (j - 1) = ustar := by
  unfold tuW; rw [ite_eq_left (by omega)]

lemma tu_w_zero {BW : Finset ℕ} {ustar j : ℕ} (hj : 2 ≤ j) :
    tuW BW ustar j 0 = wget BW (j - 1) (j - 2) := by
  unfold tuW; rw [ite_eq_right (by omega), ite_eq_left rfl]

lemma tu_w_mid {BW : Finset ℕ} {ustar j i : ℕ} (hi0 : 1 ≤ i) (hi : i + 1 < j) :
    tuW BW ustar j i = wget BW (j - 1) (ilIdx (j - 2) (j - 2 - i)) := by
  unfold tuW; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

lemma tu_τ_zero {TB : Finset ℕ} {τd t : ℕ} {o : Bool} : tuTau TB τd t o 0 = τd := by
  unfold tuTau; rw [ite_eq_left rfl]

lemma tu_τ_pos {TB : Finset ℕ} {τd t : ℕ} {o : Bool} {i : ℕ} (hi : 1 ≤ i) :
    tuTau TB τd t o i = wget TB (t - 1) (ilIdx (t - 1) (ori o (t - 1) (i - 1))) := by
  unfold tuTau; rw [ite_eq_right (by omega)]

/-! ## UU -/

/-- Bridges of the UU strategy: `w (j-2) = u*`, `w 0 =` top free bridge, the others interleaved.
(For `t = 0`, UU0, the same list: the cycle is `u' — w 0 — ⋯ — w (j-2) = u* — u'`.) -/
noncomputable def uuW (BW : Finset ℕ) (ustar j : ℕ) (i : ℕ) : ℕ := tuW BW ustar (j - 1) i

/-- Block of the UU strategy (`t` elements, all from the window `TB`). -/
noncomputable def uuTau (TB : Finset ℕ) (t : ℕ) (orient : Bool) (i : ℕ) : ℕ :=
  wget TB t (ilIdx t (ori orient t i))

/-- **The real UU / UU0 strategy.** `u' ∈ U_A ∖ {u*}` coprime to `u*`. -/
noncomputable def uuStrat {A : Finset ℕ} {m : ℕ} (hne : (A.filter IsU).Nonempty) (u' t j : ℕ)
    (orient : Bool) (hj : 2 ≤ j) (hm : t + j = m + 1)
    (hu'A : u' ∈ A) (hu'U : IsU u') (hu'ne : u' ≠ topEl (A.filter IsU) hne)
    (hdef : Nat.Coprime (topEl (A.filter IsU) hne) u')
    (hBW : j - 2 ≤ ((A.filter IsU) \ {topEl (A.filter IsU) hne, u'}).card)
    (hTB : t ≤ (A.filter IsT).card) : UUStrategy A m where
  t := t
  j := j
  u' := u'
  τ := uuTau (A.filter IsT) t orient
  w := uuW ((A.filter IsU) \ {topEl (A.filter IsU) hne, u'}) (topEl (A.filter IsU) hne) j
  hj := hj
  hm := hm
  hτA := fun i hi => (mem_filter.1 (wget_mem hTB (ilIdx_lt (ori_lt hi)))).1
  hτT := fun i hi => (mem_filter.1 (wget_mem hTB (ilIdx_lt (ori_lt hi)))).2
  hτ := fun a ha b hb h => by
    have h' := wget_inj hTB (ilIdx_lt (ori_lt ha)) (ilIdx_lt (ori_lt hb)) h
    exact ori_inj ha hb (ilIdx_inj (ori_lt ha) (ori_lt hb) h')
  hu'A := hu'A
  hu'U := hu'U
  hwA := fun i hi => by
    rcases tuW_mem (ustar := topEl (A.filter IsU) hne) (by omega)
      (show j - 1 - 1 ≤ _ by omega) hi with h | h
    · unfold uuW; rw [h]; exact (mem_filter.1 (topEl_mem _ hne)).1
    · exact (mem_filter.1 (mem_sdiff.1 h).1).1
  hwU := fun i hi => by
    rcases tuW_mem (ustar := topEl (A.filter IsU) hne) (by omega)
      (show j - 1 - 1 ≤ _ by omega) hi with h | h
    · unfold uuW; rw [h]; exact (mem_filter.1 (topEl_mem _ hne)).2
    · exact (mem_filter.1 (mem_sdiff.1 h).1).2
  hw := fun a ha b hb h => tuW_inj (show j - 1 - 1 ≤ _ by omega) (by simp) ha hb h
  hu'w := fun i hi h => by
    rcases tuW_mem (ustar := topEl (A.filter IsU) hne) (by omega)
      (show j - 1 - 1 ≤ _ by omega) hi with h' | h'
    · unfold uuW at h; rw [h'] at h; exact hu'ne h.symm
    · unfold uuW at h; rw [h] at h'; simp at h'
  hdef := by
    show Nat.Coprime (tuW _ _ (j - 1) (j - 2)) u'
    rw [show j - 2 = j - 1 - 1 by omega, tu_w_last (by omega)]
    exact hdef

/-! ## Window sizes are feasible (cardinalities) -/

/-- `|U_A ∖ {u*}| = k - 1`. -/
lemma card_UA_erase {A : Finset ℕ} (hne : (A.filter IsU).Nonempty) :
    ((A.filter IsU) \ {topEl (A.filter IsU) hne}).card = kA A - 1 := by
  rw [card_sdiff_of_subset (singleton_subset_iff.2 (topEl_mem _ hne)), card_singleton]; rfl

/-- `|U_A ∖ {u*, u'}| = k - 2`. -/
lemma card_UA_erase2 {A : Finset ℕ} (hne : (A.filter IsU).Nonempty) {u' : ℕ}
    (hu' : u' ∈ A.filter IsU) (hne' : u' ≠ topEl (A.filter IsU) hne) :
    ((A.filter IsU) \ {topEl (A.filter IsU) hne, u'}).card = kA A - 2 := by
  have hsub : ({topEl (A.filter IsU) hne, u'} : Finset ℕ) ⊆ A.filter IsU := by
    intro x hx; rw [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact topEl_mem _ hne
    · exact hu'
  rw [card_sdiff_of_subset hsub, card_pair (Ne.symm hne')]; rfl

/-- `A.filter IsT = T_A` (for `A ⊆ [1,n]`). -/
lemma filterT_eq {n : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 n) : A.filter IsT = tts n ∩ A := by
  ext x; simp only [mem_filter, mem_inter, mem_tts]
  constructor
  · rintro ⟨hx, h⟩; exact ⟨⟨hA hx, h⟩, hx⟩
  · rintro ⟨⟨_, h⟩, hx⟩; exact ⟨hx, h⟩

end Erdos883.Link
