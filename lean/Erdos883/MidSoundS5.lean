import Erdos883.MidSoundS4

/-!
# Mid-range soundness (F5), part S5: the UU (`t ≥ 1`) and UU0 (`t = 0`) strip strategies

* `strip_UU` : `t ≥ 1`, F3's `Link.uuStrat` (bridge (B) + framed block `[u'] ++ IL(T) ++ [w₀]`).
* `uu0Strat` : a **new** UU0 strategy whose bridge path is `[u'] ++ IL(window) ++ [u*]`, the framed
  shape (F) of the model `[p] ++ iseq bx ++ [rs]` (F3's `uuStrat` at `t = 0` has the layout
  `[u'] ++ [z_top] ++ rev IL(rest) ++ [u*]`, which is not the model's shape: F4's finding (3)).
* `strip_UU0` : `t = 0`, `j = m + 1 ≤ k`.
-/

namespace Erdos883.MidSound

open Finset Erdos883.Sieve Erdos883.Assembly Erdos883.Cn Erdos883.Asym Erdos883.Mid Erdos883.Link
open Erdos883.Cell Erdos883.Asym.Box

/-! ## The UU0 strategy -/

/-- Bridges of UU0: `w i = BW[ilIdx N i]` for `i < N`, `w N = u*`. -/
noncomputable def uu0W (BW : Finset ℕ) (ustar N : ℕ) (i : ℕ) : ℕ :=
  if i < N then wget BW N (ilIdx N i) else ustar

/-- **The UU0 strategy** (`t = 0`, `j = m + 1`): cycle `u' — w 0 — ⋯ — w (m-2) — u* — u'` with
`w i = BW[ilIdx (m-1) i]`, `BW = top (m-1) of U_A ∖ {u*, u'}`. -/
noncomputable def uu0Strat {A : Finset ℕ} {m : ℕ} (hne : (A.filter IsU).Nonempty) (u' : ℕ)
    (hm : 1 ≤ m) (hu'A : u' ∈ A) (hu'U : IsU u') (hu'ne : u' ≠ topEl (A.filter IsU) hne)
    (hdef : Nat.Coprime (topEl (A.filter IsU) hne) u')
    (hBW : m - 1 ≤ ((A.filter IsU) \ {topEl (A.filter IsU) hne, u'}).card) : UUStrategy A m where
  t := 0
  j := m + 1
  u' := u'
  τ := fun _ => 0
  w := uu0W ((A.filter IsU) \ {topEl (A.filter IsU) hne, u'}) (topEl (A.filter IsU) hne) (m - 1)
  hj := by omega
  hm := by omega
  hτA := fun i hi => absurd hi (Nat.not_lt_zero _)
  hτT := fun i hi => absurd hi (Nat.not_lt_zero _)
  hτ := fun i hi => absurd hi (Nat.not_lt_zero _)
  hu'A := hu'A
  hu'U := hu'U
  hwA := fun i hi => by
    unfold uu0W
    split_ifs with h
    · exact (mem_filter.1 (mem_sdiff.1 (wget_mem hBW (ilIdx_lt h))).1).1
    · exact (mem_filter.1 (topEl_mem _ hne)).1
  hwU := fun i hi => by
    unfold uu0W
    split_ifs with h
    · exact (mem_filter.1 (mem_sdiff.1 (wget_mem hBW (ilIdx_lt h))).1).2
    · exact (mem_filter.1 (topEl_mem _ hne)).2
  hw := fun a ha b hb h => by
    unfold uu0W at h
    split_ifs at h with h1 h2 h2
    · exact ilIdx_inj h1 h2 (wget_inj hBW (ilIdx_lt h1) (ilIdx_lt h2) h)
    · have := wget_mem hBW (ilIdx_lt h1); rw [h] at this; simp at this
    · have := wget_mem hBW (ilIdx_lt h2); rw [← h] at this; simp at this
    · omega
  hu'w := fun i hi h => by
    unfold uu0W at h
    split_ifs at h with h1
    · have := wget_mem hBW (ilIdx_lt h1); rw [h] at this; simp at this
    · exact hu'ne h.symm
  hdef := by
    show Nat.Coprime (uu0W _ _ (m - 1) (m + 1 - 2)) u'
    unfold uu0W
    rw [if_neg (by omega)]
    exact hdef


/-- Canonical form of the UU0 strip model. -/
theorem bw_UU0_eq (mdl : Model) (u THR : ℚ) (Mb Mt : ℕ) (rs p : ℚ) (bwin : ℚ × ℚ) (d : ℚ)
    (hb : bwin.1 < bwin.2) (hMb : 2 ≤ Mb) (hQU : ∀ s, 0 ≤ mdl.QU s) (hrs : 0 ≤ rs) (hp : 0 ≤ p) :
    buildWindows ⟨mdl, u, Mb, THR⟩ ⟨mdl, u, Mt, THR⟩ rs p false bwin none d 0 true =
      ⟨(segItems 0 ((bwin.2 - bwin.1) / Mb)
          (flb (phiB d) p (cellVal (fun s => mdl.QU (bwin.1 + s)) ((bwin.2 - bwin.1) / Mb)) Mb rs)
          (Mb + 1)).map Prod.fst,
        (segItems 0 ((bwin.2 - bwin.1) / Mb)
          (flb (phiB d) p (cellVal (fun s => mdl.QU (bwin.1 + s)) ((bwin.2 - bwin.1) / Mb)) Mb rs)
          (Mb + 1)).map Prod.snd,
        (bwin.2 - bwin.1) / Mb + 0 / Mt⟩ := by
  rw [buildWindows_unfold_UU0, bseg0_eq ⟨mdl, u, Mb, THR⟩ rs p bwin d hb hMb hQU hrs hp,
    List.append_nil]

variable {I : Iv} {mdl : Model} {n : ℕ} {A : Finset ℕ} {kl kh rl rh d : ℚ} {Mb Mt : ℕ}

set_option maxHeartbeats 2000000 in
/-- **The UU0 strip strategy** (`t = 0`, `j = m + 1 ≤ k`). -/
theorem strip_UU0 (H : SCtx I mdl n A kl kh rl rh d Mb Mt) {bwin : ℚ × ℚ}
    (hb1 : bwin.1 = kl - 4 * I.u1 - kh) (hb2 : bwin.2 = kl - 4 * I.u1)
    {m : ℕ} (hm2 : 2 ≤ m) (hmk : m + 1 ≤ kA A)
    {y : ℚ} (hy0 : 0 ≤ y) (hsur : I.THR < kl - mdl.FU y - 2 * (1 - mdl.QU kl))
    (hslack : 0 ≤ slackPv K0 (buildWindows ⟨mdl, I.u1, Mb, I.THR⟩ ⟨mdl, I.u1, Mt, I.THR⟩
      (mdl.QU kl) y false bwin none d 0 true) I.u1 I.e) : Supplies A m := by
  classical
  have hA := H.hA
  have hq := H.hq
  have hqu := H.hqu
  have he0 : (0 : ℚ) ≤ I.e := Nat.cast_nonneg _
  have hne : (A.filter IsU).Nonempty := card_pos.1 (by unfold kA at hmk; omega)
  set ustar := topEl (A.filter IsU) hne with hustar
  have huA : ustar ∈ A ∧ IsU ustar := mem_filter.1 (topEl_mem _ hne)
  have hrs : mdl.QU kl ≤ rho5 ustar := topEl_value H.hUsub hne (qvalid_U H.hV H.hn) H.hkl
  obtain ⟨u', hu'A, hu'U, hne', hcop, hyu⟩ :=
    partner_UU H.hC H.hW5 H.hN1 H.hV H.hn huA.1 hA hrs H.hkl hsur
  have hu'mem : u' ∈ A.filter IsU := mem_filter.2 ⟨hu'A, hu'U⟩
  set BW := (A.filter IsU) \ {ustar, u'} with hBWdef
  have hBWc : BW.card = kA A - 2 := card_UA_erase2 hne hu'mem hne'
  have hBW : m - 1 ≤ BW.card := by omega
  set S := uu0Strat (A := A) (m := m) hne u' (by omega) hu'A hu'U hne' hcop hBW with hS
  refine Or.inr ⟨S, fun dd => (S.demands dd).card, fun _ _ => le_rfl, ?_⟩
  have hSt : S.t = 0 := rfl
  have hSu : S.u' = u' := rfl
  have hwS : S.w = uu0W BW ustar (m - 1) := rfl
  have hBW' : m - 1 ≤ BW.card := hBW
  set b := bUU 0 u' S.τ S.w with hb
  have hdem : ∀ dd, S.demands dd = demand A b 0 (block 0 S.τ) dd := by
    intro dd
    show demandUU A S.t S.u' S.τ S.w dd = _
    rw [hSt, hSu, hb]; rfl
  have hb0 : b 0 = u' := by rw [hb]; unfold bUU; rw [if_pos rfl]
  have hbi : ∀ i, 1 ≤ i → b i = S.w (i - 1) := by
    intro i hi; rw [hb]; unfold bUU; rw [if_neg (by omega), if_neg (by omega)]; rfl
  have hwmem : ∀ i, i < m → S.w i ∈ A ∧ IsU (S.w i) := by
    intro i hi
    rw [hwS]; unfold uu0W
    split_ifs with h
    · have := wget_mem hBW' (ilIdx_lt h)
      exact mem_filter.1 (mem_sdiff.1 this).1
    · exact huA
  have hcls : ∀ i ≤ m, b i ∈ A ∧ IsU (b i) := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rw [hb0]; exact ⟨hu'A, hu'U⟩
    · rw [hbi i hpos]; exact hwmem _ (by omega)
  set Λ : ℕ → ℚ := fun dd => if dd < 0 then phiT d (rho5 (b dd)) (rho5 (b (dd + 1)))
      else phiB d (rho5 (b dd)) (rho5 (b (dd + 1))) with hΛ
  have hℓ : ∀ dd < m, (n / 6 : ℚ) * Λ dd - I.e ≤ (S.demands dd).card := by
    intro dd hdd
    have h1 := hcls dd (by omega)
    have h2 := hcls (dd + 1) (by omega)
    rw [hdem]
    exact demand_phi H.hC H.hn hA H.hd2 hq H.hD H.hrh b 0 (block 0 S.τ) dd ⟨h1.1, h2.1⟩
      ⟨Or.inr h1.2, Or.inr h2.2⟩ (fun _ => ⟨h1.2, h2.2⟩)
  set zB := zwin BW (m - 1) with hzB
  have hpath : ∀ i ≤ m, rho5 (b i) = fpath (rho5 u') zB (m - 1) (rho5 ustar) i := by
    intro i hi
    unfold fpath
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rw [hb0, if_pos rfl]
    · rw [hbi i hpos, hwS, if_neg (by omega)]
      unfold uu0W
      by_cases him : i ≤ m - 1
      · rw [if_pos (by omega), if_pos him, hzB, zwin_eq_wget]
      · rw [if_neg (by omega), if_neg him]
  have hlist : (List.range m).map Λ = framedLBs (phiB d) (rho5 u') zB (m - 1) (rho5 ustar) := by
    have e1 : (List.range m).map Λ =
        (List.range m).map (fun i => phiB d (rho5 (b i)) (rho5 (b (i + 1)))) := by
      apply List.map_congr_left
      intro i _
      simp only [hΛ]; simp
    rw [e1, map_pairs_fwd (phiB d) (fun i => rho5 (b i))
      (fpath (rho5 u') zB (m - 1) (rho5 ustar)) m hpath,
      framedLBs_eq_flb _ _ _ (by omega), show m - 1 + 1 = m by omega]
    rfl
  -- the model
  have hbwin : bwin.1 < bwin.2 := by rw [hb1, hb2]; linarith [H.hkh0]
  have hQU := H.hV.1
  have hmod := bw_UU0_eq mdl I.u1 I.THR Mb Mt (mdl.QU kl) y bwin d hbwin H.hMb hQU (hQU kl) hy0
  rw [hmod] at hslack
  have hLB : bwin.2 - bwin.1 = kh := by rw [hb1, hb2]; ring
  have hMbpos : (0 : ℚ) < Mb := by exact_mod_cast (show 0 < Mb by have := H.hMb; omega)
  have hwB : 1 ≤ (bwin.2 - bwin.1) / Mb * (n / 6) := by rw [hLB]; exact H.hw H.hMb H.hMbw
  have hLBe : (Mb : ℚ) * ((bwin.2 - bwin.1) / Mb) = bwin.2 - bwin.1 := by field_simp
  have hxB0 := H.bridge_H1 hb1 hb2 (F := {ustar, u'}) card_le_two (K := m - 1) hBW
  have hNB : ((m - 1 : ℕ) : ℚ) ≤ (bwin.2 - bwin.1) * (n / 6) + 1 := by
    rw [hLB]
    have h1 : ((m - 1 : ℕ) : ℚ) ≤ kA A := by exact_mod_cast (show m - 1 ≤ kA A by omega)
    have := H.hkh
    linarith
  have key := core_F (phiB_mono d) (phiB_symm d) (monoShift H.hV.2.1 bwin.1) hq hwB H.hMb hLBe
    (NB := m - 1) (by omega) hNB zB hxB0 hyu hrs (D := (bwin.2 - bwin.1) / Mb + 0 / Mt)
    (by simp) hqu he0 hslack
  refine goodList_of_base (t0 := 0) (by omega) he0 (by norm_num : (0 : ℚ) ≤ 21) hℓ ?_
    (fun dd hdd => absurd hdd (by omega)) (by norm_num) (I0 := 0) (by norm_num)
  have e2 : (List.range (m - 0)).map (fun i => Λ (0 + i)) = (List.range m).map Λ := by simp
  rw [e2, hlist]
  rwa [show (n / 6 : ℚ) * 0 + I.e + 21 = I.e + 21 by ring] at key

end Erdos883.MidSound
