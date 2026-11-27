import Erdos883.MidSoundS8

/-!
# Mid-range box soundness (F6), part B1: the box lower bound and `buildExplicit` segments

* `phiX` : the box link lower bound `pos0 (3ab - d) + pos0 (ab - ρ_hi - t)` (with the `T`-link
  term), monotone and symmetric on all of `ℚ`.
* `bItemsG` : the bridge items of `buildExplicit` for a generic pair-LB function `g`.
* `bsegG_eq`, `bseg0G_eq` : the bridge segments (shapes B and F) as `segItems`.
-/

namespace Erdos883.MidSound

open Finset Erdos883.Asym.Box Erdos883.Mid Erdos883.Cell

/-! ## The box link lower bound -/

/-- Link lower bound of the box model, `pos0 (3ab - d) + pos0 (ab - ρ_hi - t)`. -/
def phiX (d rh t : ℚ) (a b : ℚ) : ℚ :=
  max (3 * (max a 0 * max b 0) - d) 0 + max (max a 0 * max b 0 - rh - t) 0

lemma phiX_mono (d rh t : ℚ) :
    ∀ a a' b b' : ℚ, a ≤ a' → b ≤ b' → phiX d rh t a b ≤ phiX d rh t a' b' := by
  intro a a' b b' ha hb
  unfold phiX
  have h1 : max a 0 ≤ max a' 0 := max_le_max ha le_rfl
  have h2 : max b 0 ≤ max b' 0 := max_le_max hb le_rfl
  have := mul_le_mul h1 h2 (le_max_right _ _) (le_trans (le_max_right _ _) h1)
  exact add_le_add (max_le_max (by linarith) le_rfl) (max_le_max (by linarith) le_rfl)

lemma phiX_symm (d rh t a b : ℚ) : phiX d rh t a b = phiX d rh t b a := by
  unfold phiX; ring_nf

lemma phiX_of_nonneg {d rh t dE dS a b : ℚ} (hd : dE + dS = d) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    phiX d rh t a b = pos0 (3 * (a * b) - dE - dS) + pos0 (a * b - rh - t) := by
  simp only [phiX, pos0, max_eq_left ha, max_eq_left hb]
  rw [show 3 * (a * b) - dE - dS = 3 * (a * b) - d by rw [← hd]; ring]

/-! ## Bridge items with a generic pair bound -/

/-- The bridge items of `buildExplicit` (pair LB `g (product)`). -/
def bItemsG (bpath : List ℚ) (g : ℚ → ℚ) (bw : ℚ) : List (Item × Option (ℕ × ℕ × ℕ)) :=
  let pp := List.zipWith (· * ·) bpath bpath.tail
  let L := pp.length
  let bitems : List (Item × Option (ℕ × ℕ × ℕ)) :=
    (List.range L).map fun i =>
      let pr := pp.getD i 0
      let lb := g pr
      let isEnd := i = 0 ∨ (i = L - 1 ∧ L > 1)
      let it : Item := if isEnd ∨ bw = 0 then (lb, 0, 1) else (lb, bw, 0)
      let tg := if 1 ≤ i ∧ i + 2 ≤ L then some (0, (i - 1) % 2, (i - 1) / 2) else none
      (it, tg)
  if bpath.length > 1 then bitems else []

theorem bItemsG_eq (P : List ℚ) (g : ℚ → ℚ) (bw : ℚ) {L : ℕ} (hlen : P.length = L + 1)
    (hL : 1 ≤ L) (hbw : bw ≠ 0) :
    bItemsG P g bw = segItems 0 bw (fun i => g (P.getD i 0 * P.getD (i + 1) 0)) L := by
  unfold bItemsG segItems
  simp only
  rw [if_pos (by omega), zipWith_tail_length, hlen, Nat.add_sub_cancel]
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  rw [zipWith_tail_getD P (by omega)]
  by_cases h : 1 ≤ i ∧ i + 2 ≤ L
  · have hend : ¬((i = 0 ∨ i = L - 1 ∧ L > 1) ∨ bw = 0) := by
      rintro ((h0 | ⟨h0, -⟩) | h0)
      · omega
      · omega
      · exact hbw h0
    rw [if_pos h, if_neg hend, if_pos h]
  · have hend : (i = 0 ∨ i = L - 1 ∧ L > 1) ∨ bw = 0 := Or.inl (by omega)
    rw [if_neg h, if_pos hend, if_neg h]

/-- The bridge segment (shape (B)) with a generic pair bound `g`, `g (a b) = φ a b` for `a, b ≥ 0`. -/
theorem bsegG_eq (cb : Mid.Ctx) (rs : ℚ) (lo hi : ℚ) (hb : lo < hi) (g : ℚ → ℚ)
    (φ : ℚ → ℚ → ℚ) (hgφ : ∀ a b, 0 ≤ a → 0 ≤ b → g (a * b) = φ a b)
    (hM : 2 ≤ cb.M) (hQ : ∀ s, 0 ≤ cb.mdl.QU s) (hrs : 0 ≤ rs) :
    bItemsG (bpathOf rs (cb.cells cb.mdl.QU lo hi).1).1 g (cb.cells cb.mdl.QU lo hi).2 =
      segItems 0 ((hi - lo) / cb.M)
        (flb φ rs (cellVal (fun s => cb.mdl.QU (lo + s)) ((hi - lo) / cb.M))
          (cb.M - 1) (cellVal (fun s => cb.mdl.QU (lo + s)) ((hi - lo) / cb.M) (cb.M - 1)))
        (cb.M - 1 + 1) ∧
    (bpathOf rs (cb.cells cb.mdl.QU lo hi).1).2 =
      cellVal (fun s => cb.mdl.QU (lo + s)) ((hi - lo) / cb.M) (cb.M - 1) := by
  set w := (hi - lo) / cb.M with hw
  set c := cellVal (fun s => cb.mdl.QU (lo + s)) w with hc
  have hMpos : (0 : ℚ) < cb.M := by exact_mod_cast (show 0 < cb.M by omega)
  have hw0 : w ≠ 0 := by rw [hw]; exact (div_pos (by linarith) hMpos).ne'
  have hg : ∀ k : ℕ, cb.mdl.QU (lo + w * (k : ℚ)) = c k := fun k => by
    rw [hc]; unfold cellVal; rw [mul_comm]
  rw [cells_eq cb cb.mdl.QU hb, ← hw]
  simp only
  rw [bpathOf_cells rs _ hM]
  refine ⟨?_, hg _⟩
  have hc0 : ∀ k, 0 ≤ c k := fun k => hQ _
  rw [bItemsG_eq _ g w (L := cb.M - 1 + 1) (by simp [iseq]) (by omega) hw0]
  apply segItems_congr
  intro i hi
  rw [pathSeg_getD rs _ c _ (fun k _ => hg k) (by omega),
    pathSeg_getD rs _ c _ (fun k _ => hg k) (by omega), hg]
  unfold flb
  exact hgφ _ _ (fpath_nonneg hrs (hc0 _) hc0 _) (fpath_nonneg hrs (hc0 _) hc0 _)

/-- The framed bridge segment of UU0 (`[p] ++ IL(cells) ++ [rs]`), generic pair bound. -/
theorem bseg0G_eq (cb : Mid.Ctx) (rs p : ℚ) (lo hi : ℚ) (hb : lo < hi) (g : ℚ → ℚ)
    (φ : ℚ → ℚ → ℚ) (hgφ : ∀ a b, 0 ≤ a → 0 ≤ b → g (a * b) = φ a b)
    (hM : 2 ≤ cb.M) (hQ : ∀ s, 0 ≤ cb.mdl.QU s) (hrs : 0 ≤ rs) (hp : 0 ≤ p) :
    bItemsG ([p] ++ iseq (cb.cells cb.mdl.QU lo hi).1 ++ [rs]) g (cb.cells cb.mdl.QU lo hi).2 =
      segItems 0 ((hi - lo) / cb.M)
        (flb φ p (cellVal (fun s => cb.mdl.QU (lo + s)) ((hi - lo) / cb.M)) cb.M rs) (cb.M + 1) := by
  set w := (hi - lo) / cb.M with hw
  set c := cellVal (fun s => cb.mdl.QU (lo + s)) w with hc
  have hMpos : (0 : ℚ) < cb.M := by exact_mod_cast (show 0 < cb.M by omega)
  have hw0 : w ≠ 0 := by rw [hw]; exact (div_pos (by linarith) hMpos).ne'
  have hg : ∀ k : ℕ, cb.mdl.QU (lo + w * (k : ℚ)) = c k := fun k => by
    rw [hc]; unfold cellVal; rw [mul_comm]
  rw [cells_eq cb cb.mdl.QU hb, ← hw]
  simp only [List.cons_append, List.nil_append]
  have hc0 : ∀ k, 0 ≤ c k := fun k => hQ _
  rw [bItemsG_eq _ g w (L := cb.M + 1) (by simp [iseq]) (by omega) hw0]
  apply segItems_congr
  intro i hi
  rw [pathSeg_getD p _ c _ (fun k _ => hg k) (by omega),
    pathSeg_getD p _ c _ (fun k _ => hg k) (by omega)]
  unfold flb
  exact hgφ _ _ (fpath_nonneg hp hrs hc0 _) (fpath_nonneg hp hrs hc0 _)

/-! ## `buildExplicit`: guards and canonical forms -/

/-- The tail of `buildExplicit` after the guards, with `n_b = j`. -/
def bxTail (c : Mid.Ctx) (kl rh dE dS j t : ℚ) (kind : Kind) (p : ℚ) (orient : Bool) : Option Built :=
  let rs := (c.xy kl rh).1
  let M := c.M
  let nb : ℚ := j
  let (bx, bw) := if nb > 0 then c.cells c.mdl.QU (kl - c.SH - nb) (kl - c.SH) else ([], 0)
  let uut0 : Bool := kind = Kind.UU ∧ t = 0
  let (bpath, bend) : List ℚ × ℚ :=
    if 2 ≤ bx.length then ([rs] ++ iseq bx.dropLast ++ [bx.getLastD 0], bx.getLastD 0)
    else if bx.length = 1 then ([rs, bx.getD 0 0], bx.getD 0 0)
    else ([rs], rs)
  let bpath := if uut0 then [p] ++ iseq bx ++ [rs] else bpath
  let pp := List.zipWith (· * ·) bpath bpath.tail
  let L := pp.length
  let bitems : List (Item × Option (ℕ × ℕ × ℕ)) :=
    (List.range L).map fun i =>
      let pr := pp.getD i 0
      let lb := pos0 (3 * pr - dE - dS) + pos0 (pr - rh - t)
      let isEnd := i = 0 ∨ (i = L - 1 ∧ L > 1)
      let it : Item := if isEnd ∨ bw = 0 then (lb, 0, 1) else (lb, bw, 0)
      let tg := if 1 ≤ i ∧ i + 2 ≤ L then some (0, (i - 1) % 2, (i - 1) / 2) else none
      (it, tg)
  let bitems := if bpath.length > 1 then bitems else []
  if t > 0 then
    let (tx, tw) := c.cells c.mdl.QT (1 - rh - t - c.SH) (1 - rh - c.SH)
    let s0 := iseq tx
    let s1 := if orient then s0.reverse else s0
    let sq := [p] ++ s1 ++ [bend]
    let pe := List.zipWith (· * ·) sq sq.tail
    let Lt := pe.length
    let Ls := s0.length
    let titems : List (Item × Option (ℕ × ℕ × ℕ)) :=
      (List.range Lt).map fun i =>
        let pr := pe.getD i 0
        let lb := 2 * pr - dE
        if i = 0 ∨ i = Lt - 1 then ((lb, 0, 1), none)
        else
          let ii := if orient then (Ls - 2) - (i - 1) else i - 1
          ((lb, tw, 0), some (1, ii % 2, ii / 2))
    let all := bitems ++ titems
    some ⟨all.map Prod.fst, all.map Prod.snd,
      (if uut0 then nb / M else 2 * nb / M) + t / M⟩
  else if kind = Kind.TU then none
  else
    some ⟨bitems.map Prod.fst, bitems.map Prod.snd,
      (if uut0 then nb / M else 2 * nb / M) + t / M⟩

theorem bx_guards {c : Mid.Ctx} {kl rh dE dS muh jlo jhi : ℚ} {kind : Kind} {jj : ℕ} {o : Bool}
    {b : Built} (h : Mid.buildExplicit c (kl, rh, dE, dS, muh, jlo, jhi) kind jj o = some b)
    (j t : ℚ) (hj : jlo + (jhi - jlo) * (jj : ℚ) / 12 = j) (ht : muh - j = t)
    (hj3 : 0 < j → 3 * c.u ≤ j) (hu : 0 < c.u) :
    jlo ≤ jhi ∧ t ≤ 1 - rh ∧ 0 ≤ t ∧ (kl - 2 * c.u ≤ j → 1 / 5 ≤ 1 / 2 - dE) ∧ 0 < j ∧
      c.NMIN ≤ j ∧ (0 < t → c.NMIN ≤ t) ∧
      ∃ p, (if kind = Kind.TU then (c.xy kl rh).2.1 else (c.xy kl rh).2.2) = some p ∧
        bxTail c kl rh dE dS j t kind p o = some b := by
  unfold Mid.buildExplicit at h
  dsimp only at h
  rw [hj, ht] at h
  by_cases c1 : jhi < jlo
  · rw [if_pos c1] at h; cases h
  rw [if_neg c1] at h
  by_cases c2 : t > 1 - rh ∨ t < 0
  · rw [if_pos c2] at h; cases h
  rw [if_neg c2] at h
  by_cases c3 : t ≥ 2 * c.u ∧ t ≥ 1 - rh - 2 * c.u ∧ 3 / 4 - dE - dS < 1 / 5
  · rw [if_pos c3] at h; cases h
  rw [if_neg c3] at h
  by_cases c4 : j ≥ kl - 2 * c.u ∧ 1 / 2 - dE < 1 / 5
  · rw [if_pos c4] at h; cases h
  rw [if_neg c4] at h
  by_cases c5 : kind = Kind.UU ∧ j < 2 * c.u
  · rw [if_pos c5] at h; cases h
  rw [if_neg c5] at h
  by_cases c6 : kind = Kind.TU ∧ j < c.u
  · rw [if_pos c6] at h; cases h
  rw [if_neg c6] at h
  have hj0 : 0 < j := by
    cases kind
    · have : ¬ j < c.u := fun h' => c6 ⟨rfl, h'⟩
      linarith
    · have : ¬ j < 2 * c.u := fun h' => c5 ⟨rfl, h'⟩
      linarith
  have hj3' : j ≥ 3 * c.u := hj3 hj0
  rw [if_pos hj3'] at h
  generalize hX : (if kind = Kind.TU then (c.xy kl rh).2.1 else (c.xy kl rh).2.2) = X at h
  cases X with
  | none => cases h
  | some p =>
    dsimp only at h
    by_cases c7 : j > 0 ∧ j < c.NMIN
    · rw [if_pos c7] at h; cases h
    rw [if_neg c7] at h
    by_cases c8 : t > 0 ∧ t < c.NMIN
    · rw [if_pos c8] at h; cases h
    rw [if_neg c8] at h
    push Not at c1 c2 c4 c7 c8
    refine ⟨c1, c2.1, c2.2, fun h' => c4 h', hj0, c7 hj0, c8, p, rfl, h⟩

theorem bxTail_BF (c : Mid.Ctx) (kl rh dE dS j t : ℚ) (kind : Kind) (p : ℚ) (o : Bool)
    (hj : 0 < j) (ht : 0 < t) :
    bxTail c kl rh dE dS j t kind p o = some
      ⟨(bItemsG (bpathOf (c.xy kl rh).1 (c.cells c.mdl.QU (kl - c.SH - j) (kl - c.SH)).1).1
          (fun pr => pos0 (3 * pr - dE - dS) + pos0 (pr - rh - t))
          (c.cells c.mdl.QU (kl - c.SH - j) (kl - c.SH)).2 ++
        tItemsOf ([p] ++ (if o then (iseq (c.cells c.mdl.QT (1 - rh - t - c.SH) (1 - rh - c.SH)).1).reverse
          else iseq (c.cells c.mdl.QT (1 - rh - t - c.SH) (1 - rh - c.SH)).1) ++
          [(bpathOf (c.xy kl rh).1 (c.cells c.mdl.QU (kl - c.SH - j) (kl - c.SH)).1).2])
          dE (c.cells c.mdl.QT (1 - rh - t - c.SH) (1 - rh - c.SH)).2 o
          (iseq (c.cells c.mdl.QT (1 - rh - t - c.SH) (1 - rh - c.SH)).1).length).map Prod.fst,
       (bItemsG (bpathOf (c.xy kl rh).1 (c.cells c.mdl.QU (kl - c.SH - j) (kl - c.SH)).1).1
          (fun pr => pos0 (3 * pr - dE - dS) + pos0 (pr - rh - t))
          (c.cells c.mdl.QU (kl - c.SH - j) (kl - c.SH)).2 ++
        tItemsOf ([p] ++ (if o then (iseq (c.cells c.mdl.QT (1 - rh - t - c.SH) (1 - rh - c.SH)).1).reverse
          else iseq (c.cells c.mdl.QT (1 - rh - t - c.SH) (1 - rh - c.SH)).1) ++
          [(bpathOf (c.xy kl rh).1 (c.cells c.mdl.QU (kl - c.SH - j) (kl - c.SH)).1).2])
          dE (c.cells c.mdl.QT (1 - rh - t - c.SH) (1 - rh - c.SH)).2 o
          (iseq (c.cells c.mdl.QT (1 - rh - t - c.SH) (1 - rh - c.SH)).1).length).map Prod.snd,
       2 * j / c.M + t / c.M⟩ := by
  have hu : decide (kind = Kind.UU ∧ t = 0) = false := by simp [ht.ne']
  unfold bxTail
  dsimp only
  rw [if_pos hj, if_pos ht, hu]
  rfl

theorem bxTail_UU0 (c : Mid.Ctx) (kl rh dE dS j : ℚ) (p : ℚ) (o : Bool) (hj : 0 < j) :
    bxTail c kl rh dE dS j 0 Kind.UU p o = some
      ⟨(bItemsG ([p] ++ iseq (c.cells c.mdl.QU (kl - c.SH - j) (kl - c.SH)).1 ++ [(c.xy kl rh).1])
          (fun pr => pos0 (3 * pr - dE - dS) + pos0 (pr - rh - 0))
          (c.cells c.mdl.QU (kl - c.SH - j) (kl - c.SH)).2).map Prod.fst,
       (bItemsG ([p] ++ iseq (c.cells c.mdl.QU (kl - c.SH - j) (kl - c.SH)).1 ++ [(c.xy kl rh).1])
          (fun pr => pos0 (3 * pr - dE - dS) + pos0 (pr - rh - 0))
          (c.cells c.mdl.QU (kl - c.SH - j) (kl - c.SH)).2).map Prod.snd,
       j / c.M + 0 / c.M⟩ := by
  have hu : decide (Kind.UU = Kind.UU ∧ (0 : ℚ) = 0) = true := by simp
  unfold bxTail
  dsimp only
  rw [if_pos hj, if_neg (lt_irrefl 0), hu]
  rfl

theorem bxTail_TU0 (c : Mid.Ctx) (kl rh dE dS j : ℚ) (p : ℚ) (o : Bool) :
    bxTail c kl rh dE dS j 0 Kind.TU p o = none := by
  unfold bxTail
  dsimp only
  rw [if_neg (lt_irrefl 0)]
  simp

/-- Canonical form of a TU / UU (`t > 0`) box option. -/
theorem bx_BF_eq (c : Mid.Ctx) (kl rh dE dS j t : ℚ) (kind : Kind) (p : ℚ) (o : Bool)
    (hj : 0 < j) (ht : 0 < t) (hM : 2 ≤ c.M) (hQU : ∀ s, 0 ≤ c.mdl.QU s) (hQT : ∀ s, 0 ≤ c.mdl.QT s)
    (hrs : 0 ≤ (c.xy kl rh).1) (hp : 0 ≤ p) :
    bxTail c kl rh dE dS j t kind p o = some
      ⟨(psBF (phiX (dE + dS) rh t) (phiT dE) (fun s => c.mdl.QU (kl - c.SH - j + s))
          (fun s => c.mdl.QT (1 - rh - t - c.SH + s)) (j / c.M) (t / c.M) c.M c.M (c.xy kl rh).1 p
          (cellVal (fun s => c.mdl.QU (kl - c.SH - j + s)) (j / c.M) (c.M - 1)) o).map Prod.fst,
       (psBF (phiX (dE + dS) rh t) (phiT dE) (fun s => c.mdl.QU (kl - c.SH - j + s))
          (fun s => c.mdl.QT (1 - rh - t - c.SH + s)) (j / c.M) (t / c.M) c.M c.M (c.xy kl rh).1 p
          (cellVal (fun s => c.mdl.QU (kl - c.SH - j + s)) (j / c.M) (c.M - 1)) o).map Prod.snd,
       2 * j / c.M + t / c.M⟩ := by
  rw [bxTail_BF c kl rh dE dS j t kind p o hj ht]
  have e1 : kl - c.SH - (kl - c.SH - j) = j := by ring
  have e2 : 1 - rh - c.SH - (1 - rh - t - c.SH) = t := by ring
  obtain ⟨h1, h2⟩ := bsegG_eq c (c.xy kl rh).1 (kl - c.SH - j) (kl - c.SH) (by linarith)
    (fun pr => pos0 (3 * pr - dE - dS) + pos0 (pr - rh - t)) (phiX (dE + dS) rh t)
    (fun a b ha hb => (phiX_of_nonneg rfl ha hb).symm) hM hQU hrs
  rw [e1] at h1 h2
  have h3 := tseg_eq c p (cellVal (fun s => c.mdl.QU (kl - c.SH - j + s)) (j / c.M) (c.M - 1)) o
    (1 - rh - t - c.SH, 1 - rh - c.SH) dE (by dsimp only; linarith) hM hQT hp (hQU _)
  dsimp only at h3
  rw [e2] at h3
  rw [h2, h3, h1]
  rfl

/-- Canonical form of a UU0 box option. -/
theorem bx_UU0_eq (c : Mid.Ctx) (kl rh dE dS j : ℚ) (p : ℚ) (o : Bool)
    (hj : 0 < j) (hM : 2 ≤ c.M) (hQU : ∀ s, 0 ≤ c.mdl.QU s)
    (hrs : 0 ≤ (c.xy kl rh).1) (hp : 0 ≤ p) :
    bxTail c kl rh dE dS j 0 Kind.UU p o = some
      ⟨(segItems 0 (j / c.M) (flb (phiX (dE + dS) rh 0) p
          (cellVal (fun s => c.mdl.QU (kl - c.SH - j + s)) (j / c.M)) c.M (c.xy kl rh).1)
          (c.M + 1)).map Prod.fst,
       (segItems 0 (j / c.M) (flb (phiX (dE + dS) rh 0) p
          (cellVal (fun s => c.mdl.QU (kl - c.SH - j + s)) (j / c.M)) c.M (c.xy kl rh).1)
          (c.M + 1)).map Prod.snd,
       j / c.M + 0 / c.M⟩ := by
  rw [bxTail_UU0 c kl rh dE dS j p o hj]
  have e1 : kl - c.SH - (kl - c.SH - j) = j := by ring
  have h1 := bseg0G_eq c (c.xy kl rh).1 p (kl - c.SH - j) (kl - c.SH) (by linarith)
    (fun pr => pos0 (3 * pr - dE - dS) + pos0 (pr - rh - 0)) (phiX (dE + dS) rh 0)
    (fun a b ha hb => (phiX_of_nonneg rfl ha hb).symm) hM hQU hrs hp
  rw [e1] at h1
  rw [h1]
end Erdos883.MidSound
