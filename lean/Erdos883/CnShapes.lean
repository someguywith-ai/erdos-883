import Erdos883.CnModel

/-!
# C(n), agent L6: constructing the TU and UU strategies from an arbitrary `A`

Given rank lists `uL`, `tL` (`Valid`), `S = uL.filter (· ∈ A)` is the list of units of `A` in
rank order; its `i`-th entry lies in `uL.drop i` (rank domination). The strategies:

* **TU**: `u* = S[k-1]`; `τ_def` some element of `TA = tL.filter (· ∈ A)` in `TA.drop X`
  coprime to `u*` (exists by counting); free block = the top `t-1` of `TA.erase τ_def`;
  bridges = the top `j` of `S`, in interleave order, `u*` last.
* **UU / UU0**: `u'` some element of `S.take (k-1)`, in its `drop Y`, coprime to `u*`; free
  bridges = the top `j-2` of `(S.take (k-1)).erase u'`, then `u*`; block = the top `t` of `TA`.
-/

namespace Erdos883
namespace Cn

open Finset Assembly

/-! ## list helpers -/

theorem getD_mem {l : List ℕ} {q : ℕ} (h : q < l.length) : l.getD q 0 ∈ l := by
  rw [List.getD_eq_getElem l 0 h]; exact List.getElem_mem h

theorem getD_mem_drop {l l' : List ℕ} (hs : List.Sublist l' l) {q : ℕ} (h : q < l'.length) :
    l'.getD q 0 ∈ l.drop q := by
  rw [List.getD_eq_getElem l' 0 h]; exact sublist_getElem_mem_drop hs q h

theorem getD_inj {l : List ℕ} (hnd : l.Nodup) {q q' : ℕ} (h : q < l.length) (h' : q' < l.length)
    (e : l.getD q 0 = l.getD q' 0) : q = q' := by
  rw [List.getD_eq_getElem l 0 h, List.getD_eq_getElem l 0 h'] at e
  exact (List.Nodup.getElem_inj hnd).mp e

theorem ilIdx_inj {L k k' : ℕ} (hk : k < L) (hk' : k' < L) (h : ilIdx L k = ilIdx L k') :
    k = k' := by
  unfold ilIdx at h; split_ifs at h <;> omega

theorem ilIdx_zero {L : ℕ} : ilIdx L 0 = L - 1 := by unfold ilIdx; simp

/-! ## the lists `S` and `TA` -/

section
variable {n : ℕ} {uL tL : List ℕ} {A : Finset ℕ}

theorem mem_uns_iff {x : ℕ} (hA : A ⊆ Icc 1 n) (hx : x ∈ A) : x ∈ uns n ↔ IsU x := by
  have := hA hx
  simp only [uns, mem_filter, IsU]; exact ⟨fun h => h.2, fun h => ⟨this, h⟩⟩

theorem mem_tts_iff {x : ℕ} (hA : A ⊆ Icc 1 n) (hx : x ∈ A) : x ∈ tts n ↔ IsT x := by
  have := hA hx
  simp only [tts, mem_filter, IsT]; exact ⟨fun h => h.2, fun h => ⟨this, h⟩⟩

theorem S_mem (hv : Valid n uL tL) (hA : A ⊆ Icc 1 n) {x : ℕ}
    (hx : x ∈ uL.filter (fun y => decide (y ∈ A))) : x ∈ A ∧ IsU x ∧ x ∈ uns n := by
  rw [List.mem_filter] at hx
  have hxA : x ∈ A := by simpa using hx.2
  have hu := (hv.2.2.1 x).1 hx.1
  exact ⟨hxA, (mem_uns_iff hA hxA).1 hu, hu⟩

theorem TA_mem (hv : Valid n uL tL) (hA : A ⊆ Icc 1 n) {x : ℕ}
    (hx : x ∈ tL.filter (fun y => decide (y ∈ A))) : x ∈ A ∧ IsT x ∧ x ∈ tts n := by
  rw [List.mem_filter] at hx
  have hxA : x ∈ A := by simpa using hx.2
  have hu := (hv.2.2.2 x).1 hx.1
  exact ⟨hxA, (mem_tts_iff hA hxA).1 hu, hu⟩

theorem S_length (hv : Valid n uL tL) (hA : A ⊆ Icc 1 n) :
    (uL.filter (fun y => decide (y ∈ A))).length = (A.filter IsU).card := by
  have hnd : (uL.filter (fun y => decide (y ∈ A))).Nodup := hv.1.sublist List.filter_sublist
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext x
  rw [List.mem_toFinset, mem_filter]
  constructor
  · intro hx; have := S_mem hv hA hx; exact ⟨this.1, this.2.1⟩
  · rintro ⟨hxA, hxU⟩
    rw [List.mem_filter]
    exact ⟨(hv.2.2.1 x).2 ((mem_uns_iff hA hxA).2 hxU), by simpa using hxA⟩

theorem TA_length (hv : Valid n uL tL) (hA : A ⊆ Icc 1 n) :
    (tL.filter (fun y => decide (y ∈ A))).length = (n + 3) / 6 - Rr n A := by
  have hnd : (tL.filter (fun y => decide (y ∈ A))).Nodup := hv.2.1.sublist List.filter_sublist
  rw [← List.toFinset_card_of_nodup hnd]
  have : (tL.filter (fun y => decide (y ∈ A))).toFinset = tts n ∩ A := by
    ext x
    rw [List.mem_toFinset, mem_inter, List.mem_filter, hv.2.2.2 x]
    simp
  rw [this, ← card_tts]
  have := card_sdiff_inter (tts n) A
  unfold Rr; omega

theorem S_length_le (hv : Valid n uL tL) :
    (uL.filter (fun y => decide (y ∈ A))).length ≤ uL.length :=
  List.Sublist.length_le List.filter_sublist

end

/-! ## TU -/

/-- Model descriptors of the TU big vertices `bTU`. -/
def bmTU (NT r1 k0 j t X : ℕ) (i : ℕ) : Bool × ℕ :=
  if i < t then (true, if i = 0 then X else NT - r1 - t + ilIdx (t - 1) (i - 1))
  else (false, k0 - j + ilIdx j (j - 1 - (i - t)))

theorem exists_TU {n : ℕ} {uL tL : List ℕ} (hv : Valid n uL tL) {A : Finset ℕ}
    (hA : A ⊆ Icc 1 n) (hcard : f n < A.card)
    {r1 k0 m j t X NCT : ℕ} (hk0 : k0 ≤ Dd n A + Rr n A + 1) (hr : Rr n A ≤ r1)
    (hj : 1 ≤ j) (ht : 1 ≤ t) (hm : t + j = m + 1) (hjk : j ≤ k0)
    (htN : t + r1 ≤ (n + 3) / 6) (hX : X + 1 + r1 + NCT = (n + 3) / 6)
    (hNCT : ∀ x ∈ uL.drop (k0 - 1), hc (tts n) x ≤ NCT) :
    ∃ S : TUStrategy A m, S.t = t ∧
      ∀ i ≤ m, RelD uL tL (bTU t S.τ S.w i) (bmTU ((n + 3) / 6) r1 k0 j t X i) := by
  classical
  -- units of A in rank order
  set S := uL.filter (fun y => decide (y ∈ A)) with hSdef
  have hSsub : S.Sublist uL := List.filter_sublist
  have hSnd : S.Nodup := hv.1.sublist hSsub
  have hSlen := S_length hv hA
  have hkc := key_count hA hcard
  set k := S.length with hkdef
  have hk : k0 ≤ k := by omega
  set us := S.getD (k - 1) 0 with husdef
  have hus_drop : us ∈ uL.drop (k0 - 1) :=
    mem_drop_of_le (by omega) (getD_mem_drop hSsub (by omega))
  -- T-elements of A in rank order
  set TA := tL.filter (fun y => decide (y ∈ A)) with hTAdef
  have hTAsub : TA.Sublist tL := List.filter_sublist
  have hTAnd : TA.Nodup := hv.2.1.sublist hTAsub
  have hTAlen : TA.length = (n + 3) / 6 - Rr n A := TA_length hv hA (n := n) (uL := uL)
  have hRle : Rr n A ≤ (n + 3) / 6 := by
    rw [← card_tts]; exact card_le_card sdiff_subset
  have hlen : hc (tts n) us < (TA.drop X).length := by
    rw [List.length_drop]; have := hNCT us hus_drop; omega
  obtain ⟨τd, hτdmem, hcop⟩ := exists_coprime (hTAnd.sublist (List.drop_sublist _ _))
    (fun x hx => (TA_mem hv hA (List.mem_of_mem_drop hx)).2.2) hlen
  have hτd_drop : τd ∈ tL.drop X := (hTAsub.drop X).subset hτdmem
  have hτdTA : τd ∈ TA := List.mem_of_mem_drop hτdmem
  set TB := TA.erase τd with hTBdef
  have hTBlen : TB.length = TA.length - 1 := List.length_erase_of_mem hτdTA
  have hTBsub : TB.Sublist tL := List.erase_sublist.trans hTAsub
  have hTBnd : TB.Nodup := List.Nodup.erase τd hTAnd
  have hτd_notin : τd ∉ TB := List.Nodup.not_mem_erase hTAnd
  have hTB_TA : ∀ x ∈ TB, x ∈ TA := fun x hx => List.erase_sublist.subset hx
  set sB := TB.length - (t - 1) with hsB
  set τ : ℕ → ℕ := fun i => if i = 0 then τd else TB.getD (sB + ilIdx (t - 1) (i - 1)) 0
    with hτdef
  set w : ℕ → ℕ := fun i => S.getD (k - j + ilIdx j (j - 1 - i)) 0 with hwdef
  have hτmemTA : ∀ i < t, τ i ∈ TA := by
    intro i hi
    by_cases h0 : i = 0
    · simp only [hτdef, h0, ite_true]; exact hτdTA
    · simp only [hτdef, h0, ite_false]
      apply hTB_TA
      apply getD_mem
      have := ilIdx_lt (L := t - 1) (k := i - 1) (by omega)
      omega
  have hwmem : ∀ i < j, w i ∈ S := by
    intro i hi
    apply getD_mem
    have := ilIdx_lt (L := j) (k := j - 1 - i) (by omega)
    omega
  have hwlast : w (j - 1) = us := by
    simp only [hwdef, husdef, Nat.sub_self, ilIdx_zero]
    congr 1; omega
  refine ⟨⟨t, j, τ, w, ht, hj, hm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, ?_⟩
  · intro i hi; exact (TA_mem hv hA (hτmemTA i hi)).1
  · intro i hi; exact (TA_mem hv hA (hτmemTA i hi)).2.1
  · intro i hi i' hi' heq
    by_cases h0 : i = 0 <;> by_cases h0' : i' = 0
    · omega
    · exfalso
      simp only [hτdef, h0, h0', ite_true, ite_false] at heq
      apply hτd_notin; rw [heq]; apply getD_mem
      have := ilIdx_lt (L := t - 1) (k := i' - 1) (by omega); omega
    · exfalso
      simp only [hτdef, h0, h0', ite_true, ite_false] at heq
      apply hτd_notin; rw [← heq]; apply getD_mem
      have := ilIdx_lt (L := t - 1) (k := i - 1) (by omega); omega
    · simp only [hτdef, h0, h0', ite_false] at heq
      have a1 := ilIdx_lt (L := t - 1) (k := i - 1) (by omega)
      have a2 := ilIdx_lt (L := t - 1) (k := i' - 1) (by omega)
      have := getD_inj hTBnd (by omega) (by omega) heq
      have := ilIdx_inj (L := t - 1) (by omega) (by omega) (show ilIdx (t-1) (i-1) = ilIdx (t-1) (i'-1) by omega)
      omega
  · intro i hi; exact (S_mem hv hA (hwmem i hi)).1
  · intro i hi; exact (S_mem hv hA (hwmem i hi)).2.1
  · intro i hi i' hi' heq
    have a1 := ilIdx_lt (L := j) (k := j - 1 - i) (by omega)
    have a2 := ilIdx_lt (L := j) (k := j - 1 - i') (by omega)
    have := getD_inj hSnd (by omega) (by omega) heq
    have := ilIdx_inj (L := j) (by omega) (by omega)
      (show ilIdx j (j - 1 - i) = ilIdx j (j - 1 - i') by omega)
    omega
  · show Nat.Coprime (w (j - 1)) (τ 0)
    rw [hwlast]; simp only [hτdef, ite_true]; exact hcop
  · intro i hi
    unfold bTU bmTU RelD
    by_cases hit : i < t
    · simp only [hit, ite_true]
      by_cases h0 : i = 0
      · simp only [hτdef, h0, ite_true]; exact hτd_drop
      · simp only [hτdef, h0, ite_false]
        have a1 := ilIdx_lt (L := t - 1) (k := i - 1) (by omega)
        exact mem_drop_of_le (by omega) (getD_mem_drop hTBsub (by omega))
    · simp only [hit, ite_false]
      have a1 := ilIdx_lt (L := j) (k := j - 1 - (i - t)) (by omega)
      exact mem_drop_of_le (by omega) (getD_mem_drop hSsub (by omega))

/-! ## UU and UU0 -/

/-- Model rank of the `q`-th (ascending) bridge in the UU shape: the free bridges, then `u*`. -/
def xsM (k0 j q : ℕ) : ℕ := if q < j - 2 then k0 - j + q else k0 - 1

/-- Model descriptors of the UU big vertices `bUU`. -/
def bmUU (NT r1 k0 j t Y : ℕ) (i : ℕ) : Bool × ℕ :=
  if i = 0 then (false, Y)
  else if i ≤ t then (true, NT - r1 - t + ilIdx t (i - 1))
  else (false, xsM k0 j (ilIdx (j - 1) (j - 2 - (i - 1 - t))))

theorem exists_UU {n : ℕ} {uL tL : List ℕ} (hv : Valid n uL tL) {A : Finset ℕ}
    (hA : A ⊆ Icc 1 n) (hcard : f n < A.card)
    {r1 k0 m j t Y NCU : ℕ} (hk0 : k0 ≤ Dd n A + Rr n A + 1) (hr : Rr n A ≤ r1)
    (hj : 2 ≤ j) (hm : t + j = m + 1) (hjk : j ≤ k0)
    (htN : t + r1 ≤ (n + 3) / 6) (hY : Y + 2 + NCU = k0)
    (hNCU : ∀ x ∈ uL.drop (k0 - 1), ncU n x ≤ NCU) :
    ∃ S : UUStrategy A m, S.t = t ∧
      ∀ i ≤ m, RelD uL tL (bUU t S.u' S.τ S.w i) (bmUU ((n + 3) / 6) r1 k0 j t Y i) := by
  classical
  set S := uL.filter (fun y => decide (y ∈ A)) with hSdef
  have hSsub : S.Sublist uL := List.filter_sublist
  have hSnd : S.Nodup := hv.1.sublist hSsub
  have hSlen := S_length hv hA
  have hkc := key_count hA hcard
  set k := S.length with hkdef
  have hk : k0 ≤ k := by omega
  set us := S.getD (k - 1) 0 with husdef
  have hus_drop : us ∈ uL.drop (k0 - 1) :=
    mem_drop_of_le (by omega) (getD_mem_drop hSsub (by omega))
  set S' := S.take (k - 1) with hS'def
  have hS'sub : S'.Sublist uL := (List.take_sublist _ _).trans hSsub
  have hS'S : ∀ x ∈ S', x ∈ S := fun x hx => (List.take_sublist _ _).subset hx
  have hS'nd : S'.Nodup := hSnd.sublist (List.take_sublist _ _)
  have hS'len : S'.length = k - 1 := by simp [hS'def]; omega
  have hus_notin : us ∉ S' := by
    intro h
    have hnd := hSnd
    rw [← List.take_append_drop (k - 1) S, List.nodup_append] at hnd
    have hmem : us ∈ S.drop (k - 1) := by
      rw [List.drop_eq_getElem_cons (by omega : k - 1 < S.length)]
      rw [husdef, List.getD_eq_getElem S 0 (by omega)]
      exact List.mem_cons_self
    exact hnd.2.2 us h us hmem rfl
  have hlen : ncU n us < (S'.drop Y).length := by
    rw [List.length_drop]; have := hNCU us hus_drop; omega
  obtain ⟨u', hu'mem, hcop⟩ := exists_coprime (hS'nd.sublist (List.drop_sublist _ _))
    (C := (uns n).erase us)
    (fun x hx => by
      have hxS' := List.mem_of_mem_drop hx
      refine mem_erase.2 ⟨fun he => hus_notin (he ▸ hxS'), (S_mem hv hA (hS'S x hxS')).2.2⟩)
    hlen
  have hu'S' : u' ∈ S' := List.mem_of_mem_drop hu'mem
  have hu'_drop : u' ∈ uL.drop Y := (hS'sub.drop Y).subset hu'mem
  have hu'us : u' ≠ us := fun h => hus_notin (h ▸ hu'S')
  set S'' := S'.erase u' with hS''def
  have hS''len : S''.length = k - 2 := by rw [List.length_erase_of_mem hu'S']; omega
  have hS''sub : S''.Sublist uL := List.erase_sublist.trans hS'sub
  have hS''nd : S''.Nodup := List.Nodup.erase u' hS'nd
  have hu'_notin : u' ∉ S'' := List.Nodup.not_mem_erase hS'nd
  have hS''S' : ∀ x ∈ S'', x ∈ S' := fun x hx => List.erase_sublist.subset hx
  set TA := tL.filter (fun y => decide (y ∈ A)) with hTAdef
  have hTAsub : TA.Sublist tL := List.filter_sublist
  have hTAnd : TA.Nodup := hv.2.1.sublist hTAsub
  have hTAlen : TA.length = (n + 3) / 6 - Rr n A := TA_length hv hA (n := n) (uL := uL)
  have hRle : Rr n A ≤ (n + 3) / 6 := by
    rw [← card_tts]; exact card_le_card sdiff_subset
  set τ : ℕ → ℕ := fun p => TA.getD (TA.length - t + ilIdx t p) 0 with hτdef
  set w : ℕ → ℕ := fun i => if ilIdx (j - 1) (j - 2 - i) < j - 2 then
      S''.getD (k - j + ilIdx (j - 1) (j - 2 - i)) 0 else us with hwdef
  have hτmem : ∀ p < t, τ p ∈ TA := by
    intro p hp
    apply getD_mem
    have := ilIdx_lt (L := t) (k := p) hp
    omega
  have hwmem : ∀ i < j - 1, w i ∈ S := by
    intro i hi
    simp only [hwdef]
    split_ifs with hq
    · exact hS'S _ (hS''S' _ (getD_mem (by omega)))
    · exact getD_mem (by omega)
  have hwlast : w (j - 2) = us := by
    simp only [hwdef, Nat.sub_self, ilIdx_zero]
    rw [if_neg (by omega)]
  refine ⟨⟨t, j, u', τ, w, hj, hm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, ?_⟩
  · intro i hi; exact (TA_mem hv hA (hτmem i hi)).1
  · intro i hi; exact (TA_mem hv hA (hτmem i hi)).2.1
  · intro i hi i' hi' heq
    have a1 := ilIdx_lt (L := t) (k := i) hi
    have a2 := ilIdx_lt (L := t) (k := i') hi'
    have := getD_inj hTAnd (by omega) (by omega) heq
    exact ilIdx_inj hi hi' (by omega)
  · exact (S_mem hv hA (hS'S _ hu'S')).1
  · exact (S_mem hv hA (hS'S _ hu'S')).2.1
  · intro i hi; exact (S_mem hv hA (hwmem i hi)).1
  · intro i hi; exact (S_mem hv hA (hwmem i hi)).2.1
  · intro i hi i' hi' heq
    have a1 := ilIdx_lt (L := j - 1) (k := j - 2 - i) (by omega)
    have a2 := ilIdx_lt (L := j - 1) (k := j - 2 - i') (by omega)
    simp only [hwdef] at heq
    split_ifs at heq with h1 h2 h2
    · have := getD_inj hS''nd (by omega) (by omega) heq
      have := ilIdx_inj (L := j - 1) (by omega) (by omega)
        (show ilIdx (j - 1) (j - 2 - i) = ilIdx (j - 1) (j - 2 - i') by omega)
      omega
    · exfalso; apply hus_notin; rw [← heq]; exact hS''S' _ (getD_mem (by omega))
    · exfalso; apply hus_notin; rw [heq]; exact hS''S' _ (getD_mem (by omega))
    · have := ilIdx_inj (L := j - 1) (by omega) (by omega)
        (show ilIdx (j - 1) (j - 2 - i) = ilIdx (j - 1) (j - 2 - i') by omega)
      omega
  · intro i hi
    simp only [hwdef]
    split_ifs with hq
    · intro he; apply hu'_notin; rw [← he]; exact getD_mem (by omega)
    · exact fun he => hu'us he.symm
  · show Nat.Coprime (w (j - 2)) u'
    rw [hwlast]; exact hcop
  · intro i hi
    unfold bUU bmUU RelD
    by_cases h0 : i = 0
    · simp only [h0, ite_true]; exact hu'_drop
    · by_cases hit : i ≤ t
      · simp only [h0, hit, ite_true, ite_false]
        have a1 := ilIdx_lt (L := t) (k := i - 1) (by omega)
        exact mem_drop_of_le (by omega) (getD_mem_drop hTAsub (by omega))
      · simp only [h0, hit, ite_false]
        have a1 := ilIdx_lt (L := j - 1) (k := j - 2 - (i - 1 - t)) (by omega)
        unfold xsM
        simp only [hwdef, Bool.false_eq_true, ite_false]
        split_ifs with hq
        · exact mem_drop_of_le (by omega) (getD_mem_drop hS''sub (by omega))
        · exact hus_drop

end Cn
end Erdos883
