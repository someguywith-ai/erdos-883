import Erdos883.AsymBoxT1

/-!
# BoxSound tail (G4), part T2: insertion of extra sockets into a strategy

`insF f p s x` inserts `x 0, …, x (s-1)` after position `p` of a sequence `f`. Four strategy
operations (all proof-relevant data, generic in the strategy):
* `insTU_T` : `s` extra `T`-vertices after `τ_def` (TU, units short);
* `insTU_U` : `s` extra units after `w 0` (TU, `T` short);
* `insUU_T` : `s` extra `T`-vertices after `u'` (UU and UU0 → UU with `t = s + t`);
* `insUU_U` : `s` extra units after `w 0` (UU, `T` short).
`lamZ_ins` transports the capped pair bounds; `finIns` = `finChain` for an inserted chain
(inserted positions `p, …, p + s`, base positions shifted by `s`).
-/

namespace Erdos883.AsymBoxG

open Finset Erdos883.Sieve Erdos883.Assembly Erdos883.Cn Erdos883.Asym Erdos883.Mid Erdos883.Link
open Erdos883.Cell Erdos883.Asym.Box Erdos883.MidSound Erdos883.AsymSound Erdos883.AsymZ2

/-- Insert `x 0, …, x (s-1)` after position `p`. -/
def insF (f : ℕ → ℕ) (p s : ℕ) (x : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i ≤ p then f i else if i ≤ p + s then x (i - p - 1) else f (i - s)

/-- Insert `x 0, …, x (s-1)` at the front. -/
def preF (f : ℕ → ℕ) (s : ℕ) (x : ℕ → ℕ) (i : ℕ) : ℕ := if i < s then x i else f (i - s)

lemma insF_mem {f x : ℕ → ℕ} {p s N : ℕ} {P : ℕ → Prop} (hf : ∀ i < N, P (f i))
    (hx : ∀ i < s, P (x i)) (hp : p < N) {i : ℕ} (hi : i < N + s) : P (insF f p s x i) := by
  unfold insF
  split_ifs with h1 h2
  · exact hf i (by omega)
  · exact hx _ (by omega)
  · exact hf _ (by omega)

lemma insF_inj {f x : ℕ → ℕ} {p s N : ℕ} (hf : ∀ i < N, ∀ i' < N, f i = f i' → i = i')
    (hx : ∀ i < s, ∀ i' < s, x i = x i' → i = i') (hdis : ∀ i < s, ∀ i' < N, x i ≠ f i')
    (hp : p < N) {a b : ℕ} (ha : a < N + s) (hb : b < N + s)
    (h : insF f p s x a = insF f p s x b) : a = b := by
  unfold insF at h
  split_ifs at h with h1 h2 h3 h4 h3 h4 h3 h4
  all_goals first
    | omega
    | exact absurd h (hdis _ (by omega) _ (by omega))
    | exact absurd h.symm (hdis _ (by omega) _ (by omega))
    | (have := hf _ (by omega) _ (by omega) h; omega)
    | (have := hx _ (by omega) _ (by omega) h; omega)

lemma preF_mem {f x : ℕ → ℕ} {s N : ℕ} {P : ℕ → Prop} (hf : ∀ i < N, P (f i))
    (hx : ∀ i < s, P (x i)) {i : ℕ} (hi : i < s + N) : P (preF f s x i) := by
  unfold preF
  split_ifs with h1
  · exact hx i h1
  · exact hf _ (by omega)

lemma preF_inj {f x : ℕ → ℕ} {s N : ℕ} (hf : ∀ i < N, ∀ i' < N, f i = f i' → i = i')
    (hx : ∀ i < s, ∀ i' < s, x i = x i' → i = i') (hdis : ∀ i < s, ∀ i' < N, x i ≠ f i')
    {a b : ℕ} (ha : a < s + N) (hb : b < s + N) (h : preF f s x a = preF f s x b) : a = b := by
  unfold preF at h
  split_ifs at h with h1 h2 h2
  · exact hx _ h1 _ h2 h
  · exact absurd h (hdis _ h1 _ (by omega))
  · exact absurd h.symm (hdis _ h2 _ (by omega))
  · have := hf _ (by omega) _ (by omega) h; omega

/-! ## The four insertions -/

/-- TU: extra `T`-vertices right after `τ_def`. -/
def insTU_T {A : Finset ℕ} {m : ℕ} (S : TUStrategy A m) (s : ℕ) (x : ℕ → ℕ)
    (hxA : ∀ i < s, x i ∈ A) (hxT : ∀ i < s, IsT (x i))
    (hx : ∀ i < s, ∀ i' < s, x i = x i' → i = i') (hdis : ∀ i < s, ∀ i' < S.t, x i ≠ S.τ i') :
    TUStrategy A (m + s) where
  t := S.t + s
  j := S.j
  τ := insF S.τ 0 s x
  w := S.w
  ht := by have := S.ht; omega
  hj := S.hj
  hm := by have := S.hm; omega
  hτA := fun i hi => insF_mem (P := (· ∈ A)) S.hτA hxA S.ht (by omega)
  hτT := fun i hi => insF_mem (P := IsT) S.hτT hxT S.ht (by omega)
  hτ := fun a ha b hb h => insF_inj S.hτ hx hdis S.ht (by omega) (by omega) h
  hwA := S.hwA
  hwU := S.hwU
  hw := S.hw
  hdef := by
    show Nat.Coprime (S.w (S.j - 1)) (insF S.τ 0 s x 0)
    unfold insF; rw [if_pos le_rfl]; exact S.hdef

lemma insTU_T_b {A : Finset ℕ} {m : ℕ} (S : TUStrategy A m) (s : ℕ) (x : ℕ → ℕ) (h1 h2 h3 h4)
    (i : ℕ) : bTU (insTU_T S s x h1 h2 h3 h4).t (insTU_T S s x h1 h2 h3 h4).τ
      (insTU_T S s x h1 h2 h3 h4).w i = insF (bTU S.t S.τ S.w) 0 s x i := by
  have := S.ht
  show bTU (S.t + s) (insF S.τ 0 s x) S.w i = _
  simp only [bTU, insF]
  split_ifs <;> first | rfl | omega | (congr 1; omega)

/-- TU: extra units right after `w 0` (needs `j ≥ 2`). -/
def insTU_U {A : Finset ℕ} {m : ℕ} (S : TUStrategy A m) (hj2 : 2 ≤ S.j) (s : ℕ) (x : ℕ → ℕ)
    (hxA : ∀ i < s, x i ∈ A) (hxU : ∀ i < s, IsU (x i))
    (hx : ∀ i < s, ∀ i' < s, x i = x i' → i = i') (hdis : ∀ i < s, ∀ i' < S.j, x i ≠ S.w i') :
    TUStrategy A (m + s) where
  t := S.t
  j := S.j + s
  τ := S.τ
  w := insF S.w 0 s x
  ht := S.ht
  hj := by omega
  hm := by have := S.hm; omega
  hτA := S.hτA
  hτT := S.hτT
  hτ := S.hτ
  hwA := fun i hi => insF_mem (P := (· ∈ A)) S.hwA hxA (by omega) (by omega)
  hwU := fun i hi => insF_mem (P := IsU) S.hwU hxU (by omega) (by omega)
  hw := fun a ha b hb h => insF_inj S.hw hx hdis (by omega) (by omega) (by omega) h
  hdef := by
    show Nat.Coprime (insF S.w 0 s x (S.j + s - 1)) (S.τ 0)
    unfold insF; rw [if_neg (by omega), if_neg (by omega), show S.j + s - 1 - s = S.j - 1 by omega]
    exact S.hdef

lemma insTU_U_b {A : Finset ℕ} {m : ℕ} (S : TUStrategy A m) (hj2 : 2 ≤ S.j) (s : ℕ) (x : ℕ → ℕ)
    (h1 h2 h3 h4) (i : ℕ) : bTU (insTU_U S hj2 s x h1 h2 h3 h4).t (insTU_U S hj2 s x h1 h2 h3 h4).τ
      (insTU_U S hj2 s x h1 h2 h3 h4).w i = insF (bTU S.t S.τ S.w) S.t s x i := by
  show bTU S.t S.τ (insF S.w 0 s x) i = _
  simp only [bTU, insF]
  split_ifs <;> first | rfl | omega | (congr 1; omega)

/-- UU / UU0: extra `T`-vertices right after `u'` (`t ↦ s + t`). -/
def insUU_T {A : Finset ℕ} {m : ℕ} (S : UUStrategy A m) (s : ℕ) (x : ℕ → ℕ)
    (hxA : ∀ i < s, x i ∈ A) (hxT : ∀ i < s, IsT (x i))
    (hx : ∀ i < s, ∀ i' < s, x i = x i' → i = i') (hdis : ∀ i < s, ∀ i' < S.t, x i ≠ S.τ i') :
    UUStrategy A (m + s) where
  t := s + S.t
  j := S.j
  u' := S.u'
  τ := preF S.τ s x
  w := S.w
  hj := S.hj
  hm := by have := S.hm; omega
  hτA := fun i hi => preF_mem (P := (· ∈ A)) S.hτA hxA hi
  hτT := fun i hi => preF_mem (P := IsT) S.hτT hxT hi
  hτ := fun a ha b hb h => preF_inj S.hτ hx hdis ha hb h
  hu'A := S.hu'A
  hu'U := S.hu'U
  hwA := S.hwA
  hwU := S.hwU
  hw := S.hw
  hu'w := S.hu'w
  hdef := S.hdef

lemma insUU_T_b {A : Finset ℕ} {m : ℕ} (S : UUStrategy A m) (s : ℕ) (x : ℕ → ℕ) (h1 h2 h3 h4)
    (i : ℕ) : bUU (insUU_T S s x h1 h2 h3 h4).t (insUU_T S s x h1 h2 h3 h4).u'
      (insUU_T S s x h1 h2 h3 h4).τ (insUU_T S s x h1 h2 h3 h4).w i =
        insF (bUU S.t S.u' S.τ S.w) 0 s x i := by
  show bUU (s + S.t) S.u' (preF S.τ s x) S.w i = _
  simp only [bUU, insF, preF]
  split_ifs <;> first | rfl | omega | (congr 1; omega)

/-- UU: extra units right after `w 0` (needs `j ≥ 3`). -/
def insUU_U {A : Finset ℕ} {m : ℕ} (S : UUStrategy A m) (hj3 : 3 ≤ S.j) (s : ℕ) (x : ℕ → ℕ)
    (hxA : ∀ i < s, x i ∈ A) (hxU : ∀ i < s, IsU (x i))
    (hx : ∀ i < s, ∀ i' < s, x i = x i' → i = i') (hdis : ∀ i < s, ∀ i' < S.j - 1, x i ≠ S.w i')
    (hxu : ∀ i < s, x i ≠ S.u') : UUStrategy A (m + s) where
  t := S.t
  j := S.j + s
  u' := S.u'
  τ := S.τ
  w := insF S.w 0 s x
  hj := by omega
  hm := by have := S.hm; omega
  hτA := S.hτA
  hτT := S.hτT
  hτ := S.hτ
  hu'A := S.hu'A
  hu'U := S.hu'U
  hwA := fun i hi => insF_mem (P := (· ∈ A)) (N := S.j - 1) S.hwA hxA (by omega) (by omega)
  hwU := fun i hi => insF_mem (P := IsU) (N := S.j - 1) S.hwU hxU (by omega) (by omega)
  hw := fun a ha b hb h => insF_inj (N := S.j - 1) S.hw hx hdis (by omega) (by omega) (by omega) h
  hu'w := fun i hi => by
    unfold insF
    split_ifs with h1 h2
    · exact S.hu'w _ (by omega)
    · exact hxu _ (by omega)
    · exact S.hu'w _ (by omega)
  hdef := by
    show Nat.Coprime (insF S.w 0 s x (S.j + s - 2)) S.u'
    unfold insF; rw [if_neg (by omega), if_neg (by omega), show S.j + s - 2 - s = S.j - 2 by omega]
    exact S.hdef

lemma insUU_U_b {A : Finset ℕ} {m : ℕ} (S : UUStrategy A m) (hj3 : 3 ≤ S.j) (s : ℕ) (x : ℕ → ℕ)
    (h1 h2 h3 h4 h5) (i : ℕ) : bUU (insUU_U S hj3 s x h1 h2 h3 h4 h5).t
      (insUU_U S hj3 s x h1 h2 h3 h4 h5).u' (insUU_U S hj3 s x h1 h2 h3 h4 h5).τ
      (insUU_U S hj3 s x h1 h2 h3 h4 h5).w i = insF (bUU S.t S.u' S.τ S.w) (S.t + 1) s x i := by
  show bUU S.t S.u' S.τ (insF S.w 0 s x) i = _
  simp only [bUU, insF]
  split_ifs <;> first | rfl | omega | (congr 1; omega)

/-! ## Transport of the pair bounds and the finish -/

lemma lamZ_ins {bo bn x : ℕ → ℕ} {p s : ℕ} (hb : ∀ i, bn i = insF bo p s x i) {tEn tEo : ℕ}
    (htE1 : ∀ k < p, (k < tEn ↔ k < tEo)) (htE2 : ∀ k, p + s < k → (k < tEn ↔ k - s < tEo))
    (dd rh t : ℚ) :
    (∀ k < p, LamZ dd rh t bn tEn k = LamZ dd rh t bo tEo k) ∧
      (∀ k, p + s < k → LamZ dd rh t bn tEn k = LamZ dd rh t bo tEo (k - s)) := by
  constructor
  · intro k hk
    unfold LamZ
    have e1 : bn k = bo k := by rw [hb]; unfold insF; rw [if_pos (by omega)]
    have e2 : bn (k + 1) = bo (k + 1) := by rw [hb]; unfold insF; rw [if_pos (by omega)]
    rw [e1, e2]
    by_cases h : k < tEo
    · rw [if_pos ((htE1 k hk).2 h), if_pos h]
    · rw [if_neg (fun h' => h ((htE1 k hk).1 h')), if_neg h]
  · intro k hk
    unfold LamZ
    have e1 : bn k = bo (k - s) := by rw [hb]; unfold insF; rw [if_neg (by omega), if_neg (by omega)]
    have e2 : bn (k + 1) = bo (k - s + 1) := by
      rw [hb]; unfold insF; rw [if_neg (by omega), if_neg (by omega)]; congr 1; omega
    rw [e1, e2]
    by_cases h : k - s < tEo
    · rw [if_pos ((htE2 k hk).2 h), if_pos h]
    · rw [if_neg (fun h' => h ((htE2 k hk).1 h')), if_neg h]

variable {I : Iv} {THR : ℚ} {mdl : Model} {n : ℕ} {A : Finset ℕ} {kl rh d : ℚ}

/-- `finChain` for an inserted chain. -/
theorem finIns (H : BCtxZ I THR mdl n A kl rh d) {m : ℕ} {b : ℕ → ℕ}
    (hbA : ∀ i ≤ m, b i ∈ Ak n A) (hcls : ∀ i ≤ m, IsT (b i) ∨ IsU (b i))
    (hinj : ∀ i ≤ m, ∀ i' ≤ m, b i = b i' → i = i')
    (tE : ℕ) (hU : ∀ k < m, tE ≤ k → IsU (b k) ∧ IsU (b (k + 1)))
    (blk : Finset ℕ) {t : ℚ} {sb : ℕ} (hblk : (#blk : ℚ) ≤ t * (n / 6) + (1 + sb))
    {mc : ℕ} {bo : ℕ → ℕ} {tEo : ℕ} {nd : ℚ} (hnd : (I.e : ℚ) + 2 * cR * n ≤ (n : ℚ) / 6 * nd)
    (hside : (I.e : ℚ) + 2 * cR * n + 24 ≤ (n : ℚ) / 6 / 5)
    (hcore : DGood ((n : ℚ) / 6 * nd + 21)
      ((((List.range mc).map (LamZ d rh t bo tEo) : List ℚ) : Multiset ℚ).map (((n : ℚ) / 6) * ·)))
    {p s : ℕ} {x : ℕ → ℕ} (hms : mc + s = m) (hp : p < mc) (hb : ∀ i, b i = insF bo p s x i)
    (htE1 : ∀ k < p, (k < tE ↔ k < tEo)) (htE2 : ∀ k, p + s < k → (k < tE ↔ k - s < tEo))
    (hins : ∀ k < m, p ≤ k → k ≤ p + s → 1 / 5 ≤ LamZ d rh t b tE k)
    (hcnt : s + 1 + sb ≤ 2 * (Xbad n (Dd n A) A).card + 3) :
    GoodList m (fun k => (demand A b tE blk k).card) := by
  classical
  obtain ⟨hl1, hl2⟩ := lamZ_ins hb htE1 htE2 d rh t
  refine finChain H hbA hcls hinj tE hU blk hblk hnd hside hcore
    (fun k => p ≤ k ∧ k ≤ p + s) (fun k => if k < p then k else k - s) ?_ ?_
    (fun k hk hI => hins k hk hI.1 hI.2) (Sins := s + 1) ?_ hcnt
  · intro k hk hnI
    by_cases h : k < p
    · rw [if_pos h]; exact ⟨by omega, hl1 k h⟩
    · rw [if_neg h]; exact ⟨by omega, hl2 k (by omega)⟩
  · intro k hk k' hk' h1 h2 e
    split_ifs at e <;> omega
  · have : (range m).filter (fun k => p ≤ k ∧ k ≤ p + s) ⊆ Icc p (p + s) := by
      intro k hk
      rw [mem_filter] at hk
      rw [mem_Icc]; exact hk.2
    refine (card_le_card this).trans ?_
    simp; omega

end Erdos883.AsymBoxG
