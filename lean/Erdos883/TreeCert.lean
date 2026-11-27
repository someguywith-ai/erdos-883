import Erdos883.Cert

/-!
# Search-tree certificates for `C_k` (agent L2)

A certificate is the preorder list of the nodes of a hitting-set search tree. Each node is a
cycle, encoded as one natural number (vertex `i` of the cycle is the `i`-th base-64 digit).
At a node with remaining budget `b`, deleted set `D` and kept set `K` (vertices known not to
be deleted), the checker verifies that the cycle is a genuine `k`-cycle of `G([1,n])` avoiding
`D`. If `b > 0`, it then branches on the cycle vertices `x₁, …, x_r` not in `K` (in cycle
order): child `i` has budget `b - 1`, deleted set `D ∪ {xᵢ}` and kept set
`K ∪ {x₁, …, x_{i-1}}`.

`go_sound`: an accepted certificate gives `Good n k b D K`: every set `E` of at most `b`
vertices disjoint from `K` misses some `k`-cycle avoiding `D`.
`good_split` lets a certificate be split across several declarations.
-/

namespace Erdos883

open Finset

/-- Decode a cycle of length `k` from base-64 digits. -/
def decodeCyc : ℕ → ℕ → List ℕ
  | 0, _ => []
  | j + 1, x => x % 64 :: decodeCyc j (x / 64)

/-- Every `E` with `|E| ≤ b`, disjoint from `K`, misses some `k`-cycle of `G([1,n])` avoiding `D`. -/
def Good (n k b : ℕ) (D K : List ℕ) : Prop :=
  ∀ E : Finset ℕ, E.card ≤ b → (∀ x ∈ K, x ∉ E) →
    ∃ c : List ℕ, CycOk n k c ∧ ∀ x ∈ c, x ∉ D ∧ x ∉ E

/-- Branch over the vertices `xs`, consuming subtrees from the stream. -/
def branchT (g : List ℕ → List ℕ → List ℕ → Option (List ℕ)) :
    List ℕ → List ℕ → List ℕ → List ℕ → Option (List ℕ)
  | [], _, _, s => some s
  | x :: xs, D, K, s =>
    match g (x :: D) K s with
    | none => none
    | some s' => branchT g xs D (x :: K) s'

/-- Duplicate-freeness, as a cheap Boolean. -/
def nodupB : List ℕ → Bool
  | [] => true
  | x :: xs => !xs.contains x && nodupB xs

theorem nodupB_spec : ∀ {c : List ℕ}, nodupB c = true → c.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [nodupB, Bool.and_eq_true] at h
    exact List.nodup_cons.2 ⟨by simpa using h.1, nodupB_spec h.2⟩

/-- A cheap Boolean version of `CycOk`. -/
def cycB (n k : ℕ) (c : List ℕ) : Bool :=
  c.length == k && nodupB c && c.all (fun x => 1 ≤ x && x ≤ n) &&
    (List.range k).all (fun i => Nat.gcd (c.getD i 0) (c.getD ((i + 1) % k) 0) == 1)

theorem cycB_spec {n k : ℕ} {c : List ℕ} (h : cycB n k c = true) : CycOk n k c := by
  simp only [cycB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq,
    List.mem_range] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, nodupB_spec h2, fun x hx => ?_, fun i hi => h4 i hi⟩
  exact Finset.mem_Icc.2 (h3 x hx)

/-- Node test: a valid cycle avoiding `D`. -/
def nodeOk (n k : ℕ) (D c : List ℕ) : Bool :=
  cycB n k c && c.all (fun x => !D.contains x)

/-- The checker: returns the rest of the stream on success. -/
def goT (n k : ℕ) : ℕ → List ℕ → List ℕ → List ℕ → Option (List ℕ)
  | _, _, _, [] => none
  | 0, D, _, e :: s => if nodeOk n k D (decodeCyc k e) then some s else none
  | b + 1, D, K, e :: s =>
    if nodeOk n k D (decodeCyc k e) then
      branchT (goT n k b) ((decodeCyc k e).filter (fun x => !K.contains x)) D K s
    else none

theorem nodeOk_spec {n k : ℕ} {D c : List ℕ} (h : nodeOk n k D c = true) :
    CycOk n k c ∧ ∀ x ∈ c, x ∉ D := by
  simp only [nodeOk, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨cycB_spec h.1, fun x hx => by have := h.2 x hx; simpa using this⟩

theorem branchT_sound {n k b : ℕ} (hg : ∀ D K s r, goT n k b D K s = some r → Good n k b D K) :
    ∀ (xs D K s r), branchT (goT n k b) xs D K s = some r →
      ∀ E : Finset ℕ, E.card ≤ b + 1 → (∀ x ∈ K, x ∉ E) → (∃ x ∈ xs, x ∈ E) →
        ∃ c : List ℕ, CycOk n k c ∧ ∀ x ∈ c, x ∉ D ∧ x ∉ E
  | [], _, _, _, _, _, _, _, _, hx => by simp at hx
  | x :: xs, D, K, s, r, h, E, hE, hK, hx => by
    simp only [branchT] at h
    split at h
    · simp at h
    · rename_i s' hs'
      by_cases hxE : x ∈ E
      · obtain ⟨c, hc, hcv⟩ := hg _ _ _ _ hs' (E.erase x)
          (by rw [Finset.card_erase_of_mem hxE]; omega)
          (fun y hy hyE => hK y hy (Finset.mem_of_mem_erase hyE))
        refine ⟨c, hc, fun y hy => ?_⟩
        obtain ⟨h1, h2⟩ := hcv y hy
        refine ⟨fun h => h1 (List.mem_cons_of_mem _ h), fun hyE => ?_⟩
        by_cases hyx : y = x
        · exact h1 (hyx ▸ List.mem_cons_self)
        · exact h2 (Finset.mem_erase.2 ⟨hyx, hyE⟩)
      · have hx' : ∃ y ∈ xs, y ∈ E := by
          obtain ⟨y, hy, hyE⟩ := hx
          rcases List.mem_cons.1 hy with rfl | hy
          · exact absurd hyE hxE
          · exact ⟨y, hy, hyE⟩
        exact branchT_sound hg xs D (x :: K) s' r h E hE
          (fun y hy => by
            rcases List.mem_cons.1 hy with rfl | hy
            · exact hxE
            · exact hK y hy) hx'

theorem goT_sound {n k : ℕ} : ∀ (b : ℕ) (D K s r : List ℕ), goT n k b D K s = some r →
    Good n k b D K
  | _, _, _, [], _, h => by simp [goT] at h
  | 0, D, K, e :: s, r, h => by
    simp only [goT] at h
    split at h
    · rename_i hn
      obtain ⟨hc, hcD⟩ := nodeOk_spec hn
      intro E hE _
      have hE0 : E = ∅ := Finset.card_eq_zero.1 (by omega)
      exact ⟨_, hc, fun x hx => ⟨hcD x hx, by simp [hE0]⟩⟩
    · simp at h
  | b + 1, D, K, e :: s, r, h => by
    simp only [goT] at h
    split at h
    · rename_i hn
      obtain ⟨hc, hcD⟩ := nodeOk_spec hn
      intro E hE hK
      by_cases hcE : ∀ x ∈ decodeCyc k e, x ∉ E
      · exact ⟨_, hc, fun x hx => ⟨hcD x hx, hcE x hx⟩⟩
      · push Not at hcE
        obtain ⟨x, hx, hxE⟩ := hcE
        have hxK : x ∉ K := fun h => hK x h hxE
        refine branchT_sound (goT_sound b) _ D K s r h E hE hK ⟨x, ?_, hxE⟩
        rw [List.mem_filter]
        exact ⟨hx, by simpa using hxK⟩
    · simp at h

theorem good_of_goT {n k b : ℕ} {D K s : List ℕ} (h : (goT n k b D K s).isSome = true) :
    Good n k b D K := by
  cases hs : goT n k b D K s with
  | none => simp [hs] at h
  | some r => exact goT_sound b D K s r hs

/-- Splitting: a node whose children are certified separately. `xs` must be the cycle vertices
outside `K`, in cycle order; `Kids b D K xs` states the children's `Good`-facts. -/
def Kids (n k b : ℕ) (D : List ℕ) : List ℕ → List ℕ → Prop
  | _, [] => True
  | K, x :: xs => Good n k b (x :: D) K ∧ Kids n k b D (x :: K) xs

theorem good_split {n k b : ℕ} {D K : List ℕ} (e : ℕ) (hn : nodeOk n k D (decodeCyc k e) = true)
    (hk : Kids n k b D K ((decodeCyc k e).filter (fun x => !K.contains x))) :
    Good n k (b + 1) D K := by
  obtain ⟨hc, hcD⟩ := nodeOk_spec hn
  have key : ∀ (xs K : List ℕ), Kids n k b D K xs →
      ∀ E : Finset ℕ, E.card ≤ b + 1 → (∀ x ∈ K, x ∉ E) → (∃ x ∈ xs, x ∈ E) →
        ∃ c : List ℕ, CycOk n k c ∧ ∀ x ∈ c, x ∉ D ∧ x ∉ E := by
    intro xs
    induction xs with
    | nil => intro _ _ E _ _ hx; simp at hx
    | cons x xs ih =>
      intro K hk E hE hK hx
      obtain ⟨hg, hk'⟩ := hk
      by_cases hxE : x ∈ E
      · obtain ⟨c, hc, hcv⟩ := hg (E.erase x)
          (by rw [Finset.card_erase_of_mem hxE]; omega)
          (fun y hy hyE => hK y hy (Finset.mem_of_mem_erase hyE))
        refine ⟨c, hc, fun y hy => ?_⟩
        obtain ⟨h1, h2⟩ := hcv y hy
        refine ⟨fun h => h1 (List.mem_cons_of_mem _ h), fun hyE => ?_⟩
        by_cases hyx : y = x
        · exact h1 (hyx ▸ List.mem_cons_self)
        · exact h2 (Finset.mem_erase.2 ⟨hyx, hyE⟩)
      · obtain ⟨y, hy, hyE⟩ := hx
        rcases List.mem_cons.1 hy with rfl | hy
        · exact absurd hyE hxE
        refine ih (x :: K) hk' E hE (fun z hz => ?_) ⟨y, hy, hyE⟩
        rcases List.mem_cons.1 hz with rfl | hz
        · exact hxE
        · exact hK z hz
  intro E hE hK
  by_cases hcE : ∀ x ∈ decodeCyc k e, x ∉ E
  · exact ⟨_, hc, fun x hx => ⟨hcD x hx, hcE x hx⟩⟩
  · push Not at hcE
    obtain ⟨x, hx, hxE⟩ := hcE
    have hxK : x ∉ K := fun h => hK x h hxE
    refine key _ K hk E hE hK ⟨x, ?_, hxE⟩
    rw [List.mem_filter]
    exact ⟨hx, by simpa using hxK⟩

theorem good_split' {n k b : ℕ} {D K : List ℕ} (e : ℕ) (xs : List ℕ)
    (hn : nodeOk n k D (decodeCyc k e) = true)
    (hxs : ((decodeCyc k e).filter (fun x => !K.contains x)) = xs)
    (hk : Kids n k b D K xs) : Good n k (b + 1) D K :=
  good_split e hn (hxs ▸ hk)

/-- A root certificate gives the cycle statement. -/
theorem cycle_of_good {n k : ℕ} (hk : 0 < k) (h : Good n k (n - (f n + 1)) [] [])
    (A : Finset ℕ) (hA : A ⊆ Icc 1 n) (hc : f n < A.card) : HasCycle A k := by
  obtain ⟨B, hBA, hB⟩ := Finset.exists_subset_card_eq (s := A) (n := f n + 1) (by omega)
  have hBI : B ⊆ Icc 1 n := hBA.trans hA
  have hD : (Icc 1 n \ B).card ≤ n - (f n + 1) := by
    rw [Finset.card_sdiff_of_subset hBI, Nat.card_Icc, hB]; omega
  obtain ⟨c, hok, hv⟩ := h _ hD (by simp)
  refine hasCycle_of_list hk hok (fun x hx => ?_)
  have hxI := hok.2.2.1 x hx
  have hxD := (hv x hx).2
  rw [Finset.mem_sdiff, not_and, not_not] at hxD
  exact hBA (hxD hxI)

end Erdos883
