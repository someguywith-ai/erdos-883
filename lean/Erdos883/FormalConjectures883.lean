import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Logic.Equiv.Fin.Rotate
import Erdos883.Final

/-!
# The Formal Conjectures statement of Erdős #883, Question 1

This file states `erdos_883.parts.i` **verbatim** as in
`google-deepmind/formal-conjectures`, `FormalConjectures/ErdosProblems/883.lean`, together with the
definitions it uses, copied verbatim from that repository:

* `SimpleGraph.cycleLengths`, `SimpleGraph.oddCycleLengths`
  (`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Circumference.lean`),
* `Erdos883.coprimeGraph` (`FormalConjectures/ErdosProblems/883.lean`).

It proves the statement from `Erdos883.erdos883 : MainConjecture` (`Final.lean`).
-/

namespace Erdos883.FCBridge
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- The walk `g 0, g 1, …, g n` along consecutive adjacencies. -/
def chainWalk (g : ℕ → V) : (n : ℕ) → (∀ i < n, G.Adj (g i) (g (i + 1))) → G.Walk (g 0) (g n)
  | 0, _ => Walk.nil
  | n + 1, h => (chainWalk g n (fun i hi => h i (by omega))).concat (h n (by omega))

theorem chainWalk_support (g : ℕ → V) : ∀ (n : ℕ) (h : ∀ i < n, G.Adj (g i) (g (i + 1))),
    (chainWalk g n h).support = (List.range (n + 1)).map g
  | 0, _ => by simp [chainWalk]
  | n + 1, h => by
      rw [chainWalk, Walk.support_concat, chainWalk_support g n, List.range_succ (n := n + 1)]
      simp

theorem chainWalk_edges (g : ℕ → V) : ∀ (n : ℕ) (h : ∀ i < n, G.Adj (g i) (g (i + 1))),
    (chainWalk g n h).edges = (List.range n).map (fun i => s(g i, g (i + 1)))
  | 0, _ => by simp [chainWalk]
  | n + 1, h => by
      rw [chainWalk, Walk.edges_concat, chainWalk_edges g n, List.range_succ]
      simp

theorem chainWalk_length (g : ℕ → V) : ∀ (n : ℕ) (h : ∀ i < n, G.Adj (g i) (g (i + 1))),
    (chainWalk g n h).length = n
  | 0, _ => by simp [chainWalk]
  | n + 1, h => by
      rw [chainWalk, Walk.length_concat, chainWalk_length g n]

/-- A sequence `g 0, …, g N` (`N ≥ 2`) of distinct vertices with consecutive adjacencies and
`g N ~ g 0` gives a cycle of length `N + 1`. -/
theorem exists_cycle (g : ℕ → V) (N : ℕ) (hN : 2 ≤ N)
    (hinj : ∀ i j, i ≤ N → j ≤ N → g i = g j → i = j)
    (hadj : ∀ i < N, G.Adj (g i) (g (i + 1))) (hlast : G.Adj (g N) (g 0)) :
    ∃ (a : V) (w : G.Walk a a), w.IsCycle ∧ w.length = N + 1 := by
  refine ⟨g N, Walk.cons hlast (chainWalk g N hadj), ?_, ?_⟩
  · rw [Walk.cons_isCycle_iff]
    constructor
    · rw [Walk.isPath_def, chainWalk_support]
      refine List.Nodup.map_on ?_ List.nodup_range
      intro i hi j hj h
      simp only [List.mem_range] at hi hj
      exact hinj i j (by omega) (by omega) h
    · rw [chainWalk_edges]
      simp only [List.mem_map, List.mem_range, not_exists, not_and]
      intro i hi he
      rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have := hinj _ _ (by omega) le_rfl h1
        omega
      · have h1' := hinj _ _ (by omega) (by omega) h1
        have h2' := hinj _ _ (by omega) le_rfl h2
        omega
  · simp [chainWalk_length]

end Erdos883.FCBridge

/-! ## Definitions copied verbatim from Formal Conjectures -/

namespace SimpleGraph

/-- `G.cycleLengths` is the set of lengths of the cycles in `G`. -/
def cycleLengths {α : Type*} (G : SimpleGraph α) : Set ℕ :=
  {m | ∃ (a : α) (w : G.Walk a a), w.IsCycle ∧ w.length = m}

/-- `G.oddCycleLengths` is the set of lengths of odd cycles in `G`. -/
def oddCycleLengths {α : Type*} (G : SimpleGraph α) : Set ℕ :=
  {m ∈ G.cycleLengths | Odd m}

end SimpleGraph

namespace Erdos883

/--
The coprime graph on $\mathbb{N}$: two integers are joined by an edge if they are coprime.
-/
def coprimeGraph : SimpleGraph ℕ :=
  SimpleGraph.fromRel Nat.Coprime

/-! ## The statement, verbatim, and its proof -/

theorem erdos_883.parts.i :
    ∀ (n : ℕ) (A : Finset ℕ),
      A ⊆ Finset.Icc 1 n →
      n / 2 + n / 3 - n / 6 < A.card →
      ∀ l : ℕ, Odd l → 3 ≤ l → l ≤ n / 3 + 1 →
        l ∈ (coprimeGraph.induce (A : Set ℕ)).oddCycleLengths := by
  intro n A hA hc l hodd h3 hl
  obtain ⟨m, rfl⟩ := hodd
  have hm1 : 1 ≤ m := by omega
  have hmn : m ≤ n / 6 := by omega
  obtain ⟨c, hinj, hmem, hcop⟩ := erdos883 n A hA hc m hm1 hmn
  refine ⟨?_, ⟨m, rfl⟩⟩
  -- the cycle `c 0, c 1, …, c (2m)` as a sequence of vertices of the induced graph
  let g : ℕ → (A : Set ℕ) := fun i =>
    if h : i < 2 * m + 1 then ⟨c ⟨i, h⟩, hmem _⟩ else ⟨c ⟨0, by omega⟩, hmem _⟩
  have hg : ∀ i (h : i < 2 * m + 1), (g i : ℕ) = c ⟨i, h⟩ := by
    intro i h
    dsimp only [g]
    split
    · rfl
    · omega
  have hadj : ∀ i j (hi : i < 2 * m + 1) (hj : j < 2 * m + 1),
      finRotate (2 * m + 1) ⟨i, hi⟩ = ⟨j, hj⟩ → (coprimeGraph.induce (A : Set ℕ)).Adj (g i) (g j) := by
    intro i j hi hj hrot
    have hcij := hcop ⟨i, hi⟩
    rw [hrot] at hcij
    have hne : i ≠ j := by
      intro hij; subst hij
      have := congrArg Fin.val hrot
      rcases eq_or_ne (⟨i, hi⟩ : Fin (2 * m + 1)) (Fin.last (2 * m)) with hl | hl
      · rw [hl, finRotate_last] at this; simp [Fin.ext_iff] at hl; simp at this; omega
      · rw [coe_finRotate_of_ne_last hl] at this; simp at this
    rw [SimpleGraph.induce_adj, coprimeGraph, SimpleGraph.fromRel_adj, hg i hi, hg j hj]
    refine ⟨fun h => hne ?_, Or.inl hcij⟩
    have := hinj h
    simpa using this
  have hcyc := FCBridge.exists_cycle (G := coprimeGraph.induce (A : Set ℕ)) g (2 * m) (by omega)
    (by
      intro i j hi hj hij
      have h' := congrArg Subtype.val hij
      rw [hg i (by omega), hg j (by omega)] at h'
      have := hinj h'
      simpa using this)
    (by
      intro i hi
      apply hadj i (i + 1) (by omega) (by omega)
      apply Fin.ext
      rw [coe_finRotate_of_ne_last]
      simp [Fin.ext_iff]; omega)
    (by
      apply hadj (2 * m) 0 (by omega) (by omega)
      exact finRotate_last')
  simpa [SimpleGraph.cycleLengths] using hcyc

end Erdos883

#print axioms Erdos883.erdos_883.parts.i
