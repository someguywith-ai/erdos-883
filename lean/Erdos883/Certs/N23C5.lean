import Erdos883.CertSplit

/-! Covering certificate: `C_5` for `n = 23` (57 cycles, budget 7); split one level. -/

namespace Erdos883

def L23c5 : List (List ℕ) := [
  [13, 10, 19, 18, 23],
  [9, 16, 11, 7, 22],
  [14, 15, 17, 21, 13],
  [12, 17, 6, 23, 11],
  [9, 20, 17, 19, 8],
  [18, 5, 8, 15, 11],
  [14, 9, 23, 6, 5],
  [22, 7, 10, 21, 19],
  [16, 15, 7, 6, 13],
  [23, 8, 21, 4, 13],
  [9, 20, 21, 4, 11],
  [4, 23, 14, 15, 17],
  [5, 14, 11, 10, 19],
  [22, 5, 19, 12, 13],
  [17, 18, 5, 4, 7],
  [23, 20, 3, 16, 9],
  [13, 20, 3, 11, 12],
  [8, 3, 19, 14, 15],
  [8, 3, 7, 6, 5],
  [21, 16, 9, 10, 13],
  [16, 3, 11, 4, 21],
  [10, 3, 17, 14, 9],
  [5, 18, 23, 3, 22],
  [23, 16, 19, 2, 15],
  [2, 13, 9, 22, 15],
  [15, 7, 10, 21, 2],
  [7, 2, 11, 17, 20],
  [2, 5, 21, 22, 17],
  [18, 23, 16, 13, 7],
  [6, 19, 20, 21, 17],
  [18, 19, 8, 13, 11],
  [6, 11, 9, 4, 19],
  [8, 21, 2, 7, 9],
  [13, 20, 23, 5, 2],
  [12, 19, 4, 9, 5],
  [4, 9, 13, 12, 17],
  [12, 19, 20, 7, 23],
  [4, 23, 18, 11, 7],
  [14, 5, 4, 21, 13],
  [6, 7, 16, 3, 17],
  [2, 3, 10, 7, 13],
  [5, 17, 2, 15, 16],
  [21, 22, 15, 4, 5],
  [20, 11, 14, 15, 1],
  [1, 21, 16, 15, 8],
  [13, 12, 17, 1, 22],
  [9, 23, 10, 1, 8],
  [18, 1, 3, 4, 13],
  [20, 23, 8, 1, 19],
  [22, 7, 6, 1, 21],
  [9, 22, 1, 19, 16],
  [1, 22, 7, 15, 16],
  [2, 11, 6, 1, 5],
  [14, 5, 2, 13, 9],
  [2, 23, 14, 3, 1],
  [10, 1, 2, 19, 3],
  [3, 4, 9, 8, 1]]

set_option maxRecDepth 1000000

theorem cycOk23c5 : ∀ c ∈ L23c5, CycOk 23 5 c := by decide +kernel

theorem br23c5_13 : noHit 6 (fil 13 L23c5) = true := by decide +kernel
theorem br23c5_10 : noHit 6 (fil 10 L23c5) = true := by decide +kernel
theorem br23c5_19 : noHit 6 (fil 19 L23c5) = true := by decide +kernel
theorem br23c5_18 : noHit 6 (fil 18 L23c5) = true := by decide +kernel
theorem br23c5_23 : noHit 6 (fil 23 L23c5) = true := by decide +kernel

theorem av23c5 : Avoidable L23c5 7 := by
  refine avoid_split (c := [13, 10, 19, 18, 23]) (by decide +kernel) (fun x hx => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact avoidable_of_noHit br23c5_13
  · exact avoidable_of_noHit br23c5_10
  · exact avoidable_of_noHit br23c5_19
  · exact avoidable_of_noHit br23c5_18
  · exact avoidable_of_noHit br23c5_23

theorem cycle23c5 (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 23) (hc : f 23 < A.card) :
    HasCycle A 5 :=
  cycle_of_avoidable (by norm_num) cycOk23c5 av23c5 A hA hc

end Erdos883
