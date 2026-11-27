import Erdos883.CertSplit

/-! Covering certificate: `C_7` for `n = 23` (193 cycles, budget 7). The branching
certificate is split two levels deep into 7×7 kernel checks (separate declarations
keep the kernel's memory bounded). -/

namespace Erdos883

def L23c7 : List (List ℕ) := [
  [8, 23, 13, 22, 15, 16, 19],
  [20, 9, 11, 19, 17, 18, 23],
  [12, 17, 10, 21, 22, 9, 13],
  [11, 6, 13, 18, 23, 7, 12],
  [11, 15, 14, 17, 23, 7, 10],
  [21, 20, 7, 8, 17, 14, 19],
  [16, 21, 10, 7, 11, 6, 19],
  [10, 9, 20, 19, 18, 7, 13],
  [8, 9, 14, 13, 5, 12, 11],
  [8, 7, 16, 5, 22, 23, 21],
  [6, 17, 22, 15, 16, 11, 5],
  [18, 5, 9, 16, 19, 14, 23],
  [21, 17, 19, 6, 13, 5, 23],
  [15, 23, 12, 7, 20, 13, 16],
  [15, 22, 5, 12, 7, 6, 19],
  [4, 21, 20, 11, 9, 16, 15],
  [21, 10, 17, 4, 15, 22, 23],
  [4, 17, 10, 19, 13, 14, 11],
  [15, 17, 4, 13, 8, 9, 23],
  [8, 21, 4, 23, 6, 11, 9],
  [13, 18, 11, 4, 7, 17, 8],
  [19, 22, 23, 14, 9, 7, 12],
  [9, 22, 15, 14, 11, 18, 7],
  [4, 23, 20, 13, 12, 5, 21],
  [18, 5, 8, 21, 13, 4, 19],
  [17, 12, 19, 20, 11, 4, 5],
  [21, 10, 19, 22, 15, 14, 5],
  [13, 18, 5, 16, 17, 20, 9],
  [10, 11, 4, 7, 6, 5, 23],
  [18, 17, 12, 7, 8, 19, 5],
  [6, 7, 20, 17, 15, 14, 13],
  [14, 13, 20, 21, 8, 11, 15],
  [4, 5, 9, 8, 7, 16, 15],
  [7, 12, 17, 10, 21, 16, 9],
  [23, 3, 10, 21, 16, 19, 12],
  [20, 17, 8, 11, 10, 23, 3],
  [9, 22, 3, 14, 17, 6, 19],
  [21, 22, 19, 3, 13, 20, 11],
  [14, 3, 10, 9, 20, 23, 13],
  [13, 18, 23, 10, 3, 22, 15],
  [17, 6, 5, 18, 23, 8, 3],
  [16, 11, 12, 5, 3, 22, 9],
  [12, 17, 21, 11, 3, 14, 5],
  [13, 6, 7, 10, 3, 16, 5],
  [23, 15, 19, 18, 7, 3, 20],
  [5, 16, 15, 8, 9, 10, 3],
  [16, 15, 8, 3, 17, 22, 21],
  [18, 13, 9, 16, 3, 4, 19],
  [10, 11, 14, 15, 8, 3, 19],
  [12, 13, 15, 16, 3, 4, 11],
  [22, 23, 3, 4, 13, 6, 7],
  [4, 21, 10, 3, 8, 19, 7],
  [4, 3, 14, 15, 7, 22, 21],
  [18, 7, 16, 3, 14, 23, 17],
  [15, 11, 4, 3, 8, 9, 22],
  [20, 11, 9, 14, 3, 4, 7],
  [19, 12, 13, 3, 14, 5, 22],
  [20, 23, 22, 5, 6, 11, 21],
  [23, 20, 11, 2, 15, 19, 12],
  [22, 19, 6, 17, 11, 2, 13],
  [10, 17, 2, 15, 19, 14, 9],
  [2, 9, 22, 21, 23, 18, 11],
  [16, 23, 15, 2, 17, 22, 9],
  [16, 17, 2, 19, 21, 8, 23],
  [16, 19, 18, 7, 2, 13, 21],
  [2, 5, 13, 6, 23, 14, 15],
  [11, 18, 5, 9, 8, 21, 2],
  [16, 5, 17, 8, 13, 2, 21],
  [20, 17, 8, 5, 2, 7, 9],
  [21, 10, 7, 12, 13, 2, 5],
  [6, 13, 16, 15, 2, 21, 19],
  [11, 2, 15, 16, 21, 10, 17],
  [16, 23, 20, 19, 14, 13, 11],
  [17, 4, 11, 16, 13, 2, 23],
  [9, 2, 23, 20, 19, 21, 4],
  [12, 23, 13, 10, 19, 6, 17],
  [4, 15, 13, 20, 21, 2, 9],
  [12, 11, 2, 19, 4, 9, 17],
  [19, 2, 13, 6, 11, 14, 9],
  [9, 11, 10, 13, 8, 15, 2],
  [23, 16, 21, 4, 15, 2, 7],
  [8, 15, 2, 7, 22, 19, 17],
  [6, 17, 22, 21, 4, 23, 7],
  [21, 2, 15, 19, 10, 7, 4],
  [2, 11, 7, 8, 23, 20, 19],
  [2, 11, 18, 7, 4, 15, 13],
  [22, 7, 16, 21, 13, 20, 9],
  [22, 17, 2, 13, 18, 7, 9],
  [6, 17, 9, 10, 7, 18, 23],
  [19, 20, 17, 18, 5, 16, 15],
  [2, 11, 6, 5, 14, 15, 19],
  [12, 23, 20, 21, 2, 9, 5],
  [5, 22, 9, 4, 21, 20, 17],
  [10, 19, 6, 5, 12, 13, 9],
  [14, 17, 18, 11, 23, 12, 5],
  [22, 5, 4, 11, 8, 23, 15],
  [4, 7, 8, 13, 20, 23, 5],
  [7, 20, 17, 8, 5, 2, 15],
  [6, 11, 12, 7, 20, 21, 5],
  [11, 12, 19, 18, 5, 16, 7],
  [2, 5, 6, 19, 8, 7, 9],
  [3, 2, 7, 12, 11, 8, 23],
  [11, 14, 3, 16, 21, 13, 18],
  [9, 16, 15, 7, 10, 3, 20],
  [17, 2, 21, 22, 13, 3, 4],
  [12, 19, 4, 15, 14, 3, 23],
  [3, 16, 15, 14, 23, 21, 10],
  [10, 17, 12, 13, 15, 8, 3],
  [22, 3, 19, 6, 11, 2, 21],
  [12, 17, 9, 22, 3, 2, 23],
  [16, 9, 4, 21, 20, 19, 3],
  [23, 10, 9, 19, 22, 3, 2],
  [11, 6, 17, 20, 9, 10, 3],
  [17, 7, 18, 19, 14, 3, 4],
  [8, 3, 13, 6, 7, 12, 19],
  [14, 3, 17, 2, 7, 10, 11],
  [8, 21, 10, 9, 20, 3, 7],
  [4, 3, 8, 21, 20, 19, 5],
  [13, 18, 5, 2, 3, 4, 15],
  [22, 19, 10, 3, 5, 4, 23],
  [22, 21, 20, 3, 5, 14, 15],
  [18, 5, 11, 8, 3, 2, 13],
  [3, 8, 9, 5, 22, 21, 10],
  [10, 17, 18, 5, 12, 7, 3],
  [18, 7, 23, 14, 3, 2, 5],
  [18, 11, 3, 2, 15, 16, 7],
  [8, 17, 1, 12, 19, 22, 15],
  [15, 16, 11, 6, 1, 12, 23],
  [20, 13, 6, 23, 8, 1, 21],
  [14, 13, 6, 1, 5, 18, 17],
  [6, 17, 10, 1, 20, 23, 5],
  [22, 9, 14, 11, 17, 20, 1],
  [23, 18, 1, 15, 4, 21, 8],
  [9, 20, 19, 12, 1, 16, 13],
  [9, 14, 1, 22, 23, 10, 13],
  [10, 11, 18, 17, 6, 19, 1],
  [14, 1, 16, 9, 8, 15, 17],
  [9, 20, 1, 6, 19, 16, 23],
  [9, 22, 21, 10, 1, 15, 16],
  [22, 7, 15, 16, 13, 18, 1],
  [22, 1, 11, 4, 21, 8, 7],
  [20, 1, 5, 18, 11, 10, 19],
  [17, 14, 1, 12, 7, 22, 15],
  [14, 5, 18, 7, 22, 9, 1],
  [18, 5, 13, 22, 15, 1, 11],
  [16, 21, 4, 3, 10, 1, 17],
  [1, 14, 15, 4, 13, 3, 20],
  [14, 23, 12, 1, 22, 3, 11],
  [7, 6, 1, 16, 9, 22, 3],
  [15, 4, 1, 5, 8, 3, 22],
  [22, 13, 14, 1, 2, 11, 21],
  [12, 19, 22, 7, 1, 14, 23],
  [8, 23, 17, 16, 7, 10, 1],
  [5, 14, 1, 10, 9, 2, 21],
  [16, 19, 15, 8, 7, 12, 1],
  [14, 13, 2, 21, 10, 1, 9],
  [13, 2, 17, 1, 16, 19, 10],
  [8, 23, 18, 13, 4, 17, 1],
  [2, 15, 8, 17, 10, 1, 21],
  [8, 23, 22, 1, 19, 4, 11],
  [14, 23, 20, 21, 17, 22, 1],
  [6, 19, 2, 11, 14, 15, 1],
  [8, 17, 16, 11, 12, 13, 1],
  [2, 9, 19, 8, 17, 18, 1],
  [22, 1, 14, 9, 4, 19, 21],
  [8, 21, 20, 7, 4, 13, 1],
  [13, 11, 4, 7, 10, 1, 2],
  [9, 23, 8, 7, 6, 1, 14],
  [18, 17, 6, 7, 1, 12, 11],
  [10, 1, 4, 11, 19, 6, 7],
  [8, 23, 5, 6, 19, 2, 1],
  [22, 1, 2, 21, 16, 19, 5],
  [21, 8, 13, 2, 1, 16, 5],
  [1, 20, 19, 18, 5, 22, 15],
  [2, 21, 20, 1, 4, 5, 11],
  [6, 1, 13, 20, 23, 12, 5],
  [1, 5, 6, 23, 20, 9, 10],
  [14, 15, 4, 5, 2, 1, 9],
  [2, 7, 16, 1, 8, 21, 5],
  [10, 1, 23, 4, 15, 16, 7],
  [2, 5, 7, 6, 19, 10, 1],
  [1, 4, 11, 7, 18, 5, 22],
  [3, 16, 1, 6, 13, 20, 17],
  [20, 19, 18, 1, 23, 4, 3],
  [4, 1, 12, 19, 3, 22, 15],
  [1, 8, 15, 17, 10, 3, 20],
  [1, 18, 13, 16, 3, 20, 19],
  [8, 1, 3, 4, 11, 20, 21],
  [14, 3, 2, 21, 8, 23, 1],
  [3, 20, 9, 16, 23, 8, 1],
  [1, 14, 9, 20, 3, 2, 19],
  [1, 13, 10, 9, 8, 3, 22],
  [2, 3, 14, 5, 1, 20, 17]]

set_option maxRecDepth 1000000

theorem cycOk23c7 : ∀ c ∈ L23c7, CycOk 23 7 c := by decide +kernel

theorem br23c7_8_20 : noHit 5 (fil 20 (fil 8 L23c7)) = true := by decide +kernel
theorem br23c7_8_9 : noHit 5 (fil 9 (fil 8 L23c7)) = true := by decide +kernel
theorem br23c7_8_11 : noHit 5 (fil 11 (fil 8 L23c7)) = true := by decide +kernel
theorem br23c7_8_19 : noHit 5 (fil 19 (fil 8 L23c7)) = true := by decide +kernel
theorem br23c7_8_17 : noHit 5 (fil 17 (fil 8 L23c7)) = true := by decide +kernel
theorem br23c7_8_18 : noHit 5 (fil 18 (fil 8 L23c7)) = true := by decide +kernel
theorem br23c7_8_23 : noHit 5 (fil 23 (fil 8 L23c7)) = true := by decide +kernel

theorem av23c7_8 : Avoidable (fil 8 L23c7) 6 := by
  refine avoid_split (c := [20, 9, 11, 19, 17, 18, 23]) (by decide +kernel) (fun y hy => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact avoidable_of_noHit br23c7_8_20
  · exact avoidable_of_noHit br23c7_8_9
  · exact avoidable_of_noHit br23c7_8_11
  · exact avoidable_of_noHit br23c7_8_19
  · exact avoidable_of_noHit br23c7_8_17
  · exact avoidable_of_noHit br23c7_8_18
  · exact avoidable_of_noHit br23c7_8_23

theorem br23c7_23_12 : noHit 5 (fil 12 (fil 23 L23c7)) = true := by decide +kernel
theorem br23c7_23_17 : noHit 5 (fil 17 (fil 23 L23c7)) = true := by decide +kernel
theorem br23c7_23_10 : noHit 5 (fil 10 (fil 23 L23c7)) = true := by decide +kernel
theorem br23c7_23_21 : noHit 5 (fil 21 (fil 23 L23c7)) = true := by decide +kernel
theorem br23c7_23_22 : noHit 5 (fil 22 (fil 23 L23c7)) = true := by decide +kernel
theorem br23c7_23_9 : noHit 5 (fil 9 (fil 23 L23c7)) = true := by decide +kernel
theorem br23c7_23_13 : noHit 5 (fil 13 (fil 23 L23c7)) = true := by decide +kernel

theorem av23c7_23 : Avoidable (fil 23 L23c7) 6 := by
  refine avoid_split (c := [12, 17, 10, 21, 22, 9, 13]) (by decide +kernel) (fun y hy => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact avoidable_of_noHit br23c7_23_12
  · exact avoidable_of_noHit br23c7_23_17
  · exact avoidable_of_noHit br23c7_23_10
  · exact avoidable_of_noHit br23c7_23_21
  · exact avoidable_of_noHit br23c7_23_22
  · exact avoidable_of_noHit br23c7_23_9
  · exact avoidable_of_noHit br23c7_23_13

theorem br23c7_13_20 : noHit 5 (fil 20 (fil 13 L23c7)) = true := by decide +kernel
theorem br23c7_13_9 : noHit 5 (fil 9 (fil 13 L23c7)) = true := by decide +kernel
theorem br23c7_13_11 : noHit 5 (fil 11 (fil 13 L23c7)) = true := by decide +kernel
theorem br23c7_13_19 : noHit 5 (fil 19 (fil 13 L23c7)) = true := by decide +kernel
theorem br23c7_13_17 : noHit 5 (fil 17 (fil 13 L23c7)) = true := by decide +kernel
theorem br23c7_13_18 : noHit 5 (fil 18 (fil 13 L23c7)) = true := by decide +kernel
theorem br23c7_13_23 : noHit 5 (fil 23 (fil 13 L23c7)) = true := by decide +kernel

theorem av23c7_13 : Avoidable (fil 13 L23c7) 6 := by
  refine avoid_split (c := [20, 9, 11, 19, 17, 18, 23]) (by decide +kernel) (fun y hy => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact avoidable_of_noHit br23c7_13_20
  · exact avoidable_of_noHit br23c7_13_9
  · exact avoidable_of_noHit br23c7_13_11
  · exact avoidable_of_noHit br23c7_13_19
  · exact avoidable_of_noHit br23c7_13_17
  · exact avoidable_of_noHit br23c7_13_18
  · exact avoidable_of_noHit br23c7_13_23

theorem br23c7_22_20 : noHit 5 (fil 20 (fil 22 L23c7)) = true := by decide +kernel
theorem br23c7_22_9 : noHit 5 (fil 9 (fil 22 L23c7)) = true := by decide +kernel
theorem br23c7_22_11 : noHit 5 (fil 11 (fil 22 L23c7)) = true := by decide +kernel
theorem br23c7_22_19 : noHit 5 (fil 19 (fil 22 L23c7)) = true := by decide +kernel
theorem br23c7_22_17 : noHit 5 (fil 17 (fil 22 L23c7)) = true := by decide +kernel
theorem br23c7_22_18 : noHit 5 (fil 18 (fil 22 L23c7)) = true := by decide +kernel
theorem br23c7_22_23 : noHit 5 (fil 23 (fil 22 L23c7)) = true := by decide +kernel

theorem av23c7_22 : Avoidable (fil 22 L23c7) 6 := by
  refine avoid_split (c := [20, 9, 11, 19, 17, 18, 23]) (by decide +kernel) (fun y hy => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact avoidable_of_noHit br23c7_22_20
  · exact avoidable_of_noHit br23c7_22_9
  · exact avoidable_of_noHit br23c7_22_11
  · exact avoidable_of_noHit br23c7_22_19
  · exact avoidable_of_noHit br23c7_22_17
  · exact avoidable_of_noHit br23c7_22_18
  · exact avoidable_of_noHit br23c7_22_23

theorem br23c7_15_20 : noHit 5 (fil 20 (fil 15 L23c7)) = true := by decide +kernel
theorem br23c7_15_9 : noHit 5 (fil 9 (fil 15 L23c7)) = true := by decide +kernel
theorem br23c7_15_11 : noHit 5 (fil 11 (fil 15 L23c7)) = true := by decide +kernel
theorem br23c7_15_19 : noHit 5 (fil 19 (fil 15 L23c7)) = true := by decide +kernel
theorem br23c7_15_17 : noHit 5 (fil 17 (fil 15 L23c7)) = true := by decide +kernel
theorem br23c7_15_18 : noHit 5 (fil 18 (fil 15 L23c7)) = true := by decide +kernel
theorem br23c7_15_23 : noHit 5 (fil 23 (fil 15 L23c7)) = true := by decide +kernel

theorem av23c7_15 : Avoidable (fil 15 L23c7) 6 := by
  refine avoid_split (c := [20, 9, 11, 19, 17, 18, 23]) (by decide +kernel) (fun y hy => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact avoidable_of_noHit br23c7_15_20
  · exact avoidable_of_noHit br23c7_15_9
  · exact avoidable_of_noHit br23c7_15_11
  · exact avoidable_of_noHit br23c7_15_19
  · exact avoidable_of_noHit br23c7_15_17
  · exact avoidable_of_noHit br23c7_15_18
  · exact avoidable_of_noHit br23c7_15_23

theorem br23c7_16_20 : noHit 5 (fil 20 (fil 16 L23c7)) = true := by decide +kernel
theorem br23c7_16_9 : noHit 5 (fil 9 (fil 16 L23c7)) = true := by decide +kernel
theorem br23c7_16_11 : noHit 5 (fil 11 (fil 16 L23c7)) = true := by decide +kernel
theorem br23c7_16_19 : noHit 5 (fil 19 (fil 16 L23c7)) = true := by decide +kernel
theorem br23c7_16_17 : noHit 5 (fil 17 (fil 16 L23c7)) = true := by decide +kernel
theorem br23c7_16_18 : noHit 5 (fil 18 (fil 16 L23c7)) = true := by decide +kernel
theorem br23c7_16_23 : noHit 5 (fil 23 (fil 16 L23c7)) = true := by decide +kernel

theorem av23c7_16 : Avoidable (fil 16 L23c7) 6 := by
  refine avoid_split (c := [20, 9, 11, 19, 17, 18, 23]) (by decide +kernel) (fun y hy => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact avoidable_of_noHit br23c7_16_20
  · exact avoidable_of_noHit br23c7_16_9
  · exact avoidable_of_noHit br23c7_16_11
  · exact avoidable_of_noHit br23c7_16_19
  · exact avoidable_of_noHit br23c7_16_17
  · exact avoidable_of_noHit br23c7_16_18
  · exact avoidable_of_noHit br23c7_16_23

theorem br23c7_19_12 : noHit 5 (fil 12 (fil 19 L23c7)) = true := by decide +kernel
theorem br23c7_19_17 : noHit 5 (fil 17 (fil 19 L23c7)) = true := by decide +kernel
theorem br23c7_19_10 : noHit 5 (fil 10 (fil 19 L23c7)) = true := by decide +kernel
theorem br23c7_19_21 : noHit 5 (fil 21 (fil 19 L23c7)) = true := by decide +kernel
theorem br23c7_19_22 : noHit 5 (fil 22 (fil 19 L23c7)) = true := by decide +kernel
theorem br23c7_19_9 : noHit 5 (fil 9 (fil 19 L23c7)) = true := by decide +kernel
theorem br23c7_19_13 : noHit 5 (fil 13 (fil 19 L23c7)) = true := by decide +kernel

theorem av23c7_19 : Avoidable (fil 19 L23c7) 6 := by
  refine avoid_split (c := [12, 17, 10, 21, 22, 9, 13]) (by decide +kernel) (fun y hy => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact avoidable_of_noHit br23c7_19_12
  · exact avoidable_of_noHit br23c7_19_17
  · exact avoidable_of_noHit br23c7_19_10
  · exact avoidable_of_noHit br23c7_19_21
  · exact avoidable_of_noHit br23c7_19_22
  · exact avoidable_of_noHit br23c7_19_9
  · exact avoidable_of_noHit br23c7_19_13

theorem av23c7 : Avoidable L23c7 7 := by
  refine avoid_split (c := [8, 23, 13, 22, 15, 16, 19]) (by decide +kernel) (fun x hx => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact av23c7_8
  · exact av23c7_23
  · exact av23c7_13
  · exact av23c7_22
  · exact av23c7_15
  · exact av23c7_16
  · exact av23c7_19

theorem cycle23c7 (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 23) (hc : f 23 < A.card) :
    HasCycle A 7 :=
  cycle_of_avoidable (by norm_num) cycOk23c7 av23c7 A hA hc

end Erdos883
