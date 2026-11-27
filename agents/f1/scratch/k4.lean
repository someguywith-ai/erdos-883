import Erdos883.MidBox
def fsq (n : ℕ) : ℚ := ((List.range n).map (fun i => ((i : ℚ) * 3 + 1) / 4294967296 * ((i:ℚ) + 5) / 4294967296 - 3/20)).foldl (· + ·) 0
set_option maxRecDepth 100000
theorem a1 : decide ((0:ℚ) ≤ fsq 10000) = true := by decide +kernel
