import Erdos883.MidBox
def fsi (n : ℕ) : ℤ := ((List.range n).map (fun i => ((i : ℤ) * 3 + 1) * ((i:ℤ) + 5) * 20 - 3 * 18446744073709551616)).foldl (· + ·) 0
set_option maxRecDepth 100000
theorem a1 : decide ((-10000000000000000000000000:ℤ) ≤ fsi 10000) = true := by decide +kernel
def fsn (n : ℕ) : ℕ := ((List.range n).map (fun i => (i * 3 + 1) * (i + 5) * 20 - 3 * 18446744073709551616)).foldl (· + ·) 0
theorem a2 : decide (0 ≤ fsn 10000) = true := by decide +kernel
