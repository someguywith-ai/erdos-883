import Erdos883.TreeCert4c

/-!
# Chunked check of the predecessor masks (agent L7)

`predOk6B n PM` checks all `x ≤ n` in one kernel evaluation, which needs about 4 GB for `n ≥ 78`.
`predOk6_of_chunks` assembles it from checks of the ranges `[0,a)`, `[a,b)`, `[b,n]`.
-/

namespace Erdos883

def predChunk6 (n PM lo cnt : ℕ) : Bool :=
  (List.range' lo cnt).all (fun x => (bitsL 128 (smask PM x)).all (fun y => Nat.beq y x ||
    (Nat.ble 2 x && Nat.ble 1 y && Nat.ble y n && domB n y x && Nat.blt (psi n y) (psi n x))))

theorem predOk6_of_chunks {n PM a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n + 1)
    (h1 : predChunk6 n PM 0 a = true) (h2 : predChunk6 n PM a (b - a) = true)
    (h3 : predChunk6 n PM b (n + 1 - b) = true) : predOk6B n PM = true := by
  unfold predOk6B
  unfold predChunk6 at h1 h2 h3
  rw [List.range_eq_range', show n + 1 = a + ((b - a) + (n + 1 - b)) by omega,
    ← List.range'_append, ← List.range'_append, List.all_append, List.all_append, h1,
    show 0 + 1 * a = a by omega, h2, show a + 1 * (b - a) = b by omega, h3]
  rfl

end Erdos883
