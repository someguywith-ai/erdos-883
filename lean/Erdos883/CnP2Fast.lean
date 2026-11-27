import Erdos883.CnPRho

/-!
# Mode P, agent L13: a fast threshold read

`qv Q i = Q / 2^(40 i) % 2^40` makes the kernel compute `2^(40 i)` and a big division on every
read: with the 33,334-entry table of `[1, 10^5]` that is about 6.5 ms (and much kernel cache) per
read. `qvS` reads the same entry with `Nat.shiftRight` (a GMP shift): about 0.05 ms.
`qvS_eq` lets a leaf checker evaluate `qvS` and keep soundness proofs stated with `qv`.
-/

namespace Erdos883
namespace CnP2

def qvS (Q i : ℕ) : ℕ := Nat.mod (Nat.shiftRight Q (Nat.mul 40 i)) 1099511627776

theorem qvS_eq (Q i : ℕ) : qvS Q i = CnP.qv Q i := by
  unfold qvS CnP.qv
  show (Q >>> (40 * i)) % 1099511627776 = Q / 2 ^ (40 * i) % 2 ^ 40
  rw [Nat.shiftRight_eq_div_pow]
  norm_num

end CnP2
end Erdos883
