import Erdos883.TreeCert4d
import Erdos883.CnTop

/-!
# C(n), agent L6: stepping `MainConjectureUpTo` with L7's lift lemmas

* `upTo_succ_nonunit`: `2 ∣ N+1` or `3 ∣ N+1`, no new `m`: free (`lift_nonunit`).
* `upTo_succ_top`: `6 ∣ N+1`: lift for the old `m`, a certificate for the new top `m`.
* `upTo_succ_prime`: `N+1` prime `≥ 5`: free (`lift_prime`).
-/

namespace Erdos883
namespace Cn

theorem upTo_succ_nonunit {N : ℕ} (h : MainConjectureUpTo N)
    (h6 : (N + 1) % 2 = 0 ∨ (N + 1) % 3 = 0) (hq : (N + 1) / 6 = N / 6) :
    MainConjectureUpTo (N + 1) := by
  intro n hn A hA hc m hm1 hm2
  rcases Nat.lt_or_ge n (N + 1) with h' | h'
  · exact h n (by omega) A hA hc m hm1 hm2
  · have : n = N + 1 := by omega
    subst this
    exact lift_nonunit h6 (fun B hB hcB => h N le_rfl B hB hcB m hm1 (by omega)) A hA hc

theorem upTo_succ_top {N : ℕ} (h : MainConjectureUpTo N)
    (h6 : (N + 1) % 6 = 0)
    (htop : ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 (N + 1) → f (N + 1) < A.card →
      HasCycle A (2 * ((N + 1) / 6) + 1)) :
    MainConjectureUpTo (N + 1) := by
  intro n hn A hA hc m hm1 hm2
  rcases Nat.lt_or_ge n (N + 1) with h' | h'
  · exact h n (by omega) A hA hc m hm1 hm2
  · have : n = N + 1 := by omega
    subst this
    by_cases hm : m ≤ N / 6
    · exact lift_nonunit (by omega) (fun B hB hcB => h N le_rfl B hB hcB m hm1 hm) A hA hc
    · have : m = (N + 1) / 6 := by omega
      subst this; exact htop A hA hc

theorem upTo_succ_prime {N : ℕ} (h : MainConjectureUpTo N) (hN : 1 ≤ N)
    (h2 : (N + 1) % 2 = 1) (h3 : (N + 1) % 3 ≠ 0)
    (hp : (List.range (N + 1)).all (fun a => Nat.beq a 0 || Nat.beq (Nat.gcd a (N + 1)) 1) = true) :
    MainConjectureUpTo (N + 1) := by
  intro n hn A hA hc m hm1 hm2
  rcases Nat.lt_or_ge n (N + 1) with h' | h'
  · exact h n (by omega) A hA hc m hm1 hm2
  · have : n = N + 1 := by omega
    subst this
    exact lift_prime hN (by omega) h2 h3 hp
      (fun B hB hcB => h N le_rfl B hB hcB m hm1 (by omega)) A hA hc

end Cn
end Erdos883
