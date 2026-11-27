import Erdos883.CnBench2
import Erdos883.CnCheck2
open Erdos883 Erdos883.Cn Assembly

def lamG (NE NEV NT D1 pen tE ev tt eu et : ℕ) (t0 : Bool) (i0 : ℕ) (t1 : Bool) (i1 : ℕ) (d : ℕ) : ℕ :=
  cond (Nat.blt d tE)
    (Nat.sub (Nat.sub (Nat.sub NE D1) (hE2 et eu t0 i0)) (hE2 et eu t1 i1))
    (cond (and (not t0) (not t1))
      (Nat.add (Nat.sub (Nat.sub (Nat.sub NEV D1) (tg ev i0)) (tg ev i1))
        (Nat.sub (Nat.sub (Nat.sub NT pen) (tg tt i0)) (tg tt i1))) 0)

def loopC (G : Bool → ℕ → Bool → ℕ → ℕ → ℕ) (isT : ℕ → Bool) (idx : ℕ → ℕ) (b m : ℕ) :
    ℕ → ℕ → Bool → ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | c + 1, d, t0, i0, acc =>
    loopC G isT idx b m c (Nat.succ d) (isT (Nat.succ d)) (idx (Nat.succ d))
      (Nat.add acc (Nat.pow b (Nat.min (G t0 i0 (isT (Nat.succ d)) (idx (Nat.succ d)) d) m)))

def leafC (n N ev tt eu nu et m D0 D1 r0 r1 sh j : ℕ) : Bool :=
  let NT := (n + 3) / 6
  let k0 := D0 + r0 + 1
  let D1' := min D1 (N - 1 - r0)
  let r1' := min r1 NT
  let t := m + 1 - j
  if sh = 0 then
    decide (1 ≤ j ∧ j ≤ m ∧ j ≤ k0 ∧ t + r1' ≤ NT ∧ 1 + r1' + tget tt (k0 - 1) ≤ NT) &&
      goV2 (m + 1) m 0 0 (loopC (lamG (n / 2 - n / 6) (n / 2) NT D1' (r1' + t) t ev tt eu et)
        (fun i => Nat.blt i t) (bmTU2 NT r1' k0 j t (NT - 1 - r1' - tg tt (k0 - 1))) (m + 1) m m 0
        (Nat.blt 0 t) (bmTU2 NT r1' k0 j t (NT - 1 - r1' - tg tt (k0 - 1)) 0) 0)
  else
    decide (2 ≤ j ∧ j ≤ m + 1 ∧ j ≤ k0 ∧ t + r1' ≤ NT ∧ 2 + tget nu (k0 - 1) ≤ k0) &&
      goV2 (m + 1) m 0 0 (loopC (lamG (n / 2 - n / 6) (n / 2) NT D1' (r1' + t) (uuE t) ev tt eu et)
        (isTUU t) (bmUU2 NT r1' k0 j t (k0 - 2 - tg nu (k0 - 1))) (m + 1) m m 0
        (isTUU t 0) (bmUU2 NT r1' k0 j t (k0 - 2 - tg nu (k0 - 1)) 0) 0)
