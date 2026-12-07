import Erdos883.CnBench3
open Erdos883 Erdos883.Cn Assembly

def tg (T i : ℕ) : ℕ := Nat.land (Nat.shiftRight T (Nat.mul 16 i)) 65535

def hE2 (et eu : ℕ) (isT : Bool) (a : ℕ) : ℕ := cond isT (tg et a) (tg eu a)

/-- descriptor generic: isT, idx functions -/
def lam2 (NE NEV NT D1 pen tE ev tt eu et : ℕ) (isT : ℕ → Bool) (idx : ℕ → ℕ) (d : ℕ) : ℕ :=
  cond (Nat.blt d tE)
    (Nat.sub (Nat.sub (Nat.sub NE D1) (hE2 et eu (isT d) (idx d))) (hE2 et eu (isT (Nat.succ d)) (idx (Nat.succ d))))
    (cond (and (not (isT d)) (not (isT (Nat.succ d))))
      (Nat.add (Nat.sub (Nat.sub (Nat.sub NEV D1) (tg ev (idx d))) (tg ev (idx (Nat.succ d))))
        (Nat.sub (Nat.sub (Nat.sub NT pen) (tg tt (idx d))) (tg tt (idx (Nat.succ d))))) 0)

def loopH (lam : ℕ → ℕ) (b m : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k + 1, acc => loopH lam b m k (Nat.add acc (Nat.pow b (cond (Nat.ble (lam k) m) (lam k) m)))

def goV2 (b : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | f + 1, k, acc, H => and (Nat.ble (Nat.add acc (Nat.mod H b)) k) (goV2 b f (Nat.succ k) (Nat.add acc (Nat.mod H b)) (Nat.div H b))

def leaf2 (n N ev tt eu nu et m D0 D1 r0 r1 sh j : ℕ) : Bool :=
  let NT := (n + 3) / 6
  let k0 := D0 + r0 + 1
  let D1' := min D1 (N - 1 - r0)
  let r1' := min r1 NT
  let t := m + 1 - j
  let NE := n / 2 - n / 6
  let NEV := n / 2
  if sh = 0 then
    decide (1 ≤ j ∧ j ≤ m ∧ j ≤ k0 ∧ t + r1' ≤ NT ∧ 1 + r1' + tg tt (k0 - 1) ≤ NT) &&
      goV2 (m + 1) m 0 0 (loopH (lam2 NE NEV NT D1' (r1' + t) t ev tt eu et (fun i => Nat.blt i t)
        (bmTU2 NT r1' k0 j t (NT - 1 - r1' - tg tt (k0 - 1)))) (m + 1) m m 0)
  else
    decide (2 ≤ j ∧ j ≤ m + 1 ∧ j ≤ k0 ∧ t + r1' ≤ NT ∧ 2 + tg nu (k0 - 1) ≤ k0) &&
      goV2 (m + 1) m 0 0 (loopH (lam2 NE NEV NT D1' (r1' + t) (uuE t) ev tt eu et
        (fun i => and (not (Nat.beq i 0)) (Nat.ble i t))
        (bmUU2 NT r1' k0 j t (k0 - 2 - tg nu (k0 - 1)))) (m + 1) m m 0)
