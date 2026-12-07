import Erdos883.CnBench2
open Erdos883 Erdos883.Cn Assembly

def ilIdx2 (L k : ℕ) : ℕ := cond (Nat.beq (Nat.mod k 2) 0) (Nat.sub (Nat.sub L 1) (Nat.div k 2)) (Nat.div k 2)
def bmTU2 (NT r1 k0 j t X : ℕ) (i : ℕ) : ℕ :=
  cond (Nat.blt i t) (cond (Nat.beq i 0) X (Nat.add (Nat.sub (Nat.sub NT r1) t) (ilIdx2 (Nat.sub t 1) (Nat.sub i 1))))
   (Nat.add (Nat.sub k0 j) (ilIdx2 j (Nat.sub (Nat.sub j 1) (Nat.sub i t))))
def xsM2 (k0 j q : ℕ) : ℕ := cond (Nat.blt q (Nat.sub j 2)) (Nat.add (Nat.sub k0 j) q) (Nat.sub k0 1)
def bmUU2 (NT r1 k0 j t Y : ℕ) (i : ℕ) : ℕ :=
  cond (Nat.beq i 0) Y (cond (Nat.ble i t) (Nat.add (Nat.sub (Nat.sub NT r1) t) (ilIdx2 t (Nat.sub i 1)))
  (xsM2 k0 j (ilIdx2 (Nat.sub j 1) (Nat.sub (Nat.sub j 2) (Nat.sub (Nat.sub i 1) t)))))

def sumR (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k + 1, acc => sumR f k (Nat.add acc (f k))

def leafB2 (n N : ℕ) (tb : Tabs) (m D0 D1 r0 r1 sh j : ℕ) : Bool :=
  let NT := (n + 3) / 6
  let k0 := D0 + r0 + 1
  let r1' := min r1 NT
  let t := m + 1 - j
  if sh = 0 then
      Nat.ble 0 (sumR (fun d => (bmTU2 NT r1' k0 j t (NT - 1 - r1' - tb.tt (k0 - 1)) d)) m 0)
  else
      Nat.ble 0 (sumR (fun d => (bmUU2 NT r1' k0 j t (k0 - 2 - tb.nu (k0 - 1)) d)) m 0)
def leafB3 (n N : ℕ) (tb : Tabs) (m D0 D1 r0 r1 sh j : ℕ) : Bool :=
  let NT := (n + 3) / 6
  let k0 := D0 + r0 + 1
  let r1' := min r1 NT
  let t := m + 1 - j
  if sh = 0 then
      Nat.ble 0 (((List.range m).map (fun d => (bmTU2 NT r1' k0 j t (NT - 1 - r1' - tb.tt (k0 - 1)) d))).sum)
  else
      Nat.ble 0 (((List.range m).map (fun d => (bmUU2 NT r1' k0 j t (k0 - 2 - tb.nu (k0 - 1)) d))).sum)
