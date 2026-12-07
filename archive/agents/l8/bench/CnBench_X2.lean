import Erdos883.CnBench4
open Erdos883 Erdos883.Cn
def leaf3 (n N ev tt eu nu et m D0 D1 r0 r1 sh j : ℕ) : Bool :=
  let NT := (n + 3) / 6
  let k0 := D0 + r0 + 1
  let D1' := min D1 (N - 1 - r0)
  let r1' := min r1 NT
  let t := m + 1 - j
  let NE := n / 2 - n / 6
  let NEV := n / 2
  if sh = 0 then
      Nat.ble 0 (loopH (lam2 NE NEV NT D1' (r1' + t) t ev tt eu et (fun i => Nat.blt i t)
        (bmTU2 NT r1' k0 j t (NT - 1 - r1' - tg tt (k0 - 1)))) (m + 1) m m 0)
  else
      Nat.ble 0 (loopH (lam2 NE NEV NT D1' (r1' + t) (Assembly.uuE t) ev tt eu et
        (fun i => and (not (Nat.beq i 0)) (Nat.ble i t))
        (bmUU2 NT r1' k0 j t (k0 - 2 - tg nu (k0 - 1)))) (m + 1) m m 0)
theorem x : runG (fun D0 D1 r0 r1 sh j => leaf3 595 N0595.C.uL.length N0595.ev N0595.tt N0595.eu N0595.nu N0595.et 99 D0 D1 r0 r1 sh j) = true := by decide +kernel
