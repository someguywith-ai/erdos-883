import Erdos883.CnBench4
open Erdos883 Erdos883.Cn
def leafE (n N ev tt eu nu et m D0 D1 r0 r1 sh j : ℕ) : Bool :=
  let NT := (n + 3) / 6
  let k0 := D0 + r0 + 1
  let r1' := min r1 NT
  let t := m + 1 - j
  Nat.ble 0 (loopH (fun d => bmTU2 NT r1' k0 j t 7 d) (m + 1) m m 0)
theorem x : runG (fun D0 D1 r0 r1 sh j => leafE 595 N0595.C.uL.length N0595.ev N0595.tt N0595.eu N0595.nu N0595.et 99 D0 D1 r0 r1 sh j) = true := by decide +kernel
