import Erdos883.CnBench4
open Erdos883 Erdos883.Cn
set_option linter.unusedVariables false
noncomputable def loopR (lam : ℕ → ℕ) (b m : ℕ) (k : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun acc => acc)
    (fun k ih acc => ih (Nat.add acc (Nat.pow b (cond (Nat.ble (lam k) m) (lam k) m)))) k
noncomputable def leafE (n N ev tt eu nu et m D0 D1 r0 r1 sh j : ℕ) : Bool :=
  Nat.ble 0 (loopR (fun d => Nat.add d j) (m + 1) m m 0)
theorem x : runG (fun D0 D1 r0 r1 sh j => leafE 595 N0595.C.uL.length N0595.ev N0595.tt N0595.eu N0595.nu N0595.et 99 D0 D1 r0 r1 sh j) = true := by decide +kernel
