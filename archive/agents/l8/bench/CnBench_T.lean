import Erdos883.CnCerts.N0595
open Erdos883 Erdos883.Cn
theorem b1 : checkSufB (cntNC (lEv 595)) (tget N0595.C.ev) N0595.C.uL 0 = true := by decide +kernel
theorem b2 : checkSufB (cntNC (lT 595)) (tget N0595.C.tt) N0595.C.uL 0 = true := by decide +kernel
theorem b3 : checkSufB (cntNC (lE 595)) (tget N0595.C.eu) N0595.C.uL 0 = true := by decide +kernel
theorem b4 : checkSufB (ncL 595) (tget N0595.C.nu) N0595.C.uL 0 = true := by decide +kernel
theorem b5 : checkSufB (cntNC (lE 595)) (tget N0595.C.et) N0595.C.tL 0 = true := by decide +kernel
theorem bv : validB 595 N0595.C.uL N0595.C.tL = true := by decide +kernel
