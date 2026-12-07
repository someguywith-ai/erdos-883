import Erdos883.CnCheck2
import Erdos883.CnCerts.N0595
open Erdos883 Erdos883.Cn
theorem hv : validB 595 N0595.C.uL N0595.C.tL = true := validB_of_validB2 (by decide +kernel)
theorem h1 : checkSufB (cntNC (lEv 595)) (tget N0595.C.ev) N0595.C.uL 0 = true := h1_of (by decide +kernel)
theorem h2 : checkSufB (cntNC (lT 595)) (tget N0595.C.tt) N0595.C.uL 0 = true := h2_of (by decide +kernel)
theorem h3 : checkSufB (cntNC (lE 595)) (tget N0595.C.eu) N0595.C.uL 0 = true := h3_of (by decide +kernel)
theorem h4 : checkSufB (ncL 595) (tget N0595.C.nu) N0595.C.uL 0 = true := h4_of hv (by decide +kernel)
theorem h5 : checkSufB (cntNC (lE 595)) (tget N0595.C.et) N0595.C.tL 0 = true := h5_of (by decide +kernel)
