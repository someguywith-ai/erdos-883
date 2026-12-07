import Erdos883.CnCheck2
import Erdos883.CnCerts.N0595
open Erdos883 Erdos883.Cn
theorem hv : validB 595 N0595.C.uL N0595.C.tL = true := validB_of_validB2 (by decide +kernel)
