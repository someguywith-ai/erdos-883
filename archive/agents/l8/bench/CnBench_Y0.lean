import Erdos883.CnCheck2
import Erdos883.CnCerts.N0595
open Erdos883 Erdos883.Cn
theorem x : chkM 595 N0595.C 99 = true := by decide +kernel
