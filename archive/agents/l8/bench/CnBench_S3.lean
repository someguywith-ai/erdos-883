import Erdos883.CnCheck3
import Erdos883.CnCerts.N0595
open Erdos883 Erdos883.Cn
theorem x : chkM3 595 N0595.C 99 = true := by decide +kernel
