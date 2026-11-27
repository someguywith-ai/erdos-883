import Erdos883.MidCerts.B81578D

/-! Chunk checks 5 of the base `B81578` (agent L13, scripts/cnp2_gen.c). -/

set_option maxRecDepth 100000

namespace Erdos883.MidCerts.B81578

open Erdos883.Cn Erdos883.CnP Erdos883.CnP2

theorem cT12 : chunkOK 81578 pT QT 12000 1000 PT12 AT12 AT13 = true := by decide +kernel
theorem cT13 : chunkOK 81578 pT QT 13000 596 PT13 AT13 AT14 = true := by decide +kernel
end Erdos883.MidCerts.B81578
