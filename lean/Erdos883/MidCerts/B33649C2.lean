import Erdos883.MidCerts.B33649D

/-! Chunk checks 2 of the base `B33649` (agent L13, scripts/cnp2_gen.c). -/

set_option maxRecDepth 100000

namespace Erdos883.MidCerts.B33649

open Erdos883.Cn Erdos883.CnP Erdos883.CnP2

theorem cT4 : chunkOK 33649 pT QT 4000 1000 PT4 AT4 AT5 = true := by decide +kernel
theorem cT5 : chunkOK 33649 pT QT 5000 608 PT5 AT5 AT6 = true := by decide +kernel
end Erdos883.MidCerts.B33649
