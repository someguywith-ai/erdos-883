import Erdos883.CnP2Certs.B100001D

/-! Chunk checks 12 of the base `B100001` (agent L13, scripts/cnp2_gen.c). -/

set_option maxRecDepth 100000

namespace Erdos883.CnP2.B100001

open Erdos883.Cn Erdos883.CnP Erdos883.CnP2

theorem cT14 : chunkOK 100001 pT QT 14000 1000 PT14 AT14 AT15 = true := by decide +kernel
theorem cT15 : chunkOK 100001 pT QT 15000 1000 PT15 AT15 AT16 = true := by decide +kernel
theorem cT16 : chunkOK 100001 pT QT 16000 667 PT16 AT16 AT17 = true := by decide +kernel
end Erdos883.CnP2.B100001
