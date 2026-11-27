import Erdos883.CnP2Certs.B100001D

/-! Chunk checks 11 of the base `B100001` (agent L13, scripts/cnp2_gen.c). -/

set_option maxRecDepth 100000

namespace Erdos883.CnP2.B100001

open Erdos883.Cn Erdos883.CnP Erdos883.CnP2

theorem cT10 : chunkOK 100001 pT QT 10000 1000 PT10 AT10 AT11 = true := by decide +kernel
theorem cT11 : chunkOK 100001 pT QT 11000 1000 PT11 AT11 AT12 = true := by decide +kernel
theorem cT12 : chunkOK 100001 pT QT 12000 1000 PT12 AT12 AT13 = true := by decide +kernel
theorem cT13 : chunkOK 100001 pT QT 13000 1000 PT13 AT13 AT14 = true := by decide +kernel
end Erdos883.CnP2.B100001
