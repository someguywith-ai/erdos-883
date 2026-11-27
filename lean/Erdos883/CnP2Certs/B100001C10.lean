import Erdos883.CnP2Certs.B100001D

/-! Chunk checks 10 of the base `B100001` (agent L13, scripts/cnp2_gen.c). -/

set_option maxRecDepth 100000

namespace Erdos883.CnP2.B100001

open Erdos883.Cn Erdos883.CnP Erdos883.CnP2

theorem cT6 : chunkOK 100001 pT QT 6000 1000 PT6 AT6 AT7 = true := by decide +kernel
theorem cT7 : chunkOK 100001 pT QT 7000 1000 PT7 AT7 AT8 = true := by decide +kernel
theorem cT8 : chunkOK 100001 pT QT 8000 1000 PT8 AT8 AT9 = true := by decide +kernel
theorem cT9 : chunkOK 100001 pT QT 9000 1000 PT9 AT9 AT10 = true := by decide +kernel
end Erdos883.CnP2.B100001
