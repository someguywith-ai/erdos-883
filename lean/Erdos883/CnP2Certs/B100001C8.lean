import Erdos883.CnP2Certs.B100001D

/-! Chunk checks 8 of the base `B100001` (agent L13, scripts/cnp2_gen.c). -/

set_option maxRecDepth 100000

namespace Erdos883.CnP2.B100001

open Erdos883.Cn Erdos883.CnP Erdos883.CnP2

theorem cU32 : chunkOK 100001 pU QU 32000 1000 PU32 AU32 AU33 = true := by decide +kernel
theorem cU33 : chunkOK 100001 pU QU 33000 334 PU33 AU33 AU34 = true := by decide +kernel
theorem cT0 : chunkOK 100001 pT QT 0 1000 PT0 0 AT1 = true := by decide +kernel
theorem cT1 : chunkOK 100001 pT QT 1000 1000 PT1 AT1 AT2 = true := by decide +kernel
end Erdos883.CnP2.B100001
