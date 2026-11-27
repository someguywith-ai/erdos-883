import Erdos883.CnP2Certs.B100001D

/-! Chunk checks 6 of the base `B100001` (agent L13, scripts/cnp2_gen.c). -/

set_option maxRecDepth 100000

namespace Erdos883.CnP2.B100001

open Erdos883.Cn Erdos883.CnP Erdos883.CnP2

theorem cU24 : chunkOK 100001 pU QU 24000 1000 PU24 AU24 AU25 = true := by decide +kernel
theorem cU25 : chunkOK 100001 pU QU 25000 1000 PU25 AU25 AU26 = true := by decide +kernel
theorem cU26 : chunkOK 100001 pU QU 26000 1000 PU26 AU26 AU27 = true := by decide +kernel
theorem cU27 : chunkOK 100001 pU QU 27000 1000 PU27 AU27 AU28 = true := by decide +kernel
end Erdos883.CnP2.B100001
