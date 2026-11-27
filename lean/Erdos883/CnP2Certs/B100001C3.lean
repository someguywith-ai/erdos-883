import Erdos883.CnP2Certs.B100001D

/-! Chunk checks 3 of the base `B100001` (agent L13, scripts/cnp2_gen.c). -/

set_option maxRecDepth 100000

namespace Erdos883.CnP2.B100001

open Erdos883.Cn Erdos883.CnP Erdos883.CnP2

theorem cU12 : chunkOK 100001 pU QU 12000 1000 PU12 AU12 AU13 = true := by decide +kernel
theorem cU13 : chunkOK 100001 pU QU 13000 1000 PU13 AU13 AU14 = true := by decide +kernel
theorem cU14 : chunkOK 100001 pU QU 14000 1000 PU14 AU14 AU15 = true := by decide +kernel
theorem cU15 : chunkOK 100001 pU QU 15000 1000 PU15 AU15 AU16 = true := by decide +kernel
end Erdos883.CnP2.B100001
