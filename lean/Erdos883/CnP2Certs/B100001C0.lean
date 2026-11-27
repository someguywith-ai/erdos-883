import Erdos883.CnP2Certs.B100001D

/-! Chunk checks 0 of the base `B100001` (agent L13, scripts/cnp2_gen.c). -/

set_option maxRecDepth 100000

namespace Erdos883.CnP2.B100001

open Erdos883.Cn Erdos883.CnP Erdos883.CnP2

theorem cU0 : chunkOK 100001 pU QU 0 1000 PU0 0 AU1 = true := by decide +kernel
theorem cU1 : chunkOK 100001 pU QU 1000 1000 PU1 AU1 AU2 = true := by decide +kernel
theorem cU2 : chunkOK 100001 pU QU 2000 1000 PU2 AU2 AU3 = true := by decide +kernel
theorem cU3 : chunkOK 100001 pU QU 3000 1000 PU3 AU3 AU4 = true := by decide +kernel
end Erdos883.CnP2.B100001
