import Erdos883.CnP2Certs.B100001D

/-! Chunk checks 5 of the base `B100001` (agent L13, scripts/cnp2_gen.c). -/

set_option maxRecDepth 100000

namespace Erdos883.CnP2.B100001

open Erdos883.Cn Erdos883.CnP Erdos883.CnP2

theorem cU20 : chunkOK 100001 pU QU 20000 1000 PU20 AU20 AU21 = true := by decide +kernel
theorem cU21 : chunkOK 100001 pU QU 21000 1000 PU21 AU21 AU22 = true := by decide +kernel
theorem cU22 : chunkOK 100001 pU QU 22000 1000 PU22 AU22 AU23 = true := by decide +kernel
theorem cU23 : chunkOK 100001 pU QU 23000 1000 PU23 AU23 AU24 = true := by decide +kernel
end Erdos883.CnP2.B100001
