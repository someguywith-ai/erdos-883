import Erdos883.CnP2Certs.B100001D

/-! Chunk checks 4 of the base `B100001` (agent L13, scripts/cnp2_gen.c). -/

set_option maxRecDepth 100000

namespace Erdos883.CnP2.B100001

open Erdos883.Cn Erdos883.CnP Erdos883.CnP2

theorem cU16 : chunkOK 100001 pU QU 16000 1000 PU16 AU16 AU17 = true := by decide +kernel
theorem cU17 : chunkOK 100001 pU QU 17000 1000 PU17 AU17 AU18 = true := by decide +kernel
theorem cU18 : chunkOK 100001 pU QU 18000 1000 PU18 AU18 AU19 = true := by decide +kernel
theorem cU19 : chunkOK 100001 pU QU 19000 1000 PU19 AU19 AU20 = true := by decide +kernel
end Erdos883.CnP2.B100001
