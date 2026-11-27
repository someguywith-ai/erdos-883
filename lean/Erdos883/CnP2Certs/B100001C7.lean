import Erdos883.CnP2Certs.B100001D

/-! Chunk checks 7 of the base `B100001` (agent L13, scripts/cnp2_gen.c). -/

set_option maxRecDepth 100000

namespace Erdos883.CnP2.B100001

open Erdos883.Cn Erdos883.CnP Erdos883.CnP2

theorem cU28 : chunkOK 100001 pU QU 28000 1000 PU28 AU28 AU29 = true := by decide +kernel
theorem cU29 : chunkOK 100001 pU QU 29000 1000 PU29 AU29 AU30 = true := by decide +kernel
theorem cU30 : chunkOK 100001 pU QU 30000 1000 PU30 AU30 AU31 = true := by decide +kernel
theorem cU31 : chunkOK 100001 pU QU 31000 1000 PU31 AU31 AU32 = true := by decide +kernel
end Erdos883.CnP2.B100001
