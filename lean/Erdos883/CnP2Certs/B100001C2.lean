import Erdos883.CnP2Certs.B100001D

/-! Chunk checks 2 of the base `B100001` (agent L13, scripts/cnp2_gen.c). -/

set_option maxRecDepth 100000

namespace Erdos883.CnP2.B100001

open Erdos883.Cn Erdos883.CnP Erdos883.CnP2

theorem cU8 : chunkOK 100001 pU QU 8000 1000 PU8 AU8 AU9 = true := by decide +kernel
theorem cU9 : chunkOK 100001 pU QU 9000 1000 PU9 AU9 AU10 = true := by decide +kernel
theorem cU10 : chunkOK 100001 pU QU 10000 1000 PU10 AU10 AU11 = true := by decide +kernel
theorem cU11 : chunkOK 100001 pU QU 11000 1000 PU11 AU11 AU12 = true := by decide +kernel
end Erdos883.CnP2.B100001
