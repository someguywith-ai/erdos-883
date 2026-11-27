import Erdos883.CnP2Certs.B100001D

/-! Chunk checks 1 of the base `B100001` (agent L13, scripts/cnp2_gen.c). -/

set_option maxRecDepth 100000

namespace Erdos883.CnP2.B100001

open Erdos883.Cn Erdos883.CnP Erdos883.CnP2

theorem cU4 : chunkOK 100001 pU QU 4000 1000 PU4 AU4 AU5 = true := by decide +kernel
theorem cU5 : chunkOK 100001 pU QU 5000 1000 PU5 AU5 AU6 = true := by decide +kernel
theorem cU6 : chunkOK 100001 pU QU 6000 1000 PU6 AU6 AU7 = true := by decide +kernel
theorem cU7 : chunkOK 100001 pU QU 7000 1000 PU7 AU7 AU8 = true := by decide +kernel
end Erdos883.CnP2.B100001
