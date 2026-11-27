import Erdos883.MidCerts.B81578D

/-! Chunk checks 2 of the base `B81578` (agent L13, scripts/cnp2_gen.c). -/

set_option maxRecDepth 100000

namespace Erdos883.MidCerts.B81578

open Erdos883.Cn Erdos883.CnP Erdos883.CnP2

theorem cU16 : chunkOK 81578 pU QU 16000 1000 PU16 AU16 AU17 = true := by decide +kernel
theorem cU17 : chunkOK 81578 pU QU 17000 1000 PU17 AU17 AU18 = true := by decide +kernel
theorem cU18 : chunkOK 81578 pU QU 18000 1000 PU18 AU18 AU19 = true := by decide +kernel
theorem cU19 : chunkOK 81578 pU QU 19000 1000 PU19 AU19 AU20 = true := by decide +kernel
theorem cU20 : chunkOK 81578 pU QU 20000 1000 PU20 AU20 AU21 = true := by decide +kernel
theorem cU21 : chunkOK 81578 pU QU 21000 1000 PU21 AU21 AU22 = true := by decide +kernel
theorem cU22 : chunkOK 81578 pU QU 22000 1000 PU22 AU22 AU23 = true := by decide +kernel
theorem cU23 : chunkOK 81578 pU QU 23000 1000 PU23 AU23 AU24 = true := by decide +kernel
end Erdos883.MidCerts.B81578
