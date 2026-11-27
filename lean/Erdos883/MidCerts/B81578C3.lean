import Erdos883.MidCerts.B81578D

/-! Chunk checks 3 of the base `B81578` (agent L13, scripts/cnp2_gen.c). -/

set_option maxRecDepth 100000

namespace Erdos883.MidCerts.B81578

open Erdos883.Cn Erdos883.CnP Erdos883.CnP2

theorem cU24 : chunkOK 81578 pU QU 24000 1000 PU24 AU24 AU25 = true := by decide +kernel
theorem cU25 : chunkOK 81578 pU QU 25000 1000 PU25 AU25 AU26 = true := by decide +kernel
theorem cU26 : chunkOK 81578 pU QU 26000 1000 PU26 AU26 AU27 = true := by decide +kernel
theorem cU27 : chunkOK 81578 pU QU 27000 193 PU27 AU27 AU28 = true := by decide +kernel
theorem cT0 : chunkOK 81578 pT QT 0 1000 PT0 0 AT1 = true := by decide +kernel
theorem cT1 : chunkOK 81578 pT QT 1000 1000 PT1 AT1 AT2 = true := by decide +kernel
theorem cT2 : chunkOK 81578 pT QT 2000 1000 PT2 AT2 AT3 = true := by decide +kernel
theorem cT3 : chunkOK 81578 pT QT 3000 1000 PT3 AT3 AT4 = true := by decide +kernel
end Erdos883.MidCerts.B81578
