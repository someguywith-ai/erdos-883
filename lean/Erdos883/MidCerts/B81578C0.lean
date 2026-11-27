import Erdos883.MidCerts.B81578D

/-! Chunk checks 0 of the base `B81578` (agent L13, scripts/cnp2_gen.c). -/

set_option maxRecDepth 100000

namespace Erdos883.MidCerts.B81578

open Erdos883.Cn Erdos883.CnP Erdos883.CnP2

theorem cU0 : chunkOK 81578 pU QU 0 1000 PU0 0 AU1 = true := by decide +kernel
theorem cU1 : chunkOK 81578 pU QU 1000 1000 PU1 AU1 AU2 = true := by decide +kernel
theorem cU2 : chunkOK 81578 pU QU 2000 1000 PU2 AU2 AU3 = true := by decide +kernel
theorem cU3 : chunkOK 81578 pU QU 3000 1000 PU3 AU3 AU4 = true := by decide +kernel
theorem cU4 : chunkOK 81578 pU QU 4000 1000 PU4 AU4 AU5 = true := by decide +kernel
theorem cU5 : chunkOK 81578 pU QU 5000 1000 PU5 AU5 AU6 = true := by decide +kernel
theorem cU6 : chunkOK 81578 pU QU 6000 1000 PU6 AU6 AU7 = true := by decide +kernel
theorem cU7 : chunkOK 81578 pU QU 7000 1000 PU7 AU7 AU8 = true := by decide +kernel
end Erdos883.MidCerts.B81578
