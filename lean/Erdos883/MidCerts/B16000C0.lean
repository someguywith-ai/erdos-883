import Erdos883.MidCerts.B16000D

/-! Chunk checks 0 of the base `B16000` (agent L13, scripts/cnp2_gen.c). -/

set_option maxRecDepth 100000

namespace Erdos883.MidCerts.B16000

open Erdos883.Cn Erdos883.CnP Erdos883.CnP2

theorem cU0 : chunkOK 16000 pU QU 0 1000 PU0 0 AU1 = true := by decide +kernel
theorem cU1 : chunkOK 16000 pU QU 1000 1000 PU1 AU1 AU2 = true := by decide +kernel
theorem cU2 : chunkOK 16000 pU QU 2000 1000 PU2 AU2 AU3 = true := by decide +kernel
theorem cU3 : chunkOK 16000 pU QU 3000 1000 PU3 AU3 AU4 = true := by decide +kernel
theorem cU4 : chunkOK 16000 pU QU 4000 1000 PU4 AU4 AU5 = true := by decide +kernel
theorem cU5 : chunkOK 16000 pU QU 5000 333 PU5 AU5 AU6 = true := by decide +kernel
theorem cT0 : chunkOK 16000 pT QT 0 1000 PT0 0 AT1 = true := by decide +kernel
theorem cT1 : chunkOK 16000 pT QT 1000 1000 PT1 AT1 AT2 = true := by decide +kernel
end Erdos883.MidCerts.B16000
