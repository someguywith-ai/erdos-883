import Erdos883.MidCerts.B50000D

/-! Chunk checks 2 of the base `B50000` (agent L13, scripts/cnp2_gen.c). -/

set_option maxRecDepth 100000

namespace Erdos883.MidCerts.B50000

open Erdos883.Cn Erdos883.CnP Erdos883.CnP2

theorem cU16 : chunkOK 50000 pU QU 16000 667 PU16 AU16 AU17 = true := by decide +kernel
theorem cT0 : chunkOK 50000 pT QT 0 1000 PT0 0 AT1 = true := by decide +kernel
theorem cT1 : chunkOK 50000 pT QT 1000 1000 PT1 AT1 AT2 = true := by decide +kernel
theorem cT2 : chunkOK 50000 pT QT 2000 1000 PT2 AT2 AT3 = true := by decide +kernel
theorem cT3 : chunkOK 50000 pT QT 3000 1000 PT3 AT3 AT4 = true := by decide +kernel
theorem cT4 : chunkOK 50000 pT QT 4000 1000 PT4 AT4 AT5 = true := by decide +kernel
theorem cT5 : chunkOK 50000 pT QT 5000 1000 PT5 AT5 AT6 = true := by decide +kernel
theorem cT6 : chunkOK 50000 pT QT 6000 1000 PT6 AT6 AT7 = true := by decide +kernel
end Erdos883.MidCerts.B50000
