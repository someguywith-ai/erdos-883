import Erdos883.CnP2Certs.B30001D

/-! Chunk checks 1 of the base `B30001` (agent L13, scripts/cnp2_gen.c). -/

set_option maxRecDepth 100000

namespace Erdos883.CnP2.B30001

open Erdos883.Cn Erdos883.CnP Erdos883.CnP2

theorem cU8 : chunkOK 30001 pU QU 8000 1000 PU8 AU8 AU9 = true := by decide +kernel
theorem cU9 : chunkOK 30001 pU QU 9000 1000 PU9 AU9 AU10 = true := by decide +kernel
theorem cU10 : chunkOK 30001 pU QU 10000 1 PU10 AU10 AU11 = true := by decide +kernel
theorem cT0 : chunkOK 30001 pT QT 0 1000 PT0 0 AT1 = true := by decide +kernel
theorem cT1 : chunkOK 30001 pT QT 1000 1000 PT1 AT1 AT2 = true := by decide +kernel
theorem cT2 : chunkOK 30001 pT QT 2000 1000 PT2 AT2 AT3 = true := by decide +kernel
theorem cT3 : chunkOK 30001 pT QT 3000 1000 PT3 AT3 AT4 = true := by decide +kernel
theorem cT4 : chunkOK 30001 pT QT 4000 1000 PT4 AT4 AT5 = true := by decide +kernel
end Erdos883.CnP2.B30001
