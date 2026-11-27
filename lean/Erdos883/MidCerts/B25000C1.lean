import Erdos883.MidCerts.B25000D

/-! Chunk checks 1 of the base `B25000` (agent L13, scripts/cnp2_gen.c). -/

set_option maxRecDepth 100000

namespace Erdos883.MidCerts.B25000

open Erdos883.Cn Erdos883.CnP Erdos883.CnP2

theorem cU8 : chunkOK 25000 pU QU 8000 333 PU8 AU8 AU9 = true := by decide +kernel
theorem cT0 : chunkOK 25000 pT QT 0 1000 PT0 0 AT1 = true := by decide +kernel
theorem cT1 : chunkOK 25000 pT QT 1000 1000 PT1 AT1 AT2 = true := by decide +kernel
theorem cT2 : chunkOK 25000 pT QT 2000 1000 PT2 AT2 AT3 = true := by decide +kernel
theorem cT3 : chunkOK 25000 pT QT 3000 1000 PT3 AT3 AT4 = true := by decide +kernel
theorem cT4 : chunkOK 25000 pT QT 4000 167 PT4 AT4 AT5 = true := by decide +kernel
end Erdos883.MidCerts.B25000
