import Erdos883.CnP2Certs.B100001D

/-! Chunk checks 9 of the base `B100001` (agent L13, scripts/cnp2_gen.c). -/

set_option maxRecDepth 100000

namespace Erdos883.CnP2.B100001

open Erdos883.Cn Erdos883.CnP Erdos883.CnP2

theorem cT2 : chunkOK 100001 pT QT 2000 1000 PT2 AT2 AT3 = true := by decide +kernel
theorem cT3 : chunkOK 100001 pT QT 3000 1000 PT3 AT3 AT4 = true := by decide +kernel
theorem cT4 : chunkOK 100001 pT QT 4000 1000 PT4 AT4 AT5 = true := by decide +kernel
theorem cT5 : chunkOK 100001 pT QT 5000 1000 PT5 AT5 AT6 = true := by decide +kernel
end Erdos883.CnP2.B100001
