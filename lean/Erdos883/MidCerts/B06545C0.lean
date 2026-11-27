import Erdos883.MidCerts.B06545D

/-! Chunk checks 0 of the base `B06545` (agent L13, scripts/cnp2_gen.c). -/

set_option maxRecDepth 100000

namespace Erdos883.MidCerts.B06545

open Erdos883.Cn Erdos883.CnP Erdos883.CnP2

theorem cU0 : chunkOK 6545 pU QU 0 1000 PU0 0 AU1 = true := by decide +kernel
theorem cU1 : chunkOK 6545 pU QU 1000 1000 PU1 AU1 AU2 = true := by decide +kernel
theorem cU2 : chunkOK 6545 pU QU 2000 182 PU2 AU2 AU3 = true := by decide +kernel
theorem cT0 : chunkOK 6545 pT QT 0 1000 PT0 0 AT1 = true := by decide +kernel
theorem cT1 : chunkOK 6545 pT QT 1000 91 PT1 AT1 AT2 = true := by decide +kernel
end Erdos883.MidCerts.B06545
