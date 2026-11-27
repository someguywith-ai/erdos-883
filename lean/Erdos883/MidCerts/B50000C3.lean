import Erdos883.MidCerts.B50000D

/-! Chunk checks 3 of the base `B50000` (agent L13, scripts/cnp2_gen.c). -/

set_option maxRecDepth 100000

namespace Erdos883.MidCerts.B50000

open Erdos883.Cn Erdos883.CnP Erdos883.CnP2

theorem cT7 : chunkOK 50000 pT QT 7000 1000 PT7 AT7 AT8 = true := by decide +kernel
theorem cT8 : chunkOK 50000 pT QT 8000 333 PT8 AT8 AT9 = true := by decide +kernel
end Erdos883.MidCerts.B50000
