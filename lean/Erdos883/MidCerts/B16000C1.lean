import Erdos883.MidCerts.B16000D

/-! Chunk checks 1 of the base `B16000` (agent L13, scripts/cnp2_gen.c). -/

set_option maxRecDepth 100000

namespace Erdos883.MidCerts.B16000

open Erdos883.Cn Erdos883.CnP Erdos883.CnP2

theorem cT2 : chunkOK 16000 pT QT 2000 667 PT2 AT2 AT3 = true := by decide +kernel
end Erdos883.MidCerts.B16000
