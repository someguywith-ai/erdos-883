import Erdos883.CnP2Certs.B80001D

/-! Chunk checks 10 of the base `B80001` (agent L13, scripts/cnp2_gen.c). -/

set_option maxRecDepth 100000

namespace Erdos883.CnP2.B80001

open Erdos883.Cn Erdos883.CnP Erdos883.CnP2

theorem cT13 : chunkOK 80001 pT QT 13000 334 PT13 AT13 AT14 = true := by decide +kernel
end Erdos883.CnP2.B80001
