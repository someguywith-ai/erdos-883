import Erdos883.CnP2Certs.B80001D

/-! Chunk checks 8 of the base `B80001` (agent L13, scripts/cnp2_gen.c). -/

set_option maxRecDepth 100000

namespace Erdos883.CnP2.B80001

open Erdos883.Cn Erdos883.CnP Erdos883.CnP2

theorem cT5 : chunkOK 80001 pT QT 5000 1000 PT5 AT5 AT6 = true := by decide +kernel
theorem cT6 : chunkOK 80001 pT QT 6000 1000 PT6 AT6 AT7 = true := by decide +kernel
theorem cT7 : chunkOK 80001 pT QT 7000 1000 PT7 AT7 AT8 = true := by decide +kernel
theorem cT8 : chunkOK 80001 pT QT 8000 1000 PT8 AT8 AT9 = true := by decide +kernel
end Erdos883.CnP2.B80001
