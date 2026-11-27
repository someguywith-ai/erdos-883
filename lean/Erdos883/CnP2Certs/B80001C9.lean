import Erdos883.CnP2Certs.B80001D

/-! Chunk checks 9 of the base `B80001` (agent L13, scripts/cnp2_gen.c). -/

set_option maxRecDepth 100000

namespace Erdos883.CnP2.B80001

open Erdos883.Cn Erdos883.CnP Erdos883.CnP2

theorem cT9 : chunkOK 80001 pT QT 9000 1000 PT9 AT9 AT10 = true := by decide +kernel
theorem cT10 : chunkOK 80001 pT QT 10000 1000 PT10 AT10 AT11 = true := by decide +kernel
theorem cT11 : chunkOK 80001 pT QT 11000 1000 PT11 AT11 AT12 = true := by decide +kernel
theorem cT12 : chunkOK 80001 pT QT 12000 1000 PT12 AT12 AT13 = true := by decide +kernel
end Erdos883.CnP2.B80001
