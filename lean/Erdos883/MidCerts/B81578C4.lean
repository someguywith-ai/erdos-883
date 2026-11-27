import Erdos883.MidCerts.B81578D

/-! Chunk checks 4 of the base `B81578` (agent L13, scripts/cnp2_gen.c). -/

set_option maxRecDepth 100000

namespace Erdos883.MidCerts.B81578

open Erdos883.Cn Erdos883.CnP Erdos883.CnP2

theorem cT4 : chunkOK 81578 pT QT 4000 1000 PT4 AT4 AT5 = true := by decide +kernel
theorem cT5 : chunkOK 81578 pT QT 5000 1000 PT5 AT5 AT6 = true := by decide +kernel
theorem cT6 : chunkOK 81578 pT QT 6000 1000 PT6 AT6 AT7 = true := by decide +kernel
theorem cT7 : chunkOK 81578 pT QT 7000 1000 PT7 AT7 AT8 = true := by decide +kernel
theorem cT8 : chunkOK 81578 pT QT 8000 1000 PT8 AT8 AT9 = true := by decide +kernel
theorem cT9 : chunkOK 81578 pT QT 9000 1000 PT9 AT9 AT10 = true := by decide +kernel
theorem cT10 : chunkOK 81578 pT QT 10000 1000 PT10 AT10 AT11 = true := by decide +kernel
theorem cT11 : chunkOK 81578 pT QT 11000 1000 PT11 AT11 AT12 = true := by decide +kernel
end Erdos883.MidCerts.B81578
