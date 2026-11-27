import Erdos883.MidCerts.B50000D

/-! Chunk checks 1 of the base `B50000` (agent L13, scripts/cnp2_gen.c). -/

set_option maxRecDepth 100000

namespace Erdos883.MidCerts.B50000

open Erdos883.Cn Erdos883.CnP Erdos883.CnP2

theorem cU8 : chunkOK 50000 pU QU 8000 1000 PU8 AU8 AU9 = true := by decide +kernel
theorem cU9 : chunkOK 50000 pU QU 9000 1000 PU9 AU9 AU10 = true := by decide +kernel
theorem cU10 : chunkOK 50000 pU QU 10000 1000 PU10 AU10 AU11 = true := by decide +kernel
theorem cU11 : chunkOK 50000 pU QU 11000 1000 PU11 AU11 AU12 = true := by decide +kernel
theorem cU12 : chunkOK 50000 pU QU 12000 1000 PU12 AU12 AU13 = true := by decide +kernel
theorem cU13 : chunkOK 50000 pU QU 13000 1000 PU13 AU13 AU14 = true := by decide +kernel
theorem cU14 : chunkOK 50000 pU QU 14000 1000 PU14 AU14 AU15 = true := by decide +kernel
theorem cU15 : chunkOK 50000 pU QU 15000 1000 PU15 AU15 AU16 = true := by decide +kernel
end Erdos883.MidCerts.B50000
