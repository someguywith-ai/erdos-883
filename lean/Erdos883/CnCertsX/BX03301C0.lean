import Erdos883.CnCertsX.BX03301D

/-! Chunk checks 0 of the base `B03301` (agent L13, scripts/cnp2_gen.c). -/

set_option maxRecDepth 100000

namespace Erdos883.CnX.BX03301

open Erdos883.Cn Erdos883.CnP Erdos883.CnP2

theorem cU0 : chunkOK 3301 pU QU 0 1000 PU0 0 AU1 = true := by decide +kernel
theorem cU1 : chunkOK 3301 pU QU 1000 101 PU1 AU1 AU2 = true := by decide +kernel
theorem cT0 : chunkOK 3301 pT QT 0 550 PT0 0 AT1 = true := by decide +kernel
end Erdos883.CnX.BX03301
