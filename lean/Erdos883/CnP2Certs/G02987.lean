import Erdos883.CnP2Certs.G02987P0
import Erdos883.CnP2Certs.G02987P1
import Erdos883.CnP2Certs.G02987P2
import Erdos883.CnP2Certs.G02987P3
import Erdos883.CnP2Certs.G02987P4
import Erdos883.CnP2Certs.G02987P5
import Erdos883.CnP2Certs.G02987P6
import Erdos883.CnP2Certs.G02987P7
import Erdos883.CnP2Certs.G02987P8
import Erdos883.CnP2Certs.G02987P9
import Erdos883.CnP2Certs.G02987P10

/-! Mode-P certificate for all n in [2987, 2989] on the shared base `B03001` (agent L13): the 11 parts
(m-ranges) joined. -/

namespace Erdos883.CnP2.G02987

open Erdos883.Cn Erdos883.CnP Erdos883.CnP2

theorem allm : StmtR 2987 2989 1 498 :=
  stmtR_join (c := 497) (stmtR_join (c := 495) (stmtR_join (c := 491) (stmtR_join (c := 485) (stmtR_join (c := 475) (stmtR_join (c := 460) (stmtR_join (c := 438) (stmtR_join (c := 388) (stmtR_join (c := 320) (stmtR_join (c := 217) (G02987P0.part) G02987P1.part) G02987P2.part) G02987P3.part) G02987P4.part) G02987P5.part) G02987P6.part) G02987P7.part) G02987P8.part) G02987P9.part) G02987P10.part

theorem statement : ∀ n, 2987 ≤ n → n ≤ 2989 → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n → f n < A.card →
    ∀ m, 1 ≤ m → m ≤ n / 6 → HasCycle A (2 * m + 1) :=
  statement_of_stmtR allm

end Erdos883.CnP2.G02987
