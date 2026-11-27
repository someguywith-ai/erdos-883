import Erdos883.CnP2Certs.G02993P0
import Erdos883.CnP2Certs.G02993P1
import Erdos883.CnP2Certs.G02993P2
import Erdos883.CnP2Certs.G02993P3
import Erdos883.CnP2Certs.G02993P4
import Erdos883.CnP2Certs.G02993P5
import Erdos883.CnP2Certs.G02993P6
import Erdos883.CnP2Certs.G02993P7
import Erdos883.CnP2Certs.G02993P8
import Erdos883.CnP2Certs.G02993P9
import Erdos883.CnP2Certs.G02993P10

/-! Mode-P certificate for all n in [2993, 2995] on the shared base `B03001` (agent L13): the 11 parts
(m-ranges) joined. -/

namespace Erdos883.CnP2.G02993

open Erdos883.Cn Erdos883.CnP Erdos883.CnP2

theorem allm : StmtR 2993 2995 1 499 :=
  stmtR_join (c := 498) (stmtR_join (c := 496) (stmtR_join (c := 492) (stmtR_join (c := 486) (stmtR_join (c := 476) (stmtR_join (c := 461) (stmtR_join (c := 439) (stmtR_join (c := 389) (stmtR_join (c := 321) (stmtR_join (c := 217) (G02993P0.part) G02993P1.part) G02993P2.part) G02993P3.part) G02993P4.part) G02993P5.part) G02993P6.part) G02993P7.part) G02993P8.part) G02993P9.part) G02993P10.part

theorem statement : ∀ n, 2993 ≤ n → n ≤ 2995 → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n → f n < A.card →
    ∀ m, 1 ≤ m → m ≤ n / 6 → HasCycle A (2 * m + 1) :=
  statement_of_stmtR allm

end Erdos883.CnP2.G02993
