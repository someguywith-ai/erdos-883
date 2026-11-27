import Erdos883.CnP2Certs.G02999P0
import Erdos883.CnP2Certs.G02999P1
import Erdos883.CnP2Certs.G02999P2
import Erdos883.CnP2Certs.G02999P3
import Erdos883.CnP2Certs.G02999P4
import Erdos883.CnP2Certs.G02999P5
import Erdos883.CnP2Certs.G02999P6
import Erdos883.CnP2Certs.G02999P7
import Erdos883.CnP2Certs.G02999P8

/-! Mode-P certificate for all n in [2999, 3001] on the shared base `B03001` (agent L13): the 9 parts
(m-ranges) joined. -/

namespace Erdos883.CnP2.G02999

open Erdos883.Cn Erdos883.CnP Erdos883.CnP2

theorem allm : StmtR 2999 3001 1 500 :=
  stmtR_join (c := 498) (stmtR_join (c := 495) (stmtR_join (c := 489) (stmtR_join (c := 477) (stmtR_join (c := 457) (stmtR_join (c := 422) (stmtR_join (c := 356) (stmtR_join (c := 250) (G02999P0.part) G02999P1.part) G02999P2.part) G02999P3.part) G02999P4.part) G02999P5.part) G02999P6.part) G02999P7.part) G02999P8.part

theorem statement : ∀ n, 2999 ≤ n → n ≤ 3001 → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n → f n < A.card →
    ∀ m, 1 ≤ m → m ≤ n / 6 → HasCycle A (2 * m + 1) :=
  statement_of_stmtR allm

end Erdos883.CnP2.G02999
