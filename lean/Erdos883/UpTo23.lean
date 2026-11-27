import Erdos883.SmallN
import Erdos883.Cert
import Erdos883.Certs.N18C5
import Erdos883.Certs.N18C7
import Erdos883.Certs.N19C5
import Erdos883.Certs.N19C7
import Erdos883.Certs.N20C5
import Erdos883.Certs.N20C7
import Erdos883.Certs.N21C5
import Erdos883.Certs.N21C7
import Erdos883.Certs.N22C5
import Erdos883.Certs.N22C7
import Erdos883.Certs.N23C5
import Erdos883.Certs.N23C7

/-!
# The main conjecture for all `n ≤ 23`

`n ≤ 17`: `mainConjectureUpTo_seventeen`. For `18 ≤ n ≤ 23`, `m ∈ {1,2,3}`:
`m = 1` by Theorem P, `m = 2, 3` by the covering certificates `cert<n>c5`, `cert<n>c7`
(each checked by `decide +kernel`).
-/

namespace Erdos883

theorem mainConjectureUpTo_twentythree : MainConjectureUpTo 23 := by
  intro n hn A hA hc m hm hmn
  by_cases h17 : n ≤ 17
  · exact mainConjectureUpTo_seventeen n h17 A hA hc m hm hmn
  by_cases h1 : m = 1
  · subst h1; exact mainConjectureAt_one n A hA hc hmn
  by_cases h2 : m = 2
  · subst h2
    show HasCycle A 5
    have : 18 ≤ n := by omega
    interval_cases n
    · exact cycle_of_certB (by norm_num) cert18c5 A hA hc
    · exact cycle_of_certB (by norm_num) cert19c5 A hA hc
    · exact cycle_of_certB (by norm_num) cert20c5 A hA hc
    · exact cycle_of_certB (by norm_num) cert21c5 A hA hc
    · exact cycle_of_certB (by norm_num) cert22c5 A hA hc
    · exact cycle23c5 A hA hc
  · have h3 : m = 3 := by omega
    subst h3
    show HasCycle A 7
    have : 18 ≤ n := by omega
    interval_cases n
    · exact cycle_of_certB (by norm_num) cert18c7 A hA hc
    · exact cycle19c7 A hA hc
    · exact cycle20c7 A hA hc
    · exact cycle21c7 A hA hc
    · exact cycle22c7 A hA hc
    · exact cycle23c7 A hA hc

end Erdos883
