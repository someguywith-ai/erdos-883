import Erdos883.UpToN53
import Erdos883.TreeCert4d
import Erdos883.TreeCert4f
import Erdos883.Certs3.N54C19
import Erdos883.Certs3.N55C5
import Erdos883.Certs3.N55C7
import Erdos883.Certs3.N55C9
import Erdos883.Certs3.N55C11
import Erdos883.Certs3.N55C13
import Erdos883.Certs3.N55C15
import Erdos883.Certs3.N55C17
import Erdos883.Certs3.N55C19
import Erdos883.Certs3.N60C21
import Erdos883.Certs3.N65C5
import Erdos883.Certs3.N65C7
import Erdos883.Certs3.N65C9
import Erdos883.Certs3.N65C11
import Erdos883.Certs3.N65C13
import Erdos883.Certs3.N65C15
import Erdos883.Certs3.N65C17
import Erdos883.Certs3.N65C19
import Erdos883.Certs3.N65C21
import Erdos883.Certs3.N66C23
import Erdos883.Certs3.N72C25
import Erdos883.Certs3.N77C5
import Erdos883.Certs3.N77C7
import Erdos883.Certs3.N77C9
import Erdos883.Certs3.N77C11
import Erdos883.Certs3.N77C13
import Erdos883.Certs3.N77C15
import Erdos883.Certs3.N77C17
import Erdos883.Certs3.N77C19
import Erdos883.Certs3.N77C21
import Erdos883.Certs3.N77C23
import Erdos883.Certs3.N77C25
import Erdos883.Certs3.N78C27
import Erdos883.Certs3.N84C29

/-!
# The main conjecture for all `n ≤ 84` (agent L7)

`n ≤ 53`: `mainConjectureUpTo_53` (agent L2); `m = 1`: Theorem P. For `54 ≤ n ≤ 84`, `2 ≤ m ≤ n/6`:
`stmt_n`, by induction on `n` with the lift lemmas of `Erdos883/TreeCert4d.lean`
(`lift_nonunit` when `2 ∣ n` or `3 ∣ n`, `lift_prime` when `n` is prime) and the search-tree
certificates `cycle_N<n>C<2m+1>` (`Erdos883/Certs3`) for the new length when `6 ∣ n` and for all
lengths when `n` is a composite number coprime to `6` (34 certificates).
-/

namespace Erdos883

theorem stmt_53 (m : ℕ) (hm : 2 ≤ m) (hmn : m ≤ 8) : StmtAt 53 (2 * m + 1) :=
  fun A hA hc => mainConjectureUpTo_53 53 le_rfl A hA hc m (by omega) hmn

theorem stmt_54 (m : ℕ) (hm : 2 ≤ m) (hmn : m ≤ 9) : StmtAt 54 (2 * m + 1) :=
  by
  rcases (show m ≤ 8 ∨ m = 9 by omega) with h | rfl
  · exact lift_nonunit (n := 53) (by norm_num) (stmt_53 m hm (by omega))
  · exact fun A hA hc => cycle_N54C19 A hA hc

theorem stmt_55 (m : ℕ) (hm : 2 ≤ m) (hmn : m ≤ 9) : StmtAt 55 (2 * m + 1) :=
  by
  interval_cases m
  · exact fun A hA hc => cycle_N55C5 A hA hc
  · exact fun A hA hc => cycle_N55C7 A hA hc
  · exact fun A hA hc => cycle_N55C9 A hA hc
  · exact fun A hA hc => cycle_N55C11 A hA hc
  · exact fun A hA hc => cycle_N55C13 A hA hc
  · exact fun A hA hc => cycle_N55C15 A hA hc
  · exact fun A hA hc => cycle_N55C17 A hA hc
  · exact fun A hA hc => cycle_N55C19 A hA hc

theorem stmt_56 (m : ℕ) (hm : 2 ≤ m) (hmn : m ≤ 9) : StmtAt 56 (2 * m + 1) :=
  lift_nonunit (n := 55) (by norm_num) (stmt_55 m hm (by omega))

theorem stmt_57 (m : ℕ) (hm : 2 ≤ m) (hmn : m ≤ 9) : StmtAt 57 (2 * m + 1) :=
  lift_nonunit (n := 56) (by norm_num) (stmt_56 m hm (by omega))

theorem stmt_58 (m : ℕ) (hm : 2 ≤ m) (hmn : m ≤ 9) : StmtAt 58 (2 * m + 1) :=
  lift_nonunit (n := 57) (by norm_num) (stmt_57 m hm (by omega))

theorem stmt_59 (m : ℕ) (hm : 2 ≤ m) (hmn : m ≤ 9) : StmtAt 59 (2 * m + 1) :=
  lift_prime (n := 58) (by norm_num) (by omega) (by norm_num) (by norm_num) (by decide +kernel)
    (stmt_58 m hm (by omega))

theorem stmt_60 (m : ℕ) (hm : 2 ≤ m) (hmn : m ≤ 10) : StmtAt 60 (2 * m + 1) :=
  by
  rcases (show m ≤ 9 ∨ m = 10 by omega) with h | rfl
  · exact lift_nonunit (n := 59) (by norm_num) (stmt_59 m hm (by omega))
  · exact fun A hA hc => cycle_N60C21 A hA hc

theorem stmt_61 (m : ℕ) (hm : 2 ≤ m) (hmn : m ≤ 10) : StmtAt 61 (2 * m + 1) :=
  lift_prime (n := 60) (by norm_num) (by omega) (by norm_num) (by norm_num) (by decide +kernel)
    (stmt_60 m hm (by omega))

theorem stmt_62 (m : ℕ) (hm : 2 ≤ m) (hmn : m ≤ 10) : StmtAt 62 (2 * m + 1) :=
  lift_nonunit (n := 61) (by norm_num) (stmt_61 m hm (by omega))

theorem stmt_63 (m : ℕ) (hm : 2 ≤ m) (hmn : m ≤ 10) : StmtAt 63 (2 * m + 1) :=
  lift_nonunit (n := 62) (by norm_num) (stmt_62 m hm (by omega))

theorem stmt_64 (m : ℕ) (hm : 2 ≤ m) (hmn : m ≤ 10) : StmtAt 64 (2 * m + 1) :=
  lift_nonunit (n := 63) (by norm_num) (stmt_63 m hm (by omega))

theorem stmt_65 (m : ℕ) (hm : 2 ≤ m) (hmn : m ≤ 10) : StmtAt 65 (2 * m + 1) :=
  by
  interval_cases m
  · exact fun A hA hc => cycle_N65C5 A hA hc
  · exact fun A hA hc => cycle_N65C7 A hA hc
  · exact fun A hA hc => cycle_N65C9 A hA hc
  · exact fun A hA hc => cycle_N65C11 A hA hc
  · exact fun A hA hc => cycle_N65C13 A hA hc
  · exact fun A hA hc => cycle_N65C15 A hA hc
  · exact fun A hA hc => cycle_N65C17 A hA hc
  · exact fun A hA hc => cycle_N65C19 A hA hc
  · exact fun A hA hc => cycle_N65C21 A hA hc

theorem stmt_66 (m : ℕ) (hm : 2 ≤ m) (hmn : m ≤ 11) : StmtAt 66 (2 * m + 1) :=
  by
  rcases (show m ≤ 10 ∨ m = 11 by omega) with h | rfl
  · exact lift_nonunit (n := 65) (by norm_num) (stmt_65 m hm (by omega))
  · exact fun A hA hc => cycle_N66C23 A hA hc

theorem stmt_67 (m : ℕ) (hm : 2 ≤ m) (hmn : m ≤ 11) : StmtAt 67 (2 * m + 1) :=
  lift_prime (n := 66) (by norm_num) (by omega) (by norm_num) (by norm_num) (by decide +kernel)
    (stmt_66 m hm (by omega))

theorem stmt_68 (m : ℕ) (hm : 2 ≤ m) (hmn : m ≤ 11) : StmtAt 68 (2 * m + 1) :=
  lift_nonunit (n := 67) (by norm_num) (stmt_67 m hm (by omega))

theorem stmt_69 (m : ℕ) (hm : 2 ≤ m) (hmn : m ≤ 11) : StmtAt 69 (2 * m + 1) :=
  lift_nonunit (n := 68) (by norm_num) (stmt_68 m hm (by omega))

theorem stmt_70 (m : ℕ) (hm : 2 ≤ m) (hmn : m ≤ 11) : StmtAt 70 (2 * m + 1) :=
  lift_nonunit (n := 69) (by norm_num) (stmt_69 m hm (by omega))

theorem stmt_71 (m : ℕ) (hm : 2 ≤ m) (hmn : m ≤ 11) : StmtAt 71 (2 * m + 1) :=
  lift_prime (n := 70) (by norm_num) (by omega) (by norm_num) (by norm_num) (by decide +kernel)
    (stmt_70 m hm (by omega))

theorem stmt_72 (m : ℕ) (hm : 2 ≤ m) (hmn : m ≤ 12) : StmtAt 72 (2 * m + 1) :=
  by
  rcases (show m ≤ 11 ∨ m = 12 by omega) with h | rfl
  · exact lift_nonunit (n := 71) (by norm_num) (stmt_71 m hm (by omega))
  · exact fun A hA hc => cycle_N72C25 A hA hc

theorem stmt_73 (m : ℕ) (hm : 2 ≤ m) (hmn : m ≤ 12) : StmtAt 73 (2 * m + 1) :=
  lift_prime (n := 72) (by norm_num) (by omega) (by norm_num) (by norm_num) (by decide +kernel)
    (stmt_72 m hm (by omega))

theorem stmt_74 (m : ℕ) (hm : 2 ≤ m) (hmn : m ≤ 12) : StmtAt 74 (2 * m + 1) :=
  lift_nonunit (n := 73) (by norm_num) (stmt_73 m hm (by omega))

theorem stmt_75 (m : ℕ) (hm : 2 ≤ m) (hmn : m ≤ 12) : StmtAt 75 (2 * m + 1) :=
  lift_nonunit (n := 74) (by norm_num) (stmt_74 m hm (by omega))

theorem stmt_76 (m : ℕ) (hm : 2 ≤ m) (hmn : m ≤ 12) : StmtAt 76 (2 * m + 1) :=
  lift_nonunit (n := 75) (by norm_num) (stmt_75 m hm (by omega))

theorem stmt_77 (m : ℕ) (hm : 2 ≤ m) (hmn : m ≤ 12) : StmtAt 77 (2 * m + 1) :=
  by
  interval_cases m
  · exact fun A hA hc => cycle_N77C5 A hA hc
  · exact fun A hA hc => cycle_N77C7 A hA hc
  · exact fun A hA hc => cycle_N77C9 A hA hc
  · exact fun A hA hc => cycle_N77C11 A hA hc
  · exact fun A hA hc => cycle_N77C13 A hA hc
  · exact fun A hA hc => cycle_N77C15 A hA hc
  · exact fun A hA hc => cycle_N77C17 A hA hc
  · exact fun A hA hc => cycle_N77C19 A hA hc
  · exact fun A hA hc => cycle_N77C21 A hA hc
  · exact fun A hA hc => cycle_N77C23 A hA hc
  · exact fun A hA hc => cycle_N77C25 A hA hc

theorem stmt_78 (m : ℕ) (hm : 2 ≤ m) (hmn : m ≤ 13) : StmtAt 78 (2 * m + 1) :=
  by
  rcases (show m ≤ 12 ∨ m = 13 by omega) with h | rfl
  · exact lift_nonunit (n := 77) (by norm_num) (stmt_77 m hm (by omega))
  · exact fun A hA hc => cycle_N78C27 A hA hc

theorem stmt_79 (m : ℕ) (hm : 2 ≤ m) (hmn : m ≤ 13) : StmtAt 79 (2 * m + 1) :=
  lift_prime (n := 78) (by norm_num) (by omega) (by norm_num) (by norm_num) (by decide +kernel)
    (stmt_78 m hm (by omega))

theorem stmt_80 (m : ℕ) (hm : 2 ≤ m) (hmn : m ≤ 13) : StmtAt 80 (2 * m + 1) :=
  lift_nonunit (n := 79) (by norm_num) (stmt_79 m hm (by omega))

theorem stmt_81 (m : ℕ) (hm : 2 ≤ m) (hmn : m ≤ 13) : StmtAt 81 (2 * m + 1) :=
  lift_nonunit (n := 80) (by norm_num) (stmt_80 m hm (by omega))

theorem stmt_82 (m : ℕ) (hm : 2 ≤ m) (hmn : m ≤ 13) : StmtAt 82 (2 * m + 1) :=
  lift_nonunit (n := 81) (by norm_num) (stmt_81 m hm (by omega))

theorem stmt_83 (m : ℕ) (hm : 2 ≤ m) (hmn : m ≤ 13) : StmtAt 83 (2 * m + 1) :=
  lift_prime (n := 82) (by norm_num) (by omega) (by norm_num) (by norm_num) (by decide +kernel)
    (stmt_82 m hm (by omega))

theorem stmt_84 (m : ℕ) (hm : 2 ≤ m) (hmn : m ≤ 14) : StmtAt 84 (2 * m + 1) :=
  by
  rcases (show m ≤ 13 ∨ m = 14 by omega) with h | rfl
  · exact lift_nonunit (n := 83) (by norm_num) (stmt_83 m hm (by omega))
  · exact fun A hA hc => cycle_N84C29 A hA hc

theorem mainConjectureUpTo_84 : MainConjectureUpTo 84 := by
  intro n hn A hA hc m hm hmn
  by_cases h53 : n ≤ 53
  · exact mainConjectureUpTo_53 n h53 A hA hc m hm hmn
  by_cases h1 : m = 1
  · subst h1; exact mainConjectureAt_one n A hA hc hmn
  interval_cases n
  · exact stmt_54 m (by omega) hmn A hA hc
  · exact stmt_55 m (by omega) hmn A hA hc
  · exact stmt_56 m (by omega) hmn A hA hc
  · exact stmt_57 m (by omega) hmn A hA hc
  · exact stmt_58 m (by omega) hmn A hA hc
  · exact stmt_59 m (by omega) hmn A hA hc
  · exact stmt_60 m (by omega) hmn A hA hc
  · exact stmt_61 m (by omega) hmn A hA hc
  · exact stmt_62 m (by omega) hmn A hA hc
  · exact stmt_63 m (by omega) hmn A hA hc
  · exact stmt_64 m (by omega) hmn A hA hc
  · exact stmt_65 m (by omega) hmn A hA hc
  · exact stmt_66 m (by omega) hmn A hA hc
  · exact stmt_67 m (by omega) hmn A hA hc
  · exact stmt_68 m (by omega) hmn A hA hc
  · exact stmt_69 m (by omega) hmn A hA hc
  · exact stmt_70 m (by omega) hmn A hA hc
  · exact stmt_71 m (by omega) hmn A hA hc
  · exact stmt_72 m (by omega) hmn A hA hc
  · exact stmt_73 m (by omega) hmn A hA hc
  · exact stmt_74 m (by omega) hmn A hA hc
  · exact stmt_75 m (by omega) hmn A hA hc
  · exact stmt_76 m (by omega) hmn A hA hc
  · exact stmt_77 m (by omega) hmn A hA hc
  · exact stmt_78 m (by omega) hmn A hA hc
  · exact stmt_79 m (by omega) hmn A hA hc
  · exact stmt_80 m (by omega) hmn A hA hc
  · exact stmt_81 m (by omega) hmn A hA hc
  · exact stmt_82 m (by omega) hmn A hA hc
  · exact stmt_83 m (by omega) hmn A hA hc
  · exact stmt_84 m (by omega) hmn A hA hc

end Erdos883
