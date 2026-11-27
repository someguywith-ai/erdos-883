import Erdos883.CnP2Rho
import Erdos883.CnPGroup

/-!
# Mode P, agent L13: scalable, chunked base data

L10's `baseP nH C` (Erdos883/CnPCheck.lean) checks the rank lists with `decide Nodup`
(quadratic) and the `ρ` tables with one `checkLo` over the whole list, in one declaration.
Here the same hypothesis `DataOK nH uL tL W W2 QU QT` (everything `chkTP_sound` /
`chkTG_sound` need) is proved from **chunks**, each its own kernel check:

* the rank lists are given as packed chunks (`dec len P`, 20 bits per entry); one chunk check
  `chunkOK` verifies, for each entry `x` at rank `off + i`: `1 ≤ x ≤ nH`, the class predicate,
  that bit `x` of a running bitset is clear (bitset `Nodup`, linear), and
  `qv Q (off+i) ≤ 2^32 ρ₅(x)` (via `rho2`, Erdos883/CnP2Rho.lean); and that `Q` is
  nondecreasing on the chunk (and across its left boundary). Tables are read through a
  `slice` (`O(len²)` bits per chunk, not `O(len · N)`); the bitset costs `O(len · nH)` bits;
  the cost is dominated by `rho2` (about 1.5 ms and 150-250 KB of kernel cache per entry).
  The running bitsets between chunks are literals of the certificate.
* `pref_nil`, `pref_step`: the chunk combinator (a prefix invariant `PrefE`);
* `baseOK_of`: the full lists (`N ≥ #units`, `NT ≥ #T`) plus `ω` data give `BaseOK`, i.e.
  `∃ uL tL, uL.length = N ∧ DataOK nH uL tL W W2 QU QT`;
* `baseOK_restrict`: a base for `[1, H]` is a base for every `nH ≤ H` (rank lists filtered,
  same tables, `N = cntU nH`), so **one base serves every interval below `H`**; `baseOK_omega`
  re-derives `W`, `W2` at `nH` (needed when `[nH, H]` crosses a step of `W` or `W2`);
* `boxOK_of_chkG2` / `boxOK_of_chkP2`, `statement_of_boxOK2`: L10's grouped / ungrouped cover
  trees (`chkTG`, `chkTP`, unchanged) on top of `BaseOK`; `N` is a literal, so leaf checks
  never touch the rank lists;
* `StmtR`, `stmtR_one`, `stmtR_join`, `statement_of_stmtR`: assembling all `m` by a balanced
  tree of joins (no `interval_cases` over thousands of `m`).
-/

namespace Erdos883
namespace CnP2

open Finset Assembly Erdos883.Cn Erdos883.Sieve Erdos883.CnP

/-! ## Literals in pieces

Lean's parser converts a hex literal of `d` digits in time `O(d²)` (100,000 digits: 8 s), so
certificates write every big number as `packL 16000 [p₀, p₁, …] = p₀ + 2^16000 (p₁ + …)` with
pieces of at most 4000 hex digits; the kernel joins them with GMP arithmetic. -/

def packL (w : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => a + 2 ^ w * packL w l

/-! ## Packed lists (20 bits per entry) -/

def dec : ℕ → ℕ → List ℕ
  | 0, _ => []
  | c + 1, P => P % 1048576 :: dec c (P / 1048576)

theorem dec_length : ∀ c P, (dec c P).length = c := by
  intro c; induction c with
  | zero => intro P; rfl
  | succ c ih => intro P; simp [dec, ih]

/-! ## Slices of packed 40-bit tables -/

/-- Entries `off, …, off+len-1` of a packed table. -/
def slice (Q off len : ℕ) : ℕ := Q / 2 ^ (40 * off) % 2 ^ (40 * len)

theorem qv_slice {Q off len i : ℕ} (hi : i < len) : qv (slice Q off len) i = qv Q (off + i) := by
  unfold qv slice
  have e1 : 2 ^ (40 * len) = 2 ^ (40 * i) * 2 ^ (40 * (len - i)) := by
    rw [← pow_add]; congr 1; omega
  rw [e1, Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, ← pow_add,
    show 40 * off + 40 * i = 40 * (off + i) by ring]
  apply Nat.mod_mod_of_dvd
  apply pow_dvd_pow; omega

theorem qv_div {R i : ℕ} : qv (R / 2 ^ 40) i = qv R (i + 1) := by
  unfold qv
  rw [Nat.div_div_eq_div_mul, ← pow_add, show 40 + 40 * i = 40 * (i + 1) by ring]

theorem qv_zero (R : ℕ) : qv R 0 = R % 2 ^ 40 := by simp [qv]

/-! ## Monotonicity of a slice -/

def monoGo : ℕ → ℕ → Bool
  | 0, _ => true
  | c + 1, R => Nat.ble (Nat.mod R 1099511627776) (Nat.mod (Nat.div R 1099511627776) 1099511627776)
      && monoGo c (Nat.div R 1099511627776)

theorem monoGo_sound : ∀ c R, monoGo c R = true → ∀ i, i < c → qv R i ≤ qv R (i + 1) := by
  intro c
  induction c with
  | zero => intro R _ i hi; omega
  | succ c ih =>
    intro R h i hi
    simp only [monoGo, Bool.and_eq_true, q2ble, q2mod, q2div, decide_eq_true_eq,
      show (1099511627776 : ℕ) = 2 ^ 40 by norm_num] at h
    cases i with
    | zero =>
      rw [qv_zero, ← qv_div, qv_zero]; exact h.1
    | succ i =>
      rw [← qv_div, ← qv_div]; exact ih _ h.2 i (by omega)

/-! ## One chunk of a rank list -/

/-- The checks on one entry `x` with threshold `q` (running bitset `acc`). -/
def entOK (nH : ℕ) (pr : ℕ → Bool) (x q acc : ℕ) : Bool :=
  Nat.ble 1 x && Nat.ble x nH && pr x && Nat.beq (Nat.land 1 (Nat.shiftRight acc x)) 0 &&
    Nat.ble (Nat.mul q (rho2 x).2) (Nat.mul 4294967296 (rho2 x).1)

def segGo (nH : ℕ) (pr : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _, acc => some acc
  | c + 1, P, R, acc =>
    cond (entOK nH pr (Nat.mod P 1048576) (Nat.mod R 1099511627776) acc)
      (segGo nH pr c (Nat.div P 1048576) (Nat.div R 1099511627776)
        (Nat.lor acc (Nat.shiftLeft 1 (Nat.mod P 1048576))))
      none

theorem testBit_lor_shift (acc x y : ℕ) :
    (Nat.lor acc (Nat.shiftLeft 1 x)).testBit y = (acc.testBit y || decide (x = y)) := by
  have : Nat.lor acc (Nat.shiftLeft 1 x) = acc ||| 2 ^ x := by
    show acc ||| 1 <<< x = acc ||| 2 ^ x
    rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [this, Nat.testBit_or, Nat.testBit_two_pow]

theorem entOK_spec {nH : ℕ} {pr : ℕ → Bool} {x q acc : ℕ} (h : entOK nH pr x q acc = true) :
    1 ≤ x ∧ x ≤ nH ∧ pr x = true ∧ acc.testBit x = false ∧ (q : ℚ) / 2 ^ 32 ≤ rho5 x := by
  simp only [entOK, Bool.and_eq_true, q2ble, q2beq, q2mul, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · unfold Nat.testBit; simp only [bne_eq_false_iff_eq]; exact h4
  · obtain ⟨hb, hle⟩ := rho2_sound (show x ≠ 0 by omega)
    refine le_trans ?_ hle
    have hb' : (0 : ℚ) < (rho2 x).2 := by exact_mod_cast hb
    rw [div_le_div_iff₀ (by positivity) hb']
    have h' : (q : ℚ) * (rho2 x).2 ≤ 4294967296 * (rho2 x).1 := by exact_mod_cast h5
    norm_num
    linarith

theorem segGo_sound (nH : ℕ) (pr : ℕ → Bool) : ∀ c P R acc acc',
    segGo nH pr c P R acc = some acc' →
    (dec c P).Nodup ∧
    (∀ x ∈ dec c P, 1 ≤ x ∧ x ≤ nH ∧ pr x = true ∧ acc.testBit x = false) ∧
    (∀ i, i < c → (qv R i : ℚ) / 2 ^ 32 ≤ rho5 ((dec c P).getD i 0)) ∧
    (∀ y, acc'.testBit y = true ↔ acc.testBit y = true ∨ y ∈ dec c P) := by
  intro c
  induction c with
  | zero =>
    intro P R acc acc' h
    simp only [segGo, Option.some.injEq] at h
    subst h
    simp [dec]
  | succ c ih =>
    intro P R acc acc' h
    simp only [segGo, Bool.cond_eq_ite] at h
    split_ifs at h with he
    obtain ⟨e1, e2, e3, e4, e5⟩ := entOK_spec he
    obtain ⟨t1, t2, t3, t4⟩ := ih _ _ _ _ h
    simp only [q2mod, q2div] at e1 e2 e3 e4 e5 t1 t2 t3 t4
    have hdec : dec (c + 1) P = P % 1048576 :: dec c (P / 1048576) := rfl
    rw [hdec]
    refine ⟨List.nodup_cons.2 ⟨fun hx => ?_, t1⟩, fun x hx => ?_, fun i hi => ?_, fun y => ?_⟩
    · have := (t2 _ hx).2.2.2
      rw [testBit_lor_shift] at this; simp at this
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨e1, e2, e3, e4⟩
      · obtain ⟨a1, a2, a3, a4⟩ := t2 x hx
        rw [testBit_lor_shift] at a4
        simp only [Bool.or_eq_false_iff] at a4
        exact ⟨a1, a2, a3, a4.1⟩
    · cases i with
      | zero =>
        simp only [List.getD_cons_zero]
        rw [qv_zero, show (2 : ℕ) ^ 40 = 1099511627776 by norm_num]; exact e5
      | succ i =>
        simp only [List.getD_cons_succ]
        have := t3 i (by omega)
        rw [show (1099511627776 : ℕ) = 2 ^ 40 by norm_num, qv_div] at this
        exact this
    · rw [t4 y, testBit_lor_shift]
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
      constructor
      · rintro ((h1 | h1) | h1)
        · exact Or.inl h1
        · exact Or.inr (Or.inl h1.symm)
        · exact Or.inr (Or.inr h1)
      · rintro (h1 | h1 | h1)
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr h1.symm)
        · exact Or.inr h1

/-- **One chunk**: `len` entries packed in `P`, at ranks `off, …, off+len-1`; running bitset
`accIn → accOut`; thresholds `Q` (and `Q` nondecreasing from rank `off - 1` on). -/
def chunkOK (nH : ℕ) (pr : ℕ → Bool) (Q off len P accIn accOut : ℕ) : Bool :=
  (match segGo nH pr len P (slice Q off len) accIn with
    | some a => Nat.beq a accOut
    | none => false) &&
    monoGo (cond (Nat.beq off 0) (len - 1) len) (slice Q (off - 1) (len + 1))

/-! ## The prefix invariant and the chunk combinator -/

structure PrefOK (nH : ℕ) (pr : ℕ → Bool) (Q : ℕ) (L : List ℕ) (acc : ℕ) : Prop where
  nd : L.Nodup
  mem : ∀ x ∈ L, 1 ≤ x ∧ x ≤ nH ∧ pr x = true
  rho : ∀ i, i < L.length → (qv Q i : ℚ) / 2 ^ 32 ≤ rho5 (L.getD i 0)
  mono : ∀ i, i + 1 < L.length → qv Q i ≤ qv Q (i + 1)
  bits : ∀ y, acc.testBit y = true ↔ y ∈ L

/-- Some list of length `off` satisfies the invariant with running bitset `acc`. -/
def PrefE (nH : ℕ) (pr : ℕ → Bool) (Q off acc : ℕ) : Prop :=
  ∃ L : List ℕ, L.length = off ∧ PrefOK nH pr Q L acc

theorem pref_nil {nH : ℕ} {pr : ℕ → Bool} {Q : ℕ} : PrefE nH pr Q 0 0 :=
  ⟨[], rfl, ⟨List.nodup_nil, by simp, by simp, by simp, by simp⟩⟩

theorem pref_step {nH : ℕ} {pr : ℕ → Bool} {Q off len P acc acc' : ℕ}
    (hp : PrefE nH pr Q off acc) (hc : chunkOK nH pr Q off len P acc acc' = true) :
    PrefE nH pr Q (off + len) acc' := by
  obtain ⟨L, hL, hP⟩ := hp
  simp only [chunkOK, Bool.and_eq_true] at hc
  obtain ⟨hs, hm⟩ := hc
  split at hs
  · rename_i a ha
    simp only [q2beq, decide_eq_true_eq] at hs
    subst hs
    obtain ⟨t1, t2, t3, t4⟩ := segGo_sound nH pr len P _ acc a ha
    have hl := dec_length len P
    refine ⟨L ++ dec len P, by simp [hL, hl], ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    · refine List.nodup_append.2 ⟨hP.nd, t1, ?_⟩
      intro x hx y hy hxy
      subst hxy
      have h1 := (hP.bits x).2 hx
      have h2 := (t2 x hy).2.2.2
      rw [h1] at h2; exact Bool.noConfusion h2
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact hP.mem x hx
      · exact ⟨(t2 x hx).1, (t2 x hx).2.1, (t2 x hx).2.2.1⟩
    · intro i hi
      simp only [List.length_append, hl, hL] at hi
      rcases Nat.lt_or_ge i off with h | h
      · rw [List.getD_append _ _ _ _ (by omega)]
        exact hP.rho i (by omega)
      · rw [List.getD_append_right _ _ _ _ (by omega), hL]
        have := t3 (i - off) (by omega)
        rw [qv_slice (by omega), show off + (i - off) = i by omega] at this
        exact this
    · intro i hi
      simp only [List.length_append, hl, hL] at hi
      rcases Nat.lt_or_ge (i + 1) off with h | h
      · exact hP.mono i (by omega)
      · have hm' := monoGo_sound _ _ hm
        simp only [q2beq, Bool.cond_decide] at hm'
        rcases Nat.eq_zero_or_pos off with h0 | h0
        · subst h0
          have := hm' i (by simp; omega)
          rw [qv_slice (by omega), qv_slice (by omega)] at this
          simpa using this
        · have := hm' (i + 1 - off) (by rw [ite_eq_right (show ¬ off = 0 by omega)]; omega)
          rw [qv_slice (by omega), qv_slice (by omega),
            show off - 1 + (i + 1 - off) = i by omega,
            show off - 1 + (i + 1 - off + 1) = i + 1 by omega] at this
          exact this
    · intro y
      rw [t4 y, hP.bits y, List.mem_append]
  · simp at hs

/-! ## Unit counts -/

def cntU (n : ℕ) : ℕ := n - n / 2 - n / 3 + n / 6

theorem cntU_succ (k : ℕ) :
    cntU (k + 1) = cntU k + if ((k + 1) % 6 = 1 ∨ (k + 1) % 6 = 5) then 1 else 0 := by
  unfold cntU
  have h6 : (k + 1) % 6 < 6 := Nat.mod_lt _ (by norm_num)
  have : (k + 1) % 6 = 0 ∨ (k + 1) % 6 = 1 ∨ (k + 1) % 6 = 2 ∨ (k + 1) % 6 = 3 ∨
    (k + 1) % 6 = 4 ∨ (k + 1) % 6 = 5 := by omega
  split_ifs with h <;> rcases this with h' | h' | h' | h' | h' | h' <;> omega

theorem card_uns (n : ℕ) : (uns n).card = cntU n := by
  unfold uns; rw [card_filter_Icc_eq]
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [range'_succ, List.filter_append, List.length_append, ih, cntU_succ]
    split_ifs with h <;> simp [h]

/-! ## The base -/

/-- Everything L10's leaf soundness (`chkTP_sound`, `chkTG_sound`) needs, with the rank list
of units only through its length `N`. -/
def BaseOK (nH N W W2 QU QT : ℕ) : Prop :=
  ∃ uL tL : List ℕ, uL.length = N ∧ DataOK nH uL tL W W2 QU QT

/-- The `ω` part of L10's `baseP` (unchanged). -/
def omegaB (nH W W2 : ℕ) : Bool :=
  decide (W + 1 ≤ Sieve.K) && decide (nH < ∏ i ∈ range (W + 1), Sieve.L i) &&
    decide (W2 + 1 ≤ Sieve.K) && decide (¬ Split nH (W2 + 1))

theorem rhoOK_of_pref {nH : ℕ} {pr : ℕ → Bool} {Q acc : ℕ} {L : List ℕ}
    (hP : PrefOK nH pr Q L acc) : ∀ a x, x ∈ L.drop a → (qv Q a : ℚ) / 2 ^ 32 ≤ rho5 x := by
  intro a x hx
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
  simp only [List.length_drop] at hj
  have hmono : ∀ k, a + k < L.length → qv Q a ≤ qv Q (a + k) := by
    intro k
    induction k with
    | zero => intro _; exact le_rfl
    | succ k ih => intro hk; exact le_trans (ih (by omega)) (hP.mono (a + k) (by omega))
  have h1 := hP.rho (a + j) (by omega)
  have h2 : L.getD (a + j) 0 = (L.drop a)[j] := by
    rw [List.getElem_drop, List.getD_eq_getElem]
  rw [h2] at h1
  refine le_trans ?_ h1
  have := hmono j (by omega)
  have : (qv Q a : ℚ) ≤ qv Q (a + j) := by exact_mod_cast this
  gcongr

theorem mem_iff_of_count {L : List ℕ} {C : Finset ℕ} (hnd : L.Nodup) (hsub : ∀ x ∈ L, x ∈ C)
    (hc : C.card ≤ L.length) : ∀ x, x ∈ L ↔ x ∈ C := by
  intro x
  have hs : L.toFinset ⊆ C := fun y hy => hsub y (List.mem_toFinset.1 hy)
  have heq := Finset.eq_of_subset_of_card_le hs (by rw [List.toFinset_card_of_nodup hnd]; exact hc)
  rw [← heq, List.mem_toFinset]

/-- **The base from its chunks.** -/
theorem baseOK_of {nH N NT W W2 QU QT aU aT : ℕ} (hU : PrefE nH pU QU N aU)
    (hT : PrefE nH pT QT NT aT) (hN : cntU nH ≤ N) (hNT : (nH + 3) / 6 ≤ NT)
    (hw : omegaB nH W W2 = true) : BaseOK nH N W W2 QU QT := by
  obtain ⟨uL, huL, hPU⟩ := hU
  obtain ⟨tL, htL, hPT⟩ := hT
  simp only [omegaB, Bool.and_eq_true, decide_eq_true_eq] at hw
  obtain ⟨⟨⟨h3, h4⟩, h5⟩, h6⟩ := hw
  refine ⟨uL, tL, huL, ⟨⟨hPU.nd, hPT.nd, ?_, ?_⟩, ⟨rhoOK_of_pref hPU, rhoOK_of_pref hPT⟩,
    fun u hu0 hu => ?_, fun u v hu0 hv0 hu hv => ?_⟩⟩
  · refine mem_iff_of_count hPU.nd (fun x hx => ?_) (by rw [card_uns, huL]; exact hN)
    obtain ⟨a1, a2, a3⟩ := hPU.mem x hx
    simp only [pU, Bool.or_eq_true, beq_iff_eq] at a3
    simp only [uns, mem_filter, mem_Icc]
    exact ⟨⟨a1, a2⟩, a3⟩
  · refine mem_iff_of_count hPT.nd (fun x hx => ?_) (by rw [card_tts, htL]; exact hNT)
    obtain ⟨a1, a2, a3⟩ := hPT.mem x hx
    simp only [pT, beq_iff_eq] at a3
    simp only [tts, mem_filter, mem_Icc]
    exact ⟨⟨a1, a2⟩, a3⟩
  · exact Nat.lt_succ_iff.1 (omega5_lt_of_prod_gt nH (W + 1) h3 h4 u hu0 hu)
  · exact Nat.lt_succ_iff.1 (omega5_mul_lt_of_not_split nH (W2 + 1) h5 h6 u v hu0 hv0 hu hv)

/-- **Sharing a base.** A base for `[1, H]` is a base for every `nH ≤ H`. -/
theorem baseOK_restrict {H nH N W W2 QU QT : ℕ} (hb : BaseOK H N W W2 QU QT) (h : nH ≤ H) :
    BaseOK nH (cntU nH) W W2 QU QT := by
  obtain ⟨uL, tL, -, hd⟩ := hb
  have hv := valid_filter hd.hv h
  refine ⟨uL.filter fun x => decide (x ≤ nH), tL.filter fun x => decide (x ≤ nH), ?_,
    ⟨hv, ⟨fun a x hx => ?_, fun a x hx => ?_⟩, fun u hu0 hu => hd.hW u hu0 (by omega),
      fun u v hu0 hv0 hu hv => hd.hW2 u v hu0 hv0 (by omega) (by omega)⟩⟩
  · rw [← card_uns_eq hv, card_uns]
  · exact hd.hR.1 a x ((List.filter_sublist.drop a).subset hx)
  · exact hd.hR.2 a x ((List.filter_sublist.drop a).subset hx)

/-- Re-deriving the `ω` data at `nH` (after `baseOK_restrict` across a step of `W` or `W2`). -/
theorem baseOK_omega {nH N W W2 W' W2' QU QT : ℕ} (hb : BaseOK nH N W W2 QU QT)
    (hw : omegaB nH W' W2' = true) : BaseOK nH N W' W2' QU QT := by
  obtain ⟨uL, tL, hl, hd⟩ := hb
  simp only [omegaB, Bool.and_eq_true, decide_eq_true_eq] at hw
  obtain ⟨⟨⟨h3, h4⟩, h5⟩, h6⟩ := hw
  exact ⟨uL, tL, hl, ⟨hd.hv, hd.hR,
    fun u hu0 hu => Nat.lt_succ_iff.1 (omega5_lt_of_prod_gt nH (W' + 1) h3 h4 u hu0 hu),
    fun u v hu0 hv0 hu hv =>
      Nat.lt_succ_iff.1 (omega5_mul_lt_of_not_split nH (W2' + 1) h5 h6 u v hu0 hv0 hu hv)⟩⟩

theorem dataOK_of_baseOK {nH N W W2 QU QT : ℕ} (hb : BaseOK nH N W W2 QU QT) :
    ∃ uL tL : List ℕ, uL.length = N ∧ DataOK nH uL tL W W2 QU QT := hb

/-- L10's `baseP` implies `BaseOK` (so old certificates' bases fit the new interface too). -/
theorem baseOK_of_baseP {nH : ℕ} {C : CertP} (h : baseP nH C = true) :
    BaseOK nH C.uL.length C.W C.W2 C.QU C.QT :=
  ⟨C.uL, C.tL, rfl, dataOK_of_baseP h⟩

/-! ## Leaves on top of `BaseOK` (L10's checkers, unchanged) -/

def chkBoxG2 (nL nH N W W2 QU QT m D0 D1 r0 r1 : ℕ) (l : List ℕ) : Bool :=
  (chkTG (max nL (6 * m)) nH N W W2 QU QT m (l.length + 1) D0 D1 r0 r1 l).isSome

def chkBoxP2 (nL nH N W W2 QU QT m D0 D1 r0 r1 : ℕ) (l : List ℕ) : Bool :=
  (chkTP (max nL (6 * m)) nH N W W2 QU QT m (l.length + 1) D0 D1 r0 r1 l).isSome

theorem boxOK_of_chkG2 {nL nH N W W2 QU QT : ℕ} (hb : BaseOK nH N W W2 QU QT)
    {m D0 D1 r0 r1 : ℕ} {l : List ℕ} (h : chkBoxG2 nL nH N W W2 QU QT m D0 D1 r0 r1 l = true) :
    BoxOK nL nH m D0 D1 r0 r1 := by
  obtain ⟨uL, tL, hlen, hd⟩ := hb
  subst hlen
  intro n hnL hnH hm6 A hA hcard h1 h2 h3 h4
  simp only [chkBoxG2, Option.isSome_iff_exists] at h
  obtain ⟨rest, hrest⟩ := h
  exact chkTG_sound hd (show max nL (6 * m) ≤ n by omega) hnH hA hcard m
    _ _ _ _ _ _ _ hrest h1 h2 h3 h4

theorem boxOK_of_chkP2 {nL nH N W W2 QU QT : ℕ} (hb : BaseOK nH N W W2 QU QT)
    {m D0 D1 r0 r1 : ℕ} {l : List ℕ} (h : chkBoxP2 nL nH N W W2 QU QT m D0 D1 r0 r1 l = true) :
    BoxOK nL nH m D0 D1 r0 r1 := by
  obtain ⟨uL, tL, hlen, hd⟩ := hb
  subst hlen
  intro n hnL hnH hm6 A hA hcard h1 h2 h3 h4
  simp only [chkBoxP2, Option.isSome_iff_exists] at h
  obtain ⟨rest, hrest⟩ := h
  exact chkTP_sound hd (show max nL (6 * m) ≤ n by omega) hnH hA hcard m
    _ _ _ _ _ _ _ hrest h1 h2 h3 h4

/-- The statement for one `m` on `[nL, nH]` at every `n`. -/
def StmtM (nL nH m : ℕ) : Prop :=
  ∀ n, nL ≤ n → n ≤ nH → 6 * m ≤ n → ∀ A : Finset ℕ, A ⊆ Icc 1 n → f n < A.card →
    HasCycle A (2 * m + 1)

theorem statement_of_boxOK2 {nL nH N W W2 QU QT m : ℕ} (hb : BaseOK nH N W W2 QU QT)
    (h : BoxOK nL nH m 0 N 0 ((nH + 3) / 6)) : StmtM nL nH m := by
  obtain ⟨uL, tL, hlen, hd⟩ := hb
  subst hlen
  intro n hnL hnH hm6 A hA hcard
  have hv' := valid_filter hd.hv hnH
  have hkc := key_count hA hcard
  have hSlen := S_length hv' hA (n := n)
  have hSle := S_length_le hv' (A := A)
  have hlen' : (uL.filter fun x => decide (x ≤ n)).length ≤ uL.length :=
    List.filter_sublist.length_le
  have hRle : Rr n A ≤ (n + 3) / 6 := by
    rw [← card_tts]; exact card_le_card sdiff_subset
  have hRleH : (n + 3) / 6 ≤ (nH + 3) / 6 := Nat.div_le_div_right (by omega)
  exact hasCycle_of_supplies lemmaGStatement_cn
    (h n hnL hnH hm6 A hA hcard (Nat.zero_le _) (by omega) (Nat.zero_le _) (by omega))

/-! ## Assembling the `m` -/

def StmtR (nL nH a b : ℕ) : Prop := ∀ m, a ≤ m → m ≤ b → StmtM nL nH m

theorem stmtR_one {nL nH m : ℕ} (h : StmtM nL nH m) : StmtR nL nH m m := by
  intro m' h1 h2; rw [show m' = m by omega]; exact h

theorem stmtR_join {nL nH a b c : ℕ} (h1 : StmtR nL nH a c) (h2 : StmtR nL nH (c + 1) b) :
    StmtR nL nH a b := by
  intro m ha hb
  by_cases hc : m ≤ c
  · exact h1 m ha hc
  · exact h2 m (by omega) hb

theorem statement_of_stmtR {nL nH : ℕ} (h : StmtR nL nH 1 (nH / 6)) :
    ∀ n, nL ≤ n → n ≤ nH → ∀ A : Finset ℕ, A ⊆ Icc 1 n → f n < A.card →
      ∀ m, 1 ≤ m → m ≤ n / 6 → HasCycle A (2 * m + 1) := by
  intro n hnL hnH A hA hcard m hm1 hm2
  exact h m hm1 (le_trans hm2 (Nat.div_le_div_right hnH)) n hnL hnH (by omega) A hA hcard

end CnP2
end Erdos883
