import Erdos883.CnTab2

/-!
# C(n), agent L8: a bitset duplicate test for the rank lists (`validB3`, sound for `validB`)
-/

namespace Erdos883
namespace Cn

def nodupBits : List ℕ → ℕ → Bool
  | [], _ => true
  | x :: l, acc => and (Nat.beq (Nat.land 1 (Nat.shiftRight acc x)) 0)
      (nodupBits l (Nat.lor acc (Nat.shiftLeft 1 x)))

theorem nodupBits_sound : ∀ (l : List ℕ) (acc : ℕ), nodupBits l acc = true →
    (∀ y ∈ l, acc.testBit y = false) ∧ l.Nodup := by
  intro l
  induction l with
  | nil => intro _ _; exact ⟨by simp, List.nodup_nil⟩
  | cons x l ih =>
    intro acc h
    simp only [nodupBits, Bool.and_eq_true, pbeq, decide_eq_true_eq] at h
    have hx : acc.testBit x = false := by
      unfold Nat.testBit; simp only [bne_eq_false_iff_eq]; exact h.1
    obtain ⟨h1, h2⟩ := ih _ h.2
    have hb : ∀ y, (Nat.lor acc (Nat.shiftLeft 1 x)).testBit y = (acc.testBit y || decide (x = y)) := by
      intro y
      have : Nat.lor acc (Nat.shiftLeft 1 x) = acc ||| 2 ^ x := by
        show acc ||| 1 <<< x = acc ||| 2 ^ x
        rw [Nat.shiftLeft_eq, Nat.one_mul]
      rw [this, Nat.testBit_or, Nat.testBit_two_pow]
    refine ⟨fun y hy => ?_, List.nodup_cons.2 ⟨fun hxl => ?_, h2⟩⟩
    · rcases List.mem_cons.1 hy with rfl | hy
      · exact hx
      · have := h1 y hy; rw [hb] at this; simp at this; exact this.1
    · have := h1 x hxl; rw [hb] at this; simp at this

def validB3 (n : ℕ) (uL tL : List ℕ) : Bool :=
  nodupBits uL 0 && nodupBits tL 0 &&
    uL.all (fun x => decide (1 ≤ x ∧ x ≤ n) && pU x) &&
    tL.all (fun x => decide (1 ≤ x ∧ x ≤ n) && pT x) &&
    decide (((List.range' 1 n).filter pU).length ≤ uL.length) &&
    decide (((List.range' 1 n).filter pT).length ≤ tL.length)

theorem validB_of_validB3 {n : ℕ} {uL tL : List ℕ} (h : validB3 n uL tL = true) :
    validB n uL tL = true := by
  unfold validB3 at h
  unfold validB
  simp only [Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨⟨⟨⟨⟨decide_eq_true (nodupBits_sound _ _ h1).2, decide_eq_true (nodupBits_sound _ _ h2).2⟩,
    h3⟩, h4⟩, h5⟩, h6⟩

end Cn
end Erdos883
