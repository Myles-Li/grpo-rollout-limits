import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/- Finite identities for sequential categorical answers at a fixed prompt.
   p is the first law and q a conditional kernel. The zero score identities
   are hypotheses. No differentiability, RNG or optimizer claims. -/
namespace AnswerPair
open Finset
variable {A B : Type} [Fintype A] [Fintype B]

theorem total (p : A → ℝ) (q : A → B → ℝ)
    (hp : ∑ a, p a = 1) (hq : ∀ a, ∑ b, q a b = 1) :
    ∑ a, ∑ b, p a * q a b = 1 := by
  simp_rw [← mul_sum, hq, mul_one]
  exact hp

-- The probability of the correct sequence uses the true first symbol.
theorem correct [DecidableEq A] [DecidableEq B]
    (p : A → ℝ) (q : A → B → ℝ) (i : A) (j : B) :
    (∑ a, ∑ b, if a = i ∧ b = j then p a * q a b else 0) = p i * q i j := by
  rw [sum_eq_single i]
  · simp
  · intro a _ ha
    simp [ha]
  · simp

-- A sum of the two selected log scores is centered under the joint law.
theorem centered (p : A → ℝ) (q : A → B → ℝ) (u : A → ℝ) (v : A → B → ℝ)
    (hq : ∀ a, ∑ b, q a b = 1)
    (hu : ∑ a, p a * u a = 0) (hv : ∀ a, ∑ b, q a b * v a b = 0) :
    ∑ a, ∑ b, p a * q a b * (u a + v a b) = 0 := by
  refine Eq.trans (sum_congr rfl ?_) hu
  intro a _
  calc
    _ = ∑ b, ((p a * u a) * q a b + p a * (q a b * v a b)) := by
      apply sum_congr rfl
      intro b _
      ring
    _ = p a * u a := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, hq, hv]; ring

-- Split the two event sums before dividing by any class probability.
theorem failure [DecidableEq A] [DecidableEq B]
    (p : A → ℝ) (q : A → B → ℝ) (u : A → ℝ) (v : A → B → ℝ)
    (hq : ∀ a, ∑ b, q a b = 1)
    (hu : ∑ a, p a * u a = 0) (hv : ∀ a, ∑ b, q a b * v a b = 0)
    (i : A) (j : B) :
    (∑ a, ∑ b, if a = i ∧ b = j then 0 else p a * q a b * (u a + v a b))
      = -(p i * q i j * (u i + v i j)) := by
  have hs := correct p (fun a b => q a b * (u a + v a b)) i j
  rw [← mul_assoc] at hs
  apply eq_neg_of_add_eq_zero_left
  rw [← hs, ← sum_add_distrib]
  refine Eq.trans (sum_congr rfl ?_) (centered p q u v hq hu hv)
  intro a _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro b _
  split <;> simp [mul_assoc]

#print axioms total
#print axioms correct
#print axioms centered
#print axioms failure
end AnswerPair
