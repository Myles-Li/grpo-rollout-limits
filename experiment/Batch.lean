import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/- Numerical bridge from the ideal 7/8 rule to a batch of iid prompts.
   All means and variances here are of the raw scalar update. -/
namespace BinaryBatch

theorem counts : 168 + 280 = 448 ∧ 7*168 + 8*280 = 3416 ∧
    427*8 = 3416 ∧ 488*7 = 3416 := by decide

-- h is the full row, u the short row after deleting one of eight answers.
-- The long correction is made on the same count row.
theorem restore (h u : ℝ) :
    (168*u + 280*((h-(3/8)*u)/(5/8)))/448 = h := by ring

theorem batchMean (a b m : ℝ)
    (mixture : (3/8)*a + (5/8)*b = m) :
    (168*a + 280*b)/448 = m := by rw [← mixture]; ring

-- If v7,v8 are conditional variances given size, the mixture has
-- additional between-size variance. Independence makes the variance
-- of the equal-weight batched sum the expression on the left below.
theorem fixedCounts (a b v7 v8 vFull : ℝ)
    (budget : (61/8) * ((3/8)*v7 + (5/8)*v8 + (3/8)*(5/8)*(a-b)^2)
       ≤ (11/10)*8*vFull) :
    (168*v7 + 280*v8)/448^2 ≤ (11/10)*(vFull/427) := by
  linarith only [budget, sq_nonneg (a-b)]

-- Per-answer reduction in a mixed group. The two sums are inputs.
theorem signedSums (w successes failures meanYes meanNo yesCount noCount : ℝ)
    (yes : successes = yesCount*meanYes)
    (no : failures = noCount*meanNo)
    (ys : yesCount ≠ 0) (ns : noCount ≠ 0) :
    w/2 * (successes/yesCount - failures/noCount) = w*(meanYes-meanNo)/2 := by
  rw [yes,no,mul_div_cancel_left₀ _ ys,mul_div_cancel_left₀ _ ns]
  ring

#print axioms counts
#print axioms restore
#print axioms batchMean
#print axioms fixedCounts
#print axioms signedSums
end BinaryBatch
