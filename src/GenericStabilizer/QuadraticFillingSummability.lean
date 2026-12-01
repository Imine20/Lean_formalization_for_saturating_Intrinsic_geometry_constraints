import GenericStabilizer.QuadraticFillingRecurrence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Quantitative bounds for polynomially weighted exponential sums. -/
namespace GenericStabilizer.QuadraticFillingSummability
open scoped BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem polynomial_absorption (k : ℕ) (x s : ℝ) (hx : 0 ≤ x) (hs : 0 < s) :
    x^k * Real.exp (-2*s*x) ≤
      ((k.factorial : ℝ) / s^k) * Real.exp (-s*x) := by
  have hfac : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hp : (s*x)^k ≤ Real.exp (s*x) * (k.factorial : ℝ) :=
    (div_le_iff₀ hfac).mp (Real.pow_div_factorial_le_exp (s*x) (mul_nonneg hs.le hx) k)
  have hsPow : 0 < s^k := pow_pos hs k
  calc
    x^k * Real.exp (-2*s*x) =
        ((s*x)^k / s^k) * Real.exp (-2*s*x) := by
      rw [mul_pow]
      field_simp
    _ ≤ ((Real.exp (s*x) * (k.factorial : ℝ)) / s^k) * Real.exp (-2*s*x) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hp hsPow.le)
        (Real.exp_pos _).le
    _ = ((k.factorial : ℝ) / s^k) * (Real.exp (s*x) * Real.exp (-2*s*x)) := by ring
    _ = ((k.factorial : ℝ) / s^k) * Real.exp (-s*x) := by
      rw [← Real.exp_add]
      congr 2
      ring

theorem inverse_geometric_bound (s : ℝ) (hs : 0 < s) :
    (1 - Real.exp (-s))⁻¹ ≤ 1 + 1/s := by
  have he : 0 < Real.exp s := Real.exp_pos _
  have hd : 0 < Real.exp s - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hs)
  have hse : s ≤ Real.exp s - 1 := by linarith [Real.add_one_le_exp s]
  calc
    (1 - Real.exp (-s))⁻¹ = 1 + 1/(Real.exp s - 1) := by
      rw [Real.exp_neg]
      field_simp
      ring
    _ ≤ 1 + 1/s := add_le_add le_rfl (one_div_le_one_div_of_le hs hse)

theorem finite_geometric_sum_bound (S : Finset ℕ) (s : ℝ) (hs : 0 < s) :
    ∑ t ∈ S, Real.exp (-s*((t : ℝ)+1)) ≤ 1+1/s := by
  have he0 := (Real.exp_pos (-s)).le
  have he1 : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  calc
    ∑ t ∈ S, Real.exp (-s*((t : ℝ)+1)) ≤ ∑ t ∈ S, Real.exp (-s*(t : ℝ)) := by
      apply Finset.sum_le_sum
      intro t _
      apply Real.exp_le_exp.mpr
      nlinarith
    _ = ∑ t ∈ S, (Real.exp (-s))^t := by
      apply Finset.sum_congr rfl
      intro t _
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    _ ≤ (1-Real.exp (-s))⁻¹ :=
      sum_le_hasSum S (fun t _ => pow_nonneg he0 t)
        (hasSum_geometric_of_lt_one he0 he1)
    _ ≤ _ := inverse_geometric_bound s hs

theorem finite_polynomial_sum_bound (S : Finset ℕ) (k : ℕ) (s : ℝ) (hs : 0 < s) :
    ∑ t ∈ S, ((t : ℝ)+1)^k * Real.exp (-2*s*((t : ℝ)+1)) ≤
      ((k.factorial : ℝ)/s^k) * (1+1/s) := by
  calc
    _ ≤ ∑ t ∈ S, ((k.factorial : ℝ)/s^k) * Real.exp (-s*((t : ℝ)+1)) := by
      apply Finset.sum_le_sum
      intro t _
      exact polynomial_absorption k _ s (by positivity) hs
    _ = ((k.factorial : ℝ)/s^k) * ∑ t ∈ S, Real.exp (-s*((t : ℝ)+1)) := by
      rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (finite_geometric_sum_bound S s hs) (by positivity)

end
end GenericStabilizer.QuadraticFillingSummability
