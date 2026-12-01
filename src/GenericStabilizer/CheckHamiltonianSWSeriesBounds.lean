import GenericStabilizer.CheckHamiltonianSWConjugation
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Geometric domination of the actual commutator expansion

The loss of exponential locality in a nested commutator produces the factor
r^r.  The factorial in the actual convergent exponential series compensates
for this factor.  These estimates apply to any proved bound on the individual
commutators; they do not assume a perturbative stability conclusion.
-/
namespace GenericStabilizer.OperatorConjugation
open scoped BigOperators
noncomputable section

/-- The elementary exponential-series estimate needed in place of Stirling. -/
theorem nat_pow_div_factorial_le (k : ℕ) :
    (k : ℝ) ^ k / (k.factorial : ℝ) ≤ (Real.exp 1) ^ k := by
  have h := Real.pow_div_factorial_le_exp (x := (k : ℝ)) (by positivity) k
  simpa only [← Real.exp_nat_mul, mul_one] using h

/-- Factorial cancellation is uniform over all commutator orders. -/
theorem scaled_pow_div_factorial_le (c : ℝ) (hc : 0 ≤ c) (k : ℕ) :
    (c * (k : ℝ)) ^ k / (k.factorial : ℝ) ≤ (Real.exp 1 * c) ^ k := by
  calc
    _ = c ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ)) := by rw [mul_pow]; ring
    _ ≤ c ^ k * (Real.exp 1) ^ k :=
      mul_le_mul_of_nonneg_left (nat_pow_div_factorial_le k) (pow_nonneg hc k)
    _ = _ := by rw [mul_pow]; ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A factorial-weighted vector term is bounded by the corresponding geometric term. -/
theorem factorial_smul_norm_le (X : ℕ → E) (c M : ℝ) (hc : 0 ≤ c) (hM : 0 ≤ M)
    (hX : ∀ k, ‖X k‖ ≤ (c * (k : ℝ)) ^ k * M) (k : ℕ) :
    ‖((k.factorial : ℂ)⁻¹) • X k‖ ≤ (Real.exp 1 * c) ^ k * M := by
  rw [norm_smul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (k.factorial : ℝ)⁻¹ * ((c * (k : ℝ)) ^ k * M) :=
      mul_le_mul_of_nonneg_left (hX k) (by positivity)
    _ = ((c * (k : ℝ)) ^ k / (k.factorial : ℝ)) * M := by ring
    _ ≤ (Real.exp 1 * c) ^ k * M :=
      mul_le_mul_of_nonneg_right (scaled_pow_div_factorial_le c hc k) hM

/-- The geometric majorant for the tail starting at any chosen order. -/
theorem geometric_tail_hasSum (q M : ℝ) (hq : 0 ≤ q) (hsmall : q < 1) (r : ℕ) :
    HasSum (fun k : ℕ => q ^ (k + r) * M) (q ^ r * M / (1 - q)) := by
  have h := (hasSum_geometric_of_lt_one hq hsmall).mul_right (q ^ r * M)
  convert h using 1
  · ext k
    rw [pow_add]
    ring
  · ring

/-- Any convergent tail obeys the sharp geometric majorant obtained above. -/
theorem factorial_tail_norm_le (X : ℕ → E) (c M : ℝ) (hc : 0 ≤ c) (hM : 0 ≤ M)
    (hsmall : Real.exp 1 * c < 1)
    (hX : ∀ k, ‖X k‖ ≤ (c * (k : ℝ)) ^ k * M)
    (r : ℕ) {S : E}
    (hS : HasSum (fun k : ℕ => (((k + r).factorial : ℂ)⁻¹) • X (k + r)) S) :
    ‖S‖ ≤ (Real.exp 1 * c) ^ r * M / (1 - Real.exp 1 * c) := by
  apply hS.norm_le_of_bounded
    (geometric_tail_hasSum (Real.exp 1 * c) M (by positivity) hsmall r)
  intro k
  exact factorial_smul_norm_le X c M hc hM hX (k + r)

/-- Absolute convergence follows from the same estimates and completeness. -/
theorem factorial_series_summable [CompleteSpace E] (X : ℕ → E) (c M : ℝ)
    (hc : 0 ≤ c) (hM : 0 ≤ M) (hsmall : Real.exp 1 * c < 1)
    (hX : ∀ k, ‖X k‖ ≤ (c * (k : ℝ)) ^ k * M) :
    Summable (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • X k) := by
  apply ((hasSum_geometric_of_lt_one (show 0 ≤ Real.exp 1 * c by positivity)
    hsmall).mul_right M).summable.of_norm_bounded
  exact factorial_smul_norm_le X c M hc hM hX

section BanachAlgebra
variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

/-- The actual first conjugation tail, under the finite-order commutator estimates. -/
theorem conjugation_first_tail_norm_le (A T : B) (c M : ℝ) (hc : 0 ≤ c) (hM : 0 ≤ M)
    (hsmall : Real.exp 1 * c < 1)
    (hiter : ∀ k : ℕ, ‖(commutatorMap A ^ k) T‖ ≤ (c * (k : ℝ)) ^ k * M) :
    ‖NormedSpace.exp A * T * NormedSpace.exp (-A) - T‖ ≤
      (Real.exp 1 * c) * M / (1 - Real.exp 1 * c) := by
  simpa using factorial_tail_norm_le (fun k => (commutatorMap A ^ k) T) c M hc hM
    hsmall hiter 1 (conjugation_first_tail_hasSum A T)

/-- The actual second conjugation tail, which supplies the quadratic SW error. -/
theorem conjugation_second_tail_norm_le (A T : B) (c M : ℝ) (hc : 0 ≤ c) (hM : 0 ≤ M)
    (hsmall : Real.exp 1 * c < 1)
    (hiter : ∀ k : ℕ, ‖(commutatorMap A ^ k) T‖ ≤ (c * (k : ℝ)) ^ k * M) :
    ‖NormedSpace.exp A * T * NormedSpace.exp (-A) - T - (A * T - T * A)‖ ≤
      (Real.exp 1 * c) ^ 2 * M / (1 - Real.exp 1 * c) := by
  exact factorial_tail_norm_le (fun k => (commutatorMap A ^ k) T) c M hc hM
    hsmall hiter 2 (conjugation_second_tail_hasSum A T)

end BanachAlgebra
end
end GenericStabilizer.OperatorConjugation
