import GenericStabilizer.PerturbationLateWeights

/-! The scalar envelope for the finite perturbative flow. The first layer has
coefficient one; each later layer carries precisely the preceding weight loss. -/
namespace GenericStabilizer.PerturbationScalarFlow
open PerturbationWeightSchedule
open scoped BigOperators
noncomputable section

def envelopeCoefficient : ℕ → ℝ
  | 0 => 1
  | m + 1 => 1 / loss 1 m

@[simp] theorem envelopeCoefficient_zero : envelopeCoefficient 0 = 1 := rfl
@[simp] theorem envelopeCoefficient_succ (m : ℕ) :
    envelopeCoefficient (m+1) = 1 / loss 1 m := rfl

theorem envelopeCoefficient_ge_one (m : ℕ) : 1 ≤ envelopeCoefficient m := by
  cases m with
  | zero => simp
  | succ m =>
    rw [envelopeCoefficient_succ, inverse_loss_eq]
    norm_num
    have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
    nlinarith

theorem envelopeCoefficient_pos (m : ℕ) : 0 < envelopeCoefficient m :=
  lt_of_lt_of_le (by norm_num) (envelopeCoefficient_ge_one m)

theorem envelopeCoefficient_le (m : ℕ) :
    envelopeCoefficient m ≤ 2 * ((m : ℝ)+2)^2 := by
  cases m with
  | zero => norm_num
  | succ m =>
    rw [envelopeCoefficient_succ, inverse_loss_eq]
    push_cast
    norm_num
    have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
    nlinarith

theorem envelopeCoefficient_le_old (m : ℕ) :
    envelopeCoefficient m ≤ 8 * ((m : ℝ)+1)^2 := by
  have h := envelopeCoefficient_le m
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  nlinarith

theorem unit_loss_le_one (m : ℕ) : loss 1 m ≤ 1 := by
  have h := envelopeCoefficient_ge_one (m+1)
  rw [envelopeCoefficient_succ] at h
  have hh := (le_div_iff₀ (loss_pos 1 (by norm_num) m)).mp h
  simpa only [one_mul] using hh

theorem envelope_sum_le (Q : ℝ) (hQ : 0 ≤ Q) (hQ1 : Q ≤ 1/4)
    (S : Finset ℕ) :
    (∑ m ∈ S, envelopeCoefficient m * Q^m) ≤ 2 * polynomialConstant 2 := by
  calc
    _ ≤ ∑ m ∈ S, 2 * (((m : ℝ)+2)^2 * Q^m) := by
      apply Finset.sum_le_sum
      intro m hm
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_right (envelopeCoefficient_le m) (pow_nonneg hQ m)
    _ = 2 * ∑ m ∈ S, ((m : ℝ)+2)^2 * Q^m := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (uniform_polynomial_sum 2 Q hQ hQ1 S) (by norm_num)

/-- The two polynomial losses appearing in the actual nonlinear remainder. -/
theorem nonlinear_loss_bounds (Q : ℝ) (hQ : 0 ≤ Q) (hQ1 : Q ≤ 1/4) (m : ℕ) :
    Q^m * (envelopeCoefficient m + 1) / loss 1 m ≤ 6 * polynomialConstant 4 ∧
    Q^m / (loss 1 m)^2 ≤ 4 * polynomialConstant 4 := by
  have hL : 0 < loss 1 m := loss_pos 1 (by norm_num) m
  have hInv : 1 / loss 1 m ≤ 2 * ((m : ℝ)+2)^2 := by
    simpa using inverse_loss_power_le 1 (by norm_num) 1 m
  have hInv0 : 0 ≤ 1 / loss 1 m := le_of_lt (one_div_pos.mpr hL)
  have hb := envelopeCoefficient_le m
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  have hp : 1 ≤ ((m : ℝ)+2)^2 := by nlinarith
  have hb1 : envelopeCoefficient m + 1 ≤ 3 * ((m : ℝ)+2)^2 := by linarith
  have hprod := mul_le_mul hb1 hInv hInv0 (by positivity : 0 ≤ 3 * ((m : ℝ)+2)^2)
  have hsquare := pow_le_pow_left₀ hInv0 hInv 2
  have hpoint := uniform_polynomial_point 4 m Q hQ hQ1
  have hfirst := mul_le_mul_of_nonneg_left hprod (pow_nonneg hQ m)
  have hsecond := mul_le_mul_of_nonneg_left hsquare (pow_nonneg hQ m)
  constructor
  · calc
      Q^m * (envelopeCoefficient m + 1) / loss 1 m =
          Q^m * ((envelopeCoefficient m + 1) * (1 / loss 1 m)) := by ring
      _ ≤ Q^m * ((3*((m : ℝ)+2)^2) * (2*((m : ℝ)+2)^2)) := hfirst
      _ = 6 * (((m : ℝ)+2)^4 * Q^m) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpoint (by norm_num)
  · calc
      Q^m / (loss 1 m)^2 = Q^m * (1 / loss 1 m)^2 := by ring
      _ ≤ Q^m * (2*((m : ℝ)+2)^2)^2 := hsecond
      _ = 4 * (((m : ℝ)+2)^4 * Q^m) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpoint (by norm_num)

end
end GenericStabilizer.PerturbationScalarFlow
