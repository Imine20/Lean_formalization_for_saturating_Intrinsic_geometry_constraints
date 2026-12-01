import GenericStabilizer.PerturbationScalarSmallness

/-! An explicit finite stopping index makes the remaining perturbation
exponentially small in the local-generation cutoff. -/
namespace GenericStabilizer.PerturbationScalarFlow
open PerturbationWeightSchedule
open scoped BigOperators
noncomputable section

theorem polynomial_half_point (p m : ℕ) :
    ((m : ℝ)+2)^p*(1/2 : ℝ)^m ≤ polynomialConstant p := by
  have hs := shifted_polynomial_geometric_summable p (1/2) (by norm_num) (by norm_num)
  have hh := hs.sum_le_tsum ({m} : Finset ℕ) (fun i _ => by positivity)
  simp only [Finset.sum_singleton] at hh
  unfold polynomialConstant
  linarith

theorem envelope_geometric_bound (Q : ℝ) (hQ : 0 ≤ Q) (hQ1 : Q ≤ 1/4) (m : ℕ) :
    envelopeCoefficient m*Q^m ≤ 2*polynomialConstant 2*(1/2 : ℝ)^m := by
  have hb := envelopeCoefficient_le m
  have hp : Q^m ≤ (1/4 : ℝ)^m := pow_le_pow_left₀ hQ hQ1 m
  have hb0 := (envelopeCoefficient_pos m).le
  have hh := polynomial_half_point 2 m
  calc
    _ ≤ (2*((m : ℝ)+2)^2)*(1/4 : ℝ)^m := mul_le_mul hb hp (pow_nonneg hQ m) (by positivity)
    _ = 2*(((m : ℝ)+2)^2*(1/2 : ℝ)^m)*(1/2 : ℝ)^m := by
      rw [show (1/4 : ℝ) = (1/2)*(1/2) by norm_num, mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by norm_num)) (by positivity)

def stoppingIndex (ds : ℝ) : ℕ := ⌈ds/(2*Real.log 2)⌉₊

theorem half_pow_stopping (ds : ℝ) :
    (1/2 : ℝ)^(stoppingIndex ds) ≤ Real.exp (-ds/2) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm : ds/(2*Real.log 2) ≤ (stoppingIndex ds : ℝ) := Nat.le_ceil _
  have hmul := (div_le_iff₀ (by positivity : 0 < 2*Real.log 2)).mp hm
  have he : Real.exp (-Real.log 2) = (1/2 : ℝ) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 2)]
    norm_num
  rw [← he, ← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  nlinarith

theorem envelope_stopping (Q ds : ℝ) (hQ : 0 ≤ Q) (hQ1 : Q ≤ 1/4) :
    envelopeCoefficient (stoppingIndex ds)*Q^(stoppingIndex ds) ≤
      2*polynomialConstant 2*Real.exp (-ds/2) := by
  have hB := polynomialConstant_pos 2
  exact (envelope_geometric_bound Q hQ hQ1 _).trans
    (mul_le_mul_of_nonneg_left (half_pow_stopping ds) (by positivity))

end
end GenericStabilizer.PerturbationScalarFlow
