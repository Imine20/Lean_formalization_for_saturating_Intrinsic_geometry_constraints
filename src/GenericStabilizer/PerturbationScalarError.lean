import GenericStabilizer.PerturbationScalarFlow

/-! Explicit bounds on the untruncated next layer, finite error accumulation,
and the exponential-series smallness parameter. -/
namespace GenericStabilizer.PerturbationScalarFlow
open PerturbationWeightSchedule
open scoped BigOperators
noncomputable section
variable (ε C O : ℝ) (v w d R vp old late : ℕ → ℝ)
variable (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hC : 0 ≤ C) (hO : 0 ≤ O)
variable (hQ : contractionConstant C O * ε ≤ 1/4)
variable (hrec : Recurrence ε C v w d R vp old late)
variable (hold : ∀ m, (∀ i ≤ m,
  v i ≤ ε * (contractionConstant C O * ε)^i * envelopeCoefficient i) → old m ≤ O*ε)
variable (hlate : ∀ m, (∀ i ≤ m,
  v i ≤ ε * (contractionConstant C O * ε)^i * envelopeCoefficient i) →
  late m / loss 1 m ≤ lateConstant*ε)

include hε hε1 hC hO hQ hrec hold hlate in
theorem remainder_uniform (m : ℕ) :
    R m ≤ remainderConstant C * ε^2 * (contractionConstant C O*ε)^m := by
  have hK := contractionConstant_bounds hC hO
  have hQ0 := mul_nonneg hK.1.le hε
  have hm := flow_envelopes ε C O v w d R vp old late hε hε1 hC hO hQ hrec hold hlate m
  have hd := diagonal_uniform ε C O v w d R vp old late hε hε1 hC hO hQ hrec hold hlate m
  have hL := loss_pos 1 (by norm_num) m
  have hnl := nonlinear_loss_bounds _ hQ0 hQ m
  apply remainder_le hε hε1 (pow_nonneg hQ0 m) (envelopeCoefficient_pos m).le
    (one_div_pos.mpr hL).le hC diagonalConstant_pos.le
    (by have := polynomialConstant_pos 4; positivity)
    (hrec.w_nonneg m) hm.2.1 hm.1 hd
  · simpa only [div_eq_mul_inv, one_mul, mul_assoc] using hnl.1
  · simpa only [div_eq_mul_inv, one_mul, inv_pow] using hnl.2
  · convert hrec.remainder m using 1 <;> ring

include hε hε1 hC hO hQ hrec hold hlate in
theorem untruncated_uniform (m : ℕ) :
    vp m ≤ ε*(contractionConstant C O*ε)^(m+1)*envelopeCoefficient (m+1) := by
  have hK := contractionConstant_bounds hC hO
  have hQ0 := mul_nonneg hK.1.le hε
  have hm := flow_envelopes ε C O v w d R vp old late hε hε1 hC hO hQ hrec hold hlate m
  have hd := diagonal_uniform ε C O v w d R vp old late hε hε1 hC hO hQ hrec hold hlate m
  have hR := remainder_uniform ε C O v w d R vp old late hε hε1 hC hO hQ hrec hold hlate m
  have hL := loss_pos 1 (by norm_num) m
  have hρ : 1 ≤ 1/loss 1 m :=
    (le_div_iff₀ hL).mpr (by simpa using unit_loss_le_one m)
  have hh := scalar_step_v_le hε (pow_nonneg hQ0 m) hρ diagonalConstant_pos.le
    (remainderConstant_nonneg hC) (hrec.w_nonneg m) hd hm.1 hR hK.2.1
    (by convert hrec.untruncated m using 1 <;> ring)
  convert hh using 1 <;> simp only [envelopeCoefficient_succ, pow_succ] <;> ring

include hε hε1 hC hO hQ hrec hold hlate in
/-- Error is bounded uniformly in every finite iteration count. -/
theorem accumulated_error_bound (N ds : ℝ) (hN : 0 ≤ N) (hds : 0 ≤ ds)
    (e : ℕ → ℝ) (he0 : e 0 ≤ N*Real.exp (-ds)*ε)
    (he : ∀ m, e (m+1) ≤ e m + N*Real.exp (-(weight 1 (m+1))*ds)*vp m)
    (m : ℕ) : e m ≤ 2*polynomialConstant 2*N*ε*Real.exp (-ds/2) := by
  let Q := contractionConstant C O*ε
  let F := N*Real.exp (-ds/2)
  have hK := contractionConstant_bounds hC hO
  have hQ0 : 0 ≤ Q := mul_nonneg hK.1.le hε
  have hF : 0 ≤ F := mul_nonneg hN (Real.exp_pos _).le
  have hpartial (m : ℕ) : e m ≤ F*ε*(∑ i ∈ Finset.range (m+1), envelopeCoefficient i*Q^i) := by
    induction m with
    | zero =>
      have hexp : Real.exp (-ds) ≤ Real.exp (-ds/2) := Real.exp_le_exp.mpr (by linarith)
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hN) hε
      simpa [F] using he0.trans hh
    | succ m ih =>
      have hvp := untruncated_uniform ε C O v w d R vp old late hε hε1 hC hO hQ hrec hold hlate m
      have hb0 := (envelopeCoefficient_pos (m+1)).le
      have hweight := weight_lower 1 (by norm_num) (m+1)
      have hexp : Real.exp (-(weight 1 (m+1))*ds) ≤ Real.exp (-ds/2) := by
        apply Real.exp_le_exp.mpr
        nlinarith [mul_le_mul_of_nonneg_right hweight hds]
      have hinc : N*Real.exp (-(weight 1 (m+1))*ds)*vp m ≤
          F*(ε*Q^(m+1)*envelopeCoefficient (m+1)) := by
        calc
          _ ≤ N*Real.exp (-(weight 1 (m+1))*ds)*
              (ε*Q^(m+1)*envelopeCoefficient (m+1)) :=
            mul_le_mul_of_nonneg_left hvp (by positivity)
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp hN) (by positivity)
      rw [Finset.sum_range_succ]
      have hm := he m
      nlinarith
  have hs := envelope_sum_le Q hQ0 hQ (Finset.range (m+1))
  have hh := mul_le_mul_of_nonneg_left hs (mul_nonneg hF hε)
  calc
    e m ≤ F*ε*(∑ i ∈ Finset.range (m+1), envelopeCoefficient i*Q^i) := hpartial m
    _ ≤ F*ε*(2*polynomialConstant 2) := hh
    _ = _ := by dsimp [F]; ring

include hε hε1 hC hO hQ hrec hold hlate in
theorem series_parameter_bound (m : ℕ) :
    8*Real.exp 1*w m/loss 1 m ≤ 16*Real.exp 1*polynomialConstant 2*ε := by
  have hK := contractionConstant_bounds hC hO
  have hQ0 := mul_nonneg hK.1.le hε
  have hm := (flow_envelopes ε C O v w d R vp old late hε hε1 hC hO hQ hrec hold hlate m).1
  have hL := loss_pos 1 (by norm_num) m
  have hInv : 1/loss 1 m ≤ 2*((m : ℝ)+2)^2 := by
    simpa using inverse_loss_power_le 1 (by norm_num) 1 m
  have hp := uniform_polynomial_point 2 m _ hQ0 hQ
  have hmono := mul_le_mul_of_nonneg_right hm (one_div_pos.mpr hL).le
  have hpoly := mul_le_mul_of_nonneg_left hInv (by positivity : 0 ≤ ε*(contractionConstant C O*ε)^m)
  have hproduct : w m/loss 1 m ≤ 2*polynomialConstant 2*ε := by
    calc
      _ = w m*(1/loss 1 m) := by ring
      _ ≤ (ε*(contractionConstant C O*ε)^m)*(1/loss 1 m) := hmono
      _ ≤ (ε*(contractionConstant C O*ε)^m)*(2*((m : ℝ)+2)^2) := hpoly
      _ = 2*ε*(((m : ℝ)+2)^2*(contractionConstant C O*ε)^m) := by ring
      _ ≤ 2*ε*polynomialConstant 2 := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := by ring
  have hh := mul_le_mul_of_nonneg_left hproduct (by positivity : 0 ≤ 8*Real.exp 1)
  convert hh using 1 <;> ring

end
end GenericStabilizer.PerturbationScalarFlow
