import GenericStabilizer.PerturbationScalarSmallness

/-! The convergence smallness condition is proved before each physical step.
Only conditional step estimates are consumed; there is no circular assumption
of the full recurrence whose smallness is being established. -/
namespace GenericStabilizer.PerturbationScalarFlow
open PerturbationWeightSchedule
open scoped BigOperators
noncomputable section

theorem series_bound_of_envelope {ε Q w : ℝ} (hε : 0 ≤ ε) (hQ0 : 0 ≤ Q)
    (hQ : Q ≤ 1/4) (m : ℕ) (hw : w ≤ ε*Q^m) :
    8*Real.exp 1*w/loss 1 m ≤ 16*Real.exp 1*polynomialConstant 2*ε := by
  have hL := loss_pos 1 (by norm_num) m
  have hInv : 1/loss 1 m ≤ 2*((m : ℝ)+2)^2 := by
    simpa using inverse_loss_power_le 1 (by norm_num) 1 m
  have hp := uniform_polynomial_point 2 m Q hQ0 hQ
  have hmono := mul_le_mul_of_nonneg_right hw (one_div_pos.mpr hL).le
  have hpoly := mul_le_mul_of_nonneg_left hInv (by positivity : 0 ≤ ε*Q^m)
  have hproduct : w/loss 1 m ≤ 2*polynomialConstant 2*ε := by
    calc
      _ = w*(1/loss 1 m) := by ring
      _ ≤ (ε*Q^m)*(1/loss 1 m) := hmono
      _ ≤ (ε*Q^m)*(2*((m : ℝ)+2)^2) := hpoly
      _ = 2*ε*(((m : ℝ)+2)^2*Q^m) := by ring
      _ ≤ 2*ε*polynomialConstant 2 := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := by ring
  have hh := mul_le_mul_of_nonneg_left hproduct (by positivity : 0 ≤ 8*Real.exp 1)
  convert hh using 1 <;> ring

structure StepEstimates (C : ℝ) (v w d R vp old late : ℕ → ℝ) (m : ℕ) : Prop where
  remainder : R m ≤ C *
    (w m * (v m+w m)/loss 1 m + d m*(w m)^2/(loss 1 m)^2)
  untruncated : vp m ≤ 8*d m*w m/loss 1 m + R m
  perturbation : v (m+1) ≤ vp m
  offDiagonal : w (m+1) ≤ old m*w m + 24*late m*w m/loss 1 m + 3*R m
  diagonal : d (m+1) ≤ d m + 2*v m

structure ConditionalRecurrence (ε C : ℝ) (v w d R vp old late : ℕ → ℝ) : Prop where
  v_zero : v 0 ≤ ε
  w_zero : w 0 ≤ ε
  d_zero : d 0 ≤ 0
  w_nonneg : ∀ m, 0 ≤ w m
  step : ∀ m, 8*Real.exp 1*w m/loss 1 m ≤ 1/2 → StepEstimates C v w d R vp old late m

variable (ε C O : ℝ) (v w d R vp old late : ℕ → ℝ)
variable (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hC : 0 ≤ C) (hO : 0 ≤ O)
variable (hQ : contractionConstant C O*ε ≤ 1/4)
variable (hsmallSeries : 16*Real.exp 1*polynomialConstant 2*ε ≤ 1/2)
variable (hc : ConditionalRecurrence ε C v w d R vp old late)
variable (hold : ∀ m, (∀ i ≤ m,
  v i ≤ ε*(contractionConstant C O*ε)^i*envelopeCoefficient i) → old m ≤ O*ε)
variable (hlate : ∀ m, (∀ i ≤ m,
  v i ≤ ε*(contractionConstant C O*ε)^i*envelopeCoefficient i) →
  late m/loss 1 m ≤ lateConstant*ε)

include hε hε1 hC hO hQ hsmallSeries hc hold hlate in
/-- Each induction step first proves its own series condition from the previous
layer envelope, then invokes the actual conditional step theorem. -/
theorem bootstrap_envelopes (m : ℕ) :
    w m ≤ ε*(contractionConstant C O*ε)^m ∧
    v m ≤ ε*(contractionConstant C O*ε)^m*envelopeCoefficient m ∧
    d m ≤ 2*ε*(∑ i ∈ Finset.range m, envelopeCoefficient i*(contractionConstant C O*ε)^i) := by
  let Q := contractionConstant C O*ε
  have hK := contractionConstant_bounds hC hO
  have hQ0 : 0 ≤ Q := mul_nonneg hK.1.le hε
  change w m ≤ ε*Q^m ∧ v m ≤ ε*Q^m*envelopeCoefficient m ∧
    d m ≤ 2*ε*(∑ i ∈ Finset.range m, envelopeCoefficient i * Q^i)
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => simpa using And.intro hc.w_zero (And.intro hc.v_zero hc.d_zero)
    | succ m =>
      have hm := ih m (Nat.lt_succ_self m)
      have hseries := series_bound_of_envelope hε hQ0 hQ m hm.1
      have hstep := hc.step m (hseries.trans hsmallSeries)
      have hvall (i : ℕ) (hi : i ≤ m) : v i ≤ ε*Q^i*envelopeCoefficient i :=
        (ih i (Nat.lt_succ_of_le hi)).2.1
      have hd : d m ≤ diagonalConstant*ε := by
        have hs := envelope_sum_le Q hQ0 hQ (Finset.range m)
        have hh := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2*ε)
        unfold diagonalConstant
        nlinarith [hm.2.2]
      have hloss : 0 < loss 1 m := loss_pos 1 (by norm_num) m
      have hρ : 1 ≤ 1/loss 1 m := by
        exact (le_div_iff₀ hloss).mpr (by simpa using unit_loss_le_one m)
      have hnl := nonlinear_loss_bounds Q hQ0 hQ m
      have hR : R m ≤ remainderConstant C * ε^2 * Q^m := by
        apply remainder_le hε hε1 (pow_nonneg hQ0 m) (envelopeCoefficient_pos m).le
          (one_div_pos.mpr hloss).le hC diagonalConstant_pos.le
          (by have := polynomialConstant_pos 4; positivity)
          (hc.w_nonneg m) hm.2.1 hm.1 hd
        · simpa only [div_eq_mul_inv, one_mul, mul_assoc] using hnl.1
        · simpa only [div_eq_mul_inv, one_mul, inv_pow] using hnl.2
        · convert hstep.remainder using 1 <;> ring
      have hvp : vp m ≤ ε*Q^(m+1)*envelopeCoefficient (m+1) := by
        have hh := scalar_step_v_le hε (pow_nonneg hQ0 m) hρ
          diagonalConstant_pos.le (remainderConstant_nonneg hC) (hc.w_nonneg m)
          hd hm.1 hR hK.2.1 (by
            convert hstep.untruncated using 1 <;> ring)
        convert hh using 1 <;> simp only [envelopeCoefficient_succ, pow_succ, Q] <;> ring
      have hws : w (m+1) ≤ ε*Q^(m+1) := by
        have hh := scalar_step_w_le hε (pow_nonneg hQ0 m) hO lateConstant_pos.le
          (hc.w_nonneg m) hm.1 (hold m hvall)
          (by simpa only [div_eq_mul_inv, one_mul] using hlate m hvall)
          hR hK.2.2 (by convert hstep.offDiagonal using 1 <;> ring)
        convert hh using 1 <;> simp only [pow_succ, Q] <;> ring
      refine ⟨hws, (hstep.perturbation).trans hvp, ?_⟩
      rw [Finset.sum_range_succ]
      have hh := hstep.diagonal
      nlinarith [hm.2.2, hm.2.1]

include hε hε1 hC hO hQ hsmallSeries hc hold hlate in
/-- The unconditional recurrence is a consequence of the bootstrap, not its premise. -/
theorem recurrence_of_conditional : Recurrence ε C v w d R vp old late := by
  have hQ0 := mul_nonneg (contractionConstant_bounds hC hO).1.le hε
  have hsmall (m : ℕ) : 8*Real.exp 1*w m/loss 1 m ≤ 1/2 := by
    have hw := (bootstrap_envelopes ε C O v w d R vp old late hε hε1 hC hO hQ
      hsmallSeries hc hold hlate m).1
    exact (series_bound_of_envelope hε hQ0 hQ m hw).trans hsmallSeries
  exact {
    v_zero := hc.v_zero
    w_zero := hc.w_zero
    d_zero := hc.d_zero
    w_nonneg := hc.w_nonneg
    remainder := fun m => (hc.step m (hsmall m)).remainder
    untruncated := fun m => (hc.step m (hsmall m)).untruncated
    perturbation := fun m => (hc.step m (hsmall m)).perturbation
    offDiagonal := fun m => (hc.step m (hsmall m)).offDiagonal
    diagonal := fun m => (hc.step m (hsmall m)).diagonal }

end
end GenericStabilizer.PerturbationScalarFlow
