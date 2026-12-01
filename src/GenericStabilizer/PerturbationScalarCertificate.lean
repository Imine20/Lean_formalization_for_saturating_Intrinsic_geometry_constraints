import GenericStabilizer.PerturbationScalarHistory
import GenericStabilizer.PerturbationScalarStopping

/-! The scalar flow certificate consumes actual historical sums. Its constants
are independent of system size, stopping time, and the perturbation itself. -/
namespace GenericStabilizer.PerturbationScalarFlow
open PerturbationWeightSchedule
open scoped BigOperators
noncomputable section

structure Control (ε C O : ℝ) (v w d R vp : ℕ → ℝ) : Prop where
  offDiagonal : ∀ m, w m ≤ ε*(contractionConstant C O*ε)^m
  perturbation : ∀ m, v m ≤ ε*(contractionConstant C O*ε)^m*envelopeCoefficient m
  diagonal : ∀ m, d m ≤ diagonalConstant*ε
  diagonal_small : ∀ m, d m ≤ 1/4
  remainder : ∀ m, R m ≤ remainderConstant C*ε^2*(contractionConstant C O*ε)^m
  untruncated : ∀ m, vp m ≤ ε*(contractionConstant C O*ε)^(m+1)*envelopeCoefficient (m+1)
  series_small : ∀ m, 8*Real.exp 1*w m/loss 1 m ≤ 1/2
  stopped : ∀ ds, v (stoppingIndex ds) ≤ 2*polynomialConstant 2*ε*Real.exp (-ds/2)

/-- Actual polynomial locality kernels imply the full uniform finite-flow
control, rather than being replaced by a hypothesized contraction estimate. -/
theorem exists_uniform_flow_control (C Ck : ℝ) (hC : 0 ≤ C) (hCk : 0 ≤ Ck)
    (p : ℕ) (M : ℝ → ℝ)
    (hM0 : ∀ t, 0 < t → 0 ≤ M t)
    (hM : ∀ t, 0 < t → M t ≤ Ck*(1+(1/t)^p)) :
    ∃ O ε₀ : ℝ, 0 < O ∧ 0 < ε₀ ∧
      ∀ ε, 0 ≤ ε → ε ≤ ε₀ → ∀ (v w d R vp old late : ℕ → ℝ),
      Recurrence ε C v w d R vp old late →
      (∀ m, old m ≤ ∑ i ∈ oldIndices m, 2*v i*M (weight 1 i-weight 1 (m+1))) →
      (∀ m, late m ≤ ∑ i ∈ lateIndices m, 2*v i) →
      Control ε C O v w d R vp ∧
      ∀ (N ds : ℝ), 0 ≤ N → 0 ≤ ds → ∀ (e : ℕ → ℝ),
      e 0 ≤ N*Real.exp (-ds)*ε →
      (∀ m, e (m+1) ≤ e m + N*Real.exp (-(weight 1 (m+1))*ds)*vp m) →
      ∀ m, e m ≤ 2*polynomialConstant 2*N*ε*Real.exp (-ds/2) := by
  obtain ⟨O,hO,hOldBound⟩ := exists_history_constant Ck hCk p M hM0 hM
  refine ⟨O,smallnessThreshold C O,hO,smallnessThreshold_pos hC hO.le,?_⟩
  intro ε hε hsmall v w d R vp old late hrec hOld hLate
  have hsmall' := smallnessThreshold_bounds hC hO.le hsmall
  have hQ0 := mul_nonneg (contractionConstant_bounds hC hO.le).1.le hε
  have hold : ∀ m, (∀ i ≤ m,
      v i ≤ ε*(contractionConstant C O*ε)^i*envelopeCoefficient i) → old m ≤ O*ε := by
    intro m hv
    exact (hOld m).trans (hOldBound ε _ hε hQ0 hsmall'.2.1 m v hv)
  have hlate : ∀ m, (∀ i ≤ m,
      v i ≤ ε*(contractionConstant C O*ε)^i*envelopeCoefficient i) →
      late m/loss 1 m ≤ lateConstant*ε := by
    intro m hv
    exact (div_le_div_of_nonneg_right (hLate m) (loss_pos 1 (by norm_num) m).le).trans
      (late_history_bound hε hQ0 hsmall'.2.1 m hv)
  have hf := flow_envelopes ε C O v w d R vp old late hε hsmall'.1 hC hO.le
    hsmall'.2.1 hrec hold hlate
  have hd := diagonal_uniform ε C O v w d R vp old late hε hsmall'.1 hC hO.le
    hsmall'.2.1 hrec hold hlate
  constructor
  · refine ⟨fun m => (hf m).1, fun m => (hf m).2.1, hd,
      fun m => (hd m).trans hsmall'.2.2.1, ?_, ?_, ?_, ?_⟩
    · exact remainder_uniform ε C O v w d R vp old late hε hsmall'.1 hC hO.le
        hsmall'.2.1 hrec hold hlate
    · exact untruncated_uniform ε C O v w d R vp old late hε hsmall'.1 hC hO.le
        hsmall'.2.1 hrec hold hlate
    · intro m
      exact (series_parameter_bound ε C O v w d R vp old late hε hsmall'.1 hC hO.le
        hsmall'.2.1 hrec hold hlate m).trans hsmall'.2.2.2
    · intro ds
      have hh := mul_le_mul_of_nonneg_left
        (envelope_stopping _ ds hQ0 hsmall'.2.1) hε
      calc
        v (stoppingIndex ds) ≤ ε*(contractionConstant C O*ε)^(stoppingIndex ds)*
            envelopeCoefficient (stoppingIndex ds) := (hf _).2.1
        _ = ε*(envelopeCoefficient (stoppingIndex ds)*(contractionConstant C O*ε)^(stoppingIndex ds)) := by ring
        _ ≤ ε*(2*polynomialConstant 2*Real.exp (-ds/2)) := hh
        _ = _ := by ring
  · intro N ds hN hds e he0 he m
    exact accumulated_error_bound ε C O v w d R vp old late hε hsmall'.1 hC hO.le
      hsmall'.2.1 hrec hold hlate N ds hN hds e he0 he m

end
end GenericStabilizer.PerturbationScalarFlow
