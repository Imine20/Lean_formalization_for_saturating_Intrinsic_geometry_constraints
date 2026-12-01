import GenericStabilizer.PerturbationScalarError

/-! A positive, size-independent perturbation threshold satisfying all scalar
smallness conditions used in the finite iteration. -/
namespace GenericStabilizer.PerturbationScalarFlow
open PerturbationWeightSchedule
noncomputable section

def smallnessThreshold (C O : ℝ) : ℝ :=
  min 1 (min (1/(4*contractionConstant C O))
    (min (1/(4*diagonalConstant)) (1/(32*Real.exp 1*polynomialConstant 2))))

theorem smallnessThreshold_pos {C O : ℝ} (hC : 0 ≤ C) (hO : 0 ≤ O) :
    0 < smallnessThreshold C O := by
  have hK := (contractionConstant_bounds hC hO).1
  have hD := diagonalConstant_pos
  have hB := polynomialConstant_pos 2
  unfold smallnessThreshold
  positivity

theorem smallnessThreshold_bounds {ε C O : ℝ} (hC : 0 ≤ C) (hO : 0 ≤ O)
    (hsmall : ε ≤ smallnessThreshold C O) :
    ε ≤ 1 ∧ contractionConstant C O*ε ≤ 1/4 ∧
      diagonalConstant*ε ≤ 1/4 ∧
      16*Real.exp 1*polynomialConstant 2*ε ≤ 1/2 := by
  have hK := (contractionConstant_bounds hC hO).1
  have hD := diagonalConstant_pos
  have hB := polynomialConstant_pos 2
  have hh := le_min_iff.mp hsmall
  have hk := le_min_iff.mp hh.2
  have hd := le_min_iff.mp hk.2
  refine ⟨hh.1, ?_, ?_, ?_⟩
  · have hx := (le_div_iff₀ (by positivity : 0 < 4*contractionConstant C O)).mp hk.1
    nlinarith
  · have hx := (le_div_iff₀ (by positivity : 0 < 4*diagonalConstant)).mp hd.1
    nlinarith
  · have hx := (le_div_iff₀ (by positivity : 0 < 32*Real.exp 1*polynomialConstant 2)).mp hd.2
    nlinarith

end
end GenericStabilizer.PerturbationScalarFlow
