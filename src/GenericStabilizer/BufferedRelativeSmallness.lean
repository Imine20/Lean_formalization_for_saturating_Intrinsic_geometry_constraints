import GenericStabilizer.PerturbationScalarSmallness

/-! The final relative-form coefficient includes the fixed graph shell factor.
The uniform perturbation threshold retains that factor explicitly. -/
namespace GenericStabilizer.BufferedRelativeSmallness
open PerturbationScalarFlow
noncomputable section

def relativeThreshold (ε₀ shell : ℝ) : ℝ :=
  min ε₀ (1/(1+8*diagonalConstant*shell))

theorem relativeThreshold_pos {ε₀ shell : ℝ} (hε₀ : 0 < ε₀) (hS : 0 ≤ shell) :
    0 < relativeThreshold ε₀ shell := by
  have hD := diagonalConstant_pos
  unfold relativeThreshold
  positivity

theorem relativeThreshold_le (ε₀ shell : ℝ) : relativeThreshold ε₀ shell ≤ ε₀ := min_le_left _ _

theorem relative_coefficient_le_quarter {ε ε₀ shell d : ℝ}
    (hε : 0 ≤ ε) (hS : 0 ≤ shell) (hsmall : ε ≤ relativeThreshold ε₀ shell)
    (hd : d ≤ diagonalConstant*ε) : 2*d*shell ≤ 1/4 := by
  have hD := diagonalConstant_pos
  have hs : ε ≤ 1/(1+8*diagonalConstant*shell) :=
    hsmall.trans (min_le_right _ _)
  have hh := (le_div_iff₀ (by positivity : 0 < 1+8*diagonalConstant*shell)).mp hs
  have hx := mul_le_mul_of_nonneg_right hd hS
  nlinarith

end
end GenericStabilizer.BufferedRelativeSmallness
