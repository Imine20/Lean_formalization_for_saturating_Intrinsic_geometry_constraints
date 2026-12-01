import GenericStabilizer.LocalProjectorIndistinguishability
import GenericStabilizer.OperatorNormAlgebra

/-! Quantitative scalar control for the actual nonzero local vacuum. -/
namespace GenericStabilizer.PauliInteractionNorm
open CSSHilbert
noncomputable section
variable {n : ℕ}

@[simp] theorem operatorNorm_eq_zero_iff (T : Module.End ℂ (Hilbert n)) :
    operatorNorm T = 0 ↔ T = 0 := by
  rw [operatorNorm, norm_eq_zero]
  constructor
  · intro h
    exact congrArg (fun A : Hilbert n →L[ℂ] Hilbert n => A.toLinearMap) h
  · rintro rfl
    rfl

@[simp] theorem operatorNorm_one : operatorNorm (1 : Module.End ℂ (Hilbert n)) = 1 := by
  change ‖(1 : Hilbert n →L[ℂ] Hilbert n)‖ = 1
  exact norm_one

/-- A nonzero actual orthogonal projector has norm exactly one. -/
theorem operatorNorm_projection_eq_one (T : Module.End ℂ (Hilbert n))
    (hself : star T = T) (hsq : T * T = T) (hne : T ≠ 0) : operatorNorm T = 1 := by
  have hp : 0 < operatorNorm T := lt_of_le_of_ne (operatorNorm_nonneg T)
    (Ne.symm (fun h => hne ((operatorNorm_eq_zero_iff T).mp h)))
  have hu := operatorNorm_projection_le T hself hsq
  have hm := operatorNorm_mul_le T T
  rw [hsq] at hm
  nlinarith
end
end GenericStabilizer.PauliInteractionNorm

namespace GenericStabilizer.LocalProjectorNorm
open CSSHilbert FractionalDimension CoherentPauliLift LocalProjectorIndistinguishability PauliInteractionNorm
noncomputable section
variable {n : ℕ} {C : BinaryStabilizer n}
variable (K : CoherentPauliLift C) (G : GeneratingPresentation C)

theorem localProjector_ne_zero (J : Finset (Fin G.generatorCount)) : localCheckProjector K G J ≠ 0 := by
  intro hz
  have h := localProjector_mul_global K G J
  rw [hz, zero_mul] at h
  exact projector_ne_zero K h.symm

theorem localProjector_norm_eq_one (J : Finset (Fin G.generatorCount)) :
    operatorNorm (localCheckProjector K G J) = 1 :=
  operatorNorm_projection_eq_one _ (localCheckProjector_self K G J)
    (localCheckProjector_sq K G J) (localProjector_ne_zero K G J)

/-- The compression scalar is controlled by the original physical operator norm. -/
theorem compression_scalar_norm_le (J : Finset (Fin G.generatorCount))
    (T : Module.End ℂ (Hilbert n)) (c : ℂ)
    (hc : localCheckProjector K G J * T * localCheckProjector K G J = c • localCheckProjector K G J) :
    ‖c‖ ≤ operatorNorm T := by
  have h := operatorNorm_sandwich_le (localCheckProjector K G J) T
    (operatorNorm_projection_le _ (localCheckProjector_self K G J) (localCheckProjector_sq K G J))
  rw [hc, operatorNorm_smul, localProjector_norm_eq_one, mul_one] at h
  exact h

theorem centered_operator_norm_le (J : Finset (Fin G.generatorCount))
    (T : Module.End ℂ (Hilbert n)) (c : ℂ)
    (hc : localCheckProjector K G J * T * localCheckProjector K G J = c • localCheckProjector K G J) :
    operatorNorm (T - c • 1) ≤ 2 * operatorNorm T := by
  have hn := compression_scalar_norm_le K G J T c hc
  have h := operatorNorm_sub_le T (c • 1)
  rw [operatorNorm_smul, operatorNorm_one, mul_one] at h
  linarith

/-- For a block-diagonal term the centered operator annihilates the local vacuum. -/
theorem centered_mul_localProjector_zero (J : Finset (Fin G.generatorCount))
    (T : Module.End ℂ (Hilbert n)) (c : ℂ)
    (hc : localCheckProjector K G J * T * localCheckProjector K G J = c • localCheckProjector K G J)
    (hcomm : localCheckProjector K G J * T = T * localCheckProjector K G J) :
    (T - c • 1) * localCheckProjector K G J = 0 := by
  have he : T * localCheckProjector K G J = c • localCheckProjector K G J := by
    rw [hcomm, mul_assoc, localCheckProjector_sq] at hc
    exact hc
  rw [sub_mul, he, smul_mul_assoc, one_mul, sub_self]

end
end GenericStabilizer.LocalProjectorNorm
