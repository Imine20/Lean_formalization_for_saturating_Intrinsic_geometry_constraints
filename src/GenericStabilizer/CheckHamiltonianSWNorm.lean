import GenericStabilizer.CheckHamiltonianSWStep
import GenericStabilizer.OperatorNormAlgebra

/-! Actual Hilbert operator-norm bounds for the constructed local SW maps. -/
namespace GenericStabilizer.CoherentPauliLift
open CSSHilbert FractionalDimension PauliInteractionNorm
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {C : BinaryStabilizer n}
variable (L : CoherentPauliLift C) (G : GeneratingPresentation C)

theorem localCheckProjector_norm_le (J : Finset (Fin G.generatorCount)) :
    operatorNorm (localCheckProjector L G J) ≤ 1 :=
  operatorNorm_projection_le _ (localCheckProjector_self L G J) (localCheckProjector_sq L G J)

theorem localBlockDiagonal_norm_le (J : Finset (Fin G.generatorCount))
    (V : Module.End ℂ (Hilbert n)) :
    operatorNorm (localBlockDiagonal L G J V) ≤ 2 * operatorNorm V :=
  operatorNorm_blockDiagonal_le _ V (localCheckProjector_self L G J) (localCheckProjector_sq L G J)

/-- The actual energy denominator gives the local SW operator bound, with
zero divided by zero interpreted by the already constructed empty-syndrome case. -/
theorem localSWGenerator_norm_le_div (J u : Finset (Fin G.generatorCount))
    (V : Module.End ℂ (Hilbert n)) :
    operatorNorm (localSWGenerator L G J u V) ≤ 2 * operatorNorm V / (u.card : ℝ) := by
  rw [localSWGenerator, operatorNorm_smul]
  have hnorm : ‖((u.card : ℂ)⁻¹)‖ = (u.card : ℝ)⁻¹ := by simp
  rw [hnorm]
  calc
    _ ≤ (u.card : ℝ)⁻¹ * (2 * operatorNorm V) :=
      mul_le_mul_of_nonneg_left
        (operatorNorm_projection_commutator_le _ V
          (localCheckProjector_self L G J) (localCheckProjector_sq L G J)) (by positivity)
    _ = _ := by ring

/-- A uniform local bound, independent of the size of the full system. -/
theorem localSWGenerator_norm_le (J u : Finset (Fin G.generatorCount))
    (V : Module.End ℂ (Hilbert n)) :
    operatorNorm (localSWGenerator L G J u V) ≤ 2 * operatorNorm V := by
  by_cases hu : u = ∅
  · subst u
    simp only [localSWGenerator, Finset.card_empty, Nat.cast_zero, inv_zero, zero_smul,
      operatorNorm_zero]
    exact mul_nonneg (by norm_num) (operatorNorm_nonneg V)
  · have hcard : 1 ≤ (u.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hu)
    exact (localSWGenerator_norm_le_div L G J u V).trans
      (div_le_self (mul_nonneg (by norm_num) (operatorNorm_nonneg V)) hcard)

end
end GenericStabilizer.CoherentPauliLift
