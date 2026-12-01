import GenericStabilizer.PauliInteractionNorm
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.CStarAlgebra.Basic

/-!
# Norm algebra for the actual finite-dimensional physical operators

All bounds use the Hilbert-space operator norm already used for the actual
Pauli expansion. Self-adjoint idempotents are contractions by the C-star
identity, including both a local vacuum projector and its complement.
-/

namespace GenericStabilizer.PauliInteractionNorm

open CSSHilbert FractionalDimension
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ}
variable (T U : Module.End ℂ (Hilbert n))

@[simp] theorem operatorNorm_zero : operatorNorm (0 : Module.End ℂ (Hilbert n)) = 0 := by
  simp [operatorNorm]

@[simp] theorem operatorNorm_neg : operatorNorm (-T) = operatorNorm T := by
  simp [operatorNorm]

theorem operatorNorm_add_le : operatorNorm (T + U) ≤ operatorNorm T + operatorNorm U := by
  simp only [operatorNorm, map_add]
  exact norm_add_le _ _

theorem operatorNorm_sub_le : operatorNorm (T - U) ≤ operatorNorm T + operatorNorm U := by
  simp only [operatorNorm, map_sub]
  exact norm_sub_le _ _

theorem operatorNorm_mul_le : operatorNorm (T * U) ≤ operatorNorm T * operatorNorm U := by
  change ‖(LinearMap.toContinuousLinearMap T) * (LinearMap.toContinuousLinearMap U)‖ ≤ _
  exact norm_mul_le _ _

theorem operatorNorm_sum_le {ι : Type*} (s : Finset ι)
    (A : ι → Module.End ℂ (Hilbert n)) :
    operatorNorm (∑ i ∈ s, A i) ≤ ∑ i ∈ s, operatorNorm (A i) := by
  simp only [operatorNorm, map_sum]
  exact norm_sum_le _ _

theorem operatorNorm_commutator_le :
    operatorNorm (T * U - U * T) ≤ 2 * operatorNorm T * operatorNorm U := by
  calc
    operatorNorm (T * U - U * T) ≤ operatorNorm (T * U) + operatorNorm (U * T) :=
      operatorNorm_sub_le _ _
    _ ≤ operatorNorm T * operatorNorm U + operatorNorm U * operatorNorm T :=
      add_le_add (operatorNorm_mul_le T U) (operatorNorm_mul_le U T)
    _ = 2 * operatorNorm T * operatorNorm U := by ring

/-- Every actual self-adjoint idempotent is a Hilbert-space contraction. -/
theorem operatorNorm_projection_le (hself : star T = T) (hsq : T * T = T) :
    operatorNorm T ≤ 1 := by
  have hp : IsStarProjection T := ⟨hsq, hself⟩
  exact IsStarProjection.norm_le (LinearMap.toContinuousLinearMap T)
    (LinearMap.isStarProjection_toContinuousLinearMap_iff.mpr hp)

/-- Its actual orthogonal complement obeys the same bound. -/
theorem operatorNorm_complement_projection_le (hself : star T = T) (hsq : T * T = T) :
    operatorNorm (1 - T) ≤ 1 := by
  have hp : IsStarProjection T := ⟨hsq, hself⟩
  exact IsStarProjection.norm_le (LinearMap.toContinuousLinearMap (1 - T))
    (LinearMap.isStarProjection_toContinuousLinearMap_iff.mpr hp.one_sub)

theorem operatorNorm_mul_left_contraction (hT : operatorNorm T ≤ 1) :
    operatorNorm (T * U) ≤ operatorNorm U := by
  calc
    _ ≤ operatorNorm T * operatorNorm U := operatorNorm_mul_le T U
    _ ≤ 1 * operatorNorm U := mul_le_mul_of_nonneg_right hT (operatorNorm_nonneg U)
    _ = operatorNorm U := one_mul _

theorem operatorNorm_mul_right_contraction (hU : operatorNorm U ≤ 1) :
    operatorNorm (T * U) ≤ operatorNorm T := by
  calc
    _ ≤ operatorNorm T * operatorNorm U := operatorNorm_mul_le T U
    _ ≤ operatorNorm T * 1 := mul_le_mul_of_nonneg_left hU (operatorNorm_nonneg T)
    _ = operatorNorm T := mul_one _

theorem operatorNorm_sandwich_le (hT : operatorNorm T ≤ 1) :
    operatorNorm (T * U * T) ≤ operatorNorm U :=
  (operatorNorm_mul_right_contraction (T * U) T hT).trans
    (operatorNorm_mul_left_contraction T U hT)

/-- A coarse, fully proved local block-diagonal bound sufficient for iteration. -/
theorem operatorNorm_blockDiagonal_le (hself : star T = T) (hsq : T * T = T) :
    operatorNorm (T * U * T + (1 - T) * U * (1 - T)) ≤ 2 * operatorNorm U := by
  calc
    _ ≤ operatorNorm (T * U * T) + operatorNorm ((1 - T) * U * (1 - T)) :=
      operatorNorm_add_le _ _
    _ ≤ operatorNorm U + operatorNorm U := add_le_add
      (operatorNorm_sandwich_le T U (operatorNorm_projection_le T hself hsq))
      (operatorNorm_sandwich_le (1 - T) U (operatorNorm_complement_projection_le T hself hsq))
    _ = 2 * operatorNorm U := by ring

/-- The local SW numerator is bounded without assuming any ambient spectral theorem. -/
theorem operatorNorm_projection_commutator_le (hself : star T = T) (hsq : T * T = T) :
    operatorNorm (T * U - U * T) ≤ 2 * operatorNorm U := by
  calc
    _ ≤ operatorNorm (T * U) + operatorNorm (U * T) := operatorNorm_sub_le _ _
    _ ≤ operatorNorm U + operatorNorm U := add_le_add
      (operatorNorm_mul_left_contraction T U (operatorNorm_projection_le T hself hsq))
      (operatorNorm_mul_right_contraction U T (operatorNorm_projection_le T hself hsq))
    _ = 2 * operatorNorm U := by ring

end
end GenericStabilizer.PauliInteractionNorm
