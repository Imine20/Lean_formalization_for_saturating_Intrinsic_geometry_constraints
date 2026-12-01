import GenericStabilizer.CheckHamiltonianSWStep
import GenericStabilizer.OperatorNormAlgebra
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Algebra.Algebra.Spectrum.Basic

/-!
# Actual exponential conjugation and the convergent commutator expansion

The exponential is taken in the Banach algebra of the actual continuous
Hilbert-space operators.  The Hadamard expansion follows from the commuting
left and right multiplication operators, rather than being postulated as a
formal power series.  This gives exact remainders for a local SW step; their
interaction-norm estimates are separate analytic statements.
-/

namespace GenericStabilizer.OperatorConjugation
open scoped BigOperators
noncomputable section
variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

/-- Left multiplication in the actual Banach algebra. -/
def leftMul (A : B) : B →L[ℂ] B := ContinuousLinearMap.mul ℂ B A

/-- Right multiplication, without an assumption that the algebra is commutative. -/
def rightMul (A : B) : B →L[ℂ] B := (ContinuousLinearMap.mul ℂ B).flip A

@[simp] theorem leftMul_apply (A T : B) : leftMul A T = A * T := rfl
@[simp] theorem rightMul_apply (A T : B) : rightMul A T = T * A := rfl

theorem leftMul_pow_apply (A T : B) (k : ℕ) : (leftMul A ^ k) T = A ^ k * T := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, leftMul_apply, ih, pow_succ', mul_assoc]

theorem rightMul_pow_apply (A T : B) (k : ℕ) : (rightMul A ^ k) T = T * A ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, rightMul_apply, ih, pow_succ, mul_assoc]

theorem exp_leftMul_apply (A T : B) :
    (NormedSpace.exp (leftMul A)) T = NormedSpace.exp A * T := by
  have h₁ := (ContinuousLinearMap.apply ℂ B T).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (leftMul A))
  have h₂ := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A).mul_right T
  apply HasSum.unique h₁
  simpa only [ContinuousLinearMap.apply_apply, smul_apply,
    leftMul_pow_apply, smul_mul_assoc] using h₂

theorem exp_rightMul_apply (A T : B) :
    (NormedSpace.exp (rightMul A)) T = T * NormedSpace.exp A := by
  have h₁ := (ContinuousLinearMap.apply ℂ B T).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (rightMul A))
  have h₂ := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A).mul_left T
  apply HasSum.unique h₁
  simpa only [ContinuousLinearMap.apply_apply, smul_apply,
    rightMul_pow_apply, mul_smul_comm] using h₂

/-- The bounded linear operator whose action is the commutator with A. -/
def commutatorMap (A : B) : B →L[ℂ] B := leftMul A + rightMul (-A)

@[simp] theorem commutatorMap_apply (A T : B) : commutatorMap A T = A * T - T * A := by
  simp [commutatorMap, sub_eq_add_neg]

theorem leftMul_commute_rightMul (A T : B) : Commute (leftMul A) (rightMul T) := by
  ext X
  simp [mul_apply_eq_comp, mul_assoc]

/-- The actual conjugation map equals the exponential of its commutator operator. -/
theorem exp_commutatorMap_apply (A T : B) :
    (NormedSpace.exp (commutatorMap A)) T =
      NormedSpace.exp A * T * NormedSpace.exp (-A) := by
  letI : NormedAlgebra ℚ (B →L[ℂ] B) := NormedAlgebra.restrictScalars ℚ ℂ _
  unfold commutatorMap
  rw [NormedSpace.exp_add_of_commute (leftMul_commute_rightMul A (-A)),
    mul_apply_eq_comp, exp_rightMul_apply, exp_leftMul_apply, mul_assoc]

/-- Convergence of the actual Hadamard commutator expansion. -/
theorem conjugation_hasSum (A T : B) :
    HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • ((commutatorMap A ^ k) T))
      (NormedSpace.exp A * T * NormedSpace.exp (-A)) := by
  have h := (ContinuousLinearMap.apply ℂ B T).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (commutatorMap A))
  simpa only [ContinuousLinearMap.apply_apply, smul_apply,
    exp_commutatorMap_apply] using h

/-- The genuine first-order tail, with its convergent series, not a formal remainder. -/
theorem conjugation_first_tail_hasSum (A T : B) :
    HasSum (fun k : ℕ => (((k + 1).factorial : ℂ)⁻¹) •
      ((commutatorMap A ^ (k + 1)) T))
      (NormedSpace.exp A * T * NormedSpace.exp (-A) - T) := by
  simpa using (hasSum_nat_add_iff' 1).mpr (conjugation_hasSum A T)

/-- The genuine second-order tail after subtracting the linear commutator. -/
theorem conjugation_second_tail_hasSum (A T : B) :
    HasSum (fun k : ℕ => (((k + 2).factorial : ℂ)⁻¹) •
      ((commutatorMap A ^ (k + 2)) T))
      (NormedSpace.exp A * T * NormedSpace.exp (-A) - T - (A * T - T * A)) := by
  have h := (hasSum_nat_add_iff' 2).mpr (conjugation_hasSum A T)
  simpa [Finset.sum_range_succ, sub_add_eq_sub_sub] using h

theorem commutatorMap_norm_apply_le (A T : B) :
    ‖commutatorMap A T‖ ≤ 2 * ‖A‖ * ‖T‖ := by
  rw [commutatorMap_apply]
  calc
    _ ≤ ‖A * T‖ + ‖T * A‖ := norm_sub_le _ _
    _ ≤ ‖A‖ * ‖T‖ + ‖T‖ * ‖A‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = _ := by ring

/-- A basic domination bound for every actual iterated commutator. -/
theorem commutatorMap_pow_norm_le (A T : B) (k : ℕ) :
    ‖(commutatorMap A ^ k) T‖ ≤ (2 * ‖A‖) ^ k * ‖T‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact (commutatorMap_norm_apply_le A _).trans <| by
      calc
        2 * ‖A‖ * ‖(commutatorMap A ^ k) T‖ ≤
            2 * ‖A‖ * ((2 * ‖A‖) ^ k * ‖T‖) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
        _ = (2 * ‖A‖) ^ (k + 1) * ‖T‖ := by rw [pow_succ']; ring

end
end GenericStabilizer.OperatorConjugation

namespace GenericStabilizer.CoherentPauliLift
open CSSHilbert FractionalDimension PauliInteractionNorm
open scoped BigOperators
noncomputable section
variable {n : ℕ} {C : BinaryStabilizer n}

/-- The actual finite-dimensional operator exponential. -/
def physicalExp (A : Module.End ℂ (Hilbert n)) : Module.End ℂ (Hilbert n) :=
  (NormedSpace.exp (LinearMap.toContinuousLinearMap A)).toLinearMap

theorem physicalExp_neg_mul (A : Module.End ℂ (Hilbert n)) :
    physicalExp (-A) * physicalExp A = 1 := by
  letI : NormedAlgebra ℚ (Hilbert n →L[ℂ] Hilbert n) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  apply LinearMap.toContinuousLinearMap.injective
  change NormedSpace.exp (-LinearMap.toContinuousLinearMap A) *
    NormedSpace.exp (LinearMap.toContinuousLinearMap A) = 1
  have h := NormedSpace.exp_add_of_commute
    (Commute.refl (LinearMap.toContinuousLinearMap A)).neg_left
  simpa only [neg_add_cancel, NormedSpace.exp_zero] using h.symm

theorem physicalExp_mul_neg (A : Module.End ℂ (Hilbert n)) :
    physicalExp A * physicalExp (-A) = 1 := by
  simpa only [neg_neg] using physicalExp_neg_mul (-A)

theorem physicalExp_star (A : Module.End ℂ (Hilbert n)) :
    star (physicalExp A) = physicalExp (star A) := by
  apply LinearMap.toContinuousLinearMap.injective
  change star (NormedSpace.exp (LinearMap.toContinuousLinearMap A)) =
    NormedSpace.exp (star (LinearMap.toContinuousLinearMap A))
  exact NormedSpace.star_exp _

/-- Exponentiating the constructed anti-self-adjoint generator is genuinely unitary. -/
theorem physicalExp_unitary (A : Module.End ℂ (Hilbert n)) (hA : star A = -A) :
    physicalExp A ∈ unitary (Module.End ℂ (Hilbert n)) := by
  rw [Unitary.mem_iff, physicalExp_star, hA]
  exact ⟨physicalExp_neg_mul A, physicalExp_mul_neg A⟩

/-- The same operator as an explicit two-sided unit. -/
def physicalExpUnit (A : Module.End ℂ (Hilbert n)) : (Module.End ℂ (Hilbert n))ˣ where
  val := physicalExp A
  inv := physicalExp (-A)
  val_inv := physicalExp_mul_neg A
  inv_val := physicalExp_neg_mul A

/-- Actual conjugation, in the physical endomorphism algebra. -/
def physicalConjugate (A T : Module.End ℂ (Hilbert n)) : Module.End ℂ (Hilbert n) :=
  physicalExp A * T * physicalExp (-A)

/-- The exact conjugation preserves the full spectrum, including zero. -/
theorem physicalConjugate_spectrum (A T : Module.End ℂ (Hilbert n)) :
    spectrum ℂ (physicalConjugate A T) = spectrum ℂ T := by
  exact spectrum.units_conjugate (u := physicalExpUnit A)

theorem physicalConjugate_self (A T : Module.End ℂ (Hilbert n))
    (hA : star A = -A) (hT : star T = T) :
    star (physicalConjugate A T) = physicalConjugate A T := by
  simp only [physicalConjugate, star_mul, physicalExp_star, star_neg, hA, hT, neg_neg,
    mul_assoc]

/-- The true first-order conjugation remainder. -/
def physicalFirstRemainder (A T : Module.End ℂ (Hilbert n)) : Module.End ℂ (Hilbert n) :=
  physicalConjugate A T - T

/-- The true remainder after removing the first commutator. -/
def physicalSecondRemainder (A T : Module.End ℂ (Hilbert n)) : Module.End ℂ (Hilbert n) :=
  physicalConjugate A T - T - (A * T - T * A)

/-- One exact SW rotation.  The residual terms are concrete exponential tails. -/
theorem physicalConjugate_SW_identity (L : CoherentPauliLift C)
    (G : GeneratingPresentation C) (J u : Finset (Fin G.generatorCount)) (hu : u ⊆ J)
    (V D : Module.End ℂ (Hilbert n)) (hself : star V = V) (hV : HasCheckSyndrome L G u V) :
    let A := localSWGenerator L G J u V
    physicalConjugate (-A) (checkHamiltonian L G + D + V) =
      checkHamiltonian L G + D + localBlockDiagonal L G J V +
        physicalSecondRemainder (-A) (checkHamiltonian L G) +
        physicalFirstRemainder (-A) D + physicalFirstRemainder (-A) V := by
  dsimp only
  have h := localSW_equation L G J u hu V hself hV
  unfold physicalSecondRemainder physicalFirstRemainder physicalConjugate
  rw [← h]
  noncomm_ring

end
end GenericStabilizer.CoherentPauliLift
