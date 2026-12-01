import GenericStabilizer.CheckHamiltonianLocalSupport
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Actual operator norms of the physical Pauli expansion

The norm is the standard operator norm of the continuous linear map induced
by the actual finite-dimensional Hilbert-space endomorphism. The normalized
Fourier/trace coefficient is bounded by that norm using the computational
orthonormal basis. No norm-comparison bound is supplied as an input.
-/

namespace GenericStabilizer.PauliInteractionNorm

open CSSHilbert FractionalDimension
open CoherentPauliLift.LocalSupport
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ}

/-- The actual Hilbert-space operator norm, using finite-dimensional continuity. -/
def operatorNorm (T : Module.End ℂ (Hilbert n)) : ℝ :=
  ‖LinearMap.toContinuousLinearMap T‖

theorem operatorNorm_nonneg (T : Module.End ℂ (Hilbert n)) : 0 ≤ operatorNorm T := norm_nonneg _

theorem operatorNorm_smul (a : ℂ) (T : Module.End ℂ (Hilbert n)) :
    operatorNorm (a • T) = ‖a‖ * operatorNorm T := by
  simp only [operatorNorm, map_smul, norm_smul]

theorem ket_eq_single (y : Bits n) : ket y = EuclideanSpace.single y (1 : ℂ) := by
  ext x
  simp [ket, PiLp.single_apply, Pi.single_apply, eq_comm]

theorem norm_ket (y : Bits n) : ‖ket y‖ = 1 := by
  rw [ket_eq_single]
  simp only [EuclideanSpace.single, PiLp.norm_single, norm_one]

/-- Each actual matrix coefficient is bounded by the operator norm. -/
theorem entry_norm_le (T : Module.End ℂ (Hilbert n)) (x y : Bits n) :
    ‖entry T x y‖ ≤ operatorNorm T := by
  calc
    ‖entry T x y‖ ≤ ‖T (ket y)‖ := PiLp.norm_apply_le _ _
    _ ≤ ‖LinearMap.toContinuousLinearMap T‖ * ‖ket y‖ :=
      (LinearMap.toContinuousLinearMap T).le_opNorm _
    _ = operatorNorm T := by rw [norm_ket, mul_one]; rfl

theorem norm_sign (a : F2) : ‖sign a‖ = 1 := by
  by_cases h : a = 0 <;> simp [sign, h]

/-- Every coefficient of the exact Pauli expansion is at most the true norm. -/
theorem pauliCoeff_norm_le (T : Module.End ℂ (Hilbert n)) (a b : Bits n) :
    ‖pauliCoeff T a b‖ ≤ operatorNorm T := by
  have hN : (0 : ℝ) < Fintype.card (Bits n) := by
    exact_mod_cast Fintype.card_pos (α := Bits n)
  have hs : ‖∑ y : Bits n, sign (dot b y) * entry T (y + a) y‖ ≤
      (Fintype.card (Bits n) : ℝ) * operatorNorm T := by
    calc
      _ ≤ ∑ y : Bits n, ‖sign (dot b y) * entry T (y + a) y‖ := norm_sum_le _ _
      _ ≤ ∑ _y : Bits n, operatorNorm T := by
        apply Finset.sum_le_sum
        intro y hy
        rw [norm_mul, norm_sign, one_mul]
        exact entry_norm_le T _ _
      _ = (Fintype.card (Bits n) : ℝ) * operatorNorm T := by simp
  calc
    ‖pauliCoeff T a b‖ = (Fintype.card (Bits n) : ℝ)⁻¹ *
        ‖∑ y : Bits n, sign (dot b y) * entry T (y + a) y‖ := by
      simp only [pauliCoeff, norm_mul, norm_inv, Complex.norm_natCast]
    _ ≤ (Fintype.card (Bits n) : ℝ)⁻¹ *
        ((Fintype.card (Bits n) : ℝ) * operatorNorm T) :=
      mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hN.le)
    _ = operatorNorm T := by rw [← mul_assoc, inv_mul_cancel₀ hN.ne', one_mul]

/-- Each unphased physical Pauli is an isometry and has operator norm one. -/
theorem operatorNorm_pauli (a b : Bits n) : operatorNorm (P a b) = 1 := by
  let e := LinearMap.isometryOfInner (P a b) (P_inner a b)
  have he : LinearMap.toContinuousLinearMap (P a b) = e.toContinuousLinearMap := by
    ext f
    rfl
  rw [operatorNorm, he]
  exact e.norm_toContinuousLinearMap

/-- One literal term in the producer's exact physical Pauli expansion. -/
def pauliTerm (T : Module.End ℂ (Hilbert n)) (p : Pauli n) : Module.End ℂ (Hilbert n) :=
  pauliCoeff T p.1 p.2 • P p.1 p.2

theorem pauliTerm_norm (T : Module.End ℂ (Hilbert n)) (p : Pauli n) :
    operatorNorm (pauliTerm T p) = ‖pauliCoeff T p.1 p.2‖ := by
  rw [pauliTerm, operatorNorm_smul, operatorNorm_pauli, mul_one]

theorem pauliTerm_norm_le (T : Module.End ℂ (Hilbert n)) (p : Pauli n) :
    operatorNorm (pauliTerm T p) ≤ operatorNorm T := by
  rw [pauliTerm_norm]
  exact pauliCoeff_norm_le T _ _

/-- The finite Pauli components sum to the actual original endomorphism. -/
theorem pauliTerms_sum (T : Module.End ℂ (Hilbert n)) :
    (∑ p : Pauli n, pauliTerm T p) = T := by
  rw [Fintype.sum_prod_type]
  exact (pauli_expansion T).symm

/-- Locality of the original operator makes every nonlocal Pauli component zero. -/
theorem pauliTerm_zero_of_not_supported {T : Module.End ℂ (Hilbert n)} {R : Finset (Fin n)}
    (hT : OperatorSupported T R) (p : Pauli n) (hp : ¬ Supported p R) : pauliTerm T p = 0 := by
  rw [pauliTerm, local_coeff_zero T R hT p.1 p.2 hp, zero_smul]

theorem pauliTerm_supported {T : Module.End ℂ (Hilbert n)} {R : Finset (Fin n)}
    (hT : OperatorSupported T R) (p : Pauli n) : OperatorSupported (pauliTerm T p) R := by
  by_cases hp : Supported p R
  · exact supported_smul _ ((pauli_supported_iff _ _ _).mpr hp)
  · rw [pauliTerm_zero_of_not_supported hT p hp]
    intro i hi
    simp

/-- Every literal component already has the proved actual one-step strong support. -/
theorem pauliTerm_stronglySupported {C : BinaryStabilizer n} (K : CoherentPauliLift C)
    (G : GeneratingPresentation C) {T : Module.End ℂ (Hilbert n)} {R : Finset (Fin n)}
    (hT : OperatorSupported T R) (p : Pauli n) :
    StronglySupported K G (pauliTerm T p) (closedNeighborhood G R) :=
  stronglySupported_neighborhood K G (pauliTerm_supported hT p)

end
end GenericStabilizer.PauliInteractionNorm
