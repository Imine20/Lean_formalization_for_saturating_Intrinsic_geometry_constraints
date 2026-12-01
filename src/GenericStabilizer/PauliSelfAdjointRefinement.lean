import GenericStabilizer.PauliLocalCounting
import GenericStabilizer.OperatorNormAlgebra
import GenericStabilizer.CheckHamiltonianStrongSupportAlgebra
import GenericStabilizer.CheckHamiltonianSyndromeBlocks

/-!
# Actual self-adjoint, definite-syndrome local interaction components

Hermitian symmetrization of each literal Pauli Fourier component preserves its
syndrome, support and norm bound. Thus a self-adjoint physical interaction has
an exact decomposition into the self-adjoint syndrome components needed by
local block elimination, with the already proved 4^support norm cost.
-/

namespace GenericStabilizer.PauliInteractionNorm

open CSSHilbert FractionalDimension CoherentPauliLift CoherentPauliLift.LocalSupport
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {C : BinaryStabilizer n}

@[simp] theorem operatorNorm_star (T : Module.End ℂ (Hilbert n)) :
    operatorNorm (star T) = operatorNorm T := by
  change ‖LinearMap.toContinuousLinearMap (star T)‖ = ‖LinearMap.toContinuousLinearMap T‖
  have h : LinearMap.toContinuousLinearMap (star T) = star (LinearMap.toContinuousLinearMap T) :=
    LinearMap.adjoint_toContinuousLinearMap T
  rw [h]
  exact norm_star (LinearMap.toContinuousLinearMap T)

theorem supported_star {T : Module.End ℂ (Hilbert n)} {R : Finset (Fin n)}
    (hT : OperatorSupported T R) : OperatorSupported (star T) R := by
  intro i hi
  have hx : X (Pi.single i 1) * T = T * X (Pi.single i 1) := (hT i hi).1
  have hz : Z (Pi.single i 1) * T = T * Z (Pi.single i 1) := (hT i hi).2
  constructor
  · change X (Pi.single i 1) * star T = star T * X (Pi.single i 1)
    have h := congrArg star hx
    simpa only [star_mul, CSSErrorSectors.X_star] using h.symm
  · change Z (Pi.single i 1) * star T = star T * Z (Pi.single i 1)
    have h := congrArg star hz
    simpa only [star_mul, CSSErrorSectors.Z_star] using h.symm

theorem stronglySupported_star (K : CoherentPauliLift C) (G : GeneratingPresentation C)
    {T : Module.End ℂ (Hilbert n)} {R : Finset (Fin n)} (hT : StronglySupported K G T R) :
    StronglySupported K G (star T) R := by
  refine ⟨supported_star hT.1, ?_⟩
  intro j hj
  have h := congrArg star (hT.2 j hj).eq
  change star T * K.op (checkLabel G j) = K.op (checkLabel G j) * star T
  simpa only [star_mul, op_self] using h.symm

def hermitianPart (T : Module.End ℂ (Hilbert n)) : Module.End ℂ (Hilbert n) :=
  (1 / 2 : ℂ) • (T + star T)

@[simp] theorem hermitianPart_self (T : Module.End ℂ (Hilbert n)) :
    star (hermitianPart T) = hermitianPart T := by
  simp [hermitianPart, star_smul, star_add, add_comm]

theorem hermitianPart_eq {T : Module.End ℂ (Hilbert n)} (hT : star T = T) :
    hermitianPart T = T := by
  rw [hermitianPart, hT]
  module

theorem hermitianPart_norm_le (T : Module.End ℂ (Hilbert n)) :
    operatorNorm (hermitianPart T) ≤ operatorNorm T := by
  rw [hermitianPart, operatorNorm_smul]
  have hc : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  rw [hc]
  calc
    _ ≤ (1 / 2 : ℝ) * (operatorNorm T + operatorNorm (star T)) :=
      mul_le_mul_of_nonneg_left (operatorNorm_add_le T (star T)) (by norm_num)
    _ = operatorNorm T := by rw [operatorNorm_star]; ring

theorem hermitianPart_stronglySupported (K : CoherentPauliLift C) (G : GeneratingPresentation C)
    {T : Module.End ℂ (Hilbert n)} {R : Finset (Fin n)} (hT : StronglySupported K G T R) :
    StronglySupported K G (hermitianPart T) R :=
  (hT.add (stronglySupported_star K G hT)).smul (1 / 2)

theorem syndrome_smul (K : CoherentPauliLift C) (G : GeneratingPresentation C)
    {u : Finset (Fin G.generatorCount)} {T : Module.End ℂ (Hilbert n)}
    (hT : HasCheckSyndrome K G u T) (a : ℂ) : HasCheckSyndrome K G u (a • T) := by
  intro j
  simp only [mul_smul_comm, hT j, smul_mul_assoc, smul_smul, mul_comm a (checkSign G u j)]

theorem syndrome_add (K : CoherentPauliLift C) (G : GeneratingPresentation C)
    {u : Finset (Fin G.generatorCount)} {T U : Module.End ℂ (Hilbert n)}
    (hT : HasCheckSyndrome K G u T) (hU : HasCheckSyndrome K G u U) :
    HasCheckSyndrome K G u (T + U) := by
  intro j
  simp only [mul_add, add_mul, smul_add, hT j, hU j]

theorem syndrome_star (K : CoherentPauliLift C) (G : GeneratingPresentation C)
    {u : Finset (Fin G.generatorCount)} {T : Module.End ℂ (Hilbert n)}
    (hT : HasCheckSyndrome K G u T) : HasCheckSyndrome K G u (star T) := by
  intro j
  have h := congrArg star (hT j)
  simp only [star_mul, star_smul, op_self, checkSign_star] at h
  by_cases hj : j ∈ u
  · simp only [checkSign, if_pos hj, neg_one_smul] at h ⊢
    rw [h]
    simp
  · simp only [checkSign, if_neg hj, one_smul] at h ⊢
    exact h.symm

theorem hermitianPart_syndrome (K : CoherentPauliLift C) (G : GeneratingPresentation C)
    {u : Finset (Fin G.generatorCount)} {T : Module.End ℂ (Hilbert n)}
    (hT : HasCheckSyndrome K G u T) : HasCheckSyndrome K G u (hermitianPart T) :=
  syndrome_smul K G (syndrome_add K G hT (syndrome_star K G hT)) (1 / 2)

/-- The actual self-adjoint Pauli component, not an abstract perturbation label. -/
def selfAdjointPauliTerm (T : Module.End ℂ (Hilbert n)) (p : Pauli n) :=
  hermitianPart (pauliTerm T p)

@[simp] theorem selfAdjointPauliTerm_self (T : Module.End ℂ (Hilbert n)) (p : Pauli n) :
    star (selfAdjointPauliTerm T p) = selfAdjointPauliTerm T p := hermitianPart_self _

theorem selfAdjointPauliTerm_syndrome (K : CoherentPauliLift C) (G : GeneratingPresentation C)
    (T : Module.End ℂ (Hilbert n)) (p : Pauli n) :
    HasCheckSyndrome K G (pauliCheckSyndrome G p) (selfAdjointPauliTerm T p) :=
  hermitianPart_syndrome K G (syndrome_smul K G (pauli_hasCheckSyndrome K G p) _)

theorem selfAdjointPauliTerm_stronglySupported (K : CoherentPauliLift C)
    (G : GeneratingPresentation C) {T : Module.End ℂ (Hilbert n)} {R : Finset (Fin n)}
    (hT : OperatorSupported T R) (p : Pauli n) :
    StronglySupported K G (selfAdjointPauliTerm T p) (closedNeighborhood G R) :=
  hermitianPart_stronglySupported K G (pauliTerm_stronglySupported K G hT p)

theorem selfAdjointPauliTerms_sum {T : Module.End ℂ (Hilbert n)} (hT : star T = T) :
    (∑ p : Pauli n, selfAdjointPauliTerm T p) = T := by
  simp only [selfAdjointPauliTerm, hermitianPart, ← Finset.smul_sum, Finset.sum_add_distrib,
    ← star_sum, pauliTerms_sum, hT]
  module

theorem selfAdjointPauliTerms_norm_sum_le {T : Module.End ℂ (Hilbert n)}
    {R : Finset (Fin n)} (hT : OperatorSupported T R) :
    (∑ p : Pauli n, operatorNorm (selfAdjointPauliTerm T p)) ≤
      (4 : ℝ) ^ R.card * operatorNorm T :=
  (Finset.sum_le_sum (fun p _ => hermitianPart_norm_le (pauliTerm T p))).trans
    (pauliTerms_norm_sum_le hT)

end
end GenericStabilizer.PauliInteractionNorm
