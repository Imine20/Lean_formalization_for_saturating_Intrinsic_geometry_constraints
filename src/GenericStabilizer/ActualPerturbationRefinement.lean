import GenericStabilizer.PauliSelfAdjointRefinement
import GenericStabilizer.InteractionCommutator

/-!
# Exact finite-range perturbation entry point for local block elimination

Every supplied term is an actual physical endomorphism. The output terms are
explicit, self-adjoint, have a definite actual syndrome, and are strongly
supported on the one-step neighborhoods of the original supports. The proved
weighted bound depends only on local degree and support size, not block size.
-/
namespace GenericStabilizer.ActualPerturbationRefinement
open CSSHilbert FractionalDimension CoherentPauliLift CoherentPauliLift.LocalSupport
open CoherentPauliLift.InteractionSupportCounting PauliInteractionNorm InteractionCommutator
open scoped BigOperators Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} {C : BinaryStabilizer n}

/-- Nonlocal Fourier labels have zero coefficient; assign their zero operator
 the empty syndrome so every listed output syndrome is genuinely local. -/
def localComponentSyndrome (G : GeneratingPresentation C) (R : Finset (Fin n))
    (p : Pauli n) : Finset (Fin G.generatorCount) :=
  if Supported p R then pauliCheckSyndrome G p else ∅

theorem localComponent_syndrome (K : CoherentPauliLift C) (G : GeneratingPresentation C)
    {T : Module.End ℂ (Hilbert n)} {R : Finset (Fin n)} (hT : OperatorSupported T R) (p : Pauli n) :
    HasCheckSyndrome K G (localComponentSyndrome G R p) (selfAdjointPauliTerm T p) := by
  by_cases hp : Supported p R
  · rw [localComponentSyndrome, if_pos hp]
    exact selfAdjointPauliTerm_syndrome K G T p
  · have hz : selfAdjointPauliTerm T p = 0 := by
      simp [selfAdjointPauliTerm, pauliTerm_zero_of_not_supported hT p hp, hermitianPart]
    rw [hz]
    intro j
    simp

theorem localComponent_syndrome_support (G : GeneratingPresentation C)
    (R : Finset (Fin n)) (p : Pauli n) (j : Fin G.generatorCount)
    (hj : j ∈ localComponentSyndrome G R p) : checkSupport G j ⊆ closedNeighborhood G R := by
  by_cases hp : Supported p R
  · rw [localComponentSyndrome, if_pos hp] at hj
    apply violation_support_subset G hp
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro hz
    exact (Finset.mem_filter.mp hj).2 ((symplectic_eq_zero_comm p (G.generator j)).mp hz)
  · simp [localComponentSyndrome, hp] at hj

variable {ι : Type*} [Fintype ι]

def support (G : GeneratingPresentation C) (X : ι → Finset (Fin n))
    (ip : ι × Pauli n) : Finset (Fin n) := closedNeighborhood G (X ip.1)

def term (T : ι → Module.End ℂ (Hilbert n)) (ip : ι × Pauli n) : Module.End ℂ (Hilbert n) :=
  selfAdjointPauliTerm (T ip.1) ip.2

theorem term_self (T : ι → Module.End ℂ (Hilbert n)) (ip : ι × Pauli n) :
    star (term T ip) = term T ip := selfAdjointPauliTerm_self _ _

theorem term_sum (T : ι → Module.End ℂ (Hilbert n)) (hT : ∀ i, star (T i) = T i) :
    (∑ ip : ι × Pauli n, term T ip) = ∑ i : ι, T i := by
  simp only [term]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i hi
  exact selfAdjointPauliTerms_sum (T := T i) (hT i)

theorem term_stronglySupported (K : CoherentPauliLift C) (G : GeneratingPresentation C)
    (X : ι → Finset (Fin n)) (T : ι → Module.End ℂ (Hilbert n))
    (hT : ∀ i, OperatorSupported (T i) (X i)) (ip : ι × Pauli n) :
    StronglySupported K G (term T ip) (support G X ip) :=
  selfAdjointPauliTerm_stronglySupported K G (hT ip.1) ip.2

/-- All actual self-adjoint components satisfy the uniform weighted interaction estimate. -/
theorem normAt_refinement_le (G : GeneratingPresentation C) (D M : ℕ)
    (hD : ∀ q, (Finset.univ.filter (G.graph.Adj q)).card ≤ D)
    (κ : ℝ) (hκ : 0 ≤ κ) (X : ι → Finset (Fin n)) (hX : ∀ i, (X i).card ≤ M)
    (T : ι → Module.End ℂ (Hilbert n)) (hT : ∀ i, OperatorSupported (T i) (X i))
    (η : ℝ) (hη : 0 ≤ η) (hlocal : ∀ q, incidence X (fun i => operatorNorm (T i)) q ≤ η)
    (q : Fin n) :
    normAt κ (support G X) (term T) q ≤
      (D + 1 : ℝ) * Real.exp (κ * ((D + 1) * M : ℕ)) * 4 ^ M * η := by
  calc
    normAt κ (support G X) (term T) q ≤
        weightedExpanded G κ (fun ip : ι × Pauli n => X ip.1)
          (fun ip => operatorNorm (pauliTerm (T ip.1) ip.2)) q := by
      apply Finset.sum_le_sum
      intro ip hip
      change (if q ∈ closedNeighborhood G (X ip.1) then
          Real.exp (κ * (closedNeighborhood G (X ip.1)).card) *
            operatorNorm (selfAdjointPauliTerm (T ip.1) ip.2) else 0) ≤
        (if q ∈ closedNeighborhood G (X ip.1) then
          Real.exp (κ * (closedNeighborhood G (X ip.1)).card) *
            operatorNorm (pauliTerm (T ip.1) ip.2) else 0)
      by_cases hq : q ∈ closedNeighborhood G (X ip.1)
      · rw [if_pos hq, if_pos hq]
        exact mul_le_mul_of_nonneg_left (hermitianPart_norm_le (pauliTerm (T ip.1) ip.2))
          (Real.exp_pos _).le
      · rw [if_neg hq, if_neg hq]
    _ ≤ _ := refined_interaction_weighted_bound G D M hD κ hκ X hX T hT η hη hlocal q

end
end GenericStabilizer.ActualPerturbationRefinement
