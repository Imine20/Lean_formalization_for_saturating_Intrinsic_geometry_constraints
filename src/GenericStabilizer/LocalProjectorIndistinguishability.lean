import GenericStabilizer.LocalProjectorCompression
import GenericStabilizer.CheckGenerationLocal

/-! The proved quadratic generation theorem yields actual local indistinguishability. -/
namespace GenericStabilizer.LocalProjectorIndistinguishability
open CSSHilbert FractionalDimension CSSHilbert.OperatorSpread
open CoherentPauliLift CoherentPauliLift.LocalSupport CheckGeneration LocalProjectorCompression
open scoped BigOperators Classical IsMulCommutative
noncomputable section
variable {n : ℕ} {C : BinaryStabilizer n}
variable (K : CoherentPauliLift C) (G : GeneratingPresentation C)

theorem closedNeighborhood_subset_graphNeighborhood (S : Finset (Fin n)) (R : ℕ) (hR : 1 ≤ R) :
    closedNeighborhood G S ⊆ graphNeighborhood G.graph S R := by
  intro v hv
  obtain ⟨q, hq, hqv⟩ := (mem_closedNeighborhood G S v).mp hv
  apply mem_graphNeighborhood.mpr
  refine ⟨q, hq, ?_⟩
  have hdist : G.graph.edist q v ≤ 1 := by
    apply G.graph.edist_le_one_iff_adj_or_eq.mpr
    exact hqv.elim (fun h => Or.inr h.symm) Or.inl
  exact hdist.trans (by exact_mod_cast hR)

/-- The local vacuum, defined from the unchanged original list in a linear
 buffer, compresses every actual operator on S to a scalar. -/
theorem local_operator_scalar_of_quadratic_generation
    {A cutoff : ℝ} (hA : 0 < A) (hgen : HasQuadraticGeneration G A cutoff)
    (Delta : ℕ) (hD : 0 < Delta)
    (hweight : ∀ j : Fin G.generatorCount, pauliWeight (G.generator j) ≤ Delta)
    (S : Finset (Fin n)) (hcorr : C.Correctable S) (hS : (S.card : ℝ) < cutoff)
    (R : ℕ) (hR : 1 ≤ R)
    (hlocal : (S.card : ℝ) < QuadraticFillingRecurrence.speed A Delta * ((R : ℝ)+1))
    (T : Module.End ℂ (Hilbert n)) (hT : OperatorSupported T S) :
    ∃ c : ℂ,
      localCheckProjector K G (containedChecks G (graphNeighborhood G.graph S R)) * T *
        localCheckProjector K G (containedChecks G (graphNeighborhood G.graph S R)) =
      c • localCheckProjector K G (containedChecks G (graphNeighborhood G.graph S R)) := by
  apply local_operator_scalar K G S _ hcorr _ _ T hT
  · intro j hj
    exact (mem_containedChecks G _ j).mpr
      (hj.trans (closedNeighborhood_subset_graphNeighborhood G S R hR))
  · intro p hp hm
    obtain ⟨Q, he, hQ⟩ := local_generation_of_card G hA hgen Delta hD hweight S hS R hlocal p hm hp
    exact ⟨Q, hQ, he⟩

/-- The true global ground space lies in every local-check vacuum. -/
theorem localProjector_mul_global (J : Finset (Fin G.generatorCount)) :
    localCheckProjector K G J * projector K = projector K := by
  induction J using Finset.induction_on with
  | empty => simp [localCheckProjector, localCheckProjectorA]
  | @insert j J hj ih =>
    have he : localCheckProjector K G (insert j J) =
        (1 - checkPenalty K (checkLabel G j)) * localCheckProjector K G J := by
      unfold localCheckProjector localCheckProjectorA
      rw [Finset.prod_insert hj]
      rfl
    rw [he, mul_assoc, ih, sub_mul, one_mul, checkPenalty_mul_projector, sub_zero]

theorem global_mul_localProjector (J : Finset (Fin G.generatorCount)) :
    projector K * localCheckProjector K G J = projector K := by
  have h := congrArg star (localProjector_mul_global K G J)
  simpa only [star_mul, localCheckProjector_self, projector_self] using h

/-- The scalar on the larger local vacuum is literally the scalar on the
 original global code space, rather than an independently chosen value. -/
theorem same_scalar_on_global (J : Finset (Fin G.generatorCount))
    (T : Module.End ℂ (Hilbert n)) (c : ℂ)
    (hc : localCheckProjector K G J * T * localCheckProjector K G J = c • localCheckProjector K G J) :
    projector K * T * projector K = c • projector K := by
  calc
    projector K * T * projector K =
        (projector K * localCheckProjector K G J) * T *
          (localCheckProjector K G J * projector K) := by
      rw [global_mul_localProjector, localProjector_mul_global]
    _ = projector K * (localCheckProjector K G J * T * localCheckProjector K G J) * projector K := by
      simp only [mul_assoc]
    _ = projector K * (c • localCheckProjector K G J) * projector K := by rw [hc]
    _ = c • projector K := by
      rw [mul_smul_comm, smul_mul_assoc, global_mul_localProjector, projector_sq]

end
end GenericStabilizer.LocalProjectorIndistinguishability
