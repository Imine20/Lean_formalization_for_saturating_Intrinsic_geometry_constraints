import GenericStabilizer.ActualPerturbationRefinement
import GenericStabilizer.InteractionSWFlowRegularity

/-! Arbitrary finite-range self-adjoint perturbations are explicitly refined
and grouped into the literal flow labels. Their total physical operator is
unchanged and the uniform entry norm is proved from the original per-site budget. -/
namespace GenericStabilizer.InteractionSWInitialRefinement
open CSSHilbert FractionalDimension PauliInteractionNorm
open CoherentPauliLift CoherentPauliLift.LocalSupport
open CoherentPauliLift.InteractionSupportCounting
open InteractionCoalescing InteractionSWNormalForm InteractionSWFlow InteractionFiniteNorm
open scoped BigOperators Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} {C : BinaryStabilizer n} {ι : Type*} [Fintype ι]

def initialInteraction (G : GeneratingPresentation C) (X : ι → Finset (Fin n))
    (T : ι → Module.End ℂ (Hilbert n)) : Label G → Module.End ℂ (Hilbert n) :=
  labelled G (ActualPerturbationRefinement.support G X)
    (fun ip : ι × Pauli n => ActualPerturbationRefinement.localComponentSyndrome G (X ip.1) ip.2)
    (ActualPerturbationRefinement.term T)

def refinementFactor (D M : ℕ) : ℝ :=
  (D+1 : ℝ)*Real.exp (((D+1)*M : ℕ) : ℝ)*4^M

theorem refinementFactor_pos (D M : ℕ) : 0 < refinementFactor D M := by
  unfold refinementFactor
  positivity

theorem initialInteraction_sum (G : GeneratingPresentation C)
    (X : ι → Finset (Fin n)) (T : ι → Module.End ℂ (Hilbert n))
    (hself : ∀ i, star (T i) = T i) :
    (∑ z : Label G,initialInteraction G X T z) = ∑ i : ι,T i := by
  rw [initialInteraction,sum_labelled]
  exact ActualPerturbationRefinement.term_sum T hself

theorem initialInteraction_regular (K : CoherentPauliLift C) (G : GeneratingPresentation C)
    (X : ι → Finset (Fin n)) (T : ι → Module.End ℂ (Hilbert n))
    (hT : ∀ i, OperatorSupported (T i) (X i)) :
    Regular K G Prod.fst Prod.snd (initialInteraction G X T) := by
  intro z
  refine ⟨?_,?_,?_⟩
  · exact coalesce_stronglySupported K G _ Prod.fst _
      (ActualPerturbationRefinement.term_stronglySupported K G X T hT) z
  · exact coalesce_syndrome K G _ Prod.snd _
      (fun ip : ι × Pauli n => ActualPerturbationRefinement.localComponent_syndrome K G (hT ip.1) ip.2) z
  · exact coalesce_self _ _ (ActualPerturbationRefinement.term_self T) z

theorem initialInteraction_belowCutoff (G : GeneratingPresentation C) (D M : ℕ)
    (hD : ∀ q, (Finset.univ.filter (G.graph.Adj q)).card ≤ D)
    (X : ι → Finset (Fin n)) (hX : ∀ i, (X i).card ≤ M)
    (T : ι → Module.End ℂ (Hilbert n)) (cutoff : ℝ)
    (hcut : (((D+1)*M : ℕ) : ℝ) < cutoff) :
    BelowCutoff G cutoff (initialInteraction G X T) := by
  intro z hz
  unfold initialInteraction labelled coalesce
  apply Finset.sum_eq_zero
  intro ip hip
  split_ifs with he
  · have hcard : (ActualPerturbationRefinement.support G X ip).card ≤ (D+1)*M :=
      (closedNeighborhood_card_le G D hD (X ip.1)).trans (Nat.mul_le_mul_left _ (hX ip.1))
    have hs : ActualPerturbationRefinement.support G X ip = z.1 := congrArg Prod.fst he
    rw [hs] at hcard
    have hr : (z.1.card : ℝ) ≤ (((D+1)*M : ℕ) : ℝ) := by exact_mod_cast hcard
    exact (not_lt_of_ge hz (hr.trans_lt hcut)).elim
  · rfl

theorem initialInteraction_norm_le (G : GeneratingPresentation C) (D M : ℕ)
    (hD : ∀ q, (Finset.univ.filter (G.graph.Adj q)).card ≤ D)
    (X : ι → Finset (Fin n)) (hX : ∀ i, (X i).card ≤ M)
    (T : ι → Module.End ℂ (Hilbert n)) (hT : ∀ i, OperatorSupported (T i) (X i))
    (η : ℝ) (hη : 0 ≤ η)
    (hlocal : ∀ q, incidence X (fun i => operatorNorm (T i)) q ≤ η) :
    localNorm 1 Prod.fst (initialInteraction G X T) ≤ refinementFactor D M*η := by
  apply localNorm_le 1 Prod.fst _ _ (mul_nonneg (refinementFactor_pos D M).le hη)
  intro q
  have h := (normAt_labelled_le G 1 (ActualPerturbationRefinement.support G X)
    (fun ip : ι × Pauli n => ActualPerturbationRefinement.localComponentSyndrome G (X ip.1) ip.2)
    (ActualPerturbationRefinement.term T) q).trans
    (ActualPerturbationRefinement.normAt_refinement_le G D M hD 1 (by norm_num) X hX T hT η hη hlocal q)
  simpa only [initialInteraction,refinementFactor,one_mul] using h

theorem scaled_term_norm_le (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (T : Module.End ℂ (Hilbert n)) : operatorNorm ((t : ℂ) • T) ≤ operatorNorm T := by
  rw [operatorNorm_smul]
  have ht : ‖(t : ℂ)‖ ≤ 1 := by
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht0] using ht1
  simpa only [one_mul] using mul_le_mul_of_nonneg_right ht (operatorNorm_nonneg T)

/-- The original budget controls every t in the whole real interval [0,1]. -/
theorem scaled_incidence_le (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (X : ι → Finset (Fin n)) (T : ι → Module.End ℂ (Hilbert n)) (q : Fin n) :
    incidence X (fun i => operatorNorm ((t : ℂ) • T i)) q ≤
      incidence X (fun i => operatorNorm (T i)) q := by
  apply Finset.sum_le_sum
  intro i hi
  by_cases hq : q ∈ X i
  · simpa only [if_pos hq] using scaled_term_norm_le t ht0 ht1 (T i)
  · simp only [if_neg hq,le_refl]

end
end GenericStabilizer.InteractionSWInitialRefinement
