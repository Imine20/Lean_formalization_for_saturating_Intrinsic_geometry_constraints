import GenericStabilizer.InteractionSWFlowConstruction
import GenericStabilizer.PerturbationWeightSchedule

/-! Unconditional finite norm bounds for the literal SW state. These do not
assume convergence of any exponential series or the scalar recurrence. -/
namespace GenericStabilizer.InteractionSWNormBasic
open CSSHilbert FractionalDimension PauliInteractionNorm
open CoherentPauliLift CoherentPauliLift.LocalSupport
open InteractionCoalescing InteractionCommutator InteractionWeightedOverlap
open InteractionSWStep InteractionSWNormalForm InteractionFiniteNorm InteractionSWFlow
open InteractionImprovedCommutator InteractionTruncation PerturbationWeightSchedule
open scoped BigOperators Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} {C : BinaryStabilizer n}
variable {ι : Type*} [Fintype ι]

@[simp] theorem localNorm_zero (κ : ℝ) (X : ι → Finset (Fin n)) :
    localNorm κ X (fun _ => (0 : Module.End ℂ (Hilbert n))) = 0 := by
  apply le_antisymm _ (localNorm_nonneg _ _ _)
  apply localNorm_le κ X _ 0 (le_refl _)
  intro q
  simp [normAt,weightedStrength,operatorNorm_zero]

theorem localNorm_pointwise_le (κ a : ℝ) (ha : 0 ≤ a) (X : ι → Finset (Fin n))
    (T U : ι → Module.End ℂ (Hilbert n))
    (hTU : ∀ i, operatorNorm (T i) ≤ a*operatorNorm (U i)) :
    localNorm κ X T ≤ a*localNorm κ X U := by
  apply localNorm_le κ X T _ (mul_nonneg ha (localNorm_nonneg _ _ _))
  intro q
  calc
    normAt κ X T q ≤ a*normAt κ X U q := by
      unfold normAt weightedStrength
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      by_cases hq : q ∈ X i
      · simp only [if_pos hq]
        have hh := mul_le_mul_of_nonneg_left (hTU i) (Real.exp_pos (κ*(X i).card)).le
        convert hh using 1 <;> ring
      · simp only [if_neg hq,mul_zero,le_refl]
    _ ≤ _ := mul_le_mul_of_nonneg_left (normAt_le_localNorm κ X U q) ha

theorem localNorm_small_le (κ : ℝ) (X : ι → Finset (Fin n))
    (T : ι → Module.End ℂ (Hilbert n)) (cutoff : ℝ) :
    localNorm κ X (small X T cutoff) ≤ localNorm κ X T := by
  apply localNorm_le κ X _ _ (localNorm_nonneg _ _ _)
  intro q
  exact (normAt_small_le κ X T cutoff q).trans (normAt_le_localNorm κ X T q)

variable (K : CoherentPauliLift C) (G : GeneratingPresentation C)

theorem localNorm_blockTerm_le (κ : ℝ) (X : ι → Finset (Fin n))
    (T : ι → Module.End ℂ (Hilbert n)) :
    localNorm κ X (blockTerm K G X T) ≤ 2*localNorm κ X T := by
  apply localNorm_pointwise_le κ 2 (by norm_num)
  intro i
  exact localBlockDiagonal_norm_le K G (containedChecks G (X i)) (T i)

theorem localNorm_offTerm_le (κ : ℝ) (X : ι → Finset (Fin n))
    (T : ι → Module.End ℂ (Hilbert n)) :
    localNorm κ X (offTerm K G X T) ≤ 3*localNorm κ X T := by
  apply localNorm_pointwise_le κ 3 (by norm_num)
  intro i
  exact localOffDiagonal_norm_le K G (containedChecks G (X i)) (T i)

theorem localNorm_negativeSW_le (κ : ℝ) (X : ι → Finset (Fin n))
    (u : ι → Finset (Fin G.generatorCount)) (T : ι → Module.End ℂ (Hilbert n)) :
    localNorm κ X (negativeSW K G X u T) ≤ 2*localNorm κ X (offTerm K G X T) := by
  apply localNorm_pointwise_le κ 2 (by norm_num)
  intro i
  simpa only [negativeSW,operatorNorm_neg] using swTerm_norm_le_offTerm K G X u T i

/-- This is the actual diagonal norm of the actual next state. -/
theorem diagonalSize_succ_le (cutoff : ℝ)
    (V : Label G → Module.End ℂ (Hilbert n)) (m : ℕ) :
    diagonalSize K G (weight 1) cutoff V (m+1) ≤
      diagonalSize K G (weight 1) cutoff V m + 2*perturbationSize K G (weight 1) cutoff V m := by
  have hκ : weight 1 (m+1) ≤ weight 1 m :=
    (weight_strict_step 1 (by norm_num) m).le
  change localNorm (weight 1 (m+1)) Prod.fst
      (fun z => (flow K G cutoff V m).diagonal z +
        blockTerm K G Prod.fst (flow K G cutoff V m).perturbation z) ≤
    localNorm (weight 1 m) Prod.fst (flow K G cutoff V m).diagonal +
      2*localNorm (weight 1 m) Prod.fst (flow K G cutoff V m).perturbation
  exact (localNorm_add_le _ _ _ _).trans (add_le_add (localNorm_mono hκ _ _)
    ((localNorm_blockTerm_le K G _ _ _).trans
      (mul_le_mul_of_nonneg_left (localNorm_mono hκ _ _) (by norm_num))))

/-- Support truncation can only decrease the actual local norm. -/
theorem perturbationSize_succ_le_raw (weights : ℕ → ℝ) (cutoff : ℝ)
    (V : Label G → Module.End ℂ (Hilbert n)) (m : ℕ) :
    perturbationSize K G weights cutoff V (m+1) ≤ localNorm (weights (m+1)) Prod.fst
      (rawNext K G Prod.fst Prod.fst Prod.snd Prod.snd
        (flow K G cutoff V m).diagonal (flow K G cutoff V m).perturbation) := by
  exact localNorm_small_le _ _ _ _

@[simp] theorem diagonalSize_zero (weights : ℕ → ℝ) (cutoff : ℝ)
    (V : Label G → Module.End ℂ (Hilbert n)) : diagonalSize K G weights cutoff V 0 = 0 := by
  exact localNorm_zero _ _

@[simp] theorem perturbationSize_zero (cutoff : ℝ)
    (V : Label G → Module.End ℂ (Hilbert n)) :
    perturbationSize K G (weight 1) cutoff V 0 = localNorm 1 Prod.fst V := by
  simp only [perturbationSize,flow_zero,initial,weight_zero]

theorem offDiagonalSize_zero_le (cutoff : ℝ)
    (V : Label G → Module.End ℂ (Hilbert n)) :
    offDiagonalSize K G (weight 1) cutoff V 0 ≤ 3*localNorm 1 Prod.fst V := by
  simpa only [offDiagonalSize,flow_zero,initial,weight_zero] using localNorm_offTerm_le K G 1 Prod.fst V

end
end GenericStabilizer.InteractionSWNormBasic
