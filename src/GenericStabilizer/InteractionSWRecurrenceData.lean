import GenericStabilizer.InteractionSWLayerBounds
import GenericStabilizer.InteractionSWHistoryPartition
import GenericStabilizer.InteractionSWRemainderBound

/-! Every scalar in the recurrence is defined from the literal physical flow. -/
namespace GenericStabilizer.InteractionSWFlow
open CSSHilbert FractionalDimension
open CoherentPauliLift InteractionCoalescing InteractionSWNormalForm InteractionSWStep
open InteractionFiniteNorm ProjectedCommutatorShell PerturbationWeightSchedule PerturbationScalarFlow
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {C : BinaryStabilizer n}
variable (K : CoherentPauliLift C) (G : GeneratingPresentation C)

def nonlinearSize (cutoff : ℝ) (V : Label G → Module.End ℂ (Hilbert n)) (m : ℕ) : ℝ :=
  localNorm (weight 1 (m + 1)) Prod.fst
    (stepTail K G Prod.fst Prod.fst Prod.snd Prod.snd
      (flow K G cutoff V m).diagonal (flow K G cutoff V m).perturbation)

def rawSize (cutoff : ℝ) (V : Label G → Module.End ℂ (Hilbert n)) (m : ℕ) : ℝ :=
  localNorm (weight 1 (m + 1)) Prod.fst
    (rawNext K G Prod.fst Prod.fst Prod.snd Prod.snd
      (flow K G cutoff V m).diagonal (flow K G cutoff V m).perturbation)

def oldSize (k : ℕ) (Cb speed Delta cutoff : ℝ)
    (V : Label G → Module.End ℂ (Hilbert n)) (m : ℕ) : ℝ :=
  ∑ i ∈ oldIndices m, 2 * perturbationSize K G (weight 1) cutoff V i *
    improvedKernel k Cb speed Delta (weight 1 i - weight 1 (m + 1))

def lateSize (cutoff : ℝ) (V : Label G → Module.End ℂ (Hilbert n)) (m : ℕ) : ℝ :=
  ∑ i ∈ lateIndices m, 2 * perturbationSize K G (weight 1) cutoff V i

theorem nonlinearSize_nonneg (cutoff : ℝ) (V : Label G → Module.End ℂ (Hilbert n)) (m : ℕ) :
    0 ≤ nonlinearSize K G cutoff V m := localNorm_nonneg _ _ _

theorem rawSize_nonneg (cutoff : ℝ) (V : Label G → Module.End ℂ (Hilbert n)) (m : ℕ) :
    0 ≤ rawSize K G cutoff V m := localNorm_nonneg _ _ _

theorem lateSize_nonneg (cutoff : ℝ) (V : Label G → Module.End ℂ (Hilbert n)) (m : ℕ) :
    0 ≤ lateSize K G cutoff V m := by
  exact Finset.sum_nonneg (fun i hi => mul_nonneg (by norm_num) (localNorm_nonneg _ _ _))

theorem oldSize_nonneg (k : ℕ) (Cb speed Delta cutoff : ℝ)
    (hCb : 0 ≤ Cb) (hspeed : 0 < speed) (hDelta : 0 ≤ Delta)
    (V : Label G → Module.End ℂ (Hilbert n)) (m : ℕ) :
    0 ≤ oldSize K G k Cb speed Delta cutoff V m := by
  apply Finset.sum_nonneg
  intro i hi
  have hsep := (Finset.mem_filter.mp hi).2
  exact mul_nonneg (mul_nonneg (by norm_num) (localNorm_nonneg _ _ _))
    (improvedKernel_nonneg k Cb speed Delta _ hCb hspeed hDelta
      (separated_weight_loss_pos 1 (by norm_num) i m hsep))

end
end GenericStabilizer.InteractionSWFlow
