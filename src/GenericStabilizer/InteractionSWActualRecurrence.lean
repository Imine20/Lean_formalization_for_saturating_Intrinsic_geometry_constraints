import GenericStabilizer.InteractionSWHistoryBound
import GenericStabilizer.PerturbationScalarBootstrap

/-! The scalar conditional recurrence is proved for the actual constructed
operators. No full recurrence or stability conclusion is an input. -/
set_option backward.isDefEq.respectTransparency false
namespace GenericStabilizer.InteractionSWFlow
open CSSHilbert FractionalDimension PauliInteractionNorm
open CoherentPauliLift CoherentPauliLift.LocalSupport CheckGeneration
open InteractionCoalescing InteractionSWStep InteractionSWNormalForm InteractionFiniteNorm
open InteractionSWNormBasic InteractionSWHistoryAlgebra InteractionImprovedCommutator
open InteractionCommutator ProjectedCommutatorShell PerturbationWeightSchedule PerturbationScalarFlow
open scoped BigOperators Classical symmDiff
noncomputable section
variable {n : ℕ} {C : BinaryStabilizer n}
variable (K : CoherentPauliLift C) (G : GeneratingPresentation C)

theorem nonlinearSize_le (cutoff : ℝ) (V : Label G → Module.End ℂ (Hilbert n))
    (hV : Regular K G Prod.fst Prod.snd V) (m : ℕ)
    (hsmall : 8 * Real.exp 1 * offDiagonalSize K G (weight 1) cutoff V m / loss 1 m ≤ 1 / 2) :
    nonlinearSize K G cutoff V m ≤ swRemainderConstant *
      (offDiagonalSize K G (weight 1) cutoff V m *
        (perturbationSize K G (weight 1) cutoff V m + offDiagonalSize K G (weight 1) cutoff V m) /
          loss 1 m + diagonalSize K G (weight 1) cutoff V m *
            (offDiagonalSize K G (weight 1) cutoff V m)^2 / (loss 1 m)^2) := by
  have hreg := flow_regular K G cutoff V hV m
  exact stepTail_localNorm_quadratic_le K G (weight 1 (m + 1)) (weight 1 m)
    (weight_pos 1 (by norm_num) (m + 1)).le (weight_strict_step 1 (by norm_num) m)
    Prod.fst Prod.fst Prod.snd Prod.snd (flow K G cutoff V m).diagonal (flow K G cutoff V m).perturbation
    (fun z => (hreg.1 z).1.1) (fun z => (hreg.2 z).1)
    (diagonalSize K G (weight 1) cutoff V m) (perturbationSize K G (weight 1) cutoff V m)
    (offDiagonalSize K G (weight 1) cutoff V m)
    (localNorm_nonneg _ _ _) (localNorm_nonneg _ _ _) (localNorm_nonneg _ _ _)
    (normAt_le_localNorm _ _ _) (normAt_le_localNorm _ _ _) (normAt_le_localNorm _ _ _) hsmall

theorem rawSize_le (cutoff : ℝ) (V : Label G → Module.End ℂ (Hilbert n))
    (hV : Regular K G Prod.fst Prod.snd V) (m : ℕ) :
    rawSize K G cutoff V m ≤
      8 * diagonalSize K G (weight 1) cutoff V m * offDiagonalSize K G (weight 1) cutoff V m /
        loss 1 m + nonlinearSize K G cutoff V m := by
  let D := (flow K G cutoff V m).diagonal
  let W := (flow K G cutoff V m).perturbation
  have hreg := flow_regular K G cutoff V hV m
  apply localNorm_le (weight 1 (m + 1)) Prod.fst
    (rawNext K G Prod.fst Prod.fst Prod.snd Prod.snd D W)
  · have hd : 0 ≤ diagonalSize K G (weight 1) cutoff V m := localNorm_nonneg _ _ _
    have hw : 0 ≤ offDiagonalSize K G (weight 1) cutoff V m := localNorm_nonneg _ _ _
    have hl := loss_pos 1 (by norm_num) m
    have hR := nonlinearSize_nonneg K G cutoff V m
    positivity
  · intro q
    have hp := normAt_SW_commutator_le K G (weight 1 (m + 1)) (weight 1 m)
      (weight_pos 1 (by norm_num) (m + 1)).le (weight_strict_step 1 (by norm_num) m)
      Prod.fst Prod.fst D W Prod.snd (fun z => (hreg.1 z).1.1) (fun z => (hreg.2 z).1)
      (diagonalSize K G (weight 1) cutoff V m) (offDiagonalSize K G (weight 1) cutoff V m)
      (localNorm_nonneg _ _ _) (localNorm_nonneg _ _ _) (normAt_le_localNorm _ _ _) (normAt_le_localNorm _ _ _) q
    have hc := normAt_labelled_le G (weight 1 (m + 1)) (pairSupport Prod.fst Prod.fst)
      (fun ij : Label G × Label G => ij.1.2 ∆ ij.2.2) (pairCommutator D (swTerm K G Prod.fst Prod.snd W)) q
    exact (normAt_add_le (weight 1 (m + 1)) Prod.fst
      (commutatorInteraction K G Prod.fst Prod.fst Prod.snd Prod.snd D W)
      (stepTail K G Prod.fst Prod.fst Prod.snd Prod.snd D W) q).trans
      (add_le_add (hc.trans hp) (normAt_le_localNorm _ _ _ q))

/-- The genuine recursive operator sequence satisfies the conditional model;
the only analytic condition is the current step's explicit smallness bound. -/
theorem actual_conditionalRecurrence
    (Ag cutoff beta Cb : ℝ) (Delta k : ℕ) (hAg : 0 < Ag) (hCb : 0 ≤ Cb)
    (hDelta : 0 < Delta) (hbeta : beta ≤ (k : ℝ))
    (hgen : HasQuadraticGeneration G Ag cutoff)
    (hweight : ∀ j, pauliWeight (G.generator j) ≤ Delta)
    (hcorr : ∀ R : Finset (Fin n), (R.card : ℝ) < cutoff → C.Correctable R)
    (hballs : ∀ (x : Fin n) (r : ℕ), 1 ≤ r →
      ((CliqueBlowupSpheres.ball G.graph x r).card : ℝ) ≤ Cb * (r : ℝ)^beta)
    (V : Label G → Module.End ℂ (Hilbert n))
    (hV : Regular K G Prod.fst Prod.snd V) (hsmall : BelowCutoff G cutoff V)
    (epsilon : ℝ) (hinit : 3 * localNorm 1 Prod.fst V ≤ epsilon) :
    ConditionalRecurrence epsilon swRemainderConstant
      (perturbationSize K G (weight 1) cutoff V) (offDiagonalSize K G (weight 1) cutoff V)
      (diagonalSize K G (weight 1) cutoff V) (nonlinearSize K G cutoff V) (rawSize K G cutoff V)
      (oldSize K G k Cb (QuadraticFillingRecurrence.speed Ag Delta) Delta cutoff V)
      (lateSize K G cutoff V) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [perturbationSize_zero]
    have h0 := localNorm_nonneg 1 Prod.fst V
    linarith
  · exact (offDiagonalSize_zero_le K G cutoff V).trans hinit
  · rw [diagonalSize_zero]
  · intro m
    exact localNorm_nonneg _ _ _
  · intro m hm
    exact ⟨nonlinearSize_le K G cutoff V hV m hm,
      rawSize_le K G cutoff V hV m,
      perturbationSize_succ_le_raw K G (weight 1) cutoff V m,
      offDiagonalSize_succ_le K G Ag cutoff beta Cb Delta k hAg hCb hDelta hbeta
        hgen hweight hcorr hballs V hV hsmall m,
      diagonalSize_succ_le K G cutoff V m⟩

end
end GenericStabilizer.InteractionSWFlow
