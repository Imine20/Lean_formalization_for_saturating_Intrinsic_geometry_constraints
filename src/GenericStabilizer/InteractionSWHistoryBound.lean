import GenericStabilizer.InteractionSWRecurrenceData

/-! The actual off-diagonal recurrence, obtained by splitting actual historical layers. -/
set_option backward.isDefEq.respectTransparency false
namespace GenericStabilizer.InteractionSWFlow
open CSSHilbert FractionalDimension PauliInteractionNorm
open CoherentPauliLift CoherentPauliLift.LocalSupport CheckGeneration
open InteractionCoalescing InteractionSWStep InteractionSWNormalForm InteractionFiniteNorm
open InteractionSWNormBasic InteractionSWHistoryAlgebra InteractionImprovedCommutator
open InteractionCommutator ProjectedCommutatorShell PerturbationWeightSchedule PerturbationScalarFlow
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {C : BinaryStabilizer n}
variable (K : CoherentPauliLift C) (G : GeneratingPresentation C)

section Geometry
variable (Ag cutoff beta Cb : ℝ) (Delta k : ℕ) (hAg : 0 < Ag) (hCb : 0 ≤ Cb)
  (hDelta : 0 < Delta) (hbeta : beta ≤ (k : ℝ))
  (hgen : HasQuadraticGeneration G Ag cutoff)
  (hweight : ∀ j, pauliWeight (G.generator j) ≤ Delta)
  (hcorr : ∀ R : Finset (Fin n), (R.card : ℝ) < cutoff → C.Correctable R)
  (hballs : ∀ (x : Fin n) (r : ℕ), 1 ≤ r →
    ((CliqueBlowupSpheres.ball G.graph x r).card : ℝ) ≤ Cb * (r : ℝ)^beta)
  (V : Label G → Module.End ℂ (Hilbert n))
  (hV : Regular K G Prod.fst Prod.snd V) (hsmall : BelowCutoff G cutoff V)

include hAg hCb hDelta hbeta hgen hweight hcorr hballs hV hsmall in
theorem history_improved_normAt_le (m : ℕ) (q : Fin n) :
    normAt (weight 1 (m + 1)) (pairSupport Prod.fst Prod.fst)
      (improvedPair K G Prod.fst Prod.fst (flow K G cutoff V m).diagonal Prod.snd
        (flow K G cutoff V m).perturbation) q ≤
      oldSize K G k Cb (QuadraticFillingRecurrence.speed Ag Delta) Delta cutoff V m *
        offDiagonalSize K G (weight 1) cutoff V m +
      24 * lateSize K G cutoff V m * offDiagonalSize K G (weight 1) cutoff V m / loss 1 m := by
  let speed := QuadraticFillingRecurrence.speed Ag Delta
  let w := offDiagonalSize K G (weight 1) cutoff V m
  let F (i : ℕ) := normAt (weight 1 (m + 1)) (pairSupport Prod.fst Prod.fst)
    (improvedPair K G Prod.fst Prod.fst (layer K G cutoff V i) Prod.snd
      (flow K G cutoff V m).perturbation) q
  let A (i : ℕ) := (2 * perturbationSize K G (weight 1) cutoff V i) *
    improvedKernel k Cb speed Delta (weight 1 i - weight 1 (m + 1)) * w
  let B (i : ℕ) := 24 * (2 * perturbationSize K G (weight 1) cutoff V i) * w / loss 1 m
  have hspeed : 0 < speed := QuadraticFillingRecurrence.speed_pos Ag Delta hAg (by exact_mod_cast hDelta)
  have hw : 0 ≤ w := localNorm_nonneg _ _ _
  have hA0 (i : ℕ) (hi : i ∈ oldIndices m) : 0 ≤ A i := by
    have hi0 : 0 ≤ perturbationSize K G (weight 1) cutoff V i := localNorm_nonneg _ _ _
    have hM := improvedKernel_nonneg k Cb speed Delta _ hCb hspeed (by positivity)
      (separated_weight_loss_pos 1 (by norm_num) i m (Finset.mem_filter.mp hi).2)
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hi0) hM) hw
  have hs := history_partition_bound m F A B hA0
    (fun i him hie => historical_layer_improved_le K G Ag cutoff beta Cb Delta k hAg hCb hDelta hbeta
      hgen hweight hcorr hballs V hV hsmall i m (Nat.lt_succ_of_lt him) q)
    (fun i him hie => historical_layer_coarse_le K G cutoff V hV i m him.le q)
  have heA : (∑ i ∈ oldIndices m, A i) = oldSize K G k Cb speed Delta cutoff V m * w := by
    dsimp only [A, oldSize]
    rw [Finset.sum_mul]
  have heB : (∑ i ∈ lateIndices m, B i) = 24 * lateSize K G cutoff V m * w / loss 1 m := by
    dsimp only [B, lateSize]
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  rw [heA, heB] at hs
  have hD : (flow K G cutoff V m).diagonal = fun z => ∑ i ∈ Finset.range m, layer K G cutoff V i z := by
    funext z
    exact diagonal_eq_sum_layers K G cutoff V m z
  have hh := normAt_improved_history_le K G (weight 1 (m + 1)) Prod.fst Prod.fst
    (Finset.range m) (layer K G cutoff V) Prod.snd (flow K G cutoff V m).perturbation q
  rw [← hD] at hh
  exact hh.trans hs

include hAg hCb hDelta hbeta hgen hweight hcorr hballs hV hsmall in
/-- This is the actual w_(m+1) inequality of the conditional recurrence. -/
theorem offDiagonalSize_succ_le (m : ℕ) :
    offDiagonalSize K G (weight 1) cutoff V (m + 1) ≤
      oldSize K G k Cb (QuadraticFillingRecurrence.speed Ag Delta) Delta cutoff V m *
        offDiagonalSize K G (weight 1) cutoff V m +
      24 * lateSize K G cutoff V m * offDiagonalSize K G (weight 1) cutoff V m / loss 1 m +
      3 * nonlinearSize K G cutoff V m := by
  let D := (flow K G cutoff V m).diagonal
  let W := (flow K G cutoff V m).perturbation
  let F := fun z : Label G => localOffDiagonal K G (containedChecks G z.1)
    (rawNext K G Prod.fst Prod.fst Prod.snd Prod.snd D W z)
  have he : offTerm K G Prod.fst (flow K G cutoff V (m + 1)).perturbation =
      InteractionTruncation.small Prod.fst F cutoff := by
    funext z
    exact off_smallNext K G Prod.fst Prod.fst Prod.snd Prod.snd D W cutoff z
  change localNorm (weight 1 (m + 1)) Prod.fst
    (offTerm K G Prod.fst (flow K G cutoff V (m + 1)).perturbation) ≤ _
  rw [he]
  apply (localNorm_small_le (weight 1 (m + 1)) Prod.fst F cutoff).trans
  apply localNorm_le (weight 1 (m + 1)) Prod.fst F
  · have hs : 0 < QuadraticFillingRecurrence.speed Ag Delta :=
      QuadraticFillingRecurrence.speed_pos Ag Delta hAg (by exact_mod_cast hDelta)
    have ho := oldSize_nonneg K G k Cb _ Delta cutoff hCb hs (by positivity) V m
    have hl := lateSize_nonneg K G cutoff V m
    have hw : 0 ≤ offDiagonalSize K G (weight 1) cutoff V m := localNorm_nonneg _ _ _
    have hR := nonlinearSize_nonneg K G cutoff V m
    have hd := loss_pos 1 (by norm_num) m
    positivity
  · intro q
    have hh := history_improved_normAt_le K G Ag cutoff beta Cb Delta k hAg hCb hDelta hbeta
      hgen hweight hcorr hballs V hV hsmall m q
    exact (normAt_off_rawNext_le K G Prod.fst Prod.fst Prod.snd Prod.snd D W
      (weight 1 (m + 1)) q).trans
      (add_le_add hh (mul_le_mul_of_nonneg_left (normAt_le_localNorm _ _ _ q) (by norm_num)))

end Geometry
end
end GenericStabilizer.InteractionSWFlow
