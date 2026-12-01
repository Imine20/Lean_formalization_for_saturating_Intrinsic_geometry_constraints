import GenericStabilizer.InteractionSWNormBasic
import GenericStabilizer.InteractionSWFlowRegularity
import GenericStabilizer.InteractionSWHistoryAlgebra
import GenericStabilizer.ProjectedCommutatorKernel
import GenericStabilizer.ProjectedCommutatorPolynomial

/-! Genuine historical block layers retain the stronger weight of their birth step. -/
set_option backward.isDefEq.respectTransparency false
namespace GenericStabilizer.InteractionSWFlow
open CSSHilbert FractionalDimension PauliInteractionNorm
open CoherentPauliLift CoherentPauliLift.LocalSupport CheckGeneration
open InteractionCoalescing InteractionSWStep InteractionSWNormalForm InteractionFiniteNorm
open InteractionSWNormBasic InteractionSWHistoryAlgebra InteractionImprovedCommutator
open InteractionCommutator ProjectedCommutatorShell PerturbationWeightSchedule
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {C : BinaryStabilizer n}
variable (K : CoherentPauliLift C) (G : GeneratingPresentation C)

private theorem unit_weight_strictAnti : StrictAnti (weight 1) :=
  strictAnti_nat_of_succ_lt (weight_strict_step 1 (by norm_num))

theorem layer_regular (cutoff : ℝ) (V : Label G → Module.End ℂ (Hilbert n))
    (hV : Regular K G Prod.fst Prod.snd V) (i : ℕ) :
    Regular K G Prod.fst Prod.snd (layer K G cutoff V i) :=
  blockTerm_regular K G Prod.fst Prod.snd _ (flow_regular K G cutoff V hV i).2

theorem layer_commute (cutoff : ℝ) (V : Label G → Module.End ℂ (Hilbert n))
    (i : ℕ) (z : Label G) :
    Commute (layer K G cutoff V i z) (localCheckProjector K G (containedChecks G z.1)) :=
  blockTerm_commute K G Prod.fst _ z

theorem layer_belowCutoff (cutoff : ℝ) (V : Label G → Module.End ℂ (Hilbert n))
    (hV : BelowCutoff G cutoff V) (i : ℕ) : BelowCutoff G cutoff (layer K G cutoff V i) := by
  intro z hz
  have hh := (flow_belowCutoff K G cutoff V hV i).2 z hz
  simp only [layer, blockTerm, hh, localBlockDiagonal, mul_zero, zero_mul, add_zero]

theorem layer_normAt_le (cutoff : ℝ) (V : Label G → Module.End ℂ (Hilbert n))
    (i : ℕ) (q : Fin n) :
    normAt (weight 1 i) Prod.fst (layer K G cutoff V i) q ≤
      2 * perturbationSize K G (weight 1) cutoff V i := by
  exact (normAt_le_localNorm _ _ _ q).trans (localNorm_blockTerm_le K G _ _ _)

/-- Old layers use the real local-generation cancellation, with their original
larger locality weight. Zero large-support labels require no correctability. -/
theorem historical_layer_improved_le
    (Ag cutoff beta Cb : ℝ) (Delta k : ℕ) (hAg : 0 < Ag) (hCb : 0 ≤ Cb)
    (hDelta : 0 < Delta) (hbeta : beta ≤ (k : ℝ))
    (hgen : HasQuadraticGeneration G Ag cutoff)
    (hweight : ∀ j, pauliWeight (G.generator j) ≤ Delta)
    (hcorr : ∀ R : Finset (Fin n), (R.card : ℝ) < cutoff → C.Correctable R)
    (hballs : ∀ (x : Fin n) (r : ℕ), 1 ≤ r →
      ((CliqueBlowupSpheres.ball G.graph x r).card : ℝ) ≤ Cb * (r : ℝ)^beta)
    (V : Label G → Module.End ℂ (Hilbert n))
    (hV : Regular K G Prod.fst Prod.snd V) (hsmall : BelowCutoff G cutoff V)
    (i m : ℕ) (him : i < m + 1) (q : Fin n) :
    normAt (weight 1 (m + 1)) (pairSupport Prod.fst Prod.fst)
      (improvedPair K G Prod.fst Prod.fst (layer K G cutoff V i) Prod.snd
        (flow K G cutoff V m).perturbation) q ≤
      (2 * perturbationSize K G (weight 1) cutoff V i) *
        improvedKernel k Cb (QuadraticFillingRecurrence.speed Ag Delta) Delta
          (weight 1 i - weight 1 (m + 1)) * offDiagonalSize K G (weight 1) cutoff V m := by
  let speed := QuadraticFillingRecurrence.speed Ag Delta
  let delta := weight 1 i - weight 1 (m + 1)
  have hspeed : 0 < speed := QuadraticFillingRecurrence.speed_pos Ag Delta hAg (by exact_mod_cast hDelta)
  have hdiff : 0 < delta := sub_pos.mpr (unit_weight_strictAnti him)
  have hupper : delta ≤ 1 := by
    have hi : weight 1 i ≤ 1 := by
      simpa only [weight_zero] using unit_weight_strictAnti.antitone (Nat.zero_le i)
    have hm := (weight_pos 1 (by norm_num) (m + 1)).le
    dsimp [delta]
    linarith
  have hsmallD (z : Label G) (hz : layer K G cutoff V i z ≠ 0) : (z.1.card : ℝ) < cutoff := by
    by_contra hn
    exact hz (layer_belowCutoff K G cutoff V hsmall i z (le_of_not_gt hn))
  have hD := layer_regular K G cutoff V hV i
  have hVm := (flow_regular K G cutoff V hV m).2
  have hk (x : Fin n) : (∑ y : Fin n, if G.graph.Reachable x y then
      Real.exp (-delta * speed * (G.graph.dist x y : ℝ)) else 0) ≤ shellBound k Cb speed delta 1 :=
    graph_distance_kernel_le G.graph beta k hbeta Cb speed delta 1 hCb hspeed hdiff hupper hballs x
  have h := normAt_improvedPair_le K G hAg hgen Delta hDelta hweight
    (weight 1 (m + 1)) (weight 1 i) (weight 1 m)
    (weight_pos 1 (by norm_num) (m + 1)).le (unit_weight_strictAnti him)
    (weight_strict_step 1 (by norm_num) m).le
    (2 * perturbationSize K G (weight 1) cutoff V i)
    (offDiagonalSize K G (weight 1) cutoff V m) (shellBound k Cb speed delta 1)
    (mul_nonneg (by norm_num) (localNorm_nonneg (weight 1 i) Prod.fst
      (flow K G cutoff V i).perturbation))
    (localNorm_nonneg _ _ _) (shellBound_nonneg k Cb speed delta 1 hCb hspeed hdiff)
    Prod.fst Prod.fst (layer K G cutoff V i) (flow K G cutoff V m).perturbation Prod.snd Prod.snd
    (fun z hz => hcorr z.1 (hsmallD z hz)) hsmallD
    (fun z => (hD z).1) (fun z => (hD z).2.1) (fun z => (hD z).2.2)
    (layer_commute K G cutoff V i) (fun z => (hVm z).1)
    (fun z => (hVm z).2.1) (fun z => (hVm z).2.2)
    (layer_normAt_le K G cutoff V i) (normAt_le_localNorm _ _ _) hk q
  convert h using 1 <;> unfold improvedKernel <;> ring

/-- Recent layers are controlled by their actual historical size and the
ordinary commutator estimate at the current weight. -/
theorem historical_layer_coarse_le (cutoff : ℝ)
    (V : Label G → Module.End ℂ (Hilbert n)) (hV : Regular K G Prod.fst Prod.snd V)
    (i m : ℕ) (him : i ≤ m) (q : Fin n) :
    normAt (weight 1 (m + 1)) (pairSupport Prod.fst Prod.fst)
      (improvedPair K G Prod.fst Prod.fst (layer K G cutoff V i) Prod.snd
        (flow K G cutoff V m).perturbation) q ≤
      24 * (2 * perturbationSize K G (weight 1) cutoff V i) *
        offDiagonalSize K G (weight 1) cutoff V m / loss 1 m := by
  have hD (x : Fin n) : normAt (weight 1 m) Prod.fst (layer K G cutoff V i) x ≤
      2 * perturbationSize K G (weight 1) cutoff V i :=
    (InteractionNestedCommutator.normAt_mono _ _ (unit_weight_strictAnti.antitone him) _ _ x).trans
      (layer_normAt_le K G cutoff V i x)
  exact normAt_improvedPair_coarse_le K G (weight 1 (m + 1)) (weight 1 m)
    (weight_pos 1 (by norm_num) (m + 1)).le (weight_strict_step 1 (by norm_num) m)
    Prod.fst Prod.fst (layer K G cutoff V i) (flow K G cutoff V m).perturbation Prod.snd
    (fun z => (layer_regular K G cutoff V hV i z).1.1)
    (fun z => ((flow_regular K G cutoff V hV m).2 z).1)
    (2 * perturbationSize K G (weight 1) cutoff V i) (offDiagonalSize K G (weight 1) cutoff V m)
    (mul_nonneg (by norm_num) (localNorm_nonneg (weight 1 i) Prod.fst
      (flow K G cutoff V i).perturbation))
    (localNorm_nonneg _ _ _) hD (normAt_le_localNorm _ _ _) q

end
end GenericStabilizer.InteractionSWFlow
