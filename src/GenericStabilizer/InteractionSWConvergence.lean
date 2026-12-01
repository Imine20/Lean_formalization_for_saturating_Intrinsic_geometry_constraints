import GenericStabilizer.InteractionSWFlowRegularity
import GenericStabilizer.InteractionSWRemainderBound

/-! Analytic convergence of the concrete local series is deduced from the
current small off-diagonal norm, after algebraic regularity is already known. -/
set_option backward.isDefEq.respectTransparency false
namespace GenericStabilizer.InteractionSWFlow
open CSSHilbert FractionalDimension PauliInteractionNorm
open CoherentPauliLift CoherentPauliLift.LocalSupport
open InteractionCoalescing InteractionSWStep InteractionSWNormalForm InteractionFiniteNorm
open InteractionConjugation InteractionImprovedCommutator InteractionCommutator
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {C : BinaryStabilizer n}
variable (K : CoherentPauliLift C) (G : GeneratingPresentation C)

structure ConvergentStep (S : State G) : Prop where
  hamiltonian : ∀ z, Summable (fun k => operatorNorm
    (integratedLayer G Prod.fst Prod.fst Prod.snd Prod.snd
      (negativeSW K G Prod.fst Prod.snd S.perturbation)
      (negativeOff K G Prod.fst S.perturbation) k z))
  diagonal : ∀ z, Summable (fun k => operatorNorm
    (coalescedLayer G Prod.fst Prod.fst Prod.snd Prod.snd
      (negativeSW K G Prod.fst Prod.snd S.perturbation) S.diagonal (k + 2) z))
  perturbation : ∀ z, Summable (fun k => operatorNorm
    (coalescedLayer G Prod.fst Prod.fst Prod.snd Prod.snd
      (negativeSW K G Prod.fst Prod.snd S.perturbation) S.perturbation (k + 1) z))

theorem convergentStep_of_small (S : State G) (κ' κ : ℝ) (hκ' : 0 ≤ κ') (hκ : κ' < κ)
    (hD : Regular K G Prod.fst Prod.snd S.diagonal)
    (hV : Regular K G Prod.fst Prod.snd S.perturbation)
    (hsmall : 8 * Real.exp 1 * localNorm κ Prod.fst (offTerm K G Prod.fst S.perturbation) /
      (κ - κ') ≤ 1 / 2) : ConvergentStep K G S := by
  let A := negativeSW K G Prod.fst Prod.snd S.perturbation
  let O := negativeOff K G Prod.fst S.perturbation
  let w := localNorm κ Prod.fst (offTerm K G Prod.fst S.perturbation)
  have hw : 0 ≤ w := localNorm_nonneg _ _ _
  have hA (z : Label G) : OperatorSupported (A z) z.1 :=
    ((localSWGenerator_stronglySupported K G _ _ _ (hV z).1).neg).1
  have hO (z : Label G) : OperatorSupported (O z) z.1 :=
    ((localOffDiagonal_stronglySupported K G _ _ (hV z).1).neg).1
  have hAn (q : Fin n) : normAt κ Prod.fst A q ≤ 2 * w := by
    change normAt κ Prod.fst (fun z => -swTerm K G Prod.fst Prod.snd S.perturbation z) q ≤ _
    rw [normAt_neg]
    exact (normAt_swTerm_le K G κ Prod.fst Prod.snd S.perturbation q).trans
      (mul_le_mul_of_nonneg_left (normAt_le_localNorm κ Prod.fst _ q) (by norm_num))
  have hOn (q : Fin n) : normAt κ Prod.fst O q ≤ w := by
    change normAt κ Prod.fst (fun z => -offTerm K G Prod.fst S.perturbation z) q ≤ _
    rw [normAt_neg]
    exact normAt_le_localNorm _ _ _ _
  have hs : Real.exp 1 * (4 * (2 * w) / (κ - κ')) < 1 := by
    change 8 * Real.exp 1 * w / (κ - κ') ≤ 1 / 2 at hsmall
    have he : Real.exp 1 * (4 * (2 * w) / (κ - κ')) =
        8 * Real.exp 1 * w / (κ - κ') := by ring
    rw [he]
    linarith
  constructor
  · exact integratedLayer_summable G Prod.fst Prod.fst Prod.snd Prod.snd A O
      (coalescedTail_summable G Prod.fst Prod.fst Prod.snd Prod.snd A O
        κ' κ hκ' hκ hA hO (2 * w) w (by positivity) hw hAn hOn hs 1 le_rfl)
  · exact coalescedTail_summable G Prod.fst Prod.fst Prod.snd Prod.snd A S.diagonal
      κ' κ hκ' hκ hA (fun z => (hD z).1.1) (2 * w)
      (localNorm κ Prod.fst S.diagonal) (by positivity) (localNorm_nonneg _ _ _)
      hAn (normAt_le_localNorm _ _ _) hs 2 (by omega)
  · exact coalescedTail_summable G Prod.fst Prod.fst Prod.snd Prod.snd A S.perturbation
      κ' κ hκ' hκ hA (fun z => (hV z).1.1) (2 * w)
      (localNorm κ Prod.fst S.perturbation) (by positivity) (localNorm_nonneg _ _ _)
      hAn (normAt_le_localNorm _ _ _) hs 1 le_rfl

end
end GenericStabilizer.InteractionSWFlow
