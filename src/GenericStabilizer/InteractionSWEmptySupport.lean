import GenericStabilizer.InteractionSWNormalForm

/-! No empty-support scalar is hidden in the generated positive-order remainder. -/
set_option backward.isDefEq.respectTransparency false
namespace GenericStabilizer.InteractionConjugation
open CSSHilbert FractionalDimension PauliInteractionNorm
open CoherentPauliLift CoherentPauliLift.LocalSupport
open InteractionCoalescing InteractionSeries
open scoped BigOperators Classical
noncomputable section
universe u
variable {n : ℕ} {C : BinaryStabilizer n} {ι ϑ : Type u} [Fintype ι] [Fintype ϑ]
variable (G : GeneratingPresentation C)
variable (X : ι → Finset (Fin n)) (Y : ϑ → Finset (Fin n))
variable (a : ι → Finset (Fin G.generatorCount)) (b : ϑ → Finset (Fin G.generatorCount))
variable (T : ι → Module.End ℂ (Hilbert n)) (U : ϑ → Module.End ℂ (Hilbert n))

theorem conjugationTail_empty
    (hT : ∀ i, OperatorSupported (T i) (X i)) (hU : ∀ j, OperatorSupported (U j) (Y j))
    (r : ℕ) (hr : 1 ≤ r) (z : Label G) (hz : z.1 = ∅) :
    conjugationTail G X Y a b T U r z = 0 := by
  have hterm (k : ℕ) : coalescedLayer G X Y a b T U (k + r) z = 0 := by
    have he : k + r = (k + r - 1) + 1 := by omega
    rw [he]
    exact coalescedLayer_empty G X Y a b T U hT hU _ z hz
  simp [conjugationTail, sumOperator, hterm]

theorem integratedTail_empty
    (hT : ∀ i, OperatorSupported (T i) (X i)) (hU : ∀ j, OperatorSupported (U j) (Y j))
    (z : Label G) (hz : z.1 = ∅) : integratedTail G X Y a b T U z = 0 := by
  have hterm (k : ℕ) : integratedLayer G X Y a b T U k z = 0 := by
    rw [integratedLayer, coalescedLayer_empty G X Y a b T U hT hU k z hz, smul_zero]
  simp [integratedTail, sumOperator, hterm]

end
end GenericStabilizer.InteractionConjugation

namespace GenericStabilizer.InteractionSWNormalForm
open CSSHilbert FractionalDimension PauliInteractionNorm
open CoherentPauliLift CoherentPauliLift.LocalSupport
open InteractionCommutator InteractionImprovedCommutator InteractionSWStep
open InteractionCoalescing InteractionConjugation InteractionTruncation
open scoped BigOperators Classical symmDiff
noncomputable section
universe u
variable {n : ℕ} {C : BinaryStabilizer n} {ι ϑ : Type u} [Fintype ι] [Fintype ϑ]
variable (K : CoherentPauliLift C) (G : GeneratingPresentation C)
variable (X : ι → Finset (Fin n)) (Y : ϑ → Finset (Fin n))
variable (u : ι → Finset (Fin G.generatorCount)) (v : ϑ → Finset (Fin G.generatorCount))
variable (D : ι → Module.End ℂ (Hilbert n)) (V : ϑ → Module.End ℂ (Hilbert n))

theorem commutatorInteraction_empty
    (hD : ∀ i, OperatorSupported (D i) (X i))
    (hV : ∀ j, StronglySupported K G (V j) (Y j)) (z : Label G) (hz : z.1 = ∅) :
    commutatorInteraction K G X Y u v D V z = 0 := by
  unfold commutatorInteraction labelled coalesce
  apply Finset.sum_eq_zero
  intro ij hij
  split_ifs with he
  · have hs : X ij.1 ∪ Y ij.2 = ∅ := (congrArg Prod.fst he).trans hz
    have hdisj : Disjoint (X ij.1) (Y ij.2) := by
      rw [(Finset.union_eq_empty.mp hs).1]
      exact Finset.disjoint_empty_left _
    exact sub_eq_zero.mpr (commute_of_disjoint (hD ij.1)
      (localSWGenerator_stronglySupported K G _ _ _ (hV ij.2)).1 hdisj)
  · rfl

theorem rawNext_empty
    (hD : ∀ i, OperatorSupported (D i) (X i))
    (hV : ∀ j, StronglySupported K G (V j) (Y j)) (z : Label G) (hz : z.1 = ∅) :
    rawNext K G X Y u v D V z = 0 := by
  have hA (j : ϑ) : OperatorSupported (negativeSW K G Y v V j) (Y j) :=
    ((localSWGenerator_stronglySupported K G _ _ _ (hV j)).neg).1
  have hO (j : ϑ) : OperatorSupported (negativeOff K G Y V j) (Y j) :=
    ((localOffDiagonal_stronglySupported K G _ _ (hV j)).neg).1
  rw [rawNext, commutatorInteraction_empty K G X Y u v D V hD hV z hz, stepTail,
    integratedTail_empty G Y Y v v _ _ hA hO z hz,
    conjugationTail_empty G Y X v u _ D hA hD 2 (by omega) z hz,
    conjugationTail_empty G Y Y v v _ V hA (fun j => (hV j).1) 1 le_rfl z hz]
  simp

theorem smallNext_empty
    (hD : ∀ i, OperatorSupported (D i) (X i))
    (hV : ∀ j, StronglySupported K G (V j) (Y j)) (cutoff : ℝ)
    (z : Label G) (hz : z.1 = ∅) : smallNext K G X Y u v D V cutoff z = 0 := by
  unfold smallNext small
  split_ifs
  · exact rawNext_empty K G X Y u v D V hD hV z hz
  · rfl

/-- Terminating the iteration costs only the physical volume times the true
local norm; no empty scalar term is silently bounded by that local norm. -/
theorem smallNext_operatorNorm_sum_le
    (hD : ∀ i, OperatorSupported (D i) (X i))
    (hV : ∀ j, StronglySupported K G (V j) (Y j)) (cutoff eta : ℝ)
    (hlocal : ∀ q : Fin n, normAt 0 Prod.fst (smallNext K G X Y u v D V cutoff) q ≤ eta) :
    operatorNorm (∑ z : Label G, smallNext K G X Y u v D V cutoff z) ≤ (n : ℝ) * eta :=
  operatorNorm_sum_le_of_normAt_zero Prod.fst _
    (smallNext_empty K G X Y u v D V hD hV cutoff) eta hlocal

end
end GenericStabilizer.InteractionSWNormalForm
