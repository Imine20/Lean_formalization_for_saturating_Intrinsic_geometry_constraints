import GenericStabilizer.InteractionOffDiagonalAlgebra
import GenericStabilizer.InteractionTruncation

/-! Actual untruncated and truncated SW normal-form steps on a fixed finite label space. -/
set_option backward.isDefEq.respectTransparency false
namespace GenericStabilizer.InteractionSWNormalForm
open CSSHilbert FractionalDimension PauliInteractionNorm
open CoherentPauliLift CoherentPauliLift.LocalSupport
open InteractionCommutator InteractionWeightedOverlap InteractionImprovedCommutator
open InteractionCoalescing InteractionConjugation InteractionSeries InteractionSWStep InteractionTruncation
open scoped BigOperators Classical symmDiff
noncomputable section
universe u
variable {n : ℕ} {C : BinaryStabilizer n} {ι ϑ : Type u} [Fintype ι] [Fintype ϑ]
variable (K : CoherentPauliLift C) (G : GeneratingPresentation C)
variable (X : ι → Finset (Fin n)) (Y : ϑ → Finset (Fin n))
variable (u : ι → Finset (Fin G.generatorCount)) (v : ϑ → Finset (Fin G.generatorCount))
variable (D : ι → Module.End ℂ (Hilbert n)) (V : ϑ → Module.End ℂ (Hilbert n))

def commutatorInteraction : Label G → Module.End ℂ (Hilbert n) :=
  labelled G (pairSupport X Y) (fun ij => u ij.1 ∆ v ij.2)
    (pairCommutator D (swTerm K G Y v V))

def rawNext : Label G → Module.End ℂ (Hilbert n) :=
  fun z => commutatorInteraction K G X Y u v D V z + stepTail K G X Y u v D V z

def smallNext (cutoff : ℝ) := small Prod.fst (rawNext K G X Y u v D V) cutoff

def largeNext (cutoff : ℝ) := large Prod.fst (rawNext K G X Y u v D V) cutoff

def errorNext (cutoff : ℝ) (E : Module.End ℂ (Hilbert n)) : Module.End ℂ (Hilbert n) :=
  physicalConjugate (∑ j, negativeSW K G Y v V j) E + ∑ z : Label G, largeNext K G X Y u v D V cutoff z

theorem sum_rawNext : (∑ z : Label G, rawNext K G X Y u v D V z) =
    (∑ ij : ι × ϑ, pairCommutator D (swTerm K G Y v V) ij) +
      ∑ z : Label G, stepTail K G X Y u v D V z := by
  simp only [rawNext, commutatorInteraction, Finset.sum_add_distrib, sum_labelled]

/-- Local compression of the grouped interaction equals the grouping of the
actual locally projected pair commutators. -/
theorem off_commutatorInteraction (z : Label G) :
    localOffDiagonal K G (containedChecks G z.1) (commutatorInteraction K G X Y u v D V z) =
      labelled G (pairSupport X Y) (fun ij => u ij.1 ∆ v ij.2)
        (improvedPair K G X Y D v V) z := by
  exact localOffDiagonal_labelled K G (pairSupport X Y) (fun ij => u ij.1 ∆ v ij.2)
    (pairCommutator D (swTerm K G Y v V)) z

/-- The physical off-diagonal norm of the new raw interaction has exactly the
improved commutator term and the ordinary nonlinear-tail contribution. -/
theorem normAt_off_rawNext_le (κ : ℝ) (q : Fin n) :
    normAt κ Prod.fst (fun z => localOffDiagonal K G (containedChecks G z.1)
      (rawNext K G X Y u v D V z)) q ≤
      normAt κ (pairSupport X Y) (improvedPair K G X Y D v V) q +
        3 * normAt κ Prod.fst (stepTail K G X Y u v D V) q := by
  have he : (fun z => localOffDiagonal K G (containedChecks G z.1) (rawNext K G X Y u v D V z)) =
      (fun z => labelled G (pairSupport X Y) (fun ij => u ij.1 ∆ v ij.2)
          (improvedPair K G X Y D v V) z +
        localOffDiagonal K G (containedChecks G z.1) (stepTail K G X Y u v D V z)) := by
    funext z
    rw [rawNext, localOffDiagonal_add, off_commutatorInteraction]
  rw [he]
  exact (normAt_add_le κ Prod.fst _ _ q).trans (add_le_add
    (normAt_labelled_le G κ (pairSupport X Y) _ (improvedPair K G X Y D v V) q)
    (normAt_localOffDiagonal_le K G κ Prod.fst (stepTail K G X Y u v D V) q))

theorem off_smallNext (cutoff : ℝ) (z : Label G) :
    localOffDiagonal K G (containedChecks G z.1) (smallNext K G X Y u v D V cutoff z) =
      small Prod.fst (fun z => localOffDiagonal K G (containedChecks G z.1)
        (rawNext K G X Y u v D V z)) cutoff z := by
  unfold smallNext small
  split_ifs <;> simp only [localOffDiagonal_zero]

private theorem additive_truncation_identity
    (A P T S L E : Module.End ℂ (Hilbert n)) (h : S + L = P + T) :
    A + P + T + E = A + S + (E + L) := by
  calc
    _ = A + (P + T) + E := by abel
    _ = A + (S + L) + E := by rw [← h]
    _ = _ := by abel

/-- All discarded terms remain in the genuine error operator, after rotating
the previous error by the same physical unitary. -/
theorem truncated_step_identity
    (hself : ∀ j, star (V j) = V j) (hstrong : ∀ j, StronglySupported K G (V j) (Y j))
    (hsyndrome : ∀ j, HasCheckSyndrome K G (v j) (V j))
    (hsH : ∀ z, Summable (fun k => operatorNorm
      (integratedLayer G Y Y v v (negativeSW K G Y v V) (negativeOff K G Y V) k z)))
    (hsD : ∀ z, Summable (fun k => operatorNorm
      (coalescedLayer G Y X v u (negativeSW K G Y v V) D (k + 2) z)))
    (hsV : ∀ z, Summable (fun k => operatorNorm
      (coalescedLayer G Y Y v v (negativeSW K G Y v V) V (k + 1) z)))
    (cutoff : ℝ) (E : Module.End ℂ (Hilbert n)) :
    physicalConjugate (∑ j, negativeSW K G Y v V j)
        (checkHamiltonian K G + (∑ i, D i) + (∑ j, V j) + E) =
      checkHamiltonian K G + (∑ i, D i) + (∑ j, blockTerm K G Y V j) +
        (∑ z : Label G, smallNext K G X Y u v D V cutoff z) +
        errorNext K G X Y u v D V cutoff E := by
  have hi := sum_stepTail_identity K G X Y u v D V hself hstrong hsyndrome hsH hsD hsV
  have htr := small_sum_add_large_sum Prod.fst (rawNext K G X Y u v D V) cutoff
  have hraw := sum_rawNext K G X Y u v D V
  have hconj : physicalConjugate (∑ j, negativeSW K G Y v V j)
      (checkHamiltonian K G + (∑ i, D i) + (∑ j, V j) + E) =
      physicalConjugate (∑ j, negativeSW K G Y v V j)
        (checkHamiltonian K G + (∑ i, D i) + ∑ j, V j) +
      physicalConjugate (∑ j, negativeSW K G Y v V j) E := by
    unfold physicalConjugate
    noncomm_ring
  rw [hconj, hi]
  change _ = checkHamiltonian K G + (∑ i, D i) + (∑ j, blockTerm K G Y V j) +
    (∑ z : Label G, small Prod.fst (rawNext K G X Y u v D V) cutoff z) +
    (physicalConjugate (∑ j, negativeSW K G Y v V j) E +
      ∑ z : Label G, large Prod.fst (rawNext K G X Y u v D V) cutoff z)
  rw [hraw] at htr
  exact additive_truncation_identity
    (checkHamiltonian K G + (∑ i, D i) + (∑ j, blockTerm K G Y V j))
    (∑ ij : ι × ϑ, pairCommutator D (swTerm K G Y v V) ij)
    (∑ z : Label G, stepTail K G X Y u v D V z)
    (∑ z : Label G, small Prod.fst (rawNext K G X Y u v D V) cutoff z)
    (∑ z : Label G, large Prod.fst (rawNext K G X Y u v D V) cutoff z)
    (physicalConjugate (∑ j, negativeSW K G Y v V j) E) htr

end
end GenericStabilizer.InteractionSWNormalForm
