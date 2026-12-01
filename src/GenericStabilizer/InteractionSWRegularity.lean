import GenericStabilizer.PhysicalConjugationNorm
import GenericStabilizer.InteractionSeriesSyndrome

/-! Preservation of actual support, exact check syndrome, and adjoints under a SW step. -/
set_option backward.isDefEq.respectTransparency false
namespace GenericStabilizer.InteractionSWNormalForm
open CSSHilbert FractionalDimension PauliInteractionNorm
open CoherentPauliLift CoherentPauliLift.LocalSupport
open InteractionCommutator InteractionImprovedCommutator InteractionSyndromeAlgebra
open InteractionCoalescing InteractionConjugation InteractionSWStep InteractionTruncation
open scoped BigOperators Classical symmDiff
noncomputable section
universe u
variable {n : ℕ} {C : BinaryStabilizer n} {ι ϑ : Type u} [Fintype ι] [Fintype ϑ]
variable (K : CoherentPauliLift C) (G : GeneratingPresentation C)

/-- This predicate records properties of concrete operators; it includes no
spectral conclusion or iterative bound. -/
def Regular (X : ι → Finset (Fin n)) (a : ι → Finset (Fin G.generatorCount))
    (T : ι → Module.End ℂ (Hilbert n)) : Prop :=
  ∀ i, StronglySupported K G (T i) (X i) ∧ HasCheckSyndrome K G (a i) (T i) ∧ star (T i) = T i

theorem syndrome_neg {a : Finset (Fin G.generatorCount)} {T : Module.End ℂ (Hilbert n)}
    (hT : HasCheckSyndrome K G a T) : HasCheckSyndrome K G a (-T) := by
  simpa only [neg_one_smul] using syndrome_smul K G hT (-1)

theorem blockTerm_regular (Y : ϑ → Finset (Fin n))
    (v : ϑ → Finset (Fin G.generatorCount)) (V : ϑ → Module.End ℂ (Hilbert n))
    (hV : Regular K G Y v V) : Regular K G Y v (blockTerm K G Y V) := by
  intro j
  exact ⟨localBlockDiagonal_stronglySupported K G (Y j) (V j) (hV j).1,
    localBlockDiagonal_syndrome K G _ _ _ (hV j).2.1,
    localBlockDiagonal_self K G _ _ (hV j).2.2⟩

theorem blockTerm_commute (Y : ϑ → Finset (Fin n))
    (V : ϑ → Module.End ℂ (Hilbert n)) (j : ϑ) :
    Commute (blockTerm K G Y V j) (localCheckProjector K G (containedChecks G (Y j))) :=
  (localBlockDiagonal_commute K G _ _).symm

theorem commutatorInteraction_regular
    (X : ι → Finset (Fin n)) (Y : ϑ → Finset (Fin n))
    (u : ι → Finset (Fin G.generatorCount)) (v : ϑ → Finset (Fin G.generatorCount))
    (D : ι → Module.End ℂ (Hilbert n)) (V : ϑ → Module.End ℂ (Hilbert n))
    (hD : Regular K G X u D) (hV : Regular K G Y v V) :
    Regular K G Prod.fst Prod.snd (commutatorInteraction K G X Y u v D V) := by
  have hA (j : ϑ) : StronglySupported K G (swTerm K G Y v V j) (Y j) :=
    localSWGenerator_stronglySupported K G _ _ _ (hV j).1
  have hAs (j : ϑ) : HasCheckSyndrome K G (v j) (swTerm K G Y v V j) :=
    localSWGenerator_syndrome K G _ _ _ (hV j).2.1
  have hAa (j : ϑ) : star (swTerm K G Y v V j) = -swTerm K G Y v V j :=
    localSWGenerator_anti_self K G _ _ _ (hV j).2.2
  intro z
  refine ⟨?_, ?_, ?_⟩
  · exact coalesce_stronglySupported K G _ Prod.fst _
      (fun ij => pairCommutator_stronglySupported K G X Y D (swTerm K G Y v V)
        (fun i => (hD i).1) hA ij) z
  · exact coalesce_syndrome K G _ Prod.snd _
      (fun ij => syndrome_commutator K G (hD ij.1).2.1 (hAs ij.2)) z
  · unfold commutatorInteraction labelled
    apply coalesce_self
    intro ij
    exact LocalProjectedCommutator.commutator_self
      (D ij.1) (swTerm K G Y v V ij.2) (hD ij.1).2.2 (hAa ij.2)

theorem stepTail_regular
    (X : ι → Finset (Fin n)) (Y : ϑ → Finset (Fin n))
    (u : ι → Finset (Fin G.generatorCount)) (v : ϑ → Finset (Fin G.generatorCount))
    (D : ι → Module.End ℂ (Hilbert n)) (V : ϑ → Module.End ℂ (Hilbert n))
    (hD : Regular K G X u D) (hV : Regular K G Y v V) :
    Regular K G Prod.fst Prod.snd (stepTail K G X Y u v D V) := by
  let A := negativeSW K G Y v V
  let O := negativeOff K G Y V
  have hA (j : ϑ) : StronglySupported K G (A j) (Y j) :=
    (localSWGenerator_stronglySupported K G _ _ _ (hV j).1).neg
  have hAs (j : ϑ) : HasCheckSyndrome K G (v j) (A j) :=
    syndrome_neg K G (localSWGenerator_syndrome K G _ _ _ (hV j).2.1)
  have hAa (j : ϑ) : star (A j) = -A j := by
    change star (-localSWGenerator K G (containedChecks G (Y j)) (v j) (V j)) =
      -(-localSWGenerator K G (containedChecks G (Y j)) (v j) (V j))
    rw [star_neg, localSWGenerator_anti_self K G _ _ _ (hV j).2.2]
  have hO (j : ϑ) : StronglySupported K G (O j) (Y j) :=
    (localOffDiagonal_stronglySupported K G _ _ (hV j).1).neg
  have hOs (j : ϑ) : HasCheckSyndrome K G (v j) (O j) :=
    syndrome_neg K G (localOffDiagonal_syndrome K G _ _ _ (hV j).2.1)
  have hOh (j : ϑ) : star (O j) = O j := by
    change star (-localOffDiagonal K G (containedChecks G (Y j)) (V j)) =
      -localOffDiagonal K G (containedChecks G (Y j)) (V j)
    rw [star_neg, localOffDiagonal_self K G _ _ (hV j).2.2]
  intro z
  have hi := integratedTail_stronglySupported G Y Y v v A O K hA hO z
  have h2 := conjugationTail_stronglySupported G Y X v u A D K hA (fun i => (hD i).1) 2 z
  have h1 := conjugationTail_stronglySupported G Y Y v v A V K hA (fun j => (hV j).1) 1 z
  refine ⟨(hi.add h2).add h1, ?_, ?_⟩
  · exact syndrome_add K G (syndrome_add K G
      (integratedTail_syndrome_unconditional G Y Y v v A O K hAs hOs z)
      (conjugationTail_syndrome_unconditional G Y X v u A D K hAs (fun i => (hD i).2.1) 2 z))
      (conjugationTail_syndrome_unconditional G Y Y v v A V K hAs (fun j => (hV j).2.1) 1 z)
  · change star (integratedTail G Y Y v v A O z + conjugationTail G Y X v u A D 2 z +
      conjugationTail G Y Y v v A V 1 z) = _
    rw [star_add, star_add, integratedTail_self G Y Y v v A O hAa hOh,
      conjugationTail_self G Y X v u A D hAa (fun i => (hD i).2.2),
      conjugationTail_self G Y Y v v A V hAa (fun j => (hV j).2.2)]
    rfl

theorem small_regular (X : ι → Finset (Fin n)) (u : ι → Finset (Fin G.generatorCount))
    (D : ι → Module.End ℂ (Hilbert n)) (hD : Regular K G X u D) (cutoff : ℝ) :
    Regular K G X u (small X D cutoff) := by
  intro i
  exact ⟨(truncation_stronglySupported K G X D (fun j => (hD j).1) cutoff i).1,
    (truncation_syndrome K G X D u (fun j => (hD j).2.1) cutoff i).1,
    small_self X D (fun j => (hD j).2.2) cutoff i⟩

end
end GenericStabilizer.InteractionSWNormalForm
