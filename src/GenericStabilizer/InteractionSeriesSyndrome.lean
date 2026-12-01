import GenericStabilizer.InteractionIntegratedTail

/-! Homogeneous syndrome equations hold for the actual tsum even when it is
not summable, because that case is defined to be zero. This is only an
algebraic closure statement; analytic identities still require convergence. -/
set_option backward.isDefEq.respectTransparency false
namespace GenericStabilizer.InteractionSeries
open CSSHilbert FractionalDimension
open CoherentPauliLift
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {C : BinaryStabilizer n}

theorem sumOperator_syndrome_unconditional (K : CoherentPauliLift C) (G : GeneratingPresentation C)
    (T : ℕ → Module.End ℂ (Hilbert n)) (u : Finset (Fin G.generatorCount))
    (hT : ∀ k, HasCheckSyndrome K G u (T k)) : HasCheckSyndrome K G u (sumOperator T) := by
  by_cases hs : Summable (fun k => LinearMap.toContinuousLinearMap (T k))
  · exact sumOperator_syndrome K G T u hs hT
  · have hz : sumOperator T = 0 := by simp [sumOperator, tsum_eq_zero_of_not_summable hs]
    rw [hz]
    exact InteractionSyndromeAlgebra.syndrome_zero K G u

end
end GenericStabilizer.InteractionSeries

namespace GenericStabilizer.InteractionConjugation
open CSSHilbert FractionalDimension PauliInteractionNorm
open CoherentPauliLift InteractionCoalescing InteractionSeries
open scoped BigOperators Classical
noncomputable section
universe u
variable {n : ℕ} {C : BinaryStabilizer n} {ι ϑ : Type u} [Fintype ι] [Fintype ϑ]
variable (G : GeneratingPresentation C)
variable (X : ι → Finset (Fin n)) (Y : ϑ → Finset (Fin n))
variable (a : ι → Finset (Fin G.generatorCount)) (b : ϑ → Finset (Fin G.generatorCount))
variable (T : ι → Module.End ℂ (Hilbert n)) (U : ϑ → Module.End ℂ (Hilbert n))

theorem conjugationTail_syndrome_unconditional (K : CoherentPauliLift C)
    (hT : ∀ i, HasCheckSyndrome K G (a i) (T i))
    (hU : ∀ j, HasCheckSyndrome K G (b j) (U j)) (r : ℕ) (z : Label G) :
    HasCheckSyndrome K G z.2 (conjugationTail G X Y a b T U r z) :=
  sumOperator_syndrome_unconditional K G _ _
    (fun k => coalescedLayer_syndrome K G X Y a b T U hT hU (k + r) z)

theorem integratedTail_syndrome_unconditional (K : CoherentPauliLift C)
    (hT : ∀ i, HasCheckSyndrome K G (a i) (T i))
    (hU : ∀ j, HasCheckSyndrome K G (b j) (U j)) (z : Label G) :
    HasCheckSyndrome K G z.2 (integratedTail G X Y a b T U z) :=
  sumOperator_syndrome_unconditional K G _ _ (fun k => syndrome_smul K G
    (coalescedLayer_syndrome K G X Y a b T U hT hU (k + 1) z) _)

end
end GenericStabilizer.InteractionConjugation
