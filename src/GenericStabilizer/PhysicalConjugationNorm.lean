import GenericStabilizer.InteractionSWNormalForm

/-! Exact Hilbert norm preservation for the actual unitaries and truncation errors. -/
set_option backward.isDefEq.respectTransparency false
namespace GenericStabilizer.CoherentPauliLift
open CSSHilbert FractionalDimension PauliInteractionNorm
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ}

theorem toCLM_mem_unitary (U : Module.End ℂ (Hilbert n))
    (hU : U ∈ unitary (Module.End ℂ (Hilbert n))) :
    LinearMap.toContinuousLinearMap U ∈ unitary (Hilbert n →L[ℂ] Hilbert n) := by
  obtain ⟨hl, hr⟩ := Unitary.mem_iff.mp hU
  apply Unitary.mem_iff.mpr
  constructor
  · change LinearMap.toContinuousLinearMap (star U * U) = LinearMap.toContinuousLinearMap 1
    rw [hl]
  · change LinearMap.toContinuousLinearMap (U * star U) = LinearMap.toContinuousLinearMap 1
    rw [hr]

/-- This is the actual physical operator norm, not a formal interaction norm. -/
theorem physicalConjugate_operatorNorm (A T : Module.End ℂ (Hilbert n))
    (hA : star A = -A) : operatorNorm (physicalConjugate A T) = operatorNorm T := by
  have hu := toCLM_mem_unitary (physicalExp A) (physicalExp_unitary A hA)
  have hn : star (-A) = -(-A) := by rw [star_neg, hA]
  have hv := toCLM_mem_unitary (physicalExp (-A)) (physicalExp_unitary (-A) hn)
  unfold operatorNorm physicalConjugate
  rw [InteractionNestedConjugationBridge.toCLM_mul, InteractionNestedConjugationBridge.toCLM_mul]
  rw [CStarRing.norm_mul_mem_unitary _ hv, CStarRing.norm_mem_unitary_mul _ hu]

end
end GenericStabilizer.CoherentPauliLift

namespace GenericStabilizer.InteractionSWNormalForm
open CSSHilbert FractionalDimension PauliInteractionNorm
open CoherentPauliLift InteractionCoalescing InteractionCommutator InteractionSWStep InteractionImprovedCommutator
open scoped BigOperators Classical
noncomputable section
universe u
variable {n : ℕ} {C : BinaryStabilizer n} {ι ϑ : Type u} [Fintype ι] [Fintype ϑ]
variable (K : CoherentPauliLift C) (G : GeneratingPresentation C)

theorem negativeSW_sum_anti_self (Y : ϑ → Finset (Fin n))
    (v : ϑ → Finset (Fin G.generatorCount)) (V : ϑ → Module.End ℂ (Hilbert n))
    (hself : ∀ j, star (V j) = V j) :
    star (∑ j, negativeSW K G Y v V j) = -(∑ j, negativeSW K G Y v V j) := by
  have hn (j : ϑ) : star (negativeSW K G Y v V j) = -negativeSW K G Y v V j := by
    change star (-localSWGenerator K G (CoherentPauliLift.LocalSupport.containedChecks G (Y j))
      (v j) (V j)) = -(-localSWGenerator K G _ _ _)
    rw [star_neg, localSWGenerator_anti_self K G _ _ _ (hself j)]
  rw [star_sum]
  simp only [hn, Finset.sum_neg_distrib]

/-- The accumulated error increases only by the actual discarded large terms. -/
theorem errorNext_operatorNorm_le
    (X : ι → Finset (Fin n)) (Y : ϑ → Finset (Fin n))
    (u : ι → Finset (Fin G.generatorCount)) (v : ϑ → Finset (Fin G.generatorCount))
    (D : ι → Module.End ℂ (Hilbert n)) (V : ϑ → Module.End ℂ (Hilbert n))
    (hself : ∀ j, star (V j) = V j) (cutoff κ : ℝ) (hc : 0 < cutoff) (hκ : 0 ≤ κ)
    (E : Module.End ℂ (Hilbert n)) (eta : ℝ)
    (hlocal : ∀ q : Fin n, normAt κ Prod.fst (rawNext K G X Y u v D V) q ≤ eta) :
    operatorNorm (errorNext K G X Y u v D V cutoff E) ≤
      operatorNorm E + (n : ℝ) * Real.exp (-κ * cutoff) * eta := by
  unfold errorNext
  have h := operatorNorm_add_le
    (physicalConjugate (∑ j, negativeSW K G Y v V j) E)
    (∑ z : Label G, largeNext K G X Y u v D V cutoff z)
  rw [physicalConjugate_operatorNorm _ E (negativeSW_sum_anti_self K G Y v V hself)] at h
  exact h.trans (add_le_add le_rfl
    (InteractionTruncation.large_operatorNorm_sum_le κ hκ Prod.fst
      (rawNext K G X Y u v D V) cutoff hc eta hlocal))

end
end GenericStabilizer.InteractionSWNormalForm
