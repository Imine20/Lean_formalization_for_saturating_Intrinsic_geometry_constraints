import GenericStabilizer.InteractionConjugationTail

/-! The integrated first commutator tail represents the true H0 second remainder,
using its small SW commutator instead of the extensive norm of H0. -/
set_option backward.isDefEq.respectTransparency false
namespace GenericStabilizer.InteractionConjugation
open CSSHilbert FractionalDimension PauliInteractionNorm
open CoherentPauliLift CoherentPauliLift.LocalSupport
open InteractionCommutator InteractionNestedCommutator InteractionSyndromeAlgebra
open InteractionCoalescing InteractionSeries InteractionNestedConjugationBridge OperatorConjugation
open scoped BigOperators Classical
noncomputable section
universe u
variable {n : ℕ} {C : BinaryStabilizer n} {ι ϑ : Type u} [Fintype ι] [Fintype ϑ]
variable (G : GeneratingPresentation C)
variable (X : ι → Finset (Fin n)) (Y : ϑ → Finset (Fin n))
variable (a : ι → Finset (Fin G.generatorCount)) (b : ϑ → Finset (Fin G.generatorCount))
variable (T : ι → Module.End ℂ (Hilbert n)) (U : ϑ → Module.End ℂ (Hilbert n))

def integratedLayer (k : ℕ) (z : Label G) : Module.End ℂ (Hilbert n) :=
  ((k + 2 : ℕ) : ℂ)⁻¹ • coalescedLayer G X Y a b T U (k + 1) z

def integratedTail (z : Label G) : Module.End ℂ (Hilbert n) :=
  sumOperator (fun k => integratedLayer G X Y a b T U k z)

theorem integrated_coefficient_norm_le (k : ℕ) : ‖((k + 2 : ℕ) : ℂ)⁻¹‖ ≤ 1 := by
  have hk : (1 : ℝ) ≤ (k + 2 : ℕ) := by exact_mod_cast (by omega : 1 ≤ k + 2)
  simpa only [norm_inv, Complex.norm_natCast, one_div] using
    (div_le_self (by norm_num : (0 : ℝ) ≤ 1) hk)

theorem integratedLayer_norm_le (k : ℕ) (z : Label G) :
    operatorNorm (integratedLayer G X Y a b T U k z) ≤
      operatorNorm (coalescedLayer G X Y a b T U (k + 1) z) := by
  rw [integratedLayer, operatorNorm_smul]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right
    (integrated_coefficient_norm_le k) (operatorNorm_nonneg _)

theorem integratedLayer_normAt_le (κ : ℝ) (k : ℕ) (q : Fin n) :
    normAt κ Prod.fst (integratedLayer G X Y a b T U k) q ≤
      normAt κ Prod.fst (coalescedLayer G X Y a b T U (k + 1)) q := by
  change normAt κ Prod.fst (fun z => ((k + 2 : ℕ) : ℂ)⁻¹ •
    coalescedLayer G X Y a b T U (k + 1) z) q ≤ _
  rw [normAt_smul]
  simpa only [one_mul, normAt] using mul_le_mul_of_nonneg_right
    (integrated_coefficient_norm_le k)
    (InteractionWeightedOverlap.weightedStrength_nonneg κ Prod.fst _
      (fun z => operatorNorm_nonneg _) q)

theorem integratedLayer_summable
    (hs : ∀ z, Summable (fun k => operatorNorm (coalescedLayer G X Y a b T U (k + 1) z)))
    (z : Label G) : Summable (fun k => operatorNorm (integratedLayer G X Y a b T U k z)) :=
  (hs z).of_nonneg_of_le (fun k => operatorNorm_nonneg _)
    (fun k => integratedLayer_norm_le G X Y a b T U k z)

/-- The integrated tail has the ordinary first-tail local majorant. -/
theorem integratedTail_normAt_le (κ' κ : ℝ) (hκ' : 0 ≤ κ') (hκ : κ' < κ)
    (hT : ∀ i, OperatorSupported (T i) (X i)) (hU : ∀ j, OperatorSupported (U j) (Y j))
    (A B : ℝ) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hA : ∀ q, normAt κ X T q ≤ A) (hB : ∀ q, normAt κ Y U q ≤ B)
    (hsmall : Real.exp 1 * (4 * A / (κ - κ')) < 1) (q : Fin n) :
    normAt κ' Prod.fst (integratedTail G X Y a b T U) q ≤
      (Real.exp 1 * (4 * A / (κ - κ'))) * B /
        (1 - Real.exp 1 * (4 * A / (κ - κ'))) := by
  have hq : 0 ≤ Real.exp 1 * (4 * A / (κ - κ')) := by positivity
  have hs := integratedLayer_summable G X Y a b T U
    (coalescedTail_summable G X Y a b T U κ' κ hκ' hκ hT hU A B hA0 hB0 hA hB hsmall 1 le_rfl)
  have h := normAt_sumOperator_le κ' Prod.fst _ hs _ (geometric_tail_hasSum _ B hq hsmall 1)
    (fun k q => (integratedLayer_normAt_le G X Y a b T U κ' k q).trans
      (coalescedLayer_normAt_le G κ' κ hκ' hκ X Y a b T U
        hT hU A B hA0 hB0 hA hB (k + 1) q)) q
  change normAt κ' Prod.fst (fun z => sumOperator
    (fun k => integratedLayer G X Y a b T U k z)) q ≤ _
  simpa only [pow_one] using h

/-- The exact full-operator integrated series is a second exponential remainder
whenever U is the actual first commutator. -/
theorem integrated_layers_hasSum (H : Module.End ℂ (Hilbert n))
    (hcomm : (∑ j : ϑ, U j) = (∑ i : ι, T i) * H - H * (∑ i : ι, T i)) :
    HasSum (fun k : ℕ => LinearMap.toContinuousLinearMap
      (((k + 2 : ℕ) : ℂ)⁻¹ • layer T U (k + 1)))
      (LinearMap.toContinuousLinearMap (physicalSecondRemainder (∑ i : ι, T i) H)) := by
  have hbase := conjugation_second_tail_hasSum
    (LinearMap.toContinuousLinearMap (∑ i : ι, T i)) (LinearMap.toContinuousLinearMap H)
  have he (k : ℕ) : LinearMap.toContinuousLinearMap
      (((k + 2 : ℕ) : ℂ)⁻¹ • layer T U (k + 1)) =
      (((k + 2).factorial : ℂ)⁻¹) •
        ((commutatorMap (LinearMap.toContinuousLinearMap (∑ i : ι, T i)) ^ (k + 2))
          (LinearMap.toContinuousLinearMap H)) := by
    rw [map_smul, layer_toCLM, hcomm, map_sub, toCLM_mul, toCLM_mul]
    rw [← commutatorMap_apply]
    have hp := congrArg
      (fun f : (Hilbert n →L[ℂ] Hilbert n) →L[ℂ] (Hilbert n →L[ℂ] Hilbert n) =>
        f (LinearMap.toContinuousLinearMap H))
      (pow_succ (commutatorMap (LinearMap.toContinuousLinearMap (∑ i : ι, T i))) (k + 1))
    rw [mul_apply_eq_comp] at hp
    rw [← hp, smul_smul]
    congr 1
    have hf : ((k + 2).factorial : ℂ) = ((k + 2 : ℕ) : ℂ) * ((k + 1).factorial : ℂ) := by
      exact_mod_cast Nat.factorial_succ (k + 1)
    rw [hf, mul_inv_rev]
    ring
  simpa only [he, physicalSecondRemainder, map_sub, physicalConjugate_toCLM, toCLM_mul]
    using hbase

theorem sum_integratedTail (H : Module.End ℂ (Hilbert n))
    (hcomm : (∑ j : ϑ, U j) = (∑ i : ι, T i) * H - H * (∑ i : ι, T i))
    (hs : ∀ z, Summable (fun k => operatorNorm (integratedLayer G X Y a b T U k z))) :
    (∑ z : Label G, integratedTail G X Y a b T U z) =
      physicalSecondRemainder (∑ i : ι, T i) H := by
  unfold integratedTail
  rw [sum_sumOperator _ (fun z => (hs z).of_norm)]
  have he (k : ℕ) : (∑ z : Label G, integratedLayer G X Y a b T U k z) =
      ((k + 2 : ℕ) : ℂ)⁻¹ • layer T U (k + 1) := by
    simp only [integratedLayer, ← Finset.smul_sum, sum_coalescedLayer]
  simp only [he]
  apply LinearMap.toContinuousLinearMap.injective
  rw [sumOperator_toCLM]
  exact (integrated_layers_hasSum T U H hcomm).tsum_eq

theorem integratedTail_stronglySupported (K : CoherentPauliLift C)
    (hT : ∀ i, StronglySupported K G (T i) (X i))
    (hU : ∀ j, StronglySupported K G (U j) (Y j)) (z : Label G) :
    StronglySupported K G (integratedTail G X Y a b T U z) z.1 :=
  sumOperator_stronglySupported K G _ _ (fun k =>
    (coalescedLayer_stronglySupported K G X Y a b T U hT hU (k + 1) z).smul _)

theorem integratedTail_syndrome (K : CoherentPauliLift C)
    (hT : ∀ i, HasCheckSyndrome K G (a i) (T i))
    (hU : ∀ j, HasCheckSyndrome K G (b j) (U j)) (z : Label G)
    (hs : Summable (fun k => operatorNorm (integratedLayer G X Y a b T U k z))) :
    HasCheckSyndrome K G z.2 (integratedTail G X Y a b T U z) :=
  sumOperator_syndrome K G _ _ hs.of_norm (fun k => syndrome_smul K G
    (coalescedLayer_syndrome K G X Y a b T U hT hU (k + 1) z) _)

theorem integratedTail_self (hT : ∀ i, star (T i) = -T i) (hU : ∀ j, star (U j) = U j)
    (z : Label G) : star (integratedTail G X Y a b T U z) = integratedTail G X Y a b T U z := by
  apply sumOperator_self
  intro k
  unfold integratedLayer
  rw [star_smul]
  have hc : star (((k + 2 : ℕ) : ℂ)⁻¹) = (((k + 2 : ℕ) : ℂ)⁻¹) := by simp
  rw [hc]
  congr 1
  apply coalesce_self
  intro j
  change star ((((k + 1).factorial : ℂ)⁻¹) • nestedTerm T U (k + 1) j) = _
  rw [star_smul, nestedTerm_self T U hT hU]
  congr 1
  simp

end
end GenericStabilizer.InteractionConjugation
