import GenericStabilizer.InteractionSeries
import GenericStabilizer.InteractionNestedConjugationBridge
import GenericStabilizer.CheckHamiltonianSWSeriesBounds

/-!
# Fixed-label interactions for the actual exponential conjugation tails

Each finite commutator layer is factorial-weighted and merged by its exact
region and syndrome.  The standard nested commutator estimate then gives a
geometric local-norm majorant, uniformly in the number of physical qubits.
-/
set_option backward.isDefEq.respectTransparency false
namespace GenericStabilizer.InteractionConjugation
open CSSHilbert FractionalDimension PauliInteractionNorm
open CoherentPauliLift CoherentPauliLift.LocalSupport
open InteractionCommutator InteractionWeightedOverlap InteractionNestedCommutator
open InteractionSyndromeAlgebra InteractionCoalescing InteractionSeries
open InteractionNestedConjugationBridge OperatorConjugation
open scoped BigOperators Classical
noncomputable section
universe u
variable {n : ℕ} {C : BinaryStabilizer n} {ι ϑ : Type u} [Fintype ι] [Fintype ϑ]

/-- Scalar multiplication acts exactly on every actual weighted local norm. -/
theorem normAt_smul (κ : ℝ) (X : ι → Finset (Fin n))
    (T : ι → Module.End ℂ (Hilbert n)) (a : ℂ) (q : Fin n) :
    normAt κ X (fun i => a • T i) q = ‖a‖ * normAt κ X T q := by
  unfold normAt weightedStrength
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : q ∈ X i
  · simp only [if_pos h, operatorNorm_smul]
    ring
  · simp only [if_neg h, mul_zero]

/-- One actual layer on the fixed finite region/syndrome label space. -/
def coalescedLayer (G : GeneratingPresentation C)
    (X : ι → Finset (Fin n)) (Y : ϑ → Finset (Fin n))
    (a : ι → Finset (Fin G.generatorCount)) (b : ϑ → Finset (Fin G.generatorCount))
    (T : ι → Module.End ℂ (Hilbert n)) (U : ϑ → Module.End ℂ (Hilbert n))
    (r : ℕ) : Label G → Module.End ℂ (Hilbert n) :=
  labelled G (nestedSupport X Y r) (nestedSyndrome G a b r)
    (fun z => ((r.factorial : ℂ)⁻¹) • nestedTerm T U r z)

theorem sum_coalescedLayer (G : GeneratingPresentation C)
    (X : ι → Finset (Fin n)) (Y : ϑ → Finset (Fin n))
    (a : ι → Finset (Fin G.generatorCount)) (b : ϑ → Finset (Fin G.generatorCount))
    (T : ι → Module.End ℂ (Hilbert n)) (U : ϑ → Module.End ℂ (Hilbert n)) (r : ℕ) :
    (∑ z : Label G, coalescedLayer G X Y a b T U r z) = layer T U r := by
  rw [coalescedLayer, sum_labelled, layer, Finset.smul_sum]

/-- The coalesced layer has an actual n-independent geometric local-norm bound. -/
theorem coalescedLayer_normAt_le (G : GeneratingPresentation C)
    (κ' κ : ℝ) (hκ' : 0 ≤ κ') (hκ : κ' < κ)
    (X : ι → Finset (Fin n)) (Y : ϑ → Finset (Fin n))
    (a : ι → Finset (Fin G.generatorCount)) (b : ϑ → Finset (Fin G.generatorCount))
    (T : ι → Module.End ℂ (Hilbert n)) (U : ϑ → Module.End ℂ (Hilbert n))
    (hT : ∀ i, OperatorSupported (T i) (X i)) (hU : ∀ j, OperatorSupported (U j) (Y j))
    (A B : ℝ) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hA : ∀ q, normAt κ X T q ≤ A) (hB : ∀ q, normAt κ Y U q ≤ B)
    (r : ℕ) (q : Fin n) :
    normAt κ' Prod.fst (coalescedLayer G X Y a b T U r) q ≤
      (Real.exp 1 * (4 * A / (κ - κ'))) ^ r * B := by
  have hc : 0 ≤ 4 * A / (κ - κ') := by positivity
  calc
    _ ≤ normAt κ' (nestedSupport X Y r)
        (fun z => ((r.factorial : ℂ)⁻¹) • nestedTerm T U r z) q :=
      normAt_labelled_le G κ' _ _ _ q
    _ = (r.factorial : ℝ)⁻¹ *
        normAt κ' (nestedSupport X Y r) (nestedTerm T U r) q := by
      rw [normAt_smul, norm_inv, Complex.norm_natCast]
    _ ≤ (r.factorial : ℝ)⁻¹ * ((4 * (r : ℝ) * A / (κ - κ')) ^ r * B) :=
      mul_le_mul_of_nonneg_left
        (nested_normAt_le κ' κ hκ' hκ X Y T U hT hU A B hA0 hB0 hA hB r q) (by positivity)
    _ = (((4 * A / (κ - κ')) * (r : ℝ)) ^ r / (r.factorial : ℝ)) * B := by
      have he : 4 * (r : ℝ) * A / (κ - κ') =
          (4 * A / (κ - κ')) * (r : ℝ) := by ring
      rw [he]
      ring
    _ ≤ (Real.exp 1 * (4 * A / (κ - κ'))) ^ r * B :=
      mul_le_mul_of_nonneg_right (scaled_pow_div_factorial_le _ hc r) hB0

/-- Positive-order layers have no hidden empty-support scalar component. -/
theorem coalescedLayer_empty (G : GeneratingPresentation C)
    (X : ι → Finset (Fin n)) (Y : ϑ → Finset (Fin n))
    (a : ι → Finset (Fin G.generatorCount)) (b : ϑ → Finset (Fin G.generatorCount))
    (T : ι → Module.End ℂ (Hilbert n)) (U : ϑ → Module.End ℂ (Hilbert n))
    (hT : ∀ i, OperatorSupported (T i) (X i)) (hU : ∀ j, OperatorSupported (U j) (Y j))
    (r : ℕ) (z : Label G) (hz : z.1 = ∅) :
    coalescedLayer G X Y a b T U (r + 1) z = 0 := by
  unfold coalescedLayer labelled coalesce
  apply Finset.sum_eq_zero
  intro j hj
  split_ifs with h
  · have hj0 : nestedSupport X Y (r + 1) j = ∅ :=
      (congrArg Prod.fst h).trans hz
    change (((r + 1).factorial : ℂ)⁻¹) • nestedTerm T U (r + 1) j = 0
    rw [nestedTerm_zero_of_empty_support X Y T U hT hU r j hj0, smul_zero]
  · rfl

theorem coalescedLayer_stronglySupported (K : CoherentPauliLift C) (G : GeneratingPresentation C)
    (X : ι → Finset (Fin n)) (Y : ϑ → Finset (Fin n))
    (a : ι → Finset (Fin G.generatorCount)) (b : ϑ → Finset (Fin G.generatorCount))
    (T : ι → Module.End ℂ (Hilbert n)) (U : ϑ → Module.End ℂ (Hilbert n))
    (hT : ∀ i, StronglySupported K G (T i) (X i))
    (hU : ∀ j, StronglySupported K G (U j) (Y j)) (r : ℕ) (z : Label G) :
    StronglySupported K G (coalescedLayer G X Y a b T U r z) z.1 := by
  apply coalesce_stronglySupported K G _ Prod.fst
  intro j
  exact (nestedTerm_stronglySupported K G X Y T U hT hU r j).smul _

theorem coalescedLayer_syndrome (K : CoherentPauliLift C) (G : GeneratingPresentation C)
    (X : ι → Finset (Fin n)) (Y : ϑ → Finset (Fin n))
    (a : ι → Finset (Fin G.generatorCount)) (b : ϑ → Finset (Fin G.generatorCount))
    (T : ι → Module.End ℂ (Hilbert n)) (U : ϑ → Module.End ℂ (Hilbert n))
    (hT : ∀ i, HasCheckSyndrome K G (a i) (T i))
    (hU : ∀ j, HasCheckSyndrome K G (b j) (U j)) (r : ℕ) (z : Label G) :
    HasCheckSyndrome K G z.2 (coalescedLayer G X Y a b T U r z) := by
  apply coalesce_syndrome K G _ Prod.snd
  intro j
  exact syndrome_smul K G (nestedTerm_syndrome K G a b T U hT hU r j) _

end
end GenericStabilizer.InteractionConjugation
