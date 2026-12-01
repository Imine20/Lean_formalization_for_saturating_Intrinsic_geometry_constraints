import GenericStabilizer.InteractionConjugation

/-!
# Genuine local interaction decompositions of exponential conjugation remainders

The positive-order tail is constructed by summing the actual coalesced layers.
Its support, syndrome and local norm are proved from those layers.  Summing
over the finite labels recovers the real first or second exponential remainder.
-/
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

/-- The actual infinite tail on the common finite region/syndrome labels. -/
def conjugationTail (r : ℕ) (z : Label G) : Module.End ℂ (Hilbert n) :=
  sumOperator (fun k => coalescedLayer G X Y a b T U (k + r) z)

/-- Absolute convergence of every label in a positive-order tail. -/
theorem coalescedTail_summable (κ' κ : ℝ) (hκ' : 0 ≤ κ') (hκ : κ' < κ)
    (hT : ∀ i, OperatorSupported (T i) (X i)) (hU : ∀ j, OperatorSupported (U j) (Y j))
    (A B : ℝ) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hA : ∀ q, normAt κ X T q ≤ A) (hB : ∀ q, normAt κ Y U q ≤ B)
    (hsmall : Real.exp 1 * (4 * A / (κ - κ')) < 1)
    (r : ℕ) (hr : 1 ≤ r) (z : Label G) :
    Summable (fun k => operatorNorm (coalescedLayer G X Y a b T U (k + r) z)) := by
  have hq : 0 ≤ Real.exp 1 * (4 * A / (κ - κ')) := by positivity
  apply summable_operatorNorm_of_local_bound κ' hκ' Prod.fst
    (fun k => coalescedLayer G X Y a b T U (k + r))
    (fun k z hz => ?_)
    (fun k => (Real.exp 1 * (4 * A / (κ - κ'))) ^ (k + r) * B)
    (fun k => by positivity) (geometric_tail_hasSum _ B hq hsmall r).summable
    (fun k q => coalescedLayer_normAt_le G κ' κ hκ' hκ X Y a b T U
      hT hU A B hA0 hB0 hA hB (k + r) q) z
  have hk : k + r = (k + (r - 1)) + 1 := by omega
  rw [hk]
  exact coalescedLayer_empty G X Y a b T U hT hU _ z hz

/-- The constructed tail has a uniform local norm with no volume factor. -/
theorem conjugationTail_normAt_le (κ' κ : ℝ) (hκ' : 0 ≤ κ') (hκ : κ' < κ)
    (hT : ∀ i, OperatorSupported (T i) (X i)) (hU : ∀ j, OperatorSupported (U j) (Y j))
    (A B : ℝ) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hA : ∀ q, normAt κ X T q ≤ A) (hB : ∀ q, normAt κ Y U q ≤ B)
    (hsmall : Real.exp 1 * (4 * A / (κ - κ')) < 1)
    (r : ℕ) (hr : 1 ≤ r) (q : Fin n) :
    normAt κ' Prod.fst (conjugationTail G X Y a b T U r) q ≤
      (Real.exp 1 * (4 * A / (κ - κ'))) ^ r * B /
        (1 - Real.exp 1 * (4 * A / (κ - κ'))) := by
  have hq : 0 ≤ Real.exp 1 * (4 * A / (κ - κ')) := by positivity
  exact normAt_sumOperator_le κ' Prod.fst _
    (coalescedTail_summable G X Y a b T U κ' κ hκ' hκ hT hU A B hA0 hB0
      hA hB hsmall r hr) _ (geometric_tail_hasSum _ B hq hsmall r)
    (fun k q => coalescedLayer_normAt_le G κ' κ hκ' hκ X Y a b T U
      hT hU A B hA0 hB0 hA hB (k + r) q) q

/-- Finite label summation recovers the sum of the exact full-operator layers. -/
theorem sum_conjugationTail (r : ℕ)
    (hs : ∀ z, Summable (fun k => operatorNorm (coalescedLayer G X Y a b T U (k + r) z))) :
    (∑ z : Label G, conjugationTail G X Y a b T U r z) =
      sumOperator (fun k => layer T U (k + r)) := by
  unfold conjugationTail
  rw [sum_sumOperator _ (fun z => (hs z).of_norm)]
  congr 1
  funext k
  exact sum_coalescedLayer G X Y a b T U (k + r)

/-- The first tail interaction sums to the actual first conjugation remainder. -/
theorem sum_conjugationTail_first
    (hs : ∀ z, Summable (fun k => operatorNorm (coalescedLayer G X Y a b T U (k + 1) z))) :
    (∑ z : Label G, conjugationTail G X Y a b T U 1 z) =
      physicalFirstRemainder (∑ i : ι, T i) (∑ j : ϑ, U j) := by
  rw [sum_conjugationTail G X Y a b T U 1 hs]
  apply LinearMap.toContinuousLinearMap.injective
  rw [sumOperator_toCLM]
  exact (layers_first_tail_hasSum T U).tsum_eq

/-- The second tail interaction sums to the actual quadratic conjugation remainder. -/
theorem sum_conjugationTail_second
    (hs : ∀ z, Summable (fun k => operatorNorm (coalescedLayer G X Y a b T U (k + 2) z))) :
    (∑ z : Label G, conjugationTail G X Y a b T U 2 z) =
      physicalSecondRemainder (∑ i : ι, T i) (∑ j : ϑ, U j) := by
  rw [sum_conjugationTail G X Y a b T U 2 hs]
  apply LinearMap.toContinuousLinearMap.injective
  rw [sumOperator_toCLM]
  exact (layers_second_tail_hasSum T U).tsum_eq

theorem conjugationTail_stronglySupported (K : CoherentPauliLift C)
    (hT : ∀ i, StronglySupported K G (T i) (X i))
    (hU : ∀ j, StronglySupported K G (U j) (Y j)) (r : ℕ) (z : Label G) :
    StronglySupported K G (conjugationTail G X Y a b T U r z) z.1 :=
  sumOperator_stronglySupported K G _ _
    (fun k => coalescedLayer_stronglySupported K G X Y a b T U hT hU (k + r) z)

theorem conjugationTail_syndrome (K : CoherentPauliLift C)
    (hT : ∀ i, HasCheckSyndrome K G (a i) (T i))
    (hU : ∀ j, HasCheckSyndrome K G (b j) (U j)) (r : ℕ) (z : Label G)
    (hs : Summable (fun k => operatorNorm (coalescedLayer G X Y a b T U (k + r) z))) :
    HasCheckSyndrome K G z.2 (conjugationTail G X Y a b T U r z) :=
  sumOperator_syndrome K G _ _ hs.of_norm
    (fun k => coalescedLayer_syndrome K G X Y a b T U hT hU (k + r) z)

/-- Anti-self-adjoint outer generators preserve self-adjointness order by order. -/
theorem nestedTerm_self (hT : ∀ i, star (T i) = -T i) (hU : ∀ j, star (U j) = U j)
    (r : ℕ) (z : Index ι ϑ r) : star (nestedTerm T U r z) = nestedTerm T U r z := by
  induction r with
  | zero => exact hU z
  | succ r ih =>
    change star (T z.1 * nestedTerm T U r z.2 - nestedTerm T U r z.2 * T z.1) = _
    rw [star_sub, star_mul, star_mul, hT z.1, ih z.2]
    simp only [mul_neg, neg_mul, sub_neg_eq_add, neg_add_eq_sub]
    rfl

theorem conjugationTail_self (hT : ∀ i, star (T i) = -T i) (hU : ∀ j, star (U j) = U j)
    (r : ℕ) (z : Label G) :
    star (conjugationTail G X Y a b T U r z) = conjugationTail G X Y a b T U r z := by
  apply sumOperator_self
  intro k
  apply coalesce_self
  intro j
  change star ((((k + r).factorial : ℂ)⁻¹) • nestedTerm T U (k + r) j) =
    (((k + r).factorial : ℂ)⁻¹) • nestedTerm T U (k + r) j
  have hc : star (((k + r).factorial : ℂ)⁻¹) = (((k + r).factorial : ℂ)⁻¹) := by simp
  rw [star_smul, hc, nestedTerm_self T U hT hU]

end
end GenericStabilizer.InteractionConjugation
