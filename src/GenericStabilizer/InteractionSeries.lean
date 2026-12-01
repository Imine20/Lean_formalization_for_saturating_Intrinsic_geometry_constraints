import GenericStabilizer.InteractionCoalescing
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Actual infinite interaction sums on a fixed finite set of labels

Series are summed in the Banach algebra of continuous physical operators.
Strong support and syndrome equations are preserved, and absolute convergence
allows the same weighted local bounds to pass to the limit. Empty-support
terms are retained; deriving convergence from a local norm explicitly requires
that the particular series has zero empty-support terms.
-/
set_option backward.isDefEq.respectTransparency false

namespace GenericStabilizer.InteractionSeries
open CSSHilbert FractionalDimension PauliInteractionNorm
open InteractionCommutator InteractionWeightedOverlap
open CoherentPauliLift CoherentPauliLift.LocalSupport
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ}

/-- The actual norm-convergent operator sum, viewed again as a linear map. -/
def sumOperator (T : ℕ → Module.End ℂ (Hilbert n)) : Module.End ℂ (Hilbert n) :=
  (∑' k : ℕ, LinearMap.toContinuousLinearMap (T k)).toLinearMap

@[simp] theorem sumOperator_toCLM (T : ℕ → Module.End ℂ (Hilbert n)) :
    LinearMap.toContinuousLinearMap (sumOperator T) =
      ∑' k : ℕ, LinearMap.toContinuousLinearMap (T k) := rfl

/-- Its norm obeys the actual triangle inequality for an absolutely convergent series. -/
theorem operatorNorm_sumOperator_le (T : ℕ → Module.End ℂ (Hilbert n))
    (hT : Summable (fun k => operatorNorm (T k))) :
    operatorNorm (sumOperator T) ≤ ∑' k : ℕ, operatorNorm (T k) := by
  exact norm_tsum_le_tsum_norm hT

/-- A fixed physical commutation equation passes to the sum. -/
theorem sumOperator_commute (T : ℕ → Module.End ℂ (Hilbert n))
    (U : Module.End ℂ (Hilbert n)) (hT : ∀ k, Commute (T k) U) :
    Commute (sumOperator T) U := by
  change sumOperator T * U = U * sumOperator T
  apply LinearMap.toContinuousLinearMap.injective
  change (∑' k : ℕ, LinearMap.toContinuousLinearMap (T k)) *
      LinearMap.toContinuousLinearMap U =
    LinearMap.toContinuousLinearMap U *
      (∑' k : ℕ, LinearMap.toContinuousLinearMap (T k))
  apply (Commute.tsum_left (LinearMap.toContinuousLinearMap U) _).eq
  intro k
  change LinearMap.toContinuousLinearMap (T k * U) =
    LinearMap.toContinuousLinearMap (U * T k)
  rw [(hT k).eq]

/-- True physical support is closed under the actual operator sum. -/
theorem sumOperator_supported (T : ℕ → Module.End ℂ (Hilbert n)) (R : Finset (Fin n))
    (hT : ∀ k, OperatorSupported (T k) R) : OperatorSupported (sumOperator T) R := by
  intro q hq
  constructor
  · have h := sumOperator_commute T (X (Pi.single q 1)) (fun k => by
      change (T k).comp (X (Pi.single q 1)) = (X (Pi.single q 1)).comp (T k)
      exact (hT k q hq).1.symm)
    exact h.eq.symm
  · have h := sumOperator_commute T (Z (Pi.single q 1)) (fun k => by
      change (T k).comp (Z (Pi.single q 1)) = (Z (Pi.single q 1)).comp (T k)
      exact (hT k q hq).2.symm)
    exact h.eq.symm

theorem sumOperator_stronglySupported {C : BinaryStabilizer n}
    (K : CoherentPauliLift C) (G : GeneratingPresentation C)
    (T : ℕ → Module.End ℂ (Hilbert n)) (R : Finset (Fin n))
    (hT : ∀ k, StronglySupported K G (T k) R) :
    StronglySupported K G (sumOperator T) R := by
  refine ⟨sumOperator_supported T R (fun k => (hT k).1), ?_⟩
  intro j hj
  exact sumOperator_commute T (K.op (checkLabel G j)) (fun k => (hT k).2 j hj)

/-- Definite syndrome is also preserved by a genuinely convergent sum. -/
theorem sumOperator_syndrome {C : BinaryStabilizer n}
    (K : CoherentPauliLift C) (G : GeneratingPresentation C)
    (T : ℕ → Module.End ℂ (Hilbert n)) (u : Finset (Fin G.generatorCount))
    (hs : Summable (fun k => LinearMap.toContinuousLinearMap (T k)))
    (hT : ∀ k, HasCheckSyndrome K G u (T k)) :
    HasCheckSyndrome K G u (sumOperator T) := by
  intro j
  apply LinearMap.toContinuousLinearMap.injective
  change LinearMap.toContinuousLinearMap (K.op (checkLabel G j)) *
      (∑' k : ℕ, LinearMap.toContinuousLinearMap (T k)) =
    checkSign G u j • ((∑' k : ℕ, LinearMap.toContinuousLinearMap (T k)) *
      LinearMap.toContinuousLinearMap (K.op (checkLabel G j)))
  have hl := hs.hasSum.mul_left (LinearMap.toContinuousLinearMap (K.op (checkLabel G j)))
  have hr := (hs.hasSum.mul_right
    (LinearMap.toContinuousLinearMap (K.op (checkLabel G j)))).const_smul (checkSign G u j)
  apply HasSum.unique hl
  convert hr using 1
  funext k
  change LinearMap.toContinuousLinearMap (K.op (checkLabel G j) * T k) =
    LinearMap.toContinuousLinearMap (checkSign G u j • (T k * K.op (checkLabel G j)))
  rw [hT k j]

theorem sumOperator_self (T : ℕ → Module.End ℂ (Hilbert n))
    (hT : ∀ k, star (T k) = T k) : star (sumOperator T) = sumOperator T := by
  apply LinearMap.toContinuousLinearMap.injective
  change star (∑' k : ℕ, LinearMap.toContinuousLinearMap (T k)) =
    ∑' k : ℕ, LinearMap.toContinuousLinearMap (T k)
  trans ∑' k : ℕ, star (LinearMap.toContinuousLinearMap (T k))
  · exact tsum_star (f := fun k : ℕ => LinearMap.toContinuousLinearMap (T k))
  apply tsum_congr
  intro k
  change LinearMap.toContinuousLinearMap (star (T k)) = LinearMap.toContinuousLinearMap (T k)
  rw [hT k]

variable {β : Type*} [Fintype β]

/-- Finite label summation commutes with the actual convergent layer sum. -/
theorem sum_sumOperator (T : ℕ → β → Module.End ℂ (Hilbert n))
    (hT : ∀ b, Summable (fun k => LinearMap.toContinuousLinearMap (T k b))) :
    (∑ b : β, sumOperator (fun k => T k b)) = sumOperator (fun k => ∑ b : β, T k b) := by
  apply LinearMap.toContinuousLinearMap.injective
  simp only [map_sum, sumOperator_toCLM]
  exact (Summable.tsum_finsetSum (s := (Finset.univ : Finset β))
    (fun b hb => hT b)).symm

/-- Nonnegative weighted norms of a fixed finite interaction pass to the infinite sum. -/
theorem weighted_norm_sumOperator_le (T : ℕ → β → Module.End ℂ (Hilbert n))
    (w : β → ℝ) (hw : ∀ b, 0 ≤ w b)
    (hT : ∀ b, Summable (fun k => operatorNorm (T k b)))
    (m : ℕ → ℝ) {M : ℝ} (hm : HasSum m M)
    (hbound : ∀ k, (∑ b : β, w b * operatorNorm (T k b)) ≤ m k) :
    (∑ b : β, w b * operatorNorm (sumOperator (fun k => T k b))) ≤ M := by
  have hs : ∀ b, Summable (fun k => w b * operatorNorm (T k b)) :=
    fun b => (hT b).mul_left (w b)
  calc
    _ ≤ ∑ b : β, w b * ∑' k : ℕ, operatorNorm (T k b) :=
      Finset.sum_le_sum (fun b hb => mul_le_mul_of_nonneg_left
        (operatorNorm_sumOperator_le _ (hT b)) (hw b))
    _ = ∑ b : β, ∑' k : ℕ, w b * operatorNorm (T k b) := by
      apply Finset.sum_congr rfl
      intro b hb
      exact (hT b).tsum_mul_left (w b) |>.symm
    _ ≤ M := hasSum_le hbound
      (hasSum_sum (s := (Finset.univ : Finset β)) (fun b hb => (hs b).hasSum)) hm

/-- The limiting interaction obeys the same summed local majorant at every qubit. -/
theorem normAt_sumOperator_le (κ : ℝ) (R : β → Finset (Fin n))
    (T : ℕ → β → Module.End ℂ (Hilbert n))
    (hT : ∀ b, Summable (fun k => operatorNorm (T k b)))
    (m : ℕ → ℝ) {M : ℝ} (hm : HasSum m M)
    (hbound : ∀ k q, normAt κ R (T k) q ≤ m k) (q : Fin n) :
    normAt κ R (fun b => sumOperator (fun k => T k b)) q ≤ M := by
  have h := weighted_norm_sumOperator_le T
    (fun b => if q ∈ R b then Real.exp (κ * (R b).card) else 0)
    (fun b => by split_ifs <;> positivity) hT m hm
    (fun k => by simpa only [normAt, weightedStrength, ite_mul, zero_mul] using hbound k q)
  simpa only [normAt, weightedStrength, ite_mul, zero_mul] using h

/-- An individual nonempty-region term is controlled by the actual local norm. -/
theorem operatorNorm_le_normAt (κ : ℝ) (hκ : 0 ≤ κ) (R : β → Finset (Fin n))
    (T : β → Module.End ℂ (Hilbert n)) (b : β) {q : Fin n} (hq : q ∈ R b) :
    operatorNorm (T b) ≤ normAt κ R T q := by
  have he : 1 ≤ Real.exp (κ * (R b).card) :=
    Real.one_le_exp_iff.mpr (by positivity)
  calc
    _ ≤ Real.exp (κ * (R b).card) * operatorNorm (T b) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right he (operatorNorm_nonneg _)
    _ ≤ normAt κ R T q := by
      change _ ≤ ∑ c : β, if q ∈ R c then
        Real.exp (κ * (R c).card) * operatorNorm (T c) else 0
      simpa only [if_pos hq] using Finset.single_le_sum
        (fun c hc => show 0 ≤ (if q ∈ R c then
          Real.exp (κ * (R c).card) * operatorNorm (T c) else 0) by
          have hnon := operatorNorm_nonneg (T c)
          split_ifs <;> positivity)
        (Finset.mem_univ b)

/-- For a series with zero empty-region terms, local bounds really imply absolute convergence. -/
theorem summable_operatorNorm_of_local_bound (κ : ℝ) (hκ : 0 ≤ κ)
    (R : β → Finset (Fin n)) (T : ℕ → β → Module.End ℂ (Hilbert n))
    (hempty : ∀ k b, R b = ∅ → T k b = 0)
    (m : ℕ → ℝ) (hm0 : ∀ k, 0 ≤ m k) (hm : Summable m)
    (hbound : ∀ k q, normAt κ R (T k) q ≤ m k) (b : β) :
    Summable (fun k => operatorNorm (T k b)) := by
  apply hm.of_nonneg_of_le (fun k => operatorNorm_nonneg _) 
  intro k
  by_cases hR : R b = ∅
  · simpa only [hempty k b hR, operatorNorm_zero] using hm0 k
  · obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.mpr hR
    exact (operatorNorm_le_normAt κ hκ R (T k) b hq).trans (hbound k q)

end
end GenericStabilizer.InteractionSeries
