import GenericStabilizer.InteractionWeightedOverlap
import GenericStabilizer.OperatorNormAlgebra
import GenericStabilizer.CheckHamiltonianStrongSupportAlgebra

/-!
# Actual weighted interaction commutators

Pair terms are the physical operator commutators and retain the union of
their true strong supports. Disjoint terms vanish. Finite overlap counting
then gives the weight-loss bound 4 A B / (κ - κ'), with no dependence on n.
-/
namespace GenericStabilizer.InteractionCommutator
open CSSHilbert FractionalDimension PauliInteractionNorm InteractionWeightedOverlap
open CoherentPauliLift.LocalSupport
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {ι ϑ : Type*} [Fintype ι] [Fintype ϑ]

/-- Weighted strength at an actual physical qubit, avoiding any empty supremum. -/
def normAt (κ : ℝ) (X : ι → Finset (Fin n))
    (T : ι → Module.End ℂ (Hilbert n)) (q : Fin n) : ℝ :=
  weightedStrength κ X (fun i => operatorNorm (T i)) q

def pairSupport (X : ι → Finset (Fin n)) (Y : ϑ → Finset (Fin n))
    (ij : ι × ϑ) : Finset (Fin n) := X ij.1 ∪ Y ij.2

def pairCommutator (T : ι → Module.End ℂ (Hilbert n))
    (U : ϑ → Module.End ℂ (Hilbert n)) (ij : ι × ϑ) : Module.End ℂ (Hilbert n) :=
  T ij.1 * U ij.2 - U ij.2 * T ij.1

theorem pairCommutator_sum (T : ι → Module.End ℂ (Hilbert n))
    (U : ϑ → Module.End ℂ (Hilbert n)) :
    (∑ ij : ι × ϑ, pairCommutator T U ij) =
      (∑ i : ι, T i) * (∑ j : ϑ, U j) - (∑ j : ϑ, U j) * (∑ i : ι, T i) := by
  simp only [pairCommutator, Fintype.sum_prod_type, Finset.sum_sub_distrib,
    Finset.sum_mul, Finset.mul_sum]
  congr 1
  exact Finset.sum_comm

theorem pairCommutator_stronglySupported {C : BinaryStabilizer n}
    (K : CoherentPauliLift C) (G : GeneratingPresentation C)
    (X : ι → Finset (Fin n)) (Y : ϑ → Finset (Fin n))
    (T : ι → Module.End ℂ (Hilbert n)) (U : ϑ → Module.End ℂ (Hilbert n))
    (hT : ∀ i, StronglySupported K G (T i) (X i))
    (hU : ∀ j, StronglySupported K G (U j) (Y j)) (ij : ι × ϑ) :
    StronglySupported K G (pairCommutator T U ij) (pairSupport X Y ij) :=
  (hT ij.1).commutator (hU ij.2)

private theorem union_weight_commutator_le (κ' κ : ℝ) (hκ' : 0 ≤ κ') (hκ : κ' ≤ κ)
    (R S : Finset (Fin n)) (T U : Module.End ℂ (Hilbert n)) :
    Real.exp (κ' * (R ∪ S).card) * operatorNorm (T * U - U * T) ≤
      2 * (Real.exp (κ' * R.card) * operatorNorm T) *
        (Real.exp (κ * S.card) * operatorNorm U) := by
  have hc : ((R ∪ S).card : ℝ) ≤ (R.card : ℝ) + S.card := by
    exact_mod_cast Finset.card_union_le R S
  have hs : (0 : ℝ) ≤ S.card := by positivity
  have he : Real.exp (κ' * (R ∪ S).card) ≤
      Real.exp (κ' * R.card) * Real.exp (κ * S.card) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  calc
    _ ≤ (Real.exp (κ' * R.card) * Real.exp (κ * S.card)) *
        (2 * operatorNorm T * operatorNorm U) :=
      mul_le_mul he (operatorNorm_commutator_le T U)
        (operatorNorm_nonneg _) (by positivity)
    _ = _ := by ring

private theorem union_weight_commutator_le_right (κ' κ : ℝ) (hκ' : 0 ≤ κ') (hκ : κ' ≤ κ)
    (R S : Finset (Fin n)) (T U : Module.End ℂ (Hilbert n)) :
    Real.exp (κ' * (R ∪ S).card) * operatorNorm (T * U - U * T) ≤
      2 * (Real.exp (κ' * S.card) * operatorNorm U) *
        (Real.exp (κ * R.card) * operatorNorm T) := by
  have h := union_weight_commutator_le κ' κ hκ' hκ S R U T
  have he : operatorNorm (U * T - T * U) = operatorNorm (T * U - U * T) := by
    rw [← neg_sub (T * U) (U * T), operatorNorm_neg]
  simpa only [Finset.union_comm S R, he] using h

private theorem pair_bound (κ' κ : ℝ) (hκ' : 0 ≤ κ') (hκ : κ' ≤ κ)
    (R S : Finset (Fin n)) (T U : Module.End ℂ (Hilbert n))
    (hT : OperatorSupported T R) (hU : OperatorSupported U S) (q : Fin n) :
    (if q ∈ R ∪ S then Real.exp (κ' * (R ∪ S).card) * operatorNorm (T * U - U * T) else 0) ≤
    2 * ((if q ∈ R then Real.exp (κ' * R.card) * operatorNorm T *
      (if ¬ Disjoint R S then Real.exp (κ * S.card) * operatorNorm U else 0) else 0) +
      (if q ∈ S then Real.exp (κ' * S.card) * operatorNorm U *
      (if ¬ Disjoint S R then Real.exp (κ * R.card) * operatorNorm T else 0) else 0)) := by
  have ht0 := operatorNorm_nonneg T
  have hu0 := operatorNorm_nonneg U
  by_cases hd : Disjoint R S
  · have hz : T * U - U * T = 0 := sub_eq_zero.mpr (commute_of_disjoint hT hU hd)
    simp [hz, hd, hd.symm]
  · have hd' : ¬ Disjoint S R := fun h => hd h.symm
    simp only [if_pos hd, if_pos hd']
    by_cases hqR : q ∈ R
    · rw [if_pos (Finset.mem_union_left S hqR), if_pos hqR]
      have hnon : 0 ≤ (if q ∈ S then Real.exp (κ' * S.card) * operatorNorm U *
          (Real.exp (κ * R.card) * operatorNorm T) else 0) := by split_ifs <;> positivity
      have h := union_weight_commutator_le κ' κ hκ' hκ R S T U
      nlinarith
    · by_cases hqS : q ∈ S
      · rw [if_pos (Finset.mem_union_right R hqS), if_neg hqR, if_pos hqS, zero_add]
        have h := union_weight_commutator_le_right κ' κ hκ' hκ R S T U
        nlinarith
      · simp [hqR, hqS]

/-- The actual commutator interaction obeys a uniform exponential-weight loss bound. -/
theorem normAt_pairCommutator_le (κ' κ : ℝ) (hκ' : 0 ≤ κ') (hκ : κ' < κ)
    (X : ι → Finset (Fin n)) (Y : ϑ → Finset (Fin n))
    (T : ι → Module.End ℂ (Hilbert n)) (U : ϑ → Module.End ℂ (Hilbert n))
    (hT : ∀ i, OperatorSupported (T i) (X i)) (hU : ∀ j, OperatorSupported (U j) (Y j))
    (A B : ℝ) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hA : ∀ q, normAt κ X T q ≤ A) (hB : ∀ q, normAt κ Y U q ≤ B) (q : Fin n) :
    normAt κ' (pairSupport X Y) (pairCommutator T U) q ≤ 4 * A * B / (κ - κ') := by
  let leftTerm (i : ι) (j : ϑ) : ℝ := if q ∈ X i then
    Real.exp (κ' * (X i).card) * operatorNorm (T i) *
      (if ¬ Disjoint (X i) (Y j) then Real.exp (κ * (Y j).card) * operatorNorm (U j) else 0) else 0
  let rightTerm (i : ι) (j : ϑ) : ℝ := if q ∈ Y j then
    Real.exp (κ' * (Y j).card) * operatorNorm (U j) *
      (if ¬ Disjoint (Y j) (X i) then Real.exp (κ * (X i).card) * operatorNorm (T i) else 0) else 0
  have hleft : (∑ i : ι, ∑ j : ϑ, leftTerm i j) =
      halfOverlap κ' κ X Y (fun i => operatorNorm (T i)) (fun j => operatorNorm (U j)) q := by
    unfold halfOverlap overlapStrength
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hqi : q ∈ X i <;> simp only [leftTerm, hqi, ↓reduceIte,
      Finset.mul_sum, Finset.sum_const_zero]
  have hright : (∑ i : ι, ∑ j : ϑ, rightTerm i j) =
      halfOverlap κ' κ Y X (fun j => operatorNorm (U j)) (fun i => operatorNorm (T i)) q := by
    rw [Finset.sum_comm]
    unfold halfOverlap overlapStrength
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hqj : q ∈ Y j <;> simp only [rightTerm, hqj, ↓reduceIte,
      Finset.mul_sum, Finset.sum_const_zero]
  calc
    normAt κ' (pairSupport X Y) (pairCommutator T U) q ≤
        ∑ i : ι, ∑ j : ϑ, 2 * (leftTerm i j + rightTerm i j) := by
      rw [normAt, weightedStrength, Fintype.sum_prod_type]
      exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
        pair_bound κ' κ hκ' hκ.le (X i) (Y j) (T i) (U j) (hT i) (hU j) q))
    _ = 2 * ((∑ i : ι, ∑ j : ϑ, leftTerm i j) + (∑ i : ι, ∑ j : ϑ, rightTerm i j)) := by
      simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    _ = 2 * (halfOverlap κ' κ X Y (fun i => operatorNorm (T i)) (fun j => operatorNorm (U j)) q +
        halfOverlap κ' κ Y X (fun j => operatorNorm (U j)) (fun i => operatorNorm (T i)) q) := by
      rw [hleft, hright]
    _ ≤ 2 * (B / (κ - κ') * A + A / (κ - κ') * B) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact add_le_add
        (halfOverlap_le κ' κ hκ X Y _ _ (fun i => operatorNorm_nonneg _) (fun j => operatorNorm_nonneg _)
          A B hB0 hA hB q)
        (halfOverlap_le κ' κ hκ Y X _ _ (fun j => operatorNorm_nonneg _) (fun i => operatorNorm_nonneg _)
          B A hA0 hB hA q)
    _ = 4 * A * B / (κ - κ') := by ring

end
end GenericStabilizer.InteractionCommutator
