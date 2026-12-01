import GenericStabilizer.InteractionWeightedOverlap
import GenericStabilizer.ProjectedCommutatorShell

/-!
# Weighted contact counting with the linear filling constraint

A supported term can contribute only when it contains a reachable site whose
weighted distance is no greater than its own size. The size pays the change in
exponential locality weight. Exact finite double counting then reduces the
sum to the distance kernel and the original per-site interaction strength.
-/
namespace GenericStabilizer.InteractionWeightedContact
open InteractionWeightedOverlap ProjectedCommutatorShell
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- Contact allowed by the proved size-versus-distance condition. -/
def Contact (S : Finset (Fin n)) (reachable : Fin n → Fin n → Prop)
    (dist : Fin n → Fin n → ℕ) (v : ℝ) (x : Fin n) : Prop :=
  ∃ y ∈ S, reachable x y ∧ v * (dist x y : ℝ) ≤ S.card

def contactWeight (κ : ℝ) (S : ι → Finset (Fin n)) (w : ι → ℝ)
    (reachable : Fin n → Fin n → Prop) (dist : Fin n → Fin n → ℕ) (v : ℝ) (x : Fin n) : ℝ :=
  ∑ i : ι, if Contact (S i) reachable dist v x then Real.exp (κ * (S i).card) * w i else 0

theorem contactWeight_nonneg (κ : ℝ) (S : ι → Finset (Fin n)) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (reachable : Fin n → Fin n → Prop)
    (dist : Fin n → Fin n → ℕ) (v : ℝ) (x : Fin n) :
    0 ≤ contactWeight κ S w reachable dist v x := by
  apply Finset.sum_nonneg
  intro i hi
  by_cases h : Contact (S i) reachable dist v x <;>
    simp only [h, ↓reduceIte]
  · exact mul_nonneg (Real.exp_pos _).le (hw i)
  · exact le_refl _

/-- Exact contact counting retains the lower locality weight for the inner interaction. -/
theorem contactWeight_le_kernel (κ' κ : ℝ) (hκ : κ' ≤ κ)
    (S : ι → Finset (Fin n)) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (reachable : Fin n → Fin n → Prop) (dist : Fin n → Fin n → ℕ) (v B : ℝ)
    (hB : ∀ y, weightedStrength κ S w y ≤ B) (x : Fin n) :
    contactWeight κ' S w reachable dist v x ≤
      B * ∑ y : Fin n, if reachable x y then
        Real.exp (-(κ - κ') * v * (dist x y : ℝ)) else 0 := by
  let summand (i : ι) (y : Fin n) : ℝ :=
    if y ∈ S i ∧ reachable x y ∧ v * (dist x y : ℝ) ≤ (S i).card then
      Real.exp (κ' * (S i).card) * w i else 0
  have hsum0 (i : ι) (y : Fin n) : 0 ≤ summand i y := by
    dsimp only [summand]
    split_ifs
    · exact mul_nonneg (Real.exp_pos _).le (hw i)
    · exact le_refl _
  have hcover (i : ι) :
      (if Contact (S i) reachable dist v x then Real.exp (κ' * (S i).card) * w i else 0) ≤
        ∑ y : Fin n, summand i y := by
    by_cases h : Contact (S i) reachable dist v x
    · obtain ⟨y, hy, hr, hd⟩ := h
      rw [if_pos ⟨y, hy, hr, hd⟩]
      have hcond : y ∈ S i ∧ reachable x y ∧ v * (dist x y : ℝ) ≤ (S i).card := ⟨hy, hr, hd⟩
      simpa only [summand, if_pos hcond] using
        Finset.single_le_sum (fun z hz => hsum0 i z) (Finset.mem_univ y)
    · rw [if_neg h]
      exact Finset.sum_nonneg (fun y hy => hsum0 i y)
  have hpoint (i : ι) (y : Fin n) : summand i y ≤
      if reachable x y then Real.exp (-(κ - κ') * v * (dist x y : ℝ)) *
        (if y ∈ S i then Real.exp (κ * (S i).card) * w i else 0) else 0 := by
    by_cases hreach : reachable x y
    · rw [if_pos hreach]
      by_cases hy : y ∈ S i
      · rw [if_pos hy]
        by_cases hsize : v * (dist x y : ℝ) ≤ (S i).card
        · dsimp only [summand]
          rw [if_pos ⟨hy, hreach, hsize⟩]
          have h := mul_le_mul_of_nonneg_right
            (weight_loss_of_size_ge κ' κ v (S i).card (dist x y) hκ hsize) (hw i)
          nlinarith
        · simp only [summand, hy, hreach, hsize, and_false, ↓reduceIte]
          exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (hw i))
      · simp only [summand, hy, false_and, ↓reduceIte, mul_zero, le_refl]
    · simp only [summand, hreach, and_false, false_and, ↓reduceIte, le_refl]
  calc
    contactWeight κ' S w reachable dist v x ≤ ∑ i : ι, ∑ y : Fin n, summand i y :=
      Finset.sum_le_sum (fun i hi => hcover i)
    _ ≤ ∑ i : ι, ∑ y : Fin n, if reachable x y then
        Real.exp (-(κ - κ') * v * (dist x y : ℝ)) *
          (if y ∈ S i then Real.exp (κ * (S i).card) * w i else 0) else 0 :=
      Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun y hy => hpoint i y))
    _ = ∑ y : Fin n, if reachable x y then
        Real.exp (-(κ - κ') * v * (dist x y : ℝ)) * weightedStrength κ S w y else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y hy
      by_cases h : reachable x y <;> simp only [h, ↓reduceIte, weightedStrength,
        Finset.mul_sum, Finset.sum_const_zero]
    _ ≤ ∑ y : Fin n, if reachable x y then
        Real.exp (-(κ - κ') * v * (dist x y : ℝ)) * B else 0 := by
      apply Finset.sum_le_sum
      intro y hy
      by_cases h : reachable x y
      · simp only [if_pos h]
        exact mul_le_mul_of_nonneg_left (hB y) (Real.exp_pos _).le
      · simp only [if_neg h, le_refl]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y hy
      by_cases h : reachable x y <;> simp [h, mul_comm]

end
end GenericStabilizer.InteractionWeightedContact
