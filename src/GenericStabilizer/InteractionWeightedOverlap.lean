import GenericStabilizer.InteractionSupportCounting

/-! Weighted overlap counting, proved from finite physical support incidence. -/
namespace GenericStabilizer.InteractionWeightedOverlap
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {ι ϑ : Type*} [Fintype ι] [Fintype ϑ]

def weightedStrength (κ : ℝ) (X : ι → Finset (Fin n)) (a : ι → ℝ) (q : Fin n) : ℝ :=
  ∑ i : ι, if q ∈ X i then Real.exp (κ * (X i).card) * a i else 0

def overlapStrength (κ : ℝ) (Y : ϑ → Finset (Fin n)) (b : ϑ → ℝ)
    (R : Finset (Fin n)) : ℝ :=
  ∑ j : ϑ, if ¬ Disjoint R (Y j) then Real.exp (κ * (Y j).card) * b j else 0

theorem weightedStrength_nonneg (κ : ℝ) (X : ι → Finset (Fin n))
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (q : Fin n) : 0 ≤ weightedStrength κ X a q := by
  apply Finset.sum_nonneg
  intro i hi
  split_ifs
  · exact mul_nonneg (Real.exp_pos _).le (ha i)
  · exact le_rfl

theorem overlapStrength_nonneg (κ : ℝ) (Y : ϑ → Finset (Fin n))
    (b : ϑ → ℝ) (hb : ∀ j, 0 ≤ b j) (R : Finset (Fin n)) : 0 ≤ overlapStrength κ Y b R := by
  apply Finset.sum_nonneg
  intro j hj
  by_cases h : ¬ Disjoint R (Y j)
  · rw [if_pos h]
    exact mul_nonneg (Real.exp_pos _).le (hb j)
  · rw [if_neg h]

/-- An overlapping support meets some site of R; count it once at that site. -/
theorem overlapStrength_le (κ : ℝ) (Y : ϑ → Finset (Fin n))
    (b : ϑ → ℝ) (hb : ∀ j, 0 ≤ b j) (B : ℝ)
    (hB : ∀ q, weightedStrength κ Y b q ≤ B) (R : Finset (Fin n)) :
    overlapStrength κ Y b R ≤ (R.card : ℝ) * B := by
  have hw (j : ϑ) : 0 ≤ Real.exp (κ * (Y j).card) * b j :=
    mul_nonneg (Real.exp_pos _).le (hb j)
  have ht (j : ϑ) :
      (if ¬ Disjoint R (Y j) then Real.exp (κ * (Y j).card) * b j else 0) ≤
      ∑ x ∈ R, if x ∈ Y j then Real.exp (κ * (Y j).card) * b j else 0 := by
    by_cases hj : ¬ Disjoint R (Y j)
    · rw [if_pos hj]
      obtain ⟨x, hxR, hxY⟩ := Finset.not_disjoint_iff.mp hj
      have hs := Finset.single_le_sum (s := R)
        (f := fun x => if x ∈ Y j then Real.exp (κ * (Y j).card) * b j else 0)
        (fun x _ => by split_ifs; exact hw j; exact le_rfl) hxR
      simpa only [if_pos hxY] using hs
    · rw [if_neg hj]
      exact Finset.sum_nonneg (fun x _ => by split_ifs; exact hw j; exact le_rfl)
  calc
    overlapStrength κ Y b R ≤
        ∑ j : ϑ, ∑ x ∈ R, if x ∈ Y j then Real.exp (κ * (Y j).card) * b j else 0 :=
      Finset.sum_le_sum (fun j _ => ht j)
    _ = ∑ x ∈ R, weightedStrength κ Y b x := by rw [Finset.sum_comm]; rfl
    _ ≤ ∑ _x ∈ R, B := Finset.sum_le_sum (fun x _ => hB x)
    _ = (R.card : ℝ) * B := by simp

/-- Loss of exponential weight absorbs the support cardinality exactly once. -/
theorem card_exp_weight_loss (κ κ' : ℝ) (hκ : κ' < κ) (m : ℕ) :
    (m : ℝ) * Real.exp (κ' * m) ≤ Real.exp (κ * m) / (κ - κ') := by
  have hd : 0 < κ - κ' := sub_pos.mpr hκ
  apply (le_div_iff₀ hd).mpr
  have he : (κ - κ') * (m : ℝ) ≤ Real.exp ((κ - κ') * m) := by
    have h := Real.add_one_le_exp ((κ - κ') * (m : ℝ))
    linarith
  calc
    ((m : ℝ) * Real.exp (κ' * m)) * (κ - κ') =
        ((κ - κ') * m) * Real.exp (κ' * m) := by ring
    _ ≤ Real.exp ((κ - κ') * m) * Real.exp (κ' * m) :=
      mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
    _ = Real.exp (κ * m) := by rw [← Real.exp_add]; congr 1; ring

/-- The oriented overlap sum used for one half of the support union. -/
def halfOverlap (κ' κ : ℝ) (X : ι → Finset (Fin n)) (Y : ϑ → Finset (Fin n))
    (a : ι → ℝ) (b : ϑ → ℝ) (q : Fin n) : ℝ :=
  ∑ i : ι, if q ∈ X i then
    Real.exp (κ' * (X i).card) * a i * overlapStrength κ Y b (X i) else 0

theorem halfOverlap_le (κ' κ : ℝ) (hκ : κ' < κ)
    (X : ι → Finset (Fin n)) (Y : ϑ → Finset (Fin n))
    (a : ι → ℝ) (b : ϑ → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (A B : ℝ) (hB0 : 0 ≤ B)
    (hA : ∀ q, weightedStrength κ X a q ≤ A)
    (hB : ∀ q, weightedStrength κ Y b q ≤ B) (q : Fin n) :
    halfOverlap κ' κ X Y a b q ≤ B / (κ - κ') * A := by
  have hd : 0 < κ - κ' := sub_pos.mpr hκ
  calc
    halfOverlap κ' κ X Y a b q ≤ B / (κ - κ') * weightedStrength κ X a q := by
      rw [weightedStrength, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      by_cases hqi : q ∈ X i
      · simp only [if_pos hqi]
        calc
          _ ≤ (Real.exp (κ' * (X i).card) * a i) * ((X i).card * B) :=
            mul_le_mul_of_nonneg_left (overlapStrength_le κ Y b hb B hB (X i))
              (mul_nonneg (Real.exp_pos _).le (ha i))
          _ = ((X i).card * Real.exp (κ' * (X i).card)) * a i * B := by ring
          _ ≤ (Real.exp (κ * (X i).card) / (κ - κ')) * a i * B :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (card_exp_weight_loss κ κ' hκ (X i).card) (ha i)) hB0
          _ = B / (κ - κ') * (Real.exp (κ * (X i).card) * a i) := by ring
      · simp only [if_neg hqi, mul_zero, le_refl]
    _ ≤ B / (κ - κ') * A :=
      mul_le_mul_of_nonneg_left (hA q) (div_nonneg hB0 hd.le)

end
end GenericStabilizer.InteractionWeightedOverlap
