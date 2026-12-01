import IntrinsicCapacity.FiniteGridChaining

/-!
# A depth-independent finite grid moment budget

The count of actual dyadic grid children and the geometric moment decay give
a finite normalized budget bounded uniformly in the terminal depth.  Choosing
the threshold by this explicit bound makes the actual sample-selection budget
strictly smaller than one.
-/

namespace CSSHilbert.FiniteTargetGrid

open scoped BigOperators
noncomputable section

def gridBudgetRatio (p q : ℕ) (sigma r : ℝ) : ℝ := (2 : ℝ) ^ p * sigma / r ^ q

def gridBudgetConstant (p q : ℕ) (M0 M1 sigma r : ℝ) : ℝ :=
  (2 : ℝ) ^ p * M0 + ((2 : ℝ) ^ p) ^ 2 * M1 / (1 - gridBudgetRatio p q sigma r)

theorem gridBudgetConstant_nonneg (p q : ℕ) (M0 M1 sigma r : ℝ)
    (hM0 : 0 ≤ M0) (hM1 : 0 ≤ M1) (hratio : gridBudgetRatio p q sigma r < 1) :
    0 ≤ gridBudgetConstant p q M0 M1 sigma r := by
  unfold gridBudgetConstant
  exact add_nonneg (mul_nonneg (by positivity) hM0)
    (div_nonneg (mul_nonneg (by positivity) hM1) (by linarith))

/-- Pure finite budget arithmetic; A and E will be the actual point and edge
q-th moments on the real coefficient probability space. -/
theorem finite_grid_moment_budget (p q J : ℕ) (M0 M1 sigma r T : ℝ)
    (hM0 : 0 ≤ M0) (hM1 : 0 ≤ M1) (hsigma : 0 ≤ sigma) (hr : 0 < r) (hT : 0 < T)
    (hratio : gridBudgetRatio p q sigma r < 1)
    (A : GridIndex p 0 → ℝ) (E : (j : Fin J) → GridIndex p (j.val + 1) → ℝ)
    (hA : ∀ v, A v ≤ M0) (hE : ∀ j v, E j v ≤ M1 * sigma ^ j.val) :
    (∑ v : GridIndex p 0, A v / T ^ q) +
      (∑ j : Fin J, ∑ v : GridIndex p (j.val + 1), E j v / (T * r ^ j.val) ^ q) ≤
        gridBudgetConstant p q M0 M1 sigma r / T ^ q := by
  let rho := gridBudgetRatio p q sigma r
  have hrho0 : 0 ≤ rho := div_nonneg (mul_nonneg (by positivity) hsigma) (pow_nonneg hr.le q)
  have hbase : (∑ v : GridIndex p 0, A v / T ^ q) ≤ (2 : ℝ) ^ p * M0 / T ^ q := by
    calc
      _ ≤ ∑ _v : GridIndex p 0, M0 / T ^ q :=
        Finset.sum_le_sum (fun v _ => div_le_div_of_nonneg_right (hA v) (pow_nonneg hT.le q))
      _ = _ := by simp [gridIndex_card]; ring
  have hlevel (j : Fin J) :
      (∑ v : GridIndex p (j.val + 1), E j v / (T * r ^ j.val) ^ q) ≤
        (((2 : ℝ) ^ p) ^ 2 * M1 / T ^ q) * rho ^ j.val := by
    have hden : 0 ≤ (T * r ^ j.val) ^ q := pow_nonneg (mul_nonneg hT.le (pow_nonneg hr.le _)) q
    have hfactor : 0 ≤ M1 * sigma ^ j.val / (T * r ^ j.val) ^ q :=
      div_nonneg (mul_nonneg hM1 (pow_nonneg hsigma _)) hden
    calc
      _ ≤ ∑ _v : GridIndex p (j.val + 1), (M1 * sigma ^ j.val) / (T * r ^ j.val) ^ q :=
        Finset.sum_le_sum (fun v _ => div_le_div_of_nonneg_right (hE j v) hden)
      _ = (Fintype.card (GridIndex p (j.val + 1)) : ℝ) *
          ((M1 * sigma ^ j.val) / (T * r ^ j.val) ^ q) := by simp
      _ ≤ ((2 : ℝ) ^ p * ((2 : ℝ) ^ p) ^ (j.val + 1)) *
          ((M1 * sigma ^ j.val) / (T * r ^ j.val) ^ q) :=
        mul_le_mul_of_nonneg_right (gridIndex_card_bound p (j.val + 1)) hfactor
      _ = _ := by
        dsimp only [rho, gridBudgetRatio]
        rw [pow_succ, mul_pow, div_pow, mul_pow]
        have he : (r ^ j.val) ^ q = (r ^ q) ^ j.val := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
        rw [he]
        field_simp
  have hgeom : (∑ j : Fin J, rho ^ j.val) ≤ 1 / (1 - rho) := by
    rw [Fin.sum_univ_eq_sum_range]
    exact finite_geometric_sum_le rho hrho0 hratio J
  have hsum : (∑ j : Fin J, ∑ v : GridIndex p (j.val + 1), E j v / (T * r ^ j.val) ^ q) ≤
      (((2 : ℝ) ^ p) ^ 2 * M1 / T ^ q) / (1 - rho) := by
    calc
      _ ≤ ∑ j : Fin J, (((2 : ℝ) ^ p) ^ 2 * M1 / T ^ q) * rho ^ j.val :=
        Finset.sum_le_sum (fun j _ => hlevel j)
      _ = (((2 : ℝ) ^ p) ^ 2 * M1 / T ^ q) * ∑ j : Fin J, rho ^ j.val := by rw [Finset.mul_sum]
      _ ≤ (((2 : ℝ) ^ p) ^ 2 * M1 / T ^ q) * (1 / (1 - rho)) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = _ := by ring
  have hh := add_le_add hbase hsum
  convert hh using 1 <;> dsimp only [gridBudgetConstant, rho] <;> ring

theorem grid_threshold_budget_lt_one (q : ℕ) (hq : 1 ≤ q) (C : ℝ) (hC : 0 ≤ C) :
    C / (C + 1) ^ q < 1 := by
  have hT : 1 ≤ C + 1 := by linarith
  have hpow : C + 1 ≤ (C + 1) ^ q := by
    simpa only [pow_one] using pow_le_pow_right₀ hT hq
  apply (div_lt_iff₀ (pow_pos (by linarith : 0 < C + 1) q)).mpr
  linarith

end
end CSSHilbert.FiniteTargetGrid
