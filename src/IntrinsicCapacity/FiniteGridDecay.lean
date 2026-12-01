import IntrinsicCapacity.FiniteGridMomentBudget
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Actual geometric decay parameters for finite chaining

An increment moment exponent above the target dimension supplies a strictly
summable normalized grid budget.  The chosen decay parameter and all grid-step
power identities depend only on the fixed exponents and cube size.
-/

namespace CSSHilbert.FiniteTargetGrid

noncomputable section

theorem exists_grid_decay (p q : ℕ) (hq : 0 < q) (s : ℝ) (hs : (p : ℝ) < s) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ gridBudgetRatio p q ((1 / 2 : ℝ) ^ s) r < 1 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  let eta : ℝ := (s - (p : ℝ)) / (2 * (q : ℝ))
  have heta : 0 < eta := div_pos (sub_pos.mpr hs) (by positivity)
  let r : ℝ := (1 / 2 : ℝ) ^ eta
  have hr0 : 0 < r := Real.rpow_pos_of_pos (by norm_num) eta
  have hr1 : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) heta
  have hpow : r ^ q = (1 / 2 : ℝ) ^ (eta * (q : ℝ)) := by
    dsimp only [r]
    rw [← Real.rpow_natCast ((1 / 2 : ℝ) ^ eta) q, ← Real.rpow_mul (by norm_num)]
  have htwo : (2 : ℝ) ^ p = (1 / 2 : ℝ) ^ (-(p : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
    simp [one_div, inv_pow]
  have he : gridBudgetRatio p q ((1 / 2 : ℝ) ^ s) r = (1 / 2 : ℝ) ^ ((s - (p : ℝ)) / 2) := by
    unfold gridBudgetRatio
    rw [htwo, hpow, ← Real.rpow_add (by norm_num), ← Real.rpow_sub (by norm_num)]
    congr 1
    dsimp only [eta]
    field_simp
    ring
  refine ⟨r, hr0, hr1, ?_⟩
  rw [he]
  exact Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)

theorem grid_step_eq (B : ℝ) (j : ℕ) :
    2 * B / (2 : ℝ) ^ (j + 1) = B * (1 / 2 : ℝ) ^ j := by
  rw [pow_succ, div_pow, one_pow]
  field_simp

theorem grid_step_rpow (B s : ℝ) (hB : 0 ≤ B) (j : ℕ) :
    (2 * B / (2 : ℝ) ^ (j + 1)) ^ s = B ^ s * ((1 / 2 : ℝ) ^ s) ^ j := by
  rw [grid_step_eq, Real.mul_rpow hB (pow_nonneg (by norm_num) j),
    ← Real.rpow_pow_comm (by norm_num) s j]

end
end CSSHilbert.FiniteTargetGrid
