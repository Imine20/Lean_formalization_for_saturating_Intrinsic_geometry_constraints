import IntrinsicCapacity.FiniteFieldBounds
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Actual finite dyadic half-fields and uniform deterministic bounds

All coefficients live on the finite index set `Fin (J+1) × V`.  The bounds are
independent of the truncation depth `J`; hence retaining the scales needed to
separate distinct samples incurs no divergent Lipschitz constant.
-/

namespace CSSHilbert.FiniteTentFields

open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [MetricSpace V]

def dyadicNet (j : ℕ) : Finset V :=
  chosenNet (dyadicRadius j / 2) (by have h := dyadicRadius_pos j; positivity)

theorem dyadicRadius_le_one (j : ℕ) : dyadicRadius j ≤ 1 := by
  unfold dyadicRadius
  exact pow_le_one₀ (by norm_num) (by norm_num)

theorem dyadicRadius_rpow (j : ℕ) (a : ℝ) :
    dyadicRadius j ^ a = ((1 / 2 : ℝ) ^ a) ^ j := by
  unfold dyadicRadius
  rw [← Real.rpow_natCast_mul (by norm_num) j a, mul_comm (j : ℝ) a,
    Real.rpow_mul_natCast (by norm_num)]

/-- A finite geometric sum, with a bound uniform in the number of retained scales. -/
theorem finite_dyadic_sum_le (J : ℕ) (a : ℝ) (ha : 0 < a) :
    (∑ j : Fin (J + 1), dyadicRadius j.val ^ a) ≤ 1 / (1 - (1 / 2 : ℝ) ^ a) := by
  have hτ0 : 0 ≤ (1 / 2 : ℝ) ^ a := Real.rpow_nonneg (by norm_num) _
  have hτ1 : (1 / 2 : ℝ) ^ a < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) ha
  have h := (summable_geometric_of_lt_one hτ0 hτ1).sum_le_tsum
    (Finset.range (J + 1)) (fun j _ => pow_nonneg hτ0 j)
  rw [tsum_geometric_of_lt_one hτ0 hτ1] at h
  simpa only [dyadicRadius_rpow, Fin.sum_univ_eq_sum_range, one_div] using h

/-- One scalar half-field; this is a literal finite polynomial in its coefficients. -/
def halfField (J : ℕ) (α : ℝ) (ξ : Fin (J + 1) → V → ℝ) (x : V) : ℝ :=
  finiteField Finset.univ (fun j : Fin (J + 1) => dyadicRadius j.val ^ α)
    (fun j => dyadicRadius j.val) (fun j => dyadicNet j.val) ξ x

def decayRatio (α : ℝ) : ℝ := (1 / 2 : ℝ) ^ (α - 1)

theorem decayRatio_nonneg (α : ℝ) : 0 ≤ decayRatio α := Real.rpow_nonneg (by norm_num) _

theorem decayRatio_lt_one (α : ℝ) (hα : 1 < α) : decayRatio α < 1 :=
  Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)

/-- Uniform range bound for every assignment of bounded coefficients. -/
theorem halfField_abs_le (J : ℕ) (α M : ℝ) (hα : 1 < α) (hM : 0 ≤ M)
    (ξ : Fin (J + 1) → V → ℝ) (hξ : ∀ j z, |ξ j z| ≤ 1)
    (hoverlap : ∀ j : Fin (J + 1), ∀ x : V,
      ((activeCenters (dyadicNet j.val) (dyadicRadius j.val) x).card : ℝ) ≤ M)
    (x : V) : |halfField J α ξ x| ≤ M / (1 - decayRatio α) := by
  have hsum : (∑ j : Fin (J + 1), dyadicRadius j.val ^ α) ≤ 1 / (1 - decayRatio α) := by
    calc
      (∑ j : Fin (J + 1), dyadicRadius j.val ^ α) ≤
          ∑ j : Fin (J + 1), dyadicRadius j.val ^ (α - 1) := by
        apply Finset.sum_le_sum
        intro j _
        exact Real.rpow_le_rpow_of_exponent_ge (dyadicRadius_pos j.val)
          (dyadicRadius_le_one j.val) (by linarith)
      _ ≤ 1 / (1 - decayRatio α) := finite_dyadic_sum_le J (α - 1) (by linarith)
  have h := finiteField_abs_le Finset.univ
    (fun j : Fin (J + 1) => dyadicRadius j.val ^ α)
    (fun j => dyadicRadius j.val) (fun j => dyadicNet j.val) ξ M
    (fun j _ => Real.rpow_nonneg (dyadicRadius_pos j.val).le α)
    (fun j _ => dyadicRadius_pos j.val) (fun j _ z _ => hξ j z)
    (fun j _ => hoverlap j) x
  refine h.trans ?_
  calc
    (∑ j : Fin (J + 1), dyadicRadius j.val ^ α) * M ≤ (1 / (1 - decayRatio α)) * M :=
      mul_le_mul_of_nonneg_right hsum hM
    _ = M / (1 - decayRatio α) := by ring

/-- Uniform Lipschitz bound for the literal finite half-field. -/
theorem halfField_lipschitz (J : ℕ) (α M : ℝ) (hα : 1 < α) (hM : 0 ≤ M)
    (ξ : Fin (J + 1) → V → ℝ) (hξ : ∀ j z, |ξ j z| ≤ 1)
    (hoverlap : ∀ j : Fin (J + 1), ∀ x : V,
      ((activeCenters (dyadicNet j.val) (dyadicRadius j.val) x).card : ℝ) ≤ M)
    (x y : V) : |halfField J α ξ x - halfField J α ξ y| ≤
      (2 * M / (1 - decayRatio α)) * dist x y := by
  have h := finiteField_lipschitz Finset.univ
    (fun j : Fin (J + 1) => dyadicRadius j.val ^ α)
    (fun j => dyadicRadius j.val) (fun j => dyadicNet j.val) ξ M
    (fun j _ => Real.rpow_nonneg (dyadicRadius_pos j.val).le α)
    (fun j _ => dyadicRadius_pos j.val) (fun j _ z _ => hξ j z)
    (fun j _ => hoverlap j) x y
  have he : (∑ j : Fin (J + 1), dyadicRadius j.val ^ α * (2 * M / dyadicRadius j.val)) =
      2 * M * ∑ j : Fin (J + 1), dyadicRadius j.val ^ (α - 1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Real.rpow_sub_one (ne_of_gt (dyadicRadius_pos j.val))]
    ring
  rw [he] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
  calc
    2 * M * (∑ j : Fin (J + 1), dyadicRadius j.val ^ (α - 1)) ≤
        2 * M * (1 / (1 - decayRatio α)) :=
      mul_le_mul_of_nonneg_left (finite_dyadic_sum_le J (α - 1) (by linarith)) (by positivity)
    _ = 2 * M / (1 - decayRatio α) := by ring

/-- Coefficient amplitude is quantitatively positive at the isolated sample. -/
theorem isolating_amplitude_lower (r δ α : ℝ) (hr : 0 < r) (hδ : 0 < δ)
    (hα : 0 ≤ α) (hsmall : δ / 8 ≤ r) (z x : V) (htent : 1 / 2 ≤ tent r z x) :
    δ ^ α / (2 * (8 : ℝ) ^ α) ≤ r ^ α * tent r z x := by
  have hpow := Real.rpow_le_rpow (by positivity : 0 ≤ δ / 8) hsmall hα
  rw [Real.div_rpow hδ.le (by norm_num)] at hpow
  calc
    δ ^ α / (2 * (8 : ℝ) ^ α) = (δ ^ α / (8 : ℝ) ^ α) * (1 / 2) := by ring
    _ ≤ r ^ α * (1 / 2) := mul_le_mul_of_nonneg_right hpow (by norm_num)
    _ ≤ r ^ α * tent r z x := mul_le_mul_of_nonneg_left htent (Real.rpow_nonneg hr.le α)

end
end CSSHilbert.FiniteTentFields
