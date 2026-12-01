import IntrinsicCapacity.KernelProductYoung

/-!
# Exact conversion from density factors to the regularized tuple kernels

The prefactors are separated from the actual distance kernels without changing
the epsilon or distance exponents.  This algebra is used to apply the genuine
normalized graph tuple bounds to the actual occupation moments.
-/

namespace CSSHilbert.NormalizedGraphMetric

open scoped BigOperators
noncomputable section

theorem density_factor_eq_kernel (p : ℕ) (H α ε r : ℝ) (hε : 0 < ε) :
    (H / max ε (r ^ α)) ^ p = H ^ p * regularizedKernel α ε (p : ℝ) r := by
  have hm : 0 ≤ max ε (r ^ α) := hε.le.trans (le_max_left _ _)
  rw [div_pow, regularizedKernel, Real.rpow_neg hm, Real.rpow_natCast, div_eq_mul_inv]

theorem increment_factor_eq_kernel (p : ℕ) (H D α ε γ r : ℝ)
    (hH : 0 ≤ H) (hD : 0 ≤ D) (hε : 0 < ε) :
    2 * (p : ℝ) * (H * D / max ε (r ^ α)) ^ γ =
      (2 * (p : ℝ) * H ^ γ * D ^ γ) * regularizedKernel α ε γ r := by
  have hm : 0 ≤ max ε (r ^ α) := hε.le.trans (le_max_left _ _)
  rw [Real.div_rpow (mul_nonneg hH hD) hm, Real.mul_rpow hH hD,
    regularizedKernel, Real.rpow_neg hm, div_eq_mul_inv]
  ring

theorem density_product_eq_kernel {q : ℕ} (p : ℕ) (H α ε : ℝ) (hε : 0 < ε)
    (d : Fin q → ℝ) :
    (∏ i, (H / max ε (d i ^ α)) ^ p) =
      (H ^ p) ^ q * kernelScaleProduct α ε (p : ℝ) d := by
  simp_rw [density_factor_eq_kernel p H α ε _ hε]
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, kernelScaleProduct]

theorem increment_product_eq_kernel {q : ℕ} (p : ℕ) (H D α ε γ : ℝ)
    (hH : 0 ≤ H) (hD : 0 ≤ D) (hε : 0 < ε) (d : Fin q → ℝ) :
    (∏ i, 2 * (p : ℝ) * (H * D / max ε (d i ^ α)) ^ γ) =
      (2 * (p : ℝ) * H ^ γ * D ^ γ) ^ q * kernelScaleProduct α ε γ d := by
  simp_rw [increment_factor_eq_kernel p H D α ε γ _ hH hD hε]
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, kernelScaleProduct]

/-- The distance exponents are p in the first half and γ in the second. -/
theorem tuple_density_factors_eq {q : ℕ} (p : ℕ) (H D α ε γ : ℝ)
    (hH : 0 ≤ H) (hD : 0 ≤ D) (hε : 0 < ε) (d e : Fin q → ℝ) :
    (∏ i, (H / max ε (d i ^ α)) ^ p) *
      (∏ i, 2 * (p : ℝ) * (H * D / max ε (e i ^ α)) ^ γ) =
      (H ^ p * (2 * (p : ℝ)) * H ^ γ) ^ q * (D ^ γ) ^ q *
        (kernelScaleProduct α ε (p : ℝ) d * kernelScaleProduct α ε γ e) := by
  rw [density_product_eq_kernel p H α ε hε d,
    increment_product_eq_kernel p H D α ε γ hH hD hε e]
  simp only [mul_pow]
  ring

theorem rpow_pow_eq_mul (D γ : ℝ) (hD : 0 ≤ D) (q : ℕ) :
    (D ^ γ) ^ q = D ^ (γ * (q : ℝ)) := by
  rw [← Real.rpow_natCast (D ^ γ) q, ← Real.rpow_mul hD]

end
end CSSHilbert.NormalizedGraphMetric
