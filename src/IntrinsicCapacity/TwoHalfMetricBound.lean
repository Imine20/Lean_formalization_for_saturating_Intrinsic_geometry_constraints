import IntrinsicCapacity.TwoHalfFieldDensities

/-!
# Actual two-half tuple increment bound

The first half contributes its genuine sequential observation-density bound;
the second contributes its genuine nearest-other mixed L1 bound.  Their exact
convolution identity yields the tuple estimate used in occupation moments.
Both distance lists are explicit and may contain zero for repeated vertices.
-/

namespace CSSHilbert.FiniteTentFields

open MeasureTheory
open CSSHilbert.CompactTentKernel
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [MetricSpace V]

/-- The full actual two-half compact observation function obeys the required
product of sequential and nearest-other regularized distance factors. -/
theorem abs_mixedDifference_twoHalfJointKernel_le (p q J : ℕ) (hp : 1 ≤ p)
    (α ε ℓ : ℝ) (hα : 0 < α) (hε : 0 < ε) (hℓ : 0 < ℓ)
    (hfine : dyadicRadius J ≤ ℓ / 8) (x : Fin q → V) (δ σ : Fin q → ℝ)
    (hδ0 : ∀ i, 0 ≤ δ i) (hδone : ∀ i, δ i ≤ 1)
    (hδresolved : ∀ i, δ i = 0 ∨ ℓ ≤ δ i)
    (hδsep : ∀ i j : Fin q, j < i → δ i ≤ dist (x i) (x j))
    (hσ0 : ∀ i, 0 ≤ σ i) (hσone : ∀ i, σ i ≤ 1)
    (hσresolved : ∀ i, σ i = 0 ∨ ℓ ≤ σ i)
    (hσsep : ∀ i j : Fin q, j ≠ i → σ i ≤ dist (x i) (x j))
    (h : Fin q → Fin p → ℝ) (D : Fin q → ℝ) (hD0 : ∀ i, 0 ≤ D i)
    (hD : ∀ i j, |h i j| ≤ D i) (γ : ℝ) (hγ : 0 < γ) (hγone : γ ≤ 1)
    (y : Fin q → Fin p → ℝ) :
    |mixedDifference q h (twoHalfJointKernel p q J α ε x) y| ≤
      (∏ i, ((2 * (8 : ℝ) ^ α) / max ε (δ i ^ α)) ^ p) *
        ∏ i, 2 * (p : ℝ) * ((2 * (8 : ℝ) ^ α) * D i / max ε (σ i ^ α)) ^ γ := by
  let C : ℝ := ∏ i, ((2 * (8 : ℝ) ^ α) / max ε (δ i ^ α)) ^ p
  have hC0 : 0 ≤ C := by
    apply Finset.prod_nonneg
    intro i _
    exact pow_nonneg (div_nonneg
      (mul_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num) α))
      (hε.le.trans (le_max_left _ _))) p
  have hsup : ∀ z, fieldJointDensity p q J α ε x z ≤ C := by
    intro z
    rw [fieldJointDensity_eq_observation]
    exact vectorObservation_density_of_metric_separation p q J α ε ℓ hα hε hℓ hfine
      x z δ hδ0 hδone hδresolved hδsep
  rw [twoHalfJointKernel_function p q J α ε hε x]
  have hb := abs_mixedDifference_densityConvolution_le
    (fieldJointDensity p q J α ε x) (fieldJointDensity p q J α ε x) C
    (vectorMatrixDensity_measurable _ _)
    (vectorMatrixDensity_nonneg _ _ (fun _ => hε)) hsup
    (vectorMatrixDensity_integrable _ _ (fun _ => hε)) h
    (mixedDifference_vectorMatrixDensity_integrable _ _ (fun _ => hε) h) y
  exact hb.trans (mul_le_mul_of_nonneg_left
    (integral_abs_mixedDifference_fieldJointDensity p q J hp α ε ℓ hα hε hℓ hfine
      x σ hσ0 hσone hσresolved hσsep h D hD0 hD γ hγ hγone) hC0)

end
end CSSHilbert.FiniteTentFields
