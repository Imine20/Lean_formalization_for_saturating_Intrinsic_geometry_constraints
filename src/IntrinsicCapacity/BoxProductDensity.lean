import IntrinsicCapacity.ScaledBoxDensity
import IntrinsicCapacity.ProductDensityDifferences
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Every-dimensional uniform block densities and their translation bounds

These estimates supply the actual block kernels for isolated observations in
the second field.  The parameter `D` is a bound on each target coordinate of the
translation, so later chaining may work directly in the target sup metric.
-/

namespace CSSHilbert.CompactTentKernel

open MeasureTheory
open scoped BigOperators
noncomputable section
variable {p : ℕ}

def boxProduct (s : ℝ) (y : Fin p → ℝ) : ℝ := ∏ i, scaledBox s (y i)

theorem boxProduct_nonneg (s : ℝ) (hs : 0 < s) (y : Fin p → ℝ) : 0 ≤ boxProduct s y :=
  Finset.prod_nonneg (fun _ _ => scaledBox_nonneg s hs _)

theorem boxProduct_integrable (s : ℝ) (hs : 0 < s) : Integrable (boxProduct (p := p) s) :=
  Integrable.fintype_prod (fun _ => scaledBox_integrable s hs)

theorem integral_boxProduct (s : ℝ) (hs : 0 < s) : (∫ y : Fin p → ℝ, boxProduct s y) = 1 := by
  unfold boxProduct
  rw [integral_fintype_prod_volume_eq_prod (fun _ : Fin p => scaledBox s)]
  simp [integral_scaledBox s hs]

theorem boxProduct_translate_integrable (s : ℝ) (hs : 0 < s) (h : Fin p → ℝ) :
    Integrable (fun y : Fin p → ℝ => boxProduct s (fun i => y i - h i)) :=
  Integrable.fintype_prod (fun i => (scaledBox_integrable s hs).comp_sub_right (h i))

theorem integral_boxProduct_translate (s : ℝ) (hs : 0 < s) (h : Fin p → ℝ) :
    (∫ y : Fin p → ℝ, boxProduct s (fun i => y i - h i)) = 1 := by
  unfold boxProduct
  rw [integral_fintype_prod_volume_eq_prod (fun i t => scaledBox s (t - h i))]
  simp only [integral_sub_right_eq_self, integral_scaledBox s hs, Finset.prod_const_one]

theorem integral_abs_boxProduct_translate_le_two (s : ℝ) (hs : 0 < s) (h : Fin p → ℝ) :
    (∫ y : Fin p → ℝ, |boxProduct s (fun i => y i - h i) - boxProduct s y|) ≤ 2 := by
  have hA := boxProduct_translate_integrable s hs h
  have hB := boxProduct_integrable (p := p) s hs
  have habs : Integrable (fun y : Fin p → ℝ =>
      |boxProduct s (fun i => y i - h i) - boxProduct s y|) := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using (hA.sub hB).norm
  have hsum : Integrable (fun y : Fin p → ℝ =>
      boxProduct s (fun i => y i - h i) + boxProduct s y) := hA.add hB
  have hm := integral_mono habs hsum (fun y => by
    simpa only [abs_of_nonneg (boxProduct_nonneg s hs _)] using
      abs_sub (boxProduct s (fun i => y i - h i)) (boxProduct s y))
  have hadd := integral_add hA hB
  rw [hadd, integral_boxProduct_translate s hs h, integral_boxProduct s hs] at hm
  norm_num at hm ⊢
  exact hm

/-- The product translation estimate has the correct scale and dimension dependence. -/
theorem integral_abs_boxProduct_translate_le (s : ℝ) (hs : 0 < s) (h : Fin p → ℝ)
    (D : ℝ) (hD : ∀ i, |h i| ≤ D) :
    (∫ y : Fin p → ℝ, |boxProduct s (fun i => y i - h i) - boxProduct s y|) ≤
      2 * (p : ℝ) * D / s := by
  have hf1 (i : Fin p) : (∫ t : ℝ, scaledBox s (t - h i)) = 1 := by
    rw [integral_sub_right_eq_self, integral_scaledBox s hs]
  have hpbound := l1_product_difference_le_sum
    (fun i t => scaledBox s (t - h i)) (fun _ : Fin p => scaledBox s)
    (fun i => (scaledBox_integrable s hs).comp_sub_right (h i))
    (fun _ => scaledBox_integrable s hs)
    (fun _ _ => scaledBox_nonneg s hs _) (fun _ _ => scaledBox_nonneg s hs _)
    hf1 (fun _ => integral_scaledBox s hs)
  calc
    (∫ y : Fin p → ℝ, |boxProduct s (fun i => y i - h i) - boxProduct s y|) ≤
        ∑ i : Fin p, ∫ t : ℝ, |scaledBox s (t - h i) - scaledBox s t| := hpbound
    _ ≤ ∑ _ : Fin p, 2 * D / s := by
      apply Finset.sum_le_sum
      intro i _
      exact (integral_abs_scaledBox_translate_le s hs (h i)).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hD i) (by norm_num)) hs.le)
    _ = 2 * (p : ℝ) * D / s := by simp; ring

/-- Interpolation between the L1 bound two and the translation Lipschitz bound
provides any exponent needed for finite-grid occupation chaining. -/
theorem integral_abs_boxProduct_translate_holder (hp : 1 ≤ p)
    (s : ℝ) (hs : 0 < s) (h : Fin p → ℝ) (D : ℝ) (hD0 : 0 ≤ D)
    (hD : ∀ i, |h i| ≤ D) (γ : ℝ) (hγ : 0 < γ) (hγone : γ ≤ 1) :
    (∫ y : Fin p → ℝ, |boxProduct s (fun i => y i - h i) - boxProduct s y|) ≤
      2 * (p : ℝ) * (D / s) ^ γ := by
  have hp' : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hu0 : 0 ≤ D / s := div_nonneg hD0 hs.le
  by_cases hu : D / s ≤ 1
  · have hupow : D / s ≤ (D / s) ^ γ := by
      by_cases hz : D / s = 0
      · simp [hz, Real.zero_rpow (ne_of_gt hγ)]
      · have huPos : 0 < D / s := lt_of_le_of_ne hu0 (Ne.symm hz)
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge huPos hu hγone
    calc
      (∫ y : Fin p → ℝ, |boxProduct s (fun i => y i - h i) - boxProduct s y|) ≤
          2 * (p : ℝ) * D / s := integral_abs_boxProduct_translate_le s hs h D hD
      _ = 2 * (p : ℝ) * (D / s) := by ring
      _ ≤ 2 * (p : ℝ) * (D / s) ^ γ := mul_le_mul_of_nonneg_left hupow (by positivity)
  · have hupow : 1 ≤ (D / s) ^ γ := Real.one_le_rpow (le_of_not_ge hu) hγ.le
    have hcoef : 2 ≤ 2 * (p : ℝ) * (D / s) ^ γ := by nlinarith
    exact (integral_abs_boxProduct_translate_le_two s hs h).trans hcoef

end
end CSSHilbert.CompactTentKernel
