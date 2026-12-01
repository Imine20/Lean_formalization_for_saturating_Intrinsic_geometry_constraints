import IntrinsicCapacity.AverageDensityMass
import IntrinsicCapacity.MixedDifferenceTranslations

/-!
# Pointwise and mixed-difference bounds for genuine density convolutions

A bounded nonnegative first density multiplies the L1 norm of the second
factor.  Literal mixed differences commute with the actual convolution
integral.  This is the analytic step needed after splitting the random field
into its two independent halves.
-/

namespace CSSHilbert.CompactTentKernel

open MeasureTheory
noncomputable section

section BoundedProduct
variable {Ω : Type*} [MeasurableSpace Ω]

theorem bounded_mul_integrable (μ : Measure Ω) (f g : Ω → ℝ) (C : ℝ)
    (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C) (hg : Integrable g μ) :
    Integrable (fun x => f x * g x) μ := by
  apply (hg.norm.const_mul C).mono' (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
  exact Filter.Eventually.of_forall (fun x => by
    change |f x * g x| ≤ C * |g x|
    rw [abs_mul, abs_of_nonneg (hf0 x)]
    exact mul_le_mul_of_nonneg_right (hfC x) (abs_nonneg _))

theorem abs_integral_bounded_mul_le (μ : Measure Ω) (f g : Ω → ℝ) (C : ℝ)
    (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C) (hg : Integrable g μ) :
    |∫ x, f x * g x ∂μ| ≤ C * ∫ x, |g x| ∂μ := by
  have hprod := bounded_mul_integrable μ f g C hf hf0 hfC hg
  calc
    _ ≤ ∫ x, |f x * g x| ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x => f x * g x)
    _ ≤ ∫ x, C * |g x| ∂μ := by
      apply integral_mono hprod.norm (hg.norm.const_mul C)
      intro x
      change |f x * g x| ≤ C * |g x|
      rw [abs_mul, abs_of_nonneg (hf0 x)]
      exact mul_le_mul_of_nonneg_right (hfC x) (abs_nonneg _)
    _ = _ := integral_const_mul C _

end BoundedProduct

variable {p q : ℕ}

def densityConvolution (f g : (Fin q → Fin p → ℝ) → ℝ) (y : Fin q → Fin p → ℝ) : ℝ :=
  ∫ z, f z * g (y - z)

theorem mixedDifference_densityConvolution
    (f g : (Fin q → Fin p → ℝ) → ℝ) (C : ℝ)
    (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z) (hfC : ∀ z, f z ≤ C)
    (hg : Integrable g) (h : Fin q → Fin p → ℝ) (y : Fin q → Fin p → ℝ) :
    mixedDifference q h (densityConvolution f g) y =
      ∫ z, f z * mixedDifference q h g (y - z) := by
  unfold densityConvolution
  rw [mixedDifference_integral volume q h (fun z u => f z * g (u - z))
    (fun u => bounded_mul_integrable volume f (fun z => g (u - z)) C hf hf0 hfC (hg.comp_sub_left u))]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun z => by
    change mixedDifference q h (fun u => f z * g (u - z)) y = f z * mixedDifference q h g (y - z)
    rw [mixedDifference_const_mul, mixedDifference_translate])

/-- The full convolution's mixed difference is bounded by the actual second
factor's L1 mixed difference and the first factor's pointwise density bound. -/
theorem abs_mixedDifference_densityConvolution_le
    (f g : (Fin q → Fin p → ℝ) → ℝ) (C : ℝ)
    (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z) (hfC : ∀ z, f z ≤ C)
    (hg : Integrable g) (h : Fin q → Fin p → ℝ)
    (hgd : Integrable (mixedDifference q h g)) (y : Fin q → Fin p → ℝ) :
    |mixedDifference q h (densityConvolution f g) y| ≤
      C * ∫ z, |mixedDifference q h g z| := by
  rw [mixedDifference_densityConvolution f g C hf hf0 hfC hg h y]
  have hb := abs_integral_bounded_mul_le volume f
    (fun z => mixedDifference q h g (y - z)) C hf hf0 hfC (hgd.comp_sub_left y)
  rw [integral_sub_left_eq_self (fun z => |mixedDifference q h g z|) volume y] at hb
  exact hb

end
end CSSHilbert.CompactTentKernel
