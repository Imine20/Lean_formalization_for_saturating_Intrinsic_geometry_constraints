import IntrinsicCapacity.CompactTentKernel
import Mathlib.MeasureTheory.Group.Integral

/-!
# Uniform coefficients: exact convolution and translation estimates

The scalar coefficient law is uniform on the interval of length one centered
at zero.  Its density is the literal interval indicator.  The convolution of
two such densities equals the compact triangular kernel, and the L1 translation
estimate is derived from the exact overlap of intervals.
-/

namespace CSSHilbert.CompactTentKernel

open MeasureTheory Set
noncomputable section

/-- Unit-mass uniform density on the centered interval of length one. -/
def boxDensity (t : ℝ) : ℝ := (Icc (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ => 1) t

theorem boxDensity_nonneg (t : ℝ) : 0 ≤ boxDensity t := by
  classical
  unfold boxDensity
  simp only [indicator_apply]
  split_ifs <;> norm_num

theorem boxDensity_le_one (t : ℝ) : boxDensity t ≤ 1 := by
  classical
  unfold boxDensity
  simp only [indicator_apply]
  split_ifs <;> norm_num

theorem boxDensity_neg (t : ℝ) : boxDensity (-t) = boxDensity t := by
  classical
  have he : -t ∈ Icc (-1 / 2 : ℝ) (1 / 2) ↔ t ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by
    simp only [mem_Icc]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  simp only [boxDensity, indicator_apply, he]

theorem boxDensity_measurable : Measurable boxDensity :=
  measurable_const.indicator measurableSet_Icc

theorem boxDensity_integrable : Integrable boxDensity := by
  exact (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp [Real.volume_Icc]))

theorem integral_boxDensity : (∫ t : ℝ, boxDensity t) = 1 := by
  unfold boxDensity
  rw [integral_indicator measurableSet_Icc]
  norm_num [integral_const, measureReal_def, Measure.restrict_apply_univ, Real.volume_Icc]

/-- The integrand of the uniform convolution is exactly an interval indicator. -/
theorem box_product_eq_indicator (t s : ℝ) :
    boxDensity s * boxDensity (t - s) =
      (Icc (max (-1 / 2) (t - 1 / 2)) (min (1 / 2) (t + 1 / 2))).indicator (fun _ => (1 : ℝ)) s := by
  classical
  have hmem : s ∈ Icc (max (-1 / 2 : ℝ) (t - 1 / 2)) (min (1 / 2) (t + 1 / 2)) ↔
      s ∈ Icc (-1 / 2 : ℝ) (1 / 2) ∧ t - s ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by
    simp only [mem_Icc, max_le_iff, le_min_iff]
    constructor
    · rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩
      constructor <;> constructor <;> linarith
    · rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩
      constructor <;> constructor <;> linarith
  by_cases hs : s ∈ Icc (-1 / 2 : ℝ) (1 / 2) <;>
    by_cases hts : t - s ∈ Icc (-1 / 2 : ℝ) (1 / 2) <;>
    simp only [boxDensity, indicator_apply, hmem, hs, hts, and_self, and_false, false_and,
      ite_true, ite_false, one_mul, mul_one, zero_mul, mul_zero]

theorem box_product_integrable (t : ℝ) : Integrable (fun s => boxDensity s * boxDensity (t - s)) := by
  simp_rw [box_product_eq_indicator]
  exact (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp [Real.volume_Icc]))

/-- A proved density identity, not an assumption about the two independent noises. -/
theorem convolution_boxDensity (t : ℝ) :
    (∫ s : ℝ, boxDensity s * boxDensity (t - s)) = triangle t := by
  simp_rw [box_product_eq_indicator]
  rw [integral_indicator measurableSet_Icc]
  simp only [integral_const, measureReal_def, Measure.restrict_apply_univ, smul_eq_mul, mul_one,
    Real.volume_Icc, ENNReal.toReal_ofReal']
  unfold triangle
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht, min_eq_left (by linarith : (1 / 2 : ℝ) ≤ t + 1 / 2),
      max_eq_right (by linarith : (-1 / 2 : ℝ) ≤ t - 1 / 2)]
    congr 1
    ring
  · have ht' : t ≤ 0 := le_of_not_ge ht
    rw [abs_of_nonpos ht', min_eq_right (by linarith : t + 1 / 2 ≤ (1 / 2 : ℝ)),
      max_eq_left (by linarith : t - 1 / 2 ≤ (-1 / 2 : ℝ))]
    congr 1
    ring

private theorem box_sub_comm (s h : ℝ) : boxDensity (s - h) = boxDensity (h - s) := by
  rw [← boxDensity_neg (s - h)]
  congr 1
  ring

theorem box_correlation_integrable (h : ℝ) :
    Integrable (fun s => boxDensity (s - h) * boxDensity s) := by
  have he : (fun s => boxDensity (s - h) * boxDensity s) =
      (fun s => boxDensity s * boxDensity (h - s)) := by
    funext s
    rw [box_sub_comm, mul_comm]
  rw [he]
  exact box_product_integrable h

theorem integral_box_correlation (h : ℝ) :
    (∫ s : ℝ, boxDensity (s - h) * boxDensity s) = triangle h := by
  have he : (fun s => boxDensity (s - h) * boxDensity s) =
      (fun s => boxDensity s * boxDensity (h - s)) := by
    funext s
    rw [box_sub_comm, mul_comm]
  rw [he]
  exact convolution_boxDensity h

/-- The exact L1 translation difference of the actual uniform density. -/
theorem integral_abs_box_translate (h : ℝ) :
    (∫ s : ℝ, |boxDensity (s - h) - boxDensity s|) = 2 - 2 * triangle h := by
  classical
  have he : (fun s => |boxDensity (s - h) - boxDensity s|) =
      (fun s => (boxDensity (s - h) + boxDensity s) - 2 * (boxDensity (s - h) * boxDensity s)) := by
    funext s
    by_cases h₁ : s - h ∈ Icc (-1 / 2 : ℝ) (1 / 2) <;>
      by_cases h₂ : s ∈ Icc (-1 / 2 : ℝ) (1 / 2) <;>
      simp only [boxDensity, indicator_apply, h₁, h₂, ite_true, ite_false] <;> norm_num
  have hadd := integral_add (boxDensity_integrable.comp_sub_right h) boxDensity_integrable
  have hsub := integral_sub ((boxDensity_integrable.comp_sub_right h).add boxDensity_integrable)
    ((box_correlation_integrable h).const_mul 2)
  dsimp only [Pi.add_apply, Pi.sub_apply] at hadd hsub
  rw [he, hsub, hadd, integral_const_mul, integral_sub_right_eq_self, integral_boxDensity,
    integral_box_correlation]
  ring

theorem integral_abs_box_translate_le_two (h : ℝ) :
    (∫ s : ℝ, |boxDensity (s - h) - boxDensity s|) ≤ 2 := by
  rw [integral_abs_box_translate]
  linarith [triangle_nonneg h]

theorem integral_abs_box_translate_le (h : ℝ) :
    (∫ s : ℝ, |boxDensity (s - h) - boxDensity s|) ≤ 2 * |h| := by
  rw [integral_abs_box_translate]
  have ht : 1 - |h| ≤ triangle h := le_max_left _ _
  linarith

end
end CSSHilbert.CompactTentKernel
