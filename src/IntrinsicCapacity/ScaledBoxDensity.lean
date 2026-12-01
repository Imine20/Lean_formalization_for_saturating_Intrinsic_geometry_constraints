import IntrinsicCapacity.UniformBoxKernel
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Actual scaled uniform densities and scale-exact L1 translation bounds. -/

namespace CSSHilbert.CompactTentKernel

open MeasureTheory
noncomputable section

def scaledBox (s t : ℝ) : ℝ := boxDensity (t / s) / s

theorem scaledBox_nonneg (s : ℝ) (hs : 0 < s) (t : ℝ) : 0 ≤ scaledBox s t :=
  div_nonneg (boxDensity_nonneg _) hs.le

theorem scaledBox_le (s : ℝ) (hs : 0 < s) (t : ℝ) : scaledBox s t ≤ 1 / s :=
  div_le_div_of_nonneg_right (boxDensity_le_one _) hs.le

theorem scaledBox_measurable (s : ℝ) : Measurable (scaledBox s) :=
  (boxDensity_measurable.comp (measurable_id.div_const s)).div_const s

theorem scaledBox_integrable (s : ℝ) (hs : 0 < s) : Integrable (scaledBox s) :=
  (boxDensity_integrable.comp_div (ne_of_gt hs)).div_const s

theorem integral_scaledBox (s : ℝ) (hs : 0 < s) : (∫ t : ℝ, scaledBox s t) = 1 := by
  unfold scaledBox
  rw [integral_div, Measure.integral_comp_div, integral_boxDensity]
  simp [abs_of_pos hs, ne_of_gt hs]

/-- Scaling changes a translation by `h` into the dimensionless translation `h/s`. -/
theorem integral_abs_scaledBox_translate (s : ℝ) (hs : 0 < s) (h : ℝ) :
    (∫ t : ℝ, |scaledBox s (t - h) - scaledBox s t|) =
      ∫ t : ℝ, |boxDensity (t - h / s) - boxDensity t| := by
  have he : (fun t => |scaledBox s (t - h) - scaledBox s t|) =
      (fun t => |boxDensity (t / s - h / s) - boxDensity (t / s)| / s) := by
    funext t
    rw [scaledBox, scaledBox, ← sub_div, abs_div, abs_of_pos hs, sub_div t h s]
  rw [he, integral_div]
  have hchange := Measure.integral_comp_div (fun t => |boxDensity (t - h / s) - boxDensity t|) s
  rw [hchange, abs_of_pos hs, smul_eq_mul]
  field_simp

theorem integral_abs_scaledBox_translate_le_two (s : ℝ) (hs : 0 < s) (h : ℝ) :
    (∫ t : ℝ, |scaledBox s (t - h) - scaledBox s t|) ≤ 2 := by
  rw [integral_abs_scaledBox_translate s hs h]
  exact integral_abs_box_translate_le_two _

theorem integral_abs_scaledBox_translate_le (s : ℝ) (hs : 0 < s) (h : ℝ) :
    (∫ t : ℝ, |scaledBox s (t - h) - scaledBox s t|) ≤ 2 * |h| / s := by
  rw [integral_abs_scaledBox_translate s hs h]
  simpa only [abs_div, abs_of_pos hs, mul_div_assoc] using integral_abs_box_translate_le (h / s)

/-- The scaled box's actual coefficient density is a probability density. -/
theorem scaledBox_probability_data (s : ℝ) (hs : 0 < s) :
    Integrable (scaledBox s) ∧ (∀ t, 0 ≤ scaledBox s t) ∧ (∫ t : ℝ, scaledBox s t) = 1 :=
  ⟨scaledBox_integrable s hs, scaledBox_nonneg s hs, integral_scaledBox s hs⟩

end
end CSSHilbert.CompactTentKernel
