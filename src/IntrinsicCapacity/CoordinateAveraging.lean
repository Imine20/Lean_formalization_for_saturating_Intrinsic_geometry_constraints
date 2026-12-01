import IntrinsicCapacity.FiniteCoefficientLaw
import IntrinsicCapacity.ScaledBoxDensity
import Mathlib.MeasureTheory.Integral.Marginal
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Eliminating a genuinely independent coefficient coordinate

Finite product-measure marginalization turns an actual one-coordinate integral
bound into a full expectation bound.  The scalar bound is proved for the
uniform coefficient law by integrating its affine smoothing density on the
whole real line.
-/

namespace CSSHilbert.FiniteTentFields

open MeasureTheory Filter
open CSSHilbert.CompactTentKernel
open scoped ENNReal Classical
noncomputable section

/-- One-coordinate averaging suffices for the full product-space expectation. -/
theorem lintegral_le_of_coordinate_bound {ι : Type*} [Fintype ι]
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (i : ι) (C : ℝ≥0∞) (f g : (ι → ℝ) → ℝ≥0∞)
    (hf : Measurable f) (hg : Measurable g)
    (hginvariant : ∀ ξ t, g (Function.update ξ i t) = g ξ)
    (hbound : ∀ ξ, (∫⁻ t, f (Function.update ξ i t) ∂μ i) ≤ C * g ξ) :
    (∫⁻ ξ, f ξ ∂Measure.pi μ) ≤ C * ∫⁻ ξ, g ξ ∂Measure.pi μ := by
  calc
    (∫⁻ ξ, f ξ ∂Measure.pi μ) ≤ ∫⁻ ξ, C * g ξ ∂Measure.pi μ := by
      apply lintegral_le_of_lmarginal_le ({i} : Finset ι) hf (measurable_const.mul hg)
      rw [lmarginal_singleton, lmarginal_singleton]
      intro ξ
      simpa only [Pi.mul_apply, hginvariant, lintegral_const, measure_univ, mul_one] using hbound ξ
    _ = C * ∫⁻ ξ, g ξ ∂Measure.pi μ := lintegral_const_mul C hg

/-- The affine density obtained from a selected coefficient has mass `1/a`. -/
theorem integral_selected_box (ε a c : ℝ) (hε : 0 < ε) (ha : 0 < a) :
    (∫ t : ℝ, scaledBox ε (c - a * t)) = 1 / a := by
  have hchange := Measure.integral_comp_mul_left (fun u => scaledBox ε (c - u)) a
  rw [hchange, integral_sub_left_eq_self (scaledBox ε) volume c, integral_scaledBox ε hε]
  simp [abs_inv, abs_of_pos ha]

theorem selected_box_integrable (ε a c : ℝ) (hε : 0 < ε) (ha : 0 < a) :
    Integrable (fun t : ℝ => scaledBox ε (c - a * t)) :=
  ((scaledBox_integrable ε hε).comp_sub_left c).comp_mul_left' (ne_of_gt ha)

/-- Restricting the coefficient to its actual unit probability interval can only
reduce the full affine density integral. -/
theorem lintegral_selected_box_le (ε a c : ℝ) (hε : 0 < ε) (ha : 0 < a) :
    (∫⁻ t : ℝ, ENNReal.ofReal (scaledBox ε (c - a * t)) ∂unitBoxLaw) ≤ ENNReal.ofReal (1 / a) := by
  calc
    (∫⁻ t : ℝ, ENNReal.ofReal (scaledBox ε (c - a * t)) ∂unitBoxLaw) ≤
        ∫⁻ t : ℝ, ENNReal.ofReal (scaledBox ε (c - a * t)) :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    _ = ENNReal.ofReal (∫ t : ℝ, scaledBox ε (c - a * t)) := by
      symm
      exact ofReal_integral_eq_lintegral_ofReal (selected_box_integrable ε a c hε ha)
        (Filter.Eventually.of_forall (fun t => scaledBox_nonneg ε hε _))
    _ = ENNReal.ofReal (1 / a) := by rw [integral_selected_box ε a c hε ha]

end
end CSSHilbert.FiniteTentFields
