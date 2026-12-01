import IntrinsicCapacity.MixedBlockDifferences
import Mathlib.MeasureTheory.Group.Integral

/-!
# L1 contraction under averaging by an actual remainder law

The remainder law is any genuine probability measure.  Translation invariance
and finite Fubini prove that averaging translates cannot increase the L1 norm.
This is the convolution step needed after selecting independent coefficient
slots; it does not assume a bound for the full field's occupation density.
-/

namespace CSSHilbert.CompactTentKernel

open MeasureTheory Filter
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

/-- Averaging the actual translates of a function under a remainder law. -/
def averageTranslate (ν : Measure E) (f : E → ℝ) (y : E) : ℝ := ∫ a, f (y - a) ∂ν

/-- The joint translate is integrable whenever the original function is L1 and
the averaging law is a probability law. -/
theorem translate_joint_integrable (μ ν : Measure E) [Measure.IsAddHaarMeasure μ] [SigmaFinite μ]
    [IsProbabilityMeasure ν] (f : E → ℝ) (hf : Integrable f μ) (hfm : Measurable f) :
    Integrable (fun z : E × E => f (z.2 - z.1)) (ν.prod μ) := by
  have hm : AEStronglyMeasurable (fun z : E × E => f (z.2 - z.1)) (ν.prod μ) := by
    exact (hfm.comp (measurable_snd.sub measurable_fst)).aestronglyMeasurable
  apply (integrable_prod_iff hm).mpr
  constructor
  · exact Filter.Eventually.of_forall (fun a => hf.comp_sub_right a)
  · have he : (fun a : E => ∫ y, ‖f (y - a)‖ ∂μ) = (fun _ : E => ∫ y, ‖f y‖ ∂μ) := by
      funext a
      exact integral_sub_right_eq_self (fun y => ‖f y‖) a
    rw [he]
    exact integrable_const _

theorem averageTranslate_integrable (μ ν : Measure E) [Measure.IsAddHaarMeasure μ] [SigmaFinite μ]
    [IsProbabilityMeasure ν] (f : E → ℝ) (hf : Integrable f μ) (hfm : Measurable f) :
    Integrable (averageTranslate ν f) μ :=
  (translate_joint_integrable μ ν f hf hfm).integral_prod_right

/-- The genuine L1 contraction for a convolution with a probability law. -/
theorem integral_abs_averageTranslate_le (μ ν : Measure E) [Measure.IsAddHaarMeasure μ] [SigmaFinite μ]
    [IsProbabilityMeasure ν] (f : E → ℝ) (hf : Integrable f μ) (hfm : Measurable f) :
    (∫ y, |averageTranslate ν f y| ∂μ) ≤ ∫ y, |f y| ∂μ := by
  have hjoint := translate_joint_integrable μ ν f hf hfm
  have havg := averageTranslate_integrable μ ν f hf hfm
  have hmono := integral_mono havg.norm hjoint.integral_norm_prod_right
    (fun y => norm_integral_le_integral_norm (fun a => f (y - a)))
  have hswap := integral_integral_swap (μ := ν) (ν := μ)
    (f := fun a y => ‖f (y - a)‖) hjoint.norm
  rw [← hswap] at hmono
  have hnormconst : (fun a : E => ∫ y, ‖f (y - a)‖ ∂μ) =
      (fun _ : E => ∫ y, ‖f y‖ ∂μ) := by
    funext a
    exact integral_sub_right_eq_self (fun y => ‖f y‖) a
  rw [hnormconst] at hmono
  simpa [averageTranslate, Real.norm_eq_abs, integral_const, measureReal_def] using hmono

end
end CSSHilbert.CompactTentKernel
