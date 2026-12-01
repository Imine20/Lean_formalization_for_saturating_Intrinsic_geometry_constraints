import IntrinsicCapacity.AveragedBoxMixedDifference

/-!
# Mass and bounds of genuine translated averages

Averaging against an actual probability law preserves density mass and any
pointwise nonnegative bound.  Joint measurability is proved from translation
and the original kernel, enabling subsequent Fubini arguments for two halves.
-/

namespace CSSHilbert.CompactTentKernel

open MeasureTheory
open scoped BigOperators
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

theorem averageTranslate_measurable (ν : Measure E) [SFinite ν]
    (f : E → ℝ) (hf : Measurable f) : Measurable (averageTranslate ν f) := by
  have hm : StronglyMeasurable (fun z : E × E => f (z.1 - z.2)) :=
    (hf.comp (measurable_fst.sub measurable_snd)).stronglyMeasurable
  exact hm.integral_prod_right'.measurable

theorem integral_averageTranslate (μ ν : Measure E) [Measure.IsAddHaarMeasure μ] [SigmaFinite μ]
    [IsProbabilityMeasure ν] (f : E → ℝ) (hf : Integrable f μ) (hfm : Measurable f) :
    (∫ y, averageTranslate ν f y ∂μ) = ∫ y, f y ∂μ := by
  have hj := translate_joint_integrable μ ν f hf hfm
  have hs := integral_integral_swap (μ := ν) (ν := μ) (f := fun r y => f (y - r)) hj
  change (∫ y, ∫ r, f (y - r) ∂ν ∂μ) = _
  rw [← hs]
  have he : (fun r : E => ∫ y, f (y - r) ∂μ) = (fun _ : E => ∫ y, f y ∂μ) :=
    funext (fun r => integral_sub_right_eq_self f r)
  rw [he]
  simp [measureReal_def]

theorem averageTranslate_nonneg (ν : Measure E) (f : E → ℝ) (hf : ∀ y, 0 ≤ f y) (y : E) :
    0 ≤ averageTranslate ν f y := integral_nonneg (fun r => hf (y - r))

theorem averageTranslate_le (ν : Measure E) [IsProbabilityMeasure ν]
    (f : E → ℝ) (hf0 : ∀ y, 0 ≤ f y) (C : ℝ) (hfC : ∀ y, f y ≤ C) (y : E) :
    averageTranslate ν f y ≤ C := by
  calc
    _ ≤ ∫ _r : E, C ∂ν := integral_mono_of_nonneg
      (Filter.Eventually.of_forall (fun r => hf0 (y - r))) (integrable_const C)
      (Filter.Eventually.of_forall (fun r => hfC (y - r)))
    _ = C := by simp [measureReal_def]

theorem integral_blockBoxDensity {p q : ℕ} (s : Fin q → ℝ) (hs : ∀ i, 0 < s i) :
    (∫ y : Fin q → Fin p → ℝ, blockBoxDensity s y) = 1 := by
  unfold blockBoxDensity
  rw [integral_fintype_prod_volume_eq_prod (fun i => boxProduct (p := p) (s i))]
  simp only [integral_boxProduct _ (hs _), Finset.prod_const_one]

theorem integral_average_blockBoxDensity {p q : ℕ} (ν : Measure (Fin q → Fin p → ℝ))
    [IsProbabilityMeasure ν] (s : Fin q → ℝ) (hs : ∀ i, 0 < s i) :
    (∫ y, averageTranslate ν (blockBoxDensity s) y) = 1 := by
  rw [integral_averageTranslate volume ν _ (blockBoxDensity_integrable s hs) (blockBoxDensity_measurable s)]
  exact integral_blockBoxDensity s hs

end
end CSSHilbert.CompactTentKernel
