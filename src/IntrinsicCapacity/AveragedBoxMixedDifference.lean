import IntrinsicCapacity.TranslationAveraging
import IntrinsicCapacity.MixedDifferenceIntegration
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Actual mixed differences of averaged uniform-block densities

For any genuine remainder probability law, the product box density can be
averaged by translations.  Literal mixed differences commute with this
expectation, and translation invariance gives the required L1 contraction.
-/

namespace CSSHilbert.CompactTentKernel

open MeasureTheory
open scoped BigOperators
noncomputable section
variable {p q : ℕ}

theorem boxProduct_measurable (s : ℝ) : Measurable (boxProduct (p := p) s) :=
  Finset.measurable_prod Finset.univ (fun i _ => (scaledBox_measurable s).comp (measurable_pi_apply i))

theorem boxProduct_le (s : ℝ) (hs : 0 < s) (y : Fin p → ℝ) :
    boxProduct s y ≤ (1 / s) ^ p := by
  calc
    _ ≤ ∏ _i : Fin p, 1 / s := Finset.prod_le_prod₀
      (fun i _ => scaledBox_nonneg s hs _) (fun i _ => scaledBox_le s hs _)
    _ = _ := by simp

def blockBoxDensity (s : Fin q → ℝ) (y : Fin q → Fin p → ℝ) : ℝ :=
  ∏ i, boxProduct (s i) (y i)

theorem blockBoxDensity_measurable (s : Fin q → ℝ) :
    Measurable (blockBoxDensity (p := p) s) :=
  Finset.measurable_prod Finset.univ (fun i _ => (boxProduct_measurable (s i)).comp (measurable_pi_apply i))

theorem blockBoxDensity_nonneg (s : Fin q → ℝ) (hs : ∀ i, 0 < s i)
    (y : Fin q → Fin p → ℝ) : 0 ≤ blockBoxDensity s y :=
  Finset.prod_nonneg (fun i _ => boxProduct_nonneg (s i) (hs i) _)

theorem blockBoxDensity_le (s : Fin q → ℝ) (hs : ∀ i, 0 < s i)
    (y : Fin q → Fin p → ℝ) : blockBoxDensity s y ≤ ∏ i, (1 / s i) ^ p :=
  Finset.prod_le_prod₀ (fun i _ => boxProduct_nonneg (s i) (hs i) _)
    (fun i _ => boxProduct_le (s i) (hs i) _)

theorem blockBoxDensity_integrable (s : Fin q → ℝ) (hs : ∀ i, 0 < s i) :
    Integrable (blockBoxDensity (p := p) s) :=
  Integrable.fintype_prod (fun i => boxProduct_integrable (s i) (hs i))

theorem blockBoxDensity_translate_probability_integrable (ν : Measure (Fin q → Fin p → ℝ))
    [IsProbabilityMeasure ν] (s : Fin q → ℝ) (hs : ∀ i, 0 < s i) (y : Fin q → Fin p → ℝ) :
    Integrable (fun r => blockBoxDensity s (y - r)) ν := by
  apply Integrable.of_bound
    ((blockBoxDensity_measurable s).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    (∏ i, (1 / s i) ^ p)
  exact Filter.Eventually.of_forall (fun r => by
    dsimp only [Function.comp_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (blockBoxDensity_nonneg s hs _)]
    exact blockBoxDensity_le s hs _)

theorem mixedDifference_blockBox_formula (s : Fin q → ℝ) (h y : Fin q → Fin p → ℝ) :
    mixedDifference q h (blockBoxDensity s) y =
      ∏ i, (boxProduct (s i) (y i - h i) - boxProduct (s i) (y i)) :=
  mixedDifference_product q h (fun i => boxProduct (s i)) y

theorem mixedDifference_blockBox_translate (s : Fin q → ℝ)
    (h r y : Fin q → Fin p → ℝ) :
    mixedDifference q h (fun u => blockBoxDensity s (u - r)) y =
      mixedDifference q h (blockBoxDensity s) (y - r) := by
  change mixedDifference q h (fun u => ∏ i, boxProduct (s i) (u i - r i)) y = _
  rw [mixedDifference_product q h (fun i v => boxProduct (s i) (v - r i)) y,
    mixedDifference_blockBox_formula]
  simp only [Pi.sub_apply]
  apply Finset.prod_congr rfl
  intro i _
  rw [sub_right_comm (y i) (h i) (r i)]

theorem mixedDifference_blockBox_measurable (s : Fin q → ℝ) (h : Fin q → Fin p → ℝ) :
    Measurable (mixedDifference q h (blockBoxDensity s)) := by
  have he : mixedDifference q h (blockBoxDensity s) =
      fun y => ∏ i, (boxProduct (s i) (y i - h i) - boxProduct (s i) (y i)) :=
    funext (mixedDifference_blockBox_formula s h)
  rw [he]
  apply Finset.measurable_prod Finset.univ
  intro i _
  exact ((boxProduct_measurable (s i)).comp ((measurable_pi_apply i).sub measurable_const)).sub
    ((boxProduct_measurable (s i)).comp (measurable_pi_apply i))

theorem mixedDifference_blockBox_integrable (s : Fin q → ℝ) (hs : ∀ i, 0 < s i)
    (h : Fin q → Fin p → ℝ) : Integrable (mixedDifference q h (blockBoxDensity s)) := by
  have he : mixedDifference q h (blockBoxDensity s) =
      fun y => ∏ i, (boxProduct (s i) (y i - h i) - boxProduct (s i) (y i)) :=
    funext (mixedDifference_blockBox_formula s h)
  rw [he]
  change Integrable (fun y : Fin q → Fin p → ℝ =>
    ∏ i, (boxProduct (s i) (fun j => y i j - h i j) - boxProduct (s i) (y i)))
    (Measure.pi (fun _ : Fin q => (volume : Measure (Fin p → ℝ))))
  exact Integrable.fintype_prod (fun i =>
    (boxProduct_translate_integrable (s i) (hs i) (h i)).sub (boxProduct_integrable (s i) (hs i)))

theorem mixedDifference_average_blockBox (ν : Measure (Fin q → Fin p → ℝ))
    [IsProbabilityMeasure ν] (s : Fin q → ℝ) (hs : ∀ i, 0 < s i)
    (h y : Fin q → Fin p → ℝ) :
    mixedDifference q h (averageTranslate ν (blockBoxDensity s)) y =
      averageTranslate ν (mixedDifference q h (blockBoxDensity s)) y := by
  unfold averageTranslate
  rw [mixedDifference_integral ν q h (fun r u => blockBoxDensity s (u - r))
    (blockBoxDensity_translate_probability_integrable ν s hs)]
  exact integral_congr_ae (Filter.Eventually.of_forall (fun r => mixedDifference_blockBox_translate s h r y))

/-- Genuine averaged mixed-density estimate used for occupation increments. -/
theorem integral_abs_mixedDifference_average_boxes (ν : Measure (Fin q → Fin p → ℝ))
    [IsProbabilityMeasure ν] (hp : 1 ≤ p) (s : Fin q → ℝ) (hs : ∀ i, 0 < s i)
    (h : Fin q → Fin p → ℝ) (D : Fin q → ℝ) (hD0 : ∀ i, 0 ≤ D i)
    (hD : ∀ i j, |h i j| ≤ D i) (γ : ℝ) (hγ : 0 < γ) (hγone : γ ≤ 1) :
    (∫ y : Fin q → Fin p → ℝ,
      |mixedDifference q h (averageTranslate ν (blockBoxDensity s)) y|) ≤
      ∏ i, 2 * (p : ℝ) * (D i / s i) ^ γ := by
  simp_rw [mixedDifference_average_blockBox ν s hs]
  exact (integral_abs_averageTranslate_le volume ν
      (mixedDifference q h (blockBoxDensity s))
      (mixedDifference_blockBox_integrable s hs h) (mixedDifference_blockBox_measurable s h)).trans
    (integral_abs_mixedDifference_boxes hp s hs h D hD0 hD γ hγ hγone)

end
end CSSHilbert.CompactTentKernel
