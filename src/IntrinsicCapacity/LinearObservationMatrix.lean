import IntrinsicCapacity.UniformScaleConvolution
import IntrinsicCapacity.CoordinateIntegralEquality
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Finite linear observation matrices and their real smoothing densities

The definitions keep all coefficients and amplitudes explicit.  Positivity,
measurability, and integrability follow directly from the bounded box density
on the actual finite uniform coefficient law.
-/

namespace CSSHilbert.FiniteTentFields

open MeasureTheory
open CSSHilbert.CompactTentKernel
open scoped BigOperators Classical
noncomputable section
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def matrixObservation (A : κ → ι → ℝ) (ξ : ι → ℝ) (i : κ) : ℝ := ∑ a, ξ a * A i a

def matrixBoxProduct (A : κ → ι → ℝ) (s y : κ → ℝ) (ξ : ι → ℝ) : ℝ :=
  ∏ i, scaledBox (s i) (y i - matrixObservation A ξ i)

theorem matrixObservation_continuous (A : κ → ι → ℝ) (i : κ) :
    Continuous (fun ξ => matrixObservation A ξ i) := by
  unfold matrixObservation
  fun_prop

theorem matrixBoxProduct_measurable (A : κ → ι → ℝ) (s y : κ → ℝ) :
    Measurable (matrixBoxProduct A s y) := by
  unfold matrixBoxProduct
  exact Finset.measurable_prod Finset.univ (fun i _ =>
    (scaledBox_measurable (s i)).comp (measurable_const.sub (matrixObservation_continuous A i).measurable))

theorem matrixBoxProduct_nonneg (A : κ → ι → ℝ) (s y : κ → ℝ)
    (hs : ∀ i, 0 < s i) (ξ : ι → ℝ) : 0 ≤ matrixBoxProduct A s y ξ :=
  Finset.prod_nonneg (fun i _ => scaledBox_nonneg (s i) (hs i) _)

theorem matrixBoxProduct_le (A : κ → ι → ℝ) (s y : κ → ℝ)
    (hs : ∀ i, 0 < s i) (ξ : ι → ℝ) : matrixBoxProduct A s y ξ ≤ ∏ i, 1 / s i :=
  Finset.prod_le_prod₀ (fun i _ => scaledBox_nonneg (s i) (hs i) _)
    (fun i _ => scaledBox_le (s i) (hs i) _)

theorem matrixBoxProduct_integrable (A : κ → ι → ℝ) (s y : κ → ℝ)
    (hs : ∀ i, 0 < s i) : Integrable (matrixBoxProduct A s y) (coefficientLaw ι) := by
  apply Integrable.of_bound (matrixBoxProduct_measurable A s y).aestronglyMeasurable (∏ i, 1 / s i)
  exact Filter.Eventually.of_forall (fun ξ => by
    rw [Real.norm_eq_abs, abs_of_nonneg (matrixBoxProduct_nonneg A s y hs ξ)]
    exact matrixBoxProduct_le A s y hs ξ)

theorem matrixBoxProduct_coordinate_integrable (A : κ → ι → ℝ) (s y : κ → ℝ)
    (hs : ∀ i, 0 < s i) (a : ι) (ξ : ι → ℝ) :
    Integrable (fun t => matrixBoxProduct A s y (Function.update ξ a t)) unitBoxLaw := by
  apply Integrable.of_bound
    ((matrixBoxProduct_measurable A s y).comp (measurable_update ξ)).aestronglyMeasurable
    (∏ i, 1 / s i)
  exact Filter.Eventually.of_forall (fun t => by
    dsimp only [Function.comp_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (matrixBoxProduct_nonneg A s y hs _)]
    exact matrixBoxProduct_le A s y hs _)

theorem matrixObservation_update (A : κ → ι → ℝ) (ξ : ι → ℝ) (a : ι) (t : ℝ) (i : κ) :
    matrixObservation A (Function.update ξ a t) i =
      matrixObservation A ξ i + (t - ξ a) * A i a := by
  have he : Function.update ξ a t =
      fun b => ξ b + if b = a then t - ξ a else 0 := by
    funext b
    by_cases hb : b = a <;> simp [hb]
  rw [he]
  unfold matrixObservation
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Replacing one amplitude has exactly its expected bilinear effect. -/
theorem matrixObservation_row_update (A : κ → ι → ℝ) (ξ : ι → ℝ)
    (a : ι) (t : ℝ) (i : κ) :
    (∑ b, ξ b * Function.update (A i) a t b) = matrixObservation A ξ i + ξ a * (t - A i a) := by
  have h := matrixObservation_update (fun _ : Unit => ξ) (A i) a t ()
  simpa only [matrixObservation, mul_comm] using h

end
end CSSHilbert.FiniteTentFields
