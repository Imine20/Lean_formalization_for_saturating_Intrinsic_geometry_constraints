import IntrinsicCapacity.SimultaneousDensityExchange
import IntrinsicCapacity.AveragedBoxMixedDifference

/-!
# Actual vector observation densities as averaged product boxes

Independent target columns are constructed with finite product measure.  The
scalar exchange theorem lifts by Fubini, and the transformed linear matrix
pushes this concrete coefficient law to an actual remainder law.  Consequently
the averaged-box mixed-difference estimate applies to the original density.
-/

namespace CSSHilbert.FiniteTentFields

open MeasureTheory
open CSSHilbert.CompactTentKernel
open scoped BigOperators Classical
noncomputable section
variable {ι : Type*} [Fintype ι] {p q : ℕ}

def matrixCoefficientLaw (p : ℕ) (ι : Type*) [Fintype ι] : Measure (Fin p → ι → ℝ) :=
  Measure.pi (fun _ : Fin p => coefficientLaw ι)

instance matrixCoefficientLaw_probability : IsProbabilityMeasure (matrixCoefficientLaw p ι) := by
  unfold matrixCoefficientLaw
  infer_instance

def matrixVectorRemainder (A : Fin q → ι → ℝ) (ξ : Fin p → ι → ℝ)
    (i : Fin q) (k : Fin p) : ℝ := matrixObservation A (ξ k) i

theorem matrixVectorRemainder_continuous (A : Fin q → ι → ℝ) :
    Continuous (matrixVectorRemainder (p := p) A) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro k
  exact (matrixObservation_continuous A i).comp (continuous_apply k)

def vectorMatrixDensity (A : Fin q → ι → ℝ) (s : Fin q → ℝ)
    (y : Fin q → Fin p → ℝ) : ℝ :=
  ∫ ξ, blockBoxDensity s (y - matrixVectorRemainder A ξ) ∂matrixCoefficientLaw p ι

theorem vectorMatrixDensity_eq_columns (A : Fin q → ι → ℝ) (s : Fin q → ℝ)
    (y : Fin q → Fin p → ℝ) :
    vectorMatrixDensity A s y =
      ∏ k, ∫ ξ, matrixBoxProduct A s (fun i => y i k) ξ ∂coefficientLaw ι := by
  have he : (fun ξ : Fin p → ι → ℝ => blockBoxDensity s (y - matrixVectorRemainder A ξ)) =
      (fun ξ => ∏ k, matrixBoxProduct A s (fun i => y i k) (ξ k)) := by
    funext ξ
    unfold blockBoxDensity boxProduct matrixBoxProduct matrixVectorRemainder
    simp only [Pi.sub_apply]
    rw [Finset.prod_comm]
  unfold vectorMatrixDensity matrixCoefficientLaw
  rw [he]
  exact integral_fintype_prod_eq_prod _

theorem vectorMatrixDensity_exchange_finset (S : Finset (Fin q))
    (A : Fin q → ι → ℝ) (s : Fin q → ℝ) (a : Fin q → ι) (hs : ∀ i, 0 < s i)
    (hA : ∀ i ∈ S, 0 < A i (a i))
    (hzero : ∀ i ∈ S, ∀ j, j ≠ i → A j (a i) = 0)
    (y : Fin q → Fin p → ℝ) :
    vectorMatrixDensity A s y =
      vectorMatrixDensity (exchangedMatrix S A s a) (exchangedWidths S A s a) y := by
  rw [vectorMatrixDensity_eq_columns, vectorMatrixDensity_eq_columns]
  apply Finset.prod_congr rfl
  intro k _
  exact matrixBoxProduct_exchange_finset S A s a hs hA hzero (fun i => y i k)

def matrixRemainderLaw (A : Fin q → ι → ℝ) : Measure (Fin q → Fin p → ℝ) :=
  (matrixCoefficientLaw p ι).map (matrixVectorRemainder A)

instance matrixRemainderLaw_probability (A : Fin q → ι → ℝ) :
    IsProbabilityMeasure (matrixRemainderLaw (p := p) A) := by
  unfold matrixRemainderLaw
  infer_instance

theorem vectorMatrixDensity_eq_average (A : Fin q → ι → ℝ) (s : Fin q → ℝ)
    (y : Fin q → Fin p → ℝ) :
    vectorMatrixDensity A s y = averageTranslate (matrixRemainderLaw A) (blockBoxDensity s) y := by
  unfold vectorMatrixDensity averageTranslate matrixRemainderLaw
  symm
  exact integral_map (matrixVectorRemainder_continuous A).measurable.aemeasurable
    ((blockBoxDensity_measurable s).comp (measurable_const.sub measurable_id)).aestronglyMeasurable

/-- The original finite matrix density has the mixed bound from its actually
exchanged widths; the remainder law is explicitly the image of its coefficients. -/
theorem integral_abs_mixedDifference_vectorMatrixDensity (S : Finset (Fin q))
    (A : Fin q → ι → ℝ) (s : Fin q → ℝ) (a : Fin q → ι) (hs : ∀ i, 0 < s i)
    (hA : ∀ i ∈ S, 0 < A i (a i))
    (hzero : ∀ i ∈ S, ∀ j, j ≠ i → A j (a i) = 0)
    (hp : 1 ≤ p) (h : Fin q → Fin p → ℝ) (D : Fin q → ℝ)
    (hD0 : ∀ i, 0 ≤ D i) (hD : ∀ i j, |h i j| ≤ D i)
    (γ : ℝ) (hγ : 0 < γ) (hγone : γ ≤ 1) :
    (∫ y : Fin q → Fin p → ℝ, |mixedDifference q h (vectorMatrixDensity A s) y|) ≤
      ∏ i, 2 * (p : ℝ) * (D i / exchangedWidths S A s a i) ^ γ := by
  have he : vectorMatrixDensity (p := p) A s =
      averageTranslate (matrixRemainderLaw (exchangedMatrix S A s a))
        (blockBoxDensity (exchangedWidths S A s a)) := by
    funext y
    rw [vectorMatrixDensity_exchange_finset S A s a hs hA hzero,
      vectorMatrixDensity_eq_average]
  rw [he]
  exact integral_abs_mixedDifference_average_boxes _ hp _
    (exchangedWidths_pos S A s a hs hA) h D hD0 hD γ hγ hγone

end
end CSSHilbert.FiniteTentFields
