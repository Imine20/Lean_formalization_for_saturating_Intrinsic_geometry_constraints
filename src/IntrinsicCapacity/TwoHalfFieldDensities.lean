import IntrinsicCapacity.TwoHalfKernelFubini
import IntrinsicCapacity.MetricDensityExchange

/-!
# Two genuine independent halves of the finite field

The one-half density is nonnegative, measurable, integrable, and has mass one.
Its mixed differences are integrable.  The two-half compact observation
function is then identified exactly with its density convolution.
-/

namespace CSSHilbert.FiniteTentFields

open MeasureTheory
open CSSHilbert.CompactTentKernel
open scoped BigOperators
noncomputable section
variable {ι : Type*} [Fintype ι] {p q : ℕ}

theorem vectorMatrixDensity_function (A : Fin q → ι → ℝ) (s : Fin q → ℝ) :
    vectorMatrixDensity (p := p) A s =
      averageTranslate (matrixRemainderLaw A) (blockBoxDensity s) :=
  funext (vectorMatrixDensity_eq_average A s)

theorem vectorMatrixDensity_measurable (A : Fin q → ι → ℝ) (s : Fin q → ℝ) :
    Measurable (vectorMatrixDensity (p := p) A s) := by
  rw [vectorMatrixDensity_function]
  exact averageTranslate_measurable _ _ (blockBoxDensity_measurable s)

theorem vectorMatrixDensity_nonneg (A : Fin q → ι → ℝ) (s : Fin q → ℝ)
    (hs : ∀ i, 0 < s i) (y : Fin q → Fin p → ℝ) : 0 ≤ vectorMatrixDensity A s y := by
  rw [vectorMatrixDensity_eq_average]
  exact averageTranslate_nonneg _ _ (blockBoxDensity_nonneg s hs) y

theorem vectorMatrixDensity_integrable (A : Fin q → ι → ℝ) (s : Fin q → ℝ)
    (hs : ∀ i, 0 < s i) : Integrable (vectorMatrixDensity (p := p) A s) := by
  rw [vectorMatrixDensity_function]
  exact averageTranslate_integrable volume _ _ (blockBoxDensity_integrable s hs) (blockBoxDensity_measurable s)

theorem integral_vectorMatrixDensity (A : Fin q → ι → ℝ) (s : Fin q → ℝ)
    (hs : ∀ i, 0 < s i) : (∫ y : Fin q → Fin p → ℝ, vectorMatrixDensity A s y) = 1 := by
  rw [vectorMatrixDensity_function]
  exact integral_average_blockBoxDensity _ s hs

theorem mixedDifference_vectorMatrixDensity_integrable (A : Fin q → ι → ℝ) (s : Fin q → ℝ)
    (hs : ∀ i, 0 < s i) (h : Fin q → Fin p → ℝ) :
    Integrable (mixedDifference q h (vectorMatrixDensity A s)) := by
  rw [vectorMatrixDensity_function]
  have he : mixedDifference q h (averageTranslate (matrixRemainderLaw A) (blockBoxDensity s)) =
      averageTranslate (matrixRemainderLaw A) (mixedDifference q h (blockBoxDensity s)) :=
    funext (mixedDifference_average_blockBox _ s hs h)
  rw [he]
  exact averageTranslate_integrable volume _ _
    (mixedDifference_blockBox_integrable s hs h) (mixedDifference_blockBox_measurable s h)

variable {V : Type*} [Fintype V] [MetricSpace V]

/-- Literal compact observation expectation under two independent copies of the
constructed finite field coefficients. -/
def twoHalfJointKernel (p q J : ℕ) (α ε : ℝ) (x : Fin q → V) (y : Fin q → Fin p → ℝ) : ℝ :=
  ∫ ξ : (Fin p → CoefficientIndex J V → ℝ) × (Fin p → CoefficientIndex J V → ℝ),
    ∏ i, compactKernel ε
      (fun k => vectorField p J α ξ.1 (x i) k + vectorField p J α ξ.2 (x i) k) (y i)
    ∂(vectorCoefficientLaw p J V).prod (vectorCoefficientLaw p J V)

theorem twoHalfJointKernel_eq_convolution (p q J : ℕ) (α ε : ℝ) (hε : 0 < ε)
    (x : Fin q → V) (y : Fin q → Fin p → ℝ) :
    twoHalfJointKernel p q J α ε x y =
      densityConvolution (fieldJointDensity p q J α ε x) (fieldJointDensity p q J α ε x) y := by
  let R : (Fin p → CoefficientIndex J V → ℝ) → Fin q → Fin p → ℝ :=
    fun ξ i k => vectorField p J α ξ (x i) k
  have hm : Measurable R :=
    (matrixVectorRemainder_continuous (fun i => coefficientAmplitude J α (x i))).measurable
  exact (convolution_kernelExpectation (vectorCoefficientLaw p J V) R hm ε hε y).symm

theorem twoHalfJointKernel_function (p q J : ℕ) (α ε : ℝ) (hε : 0 < ε) (x : Fin q → V) :
    twoHalfJointKernel p q J α ε x =
      densityConvolution (fieldJointDensity p q J α ε x) (fieldJointDensity p q J α ε x) :=
  funext (twoHalfJointKernel_eq_convolution p q J α ε hε x)

end
end CSSHilbert.FiniteTentFields
