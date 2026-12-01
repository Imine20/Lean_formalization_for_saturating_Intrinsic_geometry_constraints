import IntrinsicCapacity.RealObservationDensity
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Genuine vector-valued field observation densities

The target coordinates use independent copies of the constructed scalar field.
Fubini identifies their actual joint smoothed density with the product of scalar
densities and supplies the dimension-p bound.  No Gaussian or density oracle is
assumed.
-/

namespace CSSHilbert.FiniteTentFields

open MeasureTheory
open CSSHilbert.CompactTentKernel
open scoped BigOperators ENNReal Classical
noncomputable section
variable {V : Type*} [Fintype V] [MetricSpace V]

def vectorCoefficientLaw (p J : ℕ) (V : Type*) [Fintype V] :
    Measure (Fin p → CoefficientIndex J V → ℝ) :=
  Measure.pi (fun _ : Fin p => coefficientLaw (CoefficientIndex J V))

instance vectorCoefficientLaw_probability (p J : ℕ) :
    IsProbabilityMeasure (vectorCoefficientLaw p J V) := by
  unfold vectorCoefficientLaw
  infer_instance

def vectorField (p J : ℕ) (α : ℝ) (ξ : Fin p → CoefficientIndex J V → ℝ)
    (x : V) (k : Fin p) : ℝ := linearField J α (ξ k) x

/-- The factors are grouped by observations, rather than by independent columns. -/
def vectorObservationProduct (p q J : ℕ) (α ε : ℝ) (x : Fin q → V)
    (y : Fin q → Fin p → ℝ) (ξ : Fin p → CoefficientIndex J V → ℝ) : ℝ :=
  ∏ i, ∏ k, scaledBox ε (y i k - vectorField p J α ξ (x i) k)

theorem vectorObservationProduct_nonneg (p q J : ℕ) (α ε : ℝ) (hε : 0 < ε)
    (x : Fin q → V) (y : Fin q → Fin p → ℝ) (ξ : Fin p → CoefficientIndex J V → ℝ) :
    0 ≤ vectorObservationProduct p q J α ε x y ξ := by
  exact Finset.prod_nonneg (fun i _ => Finset.prod_nonneg (fun k _ => scaledBox_nonneg ε hε _))

theorem vectorObservationProduct_eq_columns (p q J : ℕ) (α ε : ℝ)
    (x : Fin q → V) (y : Fin q → Fin p → ℝ) (ξ : Fin p → CoefficientIndex J V → ℝ) :
    vectorObservationProduct p q J α ε x y ξ =
      ∏ k, realObservationProduct Finset.univ J α ε x (fun i => y i k) (ξ k) := by
  unfold vectorObservationProduct realObservationProduct vectorField
  rw [Finset.prod_comm]

theorem vectorObservationProduct_integrable (p q J : ℕ) (α ε : ℝ) (hε : 0 < ε)
    (x : Fin q → V) (y : Fin q → Fin p → ℝ) :
    Integrable (vectorObservationProduct p q J α ε x y) (vectorCoefficientLaw p J V) := by
  have he : vectorObservationProduct p q J α ε x y =
      fun ξ => ∏ k, realObservationProduct Finset.univ J α ε x (fun i => y i k) (ξ k) :=
    funext (vectorObservationProduct_eq_columns p q J α ε x y)
  rw [he]
  exact Integrable.fintype_prod (fun k =>
    realObservationProduct_integrable Finset.univ J α ε hε x (fun i => y i k))

theorem integral_vectorObservationProduct (p q J : ℕ) (α ε : ℝ)
    (x : Fin q → V) (y : Fin q → Fin p → ℝ) :
    (∫ ξ, vectorObservationProduct p q J α ε x y ξ ∂vectorCoefficientLaw p J V) =
      ∏ k, ∫ ξ, realObservationProduct Finset.univ J α ε x (fun i => y i k) ξ
        ∂coefficientLaw (CoefficientIndex J V) := by
  simp_rw [vectorObservationProduct_eq_columns]
  exact integral_fintype_prod_eq_prod _

/-- The p-dimensional density estimate follows from actual independence. -/
theorem vectorObservation_density_of_metric_separation (p q J : ℕ) (α ε ℓ : ℝ)
    (hα : 0 < α) (hε : 0 < ε) (hℓ : 0 < ℓ)
    (hfine : dyadicRadius J ≤ ℓ / 8)
    (x : Fin q → V) (y : Fin q → Fin p → ℝ) (δ : Fin q → ℝ)
    (hδ0 : ∀ i, 0 ≤ δ i) (hδone : ∀ i, δ i ≤ 1)
    (hresolved : ∀ i, δ i = 0 ∨ ℓ ≤ δ i)
    (hseparation : ∀ i j : Fin q, j < i → δ i ≤ dist (x i) (x j)) :
    (∫ ξ, vectorObservationProduct p q J α ε x y ξ ∂vectorCoefficientLaw p J V) ≤
      ∏ i, ((2 * (8 : ℝ) ^ α) / max ε (δ i ^ α)) ^ p := by
  rw [integral_vectorObservationProduct]
  calc
    _ ≤ ∏ _k : Fin p, ∏ i, (2 * (8 : ℝ) ^ α) / max ε (δ i ^ α) :=
      Finset.prod_le_prod₀
        (fun k _ => integral_nonneg (realObservationProduct_nonneg Finset.univ J α ε hε x (fun i => y i k)))
        (fun k _ => realObservation_density_of_metric_separation q J α ε ℓ hα hε hℓ hfine
          x (fun i => y i k) δ hδ0 hδone hresolved hseparation)
    _ = _ := by rw [Finset.prod_comm]; simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end
end CSSHilbert.FiniteTentFields
