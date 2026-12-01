import IntrinsicCapacity.MetricObservationDensity
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Real integrable densities of the actual finite field

The nonnegative observation density is bounded on the concrete coefficient
probability space.  Thus the already proved lower-integral estimate transfers
to the ordinary real integral, with no assumption of integrability.
-/

namespace CSSHilbert.FiniteTentFields

open MeasureTheory
open CSSHilbert.CompactTentKernel
open scoped BigOperators ENNReal Classical
noncomputable section
variable {V : Type*} [Fintype V] [MetricSpace V]

def realObservationProduct {ι : Type*} (I : Finset ι) (J : ℕ) (α ε : ℝ)
    (x : ι → V) (y : ι → ℝ) (ξ : CoefficientIndex J V → ℝ) : ℝ :=
  ∏ i ∈ I, scaledBox ε (y i - linearField J α ξ (x i))

theorem realObservationProduct_nonneg {ι : Type*} (I : Finset ι) (J : ℕ)
    (α ε : ℝ) (hε : 0 < ε) (x : ι → V) (y : ι → ℝ)
    (ξ : CoefficientIndex J V → ℝ) : 0 ≤ realObservationProduct I J α ε x y ξ :=
  Finset.prod_nonneg (fun i _ => scaledBox_nonneg ε hε _)

theorem realObservationProduct_le {ι : Type*} (I : Finset ι) (J : ℕ)
    (α ε : ℝ) (hε : 0 < ε) (x : ι → V) (y : ι → ℝ)
    (ξ : CoefficientIndex J V → ℝ) : realObservationProduct I J α ε x y ξ ≤ (1 / ε) ^ I.card := by
  calc
    _ ≤ ∏ _i ∈ I, (1 / ε) := Finset.prod_le_prod₀
      (fun i _ => scaledBox_nonneg ε hε _) (fun i _ => scaledBox_le ε hε _)
    _ = _ := by rw [Finset.prod_const]

theorem realObservationProduct_measurable {ι : Type*} (I : Finset ι) (J : ℕ)
    (α ε : ℝ) (x : ι → V) (y : ι → ℝ) : Measurable (realObservationProduct I J α ε x y) := by
  unfold realObservationProduct
  exact Finset.measurable_prod I (fun i _ =>
    (scaledBox_measurable ε).comp (measurable_const.sub (linearField_continuous J α (x i)).measurable))

theorem realObservationProduct_integrable {ι : Type*} (I : Finset ι) (J : ℕ)
    (α ε : ℝ) (hε : 0 < ε) (x : ι → V) (y : ι → ℝ) :
    Integrable (realObservationProduct I J α ε x y) (coefficientLaw (CoefficientIndex J V)) := by
  apply Integrable.of_bound (realObservationProduct_measurable I J α ε x y).aestronglyMeasurable
    ((1 / ε) ^ I.card)
  exact Filter.Eventually.of_forall (fun ξ => by
    rw [Real.norm_eq_abs, abs_of_nonneg (realObservationProduct_nonneg I J α ε hε x y ξ)]
    exact realObservationProduct_le I J α ε hε x y ξ)

theorem observationProduct_eq_ofReal {ι : Type*} (I : Finset ι) (J : ℕ)
    (α ε : ℝ) (hε : 0 < ε) (x : ι → V) (y : ι → ℝ)
    (ξ : CoefficientIndex J V → ℝ) :
    observationProduct I J α ε x y ξ = ENNReal.ofReal (realObservationProduct I J α ε x y ξ) := by
  exact (ENNReal.ofReal_prod_of_nonneg (fun i _ => scaledBox_nonneg ε hε _)).symm

/-- Conversion applies to every tuple, including repeated observation points. -/
theorem realObservation_density_of_metric_separation (q J : ℕ) (α ε ℓ : ℝ)
    (hα : 0 < α) (hε : 0 < ε) (hℓ : 0 < ℓ)
    (hfine : dyadicRadius J ≤ ℓ / 8)
    (x : Fin q → V) (y δ : Fin q → ℝ)
    (hδ0 : ∀ i, 0 ≤ δ i) (hδone : ∀ i, δ i ≤ 1)
    (hresolved : ∀ i, δ i = 0 ∨ ℓ ≤ δ i)
    (hseparation : ∀ i j : Fin q, j < i → δ i ≤ dist (x i) (x j)) :
    (∫ ξ, realObservationProduct Finset.univ J α ε x y ξ
      ∂coefficientLaw (CoefficientIndex J V)) ≤
      ∏ i, (2 * (8 : ℝ) ^ α) / max ε (δ i ^ α) := by
  have hC : ∀ i : Fin q, 0 ≤ (2 * (8 : ℝ) ^ α) / max ε (δ i ^ α) := by
    intro i
    exact div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num) α))
      (hε.le.trans (le_max_left _ _))
  apply (ENNReal.ofReal_le_ofReal_iff (Finset.prod_nonneg (fun i _ => hC i))).mp
  rw [ofReal_integral_eq_lintegral_ofReal
    (realObservationProduct_integrable Finset.univ J α ε hε x y)
    (Filter.Eventually.of_forall (realObservationProduct_nonneg Finset.univ J α ε hε x y))]
  simp_rw [← observationProduct_eq_ofReal _ J α ε hε x y]
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => hC i)]
  exact observation_density_of_metric_separation q J α ε ℓ hα hε hℓ hfine
    x y δ hδ0 hδone hresolved hseparation

end
end CSSHilbert.FiniteTentFields
