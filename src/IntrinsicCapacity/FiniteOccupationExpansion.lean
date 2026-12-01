import IntrinsicCapacity.MixedDifferenceIntegration
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Exact finite occupation moment expansions

These are algebraic identities for a finite empirical average on a genuine
probability space.  The even increment moment expands into the actual tuple
mixed differences, with all exchanges of expectation and finite sums justified
by integrability of the tuple observations.
-/

namespace CSSHilbert.CompactTentKernel

open MeasureTheory
open scoped BigOperators
noncomputable section
variable {Ω E : Type*} [MeasurableSpace Ω] [Sub E] {n q : ℕ}

def empiricalAverage (f : Ω → Fin n → E → ℝ) (ω : Ω) (y : E) : ℝ :=
  (∑ x, f ω x y) / (n : ℝ)

def tupleExpectation (μ : Measure Ω) (f : Ω → Fin n → E → ℝ)
    (v : Fin q → Fin n) (y : Fin q → E) : ℝ := ∫ ω, ∏ i, f ω (v i) (y i) ∂μ

theorem tuple_increment_integrable (μ : Measure Ω) (f : Ω → Fin n → E → ℝ)
    (v : Fin q → Fin n) (hf : ∀ u : Fin q → E, Integrable (fun ω => ∏ i, f ω (v i) (u i)) μ)
    (y h : E) : Integrable (fun ω => ∏ i, (f ω (v i) (y - h) - f ω (v i) y)) μ := by
  have hh := mixedDifference_integrable μ q (fun _ => h)
    (fun ω u => ∏ i, f ω (v i) (u i)) hf (fun _ => y)
  convert hh using 1
  funext ω
  exact (mixedDifference_product q (fun _ => h) (fun i => f ω (v i)) (fun _ => y)).symm

theorem mixedDifference_tupleExpectation (μ : Measure Ω) (f : Ω → Fin n → E → ℝ)
    (v : Fin q → Fin n) (hf : ∀ u : Fin q → E, Integrable (fun ω => ∏ i, f ω (v i) (u i)) μ)
    (y h : E) :
    mixedDifference q (fun _ => h) (tupleExpectation μ f v) (fun _ => y) =
      ∫ ω, ∏ i, (f ω (v i) (y - h) - f ω (v i) y) ∂μ := by
  unfold tupleExpectation
  rw [mixedDifference_integral μ q (fun _ => h) (fun ω u => ∏ i, f ω (v i) (u i)) hf]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun ω =>
    mixedDifference_product q (fun _ => h) (fun i => f ω (v i)) (fun _ => y))

/-- Literal tuple expansion of the finite average's even increment moment. -/
theorem integral_empirical_increment_even_pow (μ : Measure Ω) (f : Ω → Fin n → E → ℝ)
    (hq : Even q) (hf : ∀ (v : Fin q → Fin n) (u : Fin q → E),
      Integrable (fun ω => ∏ i, f ω (v i) (u i)) μ) (y h : E) :
    (∫ ω, |empiricalAverage f ω (y - h) - empiricalAverage f ω y| ^ q ∂μ) =
      (∑ v : Fin q → Fin n,
        mixedDifference q (fun _ => h) (tupleExpectation μ f v) (fun _ => y)) / (n : ℝ) ^ q := by
  have he (ω : Ω) : |empiricalAverage f ω (y - h) - empiricalAverage f ω y| ^ q =
      (∑ v : Fin q → Fin n, ∏ i, (f ω (v i) (y - h) - f ω (v i) y)) / (n : ℝ) ^ q := by
    rw [hq.pow_abs]
    unfold empiricalAverage
    rw [← sub_div, ← Finset.sum_sub_distrib, div_pow, Fintype.sum_pow]
  simp_rw [he]
  rw [integral_div, integral_finsetSum Finset.univ
    (fun v _ => tuple_increment_integrable μ f v (hf v) y h)]
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  exact (mixedDifference_tupleExpectation μ f v (hf v) y h).symm

/-- Point moments have the analogous exact finite tuple expansion. -/
theorem integral_empirical_pow (μ : Measure Ω) (f : Ω → Fin n → E → ℝ) (y : E)
    (hf : ∀ (v : Fin q → Fin n), Integrable (fun ω => ∏ i, f ω (v i) y) μ) :
    (∫ ω, empiricalAverage f ω y ^ q ∂μ) =
      (∑ v : Fin q → Fin n, tupleExpectation μ f v (fun _ => y)) / (n : ℝ) ^ q := by
  simp only [empiricalAverage, div_pow, Fintype.sum_pow]
  rw [integral_div, integral_finsetSum Finset.univ (fun v _ => hf v)]
  rfl

end
end CSSHilbert.CompactTentKernel
