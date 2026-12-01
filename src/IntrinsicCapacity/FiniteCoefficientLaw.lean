import IntrinsicCapacity.FiniteFieldIsolation
import IntrinsicCapacity.UniformBoxKernel
import Mathlib.Probability.Independence.Basic

/-!
# The actual finite independent coefficient probability space

Each coefficient is uniform on the centered interval of length one.  Product
measure constructs independence, and the deterministic field estimates are
proved almost surely for this concrete law.
-/

namespace CSSHilbert.FiniteTentFields

open MeasureTheory ProbabilityTheory Set Filter
open CSSHilbert.CompactTentKernel
open scoped BigOperators
noncomputable section

/-- Uniform probability on the actual unit interval centered at zero. -/
def unitBoxLaw : Measure ℝ := volume.restrict (Icc (-1 / 2 : ℝ) (1 / 2))

instance unitBoxLaw_probability : IsProbabilityMeasure unitBoxLaw where
  measure_univ := by norm_num [unitBoxLaw, Real.volume_Icc]

def coefficientLaw (ι : Type*) [Fintype ι] : Measure (ι → ℝ) := Measure.pi (fun _ : ι => unitBoxLaw)

instance coefficientLaw_probability (ι : Type*) [Fintype ι] : IsProbabilityMeasure (coefficientLaw ι) := by
  unfold coefficientLaw
  infer_instance

/-- Independence is supplied by product measure, not imposed as a certificate. -/
theorem coefficient_independent (ι : Type*) [Fintype ι] :
    iIndepFun (fun i (ξ : ι → ℝ) => ξ i) (coefficientLaw ι) := by
  exact iIndepFun_pi (X := fun _ : ι => id) (fun _ => measurable_id.aemeasurable)

theorem unitBoxLaw_ae_bound : ∀ᵐ t : ℝ ∂unitBoxLaw, |t| ≤ 1 / 2 := by
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with t ht
  exact abs_le.mpr (by simpa only [mem_Icc, neg_div] using ht)

theorem coefficient_ae_bound (ι : Type*) [Fintype ι] :
    ∀ᵐ ξ : ι → ℝ ∂coefficientLaw ι, ∀ i, |ξ i| ≤ 1 / 2 := by
  change ∀ᵐ ξ : ι → ℝ ∂Measure.pi (fun _ : ι => unitBoxLaw), ∀ i, |ξ i| ≤ 1 / 2
  exact eventually_all.2 (fun i =>
    (Measure.tendsto_eval_ae_ae (μ := fun _ : ι => unitBoxLaw) (i := i)).eventually unitBoxLaw_ae_bound)

variable {V : Type*} [Fintype V] [MetricSpace V]

/-- For a fixed sample, the actual finite field is a continuous function of all
of its finitely many independent coordinates. -/
theorem linearField_continuous (J : ℕ) (α : ℝ) (x : V) :
    Continuous (fun ξ : CoefficientIndex J V → ℝ => linearField J α ξ x) := by
  unfold linearField
  fun_prop

/-- The concrete coefficient law satisfies the deterministic range and
Lipschitz estimates almost surely, simultaneously at every sample. -/
theorem linearField_ae_bounds (J : ℕ) (α M : ℝ) (hα : 1 < α) (hM : 0 ≤ M)
    (hoverlap : ∀ j : Fin (J + 1), ∀ x : V,
      ((activeCenters (dyadicNet j.val) (dyadicRadius j.val) x).card : ℝ) ≤ M) :
    ∀ᵐ ξ : CoefficientIndex J V → ℝ ∂coefficientLaw (CoefficientIndex J V),
      (∀ x, |linearField J α ξ x| ≤ M / (1 - decayRatio α)) ∧
      ∀ x y, |linearField J α ξ x - linearField J α ξ y| ≤
        (2 * M / (1 - decayRatio α)) * dist x y := by
  filter_upwards [coefficient_ae_bound (CoefficientIndex J V)] with ξ hξ
  have hξ' : ∀ j z, |ξ (j, z)| ≤ 1 := by intro j z; linarith [hξ (j, z)]
  constructor
  · intro x
    rw [linearField_eq_halfField]
    exact halfField_abs_le J α M hα hM _ hξ' hoverlap x
  · intro x y
    rw [linearField_eq_halfField, linearField_eq_halfField]
    exact halfField_lipschitz J α M hα hM _ hξ' hoverlap x y

end
end CSSHilbert.FiniteTentFields
