import IntrinsicCapacity.FiniteOccupationExpansion
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Selecting an actual sample from a finite moment budget

A normalized sum of actual q-th powers has expectation below one.  On any
specified almost-sure event, there is therefore a sample where every finite
test lies below its prescribed threshold.  This supplies finite chaining with
an actual coefficient sample, without an occupation-existence assumption.
-/

namespace CSSHilbert.FiniteMomentSelection

open MeasureTheory
open scoped BigOperators
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω]

theorem exists_on_ae_lt_of_integral_lt (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Ω → Prop) (hP : ∀ᵐ ω ∂μ, P ω) (f : Ω → ℝ) (hf : Integrable f μ)
    (c : ℝ) (hmean : (∫ ω, f ω ∂μ) < c) : ∃ ω, P ω ∧ f ω < c := by
  by_contra h
  have hge : ∀ ω, P ω → c ≤ f ω := by
    intro ω hω
    by_contra! hfω
    exact h ⟨ω, hω, hfω⟩
  have hi := integral_mono_ae (integrable_const c) hf (hP.mono hge)
  have hc : (∫ _ω : Ω, c ∂μ) = c := by simp [measureReal_def]
  rw [hc] at hi
  linarith

/-- Exact finite probabilistic selection; the budget uses the true integrals. -/
theorem exists_sample_of_finite_moment_budget {ι : Type*} [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Ω → Prop) (hP : ∀ᵐ ω ∂μ, P ω)
    (f : ι → Ω → ℝ) (t : ι → ℝ) (ht : ∀ i, 0 < t i) (q : ℕ)
    (hf : ∀ i, Integrable (fun ω => |f i ω| ^ q) μ)
    (hbudget : (∑ i, (∫ ω, |f i ω| ^ q ∂μ) / (t i) ^ q) < 1) :
    ∃ ω, P ω ∧ ∀ i, |f i ω| ≤ t i := by
  let B : Ω → ℝ := fun ω => ∑ i, |f i ω| ^ q / (t i) ^ q
  have hBi : Integrable B μ := integrable_finsetSum Finset.univ (fun i _ => (hf i).div_const _)
  have hBmean : (∫ ω, B ω ∂μ) < 1 := by
    unfold B
    rw [integral_finsetSum Finset.univ (fun i _ => (hf i).div_const _)]
    simpa only [integral_div] using hbudget
  obtain ⟨ω, hPω, hBω⟩ := exists_on_ae_lt_of_integral_lt μ P hP B hBi 1 hBmean
  refine ⟨ω, hPω, ?_⟩
  intro i
  have hsingle : |f i ω| ^ q / (t i) ^ q ≤ B ω := by
    change |f i ω| ^ q / (t i) ^ q ≤ ∑ j, |f j ω| ^ q / (t j) ^ q
    exact Finset.single_le_sum
      (fun j _ => div_nonneg (pow_nonneg (abs_nonneg (f j ω)) q) (pow_nonneg (ht j).le q))
      (Finset.mem_univ i)
  have hpow : |f i ω| ^ q < (t i) ^ q := by
    have hh := (div_lt_iff₀ (pow_pos (ht i) q)).mp (hsingle.trans_lt hBω)
    simpa only [one_mul] using hh
  by_contra! hlarge
  have hmono := pow_le_pow_left₀ (ht i).le hlarge.le q
  linarith

end
end CSSHilbert.FiniteMomentSelection
