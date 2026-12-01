import IntrinsicCapacity.IsolatedDensityExchange

/-!
# Finite simultaneous exchange of actual isolated slots

The final amplitudes and widths are explicit functions.  A finite induction
uses the exact single-slot exchange.  Positivity and off-diagonal zeros prove
that no earlier exchange damages a later isolated slot, including when only a
subset of observation rows has a useful field coefficient.
-/

namespace CSSHilbert.FiniteTentFields

open MeasureTheory
open scoped BigOperators Classical
noncomputable section
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def exchangedWidths (S : Finset κ) (A : κ → ι → ℝ) (s : κ → ℝ) (a : κ → ι) (i : κ) : ℝ :=
  if i ∈ S then A i (a i) else s i

def exchangedMatrix (S : Finset κ) (A : κ → ι → ℝ) (s : κ → ℝ) (a : κ → ι) (i : κ) : ι → ℝ :=
  if i ∈ S then Function.update (A i) (a i) (s i) else A i

theorem exchangedWidths_pos (S : Finset κ) (A : κ → ι → ℝ) (s : κ → ℝ) (a : κ → ι)
    (hs : ∀ i, 0 < s i) (hA : ∀ i ∈ S, 0 < A i (a i)) :
    ∀ i, 0 < exchangedWidths S A s a i := by
  intro i
  by_cases hi : i ∈ S
  · simpa only [exchangedWidths, hi, ite_true] using hA i hi
  · simpa only [exchangedWidths, hi, ite_false] using hs i

theorem exchangedMatrix_insert (S : Finset κ) (A : κ → ι → ℝ) (s : κ → ℝ) (a : κ → ι)
    (k : κ) (hk : k ∉ S) :
    exchangedMatrix (insert k S) A s a =
      exchangeAmplitude (exchangedMatrix S A s a) (exchangedWidths S A s a) k (a k) := by
  funext i
  by_cases hi : i = k
  · subst i
    simp [exchangedMatrix, exchangedWidths, exchangeAmplitude, hk]
  · simp [exchangedMatrix, exchangeAmplitude, hi]

theorem exchangedWidths_insert (S : Finset κ) (A : κ → ι → ℝ) (s : κ → ℝ) (a : κ → ι)
    (k : κ) (hk : k ∉ S) :
    exchangedWidths (insert k S) A s a =
      Function.update (exchangedWidths S A s a) k ((exchangedMatrix S A s a) k (a k)) := by
  funext i
  by_cases hi : i = k
  · subst i
    simp [exchangedMatrix, exchangedWidths, hk]
  · simp [exchangedWidths, hi]

/-- Previously exchanged rows still have zero in a later isolated column. -/
theorem exchangedMatrix_zero (S : Finset κ) (A : κ → ι → ℝ) (s : κ → ℝ) (a : κ → ι)
    (hA : ∀ i ∈ S, 0 < A i (a i)) (k : κ)
    (hzero : ∀ j, j ≠ k → A j (a k) = 0) :
    ∀ j, j ≠ k → exchangedMatrix S A s a j (a k) = 0 := by
  intro j hj
  by_cases hjS : j ∈ S
  · have hne : a k ≠ a j := by
      intro he
      have hz := hzero j hj
      rw [he] at hz
      linarith [hA j hjS]
    simp only [exchangedMatrix, hjS, ite_true, Function.update_of_ne hne, hzero j hj]
  · simp only [exchangedMatrix, hjS, ite_false, hzero j hj]

/-- All exchanges are exact full-density identities on the original product
coefficient probability space; no conditional factorization is postulated. -/
theorem matrixBoxProduct_exchange_finset (S : Finset κ) (A : κ → ι → ℝ) (s : κ → ℝ)
    (a : κ → ι) (hs : ∀ i, 0 < s i)
    (hA : ∀ i ∈ S, 0 < A i (a i))
    (hzero : ∀ i ∈ S, ∀ j, j ≠ i → A j (a i) = 0) (y : κ → ℝ) :
    (∫ ξ, matrixBoxProduct A s y ξ ∂coefficientLaw ι) =
      ∫ ξ, matrixBoxProduct (exchangedMatrix S A s a) (exchangedWidths S A s a) y ξ
        ∂coefficientLaw ι := by
  revert hA hzero
  induction S using Finset.induction_on with
  | empty =>
      intro _ _
      have hM : exchangedMatrix (∅ : Finset κ) A s a = A := by
        funext i
        simp [exchangedMatrix]
      have hW : exchangedWidths (∅ : Finset κ) A s a = s := by
        funext i
        simp [exchangedWidths]
      rw [hM, hW]
  | @insert k S hk ih =>
      intro hA hzero
      have hAS : ∀ i ∈ S, 0 < A i (a i) := fun i hi => hA i (Finset.mem_insert_of_mem hi)
      have hzS : ∀ i ∈ S, ∀ j, j ≠ i → A j (a i) = 0 :=
        fun i hi => hzero i (Finset.mem_insert_of_mem hi)
      have hAk : 0 < exchangedMatrix S A s a k (a k) := by
        simpa only [exchangedMatrix, hk, ite_false] using hA k (Finset.mem_insert_self _ _)
      rw [exchangedMatrix_insert S A s a k hk, exchangedWidths_insert S A s a k hk]
      exact (ih hAS hzS).trans
        (matrixBoxProduct_exchange (exchangedMatrix S A s a) (exchangedWidths S A s a) y
          (exchangedWidths_pos S A s a hs hAS) k (a k) hAk
          (exchangedMatrix_zero S A s a hAS k (hzero k (Finset.mem_insert_self _ _))))

end
end CSSHilbert.FiniteTentFields
