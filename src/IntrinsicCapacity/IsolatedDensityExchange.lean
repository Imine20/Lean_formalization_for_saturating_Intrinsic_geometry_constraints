import IntrinsicCapacity.LinearObservationMatrix

/-!
# Exchanging a genuine isolated coefficient with smoothing

A single positive coefficient slot is assumed only to have literal zero
amplitude at the other observations.  Exact conditional convolution symmetry
then replaces the smoothing width by that slot's amplitude and replaces the
slot amplitude by the old smoothing width.  The full expectation is unchanged
on the same concrete probability space.
-/

namespace CSSHilbert.FiniteTentFields

open MeasureTheory
open CSSHilbert.CompactTentKernel
open scoped BigOperators Classical
noncomputable section
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def exchangeAmplitude (A : κ → ι → ℝ) (s : κ → ℝ) (k : κ) (a : ι) : κ → ι → ℝ :=
  Function.update A k (Function.update (A k) a (s k))

theorem matrixObservation_exchange_at (A : κ → ι → ℝ) (s : κ → ℝ)
    (k : κ) (a : ι) (ξ : ι → ℝ) :
    matrixObservation (exchangeAmplitude A s k a) ξ k =
      matrixObservation A ξ k + ξ a * (s k - A k a) := by
  unfold matrixObservation exchangeAmplitude
  simp only [Function.update_self]
  exact matrixObservation_row_update A ξ a (s k) k

theorem matrixObservation_exchange_ne (A : κ → ι → ℝ) (s : κ → ℝ)
    (k : κ) (a : ι) (ξ : ι → ℝ) (j : κ) (hjk : j ≠ k) :
    matrixObservation (exchangeAmplitude A s k a) ξ j = matrixObservation A ξ j := by
  simp only [matrixObservation, exchangeAmplitude, Function.update_of_ne hjk]

/-- The conditional integral equality is proved pointwise in all other slots. -/
theorem matrixBoxProduct_exchange_coordinate (A : κ → ι → ℝ) (s y : κ → ℝ)
    (hs : ∀ i, 0 < s i) (k : κ) (a : ι) (hA : 0 < A k a)
    (hzero : ∀ j, j ≠ k → A j a = 0) (ξ : ι → ℝ) :
    (∫ t, matrixBoxProduct A s y (Function.update ξ a t) ∂unitBoxLaw) =
      ∫ t, matrixBoxProduct (exchangeAmplitude A s k a) (Function.update s k (A k a)) y
        (Function.update ξ a t) ∂unitBoxLaw := by
  let c : ℝ := y k - matrixObservation A ξ k + ξ a * A k a
  let f : κ → ℝ := fun j => scaledBox (s j) (y j - matrixObservation A ξ j)
  let R : ℝ := ∏ j ∈ Finset.univ \ {k}, f j
  have hold (t : ℝ) : matrixBoxProduct A s y (Function.update ξ a t) =
      scaledBox (s k) (c - A k a * t) * R := by
    have he : (fun j => scaledBox (s j) (y j - matrixObservation A (Function.update ξ a t) j)) =
        Function.update f k (scaledBox (s k) (c - A k a * t)) := by
      funext j
      by_cases hj : j = k
      · subst j
        rw [Function.update_self, matrixObservation_update]
        congr 1
        dsimp only [c]
        ring
      · rw [Function.update_of_ne hj, matrixObservation_update, hzero j hj]
        simp only [mul_zero, add_zero, f]
    change (∏ j, scaledBox (s j) (y j - matrixObservation A (Function.update ξ a t) j)) = _
    rw [he, Finset.prod_update_of_mem (Finset.mem_univ k)]
  have hnew (t : ℝ) :
      matrixBoxProduct (exchangeAmplitude A s k a) (Function.update s k (A k a)) y
        (Function.update ξ a t) = scaledBox (A k a) (c - s k * t) * R := by
    have he : (fun j => scaledBox (Function.update s k (A k a) j)
        (y j - matrixObservation (exchangeAmplitude A s k a) (Function.update ξ a t) j)) =
        Function.update f k (scaledBox (A k a) (c - s k * t)) := by
      funext j
      by_cases hj : j = k
      · subst j
        rw [Function.update_self, Function.update_self, matrixObservation_exchange_at,
          matrixObservation_update, Function.update_self]
        congr 1
        dsimp only [c]
        ring
      · rw [Function.update_of_ne hj, Function.update_of_ne hj,
          matrixObservation_exchange_ne A s k a _ j hj,
          matrixObservation_update, hzero j hj]
        simp only [mul_zero, add_zero, f]
    change (∏ j, scaledBox (Function.update s k (A k a) j)
      (y j - matrixObservation (exchangeAmplitude A s k a) (Function.update ξ a t) j)) = _
    rw [he, Finset.prod_update_of_mem (Finset.mem_univ k)]
  simp_rw [hold, hnew]
  rw [integral_mul_const, integral_mul_const, integral_uniform_box_swap (s k) (A k a) c (hs k) hA]

/-- One genuine isolated slot gives an exact full-density exchange. -/
theorem matrixBoxProduct_exchange (A : κ → ι → ℝ) (s y : κ → ℝ)
    (hs : ∀ i, 0 < s i) (k : κ) (a : ι) (hA : 0 < A k a)
    (hzero : ∀ j, j ≠ k → A j a = 0) :
    (∫ ξ, matrixBoxProduct A s y ξ ∂coefficientLaw ι) =
      ∫ ξ, matrixBoxProduct (exchangeAmplitude A s k a) (Function.update s k (A k a)) y ξ
        ∂coefficientLaw ι := by
  have hs' : ∀ i, 0 < Function.update s k (A k a) i := by
    intro i
    by_cases hi : i = k
    · subst i
      simpa only [Function.update_self] using hA
    · simpa only [Function.update_of_ne hi] using hs i
  apply integral_eq_of_coordinate_integrals a _ _
    (matrixBoxProduct_measurable A s y)
    (matrixBoxProduct_measurable (exchangeAmplitude A s k a) (Function.update s k (A k a)) y)
    (matrixBoxProduct_nonneg A s y hs)
    (matrixBoxProduct_nonneg _ _ y hs')
    (matrixBoxProduct_integrable A s y hs)
    (matrixBoxProduct_integrable _ _ y hs')
    (matrixBoxProduct_coordinate_integrable A s y hs a)
    (matrixBoxProduct_coordinate_integrable _ _ y hs' a)
  exact matrixBoxProduct_exchange_coordinate A s y hs k a hA hzero

end
end CSSHilbert.FiniteTentFields
