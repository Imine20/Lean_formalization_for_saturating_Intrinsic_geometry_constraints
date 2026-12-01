import GenericStabilizer.QuadraticFillingSummability
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Polynomial shell estimates for the improved projected commutator

The linear filling speed yields an exponential in graph distance. Polynomial
sphere counts give an explicit polynomial in the inverse locality loss. No
exp(1/loss) relaxation is made, since retaining this strength matters in the
subsequent SW iteration.
-/
namespace GenericStabilizer.ProjectedCommutatorShell
open QuadraticFillingSummability
open scoped BigOperators Classical
noncomputable section

/-- Explicit shell constant, polynomial in the inverse positive loss. -/
def shellBound (k : ℕ) (Cb v loss upper : ℝ) : ℝ :=
  Cb * Real.exp (upper * v) * ((k.factorial : ℝ) / (loss * v / 2) ^ k) *
    (1 + 1 / (loss * v / 2))

theorem shellBound_nonneg (k : ℕ) (Cb v loss upper : ℝ)
    (hCb : 0 ≤ Cb) (hv : 0 < v) (hloss : 0 < loss) :
    0 ≤ shellBound k Cb v loss upper := by
  unfold shellBound
  positivity

/-- A finite polynomial shell sum, without a cutoff-dependent constant. -/
theorem finite_shell_sum_le (S : Finset ℕ) (k : ℕ) (Cb v loss upper : ℝ)
    (hCb : 0 ≤ Cb) (hv : 0 < v) (hloss : 0 < loss) (hupper : loss ≤ upper) :
    (∑ r ∈ S, Cb * ((r : ℝ) + 1) ^ k * Real.exp (-loss * v * (r : ℝ))) ≤
      shellBound k Cb v loss upper := by
  have hs : 0 < loss * v / 2 := by positivity
  have he : Real.exp (loss * v) ≤ Real.exp (upper * v) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hupper hv.le)
  calc
    _ = Cb * Real.exp (loss * v) *
        ∑ r ∈ S, ((r : ℝ) + 1) ^ k * Real.exp (-2 * (loss * v / 2) * ((r : ℝ) + 1)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      have hexp : Real.exp (-loss * v * (r : ℝ)) =
          Real.exp (loss * v) * Real.exp (-2 * (loss * v / 2) * ((r : ℝ) + 1)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hexp]
      ring
    _ ≤ Cb * Real.exp (loss * v) *
        (((k.factorial : ℝ) / (loss * v / 2) ^ k) * (1 + 1 / (loss * v / 2))) :=
      mul_le_mul_of_nonneg_left (finite_polynomial_sum_bound S k _ hs) (by positivity)
    _ ≤ shellBound k Cb v loss upper := by
      unfold shellBound
      have hpoly : 0 ≤ ((k.factorial : ℝ) / (loss * v / 2) ^ k) *
          (1 + 1 / (loss * v / 2)) := by positivity
      calc
        _ ≤ (Cb * Real.exp (upper * v)) *
            (((k.factorial : ℝ) / (loss * v / 2) ^ k) * (1 + 1 / (loss * v / 2))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hCb) hpoly
        _ = _ := by ring

/-- Summing over actual finite vertices is reduced to the exact distance fibers. -/
theorem finite_distance_kernel_le {α : Type*} (W : Finset α) (dist : α → ℕ)
    (k : ℕ) (Cb v loss upper : ℝ)
    (hCb : 0 ≤ Cb) (hv : 0 < v) (hloss : 0 < loss) (hupper : loss ≤ upper)
    (hgrowth : ∀ r, ((W.filter (fun x => dist x = r)).card : ℝ) ≤
      Cb * ((r : ℝ) + 1) ^ k) :
    (∑ x ∈ W, Real.exp (-loss * v * (dist x : ℝ))) ≤ shellBound k Cb v loss upper := by
  have hpartition := Finset.sum_fiberwise_of_maps_to'
    (s := W) (t := W.image dist) (g := dist)
    (fun x hx => Finset.mem_image_of_mem dist hx)
    (fun r : ℕ => Real.exp (-loss * v * (r : ℝ)))
  calc
    _ = ∑ r ∈ W.image dist, ((W.filter (fun x => dist x = r)).card : ℝ) *
        Real.exp (-loss * v * (r : ℝ)) := by
      simpa only [Finset.sum_const, nsmul_eq_mul] using hpartition.symm
    _ ≤ ∑ r ∈ W.image dist, Cb * ((r : ℝ) + 1) ^ k *
        Real.exp (-loss * v * (r : ℝ)) :=
      Finset.sum_le_sum (fun r hr => mul_le_mul_of_nonneg_right (hgrowth r) (Real.exp_pos _).le)
    _ ≤ shellBound k Cb v loss upper :=
      finite_shell_sum_le _ k Cb v loss upper hCb hv hloss hupper

/-- The actual size-distance condition pays for the required locality loss. -/
theorem weight_loss_of_size_ge (κ' κ v size distance : ℝ)
    (hκ : κ' ≤ κ) (hsize : v * distance ≤ size) :
    Real.exp (κ' * size) ≤ Real.exp (κ * size) * Real.exp (-(κ - κ') * v * distance) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hκ) (sub_nonneg.mpr hsize)]

end
end GenericStabilizer.ProjectedCommutatorShell
