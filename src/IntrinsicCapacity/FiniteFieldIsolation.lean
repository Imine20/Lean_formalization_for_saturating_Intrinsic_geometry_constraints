import IntrinsicCapacity.FiniteDyadicFields
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Literal coefficient isolation in the finite field

The field is written as a finite linear combination of independent-coordinate
slots.  The isolation theorems exhibit an actual slot, prove its amplitude
lower bound, and prove it has zero amplitude at the other observations.
-/

namespace CSSHilbert.FiniteTentFields

open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [Fintype V] [MetricSpace V]

abbrev CoefficientIndex (J : ℕ) (V : Type*) := Fin (J + 1) × V

def coefficientAmplitude (J : ℕ) (α : ℝ) (x : V) (a : CoefficientIndex J V) : ℝ := by
  classical
  exact if a.2 ∈ dyadicNet a.1.val then dyadicRadius a.1.val ^ α * tent (dyadicRadius a.1.val) a.2 x else 0

/-- The random coefficients will be the coordinates of this finite real space. -/
def linearField (J : ℕ) (α : ℝ) (ξ : CoefficientIndex J V → ℝ) (x : V) : ℝ :=
  ∑ a, ξ a * coefficientAmplitude J α x a

theorem linearField_eq_halfField (J : ℕ) (α : ℝ) (ξ : CoefficientIndex J V → ℝ) (x : V) :
    linearField J α ξ x = halfField J α (fun j z => ξ (j, z)) x := by
  classical
  simp only [linearField, Fintype.sum_prod_type, coefficientAmplitude, mul_ite, mul_zero,
    Finset.sum_ite_mem, Finset.univ_inter, halfField, finiteField, tentSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro z _
  ring

theorem linearField_add (J : ℕ) (α : ℝ) (ξ η : CoefficientIndex J V → ℝ) (x : V) :
    linearField J α (fun a => ξ a + η a) x = linearField J α ξ x + linearField J α η x := by
  simp only [linearField, add_mul, Finset.sum_add_distrib]

theorem linearField_single (J : ℕ) (α : ℝ) (a : CoefficientIndex J V) (t : ℝ) (x : V) :
    linearField J α (Function.update (fun _ : CoefficientIndex J V => (0 : ℝ)) a t) x = t * coefficientAmplitude J α x a := by
  classical
  unfold linearField
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hba
    simp [hba]
  · simp

/-- Updating one genuinely independent coordinate changes the field by precisely
its amplitude times the update, with no hidden remainder depending on that slot. -/
theorem linearField_update (J : ℕ) (α : ℝ) (ξ : CoefficientIndex J V → ℝ)
    (a : CoefficientIndex J V) (t : ℝ) (x : V) :
    linearField J α (Function.update ξ a t) x =
      linearField J α ξ x + (t - ξ a) * coefficientAmplitude J α x a := by
  classical
  have he : Function.update ξ a t =
      fun b => ξ b + Function.update (fun _ : CoefficientIndex J V => (0 : ℝ)) a (t - ξ a) b := by
    funext b
    by_cases hb : b = a
    · subst b
      simp
    · simp [hb]
  rw [he, linearField_add, linearField_single]

/-- All distinct samples are resolved by the finite truncation, and the selected
coefficient is literally absent from every observation in `S`. -/
theorem exists_isolating_coefficient (J : ℕ) (α δ : ℝ) (hα : 0 ≤ α)
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hfine : dyadicRadius J ≤ δ / 8)
    (x : V) (S : Finset V) (hS : ∀ y ∈ S, δ ≤ dist x y) :
    ∃ a : CoefficientIndex J V,
      δ ^ α / (2 * (8 : ℝ) ^ α) ≤ coefficientAmplitude J α x a ∧
      ∀ y ∈ S, coefficientAmplitude J α y a = 0 := by
  classical
  obtain ⟨j, hjJ, hsmall, hlarge⟩ := exists_isolating_scale J δ hδ hδone hfine
  obtain ⟨z, hz, htent, hzero⟩ := exists_isolating_tent (dyadicRadius j) δ
    (dyadicRadius_pos j) hlarge x S hS
  let a : CoefficientIndex J V := (⟨j, by omega⟩, z)
  have hz' : z ∈ dyadicNet j := hz
  refine ⟨a, ?_, ?_⟩
  · simpa only [a, coefficientAmplitude, hz', ite_true] using
      isolating_amplitude_lower (dyadicRadius j) δ α (dyadicRadius_pos j) hδ hα hsmall z x htent
  · intro y hy
    simp only [a, coefficientAmplitude, hz', ite_true, hzero y hy, mul_zero]

/-- The first observation needs no separation from earlier samples and has a
coarse-scale coefficient of amplitude at least one half. -/
theorem exists_coarse_coefficient (J : ℕ) (α : ℝ) (x : V) :
    ∃ a : CoefficientIndex J V, 1 / 2 ≤ coefficientAmplitude J α x a := by
  classical
  obtain ⟨z, hz, hd⟩ := chosenNet_covers (V := V) (1 / 2) (by norm_num) x
  let a : CoefficientIndex J V := (⟨0, by omega⟩, z)
  have hz' : z ∈ dyadicNet 0 := by simpa [dyadicNet, dyadicRadius] using hz
  have ht := tent_ge_half 1 (by norm_num) z x hd
  refine ⟨a, ?_⟩
  simpa [a, coefficientAmplitude, hz', dyadicRadius] using ht

end
end CSSHilbert.FiniteTentFields
