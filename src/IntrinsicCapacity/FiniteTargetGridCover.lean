import IntrinsicCapacity.FiniteTargetGrid
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Actual floor approximation and a finite sufficient target-grid depth

Every point of the closed target cube has an explicit floor grid approximation.
A deterministic Lipschitz modulus therefore reduces a global cube bound to
one sufficiently deep but finite grid.
-/

namespace CSSHilbert.FiniteTargetGrid

open scoped BigOperators
noncomputable section

theorem exists_gridPoint_close {p : ℕ} (B : ℝ) (hB : 0 < B) (j : ℕ)
    (y : Fin p → ℝ) (hy : ∀ i, -B ≤ y i ∧ y i ≤ B) :
    ∃ v : GridIndex p j, ∀ i, |y i - gridPoint B j v i| ≤ 2 * B / (2 : ℝ) ^ j := by
  let r : Fin p → ℝ := fun i => (y i + B) * (2 : ℝ) ^ j / (2 * B)
  have hpow : 0 < (2 : ℝ) ^ j := pow_pos (by norm_num) j
  have hden : 0 < 2 * B := by positivity
  have hr0 (i : Fin p) : 0 ≤ r i := by
    apply div_nonneg _ hden.le
    exact mul_nonneg (by linarith [(hy i).1]) hpow.le
  have hr1 (i : Fin p) : r i ≤ (2 : ℝ) ^ j := by
    apply (div_le_iff₀ hden).mpr
    have hh := mul_le_mul_of_nonneg_right (show y i + B ≤ 2 * B by linarith [(hy i).2]) hpow.le
    nlinarith
  let v : GridIndex p j := fun i => ⟨⌊r i⌋₊, by
    have hh : ⌊r i⌋₊ ≤ 2 ^ j := Nat.floor_le_of_le (by simpa using hr1 i)
    omega⟩
  refine ⟨v, ?_⟩
  intro i
  have hfl := Nat.floor_le (hr0 i)
  have hfu := Nat.lt_floor_add_one (r i)
  have hd0 : 0 ≤ r i - (⌊r i⌋₊ : ℝ) := by linarith
  have hd1 : r i - (⌊r i⌋₊ : ℝ) ≤ 1 := by linarith
  have he : y i - gridPoint B j v i =
      (2 * B / (2 : ℝ) ^ j) * (r i - (⌊r i⌋₊ : ℝ)) := by
    dsimp only [gridPoint, v, r]
    field_simp
    ring
  rw [he, abs_of_nonneg (mul_nonneg (by positivity) hd0)]
  simpa using mul_le_mul_of_nonneg_left hd1 (by positivity : 0 ≤ 2 * B / (2 : ℝ) ^ j)

/-- A finite depth suffices for every fixed finite deterministic modulus. -/
theorem exists_finite_grid_resolution (B L : ℝ) (hB : 0 ≤ B) (hL : 0 ≤ L) :
    ∃ j : ℕ, L * (2 * B / (2 : ℝ) ^ j) ≤ 1 := by
  obtain ⟨j, hj⟩ := exists_nat_gt (2 * B * L)
  have hpj : j < 2 ^ j := Nat.lt_two_pow_self
  have hpj' : (j : ℝ) < (2 : ℝ) ^ j := by exact_mod_cast hpj
  refine ⟨j, ?_⟩
  have hpow : 0 < (2 : ℝ) ^ j := pow_pos (by norm_num) j
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hpow).mpr
  nlinarith

/-- A bound on a genuinely approximating finite grid controls the entire cube. -/
theorem grid_bound_extends {p : ℕ} (B : ℝ) (hB : 0 < B) (L T : ℝ) (j : ℕ)
    (f : (Fin p → ℝ) → ℝ)
    (hLip : ∀ y z D, (∀ i, |y i - z i| ≤ D) → |f y - f z| ≤ L * D)
    (hresolution : L * (2 * B / (2 : ℝ) ^ j) ≤ 1)
    (hgrid : ∀ v : GridIndex p j, f (gridPoint B j v) ≤ T) :
    ∀ y, (∀ i, -B ≤ y i ∧ y i ≤ B) → f y ≤ T + 1 := by
  intro y hy
  obtain ⟨v, hv⟩ := exists_gridPoint_close B hB j y hy
  have hclose := hLip y (gridPoint B j v) (2 * B / (2 : ℝ) ^ j) hv
  have hval := hgrid v
  have hdelta := le_abs_self (f y - f (gridPoint B j v))
  linarith

end
end CSSHilbert.FiniteTargetGrid
