import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi

/-!
# Finite dyadic grids in the actual target cube

Grid nodes, their parent maps, the coordinate edge lengths, and cardinalities
are all explicit.  The finite grids will be instantiated at a depth chosen
from the deterministic occupation modulus.
-/

namespace CSSHilbert.FiniteTargetGrid

open scoped BigOperators
noncomputable section

abbrev GridIndex (p j : ℕ) := Fin p → Fin (2 ^ j + 1)

def gridPoint {p : ℕ} (B : ℝ) (j : ℕ) (v : GridIndex p j) (i : Fin p) : ℝ :=
  -B + 2 * B * (v i : ℝ) / (2 : ℝ) ^ j

def gridParent {p j : ℕ} (v : GridIndex p (j + 1)) : GridIndex p j := fun i =>
  ⟨(v i).val / 2, by
    have hi : (v i).val < 2 ^ j * 2 + 1 := by simpa only [pow_succ] using (v i).isLt
    omega⟩

theorem gridPoint_mem_cube {p : ℕ} (B : ℝ) (hB : 0 ≤ B) (j : ℕ)
    (v : GridIndex p j) (i : Fin p) : -B ≤ gridPoint B j v i ∧ gridPoint B j v i ≤ B := by
  have hj : 0 < (2 : ℝ) ^ j := pow_pos (by norm_num) j
  have hv0 : (0 : ℝ) ≤ (v i : ℝ) := Nat.cast_nonneg _
  have hv1 : (v i : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast Nat.le_of_lt_succ (v i).isLt
  have ht0 : 0 ≤ (v i : ℝ) / (2 : ℝ) ^ j := div_nonneg hv0 hj.le
  have ht1 : (v i : ℝ) / (2 : ℝ) ^ j ≤ 1 := (div_le_iff₀ hj).mpr (by simpa using hv1)
  have hm0 := mul_nonneg (by positivity : 0 ≤ 2 * B) ht0
  have hm1 := mul_le_mul_of_nonneg_left ht1 (by positivity : 0 ≤ 2 * B)
  simp only [← mul_div_assoc] at hm0 hm1
  unfold gridPoint
  constructor <;> linarith

/-- Each child differs from its literal parent by at most one child-grid step. -/
theorem gridPoint_parent_distance {p j : ℕ} (B : ℝ) (hB : 0 ≤ B)
    (v : GridIndex p (j + 1)) (i : Fin p) :
    |gridPoint B (j + 1) v i - gridPoint B j (gridParent v) i| ≤
      2 * B / (2 : ℝ) ^ (j + 1) := by
  let m : ℕ := (v i).val
  have hlow : 2 * (m / 2) ≤ m := by omega
  have hupp : m ≤ 2 * (m / 2) + 1 := by omega
  have hlr : 2 * ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hlow
  have hur : (m : ℝ) ≤ 2 * ((m / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hupp
  have hlow' : 0 ≤ (m : ℝ) - 2 * ((m / 2 : ℕ) : ℝ) := by linarith
  have hupp' : (m : ℝ) - 2 * ((m / 2 : ℕ) : ℝ) ≤ 1 := by linarith
  have he : gridPoint B (j + 1) v i - gridPoint B j (gridParent v) i =
      (2 * B / (2 : ℝ) ^ (j + 1)) * ((m : ℝ) - 2 * ((m / 2 : ℕ) : ℝ)) := by
    change (-B + 2 * B * (m : ℝ) / (2 : ℝ) ^ (j + 1)) -
      (-B + 2 * B * ((m / 2 : ℕ) : ℝ) / (2 : ℝ) ^ j) = _
    rw [show (2 : ℝ) ^ (j + 1) = (2 : ℝ) ^ j * 2 from pow_succ _ _]
    field_simp
    ring
  rw [he, abs_of_nonneg (mul_nonneg (by positivity) hlow')]
  simpa using mul_le_mul_of_nonneg_left hupp' (by positivity : 0 ≤ 2 * B / (2 : ℝ) ^ (j + 1))

theorem gridIndex_card (p j : ℕ) : Fintype.card (GridIndex p j) = (2 ^ j + 1) ^ p := by
  simp [GridIndex]

/-- Uniform finite entropy bound, with the target dimension appearing exactly. -/
theorem gridIndex_card_bound (p j : ℕ) :
    (Fintype.card (GridIndex p j) : ℝ) ≤ (2 : ℝ) ^ p * ((2 : ℝ) ^ p) ^ j := by
  rw [gridIndex_card]
  push_cast
  have hj : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  calc
    ((2 : ℝ) ^ j + 1) ^ p ≤ (2 * (2 : ℝ) ^ j) ^ p :=
      pow_le_pow_left₀ (by positivity) (by linarith) p
    _ = _ := by
      rw [mul_pow]
      congr 1
      rw [← pow_mul, ← pow_mul, Nat.mul_comm j p]

end
end CSSHilbert.FiniteTargetGrid
