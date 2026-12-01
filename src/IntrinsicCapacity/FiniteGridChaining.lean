import IntrinsicCapacity.FiniteTargetGridCover
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Deterministic chaining along the explicit finite target grids

Every child is compared with its actual floor-parent.  A finite induction
bounds all terminal values by the base grid plus the sum of the prescribed
edge thresholds.  A geometric choice makes the bound independent of depth.
-/

namespace CSSHilbert.FiniteTargetGrid

open scoped BigOperators
noncomputable section

theorem grid_chain_bound {p : ℕ} (B : ℝ) (f : (Fin p → ℝ) → ℝ)
    (T : ℝ) (t : ℕ → ℝ)
    (hbase : ∀ v : GridIndex p 0, |f (gridPoint B 0 v)| ≤ T) :
    ∀ J : ℕ,
      (∀ j, j < J → ∀ v : GridIndex p (j + 1),
        |f (gridPoint B (j + 1) v) - f (gridPoint B j (gridParent v))| ≤ t j) →
      ∀ v : GridIndex p J, |f (gridPoint B J v)| ≤ T + ∑ j ∈ Finset.range J, t j := by
  intro J
  induction J with
  | zero => intro _ v; simpa using hbase v
  | succ J ih =>
      intro he v
      have hparent := ih (fun j hj => he j (by omega)) (gridParent v)
      have hedge := he J (by omega) v
      have htriangle : |f (gridPoint B (J + 1) v)| ≤
          |f (gridPoint B (J + 1) v) - f (gridPoint B J (gridParent v))| +
            |f (gridPoint B J (gridParent v))| := by
        calc
          _ = |(f (gridPoint B (J + 1) v) - f (gridPoint B J (gridParent v))) +
            f (gridPoint B J (gridParent v))| := by congr 1; ring
          _ ≤ _ := abs_add_le _ _
      rw [Finset.sum_range_succ]
      linarith

theorem finite_geometric_sum_le (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (J : ℕ) :
    (∑ j ∈ Finset.range J, r ^ j) ≤ 1 / (1 - r) := by
  have hh := (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum
    (Finset.range J) (fun j _ => pow_nonneg hr0 j)
  rw [tsum_geometric_of_lt_one hr0 hr1] at hh
  simpa only [one_div] using hh

theorem grid_geometric_chain_bound {p : ℕ} (B : ℝ) (f : (Fin p → ℝ) → ℝ)
    (T r : ℝ) (hT : 0 ≤ T) (hr0 : 0 ≤ r) (hr1 : r < 1) (J : ℕ)
    (hbase : ∀ v : GridIndex p 0, |f (gridPoint B 0 v)| ≤ T)
    (hedge : ∀ j, j < J → ∀ v : GridIndex p (j + 1),
      |f (gridPoint B (j + 1) v) - f (gridPoint B j (gridParent v))| ≤ T * r ^ j) :
    ∀ v : GridIndex p J, |f (gridPoint B J v)| ≤ T + T / (1 - r) := by
  intro v
  have hh := grid_chain_bound B f T (fun j => T * r ^ j) hbase J hedge v
  rw [← Finset.mul_sum] at hh
  have hs := mul_le_mul_of_nonneg_left (finite_geometric_sum_le r hr0 hr1 J) hT
  have he : T * (1 / (1 - r)) = T / (1 - r) := by ring
  rw [he] at hs
  linarith

/-- The finite geometric chain plus a finite deterministic approximation controls
every target point of the cube. -/
theorem finite_grid_chaining_cube_bound {p : ℕ} (B : ℝ) (hB : 0 < B)
    (f : (Fin p → ℝ) → ℝ) (L T r : ℝ) (hT : 0 ≤ T) (hr0 : 0 ≤ r) (hr1 : r < 1) (J : ℕ)
    (hLip : ∀ y z D, (∀ i, |y i - z i| ≤ D) → |f y - f z| ≤ L * D)
    (hresolution : L * (2 * B / (2 : ℝ) ^ J) ≤ 1)
    (hbase : ∀ v : GridIndex p 0, |f (gridPoint B 0 v)| ≤ T)
    (hedge : ∀ j, j < J → ∀ v : GridIndex p (j + 1),
      |f (gridPoint B (j + 1) v) - f (gridPoint B j (gridParent v))| ≤ T * r ^ j) :
    ∀ y, (∀ i, -B ≤ y i ∧ y i ≤ B) → f y ≤ T + T / (1 - r) + 1 := by
  apply grid_bound_extends B hB L (T + T / (1 - r)) J f hLip hresolution
  intro v
  exact (le_abs_self _).trans (grid_geometric_chain_bound B f T r hT hr0 hr1 J hbase hedge v)

end
end CSSHilbert.FiniteTargetGrid
