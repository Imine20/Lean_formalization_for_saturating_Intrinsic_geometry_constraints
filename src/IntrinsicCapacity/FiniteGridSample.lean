import IntrinsicCapacity.FiniteGridMomentBudget
import IntrinsicCapacity.FiniteMomentSelection

/-!
# Selecting one actual sample controlled on the entire target cube

Only actual point and edge moments enter the finite test budget.  One sample
simultaneously retains a prescribed almost-sure event and all finite chaining
bounds.  The proved finite grid approximation then gives a bound throughout
the cube, uniform in the chosen finite depth and deterministic modulus.
-/

namespace CSSHilbert.FiniteTargetGrid

open MeasureTheory CSSHilbert.FiniteMomentSelection
open scoped BigOperators
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}

abbrev GridTest (p J : ℕ) := GridIndex p 0 ⊕ (Sigma fun j : Fin J => GridIndex p (j.val + 1))

def gridTestValue (B : ℝ) (f : Ω → (Fin p → ℝ) → ℝ) {J : ℕ} : GridTest p J → Ω → ℝ
  | .inl v, ω => f ω (gridPoint B 0 v)
  | .inr ⟨j, v⟩, ω => f ω (gridPoint B (j.val + 1) v) - f ω (gridPoint B j.val (gridParent v))

def gridTestThreshold (T r : ℝ) {J : ℕ} : GridTest p J → ℝ
  | .inl _ => T
  | .inr ⟨j, _⟩ => T * r ^ j.val

theorem exists_finite_grid_sample (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Ω → Prop) (hP : ∀ᵐ ω ∂μ, P ω) (B : ℝ) (f : Ω → (Fin p → ℝ) → ℝ)
    (q J : ℕ) (hq : 1 ≤ q) (M0 M1 sigma r : ℝ)
    (hM0 : 0 ≤ M0) (hM1 : 0 ≤ M1) (hsigma : 0 ≤ sigma) (hr : 0 < r)
    (hratio : gridBudgetRatio p q sigma r < 1)
    (hbaseInt : ∀ v : GridIndex p 0, Integrable (fun ω => |f ω (gridPoint B 0 v)| ^ q) μ)
    (hedgeInt : ∀ j : Fin J, ∀ v : GridIndex p (j.val + 1), Integrable
      (fun ω => |f ω (gridPoint B (j.val + 1) v) - f ω (gridPoint B j.val (gridParent v))| ^ q) μ)
    (hbase : ∀ v : GridIndex p 0, (∫ ω, |f ω (gridPoint B 0 v)| ^ q ∂μ) ≤ M0)
    (hedge : ∀ j : Fin J, ∀ v : GridIndex p (j.val + 1),
      (∫ ω, |f ω (gridPoint B (j.val + 1) v) - f ω (gridPoint B j.val (gridParent v))| ^ q ∂μ) ≤
        M1 * sigma ^ j.val) :
    ∃ ω, P ω ∧
      (∀ v : GridIndex p 0, |f ω (gridPoint B 0 v)| ≤ gridBudgetConstant p q M0 M1 sigma r + 1) ∧
      ∀ j : Fin J, ∀ v : GridIndex p (j.val + 1),
        |f ω (gridPoint B (j.val + 1) v) - f ω (gridPoint B j.val (gridParent v))| ≤
          (gridBudgetConstant p q M0 M1 sigma r + 1) * r ^ j.val := by
  let C := gridBudgetConstant p q M0 M1 sigma r
  let T := C + 1
  have hC : 0 ≤ C := gridBudgetConstant_nonneg p q M0 M1 sigma r hM0 hM1 hratio
  have hT : 0 < T := by dsimp only [T]; linarith
  have ht : ∀ i : GridTest p J, 0 < gridTestThreshold T r i := by
    rintro (v | ⟨j, v⟩)
    · exact hT
    · exact mul_pos hT (pow_pos hr j.val)
  have hi : ∀ i : GridTest p J, Integrable (fun ω => |gridTestValue B f i ω| ^ q) μ := by
    rintro (v | ⟨j, v⟩)
    · exact hbaseInt v
    · exact hedgeInt j v
  have hbudget : (∑ i : GridTest p J,
      (∫ ω, |gridTestValue B f i ω| ^ q ∂μ) / gridTestThreshold T r i ^ q) < 1 := by
    rw [Fintype.sum_sum_type, Fintype.sum_sigma]
    change (∑ v : GridIndex p 0, (∫ ω, |f ω (gridPoint B 0 v)| ^ q ∂μ) / T ^ q) +
      (∑ j : Fin J, ∑ v : GridIndex p (j.val + 1),
        (∫ ω, |f ω (gridPoint B (j.val + 1) v) - f ω (gridPoint B j.val (gridParent v))| ^ q ∂μ) /
          (T * r ^ j.val) ^ q) < 1
    exact (finite_grid_moment_budget p q J M0 M1 sigma r T hM0 hM1 hsigma hr hT hratio _ _ hbase hedge).trans_lt
      (grid_threshold_budget_lt_one q hq C hC)
  obtain ⟨ω, hω, hg⟩ := exists_sample_of_finite_moment_budget μ P hP
    (gridTestValue B f) (gridTestThreshold T r) ht q hi hbudget
  exact ⟨ω, hω, fun v => hg (.inl v), fun j v => hg (.inr ⟨j, v⟩)⟩

/-- Uniform cube control comes from a finite chosen depth and a genuine sample. -/
theorem exists_cube_bounded_sample (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Ω → Prop) (hP : ∀ᵐ ω ∂μ, P ω) (B : ℝ) (hB : 0 < B)
    (f : Ω → (Fin p → ℝ) → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hLip : ∀ ω, P ω → ∀ y z D, (∀ i, |y i - z i| ≤ D) → |f ω y - f ω z| ≤ L * D)
    (q : ℕ) (hq : 1 ≤ q) (M0 M1 sigma r : ℝ)
    (hM0 : 0 ≤ M0) (hM1 : 0 ≤ M1) (hsigma : 0 ≤ sigma) (hr : 0 < r) (hr1 : r < 1)
    (hratio : gridBudgetRatio p q sigma r < 1)
    (hbaseInt : ∀ v : GridIndex p 0, Integrable (fun ω => |f ω (gridPoint B 0 v)| ^ q) μ)
    (hedgeInt : ∀ j, ∀ v : GridIndex p (j + 1), Integrable
      (fun ω => |f ω (gridPoint B (j + 1) v) - f ω (gridPoint B j (gridParent v))| ^ q) μ)
    (hbase : ∀ v : GridIndex p 0, (∫ ω, |f ω (gridPoint B 0 v)| ^ q ∂μ) ≤ M0)
    (hedge : ∀ j, ∀ v : GridIndex p (j + 1),
      (∫ ω, |f ω (gridPoint B (j + 1) v) - f ω (gridPoint B j (gridParent v))| ^ q ∂μ) ≤ M1 * sigma ^ j) :
    ∃ ω, P ω ∧ ∀ y, (∀ i, -B ≤ y i ∧ y i ≤ B) →
      f ω y ≤ (gridBudgetConstant p q M0 M1 sigma r + 1) +
        (gridBudgetConstant p q M0 M1 sigma r + 1) / (1 - r) + 1 := by
  obtain ⟨J, hJ⟩ := exists_finite_grid_resolution B L hB.le hL
  obtain ⟨ω, hPω, hb, he⟩ := exists_finite_grid_sample μ P hP B f q J hq M0 M1 sigma r
    hM0 hM1 hsigma hr hratio hbaseInt (fun j => hedgeInt j.val) hbase (fun j => hedge j.val)
  have hT : 0 ≤ gridBudgetConstant p q M0 M1 sigma r + 1 := by
    have hh := gridBudgetConstant_nonneg p q M0 M1 sigma r hM0 hM1 hratio
    linarith
  refine ⟨ω, hPω, ?_⟩
  exact finite_grid_chaining_cube_bound B hB (f ω) L _ r hT hr.le hr1 J
    (hLip ω hPω) hJ hb (fun j hj v => he ⟨j, hj⟩ v)

end
end CSSHilbert.FiniteTargetGrid
