import IntrinsicCapacity.GaussianRounding
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# A genuine compact triangular occupation kernel

The alternate finite probability construction uses bounded uniform
coefficients and two independent uniform smoothing variables.  Their
convolution is the normalized continuous triangular density proved here.
Only the occupation estimate's proof changes; the eventual lattice-map and
gate-bound statements are unchanged.
-/

namespace CSSHilbert.CompactTentKernel

open MeasureTheory Set
open CSSHilbert.GaussianRounding CSSHilbert.GateGeometricPullback
open scoped BigOperators
noncomputable section
variable {n p : ℕ}

def triangle (t : ℝ) : ℝ := max (1 - |t|) 0

theorem triangle_nonneg (t : ℝ) : 0 ≤ triangle t := le_max_right _ _

theorem triangle_le_one (t : ℝ) : triangle t ≤ 1 := by
  apply max_le
  · linarith [abs_nonneg t]
  · norm_num

theorem triangle_eq_zero {t : ℝ} (ht : 1 ≤ |t|) : triangle t = 0 := by
  exact max_eq_right (by linarith)

theorem triangle_ge_half {t : ℝ} (ht : |t| ≤ 1 / 2) : 1 / 2 ≤ triangle t := by
  exact le_trans (by linarith) (le_max_left _ _)

theorem triangle_lipschitz (s t : ℝ) : |triangle s - triangle t| ≤ |s - t| := by
  calc
    |triangle s - triangle t| ≤ |(1 - |s|) - (1 - |t|)| := abs_max_sub_max_le_abs _ _ _
    _ = |(|s| - |t|)| := by rw [show (1 - |s|) - (1 - |t|) = -(|s| - |t|) by ring, abs_neg]
    _ ≤ |s - t| := abs_abs_sub_abs_le_abs_sub _ _

theorem triangle_continuous : Continuous triangle := by unfold triangle; fun_prop

theorem triangle_support_subset : Function.support triangle ⊆ Ioc (-1) 1 := by
  intro t ht
  have htn : triangle t ≠ 0 := ht
  have habs : |t| < 1 := lt_of_not_ge (fun h => htn (triangle_eq_zero h))
  exact ⟨(abs_lt.mp habs).1, (abs_lt.mp habs).2.le⟩

theorem triangle_compactSupport : HasCompactSupport triangle :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (triangle_support_subset.trans Ioc_subset_Icc_self)

theorem triangle_integrable : Integrable triangle :=
  triangle_continuous.integrable_of_hasCompactSupport triangle_compactSupport

/-- The compact triangular kernel has total mass exactly one. -/
theorem integral_triangle : (∫ t : ℝ, triangle t) = 1 := by
  rw [← intervalIntegral.integral_eq_integral_of_support_subset triangle_support_subset]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (triangle_continuous.intervalIntegrable (-1) 0) (triangle_continuous.intervalIntegrable 0 1)]
  have hleft : (∫ t in (-1 : ℝ)..0, triangle t) = ∫ t in (-1 : ℝ)..0, 1 + t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at ht
    rw [triangle, abs_of_nonpos ht.2, max_eq_left (by linarith [ht.1] : 0 ≤ 1 - -t)]
    ring
  have hright : (∫ t in (0 : ℝ)..1, triangle t) = ∫ t in (0 : ℝ)..1, 1 - t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    rw [triangle, abs_of_nonneg ht.1, max_eq_left (by linarith [ht.2] : 0 ≤ 1 - t)]
  have hc₁ : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume (-1) 0 := intervalIntegrable_const
  have hi₁ : IntervalIntegrable (fun t : ℝ => t) volume (-1) 0 := continuous_id.intervalIntegrable (-1) 0
  have hc₂ : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 1 := intervalIntegrable_const
  have hi₂ : IntervalIntegrable (fun t : ℝ => t) volume 0 1 := continuous_id.intervalIntegrable 0 1
  rw [hleft, hright, intervalIntegral.integral_add hc₁ hi₁, intervalIntegral.integral_sub hc₂ hi₂]
  norm_num [intervalIntegral.integral_const, integral_id]

/-- Product triangular kernel of bandwidth `ε` on the actual target space. -/
def compactKernel (ε : ℝ) (a y : Target p) : ℝ :=
  (∏ i, triangle ((a i - y i) / ε)) / ε ^ p

def compactOccupation (ε : ℝ) (F : Fin n → Target p) (y : Target p) : ℝ :=
  (∑ x, compactKernel ε (F x) y) / (n : ℝ)

def compactCellLower (p : ℕ) (ε : ℝ) : ℝ := (1 / 2 : ℝ) ^ p / ε ^ p

theorem compactKernel_nonneg (ε : ℝ) (hε : 0 < ε) (a y : Target p) :
    0 ≤ compactKernel ε a y :=
  div_nonneg (Finset.prod_nonneg (fun i _ => triangle_nonneg _)) (pow_nonneg hε.le p)

theorem compactCellLower_pos (p : ℕ) (ε : ℝ) (hε : 0 < ε) : 0 < compactCellLower p ε :=
  div_pos (pow_pos (by norm_num) p) (pow_pos hε p)

/-- The actual cell contribution is bounded below uniformly in every coordinate. -/
theorem compactKernel_cell_lower (ε : ℝ) (hε : 0 < ε) (F : Fin n → Target p) (x : Fin n) :
    compactCellLower p ε ≤ compactKernel ε (F x) (cellCenter ε (roundedMap ε F x)) := by
  unfold compactCellLower compactKernel
  apply div_le_div_of_nonneg_right _ (pow_nonneg hε.le p)
  calc
    (1 / 2 : ℝ) ^ p = ∏ _ : Fin p, (1 / 2 : ℝ) := by simp
    _ ≤ ∏ i : Fin p, triangle ((F x i - cellCenter ε (roundedMap ε F x) i) / ε) := by
      apply Finset.prod_le_prod₀
      · intro i _
        norm_num
      · intro i _
        apply triangle_ge_half
        rw [abs_div, abs_of_pos hε]
        apply (div_le_iff₀ hε).mpr
        have h := rounded_cell_coordinate_bound ε hε F x i
        linarith

end
end CSSHilbert.CompactTentKernel
