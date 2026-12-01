import IntrinsicCapacity.CompactOccupationLipschitz

/-!
# Actual compact occupation powers are integrable on the coefficient law

The occupation is continuous in its finite coefficients and lies between zero
and epsilon^(-p).  Its point and increment powers are therefore integrable on
the genuine probability space, as required by finite moment sample selection.
-/

namespace CSSHilbert.CompactTentKernel

open MeasureTheory
open scoped BigOperators
noncomputable section

theorem compactOccupation_nonneg {n p : ℕ} (ε : ℝ) (hε : 0 < ε)
    (F : Fin n → Fin p → ℝ) (y : Fin p → ℝ) : 0 ≤ compactOccupation ε F y :=
  div_nonneg (Finset.sum_nonneg (fun x _ => compactKernel_nonneg ε hε _ _)) (Nat.cast_nonneg _)

theorem compactOccupation_le {n p : ℕ} (hn : 0 < n) (ε : ℝ) (hε : 0 < ε)
    (F : Fin n → Fin p → ℝ) (y : Fin p → ℝ) : compactOccupation ε F y ≤ 1 / ε ^ p := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold compactOccupation
  calc
    _ ≤ (∑ _x : Fin n, 1 / ε ^ p) / (n : ℝ) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => compactKernel_le ε hε _ _)) hn0.le
    _ = _ := by simp [ne_of_gt hn0]

end
end CSSHilbert.CompactTentKernel

namespace CSSHilbert.FiniteTentFields

open MeasureTheory
open CSSHilbert.CompactTentKernel
open scoped BigOperators
noncomputable section
variable {n : ℕ} [MetricSpace (Fin n)]

theorem actual_compactOccupation_continuous (p J : ℕ) (α ε : ℝ) (y : Fin p → ℝ) :
    Continuous (fun ξ => compactOccupation ε (twoHalfField p J α ξ : Fin n → Fin p → ℝ) y) := by
  unfold compactOccupation
  apply Continuous.div_const
  apply continuous_finsetSum
  intro x _
  exact (compactKernel_continuous_left ε y).comp (twoHalfField_continuous p J α x)

theorem actual_compactOccupation_power_integrable (p q J : ℕ) (hn : 0 < n)
    (α ε : ℝ) (hε : 0 < ε) (y : Fin p → ℝ) :
    Integrable (fun ξ => |compactOccupation ε (twoHalfField p J α ξ) y| ^ q)
      ((vectorCoefficientLaw p J (Fin n)).prod (vectorCoefficientLaw p J (Fin n))) := by
  have hm := ((actual_compactOccupation_continuous (n := n) p J α ε y).norm.pow q).aestronglyMeasurable
    (μ := (vectorCoefficientLaw p J (Fin n)).prod (vectorCoefficientLaw p J (Fin n)))
  apply Integrable.of_bound hm ((1 / ε ^ p) ^ q)
  exact Filter.Eventually.of_forall (fun ξ => by
    change |(|compactOccupation ε (twoHalfField p J α ξ) y| ^ q)| ≤ (1 / ε ^ p) ^ q
    rw [abs_of_nonneg (pow_nonneg (abs_nonneg _) q),
      abs_of_nonneg (compactOccupation_nonneg ε hε _ _)]
    exact pow_le_pow_left₀ (compactOccupation_nonneg ε hε _ _)
      (compactOccupation_le hn ε hε _ _) q)

theorem actual_compactOccupation_increment_power_integrable (p q J : ℕ) (hn : 0 < n)
    (α ε : ℝ) (hε : 0 < ε) (y z : Fin p → ℝ) :
    Integrable (fun ξ => |compactOccupation ε (twoHalfField p J α ξ) y -
      compactOccupation ε (twoHalfField p J α ξ) z| ^ q)
      ((vectorCoefficientLaw p J (Fin n)).prod (vectorCoefficientLaw p J (Fin n))) := by
  have hm := (((actual_compactOccupation_continuous (n := n) p J α ε y).sub
    (actual_compactOccupation_continuous (n := n) p J α ε z)).norm.pow q).aestronglyMeasurable
    (μ := (vectorCoefficientLaw p J (Fin n)).prod (vectorCoefficientLaw p J (Fin n)))
  apply Integrable.of_bound hm ((2 * (1 / ε ^ p)) ^ q)
  exact Filter.Eventually.of_forall (fun ξ => by
    change |(|compactOccupation ε (twoHalfField p J α ξ) y -
      compactOccupation ε (twoHalfField p J α ξ) z| ^ q)| ≤ (2 * (1 / ε ^ p)) ^ q
    rw [abs_of_nonneg (pow_nonneg (abs_nonneg _) q)]
    apply pow_le_pow_left₀ (abs_nonneg _) _ q
    have hy0 := compactOccupation_nonneg ε hε (twoHalfField p J α ξ) y
    have hz0 := compactOccupation_nonneg ε hε (twoHalfField p J α ξ) z
    have hy1 := compactOccupation_le hn ε hε (twoHalfField p J α ξ) y
    have hz1 := compactOccupation_le hn ε hε (twoHalfField p J α ξ) z
    have hb := abs_sub (compactOccupation ε (twoHalfField p J α ξ) y)
      (compactOccupation ε (twoHalfField p J α ξ) z)
    rw [abs_of_nonneg hy0, abs_of_nonneg hz0] at hb
    linarith)

end
end CSSHilbert.FiniteTentFields
