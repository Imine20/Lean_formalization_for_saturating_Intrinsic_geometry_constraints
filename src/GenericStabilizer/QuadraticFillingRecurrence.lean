import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! A direct lower bound for the quadratic check-filling recurrence.
The positive speed is independent of the cutoff. No spectral stability
conclusion or recurrence estimate is assumed. -/
namespace GenericStabilizer.QuadraticFillingRecurrence
noncomputable section

noncomputable def sequence (A Delta cutoff : ℝ) : ℕ → ℝ
  | 0 => 1 / Real.sqrt A
  | t + 1 => Real.sqrt ((sequence A Delta cutoff t)^2 +
      min cutoff (sequence A Delta cutoff t) / (A * Delta))

def speed (A Delta : ℝ) : ℝ :=
  min (1 / Real.sqrt A) ((1 / (A * Delta)) / 3)

theorem sequence_nonneg (A Delta cutoff : ℝ) (hA : 0 < A) (t : ℕ) :
    0 ≤ sequence A Delta cutoff t := by
  cases t with
  | zero => exact div_nonneg (by norm_num) (Real.sqrt_nonneg _)
  | succ t => exact Real.sqrt_nonneg _

theorem sequence_step_le (A Delta cutoff : ℝ) (hA : 0 < A) (hD : 0 < Delta)
    (hc : 0 ≤ cutoff) (t : ℕ) :
    sequence A Delta cutoff t ≤ sequence A Delta cutoff (t+1) := by
  have hy := sequence_nonneg A Delta cutoff hA t
  have hz : 0 ≤ min cutoff (sequence A Delta cutoff t) / (A*Delta) :=
    div_nonneg (le_min hc hy) (mul_pos hA hD).le
  have hs := Real.sq_sqrt (add_nonneg (sq_nonneg (sequence A Delta cutoff t)) hz)
  have hp := Real.sqrt_nonneg ((sequence A Delta cutoff t)^2 +
    min cutoff (sequence A Delta cutoff t) / (A*Delta))
  change sequence A Delta cutoff t ≤ Real.sqrt _
  nlinarith

theorem base_le_sequence (A Delta cutoff : ℝ) (hA : 0 < A) (hD : 0 < Delta)
    (hc : 0 ≤ cutoff) (t : ℕ) :
    1 / Real.sqrt A ≤ sequence A Delta cutoff t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => exact ih.trans (sequence_step_le A Delta cutoff hA hD hc t)

theorem speed_pos (A Delta : ℝ) (hA : 0 < A) (hD : 0 < Delta) :
    0 < speed A Delta := by
  apply lt_min
  · exact one_div_pos.mpr (Real.sqrt_pos.mpr hA)
  · exact div_pos (one_div_pos.mpr (mul_pos hA hD)) (by norm_num)

theorem uniform_increment_below_cutoff (A Delta cutoff : ℝ)
    (hA : 0 < A) (hD : 0 < Delta) (hc : 0 ≤ cutoff)
    (t : ℕ) (ht : sequence A Delta cutoff t < cutoff) :
    sequence A Delta cutoff t + speed A Delta ≤ sequence A Delta cutoff (t+1) := by
  let y := sequence A Delta cutoff t
  let v := speed A Delta
  let b := 1 / (A * Delta)
  have hy : 0 ≤ y := sequence_nonneg A Delta cutoff hA t
  have hv : 0 < v := speed_pos A Delta hA hD
  have hvy : v ≤ y := (min_le_left _ _).trans (base_le_sequence A Delta cutoff hA hD hc t)
  have h3v : 3*v ≤ b := by
    have hh : v ≤ b/3 := min_le_right _ _
    linarith
  have hprod : y/(A*Delta) = b*y := by dsimp [b]; ring
  have hz : 0 ≤ y^2+y/(A*Delta) := add_nonneg (sq_nonneg _) (div_nonneg hy (mul_pos hA hD).le)
  have hs := Real.sq_sqrt hz
  have hp := Real.sqrt_nonneg (y^2+y/(A*Delta))
  change y + v ≤ Real.sqrt (y^2 + min cutoff y/(A*Delta))
  rw [min_eq_right ht.le]
  rw [hprod] at hs hp ⊢
  have h1 := mul_nonneg (sub_nonneg.mpr hvy) hv.le
  have h2 := mul_nonneg hy (sub_nonneg.mpr h3v)
  nlinarith

/-- The initial term is indexed by zero; it corresponds to y_1 in the paper. -/
theorem linear_growth_below_cutoff (A Delta cutoff : ℝ)
    (hA : 0 < A) (hD : 0 < Delta) (hc : 0 ≤ cutoff) :
    ∀ t : ℕ, sequence A Delta cutoff t < cutoff →
      speed A Delta * ((t : ℝ)+1) ≤ sequence A Delta cutoff t := by
  intro t
  induction t with
  | zero =>
      intro _
      simpa only [Nat.cast_zero, zero_add, mul_one, sequence, speed] using
        (min_le_left (1/Real.sqrt A) ((1/(A*Delta))/3))
  | succ t ih =>
      intro ht
      have hprev : sequence A Delta cutoff t < cutoff :=
        (sequence_step_le A Delta cutoff hA hD hc t).trans_lt ht
      have hinc := uniform_increment_below_cutoff A Delta cutoff hA hD hc t hprev
      have hih := ih hprev
      push_cast
      nlinarith

end
end GenericStabilizer.QuadraticFillingRecurrence
