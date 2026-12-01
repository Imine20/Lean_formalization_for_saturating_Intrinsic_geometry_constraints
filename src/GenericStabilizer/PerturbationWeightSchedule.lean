import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! A simple positive weight schedule for polynomial locality losses.
Its inverse step losses grow quadratically, so all fixed polynomial losses
are summable against geometric contraction. -/
namespace GenericStabilizer.PerturbationWeightSchedule
open scoped BigOperators
noncomputable section

def weight (kappa : ℝ) (m : ℕ) : ℝ :=
  kappa/2 + kappa/(2*((m : ℝ)+1))

def loss (kappa : ℝ) (m : ℕ) : ℝ := weight kappa m - weight kappa (m+1)

@[simp] theorem weight_zero (kappa : ℝ) : weight kappa 0 = kappa := by
  simp [weight]

theorem weight_lower (kappa : ℝ) (hk : 0 < kappa) (m : ℕ) :
    kappa/2 ≤ weight kappa m := by
  unfold weight
  have hp : 0 ≤ kappa/(2*((m : ℝ)+1)) := by positivity
  linarith

theorem weight_pos (kappa : ℝ) (hk : 0 < kappa) (m : ℕ) :
    0 < weight kappa m := (half_pos hk).trans_le (weight_lower kappa hk m)

theorem loss_eq (kappa : ℝ) (m : ℕ) :
    loss kappa m = kappa/(2*((m : ℝ)+1)*((m : ℝ)+2)) := by
  unfold loss weight
  push_cast
  have h1 : (m : ℝ)+1 ≠ 0 := by positivity
  have h2 : (m : ℝ)+2 ≠ 0 := by positivity
  field_simp
  ring

theorem loss_pos (kappa : ℝ) (hk : 0 < kappa) (m : ℕ) :
    0 < loss kappa m := by
  rw [loss_eq]
  positivity

theorem weight_strict_step (kappa : ℝ) (hk : 0 < kappa) (m : ℕ) :
    weight kappa (m+1) < weight kappa m :=
  sub_pos.mp (loss_pos kappa hk m)

theorem inverse_loss_eq (kappa : ℝ) (m : ℕ) :
    1/loss kappa m = (2/kappa)*((m : ℝ)+1)*((m : ℝ)+2) := by
  rw [loss_eq]
  field_simp

theorem inverse_loss_power_le (kappa : ℝ) (hk : 0 < kappa) (p m : ℕ) :
    (1/loss kappa m)^p ≤ (2/kappa)^p * ((m : ℝ)+2)^(2*p) := by
  have h0 : 0 ≤ 1/loss kappa m := (one_div_pos.mpr (loss_pos kappa hk m)).le
  have hh : 1/loss kappa m ≤ (2/kappa)*((m : ℝ)+2)^2 := by
    rw [inverse_loss_eq]
    have hc : 0 ≤ 2/kappa := by positivity
    have hm : 0 ≤ (m : ℝ)+2 := by positivity
    nlinarith [mul_nonneg hc hm]
  have hp := pow_le_pow_left₀ h0 hh p
  simpa only [mul_pow, ← pow_mul] using hp

theorem shifted_polynomial_geometric_summable (p : ℕ) (r : ℝ)
    (hr : 0 < r) (hr1 : r < 1) :
    Summable (fun m : ℕ => ((m : ℝ)+2)^p * r^m) := by
  have hs : Summable (fun m : ℕ => (m : ℝ)^p * r^m) :=
    summable_pow_mul_geometric_of_norm_lt_one p (by simpa only [Real.norm_eq_abs, abs_of_pos hr] using hr1)
  have hshift : Summable (fun m : ℕ => ((m+2 : ℕ) : ℝ)^p * r^(m+2)) :=
    (summable_nat_add_iff 2).mpr hs
  convert hshift.mul_right ((r^2)⁻¹) using 1
  funext m
  push_cast
  rw [pow_add]
  field_simp

theorem inverse_loss_geometric_summable (kappa : ℝ) (hk : 0 < kappa)
    (p : ℕ) (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    Summable (fun m : ℕ => (1/loss kappa m)^p * r^m) := by
  have hs := (shifted_polynomial_geometric_summable (2*p) r hr hr1).mul_left ((2/kappa)^p)
  apply Summable.of_nonneg_of_le (fun m => by
    have hl := loss_pos kappa hk m
    positivity) _ hs
  intro m
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_right (inverse_loss_power_le kappa hk p m) (pow_nonneg hr.le m)

/-- A fixed iteration constant controls every finite segment, independently
of the stopping time and of the system size. -/
theorem exists_uniform_loss_sum_bound (kappa : ℝ) (hk : 0 < kappa)
    (p : ℕ) (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : Finset ℕ,
      (∑ m ∈ S, (1/loss kappa m)^p * r^m) ≤ C := by
  let f (m : ℕ) := (1/loss kappa m)^p * r^m
  have hf0 (m : ℕ) : 0 ≤ f m := by
    dsimp [f]
    have hl := loss_pos kappa hk m
    positivity
  have hs : Summable f := inverse_loss_geometric_summable kappa hk p r hr hr1
  refine ⟨1+∑' m, f m, ?_, ?_⟩
  · have hh : 0 ≤ ∑' m, f m := tsum_nonneg hf0
    linarith
  · intro S
    have hh := hs.sum_le_tsum S (fun m _ => hf0 m)
    linarith

end
end GenericStabilizer.PerturbationWeightSchedule
