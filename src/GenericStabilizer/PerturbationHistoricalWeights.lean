import GenericStabilizer.PerturbationWeightSchedule

/-! Uniform control of old interaction layers under the positive rational
weight schedule. The bound is independent of the current iteration number. -/
namespace GenericStabilizer.PerturbationWeightSchedule
open scoped BigOperators
noncomputable section

theorem separated_weight_loss_lower (kappa : ℝ) (hk : 0 < kappa)
    (i m : ℕ) (him : 2*i ≤ m) :
    kappa/(4*((i : ℝ)+1)) ≤ weight kappa i - weight kappa (m+1) := by
  have hi : 0 < (i : ℝ)+1 := by positivity
  have hm : 0 < (m : ℝ)+2 := by positivity
  have hrel : 2*((i : ℝ)+1) ≤ (m : ℝ)+2 := by
    have h := (by exact_mod_cast him : (2 : ℝ)*i ≤ m)
    linarith
  have hdiv : kappa/(2*((m : ℝ)+2)) ≤ kappa/(4*((i : ℝ)+1)) :=
    div_le_div_of_nonneg_left hk.le (by positivity) (by nlinarith)
  have he : kappa/(2*((i : ℝ)+1)) = 2*(kappa/(4*((i : ℝ)+1))) := by
    field_simp <;> norm_num
  unfold weight
  push_cast
  rw [show (m : ℝ)+1+1 = (m : ℝ)+2 by ring]
  nlinarith

theorem separated_weight_loss_pos (kappa : ℝ) (hk : 0 < kappa)
    (i m : ℕ) (him : 2*i ≤ m) :
    0 < weight kappa i - weight kappa (m+1) :=
  (by positivity : 0 < kappa/(4*((i : ℝ)+1))).trans_le
    (separated_weight_loss_lower kappa hk i m him)

theorem inverse_separated_loss_power_le (kappa : ℝ) (hk : 0 < kappa)
    (p i m : ℕ) (him : 2*i ≤ m) :
    (1/(weight kappa i-weight kappa (m+1)))^p ≤
      (4/kappa)^p * ((i : ℝ)+1)^p := by
  have hl := separated_weight_loss_lower kappa hk i m him
  have hd : 0 < kappa/(4*((i : ℝ)+1)) := by positivity
  have he : 1/(kappa/(4*((i : ℝ)+1))) = (4/kappa)*((i : ℝ)+1) := by
    field_simp
  have h1 := one_div_le_one_div_of_le hd hl
  rw [he] at h1
  have h0 : 0 ≤ 1/(weight kappa i-weight kappa (m+1)) :=
    (one_div_pos.mpr (separated_weight_loss_pos kappa hk i m him)).le
  simpa only [mul_pow] using pow_le_pow_left₀ h0 h1 p

/-- All old-layer weighted sums have one finite constant, even though the
current index and the selected finite set are arbitrary. -/
theorem exists_uniform_old_loss_sum_bound (kappa : ℝ) (hk : 0 < kappa)
    (p k : ℕ) (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (S : Finset ℕ),
      (∀ i ∈ S, 2*i ≤ m) →
      (∑ i ∈ S, ((i : ℝ)+1)^k * r^i *
        (1/(weight kappa i-weight kappa (m+1)))^p) ≤ C := by
  let f (i : ℕ) := (4/kappa)^p * ((i : ℝ)+2)^(k+p) * r^i
  have hf0 (i : ℕ) : 0 ≤ f i := by dsimp [f]; positivity
  have hs : Summable f := by
    have hh := (shifted_polynomial_geometric_summable (k+p) r hr hr1).mul_left ((4/kappa)^p)
    simpa only [f, mul_assoc] using hh
  refine ⟨1+∑' i, f i, ?_, ?_⟩
  · have hh : 0 ≤ ∑' i, f i := tsum_nonneg hf0
    linarith
  · intro m S hS
    have hpoint (i : ℕ) (hiS : i ∈ S) :
        ((i : ℝ)+1)^k * r^i * (1/(weight kappa i-weight kappa (m+1)))^p ≤ f i := by
      have hpow := inverse_separated_loss_power_le kappa hk p i m (hS i hiS)
      calc
        _ ≤ ((i : ℝ)+1)^k * r^i * ((4/kappa)^p * ((i : ℝ)+1)^p) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = (4/kappa)^p * ((i : ℝ)+1)^(k+p) * r^i := by rw [pow_add]; ring
        _ ≤ (4/kappa)^p * ((i : ℝ)+2)^(k+p) * r^i := by
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr.le i)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact pow_le_pow_left₀ (by positivity) (by linarith) _
        _ = f i := rfl
    have hsum := (Finset.sum_le_sum hpoint).trans (hs.sum_le_tsum S (fun i _ => hf0 i))
    linarith

end
end GenericStabilizer.PerturbationWeightSchedule
