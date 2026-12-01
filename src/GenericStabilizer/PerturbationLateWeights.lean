import GenericStabilizer.PerturbationHistoricalWeights

/-! Uniform constants for polynomial losses along a geometrically contracting
flow. All constants are independent of the iteration and contraction rate. -/
namespace GenericStabilizer.PerturbationWeightSchedule
open scoped BigOperators
noncomputable section

def polynomialConstant (p : ℕ) : ℝ :=
  1 + ∑' m : ℕ, ((m : ℝ)+2)^p * (1/2 : ℝ)^m

theorem polynomialConstant_ge_one (p : ℕ) : 1 ≤ polynomialConstant p := by
  have h : 0 ≤ ∑' m : ℕ, ((m : ℝ)+2)^p * (1/2 : ℝ)^m :=
    tsum_nonneg (fun m => by positivity)
  unfold polynomialConstant
  linarith

theorem polynomialConstant_pos (p : ℕ) : 0 < polynomialConstant p :=
  lt_of_lt_of_le (by norm_num) (polynomialConstant_ge_one p)

theorem uniform_polynomial_sum (p : ℕ) (Q : ℝ) (hQ : 0 ≤ Q)
    (hQ1 : Q ≤ 1/4) (S : Finset ℕ) :
    (∑ m ∈ S, ((m : ℝ)+2)^p * Q^m) ≤ polynomialConstant p := by
  have hs := shifted_polynomial_geometric_summable p (1/2) (by norm_num) (by norm_num)
  have hpoint (m : ℕ) :
      ((m : ℝ)+2)^p * Q^m ≤ ((m : ℝ)+2)^p * (1/2 : ℝ)^m :=
    mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hQ (by linarith : Q ≤ (1/2 : ℝ)) m) (by positivity)
  have hsum := (Finset.sum_le_sum (fun m (_ : m ∈ S) => hpoint m)).trans
    (hs.sum_le_tsum S (fun m _ => by positivity))
  unfold polynomialConstant
  linarith

theorem uniform_polynomial_point (p m : ℕ) (Q : ℝ) (hQ : 0 ≤ Q)
    (hQ1 : Q ≤ 1/4) :
    ((m : ℝ)+2)^p * Q^m ≤ polynomialConstant p := by
  simpa using uniform_polynomial_sum p Q hQ hQ1 {m}

theorem inverse_loss_le_of_late (i m : ℕ) (him : m < 2*i) :
    1/loss 1 m ≤ 8*((i : ℝ)+1)^2 := by
  rw [inverse_loss_eq]
  norm_num
  have hm : (m : ℝ)+1 ≤ 2*i := by exact_mod_cast him
  have hi : 0 ≤ (i : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- A fixed bound for all older-layer kernels, uniformly for Q ≤ 1/4. -/
theorem exists_uniform_old_kernel_bound (p k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : ℝ), 0 ≤ Q → Q ≤ 1/4 →
      ∀ (m : ℕ) (S : Finset ℕ), (∀ i ∈ S, 2*i ≤ m) →
      (∑ i ∈ S, ((i : ℝ)+1)^k * Q^i *
        (1/(weight 1 i-weight 1 (m+1)))^p) ≤ C := by
  obtain ⟨C,hC,hbound⟩ := exists_uniform_old_loss_sum_bound 1 (by norm_num)
    p k (1/4) (by norm_num) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro Q hQ hQ1 m S hS
  apply le_trans _ (hbound m S hS)
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_right
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hQ hQ1 i) (by positivity)
  · have hp := separated_weight_loss_pos 1 (by norm_num) i m (hS i hi)
    positivity

end
end GenericStabilizer.PerturbationWeightSchedule
