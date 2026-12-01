import GenericStabilizer.PerturbationScalarEnvelope

namespace GenericStabilizer.PerturbationScalarFlow
open PerturbationWeightSchedule
open scoped BigOperators
noncomputable section

theorem exists_uniform_old_envelope_bound (p : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : ℝ), 0 ≤ Q → Q ≤ 1/4 →
      ∀ (m : ℕ) (S : Finset ℕ), (∀ i ∈ S, 2*i ≤ m) →
      (∑ i ∈ S, envelopeCoefficient i * Q^i *
        (1+(1/(weight 1 i-weight 1 (m+1)))^p)) ≤ C := by
  obtain ⟨C0,hC0,h0⟩ := exists_uniform_old_kernel_bound 0 2
  obtain ⟨Cp,hCp,hp⟩ := exists_uniform_old_kernel_bound p 2
  refine ⟨8*(C0+Cp), by positivity, ?_⟩
  intro Q hQ hQ1 m S hS
  have hh0 := h0 Q hQ hQ1 m S hS
  simp only [pow_zero, mul_one] at hh0
  have hhp := hp Q hQ hQ1 m S hS
  calc
    _ ≤ ∑ i ∈ S, 8*(((i : ℝ)+1)^2 * Q^i +
        ((i : ℝ)+1)^2 * Q^i * (1/(weight 1 i-weight 1 (m+1)))^p) := by
      apply Finset.sum_le_sum
      intro i hi
      have hd := separated_weight_loss_pos 1 (by norm_num) i m (hS i hi)
      have h := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (envelopeCoefficient_le_old i) (pow_nonneg hQ i))
        (by positivity : 0 ≤ 1+(1/(weight 1 i-weight 1 (m+1)))^p)
      convert h using 1 <;> ring
    _ = 8*((∑ i ∈ S, ((i : ℝ)+1)^2 * Q^i) +
        ∑ i ∈ S, ((i : ℝ)+1)^2 * Q^i * (1/(weight 1 i-weight 1 (m+1)))^p) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hh0 hhp) (by norm_num)

theorem late_envelope_sum_bound (Q : ℝ) (hQ : 0 ≤ Q) (hQ1 : Q ≤ 1/4)
    (m : ℕ) (S : Finset ℕ) (hS : ∀ i ∈ S, m < 2*i) :
    (∑ i ∈ S, envelopeCoefficient i * Q^i) / loss 1 m ≤
      16 * polynomialConstant 4 := by
  have hL := loss_pos 1 (by norm_num) m
  rw [Finset.sum_div]
  calc
    _ ≤ ∑ i ∈ S, 16*(((i : ℝ)+2)^4 * Q^i) := by
      apply Finset.sum_le_sum
      intro i hi
      have hInv := inverse_loss_le_of_late i m (hS i hi)
      have hb := envelopeCoefficient_le i
      have h0 : 0 ≤ 1/loss 1 m := by positivity
      have hprod := mul_le_mul hb hInv h0 (by positivity : 0 ≤ 2*((i : ℝ)+2)^2)
      have hi0 : 0 ≤ (i : ℝ) := Nat.cast_nonneg _
      have hsq : ((i : ℝ)+1)^2 ≤ ((i : ℝ)+2)^2 := by nlinarith
      have hh : envelopeCoefficient i * (1/loss 1 m) ≤ 16*((i : ℝ)+2)^4 := by
        calc
          _ ≤ (2*((i : ℝ)+2)^2)*(8*((i : ℝ)+1)^2) := hprod
          _ ≤ (2*((i : ℝ)+2)^2)*(8*((i : ℝ)+2)^2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (by norm_num)) (by positivity)
          _ = _ := by ring
      convert mul_le_mul_of_nonneg_right hh (pow_nonneg hQ i) using 1 <;> ring
    _ = 16*∑ i ∈ S, ((i : ℝ)+2)^4 * Q^i := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (uniform_polynomial_sum 4 Q hQ hQ1 S) (by norm_num)

end
end GenericStabilizer.PerturbationScalarFlow
