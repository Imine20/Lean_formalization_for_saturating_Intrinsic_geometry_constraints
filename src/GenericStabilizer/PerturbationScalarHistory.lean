import GenericStabilizer.PerturbationScalarFlow

/-! The old and recent layer hypotheses of the scalar induction follow from
the actual finite historical sums and a polynomial bound on the locality kernel. -/
namespace GenericStabilizer.PerturbationScalarFlow
open PerturbationWeightSchedule
open scoped BigOperators
noncomputable section

def oldIndices (m : ℕ) : Finset ℕ := (Finset.range (m+1)).filter (fun i => 2*i ≤ m)
def lateIndices (m : ℕ) : Finset ℕ := (Finset.range m).filter (fun i => m < 2*i)

theorem old_history_bound {ε Q Ck Cold : ℝ} {v : ℕ → ℝ} {M : ℝ → ℝ}
    (hε : 0 ≤ ε) (hQ : 0 ≤ Q) (hQ1 : Q ≤ 1/4) (hCk : 0 ≤ Ck)
    (p m : ℕ)
    (hM0 : ∀ t, 0 < t → 0 ≤ M t)
    (hM : ∀ t, 0 < t → M t ≤ Ck*(1+(1/t)^p))
    (hCold : ∀ (Q : ℝ), 0 ≤ Q → Q ≤ 1/4 → ∀ m S,
      (∀ i ∈ S, 2*i ≤ m) →
      (∑ i ∈ S, envelopeCoefficient i * Q^i *
        (1+(1/(weight 1 i-weight 1 (m+1)))^p)) ≤ Cold)
    (hv : ∀ i ≤ m, v i ≤ ε*Q^i*envelopeCoefficient i) :
    (∑ i ∈ oldIndices m, 2*v i*M (weight 1 i-weight 1 (m+1))) ≤
      (2*Ck*Cold)*ε := by
  have hS (i : ℕ) (hi : i ∈ oldIndices m) : 2*i ≤ m := (Finset.mem_filter.mp hi).2
  calc
    _ ≤ ∑ i ∈ oldIndices m, (2*Ck*ε) *
        (envelopeCoefficient i * Q^i * (1+(1/(weight 1 i-weight 1 (m+1)))^p)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hip : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
      have ht := separated_weight_loss_pos 1 (by norm_num) i m (hS i hi)
      have hb0 := (envelopeCoefficient_pos i).le
      have hvm := mul_le_mul (mul_le_mul_of_nonneg_left (hv i hip) (by norm_num))
        (hM _ ht) (hM0 _ ht) (by positivity : 0 ≤ 2*(ε*Q^i*envelopeCoefficient i))
      convert hvm using 1 <;> ring
    _ = (2*Ck*ε) * ∑ i ∈ oldIndices m, envelopeCoefficient i * Q^i *
        (1+(1/(weight 1 i-weight 1 (m+1)))^p) := by rw [Finset.mul_sum]
    _ ≤ (2*Ck*ε)*Cold :=
      mul_le_mul_of_nonneg_left (hCold Q hQ hQ1 m (oldIndices m) hS) (by positivity)
    _ = _ := by ring

theorem late_history_bound {ε Q : ℝ} {v : ℕ → ℝ}
    (hε : 0 ≤ ε) (hQ : 0 ≤ Q) (hQ1 : Q ≤ 1/4) (m : ℕ)
    (hv : ∀ i ≤ m, v i ≤ ε*Q^i*envelopeCoefficient i) :
    (∑ i ∈ lateIndices m, 2*v i) / loss 1 m ≤ lateConstant*ε := by
  have hL : 0 < loss 1 m := loss_pos 1 (by norm_num) m
  have hS (i : ℕ) (hi : i ∈ lateIndices m) : m < 2*i := (Finset.mem_filter.mp hi).2
  have hsum : (∑ i ∈ lateIndices m, 2*v i) ≤
      2*ε*(∑ i ∈ lateIndices m, envelopeCoefficient i * Q^i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hip : i ≤ m := (Finset.mem_range.mp (Finset.mem_filter.mp hi).1).le
    have hh := mul_le_mul_of_nonneg_left (hv i hip) (by norm_num : (0:ℝ) ≤ 2)
    convert hh using 1 <;> ring
  calc
    _ ≤ (2*ε*(∑ i ∈ lateIndices m, envelopeCoefficient i*Q^i)) / loss 1 m :=
      div_le_div_of_nonneg_right hsum hL.le
    _ = (2*ε)*((∑ i ∈ lateIndices m, envelopeCoefficient i*Q^i)/loss 1 m) := by ring
    _ ≤ (2*ε)*(16*polynomialConstant 4) :=
      mul_le_mul_of_nonneg_left (late_envelope_sum_bound Q hQ hQ1 m (lateIndices m) hS) (by positivity)
    _ = _ := by unfold lateConstant; ring

/-- A single old-history constant works for every small perturbation and every
finite stopping time; it is derived from the actual polynomial kernel bound. -/
theorem exists_history_constant (Ck : ℝ) (hCk : 0 ≤ Ck) (p : ℕ) (M : ℝ → ℝ)
    (hM0 : ∀ t, 0 < t → 0 ≤ M t)
    (hM : ∀ t, 0 < t → M t ≤ Ck*(1+(1/t)^p)) :
    ∃ O : ℝ, 0 < O ∧ ∀ (ε Q : ℝ), 0 ≤ ε → 0 ≤ Q → Q ≤ 1/4 →
      ∀ (m : ℕ) (v : ℕ → ℝ),
      (∀ i ≤ m, v i ≤ ε*Q^i*envelopeCoefficient i) →
      (∑ i ∈ oldIndices m, 2*v i*M (weight 1 i-weight 1 (m+1))) ≤ O*ε := by
  obtain ⟨Cold,hCold,hbound⟩ := exists_uniform_old_envelope_bound p
  refine ⟨1+2*Ck*Cold, by positivity, ?_⟩
  intro ε Q hε hQ hQ1 m v hv
  have hh := old_history_bound hε hQ hQ1 hCk p m hM0 hM hbound hv
  nlinarith

end
end GenericStabilizer.PerturbationScalarFlow
