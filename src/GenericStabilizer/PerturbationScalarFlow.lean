import GenericStabilizer.PerturbationScalarStep
import GenericStabilizer.PerturbationEnvelopeKernels

/-! A finite scalar induction for the actual normal-form recurrence. Historical
kernel estimates are supplied separately and proved from the geometric envelope. -/
namespace GenericStabilizer.PerturbationScalarFlow
open PerturbationWeightSchedule
open scoped BigOperators
noncomputable section

def diagonalConstant : ℝ := 4 * polynomialConstant 2
def lateConstant : ℝ := 32 * polynomialConstant 4
def remainderConstant (C : ℝ) : ℝ :=
  C * (6 * polynomialConstant 4 + diagonalConstant * (4 * polynomialConstant 4))
def contractionConstant (C O : ℝ) : ℝ :=
  1 + (8*diagonalConstant + remainderConstant C) +
    (O + 24*lateConstant + 3*remainderConstant C)

theorem diagonalConstant_pos : 0 < diagonalConstant := by
  exact mul_pos (by norm_num) (polynomialConstant_pos 2)
theorem lateConstant_pos : 0 < lateConstant := by
  exact mul_pos (by norm_num) (polynomialConstant_pos 4)
theorem remainderConstant_nonneg {C : ℝ} (hC : 0 ≤ C) : 0 ≤ remainderConstant C := by
  unfold remainderConstant
  have := diagonalConstant_pos
  have := polynomialConstant_pos 4
  positivity

theorem contractionConstant_bounds {C O : ℝ} (hC : 0 ≤ C) (hO : 0 ≤ O) :
    0 < contractionConstant C O ∧
    8*diagonalConstant + remainderConstant C ≤ contractionConstant C O ∧
    O + 24*lateConstant + 3*remainderConstant C ≤ contractionConstant C O := by
  unfold contractionConstant
  have := diagonalConstant_pos
  have := lateConstant_pos
  have := remainderConstant_nonneg hC
  constructor
  · positivity
  constructor <;> linarith

/-- Only the explicitly computed scalar inequalities of one physical step. -/
structure Recurrence (ε C : ℝ) (v w d R vp old late : ℕ → ℝ) : Prop where
  v_zero : v 0 ≤ ε
  w_zero : w 0 ≤ ε
  d_zero : d 0 ≤ 0
  w_nonneg : ∀ m, 0 ≤ w m
  remainder : ∀ m, R m ≤ C *
    (w m * (v m + w m) / loss 1 m + d m * (w m)^2 / (loss 1 m)^2)
  untruncated : ∀ m, vp m ≤ 8 * d m * w m / loss 1 m + R m
  perturbation : ∀ m, v (m+1) ≤ vp m
  offDiagonal : ∀ m, w (m+1) ≤ old m * w m +
    24 * late m * w m / loss 1 m + 3 * R m
  diagonal : ∀ m, d (m+1) ≤ d m + 2*v m

variable (ε C O : ℝ) (v w d R vp old late : ℕ → ℝ)
variable (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hC : 0 ≤ C) (hO : 0 ≤ O)
variable (hQ : contractionConstant C O * ε ≤ 1/4)
variable (hrec : Recurrence ε C v w d R vp old late)
variable (hold : ∀ m, (∀ i ≤ m,
  v i ≤ ε * (contractionConstant C O * ε)^i * envelopeCoefficient i) → old m ≤ O*ε)
variable (hlate : ∀ m, (∀ i ≤ m,
  v i ≤ ε * (contractionConstant C O * ε)^i * envelopeCoefficient i) →
  late m / loss 1 m ≤ lateConstant*ε)

include hε hε1 hC hO hQ hrec hold hlate in
/-- Uniform envelopes at every finite stopping time, with the diagonal bound
retained as an actual finite sum for the next induction step. -/
theorem flow_envelopes (m : ℕ) :
    w m ≤ ε*(contractionConstant C O*ε)^m ∧
    v m ≤ ε*(contractionConstant C O*ε)^m*envelopeCoefficient m ∧
    d m ≤ 2*ε*(∑ i ∈ Finset.range m, envelopeCoefficient i * (contractionConstant C O*ε)^i) := by
  let Q := contractionConstant C O*ε
  have hK := contractionConstant_bounds hC hO
  have hQ0 : 0 ≤ Q := mul_nonneg hK.1.le hε
  change w m ≤ ε*Q^m ∧ v m ≤ ε*Q^m*envelopeCoefficient m ∧
    d m ≤ 2*ε*(∑ i ∈ Finset.range m, envelopeCoefficient i * Q^i)
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => simpa using And.intro hrec.w_zero (And.intro hrec.v_zero hrec.d_zero)
    | succ m =>
      have hm := ih m (Nat.lt_succ_self m)
      have hvall (i : ℕ) (hi : i ≤ m) : v i ≤ ε*Q^i*envelopeCoefficient i :=
        (ih i (Nat.lt_succ_of_le hi)).2.1
      have hd : d m ≤ diagonalConstant*ε := by
        have hs := envelope_sum_le Q hQ0 hQ (Finset.range m)
        have hh := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2*ε)
        unfold diagonalConstant
        nlinarith [hm.2.2]
      have hloss : 0 < loss 1 m := loss_pos 1 (by norm_num) m
      have hρ : 1 ≤ 1/loss 1 m := by
        exact (le_div_iff₀ hloss).mpr (by simpa using unit_loss_le_one m)
      have hnl := nonlinear_loss_bounds Q hQ0 hQ m
      have hR : R m ≤ remainderConstant C * ε^2 * Q^m := by
        apply remainder_le hε hε1 (pow_nonneg hQ0 m) (envelopeCoefficient_pos m).le
          (one_div_pos.mpr hloss).le hC diagonalConstant_pos.le
          (by have := polynomialConstant_pos 4; positivity)
          (hrec.w_nonneg m) hm.2.1 hm.1 hd
        · simpa only [div_eq_mul_inv, one_mul, mul_assoc] using hnl.1
        · simpa only [div_eq_mul_inv, one_mul, inv_pow] using hnl.2
        · convert hrec.remainder m using 1 <;> ring
      have hvp : vp m ≤ ε*Q^(m+1)*envelopeCoefficient (m+1) := by
        have hh := scalar_step_v_le hε (pow_nonneg hQ0 m) hρ
          diagonalConstant_pos.le (remainderConstant_nonneg hC) (hrec.w_nonneg m)
          hd hm.1 hR hK.2.1 (by
            convert hrec.untruncated m using 1 <;> ring)
        convert hh using 1 <;> simp only [envelopeCoefficient_succ, pow_succ, Q] <;> ring
      have hws : w (m+1) ≤ ε*Q^(m+1) := by
        have hh := scalar_step_w_le hε (pow_nonneg hQ0 m) hO lateConstant_pos.le
          (hrec.w_nonneg m) hm.1 (hold m hvall)
          (by simpa only [div_eq_mul_inv, one_mul] using hlate m hvall)
          hR hK.2.2 (by convert hrec.offDiagonal m using 1 <;> ring)
        convert hh using 1 <;> simp only [pow_succ, Q] <;> ring
      refine ⟨hws, (hrec.perturbation m).trans hvp, ?_⟩
      rw [Finset.sum_range_succ]
      have hh := hrec.diagonal m
      nlinarith [hm.2.2, hm.2.1]

include hε hε1 hC hO hQ hrec hold hlate in
theorem diagonal_uniform (m : ℕ) : d m ≤ diagonalConstant*ε := by
  have hm := (flow_envelopes ε C O v w d R vp old late hε hε1 hC hO hQ hrec hold hlate m).2.2
  have hK := contractionConstant_bounds hC hO
  have hs := envelope_sum_le (contractionConstant C O*ε) (mul_nonneg hK.1.le hε)
    hQ (Finset.range m)
  have hh := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2*ε)
  unfold diagonalConstant
  nlinarith

end
end GenericStabilizer.PerturbationScalarFlow
