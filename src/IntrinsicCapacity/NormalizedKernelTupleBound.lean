import IntrinsicCapacity.NearestKernelTuples

/-! Concrete normalized graph tuple moments, with no independent geometric
or nearest-neighbor certificates as input. -/
namespace CSSHilbert.NormalizedGraphMetric
open FractionalDimension.CapacityMetric
open scoped BigOperators Classical
noncomputable section

def kernelMassConstant (Cb beta alpha z : ℝ) : ℝ :=
  1 + (Cb * 2^beta) * 2^(alpha*z) / (1-(1/2 : ℝ)^(beta-alpha*z))

theorem kernelMassConstant_ge_one (Cb beta alpha z : ℝ)
    (hCb : 0 ≤ Cb) (hgap : alpha*z < beta) :
    1 ≤ kernelMassConstant Cb beta alpha z := by
  have hpow : (1/2 : ℝ)^(beta-alpha*z) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hgap)
  have hn : 0 ≤ (Cb*2^beta)*2^(alpha*z) :=
    mul_nonneg (mul_nonneg hCb (Real.rpow_nonneg (by norm_num) _))
      (Real.rpow_nonneg (by norm_num) _)
  have hd := div_nonneg hn (sub_nonneg.mpr hpow.le)
  unfold kernelMassConstant
  linarith

theorem regularizedKernel_nonneg (alpha epsilon z r : ℝ) (he : 0 ≤ epsilon) :
    0 ≤ regularizedKernel alpha epsilon z r :=
  Real.rpow_nonneg (he.trans (le_max_left _ _)) _

/-- The normalized moment of the actual nearest-predecessor product is bounded
uniformly in graph size, depth and smoothing scale; repeated vertices remain
in the summation. -/
theorem normalizedGraph_tuple_kernel_sum {n : ℕ} (G : SimpleGraph (Fin n))
    (R beta Cb alpha epsilon z : ℝ)
    (hn : 0 < n) (hR : 1 ≤ R) (hb : 1 < beta)
    (hscale : (n : ℝ) = R^beta) (hCb : 1 ≤ Cb)
    (hball : ∀ x (k : ℕ), 1 ≤ k →
      ((ambientBall G x k).card : ℝ) ≤ Cb * (k : ℝ)^beta)
    (ha : 1 ≤ alpha) (hz : 0 < z) (hgap : alpha*z < beta)
    (he : 1/R ≤ epsilon) (q : ℕ) :
    (∑ x : Fin q → Fin n,
      tupleKernelWeight (normalizedDistance G R) (regularizedKernel alpha epsilon z) q x) /
        (n : ℝ)^q ≤ (kernelMassConstant Cb beta alpha z)^q * (q.factorial : ℝ) := by
  have hRp : 0 < R := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have he0 : 0 ≤ epsilon := (one_div_pos.mpr hRp).le.trans he
  have hC := kernelMassConstant_ge_one Cb beta alpha z (by linarith) hgap
  have hrow : ∀ x : Fin n,
      (∑ y : Fin n, regularizedKernel alpha epsilon z (normalizedDistance G R x y)) ≤
        (n : ℝ) * kernelMassConstant Cb beta alpha z := by
    intro x
    have hm := normalizedGraph_kernel_sum G R beta Cb alpha epsilon z
      hn hR hb hscale hCb hball ha hz hgap he x
    have hmul := (div_le_iff₀ hn0).mp hm
    simpa only [kernelMassConstant, mul_comm] using hmul
  have hsum := tupleKernelWeight_sum_le (normalizedDistance G R)
    (regularizedKernel alpha epsilon z)
    (fun r => regularizedKernel_nonneg alpha epsilon z r he0)
    (kernelMassConstant Cb beta alpha z) hC hrow q
  apply (div_le_iff₀ (pow_pos hn0 q)).mpr
  nlinarith [hsum]

end
end CSSHilbert.NormalizedGraphMetric
