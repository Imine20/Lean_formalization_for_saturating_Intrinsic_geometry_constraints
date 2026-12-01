import IntrinsicCapacity.GraphOccupationIncrementMoment

/-!
# Uniform point moments of the actual compact occupation

The second half has actual density mass one, so the first half's sequential
bound alone controls the two-half compact expectation.  Summing actual tuples
then gives a graph-size-independent point moment bound.
-/

namespace CSSHilbert.NormalizedGraphMetric

open MeasureTheory FractionalDimension.CapacityMetric
open CSSHilbert.FiniteTentFields CSSHilbert.CompactTentKernel
open scoped BigOperators Classical
noncomputable section

def occupationPointConstant (p q : ℕ) (alpha beta Cb : ℝ) : ℝ :=
  ((2 * (8 : ℝ) ^ alpha) ^ p) ^ q *
    (kernelMassConstant Cb beta alpha (p : ℝ)) ^ q * (q.factorial : ℝ)

theorem twoHalfJointKernel_le_density_bound {V : Type*} [Fintype V] [MetricSpace V]
    (p q J : ℕ) (α ε C : ℝ) (hε : 0 < ε) (x : Fin q → V)
    (hC : ∀ z, fieldJointDensity p q J α ε x z ≤ C) (y : Fin q → Fin p → ℝ) :
    twoHalfJointKernel p q J α ε x y ≤ C := by
  let f := fieldJointDensity p q J α ε x
  have hf0 : ∀ z, 0 ≤ f z := vectorMatrixDensity_nonneg _ _ (fun _ => hε)
  have hfi : Integrable f := vectorMatrixDensity_integrable _ _ (fun _ => hε)
  have hf1 : (∫ z, f z) = 1 := integral_vectorMatrixDensity _ _ (fun _ => hε)
  have hnorm : (∫ z, |f (y - z)|) = 1 := by
    simp_rw [abs_of_nonneg (hf0 _)]
    rw [integral_sub_left_eq_self f volume y, hf1]
  have hb := abs_integral_bounded_mul_le volume f (fun z => f (y - z)) C
    (vectorMatrixDensity_measurable _ _) hf0 hC (hfi.comp_sub_left y)
  rw [hnorm, mul_one] at hb
  rw [twoHalfJointKernel_eq_convolution p q J α ε hε x y]
  exact (le_abs_self _).trans hb

/-- The actual occupation point moment is uniformly bounded at every target
point, including repeated tuples in its finite moment expansion. -/
theorem normalizedGraph_occupation_point_moment {n : ℕ} [MetricSpace (Fin n)]
    (G : SimpleGraph (Fin n)) (R beta Cb alpha epsilon : ℝ)
    (hmetric : ∀ x y, dist x y = normalizedDistance G R x y)
    (hn : 0 < n) (hR : 1 ≤ R) (hb : 1 < beta)
    (hscale : (n : ℝ) = R ^ beta) (hCb : 1 ≤ Cb)
    (hball : ∀ x (k : ℕ), 1 ≤ k → ((ambientBall G x k).card : ℝ) ≤ Cb * (k : ℝ) ^ beta)
    (p q J : ℕ) (hp : 1 ≤ p) (ha : 1 ≤ alpha) (hgap : alpha * (p : ℝ) < beta)
    (he : 1 / R ≤ epsilon) (he1 : epsilon ≤ 1)
    (hfine : dyadicRadius J ≤ (1 / R) / 8) (y : Fin p → ℝ) :
    (∫ ξ, compactOccupation epsilon (twoHalfField p J alpha ξ) y ^ q
      ∂(vectorCoefficientLaw p J (Fin n)).prod (vectorCoefficientLaw p J (Fin n))) ≤
      occupationPointConstant p q alpha beta Cb := by
  have hRp : 0 < R := by linarith
  have hell : 0 < 1 / R := one_div_pos.mpr hRp
  have hell1 : 1 / R ≤ 1 := (div_le_iff₀ hRp).mpr (by linarith)
  have he0 : 0 < epsilon := hell.trans_le he
  have ha0 : 0 < alpha := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hp)
  let H : ℝ := 2 * (8 : ℝ) ^ alpha
  let A : ℝ := (H ^ p) ^ q
  let F : (Fin q → Fin n) → ℝ := fun x =>
    tupleKernelWeight (normalizedDistance G R) (regularizedKernel alpha epsilon (p : ℝ)) q x
  have hA0 : 0 ≤ A := pow_nonneg (pow_nonneg
    (mul_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num) alpha)) p) q
  have htuple (x : Fin q → Fin n) : twoHalfJointKernel p q J alpha epsilon x (fun _ => y) ≤ A * F x := by
    let d := prefixDistance (normalizedDistance G R) x
    have hsup : ∀ z, fieldJointDensity p q J alpha epsilon x z ≤
        ∏ i, (H / max epsilon (d i ^ alpha)) ^ p := by
      intro z
      rw [fieldJointDensity_eq_observation]
      exact vectorObservation_density_of_metric_separation p q J alpha epsilon (1 / R)
        ha0 he0 hell hfine x z d
        (prefixDistance_nonneg _ (normalizedDistance_nonneg G R hRp) x)
        (prefixDistance_le_one _ (normalizedDistance_le_one G R) x)
        (prefixDistance_resolved _ _ hell1 (normalizedDistance_resolved G R hR) x)
        (fun i j hj => calc
          d i ≤ normalizedDistance G R (x j) (x i) := prefixDistance_le _ x i j hj
          _ = normalizedDistance G R (x i) (x j) := normalizedDistance_comm G R _ _
          _ = dist (x i) (x j) := (hmetric _ _).symm)
    have ht := twoHalfJointKernel_le_density_bound p q J alpha epsilon _ he0 x hsup (fun _ => y)
    rw [density_product_eq_kernel p H alpha epsilon he0 d] at ht
    have hk : kernelScaleProduct alpha epsilon (p : ℝ) d = F x :=
      prod_kernel_prefixDistance _ _ (regularizedKernel_one alpha epsilon (p : ℝ) he1) q x
    rw [hk] at ht
    exact ht
  have hsum := normalizedGraph_tuple_kernel_sum G R beta Cb alpha epsilon (p : ℝ)
    hn hR hb hscale hCb hball ha hp0 hgap he q
  rw [compactOccupation_point_moment p q J alpha epsilon he0 y]
  calc
    _ ≤ (∑ x : Fin q → Fin n, A * F x) / (n : ℝ) ^ q :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => htuple x)) (pow_nonneg hn0.le q)
    _ = A * ((∑ x : Fin q → Fin n, F x) / (n : ℝ) ^ q) := by
      rw [← Finset.mul_sum]
      ring
    _ ≤ A * ((kernelMassConstant Cb beta alpha (p : ℝ)) ^ q * (q.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left hsum hA0
    _ = _ := by dsimp only [A, H, occupationPointConstant]; ring

end
end CSSHilbert.NormalizedGraphMetric
