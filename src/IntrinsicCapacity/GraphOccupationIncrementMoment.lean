import IntrinsicCapacity.ActualOccupationMoments
import IntrinsicCapacity.OccupationKernelAlgebra

/-!
# Uniform increment moments of the actual normalized-graph occupation

Both nearest-distance lists are the actual minima from the graph.  The actual
two-half moment identity and tuple density estimate are combined with the
proved normalized graph kernel sums.  The resulting constant is independent
of graph size, finite scale depth, and smoothing scale.
-/

namespace CSSHilbert.NormalizedGraphMetric

open MeasureTheory FractionalDimension.CapacityMetric
open CSSHilbert.FiniteTentFields CSSHilbert.CompactTentKernel
open scoped BigOperators Classical
noncomputable section

def occupationIncrementConstant (p q : ℕ) (alpha beta Cb gamma a b : ℝ) : ℝ :=
  ((2 * (8 : ℝ) ^ alpha) ^ p * (2 * (p : ℝ)) * (2 * (8 : ℝ) ^ alpha) ^ gamma) ^ q *
    (((kernelMassConstant Cb beta alpha ((p : ℝ) * a)) ^ q * (q.factorial : ℝ)) / a +
      ((q : ℝ) ^ q * (kernelMassConstant Cb beta alpha (2 * (gamma * b))) ^ q) / b)

/-- The normalized graph has no nonzero distance below its genuine mesh. -/
theorem normalizedDistance_resolved {n : ℕ} (G : SimpleGraph (Fin n)) (R : ℝ) (hR : 1 ≤ R)
    (x y : Fin n) : normalizedDistance G R x y = 0 ∨ 1 / R ≤ normalizedDistance G R x y := by
  by_cases hxy : x = y
  · subst y
    exact Or.inl (normalizedDistance_self G R x)
  · exact Or.inr (normalizedDistance_minimum G R hR hxy)

/-- A genuine uniform occupation increment moment for the constructed random
field, with the exact target-space power γq. -/
theorem normalizedGraph_occupation_increment_moment {n : ℕ} [MetricSpace (Fin n)]
    (G : SimpleGraph (Fin n)) (R beta Cb alpha epsilon gamma a b : ℝ)
    (hmetric : ∀ x y, dist x y = normalizedDistance G R x y)
    (hn : 0 < n) (hR : 1 ≤ R) (hb : 1 < beta)
    (hscale : (n : ℝ) = R ^ beta) (hCb : 1 ≤ Cb)
    (hball : ∀ x (k : ℕ), 1 ≤ k → ((ambientBall G x k).card : ℝ) ≤ Cb * (k : ℝ) ^ beta)
    (p q J : ℕ) (hp : 1 ≤ p) (hq : 2 ≤ q) (hqeven : Even q)
    (ha : 1 ≤ alpha) (hgamma : 0 < gamma) (hgamma1 : gamma ≤ 1) (hab : a.HolderConjugate b)
    (hgap1 : alpha * ((p : ℝ) * a) < beta)
    (hgap2 : alpha * (2 * (gamma * b)) < beta)
    (he : 1 / R ≤ epsilon) (he1 : epsilon ≤ 1)
    (hfine : dyadicRadius J ≤ (1 / R) / 8)
    (y h : Fin p → ℝ) (D : ℝ) (hD0 : 0 ≤ D) (hD : ∀ i, |h i| ≤ D) :
    (∫ ξ, |compactOccupation epsilon (twoHalfField p J alpha ξ) (y - h) -
      compactOccupation epsilon (twoHalfField p J alpha ξ) y| ^ q
      ∂(vectorCoefficientLaw p J (Fin n)).prod (vectorCoefficientLaw p J (Fin n))) ≤
      occupationIncrementConstant p q alpha beta Cb gamma a b * D ^ (gamma * (q : ℝ)) := by
  have hRp : 0 < R := by linarith
  have hell : 0 < 1 / R := one_div_pos.mpr hRp
  have hell1 : 1 / R ≤ 1 := (div_le_iff₀ hRp).mpr (by linarith)
  have he0 : 0 < epsilon := hell.trans_le he
  have ha0 : 0 < alpha := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hp)
  let H : ℝ := 2 * (8 : ℝ) ^ alpha
  let P : ℝ := (H ^ p * (2 * (p : ℝ)) * H ^ gamma) ^ q * (D ^ gamma) ^ q
  let F : (Fin q → Fin n) → ℝ := fun x =>
    kernelScaleProduct alpha epsilon (p : ℝ) (prefixDistance (normalizedDistance G R) x) *
      kernelScaleProduct alpha epsilon gamma (nearestOtherDistance (normalizedDistance G R) x)
  have hH0 : 0 ≤ H := mul_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num) alpha)
  have hP0 : 0 ≤ P := by
    apply mul_nonneg
    · apply pow_nonneg
      exact mul_nonneg (mul_nonneg (pow_nonneg hH0 p) (by positivity)) (Real.rpow_nonneg hH0 gamma)
    · exact pow_nonneg (Real.rpow_nonneg hD0 gamma) q
  have htuple (x : Fin q → Fin n) :
      |mixedDifference q (fun _ => h) (twoHalfJointKernel p q J alpha epsilon x) (fun _ => y)| ≤ P * F x := by
    let d := prefixDistance (normalizedDistance G R) x
    let e := nearestOtherDistance (normalizedDistance G R) x
    have hbound := abs_mixedDifference_twoHalfJointKernel_le p q J hp alpha epsilon (1 / R)
      ha0 he0 hell hfine x d e
      (prefixDistance_nonneg _ (normalizedDistance_nonneg G R hRp) x)
      (prefixDistance_le_one _ (normalizedDistance_le_one G R) x)
      (prefixDistance_resolved _ _ hell1 (normalizedDistance_resolved G R hR) x)
      (fun i j hj => calc
        d i ≤ normalizedDistance G R (x j) (x i) := prefixDistance_le _ x i j hj
        _ = normalizedDistance G R (x i) (x j) := normalizedDistance_comm G R _ _
        _ = dist (x i) (x j) := (hmetric _ _).symm)
      (nearestOtherDistance_nonneg _ (normalizedDistance_nonneg G R hRp) x)
      (nearestOtherDistance_le_one _ (normalizedDistance_le_one G R) x)
      (nearestOtherDistance_resolved _ _ hell1 (normalizedDistance_resolved G R hR) x)
      (fun i j hj => (nearestOtherDistance_le _ x i j hj).trans_eq (hmetric _ _).symm)
      (fun _ => h) (fun _ => D) (fun _ => hD0) (fun _ => hD) gamma hgamma hgamma1 (fun _ => y)
    rw [tuple_density_factors_eq p H D alpha epsilon gamma hH0 hD0 he0 d e] at hbound
    exact hbound
  have hsum := normalizedGraph_mixed_kernel_sum G R beta Cb alpha epsilon (p : ℝ) gamma a b
    hn hR hb hscale hCb hball ha hp0 hgamma hab hgap1 hgap2 he he1 q hq
  rw [compactOccupation_increment_moment p q J hqeven alpha epsilon he0 y h]
  calc
    _ ≤ (∑ x : Fin q → Fin n, P * F x) / (n : ℝ) ^ q :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ =>
        (le_abs_self _).trans (htuple x))) (pow_nonneg hn0.le q)
    _ = P * ((∑ x : Fin q → Fin n, F x) / (n : ℝ) ^ q) := by
      rw [← Finset.mul_sum]
      ring
    _ ≤ P * (((kernelMassConstant Cb beta alpha ((p : ℝ) * a)) ^ q * (q.factorial : ℝ)) / a +
        ((q : ℝ) ^ q * (kernelMassConstant Cb beta alpha (2 * (gamma * b))) ^ q) / b) :=
      mul_le_mul_of_nonneg_left hsum hP0
    _ = _ := by
      dsimp only [P, H, occupationIncrementConstant]
      rw [rpow_pow_eq_mul D gamma hD0 q]
      ring

end
end CSSHilbert.NormalizedGraphMetric
