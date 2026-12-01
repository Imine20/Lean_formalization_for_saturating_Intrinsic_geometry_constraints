import IntrinsicCapacity.GraphOccupationPointMoment
import IntrinsicCapacity.CompactOccupationIntegrability
import IntrinsicCapacity.FiniteGridSample
import IntrinsicCapacity.FiniteGridDecay

/-!
# An actual finite-field sample with uniformly bounded occupation on a cube

All moments and integrability premises of finite grid selection are supplied
by the proved concrete normalized-graph field.  The final cube bound depends
only on fixed geometric and exponent data, not n, R, epsilon, or scale depth.
Any actual almost-sure coefficient event is retained by the selected sample.
-/

namespace CSSHilbert.NormalizedGraphMetric

open MeasureTheory FractionalDimension.CapacityMetric
open CSSHilbert.FiniteTentFields CSSHilbert.CompactTentKernel CSSHilbert.FiniteTargetGrid
open scoped BigOperators
noncomputable section

def occupationCubeConstant (p q : ℕ) (alpha beta Cb gamma a b B r : ℝ) : ℝ :=
  let C := gridBudgetConstant p q (occupationPointConstant p q alpha beta Cb)
    (occupationIncrementConstant p q alpha beta Cb gamma a b * B ^ (gamma * (q : ℝ)))
    ((1 / 2 : ℝ) ^ (gamma * (q : ℝ))) r
  (C + 1) + (C + 1) / (1 - r) + 1

theorem normalizedGraph_exists_cube_occupation_sample {n : ℕ} [MetricSpace (Fin n)]
    (G : SimpleGraph (Fin n)) (R beta Cb alpha epsilon gamma a b B r : ℝ)
    (hmetric : ∀ x y, dist x y = normalizedDistance G R x y)
    (hn : 0 < n) (hR : 1 ≤ R) (hb : 1 < beta)
    (hscale : (n : ℝ) = R ^ beta) (hCb : 1 ≤ Cb)
    (hball : ∀ x (k : ℕ), 1 ≤ k → ((ambientBall G x k).card : ℝ) ≤ Cb * (k : ℝ) ^ beta)
    (p q J : ℕ) (hp : 1 ≤ p) (hq : 2 ≤ q) (hqeven : Even q)
    (ha : 1 ≤ alpha) (hgamma : 0 < gamma) (hgamma1 : gamma ≤ 1) (hab : a.HolderConjugate b)
    (hgap0 : alpha * (p : ℝ) < beta) (hgap1 : alpha * ((p : ℝ) * a) < beta)
    (hgap2 : alpha * (2 * (gamma * b)) < beta)
    (he : 1 / R ≤ epsilon) (he1 : epsilon ≤ 1)
    (hfine : dyadicRadius J ≤ (1 / R) / 8) (hB : 0 < B) (hr : 0 < r) (hr1 : r < 1)
    (hratio : gridBudgetRatio p q ((1 / 2 : ℝ) ^ (gamma * (q : ℝ))) r < 1)
    (P : ((Fin p → CoefficientIndex J (Fin n) → ℝ) × (Fin p → CoefficientIndex J (Fin n) → ℝ)) → Prop)
    (hP : ∀ᵐ ξ ∂(vectorCoefficientLaw p J (Fin n)).prod (vectorCoefficientLaw p J (Fin n)), P ξ) :
    ∃ ξ, P ξ ∧ ∀ y : Fin p → ℝ, (∀ i, -B ≤ y i ∧ y i ≤ B) →
      compactOccupation epsilon (twoHalfField p J alpha ξ) y ≤
        occupationCubeConstant p q alpha beta Cb gamma a b B r := by
  have hRp : 0 < R := by linarith
  have he0 : 0 < epsilon := (one_div_pos.mpr hRp).trans_le he
  let μ := (vectorCoefficientLaw p J (Fin n)).prod (vectorCoefficientLaw p J (Fin n))
  let f := fun ξ y => compactOccupation epsilon (twoHalfField p J alpha ξ : Fin n → Fin p → ℝ) y
  let M0 := occupationPointConstant p q alpha beta Cb
  let MI := occupationIncrementConstant p q alpha beta Cb gamma a b
  let s : ℝ := gamma * (q : ℝ)
  have hpoint (y : Fin p → ℝ) : (∫ ξ, f ξ y ^ q ∂μ) ≤ M0 :=
    normalizedGraph_occupation_point_moment G R beta Cb alpha epsilon hmetric hn hR hb hscale hCb hball
      p q J hp ha hgap0 he he1 hfine y
  have hinc (y h : Fin p → ℝ) (D : ℝ) (hD0 : 0 ≤ D) (hD : ∀ i, |h i| ≤ D) :
      (∫ ξ, |f ξ (y - h) - f ξ y| ^ q ∂μ) ≤ MI * D ^ s :=
    normalizedGraph_occupation_increment_moment G R beta Cb alpha epsilon gamma a b
      hmetric hn hR hb hscale hCb hball p q J hp hq hqeven ha hgamma hgamma1 hab
      hgap1 hgap2 he he1 hfine y h D hD0 hD
  have hM0 : 0 ≤ M0 := (integral_nonneg (fun ξ =>
    pow_nonneg (compactOccupation_nonneg epsilon he0 _ _) q)).trans (hpoint 0)
  have hMI : 0 ≤ MI := by
    have hh := hinc 0 0 1 (by norm_num) (by intro i; simp)
    have hz : 0 ≤ (∫ ξ, |f ξ (0 - 0) - f ξ 0| ^ q ∂μ) :=
      integral_nonneg (fun ξ => pow_nonneg (abs_nonneg _) q)
    simpa only [Real.one_rpow, mul_one] using hz.trans hh
  let M1 := MI * B ^ s
  let sigma := (1 / 2 : ℝ) ^ s
  let L := (p : ℝ) / epsilon ^ (p + 1)
  have hM1 : 0 ≤ M1 := mul_nonneg hMI (Real.rpow_nonneg hB.le s)
  have hsigma : 0 ≤ sigma := Real.rpow_nonneg (by norm_num) s
  have hL : 0 ≤ L := div_nonneg (Nat.cast_nonneg _) (pow_nonneg he0.le _)
  refine exists_cube_bounded_sample μ P hP B hB f L hL ?_ q (by omega)
    M0 M1 sigma r hM0 hM1 hsigma hr hr1 hratio ?_ ?_ ?_ ?_
  · intro ξ _ y z D hD
    have hh := compactOccupation_target_lipschitz hn epsilon he0 (twoHalfField p J alpha ξ) y z D hD
    simpa only [f, L, div_mul_eq_mul_div] using hh
  · intro v
    exact actual_compactOccupation_power_integrable p q J hn alpha epsilon he0 (gridPoint B 0 v)
  · intro j v
    exact actual_compactOccupation_increment_power_integrable p q J hn alpha epsilon he0
      (gridPoint B (j + 1) v) (gridPoint B j (gridParent v))
  · intro v
    have heq : (fun ξ => |f ξ (gridPoint B 0 v)| ^ q) = (fun ξ => f ξ (gridPoint B 0 v) ^ q) := by
      funext ξ
      rw [abs_of_nonneg (compactOccupation_nonneg epsilon he0 _ _)]
    rw [heq]
    exact hpoint _
  · intro j v
    let y := gridPoint B j (gridParent v)
    let z := gridPoint B (j + 1) v
    let D := 2 * B / (2 : ℝ) ^ (j + 1)
    have hD0 : 0 ≤ D := by dsimp only [D]; positivity
    have hD : ∀ i, |(y - z) i| ≤ D := by
      intro i
      change |y i - z i| ≤ D
      rw [abs_sub_comm]
      exact gridPoint_parent_distance B hB.le v i
    have hh := hinc y (y - z) D hD0 hD
    have hz : y - (y - z) = z := by abel
    rw [hz] at hh
    have hpwr : D ^ s = B ^ s * sigma ^ j := grid_step_rpow B s hB.le j
    rw [hpwr] at hh
    simpa only [M1, mul_assoc] using hh

end
end CSSHilbert.NormalizedGraphMetric
