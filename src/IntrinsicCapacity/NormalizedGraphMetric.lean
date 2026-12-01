import IntrinsicCapacity.CapacityMetric
import IntrinsicCapacity.FiniteTentFields

/-!
# The actual bounded normalized metric on a possibly disconnected graph

Unreachable pairs have distance one.  On one connected component the distance
is the minimum of the rescaled graph distance and one.  This realizes the
manuscript's normalization without interpreting the natural-valued graph
`dist` as infinity outside a component.
-/

namespace CSSHilbert.NormalizedGraphMetric

open FractionalDimension.CapacityMetric
noncomputable section
variable {V : Type*}

/-- The exact normalized extended graph metric, expressed as a real metric. -/
def normalizedDistance (G : SimpleGraph V) (R : ℝ) (x y : V) : ℝ := by
  classical
  exact if G.Reachable x y then min ((G.dist x y : ℝ) / R) 1 else 1

theorem normalizedDistance_nonneg (G : SimpleGraph V) (R : ℝ) (hR : 0 < R) (x y : V) :
    0 ≤ normalizedDistance G R x y := by
  classical
  unfold normalizedDistance
  split_ifs
  · exact le_min (div_nonneg (Nat.cast_nonneg _) hR.le) (by norm_num)
  · norm_num

theorem normalizedDistance_le_one (G : SimpleGraph V) (R : ℝ) (x y : V) :
    normalizedDistance G R x y ≤ 1 := by
  classical
  unfold normalizedDistance
  split_ifs
  · exact min_le_right _ _
  · exact le_rfl

@[simp] theorem normalizedDistance_self (G : SimpleGraph V) (R : ℝ) (x : V) :
    normalizedDistance G R x x = 0 := by
  simp [normalizedDistance, SimpleGraph.Reachable.refl]

theorem normalizedDistance_comm (G : SimpleGraph V) (R : ℝ) (x y : V) :
    normalizedDistance G R x y = normalizedDistance G R y x := by
  classical
  unfold normalizedDistance
  rw [SimpleGraph.reachable_comm, SimpleGraph.dist_comm]

private theorem min_one_add_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min (a + b) 1 ≤ min a 1 + min b 1 := by
  by_cases ha1 : a ≤ 1
  · rw [min_eq_left ha1]
    by_cases hb1 : b ≤ 1
    · rw [min_eq_left hb1]
      exact min_le_left _ _
    · rw [min_eq_right (le_of_not_ge hb1)]
      exact (min_le_right _ _).trans (by linarith)
  · rw [min_eq_right (le_of_not_ge ha1)]
    exact (min_le_right _ _).trans (by
      have h := le_min hb (by norm_num : (0 : ℝ) ≤ 1)
      linarith)

theorem normalizedDistance_triangle (G : SimpleGraph V) (R : ℝ) (hR : 0 < R) (x y z : V) :
    normalizedDistance G R x z ≤ normalizedDistance G R x y + normalizedDistance G R y z := by
  classical
  by_cases hxy : G.Reachable x y
  · by_cases hyz : G.Reachable y z
    · have hxz := hxy.trans hyz
      simp only [normalizedDistance, hxy, hyz, hxz, ite_true]
      have htri : (G.dist x z : ℝ) ≤ (G.dist x y : ℝ) + (G.dist y z : ℝ) := by
        exact_mod_cast hxy.dist_triangle_left z
      have hdiv := div_le_div_of_nonneg_right htri hR.le
      rw [add_div] at hdiv
      exact (min_le_min_right 1 hdiv).trans (min_one_add_le _ _
        (div_nonneg (Nat.cast_nonneg _) hR.le) (div_nonneg (Nat.cast_nonneg _) hR.le))
    · have hnonneg := normalizedDistance_nonneg G R hR x y
      have htop := normalizedDistance_le_one G R x z
      simp only [normalizedDistance, hyz, ite_false] at *
      linarith
  · have hnonneg := normalizedDistance_nonneg G R hR y z
    have htop := normalizedDistance_le_one G R x z
    simp only [normalizedDistance, hxy, ite_false] at *
    linarith

theorem normalizedDistance_pos_of_ne (G : SimpleGraph V) (R : ℝ) (hR : 0 < R)
    {x y : V} (hxy : x ≠ y) : 0 < normalizedDistance G R x y := by
  classical
  unfold normalizedDistance
  split_ifs with hr
  · apply lt_min
    · exact div_pos (by exact_mod_cast hr.pos_dist_of_ne hxy) hR
    · norm_num
  · norm_num

/-- This is an actual `MetricSpace`, available to the proved finite-net construction. -/
def graphMetric (G : SimpleGraph V) (R : ℝ) (hR : 0 < R) : MetricSpace V where
  dist := normalizedDistance G R
  dist_self := normalizedDistance_self G R
  dist_comm := normalizedDistance_comm G R
  dist_triangle := normalizedDistance_triangle G R hR
  eq_of_dist_eq_zero := by
    intro x y he
    by_contra hxy
    have hpos := normalizedDistance_pos_of_ne G R hR hxy
    linarith

theorem normalizedDistance_edge (G : SimpleGraph V) (R : ℝ) (hR : 1 ≤ R)
    {x y : V} (hxy : G.Adj x y) : normalizedDistance G R x y = 1 / R := by
  have hRpos : 0 < R := by linarith
  simp only [normalizedDistance, hxy.reachable, ite_true, SimpleGraph.dist_eq_one_iff_adj.mpr hxy,
    Nat.cast_one]
  exact min_eq_left ((div_le_iff₀ hRpos).mpr (by simpa using hR))

theorem normalizedDistance_minimum (G : SimpleGraph V) (R : ℝ) (hR : 1 ≤ R)
    {x y : V} (hxy : x ≠ y) : 1 / R ≤ normalizedDistance G R x y := by
  classical
  have hRpos : 0 < R := by linarith
  have hsmall : 1 / R ≤ 1 := (div_le_iff₀ hRpos).mpr (by simpa using hR)
  unfold normalizedDistance
  split_ifs with hr
  · apply le_min _ hsmall
    apply div_le_div_of_nonneg_right _ hRpos.le
    exact_mod_cast hr.pos_dist_of_ne hxy
  · exact hsmall

/-- Below the truncation radius, normalized metric balls are exactly original
component balls at the rescaled radius. -/
theorem normalizedDistance_le_iff {N : ℕ} (G : SimpleGraph (Fin N)) (R : ℝ)
    (hR : 0 < R) (x y : Fin N) (r : ℝ) (hr : r < 1) :
    normalizedDistance G R x y ≤ r ↔ InBall G x y (R * r) := by
  classical
  by_cases hreach : G.Reachable x y
  · simp only [normalizedDistance, hreach, ite_true, InBall, true_and]
    rw [min_le_iff]
    constructor
    · rintro (h | h)
      · have hb := (div_le_iff₀ hR).mp h
        simpa only [mul_comm] using hb
      · linarith
    · intro h
      left
      apply (div_le_iff₀ hR).mpr
      simpa only [mul_comm] using h
  · simp [normalizedDistance, hreach, InBall, not_le_of_gt hr]

end
end CSSHilbert.NormalizedGraphMetric
