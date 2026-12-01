import IntrinsicCapacity.FiniteTentFields

/-!
# Deterministic bounds for actual finite tent fields

The finite field below is the literal weighted sum of its scalar coefficients
and metric tents.  The per-scale overlap hypothesis is the elementary packing
quantity to be supplied by graph doubling.  It is not an occupation-density,
lattice-map, or gate-bound assumption.
-/

namespace CSSHilbert.FiniteTentFields

open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [MetricSpace V]

/-- Centers whose actual tents are nonzero at a vertex. -/
def activeCenters (Z : Finset V) (r : ℝ) (x : V) : Finset V := by
  classical
  exact Z.filter (fun z => dist x z < r)

def tentSum (Z : Finset V) (r : ℝ) (ξ : V → ℝ) (x : V) : ℝ :=
  ∑ z ∈ Z, ξ z * tent r z x

theorem tentSum_abs_le (Z : Finset V) (r : ℝ) (hr : 0 < r)
    (ξ : V → ℝ) (hξ : ∀ z ∈ Z, |ξ z| ≤ 1) (x : V) :
    |tentSum Z r ξ x| ≤ ((activeCenters Z r x).card : ℝ) := by
  classical
  calc
    |tentSum Z r ξ x| ≤ ∑ z ∈ Z, |ξ z * tent r z x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ z ∈ Z, if dist x z < r then (1 : ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro z hz
      by_cases hzx : dist x z < r
      · simp only [hzx, ite_true, abs_mul, abs_of_nonneg (tent_nonneg r z x)]
        exact (mul_le_mul_of_nonneg_right (hξ z hz) (tent_nonneg r z x)).trans
          (by simpa using tent_le_one r hr z x)
      · rw [tent_eq_zero r hr z x (le_of_not_gt hzx)]
        simp [hzx]
    _ = ((activeCenters Z r x).card : ℝ) := by
      rw [← Finset.sum_filter]
      simp [activeCenters]

/-- Two endpoints activate at most the sum of their separate overlap counts. -/
theorem active_pair_card_le (Z : Finset V) (r : ℝ) (x y : V) :
    (Z.filter (fun z => dist x z < r ∨ dist y z < r)).card ≤
      (activeCenters Z r x).card + (activeCenters Z r y).card := by
  classical
  have he : Z.filter (fun z => dist x z < r ∨ dist y z < r) =
      activeCenters Z r x ∪ activeCenters Z r y := by
    ext z
    simp [activeCenters, and_or_left]
  rw [he]
  exact Finset.card_union_le _ _

/-- The actual layer Lipschitz bound only counts tents active at either endpoint. -/
theorem tentSum_lipschitz (Z : Finset V) (r : ℝ) (hr : 0 < r)
    (ξ : V → ℝ) (hξ : ∀ z ∈ Z, |ξ z| ≤ 1) (x y : V) :
    |tentSum Z r ξ x - tentSum Z r ξ y| ≤
      (((activeCenters Z r x).card : ℝ) + ((activeCenters Z r y).card : ℝ)) *
        (dist x y / r) := by
  classical
  have he : tentSum Z r ξ x - tentSum Z r ξ y =
      ∑ z ∈ Z, ξ z * (tent r z x - tent r z y) := by
    simp only [tentSum, mul_sub, Finset.sum_sub_distrib]
  rw [he]
  calc
    |∑ z ∈ Z, ξ z * (tent r z x - tent r z y)| ≤
        ∑ z ∈ Z, |ξ z * (tent r z x - tent r z y)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ z ∈ Z, if dist x z < r ∨ dist y z < r then dist x y / r else 0 := by
      apply Finset.sum_le_sum
      intro z hz
      by_cases hactive : dist x z < r ∨ dist y z < r
      · simp only [hactive, ite_true, abs_mul]
        exact (mul_le_mul_of_nonneg_right (hξ z hz) (abs_nonneg _)).trans
          (by simpa using tent_lipschitz r hr z x y)
      · push_neg at hactive
        rw [tent_eq_zero r hr z x hactive.1, tent_eq_zero r hr z y hactive.2]
        simp only [sub_self, mul_zero, abs_zero]
        split_ifs <;> positivity
    _ = ((Z.filter (fun z => dist x z < r ∨ dist y z < r)).card : ℝ) * (dist x y / r) := by
      rw [← Finset.sum_filter]
      simp
    _ ≤ (((activeCenters Z r x).card : ℝ) + ((activeCenters Z r y).card : ℝ)) *
        (dist x y / r) := by
      apply mul_le_mul_of_nonneg_right _ (div_nonneg dist_nonneg hr.le)
      exact_mod_cast active_pair_card_le Z r x y

/-- A finite field is an actual finite sum, with no convergence assumption. -/
def finiteField {J : Type*} (I : Finset J) (w r : J → ℝ)
    (Z : J → Finset V) (ξ : J → V → ℝ) (x : V) : ℝ :=
  ∑ j ∈ I, w j * tentSum (Z j) (r j) (ξ j) x

theorem finiteField_abs_le {J : Type*} (I : Finset J) (w r : J → ℝ)
    (Z : J → Finset V) (ξ : J → V → ℝ) (M : ℝ)
    (hw : ∀ j ∈ I, 0 ≤ w j) (hr : ∀ j ∈ I, 0 < r j)
    (hξ : ∀ j ∈ I, ∀ z ∈ Z j, |ξ j z| ≤ 1)
    (hoverlap : ∀ j ∈ I, ∀ x, ((activeCenters (Z j) (r j) x).card : ℝ) ≤ M)
    (x : V) : |finiteField I w r Z ξ x| ≤ (∑ j ∈ I, w j) * M := by
  calc
    |finiteField I w r Z ξ x| ≤ ∑ j ∈ I, |w j * tentSum (Z j) (r j) (ξ j) x| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ I, w j * M := by
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul, abs_of_nonneg (hw j hj)]
      exact mul_le_mul_of_nonneg_left
        ((tentSum_abs_le (Z j) (r j) (hr j hj) (ξ j) (hξ j hj) x).trans (hoverlap j hj x))
        (hw j hj)
    _ = (∑ j ∈ I, w j) * M := (Finset.sum_mul ..).symm

theorem finiteField_lipschitz {J : Type*} (I : Finset J) (w r : J → ℝ)
    (Z : J → Finset V) (ξ : J → V → ℝ) (M : ℝ)
    (hw : ∀ j ∈ I, 0 ≤ w j) (hr : ∀ j ∈ I, 0 < r j)
    (hξ : ∀ j ∈ I, ∀ z ∈ Z j, |ξ j z| ≤ 1)
    (hoverlap : ∀ j ∈ I, ∀ x, ((activeCenters (Z j) (r j) x).card : ℝ) ≤ M)
    (x y : V) : |finiteField I w r Z ξ x - finiteField I w r Z ξ y| ≤
      (∑ j ∈ I, w j * (2 * M / r j)) * dist x y := by
  have he : finiteField I w r Z ξ x - finiteField I w r Z ξ y =
      ∑ j ∈ I, w j * (tentSum (Z j) (r j) (ξ j) x - tentSum (Z j) (r j) (ξ j) y) := by
    simp only [finiteField, mul_sub, Finset.sum_sub_distrib]
  rw [he]
  calc
    |∑ j ∈ I, w j * (tentSum (Z j) (r j) (ξ j) x - tentSum (Z j) (r j) (ξ j) y)| ≤
        ∑ j ∈ I, |w j * (tentSum (Z j) (r j) (ξ j) x - tentSum (Z j) (r j) (ξ j) y)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ I, w j * (2 * M / r j) * dist x y := by
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul, abs_of_nonneg (hw j hj)]
      have hb := tentSum_lipschitz (Z j) (r j) (hr j hj) (ξ j) (hξ j hj) x y
      have hcounts : ((activeCenters (Z j) (r j) x).card : ℝ) +
          ((activeCenters (Z j) (r j) y).card : ℝ) ≤ 2 * M := by
        linarith [hoverlap j hj x, hoverlap j hj y]
      have hb' := hb.trans (mul_le_mul_of_nonneg_right hcounts
        (div_nonneg dist_nonneg (hr j hj).le))
      calc
        w j * |tentSum (Z j) (r j) (ξ j) x - tentSum (Z j) (r j) (ξ j) y| ≤
            w j * (2 * M * (dist x y / r j)) := mul_le_mul_of_nonneg_left hb' (hw j hj)
        _ = w j * (2 * M / r j) * dist x y := by ring
    _ = (∑ j ∈ I, w j * (2 * M / r j)) * dist x y := (Finset.sum_mul ..).symm

end
end CSSHilbert.FiniteTentFields
