import IntrinsicCapacity.GateGeometricPullback
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.Basic

/-!
# Finite nets and actual isolating tents

These are deterministic ingredients of the finite-scale random-field
construction.  Nets are selected from actual finite subsets, and tents are
explicit functions of the metric.  No occupation or joint-density estimate is
assumed in this module.
-/

namespace CSSHilbert.FiniteTentFields

open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [MetricSpace V]

/-- Strict separation, matching the manuscript's maximal-net convention. -/
def StrictlySeparated (r : ℝ) (Z : Finset V) : Prop :=
  ∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → r < dist x y

/-- A maximal finite strict net actually exists and covers the whole space. -/
theorem exists_separated_net (r : ℝ) (hr : 0 ≤ r) :
    ∃ Z : Finset V, StrictlySeparated r Z ∧ ∀ x, ∃ z ∈ Z, dist x z ≤ r := by
  classical
  let candidates := (Finset.univ : Finset V).powerset.filter (StrictlySeparated r)
  have hnonempty : candidates.Nonempty := by
    refine ⟨∅, ?_⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩
    intro x hx
    exact (Finset.notMem_empty x hx).elim
  obtain ⟨Z, hZ, hmax⟩ := candidates.exists_max_image Finset.card hnonempty
  have hsep : StrictlySeparated r Z := (Finset.mem_filter.mp hZ).2
  refine ⟨Z, hsep, ?_⟩
  intro x
  by_contra hnot
  push_neg at hnot
  have hxnot : x ∉ Z := by
    intro hx
    have h := hnot x hx
    simp only [dist_self] at h
    linarith
  have hins : StrictlySeparated r (insert x Z) := by
    intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with hax | haZ
    · subst a
      rcases Finset.mem_insert.mp hb with hbx | hbZ
      · exact (hab hbx.symm).elim
      · exact hnot b hbZ
    · rcases Finset.mem_insert.mp hb with hbx | hbZ
      · subst b
        simpa only [dist_comm] using hnot a haZ
      · exact hsep a haZ b hbZ hab
  have hc : insert x Z ∈ candidates := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hins⟩
  have hcard := hmax (insert x Z) hc
  simp [Finset.card_insert_of_notMem hxnot] at hcard

/-- A deterministic choice of the proved finite net. -/
def chosenNet (r : ℝ) (hr : 0 ≤ r) : Finset V :=
  Classical.choose (exists_separated_net (V := V) r hr)

theorem chosenNet_separated (r : ℝ) (hr : 0 ≤ r) :
    StrictlySeparated r (chosenNet (V := V) r hr) :=
  (Classical.choose_spec (exists_separated_net (V := V) r hr)).1

theorem chosenNet_covers (r : ℝ) (hr : 0 ≤ r) (x : V) :
    ∃ z ∈ chosenNet (V := V) r hr, dist x z ≤ r :=
  (Classical.choose_spec (exists_separated_net (V := V) r hr)).2 x

/-- The actual compactly supported tent. -/
def tent (r : ℝ) (z x : V) : ℝ := max (1 - dist x z / r) 0

theorem tent_nonneg (r : ℝ) (z x : V) : 0 ≤ tent r z x := le_max_right _ _

theorem tent_le_one (r : ℝ) (hr : 0 < r) (z x : V) : tent r z x ≤ 1 := by
  apply max_le
  · have h : 0 ≤ dist x z / r := div_nonneg dist_nonneg hr.le
    linarith
  · norm_num

theorem tent_eq_zero (r : ℝ) (hr : 0 < r) (z x : V) (hx : r ≤ dist x z) :
    tent r z x = 0 := by
  apply max_eq_right
  have h : 1 ≤ dist x z / r := (le_div_iff₀ hr).mpr (by simpa using hx)
  linarith

theorem tent_ge_half (r : ℝ) (hr : 0 < r) (z x : V) (hx : dist x z ≤ r / 2) :
    1 / 2 ≤ tent r z x := by
  apply le_trans _ (le_max_left _ _)
  have h : dist x z / r ≤ 1 / 2 := (div_le_iff₀ hr).mpr (by linarith)
  linarith

theorem tent_lipschitz (r : ℝ) (hr : 0 < r) (z x y : V) :
    |tent r z x - tent r z y| ≤ dist x y / r := by
  calc
    |tent r z x - tent r z y| ≤ |(1 - dist x z / r) - (1 - dist y z / r)| :=
      abs_max_sub_max_le_abs _ _ _
    _ = |dist x z - dist y z| / r := by
      rw [show (1 - dist x z / r) - (1 - dist y z / r) =
        -(dist x z - dist y z) / r by ring, abs_div, abs_neg, abs_of_pos hr]
    _ ≤ dist x y / r := div_le_div_of_nonneg_right (abs_dist_sub_le x y z) hr.le

/-- One net coefficient affects `x`, but none of the prescribed other samples. -/
theorem exists_isolating_tent (r δ : ℝ) (hr : 0 < r) (hscale : r ≤ δ / 4)
    (x : V) (S : Finset V) (hS : ∀ y ∈ S, δ ≤ dist x y) :
    ∃ z ∈ chosenNet (V := V) (r / 2) (by positivity),
      1 / 2 ≤ tent r z x ∧ ∀ y ∈ S, tent r z y = 0 := by
  obtain ⟨z, hz, hzx⟩ := chosenNet_covers (r / 2) (by positivity) x
  refine ⟨z, hz, tent_ge_half r hr z x hzx, ?_⟩
  intro y hy
  apply tent_eq_zero r hr z y
  have htri := dist_triangle x z y
  rw [dist_comm z y] at htri
  have hδ := hS y hy
  linarith

/-- The finite construction uses ordinary dyadic powers. -/
def dyadicRadius (j : ℕ) : ℝ := (1 / 2 : ℝ) ^ j

theorem dyadicRadius_pos (j : ℕ) : 0 < dyadicRadius j := pow_pos (by norm_num) j

theorem dyadicRadius_succ (j : ℕ) : dyadicRadius (j + 1) = dyadicRadius j / 2 := by
  unfold dyadicRadius
  rw [pow_succ]
  ring

/-- If the last retained scale resolves the smallest sample distance, an
isolating dyadic scale is already among those finitely many retained scales. -/
theorem exists_isolating_scale (J : ℕ) (δ : ℝ) (hδ : 0 < δ) (hδone : δ ≤ 1)
    (hfine : dyadicRadius J ≤ δ / 8) :
    ∃ j ≤ J, δ / 8 ≤ dyadicRadius j ∧ dyadicRadius j ≤ δ / 4 := by
  have hex : ∃ j : ℕ, dyadicRadius j ≤ δ / 4 := ⟨J, by linarith⟩
  let j := Nat.find hex
  have hj : dyadicRadius j ≤ δ / 4 := Nat.find_spec hex
  have hjJ : j ≤ J := Nat.find_min' hex (by linarith : dyadicRadius J ≤ δ / 4)
  have hjzero : j ≠ 0 := by
    intro hzero
    rw [hzero] at hj
    norm_num [dyadicRadius] at hj
    linarith
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hjzero
  have hprev : δ / 4 < dyadicRadius k := by
    exact lt_of_not_ge (Nat.find_min hex (by omega : k < j))
  refine ⟨j, hjJ, ?_, hj⟩
  rw [hk, dyadicRadius_succ]
  linarith

end
end CSSHilbert.FiniteTentFields
