import FractionalDimension.CliqueBlowupSpheres
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Actual support-cardinality and degree bounds from fixed graph range

The ball is exactly `CliqueBlowupSpheres.ball`, used by the finite-range
stability interface.  In a disconnected graph that definition uses the
natural-valued graph distance; the explicitly reachable diameter version
below therefore retains reachability rather than silently changing the ball.
A fixed real diameter is rounded upwards before applying the integer bound.
-/

namespace GenericStabilizer.FixedGraphRange

open FractionalDimension.CliqueBlowupSpheres
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]

/-- A size bound depending only on the fixed range and volume-growth data. -/
def rangeCardBound (Cb beta : ℝ) (R : ℕ) : ℕ :=
  ⌈Cb * ((max 1 R : ℕ) : ℝ) ^ beta⌉₊

/-- A bounded-diameter support lies in one actual ball, including the empty
support and the zero-diameter cases. -/
theorem support_card_le_of_dist_diameter (G : SimpleGraph V) (Cb beta : ℝ)
    (hball : ∀ x (r : ℕ), 1 ≤ r → ((ball G x r).card : ℝ) ≤ Cb * (r : ℝ) ^ beta)
    (X : Finset V) (R : ℕ)
    (hdiam : ∀ x ∈ X, ∀ y ∈ X, G.dist x y ≤ R) :
    X.card ≤ rangeCardBound Cb beta R := by
  classical
  by_cases hX : X.Nonempty
  · obtain ⟨x, hx⟩ := hX
    have hsub : X ⊆ ball G x (max 1 R) := by
      intro y hy
      exact (mem_ball G x y _).mpr ((hdiam x hx y hy).trans (le_max_right _ _))
    have hcard : (X.card : ℝ) ≤ ((ball G x (max 1 R)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hbound := hcard.trans (hball x (max 1 R) (le_max_left _ _))
    have hceil := hbound.trans (Nat.le_ceil (Cb * ((max 1 R : ℕ) : ℝ) ^ beta))
    exact_mod_cast hceil
  · rw [Finset.not_nonempty_iff_eq_empty.mp hX]
    exact Nat.zero_le _

/-- The graph-diameter formulation explicitly requires finite distance
between every two vertices of a support. -/
theorem support_card_le_of_graph_diameter (G : SimpleGraph V) (Cb beta : ℝ)
    (hball : ∀ x (r : ℕ), 1 ≤ r → ((ball G x r).card : ℝ) ≤ Cb * (r : ℝ) ^ beta)
    (X : Finset V) (R : ℕ)
    (hdiam : ∀ x ∈ X, ∀ y ∈ X, G.Reachable x y ∧ G.dist x y ≤ R) :
    X.card ≤ rangeCardBound Cb beta R :=
  support_card_le_of_dist_diameter G Cb beta hball X R (fun x hx y hy => (hdiam x hx y hy).2)

/-- On a connected graph, reachability follows from the actual graph itself. -/
theorem support_card_le_of_connected_diameter (G : SimpleGraph V) (hG : G.Connected)
    (Cb beta : ℝ)
    (hball : ∀ x (r : ℕ), 1 ≤ r → ((ball G x r).card : ℝ) ≤ Cb * (r : ℝ) ^ beta)
    (X : Finset V) (R : ℕ)
    (hdiam : ∀ x ∈ X, ∀ y ∈ X, G.dist x y ≤ R) :
    X.card ≤ rangeCardBound Cb beta R :=
  support_card_le_of_graph_diameter G Cb beta hball X R
    (fun x hx y hy => ⟨hG x y, hdiam x hx y hy⟩)

/-- Radius-one volume growth bounds the actual adjacency-list degree. -/
theorem degree_card_le (G : SimpleGraph V) (Cb beta : ℝ)
    (hball : ∀ x (r : ℕ), 1 ≤ r → ((ball G x r).card : ℝ) ≤ Cb * (r : ℝ) ^ beta)
    (x : V) : (Finset.univ.filter (G.Adj x)).card ≤ ⌈Cb⌉₊ := by
  classical
  have hsub : Finset.univ.filter (G.Adj x) ⊆ ball G x 1 := by
    intro y hy
    have hadj := (Finset.mem_filter.mp hy).2
    exact (mem_ball G x y 1).mpr (SimpleGraph.dist_eq_one_iff_adj.mpr hadj).le
  have hcard : ((Finset.univ.filter (G.Adj x)).card : ℝ) ≤ ((ball G x 1).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hbound : ((ball G x 1).card : ℝ) ≤ Cb := by simpa using hball x 1 le_rfl
  exact_mod_cast (hcard.trans hbound).trans (Nat.le_ceil Cb)

/-- A real range bound gives the fixed integer range `ceil R`; no size- or
support-dependent choice of radius is introduced. -/
theorem support_card_le_of_real_graph_diameter (G : SimpleGraph V) (Cb beta : ℝ)
    (hball : ∀ x (r : ℕ), 1 ≤ r → ((ball G x r).card : ℝ) ≤ Cb * (r : ℝ) ^ beta)
    (X : Finset V) (R : ℝ)
    (hdiam : ∀ x ∈ X, ∀ y ∈ X, G.Reachable x y ∧ (G.dist x y : ℝ) ≤ R) :
    X.card ≤ rangeCardBound Cb beta ⌈R⌉₊ := by
  apply support_card_le_of_graph_diameter G Cb beta hball X ⌈R⌉₊
  intro x hx y hy
  refine ⟨(hdiam x hx y hy).1, ?_⟩
  exact_mod_cast ((hdiam x hx y hy).2.trans (Nat.le_ceil R))

theorem support_card_le_of_real_connected_diameter (G : SimpleGraph V) (hG : G.Connected)
    (Cb beta : ℝ)
    (hball : ∀ x (r : ℕ), 1 ≤ r → ((ball G x r).card : ℝ) ≤ Cb * (r : ℝ) ^ beta)
    (X : Finset V) (R : ℝ)
    (hdiam : ∀ x ∈ X, ∀ y ∈ X, (G.dist x y : ℝ) ≤ R) :
    X.card ≤ rangeCardBound Cb beta ⌈R⌉₊ :=
  support_card_le_of_real_graph_diameter G Cb beta hball X R
    (fun x hx y hy => ⟨hG x y, hdiam x hx y hy⟩)

/-- A whole finite-range perturbation family shares the same cardinality
cutoff, independent of its number of terms and the ambient system size. -/
theorem finite_range_support_cards {ι : Type*} (G : SimpleGraph V) (Cb beta : ℝ)
    (hball : ∀ x (r : ℕ), 1 ≤ r → ((ball G x r).card : ℝ) ≤ Cb * (r : ℝ) ^ beta)
    (X : ι → Finset V) (R : ℝ)
    (hdiam : ∀ i, ∀ x ∈ X i, ∀ y ∈ X i, G.Reachable x y ∧ (G.dist x y : ℝ) ≤ R) :
    ∀ i, (X i).card ≤ rangeCardBound Cb beta ⌈R⌉₊ :=
  fun i => support_card_le_of_real_graph_diameter G Cb beta hball (X i) R (hdiam i)

end
end GenericStabilizer.FixedGraphRange
