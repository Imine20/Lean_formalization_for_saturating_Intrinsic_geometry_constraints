import FractionalDimension.ToricEndpointCode
import Mathlib.Combinatorics.SimpleGraph.Diam

/-!
# Geometry of the actual full toric check graph

These walks use literal common-support edges of the full star/plaquette
presentation.  Horizontal qubits contain the ordinary periodic square-grid
steps; every vertical qubit is adjacent to the horizontal qubit at its tail.
-/

namespace FractionalDimension.ToricEndpointGeometry

open QuantumInformation
open QuantumInformation.StabilizerGroup.ToricCodeN
open ToricEndpointCode

variable (L : ℕ) [Fact (2 ≤ L)]

/-- The actual unit-edge check graph of the complete generating list. -/
noncomputable abbrev graph : SimpleGraph (Fin (2 * L * L)) := (fullPresentation L).graph

/-- Horizontal and vertical qubits at a common tail share its star check. -/
theorem horizontal_vertical_adj (x y : Fin L) :
    (graph L).Adj (hEdge L x y) (vEdge L x y) := by
  apply (fullPresentation_graph_adj_iff L _ _).mpr
  refine ⟨hEdge_ne_vEdge L x y x y, Or.inl ⟨x, y, ?_, ?_⟩⟩
  · exact (mem_support_vertexStab_iff L x y _).mpr (Or.inl rfl)
  · exact (mem_support_vertexStab_iff L x y _).mpr (Or.inr (Or.inr (Or.inl rfl)))

/-- A horizontal coordinate step is one actual check-graph edge. -/
theorem horizontal_x_adj (x y : Fin L) :
    (graph L).Adj (hEdge L x y) (hEdge L (next L x) y) := by
  apply (fullPresentation_graph_adj_iff L _ _).mpr
  refine ⟨?_, Or.inl ⟨next L x, y, ?_, ?_⟩⟩
  · intro heq
    exact Stabilizer.Lattice.next_ne_self L x ((hEdge_eq_iff L _ _ _ _).mp heq).1.symm
  · apply (mem_support_vertexStab_iff L (next L x) y _).mpr
    exact Or.inr (Or.inl (by simp only [prev, next, Stabilizer.Lattice.prev_next]))
  · exact (mem_support_vertexStab_iff L (next L x) y _).mpr (Or.inl rfl)

/-- A vertical coordinate step of horizontal qubits shares one plaquette. -/
theorem horizontal_y_adj (x y : Fin L) :
    (graph L).Adj (hEdge L x y) (hEdge L x (next L y)) := by
  apply (fullPresentation_graph_adj_iff L _ _).mpr
  refine ⟨?_, Or.inr ⟨x, y, ?_, ?_⟩⟩
  · intro heq
    exact Stabilizer.Lattice.next_ne_self L y ((hEdge_eq_iff L _ _ _ _).mp heq).2.symm
  · exact (mem_support_faceStab_iff L x y _).mpr (Or.inl rfl)
  · exact (mem_support_faceStab_iff L x y _).mpr (Or.inr (Or.inl rfl))

/-- Every physical qubit is exactly one of the two actual edge orientations. -/
theorem qubit_is_horizontal_or_vertical (q : Fin (2 * L * L)) :
    (∃ x y : Fin L, hEdge L x y = q) ∨ (∃ x y : Fin L, vEdge L x y = q) := by
  obtain ⟨e, he⟩ := (Stabilizer.Lattice.toricEdgeEquiv L).surjective q
  cases e with
  | h x y => exact Or.inl ⟨x, y, he⟩
  | v x y => exact Or.inr ⟨x, y, he⟩

/-- The origin coordinate is valid for every torus under consideration. -/
def zeroCoord : Fin L := ⟨0, (inferInstance : Fact (0 < L)).out⟩

def origin : Fin (2 * L * L) := hEdge L (zeroCoord L) (zeroCoord L)

/-- The nonwrapping horizontal grid segment gives a walk of exact length x. -/
theorem horizontal_row_walk (x y : Fin L) :
    ∃ p : (graph L).Walk (hEdge L (zeroCoord L) y) (hEdge L x y), p.length = x.val := by
  have haux : ∀ k : ℕ, ∀ hk : k < L,
      ∃ p : (graph L).Walk (hEdge L (zeroCoord L) y) (hEdge L ⟨k, hk⟩ y),
        p.length = k := by
    intro k
    induction k with
    | zero =>
      intro hk
      exact ⟨.nil, rfl⟩
    | succ k ih =>
      intro hk
      have hk' : k < L := by omega
      obtain ⟨p, hp⟩ := ih hk'
      have hn : next L (⟨k, hk'⟩ : Fin L) = ⟨k + 1, hk⟩ := by
        apply Fin.ext
        exact Nat.mod_eq_of_lt hk
      have ha := horizontal_x_adj L (⟨k, hk'⟩ : Fin L) y
      rw [hn] at ha
      refine ⟨p.append (.cons ha .nil), ?_⟩
      simp [hp]
  exact haux x.val x.isLt

/-- The nonwrapping vertical grid segment gives a walk of exact length y. -/
theorem horizontal_column_walk (x y : Fin L) :
    ∃ p : (graph L).Walk (hEdge L x (zeroCoord L)) (hEdge L x y), p.length = y.val := by
  have haux : ∀ k : ℕ, ∀ hk : k < L,
      ∃ p : (graph L).Walk (hEdge L x (zeroCoord L)) (hEdge L x ⟨k, hk⟩),
        p.length = k := by
    intro k
    induction k with
    | zero =>
      intro hk
      exact ⟨.nil, rfl⟩
    | succ k ih =>
      intro hk
      have hk' : k < L := by omega
      obtain ⟨p, hp⟩ := ih hk'
      have hn : next L (⟨k, hk'⟩ : Fin L) = ⟨k + 1, hk⟩ := by
        apply Fin.ext
        exact Nat.mod_eq_of_lt hk
      have ha := horizontal_y_adj L x (⟨k, hk'⟩ : Fin L)
      rw [hn] at ha
      refine ⟨p.append (.cons ha .nil), ?_⟩
      simp [hp]
  exact haux y.val y.isLt

/-- Every horizontal qubit has a length x+y path from the actual origin. -/
theorem origin_horizontal_walk (x y : Fin L) :
    ∃ p : (graph L).Walk (origin L) (hEdge L x y), p.length = x.val + y.val := by
  change ∃ p : (graph L).Walk (hEdge L (zeroCoord L) (zeroCoord L)) (hEdge L x y),
    p.length = x.val + y.val
  obtain ⟨p, hp⟩ := horizontal_row_walk L x (zeroCoord L)
  obtain ⟨q, hq⟩ := horizontal_column_walk L x y
  exact ⟨p.append q, by simp [hp, hq]⟩

/-- A uniform linear-length walk from the origin reaches every actual qubit. -/
theorem origin_walk (q : Fin (2 * L * L)) :
    ∃ p : (graph L).Walk (origin L) q, p.length ≤ 2 * L := by
  rcases qubit_is_horizontal_or_vertical L q with ⟨x, y, rfl⟩ | ⟨x, y, rfl⟩
  · obtain ⟨p, hp⟩ := origin_horizontal_walk L x y
    refine ⟨p, ?_⟩
    rw [hp]
    have hx := x.isLt
    have hy := y.isLt
    omega
  · obtain ⟨p, hp⟩ := origin_horizontal_walk L x y
    refine ⟨p.append (.cons (horizontal_vertical_adj L x y) .nil), ?_⟩
    simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
      SimpleGraph.Walk.length_nil, hp]
    have hx := x.isLt
    have hy := y.isLt
    omega

/-- Connectedness is proved from explicit walks in the full check graph. -/
theorem connected : (graph L).Connected := by
  apply (graph L).connected_iff_exists_forall_reachable.mpr
  refine ⟨origin L, fun q => ?_⟩
  obtain ⟨p, _⟩ := origin_walk L q
  exact ⟨p⟩

/-- Every pair is joined by a check-graph walk of length at most 4L. -/
theorem pair_walk (u v : Fin (2 * L * L)) :
    ∃ p : (graph L).Walk u v, p.length ≤ 4 * L := by
  obtain ⟨p, hp⟩ := origin_walk L u
  obtain ⟨q, hq⟩ := origin_walk L v
  refine ⟨p.reverse.append q, ?_⟩
  simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
  omega

/-- The actual graph metric has a uniform linear upper bound. -/
theorem dist_le_four_mul (u v : Fin (2 * L * L)) :
    (graph L).dist u v ≤ 4 * L := by
  obtain ⟨p, hp⟩ := pair_walk L u v
  exact ((graph L).dist_le p).trans hp

/-- The graph diameter is O(L), for the same graph as the local checks. -/
theorem diam_le_four_mul : (graph L).diam ≤ 4 * L := by
  letI : Nonempty (Fin (2 * L * L)) := ⟨origin L⟩
  obtain ⟨u, v, huv⟩ := (graph L).exists_dist_eq_diam
  rw [← huv]
  exact dist_le_four_mul L u v

/-- The full star/plaquette presentation is admissible for the intrinsic minimum. -/
noncomputable def admissiblePresentation : AdmissiblePresentation (code L) where
  presentation := fullPresentation L
  connected := connected L

end FractionalDimension.ToricEndpointGeometry
