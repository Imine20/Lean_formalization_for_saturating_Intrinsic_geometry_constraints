import FractionalDimension.ToricEndpointGeometry
import FractionalDimension.MetricTransport

/-!
# Periodic-coordinate control for toric ball counts

The coordinate metric is periodic.  In particular, no Lipschitz assertion is
made about `Fin.val` across the wrap edge.  Every actual check-graph edge
projects in each coordinate to equality or one cyclic step.
-/

namespace FractionalDimension.ToricEndpointBallCounts

open QuantumInformation
open QuantumInformation.StabilizerGroup.ToricCodeN
open ToricEndpointCode ToricEndpointGeometry

variable (L : ℕ) [Fact (2 ≤ L)]

/-- Exact orientation and tail coordinates of every physical edge qubit. -/
noncomputable def edgeCoordinates :
    Fin (2 * L * L) ≃ ((Fin L × Fin L) ⊕ (Fin L × Fin L)) :=
  (Stabilizer.Lattice.toricEdgeEquiv L).symm.trans (Stabilizer.Lattice.edgeIdxEquivSum L)

@[simp] theorem edgeCoordinates_hEdge (x y : Fin L) :
    edgeCoordinates L (hEdge L x y) = Sum.inl (x, y) := by
  change Stabilizer.Lattice.edgeIdxEquivSum L
    ((Stabilizer.Lattice.toricEdgeEquiv L).symm
      ((Stabilizer.Lattice.toricEdgeEquiv L) (.h x y))) = _
  rw [Equiv.symm_apply_apply]
  rfl

@[simp] theorem edgeCoordinates_vEdge (x y : Fin L) :
    edgeCoordinates L (vEdge L x y) = Sum.inr (x, y) := by
  change Stabilizer.Lattice.edgeIdxEquivSum L
    ((Stabilizer.Lattice.toricEdgeEquiv L).symm
      ((Stabilizer.Lattice.toricEdgeEquiv L) (.v x y))) = _
  rw [Equiv.symm_apply_apply]
  rfl

noncomputable def tail (q : Fin (2 * L * L)) : Fin L × Fin L :=
  Sum.elim id id (edgeCoordinates L q)

@[simp] theorem tail_hEdge (x y : Fin L) : tail L (hEdge L x y) = (x, y) := by
  simp only [tail, edgeCoordinates_hEdge, Sum.elim_inl, id_eq]

@[simp] theorem tail_vEdge (x y : Fin L) : tail L (vEdge L x y) = (x, y) := by
  simp only [tail, edgeCoordinates_vEdge, Sum.elim_inr, id_eq]

/-- There are at most two physical qubits at any given tail coordinate. -/
theorem tail_fiber_card_le_two (x y : Fin L) :
    (Finset.univ.filter (fun q : Fin (2 * L * L) => tail L q = (x, y))).card ≤ 2 := by
  classical
  have hsub : Finset.univ.filter (fun q : Fin (2 * L * L) => tail L q = (x, y)) ⊆
      {hEdge L x y, vEdge L x y} := by
    intro q hq
    have ht := (Finset.mem_filter.mp hq).2
    rcases qubit_is_horizontal_or_vertical L q with ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩
    · simp only [tail_hEdge, Prod.mk.injEq] at ht
      rcases ht with ⟨rfl, rfl⟩
      simp
    · simp only [tail_vEdge, Prod.mk.injEq] at ht
      rcases ht with ⟨rfl, rfl⟩
      simp
  exact (Finset.card_le_card hsub).trans (by
    have h := Finset.card_insert_le (hEdge L x y) ({vEdge L x y} : Finset _)
    simpa only [Finset.card_singleton] using h)

/-- Equality or a single step in the cyclic coordinate, with wrap retained. -/
def PeriodicNear (a b : Fin L) : Prop := a = b ∨ next L a = b ∨ prev L a = b

theorem periodicNear_symm {a b : Fin L} (h : PeriodicNear L a b) : PeriodicNear L b a := by
  rcases h with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Stabilizer.Lattice.prev_next L a))
  · exact Or.inr (Or.inl (Stabilizer.Lattice.next_prev L a))

private theorem near_of_prev_pair (c a b : Fin L)
    (ha : a = c ∨ a = prev L c) (hb : b = c ∨ b = prev L c) : PeriodicNear L a b := by
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb]
  · exact Or.inl rfl
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl (Stabilizer.Lattice.next_prev L c))
  · exact Or.inl rfl

private theorem near_of_next_pair (c a b : Fin L)
    (ha : a = c ∨ a = next L c) (hb : b = c ∨ b = next L c) : PeriodicNear L a b := by
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb]
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Stabilizer.Lattice.prev_next L c))
  · exact Or.inl rfl

/-- Every star-support tail lies in the adjacent two-by-two coordinate box. -/
theorem tail_of_vertex_support (a b : Fin L) (q : Fin (2 * L * L))
    (hq : q ∈ (vertexStab L a b).operators.support) :
    ((tail L q).1 = a ∨ (tail L q).1 = prev L a) ∧
      ((tail L q).2 = b ∨ (tail L q).2 = prev L b) := by
  rcases (mem_support_vertexStab_iff L a b q).mp hq with rfl | rfl | rfl | rfl <;>
    simp only [tail_hEdge, tail_vEdge, true_or, or_true, and_self]

/-- Every plaquette-support tail lies in the forward adjacent coordinate box. -/
theorem tail_of_face_support (a b : Fin L) (q : Fin (2 * L * L))
    (hq : q ∈ (faceStab L a b).operators.support) :
    ((tail L q).1 = a ∨ (tail L q).1 = next L a) ∧
      ((tail L q).2 = b ∨ (tail L q).2 = next L b) := by
  rcases (mem_support_faceStab_iff L a b q).mp hq with rfl | rfl | rfl | rfl <;>
    simp only [tail_hEdge, tail_vEdge, true_or, or_true, and_self]

/-- One actual check edge changes each periodic coordinate by at most one. -/
theorem adjacent_coordinates_near {u v : Fin (2 * L * L)} (h : (graph L).Adj u v) :
    PeriodicNear L (tail L u).1 (tail L v).1 ∧
      PeriodicNear L (tail L u).2 (tail L v).2 := by
  obtain ⟨_, hs | hf⟩ := (fullPresentation_graph_adj_iff L u v).mp h
  · obtain ⟨a, b, hu, hv⟩ := hs
    have htu := tail_of_vertex_support L a b u hu
    have htv := tail_of_vertex_support L a b v hv
    exact ⟨near_of_prev_pair L a _ _ htu.1 htv.1,
      near_of_prev_pair L b _ _ htu.2 htv.2⟩
  · obtain ⟨a, b, hu, hv⟩ := hf
    have htu := tail_of_face_support L a b u hu
    have htv := tail_of_face_support L a b v hv
    exact ⟨near_of_next_pair L a _ _ htu.1 htv.1,
      near_of_next_pair L b _ _ htu.2 htv.2⟩

/-- The cyclic nearest-neighbor graph, expressed in the same periodic helpers. -/
def periodicGraph : SimpleGraph (Fin L) where
  Adj a b := a ≠ b ∧ PeriodicNear L a b
  symm := ⟨fun _ _ h => ⟨h.1.symm, periodicNear_symm L h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem near_eq_or_adj {a b : Fin L} (h : PeriodicNear L a b) :
    a = b ∨ (periodicGraph L).Adj a b := by
  by_cases hab : a = b
  · exact Or.inl hab
  · exact Or.inr ⟨hab, h⟩

/-- Each projected cyclic metric is contracted by actual check-graph paths. -/
theorem periodic_x_dist_le (u v : Fin (2 * L * L)) :
    (periodicGraph L).dist (tail L u).1 (tail L v).1 ≤ (graph L).dist u v := by
  exact MetricTransport.dist_le_of_adj_or_eq (fun q => (tail L q).1)
    (fun h => near_eq_or_adj L (adjacent_coordinates_near L h).1) (connected L u v)

theorem periodic_y_dist_le (u v : Fin (2 * L * L)) :
    (periodicGraph L).dist (tail L u).2 (tail L v).2 ≤ (graph L).dist u v := by
  exact MetricTransport.dist_le_of_adj_or_eq (fun q => (tail L q).2)
    (fun h => near_eq_or_adj L (adjacent_coordinates_near L h).2) (connected L u v)

/-- The periodic coordinate metric is connected, so its distance is nondegenerate. -/
theorem periodicGraph_connected : (periodicGraph L).Connected := by
  apply (periodicGraph L).connected_iff_exists_forall_reachable.mpr
  refine ⟨zeroCoord L, fun a => ?_⟩
  obtain ⟨p, _⟩ := horizontal_row_walk L a (zeroCoord L)
  obtain ⟨q, _⟩ := MetricTransport.exists_walk_of_adj_or_eq (fun v => (tail L v).1)
    (fun h => near_eq_or_adj L (adjacent_coordinates_near L h).1) p
  simpa only [tail_hEdge] using (show (periodicGraph L).Reachable
    (tail L (hEdge L (zeroCoord L) (zeroCoord L))).1
    (tail L (hEdge L a (zeroCoord L))).1 from ⟨q⟩)

end FractionalDimension.ToricEndpointBallCounts
