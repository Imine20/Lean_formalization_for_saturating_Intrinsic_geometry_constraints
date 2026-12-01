import FractionalDimension.ToricEndpointMain
import FractionalDimension.ToricWrappingZero
import FractionalDimension.LocalizedBalls

/-!
# Linear-radius correctability for the actual toric check graph

A small cyclic coordinate interval omits a slice in each direction. Every
Pauli supported in the actual graph ball therefore has vanishing primal and
dual wrapping parities. The full mixed-Pauli homological bridge then rules
out a supported nontrivial logical. The radius bound is linear in L.
-/

namespace FractionalDimension.ToricEndpointLocalCorrectability

open QuantumInformation QuantumInformation.StabilizerGroup
open QuantumInformation.StabilizerGroup.ToricCodeN
open QuantumInformation.Stabilizer.Lattice
open QuantumInformation.Stabilizer.Homological.HomologicalCode
open ToricBinaryBridge ToricEndpointCode ToricEndpointGeometry
open ToricEndpointBallCounts ToricPeriodicMetric ToricWrappingZero

variable (L : ℕ) [Fact (2 ≤ L)]

/-- Intervals shorter than the cyclic coordinate set omit a coordinate. -/
theorem exists_missing_coordinate (a : Fin L) (r : ℕ) (hr : 2 * r + 1 < L) :
    ∃ x : Fin L, x ∉ coordinateInterval L a r := by
  classical
  by_contra h
  push_neg at h
  have heq : coordinateInterval L a r = Finset.univ := Finset.eq_univ_iff_forall.mpr h
  have hc := coordinateInterval_card_le L a r
  rw [heq, Finset.card_univ, Fintype.card_fin] at hc
  omega

/-- Every vertex of the actual ball lies in both cyclic coordinate intervals. -/
theorem ball_coordinates (q v : Fin (2 * L * L)) (r : ℕ) (hv : v ∈ natBall L q r) :
    (tail L v).1 ∈ coordinateInterval L (tail L q).1 r ∧
      (tail L v).2 ∈ coordinateInterval L (tail L q).2 r := by
  have hd := (mem_natBall L q v r).mp hv
  exact ⟨mem_coordinateInterval_of_dist_le L _ _ r ((periodic_x_dist_le L q v).trans hd),
    mem_coordinateInterval_of_dist_le L _ _ r ((periodic_y_dist_le L q v).trans hd)⟩

/-- The generic mixed X-support chain equals the exact binary X coordinate. -/
theorem xChainOf_eq_label (g : NQubitPauliGroupElement (2 * L * L)) (e : EdgeIdx L) :
    (toricHomologicalCode L).xChainOf g e = (label g).1 (edgeToQubitIdx L e) := by
  rw [label_fst]
  change (if g.operators (edgeToQubitIdx L e) = PauliOperator.X ∨
    g.operators (edgeToQubitIdx L e) = PauliOperator.Y then (1 : F2) else 0) =
      (g.operators (edgeToQubitIdx L e)).toSymplecticSingle.1
  cases g.operators (edgeToQubitIdx L e) <;> decide

/-- The generic mixed Z-support chain equals the exact binary Z coordinate. -/
theorem zChainOf_eq_label (g : NQubitPauliGroupElement (2 * L * L)) (e : EdgeIdx L) :
    (toricHomologicalCode L).zChainOf g e = (label g).2 (edgeToQubitIdx L e) := by
  rw [label_snd]
  change (if g.operators (edgeToQubitIdx L e) = PauliOperator.Z ∨
    g.operators (edgeToQubitIdx L e) = PauliOperator.Y then (1 : F2) else 0) =
      (g.operators (edgeToQubitIdx L e)).toSymplecticSingle.2
  cases g.operators (edgeToQubitIdx L e) <;> decide

/-- Every mixed Pauli supported in a coordinate-small ball has trivial homology
whenever it centralizes the code. No support-cardinality argument is used. -/
theorem natBall_correctable (q : Fin (2 * L * L)) (r : ℕ) (hr : 2 * r + 1 < L) :
    (code L).Correctable (natBall L q r) := by
  classical
  apply (BinaryStabilizer.correctable_iff_no_logical (code L) _).mpr
  intro p hp hlogical
  obtain ⟨g, rfl⟩ := label_surjective p
  obtain ⟨x, hx⟩ := exists_missing_coordinate L (tail L q).1 r hr
  obtain ⟨y, hy⟩ := exists_missing_coordinate L (tail L q).2 r hr
  have hxnot (v : Fin (2 * L * L)) (hvx : (tail L v).1 = x) : v ∉ natBall L q r := by
    intro hv
    apply hx
    rw [← hvx]
    exact (ball_coordinates L q v r hv).1
  have hynot (v : Fin (2 * L * L)) (hvy : (tail L v).2 = y) : v ∉ natBall L q r := by
    intro hv
    apply hy
    rw [← hvy]
    exact (ball_coordinates L q v r hv).2
  have hsub : (toricStabilizerCode L).toStabilizerGroup.toSubgroup =
      (toricHomologicalCode L).homologicalStabilizerGroup.toSubgroup :=
    (toricStabilizerCode_subgroup_eq L).trans
      (toricHomologicalCode_homologicalStabilizerGroup_toSubgroup_eq L).symm
  have hg : IsNontrivialLogicalOperator g (toricHomologicalCode L).homologicalStabilizerGroup :=
    (IsNontrivialLogicalOperator_of_toSubgroup_eq g hsub).mp
      ((logical_label_iff (toricStabilizerCode L).toStabilizerGroup g).mp hlogical)
  have hcent := (IsNontrivialLogicalOperator_iff g
    (toricHomologicalCode L).homologicalStabilizerGroup).mp hg |>.1
  have hxc : (toricHomologicalCode L).xChainOf g ∈ QuantumInformation.Stabilizer.Lattice.toricCycles L :=
    xChainOf_mem_cycles_of_centralizer (X := toricHomologicalCode L) g hcent
  have hzc : (toricHomologicalCode L).zChainOf g ∈ toricDualCycles L := by
    rw [← toricHomologicalCode_dualCycles_eq]
    exact zChainOf_mem_dualCycles_of_centralizer (X := toricHomologicalCode L) g hcent
  have hxb : (toricHomologicalCode L).xChainOf g ∈ QuantumInformation.Stabilizer.Lattice.toricBoundaries L := by
    apply boundary_of_empty_slices L _ hxc x y
    · intro b
      rw [xChainOf_eq_label]
      exact (hp (hEdge L x b) (hxnot _
        (congrArg Prod.fst (ToricEndpointBallCounts.tail_hEdge L x b)))).1
    · intro a
      rw [xChainOf_eq_label]
      exact (hp (vEdge L a y) (hynot _
        (congrArg Prod.snd (ToricEndpointBallCounts.tail_vEdge L a y)))).1
  have hzb : (toricHomologicalCode L).zChainOf g ∈ toricDualBoundaries L := by
    apply dualBoundary_of_empty_slices L _ hzc x y
    · intro a
      rw [zChainOf_eq_label]
      exact (hp (hEdge L a y) (hynot _
        (congrArg Prod.snd (ToricEndpointBallCounts.tail_hEdge L a y)))).2
    · intro b
      rw [zChainOf_eq_label]
      exact (hp (vEdge L x b) (hxnot _
        (congrArg Prod.fst (ToricEndpointBallCounts.tail_vEdge L x b)))).2
  apply not_both_boundary_of_nontrivial (X := toricHomologicalCode L) g hg
  refine ⟨hxb, ?_⟩
  rwa [toricHomologicalCode_dualBoundaries_eq]

/-- The manuscript's graph ball and the counted actual graph ball coincide. -/
theorem localized_ball_eq (q : Fin (2 * L * L)) (r : ℕ) :
    LocalizedBound.ball (graph L) q r = natBall L q r := rfl

/-- Uniform radius L/4 is correctable at every L≥2 and every center. -/
theorem linear_radius_correctable (q : Fin (2 * L * L)) (r : ℕ)
    (hr : (r : ℝ) ≤ (L : ℝ) / 4) :
    (code L).Correctable (LocalizedBound.ball (graph L) q r) := by
  rw [localized_ball_eq]
  apply natBall_correctable L q r
  have h4R : (4 : ℝ) * (r : ℝ) ≤ (L : ℝ) := by linarith
  have h4 : 4 * r ≤ L := by exact_mod_cast h4R
  have hL : 2 ≤ L := Fact.out
  omega

/-- Linear-scale local correctability for the exact endpoint family and full list. -/
theorem family_linear_radius_correctable (m : ℕ) (q : Fin (family.n m)) (r : ℕ)
    (hr : (r : ℝ) ≤ (1 / 4 : ℝ) * (sideLength m : ℝ)) :
    (family.code m).Correctable
      (LocalizedBound.ball (ToricEndpointAhlfors.presentationFamily m).presentation.graph q r) := by
  exact linear_radius_correctable (sideLength m) q r (by linarith)

end FractionalDimension.ToricEndpointLocalCorrectability
