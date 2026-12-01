import FractionalDimension.ToricBinaryBridge
import FractionalDimension.EncodedDimension
import FractionalDimension.Minimum
import QuantumInformation.Applications.Toric.Distance

/-!
# The actual toric code at the two-dimensional endpoint

The code is the phase-forgetting image of the proved physical toric stabilizer.
Its presentation retains every star and plaquette check from `generatorsList`.
The exact ordinary minimum is transferred from the complete mixed-Pauli
Toolbox proof; no CSS-sector minimum is substituted for ordinary distance.
-/

namespace FractionalDimension.ToricEndpointCode

open QuantumInformation
open QuantumInformation.StabilizerGroup
open QuantumInformation.StabilizerGroup.ToricCodeN
open QuantumInformation.NQubitPauliGroupElement
open ToricBinaryBridge

variable (L : ℕ) [Fact (2 ≤ L)]

/-- The physical toric stabilizer in the binary representation, with 2 L² qubits. -/
noncomputable def code : BinaryStabilizer (2 * L * L) :=
  binaryStabilizer (toricStabilizerCode L).toStabilizerGroup

/-- The trimmed bundle and the literal full star/plaquette list generate the
same subgroup.  The full list is the list used in the check graph below. -/
theorem full_generators_closure :
    (toricStabilizerCode L).toStabilizerGroup.toSubgroup =
      Subgroup.closure (listToSet (generatorsList L)) := by
  rw [toricStabilizerCode_subgroup_eq]
  rfl

/-- All 2 L² checks, retaining both redundant global relations. -/
noncomputable def fullPresentation : GeneratingPresentation (code L) :=
  presentation (toricStabilizerCode L).toStabilizerGroup
    (generatorsList L) (full_generators_closure L)

theorem full_coords_length : (coords L).length = L * L := by
  change ((List.finRange L).product (List.finRange L)).length = L * L
  unfold List.product
  simp [List.length_flatMap]

theorem fullPresentation_generatorCount :
    (fullPresentation L).generatorCount = 2 * L * L := by
  change (generatorsList L).length = 2 * L * L
  simp only [generatorsList, List.length_append, generatorsListZ,
    generatorsListX, List.length_map, full_coords_length]
  ring

/-- A geometric vertex is adjacent precisely when a named full star or
plaquette acts nontrivially at both vertices. -/
theorem fullPresentation_graph_adj_iff (i j : Fin (2 * L * L)) :
    (fullPresentation L).graph.Adj i j ↔ i ≠ j ∧
      ((∃ x y : Fin L, i ∈ (vertexStab L x y).operators.support ∧
          j ∈ (vertexStab L x y).operators.support) ∨
       (∃ x y : Fin L, i ∈ (faceStab L x y).operators.support ∧
          j ∈ (faceStab L x y).operators.support)) := by
  change (presentation (toricStabilizerCode L).toStabilizerGroup
    (generatorsList L) (full_generators_closure L)).graph.Adj i j ↔ _
  rw [presentation_graph_adj_iff]
  constructor
  · rintro ⟨hne, k, hi, hj⟩
    have hmem : (generatorsList L).get k ∈ generators L := by
      rw [← listToSet_generatorsList]
      exact List.mem_iff_get.mpr ⟨k, rfl⟩
    refine ⟨hne, ?_⟩
    rcases hmem with ⟨⟨x, y⟩, hxy⟩ | ⟨⟨x, y⟩, hxy⟩
    · left
      rw [← hxy] at hi hj
      exact ⟨x, y, (NQubitPauliOperator.mem_support _ _).mpr hi,
        (NQubitPauliOperator.mem_support _ _).mpr hj⟩
    · right
      rw [← hxy] at hi hj
      exact ⟨x, y, (NQubitPauliOperator.mem_support _ _).mpr hi,
        (NQubitPauliOperator.mem_support _ _).mpr hj⟩
  · rintro ⟨hne, hvertex | hface⟩
    · obtain ⟨x, y, hi, hj⟩ := hvertex
      have hmem : vertexStab L x y ∈ listToSet (generatorsList L) := by
        rw [listToSet_generatorsList]
        exact Or.inl ⟨(x, y), rfl⟩
      obtain ⟨k, hk⟩ := List.mem_iff_get.mp hmem
      refine ⟨hne, k, ?_, ?_⟩
      · rw [hk]
        exact (NQubitPauliOperator.mem_support _ _).mp hi
      · rw [hk]
        exact (NQubitPauliOperator.mem_support _ _).mp hj
    · obtain ⟨x, y, hi, hj⟩ := hface
      have hmem : faceStab L x y ∈ listToSet (generatorsList L) := by
        rw [listToSet_generatorsList]
        exact Or.inr ⟨(x, y), rfl⟩
      obtain ⟨k, hk⟩ := List.mem_iff_get.mp hmem
      refine ⟨hne, k, ?_, ?_⟩
      · rw [hk]
        exact (NQubitPauliOperator.mem_support _ _).mp hi
      · rw [hk]
        exact (NQubitPauliOperator.mem_support _ _).mp hj

private theorem card_four_le {α : Type*} [DecidableEq α] (a b c d : α) :
    ({a, b, c, d} : Finset α).card ≤ 4 := by
  have h1 := Finset.card_insert_le a ({b, c, d} : Finset α)
  have h2 := Finset.card_insert_le b ({c, d} : Finset α)
  have h3 := Finset.card_insert_le c ({d} : Finset α)
  simp only [Finset.card_singleton] at h1 h2 h3
  omega

/-- Each literal star check has ordinary weight at most four. -/
theorem vertex_label_weight_le_four (x y : Fin L) :
    pauliWeight (label (vertexStab L x y)) ≤ 4 := by
  classical
  rw [pauliWeight_label]
  change (vertexStab L x y).operators.support.card ≤ 4
  have hs : (vertexStab L x y).operators.support ⊆
      {hEdge L x y, hEdge L (prev L x) y, vEdge L x y, vEdge L x (prev L y)} := by
    intro i hi
    simpa only [Finset.mem_insert, Finset.mem_singleton] using
      (mem_support_vertexStab_iff L x y i).mp hi
  exact (Finset.card_le_card hs).trans (card_four_le _ _ _ _)

/-- Each literal plaquette check has ordinary weight at most four. -/
theorem face_label_weight_le_four (x y : Fin L) :
    pauliWeight (label (faceStab L x y)) ≤ 4 := by
  classical
  rw [pauliWeight_label]
  change (faceStab L x y).operators.support.card ≤ 4
  have hs : (faceStab L x y).operators.support ⊆
      {hEdge L x y, hEdge L x (next L y), vEdge L x y, vEdge L (next L x) y} := by
    intro i hi
    simpa only [Finset.mem_insert, Finset.mem_singleton] using
      (mem_support_faceStab_iff L x y i).mp hi
  exact (Finset.card_le_card hs).trans (card_four_le _ _ _ _)

/-- The entire actual full presentation has uniform check weight at most four. -/
theorem fullPresentation_weight_le_four (j : Fin (fullPresentation L).generatorCount) :
    pauliWeight ((fullPresentation L).generator j) ≤ 4 := by
  change pauliWeight (label ((generatorsList L).get j)) ≤ 4
  have hmem : (generatorsList L).get j ∈ generators L := by
    rw [← listToSet_generatorsList]
    exact List.mem_iff_get.mpr ⟨j, rfl⟩
  rcases hmem with ⟨⟨x, y⟩, hxy⟩ | ⟨⟨x, y⟩, hxy⟩
  · rw [← hxy]
    exact vertex_label_weight_le_four L x y
  · rw [← hxy]
    exact face_label_weight_le_four L x y

/-- A concrete ordinary logical Pauli exists for every L ≥ 2. -/
theorem hasLogical : (code L).HasLogical :=
  hasLogical_of_hasCodeDistance (toricStabilizerCode L) (toricCodeN_distance_eq_L L)

/-- The complete mixed-Pauli distance lower bound. -/
theorem distanceAtLeast : (code L).DistanceAtLeast L :=
  distanceAtLeast_of_hasCodeDistance (toricStabilizerCode L) (toricCodeN_distance_eq_L L)

/-- The attained binary ordinary minimum is exactly the physical side length. -/
theorem ordinaryDistance_eq (h : (code L).HasLogical) :
    (code L).ordinaryDistance h = L :=
  ordinaryDistance_of_hasCodeDistance (toricStabilizerCode L) (toricCodeN_distance_eq_L L) h

/-- Nontriviality proves a positive actual encoded dimension, without relying on
an unverified interpretation of the packaged code's k parameter. -/
theorem encodedQubits_pos : 0 < (code L).encodedQubits :=
  (code L).encodedQubits_pos_iff_hasLogical.mpr (hasLogical L)

/-- Odd increasing side lengths avoid the smallest degenerate torus. -/
def sideLength (m : ℕ) : ℕ := 2 * m + 3

instance sideLength_at_least_two (m : ℕ) : Fact (2 ≤ sideLength m) :=
  ⟨by unfold sideLength; omega⟩

/-- The endpoint sequence consists of these same actual toric codes. -/
noncomputable def family : StabilizerFamily where
  n m := 2 * sideLength m * sideLength m
  code m := code (sideLength m)

theorem family_hasLogical (m : ℕ) : (family.code m).HasLogical :=
  hasLogical (sideLength m)

theorem family_distance_eq (m : ℕ) :
    (family.code m).ordinaryDistance (family_hasLogical m) = sideLength m :=
  ordinaryDistance_eq (sideLength m) (family_hasLogical m)

/-- Block sizes grow without taking a subsequence of a different code family. -/
theorem family_size_tendsto : Filter.Tendsto family.n Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop_atTop.mpr
  intro b
  refine ⟨b, fun m hm => ?_⟩
  change b ≤ 2 * (2 * m + 3) * (2 * m + 3)
  nlinarith

end FractionalDimension.ToricEndpointCode
