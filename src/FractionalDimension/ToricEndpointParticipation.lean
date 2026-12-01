import FractionalDimension.ToricEndpointGeometry
import Mathlib.Data.List.Nodup
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Indexed participation in the full toric check list

Rows are counted by their original list indices.  The injective tag map uses
star/plaquette type and lattice position; no deduplication of Pauli operators
is used to obtain the bound of four occurrences per qubit.
-/

namespace FractionalDimension.ToricEndpointParticipation

open QuantumInformation
open QuantumInformation.StabilizerGroup.ToricCodeN
open ToricBinaryBridge ToricEndpointCode ToricEndpointGeometry

variable (L : ℕ) [Fact (2 ≤ L)]

abbrev CheckTag := (Fin L × Fin L) ⊕ (Fin L × Fin L)

def checkTags : List (CheckTag L) :=
  (coords L).map Sum.inl ++ (coords L).map Sum.inr

def checkOfTag : CheckTag L → NQubitPauliGroupElement (2 * L * L)
  | .inl (x, y) => vertexStab L x y
  | .inr (x, y) => faceStab L x y

theorem checkTags_nodup : (checkTags L).Nodup := by
  have hcoords : (coords L).Nodup :=
    List.Nodup.product (List.nodup_finRange L) (List.nodup_finRange L)
  rw [checkTags, List.nodup_append]
  refine ⟨hcoords.map (by intro a b h; exact Sum.inl.inj h),
    hcoords.map (by intro a b h; exact Sum.inr.inj h), ?_⟩
  intro a ha b hb hab
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb
  cases hab

theorem generatorsList_eq_map_tags :
    generatorsList L = (checkTags L).map (checkOfTag L) := by
  simp only [checkTags, List.map_append, List.map_map, generatorsList,
    generatorsListZ, generatorsListX, Function.comp_def, checkOfTag]

theorem checkTags_length_eq : (checkTags L).length = (generatorsList L).length := by
  rw [generatorsList_eq_map_tags, List.length_map]

/-- The tag of an actual original list index; this retains list multiplicity. -/
def tagOfIndex (j : Fin (generatorsList L).length) : CheckTag L :=
  (checkTags L).get ⟨j.val, by rw [checkTags_length_eq]; exact j.isLt⟩

theorem tagOfIndex_injective : Function.Injective (tagOfIndex L) := by
  intro i j hij
  have heq := (List.nodup_iff_injective_get.mp (checkTags_nodup L)) hij
  exact Fin.ext (congrArg (fun k : Fin (checkTags L).length => k.val) heq)

theorem generatorsList_get_eq (j : Fin (generatorsList L).length) :
    (generatorsList L).get j = checkOfTag L (tagOfIndex L j) := by
  have hj : j.val < (checkTags L).length := by
    rw [checkTags_length_eq]
    exact j.isLt
  change (generatorsList L)[j.val] = checkOfTag L ((checkTags L)[j.val]'hj)
  simp only [generatorsList_eq_map_tags, List.getElem_map]

/-- The four named checks possibly incident to a horizontal edge. -/
def horizontalCandidates (x y : Fin L) : Finset (CheckTag L) :=
  {Sum.inl (x, y), Sum.inl (next L x, y), Sum.inr (x, y), Sum.inr (x, prev L y)}

/-- The four named checks possibly incident to a vertical edge. -/
def verticalCandidates (x y : Fin L) : Finset (CheckTag L) :=
  {Sum.inl (x, y), Sum.inl (x, next L y), Sum.inr (x, y), Sum.inr (prev L x, y)}

private theorem card_four_le {α : Type*} [DecidableEq α] (a b c d : α) :
    ({a, b, c, d} : Finset α).card ≤ 4 := by
  have h1 := Finset.card_insert_le a ({b, c, d} : Finset α)
  have h2 := Finset.card_insert_le b ({c, d} : Finset α)
  have h3 := Finset.card_insert_le c ({d} : Finset α)
  simp only [Finset.card_singleton] at h1 h2 h3
  omega

@[simp] private theorem vEdge_ne_hEdge (x y a b : Fin L) :
    vEdge L x y ≠ hEdge L a b := (hEdge_ne_vEdge L a b x y).symm

theorem horizontal_incident_tag_mem (x y : Fin L) (t : CheckTag L)
    (ht : nonidentityAt (label (checkOfTag L t)) (hEdge L x y)) :
    t ∈ horizontalCandidates L x y := by
  rw [nonidentityAt_label_iff] at ht
  cases t with
  | inl ab =>
    rcases ab with ⟨a, b⟩
    have hs := (NQubitPauliOperator.mem_support (vertexStab L a b).operators _).mpr ht
    simp only [mem_support_vertexStab_iff, hEdge_eq_iff, hEdge_ne_vEdge,
      false_or, or_false] at hs
    rcases hs with ⟨rfl, rfl⟩ | ⟨hx, rfl⟩
    · simp [horizontalCandidates]
    · have ha : a = next L x :=
        ((Stabilizer.Lattice.eq_prev_iff_next_eq L x a).mp hx).symm
      subst a
      simp [horizontalCandidates]
  | inr ab =>
    rcases ab with ⟨a, b⟩
    have hs := (NQubitPauliOperator.mem_support (faceStab L a b).operators _).mpr ht
    simp only [mem_support_faceStab_iff, hEdge_eq_iff, hEdge_ne_vEdge,
      false_or, or_false] at hs
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, hy⟩
    · simp [horizontalCandidates]
    · have hb : b = prev L y :=
        ((Stabilizer.Lattice.prev_eq_iff_eq_next L y b).mpr hy).symm
      subst b
      simp [horizontalCandidates]

theorem vertical_incident_tag_mem (x y : Fin L) (t : CheckTag L)
    (ht : nonidentityAt (label (checkOfTag L t)) (vEdge L x y)) :
    t ∈ verticalCandidates L x y := by
  rw [nonidentityAt_label_iff] at ht
  cases t with
  | inl ab =>
    rcases ab with ⟨a, b⟩
    have hs := (NQubitPauliOperator.mem_support (vertexStab L a b).operators _).mpr ht
    simp only [mem_support_vertexStab_iff, vEdge_eq_iff, vEdge_ne_hEdge,
      false_or, or_false] at hs
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, hy⟩
    · simp [verticalCandidates]
    · have hb : b = next L y :=
        ((Stabilizer.Lattice.eq_prev_iff_next_eq L y b).mp hy).symm
      subst b
      simp [verticalCandidates]
  | inr ab =>
    rcases ab with ⟨a, b⟩
    have hs := (NQubitPauliOperator.mem_support (faceStab L a b).operators _).mpr ht
    simp only [mem_support_faceStab_iff, vEdge_eq_iff, vEdge_ne_hEdge,
      false_or, or_false] at hs
    rcases hs with ⟨rfl, rfl⟩ | ⟨hx, rfl⟩
    · simp [verticalCandidates]
    · have ha : a = prev L x :=
        ((Stabilizer.Lattice.prev_eq_iff_eq_next L x a).mpr hx).symm
      subst a
      simp [verticalCandidates]

private theorem occurrence_card_le_of_tags (q : Fin (2 * L * L))
    (T : Finset (CheckTag L)) (hT : T.card ≤ 4)
    (hincident : ∀ t, nonidentityAt (label (checkOfTag L t)) q → t ∈ T) :
    Nat.card {j : Fin (fullPresentation L).generatorCount //
      nonidentityAt ((fullPresentation L).generator j) q} ≤ 4 := by
  classical
  change Nat.card {j : Fin (generatorsList L).length //
    nonidentityAt (label ((generatorsList L).get j)) q} ≤ 4
  let f : {j : Fin (generatorsList L).length //
      nonidentityAt (label ((generatorsList L).get j)) q} → T := fun j =>
    ⟨tagOfIndex L j.val, by
      apply hincident
      have hj := j.property
      change nonidentityAt (label ((generatorsList L).get j.val)) q at hj
      rwa [generatorsList_get_eq] at hj⟩
  have hf : Function.Injective f := by
    intro i j hij
    apply Subtype.ext
    exact tagOfIndex_injective L (congrArg Subtype.val hij)
  calc
    Nat.card {j : Fin (generatorsList L).length //
        nonidentityAt (label ((generatorsList L).get j)) q} ≤ Nat.card T :=
      Nat.card_le_card_of_injective f hf
    _ = T.card := by simp [Nat.card_eq_fintype_card]
    _ ≤ 4 := hT

/-- Every physical qubit occurs in at most four original list entries.  This
counts indices, so repeated or redundant checks have not been discarded. -/
theorem fullPresentation_occurrence_card_le_four (q : Fin (2 * L * L)) :
    Nat.card {j : Fin (fullPresentation L).generatorCount //
      nonidentityAt ((fullPresentation L).generator j) q} ≤ 4 := by
  rcases qubit_is_horizontal_or_vertical L q with ⟨x, y, rfl⟩ | ⟨x, y, rfl⟩
  · exact occurrence_card_le_of_tags L (hEdge L x y) (horizontalCandidates L x y)
      (card_four_le _ _ _ _) (horizontal_incident_tag_mem L x y)
  · exact occurrence_card_le_of_tags L (vEdge L x y) (verticalCandidates L x y)
      (card_four_le _ _ _ _) (vertical_incident_tag_mem L x y)

end FractionalDimension.ToricEndpointParticipation
