import FractionalDimension.DistanceMinimum
import QuantumInformation.Foundations.BinarySymplectic.SymplecticInner
import QuantumInformation.Codes.Logical.CodeDistance

/-!
# Exact binary representation of Pauli stabilizer groups

The map forgets scalar phase and retains both X and Z coordinates at every
physical qubit.  Its image is the entire binary stabilizer, not a selected
CSS sector.  Logical operators and their ordinary mixed-Pauli weights are
preserved.  A full generating list is transported without deleting rows.
-/

namespace FractionalDimension.ToricBinaryBridge

open QuantumInformation
open QuantumInformation.StabilizerGroup
open QuantumInformation.NQubitPauliGroupElement

variable {n : ℕ}

/-- Split the standard concatenated symplectic coordinates into X and Z parts. -/
def splitCoordinates : (Fin (n + n) → F2) →ₗ[F2] Pauli n where
  toFun v := (fun i => v (Fin.castAdd n i), fun i => v (Fin.natAdd n i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The exact phase-forgetting binary label, on the same physical qubits. -/
def label (g : NQubitPauliGroupElement n) : Pauli n :=
  splitCoordinates (NQubitPauliOperator.toSymplectic g.operators)

@[simp] theorem label_fst (g : NQubitPauliGroupElement n) (i : Fin n) :
    (label g).1 i = (g.operators i).toSymplecticSingle.1 :=
  NQubitPauliOperator.toSymplectic_X_part g.operators i

@[simp] theorem label_snd (g : NQubitPauliGroupElement n) (i : Fin n) :
    (label g).2 i = (g.operators i).toSymplecticSingle.2 :=
  NQubitPauliOperator.toSymplectic_Z_part g.operators i

@[simp] theorem label_one : label (1 : NQubitPauliGroupElement n) = 0 := by
  simp only [label, QuantumInformation.toSymplectic_one_operators, map_zero]

@[simp] theorem label_mul (g h : NQubitPauliGroupElement n) :
    label (g * h) = label g + label h := by
  apply Prod.ext
  · funext i
    change NQubitPauliOperator.toSymplectic (g * h).operators (Fin.castAdd n i) = _
    exact QuantumInformation.toSymplectic_mul g h (Fin.castAdd n i)
  · funext i
    change NQubitPauliOperator.toSymplectic (g * h).operators (Fin.natAdd n i) = _
    exact QuantumInformation.toSymplectic_mul g h (Fin.natAdd n i)

@[simp] theorem label_inv (g : NQubitPauliGroupElement n) : label g⁻¹ = label g := by
  simp only [label, QuantumInformation.toSymplectic_inv_operators]

/-- Equality of labels forgets precisely the global scalar phase. -/
theorem label_eq_iff (g h : NQubitPauliGroupElement n) :
    label g = label h ↔ g.operators = h.operators := by
  constructor
  · intro heq
    funext i
    apply PauliOperator.toSymplecticSingle_injective
    apply Prod.ext
    · simpa only [label_fst] using congrArg (fun p : Pauli n => p.1 i) heq
    · simpa only [label_snd] using congrArg (fun p : Pauli n => p.2 i) heq
  · intro heq
    simp only [label, heq]

private def operatorOfBits (a b : F2) : PauliOperator :=
  if a = 0 then (if b = 0 then .I else .Z) else (if b = 0 then .X else .Y)

private theorem operatorOfBits_coordinates (a b : F2) :
    (operatorOfBits a b).toSymplecticSingle = (a, b) := by
  fin_cases a <;> fin_cases b <;> decide

/-- Every mixed binary Pauli has a phase-zero physical Pauli representative. -/
theorem label_surjective : Function.Surjective (label (n := n)) := by
  intro p
  refine ⟨⟨0, fun i => operatorOfBits (p.1 i) (p.2 i)⟩, ?_⟩
  apply Prod.ext
  · funext i
    rw [label_fst]
    exact congrArg Prod.fst (operatorOfBits_coordinates (p.1 i) (p.2 i))
  · funext i
    rw [label_snd]
    exact congrArg Prod.snd (operatorOfBits_coordinates (p.1 i) (p.2 i))

@[simp] theorem nonidentityAt_label_iff (g : NQubitPauliGroupElement n) (i : Fin n) :
    nonidentityAt (label g) i ↔ g.operators i ≠ PauliOperator.I := by
  simp only [nonidentityAt, label_fst, label_snd]
  cases g.operators i <;> decide

/-- Ordinary Pauli weight counts Y once on both sides of the bridge. -/
@[simp] theorem pauliWeight_label (g : NQubitPauliGroupElement n) :
    pauliWeight (label g) = weight g := by
  classical
  unfold pauliWeight weight NQubitPauliOperator.weight NQubitPauliOperator.support
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, nonidentityAt_label_iff]

private theorem sub_eq_add_F2 (a b : F2) : a - b = a + b := by
  fin_cases a <;> fin_cases b <;> decide

/-- The repository pairing equals the Toolbox commutation pairing exactly. -/
theorem symplectic_label (g h : NQubitPauliGroupElement n) :
    symplectic (label g) (label h) =
      NQubitPauliOperator.symplecticInner g.operators h.operators := by
  simp only [symplectic, label_fst, label_snd, sub_eq_add_F2,
    NQubitPauliOperator.symplecticInner, PauliOperator.symplecticProductSingle]

theorem commutes_iff_symplectic_label_zero (g h : NQubitPauliGroupElement n) :
    g * h = h * g ↔ symplectic (label g) (label h) = 0 := by
  rw [symplectic_label]
  exact NQubitPauliOperator.commutes_iff_symplectic_inner_zero g h

/-- The full phase-forgetting image of a stabilizer subgroup is an F2 submodule. -/
noncomputable def stabilizerImage (S : StabilizerGroup n) : Submodule F2 (Pauli n) where
  carrier := {p | ∃ g ∈ S.toSubgroup, label g = p}
  zero_mem' := ⟨1, S.toSubgroup.one_mem, label_one⟩
  add_mem' := by
    rintro p q ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
    exact ⟨g * h, S.toSubgroup.mul_mem hg hh, label_mul g h⟩
  smul_mem' := by
    intro a p hp
    fin_cases a
    · change ∃ g ∈ S.toSubgroup, label g = (0 : F2) • p
      rw [zero_smul]
      exact ⟨1, S.toSubgroup.one_mem, label_one⟩
    · change ∃ g ∈ S.toSubgroup, label g = (1 : F2) • p
      rw [one_smul]
      exact hp

/-- The same physical stabilizer code in the manuscript's binary representation. -/
noncomputable def binaryStabilizer (S : StabilizerGroup n) : BinaryStabilizer n where
  stabilizer := stabilizerImage S
  isotropic := by
    rintro p ⟨g, hg, rfl⟩ q ⟨h, hh, rfl⟩
    exact (commutes_iff_symplectic_label_zero g h).mp (S.is_abelian g h hg hh)

@[simp] theorem mem_binaryStabilizer_iff (S : StabilizerGroup n) (p : Pauli n) :
    p ∈ (binaryStabilizer S).stabilizer ↔ ∃ g ∈ S.toSubgroup, label g = p :=
  Iff.rfl

/-- Logical nontriviality agrees exactly, including the quotient by scalar phases. -/
theorem logical_label_iff (S : StabilizerGroup n) (g : NQubitPauliGroupElement n) :
    (binaryStabilizer S).Logical (label g) ↔ IsNontrivialLogicalOperator g S := by
  rw [IsNontrivialLogicalOperator_iff]
  constructor
  · rintro ⟨hcentral, hnot⟩
    constructor
    · apply (mem_centralizer_iff g S).mpr
      intro h hh
      exact ((commutes_iff_symplectic_label_zero g h).mpr
        (hcentral (label h) ⟨h, hh, rfl⟩)).symm
    · intro h hh heq
      exact hnot ⟨h, hh, (label_eq_iff h g).mpr heq⟩
  · rintro ⟨hcentral, hnot⟩
    constructor
    · rintro p ⟨h, hh, rfl⟩
      exact (commutes_iff_symplectic_label_zero g h).mp
        (((mem_centralizer_iff g S).mp hcentral h hh).symm)
    · rintro ⟨h, hh, heq⟩
      exact hnot h hh ((label_eq_iff h g).mp heq)

/-- Phase-forgetting carries subgroup closure into linear span. -/
theorem label_mem_span_of_mem_closure {A : Set (NQubitPauliGroupElement n)}
    {g : NQubitPauliGroupElement n} (hg : g ∈ Subgroup.closure A) :
    label g ∈ Submodule.span F2 (label '' A) := by
  refine Subgroup.closure_induction
    (p := fun g _ => label g ∈ Submodule.span F2 (label '' A)) ?_ ?_ ?_ ?_ hg
  · intro g hg
    exact Submodule.subset_span ⟨g, hg, rfl⟩
  · rw [label_one]
    exact Submodule.zero_mem _
  · intro g h _ _ hg hh
    rw [label_mul]
    exact Submodule.add_mem _ hg hh
  · intro g _ hg
    simpa only [label_inv] using hg

/-- A generating list spans the complete binary image without discarding rows. -/
theorem span_labels_eq (S : StabilizerGroup n)
    (L : List (NQubitPauliGroupElement n))
    (hclosure : S.toSubgroup = Subgroup.closure (listToSet L)) :
    Submodule.span F2 (Set.range (fun j : Fin L.length => label (L.get j))) =
      (binaryStabilizer S).stabilizer := by
  have himage : label '' listToSet L =
      Set.range (fun j : Fin L.length => label (L.get j)) := by
    ext p
    constructor
    · rintro ⟨g, hg, rfl⟩
      change g ∈ L at hg
      obtain ⟨j, hj⟩ := List.mem_iff_get.mp hg
      exact ⟨j, congrArg label hj⟩
    · rintro ⟨j, rfl⟩
      exact ⟨L.get j, List.mem_iff_get.mpr ⟨j, rfl⟩, rfl⟩
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro p ⟨j, rfl⟩
    refine ⟨L.get j, ?_, rfl⟩
    rw [hclosure]
    exact Subgroup.subset_closure (List.mem_iff_get.mpr ⟨j, rfl⟩)
  · rintro p ⟨g, hg, rfl⟩
    rw [hclosure] at hg
    rw [← himage]
    exact label_mem_span_of_mem_closure hg

/-- Transport the literal full list, retaining redundant and repeated checks. -/
noncomputable def presentation (S : StabilizerGroup n)
    (L : List (NQubitPauliGroupElement n))
    (hclosure : S.toSubgroup = Subgroup.closure (listToSet L)) :
    GeneratingPresentation (binaryStabilizer S) where
  generatorCount := L.length
  generator j := label (L.get j)
  span_eq := span_labels_eq S L hclosure

/-- The transported graph is precisely common physical support in the full list. -/
theorem presentation_graph_adj_iff (S : StabilizerGroup n)
    (L : List (NQubitPauliGroupElement n))
    (hclosure : S.toSubgroup = Subgroup.closure (listToSet L)) (i j : Fin n) :
    (presentation S L hclosure).graph.Adj i j ↔
      i ≠ j ∧ ∃ k : Fin L.length,
        (L.get k).operators i ≠ PauliOperator.I ∧
        (L.get k).operators j ≠ PauliOperator.I := by
  simp only [GeneratingPresentation.graph_adj_iff, presentation,
    nonidentityAt_label_iff]

/-- Any actual Toolbox distance gives a nonempty binary logical sector. -/
theorem hasLogical_of_hasCodeDistance {k d : ℕ} (C : StabilizerCode n k)
    (hd : HasCodeDistance C d) : (binaryStabilizer C.toStabilizerGroup).HasLogical := by
  obtain ⟨g, hg, _⟩ := hd.2.2
  exact ⟨label g, (logical_label_iff C.toStabilizerGroup g).mpr hg⟩

/-- The lower distance bound holds for every mixed binary logical Pauli. -/
theorem distanceAtLeast_of_hasCodeDistance {k d : ℕ} (C : StabilizerCode n k)
    (hd : HasCodeDistance C d) : (binaryStabilizer C.toStabilizerGroup).DistanceAtLeast d := by
  intro p hp
  obtain ⟨g, rfl⟩ := label_surjective p
  have hg := (logical_label_iff C.toStabilizerGroup g).mp hp
  have hw : 0 < weight g := by
    by_contra hnot
    have hz : weight g = 0 := Nat.eq_zero_of_not_pos hnot
    have hpz : label g = 0 := (DistanceMinimum.weight_eq_zero_iff (label g)).mp
      ((pauliWeight_label g).trans hz)
    apply hp.2
    rw [hpz]
    exact (binaryStabilizer C.toStabilizerGroup).stabilizer.zero_mem
  rw [pauliWeight_label]
  exact hd.2.1 g hg hw

/-- The binary attained ordinary minimum equals the Toolbox distance exactly. -/
theorem ordinaryDistance_of_hasCodeDistance {k d : ℕ} (C : StabilizerCode n k)
    (hd : HasCodeDistance C d)
    (hlog : (binaryStabilizer C.toStabilizerGroup).HasLogical) :
    (binaryStabilizer C.toStabilizerGroup).ordinaryDistance hlog = d := by
  obtain ⟨g, hg, hw⟩ := hd.2.2
  exact (binaryStabilizer C.toStabilizerGroup).ordinaryDistance_eq_of_lower_witness
    hlog d (distanceAtLeast_of_hasCodeDistance C hd) (label g)
    ((logical_label_iff C.toStabilizerGroup g).mpr hg) ((pauliWeight_label g).trans hw)

end FractionalDimension.ToricBinaryBridge
