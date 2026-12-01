import FractionalDimension.ToricEndpointCode
import FractionalDimension.NativeCSSPurity

/-!
# Explicit CSS matrices for the same full toric code

A pure full presentation determines X and Z matrices by coordinate projection.
Both matrices use the complete original index set; zero projected rows are
retained. Their orthogonality follows from the actual stabilizer isotropy,
and their joint row span is proved equal to the original stabilizer. The
geometric presentation remains the original full star/plaquette list.
-/

namespace FractionalDimension.PurePresentationMatrices

open NativeCSSPurity

variable {n : ℕ} {C : BinaryStabilizer n} (P : GeneratingPresentation C)

/-- X-coordinate matrix, indexed by every entry of the original full list. -/
def HX : Matrix (Fin P.generatorCount) (Fin n) F2 := fun i => (P.generator i).1

/-- Z-coordinate matrix, indexed by every entry of the original full list. -/
def HZ : Matrix (Fin P.generatorCount) (Fin n) F2 := fun i => (P.generator i).2

theorem X_mem (hp : PurePresentation P) (i : Fin P.generatorCount) :
    (HX P i, 0) ∈ C.stabilizer := by
  change ((P.generator i).1, 0) ∈ C.stabilizer
  rcases hp i with hx | hz
  · rw [hx]
    exact C.stabilizer.zero_mem
  · have heq : ((P.generator i).1, 0) = P.generator i := Prod.ext rfl hz.symm
    rw [heq]
    exact P.generator_mem i

theorem Z_mem (hp : PurePresentation P) (i : Fin P.generatorCount) :
    (0, HZ P i) ∈ C.stabilizer := by
  change (0, (P.generator i).2) ∈ C.stabilizer
  rcases hp i with hx | hz
  · have heq : (0, (P.generator i).2) = P.generator i := Prod.ext hx.symm rfl
    rw [heq]
    exact P.generator_mem i
  · rw [hz]
    exact C.stabilizer.zero_mem

/-- Orthogonality is checked on the actual projected rows of the same code. -/
theorem orthogonal (hp : PurePresentation P) : HX P * (HZ P).transpose = 0 := by
  ext i j
  have h := C.isotropic _ (X_mem P hp i) _ (Z_mem P hp j)
  simpa [Matrix.mul_apply, Matrix.transpose_apply, symplectic] using h

/-- Coordinate splitting preserves the full stabilizer span. -/
theorem rows_span_eq (hp : PurePresentation P) :
    Submodule.span F2 (Set.range (CSSMatrices.row (HX P) (HZ P))) = C.stabilizer := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    cases i with
    | inl i => exact X_mem P hp i
    | inr j => exact Z_mem P hp j
  · rw [← P.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hx : CSSMatrices.row (HX P) (HZ P) (Sum.inl i) ∈
        Submodule.span F2 (Set.range (CSSMatrices.row (HX P) (HZ P))) :=
      Submodule.subset_span ⟨Sum.inl i, rfl⟩
    have hz : CSSMatrices.row (HX P) (HZ P) (Sum.inr i) ∈
        Submodule.span F2 (Set.range (CSSMatrices.row (HX P) (HZ P))) :=
      Submodule.subset_span ⟨Sum.inr i, rfl⟩
    simpa [CSSMatrices.row, HX, HZ] using Submodule.add_mem _ hx hz

private theorem stabilizer_ext {A B : BinaryStabilizer n}
    (h : A.stabilizer = B.stabilizer) : A = B := by
  cases A
  cases B
  cases h
  rfl

/-- The CSS matrix construction is equal to the original physical binary code. -/
theorem toBinaryStabilizer_eq (hp : PurePresentation P) :
    CSSMatrices.toBinaryStabilizer (HX P) (HZ P) (orthogonal P hp) = C := by
  apply stabilizer_ext
  exact rows_span_eq P hp

end FractionalDimension.PurePresentationMatrices

namespace FractionalDimension.ToricEndpointCSS

open QuantumInformation QuantumInformation.StabilizerGroup
open QuantumInformation.StabilizerGroup.ToricCodeN
open QuantumInformation.NQubitPauliGroupElement
open ToricBinaryBridge ToricEndpointCode NativeCSSPurity

variable (L : ℕ) [Fact (2 ≤ L)]

theorem vertex_label_pure (x y : Fin L) : Pure (label (vertexStab L x y)) := by
  left
  funext q
  rw [label_fst]
  rcases (vertexStab_is_ZType L x y).2 q with hI | hZ
  · rw [hI]
    rfl
  · rw [hZ]
    rfl

theorem face_label_pure (x y : Fin L) : Pure (label (faceStab L x y)) := by
  right
  funext q
  rw [label_snd]
  rcases (faceStab_is_XType L x y).2 q with hI | hX
  · rw [hI]
    rfl
  · rw [hX]
    rfl

/-- Every actual listed star or plaquette is a pure CSS check. -/
theorem fullPresentation_pure : PurePresentation (fullPresentation L) := by
  intro j
  change Pure (label ((generatorsList L).get j))
  have hmem : (generatorsList L).get j ∈ generators L := by
    rw [← listToSet_generatorsList]
    exact List.mem_iff_get.mpr ⟨j, rfl⟩
  rcases hmem with ⟨⟨x, y⟩, hxy⟩ | ⟨⟨x, y⟩, hxy⟩
  · rw [← hxy]
    exact vertex_label_pure L x y
  · rw [← hxy]
    exact face_label_pure L x y

/-- Explicit X matrix on the same physical qubits and full check index set. -/
noncomputable def HX := PurePresentationMatrices.HX (fullPresentation L)

/-- Explicit Z matrix on the same physical qubits and full check index set. -/
noncomputable def HZ := PurePresentationMatrices.HZ (fullPresentation L)

theorem orthogonal : HX L * (HZ L).transpose = 0 :=
  PurePresentationMatrices.orthogonal (fullPresentation L) (fullPresentation_pure L)

/-- The endpoint's exact-distance and exact-rank code is literally a CSS code. -/
theorem toBinaryStabilizer_eq_code :
    CSSMatrices.toBinaryStabilizer (HX L) (HZ L) (orthogonal L) = code L :=
  PurePresentationMatrices.toBinaryStabilizer_eq (fullPresentation L) (fullPresentation_pure L)

end FractionalDimension.ToricEndpointCSS
