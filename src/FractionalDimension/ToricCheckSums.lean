import FractionalDimension.ToricEndpointCSS
import FractionalDimension.ToricQuadraticFilling

/-!
# Actual toric check sums and coefficient fillings

The two chain maps below land in the same physical binary Pauli space.
Their single-cell images are the literal checks in the full presentation.
Every stabilizer is a sum of one primal and one dual filling, and each
sector's true edge weight is bounded by the ordinary mixed Pauli weight.
-/

namespace FractionalDimension.ToricCheckSums

open QuantumInformation QuantumInformation.StabilizerGroup
open QuantumInformation.StabilizerGroup.ToricCodeN
open QuantumInformation.Stabilizer.Lattice
open QuantumInformation.Stabilizer.Homological.HomologicalCode
open ToricBinaryBridge ToricEndpointCode ToricQuadraticFilling
open scoped BigOperators

variable (L : ℕ) [Fact (2 ≤ L)]

noncomputable def xLabel : C1 L →ₗ[F2] Pauli (2 * L * L) where
  toFun c := label (toricXOperatorOfChain L c)
  map_add' c d := by rw [toricXOperatorOfChain_add, label_mul]
  map_smul' a c := by
    fin_cases a
    · change label (toricXOperatorOfChain L (0 • c)) = 0 • label (toricXOperatorOfChain L c)
      rw [zero_smul, toricXOperatorOfChain_zero, label_one, zero_smul]
    · change label (toricXOperatorOfChain L (1 • c)) = 1 • label (toricXOperatorOfChain L c)
      rw [one_smul, one_smul]

noncomputable def zLabel : C1 L →ₗ[F2] Pauli (2 * L * L) where
  toFun c := label (toricZOperatorOfChain L c)
  map_add' c d := by rw [toricZOperatorOfChain_add, label_mul]
  map_smul' a c := by
    fin_cases a
    · change label (toricZOperatorOfChain L (0 • c)) = 0 • label (toricZOperatorOfChain L c)
      rw [zero_smul, toricZOperatorOfChain_zero, label_one, zero_smul]
    · change label (toricZOperatorOfChain L (1 • c)) = 1 • label (toricZOperatorOfChain L c)
      rw [one_smul, one_smul]

theorem xLabel_snd (c : C1 L) : (xLabel L c).2 = 0 := by
  have hX := chainXOperator_isXType (X := toricHomologicalCode L) c
  rw [toricHomologicalCode_chainXOperator_eq] at hX
  funext q
  change (label (toricXOperatorOfChain L c)).2 q = 0
  rw [label_snd]
  rcases hX.2 q with h | h <;> rw [h] <;> rfl

theorem zLabel_fst (c : C1 L) : (zLabel L c).1 = 0 := by
  have hZ := chainZOperator_isZType (X := toricHomologicalCode L) c
  rw [toricHomologicalCode_chainZOperator_eq] at hZ
  funext q
  change (label (toricZOperatorOfChain L c)).1 q = 0
  rw [label_fst]
  rcases hZ.2 q with h | h <;> rw [h] <;> rfl

theorem weight_xLabel (c : C1 L) : pauliWeight (xLabel L c) = edgeWeight c := by
  change pauliWeight (label (toricXOperatorOfChain L c)) = _
  rw [pauliWeight_label, ← toricHomologicalCode_chainXOperator_eq]
  exact weight_chainXOperator (X := toricHomologicalCode L) c

theorem weight_zLabel (c : C1 L) : pauliWeight (zLabel L c) = edgeWeight c := by
  change pauliWeight (label (toricZOperatorOfChain L c)) = _
  rw [pauliWeight_label, ← toricHomologicalCode_chainZOperator_eq]
  exact weight_chainZOperator (X := toricHomologicalCode L) c

theorem x_weight_le_sum (c d : C1 L) :
    edgeWeight c ≤ pauliWeight (xLabel L c + zLabel L d) := by
  have hp : ((xLabel L c + zLabel L d).1, 0) = xLabel L c := by
    apply Prod.ext
    · simp [zLabel_fst]
    · exact (xLabel_snd L c).symm
  calc
    edgeWeight c = pauliWeight (xLabel L c) := (weight_xLabel L c).symm
    _ = pauliWeight ((xLabel L c + zLabel L d).1, 0) := congrArg pauliWeight hp.symm
    _ ≤ pauliWeight (xLabel L c + zLabel L d) := CSSDistance.pureX_weight_le _

theorem z_weight_le_sum (c d : C1 L) :
    edgeWeight d ≤ pauliWeight (xLabel L c + zLabel L d) := by
  have hp : (0, (xLabel L c + zLabel L d).2) = zLabel L d := by
    apply Prod.ext
    · exact (zLabel_fst L d).symm
    · simp [xLabel_snd]
  calc
    edgeWeight d = pauliWeight (zLabel L d) := (weight_zLabel L d).symm
    _ = pauliWeight (0, (xLabel L c + zLabel L d).2) := congrArg pauliWeight hp.symm
    _ ≤ pauliWeight (xLabel L c + zLabel L d) := CSSDistance.pureZ_weight_le _

theorem xLabel_singleFace (a : Fin L × Fin L) :
    xLabel L (QuantumInformation.Stabilizer.Lattice.toricBoundary2 L (QuantumInformation.Stabilizer.Lattice.singleFace a)) = label (faceStab L a.1 a.2) := by
  change label (toricXOperatorOfChain L (QuantumInformation.Stabilizer.Lattice.toricBoundary2 L (QuantumInformation.Stabilizer.Lattice.singleFace a))) = _
  rw [toricXOperatorOfChain_boundary_singleFace]

theorem zLabel_singleVtx (a : Fin L × Fin L) :
    zLabel L (toricVertexCutMap L (singleVtx a)) = label (vertexStab L a.1 a.2) := by
  change label (toricZOperatorOfChain L (toricVertexCutMap L (singleVtx a))) = _
  rw [toricZOperatorOfChain_cutMap_singleVtx]

noncomputable def checkMap : (C2 L × C0 L) →ₗ[F2] Pauli (2 * L * L) where
  toFun fg := xLabel L (QuantumInformation.Stabilizer.Lattice.toricBoundary2 L fg.1) + zLabel L (toricVertexCutMap L fg.2)
  map_add' a b := by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
  map_smul' a fg := by
    change xLabel L (QuantumInformation.Stabilizer.Lattice.toricBoundary2 L (a • fg.1)) +
      zLabel L (toricVertexCutMap L (a • fg.2)) =
      a • (xLabel L (QuantumInformation.Stabilizer.Lattice.toricBoundary2 L fg.1) +
        zLabel L (toricVertexCutMap L fg.2))
    simp only [map_smul, smul_add]

/-- Full-list generation yields actual primal/dual coefficient fillings. -/
theorem stabilizer_le_range_checkMap : (code L).stabilizer ≤ LinearMap.range (checkMap L) := by
  rw [← (fullPresentation L).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  change label ((generatorsList L).get j) ∈ LinearMap.range (checkMap L)
  have hmem : (generatorsList L).get j ∈ generators L := by
    rw [← listToSet_generatorsList]
    exact List.mem_iff_get.mpr ⟨j, rfl⟩
  rcases hmem with ⟨⟨x, y⟩, hxy⟩ | ⟨⟨x, y⟩, hxy⟩
  · rw [← hxy]
    refine ⟨(0, singleVtx (x, y)), ?_⟩
    change xLabel L (QuantumInformation.Stabilizer.Lattice.toricBoundary2 L 0) +
      zLabel L (toricVertexCutMap L (singleVtx (x, y))) = _
    rw [map_zero, map_zero, zero_add, zLabel_singleVtx]
  · rw [← hxy]
    refine ⟨(QuantumInformation.Stabilizer.Lattice.singleFace (x, y), 0), ?_⟩
    change xLabel L (QuantumInformation.Stabilizer.Lattice.toricBoundary2 L (QuantumInformation.Stabilizer.Lattice.singleFace (x, y))) +
      zLabel L (toricVertexCutMap L 0) = _
    rw [map_zero, map_zero, add_zero, xLabel_singleFace]

theorem exists_fillings (p : Pauli (2 * L * L)) (hp : p ∈ (code L).stabilizer) :
    ∃ f : C2 L, ∃ z : C0 L,
      xLabel L (QuantumInformation.Stabilizer.Lattice.toricBoundary2 L f) + zLabel L (toricVertexCutMap L z) = p := by
  obtain ⟨fg, hfg⟩ := stabilizer_le_range_checkMap L hp
  exact ⟨fg.1, fg.2, hfg⟩

noncomputable def coefficientSupport (f : C2 L) : Finset (Fin L × Fin L) := by
  classical
  exact Finset.univ.filter (fun a => f a ≠ 0)

private theorem eq_one_of_ne_zero (a : F2) (ha : a ≠ 0) : a = 1 := by
  rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with h | h
  · exact (ha h).elim
  · exact h

theorem sum_singleFace_support (f : C2 L) :
    (∑ a ∈ coefficientSupport L f, QuantumInformation.Stabilizer.Lattice.singleFace a) = f := by
  classical
  funext p
  by_cases hp : f p = 0
  · simp [Finset.sum_apply, QuantumInformation.Stabilizer.Lattice.singleFace, coefficientSupport, hp, eq_comm]
  · have hp1 := eq_one_of_ne_zero (f p) hp
    simp [Finset.sum_apply, QuantumInformation.Stabilizer.Lattice.singleFace, coefficientSupport, hp1, eq_comm]

theorem sum_singleVtx_support (f : C0 L) :
    (∑ a ∈ coefficientSupport L f, singleVtx a) = f :=
  sum_singleFace_support L f

/-- A coefficient support enumerates precisely that many actual face checks. -/
theorem sum_face_checks (f : C2 L) :
    (∑ a ∈ coefficientSupport L f, label (faceStab L a.1 a.2)) =
      xLabel L (QuantumInformation.Stabilizer.Lattice.toricBoundary2 L f) := by
  conv_rhs => rw [← sum_singleFace_support L f]
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro a ha
  exact (xLabel_singleFace L a).symm

/-- The dual coefficient support enumerates actual vertex checks. -/
theorem sum_vertex_checks (f : C0 L) :
    (∑ a ∈ coefficientSupport L f, label (vertexStab L a.1 a.2)) =
      zLabel L (toricVertexCutMap L f) := by
  conv_rhs => rw [← sum_singleVtx_support L f]
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro a ha
  exact (zLabel_singleVtx L a).symm

end FractionalDimension.ToricCheckSums
