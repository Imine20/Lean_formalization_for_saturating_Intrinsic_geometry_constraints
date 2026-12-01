import FractionalDimension.ToricEndpointCode
import FractionalDimension.SaturationEndpointAlgebra
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Actual toric encoded rank and endpoint parameter scales

The source-proved row-independence theorem is private only at the naming
level.  The stable wrapper below reuses its kernel proof, bound to the vendored
`QuantumInformation/Applications/Toric/StabilizerCode.lean` with SHA256
`d05dc99082f20084163e552bafe609363569b0e12d75a62d1ba0a91a9c8a009e`
for the original source.  The isolated vendored copy appends a public wrapper,
without modifying that proof; its derived SHA256 is
`0121ca82bb04684fc00ea020710a52de01f446b58679975a89bd338765b3b098`.
No packaged k parameter is assumed to equal the actual binary encoded rank.
The rank computation transports the proved rows through an injective linear
coordinate map and uses their full subgroup-span equality.
-/

namespace FractionalDimension.ToricEndpointRank

open QuantumInformation
open QuantumInformation.StabilizerGroup.ToricCodeN
open QuantumInformation.NQubitPauliGroupElement
open ToricBinaryBridge ToricEndpointCode Filter

/-- Public wrapper around the exact kernel-proved independence of the trimmed
physical toric generator rows in the pinned vendored source. -/
theorem toric_rows_independent (L : ℕ) [Fact (2 ≤ L)] :
    rowsLinearIndependent (generatorsListPackaged L) :=
  rowsLinearIndependent_generatorsListPackaged_public L

/-- Splitting concatenated coordinates is injective on the entire ambient space. -/
theorem splitCoordinates_injective (n : ℕ) :
    Function.Injective (splitCoordinates (n := n)) := by
  intro v w hvw
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · exact congrArg (fun p : Pauli n => p.1 j) hvw
  · exact congrArg (fun p : Pauli n => p.2 j) hvw

/-- The binary labels of the trimmed independent list are linearly independent. -/
theorem packaged_labels_independent (L : ℕ) [Fact (2 ≤ L)] :
    LinearIndependent F2 (fun j : Fin (generatorsListPackaged L).length =>
      label ((generatorsListPackaged L).get j)) := by
  have hrows : LinearIndependent F2 (fun j : Fin (generatorsListPackaged L).length =>
      checkMatrix (generatorsListPackaged L) j) := toric_rows_independent L
  exact hrows.map_injOn splitCoordinates (splitCoordinates_injective _).injOn

/-- The rank is computed for the same binary code represented by the full
star/plaquette list; the trimmed list is only a basis used in this proof. -/
theorem stabilizer_finrank (L : ℕ) [Fact (2 ≤ L)] :
    Module.finrank F2 (code L).stabilizer = 2 * L * L - 2 := by
  change Module.finrank F2
    (binaryStabilizer (toricStabilizerCode L).toStabilizerGroup).stabilizer = _
  rw [← span_labels_eq (toricStabilizerCode L).toStabilizerGroup
    (generatorsListPackaged L) rfl]
  simpa only [Fintype.card_fin, generatorsListPackaged_length] using
    finrank_span_eq_card (packaged_labels_independent L)

/-- The actual encoded-qubit number of the binary toric stabilizer is two. -/
theorem encodedQubits_eq_two (L : ℕ) [Fact (2 ≤ L)] : (code L).encodedQubits = 2 := by
  change 2 * L * L - Module.finrank F2 (code L).stabilizer = 2
  rw [stabilizer_finrank]
  have hL : 2 ≤ L := Fact.out
  have hn : 2 ≤ 2 * L * L := by nlinarith
  omega

/-- All six separate endpoint estimates hold with exact constants. -/
theorem family_six_bounds : ActualParameterScales.SixBounds family 2 family_hasLogical
    (fun m => (sideLength m : ℝ)) := by
  refine ⟨2, 2, 2, 2, 1, 1, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ?_⟩
  intro m
  have hk : (family.code m).encodedQubits = 2 := encodedQubits_eq_two (sideLength m)
  have hd : ActualParameterScales.distance family family_hasLogical m = sideLength m :=
    family_distance_eq m
  have hn : (family.n m : ℝ) = 2 * (sideLength m : ℝ) ^ (2 : ℝ) := by
    simp only [family, Nat.cast_mul, Nat.cast_ofNat, Real.rpow_two]
    ring
  rw [hn, hk, hd]
  norm_num

/-- The physical side length tends to infinity. -/
theorem sideLength_tendsto : Tendsto sideLength atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro b
  refine ⟨b, fun m hm => ?_⟩
  unfold sideLength
  omega

/-- All actual parameter scales and the first saturation at beta=2.  The
second saturation follows through `Consequences.distance_saturation_theta`. -/
theorem family_parameter_consequences :
    ActualParameterScales.Consequences family 2 family_hasLogical
      (fun m => (sideLength m : ℝ)) := by
  apply ActualParameterScales.consequences_of_six_bounds_beta_gt_one
    family 2 family_hasLogical (fun m => (sideLength m : ℝ)) (by norm_num)
  · intro m
    exact_mod_cast (show 0 < sideLength m by unfold sideLength; omega)
  · exact tendsto_natCast_atTop_atTop.comp sideLength_tendsto
  · exact family_six_bounds

/-- The second capacity saturation is about the same attained ordinary minima. -/
theorem family_distance_saturation_theta :
    Asymptotics.IsTheta atTop
      (fun m => (ActualParameterScales.distance family family_hasLogical m : ℝ) ^ (2 : ℝ))
      (fun m => (family.n m : ℝ)) := by
  have hexponent : (2 : ℝ) / (2 - 1) = 2 := by norm_num
  simpa only [hexponent] using
    family_parameter_consequences.distance_saturation_theta (by norm_num : (1 : ℝ) < 2)

end FractionalDimension.ToricEndpointRank
