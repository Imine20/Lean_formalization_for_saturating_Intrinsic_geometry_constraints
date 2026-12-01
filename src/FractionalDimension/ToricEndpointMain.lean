import FractionalDimension.ToricEndpointAhlfors
import FractionalDimension.ToricEndpointCSS
import FractionalDimension.PhysicalMinimum

/-!
# Complete two-dimensional endpoint on one actual code family

The block size, encoded dimension, attained mixed-Pauli minimum, full-list
LDPC bounds and graph geometry all belong to `ToricEndpointCode.family`.
An explicit CSS matrix family is proved equal to that family. Its physical
canonical lift has exactly the original full check graph, and the intrinsic
minimum quantifies over every connected physical signed/mixed presentation,
including arbitrarily and infinitely redundant index types in any universe.
-/

namespace FractionalDimension.ToricEndpointMain

open ToricEndpointCode ToricEndpointGeometry ToricEndpointRank
open ToricEndpointAhlfors ToricEndpointParticipation ToricEndpointCSS
open AhlforsCovering NativeCSSPurity CSSHilbert Filter

universe u

/-- Explicit orthogonal CSS matrices on the same physical qubits at every index. -/
noncomputable def matrices : CSSMatrixFamily where
  n := family.n
  xChecks m := (fullPresentation (sideLength m)).generatorCount
  zChecks m := (fullPresentation (sideLength m)).generatorCount
  HX m := ToricEndpointCSS.HX (sideLength m)
  HZ m := ToricEndpointCSS.HZ (sideLength m)
  orthogonal m := ToricEndpointCSS.orthogonal (sideLength m)

/-- Equality of actual code families, not merely equality of their parameters. -/
theorem matrices_toStabilizerFamily_eq : matrices.toStabilizerFamily = family := by
  have hc : (fun m => CSSMatrices.toBinaryStabilizer
      (matrices.HX m) (matrices.HZ m) (matrices.orthogonal m)) = family.code := by
    funext m
    exact toBinaryStabilizer_eq_code (sideLength m)
  exact congrArg (fun c : (m : ℕ) → BinaryStabilizer (family.n m) =>
    StabilizerFamily.mk family.n c) hc

/-- Lift the original full list to any index universe without changing its values. -/
noncomputable def fullIndexed : IndexedPresentationFamily.{u} matrices.toStabilizerFamily where
  index := (IndexedPresentationFamily.ofPresentationFamily.{u} presentationFamily).index
  generator := (IndexedPresentationFamily.ofPresentationFamily.{u} presentationFamily).generator
  span_eq m := by
    change Submodule.span F2 (Set.range
      ((IndexedPresentationFamily.ofPresentationFamily.{u} presentationFamily).generator m)) =
      (CSSMatrices.toBinaryStabilizer (ToricEndpointCSS.HX (sideLength m))
        (ToricEndpointCSS.HZ (sideLength m)) (ToricEndpointCSS.orthogonal (sideLength m))).stabilizer
    rw [toBinaryStabilizer_eq_code]
    exact (IndexedPresentationFamily.ofPresentationFamily.{u} presentationFamily).span_eq m
  connected := (IndexedPresentationFamily.ofPresentationFamily.{u} presentationFamily).connected

theorem fullIndexed_graphs_eq : fullIndexed.{u}.graphs = presentationGraphs presentationFamily :=
  IndexedPresentationFamily.lifted_graphs_eq presentationFamily

/-- Actual Hilbert-space stabilizer generators lifted from the full original list. -/
noncomputable def physicalPresentation : PhysicalPresentationFamily.{u} matrices :=
  PhysicalPresentationFamily.ofIndexed fullIndexed

/-- The physical closure is the actual CSS stabilizer group supplied by the matrices. -/
theorem physical_generates (m : ℕ) :
    Subgroup.closure (Set.range (physicalPresentation.{u}.operators m)) =
      actualStabilizer (CSSDistance.rowSpace (matrices.HX m))
        (CSSDistance.rowSpace (matrices.HZ m))
        (matrix_orthogonality (matrices.HX m) (matrices.HZ m) (matrices.orthogonal m)) :=
  physicalPresentation.{u}.generates m

/-- The physical presentation has exactly the same full star/plaquette graph. -/
theorem physical_graphs_eq : physicalPresentation.{u}.graphs = presentationGraphs presentationFamily := by
  rw [physicalPresentation, PhysicalPresentationFamily.ofIndexed_graphs_eq]
  exact fullIndexed_graphs_eq

/-- The minimum over arbitrary physical signed/mixed generating families is two. -/
theorem physical_minimum_eq_two : minimumPhysicalIntrinsicDimension.{u} matrices = (2 : EReal) := by
  rw [minimumPhysicalIntrinsicDimension_eq_finite, matrices_toStabilizerFamily_eq]
  exact ToricEndpointAhlfors.minimum_dimension_eq_and_attained.1

/-- The original full check list attains that physical minimum. -/
theorem physical_dimension_eq_two :
    AssouadDim matrices.n physicalPresentation.{u}.graphs = (2 : EReal) := by
  rw [physical_graphs_eq]
  exact ToricEndpointAhlfors.minimum_dimension_eq_and_attained.2

/-- No locality, weight, cardinality or CSS purity restriction is imposed here. -/
theorem all_physical_dimension_lower (P : PhysicalPresentationFamily.{u} matrices) :
    (2 : EReal) ≤ AssouadDim matrices.n P.graphs := by
  have h := iInf_le (fun Q : PhysicalPresentationFamily.{u} matrices =>
    AssouadDim matrices.n Q.graphs) P
  change minimumPhysicalIntrinsicDimension.{u} matrices ≤ _ at h
  rw [physical_minimum_eq_two] at h
  exact h

/-- Exact finite-index saturation identity for the actual n, k and attained d. -/
theorem exact_first_saturation (m : ℕ) :
    ((family.code m).encodedQubits : ℝ) *
      (ActualParameterScales.distance family family_hasLogical m : ℝ) ^ (2 : ℝ) =
      (family.n m : ℝ) := by
  have hk : (family.code m).encodedQubits = 2 := encodedQubits_eq_two (sideLength m)
  have hd : ActualParameterScales.distance family family_hasLogical m = sideLength m :=
    family_distance_eq m
  rw [hd, hk, Real.rpow_two]
  change (2 : ℝ) * (sideLength m : ℝ) ^ 2 = ((2 * sideLength m * sideLength m : ℕ) : ℝ)
  push_cast
  ring

theorem both_saturations :
    Asymptotics.IsTheta atTop
      (fun m => ((family.code m).encodedQubits : ℝ) *
        (ActualParameterScales.distance family family_hasLogical m : ℝ) ^ (2 : ℝ))
      (fun m => (family.n m : ℝ)) ∧
    Asymptotics.IsTheta atTop
      (fun m => (ActualParameterScales.distance family family_hasLogical m : ℝ) ^ (2 : ℝ))
      (fun m => (family.n m : ℝ)) := by
  refine ⟨?_, family_distance_saturation_theta⟩
  have he : (2 : ℝ) / (2 - 1) = 2 := by norm_num
  simpa only [he] using family_parameter_consequences.saturation_theta

/-- All endpoint properties refer to the same fixed code and the same full list. -/
structure Certificate : Prop where
  matrix_code_eq : matrices.toStabilizerFamily = family
  size_tendsto : Tendsto family.n atTop atTop
  sizes : ∀ m, family.n m = 2 * sideLength m * sideLength m
  encoded_dimensions : ∀ m, (family.code m).encodedQubits = 2
  ordinary_distances : ∀ m, ActualParameterScales.distance family family_hasLogical m = sideLength m
  full_check_counts : ∀ m, (fullPresentation (sideLength m)).generatorCount = family.n m
  pure_checks : ∀ m, PurePresentation (fullPresentation (sideLength m))
  check_weights : ∀ m (j : Fin (fullPresentation (sideLength m)).generatorCount),
    pauliWeight ((fullPresentation (sideLength m)).generator j) ≤ 4
  check_participation : ∀ m (q : Fin (family.n m)),
    Nat.card {j : Fin (fullPresentation (sideLength m)).generatorCount //
      nonidentityAt ((fullPresentation (sideLength m)).generator j) q} ≤ 4
  graph_connected : ∀ m, (graph (sideLength m)).Connected
  graph_degree : ∀ m (q : Fin (family.n m)),
    Nat.card {v : Fin (family.n m) // (graph (sideLength m)).Adj q v} ≤ 18
  balls : ∀ m (q : Fin (family.n m)) (t : ℝ),
    1 ≤ t → t ≤ ((graph (sideLength m)).diam : ℝ) →
    t ^ 2 / 64 ≤ ((realBall (graph (sideLength m)) q t).card : ℝ) ∧
      ((realBall (graph (sideLength m)) q t).card : ℝ) ≤ 18 * t ^ 2
  diameters : ∀ m, (sideLength m : ℝ) / 3 ≤ ((graph (sideLength m)).diam : ℝ) ∧
    ((graph (sideLength m)).diam : ℝ) ≤ 4 * (sideLength m : ℝ)
  cover : UniformCover family.n (presentationGraphs presentationFamily) 2
  binary_minimum : minimumIntrinsicDimension family = (2 : EReal)
  binary_attained : AssouadDim family.n (presentationGraphs presentationFamily) = (2 : EReal)
  parameters : ActualParameterScales.Consequences family 2 family_hasLogical
    (fun m => (sideLength m : ℝ))
  saturation_one : Asymptotics.IsTheta atTop
    (fun m => ((family.code m).encodedQubits : ℝ) *
      (ActualParameterScales.distance family family_hasLogical m : ℝ) ^ (2 : ℝ))
    (fun m => (family.n m : ℝ))
  saturation_two : Asymptotics.IsTheta atTop
    (fun m => (ActualParameterScales.distance family family_hasLogical m : ℝ) ^ (2 : ℝ))
    (fun m => (family.n m : ℝ))
  physical_minimum : minimumPhysicalIntrinsicDimension.{u} matrices = (2 : EReal)
  physical_attained : AssouadDim matrices.n physicalPresentation.{u}.graphs = (2 : EReal)
  physical_arbitrary : ∀ P : PhysicalPresentationFamily.{u} matrices,
    (2 : EReal) ≤ AssouadDim matrices.n P.graphs

/-- The complete constructive beta=2 endpoint, with no external coding or geometry assumptions. -/
theorem certificate : Certificate.{u} where
  matrix_code_eq := matrices_toStabilizerFamily_eq
  size_tendsto := family_size_tendsto
  sizes _ := rfl
  encoded_dimensions m := encodedQubits_eq_two (sideLength m)
  ordinary_distances := family_distance_eq
  full_check_counts m := fullPresentation_generatorCount (sideLength m)
  pure_checks m := fullPresentation_pure (sideLength m)
  check_weights m := fullPresentation_weight_le_four (sideLength m)
  check_participation m := fullPresentation_occurrence_card_le_four (sideLength m)
  graph_connected m := connected (sideLength m)
  graph_degree m := neighbor_card_le_eighteen (sideLength m)
  balls m := ahlfors_two (sideLength m)
  diameters m := diameter_bounds (sideLength m)
  cover := uniformCover_two
  binary_minimum := ToricEndpointAhlfors.minimum_dimension_eq_and_attained.1
  binary_attained := ToricEndpointAhlfors.minimum_dimension_eq_and_attained.2
  parameters := family_parameter_consequences
  saturation_one := both_saturations.1
  saturation_two := both_saturations.2
  physical_minimum := physical_minimum_eq_two
  physical_attained := physical_dimension_eq_two
  physical_arbitrary := all_physical_dimension_lower

end FractionalDimension.ToricEndpointMain
