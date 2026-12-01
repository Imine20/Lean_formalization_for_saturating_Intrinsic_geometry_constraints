import FractionalDimension.OriginalFiveDistanceSaturation
import FractionalDimension.ToricEndpointMain

/-!
# The parameter and geometry part of Theorem 1.2 for every beta >= 2

One existential tuple fixes the actual binary code, orthogonal CSS matrices,
and original generating list. Every bound below is about that same tuple.
The endpoint uses the full toric star/plaquette list. The strict case uses
the unconditional original-Gamma construction. This theorem makes no claim
about the perturbative spectral conclusion of part (2).
-/
namespace FractionalDimension.SaturationAllBeta
open ActualParameterScales CSSHilbert Filter
open GammaConstructionData CarrierGeometry CarrierRouter KPConstructionRows
open TannerPhysicalPlacement SameFamilyMain SameFamilyQuantum
open SameFamilyFullLDPC NativeSameFamilyRawLDPCV1
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u

structure Properties (C : StabilizerFamily) (M : CSSMatrixFamily)
    (P : PresentationFamily C) (beta : ℝ) (L : ℕ → ℕ)
    (hlog : ∀ m, (C.code m).HasLogical) : Prop where
  css_code_eq : M.toStabilizerFamily = C
  size_tendsto : Tendsto C.n atTop atTop
  parameters : Consequences C beta hlog (fun m => (L m : ℝ))
  pure : ∀ m, NativeCSSPurity.PurePresentation (P m).presentation
  raw_ldpc : ∃ K, RawNativeLDPCBounds C P K
  binary_minimum : minimumIntrinsicDimension C = (beta : EReal)
  specified_dimension : AssouadDim C.n (presentationGraphs P) = (beta : EReal)
  physical_minimum : minimumPhysicalIntrinsicDimension.{u} M = (beta : EReal)
  diameters : ∃ a A : ℝ, 0 < a ∧ 0 < A ∧ ∀ᶠ m in atTop,
    a * (L m : ℝ) ≤ ((P m).presentation.graph.diam : ℝ) ∧
      ((P m).presentation.graph.diam : ℝ) ≤ A * (L m : ℝ)
  balls : ∃ a A : ℝ, 0 < a ∧ 0 < A ∧
    ∀ m (q : Fin (C.n m)) (r : ℕ), 1 ≤ r →
      r ≤ (P m).presentation.graph.diam →
      a * (r : ℝ)^beta ≤
        ((CliqueBlowupSpheres.ball (P m).presentation.graph q r).card : ℝ) ∧
      ((CliqueBlowupSpheres.ball (P m).presentation.graph q r).card : ℝ) ≤ A * (r : ℝ)^beta
  distance_saturation : Asymptotics.IsTheta atTop
    (fun m => (distance C hlog m : ℝ) ^ (beta / (beta - 1)))
    (fun m => (C.n m : ℝ))

theorem endpoint_properties :
    Properties.{u} ToricEndpointCode.family ToricEndpointMain.matrices
      ToricEndpointAhlfors.presentationFamily 2 ToricEndpointCode.sideLength
      ToricEndpointCode.family_hasLogical := by
  refine ⟨ToricEndpointMain.matrices_toStabilizerFamily_eq,
    ToricEndpointCode.family_size_tendsto, ToricEndpointRank.family_parameter_consequences,
    ?_, ?_, ToricEndpointAhlfors.minimum_dimension_eq_and_attained.1,
    ToricEndpointAhlfors.minimum_dimension_eq_and_attained.2,
    ToricEndpointMain.physical_minimum_eq_two, ?_, ?_, ?_⟩
  · exact (ToricEndpointMain.certificate.{u}).pure_checks
  · refine ⟨4, by norm_num, 4, by norm_num, ?_, ?_⟩
    · intro m j
      exact_mod_cast (ToricEndpointMain.certificate.{u}).check_weights m j
    · exact (ToricEndpointMain.certificate.{u}).check_participation
  · refine ⟨1 / 3, 4, by norm_num, by norm_num, Eventually.of_forall fun m => ?_⟩
    simpa only [one_div_mul_eq_div, ToricEndpointAhlfors.presentationFamily,
      ToricEndpointGeometry.admissiblePresentation, ToricEndpointGeometry.graph] using
      ToricEndpointAhlfors.diameter_bounds (ToricEndpointCode.sideLength m)
  · refine ⟨1 / 64, 18, by norm_num, by norm_num, ?_⟩
    intro m q r hr hrd
    have hb := ToricEndpointAhlfors.ahlfors_two (ToricEndpointCode.sideLength m) q (r : ℝ)
      (by exact_mod_cast hr) (by exact_mod_cast hrd)
    have he : AhlforsCovering.realBall (ToricEndpointGeometry.graph (ToricEndpointCode.sideLength m))
        q (r : ℝ) =
        CliqueBlowupSpheres.ball (ToricEndpointGeometry.graph (ToricEndpointCode.sideLength m)) q r := by
      ext v
      simp only [AhlforsCovering.mem_realBall, CliqueBlowupSpheres.mem_ball, Nat.cast_le]
    rw [he] at hb
    simpa only [Real.rpow_two, one_div_mul_eq_div,
      ToricEndpointAhlfors.presentationFamily, ToricEndpointGeometry.admissiblePresentation,
      ToricEndpointGeometry.graph] using hb
  · norm_num only [show (2 : ℝ) / (2 - 1) = 2 by norm_num]
    exact ToricEndpointMain.both_saturations.2

/-- Theorem 1.2(1): unconditional existence for the entire closed range beta >= 2. -/
theorem exists_parameters_geometry {beta : ℝ} (hb : 2 ≤ beta) :
    ∃ (C : StabilizerFamily) (M : CSSMatrixFamily) (P : PresentationFamily C)
      (L : ℕ → ℕ) (hlog : ∀ m, (C.code m).HasLogical),
      Properties.{u} C M P beta L hlog := by
  rcases eq_or_lt_of_le hb with he | hstrict
  · subst beta
    exact ⟨_, _, _, _, _, endpoint_properties.{u}⟩
  obtain ⟨R, D, W, a, b, invI, invJ, hcode, density, hdensity, construction,
    hformula, joint, quantum, hpure, hfull, hraw, hcount, hsat⟩ :=
    OriginalFiveDistanceSaturation.exists_same_original_quantum_family_with_both_saturations.{u}
      hstrict
  refine ⟨_, _, _, (fun m => (R.S m).length), construction.has_logical, hcode,
    construction.size_tends_to_infinity, joint.parameters, hpure, ⟨_, hraw⟩,
    joint.minimum_binary, joint.native_dimension, ?_, ?_, ?_, hsat⟩
  · rw [minimumPhysicalIntrinsicDimension_eq_finite]
    exact joint.minimum_binary
  · obtain ⟨cb, Cb, hcb, hCb, hgeometry⟩ := joint.native_geometry.balls_and_diameter
    refine ⟨1 / 2, 5, by norm_num, by norm_num, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    refine ⟨?_, ?_⟩
    · simpa only [one_div_mul_eq_div] using (hgeometry m).2.2.2.1 hm
    · exact_mod_cast (hgeometry m).2.2.1
  · obtain ⟨cb, Cb, hcb, hCb, hgeometry⟩ := joint.native_geometry.balls_and_diameter
    refine ⟨cb, Cb, hcb, hCb, ?_⟩
    intro m q r hr hrd
    exact ⟨((hgeometry m).2.2.2.2 q r hr).2 hrd,
      ((hgeometry m).2.2.2.2 q r hr).1⟩

end
end FractionalDimension.SaturationAllBeta
