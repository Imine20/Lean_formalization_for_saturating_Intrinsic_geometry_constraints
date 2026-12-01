import FractionalDimension.SaturationAllBeta
import FractionalDimension.ConcreteQuadraticGeneration
import FractionalDimension.ToricEndpointHamiltonian

/-! The very same parameter-saturating families satisfy all geometric inputs
needed by the actual finite perturbative flow. -/
namespace FractionalDimension.SaturationAllBetaInputs
open ActualParameterScales CSSHilbert Filter
open GammaConstructionData CarrierGeometry CarrierRouter KPConstructionRows KPLocalRows
open TannerPhysicalPlacement SameFamilyMain SameFamilyQuantum
open SameFamilyFullLDPC NativeSameFamilyRawLDPCV1 NativeQuadraticGeneration
open GenericStabilizer GenericStabilizer.CheckGeneration GenericStabilizer.CoherentPauliLift
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u

structure Inputs (C : StabilizerFamily) (P : PresentationFamily C)
    (beta : ℝ) (L : ℕ → ℕ) : Prop where
  quadratic : ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ m,
    HasQuadraticGeneration (P m).presentation A (c*(L m : ℝ))
  all_radius_upper : ∃ Cb : ℝ, 0 < Cb ∧
    ∀ m (q : Fin (C.n m)) (r : ℕ), 1 ≤ r →
      ((CliqueBlowupSpheres.ball (P m).presentation.graph q r).card : ℝ) ≤ Cb*(r : ℝ)^beta
  local_correctability : ∃ c0 : ℝ, 0 < c0 ∧ ∀ᶠ m in atTop,
    ∀ q (r : ℕ), (r : ℝ) ≤ c0*(L m : ℝ) →
      (C.code m).Correctable (LocalizedBound.ball (P m).presentation.graph q r)

theorem endpoint_inputs :
    Inputs ToricEndpointCode.family ToricEndpointAhlfors.presentationFamily
      2 ToricEndpointCode.sideLength := by
  constructor
  · refine ⟨2,1,by norm_num,by norm_num,?_⟩
    intro m
    simpa only [one_mul,ToricEndpointAhlfors.presentationFamily,
      ToricEndpointGeometry.admissiblePresentation] using
      ToricQuadraticGeneration.family_has_quadratic_generation m
  · refine ⟨18,by norm_num,?_⟩
    intro m q r hr
    have hh := ToricEndpointAhlfors.realBall_card_upper (ToricEndpointCode.sideLength m)
      q (r : ℝ) (by exact_mod_cast hr)
    have he : AhlforsCovering.realBall (ToricEndpointGeometry.graph (ToricEndpointCode.sideLength m))
        q (r : ℝ) =
        CliqueBlowupSpheres.ball (ToricEndpointGeometry.graph (ToricEndpointCode.sideLength m)) q r := by
      ext v
      simp only [AhlforsCovering.mem_realBall,CliqueBlowupSpheres.mem_ball,Nat.cast_le]
    rw [he] at hh
    simpa only [Real.rpow_two,ToricEndpointAhlfors.presentationFamily,
      ToricEndpointGeometry.admissiblePresentation,ToricEndpointGeometry.graph] using hh
  · refine ⟨1/4,by norm_num,Eventually.of_forall fun m => ?_⟩
    exact ToricEndpointLocalCorrectability.family_linear_radius_correctable m

/-- All parameters, geometry, generation and correctability use one selected
family and its original list, in both the endpoint and strict cases. -/
theorem exists_parameters_and_inputs {beta : ℝ} (hb : 2 ≤ beta) :
    ∃ (C : StabilizerFamily) (M : CSSMatrixFamily) (P : PresentationFamily C)
      (L : ℕ → ℕ) (hlog : ∀ m, (C.code m).HasLogical),
      SaturationAllBeta.Properties.{u} C M P beta L hlog ∧ Inputs C P beta L := by
  rcases eq_or_lt_of_le hb with he | hstrict
  · subst beta
    exact ⟨_,_,_,_,_,SaturationAllBeta.endpoint_properties.{u},endpoint_inputs⟩
  obtain ⟨R,D,W,a,b,invI,invJ,hcode,density,hdensity,construction,
    hformula,joint,quantum,hpure,hfull,hraw,hcount,hsat⟩ :=
    OriginalFiveDistanceSaturation.exists_same_original_quantum_family_with_both_saturations.{u} hstrict
  refine ⟨_,ActualOperatorMinimum.actualMatrixFamily R.S R.ell a b invI invJ W.rows.u W.rows.v W.rows.r W.rows.z W.rows.orthogonal_A W.rows.orthogonal_B,
    ActualLocalizedPhysicalScale.nativePresentation hstrict R D W a b invI invJ,
    (fun m => (R.S m).length),construction.has_logical,?_,?_⟩
  · refine ⟨hcode,construction.size_tends_to_infinity,joint.parameters,hpure,⟨_,hraw⟩,
      joint.minimum_binary,joint.native_dimension,?_,?_,?_,hsat⟩
    · rw [minimumPhysicalIntrinsicDimension_eq_finite]
      exact joint.minimum_binary
    · obtain ⟨cb,Cb,hcb,hCb,hgeometry⟩ := joint.native_geometry.balls_and_diameter
      refine ⟨1/2,5,by norm_num,by norm_num,?_⟩
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
      refine ⟨?_,?_⟩
      · simpa only [one_div_mul_eq_div] using (hgeometry m).2.2.2.1 hm
      · exact_mod_cast (hgeometry m).2.2.1
    · obtain ⟨cb,Cb,hcb,hCb,hgeometry⟩ := joint.native_geometry.balls_and_diameter
      refine ⟨cb,Cb,hcb,hCb,?_⟩
      intro m q r hr hrd
      exact ⟨((hgeometry m).2.2.2.2 q r hr).2 hrd,((hgeometry m).2.2.2.2 q r hr).1⟩
  · constructor
    · refine ⟨(subdivisionGenerationConstant (1024*D) : ℝ),
        1/(subdivisionGenerationCutoffFactor (1024*D) : ℝ),?_,?_,?_⟩
      · have hD := W.positive
        unfold subdivisionGenerationConstant
        positivity
      · unfold subdivisionGenerationCutoffFactor
        positivity
      · intro m
        simpa only [one_div_mul_eq_div] using
          native_recipe_has_quadratic_generation hstrict R D W a b invI invJ m
    · obtain ⟨cb,Cb,hcb,hCb,hgeometry⟩ := joint.native_geometry.balls_and_diameter
      exact ⟨Cb,hCb,fun m q r hr => ((hgeometry m).2.2.2.2 q r hr).1⟩
    · obtain ⟨eta,A,B,heta,hA,hB,hall⟩ :=
        localizedApplication_correctable_balls _ (by linarith) construction.has_logical
          (fun m => (R.S m).length) joint.native_localized
      refine ⟨A,hA,?_⟩
      filter_upwards [hall] with m hm
      intro q r hr
      apply hm.2.2 q r
      exact_mod_cast hr.trans hm.1

end
end FractionalDimension.SaturationAllBetaInputs
