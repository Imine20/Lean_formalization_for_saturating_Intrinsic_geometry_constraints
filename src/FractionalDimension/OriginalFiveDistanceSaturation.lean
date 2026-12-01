import FractionalDimension.OriginalFiveSameFamilyRawLDPCV1
import FractionalDimension.DistanceSaturation

/-!
# Both saturation relations on the same unconditional original-Gamma family

This retains the existing parameter, metric, actual-distance and raw-list LDPC
conclusions and appends the distance-ceiling saturation to the very same
witnesses. No code, gap or saturation certificate is assumed.
-/
namespace FractionalDimension.OriginalFiveDistanceSaturation
open GammaConstructionData CarrierGeometry CarrierRouter KPConstructionRows
open TannerPhysicalPlacement ActualParameterScales CSSHilbert
open SameFamilyMain SameFamilyQuantum SameFamilyFullLDPC NativeSameFamilyRawLDPCV1
open scoped Classical
noncomputable section
universe u

theorem exists_same_original_quantum_family_with_both_saturations {beta : ℝ} (hb : 2 < beta) :
    ∃ (R : Recipe beta) (D : ℕ) (W : Witness D),
    ∃ a b : (m : ℕ) → Fin (1024 * D) → IntegralSheet R.ell (R.S m),
    ∃ invI invJ : Fin (1024 * D) ≃ Fin (1024 * D),
      let C := ConcreteFamily.actualFamily R.S R.ell a b invI invJ
        W.rows.u W.rows.v W.rows.r W.rows.z W.rows.orthogonal_A W.rows.orthogonal_B
      let M := ActualOperatorMinimum.actualMatrixFamily R.S R.ell a b invI invJ
        W.rows.u W.rows.v W.rows.r W.rows.z W.rows.orthogonal_A W.rows.orthogonal_B
      let P := ActualLocalizedPhysicalScale.nativePresentation hb R D W a b invI invJ
      M.toStabilizerFamily = C ∧
      ∃ density : ℝ, 0 < density ∧ ∃ construction : ConstructionInputs C beta,
        construction.distance = (fun m =>
          ⌈density * (Fintype.card (IntegralSheet R.ell (R.S m)) : ℝ) * ((R.S m).length : ℝ)⌉₊) ∧
        JointConclusions.{u} M P beta construction (fun m => (R.S m).length) ∧
        QuantumInterpretation M construction.has_logical ∧
        (∀ m, NativeCSSPurity.PurePresentation (P m).presentation) ∧
        FullLDPCValueRangeWitness C P ∧
        RawNativeLDPCBounds C P (recipeRawOccurrenceBound R D W + 1) ∧
        (∀ m, (P m).presentation.generatorCount ≤
          recipeBaseGeneratorCount R D W a b invI invJ m + C.n m * (recipeRawOccurrenceBound R D W + 1)) ∧
        Asymptotics.IsTheta Filter.atTop
          (fun m => (distance C construction.has_logical m : ℝ) ^ (beta / (beta - 1)))
          (fun m => (C.n m : ℝ)) := by
  obtain ⟨R, D, W, a, b, invI, invJ, hcode, density, hdensity, construction,
    hformula, joint, quantum, hpure, hfull, hraw, hcount⟩ :=
    exists_same_original_quantum_family_with_raw_LDPC.{u} hb
  refine ⟨R, D, W, a, b, invI, invJ, hcode, density, hdensity, construction,
    hformula, joint, quantum, hpure, hfull, hraw, hcount, ?_⟩
  exact joint.parameters.distance_saturation_theta (by linarith)

end
end FractionalDimension.OriginalFiveDistanceSaturation
