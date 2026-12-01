import FractionalDimension.OriginalFiveDistanceSaturation
import GenericStabilizer.CheckHamiltonianLocal

/-!
# Unperturbed Hamiltonian conclusions on the same constructed family

The family is selected once by the unconditional construction. The actual
full native list is retained, and every listed check is the canonical positive
CSS operator. These conclusions do not include perturbation stability.
-/
namespace FractionalDimension.OriginalFiveUnperturbed
open GammaConstructionData CarrierGeometry CarrierRouter KPConstructionRows
open TannerPhysicalPlacement ActualParameterScales CSSHilbert
open SameFamilyMain SameFamilyQuantum SameFamilyFullLDPC NativeSameFamilyRawLDPCV1
open GenericStabilizer.CoherentPauliLift
open scoped Classical
noncomputable section
universe u

/-- Literal unperturbed Hamiltonians and a uniform linear-radius local statement. -/
def Unperturbed (M : CSSMatrixFamily) (P : PresentationFamily M.toStabilizerFamily)
    (beta : ℝ) (hlog : ∀ m, (M.toStabilizerFamily.code m).HasLogical)
    (scale : ℕ → ℕ) : Prop :=
  (∀ m,
    let L := matrixCSS (M.HX m) (M.HZ m) (M.orthogonal m)
    LinearMap.ker (checkHamiltonian L (P m).presentation) = codeSpace L ∧
    Module.finrank ℂ (LinearMap.ker (checkHamiltonian L (P m).presentation)) =
      2 ^ (M.toStabilizerFamily.code m).encodedQubits ∧
    ∀ ev : ℂ, ev ∈ spectrum ℂ (checkHamiltonian L (P m).presentation) →
      ev = 0 ∨ (ev.im = 0 ∧ 1 ≤ ev.re)) ∧
  ∃ c0 : ℝ, 0 < c0 ∧ ∀ᶠ m in Filter.atTop,
    ∀ q (r : ℕ), (r : ℝ) ≤ c0 * (scale m : ℝ) →
      (M.toStabilizerFamily.code m).Correctable
        (LocalizedBound.ball (P m).presentation.graph q r) ∧
      ∀ T : Module.End ℂ (Hilbert (M.n m)),
        OperatorSupported T (LocalizedBound.ball (P m).presentation.graph q r) →
          let L := matrixCSS (M.HX m) (M.HZ m) (M.orthogonal m)
          ∃ c : ℂ, projector L * T * projector L = c • projector L

theorem unperturbed_of_localized (M : CSSMatrixFamily)
    (P : PresentationFamily M.toStabilizerFamily) {beta : ℝ} (hb : 1 < beta)
    (hlog : ∀ m, (M.toStabilizerFamily.code m).HasLogical) (scale : ℕ → ℕ)
    (hlocal : ActualLocalizedPhysicalScale.LocalizedApplication
      M.toStabilizerFamily P beta hlog scale) : Unperturbed M P beta hlog scale := by
  constructor
  · intro m
    exact ⟨checkHamiltonian_ker _ _, checkHamiltonian_ker_dimension _ _,
      fun _ hev => checkHamiltonian_spectrum_gap _ _ hev⟩
  · obtain ⟨eta, A, B, heta, hA, hB, hall⟩ :=
      localizedApplication_correctable_balls P hb hlog scale hlocal
    refine ⟨A, hA, ?_⟩
    filter_upwards [hall] with m hm
    intro q r hr
    have hradius : r ≤ ⌊eta * (distance M.toStabilizerFamily hlog m : ℝ) ^
        (1 / (beta - 1))⌋₊ := by
      exact_mod_cast hr.trans hm.1
    have hc := hm.2.2 q r hradius
    exact ⟨hc, fun T hT => checkHamiltonian_local_scalar _ _ hc T hT⟩

theorem exists_same_original_quantum_family_unperturbed {beta : ℝ} (hb : 2 < beta) :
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
          (fun m => (C.n m : ℝ)) ∧
        Unperturbed M P beta construction.has_logical (fun m => (R.S m).length) := by
  obtain ⟨R, D, W, a, b, invI, invJ, hcode, density, hdensity, construction,
    hformula, joint, quantum, hpure, hfull, hraw, hcount, hsat⟩ :=
    OriginalFiveDistanceSaturation.exists_same_original_quantum_family_with_both_saturations.{u} hb
  refine ⟨R, D, W, a, b, invI, invJ, hcode, density, hdensity, construction,
    hformula, joint, quantum, hpure, hfull, hraw, hcount, hsat, ?_⟩
  exact unperturbed_of_localized _ _ (by linarith) _ _ joint.native_localized

end
end FractionalDimension.OriginalFiveUnperturbed
