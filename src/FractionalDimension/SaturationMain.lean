import FractionalDimension.SaturationTailFamily
import FractionalDimension.SaturationAllBetaRealBalls
import FractionalDimension.SaturationFamilyStability

/-! Theorem 1.2 for every beta>=2, using one actual CSS code family and its
complete specified generating lists. Perturbative degeneracy means the rank
of the isolated lowest band; exponentially small internal splitting is allowed. -/

namespace FractionalDimension.SaturationMain
open CSSHilbert Filter SaturationAllBeta SaturationAllBetaInputs
open SaturationHamiltonianFacts SaturationPerturbationStability
open GenericStabilizer GenericStabilizer.CoherentPauliLift
open scoped BigOperators Classical
noncomputable section
universe u v

/-- The Hamiltonian and perturbation conclusions attached to the very same
parameter/geometry witness, including every index of the selected family. -/
structure HamiltonianProperties (C : StabilizerFamily) (M : CSSMatrixFamily)
    (P : PresentationFamily C) (beta : ℝ) (L : ℕ → ℕ)
    (hlog : ∀ m, (C.code m).HasLogical)
    (hp : Properties.{u} C M P beta L hlog) : Prop where
  connected : ∀ m, (P m).presentation.graph.Connected
  real_balls : ∃ a A : ℝ, 0 < a ∧ 0 < A ∧
    ∀ m (q : Fin (C.n m)) (r : ℝ), 1 ≤ r →
      r ≤ ((P m).presentation.graph.diam : ℝ) →
      a*r^beta ≤ ((AhlforsCovering.realBall (P m).presentation.graph q r).card : ℝ) ∧
      ((AhlforsCovering.realBall (P m).presentation.graph q r).card : ℝ) ≤ A*r^beta
  original_hamiltonian : ∀ m,
    checkHamiltonian (canonicalLift M hp.css_code_eq m) (P m).presentation =
      ∑ j : Fin (P m).presentation.generatorCount,
        (1/2 : ℂ) • (1-CSSHilbert.P ((P m).presentation.generator j).1
          ((P m).presentation.generator j).2)
  unperturbed : ∀ m,
    let H := checkHamiltonian (canonicalLift M hp.css_code_eq m) (P m).presentation
    star H = H ∧ LinearMap.ker H = physicalCode M hp.css_code_eq m ∧
      Module.finrank ℂ (LinearMap.ker H) = 2^(C.code m).encodedQubits ∧
      ∀ ev : ℂ, ev ∈ spectrum ℂ H → ev = 0 ∨ (ev.im = 0 ∧ 1 ≤ ev.re)
  local_indistinguishability : ∃ c0 : ℝ, 0 < c0 ∧
    ∀ m (q : Fin (C.n m)) (r : ℝ), 0 ≤ r → r ≤ c0*(L m : ℝ) →
      (C.code m).Correctable (AhlforsCovering.realBall (P m).presentation.graph q r) ∧
      ∀ T : Module.End ℂ (Hilbert (C.n m)),
        OperatorSupported T (AhlforsCovering.realBall (P m).presentation.graph q r) →
        ∃ c : ℂ, projector (canonicalLift M hp.css_code_eq m)*T*
          projector (canonicalLift M hp.css_code_eq m) =
            c • projector (canonicalLift M hp.css_code_eq m)
  perturbative_stability : FamilyStability.{v} C P L

/-- Both parts of manuscript Theorem 1.2, with genuine full-range existence,
literal original positive checks, real-radius balls, and uniform path stability. -/
theorem theorem_1_2 {beta : ℝ} (hb : 2 ≤ beta) :
    ∃ (C : StabilizerFamily) (M : CSSMatrixFamily) (P : PresentationFamily C)
      (L : ℕ → ℕ) (hlog : ∀ m, (C.code m).HasLogical)
      (hp : Properties.{u} C M P beta L hlog),
      HamiltonianProperties.{u,v} C M P beta L hlog hp := by
  obtain ⟨C,M,P,L,hlog,hp,hin,c0,hc0,hcorr⟩ :=
    SaturationTailFamily.exists_parameters_and_all_index_inputs.{u} hb
  refine ⟨C,M,P,L,hlog,hp,?_,?_,?_,?_,?_,?_⟩
  · exact fun m => (P m).connected
  · exact hp.real_balls (by linarith)
  · exact fun m => canonicalLift_hamiltonian M hp.css_code_eq P m
  · exact fun m => SaturationHamiltonianFacts.unperturbed M hp.css_code_eq P m
  · refine ⟨c0,hc0,?_⟩
    intro m q r hr hrc
    have hf : (⌊r⌋₊ : ℝ) ≤ c0*(L m : ℝ) := (Nat.floor_le hr).trans hrc
    have hc := hcorr m q ⌊r⌋₊ hf
    have hball : AhlforsCovering.realBall (P m).presentation.graph q r =
        LocalizedBound.ball (P m).presentation.graph q ⌊r⌋₊ := by
      ext x
      rw [AhlforsCovering.mem_realBall, LocalizedBound.mem_ball]
      exact (Nat.le_floor_iff hr).symm
    rw [hball]
    exact ⟨hc, fun T hT => local_scalar M hp.css_code_eq P m q ⌊r⌋₊ hc T hT⟩
  · exact family_stability_of_inputs.{u,v} hb hp hin

end
end FractionalDimension.SaturationMain
