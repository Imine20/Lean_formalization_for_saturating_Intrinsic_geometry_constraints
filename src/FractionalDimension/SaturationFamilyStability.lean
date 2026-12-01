import FractionalDimension.SaturationPerturbationStability
import GenericStabilizer.PerturbationLocalStrength

/-! The family's full stability predicate at the literal maximum local
perturbation strength, with no externally supplied norm-budget certificate. -/

namespace FractionalDimension.SaturationPerturbationStability
open CSSHilbert Filter ActualParameterScales SaturationAllBetaInputs
open GenericStabilizer GenericStabilizer.CoherentPauliLift
open GenericStabilizer.CoherentPauliLift.LocalSupport GenericStabilizer.InteractionFiniteNorm
open GenericStabilizer.FiniteRangePerturbationStability GenericStabilizer.PhysicalBandEdges
open GenericStabilizer.PerturbationLocalStrength
open scoped BigOperators Classical Topology
noncomputable section
universe u v

def FamilyStability (C : StabilizerFamily) (P : PresentationFamily C) (L : ℕ → ℕ) : Prop :=
  ∀ R : ℝ, ∃ eta0 A c : ℝ, 0 < eta0 ∧ 0 < A ∧ 0 < c ∧
    Tendsto (fun m => A*(C.n m : ℝ)*eta0*Real.exp (-c*(L m : ℝ))) atTop (nhds 0) ∧
    ∀ᶠ m in atTop, ∃ hk : (C.code m).encodedQubits < C.n m,
      ∀ (K : CoherentPauliLift (C.code m)) (ι : Type v) [Fintype ι]
        (X : ι → Finset (Fin (C.n m))) (T : ι → Module.End ℂ (Hilbert (C.n m)))
        (hself : ∀ i, star (T i) = T i),
      (∀ i, OperatorSupported (T i) (X i)) →
      (∀ i, ∀ x ∈ X i, ∀ y ∈ X i, (((P m).presentation.graph.dist x y : ℕ) : ℝ) ≤ R) →
      localNorm 0 X T ≤ eta0 →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        lowBandWidth (perturbedHamiltonian K (P m).presentation t T)
          (perturbedHamiltonian_self K (P m).presentation t T hself)
          (C.code m).encodedQubits hk ≤
            A*(C.n m : ℝ)*localNorm 0 X T*Real.exp (-c*(L m : ℝ)) ∧
        1/2 ≤ gapAboveBand (perturbedHamiltonian K (P m).presentation t T)
          (perturbedHamiltonian_self K (P m).presentation t T hself)
          (C.code m).encodedQubits hk

theorem family_stability_of_inputs
    {C : StabilizerFamily} {M : CSSMatrixFamily} {P : PresentationFamily C}
    {beta : ℝ} {L : ℕ → ℕ} {hlog : ∀ m, (C.code m).HasLogical}
    (hbeta : 2 ≤ beta) (hp : SaturationAllBeta.Properties.{u} C M P beta L hlog)
    (hin : Inputs C P beta L) : FamilyStability.{v} C P L := by
  intro R
  obtain ⟨eta0,A,c,heta0,hA,hc,hdecay,hevent⟩ :=
    same_family_perturbation_stability.{u,v} hbeta hp hin R
  refine ⟨eta0,A,c,heta0,hA,hc,hdecay,?_⟩
  filter_upwards [hevent] with m hm
  obtain ⟨hk,hm⟩ := hm
  refine ⟨hk,?_⟩
  intro K ι inst X T hself hsupport hdiam hsmall t ht0 ht1
  exact hm K ι X T hself hsupport hdiam (localNorm 0 X T)
    (localNorm_nonneg _ _ _) hsmall (incidence_le_localNorm_zero X T) t ht0 ht1

end
end FractionalDimension.SaturationPerturbationStability
