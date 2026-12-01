import FractionalDimension.SaturationUniformStabilityScales
import GenericStabilizer.FiniteRangePerturbationStability
import GenericStabilizer.FixedGraphRange
import GenericStabilizer.PhysicalBandEdges

/-! Uniform stability for the very same parameter-saturating code family.
All thresholds are chosen before the system index, physical perturbation,
number of local terms, and coupling t in [0,1]. -/

namespace FractionalDimension.SaturationPerturbationStability
open CSSHilbert Filter ActualParameterScales SaturationAllBetaInputs
open GenericStabilizer GenericStabilizer.CoherentPauliLift
open GenericStabilizer.CoherentPauliLift.LocalSupport
open GenericStabilizer.CoherentPauliLift.InteractionSupportCounting
open GenericStabilizer.PauliInteractionNorm GenericStabilizer.FixedGraphRange
open GenericStabilizer.FiniteRangePerturbationStability GenericStabilizer.PhysicalBandEdges
open GenericStabilizer.InteractionSWInitialRefinement GenericStabilizer.InteractionSWStability
open GenericStabilizer.PerturbationWeightSchedule
open scoped BigOperators Classical Topology
noncomputable section
universe u v

theorem tailBound_linear_scale (n : ℕ) (ds L F eta : ℝ) :
    tailBound n (ds*L) (3*F*eta) =
      (12*polynomialConstant 2*F)*(n : ℝ)*eta*Real.exp (-(ds/2)*L) := by
  unfold tailBound
  rw [show -(ds*L)/2 = -(ds/2)*L by ring]
  ring

/-- The complete manuscript band estimates for a fixed real graph range.
The budget eta may be taken to be the actual per-site strength. -/
theorem same_family_perturbation_stability
    {C : StabilizerFamily} {M : CSSMatrixFamily} {P : PresentationFamily C}
    {beta : ℝ} {L : ℕ → ℕ} {hlog : ∀ m, (C.code m).HasLogical}
    (hbeta : 2 ≤ beta) (hp : SaturationAllBeta.Properties.{u} C M P beta L hlog)
    (hin : Inputs C P beta L) (R : ℝ) :
    ∃ eta0 A c : ℝ, 0 < eta0 ∧ 0 < A ∧ 0 < c ∧
      Tendsto (fun m => A*(C.n m : ℝ)*eta0*Real.exp (-c*(L m : ℝ))) atTop (nhds 0) ∧
      ∀ᶠ m in atTop, ∃ hk : (C.code m).encodedQubits < C.n m,
        ∀ (K : CoherentPauliLift (C.code m)) (ι : Type v) [Fintype ι]
          (X : ι → Finset (Fin (C.n m))) (T : ι → Module.End ℂ (Hilbert (C.n m)))
          (hself : ∀ i, star (T i) = T i),
        (∀ i, OperatorSupported (T i) (X i)) →
        (∀ i, ∀ x ∈ X i, ∀ y ∈ X i, (((P m).presentation.graph.dist x y : ℕ) : ℝ) ≤ R) →
        ∀ eta : ℝ, 0 ≤ eta → eta ≤ eta0 →
        (∀ q, incidence X (fun i => operatorNorm (T i)) q ≤ eta) →
        ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
          lowBandWidth (perturbedHamiltonian K (P m).presentation t T)
            (perturbedHamiltonian_self K (P m).presentation t T hself)
            (C.code m).encodedQubits hk ≤ A*(C.n m : ℝ)*eta*Real.exp (-c*(L m : ℝ)) ∧
          1/2 ≤ gapAboveBand (perturbedHamiltonian K (P m).presentation t T)
            (perturbedHamiltonian_self K (P m).presentation t T hself)
            (C.code m).encodedQubits hk := by
  obtain ⟨Ag, ds, hAg, hds, heffective⟩ := hin.exists_effective_scale hbeta hp.parameters
  obtain ⟨Cb, hCb, hballs⟩ := hin.all_radius_upper
  obtain ⟨N, hN, H, hH, hweight, hparticipation⟩ := hp.raw_ldpc
  let Delta : ℕ := ⌈H⌉₊+1
  have hDelta : 0 < Delta := by dsimp only [Delta]; omega
  have hw (m : ℕ) (j : Fin (P m).presentation.generatorCount) :
      pauliWeight ((P m).presentation.generator j) ≤ Delta := by
    have hh : pauliWeight ((P m).presentation.generator j) ≤ ⌈H⌉₊ := by
      exact_mod_cast (hweight m j).trans (Nat.le_ceil H)
    exact hh.trans (Nat.le_succ _)
  let degree : ℕ := ⌈Cb⌉₊
  let range : ℕ := rangeCardBound Cb beta ⌈R⌉₊
  let F : ℝ := refinementFactor degree range
  have hF : 0 < F := refinementFactor_pos degree range
  obtain ⟨eta0, heta0, hstable⟩ := exists_finite_range_stability_threshold.{v}
    Ag beta Cb Delta ⌈beta⌉₊ degree range hAg hCb.le hDelta (Nat.le_ceil beta)
  let Atail : ℝ := 12*polynomialConstant 2*F
  have hAtail : 0 < Atail := by
    dsimp only [Atail]
    exact mul_pos (mul_pos (by norm_num) (polynomialConstant_pos 2)) hF
  let A : ℝ := 2*Atail
  have hA : 0 < A := mul_pos (by norm_num) hAtail
  refine ⟨eta0, A, ds/2, heta0, hA, by positivity,
    uniform_splitting_decay hp.parameters A eta0 (ds/2) (by positivity), ?_⟩
  have hsize := uniform_stability_size_conditions hp.parameters ds Atail eta0 hds hAtail.le
    ((degree+1)*range)
  filter_upwards [hsize] with m hm
  refine ⟨hm.1, ?_⟩
  intro K ι inst X T hself hsupport hdiam eta heta hetasmall hlocal t ht0 ht1
  have hdegree (q : Fin (C.n m)) :
      (Finset.univ.filter ((P m).presentation.graph.Adj q)).card ≤ degree :=
    degree_card_le (P m).presentation.graph Cb beta (hballs m) q
  have hX (i : ι) : (X i).card ≤ range :=
    support_card_le_of_real_connected_diameter (P m).presentation.graph (P m).connected
      Cb beta (hballs m) (X i) R (hdiam i)
  have htail : tailBound (C.n m) (ds*(L m : ℝ)) (3*F*eta) ≤ 1/8 := by
    rw [tailBound_linear_scale]
    exact (hm.2.2 eta heta hetasmall).le
  obtain ⟨c, hcount, hsplit⟩ := hstable (C.n m) (C.code m) K (P m).presentation
    (ds*(L m : ℝ)) hm.2.1 (heffective m).1 (hw m) (heffective m).2 hdegree (hballs m)
    ι X T hself hsupport hX eta heta hetasmall hlocal htail t ht0 ht1
  have htail0 : 0 ≤ tailBound (C.n m) (ds*(L m : ℝ)) (3*F*eta) := by
    rw [tailBound_linear_scale]
    exact mul_nonneg (mul_nonneg (mul_nonneg hAtail.le (Nat.cast_nonneg _)) heta)
      (Real.exp_pos _).le
  have hb := stable_edges_of_band (perturbedHamiltonian K (P m).presentation t T)
    (perturbedHamiltonian_self K (P m).presentation t T hself)
    (C.code m).encodedQubits hm.1 c _ htail0 htail hcount hsplit
  refine ⟨hb.1.trans_eq ?_, hb.2⟩
  rw [tailBound_linear_scale]
  dsimp only [A, Atail]
  ring

end
end FractionalDimension.SaturationPerturbationStability
