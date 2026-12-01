import GenericStabilizer.InteractionSWFlowControl
import GenericStabilizer.InteractionSWStoppingNorm

/-! Actual finite perturbative spectral stability from geometric generation
and local correctability. No recurrence, convergence, normal-form identity,
relative bound, or spectral comparison is assumed in this theorem. -/
namespace GenericStabilizer.InteractionSWStability
open CSSHilbert FractionalDimension PauliInteractionNorm
open CoherentPauliLift CoherentPauliLift.LocalSupport CheckGeneration
open InteractionCoalescing InteractionSWStep InteractionSWNormalForm InteractionFiniteNorm
open InteractionSWFlow InteractionSWFlowControl InteractionSWStoppingNorm InteractionSWStateSpectralBand
open PerturbationWeightSchedule PerturbationScalarFlow BufferedLocalCentering BufferedRelativeSmallness
open ProjectedCommutatorShell SpectralBandTransfer
open scoped BigOperators Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The complete physical remainder after the explicit finite stopping time. -/
def tailBound (n : ℕ) (cutoff ε : ℝ) : ℝ :=
  4*polynomialConstant 2*(n : ℝ)*ε*Real.exp (-cutoff/2)

theorem regular_total_self {n : ℕ} {C : BinaryStabilizer n}
    (K : CoherentPauliLift C) (G : GeneratingPresentation C)
    (V : Label G → Module.End ℂ (Hilbert n)) (hV : Regular K G Prod.fst Prod.snd V) :
    star (checkHamiltonian K G+∑ z : Label G,V z) = checkHamiltonian K G+∑ z : Label G,V z := by
  simp only [star_add,checkHamiltonian_self,star_sum]
  congr 1
  exact Finset.sum_congr rfl (fun z _ => (hV z).2.2)

/-- A single positive threshold works for every code size and every actual
regular input with the same fixed geometric constants. -/
theorem exists_regular_stability_threshold (Ag beta Cb : ℝ) (Delta k : ℕ)
    (hAg : 0 < Ag) (hCb : 0 ≤ Cb) (hDelta : 0 < Delta) (hbeta : beta ≤ (k : ℝ)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (n : ℕ) (C : BinaryStabilizer n) (K : CoherentPauliLift C)
        (G : GeneratingPresentation C) (cutoff : ℝ), 0 < cutoff →
      HasQuadraticGeneration G Ag cutoff →
      (∀ j, pauliWeight (G.generator j) ≤ Delta) →
      (∀ R : Finset (Fin n), (R.card : ℝ) < cutoff → C.Correctable R) →
      (∀ (x : Fin n) (r : ℕ), 1 ≤ r →
        ((CliqueBlowupSpheres.ball G.graph x r).card : ℝ) ≤ Cb*(r : ℝ)^beta) →
      ∀ (V : Label G → Module.End ℂ (Hilbert n))
        (hV : Regular K G Prod.fst Prod.snd V), BelowCutoff G cutoff V →
      ∀ ε, 0 ≤ ε → ε ≤ ε₀ → 3*localNorm 1 Prod.fst V ≤ ε →
      tailBound n cutoff ε ≤ 1/8 →
      ∃ c : ℝ,
        (Finset.univ.filter (fun i => c-tailBound n cutoff ε ≤
          eigenvalueList (checkHamiltonian K G+∑ z : Label G,V z) (regular_total_self K G V hV) i ∧
          eigenvalueList (checkHamiltonian K G+∑ z : Label G,V z) (regular_total_self K G V hV) i ≤
            c+tailBound n cutoff ε)).card = 2^C.encodedQubits ∧
        (∀ z : ℂ, z ∈ spectrum ℂ (checkHamiltonian K G+∑ z : Label G,V z) →
          z.im = 0 ∧ ((c-tailBound n cutoff ε ≤ z.re ∧ z.re ≤ c+tailBound n cutoff ε) ∨
            c+3/4-tailBound n cutoff ε ≤ z.re)) := by
  obtain ⟨O,εflow,hO,hεflow,hflow⟩ := exists_uniform_controlled_flow Ag beta Cb Delta k hAg hCb hDelta hbeta
  let shell := shellBound k Cb (bufferSpeed Ag Delta) (1/2) (1/2)
  have hshell : 0 ≤ shell := shellBound_nonneg k Cb (bufferSpeed Ag Delta) (1/2) (1/2)
    hCb (bufferSpeed_pos hAg Delta hDelta) (by norm_num)
  refine ⟨relativeThreshold εflow shell,relativeThreshold_pos hεflow hshell,?_⟩
  intro n C K G cutoff hcut hgen hweight hcorr hballs V hV hbelow ε hε hsmall hinit htailSmall
  have hc := hflow n C K G cutoff hcut hgen hweight hcorr hballs V hV hbelow ε hε
    (hsmall.trans (relativeThreshold_le _ _)) hinit
  let m := stoppingIndex cutoff
  let S := flow K G cutoff V m
  have hreg := flow_regular K G cutoff V hV m
  have hnormD : localNorm (1/2) Prod.fst S.diagonal ≤ diagonalSize K G (weight 1) cutoff V m := by
    exact localNorm_mono (weight_lower 1 (by norm_num) m) _ _
  have htail : operatorNorm (stateTail G S) ≤ tailBound n cutoff ε :=
    stopped_tail_bound K G cutoff cutoff ε hcut V hV (hc.error m) (hc.scalar.stopped cutoff)
  exact state_spectral_band K G hAg hgen hcorr Delta hDelta hweight beta k hbeta Cb hCb hballs
    S hreg.1 hreg.2 (flow_belowCutoff K G cutoff V hbelow m).1
    (flow_diagonal_commute K G cutoff V m) (flow_error_self K G cutoff V hV m)
    (flow_rotation_unitary K G cutoff V hV m)
    (checkHamiltonian K G+∑ z : Label G,V z) (regular_total_self K G V hV)
    (hc.identity m) (diagonalSize K G (weight 1) cutoff V m) ε εflow
    (localNorm_nonneg _ _ _) hε hnormD (hc.scalar.diagonal m) hsmall
    (tailBound n cutoff ε) htailSmall htail

end
end GenericStabilizer.InteractionSWStability
