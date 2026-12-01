import GenericStabilizer.InteractionSWActualRecurrence
import GenericStabilizer.InteractionSWFlowIdentity
import GenericStabilizer.PerturbationConditionalCertificate

/-! Uniform control of the literal physical flow. The constants are chosen
before the qubit count, code, presentation and cutoff, so they are genuinely
uniform along a family with the same geometric and generation constants. -/
namespace GenericStabilizer.InteractionSWFlowControl
open CSSHilbert FractionalDimension PauliInteractionNorm
open CoherentPauliLift CoherentPauliLift.LocalSupport CheckGeneration
open InteractionCoalescing InteractionSWStep InteractionSWNormalForm InteractionFiniteNorm
open InteractionSWFlow InteractionSWNormBasic ProjectedCommutatorShell
open PerturbationWeightSchedule PerturbationScalarFlow
open scoped BigOperators Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

structure ControlledFlow {n : ℕ} {C : BinaryStabilizer n}
    (K : CoherentPauliLift C) (G : GeneratingPresentation C)
    (cutoff ε O : ℝ) (V : Label G → Module.End ℂ (Hilbert n)) : Prop where
  scalar : Control ε swRemainderConstant O
    (perturbationSize K G (weight 1) cutoff V)
    (offDiagonalSize K G (weight 1) cutoff V)
    (diagonalSize K G (weight 1) cutoff V)
    (nonlinearSize K G cutoff V) (rawSize K G cutoff V)
  error : ∀ m, errorSize K G cutoff V m ≤
    2*polynomialConstant 2*(n : ℝ)*ε*Real.exp (-cutoff/2)
  convergent : ∀ m, ConvergentStep K G (flow K G cutoff V m)
  identity : ∀ m, stateHamiltonian K G (flow K G cutoff V m) =
    (flow K G cutoff V m).rotation*(checkHamiltonian K G+∑ z : Label G,V z)*
      star (flow K G cutoff V m).rotation

/-- Error growth uses exact unitary norm preservation and the actual discarded
large-support interaction, without assuming its desired accumulated bound. -/
theorem errorSize_succ_le {n : ℕ} {C : BinaryStabilizer n}
    (K : CoherentPauliLift C) (G : GeneratingPresentation C)
    (cutoff : ℝ) (hcut : 0 < cutoff)
    (V : Label G → Module.End ℂ (Hilbert n)) (hV : Regular K G Prod.fst Prod.snd V)
    (m : ℕ) : errorSize K G cutoff V (m+1) ≤ errorSize K G cutoff V m+
      (n : ℝ)*Real.exp (-(weight 1 (m+1))*cutoff)*rawSize K G cutoff V m := by
  have hreg := flow_regular K G cutoff V hV m
  exact errorNext_operatorNorm_le K G Prod.fst Prod.fst Prod.snd Prod.snd
    (flow K G cutoff V m).diagonal (flow K G cutoff V m).perturbation
    (fun z => (hreg.2 z).2.2) cutoff (weight 1 (m+1)) hcut
    (weight_pos 1 (by norm_num) (m+1)).le (flow K G cutoff V m).error
    (rawSize K G cutoff V m) (normAt_le_localNorm _ _ _)

/-- The previously proved actual conditional recurrence, not an assumed
operator recurrence, is fed into the scalar bootstrap. Its output proves
convergence before invoking any analytic normal-form identity. -/
theorem exists_uniform_controlled_flow (Ag beta Cb : ℝ) (Delta k : ℕ)
    (hAg : 0 < Ag) (hCb : 0 ≤ Cb) (hDelta : 0 < Delta) (hbeta : beta ≤ (k : ℝ)) :
    ∃ O ε₀ : ℝ, 0 < O ∧ 0 < ε₀ ∧
      ∀ (n : ℕ) (C : BinaryStabilizer n) (K : CoherentPauliLift C)
        (G : GeneratingPresentation C) (cutoff : ℝ), 0 < cutoff →
      HasQuadraticGeneration G Ag cutoff →
      (∀ j, pauliWeight (G.generator j) ≤ Delta) →
      (∀ R : Finset (Fin n), (R.card : ℝ) < cutoff → C.Correctable R) →
      (∀ (x : Fin n) (r : ℕ), 1 ≤ r →
        ((CliqueBlowupSpheres.ball G.graph x r).card : ℝ) ≤ Cb*(r : ℝ)^beta) →
      ∀ V : Label G → Module.End ℂ (Hilbert n),
      Regular K G Prod.fst Prod.snd V → BelowCutoff G cutoff V →
      ∀ ε, 0 ≤ ε → ε ≤ ε₀ → 3*localNorm 1 Prod.fst V ≤ ε →
      ControlledFlow K G cutoff ε O V := by
  let speed := QuadraticFillingRecurrence.speed Ag Delta
  have hs : 0 < speed := QuadraticFillingRecurrence.speed_pos Ag Delta hAg (by exact_mod_cast hDelta)
  have hD : (0 : ℝ) ≤ Delta := Nat.cast_nonneg _
  have hkernel := improvedKernelConstant_pos k Cb speed Delta hCb hs hD
  obtain ⟨O,ε₀,hO,hε₀,hcontrol⟩ := exists_uniform_conditional_flow_control
    swRemainderConstant (improvedKernelConstant k Cb speed Delta)
    swRemainderConstant_pos.le hkernel.le (k+1) (improvedKernel k Cb speed Delta)
    (fun t ht => improvedKernel_nonneg k Cb speed Delta t hCb hs hD ht)
    (fun t ht => improvedKernel_polynomial_le k Cb speed Delta t hCb hs hD ht)
  refine ⟨O,ε₀,hO,hε₀,?_⟩
  intro n C K G cutoff hcut hgen hweight hcorr hballs V hV hbelow ε hε hsmall hinit
  have hrec := actual_conditionalRecurrence K G Ag cutoff beta Cb Delta k hAg hCb hDelta hbeta
    hgen hweight hcorr hballs V hV hbelow ε hinit
  have hp := hcontrol ε hε hsmall
    (perturbationSize K G (weight 1) cutoff V) (offDiagonalSize K G (weight 1) cutoff V)
    (diagonalSize K G (weight 1) cutoff V) (nonlinearSize K G cutoff V) (rawSize K G cutoff V)
    (oldSize K G k Cb speed Delta cutoff V) (lateSize K G cutoff V) hrec
    (fun _ => le_rfl) (fun _ => le_rfl)
  have he0 : errorSize K G cutoff V 0 ≤ (n : ℝ)*Real.exp (-cutoff)*ε := by
    change operatorNorm 0 ≤ _
    rw [operatorNorm_zero]
    positivity
  have he := hp.2 (n : ℝ) cutoff (Nat.cast_nonneg _) hcut.le
    (errorSize K G cutoff V) he0 (errorSize_succ_le K G cutoff hcut V hV)
  have hconvergent (m : ℕ) : ConvergentStep K G (flow K G cutoff V m) := by
    have hr := flow_regular K G cutoff V hV m
    apply convergentStep_of_small K G _ (weight 1 (m+1)) (weight 1 m)
      (weight_pos 1 (by norm_num) (m+1)).le (weight_strict_step 1 (by norm_num) m)
      hr.1 hr.2
    exact hp.1.series_small m
  exact ⟨hp.1,he,hconvergent,flow_identity K G cutoff V hV hconvergent⟩

end
end GenericStabilizer.InteractionSWFlowControl
