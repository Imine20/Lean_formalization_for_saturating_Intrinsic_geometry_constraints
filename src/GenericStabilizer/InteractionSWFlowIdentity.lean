import GenericStabilizer.InteractionSWConvergence

/-! The recursively constructed state is the actual unitary conjugate, once
the proved stepwise convergence condition is supplied. -/
set_option backward.isDefEq.respectTransparency false
namespace GenericStabilizer.InteractionSWFlow
open CSSHilbert FractionalDimension
open CoherentPauliLift CoherentPauliLift.LocalSupport
open InteractionCoalescing InteractionSWStep InteractionSWNormalForm
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {C : BinaryStabilizer n}
variable (K : CoherentPauliLift C) (G : GeneratingPresentation C)

theorem step_stateHamiltonian (cutoff : ℝ) (S : State G)
    (hV : Regular K G Prod.fst Prod.snd S.perturbation) (hs : ConvergentStep K G S) :
    stateHamiltonian K G (step K G cutoff S) =
      physicalConjugate (∑ z : Label G, negativeSW K G Prod.fst Prod.snd S.perturbation z)
        (stateHamiltonian K G S) := by
  have h := truncated_step_identity K G Prod.fst Prod.fst Prod.snd Prod.snd S.diagonal S.perturbation
    (fun z => (hV z).2.2) (fun z => (hV z).1) (fun z => (hV z).2.1)
    hs.hamiltonian hs.diagonal hs.perturbation cutoff S.error
  simpa only [stateHamiltonian, step, Finset.sum_add_distrib, add_assoc] using h.symm

private theorem physicalConjugate_rotation (A U H : Module.End ℂ (Hilbert n))
    (hA : star A = -A) :
    physicalConjugate A (U * H * star U) =
      (physicalExp A * U) * H * star (physicalExp A * U) := by
  rw [star_mul, physicalExp_star, hA]
  unfold physicalConjugate
  noncomm_ring

/-- Every finite stopping time has a literal unitary normal-form identity. -/
theorem flow_identity (cutoff : ℝ) (V : Label G → Module.End ℂ (Hilbert n))
    (hV : Regular K G Prod.fst Prod.snd V)
    (hs : ∀ m, ConvergentStep K G (flow K G cutoff V m)) (m : ℕ) :
    stateHamiltonian K G (flow K G cutoff V m) =
      (flow K G cutoff V m).rotation * (checkHamiltonian K G + ∑ z : Label G, V z) *
        star (flow K G cutoff V m).rotation := by
  induction m with
  | zero => simp [flow, initial, stateHamiltonian]
  | succ m ih =>
    rw [flow_succ, step_stateHamiltonian K G cutoff _ (flow_regular K G cutoff V hV m).2 (hs m), ih]
    exact physicalConjugate_rotation _ _ _
      (negativeSW_sum_anti_self K G Prod.fst Prod.snd (flow K G cutoff V m).perturbation
        (fun z => ((flow_regular K G cutoff V hV m).2 z).2.2))

end
end GenericStabilizer.InteractionSWFlow
