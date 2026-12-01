import GenericStabilizer.InteractionSWFlowConstruction

/-! The literal recursive flow preserves algebraic regularity without assuming
convergence. Analytic normal-form identities are established separately only
after the smallness bootstrap. -/
set_option backward.isDefEq.respectTransparency false
namespace GenericStabilizer.InteractionSWFlow
open CSSHilbert FractionalDimension PauliInteractionNorm
open CoherentPauliLift CoherentPauliLift.LocalSupport
open InteractionCoalescing InteractionSWStep InteractionSWNormalForm InteractionFiniteNorm
open InteractionSyndromeAlgebra InteractionTruncation
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {C : BinaryStabilizer n}
variable (K : CoherentPauliLift C) (G : GeneratingPresentation C)

private theorem regular_zero : Regular K G (Prod.fst : Label G → _) Prod.snd (fun _ => 0) := by
  intro z
  exact ⟨stronglySupported_zero K G z.1, syndrome_zero K G z.2, star_zero _⟩

private theorem regular_add (D V : Label G → Module.End ℂ (Hilbert n))
    (hD : Regular K G Prod.fst Prod.snd D) (hV : Regular K G Prod.fst Prod.snd V) :
    Regular K G Prod.fst Prod.snd (fun z => D z + V z) := by
  intro z
  exact ⟨(hD z).1.add (hV z).1, syndrome_add K G (hD z).2.1 (hV z).2.1,
    by rw [star_add, (hD z).2.2, (hV z).2.2]⟩

theorem step_regular (cutoff : ℝ) (S : State G)
    (hD : Regular K G Prod.fst Prod.snd S.diagonal)
    (hV : Regular K G Prod.fst Prod.snd S.perturbation) :
    Regular K G Prod.fst Prod.snd (step K G cutoff S).diagonal ∧
      Regular K G Prod.fst Prod.snd (step K G cutoff S).perturbation := by
  constructor
  · exact regular_add K G _ _ hD (blockTerm_regular K G Prod.fst Prod.snd S.perturbation hV)
  · have hr := regular_add K G _ _
      (commutatorInteraction_regular K G Prod.fst Prod.fst Prod.snd Prod.snd
        S.diagonal S.perturbation hD hV)
      (stepTail_regular K G Prod.fst Prod.fst Prod.snd Prod.snd S.diagonal S.perturbation hD hV)
    exact small_regular K G Prod.fst Prod.snd _ hr cutoff

theorem flow_regular (cutoff : ℝ) (V : Label G → Module.End ℂ (Hilbert n))
    (hV : Regular K G Prod.fst Prod.snd V) (m : ℕ) :
    Regular K G Prod.fst Prod.snd (flow K G cutoff V m).diagonal ∧
      Regular K G Prod.fst Prod.snd (flow K G cutoff V m).perturbation := by
  induction m with
  | zero => exact ⟨regular_zero K G, hV⟩
  | succ m ih => exact step_regular K G cutoff _ ih.1 ih.2

theorem flow_diagonal_commute (cutoff : ℝ) (V : Label G → Module.End ℂ (Hilbert n))
    (m : ℕ) (z : Label G) :
    Commute ((flow K G cutoff V m).diagonal z) (localCheckProjector K G (containedChecks G z.1)) := by
  induction m with
  | zero => change Commute 0 _; exact Commute.zero_left _
  | succ m ih =>
    exact ih.add_left (blockTerm_commute K G Prod.fst (flow K G cutoff V m).perturbation z)

/-- Zero entries beyond the cutoff are allowed on the fixed full label set. -/
def BelowCutoff (cutoff : ℝ) (T : Label G → Module.End ℂ (Hilbert n)) : Prop :=
  ∀ z, cutoff ≤ (z.1.card : ℝ) → T z = 0

theorem step_belowCutoff (cutoff : ℝ) (S : State G)
    (hD : BelowCutoff G cutoff S.diagonal) (hV : BelowCutoff G cutoff S.perturbation) :
    BelowCutoff G cutoff (step K G cutoff S).diagonal ∧
      BelowCutoff G cutoff (step K G cutoff S).perturbation := by
  constructor
  · intro z hz
    change S.diagonal z + blockTerm K G Prod.fst S.perturbation z = 0
    simp [hD z hz, blockTerm, hV z hz, localBlockDiagonal]
  · intro z hz
    change (if ((z.1.card : ℝ) < cutoff) then _ else 0) = 0
    exact ite_eq_right (not_lt.mpr hz)

theorem flow_belowCutoff (cutoff : ℝ) (V : Label G → Module.End ℂ (Hilbert n))
    (hV : BelowCutoff G cutoff V) (m : ℕ) :
    BelowCutoff G cutoff (flow K G cutoff V m).diagonal ∧
      BelowCutoff G cutoff (flow K G cutoff V m).perturbation := by
  induction m with
  | zero => exact ⟨fun z hz => rfl, hV⟩
  | succ m ih => exact step_belowCutoff K G cutoff _ ih.1 ih.2

theorem flow_rotation_unitary (cutoff : ℝ) (V : Label G → Module.End ℂ (Hilbert n))
    (hV : Regular K G Prod.fst Prod.snd V) (m : ℕ) :
    (flow K G cutoff V m).rotation ∈ unitary (Module.End ℂ (Hilbert n)) := by
  induction m with
  | zero => exact (unitary (Module.End ℂ (Hilbert n))).one_mem
  | succ m ih =>
    exact step_rotation_unitary K G cutoff _
      (fun z => ((flow_regular K G cutoff V hV m).2 z).2.2) ih

/-- The error is an actual self-adjoint operator at every algebraic state. -/
theorem flow_error_self (cutoff : ℝ) (V : Label G → Module.End ℂ (Hilbert n))
    (hV : Regular K G Prod.fst Prod.snd V) (m : ℕ) :
    star (flow K G cutoff V m).error = (flow K G cutoff V m).error := by
  induction m with
  | zero => exact star_zero _
  | succ m ih =>
    let S := flow K G cutoff V m
    have hreg := flow_regular K G cutoff V hV m
    have hraw := regular_add K G _ _
      (commutatorInteraction_regular K G Prod.fst Prod.fst Prod.snd Prod.snd
        S.diagonal S.perturbation hreg.1 hreg.2)
      (stepTail_regular K G Prod.fst Prod.fst Prod.snd Prod.snd S.diagonal S.perturbation hreg.1 hreg.2)
    change star (physicalConjugate (∑ z, negativeSW K G Prod.fst Prod.snd S.perturbation z) S.error +
      ∑ z : Label G, large Prod.fst (rawNext K G Prod.fst Prod.fst Prod.snd Prod.snd
        S.diagonal S.perturbation) cutoff z) = _
    rw [star_add, physicalConjugate_self _ _
      (negativeSW_sum_anti_self K G Prod.fst Prod.snd S.perturbation (fun z => (hreg.2 z).2.2)) ih,
      star_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro z hz
    exact large_self Prod.fst _ (fun z => (hraw z).2.2) cutoff z

end
end GenericStabilizer.InteractionSWFlow
