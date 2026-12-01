import GenericStabilizer.InteractionSWStateSpectralBand
import GenericStabilizer.PerturbationScalarStopping

/-! At every positive finite stopping time the remaining interaction has no
empty-support term, so its true total operator norm is controlled by the
physical number of qubits times its actual local norm. -/
namespace GenericStabilizer.InteractionSWStoppingNorm
open CSSHilbert FractionalDimension PauliInteractionNorm
open CoherentPauliLift CoherentPauliLift.LocalSupport
open InteractionCoalescing InteractionSWFlow InteractionFiniteNorm InteractionCommutator
open InteractionSWNormalForm InteractionTruncation InteractionSWStateSpectralBand
open PerturbationScalarFlow PerturbationWeightSchedule
open scoped BigOperators Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} {C : BinaryStabilizer n}
variable (K : CoherentPauliLift C) (G : GeneratingPresentation C)

theorem flow_perturbation_empty (cutoff : ℝ)
    (V : Label G → Module.End ℂ (Hilbert n)) (hV : Regular K G Prod.fst Prod.snd V)
    (m : ℕ) (hm : 0 < m) (z : Label G) (hz : z.1 = ∅) :
    (flow K G cutoff V m).perturbation z = 0 := by
  cases m with
  | zero => omega
  | succ m =>
    have hr := flow_regular K G cutoff V hV m
    exact smallNext_empty K G Prod.fst Prod.fst Prod.snd Prod.snd
      (flow K G cutoff V m).diagonal (flow K G cutoff V m).perturbation
      (fun z => (hr.1 z).1.1) (fun z => (hr.2 z).1) cutoff z hz

theorem flow_perturbation_operatorNorm_le (cutoff : ℝ)
    (V : Label G → Module.End ℂ (Hilbert n)) (hV : Regular K G Prod.fst Prod.snd V)
    (m : ℕ) (hm : 0 < m) :
    operatorNorm (∑ z : Label G,(flow K G cutoff V m).perturbation z) ≤
      (n : ℝ)*perturbationSize K G (weight 1) cutoff V m := by
  apply operatorNorm_sum_le_of_normAt_zero Prod.fst _
    (flow_perturbation_empty K G cutoff V hV m hm)
  intro q
  have hκ := (weight_pos 1 (by norm_num) m).le
  exact (InteractionNestedCommutator.normAt_mono 0 (weight 1 m) hκ Prod.fst _ q).trans
    (normAt_le_localNorm (weight 1 m) Prod.fst (flow K G cutoff V m).perturbation q)

/-- The actual error and the actual final interaction are the complete tail. -/
theorem stateTail_norm_le (cutoff : ℝ)
    (V : Label G → Module.End ℂ (Hilbert n)) (hV : Regular K G Prod.fst Prod.snd V)
    (m : ℕ) (hm : 0 < m) :
    operatorNorm (stateTail G (flow K G cutoff V m)) ≤
      errorSize K G cutoff V m + (n : ℝ)*perturbationSize K G (weight 1) cutoff V m := by
  exact (operatorNorm_add_le _ _).trans
    (add_le_add le_rfl (flow_perturbation_operatorNorm_le K G cutoff V hV m hm))

theorem stoppingIndex_pos {ds : ℝ} (hds : 0 < ds) : 0 < stoppingIndex ds := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact Nat.ceil_pos.mpr (div_pos hds (by positivity))

/-- The two independently proved scalar envelopes yield the complete physical
tail bound at an explicit positive finite stopping time. -/
theorem stopped_tail_bound (cutoff ds ε : ℝ) (hds : 0 < ds)
    (V : Label G → Module.End ℂ (Hilbert n)) (hV : Regular K G Prod.fst Prod.snd V)
    (herror : errorSize K G cutoff V (stoppingIndex ds) ≤
      2*polynomialConstant 2*(n : ℝ)*ε*Real.exp (-ds/2))
    (hperturbation : perturbationSize K G (weight 1) cutoff V (stoppingIndex ds) ≤
      2*polynomialConstant 2*ε*Real.exp (-ds/2)) :
    operatorNorm (stateTail G (flow K G cutoff V (stoppingIndex ds))) ≤
      4*polynomialConstant 2*(n : ℝ)*ε*Real.exp (-ds/2) := by
  have hh := stateTail_norm_le K G cutoff V hV (stoppingIndex ds) (stoppingIndex_pos hds)
  have hp := mul_le_mul_of_nonneg_left hperturbation (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  nlinarith

end
end GenericStabilizer.InteractionSWStoppingNorm
