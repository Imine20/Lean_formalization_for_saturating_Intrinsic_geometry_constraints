import IntrinsicCapacity.CapacityGate

/-! Manuscript Theorem 1.1, with actual ordinary Pauli distance and actual
logical code action. Both no-gate bounds and every permitted h use the
same specified generating presentation. -/

namespace FractionalDimension.CapacityMain
open CapacityMetric CSSHilbert CSSHilbert.OperatorSpread CSSHilbert.LogicalCodeAction
open GenericStabilizer
noncomputable section

theorem theorem_1_1_connected {n : ℕ → ℕ} (C : (m : ℕ) → BinaryStabilizer (n m))
    (P : (m : ℕ) → GeneratingPresentation (C m)) (hlogical : ∀ m, (C m).HasLogical)
    {β Cb : ℝ} (hβ : 2 ≤ β) (hCb : 0 < Cb)
    (hdim : AssouadDim n (fun m => (P m).graph) ≠ ⊤)
    (hupper : ∀ m x (r : ℕ), 1 ≤ r →
      ((ambientBall (P m).graph x r).card : ℝ) ≤ Cb * (r : ℝ) ^ β) :
    (∃ KI : ℝ, 0 < KI ∧ ∀ m,
      ((C m).encodedQubits : ℝ) *
        ((C m).ordinaryDistance (hlogical m) : ℝ) ^ (2 / (β - 1)) ≤ KI * n m) ∧
    (∃ Kdist : ℝ, 0 < Kdist ∧ ∀ m,
      ((C m).ordinaryDistance (hlogical m) : ℝ) ^ (β / (β - 1)) ≤ Kdist * n m) ∧
    (∀ h : ℕ, 3 ≤ h → (h : ℝ) ≤ β → ∀ r : ℕ,
      ∃ KII : ℝ, 0 < KII ∧ ∀ m (L : CoherentPauliLift (C m)) (U : CodeGate L),
        SpreadAtMost (P m).graph r U.val → ¬ CliffordHierarchy L (h - 1) U →
        ((C m).ordinaryDistance (hlogical m) : ℝ) ^ (β / (β + 1 - h)) ≤ KII * n m) := by
  have hn := CapacityNoGate.capacity_no_gate C P hlogical (by linarith) hCb
    (exists_componentCover_of_AssouadDim_ne_top hdim) hupper
  refine ⟨hn.1, hn.2, ?_⟩
  intro h hh hhβ r
  exact CapacityGate.capacity_gate_of_finite_dimension C P hlogical hdim hupper h hh hhβ r

theorem theorem_1_1 {n : ℕ → ℕ} (C : (m : ℕ) → BinaryStabilizer (n m))
    (P : (m : ℕ) → GeneratingPresentation (C m)) (hlogical : ∀ m, (C m).HasLogical)
    {β Cb : ℝ} (hβ : 2 ≤ β) (hCb : 0 < Cb)
    (hdim : ComponentAssouadDim n (fun m => (P m).graph) ≠ ⊤)
    (hupper : ∀ m x (r : ℕ), 1 ≤ r →
      ((ambientBall (P m).graph x r).card : ℝ) ≤ Cb * (r : ℝ) ^ β) :
    (∃ KI : ℝ, 0 < KI ∧ ∀ m,
      ((C m).encodedQubits : ℝ) *
        ((C m).ordinaryDistance (hlogical m) : ℝ) ^ (2 / (β - 1)) ≤ KI * n m) ∧
    (∃ Kdist : ℝ, 0 < Kdist ∧ ∀ m,
      ((C m).ordinaryDistance (hlogical m) : ℝ) ^ (β / (β - 1)) ≤ Kdist * n m) ∧
    (∀ h : ℕ, 3 ≤ h → (h : ℝ) ≤ β → ∀ r : ℕ,
      ∃ KII : ℝ, 0 < KII ∧ ∀ m (L : CoherentPauliLift (C m)) (U : CodeGate L),
        SpreadAtMost (P m).graph r U.val → ¬ CliffordHierarchy L (h - 1) U →
        ((C m).ordinaryDistance (hlogical m) : ℝ) ^ (β / (β + 1 - h)) ≤ KII * n m) := by
  have hn := CapacityNoGate.capacity_no_gate C P hlogical (by linarith) hCb
    (exists_componentCover_of_ComponentAssouadDim_ne_top hdim) hupper
  refine ⟨hn.1, hn.2, ?_⟩
  intro h hh hhβ r
  exact CapacityGate.capacity_gate_of_component_dimension C P hlogical hdim hupper h hh hhβ r

end
end FractionalDimension.CapacityMain
