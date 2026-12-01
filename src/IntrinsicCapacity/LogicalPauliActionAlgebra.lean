import IntrinsicCapacity.LogicalCodeAction

/-! Phase-inclusive algebra of the actual logical Pauli actions. -/

namespace CSSHilbert.LogicalCodeAction

open CSSHilbert FractionalDimension CSSHilbert.OperatorSpread
open CSSHilbert.LogicalPauliCharacterization
open GenericStabilizer GenericStabilizer.CoherentPauliLift

noncomputable section
variable {n : ℕ} {C : BinaryStabilizer n}

@[simp] theorem action_one (L : CoherentPauliLift C) : action L 1 = 1 :=
  (actionHom L).map_one

@[simp] theorem action_mul (L : CoherentPauliLift C) (U V : CodeGate L) :
    action L (U * V) = action L U * action L V := (actionHom L).map_mul U V

@[simp] theorem action_inv (L : CoherentPauliLift C) (U : CodeGate L) :
    action L U⁻¹ = (action L U)⁻¹ := (actionHom L).map_inv U

@[simp] theorem norm_sign (s : F2) : ‖sign s‖ = 1 := by
  unfold sign
  split_ifs <;> simp

/-- Literal conjugation inside the physical code-unitary group. -/
def conjugateGate (L : CoherentPauliLift C) (U V : CodeGate L) : CodeGate L := U * V * U⁻¹

/-- Unit phases are retained as an explicit relation on actual code operators. -/
def PhaseEquivalent (L : CoherentPauliLift C) (U V : CodeGate L) : Prop :=
  ∃ z : ℂ, ‖z‖ = 1 ∧ (action L U : Module.End ℂ (codeSpace L)) =
    z • (action L V : Module.End ℂ (codeSpace L))

/-- Inverting an actual phase relation gives its inverse phase. -/
theorem action_inv_eq_smul (L : CoherentPauliLift C) (U V : CodeGate L) (z : ℂ)
    (hz : z ≠ 0)
    (h : (action L U : Module.End ℂ (codeSpace L)) =
      z • (action L V : Module.End ℂ (codeSpace L))) :
    (action L U⁻¹ : Module.End ℂ (codeSpace L)) =
      z⁻¹ • (action L V⁻¹ : Module.End ℂ (codeSpace L)) := by
  have hprod : (action L U : Module.End ℂ (codeSpace L)) *
      (z⁻¹ • (action L V⁻¹ : Module.End ℂ (codeSpace L))) = 1 := by
    rw [h, smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ hz,
      action_inv, Units.mul_inv, one_smul]
  have he := congrArg (fun A : Module.End ℂ (codeSpace L) =>
    (↑(action L U)⁻¹ : Module.End ℂ (codeSpace L)) * A) hprod
  simpa [mul_assoc] using he.symm

@[refl] theorem PhaseEquivalent.refl (L : CoherentPauliLift C) (U : CodeGate L) :
    PhaseEquivalent L U U := ⟨1, norm_one, by simp⟩

theorem PhaseEquivalent.symm {L : CoherentPauliLift C} {U V : CodeGate L}
    (h : PhaseEquivalent L U V) : PhaseEquivalent L V U := by
  obtain ⟨z, hz, he⟩ := h
  have hz0 : z ≠ 0 := by intro h0; simp [h0] at hz
  refine ⟨z⁻¹, by simp [norm_inv, hz], ?_⟩
  rw [he, smul_smul, inv_mul_cancel₀ hz0, one_smul]

theorem PhaseEquivalent.trans {L : CoherentPauliLift C} {U V W : CodeGate L}
    (hUV : PhaseEquivalent L U V) (hVW : PhaseEquivalent L V W) :
    PhaseEquivalent L U W := by
  obtain ⟨z, hz, he⟩ := hUV
  obtain ⟨w, hw, hf⟩ := hVW
  refine ⟨z * w, by rw [norm_mul, hz, hw, mul_one], ?_⟩
  rw [he, hf, smul_smul]

theorem PhaseEquivalent.mul {L : CoherentPauliLift C} {U V U' V' : CodeGate L}
    (hU : PhaseEquivalent L U U') (hV : PhaseEquivalent L V V') :
    PhaseEquivalent L (U * V) (U' * V') := by
  obtain ⟨z, hz, he⟩ := hU
  obtain ⟨w, hw, hf⟩ := hV
  refine ⟨z * w, by rw [norm_mul, hz, hw, mul_one], ?_⟩
  simp only [action_mul, Units.val_mul, he, hf, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm]

theorem PhaseEquivalent.inv {L : CoherentPauliLift C} {U V : CodeGate L}
    (h : PhaseEquivalent L U V) : PhaseEquivalent L U⁻¹ V⁻¹ := by
  obtain ⟨z, hz, he⟩ := h
  have hz0 : z ≠ 0 := by intro h0; simp [h0] at hz
  exact ⟨z⁻¹, by simp [norm_inv, hz], action_inv_eq_smul L U V z hz0 he⟩

/-- Actual Pauli product law after restriction to the signed code. -/
theorem pauli_action_mul (L : CoherentPauliLift C) (p q : Pauli n)
    (hp : p ∈ C.centralizer) (hq : q ∈ C.centralizer) :
    (action L (pauliGate L p hp) : Module.End ℂ (codeSpace L)) *
      (action L (pauliGate L q hq) : Module.End ℂ (codeSpace L)) =
    sign (dot p.2 q.1) •
      (action L (pauliGate L (p + q) (C.centralizer.add_mem hp hq)) :
        Module.End ℂ (codeSpace L)) := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  exact LinearMap.congr_fun (P_mul p.1 p.2 q.1 q.2) v.val

/-- The square of a logical mixed-XZ representative retains its true sign. -/
theorem pauli_action_square (L : CoherentPauliLift C) (p : Pauli n)
    (hp : p ∈ C.centralizer) :
    (action L (pauliGate L p hp) : Module.End ℂ (codeSpace L)) *
      (action L (pauliGate L p hp) : Module.End ℂ (codeSpace L)) =
      sign (dot p.2 p.1) • 1 := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change (P p.1 p.2).comp (P p.1 p.2) v.val = sign (dot p.2 p.1) • v.val
  have h := LinearMap.congr_fun (P_mul p.1 p.2 p.1 p.2) v.val
  simpa only [bits_add_self, P, X_zero, Z_zero, LinearMap.id_comp,
    LinearMap.smul_apply, LinearMap.id_apply] using h

theorem pauli_action_inv (L : CoherentPauliLift C) (p : Pauli n)
    (hp : p ∈ C.centralizer) :
    (action L (pauliGate L p hp)⁻¹ : Module.End ℂ (codeSpace L)) =
      sign (dot p.2 p.1) • (action L (pauliGate L p hp) : Module.End ℂ (codeSpace L)) := by
  have hprod : (action L (pauliGate L p hp) : Module.End ℂ (codeSpace L)) *
      (sign (dot p.2 p.1) • (action L (pauliGate L p hp) : Module.End ℂ (codeSpace L))) = 1 := by
    rw [mul_smul_comm, pauli_action_square, smul_smul, sign_sq, one_smul]
  have he := congrArg (fun A : Module.End ℂ (codeSpace L) =>
    (↑(action L (pauliGate L p hp))⁻¹ : Module.End ℂ (codeSpace L)) * A) hprod
  simpa [mul_assoc] using he.symm

theorem pauliAction_pauliGate (L : CoherentPauliLift C) (p : Pauli n)
    (hp : p ∈ C.centralizer) : PauliAction L (pauliGate L p hp) :=
  ⟨p, hp, 1, norm_one, by simp⟩

theorem PauliAction.mul {L : CoherentPauliLift C} {U V : CodeGate L}
    (hU : PauliAction L U) (hV : PauliAction L V) : PauliAction L (U * V) := by
  obtain ⟨p, hp, z, hz, he⟩ := hU
  obtain ⟨q, hq, w, hw, hf⟩ := hV
  refine ⟨p + q, C.centralizer.add_mem hp hq, z * w * sign (dot p.2 q.1), ?_, ?_⟩
  · simp only [norm_mul, hz, hw, norm_sign, mul_one]
  · simp only [action_mul, Units.val_mul, he, hf, smul_mul_assoc, mul_smul_comm,
      smul_smul, pauli_action_mul, mul_assoc, mul_left_comm, mul_comm]

theorem PauliAction.inv {L : CoherentPauliLift C} {U : CodeGate L}
    (hU : PauliAction L U) : PauliAction L U⁻¹ := by
  obtain ⟨p, hp, z, hz, he⟩ := hU
  have hz0 : z ≠ 0 := by intro h0; simp [h0] at hz
  refine ⟨p, hp, z⁻¹ * sign (dot p.2 p.1), ?_, ?_⟩
  · simp only [norm_mul, norm_inv, hz, norm_sign, inv_one, mul_one]
  · rw [action_inv_eq_smul L U (pauliGate L p hp) z hz0 he, pauli_action_inv, smul_smul]

/-- Pauli action is invariant under any unit-modulus phase on the code. -/
theorem PauliAction.of_phaseEquivalent {L : CoherentPauliLift C} {U V : CodeGate L}
    (hU : PauliAction L U) (hVU : PhaseEquivalent L V U) : PauliAction L V := by
  obtain ⟨p, hp, z, hz, he⟩ := hU
  obtain ⟨w, hw, hf⟩ := hVU
  refine ⟨p, hp, w * z, by rw [norm_mul, hw, hz, mul_one], ?_⟩
  rw [hf, he, smul_smul]

theorem ScalarAction.of_phaseEquivalent {L : CoherentPauliLift C} {U V : CodeGate L}
    (hU : ScalarAction L U) (hVU : PhaseEquivalent L V U) : ScalarAction L V := by
  obtain ⟨z, hz, he⟩ := hU
  obtain ⟨w, hw, hf⟩ := hVU
  refine ⟨w * z, by rw [norm_mul, hw, hz, mul_one], ?_⟩
  rw [hf, he, smul_smul]

/-- Physical Pauli commutation, transported to the actual code endomorphisms. -/
theorem pauli_action_commutation (L : CoherentPauliLift C) (p q : Pauli n)
    (hp : p ∈ C.centralizer) (hq : q ∈ C.centralizer) :
    (action L (pauliGate L p hp) : Module.End ℂ (codeSpace L)) *
      (action L (pauliGate L q hq) : Module.End ℂ (codeSpace L)) =
    sign (symplectic p q) •
      ((action L (pauliGate L q hq) : Module.End ℂ (codeSpace L)) *
       (action L (pauliGate L p hp) : Module.End ℂ (codeSpace L))) := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change (P p.1 p.2 * P q.1 q.2) v.val =
    sign (symplectic p q) • ((P q.1 q.2 * P p.1 p.2) v.val)
  by_cases hs : symplectic p q = 0
  · have h := LinearMap.congr_fun (GenericStabilizer.P_commute_of_symplectic_zero p q hs) v.val
    simpa only [sign, hs, ite_true, one_smul] using h
  · have h := LinearMap.congr_fun (GenericStabilizer.P_anticommute_of_symplectic_ne_zero p q hs) v.val
    simpa only [sign, hs, ite_false, neg_smul, one_smul, LinearMap.neg_apply] using h

/-- Arbitrary phased logical Paulis still have scalar commutators. -/
theorem PauliAction.commutator_scalar {L : CoherentPauliLift C} {U V : CodeGate L}
    (hU : PauliAction L U) (hV : PauliAction L V) : ScalarAction L (commutator L U V) := by
  obtain ⟨p, hp, z, hz, he⟩ := hU
  obtain ⟨q, hq, w, hw, hf⟩ := hV
  have hcomm : (action L U : Module.End ℂ (codeSpace L)) *
      (action L V : Module.End ℂ (codeSpace L)) =
    sign (symplectic p q) •
      ((action L V : Module.End ℂ (codeSpace L)) * (action L U : Module.End ℂ (codeSpace L))) := by
    rw [he, hf]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [pauli_action_commutation, smul_smul]
    congr 1
    ring
  refine ⟨sign (symplectic p q), norm_sign _, ?_⟩
  simp only [commutator, action_mul, action_inv, Units.val_mul]
  rw [hcomm]
  simp only [smul_mul_assoc, mul_assoc, Units.mul_inv, mul_one]

/-- The full phase-inclusive first-level criterion follows from the concrete
coefficient proof and the literal Pauli commutation calculation. -/
theorem pauliAction_iff_scalar_commutators (L : CoherentPauliLift C) (U : CodeGate L) :
    PauliAction L U ↔ ∀ V : CodeGate L, PauliAction L V →
      ScalarAction L (commutator L U V) := by
  constructor
  · intro hU V hV
    exact hU.commutator_scalar hV
  · intro h
    apply pauliAction_of_scalar_commutators L U
    intro p hp
    exact h (pauliGate L p hp) (pauliAction_pauliGate L p hp)

end
end CSSHilbert.LogicalCodeAction
