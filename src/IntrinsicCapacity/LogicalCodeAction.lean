import IntrinsicCapacity.LogicalPauliCollapse

/-!
# Actual unitary actions on the signed code space

Code gates are actual invertible norm-preserving physical operators preserving
the signed code.  Restriction is a group homomorphism into the actual code-space
endomorphisms.  Equality and phase relations below refer to those operators,
not merely to binary Pauli labels.
-/

namespace CSSHilbert.LogicalCodeAction

open CSSHilbert FractionalDimension CSSHilbert.OperatorSpread
open CSSHilbert.LogicalPauliCharacterization
open GenericStabilizer GenericStabilizer.CoherentPauliLift

noncomputable section
variable {n : ℕ} {C : BinaryStabilizer n}

/-- The group of actual code-preserving physical unitaries. -/
def codeUnitaryGroup (L : CoherentPauliLift C) : Subgroup (OperatorUnits n) where
  carrier := {U | PreservesCode L U ∧
    ∀ v : Hilbert n, ‖(U : Module.End ℂ (Hilbert n)) v‖ = ‖v‖}
  one_mem' := by
    constructor
    · intro v hv; exact hv
    · intro v; rfl
  mul_mem' := by
    intro U V hU hV
    constructor
    · intro v hv
      exact hU.1 _ (hV.1 v hv)
    · intro v
      change ‖(U : Module.End ℂ (Hilbert n)) ((V : Module.End ℂ (Hilbert n)) v)‖ = ‖v‖
      rw [hU.2, hV.2]
  inv_mem' := by
    intro U hU
    constructor
    · exact preservesCode_inv L U hU.1
    · intro v
      have h := hU.2 ((↑U⁻¹ : Module.End ℂ (Hilbert n)) v)
      simpa only [← Module.End.mul_apply, Units.mul_inv, Module.End.one_apply] using h.symm

abbrev CodeGate (L : CoherentPauliLift C) := codeUnitaryGroup L

/-- Restriction of an actual code gate, including its actual inverse. -/
def action (L : CoherentPauliLift C) (U : CodeGate L) :
    (Module.End ℂ (codeSpace L))ˣ where
  val :=
    { toFun := fun v => ⟨(U.val : Module.End ℂ (Hilbert n)) v, U.property.1 v v.property⟩
      map_add' := by intro v w; apply Subtype.ext; exact map_add _ _ _
      map_smul' := by intro c v; apply Subtype.ext; exact map_smul _ _ _ }
  inv :=
    { toFun := fun v => ⟨(↑U.val⁻¹ : Module.End ℂ (Hilbert n)) v,
        (U⁻¹).property.1 v v.property⟩
      map_add' := by intro v w; apply Subtype.ext; exact map_add _ _ _
      map_smul' := by intro c v; apply Subtype.ext; exact map_smul _ _ _ }
  val_inv := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change ((U.val : Module.End ℂ (Hilbert n)) * (↑U.val⁻¹ : Module.End ℂ (Hilbert n))) v = v
    simp only [Units.mul_inv, Module.End.one_apply]
  inv_val := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change ((↑U.val⁻¹ : Module.End ℂ (Hilbert n)) * (U.val : Module.End ℂ (Hilbert n))) v = v
    simp only [Units.inv_mul, Module.End.one_apply]

/-- Physical composition restricts to composition on the actual code space. -/
def actionHom (L : CoherentPauliLift C) : CodeGate L →* (Module.End ℂ (codeSpace L))ˣ where
  toFun := action L
  map_one' := by
    apply Units.ext
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    rfl
  map_mul' := by
    intro U V
    apply Units.ext
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    rfl

@[simp] theorem actionHom_apply (L : CoherentPauliLift C) (U : CodeGate L) :
    actionHom L U = action L U := rfl

@[simp] theorem action_apply_val (L : CoherentPauliLift C) (U : CodeGate L)
    (v : codeSpace L) :
    ((action L U : Module.End ℂ (codeSpace L)) v).val =
      (U.val : Module.End ℂ (Hilbert n)) v := rfl

/-- Restriction really is norm-preserving on the code subspace. -/
theorem action_norm (L : CoherentPauliLift C) (U : CodeGate L) (v : codeSpace L) :
    ‖(action L U : Module.End ℂ (codeSpace L)) v‖ = ‖v‖ := U.property.2 v

/-- The actual scalar-phase relation is equivalent to the projector relation
used by the previously proved Pauli characterization. -/
theorem action_eq_smul_iff (L : CoherentPauliLift C) (U V : CodeGate L) (z : ℂ) :
    (action L U : Module.End ℂ (codeSpace L)) =
      z • (action L V : Module.End ℂ (codeSpace L)) ↔
    (U.val : Module.End ℂ (Hilbert n)) * projector L =
      z • ((V.val : Module.End ℂ (Hilbert n)) * projector L) := by
  constructor
  · intro h
    apply LinearMap.ext
    intro v
    have he := congrArg Subtype.val (LinearMap.congr_fun h ⟨projector L v, projector_mem L v⟩)
    exact he
  · intro h
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    have he := LinearMap.congr_fun h v.val
    change (U.val : Module.End ℂ (Hilbert n)) (projector L v.val) =
      z • (V.val : Module.End ℂ (Hilbert n)) (projector L v.val) at he
    rw [projector_on_code L v] at he
    exact he

/-- Equality of code actions is exactly equality on the signed projector range. -/
theorem action_eq_iff (L : CoherentPauliLift C) (U V : CodeGate L) :
    action L U = action L V ↔
      (U.val : Module.End ℂ (Hilbert n)) * projector L =
        (V.val : Module.End ℂ (Hilbert n)) * projector L := by
  rw [← Units.val_inj]
  simpa only [one_smul] using action_eq_smul_iff L U V 1

/-- A normalizer Pauli is an actual code-preserving physical unitary. -/
def pauliGate (L : CoherentPauliLift C) (p : Pauli n) (hp : p ∈ C.centralizer) :
    CodeGate L :=
  ⟨pauliUnit p.1 p.2, by
    constructor
    · exact GenericStabilizer.CoherentPauliLift.centralizer_preserves L p hp
    · intro v
      exact (LinearMap.isometryOfInner (P p.1 p.2) (P_inner p.1 p.2)).norm_map v⟩

@[simp] theorem pauliGate_val (L : CoherentPauliLift C) (p : Pauli n)
    (hp : p ∈ C.centralizer) : (pauliGate L p hp).val = pauliUnit p.1 p.2 := rfl

/-- Scalar logical unitaries, with their full unit-modulus complex phase. -/
def ScalarAction (L : CoherentPauliLift C) (U : CodeGate L) : Prop :=
  ∃ z : ℂ, ‖z‖ = 1 ∧ (action L U : Module.End ℂ (codeSpace L)) = z • 1

/-- Logical Paulis include all global phases on the actual code action. -/
def PauliAction (L : CoherentPauliLift C) (U : CodeGate L) : Prop :=
  ∃ p : Pauli n, ∃ hp : p ∈ C.centralizer, ∃ z : ℂ, ‖z‖ = 1 ∧
    (action L U : Module.End ℂ (codeSpace L)) =
      z • (action L (pauliGate L p hp) : Module.End ℂ (codeSpace L))

/-- The scalar predicate is precisely the actual projector-action condition. -/
theorem scalarAction_iff (L : CoherentPauliLift C) (U : CodeGate L) :
    ScalarAction L U ↔ ∃ z : ℂ, ‖z‖ = 1 ∧
      (U.val : Module.End ℂ (Hilbert n)) * projector L = z • projector L := by
  unfold ScalarAction
  constructor
  · rintro ⟨z, hz, he⟩
    refine ⟨z, hz, ?_⟩
    have ha : (action L U : Module.End ℂ (codeSpace L)) =
        z • (action L 1 : Module.End ℂ (codeSpace L)) := by
      simpa only [← actionHom_apply, map_one, Units.val_one] using he
    simpa only [Subgroup.coe_one, Units.val_one, one_mul] using (action_eq_smul_iff L U 1 z).mp ha
  · rintro ⟨z, hz, he⟩
    refine ⟨z, hz, ?_⟩
    have ha := (action_eq_smul_iff L U 1 z).mpr (by
      simpa only [Subgroup.coe_one, Units.val_one, one_mul] using he)
    simpa only [← actionHom_apply, map_one, Units.val_one] using ha

/-- The Pauli predicate is precisely the phase-inclusive actual physical action. -/
theorem pauliAction_iff (L : CoherentPauliLift C) (U : CodeGate L) :
    PauliAction L U ↔ ∃ p ∈ C.centralizer, ∃ z : ℂ, ‖z‖ = 1 ∧
      (U.val : Module.End ℂ (Hilbert n)) * projector L =
        z • (P p.1 p.2 * projector L) := by
  unfold PauliAction
  constructor
  · rintro ⟨p, hp, z, hz, he⟩
    exact ⟨p, hp, z, hz, (action_eq_smul_iff L U (pauliGate L p hp) z).mp he⟩
  · rintro ⟨p, hp, z, hz, he⟩
    exact ⟨p, hp, z, hz, (action_eq_smul_iff L U (pauliGate L p hp) z).mpr he⟩

/-- Group commutators in the actual physical code-gate group. -/
def commutator (L : CoherentPauliLift C) (U V : CodeGate L) : CodeGate L := U * V * U⁻¹ * V⁻¹

@[simp] theorem commutator_val (L : CoherentPauliLift C) (U V : CodeGate L) :
    (commutator L U V).val = groupCommutator U.val V.val := rfl

/-- The nontrivial first-level implication uses the previously proved physical
coefficient characterization, rather than a hierarchy-shaped assumption. -/
theorem pauliAction_of_scalar_commutators (L : CoherentPauliLift C) (U : CodeGate L)
    (h : ∀ p (hp : p ∈ C.centralizer), ScalarAction L (commutator L U (pauliGate L p hp))) :
    PauliAction L U := by
  apply (pauliAction_iff L U).mpr
  apply scalar_commutators_imp_phase_pauli_action L U.val U.property.1 U.property.2
  intro p hp
  obtain ⟨z, hz, he⟩ := (scalarAction_iff L _).mp (h p hp)
  exact ⟨z, he⟩

end
end CSSHilbert.LogicalCodeAction
