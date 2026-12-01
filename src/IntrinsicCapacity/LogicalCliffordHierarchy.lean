import IntrinsicCapacity.LogicalPauliActionAlgebra

/-!
# The phase-inclusive logical Clifford hierarchy

The domain consists of actual code-preserving physical unitaries.  Every
predicate depends on their actual action on the signed code.  The recursive
quantifier ranges over every phased logical Pauli action, not only an unsigned
binary section.  The first-level scalar-commutator characterization is the
previously proved concrete Pauli coefficient theorem.
-/

namespace CSSHilbert.LogicalCodeAction

open CSSHilbert FractionalDimension
open GenericStabilizer GenericStabilizer.CoherentPauliLift

noncomputable section
variable {n : ℕ} {C : BinaryStabilizer n}

/-- Conjugating a logical Pauli by any phased logical Pauli only changes its phase. -/
theorem PauliAction.conjugate_phase {L : CoherentPauliLift C} {Q P : CodeGate L}
    (hQ : PauliAction L Q) (hP : PauliAction L P) :
    PhaseEquivalent L (conjugateGate L Q P) P := by
  obtain ⟨z, hz, he⟩ := hQ.commutator_scalar hP
  refine ⟨z, hz, ?_⟩
  have hmul : commutator L Q P * P = conjugateGate L Q P := by
    simp [commutator, conjugateGate, mul_assoc]
  rw [← hmul, action_mul, Units.val_mul, he, smul_mul_assoc, one_mul]

/-- The Pauli factor on the right of a gate only changes the phase of its
conjugated logical Pauli. -/
theorem right_pauli_conjugate_phase (L : CoherentPauliLift C) (U Q P : CodeGate L)
    (hQ : PauliAction L Q) (hP : PauliAction L P) :
    PhaseEquivalent L (conjugateGate L (U * Q) P) (conjugateGate L U P) := by
  have h := ((PhaseEquivalent.refl L U).mul (hQ.conjugate_phase hP)).mul
    (PhaseEquivalent.refl L U⁻¹)
  simpa only [conjugateGate, mul_inv_rev, mul_assoc] using h

/-- The manuscript convention: scalars at level zero, phased Paulis at level
one, and literal recursive conjugation by all phased logical Paulis thereafter. -/
noncomputable def CliffordHierarchy (L : CoherentPauliLift C) : ℕ → CodeGate L → Prop
  | 0, U => ScalarAction L U
  | 1, U => PauliAction L U
  | q + 2, U => ∀ P : CodeGate L, PauliAction L P →
      CliffordHierarchy L (q + 1) (conjugateGate L U P)

/-- A unit-modulus global phase never changes a hierarchy level. -/
theorem hierarchy_of_phaseEquivalent (L : CoherentPauliLift C) (q : ℕ)
    {U V : CodeGate L} (hU : CliffordHierarchy L q U)
    (hVU : PhaseEquivalent L V U) : CliffordHierarchy L q V := by
  induction q generalizing U V with
  | zero => exact ScalarAction.of_phaseEquivalent hU hVU
  | succ q ih =>
      cases q with
      | zero => exact PauliAction.of_phaseEquivalent hU hVU
      | succ q =>
          intro P hP
          exact ih (hU P hP)
            ((hVU.mul (PhaseEquivalent.refl L P)).mul hVU.inv)

/-- Hierarchy membership is a property of the logical action, independent of
its physical representative away from the code. -/
theorem hierarchy_congr_action (L : CoherentPauliLift C) (q : ℕ)
    {U V : CodeGate L} (h : action L U = action L V) :
    CliffordHierarchy L q U ↔ CliffordHierarchy L q V := by
  have hUV : PhaseEquivalent L U V :=
    ⟨1, norm_one, by simpa only [one_smul] using congrArg Units.val h⟩
  constructor
  · intro hU
    exact hierarchy_of_phaseEquivalent L q hU hUV.symm
  · intro hV
    exact hierarchy_of_phaseEquivalent L q hV hUV

/-- Positive hierarchy levels are closed under right multiplication by any
phased logical Pauli, with every global phase retained. -/
theorem hierarchy_mul_pauli (L : CoherentPauliLift C) (q : ℕ)
    {U P : CodeGate L} (hU : CliffordHierarchy L (q + 1) U)
    (hP : PauliAction L P) : CliffordHierarchy L (q + 1) (U * P) := by
  cases q with
  | zero => exact PauliAction.mul hU hP
  | succ q =>
      intro Q hQ
      exact hierarchy_of_phaseEquivalent L (q + 1) (hU Q hQ)
        (right_pauli_conjugate_phase L U P Q hP hQ)

/-- The right-Pauli invariance is an equivalence, using the actual inverse Pauli. -/
theorem hierarchy_mul_pauli_iff (L : CoherentPauliLift C) (q : ℕ)
    (U P : CodeGate L) (hP : PauliAction L P) :
    CliffordHierarchy L (q + 1) (U * P) ↔ CliffordHierarchy L (q + 1) U := by
  constructor
  · intro h
    have hh := hierarchy_mul_pauli L q h hP.inv
    simpa [mul_assoc] using hh
  · intro h
    exact hierarchy_mul_pauli L q h hP

/-- Above level one, ordinary conjugation and group commutation give the
same recursive criterion by the proved right-Pauli invariance. -/
theorem hierarchy_succ_iff_commutator (L : CoherentPauliLift C) (q : ℕ)
    (U : CodeGate L) :
    CliffordHierarchy L (q + 2) U ↔
      ∀ P : CodeGate L, PauliAction L P →
        CliffordHierarchy L (q + 1) (commutator L U P) := by
  constructor
  · intro h P hP
    exact (hierarchy_mul_pauli_iff L q (conjugateGate L U P) P⁻¹ hP.inv).mpr (h P hP)
  · intro h P hP
    exact (hierarchy_mul_pauli_iff L q (conjugateGate L U P) P⁻¹ hP.inv).mp (h P hP)

/-- All `q`-fold nested group commutators with arbitrary phased logical Paulis
are scalar on the actual code space. -/
noncomputable def NestedScalar (L : CoherentPauliLift C) : ℕ → CodeGate L → Prop
  | 0, U => ScalarAction L U
  | q + 1, U => ∀ P : CodeGate L, PauliAction L P →
      NestedScalar L q (commutator L U P)

/-- The genuine nested-commutator characterization of every positive logical
Clifford hierarchy level.  The base is the concrete proved first-level theorem. -/
theorem hierarchy_iff_nestedScalar (L : CoherentPauliLift C) (q : ℕ)
    (U : CodeGate L) :
    CliffordHierarchy L (q + 1) U ↔ NestedScalar L (q + 1) U := by
  induction q generalizing U with
  | zero => exact pauliAction_iff_scalar_commutators L U
  | succ q ih =>
      rw [hierarchy_succ_iff_commutator L q U]
      constructor
      · intro h P hP
        exact (ih (commutator L U P)).mp (h P hP)
      · intro h P hP
        exact (ih (commutator L U P)).mpr (h P hP)

end
end CSSHilbert.LogicalCodeAction
