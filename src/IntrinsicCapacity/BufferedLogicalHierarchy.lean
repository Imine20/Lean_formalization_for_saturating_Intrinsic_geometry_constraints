import IntrinsicCapacity.LogicalCliffordHierarchy
import IntrinsicCapacity.OperatorBufferedCommutator

/-!
# Buffered correctability implies the actual logical hierarchy bound

Every logical Pauli is represented by an actual physical Pauli cleaned off its
assigned correctable buffer.  The real physical commutator support shrinks at
each step.  Its final scalar code action follows from the established signed
correctability theorem, and the phase-inclusive hierarchy characterization is
then applied.  No geometric partition or quantitative Lipschitz map is assumed
as part of a gate-bound conclusion; this is the buffered operator lemma itself.
-/

namespace CSSHilbert.LogicalCodeAction

open CSSHilbert FractionalDimension CSSHilbert.OperatorSpread
open CSSHilbert.LogicalPauliCharacterization
open GenericStabilizer GenericStabilizer.CoherentPauliLift

noncomputable section
variable {n : ℕ} {C : BinaryStabilizer n}

/-- A scalar relation between actual code unitaries necessarily has unit modulus. -/
theorem phaseEquivalent_of_projector_relation (L : CoherentPauliLift C)
    (U V : CodeGate L) (z : ℂ)
    (he : (U.val : Module.End ℂ (Hilbert n)) * projector L =
      z • ((V.val : Module.End ℂ (Hilbert n)) * projector L)) :
    PhaseEquivalent L U V := by
  refine ⟨z, ?_, (action_eq_smul_iff L U V z).mpr he⟩
  obtain ⟨v, hv⟩ : ∃ v : Hilbert n, projector L v ≠ 0 := by
    by_contra h
    apply projector_ne_zero L
    apply LinearMap.ext
    intro v
    exact not_not.mp ((not_exists.mp h) v)
  have hnorm := congrArg norm (LinearMap.congr_fun he v)
  change ‖(U.val : Module.End ℂ (Hilbert n)) (projector L v)‖ =
    ‖z • (V.val : Module.End ℂ (Hilbert n)) (projector L v)‖ at hnorm
  rw [U.property.2, norm_smul, V.property.2] at hnorm
  apply mul_right_cancel₀ (norm_ne_zero_iff.mpr hv)
  simpa only [one_mul] using hnorm.symm

/-- A real code-preserving operation supported in a correctable region has
scalar action on the signed code, with the genuine phase retained. -/
theorem scalarAction_of_supported_correctable (L : CoherentPauliLift C)
    (U : CodeGate L) (R : Finset (Fin n)) (hR : C.Correctable R)
    (hU : OperatorSupported (U.val : Module.End ℂ (Hilbert n)) R) :
    ScalarAction L U := by
  obtain ⟨z, hz⟩ :=
    (GenericStabilizer.CoherentPauliLift.correctable_iff_all_local_sandwich_scalar L R).mp hR
      (U.val : Module.End ℂ (Hilbert n)) hU
  have hleft : sandwich L (U.val : Module.End ℂ (Hilbert n)) =
      (U.val : Module.End ℂ (Hilbert n)) * projector L := by
    apply LinearMap.ext
    intro v
    exact projector_on_code L ⟨_, U.property.1 _ (projector_mem L v)⟩
  have he : (U.val : Module.End ℂ (Hilbert n)) * projector L = z • projector L :=
    hleft.symm.trans hz
  have hp : PhaseEquivalent L U 1 := phaseEquivalent_of_projector_relation L U 1 z
    (by simpa only [Subgroup.coe_one, Units.val_one, one_mul] using he)
  obtain ⟨c, hc, hact⟩ := hp
  exact ⟨c, hc, by simpa only [action_one, Units.val_one] using hact⟩

/-- Cleaning produces a literal supported Pauli representative whose actual
code action agrees with the requested logical Pauli up to a proved unit phase. -/
theorem exists_clean_pauliGate (L : CoherentPauliLift C) (V : CodeGate L)
    (hV : PauliAction L V) (A : Finset (Fin n)) (hA : C.Correctable A) :
    ∃ p : Pauli n, ∃ hp : p ∈ C.centralizer,
      Supported p Aᶜ ∧ PhaseEquivalent L (pauliGate L p hp) V := by
  obtain ⟨p, hp, z, hz, he⟩ := hV
  obtain ⟨s, hs, hclean⟩ := BinaryStabilizer.clean_supported_complement hA hp
  have ht : p - s ∈ C.centralizer := C.centralizer.sub_mem hp (C.stabilizer_le_centralizer hs)
  have hdiff : (p - s) - p ∈ C.stabilizer := by
    have heq : (p - s) - p = -s := by abel
    rw [heq]
    exact C.stabilizer.neg_mem hs
  obtain ⟨c, hc⟩ := pauli_action_scalar_of_sub_mem L p (p - s) hdiff
  have hphase : PhaseEquivalent L (pauliGate L (p - s) ht) (pauliGate L p hp) :=
    phaseEquivalent_of_projector_relation L _ _ c hc
  exact ⟨p - s, ht, hclean, hphase.trans (PhaseEquivalent.symm ⟨z, hz, he⟩)⟩

/-- Nested scalarity is a property of the phased code action. -/
theorem nestedScalar_of_phaseEquivalent (L : CoherentPauliLift C) (q : ℕ)
    {U V : CodeGate L} (hU : NestedScalar L q U) (hVU : PhaseEquivalent L V U) :
    NestedScalar L q V := by
  induction q generalizing U V with
  | zero => exact ScalarAction.of_phaseEquivalent hU hVU
  | succ q ih =>
      intro P hP
      exact ih (hU P hP)
        (((hVU.mul (PhaseEquivalent.refl L P)).mul hVU.inv).mul
          (PhaseEquivalent.refl L P⁻¹))

/-- The full finite buffered induction for arbitrary phased logical Paulis.
`Q j` uses the radius covering the spread before step `j+1`. -/
theorem buffered_nestedScalar (L : CoherentPauliLift C) (G : SimpleGraph (Fin n))
    (q : ℕ) (U : CodeGate L) (S R : Finset (Fin n))
    (Q : ℕ → Finset (Fin n)) (r : ℕ)
    (hsupport : OperatorSupported (U.val : Module.End ℂ (Hilbert n)) S)
    (hspread : SpreadAtMost G r U.val)
    (hR : C.Correctable R)
    (hbuffers : ∀ j < q, C.Correctable (graphNeighborhood G (Q j) (2 ^ j * r)))
    (hcover : ∀ x ∈ S, x ∈ R ∨ ∃ j < q, x ∈ Q j) :
    NestedScalar L q U := by
  induction q generalizing U S Q r with
  | zero =>
      apply scalarAction_of_supported_correctable L U R hR
      apply supported_mono _ hsupport
      intro x hx
      rcases hcover x hx with hxR | ⟨j, hj, _⟩
      · exact hxR
      · omega
  | succ q ih =>
      intro V hV
      have hbuf : C.Correctable (graphNeighborhood G (Q 0) r) := by
        simpa only [pow_zero, one_mul] using hbuffers 0 (Nat.zero_lt_succ q)
      obtain ⟨p, hp, hclean, hphase⟩ := exists_clean_pauliGate L V hV
        (graphNeighborhood G (Q 0) r) hbuf
      let P : CodeGate L := pauliGate L p hp
      let K : CodeGate L := commutator L U P
      have hsK : OperatorSupported (K.val : Module.End ℂ (Hilbert n)) (S \ Q 0) :=
        commutator_supported_sdiff U.val p.1 p.2 S (Q 0) hsupport hspread hclean
      have hrK : SpreadAtMost G (2 * r) K.val := commutator_spread_pauli hspread p.1 p.2
      have hbnext : ∀ j < q,
          C.Correctable (graphNeighborhood G (Q (j + 1)) (2 ^ j * (2 * r))) := by
        intro j hj
        have h := hbuffers (j + 1) (Nat.succ_lt_succ hj)
        simpa only [pow_succ, Nat.mul_assoc] using h
      have hcnext : ∀ x ∈ S \ Q 0,
          x ∈ R ∨ ∃ j < q, x ∈ Q (j + 1) := by
        intro x hx
        obtain ⟨hxS, hxQ⟩ := Finset.mem_sdiff.mp hx
        rcases hcover x hxS with hxR | ⟨j, hj, hxj⟩
        · exact Or.inl hxR
        · cases j with
          | zero => exact False.elim (hxQ hxj)
          | succ j => exact Or.inr ⟨j, Nat.lt_of_succ_lt_succ hj, hxj⟩
      have hnK : NestedScalar L q K :=
        ih K (S \ Q 0) (fun j => Q (j + 1)) (2 * r) hsK hrK hbnext hcnext
      apply nestedScalar_of_phaseEquivalent L q hnK
      have hVP : PhaseEquivalent L V P := hphase.symm
      exact (((PhaseEquivalent.refl L U).mul hVP).mul
        (PhaseEquivalent.refl L U⁻¹)).mul hVP.inv

/-- The manuscript's buffered-hierarchy conclusion, on actual physical
unitaries and the full phase-inclusive logical hierarchy. -/
theorem buffered_hierarchy (L : CoherentPauliLift C) (G : SimpleGraph (Fin n))
    (q : ℕ) (hq : 1 ≤ q) (U : CodeGate L) (S R : Finset (Fin n))
    (Q : ℕ → Finset (Fin n)) (r : ℕ)
    (hsupport : OperatorSupported (U.val : Module.End ℂ (Hilbert n)) S)
    (hspread : SpreadAtMost G r U.val)
    (hR : C.Correctable R)
    (hbuffers : ∀ j < q, C.Correctable (graphNeighborhood G (Q j) (2 ^ j * r)))
    (hcover : ∀ x ∈ S, x ∈ R ∨ ∃ j < q, x ∈ Q j) :
    CliffordHierarchy L q U := by
  cases q with
  | zero => omega
  | succ q =>
      apply (hierarchy_iff_nestedScalar L q U).mpr
      exact buffered_nestedScalar L G (q + 1) U S R Q r hsupport hspread hR hbuffers hcover

end
end CSSHilbert.LogicalCodeAction
