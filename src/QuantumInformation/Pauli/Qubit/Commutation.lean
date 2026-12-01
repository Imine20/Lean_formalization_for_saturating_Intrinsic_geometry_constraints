import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Ring.Parity
import QuantumInformation.Foundations
import QuantumInformation.Pauli.Qubit.Element
import QuantumInformation.Pauli.Qubit.Representation

namespace QuantumInformation
open Matrix
open scoped BigOperators

variable {n : ℕ}

namespace NQubitPauliGroupElement

/-!
# Commutation Properties

Two n-qubit Pauli group elements commute if they commute qubit-wise. The phase
factors don't affect commutation since they're scalars.
-/

/-!
## Helper Lemmas for Commutation Proofs
-/

/-- The operator at qubit i in the result of mulOp is the operator from the
    single-qubit multiplication. -/
private lemma mulOp_operators_at (p q : NQubitPauliOperator n) (i : Fin n) :
  (mulOp p q).operators i = ((p i).mulOp (q i)).operator := rfl

/-- The phase power in mulOp is the sum of phase powers from all qubit
multiplications. -/
private lemma mulOp_phasePower (p q : NQubitPauliOperator n) :
  (mulOp p q).phasePower =
    (Finset.univ : Finset (Fin n)).sum (fun i => ((p i).mulOp (q i)).phasePower) := rfl

/-- If two functions are equal pointwise, their sums over Finset.univ are equal.
-/
private lemma sum_eq_of_pointwise_eq {α : Type*} [AddCommMonoid α] {f g : Fin n → α}
  (h : ∀ i, f i = g i) :
  (Finset.univ : Finset (Fin n)).sum f = (Finset.univ : Finset (Fin n)).sum g :=
  Finset.sum_congr rfl (fun i _ => h i)

/-- If operators commute qubit-wise, then the phase contributions are equal at
each qubit. -/
private lemma phasePower_eq_of_commutes_qubitwise {p q : NQubitPauliOperator n}
  (h : ∀ i : Fin n, (p i).mulOp (q i) = (q i).mulOp (p i)) :
  ∀ i : Fin n, ((p i).mulOp (q i)).phasePower = ((q i).mulOp (p i)).phasePower := by
  intro i
  rw [h i]

/-- If operators commute qubit-wise, then the total phase contributions are
equal. -/
private lemma mulOp_phasePower_eq_of_commutes_qubitwise {p q : NQubitPauliOperator n}
  (h : ∀ i : Fin n, (p i).mulOp (q i) = (q i).mulOp (p i)) :
  (mulOp p q).phasePower = (mulOp q p).phasePower := by
  simp [mulOp_phasePower]
  apply sum_eq_of_pointwise_eq
  exact phasePower_eq_of_commutes_qubitwise h

/-- If operators commute qubit-wise, then the operators are equal at each qubit.
-/
private lemma mulOp_operators_eq_of_commutes_qubitwise {p q : NQubitPauliOperator n}
  (h : ∀ i : Fin n, (p i).mulOp (q i) = (q i).mulOp (p i)) :
  ∀ i : Fin n, (mulOp p q).operators i = (mulOp q p).operators i := by
  intro i
  simp [mulOp_operators_at]
  rw [h i]

/-- The `operators` part of n-qubit Pauli group multiplication is commutative
(phase factors may differ). -/
lemma operators_mul_comm (p q : NQubitPauliGroupElement n) :
    (p * q).operators = (q * p).operators := by
  ext i
  simp [mul, mul_eq, mulOp_operators_at, PauliOperator.mulOp_operator_comm]

/-- Two n-qubit Pauli group elements commute if they commute at every qubit
position. -/
lemma commutes_of_componentwise_commutes (p q : NQubitPauliGroupElement n) :
  (∀ i : Fin n,
  (p.operators i).mulOp (q.operators i) = (q.operators i).mulOp (p.operators i))
  → p * q = q * p := by
    intro h
    ext
    · simp [mul, mul_eq]
      rw [mulOp_phasePower_eq_of_commutes_qubitwise h]
      simp [add_comm]
    · simp [mul, mul_eq]
      rw [mulOp_operators_eq_of_commutes_qubitwise h]

/-- The `operators` field of `p * q` and `q * p` is always the same, so
commutation of n-qubit Pauli group elements reduces to equality of the phase
contributed by `mulOp`. -/
lemma commutes_iff_mulOp_phasePower (p q : NQubitPauliGroupElement n) :
  p * q = q * p ↔
  (mulOp p.operators q.operators).phasePower = (mulOp q.operators p.operators).phasePower := by
  constructor
  · intro h
    have h_phase : (p * q).phasePower = (q * p).phasePower := by
      simpa using congrArg (fun r : NQubitPauliGroupElement n => r.phasePower) h
    simpa [mul, mul_eq, add_assoc, add_comm, add_left_comm] using h_phase
  · intro h_mulOp_phase
    apply NQubitPauliGroupElement.ext (p * q) (q * p)
    · simp [mul, mul_eq, add_assoc, add_comm, h_mulOp_phase]
    · exact operators_mul_comm p q

/-!
## Parity characterization

Two tensor-product Paulis commute iff an even number of qubit positions
anticommute. We express "anticommute at position i" via the `Fin 4` phase
difference in `mulOp`.
-/

/-- At qubit `i`, the single-qubit factors anticommute iff swapping the order
flips the phase contribution by `2` (i.e. multiplies by `-1`). -/
def anticommutesAt (p q : NQubitPauliOperator n) (i : Fin n) : Prop :=
  ((p i).mulOp (q i)).phasePower = ((q i).mulOp (p i)).phasePower + 2

/-- The value of repeated phase flips is twice the count modulo four. -/
private lemma nsmul_two_val (k : ℕ) :
    (k • (2 : Fin 4)).val = (2 * k) % 4 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [add_smul, one_smul, Fin.val_add, ih]
    omega

private lemma nsmul_two_eq_zero_iff_even (k : ℕ) :
    k • (2 : Fin 4) = 0 ↔ Even k := by
  constructor
  · intro h
    have hv := nsmul_two_val k
    rw [h] at hv
    simp only [Fin.val_zero] at hv
    exact Nat.even_iff.mpr (by omega)
  · intro h
    apply Fin.ext
    rw [nsmul_two_val]
    have hm := Nat.even_iff.mp h
    change (2 * k) % 4 = 0
    omega

private lemma nsmul_two_eq_two_iff_odd (k : ℕ) :
    k • (2 : Fin 4) = 2 ↔ Odd k := by
  constructor
  · intro h
    have hv := nsmul_two_val k
    rw [h] at hv
    exact Nat.odd_iff.mpr (by norm_num at hv; omega)
  · intro h
    apply Fin.ext
    rw [nsmul_two_val]
    have hm := Nat.odd_iff.mp h
    change (2 * k) % 4 = 2
    omega

/-- Reversing the tensor product contributes one phase flip per locally
anticommuting position. -/
private lemma mulOp_phasePower_eq_reverse_add_count (p q : NQubitPauliGroupElement n) :
    (mulOp p.operators q.operators).phasePower =
      (mulOp q.operators p.operators).phasePower +
      (by classical exact
        (Finset.univ.filter (anticommutesAt p.operators q.operators)).card • (2 : Fin 4)) := by
  classical
  have h_each (i : Fin n) :
      ((p.operators i).mulOp (q.operators i)).phasePower =
        ((q.operators i).mulOp (p.operators i)).phasePower +
          if anticommutesAt p.operators q.operators i then (2 : Fin 4) else 0 := by
    by_cases h : anticommutesAt p.operators q.operators i
    · have hh := h
      unfold anticommutesAt at hh
      simpa only [ite_eq_left h] using hh
    · have hs := (PauliGroupElement.PauliOperator.mulOp_phasePower_eq_or_eq_add_two
        (p.operators i) (q.operators i)).resolve_right h
      simpa only [ite_eq_right h, add_zero] using hs
  rw [mulOp_phasePower, mulOp_phasePower,
    Finset.sum_congr rfl (fun i _ => h_each i), Finset.sum_add_distrib]
  simp only [Finset.sum_ite, Finset.sum_const, smul_zero, add_zero]

/-- Two n-qubit Pauli group elements commute iff the number of qubit positions
where the corresponding single-qubit factors anticommute is even. -/
lemma commutes_iff_even_anticommutes (p q : NQubitPauliGroupElement n) :
  p * q = q * p ↔
    (by
      classical
      exact Even ((Finset.univ.filter
      (anticommutesAt (n := n) p.operators q.operators)).card)) := by
  classical
  rw [commutes_iff_mulOp_phasePower]
  have htotal := mulOp_phasePower_eq_reverse_add_count p q
  constructor
  · intro h
    apply (nsmul_two_eq_zero_iff_even _).mp
    exact add_left_cancel ((htotal.symm.trans h).trans (add_zero _).symm)
  · intro h
    have hz := (nsmul_two_eq_zero_iff_even _).mpr h
    simpa only [hz, add_zero] using htotal

/-!
## Anticommutation

Two n-qubit Pauli group elements anticommute when p * q = (-1) * (q * p), i.e.
the number of qubit positions where the single-qubit factors anticommute is odd.
-/

/-- Two n-qubit Pauli group elements anticommute: p * q = (-1) * (q * p). -/
def Anticommute (p q : NQubitPauliGroupElement n) : Prop :=
  p * q = minusOne n * (q * p)

/-! ### Decidability of equality and `Anticommute`

`DecidableEq (NQubitPauliOperator n)` is computable (via the underlying function
type `Fin n → PauliOperator`, see `Representation.lean`). Field-wise decision
lifts it to `DecidableEq (NQubitPauliGroupElement n)`, and `Anticommute p q`
unfolds to an equality of two group elements, so it is decidable too. The latter
instance is necessarily `noncomputable`, because the `Mul` instance on
`NQubitPauliGroupElement` is, but the kernel still reduces `decide` through it
(`native_decide` does not work for the same reason — prefer `decide`).

Both instances are global. They were file-local for a while (in
`Codes/Small/FiveQubit_5_1_3.lean`) because a global copy once changed the
synthesis path of a `native_decide` proof in the 3×3 rotated surface code; that
file is parked on `claude/z3z6-parked` and `main` is `native_decide`-free, so
the instances were promoted back. Concrete commutation facts such as
`Z1 * X1 = X1 * Z1` on a literal code now close by `decide`. -/

/-- Equality of Pauli group elements is decidable, field by field. -/
instance instDecidableEq : DecidableEq (NQubitPauliGroupElement n) := fun p q =>
  decidable_of_iff (p.phasePower = q.phasePower ∧ p.operators = q.operators)
    ⟨fun ⟨h1, h2⟩ => NQubitPauliGroupElement.ext p q h1 h2, fun h => by cases h; exact ⟨rfl, rfl⟩⟩

/-- `Anticommute p q` is an equality of group elements, hence decidable
(`noncomputable` because `*` is; the kernel reduces it regardless). -/
noncomputable instance instDecidableAnticommute (p q : NQubitPauliGroupElement n) :
    Decidable (Anticommute p q) :=
  inferInstanceAs (Decidable (p * q = minusOne n * (q * p)))

/-- Anticommutation reduces to the mulOp phase differing by 2 (mod 4). -/
lemma anticommutes_iff_mulOp_phasePower (p q : NQubitPauliGroupElement n) :
  Anticommute p q ↔
  (mulOp p.operators q.operators).phasePower = (mulOp q.operators p.operators).phasePower + 2 := by
  constructor
  · intro h
    have h_phase : (p * q).phasePower = (minusOne n * (q * p)).phasePower :=
      congrArg (fun r : NQubitPauliGroupElement n => r.phasePower) h
    simp only [mul, mul_eq, minusOne_phasePower, minusOne_operators] at h_phase
    rw [mulOp_identity_left_phase] at h_phase
    simpa [add_assoc, add_comm, add_left_comm] using h_phase
  · intro h_mulOp_phase
    apply NQubitPauliGroupElement.ext (p * q) (minusOne n * (q * p))
    · simp only [mul, mul_eq, minusOne_phasePower, minusOne_operators, mulOp_identity_left_phase,
        zero_add, add_assoc, add_comm, add_left_comm, h_mulOp_phase]
    · ext i
      simp only [mul, mul_eq, minusOne_operators, mulOp_operators_at, mulOp_identity_left_op,
        PauliOperator.mulOp_operator_comm]

/-- Anticommutation only sees operator parts: elements with equal operator parts
anticommute with the same things. -/
lemma anticommute_congr_left {p q r : NQubitPauliGroupElement n} (h : p.operators = q.operators) :
    Anticommute p r ↔ Anticommute q r := by
  rw [anticommutes_iff_mulOp_phasePower, anticommutes_iff_mulOp_phasePower, h]

/-- When two Pauli elements anticommute, their product's matrix is -1 times the
reversed product. -/
lemma Anticommute.toMatrix_neg (p q : NQubitPauliGroupElement n) (h : Anticommute p q) :
    (p * q).toMatrix = (-1 : ℂ) • (q * p).toMatrix := by
  unfold Anticommute at h
  rw [h, toMatrix_mul, minusOne_toMatrix, Matrix.smul_mul, Matrix.one_mul, toMatrix_mul]

/-- When two Pauli elements anticommute, the matrix product satisfies s * g = -1
• (g * s). -/
lemma Anticommute.toMatrix_mul_neg (p q : NQubitPauliGroupElement n) (h : Anticommute p q) :
    p.toMatrix * q.toMatrix = (-1 : ℂ) • (q.toMatrix * p.toMatrix) := by
  rw [← toMatrix_mul, ← toMatrix_mul, Anticommute.toMatrix_neg p q h]

/-- Two n-qubit Pauli group elements anticommute iff the number of qubit
positions where the corresponding single-qubit factors anticommute is odd. -/
lemma anticommutes_iff_odd_anticommutes (p q : NQubitPauliGroupElement n) :
  Anticommute p q ↔
    (by classical exact Odd ((Finset.univ.filter
      (anticommutesAt (n := n) p.operators q.operators)).card)) := by
  classical
  rw [anticommutes_iff_mulOp_phasePower]
  have htotal := mulOp_phasePower_eq_reverse_add_count p q
  constructor
  · intro h
    apply (nsmul_two_eq_two_iff_odd _).mp
    exact add_left_cancel (htotal.symm.trans h)
  · intro h
    have ht := (nsmul_two_eq_two_iff_odd _).mpr h
    simpa only [ht] using htotal

/-- Symmetry of anticommutation: if P anticommutes with Q, then Q anticommutes
with P. -/
lemma anticommute_symm (p q : NQubitPauliGroupElement n) :
    Anticommute p q → Anticommute q p := by
  unfold Anticommute
  intro h
  calc q * p = (minusOne n)⁻¹ * ((minusOne n) * (q * p)) := by rw [inv_mul_cancel_left]
      _ = (minusOne n)⁻¹ * (p * q) := by rw [← h]
      _ = (minusOne n) * (p * q) := by rw [minusOne_inv]

/-- Any two n-qubit Pauli group elements either commute or anticommute. -/
lemma commute_or_anticommute (p q : NQubitPauliGroupElement n) :
  p * q = q * p ∨ Anticommute p q := by
  classical
  set k := (Finset.univ.filter (anticommutesAt (n := n) p.operators q.operators)).card
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · left; exact (commutes_iff_even_anticommutes p q).mpr ⟨m, hm⟩
  · right; exact (anticommutes_iff_odd_anticommutes p q).mpr ⟨m, hm⟩

/-- Every element commutes with itself. -/
lemma commutes_refl (p : NQubitPauliGroupElement n) : p * p = p * p := rfl

/-- Symmetry of commutation: if p commutes with q, then q commutes with p. -/
lemma commutes_symm (p q : NQubitPauliGroupElement n) :
  (p * q = q * p) ↔ (q * p = p * q) := by
  constructor
  · intro h; symm; exact h
  · intro h; symm; exact h

/-- The identity element commutes with all elements. -/
lemma commutes_one_left (p : NQubitPauliGroupElement n) : 1 * p = p * 1 := by
  rw [one_mul, mul_one]

/-- All elements commute with the identity. -/
lemma commutes_one_right (p : NQubitPauliGroupElement n) : p * 1 = 1 * p := by
  rw [mul_one, one_mul]

/-- If one element is the identity, they commute. -/
lemma commutes_if_one_identity_left (p : NQubitPauliGroupElement n) :
  (1 : NQubitPauliGroupElement n) * p = p * (1 : NQubitPauliGroupElement n) :=
  commutes_one_left p

/-- If one element is the identity, they commute. -/
lemma commutes_if_one_identity_right (p : NQubitPauliGroupElement n) :
  p * (1 : NQubitPauliGroupElement n) = (1 : NQubitPauliGroupElement n) * p :=
  commutes_one_right p

/-- If p has operator part equal to the identity (phase-only element), then p
commutes with
    every q. -/
lemma commutes_of_operators_identity (p q : NQubitPauliGroupElement n)
    (h : p.operators = NQubitPauliOperator.identity n) : p * q = q * p := by
  simp only [mul_eq, mul]
  congr 1
  · rw [h, mulOp_identity_left_phase, mulOp_identity_right_phase]
    rw [add_comm p.phasePower q.phasePower]
  · rw [h, NQubitPauliGroupElement.mulOp_identity_left_op, ← NQubitPauliGroupElement.one_operators,
      NQubitPauliGroupElement.mulOp_identity_right_op]

end NQubitPauliGroupElement

end QuantumInformation
