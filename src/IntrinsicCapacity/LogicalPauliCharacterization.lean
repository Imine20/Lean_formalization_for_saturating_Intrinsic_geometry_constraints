import IntrinsicCapacity.OperatorSpread

/-!
# Concrete Pauli coefficients for the logical first hierarchy level

The coefficient functionals below are computed on the existing physical
Hilbert space.  Their covariance, and the resulting stabilizer-coset support
of a common conjugation eigenoperator, are proved from the literal Pauli
expansion.  No logical Pauli characterization is supplied as an assumption.
-/

namespace CSSHilbert.LogicalPauliCharacterization

open CSSHilbert FractionalDimension CSSHilbert.OperatorSpread
open scoped BigOperators

noncomputable section
variable {n : ℕ}

/-- A matrix entry as a complex-linear functional on actual operators. -/
def entryLinear (x y : Bits n) : Module.End ℂ (Hilbert n) →ₗ[ℂ] ℂ where
  toFun T := entry T x y
  map_add' T V := by simp [entry, LinearMap.add_apply, PiLp.add_apply]
  map_smul' c T := by simp [entry, LinearMap.smul_apply, PiLp.smul_apply]

/-- The existing Fourier Pauli coefficient, packaged as a linear functional. -/
def coefficient (a b : Bits n) : Module.End ℂ (Hilbert n) →ₗ[ℂ] ℂ :=
  (Fintype.card (Bits n) : ℂ)⁻¹ •
    ∑ y : Bits n, sign (dot b y) • entryLinear (y + a) y

@[simp] theorem coefficient_apply (a b : Bits n) (T : Module.End ℂ (Hilbert n)) :
    coefficient a b T = pauliCoeff T a b := by
  simp [coefficient, entryLinear, pauliCoeff, smul_eq_mul]
  rfl

/-- Exact entries of the literal mixed-XZ section. -/
theorem entry_pauli (a b x y : Bits n) :
    entry (P a b) x y = if x = y + a then sign (dot b y) else 0 := by
  classical
  have he : x + a = y ↔ x = y + a := by
    constructor
    · intro h
      calc
        x = (x + a) + a := by simp [add_assoc]
        _ = y + a := congrArg (fun z => z + a) h
    · intro h
      rw [h, add_assoc, bits_add_self, add_zero]
  by_cases h : x = y + a
  · subst x
    simp [entry, P_apply, ket_apply, add_assoc]
  · have h' : x + a ≠ y := fun hx => h (he.mp hx)
    simp [entry, P_apply, ket_apply, h, h']

/-- The concrete coefficient functionals distinguish every physical Pauli. -/
theorem coefficient_pauli (a b c d : Bits n) :
    coefficient a b (P c d) = if c = a ∧ d = b then 1 else 0 := by
  classical
  rw [coefficient_apply]
  by_cases hac : c = a
  · subst c
    have he : b + d = 0 ↔ d = b := by
      constructor
      · intro h
        have hh := congrArg (fun z => b + z) h
        simpa only [← add_assoc, bits_add_self, zero_add, add_zero] using hh
      · intro h
        subst d
        exact bits_add_self b
    have hsum : (∑ y : Bits n, sign (dot b y) * sign (dot d y)) =
        if d = b then (Fintype.card (Bits n) : ℂ) else 0 := by
      simp_rw [← sign_add, ← dot_add_left]
      simpa only [dot_comm, he] using (character_sum (b + d))
    simp only [pauliCoeff, entry_pauli, ite_true, true_and]
    rw [hsum]
    by_cases hbd : d = b <;> simp [hbd, card_bits_ne_zero]
  · have hne (y : Bits n) : y + a ≠ y + c := by
      intro h
      exact hac (add_left_cancel h).symm
    simp [pauliCoeff, entry_pauli, hne, hac]

/-- A nonzero actual operator has a nonzero concrete Pauli coefficient. -/
theorem exists_coefficient_ne_zero (T : Module.End ℂ (Hilbert n)) (hT : T ≠ 0) :
    ∃ a b : Bits n, coefficient a b T ≠ 0 := by
  classical
  by_contra h
  have hall : ∀ a b : Bits n, coefficient a b T = 0 := by
    simpa only [not_exists, not_not] using h
  apply hT
  calc
    T = ∑ a : Bits n, ∑ b : Bits n, pauliCoeff T a b • P a b := pauli_expansion T
    _ = 0 := by
      simp_rw [← coefficient_apply, hall, zero_smul]
      simp

/-- The exact sign, including the anticommuting case, of physical Pauli conjugation. -/
theorem conjugate_pauli_sign (q p : Pauli n) :
    conjugate (pauliUnit q.1 q.2) (P p.1 p.2) =
      sign (symplectic q p) • P p.1 p.2 := by
  by_cases hs : symplectic q p = 0
  · have h : (pauliUnit q.1 q.2 : Module.End ℂ (Hilbert n)) * P p.1 p.2 =
        P p.1 p.2 * (pauliUnit q.1 q.2 : Module.End ℂ (Hilbert n)) :=
      GenericStabilizer.P_commute_of_symplectic_zero q p hs
    simp only [conjugate, h, mul_assoc, Units.mul_inv, mul_one, sign, hs,
      ite_true, one_smul]
  · have h : (pauliUnit q.1 q.2 : Module.End ℂ (Hilbert n)) * P p.1 p.2 =
        -(P p.1 p.2 * (pauliUnit q.1 q.2 : Module.End ℂ (Hilbert n))) :=
      GenericStabilizer.P_anticommute_of_symplectic_ne_zero q p hs
    simp only [conjugate, h, neg_mul, mul_assoc, Units.mul_inv, mul_one, sign, hs,
      ite_false, neg_smul, one_smul]

/-- Conjugating an arbitrary physical operator multiplies its `p` coefficient
by exactly the binary symplectic commutation character. -/
theorem coefficient_conjugate_pauli (q p : Pauli n) (T : Module.End ℂ (Hilbert n)) :
    coefficient p.1 p.2 (conjugate (pauliUnit q.1 q.2) T) =
      sign (symplectic q p) * coefficient p.1 p.2 T := by
  classical
  change coefficient p.1 p.2 (conjugationLinear (pauliUnit q.1 q.2) T) = _
  conv_lhs => rw [pauli_expansion T]
  have hconj (a b : Bits n) :
      conjugationLinear (pauliUnit q.1 q.2) (P a b) =
        sign (symplectic q (a, b)) • P a b := conjugate_pauli_sign q (a, b)
  simp only [map_sum, map_smul, hconj, coefficient_pauli, smul_eq_mul]
  simp [mul_ite, ite_and, mul_comm]

/-- Any nonzero coefficient determines a Pauli-conjugation eigenvalue exactly. -/
theorem eigenvalue_eq_sign (q p : Pauli n) (T : Module.End ℂ (Hilbert n)) (z : ℂ)
    (heigen : conjugate (pauliUnit q.1 q.2) T = z • T)
    (hp : coefficient p.1 p.2 T ≠ 0) : z = sign (symplectic q p) := by
  have he := congrArg (coefficient p.1 p.2) heigen
  rw [coefficient_conjugate_pauli, map_smul] at he
  change sign (symplectic q p) * coefficient p.1 p.2 T =
    z * coefficient p.1 p.2 T at he
  exact (mul_right_cancel₀ hp he).symm

/-- Stabilizer-invariant operators only have centralizer Pauli coefficients. -/
theorem coefficient_mem_centralizer (C : BinaryStabilizer n)
    (T : Module.End ℂ (Hilbert n)) (p : Pauli n)
    (hfixed : ∀ s ∈ C.stabilizer, conjugate (pauliUnit s.1 s.2) T = T)
    (hp : coefficient p.1 p.2 T ≠ 0) : p ∈ C.centralizer := by
  intro s hs
  have he : (1 : ℂ) = sign (symplectic s p) :=
    eigenvalue_eq_sign s p T 1 (by simpa only [one_smul] using hfixed s hs) hp
  have hz : symplectic s p = 0 := sign_injective (by simpa using he.symm)
  exact (symplectic_eq_zero_comm s p).mp hz

/-- All nonzero Pauli coefficients of a common normalizer-conjugation
eigenoperator lie in one coset of the actual binary stabilizer space. -/
theorem coefficient_support_coset (C : BinaryStabilizer n)
    (T : Module.End ℂ (Hilbert n)) (p : Pauli n)
    (heigen : ∀ q ∈ C.centralizer, ∃ z : ℂ,
      conjugate (pauliUnit q.1 q.2) T = z • T)
    (hp : coefficient p.1 p.2 T ≠ 0) (t : Pauli n)
    (ht : coefficient t.1 t.2 T ≠ 0) : t - p ∈ C.stabilizer := by
  rw [← C.orthogonal_centralizer, mem_symplecticOrthogonal]
  intro q hq
  obtain ⟨z, hz⟩ := heigen q hq
  have hsign : sign (symplectic q t) = sign (symplectic q p) :=
    (eigenvalue_eq_sign q t T z hz ht).symm.trans (eigenvalue_eq_sign q p T z hz hp)
  have hs : symplectic q t = symplectic q p := sign_injective hsign
  apply (symplectic_eq_zero_comm q (t - p)).mp
  change (symplecticBilin n q) (t - p) = 0
  rw [map_sub, symplecticBilin_apply, symplecticBilin_apply, hs, sub_self]

end
end CSSHilbert.LogicalPauliCharacterization
