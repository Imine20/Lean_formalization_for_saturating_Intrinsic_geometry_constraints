import IntrinsicCapacity.LogicalPauliCharacterization

/-!
# Scalar logical commutators force an actual logical Pauli

All operators act on the original physical Hilbert space and all code actions
are expressed by right multiplication by the actual signed projector.  The
first hierarchy level is proved by Pauli coefficient support, retaining the
full complex phase.  No encoding equivalence or hierarchy conclusion is an input.
-/

namespace CSSHilbert.LogicalPauliCharacterization

open CSSHilbert FractionalDimension CSSHilbert.OperatorSpread
open GenericStabilizer GenericStabilizer.CoherentPauliLift
open scoped BigOperators

noncomputable section
variable {n : ℕ} {C : BinaryStabilizer n}

private def scalarLine (A : Module.End ℂ (Hilbert n)) :
    Submodule ℂ (Module.End ℂ (Hilbert n)) :=
  LinearMap.range
    ({ toFun := fun c : ℂ => c • A
       map_add' := by intro c d; exact add_smul _ _ _
       map_smul' := by intro c d; exact mul_smul _ _ _ } :
      ℂ →ₗ[ℂ] Module.End ℂ (Hilbert n))

private theorem mem_scalarLine (A T : Module.End ℂ (Hilbert n)) :
    T ∈ scalarLine A ↔ ∃ c : ℂ, T = c • A := by
  change (∃ c : ℂ, c • A = T) ↔ _
  simp only [eq_comm]

/-- Congruent Pauli labels have the same actual code action up to their derived phase. -/
theorem pauli_action_scalar_of_sub_mem (L : CoherentPauliLift C) (p t : Pauli n)
    (h : t - p ∈ C.stabilizer) :
    ∃ c : ℂ, P t.1 t.2 * projector L = c • (P p.1 p.2 * projector L) := by
  obtain ⟨d, hd⟩ := stabilizer_sandwich_scalar L (t - p) h
  rw [centralizer_sandwich L (t - p) (C.stabilizer_le_centralizer h)] at hd
  let s : ℂ := sign (dot p.2 (t - p).1)
  have hmul : P p.1 p.2 * P (t - p).1 (t - p).2 = s • P t.1 t.2 := by
    change (P p.1 p.2).comp (P (t - p).1 (t - p).2) = _
    rw [P_mul]
    have hx : p.1 + (t - p).1 = t.1 := by change p.1 + (t.1 - p.1) = t.1; abel
    have hz : p.2 + (t - p).2 = t.2 := by change p.2 + (t.2 - p.2) = t.2; abel
    rw [hx, hz]
  have hs : s • (P t.1 t.2 * projector L) = d • (P p.1 p.2 * projector L) := by
    calc
      s • (P t.1 t.2 * projector L) =
          (P p.1 p.2 * P (t - p).1 (t - p).2) * projector L := by
            rw [hmul, smul_mul_assoc]
      _ = P p.1 p.2 * (P (t - p).1 (t - p).2 * projector L) := mul_assoc _ _ _
      _ = d • (P p.1 p.2 * projector L) := by rw [hd, mul_smul_comm]
  refine ⟨s * d, ?_⟩
  calc
    P t.1 t.2 * projector L = s • (s • (P t.1 t.2 * projector L)) := by
      simp only [smul_smul, s, sign_sq, one_smul]
    _ = s • (d • (P p.1 p.2 * projector L)) := congrArg (fun A => s • A) hs
    _ = (s * d) • (P p.1 p.2 * projector L) := smul_smul _ _ _

/-- A Pauli expansion lying in one stabilizer coset collapses to one Pauli on code. -/
theorem scalar_pauli_action_of_coefficient_support (L : CoherentPauliLift C)
    (T : Module.End ℂ (Hilbert n)) (p : Pauli n)
    (hT : T * projector L = T)
    (hsupport : ∀ t : Pauli n, coefficient t.1 t.2 T ≠ 0 → t - p ∈ C.stabilizer) :
    ∃ c : ℂ, T = c • (P p.1 p.2 * projector L) := by
  classical
  apply (mem_scalarLine _ _).mp
  rw [← hT, pauli_expansion T]
  simp only [Finset.sum_mul, smul_mul_assoc]
  apply Submodule.sum_mem
  intro a _
  apply Submodule.sum_mem
  intro b _
  by_cases hc : pauliCoeff T a b = 0
  · simp only [hc, zero_smul]
    exact Submodule.zero_mem _
  · apply Submodule.smul_mem
    apply (mem_scalarLine _ _).mpr
    exact pauli_action_scalar_of_sub_mem L p (a, b)
      (hsupport (a, b) (by simpa only [coefficient_apply] using hc))

/-- Every normalizer Pauli commutes with the actual signed code projector. -/
theorem pauli_projector_commute (L : CoherentPauliLift C) (p : Pauli n)
    (hp : p ∈ C.centralizer) :
    P p.1 p.2 * projector L = projector L * P p.1 p.2 := by
  classical
  rw [← average_eq_projector L]
  simp only [average, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  obtain ⟨k, hk⟩ := L.phased s
  rw [hk, mul_smul_comm, smul_mul_assoc,
    GenericStabilizer.P_commute_of_symplectic_zero p s.val (hp s.val s.property)]

/-- Any operator sandwiched into the code is fixed by stabilizer conjugation. -/
theorem stabilizer_conjugate_fixed (L : CoherentPauliLift C)
    (T : Module.End ℂ (Hilbert n)) (hleft : projector L * T = T)
    (hright : T * projector L = T) (s : Pauli n) (hs : s ∈ C.stabilizer) :
    conjugate (pauliUnit s.1 s.2) T = T := by
  let ss : C.stabilizer := ⟨s, hs⟩
  have hprojop : projector L * L.op ss = projector L := by
    simpa only [star_mul, projector_self, op_self] using
      congrArg star (op_mul_projector L ss)
  have hST : L.op ss * T = T := by
    calc
      L.op ss * T = L.op ss * (projector L * T) := by rw [hleft]
      _ = (L.op ss * projector L) * T := (mul_assoc _ _ _).symm
      _ = T := by rw [op_mul_projector, hleft]
  have hTS : T * L.op ss = T := by
    calc
      T * L.op ss = (T * projector L) * L.op ss := by rw [hright]
      _ = T * (projector L * L.op ss) := mul_assoc _ _ _
      _ = T := by rw [hprojop, hright]
  have hcomm := hST.trans hTS.symm
  obtain ⟨k, hk⟩ := L.phased ss
  rw [hk, smul_mul_assoc, mul_smul_comm] at hcomm
  have hcancel := congrArg (fun A : Module.End ℂ (Hilbert n) => (phase k)⁻¹ • A) hcomm
  have hP : (pauliUnit s.1 s.2 : Module.End ℂ (Hilbert n)) * T =
      T * (pauliUnit s.1 s.2 : Module.End ℂ (Hilbert n)) := by
    simpa only [ss, pauliUnit, smul_smul, inv_mul_cancel₀ (phase_ne_zero k), one_smul] using hcancel
  simp only [conjugate, hP, mul_assoc, Units.mul_inv, mul_one]

/-- Concrete common eigenoperators on code are scalar normalizer Paulis on code. -/
theorem common_eigenoperator_pauli_action (L : CoherentPauliLift C)
    (T : Module.End ℂ (Hilbert n)) (hT : T ≠ 0)
    (hleft : projector L * T = T) (hright : T * projector L = T)
    (heigen : ∀ q ∈ C.centralizer, ∃ z : ℂ,
      conjugate (pauliUnit q.1 q.2) T = z • T) :
    ∃ p ∈ C.centralizer, ∃ c : ℂ, c ≠ 0 ∧ T = c • (P p.1 p.2 * projector L) := by
  obtain ⟨a, b, hab⟩ := exists_coefficient_ne_zero T hT
  let p : Pauli n := (a, b)
  have hp : p ∈ C.centralizer := coefficient_mem_centralizer C T p
    (stabilizer_conjugate_fixed L T hleft hright) hab
  obtain ⟨c, hc⟩ := scalar_pauli_action_of_coefficient_support L T p hright
    (coefficient_support_coset C T p heigen hab)
  refine ⟨p, hp, c, ?_, hc⟩
  intro hc0
  apply hT
  simpa only [hc0, zero_smul] using hc

/-- Actual preservation of the signed physical code subspace. -/
def PreservesCode (L : CoherentPauliLift C) (U : OperatorUnits n) : Prop :=
  ∀ f : Hilbert n, f ∈ codeSpace L → (U : Module.End ℂ (Hilbert n)) f ∈ codeSpace L

/-- In finite dimension, preservation by an invertible operator also gives inverse preservation. -/
theorem preservesCode_inv (L : CoherentPauliLift C) (U : OperatorUnits n)
    (hU : PreservesCode L U) : PreservesCode L U⁻¹ := by
  let f : codeSpace L →ₗ[ℂ] codeSpace L :=
    { toFun := fun v => ⟨(U : Module.End ℂ (Hilbert n)) v, hU v v.property⟩
      map_add' := by intro v w; apply Subtype.ext; exact map_add _ _ _
      map_smul' := by intro c v; apply Subtype.ext; exact map_smul _ _ _ }
  have hinj : Function.Injective f := by
    intro v w h
    apply Subtype.ext
    have hh := congrArg (fun z : codeSpace L => (↑U⁻¹ : Module.End ℂ (Hilbert n)) z) h
    change ((↑U⁻¹ : Module.End ℂ (Hilbert n)) * (U : Module.End ℂ (Hilbert n))) v =
      ((↑U⁻¹ : Module.End ℂ (Hilbert n)) * (U : Module.End ℂ (Hilbert n))) w at hh
    simpa only [Units.inv_mul, Module.End.one_apply] using hh
  have hsurj : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj
  intro v hv
  obtain ⟨w, hw⟩ := hsurj ⟨v, hv⟩
  have hval : (U : Module.End ℂ (Hilbert n)) w = v := congrArg Subtype.val hw
  have hinv : (↑U⁻¹ : Module.End ℂ (Hilbert n)) v = w := by
    rw [← hval]
    change ((↑U⁻¹ : Module.End ℂ (Hilbert n)) * (U : Module.End ℂ (Hilbert n))) w = w
    simp only [Units.inv_mul, Module.End.one_apply]
  rw [hinv]
  exact w.property

/-- A scalar physical commutator on code is an exact conjugation eigenvalue
for the inverse operation restricted by the actual projector. -/
theorem scalar_commutator_eigen_inverse (L : CoherentPauliLift C)
    (U : OperatorUnits n) (q : Pauli n) (hq : q ∈ C.centralizer) (z : ℂ)
    (hcomm : (groupCommutator U (pauliUnit q.1 q.2) : Module.End ℂ (Hilbert n)) *
      projector L = z • projector L) :
    conjugate (pauliUnit q.1 q.2)
      ((↑U⁻¹ : Module.End ℂ (Hilbert n)) * projector L) =
      z • ((↑U⁻¹ : Module.End ℂ (Hilbert n)) * projector L) := by
  have hp : (pauliUnit q.1 q.2 : Module.End ℂ (Hilbert n)) * projector L =
      projector L * (pauliUnit q.1 q.2 : Module.End ℂ (Hilbert n)) :=
    pauli_projector_commute L q hq
  have hinv := congrArg (fun A : Module.End ℂ (Hilbert n) =>
    (↑(pauliUnit q.1 q.2)⁻¹ : Module.End ℂ (Hilbert n)) * A *
      (↑(pauliUnit q.1 q.2)⁻¹ : Module.End ℂ (Hilbert n))) hp
  have hpi : (↑(pauliUnit q.1 q.2)⁻¹ : Module.End ℂ (Hilbert n)) * projector L =
      projector L * (↑(pauliUnit q.1 q.2)⁻¹ : Module.End ℂ (Hilbert n)) := by
    simpa [mul_assoc] using hinv.symm
  have he := congrArg (fun A : Module.End ℂ (Hilbert n) =>
    (↑U⁻¹ : Module.End ℂ (Hilbert n)) * A) hcomm
  calc
    conjugate (pauliUnit q.1 q.2) ((↑U⁻¹ : Module.End ℂ (Hilbert n)) * projector L) =
        (pauliUnit q.1 q.2 : Module.End ℂ (Hilbert n)) *
          (↑U⁻¹ : Module.End ℂ (Hilbert n)) *
          (projector L * (↑(pauliUnit q.1 q.2)⁻¹ : Module.End ℂ (Hilbert n))) := by
            simp only [conjugate, mul_assoc]
    _ = (pauliUnit q.1 q.2 : Module.End ℂ (Hilbert n)) *
          (↑U⁻¹ : Module.End ℂ (Hilbert n)) *
          ((↑(pauliUnit q.1 q.2)⁻¹ : Module.End ℂ (Hilbert n)) * projector L) := by rw [← hpi]
    _ = z • ((↑U⁻¹ : Module.End ℂ (Hilbert n)) * projector L) := by
      simpa [groupCommutator, mul_assoc, mul_smul_comm] using he

/-- First-level logical characterization for actual code-preserving invertible operators. -/
theorem scalar_commutators_imp_pauli_action (L : CoherentPauliLift C)
    (U : OperatorUnits n) (hU : PreservesCode L U)
    (hcomm : ∀ q ∈ C.centralizer, ∃ z : ℂ,
      (groupCommutator U (pauliUnit q.1 q.2) : Module.End ℂ (Hilbert n)) *
        projector L = z • projector L) :
    ∃ p ∈ C.centralizer, ∃ z : ℂ, z ≠ 0 ∧
      (U : Module.End ℂ (Hilbert n)) * projector L = z • (P p.1 p.2 * projector L) := by
  have hUinv := preservesCode_inv L U hU
  let T : Module.End ℂ (Hilbert n) := (↑U⁻¹ : Module.End ℂ (Hilbert n)) * projector L
  have hT : T ≠ 0 := by
    intro h
    have hh := congrArg (fun A : Module.End ℂ (Hilbert n) => (U : Module.End ℂ (Hilbert n)) * A) h
    apply projector_ne_zero L
    simpa [T, mul_assoc] using hh
  have hleft : projector L * T = T := by
    apply LinearMap.ext
    intro v
    exact projector_on_code L ⟨_, hUinv _ (projector_mem L v)⟩
  have hright : T * projector L = T := by simp only [T, mul_assoc, projector_sq]
  have heigen : ∀ q ∈ C.centralizer, ∃ z : ℂ,
      conjugate (pauliUnit q.1 q.2) T = z • T := by
    intro q hq
    obtain ⟨z, hz⟩ := hcomm q hq
    exact ⟨z, scalar_commutator_eigen_inverse L U q hq z hz⟩
  obtain ⟨p, hp, c, hc0, hc⟩ := common_eigenoperator_pauli_action L T hT hleft hright heigen
  let s : ℂ := sign (dot p.2 p.1)
  have hsquare : P p.1 p.2 * P p.1 p.2 = s • (1 : Module.End ℂ (Hilbert n)) := by
    change (P p.1 p.2).comp (P p.1 p.2) = _
    rw [P_mul, bits_add_self, bits_add_self]
    simp only [P, X_zero, Z_zero, LinearMap.id_comp, Module.End.one_eq_id]
    rfl
  have hbase : projector L = c •
      ((U : Module.End ℂ (Hilbert n)) * P p.1 p.2 * projector L) := by
    have hh := congrArg (fun A : Module.End ℂ (Hilbert n) => (U : Module.End ℂ (Hilbert n)) * A) hc
    simpa [T, mul_assoc, mul_smul_comm] using hh
  have hP := pauli_projector_commute L p hp
  have hresult : P p.1 p.2 * projector L = (c * s) •
      ((U : Module.End ℂ (Hilbert n)) * projector L) := by
    calc
      P p.1 p.2 * projector L = projector L * P p.1 p.2 := hP
      _ = (c • ((U : Module.End ℂ (Hilbert n)) * P p.1 p.2 * projector L)) * P p.1 p.2 :=
        congrArg (fun A : Module.End ℂ (Hilbert n) => A * P p.1 p.2) hbase
      _ = (c * s) • ((U : Module.End ℂ (Hilbert n)) * projector L) := by
        rw [smul_mul_assoc]
        have haux : ((U : Module.End ℂ (Hilbert n)) * P p.1 p.2 * projector L) * P p.1 p.2 =
            s • ((U : Module.End ℂ (Hilbert n)) * projector L) := by
          calc
            _ = (U : Module.End ℂ (Hilbert n)) * (P p.1 p.2 * (projector L * P p.1 p.2)) := by
              simp only [mul_assoc]
            _ = (U : Module.End ℂ (Hilbert n)) * ((P p.1 p.2 * P p.1 p.2) * projector L) := by
              rw [← hP, mul_assoc]
            _ = s • ((U : Module.End ℂ (Hilbert n)) * projector L) := by
              rw [hsquare, smul_mul_assoc, one_mul, mul_smul_comm]
        rw [haux, smul_smul]
  have hcs : c * s ≠ 0 := mul_ne_zero hc0 (sign_ne_zero _)
  refine ⟨p, hp, (c * s)⁻¹, inv_ne_zero hcs, ?_⟩
  calc
    (U : Module.End ℂ (Hilbert n)) * projector L =
        (c * s)⁻¹ • ((c * s) • ((U : Module.End ℂ (Hilbert n)) * projector L)) := by
          rw [smul_smul, inv_mul_cancel₀ hcs, one_smul]
    _ = (c * s)⁻¹ • (P p.1 p.2 * projector L) := congrArg (fun A => (c * s)⁻¹ • A) hresult.symm

/-- For actual physical unitaries the retained scalar is a genuine global phase.
Here invertibility is carried by `OperatorUnits`, and `hunitary` is the usual
norm-preservation property of that actual physical operator. -/
theorem scalar_commutators_imp_phase_pauli_action (L : CoherentPauliLift C)
    (U : OperatorUnits n) (hU : PreservesCode L U)
    (hunitary : ∀ v : Hilbert n, ‖(U : Module.End ℂ (Hilbert n)) v‖ = ‖v‖)
    (hcomm : ∀ q ∈ C.centralizer, ∃ z : ℂ,
      (groupCommutator U (pauliUnit q.1 q.2) : Module.End ℂ (Hilbert n)) *
        projector L = z • projector L) :
    ∃ p ∈ C.centralizer, ∃ z : ℂ, ‖z‖ = 1 ∧
      (U : Module.End ℂ (Hilbert n)) * projector L = z • (P p.1 p.2 * projector L) := by
  obtain ⟨p, hp, z, hz0, hz⟩ := scalar_commutators_imp_pauli_action L U hU hcomm
  refine ⟨p, hp, z, ?_, hz⟩
  obtain ⟨v, hv⟩ : ∃ v : Hilbert n, projector L v ≠ 0 := by
    by_contra h
    apply projector_ne_zero L
    apply LinearMap.ext
    intro v
    exact not_not.mp ((not_exists.mp h) v)
  have he := congrArg norm (LinearMap.congr_fun hz v)
  change ‖(U : Module.End ℂ (Hilbert n)) (projector L v)‖ =
    ‖z • P p.1 p.2 (projector L v)‖ at he
  rw [hunitary, norm_smul] at he
  have hnorm : ‖P p.1 p.2 (projector L v)‖ = ‖projector L v‖ :=
    (LinearMap.isometryOfInner (P p.1 p.2) (P_inner p.1 p.2)).norm_map _
  rw [hnorm] at he
  apply mul_right_cancel₀ (norm_ne_zero_iff.mpr hv)
  simpa only [one_mul] using he.symm

end
end CSSHilbert.LogicalPauliCharacterization
