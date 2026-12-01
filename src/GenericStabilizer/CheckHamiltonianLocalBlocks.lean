import GenericStabilizer.CheckHamiltonianSyndromeBlocks

/-!
# Actual partial-check projections and local syndrome commutators

For a chosen set J of listed checks, the local vacuum projector is the product
of their positive projections. An operator whose actual syndrome u is contained
in J creates exactly |u| violations when applied to that local vacuum. These
are finite operator identities, before any perturbative norm estimate.
-/
namespace GenericStabilizer.CoherentPauliLift
open CSSHilbert FractionalDimension
open scoped BigOperators Classical IsMulCommutative
noncomputable section
variable {n : ℕ} {C : BinaryStabilizer n}
variable (L : CoherentPauliLift C) (G : GeneratingPresentation C)

def localCheckProjectorA (J : Finset (Fin G.generatorCount)) : checkAlgebra L G :=
  ∏ j ∈ J, (1 - checkPenaltyA L G j)

def localCheckProjector (J : Finset (Fin G.generatorCount)) : Module.End ℂ (Hilbert n) :=
  (localCheckProjectorA L G J).val

@[simp] theorem localCheckProjector_sq (J : Finset (Fin G.generatorCount)) :
    localCheckProjector L G J * localCheckProjector L G J = localCheckProjector L G J := by
  have h : localCheckProjectorA L G J * localCheckProjectorA L G J = localCheckProjectorA L G J := by
    unfold localCheckProjectorA
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun j _ => positivePenaltyA_sq L G j)
  exact congrArg Subtype.val h

@[simp] theorem localCheckProjector_self (J : Finset (Fin G.generatorCount)) :
    star (localCheckProjector L G J) = localCheckProjector L G J := by
  classical
  induction J using Finset.induction_on with
  | empty => simp [localCheckProjector, localCheckProjectorA]
  | @insert j J hj ih =>
    have he : localCheckProjector L G (insert j J) =
        (1 - checkPenalty L (checkLabel G j)) * localCheckProjector L G J := by
      unfold localCheckProjector localCheckProjectorA
      rw [Finset.prod_insert hj]
      rfl
    rw [he, star_mul, ih]
    simp only [star_sub, star_one, checkPenalty_self]
    exact congrArg Subtype.val (mul_comm (localCheckProjectorA L G J) (1 - checkPenaltyA L G j))

theorem checkPenalty_commute_localCheckProjector (J : Finset (Fin G.generatorCount))
    (j : Fin G.generatorCount) :
    checkPenalty L (checkLabel G j) * localCheckProjector L G J =
      localCheckProjector L G J * checkPenalty L (checkLabel G j) :=
  congrArg Subtype.val (mul_comm (checkPenaltyA L G j) (localCheckProjectorA L G J))

/-- Every included check has zero penalty on the local vacuum. -/
theorem checkPenalty_mul_localCheckProjector (J : Finset (Fin G.generatorCount))
    (j : Fin G.generatorCount) (hj : j ∈ J) :
    checkPenalty L (checkLabel G j) * localCheckProjector L G J = 0 := by
  have h : checkPenaltyA L G j * localCheckProjectorA L G J = 0 := by
    unfold localCheckProjectorA
    rw [← Finset.mul_prod_erase J (fun i => 1 - checkPenaltyA L G i) hj,
      ← mul_assoc, checkPenaltyA_mul_positive, zero_mul]
  exact congrArg Subtype.val h

theorem localCheckProjector_mul_checkPenalty (J : Finset (Fin G.generatorCount))
    (j : Fin G.generatorCount) (hj : j ∈ J) :
    localCheckProjector L G J * checkPenalty L (checkLabel G j) = 0 := by
  rw [← checkPenalty_commute_localCheckProjector, checkPenalty_mul_localCheckProjector L G J j hj]

/-- Actual signed-check commutation determines the precise penalty relation. -/
theorem penalty_mul_of_hasCheckSyndrome (u : Finset (Fin G.generatorCount))
    (V : Module.End ℂ (Hilbert n)) (hV : HasCheckSyndrome L G u V)
    (j : Fin G.generatorCount) :
    checkPenalty L (checkLabel G j) * V =
      if j ∈ u then V * (1 - checkPenalty L (checkLabel G j))
      else V * checkPenalty L (checkLabel G j) := by
  have h := hV j
  by_cases hj : j ∈ u
  · rw [ite_eq_left hj]
    rw [checkSign, ite_eq_left hj, neg_one_smul] at h
    simp only [checkPenalty, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one]
    rw [h]
    module
  · rw [ite_eq_right hj]
    rw [checkSign, ite_eq_right hj, one_smul] at h
    simp only [checkPenalty, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one]
    rw [h]

/-- An operator with syndrome contained in J creates each marked penalty on
V P_J, while all unmarked penalties commute through V P_J. -/
theorem penalty_commutator_local_vacuum (J u : Finset (Fin G.generatorCount))
    (hu : u ⊆ J) (V : Module.End ℂ (Hilbert n)) (hV : HasCheckSyndrome L G u V)
    (j : Fin G.generatorCount) :
    checkPenalty L (checkLabel G j) * (V * localCheckProjector L G J) -
      (V * localCheckProjector L G J) * checkPenalty L (checkLabel G j) =
      if j ∈ u then V * localCheckProjector L G J else 0 := by
  have h := penalty_mul_of_hasCheckSyndrome L G u V hV j
  by_cases hj : j ∈ u
  · rw [ite_eq_left hj] at h ⊢
    have hleft := checkPenalty_mul_localCheckProjector L G J j (hu hj)
    have hright := localCheckProjector_mul_checkPenalty L G J j (hu hj)
    rw [← mul_assoc (checkPenalty L (checkLabel G j)) V, h]
    simp only [mul_assoc, sub_mul, one_mul, hleft, hright, sub_zero, mul_zero]
  · rw [ite_eq_right hj] at h ⊢
    rw [← mul_assoc (checkPenalty L (checkLabel G j)) V, h, mul_assoc V,
      checkPenalty_commute_localCheckProjector, ← mul_assoc V, sub_self]

/-- The actual H0 commutator on a local vacuum has exactly the syndrome energy. -/
theorem hamiltonian_commutator_local_vacuum (J u : Finset (Fin G.generatorCount))
    (hu : u ⊆ J) (V : Module.End ℂ (Hilbert n)) (hV : HasCheckSyndrome L G u V) :
    checkHamiltonian L G * (V * localCheckProjector L G J) -
      (V * localCheckProjector L G J) * checkHamiltonian L G =
      (u.card : ℂ) • (V * localCheckProjector L G J) := by
  rw [checkHamiltonian, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp only [penalty_commutator_local_vacuum L G J u hu V hV]
  simpa only [Nat.cast_smul_eq_nsmul] using
    (show (∑ j : Fin G.generatorCount, if j ∈ u then V * localCheckProjector L G J else 0) =
      u.card • (V * localCheckProjector L G J) by simp)

/-- A nonempty syndrome cannot remain in the all-positive local sector. -/
theorem local_vacuum_sandwich_zero (J u : Finset (Fin G.generatorCount))
    (hu : u ⊆ J) (hne : u.Nonempty)
    (V : Module.End ℂ (Hilbert n)) (hV : HasCheckSyndrome L G u V) :
    localCheckProjector L G J * V * localCheckProjector L G J = 0 := by
  obtain ⟨j, hj⟩ := hne
  have h := penalty_commutator_local_vacuum L G J u hu V hV j
  have hr := localCheckProjector_mul_checkPenalty L G J j (hu hj)
  rw [ite_eq_left hj, mul_assoc V, hr, mul_zero, sub_zero] at h
  have he := congrArg (fun A => localCheckProjector L G J * A) h
  rw [← mul_assoc (localCheckProjector L G J) (checkPenalty L (checkLabel G j)),
    hr, zero_mul] at he
  simpa only [mul_assoc] using he.symm

/-- An empty-syndrome operator commutes with every local check projector. -/
theorem empty_syndrome_commute_localCheckProjector (J : Finset (Fin G.generatorCount))
    (V : Module.End ℂ (Hilbert n)) (hV : HasCheckSyndrome L G ∅ V) :
    V * localCheckProjector L G J = localCheckProjector L G J * V := by
  apply Algebra.commute_of_mem_adjoin_of_forall_mem_commute
    (R := ℂ) (localCheckProjectorA L G J).property
  rintro _ ⟨j, rfl⟩
  have h := penalty_mul_of_hasCheckSyndrome L G ∅ V hV j
  change V * checkPenalty L (checkLabel G j) = checkPenalty L (checkLabel G j) * V
  simpa only [Finset.notMem_empty, ↓reduceIte] using h.symm

end
end GenericStabilizer.CoherentPauliLift
