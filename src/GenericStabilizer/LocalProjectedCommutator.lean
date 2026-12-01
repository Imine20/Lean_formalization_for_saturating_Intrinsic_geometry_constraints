import GenericStabilizer.LocalSyndromeCommutant
import GenericStabilizer.CheckHamiltonianSWLocalSupport

/-!
# Actual vanishing of projected commutators away from a check syndrome

The proof separates the exact syndrome of the locally block-diagonal term.
A nonempty syndrome annihilates its own local vacuum; an empty syndrome is
handled by its actual locally generated Pauli expansion.  In particular no
unproved inference from a larger vacuum projector to a smaller one is used.
-/
namespace GenericStabilizer.LocalProjectedCommutator
open CSSHilbert FractionalDimension
open CoherentPauliLift CoherentPauliLift.LocalSupport CheckGeneration
open LocalSyndromeCommutant
open scoped BigOperators Classical IsMulCommutative
noncomputable section
variable {n : ℕ} {C : BinaryStabilizer n}
variable (K : CoherentPauliLift C) (G : GeneratingPresentation C)

/-- Adding more original checks gives a genuine subprojection. -/
theorem localProjector_mul_of_subset (I J : Finset (Fin G.generatorCount)) (hIJ : I ⊆ J) :
    localCheckProjector K G I * localCheckProjector K G J = localCheckProjector K G J := by
  revert hIJ
  induction I using Finset.induction_on with
  | empty =>
    intro hIJ
    simp [localCheckProjector, localCheckProjectorA]
  | @insert i I hi ih =>
    intro hIJ
    have he : localCheckProjector K G (insert i I) =
        (1 - checkPenalty K (checkLabel G i)) * localCheckProjector K G I := by
      unfold localCheckProjector localCheckProjectorA
      rw [Finset.prod_insert hi]
      rfl
    rw [he, mul_assoc, ih (fun j hj => hIJ (Finset.mem_insert_of_mem hj)),
      sub_mul, one_mul, checkPenalty_mul_localCheckProjector K G J i
        (hIJ (Finset.mem_insert_self _ _)), sub_zero]

/-- A definite syndrome avoiding j implies actual commutation with the listed check. -/
theorem commute_check_of_syndrome_avoids (u : Finset (Fin G.generatorCount))
    (A : Module.End ℂ (Hilbert n)) (hA : HasCheckSyndrome K G u A)
    (j : Fin G.generatorCount) (hj : j ∉ u) : Commute A (K.op (checkLabel G j)) := by
  change A * K.op (checkLabel G j) = K.op (checkLabel G j) * A
  symm
  simpa only [checkSign, if_neg hj, one_smul] using hA j

/-- The same syndrome avoidance commutes with an entire actual local vacuum. -/
theorem commute_localProjector_of_syndrome_avoids
    (J u : Finset (Fin G.generatorCount)) (hJu : Disjoint J u)
    (A : Module.End ℂ (Hilbert n)) (hA : HasCheckSyndrome K G u A) :
    Commute A (localCheckProjector K G J) := by
  revert hJu
  induction J using Finset.induction_on with
  | empty =>
    intro hJu
    simp [localCheckProjector, localCheckProjectorA, Commute]
  | @insert j J hj ih =>
    intro hJu
    have hjnot : j ∉ u := fun hju =>
      Finset.disjoint_left.mp hJu (Finset.mem_insert_self _ _) hju
    have hrest : Disjoint J u := hJu.mono_left (Finset.subset_insert _ _)
    have hQ : Commute A (1 - checkPenalty K (checkLabel G j)) := by
      have hc := penalty_mul_of_hasCheckSyndrome K G u A hA j
      rw [if_neg hjnot] at hc
      change A * (1 - checkPenalty K (checkLabel G j)) =
        (1 - checkPenalty K (checkLabel G j)) * A
      rw [mul_sub, sub_mul, mul_one, one_mul, hc]
    have he : localCheckProjector K G (insert j J) =
        (1 - checkPenalty K (checkLabel G j)) * localCheckProjector K G J := by
      unfold localCheckProjector localCheckProjectorA
      rw [Finset.prod_insert hj]
      rfl
    rw [he]
    exact hQ.mul_right (ih hrest)

/-- A nonempty syndrome plus local block diagonality annihilates the local vacuum. -/
theorem blockDiagonal_mul_localProjector_zero
    (J u : Finset (Fin G.generatorCount)) (huJ : u ⊆ J) (hu : u.Nonempty)
    (D : Module.End ℂ (Hilbert n)) (hD : HasCheckSyndrome K G u D)
    (hblock : Commute D (localCheckProjector K G J)) :
    D * localCheckProjector K G J = 0 := by
  have h := local_vacuum_sandwich_zero K G J u huJ hu D hD
  rw [← hblock.eq, mul_assoc, localCheckProjector_sq] at h
  exact h

/-- Annihilation and syndrome avoidance persist after passing to any larger check vacuum. -/
theorem commutator_mul_localProjector_zero
    (I J : Finset (Fin G.generatorCount)) (hIJ : I ⊆ J)
    (D A : Module.End ℂ (Hilbert n))
    (hD : D * localCheckProjector K G I = 0)
    (hA : Commute A (localCheckProjector K G I)) :
    (D * A - A * D) * localCheckProjector K G J = 0 := by
  have hP := localProjector_mul_of_subset K G I J hIJ
  have hDJ : D * localCheckProjector K G J = 0 := by
    calc
      _ = D * (localCheckProjector K G I * localCheckProjector K G J) := by rw [hP]
      _ = 0 := by rw [← mul_assoc, hD, zero_mul]
  have hDAJ : D * A * localCheckProjector K G J = 0 := by
    calc
      _ = D * A * (localCheckProjector K G I * localCheckProjector K G J) := by rw [hP]
      _ = D * (A * localCheckProjector K G I) * localCheckProjector K G J := by simp [mul_assoc]
      _ = 0 := by rw [hA.eq]; simp only [← mul_assoc, hD, zero_mul]
  rw [sub_mul, hDAJ, mul_assoc, hDJ, mul_zero, sub_zero]

/-- The genuine far-syndrome cancellation, for the exact actual check lists. -/
theorem far_commutator_mul_localProjector_zero
    (R : Finset (Fin n)) (Jlocal Jlarge : Finset (Fin G.generatorCount))
    (hlocal : containedChecks G R ⊆ Jlocal)
    (hlarge : containedChecks G R ⊆ Jlarge)
    (hcorr : C.Correctable R)
    (hgen : ∀ p, Supported p R → p ∈ C.stabilizer →
      ∃ S : Finset (Fin G.generatorCount), S ⊆ Jlocal ∧ checkSum G S = p)
    (u v : Finset (Fin G.generatorCount)) (havoid : Disjoint Jlocal v)
    (D A : Module.End ℂ (Hilbert n))
    (hDlocal : StronglySupported K G D R) (hD : HasCheckSyndrome K G u D)
    (hA : HasCheckSyndrome K G v A)
    (hblock : Commute D (localCheckProjector K G (containedChecks G R))) :
    (D * A - A * D) * localCheckProjector K G Jlarge = 0 := by
  by_cases hu : u = ∅
  · subst u
    have hc := commute_of_empty_syndrome_local_generation K G R Jlocal hcorr hgen D A
      hDlocal.1 hD (fun j hj => commute_check_of_syndrome_avoids K G v A hA j
        (fun hjv => Finset.disjoint_left.mp havoid hj hjv))
    rw [hc.eq, sub_self, zero_mul]
  · by_cases hDz : D = 0
    · simp [hDz]
    · have huJ := syndrome_subset_containedChecks K G R u D hDlocal hD hDz
      have hz := blockDiagonal_mul_localProjector_zero K G (containedChecks G R) u
        huJ (Finset.nonempty_iff_ne_empty.mpr hu) D hD hblock
      have hc := commute_localProjector_of_syndrome_avoids K G (containedChecks G R) v
        (havoid.mono_left hlocal) A hA
      exact commutator_mul_localProjector_zero K G _ _ hlarge D A hz hc

/-- A self-adjoint term and an anti-self-adjoint generator have self-adjoint commutator. -/
theorem commutator_self (D A : Module.End ℂ (Hilbert n))
    (hD : star D = D) (hA : star A = -A) : star (D * A - A * D) = D * A - A * D := by
  rw [star_sub, star_mul, star_mul, hD, hA]
  simp only [neg_mul, mul_neg, sub_neg_eq_add, neg_add_eq_sub]

/-- Right annihilation gives zero off-diagonal part for the actual physical commutator. -/
theorem localBlockDiagonal_eq_of_commutator_annihilation
    (J : Finset (Fin G.generatorCount)) (D A : Module.End ℂ (Hilbert n))
    (hD : star D = D) (hA : star A = -A)
    (hzero : (D * A - A * D) * localCheckProjector K G J = 0) :
    localBlockDiagonal K G J (D * A - A * D) = D * A - A * D := by
  have hleft : localCheckProjector K G J * (D * A - A * D) = 0 := by
    have h := congrArg star hzero
    simpa only [star_mul, localCheckProjector_self, commutator_self D A hD hA, star_zero] using h
  unfold localBlockDiagonal
  rw [hleft, zero_mul, zero_add, sub_mul, one_mul, hleft, sub_zero,
    mul_sub, mul_one, hzero, sub_zero]

end
end GenericStabilizer.LocalProjectedCommutator
