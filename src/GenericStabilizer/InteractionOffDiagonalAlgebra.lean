import GenericStabilizer.InteractionSWStep

/-! Exact finite linearity of the physical local block maps, including coalescing. -/
set_option backward.isDefEq.respectTransparency false
namespace GenericStabilizer.CoherentPauliLift
open CSSHilbert FractionalDimension PauliInteractionNorm
open LocalSupport InteractionCoalescing InteractionCommutator InteractionWeightedOverlap
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {C : BinaryStabilizer n} {ι : Type*} [Fintype ι]
variable (K : CoherentPauliLift C) (G : GeneratingPresentation C)

def localBlockLinear (J : Finset (Fin G.generatorCount)) :
    Module.End ℂ (Module.End ℂ (Hilbert n)) where
  toFun := localBlockDiagonal K G J
  map_add' := by intro T U; unfold localBlockDiagonal; noncomm_ring
  map_smul' := by
    intro c T
    simp only [localBlockDiagonal, mul_smul_comm, smul_mul_assoc, smul_add, RingHom.id_apply]

def localOffLinear (J : Finset (Fin G.generatorCount)) :
    Module.End ℂ (Module.End ℂ (Hilbert n)) := LinearMap.id - localBlockLinear K G J

@[simp] theorem localOffLinear_apply (J : Finset (Fin G.generatorCount))
    (T : Module.End ℂ (Hilbert n)) : localOffLinear K G J T = localOffDiagonal K G J T := rfl

@[simp] theorem localOffDiagonal_zero (J : Finset (Fin G.generatorCount)) :
    localOffDiagonal K G J 0 = 0 := (localOffLinear K G J).map_zero

theorem localOffDiagonal_add (J : Finset (Fin G.generatorCount))
    (T U : Module.End ℂ (Hilbert n)) :
    localOffDiagonal K G J (T + U) = localOffDiagonal K G J T + localOffDiagonal K G J U :=
  (localOffLinear K G J).map_add T U

theorem localOffDiagonal_sum (J : Finset (Fin G.generatorCount))
    (T : ι → Module.End ℂ (Hilbert n)) :
    localOffDiagonal K G J (∑ i, T i) = ∑ i, localOffDiagonal K G J (T i) :=
  map_sum (localOffLinear K G J) T Finset.univ

theorem localBlockDiagonal_self (J : Finset (Fin G.generatorCount))
    (T : Module.End ℂ (Hilbert n)) (hT : star T = T) :
    star (localBlockDiagonal K G J T) = localBlockDiagonal K G J T := by
  simp only [localBlockDiagonal, star_add, star_mul, star_sub, star_one,
    localCheckProjector_self, hT, mul_assoc]

theorem localOffDiagonal_self (J : Finset (Fin G.generatorCount))
    (T : Module.End ℂ (Hilbert n)) (hT : star T = T) :
    star (localOffDiagonal K G J T) = localOffDiagonal K G J T := by
  rw [localOffDiagonal, star_sub, hT, localBlockDiagonal_self K G J T hT]

theorem localBlockDiagonal_eq_of_commute (J : Finset (Fin G.generatorCount))
    (T : Module.End ℂ (Hilbert n)) (hT : Commute T (localCheckProjector K G J)) :
    localBlockDiagonal K G J T = T := by
  have hp : localCheckProjector K G J * T * localCheckProjector K G J =
      T * localCheckProjector K G J := by
    rw [← hT.eq, mul_assoc, localCheckProjector_sq]
  rw [localBlockDiagonal_eq, hp, ← hT.eq, two_smul]
  abel

theorem localOffDiagonal_block_zero (J : Finset (Fin G.generatorCount))
    (T : Module.End ℂ (Hilbert n)) :
    localOffDiagonal K G J (localBlockDiagonal K G J T) = 0 := by
  have hc : Commute (localBlockDiagonal K G J T) (localCheckProjector K G J) :=
    (localBlockDiagonal_commute K G J T).symm
  rw [localOffDiagonal, localBlockDiagonal_eq_of_commute K G J _ hc, sub_self]

/-- Coalescing uses the exact support label, so the true local compression
commutes with that finite sum. -/
theorem localOffDiagonal_labelled (X : ι → Finset (Fin n))
    (a : ι → Finset (Fin G.generatorCount)) (T : ι → Module.End ℂ (Hilbert n)) (z : Label G) :
    localOffDiagonal K G (containedChecks G z.1) (labelled G X a T z) =
      labelled G X a (fun i => localOffDiagonal K G (containedChecks G (X i)) (T i)) z := by
  unfold labelled coalesce
  rw [localOffDiagonal_sum]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : (X i, a i) = z
  · simp only [if_pos h]
    have hx : X i = z.1 := congrArg Prod.fst h
    rw [← hx]
  · simp only [if_neg h, localOffDiagonal_zero]

/-- The physical off-diagonal interaction loses at most a factor three. -/
theorem normAt_localOffDiagonal_le (κ : ℝ) (X : ι → Finset (Fin n))
    (T : ι → Module.End ℂ (Hilbert n)) (q : Fin n) :
    normAt κ X (fun i => localOffDiagonal K G (containedChecks G (X i)) (T i)) q ≤
      3 * normAt κ X T q := by
  unfold normAt weightedStrength
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  by_cases hq : q ∈ X i
  · simp only [if_pos hq]
    have h := mul_le_mul_of_nonneg_left (localOffDiagonal_norm_le K G (containedChecks G (X i)) (T i))
      (Real.exp_pos (κ * (X i).card)).le
    nlinarith
  · simp [hq]

end
end GenericStabilizer.CoherentPauliLift
