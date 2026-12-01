import GenericStabilizer.CheckHamiltonianLocalBlocks

/-!
# The exact local Schrieffer-Wolff equation for an actual syndrome term

The generator is constructed from the actual partial-check vacuum projection.
The denominator is the actual number of violated checks. For an empty syndrome
it vanishes, and for a nonempty syndrome the local-vacuum commutator proves the
SW equation. No perturbation-theorem conclusion is assumed in this module.
-/
namespace GenericStabilizer.CoherentPauliLift
open CSSHilbert FractionalDimension
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {C : BinaryStabilizer n}
variable (L : CoherentPauliLift C) (G : GeneratingPresentation C)

/-- The genuine block-diagonal compression with respect to the local vacuum. -/
def localBlockDiagonal (J : Finset (Fin G.generatorCount))
    (V : Module.End ℂ (Hilbert n)) : Module.End ℂ (Hilbert n) :=
  localCheckProjector L G J * V * localCheckProjector L G J +
    (1 - localCheckProjector L G J) * V * (1 - localCheckProjector L G J)

/-- The explicit SW generator; zero inverse gives the empty-syndrome value zero. -/
def localSWGenerator (J u : Finset (Fin G.generatorCount))
    (V : Module.End ℂ (Hilbert n)) : Module.End ℂ (Hilbert n) :=
  ((u.card : ℂ)⁻¹) • (localCheckProjector L G J * V - V * localCheckProjector L G J)

theorem localBlockDiagonal_eq (J : Finset (Fin G.generatorCount))
    (V : Module.End ℂ (Hilbert n)) :
    localBlockDiagonal L G J V = V - localCheckProjector L G J * V -
      V * localCheckProjector L G J +
      (2 : ℂ) • (localCheckProjector L G J * V * localCheckProjector L G J) := by
  unfold localBlockDiagonal
  rw [two_smul]
  noncomm_ring

/-- The constructed generator is anti-self-adjoint for a self-adjoint perturbation term. -/
theorem localSWGenerator_anti_self (J u : Finset (Fin G.generatorCount))
    (V : Module.End ℂ (Hilbert n)) (hself : star V = V) :
    star (localSWGenerator L G J u V) = -localSWGenerator L G J u V := by
  simp [localSWGenerator, star_sub, star_mul, hself, smul_sub]

/-- Local block-diagonal compression really commutes with the same local projector. -/
theorem localBlockDiagonal_commute (J : Finset (Fin G.generatorCount))
    (V : Module.End ℂ (Hilbert n)) :
    localCheckProjector L G J * localBlockDiagonal L G J V =
      localBlockDiagonal L G J V * localCheckProjector L G J := by
  have hP := localCheckProjector_sq L G J
  have hleft : localCheckProjector L G J * (1 - localCheckProjector L G J) = 0 := by
    rw [mul_sub, mul_one, hP, sub_self]
  have hright : (1 - localCheckProjector L G J) * localCheckProjector L G J = 0 := by
    rw [sub_mul, one_mul, hP, sub_self]
  unfold localBlockDiagonal
  rw [mul_add, add_mul]
  simp only [← mul_assoc, hP, hleft, zero_mul]
  simp only [mul_assoc, hP, hright, mul_zero, add_zero]

/-- Exact single-term SW equation for the actual full-list Hamiltonian. -/
theorem localSW_equation (J u : Finset (Fin G.generatorCount)) (hu : u ⊆ J)
    (V : Module.End ℂ (Hilbert n)) (hself : star V = V) (hV : HasCheckSyndrome L G u V) :
    checkHamiltonian L G * localSWGenerator L G J u V -
      localSWGenerator L G J u V * checkHamiltonian L G + V = localBlockDiagonal L G J V := by
  classical
  by_cases hempty : u = ∅
  · subst u
    have hc := empty_syndrome_commute_localCheckProjector L G J V hV
    have hpv : localCheckProjector L G J * V * localCheckProjector L G J =
        V * localCheckProjector L G J := by
      rw [← hc, mul_assoc, localCheckProjector_sq]
    simp only [localSWGenerator, Finset.card_empty, Nat.cast_zero, inv_zero, zero_smul,
      mul_zero, zero_mul, sub_zero, zero_add]
    rw [localBlockDiagonal_eq, hpv, ← hc, two_smul]
    abel
  · have hnonempty : u.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
    have hc : (u.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by
      have := Finset.card_pos.mpr hnonempty
      omega)
    have hright := hamiltonian_commutator_local_vacuum L G J u hu V hV
    have hs := congrArg star hright
    have hrev : (localCheckProjector L G J * V) * checkHamiltonian L G -
        checkHamiltonian L G * (localCheckProjector L G J * V) =
        (u.card : ℂ) • (localCheckProjector L G J * V) := by
      simpa only [star_sub, star_mul, checkHamiltonian_self, localCheckProjector_self,
        hself, star_smul, star_natCast] using hs
    have hleft : checkHamiltonian L G * (localCheckProjector L G J * V) -
        (localCheckProjector L G J * V) * checkHamiltonian L G =
        -((u.card : ℂ) • (localCheckProjector L G J * V)) := by
      simpa only [neg_sub] using congrArg Neg.neg hrev
    have hcomm : checkHamiltonian L G * localSWGenerator L G J u V -
        localSWGenerator L G J u V * checkHamiltonian L G =
        -(localCheckProjector L G J * V) - V * localCheckProjector L G J := by
      calc
        _ = (u.card : ℂ)⁻¹ •
            ((checkHamiltonian L G * (localCheckProjector L G J * V) -
              (localCheckProjector L G J * V) * checkHamiltonian L G) -
             (checkHamiltonian L G * (V * localCheckProjector L G J) -
              (V * localCheckProjector L G J) * checkHamiltonian L G)) := by
          unfold localSWGenerator
          simp only [mul_smul_comm, smul_mul_assoc, ← smul_sub]
          congr 1
          noncomm_ring
        _ = (u.card : ℂ)⁻¹ •
            (-((u.card : ℂ) • (localCheckProjector L G J * V)) -
              (u.card : ℂ) • (V * localCheckProjector L G J)) := by rw [hleft, hright]
        _ = (u.card : ℂ)⁻¹ • ((u.card : ℂ) •
            (-(localCheckProjector L G J * V) - V * localCheckProjector L G J)) := by
          simp only [smul_sub, smul_neg]
        _ = _ := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    have hpv := local_vacuum_sandwich_zero L G J u hu hnonempty V hV
    rw [hcomm, localBlockDiagonal_eq, hpv, smul_zero, add_zero]
    abel

end
end GenericStabilizer.CoherentPauliLift
