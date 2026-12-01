import GenericStabilizer.CheckHamiltonianLocalBlocks
import GenericStabilizer.CheckGenerationMinimal

/-!
# Actual local-check vacuum compression from local generation

An original listed check included in J fixes its local vacuum. Hence every
stabilizer represented using those same indices acts there by its coherent
phase. A Pauli anticommuting with any included check has zero sandwich.
Correctability and local generation then imply scalar compression for every
actual supported physical operator via its exact local Pauli expansion.
-/
namespace GenericStabilizer.LocalProjectorCompression
open CSSHilbert FractionalDimension CoherentPauliLift CoherentPauliLift.LocalSupport CheckGeneration
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {C : BinaryStabilizer n}
variable (K : CoherentPauliLift C) (G : GeneratingPresentation C)

/-- The original coherent operator of every included check fixes the local vacuum. -/
theorem check_mul_localProjector (J : Finset (Fin G.generatorCount))
    (j : Fin G.generatorCount) (hj : j ∈ J) :
    K.op (checkLabel G j) * localCheckProjector K G J = localCheckProjector K G J := by
  rw [check_op_eq_one_sub_two_penalty, sub_mul, one_mul, smul_mul_assoc,
    checkPenalty_mul_localCheckProjector K G J j hj, smul_zero, sub_zero]

theorem localProjector_mul_check (J : Finset (Fin G.generatorCount))
    (j : Fin G.generatorCount) (hj : j ∈ J) :
    localCheckProjector K G J * K.op (checkLabel G j) = localCheckProjector K G J := by
  have h := congrArg star (check_mul_localProjector K G J j hj)
  simpa only [star_mul, localCheckProjector_self, op_self] using h

/-- The coherent lift of the sum of exactly these original list positions. -/
def checkSumLift (S : Finset (Fin G.generatorCount)) : C.stabilizer :=
  ⟨checkSum G S, checkSum_mem G S⟩

theorem checkSumLift_mul_localProjector (J S : Finset (Fin G.generatorCount)) (hSJ : S ⊆ J) :
    K.op (checkSumLift G S) * localCheckProjector K G J = localCheckProjector K G J := by
  revert hSJ
  induction S using Finset.induction_on with
  | empty =>
    intro hSJ
    have hz : checkSumLift G ∅ = 0 := Subtype.ext (by simp [checkSumLift, checkSum])
    rw [hz, K.map_zero, one_mul]
  | @insert j S hj ih =>
    intro hSJ
    have he : checkSumLift G (insert j S) = checkLabel G j + checkSumLift G S := by
      apply Subtype.ext
      change checkSum G (insert j S) = G.generator j + checkSum G S
      exact Finset.sum_insert hj
    rw [he, K.map_add, mul_assoc,
      ih (fun i hi => hSJ (Finset.mem_insert_of_mem hi)),
      check_mul_localProjector K G J j (hSJ (Finset.mem_insert_self _ _))]

/-- No phase is discarded: the actual unphased Pauli has a scalar compression
 because its coherent stabilizer representative fixes this same local vacuum. -/
theorem pauli_scalar_of_checkSum (J S : Finset (Fin G.generatorCount)) (hSJ : S ⊆ J)
    (p : Pauli n) (hp : checkSum G S = p) :
    ∃ c : ℂ, localCheckProjector K G J * P p.1 p.2 * localCheckProjector K G J =
      c • localCheckProjector K G J := by
  obtain ⟨k, hk⟩ := K.phased (checkSumLift G S)
  change K.op (checkSumLift G S) = phase k • P (checkSum G S).1 (checkSum G S).2 at hk
  rw [hp] at hk
  have hfix := checkSumLift_mul_localProjector K G J S hSJ
  have hu := congrArg (fun T : Module.End ℂ (Hilbert n) => (phase k)⁻¹ • T) hfix
  rw [hk, smul_mul_assoc, smul_smul, inv_mul_cancel₀ (phase_ne_zero k), one_smul] at hu
  refine ⟨(phase k)⁻¹, ?_⟩
  rw [mul_assoc, hu, mul_smul_comm, localCheckProjector_sq]

/-- One anticommuting included actual check suffices to annihilate a sandwich. -/
theorem sandwich_zero_of_anticheck (J : Finset (Fin G.generatorCount))
    (V : Module.End ℂ (Hilbert n)) (j : Fin G.generatorCount) (hj : j ∈ J)
    (ha : K.op (checkLabel G j) * V = -(V * K.op (checkLabel G j))) :
    localCheckProjector K G J * V * localCheckProjector K G J = 0 := by
  let Pj := localCheckProjector K G J
  have hleft : Pj * K.op (checkLabel G j) = Pj := localProjector_mul_check K G J j hj
  have hright : K.op (checkLabel G j) * Pj = Pj := check_mul_localProjector K G J j hj
  have he : Pj * V * Pj = -(Pj * V * Pj) := by
    calc
      Pj * V * Pj = Pj * (K.op (checkLabel G j) * V) * Pj := by rw [← mul_assoc, hleft]
      _ = -(Pj * V * Pj) := by
        rw [ha, mul_neg, neg_mul, mul_assoc, mul_assoc, hright]
        simp only [mul_assoc]
  have hz : (2 : ℂ) • (Pj * V * Pj) = 0 := by
    rw [two_smul]
    calc
      _ = -(Pj * V * Pj) + (Pj * V * Pj) := congrArg (fun W => W + Pj * V * Pj) he
      _ = 0 := neg_add_cancel _
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

theorem pauli_sandwich_zero (J : Finset (Fin G.generatorCount)) (p : Pauli n)
    (j : Fin G.generatorCount) (hj : j ∈ J) (hpj : symplectic p (G.generator j) ≠ 0) :
    localCheckProjector K G J * P p.1 p.2 * localCheckProjector K G J = 0 := by
  have hm : j ∈ pauliCheckSyndrome G p := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, fun h => hpj ((symplectic_eq_zero_comm (G.generator j) p).mp h)⟩
  have ha := pauli_hasCheckSyndrome K G p j
  simp only [checkSign, if_pos hm, neg_one_smul] at ha
  exact sandwich_zero_of_anticheck K G J (P p.1 p.2) j hj ha

/-- Correctability and a local expression for each stabilizer give all local
 Pauli sandwiches, using only the actual included original check indices. -/
theorem local_pauli_scalar (R : Finset (Fin n)) (J : Finset (Fin G.generatorCount))
    (hcorr : C.Correctable R)
    (hcover : ∀ j, checkSupport G j ⊆ closedNeighborhood G R → j ∈ J)
    (hgen : ∀ p, Supported p R → p ∈ C.stabilizer →
      ∃ S : Finset (Fin G.generatorCount), S ⊆ J ∧ checkSum G S = p)
    (p : Pauli n) (hp : Supported p R) :
    ∃ c : ℂ, localCheckProjector K G J * P p.1 p.2 * localCheckProjector K G J =
      c • localCheckProjector K G J := by
  by_cases hc : p ∈ C.centralizer
  · have hm : p ∈ C.stabilizer := (BinaryStabilizer.correctable_iff_inf_le C R).mp hcorr ⟨hc, hp⟩
    obtain ⟨S, hSJ, hSp⟩ := hgen p hp hm
    exact pauli_scalar_of_checkSum K G J S hSJ p hSp
  · have hj : ∃ j, symplectic p (G.generator j) ≠ 0 := by
      by_contra hn
      apply hc
      exact (G.mem_centralizer_iff_generators p).mpr (fun j => not_not.mp (not_exists.mp hn j))
    obtain ⟨j, hpj⟩ := hj
    have hv : j ∈ violationChecks G p := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpj⟩
    have hjJ := hcover j (violation_support_subset G hp hv)
    exact ⟨0, by rw [pauli_sandwich_zero K G J p j hjJ hpj, zero_smul]⟩

/-- Arbitrary actual local operators, not only the Pauli basis, compress to scalars. -/
theorem local_operator_scalar (R : Finset (Fin n)) (J : Finset (Fin G.generatorCount))
    (hcorr : C.Correctable R)
    (hcover : ∀ j, checkSupport G j ⊆ closedNeighborhood G R → j ∈ J)
    (hgen : ∀ p, Supported p R → p ∈ C.stabilizer →
      ∃ S : Finset (Fin G.generatorCount), S ⊆ J ∧ checkSum G S = p)
    (T : Module.End ℂ (Hilbert n)) (hT : OperatorSupported T R) :
    ∃ c : ℂ, localCheckProjector K G J * T * localCheckProjector K G J =
      c • localCheckProjector K G J := by
  let c : Pauli n → ℂ := fun p => if hp : Supported p R then
    (local_pauli_scalar K G R J hcorr hcover hgen p hp).choose else 0
  have hc (p : Pauli n) (hp : Supported p R) :
      localCheckProjector K G J * P p.1 p.2 * localCheckProjector K G J = c p • localCheckProjector K G J := by
    simp only [c, dif_pos hp]
    exact (local_pauli_scalar K G R J hcorr hcover hgen p hp).choose_spec
  refine ⟨∑ a : Bits n, ∑ b : Bits n, if Supported (a,b) R then pauliCoeff T a b * c (a,b) else 0, ?_⟩
  calc
    localCheckProjector K G J * T * localCheckProjector K G J =
        localCheckProjector K G J *
          (∑ a : Bits n, ∑ b : Bits n, if Supported (a,b) R then pauliCoeff T a b • P a b else 0) *
          localCheckProjector K G J :=
      congrArg (fun V => localCheckProjector K G J * V * localCheckProjector K G J)
        (local_pauli_expansion T R hT)
    _ = _ := by
      simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      by_cases hp : Supported (a,b) R
      · simp only [if_pos hp, mul_smul_comm, smul_mul_assoc, hc (a,b) hp, smul_smul]
      · simp only [if_neg hp, mul_zero, zero_mul, zero_smul]

end
end GenericStabilizer.LocalProjectorCompression
