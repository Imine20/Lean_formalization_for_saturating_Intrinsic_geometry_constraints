import GenericStabilizer.LocalProjectorCompression
import IntrinsicCapacity.LogicalPauliCharacterization

/-!
# Empty-syndrome operators and actual locally generated checks

A supported operator with empty syndrome has only centralizer Pauli
coefficients. Correctability makes those coefficients stabilizers, and an
actual local expression in the original check list makes their entire operator
commute with every operator commuting with those checks. This is an operator
identity on the full Hilbert space, not only a vacuum compression.
-/
namespace GenericStabilizer.LocalSyndromeCommutant
open CSSHilbert FractionalDimension CSSHilbert.OperatorSpread
open CSSHilbert.LogicalPauliCharacterization
open CoherentPauliLift CoherentPauliLift.LocalSupport CheckGeneration LocalProjectorCompression
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {C : BinaryStabilizer n}
variable (K : CoherentPauliLift C) (G : GeneratingPresentation C)

/-- Empty syndrome restricts every nonzero Pauli coefficient to the true centralizer. -/
theorem coefficient_centralizer_of_empty (D : Module.End ℂ (Hilbert n))
    (hD : HasCheckSyndrome K G ∅ D) (p : Pauli n) (hp : pauliCoeff D p.1 p.2 ≠ 0) :
    p ∈ C.centralizer := by
  apply (G.mem_centralizer_iff_generators p).mpr
  intro j
  have hc : K.op (checkLabel G j) * D = D * K.op (checkLabel G j) := by
    simpa only [checkSign, Finset.notMem_empty, ite_false, one_smul] using hD j
  obtain ⟨k, hk⟩ := K.phased (checkLabel G j)
  have hcp : P (G.generator j).1 (G.generator j).2 * D =
      D * P (G.generator j).1 (G.generator j).2 := by
    rw [hk, smul_mul_assoc, mul_smul_comm] at hc
    have hi := congrArg (fun T : Module.End ℂ (Hilbert n) => (phase k)⁻¹ • T) hc
    simpa only [smul_smul, inv_mul_cancel₀ (phase_ne_zero k), one_smul, checkLabel] using hi
  have he : conjugate (pauliUnit (G.generator j).1 (G.generator j).2) D = (1 : ℂ) • D := by
    change P (G.generator j).1 (G.generator j).2 * D *
      ↑((pauliUnit (G.generator j).1 (G.generator j).2)⁻¹) = (1 : ℂ) • D
    rw [hcp, mul_assoc]
    change D * ((↑(pauliUnit (G.generator j).1 (G.generator j).2) : Module.End ℂ (Hilbert n)) *
      ↑((pauliUnit (G.generator j).1 (G.generator j).2)⁻¹)) = (1 : ℂ) • D
    rw [Units.mul_inv, mul_one, one_smul]
  have hs := eigenvalue_eq_sign (G.generator j) p D 1 he (by simpa using hp)
  have hz : symplectic (G.generator j) p = 0 :=
    sign_injective (by simpa using hs.symm)
  exact (symplectic_eq_zero_comm (G.generator j) p).mp hz

/-- Commuting with the original indices implies commuting with their coherent product. -/
theorem commute_checkSumLift (A : Module.End ℂ (Hilbert n))
    (J S : Finset (Fin G.generatorCount)) (hSJ : S ⊆ J)
    (hA : ∀ j ∈ J, Commute A (K.op (checkLabel G j))) :
    Commute A (K.op (checkSumLift G S)) := by
  revert hSJ
  induction S using Finset.induction_on with
  | empty =>
    intro hSJ
    have hz : checkSumLift G ∅ = 0 := Subtype.ext (by simp [checkSumLift, checkSum])
    rw [hz, K.map_zero]
    exact Commute.one_right A
  | @insert j S hj ih =>
    intro hSJ
    have he : checkSumLift G (insert j S) = checkLabel G j + checkSumLift G S := by
      apply Subtype.ext
      exact Finset.sum_insert hj
    rw [he, K.map_add]
    exact (hA j (hSJ (Finset.mem_insert_self _ _))).mul_right
      (ih (fun i hi => hSJ (Finset.mem_insert_of_mem hi)))

/-- Exact phase cancellation transfers the coherent-product commutation to the Pauli. -/
theorem commute_pauli_of_checkSum (A : Module.End ℂ (Hilbert n))
    (J S : Finset (Fin G.generatorCount)) (hSJ : S ⊆ J)
    (hA : ∀ j ∈ J, Commute A (K.op (checkLabel G j)))
    (p : Pauli n) (hp : checkSum G S = p) : Commute A (P p.1 p.2) := by
  have h := (commute_checkSumLift K G A J S hSJ hA).eq
  obtain ⟨k, hk⟩ := K.phased (checkSumLift G S)
  change K.op (checkSumLift G S) = phase k • P (checkSum G S).1 (checkSum G S).2 at hk
  rw [hp] at hk
  rw [hk, mul_smul_comm, smul_mul_assoc] at h
  have hi := congrArg (fun T : Module.End ℂ (Hilbert n) => (phase k)⁻¹ • T) h
  change A * P p.1 p.2 = P p.1 p.2 * A
  simpa only [smul_smul, inv_mul_cancel₀ (phase_ne_zero k), one_smul] using hi

/-- Empty-syndrome local operators commute globally with all operators avoiding
 the local generating checks. No projection-descent assertion is used. -/
theorem commute_of_empty_syndrome_local_generation
    (R : Finset (Fin n)) (J : Finset (Fin G.generatorCount)) (hcorr : C.Correctable R)
    (hgen : ∀ p, Supported p R → p ∈ C.stabilizer →
      ∃ S : Finset (Fin G.generatorCount), S ⊆ J ∧ checkSum G S = p)
    (D A : Module.End ℂ (Hilbert n)) (hDlocal : OperatorSupported D R)
    (hD : HasCheckSyndrome K G ∅ D)
    (hA : ∀ j ∈ J, Commute A (K.op (checkLabel G j))) : Commute A D := by
  change A * D = D * A
  conv_lhs => rw [pauli_expansion D]
  conv_rhs => rw [pauli_expansion D]
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro z hz
  by_cases hcoef : pauliCoeff D x z = 0
  · simp only [hcoef, zero_smul, mul_zero, zero_mul]
  · have hsupp : Supported (x,z) R := by
      by_contra hn
      exact hcoef (local_coeff_zero D R hDlocal x z hn)
    have hcent := coefficient_centralizer_of_empty K G D hD (x,z) hcoef
    have hstab : (x,z) ∈ C.stabilizer :=
      (BinaryStabilizer.correctable_iff_inf_le C R).mp hcorr ⟨hcent, hsupp⟩
    obtain ⟨S, hSJ, hp⟩ := hgen (x,z) hsupp hstab
    have hc := (commute_pauli_of_checkSum K G A J S hSJ hA (x,z) hp).eq
    rw [mul_smul_comm, smul_mul_assoc, hc]

end
end GenericStabilizer.LocalSyndromeCommutant
