import GenericStabilizer.CheckHamiltonianSyndrome
import GenericStabilizer.PauliCompressionDistanceV1
import Mathlib.Data.Finset.SymmDiff

/-! Ground-sector identification and actual operator-syndrome block selection. -/
namespace GenericStabilizer.CoherentPauliLift
open CSSHilbert FractionalDimension
open scoped BigOperators Classical IsMulCommutative symmDiff
noncomputable section
variable {n : ℕ} {C : BinaryStabilizer n}
variable (L : CoherentPauliLift C) (G : GeneratingPresentation C)

private theorem product_val_mul_fixed {I : Type*} (s : Finset I)
    (f : I → checkAlgebra L G) (E : Module.End ℂ (Hilbert n))
    (h : ∀ i ∈ s, (f i).val * E = E) : (∏ i ∈ s, f i).val * E = E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    change ((f i).val * (∏ j ∈ s, f j).val) * E = E
    rw [mul_assoc, ih (fun j hj => h j (Finset.mem_insert_of_mem hj)),
      h i (Finset.mem_insert_self _ _)]

/-- The all-positive sector fixes the original genuine ground-space projector. -/
theorem syndromeProjector_empty_mul_projector :
    syndromeProjector L G ∅ * projector L = projector L := by
  have h := product_val_mul_fixed L G Finset.univ
    (fun j : Fin G.generatorCount => 1 - checkPenaltyA L G j) (projector L) (by
      intro j _
      change (1 - checkPenalty L (checkLabel G j)) * projector L = projector L
      rw [sub_mul, one_mul, checkPenalty_mul_projector, sub_zero])
  simpa only [syndromeProjector, syndromeProjectorA, Finset.prod_empty,
    Finset.compl_empty, one_mul] using h

/-- The all-positive sector has range in the same actual code space. -/
theorem syndromeProjector_empty_mem (f : Hilbert n) :
    syndromeProjector L G ∅ f ∈ codeSpace L := by
  apply (mem_codeSpace_iff_checks L G _).mpr
  intro j
  apply (checkPenalty_apply_eq_zero_iff L (checkLabel G j) _).mp
  have h := LinearMap.congr_fun (checkPenalty_mul_syndromeProjector L G ∅ j) f
  simpa only [Finset.notMem_empty, ↓reduceIte, LinearMap.zero_apply,
    Module.End.mul_apply] using h

/-- The all-positive simultaneous-check projector is literally the old code projector. -/
@[simp] theorem syndromeProjector_empty : syndromeProjector L G ∅ = projector L := by
  have hp : projector L * syndromeProjector L G ∅ = syndromeProjector L G ∅ := by
    apply LinearMap.ext
    intro f
    exact projector_on_code L ⟨_, syndromeProjector_empty_mem L G f⟩
  have hs := congrArg star hp
  rw [star_mul, syndromeProjector_self, projector_self] at hs
  exact hs.symm.trans (syndromeProjector_empty_mul_projector L G)

/-- The actual check eigen-sign associated with a syndrome label. -/
def checkSign (s : Finset (Fin G.generatorCount)) (j : Fin G.generatorCount) : ℂ :=
  if j ∈ s then -1 else 1

@[simp] theorem checkSign_star (s : Finset (Fin G.generatorCount)) (j : Fin G.generatorCount) :
    star (checkSign G s j) = checkSign G s j := by
  by_cases hj : j ∈ s <;> simp [checkSign, hj]

theorem checkSign_injective : Function.Injective (checkSign G) := by
  intro s t h
  ext j
  have hj := congrFun h j
  by_cases hs : j ∈ s <;> by_cases ht : j ∈ t <;> simp_all [checkSign] <;> norm_num at hj

@[simp] theorem checkSign_symmDiff (s t : Finset (Fin G.generatorCount))
    (j : Fin G.generatorCount) :
    checkSign G (s ∆ t) j = checkSign G s j * checkSign G t j := by
  by_cases hs : j ∈ s <;> by_cases ht : j ∈ t <;>
    simp [checkSign, Finset.mem_symmDiff, hs, ht]

theorem check_op_eq_one_sub_two_penalty (j : Fin G.generatorCount) :
    L.op (checkLabel G j) = 1 - (2 : ℂ) • checkPenalty L (checkLabel G j) := by
  unfold checkPenalty
  rw [smul_smul]
  norm_num

/-- A literal check has the designated positive or negative eigen-sign on each sector. -/
theorem check_op_mul_syndromeProjector (s : Finset (Fin G.generatorCount))
    (j : Fin G.generatorCount) :
    L.op (checkLabel G j) * syndromeProjector L G s =
      checkSign G s j • syndromeProjector L G s := by
  rw [check_op_eq_one_sub_two_penalty, sub_mul, one_mul, smul_mul_assoc,
    checkPenalty_mul_syndromeProjector]
  by_cases hj : j ∈ s
  · simp only [checkSign, ite_eq_left hj, neg_one_smul]
    module
  · simp [checkSign, hj]

theorem syndromeProjector_mul_check_op (s : Finset (Fin G.generatorCount))
    (j : Fin G.generatorCount) :
    syndromeProjector L G s * L.op (checkLabel G j) =
      checkSign G s j • syndromeProjector L G s := by
  have h := congrArg star (check_op_mul_syndromeProjector L G s j)
  simpa only [star_mul, syndromeProjector_self, op_self, star_smul, checkSign_star] using h

/-- A genuine operator syndrome is the actual commute/anticommute relation
with every listed signed check. This is a property, not a stability certificate. -/
def HasCheckSyndrome (u : Finset (Fin G.generatorCount)) (O : Module.End ℂ (Hilbert n)) : Prop :=
  ∀ j, L.op (checkLabel G j) * O = checkSign G u j • (O * L.op (checkLabel G j))

/-- Every actual Pauli has an explicitly computed syndrome on the original list. -/
def pauliCheckSyndrome (p : Pauli n) : Finset (Fin G.generatorCount) :=
  Finset.univ.filter (fun j => symplectic (G.generator j) p ≠ 0)

theorem pauli_hasCheckSyndrome (p : Pauli n) :
    HasCheckSyndrome L G (pauliCheckSyndrome G p) (P p.1 p.2) := by
  intro j
  obtain ⟨k, hk⟩ := L.phased (checkLabel G j)
  change L.op (checkLabel G j) = phase k • P (G.generator j).1 (G.generator j).2 at hk
  by_cases hj : symplectic (G.generator j) p = 0
  · have hmem : j ∉ pauliCheckSyndrome G p := by simp [pauliCheckSyndrome, hj]
    rw [checkSign, ite_eq_right hmem, one_smul, hk, smul_mul_assoc, mul_smul_comm]
    exact congrArg (fun T => phase k • T) (P_commute_of_symplectic_zero (G.generator j) p hj)
  · have hmem : j ∈ pauliCheckSyndrome G p := by simp [pauliCheckSyndrome, hj]
    rw [checkSign, ite_eq_left hmem, neg_one_smul, hk, smul_mul_assoc, mul_smul_comm,
      P_anticommute_of_symplectic_ne_zero (G.generator j) p hj, smul_neg]

/-- A mismatch of even one actual check sign forces the corresponding block to vanish. -/
theorem syndrome_block_zero_of_sign_ne
    (s t u : Finset (Fin G.generatorCount)) (O : Module.End ℂ (Hilbert n))
    (hO : HasCheckSyndrome L G u O) (j : Fin G.generatorCount)
    (hj : checkSign G t j ≠ checkSign G u j * checkSign G s j) :
    syndromeProjector L G t * O * syndromeProjector L G s = 0 := by
  let B := syndromeProjector L G t * O * syndromeProjector L G s
  have he : checkSign G t j • B = (checkSign G u j * checkSign G s j) • B := by
    calc
      _ = (checkSign G t j • syndromeProjector L G t) * O * syndromeProjector L G s := by
        simp only [B, smul_mul_assoc]
      _ = (syndromeProjector L G t * L.op (checkLabel G j)) * O * syndromeProjector L G s := by
        rw [syndromeProjector_mul_check_op]
      _ = syndromeProjector L G t * (L.op (checkLabel G j) * O) * syndromeProjector L G s := by
        simp only [mul_assoc]
      _ = syndromeProjector L G t * (checkSign G u j • (O * L.op (checkLabel G j))) *
          syndromeProjector L G s := by rw [hO j]
      _ = checkSign G u j •
          (syndromeProjector L G t * O * (L.op (checkLabel G j) * syndromeProjector L G s)) := by
        simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
      _ = checkSign G u j • (syndromeProjector L G t * O *
          (checkSign G s j • syndromeProjector L G s)) := by rw [check_op_mul_syndromeProjector]
      _ = _ := by simp only [mul_smul_comm, smul_smul, B]
  have hz : (checkSign G t j - checkSign G u j * checkSign G s j) • B = 0 := by
    rw [sub_smul, he, sub_self]
  exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hj)

/-- An actual syndrome-u operator connects exactly the label pairs t=s XOR u. -/
theorem syndrome_block_zero (s t u : Finset (Fin G.generatorCount))
    (O : Module.End ℂ (Hilbert n)) (hO : HasCheckSyndrome L G u O) (hne : t ≠ s ∆ u) :
    syndromeProjector L G t * O * syndromeProjector L G s = 0 := by
  have hj : ∃ j, checkSign G t j ≠ checkSign G u j * checkSign G s j := by
    by_contra hn
    push Not at hn
    apply hne
    apply checkSign_injective G
    funext j
    rw [checkSign_symmDiff, mul_comm]
    exact hn j
  obtain ⟨j, hj⟩ := hj
  exact syndrome_block_zero_of_sign_ne L G s t u O hO j hj

/-- Exact sector transfer, derived from completeness and the check relations. -/
theorem syndrome_operator_sector (s u : Finset (Fin G.generatorCount))
    (O : Module.End ℂ (Hilbert n)) (hO : HasCheckSyndrome L G u O) :
    O * syndromeProjector L G s =
      syndromeProjector L G (s ∆ u) * O * syndromeProjector L G s := by
  classical
  calc
    _ = (∑ t : Finset (Fin G.generatorCount), syndromeProjector L G t) * O *
        syndromeProjector L G s := by rw [sum_syndromeProjector, one_mul]
    _ = ∑ t : Finset (Fin G.generatorCount),
        syndromeProjector L G t * O * syndromeProjector L G s := by rw [Finset.sum_mul, Finset.sum_mul]
    _ = _ := Finset.sum_eq_single (s ∆ u)
      (fun t _ ht => syndrome_block_zero L G s t u O hO ht) (by simp)

end
end GenericStabilizer.CoherentPauliLift
