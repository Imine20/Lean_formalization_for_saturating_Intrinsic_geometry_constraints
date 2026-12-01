import GenericStabilizer.CheckHamiltonianSWStep
import GenericStabilizer.CheckHamiltonianStrongSupportAlgebra

/-! The exact SW construction preserves genuine strong support on the same physical region. -/
namespace GenericStabilizer.CoherentPauliLift.LocalSupport
open CSSHilbert FractionalDimension
open scoped BigOperators Classical IsMulCommutative
noncomputable section
variable {n : ℕ} {C : BinaryStabilizer n}
variable (L : CoherentPauliLift C) (G : GeneratingPresentation C)

/-- The full list of checks whose actual physical support lies in the region. -/
def containedChecks (S : Finset (Fin n)) : Finset (Fin G.generatorCount) :=
  Finset.univ.filter (fun j => checkSupport G j ⊆ S)

@[simp] theorem mem_containedChecks (S : Finset (Fin n)) (j : Fin G.generatorCount) :
    j ∈ containedChecks G S ↔ checkSupport G j ⊆ S := by
  simp [containedChecks]

/-- A partial-check vacuum uses only checks contained in its claimed physical region. -/
theorem localCheckProjector_stronglySupported (J : Finset (Fin G.generatorCount))
    (S : Finset (Fin n)) (hJ : ∀ j ∈ J, checkSupport G j ⊆ S) :
    StronglySupported L G (localCheckProjector L G J) S := by
  classical
  induction J using Finset.induction_on with
  | empty => simpa [localCheckProjector, localCheckProjectorA] using stronglySupported_one L G S
  | @insert j J hj ih =>
    have he : localCheckProjector L G (insert j J) =
        (1 - checkPenalty L (checkLabel G j)) * localCheckProjector L G J := by
      unfold localCheckProjector localCheckProjectorA
      rw [Finset.prod_insert hj]
      rfl
    rw [he]
    exact ((positive_check_projector_stronglySupported L G j).mono
      (hJ j (Finset.mem_insert_self _ _))).mul
      (ih (fun i hi => hJ i (Finset.mem_insert_of_mem hi)))

/-- Every syndrome violation of a nonzero strongly supported operator is a
check fully contained in the same physical region. -/
theorem syndrome_subset_containedChecks (S : Finset (Fin n))
    (u : Finset (Fin G.generatorCount)) (V : Module.End ℂ (Hilbert n))
    (hstrong : StronglySupported L G V S) (hsyndrome : HasCheckSyndrome L G u V)
    (hne : V ≠ 0) : u ⊆ containedChecks G S := by
  intro j hj
  apply (mem_containedChecks G S j).mpr
  by_contra hout
  have hc := (hstrong.2 j hout).eq
  have ha := hsyndrome j
  rw [checkSign, ite_eq_left hj, neg_one_smul] at ha
  have hh : V * L.op (checkLabel G j) = -(V * L.op (checkLabel G j)) := hc.trans ha
  have htwo : (2 : ℂ) • (V * L.op (checkLabel G j)) = 0 := by
    calc
      _ = V * L.op (checkLabel G j) + V * L.op (checkLabel G j) := two_smul _ _
      _ = V * L.op (checkLabel G j) + -(V * L.op (checkLabel G j)) :=
        congrArg (fun A => V * L.op (checkLabel G j) + A) hh
      _ = 0 := add_neg_cancel _
  have hz : V * L.op (checkLabel G j) = 0 :=
    (smul_eq_zero.mp htwo).resolve_left (by norm_num)
  have he := congrArg (fun T : Module.End ℂ (Hilbert n) => T * L.op (checkLabel G j)) hz
  apply hne
  simpa only [mul_assoc, op_mul_self, mul_one, zero_mul] using he

/-- The constructed local block compression has the same actual strong support. -/
theorem localBlockDiagonal_stronglySupported (S : Finset (Fin n))
    (V : Module.End ℂ (Hilbert n)) (hstrong : StronglySupported L G V S) :
    StronglySupported L G (localBlockDiagonal L G (containedChecks G S) V) S := by
  have hP := localCheckProjector_stronglySupported L G (containedChecks G S) S
    (fun j hj => (mem_containedChecks G S j).mp hj)
  have hQ := (stronglySupported_one L G S).sub hP
  exact ((hP.mul hstrong).mul hP).add ((hQ.mul hstrong).mul hQ)

/-- No support enlargement is hidden in the exact SW generator. -/
theorem localSWGenerator_stronglySupported (S : Finset (Fin n))
    (u : Finset (Fin G.generatorCount)) (V : Module.End ℂ (Hilbert n))
    (hstrong : StronglySupported L G V S) :
    StronglySupported L G (localSWGenerator L G (containedChecks G S) u V) S := by
  have hP := localCheckProjector_stronglySupported L G (containedChecks G S) S
    (fun j hj => (mem_containedChecks G S j).mp hj)
  exact ((hP.mul hstrong).sub (hstrong.mul hP)).smul _

/-- The real region-based SW equation discharges syndrome containment from
strong support itself; it also covers the zero operator. -/
theorem localSW_equation_of_strongSupport (S : Finset (Fin n))
    (u : Finset (Fin G.generatorCount)) (V : Module.End ℂ (Hilbert n))
    (hself : star V = V) (hstrong : StronglySupported L G V S)
    (hsyndrome : HasCheckSyndrome L G u V) :
    checkHamiltonian L G * localSWGenerator L G (containedChecks G S) u V -
      localSWGenerator L G (containedChecks G S) u V * checkHamiltonian L G + V =
      localBlockDiagonal L G (containedChecks G S) V := by
  by_cases hv : V = 0
  · subst V
    simp [localSWGenerator, localBlockDiagonal]
  · exact localSW_equation L G (containedChecks G S) u
      (syndrome_subset_containedChecks L G S u V hstrong hsyndrome hv) V hself hsyndrome

end
end GenericStabilizer.CoherentPauliLift.LocalSupport
