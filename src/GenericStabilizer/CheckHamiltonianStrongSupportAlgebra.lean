import GenericStabilizer.CheckHamiltonianLocalSupport

/-!
# Strong-support closure in the actual physical operator algebra

These closure properties apply to the full indexed list and its coherent
physical operators. They supply the support algebra needed by local block
elimination and repeated commutators.
-/

namespace GenericStabilizer.CoherentPauliLift.LocalSupport

open CSSHilbert FractionalDimension CSSHilbert.OperatorSpread
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {C : BinaryStabilizer n}
variable {K : CoherentPauliLift C} {G : GeneratingPresentation C}
variable {T U : Module.End ℂ (Hilbert n)} {R S : Finset (Fin n)}

theorem StronglySupported.mono (hT : StronglySupported K G T R) (hRS : R ⊆ S) :
    StronglySupported K G T S := by
  refine ⟨supported_mono hRS hT.1, ?_⟩
  intro j hj
  exact hT.2 j (fun hjR => hj (hjR.trans hRS))

theorem stronglySupported_zero (K : CoherentPauliLift C) (G : GeneratingPresentation C)
    (S : Finset (Fin n)) : StronglySupported K G 0 S := by
  constructor
  · intro i hi
    simp
  · intro j hj
    exact Commute.zero_left _

theorem stronglySupported_one (K : CoherentPauliLift C) (G : GeneratingPresentation C)
    (S : Finset (Fin n)) : StronglySupported K G 1 S := by
  refine ⟨CSSHilbert.supported_id S, ?_⟩
  intro j hj
  exact Commute.one_left _

theorem StronglySupported.smul (hT : StronglySupported K G T S) (a : ℂ) :
    StronglySupported K G (a • T) S := by
  refine ⟨supported_smul a hT.1, ?_⟩
  intro j hj
  change (a • T) * K.op (checkLabel G j) = K.op (checkLabel G j) * (a • T)
  rw [smul_mul_assoc, mul_smul_comm, (hT.2 j hj).eq]

theorem StronglySupported.add (hT : StronglySupported K G T S)
    (hU : StronglySupported K G U S) : StronglySupported K G (T + U) S := by
  refine ⟨supported_add hT.1 hU.1, ?_⟩
  intro j hj
  change (T + U) * K.op (checkLabel G j) = K.op (checkLabel G j) * (T + U)
  rw [add_mul, mul_add, (hT.2 j hj).eq, (hU.2 j hj).eq]

theorem StronglySupported.neg (hT : StronglySupported K G T S) :
    StronglySupported K G (-T) S := by
  simpa using hT.smul (-1)

theorem StronglySupported.sub (hT : StronglySupported K G T S)
    (hU : StronglySupported K G U S) : StronglySupported K G (T - U) S := by
  simpa only [sub_eq_add_neg] using hT.add hU.neg

/-- A product has strong support in the union of its factors' strong supports. -/
theorem StronglySupported.mul_union (hT : StronglySupported K G T R)
    (hU : StronglySupported K G U S) : StronglySupported K G (T * U) (R ∪ S) := by
  refine ⟨supported_mul_union hT.1 hU.1, ?_⟩
  intro j hj
  have hTR := hT.2 j (fun h => hj (h.trans Finset.subset_union_left))
  have hUS := hU.2 j (fun h => hj (h.trans Finset.subset_union_right))
  change (T * U) * K.op (checkLabel G j) = K.op (checkLabel G j) * (T * U)
  rw [mul_assoc, hUS.eq, ← mul_assoc, hTR.eq, mul_assoc]

theorem StronglySupported.mul (hT : StronglySupported K G T S)
    (hU : StronglySupported K G U S) : StronglySupported K G (T * U) S := by
  simpa only [Finset.union_self] using hT.mul_union hU

/-- Repeated physical commutators enlarge strong support only by unions. -/
theorem StronglySupported.commutator (hT : StronglySupported K G T R)
    (hU : StronglySupported K G U S) : StronglySupported K G (T * U - U * T) (R ∪ S) := by
  have hUT : StronglySupported K G (U * T) (R ∪ S) := by
    simpa only [Finset.union_comm] using hU.mul_union hT
  exact (hT.mul_union hU).sub hUT

/-- Each actual coherent listed check has strong support in its exact support. -/
theorem listed_check_stronglySupported (K : CoherentPauliLift C)
    (G : GeneratingPresentation C) (j : Fin G.generatorCount) :
    StronglySupported K G (K.op (checkLabel G j)) (checkSupport G j) := by
  refine ⟨check_operator_supported K G j, ?_⟩
  intro i hi
  exact K.op_commute _ _

theorem checkPenalty_stronglySupported (K : CoherentPauliLift C)
    (G : GeneratingPresentation C) (j : Fin G.generatorCount) :
    StronglySupported K G (checkPenalty K (checkLabel G j)) (checkSupport G j) :=
  ((stronglySupported_one K G _).sub (listed_check_stronglySupported K G j)).smul (1 / 2)

theorem positive_check_projector_stronglySupported (K : CoherentPauliLift C)
    (G : GeneratingPresentation C) (j : Fin G.generatorCount) :
    StronglySupported K G (1 - checkPenalty K (checkLabel G j)) (checkSupport G j) :=
  (stronglySupported_one K G _).sub (checkPenalty_stronglySupported K G j)

/-- Any ordered finite product of operators strongly supported in S remains so. -/
theorem list_prod_stronglySupported (K : CoherentPauliLift C) (G : GeneratingPresentation C)
    (S : Finset (Fin n)) (xs : List (Module.End ℂ (Hilbert n)))
    (hx : ∀ T ∈ xs, StronglySupported K G T S) : StronglySupported K G xs.prod S := by
  induction xs with
  | nil => exact stronglySupported_one K G S
  | cons T xs ih =>
    exact (hx T (List.mem_cons_self)).mul
      (ih (fun U hU => hx U (List.mem_cons_of_mem T hU)))

end
end GenericStabilizer.CoherentPauliLift.LocalSupport
