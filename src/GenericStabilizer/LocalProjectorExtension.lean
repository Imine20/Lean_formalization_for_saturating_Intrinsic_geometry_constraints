import GenericStabilizer.LocalProjectorRealScalar
import GenericStabilizer.LocalProjectedCommutator

/-! Strong support and local block diagonality persist as commutation with
larger actual check vacua. All products use the full original check list. -/
namespace GenericStabilizer.LocalProjectorExtension
open CSSHilbert FractionalDimension CoherentPauliLift CoherentPauliLift.LocalSupport
open scoped BigOperators Classical IsMulCommutative
noncomputable section
variable {n : ℕ} {C : BinaryStabilizer n}
variable (K : CoherentPauliLift C) (G : GeneratingPresentation C)

theorem localProjector_union (I J : Finset (Fin G.generatorCount)) (hIJ : Disjoint I J) :
    localCheckProjector K G (I ∪ J) = localCheckProjector K G I*localCheckProjector K G J := by
  have hh : localCheckProjectorA K G (I ∪ J) =
      localCheckProjectorA K G I*localCheckProjectorA K G J := by
    unfold localCheckProjectorA
    rw [Finset.prod_union hIJ]
  exact congrArg Subtype.val hh

theorem commute_localProjector_of_checks (J : Finset (Fin G.generatorCount))
    (T : Module.End ℂ (Hilbert n))
    (hT : ∀ j ∈ J, Commute T (K.op (checkLabel G j))) :
    Commute T (localCheckProjector K G J) := by
  induction J using Finset.induction_on with
  | empty => simp [localCheckProjector,localCheckProjectorA,Commute]
  | @insert j J hj ih =>
    have hc := hT j (Finset.mem_insert_self _ _)
    have hQ : Commute T (1-checkPenalty K (checkLabel G j)) := by
      change T*(1-checkPenalty K (checkLabel G j)) = (1-checkPenalty K (checkLabel G j))*T
      simp only [checkPenalty,mul_sub,sub_mul,mul_one,one_mul,mul_smul_comm,smul_mul_assoc]
      rw [hc.eq]
    have he : localCheckProjector K G (insert j J) =
        (1-checkPenalty K (checkLabel G j))*localCheckProjector K G J := by
      unfold localCheckProjector localCheckProjectorA
      rw [Finset.prod_insert hj]
      rfl
    rw [he]
    exact hQ.mul_right (ih (fun i hi => hT i (Finset.mem_insert_of_mem hi)))

/-- A strongly supported block-diagonal operator commutes with every enlarged
vacuum containing its original set of fully contained checks. -/
theorem commute_larger_localProjector (R : Finset (Fin n))
    (J : Finset (Fin G.generatorCount)) (hRJ : containedChecks G R ⊆ J)
    (T : Module.End ℂ (Hilbert n)) (hT : StronglySupported K G T R)
    (hblock : Commute T (localCheckProjector K G (containedChecks G R))) :
    Commute T (localCheckProjector K G J) := by
  have hextra : Commute T (localCheckProjector K G (J \ containedChecks G R)) := by
    apply commute_localProjector_of_checks K G _ T
    intro j hj
    have hnot := (Finset.mem_sdiff.mp hj).2
    exact hT.2 j (fun hs => hnot ((mem_containedChecks G R j).mpr hs))
  have he : J = containedChecks G R ∪ (J \ containedChecks G R) :=
    (Finset.union_sdiff_of_subset hRJ).symm
  have hdis : Disjoint (containedChecks G R) (J \ containedChecks G R) :=
    Finset.disjoint_left.mpr (fun x hx hy => (Finset.mem_sdiff.mp hy).2 hx)
  rw [he,localProjector_union K G _ _ hdis]
  exact hblock.mul_right hextra

end
end GenericStabilizer.LocalProjectorExtension
