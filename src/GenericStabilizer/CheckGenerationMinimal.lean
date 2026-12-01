import GenericStabilizer.CheckHamiltonianLocalSupport
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Order.Interval.Finset.Nat

/-! Minimal actual check representations and the replacement principle.
Indices, including repetitions and identities, are retained throughout. -/
namespace GenericStabilizer.CheckGeneration
open FractionalDimension
open scoped BigOperators Classical symmDiff
noncomputable section
variable {n : ℕ} {C : BinaryStabilizer n}

def checkSum (G : GeneratingPresentation C) (T : Finset (Fin G.generatorCount)) : Pauli n :=
  ∑ j ∈ T, G.generator j

def Minimal (G : GeneratingPresentation C) (T : Finset (Fin G.generatorCount)) : Prop :=
  ∀ S : Finset (Fin G.generatorCount), checkSum G S = checkSum G T → T.card ≤ S.card

theorem checkSum_mem (G : GeneratingPresentation C) (T : Finset (Fin G.generatorCount)) :
    checkSum G T ∈ C.stabilizer :=
  Submodule.sum_mem _ (fun j _ => G.generator_mem j)

theorem checkSum_univ_ite (G : GeneratingPresentation C) (T : Finset (Fin G.generatorCount)) :
    checkSum G T = ∑ j : Fin G.generatorCount, if j ∈ T then G.generator j else 0 := by
  simp [checkSum]

theorem checkSum_symmDiff (G : GeneratingPresentation C)
    (T S : Finset (Fin G.generatorCount)) :
    checkSum G (T ∆ S) = checkSum G T + checkSum G S := by
  rw [checkSum_univ_ite, checkSum_univ_ite, checkSum_univ_ite, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases ht : j ∈ T <;> by_cases hs : j ∈ S <;>
    simp only [Finset.mem_symmDiff, ht, hs, not_true_eq_false, not_false_eq_true,
      and_self, true_and, false_and, or_self, true_or, false_or, ↓reduceIte, zero_add, add_zero]
  ext q <;> exact (CharTwo.add_self_eq_zero _).symm

theorem checkSum_sdiff_add (G : GeneratingPresentation C)
    {T U : Finset (Fin G.generatorCount)} (hU : U ⊆ T) :
    checkSum G (T \ U) + checkSum G U = checkSum G T := by
  simp only [checkSum_univ_ite, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hu : j ∈ U
  · have ht := hU hu
    simp [hu, ht]
  · by_cases ht : j ∈ T <;> simp [hu, ht]

theorem symmDiff_card_le {i : Type*} [DecidableEq i] (T S : Finset i) :
    (T ∆ S).card ≤ T.card + S.card :=
  (Finset.card_le_card (Finset.symmDiff_subset_union)).trans (Finset.card_union_le _ _)

/-- Every represented element has a minimum-length representation in the same list. -/
theorem exists_minimal (G : GeneratingPresentation C) (T0 : Finset (Fin G.generatorCount)) :
    ∃ T : Finset (Fin G.generatorCount),
      checkSum G T = checkSum G T0 ∧ Minimal G T ∧ T.card ≤ T0.card := by
  let candidates : Finset (Finset (Fin G.generatorCount)) :=
    Finset.univ.filter (fun T => checkSum G T = checkSum G T0)
  have h0 : T0 ∈ candidates := by simp [candidates]
  obtain ⟨T, hT, hmin⟩ := candidates.exists_min_image Finset.card ⟨T0, h0⟩
  have he : checkSum G T = checkSum G T0 := (Finset.mem_filter.mp hT).2
  refine ⟨T, he, ?_, hmin T0 h0⟩
  intro S hS
  exact hmin S (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS.trans he⟩)

/-- Replacing any shorter subword would shorten the full word by symmetric difference. -/
theorem Minimal.subset {G : GeneratingPresentation C}
    {T U : Finset (Fin G.generatorCount)} (hT : Minimal G T) (hU : U ⊆ T) :
    Minimal G U := by
  intro S hS
  have hsame : checkSum G ((T \ U) ∆ S) = checkSum G T := by
    rw [checkSum_symmDiff, hS, checkSum_sdiff_add G hU]
  have hmin := hT _ hsame
  have hcard := symmDiff_card_le (T \ U) S
  have hsplit := Finset.card_sdiff_add_card_eq_card hU
  omega

theorem Minimal.eq_empty_of_sum_zero {G : GeneratingPresentation C}
    {T : Finset (Fin G.generatorCount)} (hT : Minimal G T) (hzero : checkSum G T = 0) :
    T = ∅ := by
  have hc := hT ∅ (by simpa [checkSum] using hzero.symm)
  simpa using hc

/-- A proved generation bound applies to every subset of a minimal word. -/
theorem Minimal.subset_card_bound {G : GeneratingPresentation C}
    {T U : Finset (Fin G.generatorCount)} (hT : Minimal G T) (hU : U ⊆ T)
    (B : ℕ) (hgen : ∃ S : Finset (Fin G.generatorCount),
      checkSum G S = checkSum G U ∧ S.card ≤ B) : U.card ≤ B := by
  obtain ⟨S, hS, hB⟩ := hgen
  exact ((hT.subset hU) S hS).trans hB

end
end GenericStabilizer.CheckGeneration
