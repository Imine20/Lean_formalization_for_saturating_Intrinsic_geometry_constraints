import GenericStabilizer.CheckGenerationLocalization
import GenericStabilizer.CheckHamiltonianSWLocalSupport

/-! Complete local-generation output in the original indexed presentation.
The graph neighborhood contains every physical site of every selected check. -/
namespace GenericStabilizer.CheckGeneration
open FractionalDimension CSSHilbert.OperatorSpread
open CoherentPauliLift.LocalSupport
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {C : BinaryStabilizer n}

/-- A natural-number soundness bound yields the real cutoff used in estimates. -/
theorem quadraticGeneration_of_nat_bound (G : GeneratingPresentation C)
    (A K L : ℕ) (hK : 0 < K)
    (hgen : ∀ p ∈ C.stabilizer, K * pauliWeight p < L →
      ∃ T : Finset (Fin G.generatorCount),
        T.card ≤ A * pauliWeight p ^ 2 ∧ p = ∑ j ∈ T, G.generator j) :
    HasQuadraticGeneration G (A : ℝ) ((L : ℝ) / K) := by
  intro p hp hw
  have hkR : (0 : ℝ) < K := by exact_mod_cast hK
  have hsmall : K * pauliWeight p < L := by
    have he := (lt_div_iff₀ hkR).mp hw
    have he' : (K : ℝ) * (pauliWeight p : ℝ) < L := by nlinarith
    exact_mod_cast he'
  obtain ⟨T, hc, he⟩ := hgen p hp hsmall
  refine ⟨T, he.symm, ?_⟩
  exact_mod_cast hc

/-- One minimal representation obeys both the quadratic size bound and the
linear-radius localization, with no change of generating list. -/
theorem exists_local_generation (G : GeneratingPresentation C)
    {A cutoff : ℝ} (hA : 0 < A) (hgen : HasQuadraticGeneration G A cutoff)
    (Delta : ℕ) (hD : 0 < Delta)
    (hweight : ∀ j : Fin G.generatorCount, pauliWeight (G.generator j) ≤ Delta)
    (p : Pauli n) (hp : p ∈ C.stabilizer) (S : Finset (Fin n))
    (hs : Supported p S) (hw : (pauliWeight p : ℝ) < cutoff)
    (R : ℕ) (hR : (pauliWeight p : ℝ) <
      QuadraticFillingRecurrence.speed A Delta * ((R : ℝ)+1)) :
    ∃ T : Finset (Fin G.generatorCount),
      checkSum G T = p ∧ Minimal G T ∧
      (T.card : ℝ) ≤ A * (pauliWeight p : ℝ)^2 ∧
      T ⊆ containedChecks G (graphNeighborhood G.graph S R) := by
  obtain ⟨T0, h0, _⟩ := hgen p hp hw
  obtain ⟨T, hT0, hT, _⟩ := exists_minimal G T0
  have he : checkSum G T = p := hT0.trans h0
  refine ⟨T, he, hT, ?_, ?_⟩
  · simpa only [he] using hT.real_card_bound hgen (by simpa only [he] using hw)
  · intro j hj
    apply (mem_containedChecks G _ j).mpr
    intro v hv
    have hseed : ∃ i ∈ T, nonidentityAt (G.generator i) v :=
      ⟨j, hj, (mem_checkSupport G j v).mp hv⟩
    obtain ⟨q, hq, hd⟩ := hT.site_near_sum hA hgen Delta hD hweight
      (by simpa only [he] using hw) v R hseed (by simpa only [he] using hR)
    apply mem_graphNeighborhood.mpr
    refine ⟨q, supported_nonidentity_mem hs (by simpa only [he] using hq), ?_⟩
    simpa only [SimpleGraph.edist_comm] using hd

/-- A common radius works for every stabilizer supported in the same region. -/
theorem local_generation_of_card (G : GeneratingPresentation C)
    {A cutoff : ℝ} (hA : 0 < A) (hgen : HasQuadraticGeneration G A cutoff)
    (Delta : ℕ) (hD : 0 < Delta)
    (hweight : ∀ j : Fin G.generatorCount, pauliWeight (G.generator j) ≤ Delta)
    (S : Finset (Fin n)) (hS : (S.card : ℝ) < cutoff)
    (R : ℕ) (hR : (S.card : ℝ) <
      QuadraticFillingRecurrence.speed A Delta * ((R : ℝ)+1)) :
    ∀ p ∈ C.stabilizer, Supported p S →
      ∃ T : Finset (Fin G.generatorCount),
        checkSum G T = p ∧ T ⊆ containedChecks G (graphNeighborhood G.graph S R) := by
  intro p hp hps
  have hw : (pauliWeight p : ℝ) ≤ S.card := by
    exact_mod_cast pauliWeight_le_card_of_supported hps
  obtain ⟨T, he, _, _, hl⟩ := exists_local_generation G hA hgen Delta hD hweight
    p hp S hps (hw.trans_lt hS) R (hw.trans_lt hR)
  exact ⟨T, he, hl⟩

end
end GenericStabilizer.CheckGeneration
