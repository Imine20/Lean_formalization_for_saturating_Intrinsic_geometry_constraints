import GenericStabilizer.InteractionWeightedContact
import GenericStabilizer.CheckHamiltonianLocalSupport

/-! Multiple actual syndrome seeds and their exact full-list cardinality bound. -/
namespace GenericStabilizer.InteractionWeightedContact
open CSSHilbert FractionalDimension InteractionWeightedOverlap
open CoherentPauliLift.LocalSupport
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {ι σ : Type*} [Fintype ι]

/-- Every eligible term is charged to one real seed, while overcounting is harmless. -/
theorem eligible_weight_le_seed_kernel (κ' κ : ℝ) (hκ : κ' ≤ κ)
    (S : ι → Finset (Fin n)) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (reachable : Fin n → Fin n → Prop) (dist : Fin n → Fin n → ℕ) (v B Ck : ℝ)
    (hB0 : 0 ≤ B) (hB : ∀ y, weightedStrength κ S w y ≤ B)
    (seed : Finset σ) (site : σ → Fin n)
    (hkernel : ∀ z ∈ seed, (∑ y : Fin n, if reachable (site z) y then
      Real.exp (-(κ - κ') * v * (dist (site z) y : ℝ)) else 0) ≤ Ck)
    (eligible : ι → Prop)
    (hcontact : ∀ i, eligible i → ∃ z ∈ seed, Contact (S i) reachable dist v (site z)) :
    (∑ i : ι, if eligible i then Real.exp (κ' * (S i).card) * w i else 0) ≤
      (seed.card : ℝ) * B * Ck := by
  have hrow (i : ι) :
      (if eligible i then Real.exp (κ' * (S i).card) * w i else 0) ≤
      ∑ z ∈ seed, if Contact (S i) reachable dist v (site z) then
        Real.exp (κ' * (S i).card) * w i else 0 := by
    have hn (z : σ) : 0 ≤ (if Contact (S i) reachable dist v (site z) then
        Real.exp (κ' * (S i).card) * w i else 0) := by
      split_ifs
      · exact mul_nonneg (Real.exp_pos _).le (hw i)
      · exact le_refl _
    by_cases hi : eligible i
    · obtain ⟨z, hz, hc⟩ := hcontact i hi
      rw [if_pos hi]
      simpa only [if_pos hc] using Finset.single_le_sum (fun x hx => hn x) hz
    · rw [if_neg hi]
      exact Finset.sum_nonneg (fun z hz => hn z)
  calc
    _ ≤ ∑ i : ι, ∑ z ∈ seed, if Contact (S i) reachable dist v (site z) then
        Real.exp (κ' * (S i).card) * w i else 0 :=
      Finset.sum_le_sum (fun i hi => hrow i)
    _ = ∑ z ∈ seed, contactWeight κ' S w reachable dist v (site z) := by
      rw [Finset.sum_comm]
      rfl
    _ ≤ ∑ z ∈ seed, B * Ck := by
      apply Finset.sum_le_sum
      intro z hz
      exact (contactWeight_le_kernel κ' κ hκ S w hw reachable dist v B hB (site z)).trans
        (mul_le_mul_of_nonneg_left (hkernel z hz) hB0)
    _ = (seed.card : ℝ) * B * Ck := by
      rw [Finset.sum_const, nsmul_eq_mul]
      ring

/-- Keep each actual original syndrome-check index, including repeated checks. -/
def syndromeSeeds {C : BinaryStabilizer n} (G : GeneratingPresentation C)
    (u : Finset (Fin G.generatorCount)) : Finset (Σ _ : Fin G.generatorCount, Fin n) :=
  u.sigma (checkSupport G)

@[simp] theorem mem_syndromeSeeds {C : BinaryStabilizer n} (G : GeneratingPresentation C)
    (u : Finset (Fin G.generatorCount)) (j : Fin G.generatorCount) (x : Fin n) :
    Sigma.mk j x ∈ syndromeSeeds G u ↔ j ∈ u ∧ x ∈ checkSupport G j := by
  simp [syndromeSeeds]

/-- The physical seed count is bounded by check weight times syndrome size. -/
theorem card_syndromeSeeds_le {C : BinaryStabilizer n} (G : GeneratingPresentation C)
    (u : Finset (Fin G.generatorCount)) (Delta : ℕ)
    (hweight : ∀ j, pauliWeight (G.generator j) ≤ Delta) :
    (syndromeSeeds G u).card ≤ u.card * Delta := by
  rw [syndromeSeeds, Finset.card_sigma]
  calc
    _ ≤ ∑ j ∈ u, Delta := Finset.sum_le_sum (fun j hj => hweight j)
    _ = _ := by simp [nsmul_eq_mul]

end
end GenericStabilizer.InteractionWeightedContact
