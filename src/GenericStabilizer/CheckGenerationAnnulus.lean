import GenericStabilizer.CheckGenerationMinimal
import IntrinsicCapacity.CapacityMetric

/-! The boundary of a partial minimal check word lies on the next actual graph
layer, away from the original Pauli support. No graph embedding or localization
of the chosen word is assumed. -/
namespace GenericStabilizer.CheckGeneration
open FractionalDimension
open CoherentPauliLift.LocalSupport
open scoped BigOperators Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} {C : BinaryStabilizer n}

def atSite (q : Fin n) : Pauli n →ₗ[F2] (F2 × F2) where
  toFun p := (p.1 q, p.2 q)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem nonidentityAt_iff_atSite_ne_zero (p : Pauli n) (q : Fin n) :
    nonidentityAt p q ↔ atSite q p ≠ 0 := by
  change (p.1 q ≠ 0 ∨ p.2 q ≠ 0) ↔ (p.1 q, p.2 q) ≠ (0, 0)
  simp only [ne_eq, Prod.mk.injEq, not_and_or]

theorem atSite_zero_of_not_nonidentity {p : Pauli n} {q : Fin n}
    (h : ¬nonidentityAt p q) : atSite q p = 0 := by
  by_contra hn
  exact h ((nonidentityAt_iff_atSite_ne_zero p q).mpr hn)

theorem nonidentity_checkSum_has_member (G : GeneratingPresentation C)
    (T : Finset (Fin G.generatorCount)) (q : Fin n)
    (hq : nonidentityAt (checkSum G T) q) :
    ∃ j ∈ T, nonidentityAt (G.generator j) q := by
  by_contra h
  push Not at h
  have hz : atSite q (checkSum G T) = 0 := by
    simp only [checkSum, map_sum]
    exact Finset.sum_eq_zero (fun j hj => atSite_zero_of_not_nonidentity (h j hj))
  exact (nonidentityAt_iff_atSite_ne_zero _ _).mp hq hz

theorem nonidentity_remainder (G : GeneratingPresentation C)
    {T U : Finset (Fin G.generatorCount)} (hU : U ⊆ T) (q : Fin n)
    (hp : ¬nonidentityAt (checkSum G T) q)
    (hu : nonidentityAt (checkSum G U) q) :
    nonidentityAt (checkSum G (T \ U)) q := by
  by_contra hr
  have he := congrArg (atSite q) (checkSum_sdiff_add G hU)
  rw [map_add, atSite_zero_of_not_nonidentity hr, zero_add,
    atSite_zero_of_not_nonidentity hp] at he
  exact (nonidentityAt_iff_atSite_ne_zero _ _).mp hu he

/-- Checks in the original word whose actual support meets the radius-r ball. -/
def nearChecks (G : GeneratingPresentation C) (T : Finset (Fin G.generatorCount))
    (v : Fin n) (r : ℕ) : Finset (Fin G.generatorCount) :=
  T.filter (fun j => ∃ q : Fin n, nonidentityAt (G.generator j) q ∧
    G.graph.edist v q ≤ (r : ℕ∞))

@[simp] theorem mem_nearChecks (G : GeneratingPresentation C)
    (T : Finset (Fin G.generatorCount)) (v : Fin n) (r : ℕ) (j : Fin G.generatorCount) :
    j ∈ nearChecks G T v r ↔ j ∈ T ∧ ∃ q : Fin n,
      nonidentityAt (G.generator j) q ∧ G.graph.edist v q ≤ (r : ℕ∞) := by
  simp [nearChecks]

theorem nearChecks_subset (G : GeneratingPresentation C)
    (T : Finset (Fin G.generatorCount)) (v : Fin n) (r : ℕ) :
    nearChecks G T v r ⊆ T := Finset.filter_subset _ _

theorem nearChecks_mono (G : GeneratingPresentation C)
    (T : Finset (Fin G.generatorCount)) (v : Fin n) {r s : ℕ} (hrs : r ≤ s) :
    nearChecks G T v r ⊆ nearChecks G T v s := by
  intro j hj
  obtain ⟨hjT, q, hq, hd⟩ := (mem_nearChecks G T v r j).mp hj
  exact (mem_nearChecks G T v s j).mpr ⟨hjT, q, hq, hd.trans (by exact_mod_cast hrs)⟩

theorem selected_check_close (G : GeneratingPresentation C)
    (T : Finset (Fin G.generatorCount)) (v : Fin n) (r : ℕ)
    (j : Fin G.generatorCount) (hj : j ∈ nearChecks G T v r)
    (q : Fin n) (hq : nonidentityAt (G.generator j) q) :
    G.graph.edist v q ≤ ((r+1 : ℕ) : ℕ∞) := by
  obtain ⟨_, z, hz, hd⟩ := (mem_nearChecks G T v r j).mp hj
  by_cases he : z = q
  · subst z
    exact hd.trans (by exact_mod_cast Nat.le_succ r)
  · have hadj : G.graph.Adj z q := ⟨he, j, hz, hq⟩
    have hball := CapacityMetric.mem_ambientBall_succ_of_adj G.graph v
      (CapacityMetric.mem_ambientBall.mpr hd) hadj
    exact CapacityMetric.mem_ambientBall.mp hball

/-- A nonzero site of the partial word outside the original support also meets
a newly selected check at the next layer. -/
theorem partial_support_next_layer (G : GeneratingPresentation C)
    (T : Finset (Fin G.generatorCount)) (v : Fin n) (r : ℕ) (q : Fin n)
    (hp : ¬nonidentityAt (checkSum G T) q)
    (hu : nonidentityAt (checkSum G (nearChecks G T v r)) q) :
    ∃ j ∈ nearChecks G T v (r+1) \ nearChecks G T v r,
      nonidentityAt (G.generator j) q := by
  obtain ⟨i, hi, hiq⟩ := nonidentity_checkSum_has_member G _ q hu
  have hclose := selected_check_close G T v r i hi q hiq
  have hrem := nonidentity_remainder G (nearChecks_subset G T v r) q hp hu
  obtain ⟨j, hj, hjq⟩ := nonidentity_checkSum_has_member G _ q hrem
  obtain ⟨hjT, hjold⟩ := Finset.mem_sdiff.mp hj
  refine ⟨j, Finset.mem_sdiff.mpr ⟨?_, hjold⟩, hjq⟩
  exact (mem_nearChecks G T v (r+1) j).mpr ⟨hjT, q, hjq, hclose⟩

/-- The actual partial Pauli weight is controlled by the newly entered checks.
The bound is for the unchanged original indexed word, not a graph surrogate. -/
theorem partial_weight_le_new_checks (G : GeneratingPresentation C)
    (T : Finset (Fin G.generatorCount)) (v : Fin n) (r Delta : ℕ)
    (hweight : ∀ j : Fin G.generatorCount, pauliWeight (G.generator j) ≤ Delta)
    (havoid : ∀ q : Fin n, G.graph.edist v q ≤ ((r+1 : ℕ) : ℕ∞) →
      ¬nonidentityAt (checkSum G T) q) :
    pauliWeight (checkSum G (nearChecks G T v r)) ≤
      Delta * (nearChecks G T v (r+1) \ nearChecks G T v r).card := by
  let new := nearChecks G T v (r+1) \ nearChecks G T v r
  have hsub : Finset.univ.filter (nonidentityAt (checkSum G (nearChecks G T v r))) ⊆
      new.biUnion (checkSupport G) := by
    intro q hq
    have hu := (Finset.mem_filter.mp hq).2
    obtain ⟨i, hi, hiq⟩ := nonidentity_checkSum_has_member G _ q hu
    have hc := selected_check_close G T v r i hi q hiq
    obtain ⟨j, hj, hjq⟩ := partial_support_next_layer G T v r q (havoid q hc) hu
    exact Finset.mem_biUnion.mpr ⟨j, hj, (mem_checkSupport G j q).mpr hjq⟩
  calc
    pauliWeight (checkSum G (nearChecks G T v r)) ≤ (new.biUnion (checkSupport G)).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ j ∈ new, (checkSupport G j).card := Finset.card_biUnion_le
    _ ≤ ∑ j ∈ new, Delta := Finset.sum_le_sum (fun j _ => hweight j)
    _ = Delta * new.card := by simp [Nat.mul_comm]

end
end GenericStabilizer.CheckGeneration
