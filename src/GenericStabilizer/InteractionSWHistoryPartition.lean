import GenericStabilizer.PerturbationScalarHistory

/-! Exact finite separation of old and recent physical history layers. -/
namespace GenericStabilizer.InteractionSWHistoryAlgebra
open PerturbationScalarFlow
open scoped BigOperators Classical
noncomputable section

theorem history_partition_bound (m : ℕ) (F A B : ℕ → ℝ)
    (hA0 : ∀ i ∈ oldIndices m, 0 ≤ A i)
    (hA : ∀ i < m, 2 * i ≤ m → F i ≤ A i)
    (hB : ∀ i < m, m < 2 * i → F i ≤ B i) :
    (∑ i ∈ Finset.range m, F i) ≤
      (∑ i ∈ oldIndices m, A i) + ∑ i ∈ lateIndices m, B i := by
  let E := (Finset.range m).filter (fun i => 2 * i ≤ m)
  have heq : E ∪ lateIndices m = Finset.range m := by
    ext i
    simp only [E, lateIndices, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    omega
  have hd : Disjoint E (lateIndices m) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have he := (Finset.mem_filter.mp hi).2
    have hl := (Finset.mem_filter.mp hj).2
    omega
  have hsub : E ⊆ oldIndices m := by
    intro i hi
    obtain ⟨him, hie⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
      have := Finset.mem_range.mp him; omega), hie⟩
  calc
    _ = (∑ i ∈ E, F i) + ∑ i ∈ lateIndices m, F i := by
      rw [← Finset.sum_union hd, heq]
    _ ≤ (∑ i ∈ E, A i) + ∑ i ∈ lateIndices m, B i := by
      apply add_le_add
      · exact Finset.sum_le_sum (fun i hi => hA i
          (Finset.mem_range.mp (Finset.mem_filter.mp hi).1) (Finset.mem_filter.mp hi).2)
      · exact Finset.sum_le_sum (fun i hi => hB i
          (Finset.mem_range.mp (Finset.mem_filter.mp hi).1) (Finset.mem_filter.mp hi).2)
    _ ≤ _ := add_le_add (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i hi hn => hA0 i hi)) le_rfl

end
end GenericStabilizer.InteractionSWHistoryAlgebra
