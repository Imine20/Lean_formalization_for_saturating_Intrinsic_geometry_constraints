import IntrinsicCapacity.FunctionalKernelSum

namespace CSSHilbert.FunctionalKernelSum
open scoped BigOperators
open Classical
noncomputable section
variable {ι V : Type*} [DecidableEq ι]

theorem edgeProduct_update_split (K : V → V → ℝ) (f : ι → ι)
    (S : Finset ι) (hf : ∀ j ∈ S, f j ≠ j) (i : ι) (hi : i ∈ S)
    (x : ι → V) (y : V) :
    edgeProduct K f S (Function.update x i y) =
      edgeProduct K f (S.erase i) x *
        (if f i ∈ S.erase i then K y (x (f i)) else 1) *
        ∏ j ∈ incoming f S i, K (x j) y := by
  have hself := hf i hi
  have hfilter : (S.erase i).filter (fun j => f j = i) = incoming f S i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_erase, incoming]
    constructor
    · rintro ⟨⟨hj,hs⟩,he⟩
      exact ⟨hs,he⟩
    · rintro ⟨hs,he⟩
      exact ⟨⟨by intro h; subst j; exact hself he,hs⟩,he⟩
  have hrest :
      (∏ j ∈ S.erase i, if f j ∈ S then
        K (Function.update x i y j) (Function.update x i y (f j)) else 1) =
      edgeProduct K f (S.erase i) x * ∏ j ∈ incoming f S i, K (x j) y := by
    calc
      _ = ∏ j ∈ S.erase i,
          (if f j ∈ S.erase i then K (x j) (x (f j)) else 1) *
          (if f j = i then K (x j) y else 1) := by
        apply Finset.prod_congr rfl
        intro j hj
        have hji := (Finset.mem_erase.mp hj).1
        by_cases hfi : f j = i
        · simp [hfi,hi,hji]
        · by_cases hmem : f j ∈ S
          · simp [hfi,hmem,hji,Finset.mem_erase]
          · simp [hfi,hmem,hji,Finset.mem_erase]
      _ = _ := by
        rw [Finset.prod_mul_distrib]
        change edgeProduct K f (S.erase i) x * _ = _
        congr 1
        rw [← Finset.prod_filter, hfilter]
  change (∏ j ∈ S, if f j ∈ S then K (Function.update x i y j) (Function.update x i y (f j)) else 1) = _
  rw [← Finset.prod_erase_mul _ _ hi]
  rw [hrest]
  have hown :
      (if f i ∈ S then K (Function.update x i y i) (Function.update x i y (f i)) else 1) =
      (if f i ∈ S.erase i then K y (x (f i)) else 1) := by
    simp [hself,Finset.mem_erase]
  rw [hown]
  ring

theorem incident_sum_le [Fintype V] (K : V → V → ℝ) (C : ℝ) (hC : 1 ≤ C)
    (hrow : ∀ a, (∑ y, (K y a)^2) ≤ (Fintype.card V : ℝ)*C)
    (out : Prop) [Decidable out] (a : V) (T : Finset ι) (hT : T.card ≤ 1)
    (x : ι → V) :
    (∑ y : V, (if out then K y a else 1) * ∏ j ∈ T, K y (x j)) ≤
      (Fintype.card V : ℝ)*C := by
  by_cases ht : T.Nonempty
  · obtain ⟨j,hj⟩ := ht
    have he : T = {j} := by
      ext k
      constructor
      · intro hk
        exact Finset.mem_singleton.mpr (Finset.card_le_one.mp hT k hk j hj)
      · intro hk
        simpa only [Finset.mem_singleton.mp hk] using hj
    rw [he]
    by_cases hout : out
    · simpa [hout] using kernel_pair_sum_le K C hrow a (x j)
    · simpa [hout] using kernel_row_le K C hC hrow (x j)
  · rw [Finset.not_nonempty_iff_eq_empty.mp ht]
    by_cases hout : out
    · simpa [hout] using kernel_row_le K C hC hrow a
    · simp only [hout, ite_false, Finset.prod_empty, mul_one, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      simpa using mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg (Fintype.card V) : (0 : ℝ) ≤ _)

theorem edgeProduct_update_sum_le [Fintype V] (K : V → V → ℝ)
    (hK : ∀ a b, 0 ≤ K a b) (hsymm : ∀ a b, K a b = K b a)
    (C : ℝ) (hC : 1 ≤ C)
    (hrow : ∀ a, (∑ y, (K y a)^2) ≤ (Fintype.card V : ℝ)*C)
    (f : ι → ι) (S : Finset ι) (hf : ∀ j ∈ S, f j ≠ j)
    (i : ι) (hi : i ∈ S) (hinc : (incoming f S i).card ≤ 1) (x : ι → V) :
    (∑ y : V, edgeProduct K f S (Function.update x i y)) ≤
      ((Fintype.card V : ℝ)*C) * edgeProduct K f (S.erase i) x := by
  simp only [edgeProduct_update_split K f S hf i hi x]
  have hflip : ∀ y : V, (∏ j ∈ incoming f S i, K (x j) y) =
      ∏ j ∈ incoming f S i, K y (x j) := by
    intro y
    exact Finset.prod_congr rfl (fun j _ => hsymm (x j) y)
  simp only [hflip, mul_assoc, ← Finset.mul_sum]
  have h := mul_le_mul_of_nonneg_left
    (incident_sum_le K C hC hrow (f i ∈ S.erase i) (x (f i)) (incoming f S i) hinc x)
    (edgeProduct_nonneg K hK f (S.erase i) x)
  simpa only [mul_assoc, mul_left_comm, mul_comm] using h

end
end CSSHilbert.FunctionalKernelSum
