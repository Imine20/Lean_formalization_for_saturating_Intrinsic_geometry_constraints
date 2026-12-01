import IntrinsicCapacity.FunctionalKernelElimination

namespace CSSHilbert.FunctionalKernelSum
open scoped BigOperators
open Classical
noncomputable section
variable {ι V : Type*} [DecidableEq ι] [Fintype ι] [Fintype V]

/-- Every finite partial functional graph has a vertex of incoming degree at
most one. Summing that vertex uses at most two kernel factors. -/
theorem edgeProduct_sum_le (K : V → V → ℝ)
    (hK : ∀ a b, 0 ≤ K a b) (hsymm : ∀ a b, K a b = K b a)
    (C : ℝ) (hC : 1 ≤ C)
    (hrow : ∀ a, (∑ y, (K y a)^2) ≤ (Fintype.card V : ℝ)*C)
    (hn : 0 < Fintype.card V) (f : ι → ι) (S : Finset ι)
    (hf : ∀ j ∈ S, f j ≠ j) :
    (∑ x : ι → V, edgeProduct K f S x) ≤
      (Fintype.card V : ℝ)^(Fintype.card ι) * C^S.card := by
  revert hf
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hf
    by_cases hempty : S = ∅
    · subst S
      simp [edgeProduct, Fintype.card_fun]
    · obtain ⟨i,hi,hinc⟩ := exists_small_incoming f S (Finset.nonempty_iff_ne_empty.mpr hempty)
      have hsmall := ih (S.erase i) (Finset.erase_ssubset hi)
        (fun j hj => hf j (Finset.mem_of_mem_erase hj))
      have hloc := Finset.sum_le_sum (fun x (_ : x ∈ (Finset.univ : Finset (ι → V))) =>
        edgeProduct_update_sum_le K hK hsymm C hC hrow f S hf i hi hinc x)
      rw [sum_update_average] at hloc
      rw [← Finset.mul_sum] at hloc
      have hn0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
      have hh : (∑ x : ι → V, edgeProduct K f S x) ≤
          C * ∑ x : ι → V, edgeProduct K f (S.erase i) x := by
        apply (mul_le_mul_iff_right₀ hn0).mp
        simpa only [mul_assoc] using hloc
      calc
        _ ≤ C * ∑ x : ι → V, edgeProduct K f (S.erase i) x := hh
        _ ≤ C * ((Fintype.card V : ℝ)^(Fintype.card ι) * C^(S.erase i).card) :=
          mul_le_mul_of_nonneg_left hsmall (by linarith)
        _ = _ := by
          rw [← Finset.card_erase_add_one hi, pow_succ]
          ring

/-- Actual neighbor choices, including coincident observation vertices, may
depend on the tuple. The number of choices depends only on its length. -/
theorem neighbor_product_sum_le (K : V → V → ℝ)
    (hK : ∀ a b, 0 ≤ K a b) (hsymm : ∀ a b, K a b = K b a)
    (C : ℝ) (hC : 1 ≤ C)
    (hrow : ∀ a, (∑ y, (K y a)^2) ≤ (Fintype.card V : ℝ)*C)
    (hn : 0 < Fintype.card V)
    (g : (ι → V) → ι → ℝ)
    (hchoice : ∀ x i, ∃ j, j ≠ i ∧ g x i = K (x i) (x j)) :
    (∑ x : ι → V, ∏ i, g x i) ≤
      (Fintype.card ι : ℝ)^(Fintype.card ι) *
      (Fintype.card V : ℝ)^(Fintype.card ι) * C^(Fintype.card ι) := by
  let choices : Finset (ι → ι) := Finset.univ.filter (fun f => ∀ i, f i ≠ i)
  have hpoint (x : ι → V) :
      (∏ i, g x i) ≤ ∑ f ∈ choices, edgeProduct K f Finset.univ x := by
    choose f hf he using hchoice x
    have hmem : f ∈ choices := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩
    have heq : (∏ i, g x i) = edgeProduct K f Finset.univ x := by
      simp only [edgeProduct, Finset.mem_univ, ite_true]
      exact Finset.prod_congr rfl (fun i _ => he i)
    rw [heq]
    exact Finset.single_le_sum (fun f _ => edgeProduct_nonneg K hK f Finset.univ x) hmem
  have hcard : (choices.card : ℝ) ≤ (Fintype.card ι : ℝ)^(Fintype.card ι) := by
    have hh := Finset.card_le_card (Finset.filter_subset (fun f : ι → ι => ∀ i, f i ≠ i) Finset.univ)
    simpa only [choices, Finset.card_univ, Fintype.card_fun, Nat.cast_pow] using
      (by exact_mod_cast hh : ((Finset.univ.filter (fun f : ι → ι => ∀ i, f i ≠ i)).card : ℝ) ≤
        (Fintype.card (ι → ι) : ℝ))
  calc
    _ ≤ ∑ x : ι → V, ∑ f ∈ choices, edgeProduct K f Finset.univ x :=
      Finset.sum_le_sum (fun x _ => hpoint x)
    _ = ∑ f ∈ choices, ∑ x : ι → V, edgeProduct K f Finset.univ x := Finset.sum_comm
    _ ≤ ∑ _f ∈ choices, (Fintype.card V : ℝ)^(Fintype.card ι) * C^(Fintype.card ι) := by
      apply Finset.sum_le_sum
      intro f hf
      simpa only [Finset.card_univ] using edgeProduct_sum_le K hK hsymm C hC hrow hn f Finset.univ
        (fun j _ => (Finset.mem_filter.mp hf).2 j)
    _ = (choices.card : ℝ)*((Fintype.card V : ℝ)^(Fintype.card ι) * C^(Fintype.card ι)) := by simp
    _ ≤ _ := by
      have h0 : 0 ≤ (Fintype.card V : ℝ)^(Fintype.card ι) * C^(Fintype.card ι) := by
        have hc0 : 0 ≤ C := by linarith
        positivity
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hcard h0

end
end CSSHilbert.FunctionalKernelSum
