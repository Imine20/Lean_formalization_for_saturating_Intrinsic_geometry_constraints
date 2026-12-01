import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic

/-! Exact ordered band-edge inequalities from finite spectral multiplicity.
Reversal explicitly converts the library's decreasing convention to the
manuscript's increasing eigenvalue convention. -/
namespace GenericStabilizer.OrderedBandEdges
open scoped BigOperators
open Classical
noncomputable section
variable {N : ℕ}

def ascending (e : Fin N → ℝ) : Fin N → ℝ := fun i => e i.rev

theorem ascending_monotone (e : Fin N → ℝ) (he : Antitone e) : Monotone (ascending e) :=
  fun _ _ h => he (Fin.rev_anti h)

theorem ascending_band_count (e : Fin N → ℝ) (a b : ℝ) :
    (Finset.univ.filter (fun i => a ≤ ascending e i ∧ ascending e i ≤ b)).card =
      (Finset.univ.filter (fun i => a ≤ e i ∧ e i ≤ b)).card := by
  apply Finset.card_bij (fun i _ => i.rev)
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  · intro i hi j hj hij
    exact Fin.rev_injective hij
  · intro j hj
    refine ⟨j.rev,?_,Fin.rev_rev j⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    simpa only [ascending,Fin.rev_rev] using (Finset.mem_filter.mp hj).2

theorem value_le_of_index_lt_count (e : Fin N → ℝ) (he : Monotone e) (b : ℝ)
    (i : Fin N) (hi : i.val < (Finset.univ.filter (fun j => e j ≤ b)).card) :
    e i ≤ b := by
  by_contra hn
  have hsub : Finset.univ.filter (fun j => e j ≤ b) ⊆ Finset.Iio i := by
    intro j hj
    apply Finset.mem_Iio.mpr
    by_contra hji
    have hij : i ≤ j := le_of_not_gt hji
    exact hn ((he hij).trans (Finset.mem_filter.mp hj).2)
  have hcard := Finset.card_le_card hsub
  rw [Fin.card_Iio] at hcard
  omega

theorem value_gt_of_count_le_index (e : Fin N → ℝ) (he : Monotone e) (b : ℝ)
    (i : Fin N) (hi : (Finset.univ.filter (fun j => e j ≤ b)).card ≤ i.val) :
    b < e i := by
  by_contra hn
  have hei : e i ≤ b := le_of_not_gt hn
  have hsub : Finset.Iic i ⊆ Finset.univ.filter (fun j => e j ≤ b) := by
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(he (Finset.mem_Iic.mp hj)).trans hei⟩
  have hcard := Finset.card_le_card hsub
  rw [Fin.card_Iic] at hcard
  omega

/-- With exactly r low eigenvalues, these are the actual first, r-th and
(r+1)-st entries in increasing order, using Lean's zero-based indices. -/
theorem ordered_band_edges (e : Fin N → ℝ) (he : Monotone e)
    (a b g : ℝ) (hab : a ≤ b) (hbg : b < g)
    (hsplit : ∀ i, (a ≤ e i ∧ e i ≤ b) ∨ g ≤ e i)
    (r : ℕ) (hr0 : 0 < r) (hrN : r < N)
    (hcount : (Finset.univ.filter (fun i => a ≤ e i ∧ e i ≤ b)).card = r) :
    e ⟨r-1,by omega⟩ - e ⟨0,by omega⟩ ≤ b-a ∧
      g-b ≤ e ⟨r,hrN⟩ - e ⟨r-1,by omega⟩ := by
  have hlow (i : Fin N) : a ≤ e i := by
    rcases hsplit i with h | h
    · exact h.1
    · exact hab.trans (hbg.le.trans h)
  have hfilter : Finset.univ.filter (fun i => a ≤ e i ∧ e i ≤ b) =
      Finset.univ.filter (fun i => e i ≤ b) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨And.right,fun h => ⟨hlow i,h⟩⟩
  rw [hfilter] at hcount
  have hlast : e ⟨r-1,by omega⟩ ≤ b :=
    value_le_of_index_lt_count e he b ⟨r-1,by omega⟩ (by simpa only [hcount] using Nat.sub_lt hr0 (by omega : 0 < 1))
  have hnext : b < e ⟨r,hrN⟩ :=
    value_gt_of_count_le_index e he b ⟨r,hrN⟩ (by rw [hcount])
  have hnext' : g ≤ e ⟨r,hrN⟩ := by
    rcases hsplit ⟨r,hrN⟩ with h | h
    · exact False.elim ((not_le_of_gt hnext) h.2)
    · exact h
  constructor
  · linarith [hlow ⟨0,by omega⟩]
  · linarith

/-- Direct band width and gap in the manuscript's increasing convention. -/
theorem ascending_stability_edges (e : Fin N → ℝ) (he : Antitone e)
    (c eps W : ℝ) (heps : 0 ≤ eps) (hsep : 2*eps < 1-W)
    (hsplit : ∀ i, (c-eps ≤ e i ∧ e i ≤ c+eps) ∨ c+1-W-eps ≤ e i)
    (r : ℕ) (hr0 : 0 < r) (hrN : r < N)
    (hcount : (Finset.univ.filter (fun i => c-eps ≤ e i ∧ e i ≤ c+eps)).card = r) :
    ascending e ⟨r-1,by omega⟩ - ascending e ⟨0,by omega⟩ ≤ 2*eps ∧
      1-W-2*eps ≤ ascending e ⟨r,hrN⟩ - ascending e ⟨r-1,by omega⟩ := by
  have hh := ordered_band_edges (ascending e) (ascending_monotone e he)
    (c-eps) (c+eps) (c+1-W-eps) (by linarith) (by linarith)
    (fun i => hsplit i.rev) r hr0 hrN ((ascending_band_count e (c-eps) (c+eps)).trans hcount)
  constructor <;> linarith [hh.1,hh.2]

end
end GenericStabilizer.OrderedBandEdges
