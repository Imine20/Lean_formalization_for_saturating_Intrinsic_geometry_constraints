import IntrinsicCapacity.NearestKernelTuples
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Finite functional-graph elimination for second-moment kernel bounds. -/
namespace CSSHilbert.FunctionalKernelSum
open scoped BigOperators
open Classical
noncomputable section
variable {ι V : Type*} [DecidableEq ι]

def edgeProduct (K : V → V → ℝ) (f : ι → ι) (S : Finset ι) (x : ι → V) : ℝ :=
  ∏ j ∈ S, if f j ∈ S then K (x j) (x (f j)) else 1

def incoming (f : ι → ι) (S : Finset ι) (i : ι) : Finset ι :=
  S.filter (fun j => f j = i)

theorem edgeProduct_nonneg (K : V → V → ℝ) (hK : ∀ x y, 0 ≤ K x y)
    (f : ι → ι) (S : Finset ι) (x : ι → V) : 0 ≤ edgeProduct K f S x := by
  apply Finset.prod_nonneg
  intro j hj
  split_ifs
  · exact hK _ _
  · exact zero_le_one

theorem exists_small_incoming (f : ι → ι) (S : Finset ι) (hS : S.Nonempty) :
    ∃ i ∈ S, (incoming f S i).card ≤ 1 := by
  by_contra hn
  push_neg at hn
  have hsum : S.card * 2 ≤ ∑ i ∈ S, (incoming f S i).card := by
    calc
      _ = ∑ i ∈ S, 2 := by simp
      _ ≤ _ := Finset.sum_le_sum (fun i hi => by have h := hn i hi; omega)
  have he : (∑ i ∈ S, (incoming f S i).card) = (S.filter (fun j => f j ∈ S)).card :=
    Finset.sum_card_fiberwise_eq_card_filter S S f
  have hle := Finset.card_filter_le (s := S) (p := fun j => f j ∈ S)
  have hp := Finset.card_pos.mpr hS
  omega

def updateSwap (i : ι) : ((ι → V) × V) ≃ ((ι → V) × V) where
  toFun z := (Function.update z.1 i z.2, z.1 i)
  invFun z := (Function.update z.1 i z.2, z.1 i)
  left_inv z := by
    rcases z with ⟨x,y⟩
    simp
  right_inv z := by
    rcases z with ⟨x,y⟩
    simp

theorem sum_update_average [Fintype ι] [Fintype V] (i : ι) (F : (ι → V) → ℝ) :
    (∑ x : ι → V, ∑ y : V, F (Function.update x i y)) =
      (Fintype.card V : ℝ) * ∑ x : ι → V, F x := by
  have h := (updateSwap (V := V) i).sum_comp (fun z : (ι → V) × V => F z.1)
  simpa [updateSwap, Fintype.sum_prod_type, Finset.mul_sum] using h

theorem kernel_row_le [Fintype V] (K : V → V → ℝ) (C : ℝ) (hC : 1 ≤ C)
    (hrow : ∀ a, (∑ y, (K y a)^2) ≤ (Fintype.card V : ℝ)*C) (a : V) :
    (∑ y, K y a) ≤ (Fintype.card V : ℝ)*C := by
  have hpoint (y : V) : 2*K y a ≤ (K y a)^2+1 := by nlinarith [sq_nonneg (K y a-1)]
  have hsum := Finset.sum_le_sum (fun y (_ : y ∈ Finset.univ) => hpoint y)
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one] at hsum
  have hc := mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg (Fintype.card V) : (0:ℝ) ≤ _)
  linarith [hrow a]

theorem kernel_pair_sum_le [Fintype V] (K : V → V → ℝ) (C : ℝ)
    (hrow : ∀ a, (∑ y, (K y a)^2) ≤ (Fintype.card V : ℝ)*C) (a b : V) :
    (∑ y, K y a * K y b) ≤ (Fintype.card V : ℝ)*C := by
  have hpoint (y : V) : 2*(K y a*K y b) ≤ (K y a)^2+(K y b)^2 := by
    nlinarith [sq_nonneg (K y a-K y b)]
  have hsum := Finset.sum_le_sum (fun y (_ : y ∈ Finset.univ) => hpoint y)
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  linarith [hrow a,hrow b]

end
end CSSHilbert.FunctionalKernelSum
