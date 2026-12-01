import SquareGridCleaningBounds
import Mathlib.Data.Finset.Prod

/-!
# Quadratic background subtraction on a finite coefficient grid

Cuts are counted once, in the positive coordinate directions, with no periodic
wraparound. A row or column outside the corresponding cut projection is
constant. If the total cut count is smaller than the side length, one such
row and column exist; their crossing determines a common background. The
exceptional support is contained in the product of the bad rows and columns.
-/

namespace FractionalDimension.SquareGridQuadraticBackground
open scoped BigOperators
noncomputable section

abbrev CoefficientGrid (s : ℕ) := Fin (s + 1) × Fin (s + 1)

/-- Horizontal nearest-neighbor cuts, with each edge represented exactly once. -/
def horizontalCuts {s : ℕ} (c : CoefficientGrid s → F2) :
    Finset (Fin (s + 1) × Fin s) := by
  classical
  exact Finset.univ.filter (fun p => c (p.1, p.2.castSucc) ≠ c (p.1, p.2.succ))

/-- Vertical nearest-neighbor cuts, with each edge represented exactly once. -/
def verticalCuts {s : ℕ} (c : CoefficientGrid s → F2) :
    Finset (Fin s × Fin (s + 1)) := by
  classical
  exact Finset.univ.filter (fun p => c (p.1.castSucc, p.2) ≠ c (p.1.succ, p.2))

def badRows {s : ℕ} (c : CoefficientGrid s → F2) : Finset (Fin (s + 1)) :=
  (horizontalCuts c).image Prod.fst

def badColumns {s : ℕ} (c : CoefficientGrid s → F2) : Finset (Fin (s + 1)) :=
  (verticalCuts c).image Prod.snd

def exceptions {s : ℕ} (c : CoefficientGrid s → F2) (t : F2) :
    Finset (CoefficientGrid s) := by
  classical
  exact Finset.univ.filter (fun p => c p ≠ t)

theorem badRows_card_le {s : ℕ} (c : CoefficientGrid s → F2) :
    (badRows c).card ≤ (horizontalCuts c).card := Finset.card_image_le

theorem badColumns_card_le {s : ℕ} (c : CoefficientGrid s → F2) :
    (badColumns c).card ≤ (verticalCuts c).card := Finset.card_image_le

theorem row_step_of_not_bad {s : ℕ} (c : CoefficientGrid s → F2)
    (i : Fin (s + 1)) (hi : i ∉ badRows c) (j : Fin s) :
    c (i, j.castSucc) = c (i, j.succ) := by
  classical
  by_contra h
  apply hi
  exact Finset.mem_image.mpr ⟨(i, j), by simp [horizontalCuts, h], rfl⟩

theorem column_step_of_not_bad {s : ℕ} (c : CoefficientGrid s → F2)
    (j : Fin (s + 1)) (hj : j ∉ badColumns c) (i : Fin s) :
    c (i.castSucc, j) = c (i.succ, j) := by
  classical
  by_contra h
  apply hj
  exact Finset.mem_image.mpr ⟨(i, j), by simp [verticalCuts, h], rfl⟩

/-- A row with no projected cut is constant along the actual finite path. -/
theorem row_constant_of_not_bad {s : ℕ} (c : CoefficientGrid s → F2)
    (i : Fin (s + 1)) (hi : i ∉ badRows c) (j k : Fin (s + 1)) :
    c (i, j) = c (i, k) := by
  have hzero (j : Fin (s + 1)) : c (i, j) = c (i, 0) := by
    induction j using Fin.induction with
    | zero => rfl
    | succ j ih => exact (row_step_of_not_bad c i hi j).symm.trans ih
  exact (hzero j).trans (hzero k).symm

/-- A column with no projected cut is constant along the actual finite path. -/
theorem column_constant_of_not_bad {s : ℕ} (c : CoefficientGrid s → F2)
    (j : Fin (s + 1)) (hj : j ∉ badColumns c) (i k : Fin (s + 1)) :
    c (i, j) = c (k, j) := by
  have hzero (i : Fin (s + 1)) : c (i, j) = c (0, j) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => exact (column_step_of_not_bad c j hj i).symm.trans ih
  exact (hzero i).trans (hzero k).symm

/-- The crossing of a good row and column determines all nonexceptional vertices. -/
theorem exceptions_subset_product {s : ℕ} (c : CoefficientGrid s → F2)
    (i j : Fin (s + 1)) (hi : i ∉ badRows c) (hj : j ∉ badColumns c) :
    exceptions c (c (i, j)) ⊆ (badRows c) ×ˢ (badColumns c) := by
  classical
  intro p hp
  have hne : c p ≠ c (i, j) := (Finset.mem_filter.mp hp).2
  apply Finset.mem_product.mpr
  constructor
  · by_contra hpRow
    exact hne ((row_constant_of_not_bad c p.1 hpRow p.2 j).trans
      (column_constant_of_not_bad c j hj p.1 i))
  · by_contra hpColumn
    exact hne ((column_constant_of_not_bad c p.2 hpColumn p.1 i).trans
      (row_constant_of_not_bad c i hi p.2 j))

private theorem exists_not_mem_of_card_lt {N : ℕ} (S : Finset (Fin N))
    (h : S.card < N) : ∃ i : Fin N, i ∉ S := by
  classical
  by_contra hn
  have hall : ∀ i : Fin N, i ∈ S := by simpa only [not_exists, not_not] using hn
  have he : S = Finset.univ := by
    ext i
    simp [hall i]
  have hc : S.card = N := by rw [he, Finset.card_univ, Fintype.card_fin]
  omega

/-- The genuine quadratic bound, with the stronger horizontal-times-vertical estimate. -/
theorem exists_quadratic_background {s : ℕ} (c : CoefficientGrid s → F2)
    (hsmall : (horizontalCuts c).card + (verticalCuts c).card < s + 1) :
    ∃ t : F2,
      exceptions c t ⊆ (badRows c) ×ˢ (badColumns c) ∧
      (exceptions c t).card ≤ (horizontalCuts c).card * (verticalCuts c).card ∧
      (exceptions c t).card ≤ ((horizontalCuts c).card + (verticalCuts c).card) ^ 2 := by
  classical
  obtain ⟨i, hi⟩ := exists_not_mem_of_card_lt (badRows c)
    (lt_of_le_of_lt (badRows_card_le c) (by omega))
  obtain ⟨j, hj⟩ := exists_not_mem_of_card_lt (badColumns c)
    (lt_of_le_of_lt (badColumns_card_le c) (by omega))
  have hsub := exceptions_subset_product c i j hi hj
  have hcard : (exceptions c (c (i, j))).card ≤
      (horizontalCuts c).card * (verticalCuts c).card := by
    calc
      _ ≤ ((badRows c) ×ˢ (badColumns c)).card := Finset.card_le_card hsub
      _ = (badRows c).card * (badColumns c).card := Finset.card_product _ _
      _ ≤ _ := Nat.mul_le_mul (badRows_card_le c) (badColumns_card_le c)
  refine ⟨c (i, j), hsub, hcard, hcard.trans ?_⟩
  rw [pow_two]
  exact Nat.mul_le_mul (by omega) (by omega)

/-- Over F2, subtracting the background has exactly the exceptional support. -/
theorem add_background_ne_zero_iff (a t : F2) : a + t ≠ 0 ↔ a ≠ t := by
  constructor
  · intro h heq
    subst a
    exact h (SquareGridCleaning.twice t)
  · intro h hz
    apply h
    have hh := congrArg (fun z : F2 => z + t) hz
    simpa only [add_assoc, SquareGridCleaning.twice, add_zero, zero_add] using hh

theorem support_add_background {s : ℕ} (c : CoefficientGrid s → F2) (t : F2) :
    SquareGridCleaning.support (fun p => c p + t) = exceptions c t := by
  classical
  ext p
  simp [SquareGridCleaning.support, exceptions, add_background_ne_zero_iff]

/-- Small actual cut count gives a coefficient representative of quadratic Hamming weight. -/
theorem exists_quadratic_background_weight {s : ℕ} (c : CoefficientGrid s → F2)
    (hsmall : (horizontalCuts c).card + (verticalCuts c).card < s + 1) :
    ∃ t : F2, SquareGridCleaning.weight (fun p => c p + t) ≤
      (horizontalCuts c).card * (verticalCuts c).card ∧
      SquareGridCleaning.weight (fun p => c p + t) ≤
        ((horizontalCuts c).card + (verticalCuts c).card) ^ 2 := by
  obtain ⟨t, _, hstrong, hquad⟩ := exists_quadratic_background c hsmall
  refine ⟨t, ?_, ?_⟩
  · simpa only [SquareGridCleaning.weight, support_add_background] using hstrong
  · simpa only [SquareGridCleaning.weight, support_add_background] using hquad

/-- Background subtraction preserves the actual two-endpoint equality-edge value. -/
theorem equality_edge_add_background (a b t : F2) :
    (a + t) + (b + t) = a + b := by
  calc
    (a + t) + (b + t) = (a + b) + (t + t) := by abel
    _ = a + b := by rw [SquareGridCleaning.twice, add_zero]

end
end FractionalDimension.SquareGridQuadraticBackground
