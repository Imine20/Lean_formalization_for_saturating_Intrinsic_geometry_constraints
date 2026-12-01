import GenericStabilizer.CheckHamiltonianLocalSupport
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Uniform interaction counting under actual strong-support enlargement

A term whose one-step enlarged support contains i originally meets the
one-step ball at i. Nonnegative term weights therefore incur at most the
closed-ball size under enlargement. Uniform support size and degree then
control the exponential strong-support weight, independently of block size.
-/

namespace GenericStabilizer.CoherentPauliLift.InteractionSupportCounting

open CSSHilbert FractionalDimension LocalSupport
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {C : BinaryStabilizer n}
variable {ι : Type*} [Fintype ι]

/-- Unweighted local incidence strength of a finite interaction decomposition. -/
def incidence (X : ι → Finset (Fin n)) (a : ι → ℝ) (q : Fin n) : ℝ :=
  ∑ i : ι, if q ∈ X i then a i else 0

/-- Exponential strong-support incidence after the actual one-step enlargement. -/
def weightedExpanded (G : GeneratingPresentation C) (κ : ℝ)
    (X : ι → Finset (Fin n)) (a : ι → ℝ) (q : Fin n) : ℝ :=
  ∑ i : ι, if q ∈ closedNeighborhood G (X i) then
    Real.exp (κ * ((closedNeighborhood G (X i)).card : ℝ)) * a i else 0

private theorem oneBall_card_bound (G : GeneratingPresentation C) (D : ℕ)
    (hD : ∀ q, (Finset.univ.filter (G.graph.Adj q)).card ≤ D) (q : Fin n) :
    (oneBall G q).card ≤ D + 1 :=
  (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (hD q) 1)

/-- Double counting controls every site's enlarged unweighted incidence. -/
theorem expanded_incidence_le (G : GeneratingPresentation C) (D : ℕ)
    (hD : ∀ q, (Finset.univ.filter (G.graph.Adj q)).card ≤ D)
    (X : ι → Finset (Fin n)) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (η : ℝ) (hη : 0 ≤ η) (hlocal : ∀ q, incidence X a q ≤ η) (q : Fin n) :
    incidence (fun i => closedNeighborhood G (X i)) a q ≤ (D + 1 : ℝ) * η := by
  have hterm (i : ι) : (if q ∈ closedNeighborhood G (X i) then a i else 0) ≤
      ∑ x ∈ oneBall G q, if x ∈ X i then a i else 0 := by
    by_cases hq : q ∈ closedNeighborhood G (X i)
    · rw [if_pos hq]
      obtain ⟨x, hx, hxi⟩ := (neighborhood_mem_iff_meets_oneBall G (X i) q).mp hq
      have hs := Finset.single_le_sum (s := oneBall G q)
        (f := fun x => if x ∈ X i then a i else 0)
        (fun x _ => by split_ifs; exact ha i; exact le_rfl) hx
      simpa only [if_pos hxi] using hs
    · rw [if_neg hq]
      exact Finset.sum_nonneg (fun x _ => by split_ifs; exact ha i; exact le_rfl)
  calc
    incidence (fun i => closedNeighborhood G (X i)) a q ≤
        ∑ i : ι, ∑ x ∈ oneBall G q, if x ∈ X i then a i else 0 :=
      Finset.sum_le_sum (fun i _ => hterm i)
    _ = ∑ x ∈ oneBall G q, incidence X a x := by rw [Finset.sum_comm]; rfl
    _ ≤ ∑ x ∈ oneBall G q, η := Finset.sum_le_sum (fun x _ => hlocal x)
    _ = ((oneBall G q).card : ℝ) * η := by simp
    _ ≤ (D + 1 : ℝ) * η := mul_le_mul_of_nonneg_right
      (by exact_mod_cast oneBall_card_bound G D hD q) hη

/-- Explicit exponential weighted bound, with constants independent of total n. -/
theorem weightedExpanded_le (G : GeneratingPresentation C) (D M : ℕ)
    (hD : ∀ q, (Finset.univ.filter (G.graph.Adj q)).card ≤ D)
    (κ : ℝ) (hκ : 0 ≤ κ) (X : ι → Finset (Fin n)) (hX : ∀ i, (X i).card ≤ M)
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (η : ℝ) (hη : 0 ≤ η)
    (hlocal : ∀ q, incidence X a q ≤ η) (q : Fin n) :
    weightedExpanded G κ X a q ≤
      (D + 1 : ℝ) * Real.exp (κ * ((D + 1) * M : ℕ)) * η := by
  have hs (i : ι) : (closedNeighborhood G (X i)).card ≤ (D + 1) * M :=
    (closedNeighborhood_card_le G D hD (X i)).trans (Nat.mul_le_mul_left (D + 1) (hX i))
  have he (i : ι) : Real.exp (κ * ((closedNeighborhood G (X i)).card : ℝ)) ≤
      Real.exp (κ * ((D + 1) * M : ℕ)) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hs i) hκ
  calc
    weightedExpanded G κ X a q ≤ Real.exp (κ * ((D + 1) * M : ℕ)) *
        incidence (fun i => closedNeighborhood G (X i)) a q := by
      rw [incidence, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      by_cases hq : q ∈ closedNeighborhood G (X i)
      · simp only [if_pos hq]
        exact mul_le_mul_of_nonneg_right (he i) (ha i)
      · simp only [if_neg hq, mul_zero, le_refl]
    _ ≤ Real.exp (κ * ((D + 1) * M : ℕ)) * ((D + 1 : ℝ) * η) :=
      mul_le_mul_of_nonneg_left (expanded_incidence_le G D hD X a ha η hη hlocal q)
        (Real.exp_pos _).le
    _ = (D + 1 : ℝ) * Real.exp (κ * ((D + 1) * M : ℕ)) * η := by ring

/-- Refining each interaction into pieces whose total weight is at most A
 times the original weight contributes exactly the additional factor A. -/
theorem weightedExpanded_of_refinement (G : GeneratingPresentation C) (D M : ℕ)
    (hD : ∀ q, (Finset.univ.filter (G.graph.Adj q)).card ≤ D)
    (κ : ℝ) (hκ : 0 ≤ κ) (X : ι → Finset (Fin n)) (hX : ∀ i, (X i).card ≤ M)
    (a b : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (A η : ℝ) (hA : 0 ≤ A) (hη : 0 ≤ η)
    (hrefine : ∀ i, a i ≤ A * b i) (hlocal : ∀ q, incidence X b q ≤ η) (q : Fin n) :
    weightedExpanded G κ X a q ≤
      (D + 1 : ℝ) * Real.exp (κ * ((D + 1) * M : ℕ)) * A * η := by
  have hl (x : Fin n) : incidence X a x ≤ A * η := by
    calc
      incidence X a x ≤ A * incidence X b x := by
        rw [incidence, incidence, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i hi
        by_cases hx : x ∈ X i
        · simpa only [if_pos hx] using hrefine i
        · simp only [if_neg hx, mul_zero, le_refl]
      _ ≤ A * η := mul_le_mul_of_nonneg_left (hlocal x) hA
  have h := weightedExpanded_le G D M hD κ hκ X hX a ha (A * η) (mul_nonneg hA hη) hl q
  simpa only [mul_assoc] using h

end
end GenericStabilizer.CoherentPauliLift.InteractionSupportCounting
