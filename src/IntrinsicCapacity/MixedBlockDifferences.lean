import IntrinsicCapacity.BoxProductDensity

/-!
# Actual mixed block differences factor on product densities

`mixedDifference` applies one literal translation difference in each distinct
observation block.  Its product formula is proved by induction, and finite
Fubini then gives the exact L1 factorization used in occupation increments.
-/

namespace CSSHilbert.CompactTentKernel

open MeasureTheory
open scoped BigOperators
noncomputable section

/-- One difference in each target block, using a genuine finite recursion. -/
noncomputable def mixedDifference {E : Type*} [Sub E] : (q : ℕ) → (Fin q → E) →
    ((Fin q → E) → ℝ) → (Fin q → E) → ℝ
  | 0, _, f, y => f y
  | q + 1, h, f, y =>
      mixedDifference q (fun i => h i.succ)
        (fun u => f (Fin.cons (y 0 - h 0) u) - f (Fin.cons (y 0) u))
        (fun i => y i.succ)

theorem mixedDifference_const_mul {E : Type*} [Sub E] (q : ℕ)
    (h : Fin q → E) (c : ℝ) (f : (Fin q → E) → ℝ) (y : Fin q → E) :
    mixedDifference q h (fun u => c * f u) y = c * mixedDifference q h f y := by
  induction q with
  | zero => rfl
  | succ q ih =>
      simp only [mixedDifference]
      have he : (fun u => c * f (Fin.cons (y 0 - h 0) u) - c * f (Fin.cons (y 0) u)) =
          (fun u => c * (f (Fin.cons (y 0 - h 0) u) - f (Fin.cons (y 0) u))) := by
        funext u
        ring
      rw [he, ih]

/-- The genuine mixed difference of a product equals the product of differences. -/
theorem mixedDifference_product {E : Type*} [Sub E] (q : ℕ)
    (h : Fin q → E) (k : Fin q → E → ℝ) (y : Fin q → E) :
    mixedDifference q h (fun u => ∏ i, k i (u i)) y =
      ∏ i, (k i (y i - h i) - k i (y i)) := by
  induction q with
  | zero => simp [mixedDifference]
  | succ q ih =>
      simp only [mixedDifference]
      have he :
          (fun (u : Fin q → E) => (∏ i, k i ((Fin.cons (y 0 - h 0) u : Fin (q + 1) → E) i)) -
            (∏ i, k i ((Fin.cons (y 0) u : Fin (q + 1) → E) i))) =
          (fun u => (k 0 (y 0 - h 0) - k 0 (y 0)) * ∏ i : Fin q, k i.succ (u i)) := by
        funext u
        simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
        ring
      rw [he, mixedDifference_const_mul, ih]
      rw [Fin.prod_univ_succ]

/-- Exact finite-product L1 factorization, including every observation block. -/
theorem integral_abs_mixedDifference_product {p q : ℕ}
    (h : Fin q → Fin p → ℝ) (k : Fin q → (Fin p → ℝ) → ℝ) :
    (∫ y : Fin q → Fin p → ℝ,
      |mixedDifference q h (fun u => ∏ i, k i (u i)) y|) =
      ∏ i, ∫ v : Fin p → ℝ, |k i (v - h i) - k i v| := by
  simp_rw [mixedDifference_product, Finset.abs_prod]
  exact integral_fintype_prod_volume_eq_prod (fun i v => |k i (v - h i) - k i v|)

/-- The actual mixed translation estimate for independently isolated uniform
observation blocks.  The remaining convolution with unselected coefficients
is handled separately by L1 contraction. -/
theorem integral_abs_mixedDifference_boxes {p q : ℕ} (hp : 1 ≤ p)
    (s : Fin q → ℝ) (hs : ∀ i, 0 < s i) (h : Fin q → Fin p → ℝ)
    (D : Fin q → ℝ) (hD0 : ∀ i, 0 ≤ D i) (hD : ∀ i j, |h i j| ≤ D i)
    (γ : ℝ) (hγ : 0 < γ) (hγone : γ ≤ 1) :
    (∫ y : Fin q → Fin p → ℝ,
      |mixedDifference q h (fun u => ∏ i, boxProduct (s i) (u i)) y|) ≤
      ∏ i, (2 * (p : ℝ) * (D i / s i) ^ γ) := by
  rw [integral_abs_mixedDifference_product]
  apply Finset.prod_le_prod₀
  · intro i _
    exact integral_nonneg (fun _ => abs_nonneg _)
  · intro i _
    change (∫ v : Fin p → ℝ, |boxProduct (s i) (fun j => v j - h i j) - boxProduct (s i) v|) ≤
      2 * (p : ℝ) * (D i / s i) ^ γ
    exact integral_abs_boxProduct_translate_holder hp (s i) (hs i) (h i) (D i) (hD0 i) (hD i) γ hγ hγone

end
end CSSHilbert.CompactTentKernel
