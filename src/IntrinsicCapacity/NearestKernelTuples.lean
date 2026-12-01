import IntrinsicCapacity.RegularizedKernelSum
import Mathlib.Data.Fin.Tuple.Basic

/-! Actual nearest-predecessor kernels and finite tuple moments. -/
namespace CSSHilbert.NormalizedGraphMetric
open scoped BigOperators Classical
noncomputable section
variable {V : Type*}

def nearestFactor (rho : V → V → ℝ) (k : ℝ → ℝ) {q : ℕ}
    (x : Fin q → V) (y : V) : ℝ :=
  if hq : q = 0 then 1 else
    k ((Finset.univ.image (fun i : Fin q => rho (x i) y)).min'
      (Finset.image_nonempty.mpr ⟨⟨0, Nat.pos_of_ne_zero hq⟩, Finset.mem_univ _⟩))

theorem nearestFactor_nonneg (rho : V → V → ℝ) (k : ℝ → ℝ)
    (hk : ∀ r, 0 ≤ k r) {q : ℕ} (x : Fin q → V) (y : V) :
    0 ≤ nearestFactor rho k x y := by
  unfold nearestFactor
  split_ifs
  · norm_num
  · exact hk _

theorem nearestFactor_le_sum (rho : V → V → ℝ) (k : ℝ → ℝ)
    (hk : ∀ r, 0 ≤ k r) {q : ℕ} (hq : q ≠ 0) (x : Fin q → V) (y : V) :
    nearestFactor rho k x y ≤ ∑ i : Fin q, k (rho (x i) y) := by
  unfold nearestFactor
  rw [dif_neg hq]
  have hmem := Finset.min'_mem (Finset.univ.image (fun i : Fin q => rho (x i) y))
    (Finset.image_nonempty.mpr ⟨⟨0, Nat.pos_of_ne_zero hq⟩, Finset.mem_univ _⟩)
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
  rw [← hi]
  exact Finset.single_le_sum (fun j _ => hk (rho (x j) y)) (Finset.mem_univ i)

noncomputable def tupleKernelWeight (rho : V → V → ℝ) (k : ℝ → ℝ) :
    (q : ℕ) → (Fin q → V) → ℝ
  | 0, _ => 1
  | q+1, x => tupleKernelWeight rho k q (Fin.init x) *
      nearestFactor rho k (Fin.init x) (x (Fin.last q))

theorem tupleKernelWeight_nonneg (rho : V → V → ℝ) (k : ℝ → ℝ)
    (hk : ∀ r, 0 ≤ k r) : ∀ q (x : Fin q → V), 0 ≤ tupleKernelWeight rho k q x := by
  intro q
  induction q with
  | zero => intro x; exact zero_le_one
  | succ q ih =>
    intro x
    exact mul_nonneg (ih _) (nearestFactor_nonneg rho k hk _ _)

theorem nearestFactor_sum_le {n : ℕ} (rho : Fin n → Fin n → ℝ) (k : ℝ → ℝ)
    (hk : ∀ r, 0 ≤ k r) (C : ℝ) (hC : 1 ≤ C)
    (hrow : ∀ x, (∑ y : Fin n, k (rho x y)) ≤ (n : ℝ)*C)
    (q : ℕ) (x : Fin q → Fin n) :
    (∑ y : Fin n, nearestFactor rho k x y) ≤ ((q : ℝ)+1)*(n : ℝ)*C := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hC0 : 0 ≤ C := by linarith
  by_cases hq : q = 0
  · subst q
    simp only [nearestFactor, dite_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_zero, zero_add, one_mul]
    nlinarith
  · calc
      _ ≤ ∑ y : Fin n, ∑ i : Fin q, k (rho (x i) y) :=
        Finset.sum_le_sum (fun y _ => nearestFactor_le_sum rho k hk hq x y)
      _ = ∑ i : Fin q, ∑ y : Fin n, k (rho (x i) y) := Finset.sum_comm
      _ ≤ ∑ i : Fin q, (n : ℝ)*C := Finset.sum_le_sum (fun i _ => hrow (x i))
      _ = (q : ℝ)*((n : ℝ)*C) := by simp
      _ ≤ _ := by nlinarith [mul_nonneg hn0 hC0]

/-- Summing over all actual tuples, including repeated vertices, costs at most
a factorial and one fixed kernel constant per observation. -/
theorem tupleKernelWeight_sum_le {n : ℕ} (rho : Fin n → Fin n → ℝ) (k : ℝ → ℝ)
    (hk : ∀ r, 0 ≤ k r) (C : ℝ) (hC : 1 ≤ C)
    (hrow : ∀ x, (∑ y : Fin n, k (rho x y)) ≤ (n : ℝ)*C) (q : ℕ) :
    (∑ x : Fin q → Fin n, tupleKernelWeight rho k q x) ≤
      (n : ℝ)^q * C^q * (q.factorial : ℝ) := by
  induction q with
  | zero => simp [tupleKernelWeight]
  | succ q ih =>
    have he :
        (∑ x : Fin (q+1) → Fin n, tupleKernelWeight rho k (q+1) x) =
        ∑ a : Fin q → Fin n, tupleKernelWeight rho k q a *
          (∑ y : Fin n, nearestFactor rho k a y) := by
      rw [← (Fin.snocEquiv (fun _ : Fin (q+1) => Fin n)).sum_comp
        (fun x => tupleKernelWeight rho k (q+1) x)]
      simp only [Fintype.sum_prod_type, Fin.snocEquiv, Equiv.coe_fn_mk, tupleKernelWeight,
        Fin.init_snoc, Fin.snoc_last]
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    have hfactor : 0 ≤ ((q : ℝ)+1)*(n : ℝ)*C := by positivity
    rw [he]
    calc
      _ ≤ ∑ a : Fin q → Fin n, tupleKernelWeight rho k q a * (((q : ℝ)+1)*(n : ℝ)*C) :=
        Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left
          (nearestFactor_sum_le rho k hk C hC hrow q a) (tupleKernelWeight_nonneg rho k hk q a))
      _ = (∑ a : Fin q → Fin n, tupleKernelWeight rho k q a) * (((q : ℝ)+1)*(n : ℝ)*C) := by
        rw [Finset.sum_mul]
      _ ≤ ((n : ℝ)^q * C^q * (q.factorial : ℝ)) * (((q : ℝ)+1)*(n : ℝ)*C) :=
        mul_le_mul_of_nonneg_right ih hfactor
      _ = (n : ℝ)^(q+1) * C^(q+1) * ((q+1).factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ, pow_succ]
        ring

end
end CSSHilbert.NormalizedGraphMetric
