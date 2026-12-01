import IntrinsicCapacity.NearestKernelTuples

/-!
# Actual nearest-predecessor scales for observation density bounds

The first scale is one, and every later scale is the minimum distance to an
actual preceding observation.  Their kernel product is exactly the recursive
nearest-predecessor weight already used in the finite tuple summation theorem.
-/

namespace CSSHilbert.NormalizedGraphMetric

open scoped BigOperators Classical
noncomputable section
variable {V : Type*} {q : ℕ}

def prefixSamples (x : Fin q → V) (i : Fin q) : Fin i.val → V :=
  fun j => x ⟨j.val, lt_trans j.isLt i.isLt⟩

def prefixDistance (rho : V → V → ℝ) (x : Fin q → V) (i : Fin q) : ℝ :=
  nearestFactor rho id (prefixSamples x i) (x i)

theorem prefixDistance_first_or_mem (rho : V → V → ℝ) (x : Fin q → V) (i : Fin q) :
    prefixDistance rho x i = 1 ∨ ∃ j : Fin q, j < i ∧ prefixDistance rho x i = rho (x j) (x i) := by
  by_cases hi : i.val = 0
  · left
    simp [prefixDistance, nearestFactor, hi]
  · right
    have hmem := Finset.min'_mem
      (Finset.univ.image (fun j : Fin i.val => rho (prefixSamples x i j) (x i)))
      (Finset.image_nonempty.mpr ⟨⟨0, Nat.pos_of_ne_zero hi⟩, Finset.mem_univ _⟩)
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
    refine ⟨⟨j.val, lt_trans j.isLt i.isLt⟩, j.isLt, ?_⟩
    simpa only [prefixDistance, nearestFactor, hi, dite_false, id_eq, prefixSamples] using hj.symm

theorem prefixDistance_nonneg (rho : V → V → ℝ) (hrho : ∀ x y, 0 ≤ rho x y)
    (x : Fin q → V) (i : Fin q) : 0 ≤ prefixDistance rho x i := by
  rcases prefixDistance_first_or_mem rho x i with he | ⟨j, _, he⟩
  · rw [he]; norm_num
  · rw [he]; exact hrho _ _

theorem prefixDistance_le_one (rho : V → V → ℝ) (hrho : ∀ x y, rho x y ≤ 1)
    (x : Fin q → V) (i : Fin q) : prefixDistance rho x i ≤ 1 := by
  rcases prefixDistance_first_or_mem rho x i with he | ⟨j, _, he⟩
  · rw [he]
  · rw [he]; exact hrho _ _

theorem prefixDistance_resolved (rho : V → V → ℝ) (ell : ℝ) (hell : ell ≤ 1)
    (hmesh : ∀ x y, rho x y = 0 ∨ ell ≤ rho x y) (x : Fin q → V) (i : Fin q) :
    prefixDistance rho x i = 0 ∨ ell ≤ prefixDistance rho x i := by
  rcases prefixDistance_first_or_mem rho x i with he | ⟨j, _, he⟩
  · rw [he]
    exact Or.inr hell
  · rw [he]
    exact hmesh _ _

theorem prefixDistance_le (rho : V → V → ℝ) (x : Fin q → V) (i j : Fin q) (hji : j < i) :
    prefixDistance rho x i ≤ rho (x j) (x i) := by
  have hi : i.val ≠ 0 := by have := j.isLt; have := hji; omega
  unfold prefixDistance nearestFactor
  rw [dif_neg hi]
  apply Finset.min'_le
  exact Finset.mem_image.mpr ⟨⟨j.val, hji⟩, Finset.mem_univ _, rfl⟩

theorem kernel_prefixDistance (rho : V → V → ℝ) (k : ℝ → ℝ) (hk1 : k 1 = 1)
    (x : Fin q → V) (i : Fin q) :
    k (prefixDistance rho x i) = nearestFactor rho k (prefixSamples x i) (x i) := by
  unfold prefixDistance nearestFactor
  split_ifs
  · exact hk1
  · rfl

@[simp] theorem prefixDistance_castSucc (rho : V → V → ℝ) (x : Fin (q + 1) → V) (i : Fin q) :
    prefixDistance rho x i.castSucc = prefixDistance rho (Fin.init x) i := rfl

@[simp] theorem prefixSamples_last (x : Fin (q + 1) → V) :
    prefixSamples x (Fin.last q) = Fin.init x := rfl

/-- The actual predecessor-distance product matches the existing tuple kernel. -/
theorem prod_kernel_prefixDistance (rho : V → V → ℝ) (k : ℝ → ℝ) (hk1 : k 1 = 1) :
    ∀ (q : ℕ) (x : Fin q → V),
      (∏ i, k (prefixDistance rho x i)) = tupleKernelWeight rho k q x := by
  intro q
  induction q with
  | zero => intro x; simp [tupleKernelWeight]
  | succ q ih =>
      intro x
      rw [Fin.prod_univ_castSucc]
      simp only [prefixDistance_castSucc]
      rw [ih, kernel_prefixDistance rho k hk1]
      rfl

end
end CSSHilbert.NormalizedGraphMetric
