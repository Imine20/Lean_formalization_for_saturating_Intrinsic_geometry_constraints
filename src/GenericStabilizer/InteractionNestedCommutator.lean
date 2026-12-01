import GenericStabilizer.InteractionCommutator

/-!
# Finite nested physical commutators and exponential weight loss

Every recursion level keeps an explicit finite index type, actual operator
commutators and actual union supports. Equal weight loss per level proves the
standard (4 r A / δ)^r B bound before any infinite series is introduced.
-/
namespace GenericStabilizer.InteractionNestedCommutator
open CSSHilbert FractionalDimension PauliInteractionNorm InteractionWeightedOverlap InteractionCommutator
open CoherentPauliLift.LocalSupport
open scoped BigOperators Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
variable {n : ℕ} {ι ϑ : Type u} [Fintype ι] [Fintype ϑ]

/-- Explicit finite labels for r outer interaction terms and one inner term. -/
noncomputable def Index (ι ϑ : Type u) : ℕ → Type u
  | 0 => ϑ
  | r + 1 => ι × Index ι ϑ r

instance indexFintype (r : ℕ) : Fintype (Index ι ϑ r) := by
  induction r with
  | zero => exact inferInstanceAs (Fintype ϑ)
  | succ r ih =>
    letI := ih
    exact inferInstanceAs (Fintype (ι × Index ι ϑ r))

noncomputable def nestedSupport (X : ι → Finset (Fin n)) (Y : ϑ → Finset (Fin n)) :
    (r : ℕ) → Index ι ϑ r → Finset (Fin n)
  | 0 => Y
  | r + 1 => pairSupport X (nestedSupport X Y r)

noncomputable def nestedTerm (T : ι → Module.End ℂ (Hilbert n)) (U : ϑ → Module.End ℂ (Hilbert n)) :
    (r : ℕ) → Index ι ϑ r → Module.End ℂ (Hilbert n)
  | 0 => U
  | r + 1 => pairCommutator T (nestedTerm T U r)

noncomputable def nestedOperator (A B : Module.End ℂ (Hilbert n)) : ℕ → Module.End ℂ (Hilbert n)
  | 0 => B
  | r + 1 => A * nestedOperator A B r - nestedOperator A B r * A

theorem nestedTerm_sum (T : ι → Module.End ℂ (Hilbert n))
    (U : ϑ → Module.End ℂ (Hilbert n)) (r : ℕ) :
    (∑ z : Index ι ϑ r, nestedTerm T U r z) = nestedOperator (∑ i : ι, T i) (∑ j : ϑ, U j) r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change (∑ z : ι × Index ι ϑ r, pairCommutator T (nestedTerm T U r) z) = _
    rw [pairCommutator_sum, ih]
    rfl

theorem nestedTerm_supported (X : ι → Finset (Fin n)) (Y : ϑ → Finset (Fin n))
    (T : ι → Module.End ℂ (Hilbert n)) (U : ϑ → Module.End ℂ (Hilbert n))
    (hT : ∀ i, OperatorSupported (T i) (X i)) (hU : ∀ j, OperatorSupported (U j) (Y j))
    (r : ℕ) (z : Index ι ϑ r) : OperatorSupported (nestedTerm T U r z) (nestedSupport X Y r z) := by
  induction r with
  | zero => exact hU z
  | succ r ih => exact supported_commutator (hT z.1) (ih z.2)

theorem nestedTerm_stronglySupported {C : BinaryStabilizer n}
    (K : CoherentPauliLift C) (G : GeneratingPresentation C)
    (X : ι → Finset (Fin n)) (Y : ϑ → Finset (Fin n))
    (T : ι → Module.End ℂ (Hilbert n)) (U : ϑ → Module.End ℂ (Hilbert n))
    (hT : ∀ i, StronglySupported K G (T i) (X i))
    (hU : ∀ j, StronglySupported K G (U j) (Y j))
    (r : ℕ) (z : Index ι ϑ r) : StronglySupported K G (nestedTerm T U r z) (nestedSupport X Y r z) := by
  induction r with
  | zero => exact hU z
  | succ r ih => exact (hT z.1).commutator (ih z.2)

theorem normAt_mono (κ' κ : ℝ) (hκ : κ' ≤ κ)
    (X : ι → Finset (Fin n)) (T : ι → Module.End ℂ (Hilbert n)) (q : Fin n) :
    normAt κ' X T q ≤ normAt κ X T q := by
  apply Finset.sum_le_sum
  intro i hi
  by_cases hqi : q ∈ X i
  · simp only [if_pos hqi]
    apply mul_le_mul_of_nonneg_right _ (operatorNorm_nonneg _)
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right hκ (by positivity)
  · simp only [if_neg hqi, le_refl]

/-- One fixed positive weight loss per recursion step. -/
theorem nested_normAt_uniform_step (κ h : ℝ) (hh : 0 < h)
    (X : ι → Finset (Fin n)) (Y : ϑ → Finset (Fin n))
    (T : ι → Module.End ℂ (Hilbert n)) (U : ϑ → Module.End ℂ (Hilbert n))
    (hT : ∀ i, OperatorSupported (T i) (X i)) (hU : ∀ j, OperatorSupported (U j) (Y j))
    (A B : ℝ) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hA : ∀ q, normAt κ X T q ≤ A) (hB : ∀ q, normAt κ Y U q ≤ B)
    (r : ℕ) : 0 ≤ κ - (r : ℝ) * h →
    ∀ q, normAt (κ - (r : ℝ) * h) (nestedSupport X Y r) (nestedTerm T U r) q ≤
      (4 * A / h) ^ r * B := by
  induction r with
  | zero =>
    intro hk q
    simpa only [Nat.cast_zero, zero_mul, sub_zero, pow_zero, one_mul, nestedSupport, nestedTerm] using hB q
  | succ r ih =>
    intro hk q
    have hkprev : 0 ≤ κ - (r : ℝ) * h := by rw [Nat.cast_add, Nat.cast_one] at hk; nlinarith
    have hdrop : κ - ((r + 1 : ℕ) : ℝ) * h < κ - (r : ℝ) * h := by
      rw [Nat.cast_add, Nat.cast_one]; linarith
    have hκprev : κ - (r : ℝ) * h ≤ κ := by
      have hr : (0 : ℝ) ≤ r := by positivity
      nlinarith
    have hAp : ∀ x, normAt (κ - (r : ℝ) * h) X T x ≤ A :=
      fun x => (normAt_mono _ _ hκprev X T x).trans (hA x)
    have hBp := ih hkprev
    have hc0 : 0 ≤ (4 * A / h) ^ r * B := mul_nonneg (pow_nonneg (by positivity) _) hB0
    have hb := normAt_pairCommutator_le
      (κ - ((r + 1 : ℕ) : ℝ) * h) (κ - (r : ℝ) * h) hk hdrop
      X (nestedSupport X Y r) T (nestedTerm T U r) hT
      (nestedTerm_supported X Y T U hT hU r)
      A ((4 * A / h) ^ r * B) hA0 hc0 hAp hBp q
    have hden : (κ - (r : ℝ) * h) - (κ - ((r + 1 : ℕ) : ℝ) * h) = h := by
      rw [Nat.cast_add, Nat.cast_one]; ring
    rw [hden] at hb
    calc
      normAt (κ - ((r + 1 : ℕ) : ℝ) * h)
          (nestedSupport X Y (r + 1)) (nestedTerm T U (r + 1)) q ≤
          4 * A * ((4 * A / h) ^ r * B) / h := hb
      _ = (4 * A / h) ^ (r + 1) * B := by rw [pow_succ]; ring

/-- Equal allocation of δ=κ-κ' over r levels yields the finite factorial-ready bound. -/
theorem nested_normAt_le (κ' κ : ℝ) (hκ' : 0 ≤ κ') (hκ : κ' < κ)
    (X : ι → Finset (Fin n)) (Y : ϑ → Finset (Fin n))
    (T : ι → Module.End ℂ (Hilbert n)) (U : ϑ → Module.End ℂ (Hilbert n))
    (hT : ∀ i, OperatorSupported (T i) (X i)) (hU : ∀ j, OperatorSupported (U j) (Y j))
    (A B : ℝ) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hA : ∀ q, normAt κ X T q ≤ A) (hB : ∀ q, normAt κ Y U q ≤ B)
    (r : ℕ) (q : Fin n) :
    normAt κ' (nestedSupport X Y r) (nestedTerm T U r) q ≤
      (4 * (r : ℝ) * A / (κ - κ')) ^ r * B := by
  by_cases hr : r = 0
  · subst r
    simpa only [nestedSupport, nestedTerm, pow_zero, one_mul] using
      (normAt_mono κ' κ hκ.le Y U q).trans (hB q)
  · have hr0 : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero hr
    have hh : 0 < (κ - κ') / (r : ℝ) := div_pos (sub_pos.mpr hκ) hr0
    have he : κ - (r : ℝ) * ((κ - κ') / (r : ℝ)) = κ' := by
      field_simp [ne_of_gt hr0]
      <;> ring
    have hc : 4 * A / ((κ - κ') / (r : ℝ)) = 4 * (r : ℝ) * A / (κ - κ') := by
      rw [div_div_eq_mul_div]
      ring
    have h := nested_normAt_uniform_step κ ((κ - κ') / (r : ℝ)) hh
      X Y T U hT hU A B hA0 hB0 hA hB r (by rw [he]; exact hκ') q
    simpa only [he, hc] using h

end
end GenericStabilizer.InteractionNestedCommutator
