import IntrinsicCapacity.VectorMatrixDensity
import IntrinsicCapacity.VectorObservationDensity

/-!
# Mixed-density bounds for the actual finite metric field

The isolation hypotheses of the matrix exchange theorem are all discharged by
the finite-net construction.  Only observations whose metric isolation scale
is larger than their smoothing scale are exchanged; repeated observations use
their original positive smoothing width.
-/

namespace CSSHilbert.FiniteTentFields

open MeasureTheory
open CSSHilbert.CompactTentKernel
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [Fintype V] [MetricSpace V]

/-- Actual metric isolation constructs the complete finite exchange data. -/
theorem exists_metric_density_exchange (q J : ℕ) (α ε ℓ : ℝ)
    (hα : 0 < α) (hε : 0 < ε) (hℓ : 0 < ℓ) (hfine : dyadicRadius J ≤ ℓ / 8)
    (x : Fin q → V) (δ : Fin q → ℝ)
    (hδ0 : ∀ i, 0 ≤ δ i) (hδone : ∀ i, δ i ≤ 1)
    (hresolved : ∀ i, δ i = 0 ∨ ℓ ≤ δ i)
    (hseparation : ∀ i j : Fin q, j ≠ i → δ i ≤ dist (x i) (x j)) :
    ∃ (S : Finset (Fin q)) (a : Fin q → CoefficientIndex J V),
      (∀ i ∈ S, 0 < coefficientAmplitude J α (x i) (a i)) ∧
      (∀ i ∈ S, ∀ j, j ≠ i → coefficientAmplitude J α (x j) (a i) = 0) ∧
      ∀ i, max ε (δ i ^ α) / (2 * (8 : ℝ) ^ α) ≤
        exchangedWidths S (fun j => coefficientAmplitude J α (x j)) (fun _ => ε) a i := by
  let H : ℝ := 2 * (8 : ℝ) ^ α
  have hHpos : 0 < H := mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) α)
  have hHone : 1 ≤ H := by
    have hp := Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 8) hα.le
    dsimp only [H]
    linarith
  have hslot : ∀ i : Fin q, ∃ a : CoefficientIndex J V, ε < δ i ^ α →
      0 < coefficientAmplitude J α (x i) a ∧
      δ i ^ α / H ≤ coefficientAmplitude J α (x i) a ∧
      ∀ j, j ≠ i → coefficientAmplitude J α (x j) a = 0 := by
    intro i
    by_cases hlarge : ε < δ i ^ α
    · have hδne : δ i ≠ 0 := by
        intro hz
        rw [hz, Real.zero_rpow (ne_of_gt hα)] at hlarge
        linarith
      have hδpos : 0 < δ i := lt_of_le_of_ne (hδ0 i) (Ne.symm hδne)
      have hℓδ : ℓ ≤ δ i := (hresolved i).resolve_left hδne
      let T : Finset V := (Finset.univ.erase i).image x
      have hT : ∀ v ∈ T, δ i ≤ dist (x i) v := by
        intro v hv
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
        exact hseparation i j (Finset.mem_erase.mp hj).1
      obtain ⟨a, hamp, hzero⟩ := exists_isolating_coefficient J α (δ i) hα.le
        hδpos (hδone i) (by linarith) (x i) T hT
      refine ⟨a, fun _ => ⟨(div_pos (hε.trans hlarge) hHpos).trans_le hamp, hamp, ?_⟩⟩
      intro j hji
      apply hzero (x j)
      exact Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, rfl⟩
    · exact ⟨(⟨0, Nat.zero_lt_succ J⟩, x i), fun h => False.elim (hlarge h)⟩
  choose a ha using hslot
  let S : Finset (Fin q) := Finset.univ.filter (fun i => ε < δ i ^ α)
  have hmem (i : Fin q) : i ∈ S ↔ ε < δ i ^ α := by simp [S]
  refine ⟨S, a, ?_, ?_, ?_⟩
  · intro i hi
    exact (ha i ((hmem i).mp hi)).1
  · intro i hi
    exact (ha i ((hmem i).mp hi)).2.2
  · intro i
    by_cases hi : i ∈ S
    · have hlarge := (hmem i).mp hi
      simpa only [exchangedWidths, hi, ite_true, max_eq_right hlarge.le] using (ha i hlarge).2.1
    · have hsmall : δ i ^ α ≤ ε := le_of_not_gt (fun h => hi ((hmem i).mpr h))
      simpa only [exchangedWidths, hi, ite_false, max_eq_left hsmall] using div_le_self hε.le hHone

def fieldJointDensity (p q J : ℕ) (α ε : ℝ) (x : Fin q → V) (y : Fin q → Fin p → ℝ) : ℝ :=
  vectorMatrixDensity (fun i => coefficientAmplitude J α (x i)) (fun _ => ε) y

/-- This is the literal smoothed observation integral of the constructed field. -/
theorem fieldJointDensity_eq_observation (p q J : ℕ) (α ε : ℝ)
    (x : Fin q → V) (y : Fin q → Fin p → ℝ) :
    fieldJointDensity p q J α ε x y =
      ∫ ξ, vectorObservationProduct p q J α ε x y ξ ∂vectorCoefficientLaw p J V := rfl

/-- The actual finite field satisfies the mixed L1 bound with regularized
nearest-other distances, including repeated samples and a finite scale cutoff. -/
theorem integral_abs_mixedDifference_fieldJointDensity (p q J : ℕ) (hp : 1 ≤ p)
    (α ε ℓ : ℝ) (hα : 0 < α) (hε : 0 < ε) (hℓ : 0 < ℓ)
    (hfine : dyadicRadius J ≤ ℓ / 8)
    (x : Fin q → V) (δ : Fin q → ℝ)
    (hδ0 : ∀ i, 0 ≤ δ i) (hδone : ∀ i, δ i ≤ 1)
    (hresolved : ∀ i, δ i = 0 ∨ ℓ ≤ δ i)
    (hseparation : ∀ i j : Fin q, j ≠ i → δ i ≤ dist (x i) (x j))
    (h : Fin q → Fin p → ℝ) (D : Fin q → ℝ) (hD0 : ∀ i, 0 ≤ D i)
    (hD : ∀ i j, |h i j| ≤ D i) (γ : ℝ) (hγ : 0 < γ) (hγone : γ ≤ 1) :
    (∫ y, |mixedDifference q h (fieldJointDensity p q J α ε x) y|) ≤
      ∏ i, 2 * (p : ℝ) * ((2 * (8 : ℝ) ^ α) * D i / max ε (δ i ^ α)) ^ γ := by
  obtain ⟨S, a, hA, hzero, hwide⟩ := exists_metric_density_exchange q J α ε ℓ hα hε hℓ
    hfine x δ hδ0 hδone hresolved hseparation
  let A := fun i => coefficientAmplitude J α (x i)
  let w := exchangedWidths S A (fun _ => ε) a
  have hw : ∀ i, 0 < w i := exchangedWidths_pos S A (fun _ => ε) a (fun _ => hε) hA
  have hbound := integral_abs_mixedDifference_vectorMatrixDensity S A (fun _ => ε) a
    (fun _ => hε) hA hzero hp h D hD0 hD γ hγ hγone
  apply hbound.trans
  apply Finset.prod_le_prod₀
  · intro i _
    exact mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      (Real.rpow_nonneg (div_nonneg (hD0 i) (hw i).le) γ)
  · intro i _
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
    apply Real.rpow_le_rpow (div_nonneg (hD0 i) (hw i).le) _ hγ.le
    have hm : 0 < max ε (δ i ^ α) := hε.trans_le (le_max_left _ _)
    have hH : 0 < 2 * (8 : ℝ) ^ α := mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) α)
    apply (div_le_div_iff₀ (hw i) hm).mpr
    have hh := (div_le_iff₀ hH).mp (hwide i)
    have hmultiply := mul_le_mul_of_nonneg_left hh (hD0 i)
    nlinarith

end
end CSSHilbert.FiniteTentFields
