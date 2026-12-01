import GenericStabilizer.InteractionSWStep
import Mathlib.Data.Finset.Lattice.Fold

/-! The actual maximum per-qubit weighted interaction norm, including n=0. -/
set_option backward.isDefEq.respectTransparency false
namespace GenericStabilizer.InteractionFiniteNorm
open CSSHilbert FractionalDimension PauliInteractionNorm
open InteractionCommutator InteractionWeightedOverlap InteractionSWStep
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {ι ϑ : Type*} [Fintype ι] [Fintype ϑ]

def localNormNN (κ : ℝ) (X : ι → Finset (Fin n))
    (T : ι → Module.End ℂ (Hilbert n)) : NNReal :=
  Finset.univ.sup (fun q : Fin n =>
    ⟨normAt κ X T q, weightedStrength_nonneg κ X _ (fun i => operatorNorm_nonneg _) q⟩)

def localNorm (κ : ℝ) (X : ι → Finset (Fin n))
    (T : ι → Module.End ℂ (Hilbert n)) : ℝ := localNormNN κ X T

theorem localNorm_nonneg (κ : ℝ) (X : ι → Finset (Fin n))
    (T : ι → Module.End ℂ (Hilbert n)) : 0 ≤ localNorm κ X T := (localNormNN κ X T).property

theorem normAt_le_localNorm (κ : ℝ) (X : ι → Finset (Fin n))
    (T : ι → Module.End ℂ (Hilbert n)) (q : Fin n) : normAt κ X T q ≤ localNorm κ X T := by
  exact_mod_cast (Finset.le_sup (f := fun q : Fin n =>
    (⟨normAt κ X T q, weightedStrength_nonneg κ X _ (fun i => operatorNorm_nonneg _) q⟩ : NNReal))
    (Finset.mem_univ q))

theorem localNorm_le (κ : ℝ) (X : ι → Finset (Fin n))
    (T : ι → Module.End ℂ (Hilbert n)) (B : ℝ) (hB : 0 ≤ B)
    (hT : ∀ q, normAt κ X T q ≤ B) : localNorm κ X T ≤ B := by
  exact_mod_cast (Finset.sup_le (f := fun q : Fin n =>
    (⟨normAt κ X T q, weightedStrength_nonneg κ X _ (fun i => operatorNorm_nonneg _) q⟩ : NNReal))
    (a := (⟨B, hB⟩ : NNReal)) (fun q hq => hT q))

theorem localNorm_mono {κ' κ : ℝ} (hκ : κ' ≤ κ) (X : ι → Finset (Fin n))
    (T : ι → Module.End ℂ (Hilbert n)) : localNorm κ' X T ≤ localNorm κ X T := by
  apply localNorm_le κ' X T _ (localNorm_nonneg κ X T)
  intro q
  exact (InteractionNestedCommutator.normAt_mono κ' κ hκ X T q).trans (normAt_le_localNorm κ X T q)

theorem localNorm_add_le (κ : ℝ) (X : ι → Finset (Fin n))
    (T U : ι → Module.End ℂ (Hilbert n)) :
    localNorm κ X (fun i => T i + U i) ≤ localNorm κ X T + localNorm κ X U := by
  apply localNorm_le κ X _ _ (add_nonneg (localNorm_nonneg κ X T) (localNorm_nonneg κ X U))
  intro q
  exact (normAt_add_le κ X T U q).trans
    (add_le_add (normAt_le_localNorm κ X T q) (normAt_le_localNorm κ X U q))

omit [Fintype ι] in
theorem normAt_sum_le (κ : ℝ) (Y : ϑ → Finset (Fin n))
    (s : Finset ι) (T : ι → ϑ → Module.End ℂ (Hilbert n)) (q : Fin n) :
    normAt κ Y (fun j => ∑ i ∈ s, T i j) q ≤ ∑ i ∈ s, normAt κ Y (T i) q := by
  induction s using Finset.induction_on with
  | empty => simp [normAt, weightedStrength, operatorNorm_zero]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (normAt_add_le κ Y (T i) (fun j => ∑ i ∈ s, T i j) q).trans (add_le_add le_rfl ih)

omit [Fintype ι] in
theorem localNorm_sum_le (κ : ℝ) (Y : ϑ → Finset (Fin n))
    (s : Finset ι) (T : ι → ϑ → Module.End ℂ (Hilbert n)) :
    localNorm κ Y (fun j => ∑ i ∈ s, T i j) ≤ ∑ i ∈ s, localNorm κ Y (T i) := by
  apply localNorm_le κ Y _ _ (Finset.sum_nonneg (fun i hi => localNorm_nonneg κ Y (T i)))
  intro q
  exact (normAt_sum_le κ Y s T q).trans (Finset.sum_le_sum (fun i hi => normAt_le_localNorm κ Y (T i) q))

end
end GenericStabilizer.InteractionFiniteNorm
