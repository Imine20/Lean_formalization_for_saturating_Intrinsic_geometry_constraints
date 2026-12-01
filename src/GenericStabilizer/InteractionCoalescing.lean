import GenericStabilizer.InteractionCommutator
import GenericStabilizer.InteractionSyndromeAlgebra

/-!
# Coalescing actual interactions into a fixed finite label space

Grouping terms with the same region and check syndrome preserves the actual
operator sum and does not increase any weighted local norm.  The fixed label
space allows successive commutator expansions to be combined even though the
unmerged term indices depend on the expansion order.
-/
namespace GenericStabilizer.InteractionCoalescing
open CSSHilbert FractionalDimension PauliInteractionNorm
open InteractionCommutator InteractionWeightedOverlap
open CoherentPauliLift.LocalSupport
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {ι β : Type*} [Fintype ι] [Fintype β]

/-- Sum of all actual operators with one specified label. -/
def coalesce (f : ι → β) (T : ι → Module.End ℂ (Hilbert n))
    (b : β) : Module.End ℂ (Hilbert n) :=
  ∑ i : ι, if f i = b then T i else 0

/-- No term or multiplicity is lost in grouping. -/
theorem sum_coalesce (f : ι → β) (T : ι → Module.End ℂ (Hilbert n)) :
    (∑ b : β, coalesce f T b) = ∑ i : ι, T i := by
  unfold coalesce
  rw [Finset.sum_comm]
  simp

theorem coalesce_self (f : ι → β) (T : ι → Module.End ℂ (Hilbert n))
    (hself : ∀ i, star (T i) = T i) (b : β) :
    star (coalesce f T b) = coalesce f T b := by
  simp only [coalesce, star_sum]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : f i = b <;> simp [h, hself]

/-- Grouping does not increase any nonnegative weighted operator-norm sum. -/
theorem weighted_norm_coalesce_le (f : ι → β) (T : ι → Module.End ℂ (Hilbert n))
    (w : β → ℝ) (hw : ∀ b, 0 ≤ w b) :
    (∑ b : β, w b * operatorNorm (coalesce f T b)) ≤
      ∑ i : ι, w (f i) * operatorNorm (T i) := by
  calc
    _ ≤ ∑ b : β, w b * ∑ i : ι, operatorNorm (if f i = b then T i else 0) := by
      apply Finset.sum_le_sum
      intro b hb
      apply mul_le_mul_of_nonneg_left _ (hw b)
      simpa only [coalesce] using operatorNorm_sum_le (Finset.univ : Finset ι)
        (fun i => if f i = b then T i else 0)
    _ = ∑ i : ι, ∑ b : β, w b * operatorNorm (if f i = b then T i else 0) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = ∑ i : ι, w (f i) * operatorNorm (T i) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [apply_ite operatorNorm, operatorNorm_zero, mul_ite, mul_zero]
      simp

/-- The actual exponential-weighted norm decreases at every physical qubit. -/
theorem normAt_coalesce_le (κ : ℝ) (f : ι → β) (Y : β → Finset (Fin n))
    (T : ι → Module.End ℂ (Hilbert n)) (q : Fin n) :
    normAt κ Y (coalesce f T) q ≤ normAt κ (fun i => Y (f i)) T q := by
  have h := weighted_norm_coalesce_le f T
    (fun b => if q ∈ Y b then Real.exp (κ * (Y b).card) else 0)
    (fun b => by split_ifs <;> positivity)
  simpa only [normAt, weightedStrength, ite_mul, zero_mul] using h

/-- Finite sums in one genuine strong-support region remain in that region. -/
theorem stronglySupported_sum {C : BinaryStabilizer n}
    (K : CoherentPauliLift C) (G : GeneratingPresentation C)
    (S : Finset (Fin n)) (t : Finset ι) (T : ι → Module.End ℂ (Hilbert n))
    (hT : ∀ i ∈ t, StronglySupported K G (T i) S) :
    StronglySupported K G (∑ i ∈ t, T i) S := by
  induction t using Finset.induction_on with
  | empty => simpa using stronglySupported_zero K G S
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (hT i (Finset.mem_insert_self i t)).add
      (ih (fun j hj => hT j (Finset.mem_insert_of_mem hj)))

/-- Actual strong support is preserved under grouping by region. -/
theorem coalesce_stronglySupported {C : BinaryStabilizer n}
    (K : CoherentPauliLift C) (G : GeneratingPresentation C)
    (f : ι → β) (Y : β → Finset (Fin n)) (T : ι → Module.End ℂ (Hilbert n))
    (hT : ∀ i, StronglySupported K G (T i) (Y (f i))) (b : β) :
    StronglySupported K G (coalesce f T b) (Y b) := by
  unfold coalesce
  apply stronglySupported_sum K G (Y b) Finset.univ
  intro i hi
  by_cases h : f i = b
  · simpa only [h, if_true] using hT i
  · simp only [if_neg h]
    exact stronglySupported_zero K G (Y b)

/-- Grouping preserves the exact check syndrome attached to each label. -/
theorem coalesce_syndrome {C : BinaryStabilizer n}
    (K : CoherentPauliLift C) (G : GeneratingPresentation C)
    (f : ι → β) (u : β → Finset (Fin G.generatorCount))
    (T : ι → Module.End ℂ (Hilbert n))
    (hT : ∀ i, CoherentPauliLift.HasCheckSyndrome K G (u (f i)) (T i)) (b : β) :
    CoherentPauliLift.HasCheckSyndrome K G (u b) (coalesce f T b) := by
  unfold coalesce
  apply InteractionSyndromeAlgebra.syndrome_sum K G Finset.univ _ (u b)
  intro i hi
  by_cases h : f i = b
  · simpa only [h, if_true] using hT i
  · simp only [if_neg h]
    exact InteractionSyndromeAlgebra.syndrome_zero K G (u b)

/-- The common finite labels used by every order of an expansion. -/
abbrev Label {C : BinaryStabilizer n} (G : GeneratingPresentation C) :=
  Finset (Fin n) × Finset (Fin G.generatorCount)

/-- Merge an arbitrary finite interaction by its actual support and syndrome labels. -/
def labelled {C : BinaryStabilizer n} (G : GeneratingPresentation C)
    (X : ι → Finset (Fin n)) (u : ι → Finset (Fin G.generatorCount))
    (T : ι → Module.End ℂ (Hilbert n)) : Label G → Module.End ℂ (Hilbert n) :=
  coalesce (fun i => (X i, u i)) T

@[simp] theorem sum_labelled {C : BinaryStabilizer n} (G : GeneratingPresentation C)
    (X : ι → Finset (Fin n)) (u : ι → Finset (Fin G.generatorCount))
    (T : ι → Module.End ℂ (Hilbert n)) :
    (∑ b : Label G, labelled G X u T b) = ∑ i : ι, T i :=
  sum_coalesce _ _

theorem normAt_labelled_le {C : BinaryStabilizer n} (G : GeneratingPresentation C)
    (κ : ℝ) (X : ι → Finset (Fin n)) (u : ι → Finset (Fin G.generatorCount))
    (T : ι → Module.End ℂ (Hilbert n)) (q : Fin n) :
    normAt κ Prod.fst (labelled G X u T) q ≤ normAt κ X T q :=
  normAt_coalesce_le κ _ Prod.fst T q

end
end GenericStabilizer.InteractionCoalescing
