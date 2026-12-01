import GenericStabilizer.PauliInteractionNorm
import GenericStabilizer.InteractionSupportCounting

/-!
# Size-independent norm conversion for the actual local Pauli decomposition

Restriction to a support of size m embeds the nonzero local Pauli labels into
m copies of the four-element local alphabet. The exact physical Fourier
expansion therefore has total operator norm at most 4^m times the original
operator norm. Combining this with actual check-neighborhood counting gives
an explicit strong-support interaction bound independent of the block size.
-/

namespace GenericStabilizer.PauliInteractionNorm

open CSSHilbert FractionalDimension
open CoherentPauliLift.LocalSupport CoherentPauliLift.InteractionSupportCounting
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ}

/-- All binary Pauli labels supported in the specified physical region. -/
def localLabels (R : Finset (Fin n)) : Finset (Pauli n) :=
  Finset.univ.filter (fun p => Supported p R)

@[simp] theorem mem_localLabels (R : Finset (Fin n)) (p : Pauli n) :
    p ∈ localLabels R ↔ Supported p R := by simp [localLabels]

/-- Only four choices per physical site occur, including the identity choice. -/
theorem localLabels_card_le (R : Finset (Fin n)) : (localLabels R).card ≤ 4 ^ R.card := by
  let f : localLabels R → (R → F2 × F2) := fun p i => (p.val.1 i.val, p.val.2 i.val)
  have hf : Function.Injective f := by
    intro p q hpq
    have hp := (mem_localLabels R p.val).mp p.property
    have hq := (mem_localLabels R q.val).mp q.property
    apply Subtype.ext
    apply Prod.ext
    · funext i
      by_cases hi : i ∈ R
      · exact congrArg (fun g : R → F2 × F2 => (g ⟨i, hi⟩).1) hpq
      · rw [(hp i hi).1, (hq i hi).1]
    · funext i
      by_cases hi : i ∈ R
      · exact congrArg (fun g : R → F2 × F2 => (g ⟨i, hi⟩).2) hpq
      · rw [(hp i hi).2, (hq i hi).2]
  have h := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_prod, F2, ZMod.card,
    show 2 * 2 = 4 by decide] using h

/-- The sum of actual component norms is controlled by the local support size. -/
theorem pauliTerms_norm_sum_le {T : Module.End ℂ (Hilbert n)} {R : Finset (Fin n)}
    (hT : OperatorSupported T R) :
    (∑ p : Pauli n, operatorNorm (pauliTerm T p)) ≤
      (4 : ℝ) ^ R.card * operatorNorm T := by
  have heq : (∑ p ∈ localLabels R, operatorNorm (pauliTerm T p)) =
      ∑ p : Pauli n, operatorNorm (pauliTerm T p) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro p hp hpn
    have hnot : ¬ Supported p R := fun h => hpn ((mem_localLabels R p).mpr h)
    rw [pauliTerm_zero_of_not_supported hT p hnot]
    simp [operatorNorm]
  calc
    (∑ p : Pauli n, operatorNorm (pauliTerm T p)) =
        ∑ p ∈ localLabels R, operatorNorm (pauliTerm T p) := heq.symm
    _ ≤ ∑ _p ∈ localLabels R, operatorNorm T :=
      Finset.sum_le_sum (fun p _ => pauliTerm_norm_le T p)
    _ = ((localLabels R).card : ℝ) * operatorNorm T := by simp
    _ ≤ (4 : ℝ) ^ R.card * operatorNorm T :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast localLabels_card_le R)
        (operatorNorm_nonneg T)

theorem pauliTerms_norm_sum_le_uniform {T : Module.End ℂ (Hilbert n)}
    {R : Finset (Fin n)} (hT : OperatorSupported T R) (M : ℕ) (hR : R.card ≤ M) :
    (∑ p : Pauli n, operatorNorm (pauliTerm T p)) ≤
      (4 : ℝ) ^ M * operatorNorm T := by
  apply (pauliTerms_norm_sum_le hT).trans
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hR)
    (operatorNorm_nonneg T)

/-- The refined finite interaction sums to precisely the original operator. -/
theorem refined_interaction_sum {ι : Type*} [Fintype ι]
    (T : ι → Module.End ℂ (Hilbert n)) :
    (∑ ip : ι × Pauli n, pauliTerm (T ip.1) ip.2) = ∑ i : ι, T i := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i hi
  exact pauliTerms_sum (T i)

/-- Genuine finite-range to strong-support weighted norm conversion. The
 constants depend only on support size, check degree and the chosen weight. -/
theorem refined_interaction_weighted_bound {C : BinaryStabilizer n}
    (G : GeneratingPresentation C) {ι : Type*} [Fintype ι] (D M : ℕ)
    (hD : ∀ q, (Finset.univ.filter (G.graph.Adj q)).card ≤ D)
    (κ : ℝ) (hκ : 0 ≤ κ) (X : ι → Finset (Fin n)) (hX : ∀ i, (X i).card ≤ M)
    (T : ι → Module.End ℂ (Hilbert n)) (hT : ∀ i, OperatorSupported (T i) (X i))
    (η : ℝ) (hη : 0 ≤ η) (hlocal : ∀ q, incidence X (fun i => operatorNorm (T i)) q ≤ η)
    (q : Fin n) :
    weightedExpanded G κ (fun ip : ι × Pauli n => X ip.1)
      (fun ip => operatorNorm (pauliTerm (T ip.1) ip.2)) q ≤
      (D + 1 : ℝ) * Real.exp (κ * ((D + 1) * M : ℕ)) * 4 ^ M * η := by
  have heq : weightedExpanded G κ (fun ip : ι × Pauli n => X ip.1)
      (fun ip => operatorNorm (pauliTerm (T ip.1) ip.2)) q =
      weightedExpanded G κ X (fun i => ∑ p : Pauli n, operatorNorm (pauliTerm (T i) p)) q := by
    rw [weightedExpanded, Fintype.sum_prod_type, weightedExpanded]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hq : q ∈ closedNeighborhood G (X i)
    · simp only [if_pos hq, Finset.mul_sum]
    · simp only [if_neg hq, Finset.sum_const_zero]
  rw [heq]
  exact weightedExpanded_of_refinement G D M hD κ hκ X hX
    (fun i => ∑ p : Pauli n, operatorNorm (pauliTerm (T i) p))
    (fun i => operatorNorm (T i))
    (fun i => Finset.sum_nonneg (fun p _ => operatorNorm_nonneg _))
    (4 ^ M) η (by positivity) hη
    (fun i => pauliTerms_norm_sum_le_uniform (hT i) M (hX i)) hlocal q

end
end GenericStabilizer.PauliInteractionNorm
