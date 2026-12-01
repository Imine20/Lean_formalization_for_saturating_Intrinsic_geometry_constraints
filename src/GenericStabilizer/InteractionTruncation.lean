import GenericStabilizer.InteractionSyndromeAlgebra
import GenericStabilizer.InteractionSeries

/-! Actual finite-support truncation and its exponentially small total
operator remainder. Empty-support terms are accounted for explicitly. -/
namespace GenericStabilizer.InteractionTruncation
open CSSHilbert FractionalDimension PauliInteractionNorm InteractionCommutator
open InteractionWeightedOverlap CoherentPauliLift CoherentPauliLift.LocalSupport
open InteractionSyndromeAlgebra
open scoped BigOperators Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} {ι : Type*} [Fintype ι]

def small (X : ι → Finset (Fin n)) (T : ι → Module.End ℂ (Hilbert n))
    (cutoff : ℝ) (i : ι) : Module.End ℂ (Hilbert n) :=
  if ((X i).card : ℝ) < cutoff then T i else 0

def large (X : ι → Finset (Fin n)) (T : ι → Module.End ℂ (Hilbert n))
    (cutoff : ℝ) (i : ι) : Module.End ℂ (Hilbert n) :=
  if ((X i).card : ℝ) < cutoff then 0 else T i

theorem small_add_large (X : ι → Finset (Fin n)) (T : ι → Module.End ℂ (Hilbert n))
    (cutoff : ℝ) (i : ι) : small X T cutoff i + large X T cutoff i = T i := by
  unfold small large
  split_ifs <;> simp

theorem small_sum_add_large_sum (X : ι → Finset (Fin n))
    (T : ι → Module.End ℂ (Hilbert n)) (cutoff : ℝ) :
    (∑ i, small X T cutoff i) + ∑ i, large X T cutoff i = ∑ i, T i := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => small_add_large X T cutoff i)

theorem small_self (X : ι → Finset (Fin n)) (T : ι → Module.End ℂ (Hilbert n))
    (hT : ∀ i, star (T i) = T i) (cutoff : ℝ) (i : ι) :
    star (small X T cutoff i) = small X T cutoff i := by
  unfold small
  split_ifs <;> simp [hT]

theorem large_self (X : ι → Finset (Fin n)) (T : ι → Module.End ℂ (Hilbert n))
    (hT : ∀ i, star (T i) = T i) (cutoff : ℝ) (i : ι) :
    star (large X T cutoff i) = large X T cutoff i := by
  unfold large
  split_ifs <;> simp [hT]

theorem truncation_stronglySupported {C : BinaryStabilizer n}
    (K : CoherentPauliLift C) (G : GeneratingPresentation C)
    (X : ι → Finset (Fin n)) (T : ι → Module.End ℂ (Hilbert n))
    (hT : ∀ i, StronglySupported K G (T i) (X i)) (cutoff : ℝ) (i : ι) :
    StronglySupported K G (small X T cutoff i) (X i) ∧
      StronglySupported K G (large X T cutoff i) (X i) := by
  unfold small large
  split_ifs
  · exact ⟨hT i, stronglySupported_zero K G _⟩
  · exact ⟨stronglySupported_zero K G _, hT i⟩

theorem truncation_syndrome {C : BinaryStabilizer n}
    (K : CoherentPauliLift C) (G : GeneratingPresentation C)
    (X : ι → Finset (Fin n)) (T : ι → Module.End ℂ (Hilbert n))
    (a : ι → Finset (Fin G.generatorCount))
    (hT : ∀ i, HasCheckSyndrome K G (a i) (T i)) (cutoff : ℝ) (i : ι) :
    HasCheckSyndrome K G (a i) (small X T cutoff i) ∧
      HasCheckSyndrome K G (a i) (large X T cutoff i) := by
  unfold small large
  split_ifs
  · exact ⟨hT i, syndrome_zero K G _⟩
  · exact ⟨syndrome_zero K G _, hT i⟩

theorem normAt_small_le (kappa : ℝ) (X : ι → Finset (Fin n))
    (T : ι → Module.End ℂ (Hilbert n)) (cutoff : ℝ) (q : Fin n) :
    normAt kappa X (small X T cutoff) q ≤ normAt kappa X T q := by
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : ((X i).card : ℝ) < cutoff <;> by_cases hq : q ∈ X i
  all_goals simp [normAt, weightedStrength, small, hi, hq]
  exact mul_nonneg (Real.exp_pos _).le (operatorNorm_nonneg _)

theorem normAt_large_le (kappa kappa' : ℝ) (hk : kappa' ≤ kappa)
    (X : ι → Finset (Fin n)) (T : ι → Module.End ℂ (Hilbert n))
    (cutoff : ℝ) (q : Fin n) :
    normAt kappa' X (large X T cutoff) q ≤
      Real.exp (-(kappa-kappa')*cutoff) * normAt kappa X T q := by
  unfold normAt weightedStrength
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : ((X i).card : ℝ) < cutoff
  · simp only [large, ite_eq_left hi, operatorNorm_zero, mul_zero, ite_self]
    split_ifs
    · exact mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (Real.exp_pos _).le (operatorNorm_nonneg _))
    · simp
  · have hc : cutoff ≤ ((X i).card : ℝ) := le_of_not_gt hi
    have he : Real.exp (kappa' * (X i).card) ≤
        Real.exp (-(kappa-kappa')*cutoff) * Real.exp (kappa*(X i).card) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hc)]
    by_cases hq : q ∈ X i
    · simp only [large, ite_eq_right hi, ite_eq_left hq]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right he (operatorNorm_nonneg (T i))
    · simp only [ite_eq_right hq, mul_zero, le_refl]

theorem large_empty_eq_zero (X : ι → Finset (Fin n))
    (T : ι → Module.End ℂ (Hilbert n)) (cutoff : ℝ) (hc : 0 < cutoff)
    (i : ι) (hi : X i = ∅) : large X T cutoff i = 0 := by
  simp [large, hi, hc]

/-- Double counting actual support incidences controls the total norm when
empty-region terms vanish; no scalar energy is silently discarded. -/
theorem operatorNorm_sum_le_of_normAt_zero (X : ι → Finset (Fin n))
    (T : ι → Module.End ℂ (Hilbert n))
    (hempty : ∀ i, X i = ∅ → T i = 0) (eta : ℝ)
    (hlocal : ∀ q : Fin n, normAt 0 X T q ≤ eta) :
    operatorNorm (∑ i, T i) ≤ (n : ℝ)*eta := by
  have hcount : (∑ i : ι, ((X i).card : ℝ)*operatorNorm (T i)) =
      ∑ q : Fin n, normAt 0 X T q := by
    unfold normAt weightedStrength
    simp only [zero_mul, Real.exp_zero, one_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_filter]
    simp
  calc
    _ ≤ ∑ i : ι, operatorNorm (T i) := operatorNorm_sum_le Finset.univ T
    _ ≤ ∑ i : ι, ((X i).card : ℝ)*operatorNorm (T i) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : X i = ∅
      · simp [hempty i hi]
      · have hc : (1 : ℝ) ≤ (X i).card := by
          exact_mod_cast Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hi)
        nlinarith [operatorNorm_nonneg (T i)]
    _ = ∑ q : Fin n, normAt 0 X T q := hcount
    _ ≤ ∑ q : Fin n, eta := Finset.sum_le_sum (fun q _ => hlocal q)
    _ = (n : ℝ)*eta := by simp

theorem large_operatorNorm_sum_le (kappa : ℝ) (hk : 0 ≤ kappa)
    (X : ι → Finset (Fin n)) (T : ι → Module.End ℂ (Hilbert n))
    (cutoff : ℝ) (hc : 0 < cutoff) (eta : ℝ)
    (hlocal : ∀ q : Fin n, normAt kappa X T q ≤ eta) :
    operatorNorm (∑ i, large X T cutoff i) ≤
      (n : ℝ)*Real.exp (-kappa*cutoff)*eta := by
  have hloc (q : Fin n) : normAt 0 X (large X T cutoff) q ≤ Real.exp (-kappa*cutoff)*eta := by
    have h := normAt_large_le kappa 0 hk X T cutoff q
    simp only [sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hlocal q) (Real.exp_pos _).le)
  have h := operatorNorm_sum_le_of_normAt_zero X (large X T cutoff)
    (large_empty_eq_zero X T cutoff hc) _ hloc
  simpa only [mul_assoc] using h

end
end GenericStabilizer.InteractionTruncation
