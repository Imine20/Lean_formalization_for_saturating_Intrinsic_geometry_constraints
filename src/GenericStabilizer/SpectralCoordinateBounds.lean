import GenericStabilizer.OperatorNormAlgebra
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Actual orthonormal spectral coordinates and finite band subspaces. -/
namespace GenericStabilizer.SpectralCoordinateBounds
open CSSHilbert FractionalDimension PauliInteractionNorm
open scoped BigOperators Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} {ι : Type*} [Fintype ι]
variable (b : OrthonormalBasis ι ℂ (Hilbert n))
variable (T : Module.End ℂ (Hilbert n)) (hT : T.IsSymmetric) (e : ι → ℝ)
variable (he : ∀ i, T (b i) = (e i : ℂ) • b i)

include hT he in
/-- The actual energy is the weighted sum of squared orthonormal coordinates. -/
theorem energy_diagonal (f : Hilbert n) :
    (inner ℂ f (T f)).re = ∑ i : ι, e i * ‖inner ℂ (b i) f‖ ^ 2 := by
  have hcoef (i : ι) : inner ℂ (b i) (T f) = (e i : ℂ) * inner ℂ (b i) f := by
    have h := (hT (b i) f).symm
    rw [he i, inner_smul_left] at h
    simpa using h
  rw [← b.sum_inner_mul_inner f (T f), Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i hi
  calc
    (inner ℂ f (b i) * inner ℂ (b i) (T f)).re =
        ((e i : ℂ) * (inner ℂ f (b i) * inner ℂ (b i) f)).re := by rw [hcoef]; congr 1; ring
    _ = e i * ‖inner ℂ (b i) f‖ ^ 2 := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hm : (inner ℂ f (b i) * inner ℂ (b i) f).re = ‖inner ℂ f (b i) * inner ℂ (b i) f‖ :=
        inner_mul_symm_re_eq_norm (𝕜 := ℂ) f (b i)
      rw [hm, norm_mul, norm_inner_symm f (b i), ← pow_two]

/-- The span of exactly the chosen orthonormal eigenvectors. -/
def bandSpace (J : Finset ι) : Submodule ℂ (Hilbert n) :=
  Submodule.span ℂ (Set.range (fun i : J => b i.val))

theorem bandSpace_finrank (J : Finset ι) : Module.finrank ℂ (bandSpace b J) = J.card := by
  simpa only [bandSpace, Fintype.card_coe, Function.comp_def] using
    finrank_span_eq_card (b.orthonormal.linearIndependent.comp (fun i : J => i.val) Subtype.val_injective)

theorem mem_bandSpace_of_mem (J : Finset ι) (i : ι) (hi : i ∈ J) : b i ∈ bandSpace b J :=
  Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩

theorem bandSpace_coordinate_zero (J : Finset ι) {f : Hilbert n} (hf : f ∈ bandSpace b J)
    (i : ι) (hi : i ∉ J) : inner ℂ (b i) f = 0 := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨j, rfl⟩ := hf
    have hij : i ≠ j.val := fun h => hi (h ▸ j.property)
    rw [b.inner_eq_ite, if_neg hij]
  | zero => exact inner_zero_right _
  | add f g _ _ hf hg => rw [inner_add_right, hf, hg, add_zero]
  | smul a f _ hf => rw [inner_smul_right, hf, mul_zero]

theorem mem_bandSpace_of_coordinate_zero (J : Finset ι) (f : Hilbert n)
    (hf : ∀ i ∉ J, inner ℂ (b i) f = 0) : f ∈ bandSpace b J := by
  rw [← b.sum_repr' f]
  apply Submodule.sum_mem
  intro i hi
  by_cases hij : i ∈ J
  · exact Submodule.smul_mem _ _ (mem_bandSpace_of_mem b J i hij)
  · rw [hf i hij, zero_smul]
    exact Submodule.zero_mem _

include hT he in
/-- Rayleigh upper bound on the actual selected finite spectral subspace. -/
theorem bandSpace_energy_le (J : Finset ι) (t : ℝ) (hJ : ∀ i ∈ J, e i ≤ t)
    {f : Hilbert n} (hf : f ∈ bandSpace b J) : (inner ℂ f (T f)).re ≤ t * ‖f‖ ^ 2 := by
  rw [energy_diagonal b T hT e he]
  calc
    (∑ i : ι, e i * ‖inner ℂ (b i) f‖ ^ 2) ≤ ∑ i : ι, t * ‖inner ℂ (b i) f‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases hij : i ∈ J
      · exact mul_le_mul_of_nonneg_right (hJ i hij) (sq_nonneg _)
      · rw [bandSpace_coordinate_zero b J hf i hij]
        simp
    _ = t * ‖f‖ ^ 2 := by rw [← Finset.mul_sum, b.sum_sq_norm_inner_right]

include hT he in
/-- A nonzero vector whose nonzero spectral coordinates all lie strictly
 above t has energy strictly greater than t times its squared norm. -/
theorem energy_gt_of_coordinate_support (t : ℝ) (f : Hilbert n) (hf : f ≠ 0)
    (hs : ∀ i, inner ℂ (b i) f ≠ 0 → t < e i) :
    t * ‖f‖ ^ 2 < (inner ℂ f (T f)).re := by
  have hex : ∃ i, inner ℂ (b i) f ≠ 0 := by
    by_contra hn
    have hz : ∀ i, inner ℂ (b i) f = 0 := fun i => not_not.mp (not_exists.mp hn i)
    apply hf
    rw [← b.sum_repr' f]
    simp only [hz, zero_smul, Finset.sum_const_zero]
  obtain ⟨i, hi⟩ := hex
  rw [energy_diagonal b T hT e he, ← b.sum_sq_norm_inner_right f, Finset.mul_sum]
  apply Finset.sum_lt_sum
  · intro j hj
    by_cases hz : inner ℂ (b j) f = 0
    · simp only [hz, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, le_refl]
    · exact mul_le_mul_of_nonneg_right (hs j hz).le (sq_nonneg _)
  · exact ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_right (hs i hi)
      (sq_pos_of_pos (norm_pos_iff.mpr hi))⟩

/-- Any bounded physical remainder changes a vector's real energy by at most
 its true operator norm times the vector's squared norm. -/
theorem remainder_energy_abs_le (E : Module.End ℂ (Hilbert n)) (f : Hilbert n) :
    |(inner ℂ f (E f)).re| ≤ operatorNorm E * ‖f‖ ^ 2 := by
  calc
    _ ≤ ‖inner ℂ f (E f)‖ := Complex.abs_re_le_norm _
    _ ≤ ‖f‖ * ‖E f‖ := norm_inner_le_norm _ _
    _ ≤ ‖f‖ * (operatorNorm E * ‖f‖) :=
      mul_le_mul_of_nonneg_left ((LinearMap.toContinuousLinearMap E).le_opNorm f) (norm_nonneg f)
    _ = operatorNorm E * ‖f‖ ^ 2 := by ring

end
end GenericStabilizer.SpectralCoordinateBounds
