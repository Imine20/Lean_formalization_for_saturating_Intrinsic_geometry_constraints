import GenericStabilizer.SpectralCoordinateBounds

/-! Actual Rayleigh bounds for a small physical operator-norm remainder. -/
namespace GenericStabilizer.SmallRemainderEnergy
open CSSHilbert PauliInteractionNorm SpectralCoordinateBounds
noncomputable section
variable {n : ℕ}
variable (H Pj E : Module.End ℂ (Hilbert n)) (γ ε : ℝ)
variable (hγ : 0 ≤ γ) (hE : operatorNorm E ≤ ε)
variable (hcoercive : ∀ f, γ * ‖(1 - Pj) f‖ ^ 2 ≤ (inner ℂ f (H f)).re)

include hE in
theorem remainder_energy_le (f : Hilbert n) : |(inner ℂ f (E f)).re| ≤ ε * ‖f‖ ^ 2 :=
  (remainder_energy_abs_le E f).trans (mul_le_mul_of_nonneg_right hE (sq_nonneg _))

include hγ hE hcoercive in
theorem total_energy_lower (f : Hilbert n) :
    -ε * ‖f‖ ^ 2 ≤ (inner ℂ f ((H + E) f)).re := by
  have hb := (abs_le.mp (remainder_energy_le E ε hE f)).1
  have hh : 0 ≤ (inner ℂ f (H f)).re :=
    (mul_nonneg hγ (sq_nonneg _)).trans (hcoercive f)
  simp only [LinearMap.add_apply, inner_add_right, Complex.add_re]
  linarith

include hE hcoercive in
theorem total_energy_lower_of_Pzero (f : Hilbert n) (hf : Pj f = 0) :
    (γ - ε) * ‖f‖ ^ 2 ≤ (inner ℂ f ((H + E) f)).re := by
  have hh := hcoercive f
  simp only [LinearMap.sub_apply, Module.End.one_apply, hf, sub_zero] at hh
  have hb := (abs_le.mp (remainder_energy_le E ε hE f)).1
  simp only [LinearMap.add_apply, inner_add_right, Complex.add_re]
  nlinarith

include hE in
theorem total_energy_upper_on_range (hHP : H * Pj = 0) (f : Hilbert n)
    (hf : f ∈ LinearMap.range Pj) : (inner ℂ f ((H + E) f)).re ≤ ε * ‖f‖ ^ 2 := by
  obtain ⟨g, hg⟩ := hf
  have hz : H f = 0 := by
    rw [← hg]
    exact LinearMap.congr_fun hHP g
  have hb := (abs_le.mp (remainder_energy_le E ε hE f)).2
  simpa only [LinearMap.add_apply, hz, zero_add] using hb

include hγ hE hcoercive in
/-- Every individual actual eigenvalue obeys the lower band endpoint. -/
theorem eigenvalue_lower (t : ℝ) (f : Hilbert n) (hf : f ≠ 0)
    (he : (H + E) f = (t : ℂ) • f) : -ε ≤ t := by
  have hl := total_energy_lower H Pj E γ ε hγ hE hcoercive f
  have hinner : inner ℂ f f = Complex.ofReal (‖f‖ ^ 2) := by
    rw [inner_self_eq_norm_sq_to_K]
    exact (Complex.ofReal_pow ‖f‖ 2).symm
  rw [he, inner_smul_right, hinner] at hl
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero] at hl
  exact (mul_le_mul_iff_left₀ (sq_pos_of_pos (norm_pos_iff.mpr hf))).mp hl

end
end GenericStabilizer.SmallRemainderEnergy
