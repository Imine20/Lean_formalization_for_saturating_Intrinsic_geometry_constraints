import GenericStabilizer.CheckHamiltonian
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# The unperturbed spectral gap of the actual check Hamiltonian

A nonzero-energy eigenvector has a nonzero component in the range of some
listed check penalty. That component is still an eigenvector, because the
checks commute. Its own check contributes its whole squared norm to the
positive energy sum, giving an eigenvalue at least one. No perturbative
stability assertion or simultaneous diagonalization is assumed.
-/

namespace GenericStabilizer
open CSSHilbert FractionalDimension
open scoped BigOperators
noncomputable section
variable {n : ℕ} {C : BinaryStabilizer n}

namespace CoherentPauliLift
variable (L : CoherentPauliLift C)

/-- Each listed check contributes a nonnegative summand to the full energy. -/
theorem checkHamiltonian_energy_ge_check (G : GeneratingPresentation C)
    (j : Fin G.generatorCount) (f : Hilbert n) :
    (inner ℂ (checkPenalty L (checkLabel G j) f)
      (checkPenalty L (checkLabel G j) f)).re ≤
        (inner ℂ f (checkHamiltonian L G f)).re := by
  classical
  rw [checkHamiltonian_energy]
  exact Finset.single_le_sum
    (fun k _ => inner_self_nonneg (𝕜 := ℂ)
      (x := checkPenalty L (checkLabel G k) f)) (Finset.mem_univ j)

/-- The full energy is real because it is a sum of check squared norms. -/
theorem checkHamiltonian_energy_im (G : GeneratingPresentation C) (f : Hilbert n) :
    (inner ℂ f (checkHamiltonian L G f)).im = 0 := by
  classical
  rw [checkHamiltonian, LinearMap.sum_apply, inner_sum, Complex.im_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [checkPenalty_inner]
  exact inner_self_im (𝕜 := ℂ) (checkPenalty L (checkLabel G j) f)

/-- Every eigenvalue of the actual Hamiltonian is real. -/
theorem checkHamiltonian_eigenvalue_im_eq_zero (G : GeneratingPresentation C)
    {ev : ℂ} {f : Hilbert n} (hf : f ≠ 0)
    (he : checkHamiltonian L G f = ev • f) : ev.im = 0 := by
  have h := checkHamiltonian_energy_im L G f
  rw [he, inner_smul_right, Complex.mul_im] at h
  have him : (inner ℂ f f).im = 0 := inner_self_im (𝕜 := ℂ) f
  rw [him, mul_zero, zero_add] at h
  have hpos : 0 < (inner ℂ f f).re := (re_inner_self_pos (𝕜 := ℂ)).mpr hf
  exact (mul_eq_zero.mp h).resolve_right (ne_of_gt hpos)

/-- Every nonzero real eigenvalue is at least one, for the literal listed checks. -/
theorem checkHamiltonian_real_eigenvalue_gap (G : GeneratingPresentation C)
    {ev : ℝ} {f : Hilbert n} (hf : f ≠ 0)
    (he : checkHamiltonian L G f = (ev : ℂ) • f) : ev = 0 ∨ 1 ≤ ev := by
  classical
  by_cases hev : ev = 0
  · exact Or.inl hev
  right
  have hcheck : ∃ j : Fin G.generatorCount, checkPenalty L (checkLabel G j) f ≠ 0 := by
    by_contra h
    push Not at h
    have hz : checkHamiltonian L G f = 0 :=
      (checkHamiltonian_apply_eq_zero_iff L G f).mpr h
    have hc : (ev : ℂ) ≠ 0 := by exact_mod_cast hev
    exact (smul_ne_zero hc hf) (he.symm.trans hz)
  obtain ⟨j, hj⟩ := hcheck
  let g : Hilbert n := checkPenalty L (checkLabel G j) f
  have hg : g ≠ 0 := hj
  have hfix : checkPenalty L (checkLabel G j) g = g := by
    exact LinearMap.congr_fun (checkPenalty_sq L (checkLabel G j)) f
  have heg : checkHamiltonian L G g = (ev : ℂ) • g := by
    calc
      checkHamiltonian L G g = checkPenalty L (checkLabel G j)
          (checkHamiltonian L G f) :=
        LinearMap.congr_fun (checkHamiltonian_commute_checkPenalty L G (checkLabel G j)) f
      _ = (ev : ℂ) • g := by rw [he, map_smul]
  have hle := checkHamiltonian_energy_ge_check L G j g
  rw [hfix, heg, inner_smul_right] at hle
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero] at hle
  have hpos : 0 < (inner ℂ g g).re := (re_inner_self_pos (𝕜 := ℂ)).mpr hg
  apply (mul_le_mul_iff_left₀ hpos).mp
  simpa only [one_mul] using hle

/-- Complex eigenvalues lie at zero or on the real interval [1, infinity). -/
theorem checkHamiltonian_eigenvalue_gap (G : GeneratingPresentation C)
    {ev : ℂ} {f : Hilbert n} (hf : f ≠ 0)
    (he : checkHamiltonian L G f = ev • f) :
    ev = 0 ∨ (ev.im = 0 ∧ 1 ≤ ev.re) := by
  have him := checkHamiltonian_eigenvalue_im_eq_zero L G hf he
  have hreal : (ev.re : ℂ) = ev := by
    apply Complex.ext
    · simp
    · simpa using him.symm
  have he' : checkHamiltonian L G f = (ev.re : ℂ) • f := by
    rw [hreal]
    exact he
  rcases checkHamiltonian_real_eigenvalue_gap L G hf he' with hzero | hgap
  · left
    apply Complex.ext
    · simpa using hzero
    · simpa using him
  · exact Or.inr ⟨him, hgap⟩

/-- The actual finite-dimensional operator spectrum has no points between zero and one. -/
theorem checkHamiltonian_spectrum_gap (G : GeneratingPresentation C)
    {ev : ℂ} (hev : ev ∈ spectrum ℂ (checkHamiltonian L G)) :
    ev = 0 ∨ (ev.im = 0 ∧ 1 ≤ ev.re) := by
  have heig : (checkHamiltonian L G).HasEigenvalue ev :=
    Module.End.HasEigenvalue.of_mem_spectrum hev
  obtain ⟨f, hf⟩ := heig.exists_hasEigenvector
  exact checkHamiltonian_eigenvalue_gap L G hf.2 hf.apply_eq_smul

end CoherentPauliLift
end
end GenericStabilizer
