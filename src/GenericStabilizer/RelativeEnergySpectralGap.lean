import GenericStabilizer.GlobalRelativeEnergyBound
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Actual spectral gap for the relatively bounded, vacuum-annihilating part

The original code space remains exactly the kernel. Nonzero spectral points
of the actual self-adjoint operator H0+D are at least 1-W. This addresses the
relative-energy part of perturbative stability; a remaining small-norm tail
is deliberately not part of this theorem's hypotheses or conclusion.
-/
namespace GenericStabilizer.RelativeEnergySpectralGap
open CSSHilbert FractionalDimension CoherentPauliLift CoherentPauliLift.LocalSupport
open LocalProjectorIndistinguishability LocalProjectorEnergyBound GlobalRelativeEnergyBound InteractionCommutator
open scoped BigOperators Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} {C : BinaryStabilizer n}
variable (K : CoherentPauliLift C) (G : GeneratingPresentation C)
variable {ι : Type*} [Fintype ι]

/-- The local vacuum of the complete original check list is the actual code projector. -/
theorem localProjector_univ : localCheckProjector K G Finset.univ = projector K := by
  rw [← syndromeProjector_empty K G]
  simp only [localCheckProjector, localCheckProjectorA, syndromeProjector, syndromeProjectorA,
    Finset.prod_empty, Finset.compl_empty, one_mul]

theorem checkHamiltonian_coercive (f : Hilbert n) :
    ‖(1 - projector K) f‖ ^ 2 ≤ (inner ℂ f (checkHamiltonian K G f)).re := by
  have h := local_complement_norm_sq_le K G Finset.univ f
  rw [localProjector_univ, ← checkHamiltonian_energy_eq_sum K G f] at h
  exact h

/-- Local right annihilation forces literal annihilation of the global code. -/
theorem sum_mul_global_zero (S : ι → Finset (Fin n)) (D : ι → Module.End ℂ (Hilbert n))
    (hright : ∀ i, D i * localCheckProjector K G (containedChecks G (S i)) = 0) :
    (∑ i : ι, D i) * projector K = 0 := by
  rw [Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro i hi
  calc
    D i * projector K = D i * (localCheckProjector K G (containedChecks G (S i)) * projector K) := by
      rw [localProjector_mul_global]
    _ = 0 := by rw [← mul_assoc, hright, zero_mul]

theorem global_mul_sum_zero (S : ι → Finset (Fin n)) (D : ι → Module.End ℂ (Hilbert n))
    (hleft : ∀ i, localCheckProjector K G (containedChecks G (S i)) * D i = 0) :
    projector K * (∑ i : ι, D i) = 0 := by
  rw [Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro i hi
  calc
    projector K * D i = (projector K * localCheckProjector K G (containedChecks G (S i))) * D i := by
      rw [global_mul_localProjector]
    _ = 0 := by rw [mul_assoc, hleft, mul_zero]

theorem total_mul_global_zero (S : ι → Finset (Fin n)) (D : ι → Module.End ℂ (Hilbert n))
    (hright : ∀ i, D i * localCheckProjector K G (containedChecks G (S i)) = 0) :
    (checkHamiltonian K G + ∑ i : ι, D i) * projector K = 0 := by
  rw [add_mul, checkHamiltonian_mul_projector, sum_mul_global_zero K G S D hright, zero_add]

theorem global_mul_total_zero (S : ι → Finset (Fin n)) (D : ι → Module.End ℂ (Hilbert n))
    (hleft : ∀ i, localCheckProjector K G (containedChecks G (S i)) * D i = 0) :
    projector K * (checkHamiltonian K G + ∑ i : ι, D i) = 0 := by
  rw [mul_add, projector_mul_checkHamiltonian, global_mul_sum_zero K G S D hleft, zero_add]

/-- Relative form smallness and actual vacuum annihilation preserve exactly the code kernel. -/
theorem kernel_eq_code (κ : ℝ) (hκ : 0 ≤ κ)
    (S : ι → Finset (Fin n)) (D : ι → Module.End ℂ (Hilbert n))
    (hleft : ∀ i, localCheckProjector K G (containedChecks G (S i)) * D i = 0)
    (hright : ∀ i, D i * localCheckProjector K G (containedChecks G (S i)) = 0)
    (W : ℝ) (hW1 : W < 1) (hW : ∀ q, normAt κ S D q ≤ W) :
    LinearMap.ker (checkHamiltonian K G + ∑ i : ι, D i) = codeSpace K := by
  ext f
  rw [LinearMap.mem_ker]
  constructor
  · intro hz
    have hl := (relative_energy_interval K G κ hκ S D hleft hright W hW f).1
    rw [hz, inner_zero_right, Complex.zero_re] at hl
    have hc := checkHamiltonian_coercive K G f
    have hsmall : (1 - W) * ‖(1 - projector K) f‖ ^ 2 ≤ 0 :=
      (mul_le_mul_of_nonneg_left hc (by linarith)).trans hl
    have hnorm : ‖(1 - projector K) f‖ = 0 := by
      by_contra hn
      have hnpos : 0 < ‖(1 - projector K) f‖ :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)
      have hp := mul_pos (sub_pos.mpr hW1) (sq_pos_of_pos hnpos)
      exact (not_lt_of_ge hsmall) hp
    have hv := norm_eq_zero.mp hnorm
    have hp : projector K f = f := by
      have he : f - projector K f = 0 := by
        simpa only [LinearMap.sub_apply, Module.End.one_apply] using hv
      exact (sub_eq_zero.mp he).symm
    rw [← hp]
    exact projector_mem K f
  · intro hf
    have hp : projector K f = f := projector_on_code K ⟨f, hf⟩
    have h := LinearMap.congr_fun (total_mul_global_zero K G S D hright) f
    simpa only [Module.End.mul_apply, hp, LinearMap.zero_apply] using h

/-- The nonzero eigenvalues have a quantitative real-part gap even before self-adjointness. -/
theorem eigenvalue_re_gap (κ : ℝ) (hκ : 0 ≤ κ)
    (S : ι → Finset (Fin n)) (D : ι → Module.End ℂ (Hilbert n))
    (hleft : ∀ i, localCheckProjector K G (containedChecks G (S i)) * D i = 0)
    (hright : ∀ i, D i * localCheckProjector K G (containedChecks G (S i)) = 0)
    (W : ℝ) (hW1 : W < 1) (hW : ∀ q, normAt κ S D q ≤ W)
    {ev : ℂ} (hev : ev ≠ 0) {f : Hilbert n} (hf : f ≠ 0)
    (he : (checkHamiltonian K G + ∑ i : ι, D i) f = ev • f) : 1 - W ≤ ev.re := by
  have hp0 : projector K f = 0 := by
    have h := LinearMap.congr_fun (global_mul_total_zero K G S D hleft) f
    change projector K ((checkHamiltonian K G + ∑ i : ι, D i) f) = 0 at h
    rw [he, map_smul] at h
    exact (smul_eq_zero.mp h).resolve_left hev
  have hc := checkHamiltonian_coercive K G f
  simp only [LinearMap.sub_apply, Module.End.one_apply, hp0, sub_zero] at hc
  have hl := (relative_energy_interval K G κ hκ S D hleft hright W hW f).1
  have hinner : inner ℂ f f = Complex.ofReal (‖f‖ ^ 2) := by
    rw [inner_self_eq_norm_sq_to_K]
    exact (Complex.ofReal_pow ‖f‖ 2).symm
  rw [he, inner_smul_right, hinner] at hl
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hl
  have hlow : (1 - W) * ‖f‖ ^ 2 ≤ ev.re * ‖f‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left hc (by linarith)).trans hl
  exact (mul_le_mul_iff_left₀ (sq_pos_of_pos (norm_pos_iff.mpr hf))).mp hlow

/-- Literal spectrum of the same self-adjoint finite physical Hamiltonian. -/
theorem spectrum_gap (κ : ℝ) (hκ : 0 ≤ κ)
    (S : ι → Finset (Fin n)) (D : ι → Module.End ℂ (Hilbert n))
    (hself : ∀ i, star (D i) = D i)
    (hleft : ∀ i, localCheckProjector K G (containedChecks G (S i)) * D i = 0)
    (hright : ∀ i, D i * localCheckProjector K G (containedChecks G (S i)) = 0)
    (W : ℝ) (hW1 : W < 1) (hW : ∀ q, normAt κ S D q ≤ W)
    {ev : ℂ} (hev : ev ∈ spectrum ℂ (checkHamiltonian K G + ∑ i : ι, D i)) :
    ev = 0 ∨ (ev.im = 0 ∧ 1 - W ≤ ev.re) := by
  by_cases hz : ev = 0
  · exact Or.inl hz
  right
  have hsa : IsSelfAdjoint (checkHamiltonian K G + ∑ i : ι, D i) := by
    change star (checkHamiltonian K G + ∑ i : ι, D i) = _
    simp only [star_add, checkHamiltonian_self, star_sum, hself]
  have hsym := (LinearMap.isSymmetric_iff_isSelfAdjoint _).mpr hsa
  have heig := Module.End.HasEigenvalue.of_mem_spectrum hev
  obtain ⟨f, hf⟩ := heig.exists_hasEigenvector
  have hconj := hsym.conj_eigenvalue_eq_self heig
  have him : ev.im = 0 := by
    have h := congrArg Complex.im hconj
    simp only [Complex.conj_im] at h
    linarith
  exact ⟨him, eigenvalue_re_gap K G κ hκ S D hleft hright W hW1 hW hz hf.2 hf.apply_eq_smul⟩

end
end GenericStabilizer.RelativeEnergySpectralGap
