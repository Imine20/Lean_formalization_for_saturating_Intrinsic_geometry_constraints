import GenericStabilizer.CheckIncidenceNormalFormBand
import GenericStabilizer.OrderedBandEdges

/-! The exact physical eigenvalues in the increasing convention used in the
manuscript, with valid first-excited-band indices. -/
namespace GenericStabilizer.OrderedPhysicalSpectrum
open CSSHilbert FractionalDimension CoherentPauliLift CoherentPauliLift.LocalSupport
open PauliInteractionNorm SpectralBandTransfer OrderedBandEdges
open scoped BigOperators Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} {C : BinaryStabilizer n}

theorem hilbert_finrank (n : ℕ) : Module.finrank ℂ (Hilbert n) = 2^n := by
  simp [Hilbert,Bits]

def increasingEigenvalues (A : Module.End ℂ (Hilbert n)) (hA : star A = A) :=
  ascending (eigenvalueList A hA)

theorem increasingEigenvalues_monotone (A : Module.End ℂ (Hilbert n)) (hA : star A = A) :
    Monotone (increasingEigenvalues A hA) :=
  ascending_monotone _ (((LinearMap.isSymmetric_iff_isSelfAdjoint A).mpr hA).eigenvalues_antitone rfl)

theorem eigenvalueList_mem_spectrum (A : Module.End ℂ (Hilbert n)) (hA : star A = A)
    (i : Fin (Module.finrank ℂ (Hilbert n))) : (eigenvalueList A hA i : ℂ) ∈ spectrum ℂ A :=
  (((LinearMap.isSymmetric_iff_isSelfAdjoint A).mpr hA).hasEigenvalue_eigenvalues rfl i).mem_spectrum

theorem band_dimension_lt_hilbert (hk : C.encodedQubits < n) :
    2^C.encodedQubits < Module.finrank ℂ (Hilbert n) := by
  rw [hilbert_finrank]
  exact Nat.pow_lt_pow_right (by norm_num) hk

theorem original_ordered_band_edges (K : CoherentPauliLift C) (G : GeneratingPresentation C)
    {ι : Type*} [Fintype ι]
    (A : Module.End ℂ (Hilbert n)) (hA : star A = A)
    (U : (Module.End ℂ (Hilbert n))ˣ) (c : ℝ)
    (J : ι → Finset (Fin G.generatorCount)) (D : ι → Module.End ℂ (Hilbert n))
    (hself : ∀ i, star (D i) = D i)
    (hleft : ∀ i, localCheckProjector K G (J i)*D i = 0)
    (hright : ∀ i, D i*localCheckProjector K G (J i) = 0)
    (W : ℝ) (hW1 : W < 1) (hW : ∀ j, (checkSupport G j).Nonempty →
      (∑ i : ι, if j ∈ J i then operatorNorm (D i) else 0) ≤ W)
    (E : Module.End ℂ (Hilbert n)) (hEself : star E = E)
    (eps : ℝ) (hE : operatorNorm E ≤ eps) (hsep : 2*eps < 1-W)
    (hform : (U : Module.End ℂ (Hilbert n))*A*(↑U⁻¹ : Module.End ℂ (Hilbert n)) =
      (c : ℂ) • 1 + ((checkHamiltonian K G+∑ i : ι,D i)+E))
    (hk : C.encodedQubits < n) :
    let r := 2^C.encodedQubits
    let hr := band_dimension_lt_hilbert hk
    increasingEigenvalues A hA ⟨r-1,(Nat.sub_le r 1).trans_lt hr⟩ -
        increasingEigenvalues A hA ⟨0,(Nat.zero_le r).trans_lt hr⟩ ≤ 2*eps ∧
      1-W-2*eps ≤ increasingEigenvalues A hA ⟨r,hr⟩ -
        increasingEigenvalues A hA ⟨r-1,(Nat.sub_le r 1).trans_lt hr⟩ := by
  have hcount := CheckIncidenceNormalFormBand.original_low_band_dimension K G A hA U c
    J D hself hleft hright W hW1 hW E hEself eps hE hsep hform
  have hsplit (i : Fin (Module.finrank ℂ (Hilbert n))) :
      (c-eps ≤ eigenvalueList A hA i ∧ eigenvalueList A hA i ≤ c+eps) ∨
        c+1-W-eps ≤ eigenvalueList A hA i := by
    have hb := CheckIncidenceNormalFormBand.original_spectrum_bands K G A U c
      J D hself hleft hright W hW1 hW E hEself eps hE hsep hform
      (eigenvalueList_mem_spectrum A hA i)
    simpa only [Complex.ofReal_re] using hb.2
  exact ascending_stability_edges (eigenvalueList A hA)
    (((LinearMap.isSymmetric_iff_isSelfAdjoint A).mpr hA).eigenvalues_antitone rfl)
    c eps W ((operatorNorm_nonneg E).trans hE) hsep hsplit _ (by positivity)
    (band_dimension_lt_hilbert hk) hcount

end
end GenericStabilizer.OrderedPhysicalSpectrum
