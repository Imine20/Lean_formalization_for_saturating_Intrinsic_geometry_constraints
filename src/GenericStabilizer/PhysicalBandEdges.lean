import GenericStabilizer.OrderedPhysicalSpectrum

/-! Physical band widths and the following gap in increasing eigenvalue order. -/
namespace GenericStabilizer.PhysicalBandEdges
open CSSHilbert FractionalDimension SpectralBandTransfer
open OrderedPhysicalSpectrum OrderedBandEdges
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ}

def lowBandWidth (A : Module.End ℂ (Hilbert n)) (hA : star A = A)
    (k : ℕ) (hk : k < n) : ℝ :=
  let hr : 2^k < Module.finrank ℂ (Hilbert n) := by
    rw [hilbert_finrank]; exact Nat.pow_lt_pow_right (by norm_num) hk
  increasingEigenvalues A hA ⟨2^k-1,(Nat.sub_le _ _).trans_lt hr⟩ -
    increasingEigenvalues A hA ⟨0,(Nat.zero_le _).trans_lt hr⟩

def gapAboveBand (A : Module.End ℂ (Hilbert n)) (hA : star A = A)
    (k : ℕ) (hk : k < n) : ℝ :=
  let hr : 2^k < Module.finrank ℂ (Hilbert n) := by
    rw [hilbert_finrank]; exact Nat.pow_lt_pow_right (by norm_num) hk
  increasingEigenvalues A hA ⟨2^k,hr⟩ -
    increasingEigenvalues A hA ⟨2^k-1,(Nat.sub_le _ _).trans_lt hr⟩

theorem stable_edges_of_band (A : Module.End ℂ (Hilbert n)) (hA : star A = A)
    (k : ℕ) (hk : k < n) (c eps : ℝ) (heps : 0 ≤ eps) (hsmall : eps ≤ 1/8)
    (hcount : (Finset.univ.filter (fun i => c-eps ≤ eigenvalueList A hA i ∧
      eigenvalueList A hA i ≤ c+eps)).card = 2^k)
    (hsplit : ∀ z : ℂ, z ∈ spectrum ℂ A →
      z.im = 0 ∧ ((c-eps ≤ z.re ∧ z.re ≤ c+eps) ∨ c+3/4-eps ≤ z.re)) :
    lowBandWidth A hA k hk ≤ 2*eps ∧ 1/2 ≤ gapAboveBand A hA k hk := by
  have hsplit' (i : Fin (Module.finrank ℂ (Hilbert n))) :
      (c-eps ≤ eigenvalueList A hA i ∧ eigenvalueList A hA i ≤ c+eps) ∨
      c+1-(1/4 : ℝ)-eps ≤ eigenvalueList A hA i := by
    have hh := (hsplit (eigenvalueList A hA i) (eigenvalueList_mem_spectrum A hA i)).2
    simp only [Complex.ofReal_re] at hh
    rcases hh with h | h
    · exact Or.inl h
    · right; linarith
  have hr : 2^k < Module.finrank ℂ (Hilbert n) := by
    rw [hilbert_finrank]; exact Nat.pow_lt_pow_right (by norm_num) hk
  have hh := ascending_stability_edges (eigenvalueList A hA)
    (((LinearMap.isSymmetric_iff_isSelfAdjoint A).mpr hA).eigenvalues_antitone rfl)
    c eps (1/4) heps (by linarith) hsplit' (2^k) (by positivity) hr hcount
  refine ⟨hh.1, ?_⟩
  have hg : 1-(1/4 : ℝ)-2*eps ≤ gapAboveBand A hA k hk := hh.2
  linarith

end
end GenericStabilizer.PhysicalBandEdges
