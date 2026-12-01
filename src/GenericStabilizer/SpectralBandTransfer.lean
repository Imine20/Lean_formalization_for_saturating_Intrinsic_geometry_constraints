import GenericStabilizer.SpectralNormalFormTransfer

/-! Exact ordered spectral-band multiplicity under actual conjugation and real energy shifts. -/
namespace GenericStabilizer.SpectralBandTransfer
open CSSHilbert SpectralNormalFormTransfer SmallRemainderSpectralBand
open scoped BigOperators Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ}

def eigenvalueList (T : Module.End ℂ (Hilbert n)) (hT : star T = T) :
    Fin (Module.finrank ℂ (Hilbert n)) → ℝ :=
  ((LinearMap.isSymmetric_iff_isSelfAdjoint T).mpr hT).eigenvalues rfl

theorem eigenvalueList_add (H E : Module.End ℂ (Hilbert n))
    (hH : star H = H) (hE : star E = E) :
    eigenvalueList (H + E) (by rw [star_add, hH, hE]) = orderedEigenvalues H E hH hE := rfl

theorem multiplicity_real (T : Module.End ℂ (Hilbert n)) (hT : star T = T) (z : ℝ) :
    (Finset.univ.filter (fun i => eigenvalueList T hT i = z)).card =
      Module.finrank ℂ (Module.End.eigenspace T (z : ℂ)) := by
  have hset : Finset.univ.filter (fun i => eigenvalueList T hT i = z) =
      Finset.univ.filter (fun i => (eigenvalueList T hT i : ℂ) = (z : ℂ)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Complex.ofReal_inj]
  rw [hset]
  exact ((LinearMap.isSymmetric_iff_isSelfAdjoint T).mpr hT).card_filter_eigenvalues_eq rfl (z : ℂ)

/-- All filtered eigenvalue multiplicity counts are transported by the actual real shift. -/
theorem shifted_filter_card (A B : Module.End ℂ (Hilbert n))
    (hA : star A = A) (hB : star B = B) (U : (Module.End ℂ (Hilbert n))ˣ) (c : ℝ)
    (hform : (U : Module.End ℂ (Hilbert n)) * A * (↑U⁻¹ : Module.End ℂ (Hilbert n)) = (c : ℂ) • 1 + B)
    (p : ℝ → Prop) :
    (Finset.univ.filter (fun i => p (eigenvalueList A hA i - c))).card =
      (Finset.univ.filter (fun i => p (eigenvalueList B hB i))).card := by
  apply filter_card_eq_of_fiber_card_eq
    (fun i => eigenvalueList A hA i - c) (eigenvalueList B hB)
  intro z
  have hset : Finset.univ.filter (fun i => eigenvalueList A hA i - c = z) =
      Finset.univ.filter (fun i => eigenvalueList A hA i = z + c) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sub_eq_iff_eq_add]
  rw [hset, multiplicity_real, multiplicity_real]
  have h := eigenspace_finrank A B U (c : ℂ) hform (z : ℂ)
  have hz : ((z+c : ℝ) : ℂ) = (z : ℂ)+(c : ℂ) := Complex.ofReal_add z c
  exact (congrArg (fun x : ℂ => Module.finrank ℂ (Module.End.eigenspace A x)) hz).trans h

/-- The original physical low band shifted by c has precisely the residual band's multiplicity. -/
theorem shifted_band_card (A B : Module.End ℂ (Hilbert n))
    (hA : star A = A) (hB : star B = B) (U : (Module.End ℂ (Hilbert n))ˣ) (c lo hi : ℝ)
    (hform : (U : Module.End ℂ (Hilbert n)) * A * (↑U⁻¹ : Module.End ℂ (Hilbert n)) = (c : ℂ) • 1 + B) :
    (Finset.univ.filter (fun i => lo + c ≤ eigenvalueList A hA i ∧ eigenvalueList A hA i ≤ hi + c)).card =
      (Finset.univ.filter (fun i => lo ≤ eigenvalueList B hB i ∧ eigenvalueList B hB i ≤ hi)).card := by
  have hset : Finset.univ.filter (fun i => lo + c ≤ eigenvalueList A hA i ∧ eigenvalueList A hA i ≤ hi + c) =
      Finset.univ.filter (fun i => lo ≤ eigenvalueList A hA i - c ∧ eigenvalueList A hA i - c ≤ hi) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> rintro ⟨hlo, hhi⟩ <;> constructor <;> linarith
  rw [hset]
  have h := shifted_filter_card A B hA hB U c hform (fun x => lo ≤ x ∧ x ≤ hi)
  convert h using 1 <;> congr 1 <;> ext i <;> simp only [Finset.mem_filter]

/-- Actual spectrum membership transforms with the same real energy origin. -/
theorem shifted_spectrum_iff (A B : Module.End ℂ (Hilbert n))
    (U : (Module.End ℂ (Hilbert n))ˣ) (c : ℝ)
    (hform : (U : Module.End ℂ (Hilbert n)) * A * (↑U⁻¹ : Module.End ℂ (Hilbert n)) = (c : ℂ) • 1 + B)
    (z : ℂ) : z ∈ spectrum ℂ A ↔ z - (c : ℂ) ∈ spectrum ℂ B := by
  have h := spectrum_iff A B U (c : ℂ) hform (z - (c : ℂ))
  simpa only [sub_add_cancel] using h

end
end GenericStabilizer.SpectralBandTransfer
