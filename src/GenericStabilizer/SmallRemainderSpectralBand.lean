import GenericStabilizer.SmallRemainderBandCount

/-!
# Exact low spectral band for an actual small-norm remainder

These are the standard ordered real eigenvalues of the actual physical
operator H+E, with their multiplicities proved by the spectral theorem.
The low band [-ε,ε] has exactly rank(P) eigenvalues, and every remaining
spectral point lies at or above γ-ε when 2ε<γ.
-/
namespace GenericStabilizer.SmallRemainderSpectralBand
open CSSHilbert PauliInteractionNorm SmallRemainderEnergy SmallRemainderBandCount
open scoped BigOperators Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ}

/-- Self-adjointness of the literal sum, proved from its two physical summands. -/
def totalSymmetric (H E : Module.End ℂ (Hilbert n))
    (hH : star H = H) (hE : star E = E) : (H + E).IsSymmetric :=
  (LinearMap.isSymmetric_iff_isSelfAdjoint (H + E)).mpr (by
    change star (H + E) = H + E
    rw [star_add, hH, hE])

/-- Standard decreasing eigenvalue list, of length the actual Hilbert dimension. -/
def orderedEigenvalues (H E : Module.End ℂ (Hilbert n))
    (hH : star H = H) (hE : star E = E) : Fin (Module.finrank ℂ (Hilbert n)) → ℝ :=
  (totalSymmetric H E hH hE).eigenvalues rfl

theorem orderedEigenvalues_antitone (H E : Module.End ℂ (Hilbert n))
    (hH : star H = H) (hE : star E = E) : Antitone (orderedEigenvalues H E hH hE) :=
  (totalSymmetric H E hH hE).eigenvalues_antitone rfl

/-- Each repeated value counts exactly its actual physical eigenspace dimension. -/
theorem eigenvalue_multiplicity (H E : Module.End ℂ (Hilbert n))
    (hH : star H = H) (hE : star E = E) (z : ℂ) :
    (Finset.univ.filter (fun i => (orderedEigenvalues H E hH hE i : ℂ) = z)).card =
      Module.finrank ℂ (Module.End.eigenspace (H + E) z) :=
  (totalSymmetric H E hH hE).card_filter_eigenvalues_eq rfl z

/-- Exact band multiplicity for the same operator and original zero-space projector. -/
theorem low_band_card (H Pj E : Module.End ℂ (Hilbert n))
    (hH : star H = H) (hHermE : star E = E) (hHP : H * Pj = 0)
    (γ ε : ℝ) (hγ : 0 ≤ γ) (hsep : 2 * ε < γ) (hE : operatorNorm E ≤ ε)
    (hcoercive : ∀ f, γ * ‖(1 - Pj) f‖ ^ 2 ≤ (inner ℂ f (H f)).re) :
    (Finset.univ.filter (fun i => -ε ≤ orderedEigenvalues H E hH hHermE i ∧
      orderedEigenvalues H E hH hHermE i ≤ ε)).card = Module.finrank ℂ (LinearMap.range Pj) := by
  let hs := totalSymmetric H E hH hHermE
  let b := hs.eigenvectorBasis rfl
  let e := orderedEigenvalues H E hH hHermE
  have he (i : Fin (Module.finrank ℂ (Hilbert n))) : (H + E) (b i) = (e i : ℂ) • b i :=
    hs.apply_eigenvectorBasis rfl i
  exact interval_card_eq_rank H Pj E γ ε hE hcoercive b hs e he hγ hHP (by linarith)

/-- Every actual complex spectral point lies in the low real band or above the separated threshold. -/
theorem spectrum_bands (H Pj E : Module.End ℂ (Hilbert n))
    (hH : star H = H) (hHermE : star E = E) (hHP : H * Pj = 0)
    (γ ε : ℝ) (hγ : 0 ≤ γ) (hsep : 2 * ε < γ) (hE : operatorNorm E ≤ ε)
    (hcoercive : ∀ f, γ * ‖(1 - Pj) f‖ ^ 2 ≤ (inner ℂ f (H f)).re)
    {z : ℂ} (hz : z ∈ spectrum ℂ (H + E)) :
    z.im = 0 ∧ ((-ε ≤ z.re ∧ z.re ≤ ε) ∨ γ - ε ≤ z.re) := by
  let hs := totalSymmetric H E hH hHermE
  let b := hs.eigenvectorBasis rfl
  let e := orderedEigenvalues H E hH hHermE
  have he (i : Fin (Module.finrank ℂ (Hilbert n))) : (H + E) (b i) = (e i : ℂ) • b i :=
    hs.apply_eigenvectorBasis rfl i
  have hzEig := Module.End.HasEigenvalue.of_mem_spectrum hz
  obtain ⟨i, hi⟩ := hs.exists_eigenvalues_eq rfl hzEig
  have hzre : e i = z.re := by
    have hi' : Complex.ofReal (e i) = z := hi
    calc
      e i = (Complex.ofReal (e i)).re := (Complex.ofReal_re _).symm
      _ = z.re := congrArg Complex.re hi' 
  have hzim : z.im = 0 := by rw [← hi]; rfl
  refine ⟨hzim, ?_⟩
  rw [← hzre]
  rcases eigenvalue_dichotomy H Pj E γ ε hE hcoercive b hs e he hHP (by linarith) i with hl | hr
  · have hlo := eigenvalue_lower H Pj E γ ε hγ hE hcoercive (e i) (b i)
      (b.orthonormal.ne_zero i) (he i)
    exact Or.inl ⟨hlo, hl⟩
  · exact Or.inr hr

end
end GenericStabilizer.SmallRemainderSpectralBand
