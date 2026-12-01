import GenericStabilizer.CheckIncidenceSpectralBand
import GenericStabilizer.SpectralBandTransfer

/-! Spectral stability of the original physical Hamiltonian follows from a
literal finite normal-form identity. The code, checks, local projectors and
multiplicity remain those of the original coherent stabilizer presentation. -/
namespace GenericStabilizer.CheckIncidenceNormalFormBand
open CSSHilbert FractionalDimension CoherentPauliLift CoherentPauliLift.LocalSupport
open PauliInteractionNorm InteractionCommutator RelativeRemainderBand
open SmallRemainderSpectralBand SpectralBandTransfer
open scoped BigOperators Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} {C : BinaryStabilizer n}
variable (K : CoherentPauliLift C) (G : GeneratingPresentation C)
variable {ι : Type*} [Fintype ι]

/-- The original Hamiltonian has exactly the original code dimension in its
shifted low-energy band, including all eigenvalue multiplicities. -/
theorem original_low_band_dimension (A : Module.End ℂ (Hilbert n)) (hA : star A = A)
    (U : (Module.End ℂ (Hilbert n))ˣ) (c : ℝ)
    (J : ι → Finset (Fin G.generatorCount)) (D : ι → Module.End ℂ (Hilbert n))
    (hself : ∀ i, star (D i) = D i)
    (hleft : ∀ i, localCheckProjector K G (J i)*D i = 0)
    (hright : ∀ i, D i*localCheckProjector K G (J i) = 0)
    (W : ℝ) (hW1 : W < 1) (hW : ∀ j, (checkSupport G j).Nonempty →
      (∑ i : ι, if j ∈ J i then operatorNorm (D i) else 0) ≤ W)
    (E : Module.End ℂ (Hilbert n)) (hEself : star E = E)
    (ε : ℝ) (hE : operatorNorm E ≤ ε) (hsep : 2*ε < 1-W)
    (hform : (U : Module.End ℂ (Hilbert n))*A*(↑U⁻¹ : Module.End ℂ (Hilbert n)) =
      (c : ℂ) • 1 + ((checkHamiltonian K G + ∑ i : ι, D i) + E)) :
    (Finset.univ.filter (fun i => c-ε ≤ eigenvalueList A hA i ∧
      eigenvalueList A hA i ≤ c+ε)).card = 2^C.encodedQubits := by
  have hH := relative_total_self K G D hself
  have hB : star ((checkHamiltonian K G + ∑ i : ι, D i)+E) =
      (checkHamiltonian K G + ∑ i : ι, D i)+E := by rw [star_add,hH,hEself]
  have ht := shifted_band_card A _ hA hB U c (-ε) ε hform
  have hc := CheckIncidenceSpectralBand.low_band_dimension K G J D hself hleft hright W hW1 hW E hEself ε hE hsep
  have hrightCount : (Finset.univ.filter (fun i =>
      -ε ≤ eigenvalueList ((checkHamiltonian K G+∑ i : ι, D i)+E) hB i ∧
      eigenvalueList ((checkHamiltonian K G+∑ i : ι, D i)+E) hB i ≤ ε)).card =
      2^C.encodedQubits := by
    convert hc using 1 <;> congr 1 <;> ext i
  have hcount := ht.trans hrightCount
  convert hcount using 1 <;> congr 1 <;> ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨hlo,hhi⟩ <;> constructor <;> linarith

/-- Every point of the actual original spectrum is in the low band or above
the quantitative threshold, with the same real energy shift c. -/
theorem original_spectrum_bands (A : Module.End ℂ (Hilbert n))
    (U : (Module.End ℂ (Hilbert n))ˣ) (c : ℝ)
    (J : ι → Finset (Fin G.generatorCount)) (D : ι → Module.End ℂ (Hilbert n))
    (hself : ∀ i, star (D i) = D i)
    (hleft : ∀ i, localCheckProjector K G (J i)*D i = 0)
    (hright : ∀ i, D i*localCheckProjector K G (J i) = 0)
    (W : ℝ) (hW1 : W < 1) (hW : ∀ j, (checkSupport G j).Nonempty →
      (∑ i : ι, if j ∈ J i then operatorNorm (D i) else 0) ≤ W)
    (E : Module.End ℂ (Hilbert n)) (hEself : star E = E)
    (ε : ℝ) (hE : operatorNorm E ≤ ε) (hsep : 2*ε < 1-W)
    (hform : (U : Module.End ℂ (Hilbert n))*A*(↑U⁻¹ : Module.End ℂ (Hilbert n)) =
      (c : ℂ) • 1 + ((checkHamiltonian K G+∑ i : ι, D i)+E))
    {z : ℂ} (hz : z ∈ spectrum ℂ A) :
    z.im = 0 ∧ ((c-ε ≤ z.re ∧ z.re ≤ c+ε) ∨ c+1-W-ε ≤ z.re) := by
  have hz' := (shifted_spectrum_iff A _ U c hform z).mp hz
  have hb := CheckIncidenceSpectralBand.residual_spectrum_bands K G J D hself hleft hright W hW1 hW
    E hEself ε hE hsep hz'
  simp only [Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,sub_zero] at hb
  refine ⟨hb.1,?_⟩
  rcases hb.2 with ⟨hlo,hhi⟩ | hhigh
  · left; constructor <;> linarith
  · right; linarith

/-- The gap between the two spectral regions is explicitly positive. -/
theorem band_gap_pos {W ε : ℝ} (hsep : 2*ε < 1-W) : 0 < 1-W-2*ε := by linarith

end
end GenericStabilizer.CheckIncidenceNormalFormBand
