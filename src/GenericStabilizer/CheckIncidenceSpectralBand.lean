import GenericStabilizer.CheckIncidenceRelativeEnergy
import GenericStabilizer.RelativeRemainderBand

namespace GenericStabilizer.CheckIncidenceSpectralBand
open CSSHilbert FractionalDimension CoherentPauliLift CoherentPauliLift.LocalSupport
open PauliInteractionNorm RelativeRemainderBand SmallRemainderSpectralBand
open scoped BigOperators Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} {C : BinaryStabilizer n}
variable (K : CoherentPauliLift C) (G : GeneratingPresentation C)
variable {ι : Type*} [Fintype ι]

theorem low_band_dimension
    (J : ι → Finset (Fin G.generatorCount)) (D : ι → Module.End ℂ (Hilbert n))
    (hself : ∀ i, star (D i) = D i)
    (hleft : ∀ i, localCheckProjector K G (J i)*D i = 0)
    (hright : ∀ i, D i*localCheckProjector K G (J i) = 0)
    (W : ℝ) (hW1 : W < 1) (hW : ∀ j, (checkSupport G j).Nonempty →
      (∑ i : ι, if j ∈ J i then operatorNorm (D i) else 0) ≤ W)
    (E : Module.End ℂ (Hilbert n)) (hEself : star E = E)
    (ε : ℝ) (hE : operatorNorm E ≤ ε) (hsep : 2*ε < 1-W) :
    (Finset.univ.filter (fun i =>
      -ε ≤ orderedEigenvalues (checkHamiltonian K G+∑ i : ι,D i) E
        (relative_total_self K G D hself) hEself i ∧
      orderedEigenvalues (checkHamiltonian K G+∑ i : ι,D i) E
        (relative_total_self K G D hself) hEself i ≤ ε)).card = 2^C.encodedQubits := by
  rw [low_band_card _ (projector K) E (relative_total_self K G D hself) hEself
    (CheckIncidenceRelativeEnergy.total_mul_global_zero K G J D hright) (1-W) ε (by linarith) hsep hE
    (CheckIncidenceRelativeEnergy.relative_total_coercive K G J D hleft hright W hW1 hW)]
  exact projector_range_dimension K

theorem residual_spectrum_bands
    (J : ι → Finset (Fin G.generatorCount)) (D : ι → Module.End ℂ (Hilbert n))
    (hself : ∀ i, star (D i) = D i)
    (hleft : ∀ i, localCheckProjector K G (J i)*D i = 0)
    (hright : ∀ i, D i*localCheckProjector K G (J i) = 0)
    (W : ℝ) (hW1 : W < 1) (hW : ∀ j, (checkSupport G j).Nonempty →
      (∑ i : ι, if j ∈ J i then operatorNorm (D i) else 0) ≤ W)
    (E : Module.End ℂ (Hilbert n)) (hEself : star E = E)
    (ε : ℝ) (hE : operatorNorm E ≤ ε) (hsep : 2*ε < 1-W)
    {z : ℂ} (hz : z ∈ spectrum ℂ ((checkHamiltonian K G+∑ i : ι,D i)+E)) :
    z.im = 0 ∧ ((-ε ≤ z.re ∧ z.re ≤ ε) ∨ 1-W-ε ≤ z.re) :=
  spectrum_bands _ (projector K) E (relative_total_self K G D hself) hEself
    (CheckIncidenceRelativeEnergy.total_mul_global_zero K G J D hright) (1-W) ε (by linarith) hsep hE
    (CheckIncidenceRelativeEnergy.relative_total_coercive K G J D hleft hright W hW1 hW) hz

end
end GenericStabilizer.CheckIncidenceSpectralBand
