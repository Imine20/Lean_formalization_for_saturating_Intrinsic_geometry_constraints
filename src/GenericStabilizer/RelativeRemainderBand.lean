import GenericStabilizer.RelativeEnergySpectralGap
import GenericStabilizer.SmallRemainderSpectralBand

/-!
# The actual 2^k low band after a relative part and a small operator-norm tail

This binds the generic finite-dimensional comparison to the original coherent
stabilizer code, its full listed Hamiltonian and its actual physical projector.
The band dimension is the proven code-space dimension 2^k, not a free rank
parameter or a supplied band-count certificate.
-/
namespace GenericStabilizer.RelativeRemainderBand
open CSSHilbert FractionalDimension CoherentPauliLift CoherentPauliLift.LocalSupport
open PauliInteractionNorm InteractionCommutator LocalProjectorEnergyBound
open GlobalRelativeEnergyBound RelativeEnergySpectralGap SmallRemainderSpectralBand
open scoped BigOperators Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} {C : BinaryStabilizer n}
variable (K : CoherentPauliLift C) (G : GeneratingPresentation C)
variable {ι : Type*} [Fintype ι]

theorem range_projector_eq_codeSpace : LinearMap.range (projector K) = codeSpace K := by
  ext f
  constructor
  · rintro ⟨g, rfl⟩
    exact projector_mem K g
  · intro hf
    exact ⟨f, projector_on_code K ⟨f, hf⟩⟩

theorem projector_range_dimension : Module.finrank ℂ (LinearMap.range (projector K)) = 2 ^ C.encodedQubits := by
  rw [range_projector_eq_codeSpace]
  exact physical_dimension_pow K

theorem relative_total_self (D : ι → Module.End ℂ (Hilbert n)) (hself : ∀ i, star (D i) = D i) :
    star (checkHamiltonian K G + ∑ i : ι, D i) = checkHamiltonian K G + ∑ i : ι, D i := by
  simp only [star_add, checkHamiltonian_self, star_sum, hself]

/-- The relative-energy part preserves the coercive bound around the same code projector. -/
theorem relative_total_coercive (κ : ℝ) (hκ : 0 ≤ κ)
    (S : ι → Finset (Fin n)) (D : ι → Module.End ℂ (Hilbert n))
    (hleft : ∀ i, localCheckProjector K G (containedChecks G (S i)) * D i = 0)
    (hright : ∀ i, D i * localCheckProjector K G (containedChecks G (S i)) = 0)
    (W : ℝ) (hW1 : W < 1) (hW : ∀ q, normAt κ S D q ≤ W) (f : Hilbert n) :
    (1 - W) * ‖(1 - projector K) f‖ ^ 2 ≤
      (inner ℂ f ((checkHamiltonian K G + ∑ i : ι, D i) f)).re :=
  (mul_le_mul_of_nonneg_left (checkHamiltonian_coercive K G f) (by linarith)).trans
    (relative_energy_interval K G κ hκ S D hleft hright W hW f).1

/-- The low band's multiplicity is exactly the actual stabilizer-code dimension. -/
theorem low_band_dimension (κ : ℝ) (hκ : 0 ≤ κ)
    (S : ι → Finset (Fin n)) (D : ι → Module.End ℂ (Hilbert n))
    (hself : ∀ i, star (D i) = D i)
    (hleft : ∀ i, localCheckProjector K G (containedChecks G (S i)) * D i = 0)
    (hright : ∀ i, D i * localCheckProjector K G (containedChecks G (S i)) = 0)
    (W : ℝ) (hW1 : W < 1) (hW : ∀ q, normAt κ S D q ≤ W)
    (E : Module.End ℂ (Hilbert n)) (hEself : star E = E)
    (ε : ℝ) (hE : operatorNorm E ≤ ε) (hsep : 2 * ε < 1 - W) :
    (Finset.univ.filter (fun i =>
      -ε ≤ orderedEigenvalues (checkHamiltonian K G + ∑ i : ι, D i) E
        (relative_total_self K G D hself) hEself i ∧
      orderedEigenvalues (checkHamiltonian K G + ∑ i : ι, D i) E
        (relative_total_self K G D hself) hEself i ≤ ε)).card = 2 ^ C.encodedQubits := by
  rw [low_band_card _ (projector K) E (relative_total_self K G D hself) hEself
    (total_mul_global_zero K G S D hright) (1 - W) ε (by linarith) hsep hE
    (relative_total_coercive K G κ hκ S D hleft hright W hW1 hW)]
  exact projector_range_dimension K

/-- The same actual residual operator has the quantitative separated real spectrum. -/
theorem residual_spectrum_bands (κ : ℝ) (hκ : 0 ≤ κ)
    (S : ι → Finset (Fin n)) (D : ι → Module.End ℂ (Hilbert n))
    (hself : ∀ i, star (D i) = D i)
    (hleft : ∀ i, localCheckProjector K G (containedChecks G (S i)) * D i = 0)
    (hright : ∀ i, D i * localCheckProjector K G (containedChecks G (S i)) = 0)
    (W : ℝ) (hW1 : W < 1) (hW : ∀ q, normAt κ S D q ≤ W)
    (E : Module.End ℂ (Hilbert n)) (hEself : star E = E)
    (ε : ℝ) (hE : operatorNorm E ≤ ε) (hsep : 2 * ε < 1 - W)
    {z : ℂ} (hz : z ∈ spectrum ℂ ((checkHamiltonian K G + ∑ i : ι, D i) + E)) :
    z.im = 0 ∧ ((-ε ≤ z.re ∧ z.re ≤ ε) ∨ 1 - W - ε ≤ z.re) :=
  spectrum_bands _ (projector K) E (relative_total_self K G D hself) hEself
    (total_mul_global_zero K G S D hright) (1 - W) ε (by linarith) hsep hE
    (relative_total_coercive K G κ hκ S D hleft hright W hW1 hW) hz

end
end GenericStabilizer.RelativeRemainderBand
