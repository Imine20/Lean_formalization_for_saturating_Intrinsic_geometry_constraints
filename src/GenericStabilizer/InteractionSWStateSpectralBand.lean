import GenericStabilizer.InteractionSWFlowRegularity
import GenericStabilizer.BufferedRelativeForm
import GenericStabilizer.BufferedRelativeSmallness
import GenericStabilizer.CheckIncidenceNormalFormBand

/-! A finite actual SW state gives the original Hamiltonian's low spectral
band. All analytic premises concern literal state operators, not a presumed
spectral stability statement. -/
namespace GenericStabilizer.InteractionSWStateSpectralBand
open CSSHilbert FractionalDimension PauliInteractionNorm
open CoherentPauliLift CoherentPauliLift.LocalSupport
open InteractionCoalescing InteractionSWFlow InteractionFiniteNorm InteractionCommutator InteractionSWNormalForm
open BufferedCheckIncidence BufferedLocalCentering BufferedRelativeForm BufferedRelativeSmallness
open ProjectedCommutatorShell SpectralBandTransfer PerturbationScalarFlow
open scoped BigOperators Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} {C : BinaryStabilizer n}
variable (K : CoherentPauliLift C) (G : GeneratingPresentation C)

private theorem additive_normal_form {α : Type*} [AddCommGroup α]
    (H D₀ c D V E x : α) (hraw : x = H+D₀+V+E) (hcenter : D₀ = c+D) :
    x = c+((H+D)+(E+V)) := by
  rw [hraw,hcenter]
  abel

def stateTail (S : State G) : Module.End ℂ (Hilbert n) :=
  S.error + ∑ z : Label G,S.perturbation z

/-- The size-independent smallness threshold includes the full shell factor
from centering the actual diagonal interaction. -/
theorem state_spectral_band {Ag cutoff : ℝ} (hAg : 0 < Ag)
    (hgen : CheckGeneration.HasQuadraticGeneration G Ag cutoff)
    (hcorr : ∀ R : Finset (Fin n), (R.card : ℝ) < cutoff → C.Correctable R)
    (Delta : ℕ) (hDelta : 0 < Delta)
    (hweight : ∀ j, pauliWeight (G.generator j) ≤ Delta)
    (β : ℝ) (k : ℕ) (hβ : β ≤ (k : ℝ)) (Cb : ℝ) (hCb : 0 ≤ Cb)
    (hballs : ∀ (x : Fin n) (r : ℕ), 1 ≤ r →
      ((CliqueBlowupSpheres.ball G.graph x r).card : ℝ) ≤ Cb*(r : ℝ)^β)
    (S : State G)
    (hD : Regular K G Prod.fst Prod.snd S.diagonal)
    (hV : Regular K G Prod.fst Prod.snd S.perturbation)
    (hbelow : BelowCutoff G cutoff S.diagonal)
    (hblock : ∀ z : Label G, Commute (S.diagonal z)
      (localCheckProjector K G (containedChecks G z.1)))
    (hErr : star S.error = S.error)
    (hrotation : S.rotation ∈ unitary (Module.End ℂ (Hilbert n)))
    (A : Module.End ℂ (Hilbert n)) (hA : star A = A)
    (hidentity : stateHamiltonian K G S = S.rotation*A*star S.rotation)
    (d εflow ε₀ : ℝ) (hd : 0 ≤ d) (hεflow : 0 ≤ εflow)
    (hnormD : localNorm (1/2) Prod.fst S.diagonal ≤ d)
    (hdflow : d ≤ diagonalConstant*εflow)
    (hsmall : εflow ≤ relativeThreshold ε₀
      (shellBound k Cb (bufferSpeed Ag Delta) (1/2) (1/2)))
    (ε : ℝ) (hε : ε ≤ 1/8) (hTail : operatorNorm (stateTail G S) ≤ ε) :
    ∃ c : ℝ,
      (Finset.univ.filter (fun i => c-ε ≤ eigenvalueList A hA i ∧
        eigenvalueList A hA i ≤ c+ε)).card = 2^C.encodedQubits ∧
      (∀ z : ℂ, z ∈ spectrum ℂ A →
        z.im = 0 ∧ ((c-ε ≤ z.re ∧ z.re ≤ c+ε) ∨ c+3/4-ε ≤ z.re)) := by
  have hs := bufferSpeed_pos hAg Delta hDelta
  have hshell := shellBound_nonneg k Cb (bufferSpeed Ag Delta) (1/2) (1/2) hCb hs (by norm_num)
  have hW := relative_coefficient_le_quarter hεflow hshell hsmall hdflow
  have hactive (z : Label G) (hz : S.diagonal z ≠ 0) :
      C.Correctable z.1 ∧ (z.1.card : ℝ) < cutoff := by
    have hm : (z.1.card : ℝ) < cutoff := lt_of_not_ge (fun hh => hz (hbelow z hh))
    exact ⟨hcorr z.1 hm,hm⟩
  obtain ⟨c,hself,hnorm,hright,hleft,hinc,hsum,hformbound⟩ :=
    exists_centering_certificate_active K G hAg hgen Delta hDelta hweight (1/2) (by norm_num)
      β k hβ Cb hCb hballs Prod.fst S.diagonal hactive (fun z => (hD z).1)
      (fun z => (hD z).2.2) hblock d hd
      (fun q => (normAt_le_localNorm (1/2) Prod.fst S.diagonal q).trans hnormD)
  let Jbuf : Label G → Finset (Fin G.generatorCount) :=
    fun z => bufferChecks G (bufferSpeed Ag Delta) z.1
  let Dcenter : Label G → Module.End ℂ (Hilbert n) := centered S.diagonal c
  have hselfD (z : Label G) : star (Dcenter z) = Dcenter z := hself z
  have hleftD (z : Label G) : localCheckProjector K G (Jbuf z)*Dcenter z = 0 := hleft z
  have hrightD (z : Label G) : Dcenter z*localCheckProjector K G (Jbuf z) = 0 := hright z
  let U : (Module.End ℂ (Hilbert n))ˣ := {
    val := S.rotation
    inv := star S.rotation
    val_inv := Unitary.mul_star_self_of_mem hrotation
    inv_val := Unitary.star_mul_self_of_mem hrotation }
  have hEself : star (stateTail G S) = stateTail G S := by
    simp only [stateTail,star_add,star_sum,hErr]
    congr 1
    apply Finset.sum_congr rfl
    intro z hz
    exact (hV z).2.2
  have hform : (U : Module.End ℂ (Hilbert n))*A*(↑U⁻¹ : Module.End ℂ (Hilbert n)) =
      ((∑ z : Label G,c z : ℝ) : ℂ) • 1 +
        ((checkHamiltonian K G+∑ z : Label G,Dcenter z)+stateTail G S) := by
    change S.rotation*A*star S.rotation = _
    exact additive_normal_form (checkHamiltonian K G)
      (∑ z : Label G,S.diagonal z) (((∑ z : Label G,c z : ℝ) : ℂ) • 1)
      (∑ z : Label G,Dcenter z) (∑ z : Label G,S.perturbation z)
      S.error (S.rotation*A*star S.rotation) hidentity.symm hsum
  have hinc' (j : Fin G.generatorCount) (hj : (checkSupport G j).Nonempty) :
      (∑ z : Label G, if j ∈ Jbuf z then
        operatorNorm (Dcenter z) else 0) ≤ (1/4 : ℝ) := (hinc j hj).trans hW
  have hsep : 2*ε < 1-(1/4 : ℝ) := by linarith
  refine ⟨∑ z : Label G,c z,?_,?_⟩
  · exact CheckIncidenceNormalFormBand.original_low_band_dimension (ι := Label G) K G A hA U (∑ z : Label G,c z)
      Jbuf Dcenter hselfD hleftD hrightD (1/4) (by norm_num) hinc' (stateTail G S) hEself ε hTail hsep hform
  · intro z hz
    have hh := CheckIncidenceNormalFormBand.original_spectrum_bands (ι := Label G) K G A U (∑ z : Label G,c z)
      Jbuf Dcenter hselfD hleftD hrightD (1/4) (by norm_num) hinc' (stateTail G S) hEself ε hTail hsep hform hz
    refine ⟨hh.1,?_⟩
    rcases hh.2 with hlo | hhigh
    · exact Or.inl hlo
    · right; linarith

end
end GenericStabilizer.InteractionSWStateSpectralBand
