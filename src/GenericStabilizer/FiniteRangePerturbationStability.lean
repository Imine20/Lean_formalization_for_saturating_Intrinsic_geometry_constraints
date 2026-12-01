import GenericStabilizer.InteractionSWStability
import GenericStabilizer.InteractionSWInitialRefinement

/-! Uniform actual finite-range perturbative stability, simultaneously for
all real couplings t in [0,1]. The physical perturbation is the literal sum
of the supplied finite family of self-adjoint operators. -/
namespace GenericStabilizer.FiniteRangePerturbationStability
open CSSHilbert FractionalDimension PauliInteractionNorm
open CoherentPauliLift CoherentPauliLift.LocalSupport CheckGeneration
open CoherentPauliLift.InteractionSupportCounting
open InteractionCoalescing InteractionSWNormalForm InteractionSWFlow InteractionFiniteNorm
open InteractionSWStability InteractionSWInitialRefinement SpectralBandTransfer
open scoped BigOperators Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u

def perturbedHamiltonian {n : ℕ} {C : BinaryStabilizer n} {ι : Type u} [Fintype ι]
    (K : CoherentPauliLift C) (G : GeneratingPresentation C) (t : ℝ)
    (T : ι → Module.End ℂ (Hilbert n)) : Module.End ℂ (Hilbert n) :=
  checkHamiltonian K G+(t : ℂ) • ∑ i : ι,T i

theorem perturbedHamiltonian_self {n : ℕ} {C : BinaryStabilizer n} {ι : Type u} [Fintype ι]
    (K : CoherentPauliLift C) (G : GeneratingPresentation C) (t : ℝ)
    (T : ι → Module.End ℂ (Hilbert n)) (hself : ∀ i, star (T i) = T i) :
    star (perturbedHamiltonian K G t T) = perturbedHamiltonian K G t T := by
  simp [perturbedHamiltonian,hself,checkHamiltonian_self]

/-- The threshold is chosen before n, the code, the finite perturbation index
set and the coupling. Only the explicit exponentially small tail must fit
inside the fixed spectral gap for the particular system size. -/
theorem exists_finite_range_stability_threshold
    (Ag beta Cb : ℝ) (Delta k degree range : ℕ)
    (hAg : 0 < Ag) (hCb : 0 ≤ Cb) (hDelta : 0 < Delta) (hbeta : beta ≤ (k : ℝ)) :
    ∃ η₀ : ℝ, 0 < η₀ ∧
      ∀ (n : ℕ) (C : BinaryStabilizer n) (K : CoherentPauliLift C)
        (G : GeneratingPresentation C) (cutoff : ℝ),
      (((degree+1)*range : ℕ) : ℝ) < cutoff →
      HasQuadraticGeneration G Ag cutoff →
      (∀ j, pauliWeight (G.generator j) ≤ Delta) →
      (∀ R : Finset (Fin n), (R.card : ℝ) < cutoff → C.Correctable R) →
      (∀ q, (Finset.univ.filter (G.graph.Adj q)).card ≤ degree) →
      (∀ (x : Fin n) (r : ℕ), 1 ≤ r →
        ((CliqueBlowupSpheres.ball G.graph x r).card : ℝ) ≤ Cb*(r : ℝ)^beta) →
      ∀ (ι : Type u) [Fintype ι] (X : ι → Finset (Fin n))
        (T : ι → Module.End ℂ (Hilbert n)) (hself : ∀ i, star (T i) = T i),
      (∀ i, OperatorSupported (T i) (X i)) → (∀ i, (X i).card ≤ range) →
      ∀ η, 0 ≤ η → η ≤ η₀ →
      (∀ q, incidence X (fun i => operatorNorm (T i)) q ≤ η) →
      tailBound n cutoff (3*refinementFactor degree range*η) ≤ 1/8 →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ∃ c : ℝ,
        (Finset.univ.filter (fun i => c-tailBound n cutoff (3*refinementFactor degree range*η) ≤
          eigenvalueList (perturbedHamiltonian K G t T) (perturbedHamiltonian_self K G t T hself) i ∧
          eigenvalueList (perturbedHamiltonian K G t T) (perturbedHamiltonian_self K G t T hself) i ≤
            c+tailBound n cutoff (3*refinementFactor degree range*η))).card = 2^C.encodedQubits ∧
        (∀ z : ℂ, z ∈ spectrum ℂ (perturbedHamiltonian K G t T) →
          z.im = 0 ∧ ((c-tailBound n cutoff (3*refinementFactor degree range*η) ≤ z.re ∧
            z.re ≤ c+tailBound n cutoff (3*refinementFactor degree range*η)) ∨
            c+3/4-tailBound n cutoff (3*refinementFactor degree range*η) ≤ z.re)) := by
  obtain ⟨ε₀,hε₀,hstable⟩ := exists_regular_stability_threshold Ag beta Cb Delta k hAg hCb hDelta hbeta
  have hfactor := refinementFactor_pos degree range
  refine ⟨ε₀/(3*refinementFactor degree range),by positivity,?_⟩
  intro n C K G cutoff hcut hgen hweight hcorr hdegree hballs ι inst X T hself hsupport hX η hη hηsmall hlocal htail t ht0 ht1
  have hcut0 : 0 < cutoff := lt_of_le_of_lt (Nat.cast_nonneg _) hcut
  let U : ι → Module.End ℂ (Hilbert n) := fun i => (t : ℂ) • T i
  have hUself (i : ι) : star (U i) = U i := by simp [U,hself i]
  have hUsupport (i : ι) : OperatorSupported (U i) (X i) := supported_smul _ (hsupport i)
  have hUlocal (q : Fin n) : incidence X (fun i => operatorNorm (U i)) q ≤ η :=
    (scaled_incidence_le t ht0 ht1 X T q).trans (hlocal q)
  let V := initialInteraction G X U
  have hV := initialInteraction_regular K G X U hUsupport
  have hbelow := initialInteraction_belowCutoff G degree range hdegree X hX U cutoff hcut
  have hnorm := initialInteraction_norm_le G degree range hdegree X hX U hUsupport η hη hUlocal
  have hsum : (∑ z : Label G,V z) = (t : ℂ) • ∑ i : ι,T i := by
    simpa only [Finset.smul_sum] using initialInteraction_sum G X U hUself
  have hε : 0 ≤ 3*refinementFactor degree range*η := by positivity
  have hεsmall : 3*refinementFactor degree range*η ≤ ε₀ := by
    have hh := (le_div_iff₀ (by positivity : 0 < 3*refinementFactor degree range)).mp hηsmall
    nlinarith
  have hinit : 3*localNorm 1 Prod.fst V ≤ 3*refinementFactor degree range*η := by nlinarith
  have hh := hstable n C K G cutoff hcut0 hgen hweight hcorr hballs V hV hbelow
    (3*refinementFactor degree range*η) hε hεsmall hinit htail
  simpa only [hsum,perturbedHamiltonian] using hh

end
end GenericStabilizer.FiniteRangePerturbationStability
