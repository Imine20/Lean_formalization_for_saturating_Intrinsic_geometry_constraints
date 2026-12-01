import GenericStabilizer.BufferedLocalCentering
import GenericStabilizer.CheckIncidenceRelativeEnergy

/-! Actual block-diagonal local terms give a globally relatively bounded
centered perturbation. Buffer incidence is derived from the original weighted
norm and actual graph growth, without exponential buffer-volume losses. -/
namespace GenericStabilizer.BufferedRelativeForm
open CSSHilbert FractionalDimension CoherentPauliLift CoherentPauliLift.LocalSupport
open PauliInteractionNorm InteractionCommutator BufferedCheckIncidence BufferedLocalCentering
open ProjectedCommutatorShell
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {C : BinaryStabilizer n}
variable (K : CoherentPauliLift C) (G : GeneratingPresentation C)
variable {ι : Type*} [Fintype ι]

def centered (T : ι → Module.End ℂ (Hilbert n)) (c : ι → ℝ) (i : ι) :
    Module.End ℂ (Hilbert n) := T i-(c i : ℂ) • 1

theorem sum_centered_identity (T : ι → Module.End ℂ (Hilbert n)) (c : ι → ℝ) :
    (∑ i : ι,T i) = ((∑ i : ι,c i : ℝ) : ℂ) • 1 + ∑ i : ι,centered T c i := by
  unfold centered
  rw [Finset.sum_sub_distrib,← Finset.sum_smul]
  push_cast
  module

/-- All relative-form inputs, including the real energy origin, are produced
from the original local operators and the original full check presentation. -/
theorem exists_centering_certificate {A cutoff : ℝ} (hA : 0 < A)
    (hgen : CheckGeneration.HasQuadraticGeneration G A cutoff)
    (Delta : ℕ) (hDelta : 0 < Delta)
    (hweight : ∀ j, pauliWeight (G.generator j) ≤ Delta)
    (κ : ℝ) (hκ : 0 < κ) (β : ℝ) (k : ℕ) (hβ : β ≤ (k : ℝ))
    (Cb : ℝ) (hCb : 0 ≤ Cb)
    (hballs : ∀ (x : Fin n) (r : ℕ), 1 ≤ r →
      ((CliqueBlowupSpheres.ball G.graph x r).card : ℝ) ≤ Cb*(r : ℝ)^β)
    (S : ι → Finset (Fin n)) (T : ι → Module.End ℂ (Hilbert n))
    (hcorr : ∀ i, C.Correctable (S i)) (hsmall : ∀ i, ((S i).card : ℝ) < cutoff)
    (hsupport : ∀ i, StronglySupported K G (T i) (S i))
    (hself : ∀ i, star (T i) = T i)
    (hblock : ∀ i, Commute (T i) (localCheckProjector K G (containedChecks G (S i))))
    (d : ℝ) (hd : 0 ≤ d) (hnorm : ∀ q, normAt κ S T q ≤ d) :
    ∃ c : ι → ℝ,
      (∀ i, star (centered T c i) = centered T c i) ∧
      (∀ i, operatorNorm (centered T c i) ≤ 2*operatorNorm (T i)) ∧
      (∀ i, centered T c i*localCheckProjector K G (bufferChecks G (bufferSpeed A Delta) (S i)) = 0) ∧
      (∀ i, localCheckProjector K G (bufferChecks G (bufferSpeed A Delta) (S i))*centered T c i = 0) ∧
      (∀ j, (checkSupport G j).Nonempty →
        (∑ i : ι, if j ∈ bufferChecks G (bufferSpeed A Delta) (S i) then
          operatorNorm (centered T c i) else 0) ≤
          2*d*shellBound k Cb (bufferSpeed A Delta) κ κ) ∧
      ((∑ i : ι,T i) = ((∑ i : ι,c i : ℝ) : ℂ) • 1 + ∑ i : ι,centered T c i) ∧
      (∀ f : Hilbert n, ‖inner ℂ f ((∑ i : ι,centered T c i) f)‖ ≤
        (2*d*shellBound k Cb (bufferSpeed A Delta) κ κ)*
          (inner ℂ f (checkHamiltonian K G f)).re) := by
  have hlocal (i : ι) := exists_centered K G hA hgen Delta hDelta hweight
    (S i) (hcorr i) (hsmall i) (T i) (hsupport i) (hself i) (hblock i)
  choose c hc using hlocal
  have hnorm' (i : ι) : operatorNorm (centered T c i) ≤ 2*operatorNorm (T i) := (hc i).2.1
  have hright (i : ι) : centered T c i*
      localCheckProjector K G (bufferChecks G (bufferSpeed A Delta) (S i)) = 0 := (hc i).2.2.1
  have hleft (i : ι) : localCheckProjector K G (bufferChecks G (bufferSpeed A Delta) (S i))*
      centered T c i = 0 := (hc i).2.2.2
  have hinc (j : Fin G.generatorCount) (hj : (checkSupport G j).Nonempty) :=
    centered_check_incidence_le G κ (bufferSpeed A Delta) hκ (bufferSpeed_pos hA Delta hDelta)
      β k hβ Cb hCb hballs S T (centered T c) hnorm' d hd hnorm j hj
  refine ⟨c,fun i => (hc i).1,hnorm',hright,hleft,hinc,sum_centered_identity T c,?_⟩
  intro f
  exact CheckIncidenceRelativeEnergy.global_quadraticForm_bound K G
    (fun i => bufferChecks G (bufferSpeed A Delta) (S i)) (centered T c)
    hleft hright _ hinc f

/-- All relative-form inputs, including the real energy origin, are produced
from the original local operators and the original full check presentation. -/
theorem exists_centering_certificate_active {A cutoff : ℝ} (hA : 0 < A)
    (hgen : CheckGeneration.HasQuadraticGeneration G A cutoff)
    (Delta : ℕ) (hDelta : 0 < Delta)
    (hweight : ∀ j, pauliWeight (G.generator j) ≤ Delta)
    (κ : ℝ) (hκ : 0 < κ) (β : ℝ) (k : ℕ) (hβ : β ≤ (k : ℝ))
    (Cb : ℝ) (hCb : 0 ≤ Cb)
    (hballs : ∀ (x : Fin n) (r : ℕ), 1 ≤ r →
      ((CliqueBlowupSpheres.ball G.graph x r).card : ℝ) ≤ Cb*(r : ℝ)^β)
    (S : ι → Finset (Fin n)) (T : ι → Module.End ℂ (Hilbert n))
    (hactive : ∀ i, T i ≠ 0 → C.Correctable (S i) ∧ ((S i).card : ℝ) < cutoff)
    (hsupport : ∀ i, StronglySupported K G (T i) (S i))
    (hself : ∀ i, star (T i) = T i)
    (hblock : ∀ i, Commute (T i) (localCheckProjector K G (containedChecks G (S i))))
    (d : ℝ) (hd : 0 ≤ d) (hnorm : ∀ q, normAt κ S T q ≤ d) :
    ∃ c : ι → ℝ,
      (∀ i, star (centered T c i) = centered T c i) ∧
      (∀ i, operatorNorm (centered T c i) ≤ 2*operatorNorm (T i)) ∧
      (∀ i, centered T c i*localCheckProjector K G (bufferChecks G (bufferSpeed A Delta) (S i)) = 0) ∧
      (∀ i, localCheckProjector K G (bufferChecks G (bufferSpeed A Delta) (S i))*centered T c i = 0) ∧
      (∀ j, (checkSupport G j).Nonempty →
        (∑ i : ι, if j ∈ bufferChecks G (bufferSpeed A Delta) (S i) then
          operatorNorm (centered T c i) else 0) ≤
          2*d*shellBound k Cb (bufferSpeed A Delta) κ κ) ∧
      ((∑ i : ι,T i) = ((∑ i : ι,c i : ℝ) : ℂ) • 1 + ∑ i : ι,centered T c i) ∧
      (∀ f : Hilbert n, ‖inner ℂ f ((∑ i : ι,centered T c i) f)‖ ≤
        (2*d*shellBound k Cb (bufferSpeed A Delta) κ κ)*
          (inner ℂ f (checkHamiltonian K G f)).re) := by
  have hlocal (i : ι) := exists_centered_of_active K G hA hgen Delta hDelta hweight
    (S i) (T i) (hactive i) (hsupport i) (hself i) (hblock i)
  choose c hc using hlocal
  have hnorm' (i : ι) : operatorNorm (centered T c i) ≤ 2*operatorNorm (T i) := (hc i).2.1
  have hright (i : ι) : centered T c i*
      localCheckProjector K G (bufferChecks G (bufferSpeed A Delta) (S i)) = 0 := (hc i).2.2.1
  have hleft (i : ι) : localCheckProjector K G (bufferChecks G (bufferSpeed A Delta) (S i))*
      centered T c i = 0 := (hc i).2.2.2
  have hinc (j : Fin G.generatorCount) (hj : (checkSupport G j).Nonempty) :=
    centered_check_incidence_le G κ (bufferSpeed A Delta) hκ (bufferSpeed_pos hA Delta hDelta)
      β k hβ Cb hCb hballs S T (centered T c) hnorm' d hd hnorm j hj
  refine ⟨c,fun i => (hc i).1,hnorm',hright,hleft,hinc,sum_centered_identity T c,?_⟩
  intro f
  exact CheckIncidenceRelativeEnergy.global_quadraticForm_bound K G
    (fun i => bufferChecks G (bufferSpeed A Delta) (S i)) (centered T c)
    hleft hright _ hinc f

end
end GenericStabilizer.BufferedRelativeForm
