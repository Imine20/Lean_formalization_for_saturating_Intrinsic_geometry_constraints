import GenericStabilizer.LocalProjectorNorm
import GenericStabilizer.CheckHamiltonianStrongSupportAlgebra

/-! A self-adjoint local term has a real compression scalar. Its centered
operator is self-adjoint and annihilates the actual local vacuum on both sides. -/
namespace GenericStabilizer.LocalProjectorRealScalar
open CSSHilbert FractionalDimension CoherentPauliLift CoherentPauliLift.LocalSupport
open LocalProjectorNorm PauliInteractionNorm
noncomputable section
variable {n : ℕ} {C : BinaryStabilizer n}
variable (K : CoherentPauliLift C) (G : GeneratingPresentation C)

theorem compression_scalar_star (J : Finset (Fin G.generatorCount))
    (T : Module.End ℂ (Hilbert n)) (hT : star T = T) (c : ℂ)
    (hc : localCheckProjector K G J*T*localCheckProjector K G J = c • localCheckProjector K G J) :
    star c = c := by
  apply smul_left_injective ℂ (localProjector_ne_zero K G J)
  calc
    star c • localCheckProjector K G J = star (c • localCheckProjector K G J) := by simp
    _ = star (localCheckProjector K G J*T*localCheckProjector K G J) := congrArg star hc.symm
    _ = localCheckProjector K G J*T*localCheckProjector K G J := by simp [hT,mul_assoc]
    _ = _ := hc

theorem compression_scalar_real (J : Finset (Fin G.generatorCount))
    (T : Module.End ℂ (Hilbert n)) (hT : star T = T) (c : ℂ)
    (hc : localCheckProjector K G J*T*localCheckProjector K G J = c • localCheckProjector K G J) :
    (c.re : ℂ) = c := by
  have hh := congrArg Complex.im (compression_scalar_star K G J T hT c hc)
  have him : c.im = 0 := by change -c.im = c.im at hh; linarith
  apply Complex.ext
  · rfl
  · simpa only [Complex.ofReal_im] using him.symm

theorem centered_self (T : Module.End ℂ (Hilbert n)) (hT : star T = T) (c : ℝ) :
    star (T-(c : ℂ) • 1) = T-(c : ℂ) • 1 := by simp [hT]

/-- All properties needed to place the centered term in the relative-energy part. -/
theorem centered_properties (J : Finset (Fin G.generatorCount))
    (T : Module.End ℂ (Hilbert n)) (hT : star T = T) (c : ℂ)
    (hc : localCheckProjector K G J*T*localCheckProjector K G J = c • localCheckProjector K G J)
    (hcomm : localCheckProjector K G J*T = T*localCheckProjector K G J) :
    (c.re : ℂ) = c ∧
    star (T-(c.re : ℂ) • 1) = T-(c.re : ℂ) • 1 ∧
    operatorNorm (T-(c.re : ℂ) • 1) ≤ 2*operatorNorm T ∧
    (T-(c.re : ℂ) • 1)*localCheckProjector K G J = 0 ∧
    localCheckProjector K G J*(T-(c.re : ℂ) • 1) = 0 := by
  have hreal := compression_scalar_real K G J T hT c hc
  have hself := centered_self T hT c.re
  have hright : (T-(c.re : ℂ) • 1)*localCheckProjector K G J = 0 := by
    rw [hreal]
    exact centered_mul_localProjector_zero K G J T c hc hcomm
  refine ⟨hreal,hself,?_,hright,?_⟩
  · rw [hreal]
    exact centered_operator_norm_le K G J T c hc
  · have hh := congrArg star hright
    simpa only [star_mul,localCheckProjector_self,hself,star_zero] using hh

end
end GenericStabilizer.LocalProjectorRealScalar
