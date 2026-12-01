import GenericStabilizer.InteractionFiniteNorm

/-! A fixed scalar constant for the actual nonlinear SW remainder. -/
namespace GenericStabilizer.InteractionSWStep
open CSSHilbert FractionalDimension PauliInteractionNorm
open CoherentPauliLift CoherentPauliLift.LocalSupport
open InteractionCommutator InteractionImprovedCommutator InteractionFiniteNorm
open scoped BigOperators Classical
noncomputable section

def swRemainderConstant : ℝ := 16 * Real.exp 1 + 128 * (Real.exp 1)^2

theorem swRemainderConstant_pos : 0 < swRemainderConstant := by
  unfold swRemainderConstant
  positivity

theorem nonlinear_remainder_scalar_bound (d eta w delta : ℝ)
    (hd : 0 ≤ d) (heta : 0 ≤ eta) (hw : 0 ≤ w) (hdelta : 0 < delta)
    (hsmall : 8 * Real.exp 1 * w / delta ≤ 1 / 2) :
    let rho := Real.exp 1 * (8 * w / delta)
    rho * w / (1 - rho) + rho^2 * d / (1 - rho) + rho * eta / (1 - rho) ≤
      swRemainderConstant * (w * (eta + w) / delta + d * w^2 / delta^2) := by
  let rho := Real.exp 1 * (8 * w / delta)
  have hr0 : 0 ≤ rho := by dsimp [rho]; positivity
  have hr : rho ≤ 1 / 2 := by
    dsimp [rho]
    convert hsmall using 1 <;> ring
  have hden : 0 < 1 - rho := by linarith
  have hnum : 0 ≤ rho * w + rho^2 * d + rho * eta := by positivity
  have h1 : 0 ≤ w * (eta + w) / delta := by positivity
  have h2 : 0 ≤ d * w^2 / delta^2 := by positivity
  change rho * w / (1 - rho) + rho^2 * d / (1 - rho) + rho * eta / (1 - rho) ≤ _
  calc
    _ = (rho * w + rho^2 * d + rho * eta) / (1 - rho) := by ring
    _ ≤ 2 * (rho * w + rho^2 * d + rho * eta) := by
      apply (div_le_iff₀ hden).mpr
      nlinarith [mul_nonneg hnum (sub_nonneg.mpr hr)]
    _ = (16 * Real.exp 1) * (w * (eta + w) / delta) +
        (128 * (Real.exp 1)^2) * (d * w^2 / delta^2) := by
      dsimp [rho]
      ring
    _ ≤ swRemainderConstant * (w * (eta + w) / delta + d * w^2 / delta^2) := by
      unfold swRemainderConstant
      nlinarith [mul_nonneg (show 0 ≤ 16 * Real.exp 1 by positivity) h2,
        mul_nonneg (show 0 ≤ 128 * (Real.exp 1)^2 by positivity) h1]

universe u
variable {n : ℕ} {C : BinaryStabilizer n} {ι ϑ : Type u} [Fintype ι] [Fintype ϑ]
variable (K : CoherentPauliLift C) (G : GeneratingPresentation C)

theorem stepTail_localNorm_quadratic_le (κ' κ : ℝ) (hκ' : 0 ≤ κ') (hκ : κ' < κ)
    (X : ι → Finset (Fin n)) (Y : ϑ → Finset (Fin n))
    (u : ι → Finset (Fin G.generatorCount)) (v : ϑ → Finset (Fin G.generatorCount))
    (D : ι → Module.End ℂ (Hilbert n)) (V : ϑ → Module.End ℂ (Hilbert n))
    (hD : ∀ i, OperatorSupported (D i) (X i))
    (hV : ∀ j, StronglySupported K G (V j) (Y j))
    (d eta w : ℝ) (hd0 : 0 ≤ d) (heta0 : 0 ≤ eta) (hw0 : 0 ≤ w)
    (hd : ∀ q, normAt κ X D q ≤ d) (heta : ∀ q, normAt κ Y V q ≤ eta)
    (hw : ∀ q, normAt κ Y (offTerm K G Y V) q ≤ w)
    (hsmall : 8 * Real.exp 1 * w / (κ - κ') ≤ 1 / 2) :
    localNorm κ' Prod.fst (stepTail K G X Y u v D V) ≤
      swRemainderConstant * (w * (eta + w) / (κ - κ') + d * w^2 / (κ - κ')^2) := by
  have hs0 : Real.exp 1 * (8 * w / (κ - κ')) ≤ 1 / 2 := by
    convert hsmall using 1 <;> ring
  have hs : Real.exp 1 * (8 * w / (κ - κ')) < 1 := by linarith
  apply localNorm_le κ' Prod.fst _ _ (by have := swRemainderConstant_pos; positivity)
  intro q
  exact (stepTail_normAt_le K G κ' κ hκ' hκ X Y u v D V hD hV
    d eta w hd0 heta0 hw0 hd heta hw hs q).trans
      (nonlinear_remainder_scalar_bound d eta w (κ - κ') hd0 heta0 hw0 (sub_pos.mpr hκ) hsmall)

end
end GenericStabilizer.InteractionSWStep
