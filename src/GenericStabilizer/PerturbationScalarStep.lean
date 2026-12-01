import GenericStabilizer.PerturbationScalarEnvelope

/-! Scalar estimates for one actual perturbative step. No spectral or operator
claim is an assumption here: this module only propagates the scalar recurrence. -/
namespace GenericStabilizer.PerturbationScalarFlow
noncomputable section

/-- Convert the quadratic and cubic remainder into a uniform quadratic bound. -/
theorem remainder_le {ε z b ρ C D R₁ R₂ v w d R : ℝ}
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hz : 0 ≤ z) (hb : 0 ≤ b)
    (hρ : 0 ≤ ρ) (hC : 0 ≤ C) (hD : 0 ≤ D) (hR₂ : 0 ≤ R₂)
    (hw : 0 ≤ w) (hv : v ≤ ε*z*b) (hwb : w ≤ ε*z) (hd : d ≤ D*ε)
    (hfirst : z*(b+1)*ρ ≤ R₁) (hsecond : z*ρ^2 ≤ R₂)
    (hR : R ≤ C*(w*(v+w)*ρ + d*w^2*ρ^2)) :
    R ≤ (C*(R₁+D*R₂))*ε^2*z := by
  have hvw : v+w ≤ ε*z*(b+1) := by nlinarith
  have hp : w*(v+w) ≤ (ε*z)*(ε*z*(b+1)) := by
    calc
      _ ≤ w*(ε*z*(b+1)) := mul_le_mul_of_nonneg_left hvw hw
      _ ≤ _ := mul_le_mul_of_nonneg_right hwb (by positivity)
  have hp' : w*(v+w)*ρ ≤ (ε*z)*(ε*z*(b+1))*ρ :=
    mul_le_mul_of_nonneg_right hp hρ
  have hf : w*(v+w)*ρ ≤ ε^2*z*R₁ := by
    calc
      _ ≤ (ε*z)*(ε*z*(b+1))*ρ := hp'
      _ = (ε^2*z)*(z*(b+1)*ρ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hfirst (by positivity)
  have hw2 : w^2 ≤ (ε*z)^2 := pow_le_pow_left₀ hw hwb 2
  have hdw : d*w^2 ≤ (D*ε)*(ε*z)^2 :=
    mul_le_mul hd hw2 (sq_nonneg _) (by positivity)
  have hεR : D*ε*R₂ ≤ D*R₂ := by
    nlinarith [mul_nonneg hD hR₂]
  have hg : d*w^2*ρ^2 ≤ ε^2*z*(D*R₂) := by
    calc
      _ ≤ ((D*ε)*(ε*z)^2)*ρ^2 :=
        mul_le_mul_of_nonneg_right hdw (sq_nonneg _)
      _ = (ε^2*z)*(D*ε*(z*ρ^2)) := by ring
      _ ≤ (ε^2*z)*(D*ε*R₂) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsecond (by positivity)) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hεR (by positivity)
  calc
    R ≤ C*(w*(v+w)*ρ + d*w^2*ρ^2) := hR
    _ ≤ C*(ε^2*z*R₁ + ε^2*z*(D*R₂)) :=
      mul_le_mul_of_nonneg_left (add_le_add hf hg) hC
    _ = _ := by ring

/-- The untruncated next perturbation, hence also its error contribution, obeys
this same estimate. -/
theorem scalar_step_v_le {ε z ρ D R₀ K d w R v' : ℝ}
    (hε : 0 ≤ ε) (hz : 0 ≤ z) (hρ : 1 ≤ ρ) (hD : 0 ≤ D)
    (hR₀ : 0 ≤ R₀) (hw : 0 ≤ w) (hd : d ≤ D*ε) (hwb : w ≤ ε*z)
    (hR : R ≤ R₀*ε^2*z) (hK : 8*D+R₀ ≤ K)
    (hv : v' ≤ 8*d*w*ρ + R) :
    v' ≤ ε*(K*ε)*z*ρ := by
  have hρ0 : 0 ≤ ρ := by linarith
  have hdw : d*w ≤ (D*ε)*(ε*z) :=
    mul_le_mul hd hwb hw (by positivity)
  have hR' : R₀*ε^2*z ≤ R₀*ε^2*z*ρ :=
    le_mul_of_one_le_right (by positivity) hρ
  calc
    v' ≤ 8*d*w*ρ + R := hv
    _ ≤ 8*((D*ε)*(ε*z))*ρ + R₀*ε^2*z := by
      exact add_le_add (by nlinarith [mul_le_mul_of_nonneg_right hdw hρ0]) hR
    _ ≤ 8*((D*ε)*(ε*z))*ρ + R₀*ε^2*z*ρ := add_le_add_right hR' _
    _ = (8*D+R₀)*(ε^2*z*ρ) := by ring
    _ ≤ K*(ε^2*z*ρ) := mul_le_mul_of_nonneg_right hK (by positivity)
    _ = _ := by ring

/-- Older layers, recent layers, and the nonlinear remainder contribute their
separate constants to the contraction of the next off-diagonal layer. -/
theorem scalar_step_w_le {ε z ρ O L R₀ K old late w R w' : ℝ}
    (hε : 0 ≤ ε) (hz : 0 ≤ z) (hO : 0 ≤ O) (hL : 0 ≤ L)
    (hw : 0 ≤ w) (hwb : w ≤ ε*z)
    (hold : old ≤ O*ε) (hlate : late*ρ ≤ L*ε)
    (hR : R ≤ R₀*ε^2*z) (hK : O+24*L+3*R₀ ≤ K)
    (hw' : w' ≤ old*w + 24*late*w*ρ + 3*R) :
    w' ≤ ε*(K*ε)*z := by
  have ho : old*w ≤ (O*ε)*(ε*z) := mul_le_mul hold hwb hw (by positivity)
  have hl : (late*ρ)*w ≤ (L*ε)*(ε*z) := mul_le_mul hlate hwb hw (by positivity)
  calc
    w' ≤ old*w + 24*late*w*ρ + 3*R := hw'
    _ ≤ (O*ε)*(ε*z) + 24*((L*ε)*(ε*z)) + 3*(R₀*ε^2*z) := by nlinarith
    _ = (O+24*L+3*R₀)*(ε^2*z) := by ring
    _ ≤ K*(ε^2*z) := mul_le_mul_of_nonneg_right hK (by positivity)
    _ = _ := by ring

end
end GenericStabilizer.PerturbationScalarFlow
