import IntrinsicCapacity.CoordinateAveraging

/-!
# An actual observation-density elimination step

These are literal smoothed observation factors of the finite random field.
A coefficient whose proved amplitude vanishes at earlier observations can be
integrated out, with the inverse-amplitude bound.  Repeated observations may
instead use the unconditional smoothing-scale bound.
-/

namespace CSSHilbert.FiniteTentFields

open MeasureTheory
open CSSHilbert.CompactTentKernel
open scoped BigOperators ENNReal Classical
noncomputable section
variable {V : Type*} [Fintype V] [MetricSpace V]

def observationFactor (J : ℕ) (α ε y : ℝ) (x : V) (ξ : CoefficientIndex J V → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (scaledBox ε (y - linearField J α ξ x))

theorem observationFactor_measurable (J : ℕ) (α ε y : ℝ) (x : V) :
    Measurable (observationFactor J α ε y x) :=
  ((scaledBox_measurable ε).comp (measurable_const.sub (linearField_continuous J α x).measurable)).ennreal_ofReal

theorem observationFactor_le (J : ℕ) (α ε y : ℝ) (hε : 0 < ε) (x : V)
    (ξ : CoefficientIndex J V → ℝ) : observationFactor J α ε y x ξ ≤ ENNReal.ofReal (1 / ε) :=
  ENNReal.ofReal_le_ofReal (scaledBox_le ε hε _)

def observationProduct {ι : Type*} (I : Finset ι) (J : ℕ) (α ε : ℝ)
    (x : ι → V) (y : ι → ℝ) (ξ : CoefficientIndex J V → ℝ) : ℝ≥0∞ :=
  ∏ i ∈ I, observationFactor J α ε (y i) (x i) ξ

theorem observationProduct_measurable {ι : Type*} (I : Finset ι) (J : ℕ) (α ε : ℝ)
    (x : ι → V) (y : ι → ℝ) : Measurable (observationProduct I J α ε x y) := by
  unfold observationProduct
  exact Finset.measurable_prod I (fun i _ => observationFactor_measurable J α ε (y i) (x i))

/-- Literal zero amplitudes prove the earlier observation product ignores the slot. -/
theorem observationProduct_update_of_zero {ι : Type*} (I : Finset ι) (J : ℕ) (α ε : ℝ)
    (x : ι → V) (y : ι → ℝ) (a : CoefficientIndex J V)
    (hzero : ∀ i ∈ I, coefficientAmplitude J α (x i) a = 0)
    (ξ : CoefficientIndex J V → ℝ) (t : ℝ) :
    observationProduct I J α ε x y (Function.update ξ a t) = observationProduct I J α ε x y ξ := by
  apply Finset.prod_congr rfl
  intro i hi
  simp only [observationFactor, linearField_update, hzero i hi, mul_zero, add_zero]

private theorem update_decidable_irrel {A : Type*} (d₁ d₂ : DecidableEq A)
    (ξ : A → ℝ) (a : A) (t : ℝ) :
    @Function.update A (fun _ => ℝ) d₁ ξ a t = @Function.update A (fun _ => ℝ) d₂ ξ a t := by
  funext b
  by_cases h : b = a
  · subst b
    simp
  · exact (@Function.update_of_ne A (fun _ => ℝ) d₁ b a h t ξ).trans
      (@Function.update_of_ne A (fun _ => ℝ) d₂ b a h t ξ).symm

set_option backward.isDefEq.respectTransparency false in
/-- A real selected coefficient gives the true inverse-amplitude density bound. -/
theorem observation_density_eliminate {ι : Type*} (I : Finset ι) (J : ℕ) (α ε : ℝ)
    (hε : 0 < ε) (x : ι → V) (y : ι → ℝ) (xnew : V) (ynew : ℝ)
    (a : CoefficientIndex J V) (ha : 0 < coefficientAmplitude J α xnew a)
    (hzero : ∀ i ∈ I, coefficientAmplitude J α (x i) a = 0) :
    (∫⁻ ξ, observationFactor J α ε ynew xnew ξ * observationProduct I J α ε x y ξ
      ∂coefficientLaw (CoefficientIndex J V)) ≤
      ENNReal.ofReal (1 / coefficientAmplitude J α xnew a) *
        ∫⁻ ξ, observationProduct I J α ε x y ξ ∂coefficientLaw (CoefficientIndex J V) := by
  have hu (ξ : CoefficientIndex J V → ℝ) (t : ℝ) :
      @Function.update (CoefficientIndex J V) (fun _ => ℝ) (fun b c => Classical.propDecidable (b = c)) ξ a t =
        Function.update ξ a t := update_decidable_irrel _ _ ξ a t
  apply lintegral_le_of_coordinate_bound (fun _ => unitBoxLaw) a _
    (fun ξ => observationFactor J α ε ynew xnew ξ * observationProduct I J α ε x y ξ)
    (observationProduct I J α ε x y)
    ((observationFactor_measurable J α ε ynew xnew).mul (observationProduct_measurable I J α ε x y))
    (observationProduct_measurable I J α ε x y)
    (by
      intro ξ t
      rw [hu]
      exact observationProduct_update_of_zero I J α ε x y a hzero ξ t)
  intro ξ
  simp_rw [hu]
  let A := coefficientAmplitude J α xnew a
  let c := ynew - linearField J α ξ xnew + ξ a * A
  have he : (fun t => observationFactor J α ε ynew xnew (Function.update ξ a t) *
      observationProduct I J α ε x y (Function.update ξ a t)) =
      (fun t => observationProduct I J α ε x y ξ * ENNReal.ofReal (scaledBox ε (c - A * t))) := by
    funext t
    rw [observationProduct_update_of_zero I J α ε x y a hzero]
    unfold observationFactor
    rw [linearField_update]
    have harg : ynew - (linearField J α ξ xnew + (t - ξ a) * coefficientAmplitude J α xnew a) = c - A * t := by
      dsimp only [c, A]
      ring
    rw [harg, mul_comm]
  have hm : Measurable (fun t : ℝ => ENNReal.ofReal (scaledBox ε (c - A * t))) :=
    ((scaledBox_measurable ε).comp (measurable_const.sub (measurable_const.mul measurable_id))).ennreal_ofReal
  calc
    _ = ∫⁻ t : ℝ, observationProduct I J α ε x y ξ *
        ENNReal.ofReal (scaledBox ε (c - A * t)) ∂unitBoxLaw :=
      lintegral_congr (fun t => congrFun he t)
    _ = observationProduct I J α ε x y ξ *
        (∫⁻ t : ℝ, ENNReal.ofReal (scaledBox ε (c - A * t)) ∂unitBoxLaw) :=
      lintegral_const_mul _ hm
    _ ≤ observationProduct I J α ε x y ξ * ENNReal.ofReal (1 / A) :=
      mul_le_mul' le_rfl (lintegral_selected_box_le ε A c hε ha)
    _ = ENNReal.ofReal (1 / coefficientAmplitude J α xnew a) * observationProduct I J α ε x y ξ := by
      rw [mul_comm]

/-- Smoothing alone controls an observation even when it coincides with an earlier sample. -/
theorem observation_density_smoothing {ι : Type*} (I : Finset ι) (J : ℕ) (α ε : ℝ)
    (hε : 0 < ε) (x : ι → V) (y : ι → ℝ) (xnew : V) (ynew : ℝ) :
    (∫⁻ ξ, observationFactor J α ε ynew xnew ξ * observationProduct I J α ε x y ξ
      ∂coefficientLaw (CoefficientIndex J V)) ≤
      ENNReal.ofReal (1 / ε) *
        ∫⁻ ξ, observationProduct I J α ε x y ξ ∂coefficientLaw (CoefficientIndex J V) := by
  calc
    _ ≤ ∫⁻ ξ, ENNReal.ofReal (1 / ε) * observationProduct I J α ε x y ξ
        ∂coefficientLaw (CoefficientIndex J V) :=
      lintegral_mono (fun ξ => mul_le_mul' (observationFactor_le J α ε ynew hε xnew ξ) le_rfl)
    _ = _ := lintegral_const_mul _ (observationProduct_measurable I J α ε x y)

end
end CSSHilbert.FiniteTentFields
