import IntrinsicCapacity.CompactBoxConvolution
import IntrinsicCapacity.DensityConvolutionBounds

/-!
# Exact two-half compact-kernel expectation

The two field halves are independent copies of a genuine probability space.
A bounded-integrable product proves the three-variable integrability needed
for Fubini.  Thus the compact kernel of the sum is exactly the convolution of
the two actual box-smoothed observation densities.
-/

namespace CSSHilbert.CompactTentKernel

open MeasureTheory
open scoped BigOperators
noncomputable section
variable {p q : ℕ} {Ω : Type*} [MeasurableSpace Ω]

theorem compactKernel_sum_complement (ε : ℝ) (y a b : Fin p → ℝ) :
    compactKernel ε (y - b) a = compactKernel ε (a + b) y := by
  unfold compactKernel
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  have he : ((y - b) i - a i) / ε = -(((a + b) i - y i) / ε) := by
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  rw [he]
  simp only [triangle, abs_neg]

def kernelExpectation (μ : Measure Ω) (R : Ω → Fin q → Fin p → ℝ)
    (ε : ℝ) (y : Fin q → Fin p → ℝ) : ℝ :=
  ∫ ω, blockBoxDensity (fun _ => ε) (y - R ω) ∂μ

/-- Integrability of the actual three-variable product, rather than a formal
exchange of possibly nonintegrable iterated integrals. -/
theorem twoHalf_box_product_integrable (μ : Measure Ω) [IsProbabilityMeasure μ]
    (R : Ω → Fin q → Fin p → ℝ) (hR : Measurable R) (ε : ℝ) (hε : 0 < ε)
    (y : Fin q → Fin p → ℝ) :
    Integrable (fun z : (Ω × Ω) × (Fin q → Fin p → ℝ) =>
      blockBoxDensity (fun _ => ε) (z.2 - R z.1.1) *
        blockBoxDensity (fun _ => ε) ((y - z.2) - R z.1.2)) ((μ.prod μ).prod volume) := by
  let K := blockBoxDensity (p := p) (q := q) (fun _ => ε)
  let C : ℝ := ∏ _i : Fin q, (1 / ε) ^ p
  have hK0 : ∀ z, 0 ≤ K z := blockBoxDensity_nonneg _ (fun _ => hε)
  have hKC : ∀ z, K z ≤ C := blockBoxDensity_le _ (fun _ => hε)
  have hKi : Integrable K := blockBoxDensity_integrable _ (fun _ => hε)
  have hKm : Measurable K := blockBoxDensity_measurable _
  have hK1 : (∫ z, K z) = 1 := integral_blockBoxDensity _ (fun _ => hε)
  let H := fun (ω : Ω × Ω) (z : Fin q → Fin p → ℝ) => K (z - R ω.1) * K ((y - z) - R ω.2)
  have hm : StronglyMeasurable (Function.uncurry H) := by
    apply Measurable.stronglyMeasurable
    exact (hKm.comp (measurable_snd.sub (hR.comp (measurable_fst.comp measurable_fst)))).mul
      (hKm.comp ((measurable_const.sub measurable_snd).sub (hR.comp (measurable_snd.comp measurable_fst))))
  have hrewrite (ω : Ω × Ω) : (fun z => K ((y - z) - R ω.2)) =
      (fun z => K ((y - R ω.2) - z)) := by
    funext z
    rw [sub_right_comm y z (R ω.2)]
  have hg (ω : Ω × Ω) : Integrable (fun z => K ((y - z) - R ω.2)) := by
    rw [hrewrite]
    exact hKi.comp_sub_left _
  have hmass (ω : Ω × Ω) : (∫ z, K ((y - z) - R ω.2)) = 1 := by
    rw [hrewrite, integral_sub_left_eq_self K volume _, hK1]
  have hi (ω : Ω × Ω) : Integrable (H ω) :=
    bounded_mul_integrable volume (fun z => K (z - R ω.1)) _ C
      (hKm.comp (measurable_id.sub measurable_const))
      (fun z => hK0 _) (fun z => hKC _) (hg ω)
  have hnorm (ω : Ω × Ω) : (∫ z, ‖H ω z‖) ≤ C := by
    calc
      _ ≤ ∫ z, C * K ((y - z) - R ω.2) := by
        apply integral_mono (hi ω).norm ((hg ω).const_mul C)
        intro z
        change |K (z - R ω.1) * K ((y - z) - R ω.2)| ≤ C * K ((y - z) - R ω.2)
        rw [abs_of_nonneg (mul_nonneg (hK0 _) (hK0 _))]
        exact mul_le_mul_of_nonneg_right (hKC _) (hK0 _)
      _ = C := by rw [integral_const_mul, hmass, mul_one]
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · exact Filter.Eventually.of_forall hi
  · apply Integrable.of_bound hm.norm.integral_prod_right.aestronglyMeasurable C
    exact Filter.Eventually.of_forall (fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun z => norm_nonneg (H ω z)))]
      exact hnorm ω)

/-- The true two-half expectation equals the convolution of the actual one-half
densities, for any finite measurable random observation map. -/
theorem convolution_kernelExpectation (μ : Measure Ω) [IsProbabilityMeasure μ]
    (R : Ω → Fin q → Fin p → ℝ) (hR : Measurable R) (ε : ℝ) (hε : 0 < ε)
    (y : Fin q → Fin p → ℝ) :
    densityConvolution (kernelExpectation μ R ε) (kernelExpectation μ R ε) y =
      ∫ ω : Ω × Ω, ∏ i, compactKernel ε (R ω.1 i + R ω.2 i) (y i) ∂μ.prod μ := by
  let H := fun (ω : Ω × Ω) (z : Fin q → Fin p → ℝ) =>
    blockBoxDensity (fun _ => ε) (z - R ω.1) *
      blockBoxDensity (fun _ => ε) ((y - z) - R ω.2)
  have he (z : Fin q → Fin p → ℝ) :
      kernelExpectation μ R ε z * kernelExpectation μ R ε (y - z) = ∫ ω, H ω z ∂μ.prod μ := by
    exact (integral_prod_mul
      (fun ω => blockBoxDensity (fun _ => ε) (z - R ω))
      (fun ω => blockBoxDensity (fun _ => ε) ((y - z) - R ω))).symm
  have hj := twoHalf_box_product_integrable μ R hR ε hε y
  have hswap := integral_integral_swap (μ := μ.prod μ) (ν := volume) (f := H) hj
  unfold densityConvolution
  simp_rw [he]
  rw [← hswap]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun ω => by
    change (∫ z, H ω z) = ∏ i, compactKernel ε (R ω.1 i + R ω.2 i) (y i)
    have hp := convolution_blockBoxDensity_translate ε hε (y - R ω.2) (R ω.1)
    have hi : (fun z => H ω z) = (fun z =>
        blockBoxDensity (fun _ => ε) ((y - R ω.2) - z) *
          blockBoxDensity (fun _ => ε) (z - R ω.1)) := by
      funext z
      dsimp only [H]
      rw [sub_right_comm y z (R ω.2), mul_comm]
    rw [hi, hp]
    apply Finset.prod_congr rfl
    intro i _
    exact compactKernel_sum_complement ε (y i) (R ω.1 i) (R ω.2 i))

end
end CSSHilbert.CompactTentKernel
