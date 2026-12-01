import IntrinsicCapacity.UniformScaleConvolution
import IntrinsicCapacity.AveragedBoxMixedDifference

/-!
# The actual compact kernel is the convolution of two box smoothings

The scalar identity is proved by a real change of variables, and finite Fubini
lifts it to every target coordinate and every observation block.  This links
two independent halves of the actual field to the compact occupation kernel.
-/

namespace CSSHilbert.CompactTentKernel

open MeasureTheory
open scoped BigOperators
noncomputable section
variable {p q : ℕ}

theorem convolution_scaledBox (ε t : ℝ) (hε : 0 < ε) :
    (∫ u, scaledBox ε u * scaledBox ε (t - u)) = triangle (t / ε) / ε := by
  have he : (fun u => scaledBox ε u * scaledBox ε (t - u)) =
      (fun u => (boxDensity (u / ε) * boxDensity (t / ε - u / ε)) / ε ^ 2) := by
    funext u
    simp only [scaledBox, sub_div]
    ring
  rw [he, integral_div]
  have hc := Measure.integral_comp_div (fun u => boxDensity u * boxDensity (t / ε - u)) ε
  rw [hc, abs_of_pos hε, smul_eq_mul, convolution_boxDensity]
  field_simp

theorem convolution_scaledBox_integrable (ε t : ℝ) (hε : 0 < ε) :
    Integrable (fun u => scaledBox ε u * scaledBox ε (t - u)) := by
  have hi := ((box_product_integrable (t / ε)).comp_div (ne_of_gt hε)).div_const (ε ^ 2)
  convert hi using 1
  funext u
  simp only [scaledBox, sub_div]
  ring

theorem compactKernel_eq_product (ε : ℝ) (a y : Fin p → ℝ) :
    compactKernel ε a y = ∏ i, triangle ((a i - y i) / ε) / ε := by
  rw [Finset.prod_div_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, compactKernel]

theorem convolution_boxProduct (ε : ℝ) (hε : 0 < ε) (t : Fin p → ℝ) :
    (∫ u : Fin p → ℝ, boxProduct ε u * boxProduct ε (t - u)) = compactKernel ε t 0 := by
  have he : (fun u : Fin p → ℝ => boxProduct ε u * boxProduct ε (t - u)) =
      (fun u => ∏ i, scaledBox ε (u i) * scaledBox ε (t i - u i)) := by
    funext u
    simp only [boxProduct, Pi.sub_apply, Finset.prod_mul_distrib]
  rw [he, integral_fintype_prod_volume_eq_prod (fun i u => scaledBox ε u * scaledBox ε (t i - u)),
    compactKernel_eq_product]
  simp only [convolution_scaledBox ε _ hε, Pi.zero_apply, sub_zero]

theorem convolution_blockBoxDensity (ε : ℝ) (hε : 0 < ε) (t : Fin q → Fin p → ℝ) :
    (∫ u : Fin q → Fin p → ℝ,
      blockBoxDensity (fun _ => ε) u * blockBoxDensity (fun _ => ε) (t - u)) =
      ∏ i, compactKernel ε (t i) 0 := by
  have he : (fun u : Fin q → Fin p → ℝ =>
      blockBoxDensity (fun _ => ε) u * blockBoxDensity (fun _ => ε) (t - u)) =
      (fun u => ∏ i, boxProduct ε (u i) * boxProduct ε (t i - u i)) := by
    funext u
    simp only [blockBoxDensity, Pi.sub_apply, Finset.prod_mul_distrib]
  rw [he, integral_fintype_prod_volume_eq_prod
    (fun i u => boxProduct ε u * boxProduct ε (t i - u))]
  simp only [convolution_boxProduct ε hε]

theorem compactKernel_sub_zero (ε : ℝ) (a b : Fin p → ℝ) :
    compactKernel ε (a - b) 0 = compactKernel ε a b := by
  simp only [compactKernel, Pi.sub_apply, Pi.zero_apply, sub_zero]

/-- The finite-block convolution identity at two arbitrary field observations. -/
theorem convolution_blockBoxDensity_translate (ε : ℝ) (hε : 0 < ε)
    (u v : Fin q → Fin p → ℝ) :
    (∫ z : Fin q → Fin p → ℝ,
      blockBoxDensity (fun _ => ε) (u - z) * blockBoxDensity (fun _ => ε) (z - v)) =
      ∏ i, compactKernel ε (u i) (v i) := by
  let f : (Fin q → Fin p → ℝ) → ℝ := fun z =>
    blockBoxDensity (fun _ => ε) z * blockBoxDensity (fun _ => ε) ((u - v) - z)
  have he : (fun z => f (z - v)) = (fun z =>
      blockBoxDensity (fun _ => ε) (u - z) * blockBoxDensity (fun _ => ε) (z - v)) := by
    funext z
    have hh : (u - v) - (z - v) = u - z := by abel
    dsimp only [f]
    rw [hh, mul_comm]
  rw [← he, integral_sub_right_eq_self]
  change (∫ z, blockBoxDensity (fun _ => ε) z * blockBoxDensity (fun _ => ε) ((u - v) - z)) = _
  rw [convolution_blockBoxDensity ε hε]
  apply Finset.prod_congr rfl
  intro i _
  exact compactKernel_sub_zero ε (u i) (v i)

end
end CSSHilbert.CompactTentKernel
