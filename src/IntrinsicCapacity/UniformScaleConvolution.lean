import IntrinsicCapacity.CoordinateAveraging

/-!
# Exact exchange of an isolated coefficient and smoothing width

The coefficient really has the uniform unit-interval law.  Rescaling its
integral gives the actual box density.  Commutativity of the resulting
convolution permits exchanging a positive field amplitude and the smoothing
width, while retaining the same probability space.
-/

namespace CSSHilbert.FiniteTentFields

open MeasureTheory Set
open CSSHilbert.CompactTentKernel
noncomputable section

/-- The density of the scaled actual uniform coordinate, as an exact integral
identity for arbitrary real test functions. -/
theorem integral_unitBox_scale (s : ℝ) (hs : 0 < s) (f : ℝ → ℝ) :
    (∫ t, f (s * t) ∂unitBoxLaw) = ∫ u, f u * scaledBox s u := by
  change (∫ t, f (s * t) ∂volume.restrict (Icc (-1 / 2 : ℝ) (1 / 2))) = _
  rw [← integral_indicator measurableSet_Icc]
  have he : (Icc (-1 / 2 : ℝ) (1 / 2)).indicator (fun t => f (s * t)) =
      (fun t => s * (f (s * t) * scaledBox s (s * t))) := by
    funext t
    have hdiv : s * t / s = t := mul_div_cancel_left₀ t (ne_of_gt hs)
    simp only [scaledBox, hdiv, boxDensity, Set.indicator_apply]
    split_ifs <;> field_simp <;> ring
  rw [he, integral_const_mul]
  have hc := Measure.integral_comp_mul_left (fun u => f u * scaledBox s u) s
  rw [hc, smul_eq_mul, abs_inv, abs_of_pos hs]
  field_simp

/-- Scalar convolution commutativity is literal, with no distributional premise. -/
theorem integral_scaledBox_convolution_comm (s t c : ℝ) :
    (∫ u, scaledBox t (c - u) * scaledBox s u) =
      ∫ u, scaledBox s (c - u) * scaledBox t u := by
  have he := integral_sub_left_eq_self
    (fun u => scaledBox s (c - u) * scaledBox t u) volume c
  have hfun : (fun u => scaledBox s (c - (c - u)) * scaledBox t (c - u)) =
      (fun u => scaledBox t (c - u) * scaledBox s u) := by
    funext u
    have hc : c - (c - u) = u := by ring
    rw [hc, mul_comm]
  rw [hfun] at he
  exact he

/-- Swapping the real independent uniform coefficient and the observation's
smoothing width leaves the actual conditional density unchanged. -/
theorem integral_uniform_box_swap (ε A c : ℝ) (hε : 0 < ε) (hA : 0 < A) :
    (∫ t, scaledBox ε (c - A * t) ∂unitBoxLaw) =
      ∫ t, scaledBox A (c - ε * t) ∂unitBoxLaw := by
  rw [integral_unitBox_scale A hA (fun u => scaledBox ε (c - u)),
    integral_unitBox_scale ε hε (fun u => scaledBox A (c - u))]
  exact integral_scaledBox_convolution_comm A ε c

end
end CSSHilbert.FiniteTentFields
