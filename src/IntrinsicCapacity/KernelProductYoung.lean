import IntrinsicCapacity.PrefixMetricScales
import IntrinsicCapacity.AllOtherKernelTuples
import Mathlib.Analysis.MeanInequalities

/-!
# Uniform mixed tuple-kernel sums by Young's inequality

Pointwise Young inequality with genuine conjugate exponents combines the two
proved tuple kernel estimates.  Its constants are looser than Holder norms,
but are still independent of graph size and smoothing scale.
-/

namespace CSSHilbert.NormalizedGraphMetric

open FractionalDimension.CapacityMetric
open scoped BigOperators Classical
noncomputable section

theorem regularizedKernel_one (α ε z : ℝ) (hε : ε ≤ 1) :
    regularizedKernel α ε z 1 = 1 := by
  simp only [regularizedKernel, Real.one_rpow, max_eq_right hε]

theorem regularizedKernel_rpow (α ε z r a : ℝ) (hε : 0 ≤ ε) :
    regularizedKernel α ε z r ^ a = regularizedKernel α ε (z * a) r := by
  unfold regularizedKernel
  rw [← Real.rpow_mul (hε.trans (le_max_left _ _))]
  congr 1
  ring

def kernelScaleProduct {q : ℕ} (α ε z : ℝ) (d : Fin q → ℝ) : ℝ :=
  ∏ i, regularizedKernel α ε z (d i)

theorem kernelScaleProduct_nonneg {q : ℕ} (α ε z : ℝ) (hε : 0 ≤ ε) (d : Fin q → ℝ) :
    0 ≤ kernelScaleProduct α ε z d :=
  Finset.prod_nonneg (fun i _ => regularizedKernel_nonneg α ε z (d i) hε)

theorem kernelScaleProduct_rpow {q : ℕ} (α ε z a : ℝ) (hε : 0 ≤ ε) (d : Fin q → ℝ) :
    kernelScaleProduct α ε z d ^ a = kernelScaleProduct α ε (z * a) d := by
  unfold kernelScaleProduct
  rw [← Real.finsetProd_rpow Finset.univ _
    (fun i _ => regularizedKernel_nonneg α ε z (d i) hε) a]
  exact Finset.prod_congr rfl (fun i _ => regularizedKernel_rpow α ε z (d i) a hε)

theorem finite_normalized_young {ι : Type*} [Fintype ι]
    (F G : ι → ℝ) (hF : ∀ i, 0 ≤ F i) (hG : ∀ i, 0 ≤ G i)
    (N a b CF CG : ℝ) (hN : 0 < N) (hab : a.HolderConjugate b)
    (hFa : (∑ i, F i ^ a) / N ≤ CF) (hGb : (∑ i, G i ^ b) / N ≤ CG) :
    (∑ i, F i * G i) / N ≤ CF / a + CG / b := by
  calc
    _ ≤ (∑ i, (F i ^ a / a + G i ^ b / b)) / N :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ =>
        Real.young_inequality_of_nonneg (hF i) (hG i) hab)) hN.le
    _ = ((∑ i, F i ^ a) / N) / a + ((∑ i, G i ^ b) / N) / b := by
      rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div]
      ring
    _ ≤ _ := add_le_add (div_le_div_of_nonneg_right hFa hab.pos.le)
      (div_le_div_of_nonneg_right hGb hab.symm.pos.le)

/-- Actual mixed predecessor/other-distance kernel sum, uniformly in n and ε. -/
theorem normalizedGraph_mixed_kernel_sum {n : ℕ} (G : SimpleGraph (Fin n))
    (R beta Cb alpha epsilon z w a b : ℝ)
    (hn : 0 < n) (hR : 1 ≤ R) (hb : 1 < beta)
    (hscale : (n : ℝ) = R ^ beta) (hCb : 1 ≤ Cb)
    (hball : ∀ x (k : ℕ), 1 ≤ k → ((ambientBall G x k).card : ℝ) ≤ Cb * (k : ℝ) ^ beta)
    (ha : 1 ≤ alpha) (hz : 0 < z) (hw : 0 < w) (hab : a.HolderConjugate b)
    (hgap1 : alpha * (z * a) < beta) (hgap2 : alpha * (2 * (w * b)) < beta)
    (he : 1 / R ≤ epsilon) (he1 : epsilon ≤ 1) (q : ℕ) (hq : 2 ≤ q) :
    (∑ x : Fin q → Fin n,
      kernelScaleProduct alpha epsilon z (prefixDistance (normalizedDistance G R) x) *
        kernelScaleProduct alpha epsilon w (nearestOtherDistance (normalizedDistance G R) x)) /
        (n : ℝ) ^ q ≤
      ((kernelMassConstant Cb beta alpha (z * a)) ^ q * (q.factorial : ℝ)) / a +
        ((q : ℝ) ^ q * (kernelMassConstant Cb beta alpha (2 * (w * b))) ^ q) / b := by
  have hRp : 0 < R := by linarith
  have he0 : 0 ≤ epsilon := (one_div_pos.mpr hRp).le.trans he
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  apply finite_normalized_young _ _
    (fun x => kernelScaleProduct_nonneg alpha epsilon z he0 _)
    (fun x => kernelScaleProduct_nonneg alpha epsilon w he0 _)
    ((n : ℝ) ^ q) a b _ _ (pow_pos hn0 q) hab
  · simp_rw [kernelScaleProduct_rpow alpha epsilon z a he0]
    have hprod (x : Fin q → Fin n) :
        kernelScaleProduct alpha epsilon (z * a) (prefixDistance (normalizedDistance G R) x) =
          tupleKernelWeight (normalizedDistance G R) (regularizedKernel alpha epsilon (z * a)) q x :=
      prod_kernel_prefixDistance _ _ (regularizedKernel_one alpha epsilon (z * a) he1) q x
    simp_rw [hprod]
    exact normalizedGraph_tuple_kernel_sum G R beta Cb alpha epsilon (z * a)
      hn hR hb hscale hCb hball ha (mul_pos hz hab.pos) hgap1 he q
  · simp_rw [kernelScaleProduct_rpow alpha epsilon w b he0]
    exact normalizedGraph_allOther_kernel_sum G R beta Cb alpha epsilon (w * b)
      hn hR hb hscale hCb hball ha (mul_pos hw hab.symm.pos) hgap2 he q hq

end
end CSSHilbert.NormalizedGraphMetric
