import IntrinsicCapacity.RegularizedKernelDyadic

/-! Uniform finite counting-measure bounds for the regularized occupation
kernel. Constants do not depend on graph size or the regularization scale. -/
namespace CSSHilbert.NormalizedGraphMetric
open FiniteTentFields FractionalDimension.CapacityMetric
open scoped BigOperators Classical
noncomputable section

theorem finite_dyadic_range_sum_le (J : ℕ) (a : ℝ) (ha : 0 < a) :
    (∑ j ∈ Finset.range J, dyadicRadius j ^ a) ≤ 1/(1-(1/2 : ℝ)^a) := by
  have h0 : 0 ≤ (1/2 : ℝ)^a := Real.rpow_nonneg (by norm_num) _
  have h1 : (1/2 : ℝ)^a < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) ha
  have h := (summable_geometric_of_lt_one h0 h1).sum_le_tsum
    (Finset.range J) (fun j _ => pow_nonneg h0 j)
  rw [tsum_geometric_of_lt_one h0 h1] at h
  simpa only [dyadicRadius_rpow, one_div] using h

/-- The mass assumption is only used at radii at least the mesh scale. -/
theorem regularizedKernel_sum_le {n : ℕ} (rho : Fin n → ℝ)
    (alpha epsilon z beta K ell : ℝ)
    (hn : 0 < n) (ha : 1 ≤ alpha) (hz : 0 < z) (hgap : alpha*z < beta)
    (hK : 0 ≤ K) (hell : 0 < ell) (he : ell ≤ epsilon)
    (hrho : ∀ y, 0 ≤ rho y)
    (hmass : ∀ t : ℝ, ell ≤ t → t ≤ 1 →
      ((Finset.univ.filter (fun y => rho y ≤ t)).card : ℝ)/n ≤ K*t^beta) :
    (∑ y : Fin n, regularizedKernel alpha epsilon z (rho y))/n ≤
      1 + K * 2^(alpha*z) / (1-(1/2 : ℝ)^(beta-alpha*z)) := by
  have ha0 : 0 < alpha := by linarith
  have he0 : 0 < epsilon := hell.trans_le he
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨J, hJ, hprev⟩ := exists_dyadic_kernel_cutoff alpha epsilon ha0 he0
  let w (j : ℕ) := dyadicRadius (j+1)^(-(alpha*z))
  let ball (j : ℕ) := Finset.univ.filter (fun y => rho y ≤ dyadicRadius j)
  have hw (j : ℕ) : 0 ≤ w j := Real.rpow_nonneg (dyadicRadius_pos _).le _
  have hrad (j : ℕ) (hj : j < J) : ell ≤ dyadicRadius j := by
    have hp : dyadicRadius j ^ alpha ≤ dyadicRadius j := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge (dyadicRadius_pos j) (dyadicRadius_le_one j) ha
    exact he.trans ((hprev j hj).le.trans hp)
  have hcount (j : ℕ) :
      (∑ y : Fin n, if rho y ≤ dyadicRadius j then w j else 0) =
        w j * (ball j).card := by
    rw [← Finset.sum_filter]
    simp [ball, mul_comm]
  have hexpand :
      (∑ y : Fin n, (1 + ∑ j ∈ Finset.range J,
        if rho y ≤ dyadicRadius j then w j else 0)) =
      (n : ℝ) + ∑ j ∈ Finset.range J, w j * (ball j).card := by
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    congr 1
    exact Finset.sum_congr rfl (fun j _ => hcount j)
  have hfinite :
      (∑ y : Fin n, regularizedKernel alpha epsilon z (rho y))/n ≤
      1 + ∑ j ∈ Finset.range J, w j * ((ball j).card : ℝ)/n := by
    have hp := Finset.sum_le_sum (fun y (_ : y ∈ (Finset.univ : Finset (Fin n))) =>
      regularizedKernel_dyadic_bound alpha epsilon z (rho y) ha0 hz.le (hrho y) J hJ)
    change (∑ y, regularizedKernel alpha epsilon z (rho y)) ≤
      ∑ y, (1+∑ j ∈ Finset.range J, if rho y ≤ dyadicRadius j then w j else 0) at hp
    rw [hexpand] at hp
    have hd := div_le_div_of_nonneg_right hp hn0.le
    simpa only [add_div, div_self (ne_of_gt hn0), Finset.sum_div] using hd
  calc
    _ ≤ 1 + ∑ j ∈ Finset.range J, w j * ((ball j).card : ℝ)/n := hfinite
    _ ≤ 1 + ∑ j ∈ Finset.range J, w j * (K * dyadicRadius j ^ beta) := by
      apply add_le_add le_rfl
      apply Finset.sum_le_sum
      intro j hj
      have hm := hmass (dyadicRadius j) (hrad j (Finset.mem_range.mp hj)) (dyadicRadius_le_one j)
      simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hm (hw j)
    _ = 1 + (K * 2^(alpha*z)) * ∑ j ∈ Finset.range J, dyadicRadius j ^ (beta-alpha*z) := by
      rw [Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      change dyadicRadius (j+1)^(-(alpha*z)) * (K * dyadicRadius j ^ beta) = _
      calc
        _ = K * (dyadicRadius (j+1)^(-(alpha*z)) * dyadicRadius j ^ beta) := by ring
        _ = _ := by rw [dyadic_kernel_layer]; ring
    _ ≤ 1 + (K * 2^(alpha*z)) * (1/(1-(1/2 : ℝ)^(beta-alpha*z))) := by
      apply add_le_add le_rfl
      exact mul_le_mul_of_nonneg_left (finite_dyadic_range_sum_le J _ (sub_pos.mpr hgap))
        (mul_nonneg hK (Real.rpow_nonneg (by norm_num) _))
    _ = _ := by ring

/-- Concrete normalized graph kernel estimate with a size-independent constant. -/
theorem normalizedGraph_kernel_sum {n : ℕ} (G : SimpleGraph (Fin n))
    (R beta Cb alpha epsilon z : ℝ)
    (hn : 0 < n) (hR : 1 ≤ R) (hb : 1 < beta)
    (hscale : (n : ℝ) = R^beta) (hCb : 1 ≤ Cb)
    (hball : ∀ x (k : ℕ), 1 ≤ k →
      ((ambientBall G x k).card : ℝ) ≤ Cb * (k : ℝ)^beta)
    (ha : 1 ≤ alpha) (hz : 0 < z) (hgap : alpha*z < beta)
    (he : 1/R ≤ epsilon) (x : Fin n) :
    (∑ y : Fin n, regularizedKernel alpha epsilon z (normalizedDistance G R x y))/n ≤
      1 + (Cb * 2^beta) * 2^(alpha*z) / (1-(1/2 : ℝ)^(beta-alpha*z)) := by
  have hRp : 0 < R := by linarith
  apply regularizedKernel_sum_le (fun y => normalizedDistance G R x y)
    alpha epsilon z beta (Cb*2^beta) (1/R) hn ha hz hgap
    (mul_nonneg (by linarith) (Real.rpow_nonneg (by norm_num) _))
    (one_div_pos.mpr hRp) he (fun y => normalizedDistance_nonneg G R hRp x y)
  intro t ht ht1
  exact normalizedBall_mass_above_mesh G R beta Cb hn hR hb hscale hCb hball x t ht ht1

end
end CSSHilbert.NormalizedGraphMetric
