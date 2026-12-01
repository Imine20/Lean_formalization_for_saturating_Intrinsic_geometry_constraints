import FractionalDimension.SaturationAllBeta
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Scalar asymptotics used by stability. These results do not assert
perturbation stability: they derive logarithmic scale separation and
decay of n exp(-c L) from the actual family's proved polynomial size bound. -/
set_option backward.isDefEq.respectTransparency false

namespace FractionalDimension.StabilityAsymptotics
open Filter
open scoped Topology

theorem polynomial_exponential_decay (n L : ℕ → ℝ) (beta B c : ℝ)
    (hn : ∀ m, 0 ≤ n m) (hbound : ∀ m, n m ≤ B * (L m)^beta)
    (hL : Tendsto L atTop atTop) (hc : 0 < c) :
    Tendsto (fun m => n m * Real.exp (-c * L m)) atTop (nhds 0) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero beta c hc).comp hL
  have hu : Tendsto (fun m => B * (L m)^beta * Real.exp (-c * L m)) atTop (nhds 0) := by
    simpa only [Function.comp_def, mul_zero, mul_assoc] using ht.const_mul B
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun m => mul_nonneg (hn m) (Real.exp_pos _).le)
    (fun m => mul_le_mul_of_nonneg_right (hbound m) (Real.exp_pos _).le)

theorem polynomial_log_div_scale (n L : ℕ → ℝ) (beta B : ℝ)
    (hn : ∀ m, 1 ≤ n m) (hLpos : ∀ m, 0 < L m) (hB : 0 < B)
    (hbound : ∀ m, n m ≤ B * (L m)^beta) (hL : Tendsto L atTop atTop) :
    Tendsto (fun m => Real.log (n m) / L m) atTop (nhds 0) := by
  have hlog : Tendsto (fun m => Real.log (L m) / L m) atTop (nhds 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hL
  have hconst : Tendsto (fun m => Real.log B / L m) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hL
  have hu : Tendsto (fun m => (Real.log B + beta * Real.log (L m)) / L m)
      atTop (nhds 0) := by
    simpa only [add_div, mul_div_assoc, mul_zero, add_zero] using hconst.add (hlog.const_mul beta)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
  · intro m
    exact div_nonneg (Real.log_nonneg (hn m)) (hLpos m).le
  · intro m
    apply div_le_div_of_nonneg_right _ (hLpos m).le
    have hpow := Real.rpow_pos_of_pos (hLpos m) beta
    have hh := (Real.log_le_log_iff (by linarith [hn m]) (mul_pos hB hpow)).mpr (hbound m)
    simpa only [Real.log_mul (ne_of_gt hB) (ne_of_gt hpow), Real.log_rpow (hLpos m)] using hh

theorem uniform_exponential_smallness (n L : ℕ → ℝ) (beta B c C eta0 eps : ℝ)
    (hn : ∀ m, 0 ≤ n m) (hbound : ∀ m, n m ≤ B * (L m)^beta)
    (hL : Tendsto L atTop atTop) (hc : 0 < c)
    (hC : 0 ≤ C) (heps : 0 < eps) :
    ∀ᶠ m in atTop, ∀ eta : ℝ, 0 ≤ eta → eta ≤ eta0 →
      C * n m * eta * Real.exp (-c * L m) < eps := by
  have ht : Tendsto (fun m => C * n m * eta0 * Real.exp (-c * L m))
      atTop (nhds 0) := by
    have hh := (polynomial_exponential_decay n L beta B c hn hbound hL hc).const_mul (C*eta0)
    convert hh using 1
    · funext m; ring
    · simp only [mul_zero]
  have he := (tendsto_order.mp ht).2 eps heps
  filter_upwards [he] with m hm
  intro eta _ heta
  apply lt_of_le_of_lt _ hm
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left heta (mul_nonneg hC (hn m))) (Real.exp_pos _).le

end FractionalDimension.StabilityAsymptotics

namespace FractionalDimension.ActualParameterScales
open Filter
open scoped Topology

theorem Consequences.exponential_size_decay {C : StabilizerFamily} {beta : ℝ}
    {hlog : ∀ m, (C.code m).HasLogical} {L : ℕ → ℝ}
    (h : Consequences C beta hlog L) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun m => (C.n m : ℝ) * Real.exp (-c * L m)) atTop (nhds 0) := by
  obtain ⟨an, Bn, ak, Bk, ad, Bd, han, hBn, hak, hBk, had, hBd, hall⟩ := h.six_bounds
  exact StabilityAsymptotics.polynomial_exponential_decay _ L beta Bn c
    (fun m => Nat.cast_nonneg _) (fun m => (hall m).2.1) h.length_tendsto hc

theorem Consequences.log_size_div_length {C : StabilizerFamily} {beta : ℝ}
    {hlog : ∀ m, (C.code m).HasLogical} {L : ℕ → ℝ}
    (h : Consequences C beta hlog L) :
    Tendsto (fun m => Real.log (C.n m : ℝ) / L m) atTop (nhds 0) := by
  obtain ⟨an, Bn, ak, Bk, ad, Bd, han, hBn, hak, hBk, had, hBd, hall⟩ := h.six_bounds
  apply StabilityAsymptotics.polynomial_log_div_scale _ L beta Bn _ h.length_pos hBn
    (fun m => (hall m).2.1) h.length_tendsto
  intro m
  exact_mod_cast SameFamilyFullLDPC.qubits_pos_of_hasLogical (C.code m) (hlog m)

end FractionalDimension.ActualParameterScales
