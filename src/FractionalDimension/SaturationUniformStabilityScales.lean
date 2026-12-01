import FractionalDimension.SaturationExcitedDimension

/-! Uniform large-size thresholds derived from the actual polynomial family,
before any perturbation or coupling is chosen. -/
namespace FractionalDimension.SaturationAllBetaInputs
open ActualParameterScales Filter
open scoped Topology
noncomputable section

theorem uniform_stability_size_conditions {C : StabilizerFamily} {beta : ℝ}
    {hlog : ∀ m, (C.code m).HasLogical} {L : ℕ → ℕ}
    (h : Consequences C beta hlog (fun m => (L m : ℝ)))
    (ds A eta0 : ℝ) (hds : 0 < ds) (hA : 0 ≤ A) (M : ℕ) :
    ∀ᶠ m in atTop,
      (C.code m).encodedQubits < C.n m ∧
      (M : ℝ) < ds*(L m : ℝ) ∧
      ∀ eta : ℝ, 0 ≤ eta → eta ≤ eta0 →
        A*(C.n m : ℝ)*eta*Real.exp (-(ds/2)*(L m : ℝ)) < 1/8 := by
  obtain ⟨an,Bn,ak,Bk,ad,Bd,han,hBn,hak,hBk,had,hBd,hbounds⟩ := h.six_bounds
  have ht : ∀ᶠ m in atTop, (M : ℝ) < ds*(L m : ℝ) := by
    have hlarge := (tendsto_atTop.1 h.length_tendsto ((M : ℝ)/ds+1))
    filter_upwards [hlarge] with m hm
    have hx := mul_le_mul_of_nonneg_left hm hds.le
    have he : ds*((M : ℝ)/ds+1) = M+ds := by field_simp
    rw [he] at hx
    linarith
  have hs := StabilityAsymptotics.uniform_exponential_smallness
    (fun m => (C.n m : ℝ)) (fun m => (L m : ℝ)) beta Bn (ds/2) A eta0 (1/8)
    (fun m => Nat.cast_nonneg _) (fun m => (hbounds m).2.1) h.length_tendsto
    (by positivity) hA (by norm_num)
  filter_upwards [eventually_encoded_lt_physical h, ht, hs] with m hk hm hs'
  exact ⟨hk, hm, hs'⟩

theorem uniform_splitting_decay {C : StabilizerFamily} {beta : ℝ}
    {hlog : ∀ m, (C.code m).HasLogical} {L : ℕ → ℕ}
    (h : Consequences C beta hlog (fun m => (L m : ℝ)))
    (A eta0 c : ℝ) (hc : 0 < c) :
    Tendsto (fun m => A*(C.n m : ℝ)*eta0*Real.exp (-c*(L m : ℝ)))
      atTop (nhds 0) := by
  have ht := (h.exponential_size_decay hc).const_mul (A*eta0)
  convert ht using 1
  · funext m; ring
  · simp only [mul_zero]

end
end FractionalDimension.SaturationAllBetaInputs
