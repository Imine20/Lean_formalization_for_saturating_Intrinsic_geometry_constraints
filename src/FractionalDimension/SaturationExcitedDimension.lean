import FractionalDimension.SaturationEffectiveScale

/-! The same polynomial parameter bounds ensure a genuine first excited
eigenvalue beyond the low 2^k band for every sufficiently large family member. -/
namespace FractionalDimension.SaturationAllBetaInputs
open ActualParameterScales Filter
open scoped Topology
noncomputable section

theorem eventually_encoded_lt_physical {C : StabilizerFamily} {beta : ℝ}
    {hlog : ∀ m, (C.code m).HasLogical} {L : ℕ → ℝ}
    (h : Consequences C beta hlog L) :
    ∀ᶠ m in atTop, (C.code m).encodedQubits < C.n m := by
  obtain ⟨an,Bn,ak,Bk,ad,Bd,han,hBn,hak,hBk,had,hBd,hbounds⟩ := h.six_bounds
  have hevent : ∀ᶠ m in atTop, max 1 (Bk/an+1) < L m :=
    (tendsto_atTop.1 h.length_tendsto (max 1 (Bk/an+1)+1)).mono (fun m hm => by linarith)
  filter_upwards [hevent] with m hm
  have hL1 : 1 < L m := (le_max_left _ _).trans_lt hm
  have hLq : Bk/an+1 < L m := (le_max_right _ _).trans_lt hm
  have hL0 := h.length_pos m
  have hratio : Bk/an < (L m)^2 := by nlinarith
  have hfactor : Bk < an*(L m)^2 := by
    have hh := (div_lt_iff₀ han).mp hratio
    nlinarith
  have hp : 0 < (L m)^(beta-2) := Real.rpow_pos_of_pos hL0 _
  have hexp : (L m)^beta = (L m)^(beta-2)*(L m)^2 := by
    rw [← Real.rpow_natCast,← Real.rpow_add hL0]
    congr 1
    norm_num
  have hk := (hbounds m).2.2.2.1
  have hn := (hbounds m).1
  have hmul := mul_lt_mul_of_pos_right hfactor hp
  rw [hexp] at hn
  have hlt : ((C.code m).encodedQubits : ℝ) < (C.n m : ℝ) := by
    nlinarith [hmul]
  exact_mod_cast hlt

theorem eventually_band_dimension_strict {C : StabilizerFamily} {beta : ℝ}
    {hlog : ∀ m, (C.code m).HasLogical} {L : ℕ → ℝ}
    (h : Consequences C beta hlog L) :
    ∀ᶠ m in atTop, 2^(C.code m).encodedQubits < (2 : ℕ)^(C.n m) := by
  filter_upwards [eventually_encoded_lt_physical h] with m hm
  exact Nat.pow_lt_pow_right (by norm_num) hm

end
end FractionalDimension.SaturationAllBetaInputs
