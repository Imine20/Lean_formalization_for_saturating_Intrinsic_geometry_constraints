import FractionalDimension.SaturationAllBetaInputs
import FractionalDimension.StabilityAsymptotics

namespace FractionalDimension.SaturationAllBetaInputs
open ActualParameterScales GenericStabilizer GenericStabilizer.CheckGeneration
open scoped Classical
noncomputable section

theorem linear_distance_lower {C : StabilizerFamily} {beta : ℝ}
    {hlog : ∀ m, (C.code m).HasLogical} {L : ℕ → ℕ}
    (hb : 2 ≤ beta) (h : Consequences C beta hlog (fun m => (L m : ℝ))) :
    ∃ cd : ℝ, 0 < cd ∧ ∀ m, cd*(L m : ℝ) ≤ (distance C hlog m : ℝ) := by
  obtain ⟨an,Bn,ak,Bk,ad,Bd,han,hBn,hak,hBk,had,hBd,hbounds⟩ := h.six_bounds
  refine ⟨ad,had,?_⟩
  intro m
  have hL1 : (1 : ℝ) ≤ L m := by
    have hLpos : 0 < L m := by exact_mod_cast h.length_pos m
    exact_mod_cast hLpos
  have hp := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith : (1 : ℝ) ≤ beta-1)
  rw [Real.rpow_one] at hp
  exact (mul_le_mul_of_nonneg_left hp had.le).trans (hbounds m).2.2.2.2.1

/-- The cutoff is linear in the same length parameter, and simultaneously
guarantees genuine code correctability and quadratic generation. -/
theorem Inputs.exists_effective_scale {C : StabilizerFamily} {P : PresentationFamily C}
    {beta : ℝ} {L : ℕ → ℕ} {hlog : ∀ m, (C.code m).HasLogical}
    (hin : Inputs C P beta L) (hb : 2 ≤ beta)
    (hparams : Consequences C beta hlog (fun m => (L m : ℝ))) :
    ∃ A ds : ℝ, 0 < A ∧ 0 < ds ∧ ∀ m,
      HasQuadraticGeneration (P m).presentation A (ds*(L m : ℝ)) ∧
      ∀ S : Finset (Fin (C.n m)), (S.card : ℝ) < ds*(L m : ℝ) → (C.code m).Correctable S := by
  obtain ⟨A,c,hA,hc,hgen⟩ := hin.quadratic
  obtain ⟨cd,hcd,hd⟩ := linear_distance_lower hb hparams
  refine ⟨A,min c cd,hA,lt_min hc hcd,?_⟩
  intro m
  constructor
  · intro p hp hsmall
    exact hgen m p hp (hsmall.trans_le (mul_le_mul_of_nonneg_right (min_le_left c cd) (Nat.cast_nonneg _)))
  · intro S hS
    apply (C.code m).correctable_of_card_lt_distance (distance C hlog m)
      ((C.code m).ordinaryDistance_certified (hlog m)) S
    have hs : (S.card : ℝ) < (distance C hlog m : ℝ) :=
      hS.trans_le ((mul_le_mul_of_nonneg_right (min_le_right c cd) (Nat.cast_nonneg _)).trans (hd m))
    exact_mod_cast hs

end
end FractionalDimension.SaturationAllBetaInputs
