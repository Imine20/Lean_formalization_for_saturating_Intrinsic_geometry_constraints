import FractionalDimension.ActualParameterScales

/-!
# Explicit saturation of the intrinsic distance ceiling

The four separate size and distance scale bounds imply
`d ^ (beta / (beta - 1)) = Theta(n)`.  The distance in the family-level
corollaries is the actual attained ordinary mixed-Pauli minimum from
`ActualParameterScales`.  All constants are chosen before the family index.
Only `1 < beta` is needed for this scalar consequence.
-/

open Filter

namespace FractionalDimension.DistanceSaturation

/-- Raising the distance scale to the capacity exponent gives the size scale. -/
theorem distance_scale_power (beta L : ℝ) (hbeta : 1 < beta) (hL : 0 < L) :
    (L ^ (beta - 1)) ^ (beta / (beta - 1)) = L ^ beta := by
  rw [← Real.rpow_mul hL.le]
  congr 1
  field_simp [sub_ne_zero.mpr (ne_of_gt hbeta)]

/-- The same power identity with a nonnegative distance coefficient. -/
theorem scaled_distance_power (beta L a : ℝ)
    (hbeta : 1 < beta) (hL : 0 < L) (ha : 0 ≤ a) :
    (a * L ^ (beta - 1)) ^ (beta / (beta - 1)) =
      a ^ (beta / (beta - 1)) * L ^ beta := by
  rw [Real.mul_rpow ha (Real.rpow_nonneg hL.le _),
    distance_scale_power beta L hbeta hL]

/-- Separate two-sided size and distance estimates imply explicit positive
coefficients for saturation of the distance ceiling.  No saturation statement
is an input. -/
theorem bounds_of_size_distance_bounds
    (beta L n d an Bn ad Bd : ℝ)
    (hbeta : 1 < beta) (hL : 0 < L)
    (han : 0 < an) (hBn : 0 < Bn) (had : 0 < ad) (hBd : 0 < Bd)
    (hnLower : an * L ^ beta ≤ n) (hnUpper : n ≤ Bn * L ^ beta)
    (hdLower : ad * L ^ (beta - 1) ≤ d)
    (hdUpper : d ≤ Bd * L ^ (beta - 1)) :
    (ad ^ (beta / (beta - 1)) / Bn) * n ≤ d ^ (beta / (beta - 1)) ∧
      d ^ (beta / (beta - 1)) ≤ (Bd ^ (beta / (beta - 1)) / an) * n := by
  have hbeta_pos : 0 < beta := lt_trans zero_lt_one hbeta
  have hp : 0 < beta / (beta - 1) := div_pos hbeta_pos (sub_pos.mpr hbeta)
  have hdpos : 0 < d :=
    (show 0 < ad * L ^ (beta - 1) by positivity).trans_le hdLower
  have hlow : ad ^ (beta / (beta - 1)) * L ^ beta ≤
      d ^ (beta / (beta - 1)) := by
    rw [← scaled_distance_power beta L ad hbeta hL had.le]
    exact Real.rpow_le_rpow (by positivity) hdLower hp.le
  have hupp : d ^ (beta / (beta - 1)) ≤
      Bd ^ (beta / (beta - 1)) * L ^ beta := by
    rw [← scaled_distance_power beta L Bd hbeta hL hBd.le]
    exact Real.rpow_le_rpow hdpos.le hdUpper hp.le
  constructor
  · calc
      (ad ^ (beta / (beta - 1)) / Bn) * n ≤
          (ad ^ (beta / (beta - 1)) / Bn) * (Bn * L ^ beta) :=
        mul_le_mul_of_nonneg_left hnUpper (by positivity)
      _ = ad ^ (beta / (beta - 1)) * L ^ beta := by field_simp [ne_of_gt hBn]
      _ ≤ d ^ (beta / (beta - 1)) := hlow
  · calc
      d ^ (beta / (beta - 1)) ≤ Bd ^ (beta / (beta - 1)) * L ^ beta := hupp
      _ = (Bd ^ (beta / (beta - 1)) / an) * (an * L ^ beta) := by
        field_simp [ne_of_gt han]
      _ ≤ (Bd ^ (beta / (beta - 1)) / an) * n :=
        mul_le_mul_of_nonneg_left hnLower (by positivity)

end FractionalDimension.DistanceSaturation

namespace FractionalDimension.ActualParameterScales

/-- The constructed family's actual ordinary distance saturates the distance
ceiling, with positive bounds valid at every family index. -/
theorem Consequences.distance_saturation
    {C : StabilizerFamily} {beta : ℝ}
    {h : ∀ m, (C.code m).HasLogical} {L : ℕ → ℝ}
    (result : Consequences C beta h L) (hbeta : 1 < beta) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ m,
      A * (C.n m : ℝ) ≤ (distance C h m : ℝ) ^ (beta / (beta - 1)) ∧
      (distance C h m : ℝ) ^ (beta / (beta - 1)) ≤ B * (C.n m : ℝ) := by
  obtain ⟨an, Bn, ak, Bk, ad, Bd, han, hBn, _hak, _hBk, had, hBd, hall⟩ :=
    result.six_bounds
  refine ⟨ad ^ (beta / (beta - 1)) / Bn,
    Bd ^ (beta / (beta - 1)) / an, by positivity, by positivity, ?_⟩
  intro m
  exact DistanceSaturation.bounds_of_size_distance_bounds
    beta (L m) (C.n m) (distance C h m) an Bn ad Bd
    hbeta (result.length_pos m) han hBn had hBd
    (hall m).1 (hall m).2.1 (hall m).2.2.2.2.1 (hall m).2.2.2.2.2

/-- The explicit second saturation relation in the main theorem, expressed
using Mathlib's asymptotic Theta on the same actual ordinary distance. -/
theorem Consequences.distance_saturation_theta
    {C : StabilizerFamily} {beta : ℝ}
    {h : ∀ m, (C.code m).HasLogical} {L : ℕ → ℝ}
    (result : Consequences C beta h L) (hbeta : 1 < beta) :
    Asymptotics.IsTheta atTop
      (fun m => (distance C h m : ℝ) ^ (beta / (beta - 1)))
      (fun m => (C.n m : ℝ)) := by
  obtain ⟨A, B, hA, _hB, hbound⟩ := result.distance_saturation hbeta
  exact theta_of_positive_bounds _ _ A B hA
    (fun m => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (fun m => Nat.cast_nonneg _)
    (fun m => (hbound m).1) (fun m => (hbound m).2)

end FractionalDimension.ActualParameterScales
