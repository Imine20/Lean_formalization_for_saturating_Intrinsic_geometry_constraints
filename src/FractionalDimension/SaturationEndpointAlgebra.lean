import FractionalDimension.DistanceSaturation

/-!
# Parameter saturation algebra including the two-dimensional endpoint

The scalar proof needs only a positive distance exponent, hence `1 < beta`.
The original strict-dimensional construction interfaces remain unchanged.
This assembly accepts proved separate size, encoded-dimension and actual
ordinary-distance estimates and derives both saturation relations.
-/

open Filter

namespace FractionalDimension.SaturationEndpointAlgebra

/-- The six parameter inequalities imply precisely the two saturation
coefficients displayed here. The positivity of n, k, d is derived. -/
theorem saturation_from_six_parameter_bounds
    (beta L n k d an Bn ak Bk ad Bd : ℝ)
    (hbeta : 1 < beta) (hL : 0 < L)
    (han : 0 < an) (hBn : 0 < Bn) (hak : 0 < ak)
    (hBk : 0 < Bk) (had : 0 < ad) (hBd : 0 < Bd)
    (hnLower : an*L^beta ≤ n) (hnUpper : n ≤ Bn*L^beta)
    (hkLower : ak*L^(beta-2) ≤ k) (hkUpper : k ≤ Bk*L^(beta-2))
    (hdLower : ad*L^(beta-1) ≤ d) (hdUpper : d ≤ Bd*L^(beta-1)) :
    (ak*ad^(2/(beta-1))/Bn)*n ≤ k*d^(2/(beta-1)) ∧
      k*d^(2/(beta-1)) ≤ (Bk*Bd^(2/(beta-1))/an)*n := by
  have hb1 : 1 < beta := hbeta
  have hp : 0 < 2/(beta-1) := div_pos (by norm_num) (by linarith)
  have hkpos : 0 < k := (show 0 < ak*L^(beta-2) by positivity).trans_le hkLower
  have hdpos : 0 < d := (show 0 < ad*L^(beta-1) by positivity).trans_le hdLower
  have hdlow : (ad*L^(beta-1))^(2/(beta-1)) ≤ d^(2/(beta-1)) :=
    Real.rpow_le_rpow (by positivity) hdLower hp.le
  have hdup : d^(2/(beta-1)) ≤ (Bd*L^(beta-1))^(2/(beta-1)) :=
    Real.rpow_le_rpow hdpos.le hdUpper hp.le
  have hprodLower : (ak*ad^(2/(beta-1)))*L^beta ≤ k*d^(2/(beta-1)) := by
    rw [← SaturationScales.scaled_product_identity beta L ak ad hb1 hL had.le]
    exact mul_le_mul hkLower hdlow (by positivity) hkpos.le
  have hprodUpper : k*d^(2/(beta-1)) ≤ (Bk*Bd^(2/(beta-1)))*L^beta := by
    rw [← SaturationScales.scaled_product_identity beta L Bk Bd hb1 hL hBd.le]
    exact mul_le_mul hkUpper hdup (Real.rpow_nonneg hdpos.le _) (by positivity)
  constructor
  · calc
      (ak*ad^(2/(beta-1))/Bn)*n ≤
          (ak*ad^(2/(beta-1))/Bn)*(Bn*L^beta) :=
        mul_le_mul_of_nonneg_left hnUpper (by positivity)
      _ = (ak*ad^(2/(beta-1)))*L^beta := by field_simp [ne_of_gt hBn]
      _ ≤ k*d^(2/(beta-1)) := hprodLower
  · calc
      k*d^(2/(beta-1)) ≤ (Bk*Bd^(2/(beta-1)))*L^beta := hprodUpper
      _ = (Bk*Bd^(2/(beta-1))/an)*(an*L^beta) := by field_simp [ne_of_gt han]
      _ ≤ (Bk*Bd^(2/(beta-1))/an)*n :=
        mul_le_mul_of_nonneg_left hnLower (by positivity)

end FractionalDimension.SaturationEndpointAlgebra

namespace FractionalDimension.ActualParameterScales

/-- Scalar assembly of actual minima; used after all six bounds are proved. -/
theorem consequences_of_six_bounds_beta_gt_one (C : StabilizerFamily) (beta : ℝ)
    (h : ∀ m, (C.code m).HasLogical) (L : ℕ → ℝ) (hb : 1 < beta)
    (hL : ∀ m, 0 < L m) (hLt : Tendsto L atTop atTop) (hbounds : SixBounds C beta h L) :
    Consequences C beta h L := by
  obtain ⟨an,Bn,ak,Bk,ad,Bd,han,hBn,hak,hBk,had,hBd,hall⟩ := hbounds
  have hs (m : ℕ) := SaturationEndpointAlgebra.saturation_from_six_parameter_bounds beta (L m)
    (C.n m) ((C.code m).encodedQubits) (distance C h m) an Bn ak Bk ad Bd
    hb (hL m) han hBn hak hBk had hBd (hall m).1 (hall m).2.1
    (hall m).2.2.1 (hall m).2.2.2.1 (hall m).2.2.2.2.1 (hall m).2.2.2.2.2
  refine ⟨hL,hLt,⟨an,Bn,ak,Bk,ad,Bd,han,hBn,hak,hBk,had,hBd,hall⟩,
    fun m => (C.code m).ordinaryDistance_attained (h m),
    fun m => (C.code m).ordinaryDistance_pos (h m),?_,?_,?_,?_,?_⟩
  · exact theta_of_positive_bounds _ _ an Bn han (fun m => Nat.cast_nonneg _)
      (fun m => Real.rpow_nonneg (hL m).le _) (fun m => (hall m).1) (fun m => (hall m).2.1)
  · exact theta_of_positive_bounds _ _ ak Bk hak (fun m => Nat.cast_nonneg _)
      (fun m => Real.rpow_nonneg (hL m).le _) (fun m => (hall m).2.2.1) (fun m => (hall m).2.2.2.1)
  · exact theta_of_positive_bounds _ _ ad Bd had (fun m => Nat.cast_nonneg _)
      (fun m => Real.rpow_nonneg (hL m).le _) (fun m => (hall m).2.2.2.2.1)
      (fun m => (hall m).2.2.2.2.2)
  · exact ⟨ak*ad^(2/(beta-1))/Bn,Bk*Bd^(2/(beta-1))/an,by positivity,by positivity,hs⟩
  · exact theta_of_positive_bounds _ _ (ak*ad^(2/(beta-1))/Bn) (Bk*Bd^(2/(beta-1))/an)
      (by positivity) (fun m => mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (fun m => Nat.cast_nonneg _) (fun m => (hs m).1) (fun m => (hs m).2)

end FractionalDimension.ActualParameterScales
