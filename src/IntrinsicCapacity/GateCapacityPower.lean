import IntrinsicCapacity.IntegerKuhnPieces
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The exact exponent conversion in the gate-dependent capacity bound. -/

namespace CSSHilbert.IntegerKuhnPartition

open CSSHilbert FractionalDimension CSSHilbert.OperatorSpread
open CSSHilbert.GateGeometricPullback CSSHilbert.LogicalCodeAction
open GenericStabilizer GenericStabilizer.CoherentPauliLift

noncomputable section

theorem capacity_power_conversion {n d p : ℕ} (β A R : ℝ)
    (hβ0 : 0 < β) (hβp : (p : ℝ) < β) (hA : 0 ≤ A) (hR : 0 < R)
    (hn : (n : ℝ) = R ^ β)
    (hd : (d : ℝ) ≤ A * (n : ℝ) / R ^ p) :
    (d : ℝ) ^ (β / (β - p)) ≤ A ^ (β / (β - p)) * (n : ℝ) := by
  have he : 0 < β / (β - p) := div_pos hβ0 (sub_pos.mpr hβp)
  have hbase : A * (n : ℝ) / R ^ p = A * R ^ (β - p) := by
    rw [hn, Real.rpow_sub hR, Real.rpow_natCast]
    ring
  calc
    (d : ℝ) ^ (β / (β - p)) ≤ (A * R ^ (β - p)) ^ (β / (β - p)) :=
      Real.rpow_le_rpow (Nat.cast_nonneg d) (hd.trans_eq hbase) he.le
    _ = A ^ (β / (β - p)) * (n : ℝ) := by
      rw [Real.mul_rpow hA (Real.rpow_nonneg hR.le _), ← Real.rpow_mul hR.le]
      have hx : (β - (p : ℝ)) * (β / (β - p)) = β := by
        field_simp
      rw [hx, ← hn]

/-- Uniform spread and one actual lattice map imply the manuscript exponent,
without an additional partition premise. -/
theorem gate_power_bound_of_map {n : ℕ} {C : BinaryStabilizer n}
    (L : GenericStabilizer.CoherentPauliLift C)
    (presentation : GeneratingPresentation C)
    (p : ℕ) (hp : 1 ≤ p) (β F R : ℝ)
    (hβ : (p : ℝ) < β) (hF : 0 ≤ F) (hR : 0 < R)
    (hn : (n : ℝ) = R ^ β)
    (φ : Fin n → GateGeometricPullback.Lattice p)
    (hedge : ∀ {x y}, presentation.graph.Adj x y →
      GateGeometricPullback.LatticeClose 1 (φ x) (φ y))
    (hfiber : ∀ y, ((GateGeometricPullback.fiber φ y).card : ℝ) ≤ F * n / R ^ p)
    (U : CodeGate L) (r : ℕ)
    (hspread : SpreadAtMost presentation.graph r U.val)
    (hgate : ¬ CliffordHierarchy L p U)
    (d : ℕ) (hd : C.DistanceAtLeast d) :
    (d : ℝ) ^ (β / (β - p)) ≤
      ((latticePieceBound p (2 ^ p * r) : ℝ) * F) ^ (β / (β - p)) * n := by
  have hβ0 : 0 < β := lt_of_le_of_lt (Nat.cast_nonneg p) hβ
  have hb : ∀ j < p, 2 ^ j * r ≤ 2 ^ p * r := by
    intro j hj
    exact Nat.mul_le_mul_right r (Nat.pow_le_pow_right (by norm_num) hj.le)
  have hd' := gate_distance_bound_of_map L presentation p hp φ hedge
    (F * n / R ^ p) hfiber (2 ^ p * r) U r hspread hb hgate d hd
  apply capacity_power_conversion β ((latticePieceBound p (2 ^ p * r) : ℝ) * F)
    R hβ0 hβ (mul_nonneg (Nat.cast_nonneg _) hF) hR hn
  calc
    (d : ℝ) ≤ (latticePieceBound p (2 ^ p * r) : ℝ) * (F * n / R ^ p) := hd'
    _ = ((latticePieceBound p (2 ^ p * r) : ℝ) * F) * n / R ^ p := by ring

end
end CSSHilbert.IntegerKuhnPartition
