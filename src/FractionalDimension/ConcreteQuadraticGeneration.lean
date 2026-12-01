import FractionalDimension.TannerSubdivisionQuadraticGeneration
import FractionalDimension.ToricQuadraticGeneration
import GenericStabilizer.CheckGenerationLocal

/-! The proved local-generation machinery applies to the original native
lists in both the fractional and two-dimensional constructions. -/
namespace FractionalDimension.NativeQuadraticGeneration
open GammaConstructionData CarrierGeometry CarrierRouter KPConstructionRows
open TannerPhysicalPlacement ActualParameterScales KPLocalRows
open GenericStabilizer.CheckGeneration
open scoped BigOperators Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

section FixedRecipe
variable {beta : ℝ} (hb : 2 < beta) (R : Recipe beta) (D : ℕ) (W : Witness D)
  (a b : (m : ℕ) → Fin (1024 * D) → IntegralSheet R.ell (R.S m))
  (invI invJ : Fin (1024 * D) ≃ Fin (1024 * D))
local notation "C0" => ConcreteFamily.actualFamily R.S R.ell a b invI invJ
  W.rows.u W.rows.v W.rows.r W.rows.z W.rows.orthogonal_A W.rows.orthogonal_B
local notation "P0" => ActualLocalizedPhysicalScale.nativePresentation hb R D W a b invI invJ

theorem native_recipe_has_quadratic_generation (m : ℕ) :
    HasQuadraticGeneration (P0 m).presentation
      (subdivisionGenerationConstant (1024 * D) : ℝ)
      (((R.S m).length : ℝ) / subdivisionGenerationCutoffFactor (1024 * D)) := by
  apply quadraticGeneration_of_nat_bound
  · unfold subdivisionGenerationCutoffFactor
    omega
  · exact native_recipe_quadratic_generation hb R D W a b invI invJ m

end FixedRecipe
end
end FractionalDimension.NativeQuadraticGeneration

namespace FractionalDimension.ToricQuadraticGeneration
open ToricEndpointCode
open GenericStabilizer.CheckGeneration
open scoped BigOperators Classical
noncomputable section

theorem full_has_quadratic_generation (L : ℕ) [Fact (2 ≤ L)] :
    HasQuadraticGeneration (fullPresentation L) 2 (L : ℝ) := by
  have h := quadraticGeneration_of_nat_bound (fullPresentation L) 2 1 L
    (by omega) (fun p hp hsmall => exists_small_full_check_set L p hp (by simpa using hsmall))
  simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using h

theorem family_has_quadratic_generation (m : ℕ) :
    HasQuadraticGeneration (fullPresentation (sideLength m)) 2 (sideLength m : ℝ) :=
  full_has_quadratic_generation (sideLength m)

end
end FractionalDimension.ToricQuadraticGeneration
