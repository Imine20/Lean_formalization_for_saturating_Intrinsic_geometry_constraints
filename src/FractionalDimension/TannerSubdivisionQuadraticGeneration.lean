import FractionalDimension.SubdivisionQuadraticCSSGeneration
import FractionalDimension.TannerSubdivisionDistance
import FractionalDimension.ActualLocalizedPhysicalScale

/-!
# Uniform quadratic generation for the same constructed local rows and recipe

All geometric and algebraic inputs to the physical filling theorem are proved
from the chosen local-row witness. The constants depend only on its fixed local
length, before the group, subdivision layer and stabilizer are chosen.
-/

set_option backward.isDefEq.respectTransparency false

namespace FractionalDimension.KPLocalRows
open Subdivision TannerSubdivision TannerSeed SquareGridCleaning
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {CA CB : Submodule F2 (Fin n → F2)}
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

/-- Fixed quadratic coefficient for the full native star list. -/
def subdivisionGenerationConstant (n : ℕ) : ℕ := 4 * n ^ 4

/-- A sufficient linear cutoff factor, fixed independently of every layer. -/
def subdivisionGenerationCutoffFactor (n : ℕ) : ℕ := 8 + 4 * n ^ 4

section
variable (W : LocalRows CA CB) (a b : Fin n → G) (invI invJ : Fin n ≃ Fin n)
local notation "C" => W.squares a b invI invJ

/-- Every small stabilizer of this actual code is a sum of at most a fixed
quadratic number of entries from its unchanged full star-completed list. -/
theorem LocalRows.subdivided_quadratic_generation (L : ℕ) (hodd : L % 2 = 1)
    {V : Type*} (center : XSite C L ⊕ ZSite C L → V)
    (p : Pauli (Fintype.card (QSite C L)))
    (hp : p ∈ (subdividedCode a b invI invJ W.u W.v W.r W.z
      W.orthogonal_A W.orthogonal_B L hodd).stabilizer)
    (hsmall : subdivisionGenerationCutoffFactor n * pauliWeight p < L) :
    let P := FiniteCSS.namedStarPresentation (HXsub C L) (HZsub C L)
      (exact_physical_matrices_commute a b invI invJ W.u W.v W.r W.z
        W.orthogonal_A W.orthogonal_B L hodd) center
    ∃ T : Finset (Fin P.generatorCount),
      T.card ≤ subdivisionGenerationConstant n * pauliWeight p ^ 2 ∧
      p = ∑ j ∈ T, P.generator j := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, L = 2 * m + 1 := ⟨L / 2, by omega⟩
  have horth : ∀ x z, (∑ q : Face G (Fin n) (Fin n), (C).HX x q * (C).HZ z q) = 0 :=
    seed_entries_orthogonal a b invI invJ W.u W.v W.r W.z W.orthogonal_A W.orthogonal_B
  have hc := exactSquares_faceEdgeCovered a b invI invJ W.u W.v W.r W.z
    W.orthogonal_A W.orthogonal_B W.u_full W.v_full W.r_full W.z_full
  have h8 : 8 * pauliWeight p < 2 * m + 1 :=
    (Nat.mul_le_mul_right (pauliWeight p)
      (by unfold subdivisionGenerationCutoffFactor; omega :
        8 ≤ subdivisionGenerationCutoffFactor n)).trans_lt hsmall
  have hres : (1 + 2 * (2 * n ^ 4)) * pauliWeight p < 2 * m + 1 :=
    (Nat.mul_le_mul_right (pauliWeight p)
      (by unfold subdivisionGenerationCutoffFactor; omega :
        1 + 2 * (2 * n ^ 4) ≤ subdivisionGenerationCutoffFactor n)).trans_lt hsmall
  have h := exists_small_star_check_set C m (2 * n ^ 4) horth
    (exactSquares_unique_path a b invI invJ W.u W.v W.r W.z W.orthogonal_A W.orthogonal_B)
    (fun x => (W.xLink_connected a b invI invJ x).preconnected)
    (fun z => (W.zLink_connected a b invI invJ z).preconnected)
    hc.1 hc.2
    (fun x => by simpa only [← Nat.card_eq_fintype_card] using W.xCone_faces_card_le a b invI invJ x)
    (fun z => by simpa only [← Nat.card_eq_fintype_card] using W.zCone_faces_card_le a b invI invJ z)
    (xEntry_degree_lower a b invI invJ W.u W.v W.r W.z W.u_full W.v_full W.r_full W.z_full)
    (zEntry_degree_lower a b invI invJ W.u W.v W.r W.z W.u_full W.v_full W.r_full W.z_full)
    center p hp (by omega) hres
  simpa only [subdivisionGenerationConstant, ← Nat.mul_assoc, show 2 * 2 = 4 from rfl] using h

end
end
end FractionalDimension.KPLocalRows

namespace FractionalDimension.NativeQuadraticGeneration
open GammaConstructionData CarrierGeometry CarrierRouter KPConstructionRows
open TannerPhysicalPlacement ActualParameterScales KPLocalRows
open scoped BigOperators Classical
noncomputable section

section FixedRecipe
variable {beta : ℝ} (hb : 2 < beta) (R : Recipe beta) (D : ℕ) (W : Witness D)
  (a b : (m : ℕ) → Fin (1024 * D) → IntegralSheet R.ell (R.S m))
  (invI invJ : Fin (1024 * D) ≃ Fin (1024 * D))
local notation "C0" => ConcreteFamily.actualFamily R.S R.ell a b invI invJ
  W.rows.u W.rows.v W.rows.r W.rows.z W.rows.orthogonal_A W.rows.orthogonal_B
local notation "P0" => ActualLocalizedPhysicalScale.nativePresentation hb R D W a b invI invJ

/-- The same already selected recipe and raw native list satisfy soundness
uniformly at every layer; no replacement family or presentation is selected. -/
theorem native_recipe_quadratic_generation (m : ℕ) (p : Pauli ((C0).n m))
    (hp : p ∈ ((C0).code m).stabilizer)
    (hsmall : subdivisionGenerationCutoffFactor (1024 * D) * pauliWeight p < (R.S m).length) :
    ∃ T : Finset (Fin (P0 m).presentation.generatorCount),
      T.card ≤ subdivisionGenerationConstant (1024 * D) * pauliWeight p ^ 2 ∧
      p = ∑ j ∈ T, (P0 m).presentation.generator j := by
  classical
  have h := W.rows.subdivided_quadratic_generation (a m) (b m) invI invJ
    (R.S m).length (SubdivisionStarGraph.length_mod_two (R.S m))
    (physicalCheckCenter (R.S m) R.ell (a m) (b m) (W.rows.squares (a m) (b m) invI invJ))
    p hp hsmall
  simpa only [ActualLocalizedPhysicalScale.nativePresentation,
    ConcreteFamily.specifiedPresentation, ConcreteFamily.actualStarPresentation,
    SubdivisionStarGraph.starPresentation, KPLocalRows.LocalRows.squares] using h

end FixedRecipe
end
end FractionalDimension.NativeQuadraticGeneration
