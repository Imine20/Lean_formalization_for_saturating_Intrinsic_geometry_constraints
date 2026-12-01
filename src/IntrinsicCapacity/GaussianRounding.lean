import IntrinsicCapacity.GateGeometricPullback
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Rounding an actual field with bounded Gaussian occupation

The field, floors, cell centers, Gaussian kernel, and occupation function here
are genuine functions.  This module proves the deterministic last step of the
quantified-map construction.  It does not assert that a field with bounded
occupation exists; the probabilistic existence argument remains separate.
-/

namespace CSSHilbert.GaussianRounding

open CSSHilbert.GateGeometricPullback
open scoped BigOperators

noncomputable section
variable {n p : ℕ}

abbrev Target (p : ℕ) := Fin p → ℝ

/-- Coordinatewise rounding at the actual positive scale. -/
def roundedMap (ε : ℝ) (F : Fin n → Target p) : Fin n → Lattice p :=
  fun x i => ⌊F x i / ε⌋

def cellCenter (ε : ℝ) (z : Lattice p) : Target p :=
  fun i => ε * ((z i : ℝ) + 1 / 2)

/-- Rounding never creates an edge jump larger than one. -/
theorem floor_close {ε a b : ℝ} (hε : 0 < ε) (hab : |a - b| ≤ ε) :
    |⌊a / ε⌋ - ⌊b / ε⌋| ≤ (1 : ℤ) := by
  have hab' := (abs_le.mp hab).2
  have hba' := (abs_le.mp hab).1
  have habdiv : a / ε ≤ b / ε + 1 := by
    apply (div_le_iff₀ hε).mpr
    rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hε), one_mul]
    linarith
  have hbadiv : b / ε ≤ a / ε + 1 := by
    apply (div_le_iff₀ hε).mpr
    rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hε), one_mul]
    linarith
  have h₁ := Int.floor_le_floor habdiv
  have h₂ := Int.floor_le_floor hbadiv
  rw [Int.floor_add_one] at h₁ h₂
  rw [abs_le]
  constructor <;> omega

theorem roundedMap_edge_lipschitz (G : SimpleGraph (Fin n))
    (ε : ℝ) (hε : 0 < ε) (F : Fin n → Target p)
    (hF : ∀ {x y}, G.Adj x y → ∀ i, |F x i - F y i| ≤ ε) :
    ∀ {x y}, G.Adj x y → LatticeClose 1 (roundedMap ε F x) (roundedMap ε F y) := by
  intro x y hxy i
  exact floor_close hε (hF hxy i)

/-- Each coordinate is within half a cell width of the cell center. -/
theorem cell_coordinate_bound {ε a : ℝ} (hε : 0 < ε) {z : ℤ}
    (hz : ⌊a / ε⌋ = z) : |a - ε * ((z : ℝ) + 1 / 2)| ≤ ε / 2 := by
  have hlo := Int.floor_le (a / ε)
  have hhi := Int.lt_floor_add_one (a / ε)
  rw [hz] at hlo hhi
  have hlo' := (le_div_iff₀ hε).mp hlo
  have hhi' := (div_lt_iff₀ hε).mp hhi
  rw [abs_le]
  constructor <;> nlinarith

theorem rounded_cell_coordinate_bound (ε : ℝ) (hε : 0 < ε)
    (F : Fin n → Target p) (x : Fin n) (i : Fin p) :
    |F x i - cellCenter ε (roundedMap ε F x) i| ≤ ε / 2 :=
  cell_coordinate_bound hε rfl

/-- A nonempty cell center lies in the fixed cube used for occupation control. -/
theorem cellCenter_range {ε B : ℝ} (hε : 0 < ε) (hεB : ε ≤ B)
    (F : Fin n → Target p) (hF : ∀ x i, |F x i| ≤ B)
    (x : Fin n) (i : Fin p) :
    |cellCenter ε (roundedMap ε F x) i| ≤ 2 * B := by
  have hd := rounded_cell_coordinate_bound ε hε F x i
  have htri : |cellCenter ε (roundedMap ε F x) i| ≤
      |F x i| + |F x i - cellCenter ε (roundedMap ε F x) i| := by
    calc
      |cellCenter ε (roundedMap ε F x) i| =
          |F x i - (F x i - cellCenter ε (roundedMap ε F x) i)| := by congr 1 <;> ring
      _ ≤ |F x i| + |F x i - cellCenter ε (roundedMap ε F x) i| := abs_sub _ _
  linarith [hF x i]

/-- Squared Euclidean distance, without selecting a normed-space presentation. -/
def squaredDistance (a y : Target p) : ℝ := ∑ i, (a i - y i) ^ 2

theorem squaredDistance_nonneg (a y : Target p) : 0 ≤ squaredDistance a y :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

/-- Gaussian covariance `ε² I`, expressed with its actual finite-dimensional density. -/
def gaussianKernel (ε : ℝ) (a y : Target p) : ℝ :=
  Real.exp (-squaredDistance a y / (2 * ε ^ 2)) /
    (Real.sqrt (2 * Real.pi) * ε) ^ p

def gaussianOccupation (ε : ℝ) (F : Fin n → Target p) (y : Target p) : ℝ :=
  (∑ x, gaussianKernel ε (F x) y) / (n : ℝ)

def cellGaussianLower (p : ℕ) (ε : ℝ) : ℝ :=
  Real.exp (-(p : ℝ) / 8) / (Real.sqrt (2 * Real.pi) * ε) ^ p

theorem gaussian_denominator_pos (ε : ℝ) (hε : 0 < ε) :
    0 < (Real.sqrt (2 * Real.pi) * ε) ^ p := by
  apply pow_pos
  apply mul_pos _ hε
  exact Real.sqrt_pos.2 (mul_pos (by norm_num) Real.pi_pos)

theorem gaussianKernel_pos (ε : ℝ) (hε : 0 < ε) (a y : Target p) :
    0 < gaussianKernel ε a y :=
  div_pos (Real.exp_pos _) (gaussian_denominator_pos ε hε)

theorem cellGaussianLower_pos (p : ℕ) (ε : ℝ) (hε : 0 < ε) :
    0 < cellGaussianLower p ε :=
  div_pos (Real.exp_pos _) (gaussian_denominator_pos ε hε)

theorem squaredDistance_cell_bound (ε : ℝ) (hε : 0 < ε)
    (F : Fin n → Target p) (x : Fin n) :
    squaredDistance (F x) (cellCenter ε (roundedMap ε F x)) ≤ (p : ℝ) * ε ^ 2 / 4 := by
  have hcoord : ∀ i, (F x i - cellCenter ε (roundedMap ε F x) i) ^ 2 ≤ ε ^ 2 / 4 := by
    intro i
    have h := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ ε / 2)).mpr
      (rounded_cell_coordinate_bound ε hε F x i)
    rw [sq_abs] at h
    nlinarith
  calc
    squaredDistance (F x) (cellCenter ε (roundedMap ε F x)) ≤ ∑ _ : Fin p, ε ^ 2 / 4 :=
      Finset.sum_le_sum (fun i _ => hcoord i)
    _ = (p : ℝ) * ε ^ 2 / 4 := by simp [mul_div_assoc]

/-- Every actual member of a rounding cell contributes the stated Gaussian mass. -/
theorem gaussianKernel_cell_lower (ε : ℝ) (hε : 0 < ε)
    (F : Fin n → Target p) (x : Fin n) :
    cellGaussianLower p ε ≤ gaussianKernel ε (F x) (cellCenter ε (roundedMap ε F x)) := by
  have hs := squaredDistance_cell_bound ε hε F x
  have hd : 0 < 2 * ε ^ 2 := by positivity
  have hquot : squaredDistance (F x) (cellCenter ε (roundedMap ε F x)) /
      (2 * ε ^ 2) ≤ (p : ℝ) / 8 := by
    apply (div_le_iff₀ hd).mpr
    nlinarith
  unfold cellGaussianLower gaussianKernel
  apply div_le_div_of_nonneg_right _ (le_of_lt (gaussian_denominator_pos ε hε))
  apply Real.exp_le_exp.mpr
  simpa only [neg_div] using neg_le_neg hquot

/-- A finite sum of the Gaussian cell lower bounds controls the true fiber size. -/
theorem fiber_mass_bound (ε : ℝ) (hε : 0 < ε) (hn : 0 < n)
    (F : Fin n → Target p) (z : Lattice p) :
    ((fiber (roundedMap ε F) z).card : ℝ) * cellGaussianLower p ε ≤
      (n : ℝ) * gaussianOccupation ε F (cellCenter ε z) := by
  classical
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  calc
    ((fiber (roundedMap ε F) z).card : ℝ) * cellGaussianLower p ε =
        ∑ x ∈ fiber (roundedMap ε F) z, cellGaussianLower p ε := by simp
    _ ≤ ∑ x ∈ fiber (roundedMap ε F) z, gaussianKernel ε (F x) (cellCenter ε z) := by
      apply Finset.sum_le_sum
      intro x hx
      have hz := (Finset.mem_filter.mp hx).2
      have h := gaussianKernel_cell_lower ε hε F x
      simpa only [hz] using h
    _ ≤ ∑ x, gaussianKernel ε (F x) (cellCenter ε z) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun x _ _ => le_of_lt (gaussianKernel_pos ε hε (F x) (cellCenter ε z)))
    _ = (n : ℝ) * gaussianOccupation ε F (cellCenter ε z) := by
      unfold gaussianOccupation
      field_simp

/-- Deterministic rounding theorem. The existence of an appropriate realization
is a separate probabilistic obligation, not a field of a proof certificate. -/
theorem exists_latticeMap_of_occupation (G : SimpleGraph (Fin n))
    (ε B T : ℝ) (hε : 0 < ε) (hεB : ε ≤ B) (hT : 0 ≤ T) (hn : 0 < n)
    (F : Fin n → Target p)
    (hFlipschitz : ∀ {x y}, G.Adj x y → ∀ i, |F x i - F y i| ≤ ε)
    (hFrange : ∀ x i, |F x i| ≤ B)
    (hoccupation : ∀ y : Target p, (∀ i, |y i| ≤ 2 * B) → gaussianOccupation ε F y ≤ T) :
    ∃ φ : Fin n → Lattice p,
      (∀ {x y}, G.Adj x y → LatticeClose 1 (φ x) (φ y)) ∧
      ∀ z, ((fiber φ z).card : ℝ) ≤ (n : ℝ) * T / cellGaussianLower p ε := by
  classical
  refine ⟨roundedMap ε F, roundedMap_edge_lipschitz G ε hε F hFlipschitz, ?_⟩
  intro z
  apply (le_div_iff₀ (cellGaussianLower_pos p ε hε)).mpr
  by_cases hz : (fiber (roundedMap ε F) z).Nonempty
  · obtain ⟨x, hx⟩ := hz
    have hzx := (Finset.mem_filter.mp hx).2
    have hrange : ∀ i, |cellCenter ε z i| ≤ 2 * B := by
      intro i
      simpa only [hzx] using cellCenter_range hε hεB F hFrange x i
    exact (fiber_mass_bound ε hε hn F z).trans
      (mul_le_mul_of_nonneg_left (hoccupation _ hrange) (Nat.cast_nonneg _))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hz]
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul]
    exact mul_nonneg (Nat.cast_nonneg _) hT

end
end CSSHilbert.GaussianRounding
