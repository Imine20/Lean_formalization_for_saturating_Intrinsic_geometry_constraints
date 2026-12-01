import FractionalDimension.SaturationAllBeta

/-! The all-beta construction's ball estimates hold for every real radius,
with uniform constants. Flooring a radius changes its power by at most 2^beta. -/
namespace FractionalDimension.SaturationAllBeta
open ActualParameterScales CSSHilbert Filter
noncomputable section
universe u

theorem realBall_eq_integer_ball {n : ℕ} (G : SimpleGraph (Fin n))
    (q : Fin n) (t : ℝ) (ht : 0 ≤ t) :
    AhlforsCovering.realBall G q t = CliqueBlowupSpheres.ball G q ⌊t⌋₊ := by
  classical
  ext v
  rw [AhlforsCovering.mem_realBall, CliqueBlowupSpheres.mem_ball]
  exact (Nat.le_floor_iff ht).symm

/-- Uniform Ahlfors bounds at all real radii, on the same actual full check graph. -/
theorem Properties.real_balls {C : StabilizerFamily} {M : CSSMatrixFamily}
    {P : PresentationFamily C} {beta : ℝ} {L : ℕ → ℕ}
    {hlog : ∀ m, (C.code m).HasLogical} (h : Properties.{u} C M P beta L hlog)
    (hb : 0 ≤ beta) :
    ∃ a A : ℝ, 0 < a ∧ 0 < A ∧
      ∀ m (q : Fin (C.n m)) (t : ℝ), 1 ≤ t →
        t ≤ ((P m).presentation.graph.diam : ℝ) →
        a * t ^ beta ≤ ((AhlforsCovering.realBall (P m).presentation.graph q t).card : ℝ) ∧
        ((AhlforsCovering.realBall (P m).presentation.graph q t).card : ℝ) ≤ A * t ^ beta := by
  obtain ⟨a, A, ha, hA, hballs⟩ := h.balls
  have htwo : 0 < (2 : ℝ) ^ beta := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨a / (2 : ℝ)^beta, A, div_pos ha htwo, hA, ?_⟩
  intro m q t ht htd
  have ht0 : 0 ≤ t := by linarith
  have hf1 : 1 ≤ ⌊t⌋₊ := (Nat.one_le_floor_iff t).mpr ht
  have hft : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0
  have hfd : ⌊t⌋₊ ≤ (P m).presentation.graph.diam := by
    exact_mod_cast hft.trans htd
  have hf1R : (1 : ℝ) ≤ (⌊t⌋₊ : ℝ) := by exact_mod_cast hf1
  have htf : t ≤ 2 * (⌊t⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one t]
  obtain ⟨hlo, hup⟩ := hballs m q ⌊t⌋₊ hf1 hfd
  rw [realBall_eq_integer_ball _ _ _ ht0]
  constructor
  · calc
      a / (2 : ℝ)^beta * t^beta ≤
          a / (2 : ℝ)^beta * (2 * (⌊t⌋₊ : ℝ))^beta :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht0 htf hb) (by positivity)
      _ = a * (⌊t⌋₊ : ℝ)^beta := by
        rw [Real.mul_rpow (by norm_num) (by positivity)]
        field_simp
      _ ≤ _ := hlo
  · exact hup.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hft hb) hA.le)

/-- The full closed exponent range, with the manuscript's real-radius convention. -/
theorem exists_parameters_geometry_real {beta : ℝ} (hb : 2 ≤ beta) :
    ∃ (C : StabilizerFamily) (M : CSSMatrixFamily) (P : PresentationFamily C)
      (L : ℕ → ℕ) (hlog : ∀ m, (C.code m).HasLogical),
      Properties.{u} C M P beta L hlog ∧
      ∃ a A : ℝ, 0 < a ∧ 0 < A ∧
        ∀ m (q : Fin (C.n m)) (t : ℝ), 1 ≤ t →
          t ≤ ((P m).presentation.graph.diam : ℝ) →
          a * t^beta ≤ ((AhlforsCovering.realBall (P m).presentation.graph q t).card : ℝ) ∧
          ((AhlforsCovering.realBall (P m).presentation.graph q t).card : ℝ) ≤ A*t^beta := by
  obtain ⟨C, M, P, L, hlog, h⟩ := exists_parameters_geometry.{u} hb
  exact ⟨C, M, P, L, hlog, h, h.real_balls (by linarith)⟩

end
end FractionalDimension.SaturationAllBeta
