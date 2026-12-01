import FractionalDimension.SaturationHamiltonianFacts
import FractionalDimension.AhlforsCovering
import FractionalDimension.MinimumDistanceScale
import FractionalDimension.ConstructionScales

/-!
# One common tail with local indistinguishability at every index

All data are shifted together, retaining the complete original check list at
each selected block. The intrinsic minimum for the shifted family is proved
again from its actual distance lower bound and a uniform cover; it is not
assumed invariant under deleting a finite prefix.
-/
namespace FractionalDimension.SaturationTailFamily
open CSSHilbert ActualParameterScales SaturationAllBeta SaturationAllBetaInputs Filter
open scoped BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u

def family (C : StabilizerFamily) (N : ℕ) : StabilizerFamily where
  n m := C.n (N + m)
  code m := C.code (N + m)

def matrices (M : CSSMatrixFamily) (N : ℕ) : CSSMatrixFamily where
  n m := M.n (N + m)
  xChecks m := M.xChecks (N + m)
  zChecks m := M.zChecks (N + m)
  HX m := M.HX (N + m)
  HZ m := M.HZ (N + m)
  orthogonal m := M.orthogonal (N + m)

def presentation {C : StabilizerFamily} (P : PresentationFamily C) (N : ℕ) :
    PresentationFamily (family C N) := fun m => P (N + m)

@[simp] theorem matrices_code (M : CSSMatrixFamily) (N : ℕ) :
    (matrices M N).toStabilizerFamily = family M.toStabilizerFamily N := rfl

/-- The reindexing is cofinal, so all established asymptotic estimates persist. -/
theorem shift_tendsto (N : ℕ) : Tendsto (fun m : ℕ => N + m) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop b] with m hm
  omega

theorem consequences {C : StabilizerFamily} {beta : ℝ}
    {hlog : ∀ m, (C.code m).HasLogical} {L : ℕ → ℝ}
    (h : Consequences C beta hlog L) (N : ℕ) :
    Consequences (family C N) beta (fun m => hlog (N + m)) (fun m => L (N + m)) := by
  refine ⟨fun m => h.length_pos (N + m), h.length_tendsto.comp (shift_tendsto N),
    ?_, fun m => h.attained (N + m), fun m => h.distance_pos (N + m),
    h.size_theta.comp_tendsto (shift_tendsto N),
    h.dimension_theta.comp_tendsto (shift_tendsto N),
    h.distance_theta.comp_tendsto (shift_tendsto N), ?_,
    h.saturation_theta.comp_tendsto (shift_tendsto N)⟩
  · obtain ⟨an, Bn, ak, Bk, ad, Bd, han, hBn, hak, hBk, had, hBd, hall⟩ := h.six_bounds
    exact ⟨an, Bn, ak, Bk, ad, Bd, han, hBn, hak, hBk, had, hBd,
      fun m => hall (N + m)⟩
  · obtain ⟨A, B, hA, hB, hall⟩ := h.saturation
    exact ⟨A, B, hA, hB, fun m => hall (N + m)⟩

/-- The proved ball estimates supply an actual cover at beta, not merely an infimum. -/
theorem uniform_cover {C : StabilizerFamily} {M : CSSMatrixFamily}
    {P : PresentationFamily C} {beta : ℝ} {L : ℕ → ℕ}
    {hlog : ∀ m, (C.code m).HasLogical}
    (h : Properties.{u} C M P beta L hlog) (hin : Inputs C P beta L)
    (hb : 0 ≤ beta) : UniformCover C.n (presentationGraphs P) beta := by
  obtain ⟨a, A, ha, hA, hball⟩ := h.balls
  obtain ⟨Cb, hCb, hupper⟩ := hin.all_radius_upper
  apply AhlforsCovering.uniformCover_of_nat_ball_counts hb ha hCb
    (presentationGraphs_connected P) (fun m => (P m).presentation.graph.diam)
  · intro m v w
    letI : Nonempty (Fin (C.n m)) := ⟨v⟩
    exact (P m).presentation.graph.dist_le_diam
      ((P m).presentation.graph.connected_iff_ediam_ne_top.mp (P m).connected)
  · intro m v t ht htd
    exact (hball m v t ht htd).1
  · intro m v t ht
    exact hupper m v t ht

/-- The cover is inherited with the identical constant by any common tail. -/
theorem uniform_cover_tail {C : StabilizerFamily} {P : PresentationFamily C}
    {beta : ℝ} (h : UniformCover C.n (presentationGraphs P) beta) (N : ℕ) :
    UniformCover (family C N).n (presentationGraphs (presentation P N)) beta := by
  obtain ⟨hconn, B, hB, hall⟩ := h
  exact ⟨fun m => hconn (N + m), B, hB, fun m => hall (N + m)⟩

/-- The attained ordinary minimum itself has the requisite size exponent. -/
theorem distance_lower_from_parameters {C : StabilizerFamily} {beta : ℝ}
    {hlog : ∀ m, (C.code m).HasLogical} {L : ℕ → ℝ}
    (hb : 1 < beta) (h : Consequences C beta hlog L) :
    ∃ a : ℝ, 0 < a ∧ ∀ m,
      a * (C.n m : ℝ) ^ (1 - 1 / beta) ≤ (distance C hlog m : ℝ) := by
  obtain ⟨an, Bn, ak, Bk, ad, Bd, han, hBn, hak, hBk, had, hBd, hall⟩ := h.six_bounds
  refine ⟨ad / Bn ^ (1 - 1 / beta),
    div_pos had (Real.rpow_pos_of_pos hBn _), ?_⟩
  intro m
  exact ConstructionScales.distance_lower_from_size_scale (C.n m) (distance C hlog m)
    (L m) beta ad Bn hb (h.length_pos m) had hBn (hall m).2.1 (hall m).2.2.2.2.1

/-- Both intrinsic minima and every previous parameter and geometry conclusion
hold for the same shifted family, with the same complete rows. -/
theorem properties {C : StabilizerFamily} {M : CSSMatrixFamily}
    {P : PresentationFamily C} {beta : ℝ} {L : ℕ → ℕ}
    {hlog : ∀ m, (C.code m).HasLogical}
    (h : Properties.{u} C M P beta L hlog) (hin : Inputs C P beta L)
    (hb : 2 ≤ beta) (N : ℕ) :
    Properties.{u} (family C N) (matrices M N) (presentation P N) beta
      (fun m => L (N + m)) (fun m => hlog (N + m)) := by
  have hparam := consequences h.parameters N
  have hsize : Tendsto (family C N).n atTop atTop := h.size_tendsto.comp (shift_tendsto N)
  have hcover := uniform_cover_tail (uniform_cover h hin (by linarith)) N
  obtain ⟨a, ha, hdist⟩ := distance_lower_from_parameters (by linarith : 1 < beta) hparam
  have hmin := MinimumDistanceScale.minimum_dimension_eq_and_attained
    (by linarith : 1 < beta) hsize
    (distance (family C N) (fun m => hlog (N + m)))
    (fun m => hlog (N + m))
    (fun m => (C.code (N + m)).ordinaryDistance_certified (hlog (N + m)))
    ⟨a, ha, Eventually.of_forall hdist⟩ (presentation P N) hcover
  have hMC : (matrices M N).toStabilizerFamily = family C N := by
    rw [matrices_code, h.css_code_eq]
  refine ⟨hMC, hsize, hparam, fun m => h.pure (N + m), ?_,
    hmin.1, hmin.2, ?_, ?_, ?_, h.distance_saturation.comp_tendsto (shift_tendsto N)⟩
  · obtain ⟨K, hK, H, hH, hw, ho⟩ := h.raw_ldpc
    exact ⟨K, hK, H, hH, fun m => hw (N + m), fun m => ho (N + m)⟩
  · rw [minimumPhysicalIntrinsicDimension_eq_finite, hMC]
    exact hmin.1
  · obtain ⟨a, A, ha, hA, hall⟩ := h.diameters
    exact ⟨a, A, ha, hA, (shift_tendsto N).eventually hall⟩
  · obtain ⟨a, A, ha, hA, hall⟩ := h.balls
    exact ⟨a, A, ha, hA, fun m => hall (N + m)⟩

/-- The genuine quadratic-generation and ball inputs survive the common tail. -/
theorem inputs {C : StabilizerFamily} {P : PresentationFamily C}
    {beta : ℝ} {L : ℕ → ℕ} (hin : Inputs C P beta L) (N : ℕ) :
    Inputs (family C N) (presentation P N) beta (fun m => L (N + m)) := by
  constructor
  · obtain ⟨A, c, hA, hc, hall⟩ := hin.quadratic
    exact ⟨A, c, hA, hc, fun m => hall (N + m)⟩
  · obtain ⟨Cb, hCb, hall⟩ := hin.all_radius_upper
    exact ⟨Cb, hCb, fun m => hall (N + m)⟩
  · obtain ⟨c0, hc0, hall⟩ := hin.local_correctability
    exact ⟨c0, hc0, (shift_tendsto N).eventually hall⟩

/-- Choose the entire code family after one common finite prefix. The local
correctability radius is then valid at every index, including radius zero. -/
theorem exists_parameters_and_all_index_inputs {beta : ℝ} (hb : 2 ≤ beta) :
    ∃ (C : StabilizerFamily) (M : CSSMatrixFamily) (P : PresentationFamily C)
      (L : ℕ → ℕ) (hlog : ∀ m, (C.code m).HasLogical),
      Properties.{u} C M P beta L hlog ∧ Inputs C P beta L ∧
      ∃ c0 : ℝ, 0 < c0 ∧ ∀ m (q : Fin (C.n m)) (r : ℕ),
        (r : ℝ) ≤ c0 * (L m : ℝ) →
          (C.code m).Correctable (LocalizedBound.ball (P m).presentation.graph q r) := by
  obtain ⟨C, M, P, L, hlog, h, hin⟩ := exists_parameters_and_inputs.{u} hb
  obtain ⟨c0, hc0, hall⟩ := hin.local_correctability
  obtain ⟨N, hN⟩ := eventually_atTop.mp hall
  refine ⟨family C N, matrices M N, presentation P N, (fun m => L (N + m)),
    (fun m => hlog (N + m)), properties h hin hb N, inputs hin N, c0, hc0, ?_⟩
  intro m q r hr
  exact hN (N + m) (Nat.le_add_right N m) q r hr

end
end FractionalDimension.SaturationTailFamily
