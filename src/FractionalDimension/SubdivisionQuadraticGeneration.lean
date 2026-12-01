import FractionalDimension.SubdivisionCheckFaceCoverage
import FractionalDimension.SubdivisionXDistance

/-!
# Quadratic generation of small actual X stabilizers

A common face background has quadratic coefficient volume and linear trace.
Its change of boundary is an actual lifted seed boundary. The trace estimate
bounds this residual by (1+2B) times the original boundary weight. Repetition
along the physical old-Z spokes then forces that residual to vanish below the
stated linear cutoff. The final finite set consists of actual named X checks.
-/

namespace FractionalDimension.Subdivision
open SquareGridCleaning RectangleTrace PhysicalTraceBoundary
open scoped BigOperators Classical
noncomputable section
variable {X Q Z F : Type*} [Fintype X] [Fintype Q] [Fintype Z] [Fintype F]

/-- An actual original-X gauge changes a boundary by its proved chain-map lift. -/
theorem boundary_gauge_residual (C : TannerSquares X Q Z F) (m : ℕ)
    (hpaths : ∀ x q z, C.HX x q = 1 → C.HZ z q = 1 →
      ∃! p : F × Fin 2, PathMatch C x q z p)
    (a : XSite C (2 * m + 1) → F2) (b : X → F2) :
    (fun v => PhysicalTraceBoundary.boundary C m a v +
      PhysicalTraceBoundary.boundary C m (a + liftChecksX C (2 * m + 1) b) v) =
      liftX C (2 * m + 1) ((Matrix.transpose C.HX).mulVec b) := by
  have ha : addXCorrection C (2 * m + 1) (PhysicalTraceBoundary.boundary C m a) a =
      liftX C (2 * m + 1) (0 : Q → F2) := by
    rw [map_zero]
    funext v
    change PhysicalTraceBoundary.boundary C m a v +
      PhysicalTraceBoundary.boundary C m a v = 0
    exact CharTwo.add_self_eq_zero _
  have h := normal_form_add_original_Xgauge C hpaths (2 * m + 1) (by omega)
    (PhysicalTraceBoundary.boundary C m a) 0 a ha b
  funext v
  have hv := congrFun h v
  change PhysicalTraceBoundary.boundary C m a v +
    PhysicalTraceBoundary.boundary C m (a + liftChecksX C (2 * m + 1) b) v =
      liftX C (2 * m + 1) (0 + (Matrix.transpose C.HX).mulVec b) v at hv
  simpa only [zero_add] using hv

/-- The residual is supported externally, where the physical trace theorem
controls it by the derived face trace bound. -/
theorem quadratic_gauge_residual_weight (C : TannerSquares X Q Z F) (m B : ℕ)
    (hpaths : ∀ x q z, C.HX x q = 1 → C.HZ z q = 1 →
      ∃! p : F × Fin 2, PathMatch C x q z p)
    (hcover : ∀ e : XEdge C, ∃ f : F,
      e.val = (C.x f, C.q0 f) ∨ e.val = (C.x f, C.q1 f))
    (a : XSite C (2 * m + 1) → F2) (b : X → F2)
    (htrace : (∑ f : F, weight (ConeTrace.trace4 (faceCheckPotential C m f
      (a + liftChecksX C (2 * m + 1) b)))) ≤
      2 * B * weight (PhysicalTraceBoundary.boundary C m a)) :
    weight (liftX C (2 * m + 1) ((Matrix.transpose C.HX).mulVec b)) ≤
      (1 + 2 * B) * weight (PhysicalTraceBoundary.boundary C m a) := by
  let ag := a + liftChecksX C (2 * m + 1) b
  let u := (Matrix.transpose C.HX).mulVec b
  have hag := boundary_gauge_residual C m hpaths a b
  have hext : weight (FaceWeight.mask (XExternal C (2 * m + 1))
      (PhysicalTraceBoundary.boundary C m ag)) ≤
      2 * B * weight (PhysicalTraceBoundary.boundary C m a) := by
    calc
      _ ≤ weight (fun fs : F × (Fin (m + 1) ⊕ Fin (m + 1)) =>
          RectangleTrace.trace (faceCheckPotential C m fs.1 ag) fs.2) :=
        external_weight_le_trace C m hcover ag
      _ = ∑ f : F, weight (RectangleTrace.trace (faceCheckPotential C m f ag)) :=
        ConeTrace.weight_prod _
      _ ≤ ∑ f : F, weight (ConeTrace.trace4 (faceCheckPotential C m f ag)) :=
        Finset.sum_le_sum (fun f _ => weight_trace_le_trace4 _)
      _ ≤ _ := htrace
  have hm : FaceWeight.mask (XExternal C (2 * m + 1)) (liftX C (2 * m + 1) u) =
      liftX C (2 * m + 1) u := by
    funext v
    by_cases hv : XExternal C (2 * m + 1) v
    · simp [FaceWeight.mask, hv]
    · simp [FaceWeight.mask, hv, liftX_zero_not_external C (2 * m + 1) u v hv]
  have hs : FaceWeight.mask (XExternal C (2 * m + 1)) (liftX C (2 * m + 1) u) =
      fun v => FaceWeight.mask (XExternal C (2 * m + 1))
          (PhysicalTraceBoundary.boundary C m a) v +
        FaceWeight.mask (XExternal C (2 * m + 1))
          (PhysicalTraceBoundary.boundary C m ag) v := by
    funext v
    by_cases hv : XExternal C (2 * m + 1) v
    · simp only [FaceWeight.mask, hv, ↓reduceIte]
      exact (congrFun hag v).symm
    · simp [FaceWeight.mask, hv]
  calc
    _ = weight (FaceWeight.mask (XExternal C (2 * m + 1))
        (liftX C (2 * m + 1) u)) := congrArg weight hm.symm
    _ = weight (fun v => FaceWeight.mask (XExternal C (2 * m + 1))
        (PhysicalTraceBoundary.boundary C m a) v +
      FaceWeight.mask (XExternal C (2 * m + 1))
        (PhysicalTraceBoundary.boundary C m ag) v) := congrArg weight hs
    _ ≤ weight (FaceWeight.mask (XExternal C (2 * m + 1))
          (PhysicalTraceBoundary.boundary C m a)) +
        weight (FaceWeight.mask (XExternal C (2 * m + 1))
          (PhysicalTraceBoundary.boundary C m ag)) := weight_add_le _ _
    _ ≤ weight (PhysicalTraceBoundary.boundary C m a) +
        2 * B * weight (PhysicalTraceBoundary.boundary C m a) :=
      Nat.add_le_add (weight_mask_le _ _) hext
    _ = _ := by ring

/-- A coefficient vector with small actual boundary can be replaced by a
quadratic-size vector with exactly the same actual physical boundary. -/
theorem exists_quadratic_Xgeneration (C : TannerSquares X Q Z F) (m B : ℕ)
    (hpaths : ∀ x q z, C.HX x q = 1 → C.HZ z q = 1 →
      ∃! p : F × Fin 2, PathMatch C x q z p)
    (hconn : ∀ x : X, (xLinkGraph C x).Preconnected)
    (hcover : ∀ e : XEdge C, ∃ f : F,
      e.val = (C.x f, C.q0 f) ∨ e.val = (C.x f, C.q1 f))
    (hB : ∀ x : X, Fintype.card {f : F // C.x f = x} ≤ B)
    (hdegree : ∀ q : Q, 2 ≤ incidenceDegree C.HZ q)
    (a : XSite C (2 * m + 1) → F2)
    (hsmall : 4 * weight (PhysicalTraceBoundary.boundary C m a) < m + 1)
    (hres : (1 + 2 * B) * weight (PhysicalTraceBoundary.boundary C m a) < 2 * m + 1) :
    ∃ c : XSite C (2 * m + 1) → F2,
      PhysicalTraceBoundary.boundary C m c = PhysicalTraceBoundary.boundary C m a ∧
      weight c ≤ B * weight (PhysicalTraceBoundary.boundary C m a) ^ 2 := by
  classical
  obtain ⟨b, hb, htrace⟩ := exists_quadratic_physical_Xgauge
    C m B hconn hcover hB a hsmall
  let u := (Matrix.transpose C.HX).mulVec b
  have hupper := quadratic_gauge_residual_weight C m B hpaths hcover a b htrace
  have hlower : (2 * m + 1) * weight u ≤ weight (liftX C (2 * m + 1) u) :=
    liftX_weight_lower C (2 * m + 1) (by omega) u (fun q _ => hdegree q)
  have hu : u = 0 := by
    funext q
    by_contra hq
    have hpos : 1 ≤ weight u := by
      apply Finset.card_pos.mpr
      exact ⟨q, by simpa only [support, Finset.mem_filter,
        Finset.mem_univ, true_and, Pi.zero_apply] using hq⟩
    have hlarge : 2 * m + 1 ≤ (2 * m + 1) * weight u := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2 * m + 1) hpos
    exact (not_lt_of_ge (hlarge.trans (hlower.trans hupper))) hres
  have hg := boundary_gauge_residual C m hpaths a b
  change (fun v => PhysicalTraceBoundary.boundary C m a v +
    PhysicalTraceBoundary.boundary C m (a + liftChecksX C (2 * m + 1) b) v) =
    liftX C (2 * m + 1) u at hg
  rw [hu, map_zero] at hg
  refine ⟨a + liftChecksX C (2 * m + 1) b, ?_, hb⟩
  funext v
  exact (binary_eq_of_add_eq_zero _ _ (congrFun hg v)).symm

/-- An explicit set of full named X-check rows, rather than an abstract spanning
presentation, generates every sufficiently small actual X stabilizer. -/
theorem exists_small_Xcheck_set (C : TannerSquares X Q Z F) (m B : ℕ)
    (hpaths : ∀ x q z, C.HX x q = 1 → C.HZ z q = 1 →
      ∃! p : F × Fin 2, PathMatch C x q z p)
    (hconn : ∀ x : X, (xLinkGraph C x).Preconnected)
    (hcover : ∀ e : XEdge C, ∃ f : F,
      e.val = (C.x f, C.q0 f) ∨ e.val = (C.x f, C.q1 f))
    (hB : ∀ x : X, Fintype.card {f : F // C.x f = x} ≤ B)
    (hdegree : ∀ q : Q, 2 ≤ incidenceDegree C.HZ q)
    (w : QSite C (2 * m + 1) → F2) (hw : w ∈ matrixRowSpan (HXsub C (2 * m + 1)))
    (hsmall : 4 * weight w < m + 1)
    (hres : (1 + 2 * B) * weight w < 2 * m + 1) :
    ∃ S : Finset (XSite C (2 * m + 1)),
      S.card ≤ B * weight w ^ 2 ∧
      ∀ v : QSite C (2 * m + 1), w v = ∑ x ∈ S, HXsub C (2 * m + 1) x v := by
  classical
  rw [← range_transpose_eq_matrixRowSpan] at hw
  obtain ⟨a, ha⟩ := hw
  change PhysicalTraceBoundary.boundary C m a = w at ha
  obtain ⟨c, hc, hweight⟩ := exists_quadratic_Xgeneration C m B hpaths hconn hcover hB
    hdegree a (by simpa only [ha] using hsmall) (by simpa only [ha] using hres)
  refine ⟨support c, ?_, ?_⟩
  · simpa only [ha, weight] using hweight
  · intro v
    calc
      w v = PhysicalTraceBoundary.boundary C m c v := congrFun (hc.trans ha).symm v
      _ = ∑ x ∈ support c, HXsub C (2 * m + 1) x v := by
        unfold PhysicalTraceBoundary.boundary support
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro x _
        rcases f2_eq_zero_or_one (c x) with hx | hx <;> simp [hx]

end
end FractionalDimension.Subdivision
