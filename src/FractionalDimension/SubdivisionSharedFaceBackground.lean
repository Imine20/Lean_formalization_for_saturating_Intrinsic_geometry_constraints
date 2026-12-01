import FractionalDimension.SubdivisionQuadraticFaceBackground
import FractionalDimension.SubdivisionConeGauge

/-!
# A common quadratic background on each actual old-X cone

Each face background is obtained from the finite-grid theorem. If four times
the actual boundary weight is smaller than the coefficient-grid side, different
backgrounds cannot agree along a whole physical spoke. Preconnectedness of the
actual old-X link therefore gives one background per old-X check. The chosen
background is applied by the existing physical liftChecksX map.
-/

namespace FractionalDimension.Subdivision
open SquareGridCleaning RectangleTrace PhysicalTraceBoundary
open scoped BigOperators Classical
noncomputable section
variable {X Q Z F : Type*} [Fintype X] [Fintype Q] [Fintype Z] [Fintype F]

/-- Locally derived small-trace backgrounds coincide throughout an actual old-X cone. -/
theorem face_backgrounds_constant_on_Xcone (C : TannerSquares X Q Z F) (m : ℕ)
    (hconn : ∀ x : X, (xLinkGraph C x).Preconnected)
    (a : XSite C (2 * m + 1) → F2) (shifts : F → F2)
    (htrace : ∀ f : F,
      weight (ConeTrace.trace4 (fun p => faceCheckPotential C m f a p + shifts f)) ≤
        2 * weight (PhysicalTraceBoundary.boundary C m a))
    (hsmall : 4 * weight (PhysicalTraceBoundary.boundary C m a) < m + 1)
    (f g : F) (howner : C.x f = C.x g) : shifts f = shifts g := by
  by_contra hn
  obtain ⟨u, v, hne, hshared⟩ := xFace_unequal_gauges_share_endpoint
    C (C.x f) (hconn (C.x f)) (fun u => shifts u.val)
    ⟨⟨f, rfl⟩, ⟨g, howner.symm⟩, hn⟩
  obtain ⟨s, t, hseam⟩ := faceCheckPotential_trace4_shared_endpoint C m a u.val v.val
    (u.property.trans v.property.symm) hshared
  have hlen := ConeTrace.seam_length_le
    (faceCheckPotential C m u.val a) (faceCheckPotential C m v.val a)
    s t hseam (shifts u.val) (shifts v.val) hne
  have hu := htrace u.val
  have hv := htrace v.val
  omega

/-- One real old-X coefficient function simultaneously realizes every face's
quadratic-volume and linear-trace background, including all shared axes. -/
theorem exists_global_quadratic_Xgauge (C : TannerSquares X Q Z F) (m : ℕ)
    (hconn : ∀ x : X, (xLinkGraph C x).Preconnected)
    (a : XSite C (2 * m + 1) → F2)
    (hsmall : 4 * weight (PhysicalTraceBoundary.boundary C m a) < m + 1) :
    ∃ b : X → F2, ∀ f : F,
      weight (faceCheckPotential C m f (a + liftChecksX C (2 * m + 1) b)) ≤
        weight (gradient (faceCheckPotential C m f a)) ^ 2 ∧
      weight (ConeTrace.trace4
        (faceCheckPotential C m f (a + liftChecksX C (2 * m + 1) b))) ≤
        2 * weight (gradient (faceCheckPotential C m f a)) := by
  classical
  have hface (f : F) : weight (gradient (faceCheckPotential C m f a)) < m + 1 := by
    have h := face_gradient_weight_le_boundary C m f a
    omega
  choose shifts bounds using fun f : F =>
    SquareGridQuadraticBackground.exists_quadratic_background_trace
      (faceCheckPotential C m f a) (hface f)
  have htrace (f : F) :
      weight (ConeTrace.trace4 (fun p => faceCheckPotential C m f a p + shifts f)) ≤
        2 * weight (PhysicalTraceBoundary.boundary C m a) :=
    (bounds f).2.trans (Nat.mul_le_mul_left 2 (face_gradient_weight_le_boundary C m f a))
  let b : X → F2 := fun x =>
    if h : ∃ f : F, C.x f = x then shifts h.choose else 0
  have hb (f : F) : b (C.x f) = shifts f := by
    have hex : ∃ g : F, C.x g = C.x f := ⟨f, rfl⟩
    dsimp only [b]
    rw [dite_eq_left hex]
    exact face_backgrounds_constant_on_Xcone C m hconn a shifts htrace hsmall
      hex.choose f hex.choose_spec
  refine ⟨b, ?_⟩
  intro f
  simpa only [faceCheckPotential_gauge, hb f] using bounds f

/-- The common physical gauge gives the required global sums: quadratic
coefficient volume and linear trace. B is the actual old-X face-fiber bound. -/
theorem exists_global_quadratic_Xgauge_sums (C : TannerSquares X Q Z F) (m B : ℕ)
    (hconn : ∀ x : X, (xLinkGraph C x).Preconnected)
    (hB : ∀ x : X, Fintype.card {f : F // C.x f = x} ≤ B)
    (a : XSite C (2 * m + 1) → F2)
    (hsmall : 4 * weight (PhysicalTraceBoundary.boundary C m a) < m + 1) :
    ∃ b : X → F2,
      (∑ f : F, weight (faceCheckPotential C m f
        (a + liftChecksX C (2 * m + 1) b))) ≤
          B * weight (PhysicalTraceBoundary.boundary C m a) ^ 2 ∧
      (∑ f : F, weight (ConeTrace.trace4 (faceCheckPotential C m f
        (a + liftChecksX C (2 * m + 1) b)))) ≤
          2 * B * weight (PhysicalTraceBoundary.boundary C m a) := by
  classical
  obtain ⟨b, hb⟩ := exists_global_quadratic_Xgauge C m hconn a hsmall
  let w := weight (PhysicalTraceBoundary.boundary C m a)
  let E : F → ℕ := fun f => weight (gradient (faceCheckPotential C m f a))
  have hface (f : F) : E f ≤ w := face_gradient_weight_le_boundary C m f a
  have hmask : weight (fun v : QSite C (2 * m + 1) =>
      if ¬ XExternal C (2 * m + 1) v then PhysicalTraceBoundary.boundary C m a v else 0) ≤ w := by
    change weight _ ≤ weight (PhysicalTraceBoundary.boundary C m a)
    unfold weight
    apply Finset.card_le_card
    intro v hv
    simp only [support, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    by_cases hext : XExternal C (2 * m + 1) v
    · simp [hext] at hv
    · simpa [hext] using hv
  have hsum : (∑ f : F, E f) ≤ B * w := by
    calc
      _ = weight (fun fe : F × Edge m =>
          gradient (faceCheckPotential C m fe.1 a) fe.2) :=
        (ConeTrace.weight_prod _).symm
      _ ≤ B * weight (fun v : QSite C (2 * m + 1) =>
          if ¬ XExternal C (2 * m + 1) v then PhysicalTraceBoundary.boundary C m a v else 0) :=
        PhysicalGradientCount.gradient_weight_le_internal C m B hB a
      _ ≤ B * w := Nat.mul_le_mul_left B hmask
  refine ⟨b, ?_, ?_⟩
  · calc
      _ ≤ ∑ f : F, (E f) ^ 2 := Finset.sum_le_sum (fun f _ => (hb f).1)
      _ ≤ ∑ f : F, w * E f := by
        apply Finset.sum_le_sum
        intro f _
        simpa only [pow_two] using Nat.mul_le_mul_right (E f) (hface f)
      _ = w * ∑ f : F, E f := (Finset.mul_sum _ _ _).symm
      _ ≤ w * (B * w) := Nat.mul_le_mul_left w hsum
      _ = B * w ^ 2 := by ring
  · calc
      _ ≤ ∑ f : F, 2 * E f := Finset.sum_le_sum (fun f _ => (hb f).2)
      _ = 2 * ∑ f : F, E f := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * (B * w) := Nat.mul_le_mul_left 2 hsum
      _ = 2 * B * w := by ring

end
end FractionalDimension.Subdivision
