import SquareGridQuadraticBackground
import LLWHCloud_PhysicalGradientCount
import LLWHCloud_ConeTrace
import FractionalDimension.SubdivisionFaceCleaningWeight

/-!
# Quadratic background bounds on an actual subdivided face

The coefficient and equality-edge embeddings here are the existing maps into
the physical quotient. Their injectivity means the counts below are physical
check and data counts, including glued X axes, rather than disjoint face-copy
counts. The face gradient is bounded by the actual HX-transpose boundary.
No global background consistency or check-generation conclusion is assumed.
-/

namespace FractionalDimension.SquareGridQuadraticBackground
open SquareGridCleaning
open scoped BigOperators
noncomputable section

/-- The cut convention differs from RectangleTrace only by exchanging direction names. -/
theorem cut_count_eq_gradient_weight {m : ℕ} (c : CoefficientGrid m → F2) :
    (horizontalCuts c).card + (verticalCuts c).card =
      weight (RectangleTrace.gradient c) := by
  classical
  rw [RectangleTrace.gradient, RectangleTrace.weight_sum]
  simp only [weight, support, horizontalCuts, verticalCuts,
    RectangleTrace.horizontal, RectangleTrace.vertical, add_background_ne_zero_iff]
  exact Nat.add_comm _ _

/-- The same small-cut background gives quadratic volume and linear four-side trace. -/
theorem exists_quadratic_background_trace {m : ℕ} (c : CoefficientGrid m → F2)
    (hsmall : weight (RectangleTrace.gradient c) < m + 1) :
    ∃ t : F2,
      weight (fun p => c p + t) ≤ weight (RectangleTrace.gradient c) ^ 2 ∧
      weight (ConeTrace.trace4 (fun p => c p + t)) ≤
        2 * weight (RectangleTrace.gradient c) := by
  classical
  have hcuts := cut_count_eq_gradient_weight c
  obtain ⟨t, hsub, _, hquad⟩ := exists_quadratic_background c (by omega)
  have hrow (i : Fin (m + 1)) :
      weight (fun j => c (i, j) + t) ≤ (badColumns c).card := by
    apply RectangleTrace.weight_le_of_support_subset
    intro j hj
    have hex : (i, j) ∈ exceptions c t := by
      simp only [exceptions, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (add_background_ne_zero_iff _ _).mp hj
    exact (Finset.mem_product.mp (hsub hex)).2
  have hcol (j : Fin (m + 1)) :
      weight (fun i => c (i, j) + t) ≤ (badRows c).card := by
    apply RectangleTrace.weight_le_of_support_subset
    intro i hi
    have hex : (i, j) ∈ exceptions c t := by
      simp only [exceptions, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (add_background_ne_zero_iff _ _).mp hi
    exact (Finset.mem_product.mp (hsub hex)).1
  refine ⟨t, ?_, ?_⟩
  · simpa only [weight, support_add_background, hcuts] using hquad
  · rw [ConeTrace.weight_trace4]
    have hr0 := hrow 0
    have hr1 := hrow (Fin.last m)
    have hc0 := hcol 0
    have hc1 := hcol (Fin.last m)
    have hr := badRows_card_le c
    have hc := badColumns_card_le c
    omega

end
end FractionalDimension.SquareGridQuadraticBackground

namespace FractionalDimension.Subdivision
open SquareGridCleaning RectangleTrace PhysicalTraceBoundary
open scoped BigOperators Classical
noncomputable section
variable {X Q Z F : Type*}

/-- All even-even face checks, including shared axes, embed injectively into physical checks. -/
theorem faceCheckSite_injective (C : TannerSquares X Q Z F) (m : ℕ) (f : F) :
    Function.Injective (faceCheckSite C m f) := by
  intro p q hpq
  exact checkEmbed_injective m
    (face_site_injective C (2 * m + 1) f (congrArg Subtype.val hpq))

section Finite
variable [Fintype X] [Fintype Q] [Fintype Z] [Fintype F]

/-- One face's actual equality-edge cuts are distinct nonzero physical boundary sites. -/
theorem face_gradient_weight_le_boundary (C : TannerSquares X Q Z F) (m : ℕ)
    (f : F) (a : XSite C (2 * m + 1) → F2) :
    weight (gradient (faceCheckPotential C m f a)) ≤
      weight (PhysicalTraceBoundary.boundary C m a) := by
  classical
  unfold weight
  apply Finset.card_le_card_of_injOn (faceMixedSite C m f)
  · intro e he
    have hn : gradient (faceCheckPotential C m f a) e ≠ 0 :=
      (Finset.mem_filter.mp he).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro hz
    exact hn ((faceCheckPotential_gradient C m f a e).trans hz)
  · intro e _ d _ hed
    exact PhysicalGradientCount.faceMixedSite_injective C m f hed

/-- A small actual stabilizer boundary supplies a quadratic face representative
and a linear four-side trace, with constants independent of the subdivision scale. -/
theorem exists_face_quadratic_background (C : TannerSquares X Q Z F) (m : ℕ)
    (f : F) (a : XSite C (2 * m + 1) → F2)
    (hsmall : weight (PhysicalTraceBoundary.boundary C m a) < m + 1) :
    ∃ t : F2,
      weight (fun p => faceCheckPotential C m f a p + t) ≤
        weight (PhysicalTraceBoundary.boundary C m a) ^ 2 ∧
      weight (ConeTrace.trace4 (fun p => faceCheckPotential C m f a p + t)) ≤
        2 * weight (PhysicalTraceBoundary.boundary C m a) := by
  have hgrad := face_gradient_weight_le_boundary C m f a
  obtain ⟨t, ht, htrace⟩ := SquareGridQuadraticBackground.exists_quadratic_background_trace
    (faceCheckPotential C m f a) (hgrad.trans_lt hsmall)
  refine ⟨t, ht.trans ?_, htrace.trans (Nat.mul_le_mul_left 2 hgrad)⟩
  exact Nat.pow_le_pow_left hgrad 2

/-- The quadratic coefficient count is on actual quotient checks in the face.
The change is the literal F0 lift of a constant old-check gauge. -/
theorem exists_face_quadratic_physical_gauge (C : TannerSquares X Q Z F) (m : ℕ)
    (f : F) (a : XSite C (2 * m + 1) → F2)
    (hsmall : weight (PhysicalTraceBoundary.boundary C m a) < m + 1) :
    ∃ t : F2,
      weight (FaceWeight.mask (fun x => x ∈ Set.range (faceCheckSite C m f))
        (a + liftChecksX C (2 * m + 1) (fun _ => t))) ≤
          weight (PhysicalTraceBoundary.boundary C m a) ^ 2 ∧
      weight (ConeTrace.trace4
        (faceCheckPotential C m f (a + liftChecksX C (2 * m + 1) (fun _ => t)))) ≤
          2 * weight (PhysicalTraceBoundary.boundary C m a) := by
  obtain ⟨t, ht, htrace⟩ := exists_face_quadratic_background C m f a hsmall
  refine ⟨t, ?_, ?_⟩
  · rw [← FaceWeight.weight_mask_range (faceCheckSite C m f)
      (faceCheckSite_injective C m f)]
    change weight (faceCheckPotential C m f
      (a + liftChecksX C (2 * m + 1) (fun _ => t))) ≤ _
    rw [faceCheckPotential_gauge]
    exact ht
  · rw [faceCheckPotential_gauge]
    exact htrace

end Finite
end
end FractionalDimension.Subdivision
