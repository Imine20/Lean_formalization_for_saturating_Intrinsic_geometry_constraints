import FractionalDimension.SubdivisionSharedFaceBackground

/-!
# Covering the actual X-check support by face coordinates

Every physical X-check is a face check, except possibly an old X vertex with
no incident face. Completing a gauge at those isolated vertices kills their
coefficients and leaves all face potentials unchanged. Consequently the actual
coefficient weight is bounded by the sum of the already proved face volumes.
-/

namespace FractionalDimension.Subdivision
open SquareGridCleaning RectangleTrace PhysicalTraceBoundary
open scoped BigOperators Classical
noncomputable section
variable {X Q Z F : Type*} [Fintype X] [Fintype Q] [Fintype Z] [Fintype F]

/-- The only checks outside all face coordinate charts are isolated old X checks. -/
theorem xSite_face_or_isolated_oldX (C : TannerSquares X Q Z F) (m : ℕ)
    (hcover : ∀ e : XEdge C, ∃ f : F,
      e.val = (C.x f, C.q0 f) ∨ e.val = (C.x f, C.q1 f))
    (v : XSite C (2 * m + 1)) :
    (∃ (f : F) (p : CheckGrid m), faceCheckSite C m f p = v) ∨
    (∃ x : X, (∀ f : F, C.x f ≠ x) ∧
      v = ⟨site C (2 * m + 1) (.oldX x), rfl⟩) := by
  classical
  rcases xSite_normal_form C (2 * m + 1) (by omega) v with
    ⟨x, hv⟩ | ⟨e, t, ht0, htL, hteven, hv⟩ | ⟨f, p, hp, hp0, hp1, hv⟩
  · by_cases hex : ∃ f : F, C.x f = x
    · obtain ⟨f, hf⟩ := hex
      left
      refine ⟨f, (0, 0), Subtype.ext ?_⟩
      rw [hv]
      change site C (2 * m + 1) (.face f (checkEmbed m (0, 0))) = _
      rw [site_eq_iff_key_eq]
      simp [checkEmbed, rawKey, faceKey, hf]
    · exact Or.inr ⟨x, fun f hf => hex ⟨f, hf⟩, Subtype.ext hv⟩
  · let k : Fin (m + 1) := ⟨t.val / 2, by omega⟩
    have ht : evenChainParam m k = t := by
      apply Fin.ext
      change 2 * (t.val / 2) = t.val
      omega
    obtain ⟨f, hf | hf⟩ := hcover e
    · left
      refine ⟨f, (k, 0), Subtype.ext ?_⟩
      rw [faceCheckSite_bottom_val, hv, ← ht]
      exact congrArg (fun e : XEdge C =>
        site C (2 * m + 1) (.xEdge e (evenChainParam m k))) (Subtype.ext hf.symm)
    · left
      refine ⟨f, (0, k), Subtype.ext ?_⟩
      rw [faceCheckSite_left_val, hv, ← ht]
      exact congrArg (fun e : XEdge C =>
        site C (2 * m + 1) (.xEdge e (evenChainParam m k))) (Subtype.ext hf.symm)
  · let q : CheckGrid m :=
      (⟨p.1.val / 2, by have := p.1.isLt; omega⟩,
       ⟨p.2.val / 2, by have := p.2.isLt; omega⟩)
    have hq : checkEmbed m q = p := by
      apply Prod.ext <;> apply Fin.ext
      · change 2 * (p.1.val / 2) = p.1.val
        omega
      · change 2 * (p.2.val / 2) = p.2.val
        omega
    left
    refine ⟨f, q, Subtype.ext ?_⟩
    change site C (2 * m + 1) (.face f (checkEmbed m q)) = v.val
    rw [hq, hv]

/-- Genuine support counting on the quotient, allowing multiple face charts to
contain the same physical check. -/
theorem weight_le_sum_faceCheckPotential (C : TannerSquares X Q Z F) (m : ℕ)
    (hcover : ∀ e : XEdge C, ∃ f : F,
      e.val = (C.x f, C.q0 f) ∨ e.val = (C.x f, C.q1 f))
    (a : XSite C (2 * m + 1) → F2)
    (hzero : ∀ x : X, (∀ f : F, C.x f ≠ x) →
      a ⟨site C (2 * m + 1) (.oldX x), rfl⟩ = 0) :
    weight a ≤ ∑ f : F, weight (faceCheckPotential C m f a) := by
  classical
  rw [← ConeTrace.weight_prod (fun fp : F × CheckGrid m =>
    faceCheckPotential C m fp.1 a fp.2)]
  unfold weight
  apply Finset.card_le_card_of_surjOn (fun fp : F × CheckGrid m =>
    faceCheckSite C m fp.1 fp.2)
  intro v hv
  have hv0 : a v ≠ 0 := by
    change v ∈ support a at hv
    simpa only [support, Finset.mem_filter, Finset.mem_univ, true_and] using hv
  rcases xSite_face_or_isolated_oldX C m hcover v with
    ⟨f, p, hfp⟩ | ⟨x, hx, rfl⟩
  · refine ⟨(f, p), ?_, hfp⟩
    change (f, p) ∈ (Finset.univ.filter (fun fp : F × CheckGrid m =>
      a (faceCheckSite C m fp.1 fp.2) ≠ 0))
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    change a (faceCheckSite C m f p) ≠ 0
    simpa only [hfp] using hv0
  · exact (hv0 (hzero x hx)).elim

/-- Complete an already chosen face gauge by cancelling isolated old-X entries. -/
def completeXGauge (C : TannerSquares X Q Z F) (m : ℕ)
    (a : XSite C (2 * m + 1) → F2) (b : X → F2) : X → F2 :=
  fun x => if ∃ f : F, C.x f = x then b x
    else a ⟨site C (2 * m + 1) (.oldX x), rfl⟩

@[simp] theorem completeXGauge_face (C : TannerSquares X Q Z F) (m : ℕ)
    (a : XSite C (2 * m + 1) → F2) (b : X → F2) (f : F) :
    completeXGauge C m a b (C.x f) = b (C.x f) := by
  simp [completeXGauge]

/-- Completing at isolated vertices preserves the full face potential, including axes. -/
theorem faceCheckPotential_completeXGauge (C : TannerSquares X Q Z F) (m : ℕ)
    (a : XSite C (2 * m + 1) → F2) (b : X → F2) (f : F) :
    faceCheckPotential C m f (a + liftChecksX C (2 * m + 1) (completeXGauge C m a b)) =
      faceCheckPotential C m f (a + liftChecksX C (2 * m + 1) b) := by
  simp only [faceCheckPotential_gauge, completeXGauge_face]

/-- The completed physical gauge has no coefficient left at an uncovered check. -/
theorem completeXGauge_weight_le (C : TannerSquares X Q Z F) (m : ℕ)
    (hcover : ∀ e : XEdge C, ∃ f : F,
      e.val = (C.x f, C.q0 f) ∨ e.val = (C.x f, C.q1 f))
    (a : XSite C (2 * m + 1) → F2) (b : X → F2) :
    weight (a + liftChecksX C (2 * m + 1) (completeXGauge C m a b)) ≤
      ∑ f : F, weight (faceCheckPotential C m f
        (a + liftChecksX C (2 * m + 1) b)) := by
  have hz (x : X) (hx : ∀ f : F, C.x f ≠ x) :
      (a + liftChecksX C (2 * m + 1) (completeXGauge C m a b))
        ⟨site C (2 * m + 1) (.oldX x), rfl⟩ = 0 := by
    have hn : ¬ ∃ f : F, C.x f = x := by simpa only [not_exists] using hx
    simp only [Pi.add_apply, liftChecksX_oldX, completeXGauge, ite_eq_right hn,
      CharTwo.add_self_eq_zero]
  have h := weight_le_sum_faceCheckPotential C m hcover
    (a + liftChecksX C (2 * m + 1) (completeXGauge C m a b)) hz
  simpa only [faceCheckPotential_completeXGauge] using h

/-- A true physical coefficient vector of quadratic weight and linear face trace. -/
theorem exists_quadratic_physical_Xgauge (C : TannerSquares X Q Z F) (m B : ℕ)
    (hconn : ∀ x : X, (xLinkGraph C x).Preconnected)
    (hcover : ∀ e : XEdge C, ∃ f : F,
      e.val = (C.x f, C.q0 f) ∨ e.val = (C.x f, C.q1 f))
    (hB : ∀ x : X, Fintype.card {f : F // C.x f = x} ≤ B)
    (a : XSite C (2 * m + 1) → F2)
    (hsmall : 4 * weight (PhysicalTraceBoundary.boundary C m a) < m + 1) :
    ∃ b : X → F2,
      weight (a + liftChecksX C (2 * m + 1) b) ≤
        B * weight (PhysicalTraceBoundary.boundary C m a) ^ 2 ∧
      (∑ f : F, weight (ConeTrace.trace4 (faceCheckPotential C m f
        (a + liftChecksX C (2 * m + 1) b)))) ≤
        2 * B * weight (PhysicalTraceBoundary.boundary C m a) := by
  obtain ⟨b, hvol, htrace⟩ := exists_global_quadratic_Xgauge_sums C m B hconn hB a hsmall
  refine ⟨completeXGauge C m a b, (completeXGauge_weight_le C m hcover a b).trans hvol, ?_⟩
  simpa only [faceCheckPotential_completeXGauge] using htrace

end
end FractionalDimension.Subdivision
