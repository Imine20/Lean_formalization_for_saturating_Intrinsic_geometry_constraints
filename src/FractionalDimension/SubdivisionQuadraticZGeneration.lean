import FractionalDimension.SubdivisionQuadraticGeneration
import FractionalDimension.SubdivisionZDistance

/-!
# Quadratic generation by the actual Z-check list

The X result is transported through the proved equivalence of physical
quotient sites. The finite set is mapped back to the original Z-check IDs;
no replacement generating set or abstract presentation is introduced.
-/

namespace FractionalDimension.Subdivision
open SquareGridCleaning
open scoped BigOperators Classical
noncomputable section
variable {X Q Z F : Type*} [Fintype X] [Fintype Q] [Fintype Z] [Fintype F]

/-- Every small physical Z stabilizer is a sum of quadratically many actual
named Z rows, by the true X/Z quotient duality. -/
theorem exists_small_Zcheck_set (C : TannerSquares X Q Z F) (m B : ℕ)
    (hpaths : ∀ x q z, C.HX x q = 1 → C.HZ z q = 1 →
      ∃! p : F × Fin 2, PathMatch C x q z p)
    (hconn : ∀ z : Z, (zLinkGraph C z).Preconnected)
    (hcover : ∀ e : ZEdge C, ∃ f : F,
      e.val = (C.z f, C.q0 f) ∨ e.val = (C.z f, C.q1 f))
    (hB : ∀ z : Z, Fintype.card {f : F // C.z f = z} ≤ B)
    (hdegree : ∀ q : Q, 2 ≤ incidenceDegree C.HX q)
    (w : QSite C (2 * m + 1) → F2) (hw : w ∈ matrixRowSpan (HZsub C (2 * m + 1)))
    (hsmall : 4 * weight w < m + 1)
    (hres : (1 + 2 * B) * weight w < 2 * m + 1) :
    ∃ S : Finset (ZSite C (2 * m + 1)),
      S.card ≤ B * weight w ^ 2 ∧
      ∀ v : QSite C (2 * m + 1), w v = ∑ z ∈ S, HZsub C (2 * m + 1) z v := by
  classical
  have hodd : (2 * m + 1) % 2 = 1 := by omega
  have hconn' : ∀ z : Z, (xLinkGraph (dualSquares C) z).Preconnected := by
    intro z
    rw [xLinkGraph_dualSquares]
    exact hconn z
  have hcover' : ∀ e : XEdge (dualSquares C), ∃ f : F,
      e.val = ((dualSquares C).x f, (dualSquares C).q0 f) ∨
      e.val = ((dualSquares C).x f, (dualSquares C).q1 f) := by
    intro e
    obtain ⟨f, hf⟩ := hcover e
    exact ⟨f, hf.symm⟩
  have hw' : dualWord C (2 * m + 1) hodd w ∈
      matrixRowSpan (HXsub (dualSquares C) (2 * m + 1)) := by
    change dualWord C (2 * m + 1) hodd w ∈
      Submodule.span F2 (Set.range (HXsub (dualSquares C) (2 * m + 1)))
    rw [← dual_HZ_rowSpan C (2 * m + 1) hodd]
    exact ⟨w, hw, rfl⟩
  have hwt : weight (dualWord C (2 * m + 1) hodd w) = weight w :=
    dualWord_weight C (2 * m + 1) hodd w
  obtain ⟨S, hcard, hrows⟩ := exists_small_Xcheck_set (dualSquares C) m B
    (unique_paths_dualSquares C hpaths) hconn' hcover' hB hdegree
    (dualWord C (2 * m + 1) hodd w) hw'
    (by simpa only [hwt] using hsmall) (by simpa only [hwt] using hres)
  let e := zSiteDualEquiv C (2 * m + 1) hodd
  refine ⟨S.map e.symm.toEmbedding, ?_, ?_⟩
  · simpa only [Finset.card_map, hwt] using hcard
  · intro v
    rw [Finset.sum_map]
    have he := hrows (qSiteDualEquiv C (2 * m + 1) hodd v)
    rw [dualWord_apply] at he
    calc
      w v = ∑ x ∈ S, HXsub (dualSquares C) (2 * m + 1) x
          (qSiteDualEquiv C (2 * m + 1) hodd v) := he
      _ = ∑ x ∈ S, HZsub C (2 * m + 1) (e.symm x) v := by
        apply Finset.sum_congr rfl
        intro x _
        simpa only [e, Equiv.apply_symm_apply] using
          (HZsub_dual C (2 * m + 1) hodd (e.symm x) v).symm

end
end FractionalDimension.Subdivision
