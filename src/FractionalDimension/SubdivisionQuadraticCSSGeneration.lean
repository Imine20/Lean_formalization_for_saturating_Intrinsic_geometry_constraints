import FractionalDimension.SubdivisionQuadraticZGeneration
import FractionalDimension.SubdivisionDistance
import FractionalDimension.FiniteCSSStarGraph

set_option backward.isDefEq.respectTransparency false

/-!
# Quadratic generation on the full original CSS star list

The two physical sector fillings give at most 2 B w² original named rows for
a mixed stabilizer of Pauli weight w. Their exact IDs are then embedded into
the prescribed star-completed list, which retains every original row. Added
pairs, duplicate rows and zero rows are not removed from that presentation.
-/

namespace FractionalDimension
open scoped BigOperators Classical
noncomputable section

/-- A selected sum of old rows is the same selected sum in the full star list. -/
theorem GeneratingPresentation.starCompletion_sum_retained
    {n : ℕ} {C : BinaryStabilizer n} {V : Type*}
    (P : GeneratingPresentation C) (center : Fin P.generatorCount → V)
    (S : Finset (Fin P.generatorCount)) :
    ∃ T : Finset (Fin (P.starCompletion center).generatorCount),
      T.card = S.card ∧
      (∑ j ∈ T, (P.starCompletion center).generator j) = ∑ i ∈ S, P.generator i := by
  classical
  let e : Fin P.generatorCount ↪ Fin (P.starCompletion center).generatorCount :=
    { toFun := fun i => (Fintype.equivFin
        (Fin P.generatorCount ⊕ GeneratingPresentation.StarPair P center)) (Sum.inl i)
      inj' := fun i j h => Sum.inl_injective
        ((Fintype.equivFin (Fin P.generatorCount ⊕
          GeneratingPresentation.StarPair P center)).injective h) }
  refine ⟨S.map e, Finset.card_map _, ?_⟩
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro i _
  change P.starGenerator center ((Fintype.equivFin
    (Fin P.generatorCount ⊕ GeneratingPresentation.StarPair P center)).symm
      ((Fintype.equivFin (Fin P.generatorCount ⊕
        GeneratingPresentation.StarPair P center)) (Sum.inl i))) = P.generator i
  simp only [Equiv.symm_apply_apply, GeneratingPresentation.starGenerator]

/-- Exact named-row sets give equal-cardinality index sets in the specified
full star-completed presentation, by its literal retained-original branch. -/
theorem FiniteCSS.namedStar_sum_retained
    {X Q Z V : Type*} [Fintype X] [Fintype Q] [Fintype Z]
    (HX : Matrix X Q F2) (HZ : Matrix Z Q F2) (orth : HX * HZ.transpose = 0)
    (center : X ⊕ Z → V) (S : Finset (X ⊕ Z)) :
    ∃ T : Finset (Fin (FiniteCSS.namedStarPresentation HX HZ orth center).generatorCount),
      T.card = S.card ∧
      (∑ j ∈ T, (FiniteCSS.namedStarPresentation HX HZ orth center).generator j) =
        ∑ i ∈ S, FiniteCSS.namedRow HX HZ i := by
  let e := FiniteCSS.namedGeneratorLabel HX HZ orth
  obtain ⟨T, hcard, hsum⟩ := GeneratingPresentation.starCompletion_sum_retained
    (FiniteCSS.namedPresentation HX HZ orth) (fun i => center (e i))
    (S.map e.symm.toEmbedding)
  refine ⟨T, ?_, ?_⟩
  · simpa only [Finset.card_map] using hcard
  · rw [Finset.sum_map] at hsum
    simpa only [FiniteCSS.namedStarPresentation, FiniteCSS.namedPresentation_generator, e,
      Equiv.toEmbedding_apply, Equiv.apply_symm_apply] using hsum

namespace Subdivision
open SquareGridCleaning DistanceUpper
variable {X Q Z F : Type*} [Fintype X] [Fintype Q] [Fintype Z] [Fintype F]

/-- Mixed stabilizers of the actual subdivided CSS code have a quadratic
filling by the unchanged original named X/Z rows. -/
theorem exists_small_named_check_set (C : TannerSquares X Q Z F) (m B : ℕ)
    (horth : ∀ x z, (∑ q : Q, C.HX x q * C.HZ z q) = 0)
    (hpaths : ∀ x q z, C.HX x q = 1 → C.HZ z q = 1 →
      ∃! p : F × Fin 2, PathMatch C x q z p)
    (hconnX : ∀ x : X, (xLinkGraph C x).Preconnected)
    (hconnZ : ∀ z : Z, (zLinkGraph C z).Preconnected)
    (hcoverX : ∀ e : XEdge C, ∃ f : F,
      e.val = (C.x f, C.q0 f) ∨ e.val = (C.x f, C.q1 f))
    (hcoverZ : ∀ e : ZEdge C, ∃ f : F,
      e.val = (C.z f, C.q0 f) ∨ e.val = (C.z f, C.q1 f))
    (hBX : ∀ x : X, Fintype.card {f : F // C.x f = x} ≤ B)
    (hBZ : ∀ z : Z, Fintype.card {f : F // C.z f = z} ≤ B)
    (hdegreeX : ∀ q : Q, 2 ≤ incidenceDegree C.HX q)
    (hdegreeZ : ∀ q : Q, 2 ≤ incidenceDegree C.HZ q)
    (p : Pauli (Fintype.card (QSite C (2 * m + 1))))
    (hp : p ∈ (codeOfUniquePaths C horth hpaths (2 * m + 1) (by omega)).stabilizer)
    (hsmall : 4 * pauliWeight p < m + 1)
    (hres : (1 + 2 * B) * pauliWeight p < 2 * m + 1) :
    ∃ S : Finset (XSite C (2 * m + 1) ⊕ ZSite C (2 * m + 1)),
      S.card ≤ 2 * B * pauliWeight p ^ 2 ∧
      p = ∑ i ∈ S, FiniteCSS.namedRow (HXsub C (2 * m + 1)) (HZsub C (2 * m + 1)) i := by
  classical
  let hphys := physical_matrices_commute_of_unique_paths C horth hpaths (2 * m + 1) (by omega)
  change p ∈ (CSSMatrices.toBinaryStabilizer (FiniteCSS.onFin (HXsub C (2 * m + 1)))
    (FiniteCSS.onFin (HZsub C (2 * m + 1))) (FiniteCSS.onFin_orthogonal _ _ hphys)).stabilizer at hp
  rw [CSSDistance.stabilizer_eq_prod_rowSpaces] at hp
  let wx : QSite C (2 * m + 1) → F2 := fun q => p.1 (Fintype.equivFin _ q)
  let wz : QSite C (2 * m + 1) → F2 := fun q => p.2 (Fintype.equivFin _ q)
  have hx : finWord wx = p.1 := by funext i; simp [finWord, wx]
  have hz : finWord wz = p.2 := by funext i; simp [finWord, wz]
  have hrowX : wx ∈ matrixRowSpan (HXsub C (2 * m + 1)) := by
    apply (finWord_rowSpan_iff _ wx).mp
    rw [hx]
    exact hp.1
  have hrowZ : wz ∈ matrixRowSpan (HZsub C (2 * m + 1)) := by
    apply (finWord_rowSpan_iff _ wz).mp
    rw [hz]
    exact hp.2
  have hwtX : weight wx ≤ pauliWeight p := by
    calc
      _ = pauliWeight (finWord wx, 0) := (pure_weights wx).1.symm
      _ = pauliWeight (p.1, 0) := by rw [hx]
      _ ≤ _ := CSSDistance.pureX_weight_le p
  have hwtZ : weight wz ≤ pauliWeight p := by
    calc
      _ = pauliWeight (0, finWord wz) := (pure_weights wz).2.symm
      _ = pauliWeight (0, p.2) := by rw [hz]
      _ ≤ _ := CSSDistance.pureZ_weight_le p
  obtain ⟨SX, hcardX, hsumX⟩ := exists_small_Xcheck_set C m B hpaths hconnX hcoverX hBX
    hdegreeZ wx hrowX
    ((Nat.mul_le_mul_left 4 hwtX).trans_lt hsmall)
    ((Nat.mul_le_mul_left (1 + 2 * B) hwtX).trans_lt hres)
  obtain ⟨SZ, hcardZ, hsumZ⟩ := exists_small_Zcheck_set C m B hpaths hconnZ hcoverZ hBZ
    hdegreeX wz hrowZ
    ((Nat.mul_le_mul_left 4 hwtZ).trans_lt hsmall)
    ((Nat.mul_le_mul_left (1 + 2 * B) hwtZ).trans_lt hres)
  refine ⟨SX.disjSum SZ, ?_, ?_⟩
  · rw [Finset.card_disjSum]
    calc
      _ ≤ B * weight wx ^ 2 + B * weight wz ^ 2 := Nat.add_le_add hcardX hcardZ
      _ ≤ B * pauliWeight p ^ 2 + B * pauliWeight p ^ 2 := Nat.add_le_add
        (Nat.mul_le_mul_left B (Nat.pow_le_pow_left hwtX 2))
        (Nat.mul_le_mul_left B (Nat.pow_le_pow_left hwtZ 2))
      _ = _ := by ring
  · rw [Finset.sum_disjSum]
    apply Prod.ext
    · funext q
      simp only [Prod.fst_add, Prod.fst_sum, FiniteCSS.namedRow,
        Finset.sum_apply, Finset.sum_const_zero, add_zero]
      simpa only [wx, Equiv.apply_symm_apply] using
        hsumX ((Fintype.equivFin (QSite C (2 * m + 1))).symm q)
    · funext q
      simp only [Prod.snd_add, Prod.snd_sum, FiniteCSS.namedRow,
        Finset.sum_apply, Finset.sum_const_zero, zero_add]
      simpa only [wz, Equiv.apply_symm_apply] using
        hsumZ ((Fintype.equivFin (QSite C (2 * m + 1))).symm q)

/-- The same quadratic bound holds in the full prescribed star-completed list,
with its original entries, dependent rows and all appended pair rows retained. -/
theorem exists_small_star_check_set (C : TannerSquares X Q Z F) (m B : ℕ)
    (horth : ∀ x z, (∑ q : Q, C.HX x q * C.HZ z q) = 0)
    (hpaths : ∀ x q z, C.HX x q = 1 → C.HZ z q = 1 →
      ∃! p : F × Fin 2, PathMatch C x q z p)
    (hconnX : ∀ x : X, (xLinkGraph C x).Preconnected)
    (hconnZ : ∀ z : Z, (zLinkGraph C z).Preconnected)
    (hcoverX : ∀ e : XEdge C, ∃ f : F,
      e.val = (C.x f, C.q0 f) ∨ e.val = (C.x f, C.q1 f))
    (hcoverZ : ∀ e : ZEdge C, ∃ f : F,
      e.val = (C.z f, C.q0 f) ∨ e.val = (C.z f, C.q1 f))
    (hBX : ∀ x : X, Fintype.card {f : F // C.x f = x} ≤ B)
    (hBZ : ∀ z : Z, Fintype.card {f : F // C.z f = z} ≤ B)
    (hdegreeX : ∀ q : Q, 2 ≤ incidenceDegree C.HX q)
    (hdegreeZ : ∀ q : Q, 2 ≤ incidenceDegree C.HZ q)
    {V : Type*} (center : XSite C (2 * m + 1) ⊕ ZSite C (2 * m + 1) → V)
    (p : Pauli (Fintype.card (QSite C (2 * m + 1))))
    (hp : p ∈ (codeOfUniquePaths C horth hpaths (2 * m + 1) (by omega)).stabilizer)
    (hsmall : 4 * pauliWeight p < m + 1)
    (hres : (1 + 2 * B) * pauliWeight p < 2 * m + 1) :
    let P := FiniteCSS.namedStarPresentation (HXsub C (2 * m + 1)) (HZsub C (2 * m + 1))
      (physical_matrices_commute_of_unique_paths C horth hpaths (2 * m + 1) (by omega)) center
    ∃ T : Finset (Fin P.generatorCount),
      T.card ≤ 2 * B * pauliWeight p ^ 2 ∧ p = ∑ j ∈ T, P.generator j := by
  obtain ⟨S, hcard, hsum⟩ := exists_small_named_check_set C m B horth hpaths hconnX hconnZ
    hcoverX hcoverZ hBX hBZ hdegreeX hdegreeZ p hp hsmall hres
  obtain ⟨T, hTcard, hTsum⟩ := FiniteCSS.namedStar_sum_retained
    (HXsub C (2 * m + 1)) (HZsub C (2 * m + 1))
    (physical_matrices_commute_of_unique_paths C horth hpaths (2 * m + 1) (by omega)) center S
  exact ⟨T, hTcard.trans_le hcard, hsum.trans hTsum.symm⟩

end Subdivision
end
end FractionalDimension
