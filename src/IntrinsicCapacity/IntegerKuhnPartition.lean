import IntrinsicCapacity.GateGeometricPullback

/-!
# An actual integer Kuhn partition construction

The construction uses an empty one of `(p+1)` residue intervals for the `p`
coordinates.  It is an integer version of selecting a large Kuhn nodal
coordinate, and avoids assuming a triangulation or partition-existence result.
The quantified small-fiber map remains a separate theorem.
-/

namespace CSSHilbert.IntegerKuhnPartition

open CSSHilbert.GateGeometricPullback
open scoped BigOperators

noncomputable section

/-- Side length of the periodic cubic grid. -/
def gridScale (p D : ℕ) : ℕ := (p + 1) * D

/-- Nonnegative residue of an arbitrary integer coordinate. -/
def coordinateResidue (p D : ℕ) (x : ℤ) : ℕ := (x % (gridScale p D : ℤ)).toNat

theorem gridScale_pos (p D : ℕ) (hD : 0 < D) : 0 < gridScale p D :=
  Nat.mul_pos (Nat.succ_pos p) hD

theorem coordinateResidue_lt (p D : ℕ) (hD : 0 < D) (x : ℤ) :
    coordinateResidue p D x < gridScale p D := by
  have hL : (0 : ℤ) < (gridScale p D : ℤ) := by exact_mod_cast gridScale_pos p D hD
  have hr0 := Int.emod_nonneg x (ne_of_gt hL)
  have hrL := Int.emod_lt_of_pos x hL
  dsimp only [coordinateResidue]
  omega

theorem coordinateResidue_cast (p D : ℕ) (hD : 0 < D) (x : ℤ) :
    (coordinateResidue p D x : ℤ) = x % (gridScale p D : ℤ) := by
  have hL : (0 : ℤ) < (gridScale p D : ℤ) := by exact_mod_cast gridScale_pos p D hD
  have hr0 := Int.emod_nonneg x (ne_of_gt hL)
  dsimp only [coordinateResidue]
  omega

/-- Which of the `(p+1)` equal intervals contains a coordinate residue. -/
def residueBucket (p D : ℕ) (hD : 0 < D) (x : ℤ) : Fin (p + 1) :=
  ⟨coordinateResidue p D x / D,
    (Nat.div_lt_iff_lt_mul hD).mpr (coordinateResidue_lt p D hD x)⟩

/-- The empty interval is obtained by finite counting, not assumed. -/
theorem exists_missing_bucket {p : ℕ} (f : Fin p → Fin (p + 1)) :
    ∃ c : Fin (p + 1), ∀ i : Fin p, f i ≠ c := by
  classical
  by_contra h
  have hsurj : Function.Surjective f := by
    intro c
    by_contra hc
    apply h
    refine ⟨c, ?_⟩
    intro i hi
    exact hc ⟨i, hi⟩
  have hcard := Fintype.card_le_of_surjective f hsurj
  simp only [Fintype.card_fin] at hcard
  omega

/-- Every residue lies entirely below or above a missing interval. -/
theorem residue_dichotomy (p D : ℕ) (hD : 0 < D) (x : ℤ) (c : Fin (p + 1))
    (hmiss : residueBucket p D hD x ≠ c) :
    coordinateResidue p D x < c.val * D ∨
      (c.val + 1) * D ≤ coordinateResidue p D x := by
  have hne : coordinateResidue p D x / D ≠ c.val := by
    intro h
    apply hmiss
    exact Fin.ext h
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Or.inl ((Nat.div_lt_iff_lt_mul hD).mp hlt)
  · exact Or.inr ((Nat.le_div_iff_mul_le hD).mp (Nat.succ_le_of_lt hgt))

/-- The Kuhn vertex chosen by rounding across one missing residue interval. -/
def labelAtBucket (p D : ℕ) (x : Lattice p) (c : Fin (p + 1)) : Lattice p :=
  fun i => x i / (gridScale p D : ℤ) +
    if (c.val + 1) * D ≤ coordinateResidue p D (x i) then 1 else 0

/-- The empty interval supplies a uniform gap `D` in the coordinate offsets. -/
theorem labelAtBucket_band (p D : ℕ) (hD : 0 < D) (x : Lattice p)
    (c : Fin (p + 1)) (hmiss : ∀ i : Fin p, residueBucket p D hD (x i) ≠ c)
    (i : Fin p) :
    (((c.val + 1) * D : ℕ) : ℤ) - (gridScale p D : ℤ) ≤
        x i - (gridScale p D : ℤ) * labelAtBucket p D x c i ∧
      x i - (gridScale p D : ℤ) * labelAtBucket p D x c i ≤ ((c.val * D : ℕ) : ℤ) := by
  have hdecomp := Int.emod_add_ediv_mul (x i) (gridScale p D : ℤ)
  rw [mul_comm (x i / (gridScale p D : ℤ)) (gridScale p D : ℤ)] at hdecomp
  rw [← coordinateResidue_cast p D hD (x i)] at hdecomp
  have hdiff : x i - (gridScale p D : ℤ) * (x i / (gridScale p D : ℤ)) =
      (coordinateResidue p D (x i) : ℤ) := by omega
  have hcscale : (c.val + 1) * D ≤ gridScale p D :=
    Nat.mul_le_mul_right D (Nat.succ_le_of_lt c.isLt)
  have hzero : (((c.val + 1) * D : ℕ) : ℤ) - (gridScale p D : ℤ) ≤ 0 := by
    exact sub_nonpos.mpr (by exact_mod_cast hcscale)
  have hstep : c.val * D ≤ (c.val + 1) * D := Nat.mul_le_mul_right D (Nat.le_succ _)
  rcases residue_dichotomy p D hD (x i) c (hmiss i) with hlow | hhigh
  · have hnot : ¬ (c.val + 1) * D ≤ coordinateResidue p D (x i) :=
      not_le_of_gt (hlow.trans_le hstep)
    dsimp only [labelAtBucket]
    simp only [hnot, ite_false, add_zero]
    rw [hdiff]
    exact ⟨hzero.trans (Int.natCast_nonneg _), by exact_mod_cast Nat.le_of_lt hlow⟩
  · dsimp only [labelAtBucket]
    simp only [hhigh, ite_true]
    rw [mul_add, mul_one, sub_add_eq_sub_sub, hdiff]
    constructor
    · exact sub_le_sub_right (by exact_mod_cast hhigh) _
    · have hr := coordinateResidue_lt p D hD (x i)
      have hr' : (coordinateResidue p D (x i) : ℤ) < (gridScale p D : ℤ) := by exact_mod_cast hr
      have hu : (0 : ℤ) ≤ ((c.val * D : ℕ) : ℤ) := Int.natCast_nonneg _
      omega

/-- A vertex with the actual uniform rounding gap. -/
def GoodVertex (p D : ℕ) (x v : Lattice p) : Prop :=
  ∃ c : Fin (p + 1), ∀ i : Fin p,
    (((c.val + 1) * D : ℕ) : ℤ) - (gridScale p D : ℤ) ≤ x i - (gridScale p D : ℤ) * v i ∧
      x i - (gridScale p D : ℤ) * v i ≤ ((c.val * D : ℕ) : ℤ)

/-- Every integer point has a genuinely constructed good Kuhn vertex. -/
theorem exists_goodVertex (p D : ℕ) (hD : 0 < D) (x : Lattice p) :
    ∃ v : Lattice p, GoodVertex p D x v := by
  obtain ⟨c, hc⟩ := exists_missing_bucket (fun i : Fin p => residueBucket p D hD (x i))
  exact ⟨labelAtBucket p D x c, c, labelAtBucket_band p D hD x c hc⟩

end
end CSSHilbert.IntegerKuhnPartition
