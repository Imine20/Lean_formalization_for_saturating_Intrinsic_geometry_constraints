import IntrinsicCapacity.IntegerKuhnPartition

/-! Integer separation of the explicitly constructed Kuhn cells. -/

namespace CSSHilbert.IntegerKuhnPartition

open CSSHilbert.GateGeometricPullback
open scoped BigOperators

noncomputable section
variable {p : ℕ}

/-- Augmented coordinate offsets include the zero coordinate. -/
def vertexOffset (L : ℕ) (x v : Lattice p) : Option (Fin p) → ℤ
  | none => 0
  | some i => x i - (L : ℤ) * v i

/-- Positivity of the integer Kuhn hat, expressed without maxima or sorting. -/
def PositiveVertex (L : ℕ) (x v : Lattice p) : Prop :=
  ∀ i j : Option (Fin p), vertexOffset L x v i - vertexOffset L x v j < (L : ℤ)

/-- The constructed residue band also contains the augmented zero coordinate. -/
theorem GoodVertex.augmented_band {D : ℕ} {x v : Lattice p} (h : GoodVertex p D x v) :
    ∃ c : Fin (p + 1), ∀ i : Option (Fin p),
      (((c.val + 1) * D : ℕ) : ℤ) - (gridScale p D : ℤ) ≤ vertexOffset (gridScale p D) x v i ∧
        vertexOffset (gridScale p D) x v i ≤ ((c.val * D : ℕ) : ℤ) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, ?_⟩
  intro i
  cases i with
  | none =>
      have hbound : (c.val + 1) * D ≤ gridScale p D :=
        Nat.mul_le_mul_right D (Nat.succ_le_of_lt c.isLt)
      constructor
      · exact sub_nonpos.mpr (by exact_mod_cast hbound)
      · exact Int.natCast_nonneg _
  | some i => exact hc i

/-- A good cell's margin survives any nearby displacement whose doubled size
is strictly smaller than the actual empty-interval gap. -/
theorem GoodVertex.positive_near {D δ : ℕ} {x y v : Lattice p}
    (h : GoodVertex p D y v) (hxy : LatticeClose δ x y) (hgap : 2 * δ < D) :
    PositiveVertex (gridScale p D) x v := by
  obtain ⟨c, hc⟩ := h.augmented_band
  have hshift (i : Option (Fin p)) :
      vertexOffset (gridScale p D) y v i - (δ : ℤ) ≤ vertexOffset (gridScale p D) x v i ∧
        vertexOffset (gridScale p D) x v i ≤ vertexOffset (gridScale p D) y v i + (δ : ℤ) := by
    cases i with
    | none =>
        dsimp only [vertexOffset]
        constructor <;> omega
    | some i =>
        have hi := abs_le.mp (hxy i)
        dsimp only [vertexOffset]
        constructor <;> linarith
  have hwidth : ((c.val * D : ℕ) : ℤ) -
      ((((c.val + 1) * D : ℕ) : ℤ) - (gridScale p D : ℤ)) =
      (gridScale p D : ℤ) - (D : ℤ) := by
    push_cast
    ring
  have hgap' : 2 * (δ : ℤ) < (D : ℤ) := by exact_mod_cast hgap
  intro i j
  obtain ⟨hyi0, hyi1⟩ := hc i
  obtain ⟨hyj0, hyj1⟩ := hc j
  obtain ⟨hxi0, hxi1⟩ := hshift i
  obtain ⟨hxj0, hxj1⟩ := hshift j
  linarith

theorem GoodVertex.positive {D : ℕ} {x v : Lattice p} (h : GoodVertex p D x v)
    (hD : 0 < D) : PositiveVertex (gridScale p D) x v := by
  exact h.positive_near (LatticeClose.refl 0 x) (by simpa using hD)

/-- Every positive vertex is within one grid side of the point. -/
theorem PositiveVertex.close {L : ℕ} {x v : Lattice p} (h : PositiveVertex L x v) :
    LatticeClose L x (fun i => (L : ℤ) * v i) := by
  intro i
  have hupper := h (some i) none
  have hlower := h none (some i)
  dsimp only [vertexOffset] at hupper hlower
  apply le_of_lt
  rw [abs_lt]
  constructor <;> linarith

/-- Two positive Kuhn vertices at the same point are coordinatewise comparable. -/
theorem PositiveVertex.comparable {L : ℕ} {x v w : Lattice p}
    (hv : PositiveVertex L x v) (hw : PositiveVertex L x w) :
    (∀ i : Fin p, v i ≤ w i) ∨ (∀ i : Fin p, w i ≤ v i) := by
  classical
  by_cases horder : ∀ i : Fin p, v i ≤ w i
  · exact Or.inl horder
  · right
    push_neg at horder
    obtain ⟨i, hi⟩ := horder
    intro j
    by_contra hj
    have hj' : v j < w j := lt_of_not_ge hj
    have hL : (0 : ℤ) < (L : ℤ) := by
      simpa only [vertexOffset, sub_self] using hv none none
    have hi' : (1 : ℤ) ≤ v i - w i := by omega
    have hj'' : (1 : ℤ) ≤ w j - v j := by omega
    have hiL : (L : ℤ) ≤ (L : ℤ) * (v i - w i) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hi' hL.le
    have hjL : (L : ℤ) ≤ (L : ℤ) * (w j - v j) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hj'' hL.le
    have ha := hv (some j) (some i)
    have hb := hw (some i) (some j)
    dsimp only [vertexOffset] at ha hb
    nlinarith

/-- A coordinate of two positive vertices differs by at most one. -/
theorem PositiveVertex.coordinate_diff_le_one {L : ℕ} {x v w : Lattice p}
    (hv : PositiveVertex L x v) (hw : PositiveVertex L x w) (i : Fin p) :
    w i - v i ≤ 1 := by
  have hL : (0 : ℤ) < (L : ℤ) := by
    simpa only [vertexOffset, sub_self] using hv none none
  have ha := hv (some i) none
  have hb := hw none (some i)
  dsimp only [vertexOffset] at ha hb
  by_contra h
  have hd : (2 : ℤ) ≤ w i - v i := by omega
  have hmul : 2 * (L : ℤ) ≤ (L : ℤ) * (w i - v i) := by
    simpa only [mul_comm 2 (L : ℤ)] using mul_le_mul_of_nonneg_left hd hL.le
  nlinarith

/-- The standard global `(p+1)`-coloring of Kuhn lattice vertices. -/
def vertexColor (p : ℕ) (v : Lattice p) : Fin (p + 1) :=
  residueBucket p 1 (by decide) (∑ i : Fin p, v i)

/-- Equality of colors is literal equality of coordinate-sum residues. -/
theorem vertexColor_eq_implies_sum_mod {v w : Lattice p}
    (h : vertexColor p v = vertexColor p w) :
    (∑ i : Fin p, v i) % ((p + 1 : ℕ) : ℤ) =
      (∑ i : Fin p, w i) % ((p + 1 : ℕ) : ℤ) := by
  have hr : coordinateResidue p 1 (∑ i : Fin p, v i) =
      coordinateResidue p 1 (∑ i : Fin p, w i) := by
    simpa only [vertexColor, residueBucket, Nat.div_one] using congrArg Fin.val h
  have hc := congrArg (fun a : ℕ => (a : ℤ)) hr
  rw [coordinateResidue_cast p 1 (by decide), coordinateResidue_cast p 1 (by decide)] at hc
  simpa only [gridScale, Nat.mul_one] using hc

/-- Within a positive coordinate chain, equal colors force equal vertices. -/
theorem PositiveVertex.eq_of_same_color_of_le {L : ℕ} {x v w : Lattice p}
    (hv : PositiveVertex L x v) (hw : PositiveVertex L x w)
    (horder : ∀ i : Fin p, v i ≤ w i) (hcolor : vertexColor p v = vertexColor p w) :
    v = w := by
  have hnonneg (i : Fin p) : 0 ≤ w i - v i := sub_nonneg.mpr (horder i)
  have hsum0 : (0 : ℤ) ≤ ∑ i : Fin p, (w i - v i) :=
    Finset.sum_nonneg (fun i _ => hnonneg i)
  have hsump : (∑ i : Fin p, (w i - v i)) ≤ (p : ℤ) := by
    calc
      (∑ i : Fin p, (w i - v i)) ≤ ∑ _i : Fin p, (1 : ℤ) :=
        Finset.sum_le_sum (fun i _ => hv.coordinate_diff_le_one hw i)
      _ = (p : ℤ) := by simp
  have hmod : (∑ i : Fin p, (w i - v i)) % ((p + 1 : ℕ) : ℤ) = 0 := by
    rw [Finset.sum_sub_distrib, Int.sub_emod, vertexColor_eq_implies_sum_mod hcolor, sub_self]
    simp
  have hlt : (∑ i : Fin p, (w i - v i)) < ((p + 1 : ℕ) : ℤ) := by
    omega
  have hsum : (∑ i : Fin p, (w i - v i)) = 0 := by
    rw [Int.emod_eq_of_lt hsum0 hlt] at hmod
    exact hmod
  funext i
  have hi : w i - v i ≤ ∑ j : Fin p, (w j - v j) :=
    Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ i)
  rw [hsum] at hi
  have hn := hnonneg i
  omega

/-- The key separation mechanism: no two distinct positive vertices at one
point can have the same global color. -/
theorem PositiveVertex.eq_of_same_color {L : ℕ} {x v w : Lattice p}
    (hv : PositiveVertex L x v) (hw : PositiveVertex L x w)
    (hcolor : vertexColor p v = vertexColor p w) : v = w := by
  rcases hv.comparable hw with horder | horder
  · exact hv.eq_of_same_color_of_le hw horder hcolor
  · exact (hw.eq_of_same_color_of_le hv horder hcolor.symm).symm

/-- A deterministic selection from the actually proved good-vertex existence. -/
def chosenVertex (p D : ℕ) (hD : 0 < D) (x : Lattice p) : Lattice p :=
  Classical.choose (exists_goodVertex p D hD x)

theorem chosenVertex_good (p D : ℕ) (hD : 0 < D) (x : Lattice p) :
    GoodVertex p D x (chosenVertex p D hD x) :=
  Classical.choose_spec (exists_goodVertex p D hD x)

/-- Near points assigned the same color are assigned the same actual vertex. -/
theorem chosenVertex_eq_of_close_same_color (p D δ : ℕ) (hD : 0 < D)
    (hgap : 2 * δ < D) (x y : Lattice p) (hxy : LatticeClose δ x y)
    (hcolor : vertexColor p (chosenVertex p D hD x) = vertexColor p (chosenVertex p D hD y)) :
    chosenVertex p D hD x = chosenVertex p D hD y := by
  exact ((chosenVertex_good p D hD x).positive hD).eq_of_same_color
    ((chosenVertex_good p D hD y).positive_near hxy hgap) hcolor

end
end CSSHilbert.IntegerKuhnPartition
