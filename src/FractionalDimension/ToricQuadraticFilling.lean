import FractionalDimension.ToricEndpointBallCounts

/-!
# Quadratic toric fillings by row and column normalization

A small boundary allows a constant row and a constant column. Subtracting
their common value confines the filling to the product of the nonconstant
rows and columns. Each such slice meets the actual boundary support, so its
cardinality is at most the boundary weight. This proves a quadratic filling
bound for both plaquette boundaries and vertex cuts.
-/

namespace FractionalDimension.ToricQuadraticFilling

open QuantumInformation.Stabilizer.Lattice
open ToricEndpointBallCounts

variable (L : ℕ) [Fact (2 ≤ L)]

private theorem add_eq_zero_iff_eq (a b : F2) : a + b = 0 ↔ a = b := by
  constructor
  · intro h
    exact add_right_cancel (h.trans (CharTwo.add_self_eq_zero b).symm)
  · rintro rfl
    exact CharTwo.add_self_eq_zero _

/-- Invariance under cyclic predecessor implies constancy. -/
theorem constant_of_prev {α : Type*} (f : Fin L → α)
    (h : ∀ a, f a = f (prev L a)) (a b : Fin L) : f a = f b := by
  have he {u v : Fin L} (huv : (periodicGraph L).Adj u v) : f u = f v := by
    rcases huv.2 with huv | huv | huv
    · rw [huv]
    · rw [← huv]
      have hh := h (next L u)
      rw [prev_next] at hh
      exact hh.symm
    · rw [← huv]
      exact h u
  have hw {u v : Fin L} (p : (periodicGraph L).Walk u v) : f u = f v := by
    induction p with
    | nil => rfl
    | cons h p ih => exact (he h).trans ih
  obtain ⟨p⟩ := periodicGraph_connected L a b
  exact hw p

theorem constant_of_next {α : Type*} (f : Fin L → α)
    (h : ∀ a, f a = f (next L a)) (a b : Fin L) : f a = f b := by
  apply constant_of_prev L f
  intro x
  have hh := h (prev L x)
  rw [next_prev] at hh
  exact hh.symm

noncomputable def varyingRows (f : C2 L) : Finset (Fin L) := by
  classical
  exact Finset.univ.filter (fun y => ∃ a b : Fin L, f (a, y) ≠ f (b, y))

noncomputable def varyingCols (f : C2 L) : Finset (Fin L) := by
  classical
  exact Finset.univ.filter (fun x => ∃ a b : Fin L, f (x, a) ≠ f (x, b))

@[simp] theorem mem_varyingRows (f : C2 L) (y : Fin L) :
    y ∈ varyingRows L f ↔ ∃ a b : Fin L, f (a, y) ≠ f (b, y) := by
  classical
  simp [varyingRows]

@[simp] theorem mem_varyingCols (f : C2 L) (x : Fin L) :
    x ∈ varyingCols L f ↔ ∃ a b : Fin L, f (x, a) ≠ f (x, b) := by
  classical
  simp [varyingCols]

theorem row_constant (f : C2 L) {y : Fin L} (hy : y ∉ varyingRows L f) (a b : Fin L) :
    f (a, y) = f (b, y) := by
  by_contra h
  exact hy ((mem_varyingRows L f y).mpr ⟨a, b, h⟩)

theorem col_constant (f : C2 L) {x : Fin L} (hx : x ∉ varyingCols L f) (a b : Fin L) :
    f (x, a) = f (x, b) := by
  by_contra h
  exact hx ((mem_varyingCols L f x).mpr ⟨a, b, h⟩)

/-- Distinct slices with an occupied edge inject into the actual edge support. -/
theorem slices_card_le_weight (S : Finset (Fin L)) (d : C1 L)
    (e : Fin L × Fin L → EdgeIdx L) (he : Function.Injective e)
    (hw : ∀ y ∈ S, ∃ x : Fin L, d (e (x, y)) ≠ 0) : S.card ≤ edgeWeight d := by
  classical
  choose x hx using (fun y : S => hw y.val y.property)
  let f : S → edgeSupport d := fun y =>
    ⟨e (x y, y.val), (mem_edgeSupport d _).mpr (hx y)⟩
  have hf : Function.Injective f := by
    intro a b hab
    have hpair := he (congrArg (fun z : edgeSupport d => z.val) hab)
    exact Subtype.ext (congrArg Prod.snd hpair)
  have hc := Nat.card_le_card_of_injective f hf
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe, edgeWeight] using hc

/-- Every nonconstant row has a nonzero vertical plaquette-boundary edge. -/
theorem varyingRows_le_boundary (f : C2 L) :
    (varyingRows L f).card ≤ edgeWeight (toricBoundary2 L f) := by
  apply slices_card_le_weight L (varyingRows L f) (toricBoundary2 L f)
    (fun xy => EdgeIdx.v xy.1 xy.2)
  · intro a b h
    exact Prod.ext (EdgeIdx.v.inj h).1 (EdgeIdx.v.inj h).2
  · intro y hy
    by_contra hn
    push_neg at hn
    have hc (a b : Fin L) : f (a, y) = f (b, y) := by
      apply constant_of_prev L (fun x => f (x, y))
      intro x
      exact (add_eq_zero_iff_eq _ _).mp (hn x)
    obtain ⟨a, b, hab⟩ := (mem_varyingRows L f y).mp hy
    exact hab (hc a b)

/-- Every nonconstant column has a nonzero horizontal plaquette-boundary edge. -/
theorem varyingCols_le_boundary (f : C2 L) :
    (varyingCols L f).card ≤ edgeWeight (toricBoundary2 L f) := by
  apply slices_card_le_weight L (varyingCols L f) (toricBoundary2 L f)
    (fun yx => EdgeIdx.h yx.2 yx.1)
  · intro a b h
    exact Prod.ext (EdgeIdx.h.inj h).2 (EdgeIdx.h.inj h).1
  · intro x hx
    by_contra hn
    push_neg at hn
    have hc (a b : Fin L) : f (x, a) = f (x, b) := by
      apply constant_of_prev L (fun y => f (x, y))
      intro y
      exact (add_eq_zero_iff_eq _ _).mp (hn y)
    obtain ⟨a, b, hab⟩ := (mem_varyingCols L f x).mp hx
    exact hab (hc a b)

/-- Every nonconstant row has a nonzero horizontal cut edge. -/
theorem varyingRows_le_cut (f : C0 L) :
    (varyingRows L f).card ≤ edgeWeight (toricVertexCutMap L f) := by
  apply slices_card_le_weight L (varyingRows L f) (toricVertexCutMap L f)
    (fun xy => EdgeIdx.h xy.1 xy.2)
  · intro a b h
    exact Prod.ext (EdgeIdx.h.inj h).1 (EdgeIdx.h.inj h).2
  · intro y hy
    by_contra hn
    push_neg at hn
    have hc (a b : Fin L) : f (a, y) = f (b, y) := by
      apply constant_of_next L (fun x => f (x, y))
      intro x
      exact (add_eq_zero_iff_eq _ _).mp (hn x)
    obtain ⟨a, b, hab⟩ := (mem_varyingRows L f y).mp hy
    exact hab (hc a b)

/-- Every nonconstant column has a nonzero vertical cut edge. -/
theorem varyingCols_le_cut (f : C0 L) :
    (varyingCols L f).card ≤ edgeWeight (toricVertexCutMap L f) := by
  apply slices_card_le_weight L (varyingCols L f) (toricVertexCutMap L f)
    (fun yx => EdgeIdx.v yx.2 yx.1)
  · intro a b h
    exact Prod.ext (EdgeIdx.v.inj h).2 (EdgeIdx.v.inj h).1
  · intro x hx
    by_contra hn
    push_neg at hn
    have hc (a b : Fin L) : f (x, a) = f (x, b) := by
      apply constant_of_next L (fun y => f (x, y))
      intro y
      exact (add_eq_zero_iff_eq _ _).mp (hn y)
    obtain ⟨a, b, hab⟩ := (mem_varyingCols L f x).mp hx
    exact hab (hc a b)

noncomputable def coefficientWeight (f : C2 L) : ℕ := by
  classical
  exact (Finset.univ.filter (fun p => f p ≠ 0)).card

private theorem exists_missing (S : Finset (Fin L)) (hS : S.card < L) :
    ∃ x : Fin L, x ∉ S := by
  classical
  by_contra h
  push_neg at h
  have heq : S = Finset.univ := Finset.eq_univ_iff_forall.mpr h
  rw [heq, Finset.card_univ, Fintype.card_fin] at hS
  omega

/-- Constant normalization confines support to the product of the varying slices. -/
theorem exists_normalized_area (f : C2 L)
    (hrows : (varyingRows L f).card < L) (hcols : (varyingCols L f).card < L) :
    ∃ c : F2, coefficientWeight L (fun p => f p + c) ≤
      (varyingCols L f).card * (varyingRows L f).card := by
  classical
  obtain ⟨x0, hx0⟩ := exists_missing L (varyingCols L f) hcols
  obtain ⟨y0, hy0⟩ := exists_missing L (varyingRows L f) hrows
  let c := f (x0, y0)
  refine ⟨c, ?_⟩
  have hsub : Finset.univ.filter (fun p => f p + c ≠ 0) ⊆
      (varyingCols L f).product (varyingRows L f) := by
    intro p hp
    have hne := (Finset.mem_filter.mp hp).2
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · by_contra hx
      have heq : f p = c := (col_constant L f hx p.2 y0).trans
        (row_constant L f hy0 p.1 x0)
      exact hne (by rw [heq]; exact CharTwo.add_self_eq_zero c)
    · by_contra hy
      have heq : f p = c := (row_constant L f hy p.1 x0).trans
        (col_constant L f hx0 p.2 y0)
      exact hne (by rw [heq]; exact CharTwo.add_self_eq_zero c)
  calc
    coefficientWeight L (fun p => f p + c) ≤
        ((varyingCols L f).product (varyingRows L f)).card := Finset.card_le_card hsub
    _ = (varyingCols L f).card * (varyingRows L f).card := Finset.card_product _ _

private theorem add_constant_pair (a b c : F2) : (a + c) + (b + c) = a + b := by
  calc
    _ = (a + b) + (c + c) := by abel
    _ = a + b := by rw [CharTwo.add_self_eq_zero, add_zero]

/-- A small primal boundary has a filling with at most its squared edge weight. -/
theorem exists_quadratic_boundary_filling (f : C2 L)
    (hw : edgeWeight (toricBoundary2 L f) < L) :
    ∃ g : C2 L, toricBoundary2 L g = toricBoundary2 L f ∧
      coefficientWeight L g ≤ (edgeWeight (toricBoundary2 L f)) ^ 2 := by
  have hr := varyingRows_le_boundary L f
  have hc := varyingCols_le_boundary L f
  obtain ⟨c, harea⟩ := exists_normalized_area L f (hr.trans_lt hw) (hc.trans_lt hw)
  refine ⟨fun p => f p + c, ?_, ?_⟩
  · funext e
    cases e <;> exact add_constant_pair _ _ _
  · exact harea.trans (by simpa only [pow_two] using Nat.mul_le_mul hc hr)

/-- The identical quadratic bound holds for dual plaquette fillings (vertex cuts). -/
theorem exists_quadratic_cut_filling (f : C0 L)
    (hw : edgeWeight (toricVertexCutMap L f) < L) :
    ∃ g : C0 L, toricVertexCutMap L g = toricVertexCutMap L f ∧
      coefficientWeight L g ≤ (edgeWeight (toricVertexCutMap L f)) ^ 2 := by
  have hr := varyingRows_le_cut L f
  have hc := varyingCols_le_cut L f
  obtain ⟨c, harea⟩ := exists_normalized_area L f (hr.trans_lt hw) (hc.trans_lt hw)
  refine ⟨fun p => f p + c, ?_, ?_⟩
  · funext e
    cases e <;> exact add_constant_pair _ _ _
  · exact harea.trans (by simpa only [pow_two] using Nat.mul_le_mul hc hr)

end FractionalDimension.ToricQuadraticFilling
