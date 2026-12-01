import IntrinsicCapacity.BufferedLogicalHierarchy

/-!
# Pulling back explicitly supplied finite lattice pieces

This module takes an explicitly supplied lattice map and finite active pieces.
It proves their geometric pullback, counting, and correctability consequences.
It does NOT prove existence of the quantified small-fiber Lipschitz map or the
separated `(p+1)`-colored lattice partition.  Those two existence theorems remain
separate obligations before the final gate-dependent Theorem 1.1 can be claimed.
-/

namespace CSSHilbert.GateGeometricPullback

open CSSHilbert FractionalDimension CSSHilbert.OperatorSpread
open CSSHilbert.LogicalCodeAction
open GenericStabilizer GenericStabilizer.CoherentPauliLift
open scoped BigOperators

noncomputable section
variable {n p : ℕ}

abbrev Lattice (p : ℕ) := Fin p → ℤ

/-- Closed integer-radius proximity in the actual lattice sup metric. -/
def LatticeClose (r : ℕ) (x y : Lattice p) : Prop :=
  ∀ i : Fin p, |x i - y i| ≤ (r : ℤ)

theorem LatticeClose.refl (r : ℕ) (x : Lattice p) : LatticeClose r x x := by
  intro i
  simp

theorem LatticeClose.symm {r : ℕ} {x y : Lattice p} (h : LatticeClose r x y) :
    LatticeClose r y x := by
  intro i
  simpa only [abs_sub_comm] using h i

theorem LatticeClose.mono {r s : ℕ} {x y : Lattice p}
    (h : LatticeClose r x y) (hrs : r ≤ s) : LatticeClose s x y := by
  intro i
  exact (h i).trans (by exact_mod_cast hrs)

theorem LatticeClose.trans {r s : ℕ} {x y z : Lattice p}
    (hxy : LatticeClose r x y) (hyz : LatticeClose s y z) :
    LatticeClose (r + s) x z := by
  intro i
  calc
    |x i - z i| ≤ |x i - y i| + |y i - z i| := abs_sub_le _ _ _
    _ ≤ (r : ℤ) + (s : ℤ) := add_le_add (hxy i) (hyz i)
    _ = ((r + s : ℕ) : ℤ) := by simp

/-- A genuinely finite lattice ball, constructed from all coordinate offsets. -/
def latticeBall (x : Lattice p) (r : ℕ) : Finset (Lattice p) := by
  classical
  exact Finset.univ.image (fun a : Fin p → Fin (2 * r + 1) =>
    fun i => x i - (r : ℤ) + (a i).val)

@[simp] theorem mem_latticeBall {x y : Lattice p} {r : ℕ} :
    y ∈ latticeBall x r ↔ LatticeClose r x y := by
  classical
  constructor
  · intro h
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h
    intro i
    have ha := (a i).isLt
    dsimp only
    rw [abs_le]
    constructor <;> omega
  · intro h
    let a : Fin p → Fin (2 * r + 1) := fun i =>
      ⟨(y i - x i + (r : ℤ)).toNat, by
        have hi := h i
        rw [abs_le] at hi
        omega⟩
    apply Finset.mem_image.mpr
    refine ⟨a, Finset.mem_univ _, ?_⟩
    funext i
    have hi := h i
    rw [abs_le] at hi
    dsimp only [a]
    omega

/-- Closed lattice neighborhoods of finite pieces are finite unions of actual balls. -/
def latticeNeighborhood (S : Finset (Lattice p)) (r : ℕ) : Finset (Lattice p) := by
  classical
  exact S.biUnion (fun x => latticeBall x r)

@[simp] theorem mem_latticeNeighborhood {S : Finset (Lattice p)} {r : ℕ} {y : Lattice p} :
    y ∈ latticeNeighborhood S r ↔ ∃ x ∈ S, LatticeClose r x y := by
  classical
  simp [latticeNeighborhood]

/-- The exact finite preimage on the actual set of physical qubits. -/
def pullback (φ : Fin n → Lattice p) (S : Finset (Lattice p)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun x => φ x ∈ S)

@[simp] theorem mem_pullback {φ : Fin n → Lattice p} {S : Finset (Lattice p)} {x : Fin n} :
    x ∈ pullback φ S ↔ φ x ∈ S := by
  classical
  simp [pullback]

/-- The actual vertex fiber over one lattice point. -/
def fiber (φ : Fin n → Lattice p) (y : Lattice p) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun x => φ x = y)

/-- Edge Lipschitz bounds accumulate along actual graph walks. -/
theorem latticeClose_of_walk (G : SimpleGraph (Fin n)) (φ : Fin n → Lattice p)
    (hedge : ∀ {x y}, G.Adj x y → LatticeClose 1 (φ x) (φ y))
    {x y : Fin n} (w : G.Walk x y) : LatticeClose w.length (φ x) (φ y) := by
  induction w with
  | nil => exact LatticeClose.refl 0 _
  | @cons x y z hxy w ih =>
      simpa only [SimpleGraph.Walk.length_cons, Nat.add_comm] using (hedge hxy).trans ih

/-- Extended graph distance makes this implication valid even for disconnected graphs. -/
theorem latticeClose_of_edist_le (G : SimpleGraph (Fin n)) (φ : Fin n → Lattice p)
    (hedge : ∀ {x y}, G.Adj x y → LatticeClose 1 (φ x) (φ y))
    {x y : Fin n} {r : ℕ} (h : G.edist x y ≤ (r : ℕ∞)) :
    LatticeClose r (φ x) (φ y) := by
  have hr : G.Reachable x y := SimpleGraph.reachable_of_edist_ne_top
    (ne_of_lt (h.trans_lt (lt_top_iff_ne_top.mpr (ENat.natCast_ne_top r))))
  have hd : G.dist x y ≤ r := by
    rw [← hr.coe_dist_eq_edist] at h
    exact_mod_cast h
  obtain ⟨w, hw⟩ := hr.exists_walk_length_eq_dist
  exact (latticeClose_of_walk G φ hedge w).mono (hw.le.trans hd)

/-- A graph buffer maps into the corresponding lattice buffer. -/
theorem neighborhood_pullback_subset (G : SimpleGraph (Fin n)) (φ : Fin n → Lattice p)
    (hedge : ∀ {x y}, G.Adj x y → LatticeClose 1 (φ x) (φ y))
    (S : Finset (Lattice p)) (r : ℕ) :
    graphNeighborhood G (pullback φ S) r ⊆ pullback φ (latticeNeighborhood S r) := by
  intro x hx
  obtain ⟨y, hy, hyx⟩ := mem_graphNeighborhood.mp hx
  exact mem_pullback.mpr (mem_latticeNeighborhood.mpr
    ⟨φ y, mem_pullback.mp hy, latticeClose_of_edist_le G φ hedge hyx⟩)

/-- Fiber counting preserves a real-valued bound, so no ceiling changes the final constant. -/
theorem pullback_card_le (φ : Fin n → Lattice p) (F : ℝ)
    (hfiber : ∀ y : Lattice p, ((fiber φ y).card : ℝ) ≤ F) (S : Finset (Lattice p)) :
    ((pullback φ S).card : ℝ) ≤ (S.card : ℝ) * F := by
  classical
  have heq : pullback φ S = S.biUnion (fiber φ) := by
    ext x
    simp [pullback, fiber]
  rw [heq]
  calc
    ((S.biUnion (fiber φ)).card : ℝ) ≤ (∑ y ∈ S, (fiber φ y).card : ℕ) := by
      exact_mod_cast Finset.card_biUnion_le
    _ = ∑ y ∈ S, ((fiber φ y).card : ℝ) := by simp
    _ ≤ ∑ _y ∈ S, F := Finset.sum_le_sum (fun y _ => hfiber y)
    _ = (S.card : ℝ) * F := by simp

/-- The physical size of a buffered piece follows from its lattice size and the fibers. -/
theorem neighborhood_pullback_card_le (G : SimpleGraph (Fin n)) (φ : Fin n → Lattice p)
    (hedge : ∀ {x y}, G.Adj x y → LatticeClose 1 (φ x) (φ y))
    (F : ℝ) (hfiber : ∀ y : Lattice p, ((fiber φ y).card : ℝ) ≤ F)
    (S : Finset (Lattice p)) (b M : ℕ)
    (hM : (latticeNeighborhood S b).card ≤ M) :
    ((graphNeighborhood G (pullback φ S) b).card : ℝ) ≤ (M : ℝ) * F := by
  have hF : 0 ≤ F := (Nat.cast_nonneg (fiber φ (0 : Lattice p)).card).trans (hfiber 0)
  calc
    ((graphNeighborhood G (pullback φ S) b).card : ℝ) ≤
        ((pullback φ (latticeNeighborhood S b)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card (neighborhood_pullback_subset G φ hedge S b)
    _ ≤ ((latticeNeighborhood S b).card : ℝ) * F := pullback_card_le φ F hfiber _
    _ ≤ (M : ℝ) * F := mul_le_mul_of_nonneg_right (by exact_mod_cast hM) hF

/-- Separated target pieces have disjoint, nonadjacent physical graph buffers. -/
theorem separated_pullback_buffers (G : SimpleGraph (Fin n)) (φ : Fin n → Lattice p)
    (hedge : ∀ {x y}, G.Adj x y → LatticeClose 1 (φ x) (φ y))
    (S T : Finset (Lattice p)) (b : ℕ)
    (hsep : ∀ s ∈ S, ∀ t ∈ T, ¬ LatticeClose (2 * b + 1) s t) :
    Disjoint (graphNeighborhood G (pullback φ S) b) (graphNeighborhood G (pullback φ T) b) ∧
      ∀ x ∈ graphNeighborhood G (pullback φ S) b,
        ∀ y ∈ graphNeighborhood G (pullback φ T) b, ¬ G.Adj x y := by
  constructor
  · apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨s, hs, hsx⟩ := mem_graphNeighborhood.mp hx
    obtain ⟨t, ht, htx⟩ := mem_graphNeighborhood.mp hy
    apply hsep (φ s) (mem_pullback.mp hs) (φ t) (mem_pullback.mp ht)
    exact ((latticeClose_of_edist_le G φ hedge hsx).trans
      (latticeClose_of_edist_le G φ hedge htx).symm).mono (by omega)
  · intro x hx y hy hxy
    obtain ⟨s, hs, hsx⟩ := mem_graphNeighborhood.mp hx
    obtain ⟨t, ht, hty⟩ := mem_graphNeighborhood.mp hy
    apply hsep (φ s) (mem_pullback.mp hs) (φ t) (mem_pullback.mp ht)
    exact (((latticeClose_of_edist_le G φ hedge hsx).trans (hedge hxy)).trans
      (latticeClose_of_edist_le G φ hedge hty).symm).mono (by omega)

/-- Actual graph neighborhoods distribute over a finite union of regions. -/
theorem graphNeighborhood_biUnion {ι : Type*} (G : SimpleGraph (Fin n))
    (I : Finset ι) (A : ι → Finset (Fin n)) (b : ℕ) :
    graphNeighborhood G (I.biUnion A) b = I.biUnion (fun i => graphNeighborhood G (A i) b) := by
  classical
  ext x
  simp only [mem_graphNeighborhood, Finset.mem_biUnion]
  constructor
  · rintro ⟨y, ⟨i, hi, hy⟩, hyx⟩
    exact ⟨i, hi, y, hy, hyx⟩
  · rintro ⟨i, hi, y, hy, hyx⟩
    exact ⟨y, ⟨i, hi, hy⟩, hyx⟩

/-- Finite separated unions are correctable for the actual possibly redundant
stabilizer generating presentation. -/
theorem correctable_biUnion {C : BinaryStabilizer n} (presentation : GeneratingPresentation C)
    {ι : Type*} (I : Finset ι) (A : ι → Finset (Fin n))
    (hcorr : ∀ i ∈ I, C.Correctable (A i))
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (A i) (A j) ∧
      ∀ x ∈ A i, ∀ y ∈ A j, ¬ presentation.graph.Adj x y) :
    C.Correctable (I.biUnion A) := by
  classical
  revert hcorr hsep
  induction I using Finset.induction_on with
  | empty =>
      intro hcorr hsep
      simp only [Finset.biUnion_empty]
      intro p hp hc
      have hp0 : p = 0 := by
        apply Prod.ext
        · funext i
          exact (hp i (by simp)).1
        · funext i
          exact (hp i (by simp)).2
      simpa only [hp0] using C.stabilizer.zero_mem
  | @insert i I hi ih =>
      intro hcorr hsep
      rw [Finset.biUnion_insert]
      have hI : C.Correctable (I.biUnion A) := ih
        (fun j hj => hcorr j (Finset.mem_insert_of_mem hj))
        (fun j hj k hk hne => hsep j (Finset.mem_insert_of_mem hj)
          k (Finset.mem_insert_of_mem hk) hne)
      apply presentation.correctable_union_of_separated (hcorr i (Finset.mem_insert_self _ _)) hI
      · apply Finset.disjoint_left.mpr
        intro x hxi hxI
        obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hxI
        have hne : i ≠ j := by intro he; subst j; exact hi hj
        exact Finset.disjoint_left.mp
          (hsep i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj) hne).1 hxi hxj
      · intro x hxi y hyI
        obtain ⟨j, hj, hyj⟩ := Finset.mem_biUnion.mp hyI
        have hne : i ≠ j := by intro he; subst j; exact hi hj
        exact (hsep i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj) hne).2
          x hxi y hyj

/-- A color region is the union of the preimages of its finite active pieces. -/
def colorRegion {ι : Type*} [Fintype ι] (φ : Fin n → Lattice p)
    (pieces : ι → Finset (Lattice p)) (color : ι → ℕ) (c : ℕ) : Finset (Fin n) := by
  classical
  exact (Finset.univ.filter (fun i => color i = c)).biUnion (fun i => pullback φ (pieces i))

@[simp] theorem mem_colorRegion {ι : Type*} [Fintype ι] {φ : Fin n → Lattice p}
    {pieces : ι → Finset (Lattice p)} {color : ι → ℕ} {c : ℕ} {x : Fin n} :
    x ∈ colorRegion φ pieces color c ↔ ∃ i, color i = c ∧ φ x ∈ pieces i := by
  classical
  simp [colorRegion]

/-- Fiber bounds and separated finite target pieces make each buffered color
correctable whenever the actual distance exceeds their derived size bound. -/
theorem color_buffer_correctable {C : BinaryStabilizer n}
    (presentation : GeneratingPresentation C) (φ : Fin n → Lattice p)
    (hedge : ∀ {x y}, presentation.graph.Adj x y → LatticeClose 1 (φ x) (φ y))
    (F : ℝ) (hfiber : ∀ y : Lattice p, ((fiber φ y).card : ℝ) ≤ F)
    {ι : Type*} [Fintype ι] (pieces : ι → Finset (Lattice p)) (color : ι → ℕ)
    (b M : ℕ) (hsize : ∀ i, (latticeNeighborhood (pieces i) b).card ≤ M)
    (hsep : ∀ i j, i ≠ j → color i = color j →
      ∀ s ∈ pieces i, ∀ t ∈ pieces j, ¬ LatticeClose (2 * b + 1) s t)
    (d : ℕ) (hd : C.DistanceAtLeast d) (hsmall : (M : ℝ) * F < (d : ℝ)) (c : ℕ) :
    C.Correctable (graphNeighborhood presentation.graph (colorRegion φ pieces color c) b) := by
  classical
  rw [colorRegion, graphNeighborhood_biUnion]
  apply correctable_biUnion presentation
  · intro i hi
    apply C.correctable_of_card_lt_distance d hd
    have hc := neighborhood_pullback_card_le presentation.graph φ hedge F hfiber (pieces i) b M (hsize i)
    exact_mod_cast hc.trans_lt hsmall
  · intro i hi j hj hij
    have hcol : color i = color j := (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm
    exact separated_pullback_buffers presentation.graph φ hedge (pieces i) (pieces j) b
      (hsep i j hij hcol)

/-- Conditional geometric gate bound for an explicitly supplied edge-Lipschitz
map and finite colored pieces.  This is not the missing quantified map or
partition-existence theorem, and cannot by itself replace manuscript Theorem 1.1. -/
theorem gate_distance_bound_of_finite_pieces {C : BinaryStabilizer n}
    (L : CoherentPauliLift C) (presentation : GeneratingPresentation C)
    (φ : Fin n → Lattice p)
    (hedge : ∀ {x y}, presentation.graph.Adj x y → LatticeClose 1 (φ x) (φ y))
    (F : ℝ) (hfiber : ∀ y : Lattice p, ((fiber φ y).card : ℝ) ≤ F)
    {ι : Type*} [Fintype ι] (pieces : ι → Finset (Lattice p)) (color : ι → ℕ)
    (q b M : ℕ) (hq : 1 ≤ q)
    (hcolors : ∀ i, color i ≤ q) (hcover : ∀ x : Fin n, ∃ i, φ x ∈ pieces i)
    (hsize : ∀ i, (latticeNeighborhood (pieces i) b).card ≤ M)
    (hsep : ∀ i j, i ≠ j → color i = color j →
      ∀ s ∈ pieces i, ∀ t ∈ pieces j, ¬ LatticeClose (2 * b + 1) s t)
    (U : CodeGate L) (r : ℕ) (hspread : SpreadAtMost presentation.graph r U.val)
    (hradii : ∀ j < q, 2 ^ j * r ≤ b)
    (hgate : ¬ CliffordHierarchy L q U)
    (d : ℕ) (hd : C.DistanceAtLeast d) : (d : ℝ) ≤ (M : ℝ) * F := by
  classical
  by_contra hbound
  have hsmall : (M : ℝ) * F < (d : ℝ) := lt_of_not_ge hbound
  have hcorrect (c : ℕ) : C.Correctable
      (graphNeighborhood presentation.graph (colorRegion φ pieces color c) b) :=
    color_buffer_correctable presentation φ hedge F hfiber pieces color b M hsize hsep d hd hsmall c
  have hR : C.Correctable (colorRegion φ pieces color 0) :=
    (hcorrect 0).mono (subset_graphNeighborhood _ _ _)
  have hbuffers : ∀ j < q, C.Correctable
      (graphNeighborhood presentation.graph (colorRegion φ pieces color (j + 1)) (2 ^ j * r)) := by
    intro j hj
    exact (hcorrect (j + 1)).mono (graphNeighborhood_mono (fun _ hx => hx) (hradii j hj))
  have hcover' : ∀ x ∈ (Finset.univ : Finset (Fin n)),
      x ∈ colorRegion φ pieces color 0 ∨
        ∃ j < q, x ∈ colorRegion φ pieces color (j + 1) := by
    intro x hx
    obtain ⟨i, hi⟩ := hcover x
    cases hci : color i with
    | zero => exact Or.inl (mem_colorRegion.mpr ⟨i, hci, hi⟩)
    | succ j =>
        have hle := hcolors i
        exact Or.inr ⟨j, by omega, mem_colorRegion.mpr ⟨i, hci, hi⟩⟩
  apply hgate
  exact buffered_hierarchy L presentation.graph q hq U Finset.univ
    (colorRegion φ pieces color 0) (fun j => colorRegion φ pieces color (j + 1)) r
    (supported_univ _) hspread hR hbuffers hcover'

end
end CSSHilbert.GateGeometricPullback
