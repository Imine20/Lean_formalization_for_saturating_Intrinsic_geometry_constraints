import IntrinsicCapacity.IntegerKuhnSeparation

/-!
# Actual finite colored Kuhn pieces and their buffered size

Every piece is explicitly constructed as a finite lattice ball filtered by the
proved deterministic good-vertex selector.  The separation and buffer-cardinality
bounds are derived.  For a finite physical graph only the actually encountered
vertices are retained.  The final theorem in this module still takes the actual
small-fiber edge-Lipschitz map as an input; that map's quantified existence has
not been replaced by a gate-bound assumption.
-/

namespace CSSHilbert.IntegerKuhnPartition

open CSSHilbert FractionalDimension CSSHilbert.OperatorSpread
open CSSHilbert.GateGeometricPullback CSSHilbert.LogicalCodeAction
open GenericStabilizer GenericStabilizer.CoherentPauliLift
open scoped BigOperators

noncomputable section
variable {n p : ℕ}

/-- The constructed lattice cell attached to a grid vertex. -/
def piece (p D : ℕ) (hD : 0 < D) (v : Lattice p) : Finset (Lattice p) := by
  classical
  exact (latticeBall (fun i => (gridScale p D : ℤ) * v i) (gridScale p D)).filter
    (fun x => chosenVertex p D hD x = v)

/-- The finite-cell definition captures every selected lattice point. -/
@[simp] theorem mem_piece {D : ℕ} {hD : 0 < D} {v x : Lattice p} :
    x ∈ piece p D hD v ↔ chosenVertex p D hD x = v := by
  classical
  constructor
  · intro hx
    exact (Finset.mem_filter.mp hx).2
  · intro hx
    apply Finset.mem_filter.mpr
    refine ⟨mem_latticeBall.mpr ?_, hx⟩
    have hc := ((chosenVertex_good p D hD x).positive hD).close
    rw [hx] at hc
    exact hc.symm

/-- Every lattice point lies in its constructed cell. -/
theorem piece_cover (p D : ℕ) (hD : 0 < D) (x : Lattice p) :
    x ∈ piece p D hD (chosenVertex p D hD x) := mem_piece.mpr rfl

/-- Distinct constructed cells of one color are separated by the actual gap. -/
theorem piece_separated (p D δ : ℕ) (hD : 0 < D) (hgap : 2 * δ < D)
    (v w : Lattice p) (hvw : v ≠ w) (hcolor : vertexColor p v = vertexColor p w)
    (x : Lattice p) (hx : x ∈ piece p D hD v)
    (y : Lattice p) (hy : y ∈ piece p D hD w) : ¬ LatticeClose δ x y := by
  intro hxy
  apply hvw
  have hcol : vertexColor p (chosenVertex p D hD x) = vertexColor p (chosenVertex p D hD y) := by
    rw [mem_piece.mp hx, mem_piece.mp hy]
    exact hcolor
  have he := chosenVertex_eq_of_close_same_color p D δ hD hgap x y hxy hcol
  simpa only [mem_piece.mp hx, mem_piece.mp hy] using he

/-- The number of points in a genuine integer sup-metric ball. -/
theorem latticeBall_card_le (x : Lattice p) (r : ℕ) :
    (latticeBall x r).card ≤ (2 * r + 1) ^ p := by
  classical
  calc
    (latticeBall x r).card ≤ (Finset.univ : Finset (Fin p → Fin (2 * r + 1))).card :=
      Finset.card_image_le
    _ = (2 * r + 1) ^ p := by simp

/-- The buffered cell stays in the buffered cube about its actual grid vertex. -/
theorem neighborhood_piece_subset_ball (p D : ℕ) (hD : 0 < D) (v : Lattice p) (b : ℕ) :
    latticeNeighborhood (piece p D hD v) b ⊆
      latticeBall (fun i => (gridScale p D : ℤ) * v i) (gridScale p D + b) := by
  intro x hx
  obtain ⟨y, hy, hyx⟩ := mem_latticeNeighborhood.mp hx
  have hyball := (Finset.mem_filter.mp hy).1
  exact mem_latticeBall.mpr ((mem_latticeBall.mp hyball).trans hyx)

theorem neighborhood_piece_card_le (p D : ℕ) (hD : 0 < D) (v : Lattice p) (b : ℕ) :
    (latticeNeighborhood (piece p D hD v) b).card ≤ (2 * (gridScale p D + b) + 1) ^ p :=
  (Finset.card_le_card (neighborhood_piece_subset_ball p D hD v b)).trans (latticeBall_card_le _ _)

/-- The scale choice retains exactly the manuscript's stated buffered count. -/
def bufferGap (p b : ℕ) : ℕ := 8 * p * (b + 1)

def latticePieceBound (p b : ℕ) : ℕ := (16 * p * (p + 1) * (b + 1) + 2 * b + 1) ^ p

theorem bufferGap_margin (p b : ℕ) (hp : 1 ≤ p) : 2 * (2 * b + 1) < bufferGap p b := by
  have hp8 : 8 ≤ 8 * p := by omega
  have hm := Nat.mul_le_mul_right (b + 1) hp8
  dsimp only [bufferGap]
  omega

theorem bufferGap_pos (p b : ℕ) (hp : 1 ≤ p) : 0 < bufferGap p b :=
  lt_of_le_of_lt (Nat.zero_le _) (bufferGap_margin p b hp)

/-- The exact manuscript constant `M_p(b)` bounds every actual buffered piece. -/
theorem piece_buffer_card_bound (p b : ℕ) (hp : 1 ≤ p) (v : Lattice p) :
    (latticeNeighborhood (piece p (bufferGap p b) (bufferGap_pos p b hp) v) b).card ≤
      latticePieceBound p b := by
  have h := neighborhood_piece_card_le p (bufferGap p b) (bufferGap_pos p b hp) v b
  have he : 2 * (gridScale p (bufferGap p b) + b) + 1 =
      16 * p * (p + 1) * (b + 1) + 2 * b + 1 := by
    dsimp only [gridScale, bufferGap]
    ring
  simpa only [he, latticePieceBound] using h

/-- Only cells meeting the image of the actual finite graph are kept. -/
def activeVertices (p D : ℕ) (hD : 0 < D) (φ : Fin n → Lattice p) : Finset (Lattice p) := by
  classical
  exact Finset.univ.image (fun x => chosenVertex p D hD (φ x))

abbrev ActiveVertex (p D : ℕ) (hD : 0 < D) (φ : Fin n → Lattice p) :=
  ↥(activeVertices p D hD φ)

def activePiece (p D : ℕ) (hD : 0 < D) (φ : Fin n → Lattice p)
    (v : ActiveVertex p D hD φ) : Finset (Lattice p) := piece p D hD v.val

def activeColor (p D : ℕ) (hD : 0 < D) (φ : Fin n → Lattice p)
    (v : ActiveVertex p D hD φ) : ℕ := (vertexColor p v.val).val

theorem activeColor_le (p D : ℕ) (hD : 0 < D) (φ : Fin n → Lattice p)
    (v : ActiveVertex p D hD φ) : activeColor p D hD φ v ≤ p := by
  exact Nat.le_of_lt_succ (vertexColor p v.val).isLt

/-- The finite active collection really covers the image, without an assumed partition. -/
theorem active_cover (p D : ℕ) (hD : 0 < D) (φ : Fin n → Lattice p) (x : Fin n) :
    ∃ v : ActiveVertex p D hD φ, φ x ∈ activePiece p D hD φ v := by
  classical
  refine ⟨⟨chosenVertex p D hD (φ x), ?_⟩, ?_⟩
  · exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
  · exact piece_cover p D hD (φ x)

theorem active_separated (p D δ : ℕ) (hD : 0 < D) (hgap : 2 * δ < D)
    (φ : Fin n → Lattice p) (v w : ActiveVertex p D hD φ) (hvw : v ≠ w)
    (hcolor : activeColor p D hD φ v = activeColor p D hD φ w) :
    ∀ x ∈ activePiece p D hD φ v, ∀ y ∈ activePiece p D hD φ w, ¬ LatticeClose δ x y := by
  apply piece_separated p D δ hD hgap v.val w.val
  · intro h
    exact hvw (Subtype.ext h)
  · exact Fin.ext hcolor

/-- With the actual partition now constructed, only the quantified lattice-map
existence remains outside this geometric gate bound. -/
theorem gate_distance_bound_of_map {C : BinaryStabilizer n}
    (L : CoherentPauliLift C) (presentation : GeneratingPresentation C)
    (p : ℕ) (hp : 1 ≤ p) (φ : Fin n → Lattice p)
    (hedge : ∀ {x y}, presentation.graph.Adj x y → LatticeClose 1 (φ x) (φ y))
    (F : ℝ) (hfiber : ∀ y : Lattice p, ((fiber φ y).card : ℝ) ≤ F)
    (b : ℕ) (U : CodeGate L) (r : ℕ) (hspread : SpreadAtMost presentation.graph r U.val)
    (hradii : ∀ j < p, 2 ^ j * r ≤ b) (hgate : ¬ CliffordHierarchy L p U)
    (d : ℕ) (hd : C.DistanceAtLeast d) : (d : ℝ) ≤ (latticePieceBound p b : ℝ) * F := by
  let D := bufferGap p b
  have hD : 0 < D := bufferGap_pos p b hp
  exact gate_distance_bound_of_finite_pieces L presentation φ hedge F hfiber
    (activePiece p D hD φ) (activeColor p D hD φ) p b (latticePieceBound p b) hp
    (activeColor_le p D hD φ) (active_cover p D hD φ)
    (fun v => piece_buffer_card_bound p b hp v.val)
    (active_separated p D (2 * b + 1) hD (bufferGap_margin p b hp) φ)
    U r hspread hradii hgate d hd

end
end CSSHilbert.IntegerKuhnPartition
