import FractionalDimension.ToricEndpointBallCounts
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod

/-!
# Signed periodic displacement and upper toric ball counts

Cyclic displacement is represented by an integer multiple of the cyclic
unit, not by subtracting the nonperiodic `Fin.val` representatives.  A walk
of length r has displacement in [-r,r], even across the wrap edge.
-/

namespace FractionalDimension.ToricPeriodicMetric

open QuantumInformation
open QuantumInformation.StabilizerGroup.ToricCodeN
open ToricEndpointCode ToricEndpointGeometry ToricEndpointBallCounts

variable (L : ℕ) [Fact (2 ≤ L)]

local instance : NeZero L := ⟨by have h : 2 ≤ L := Fact.out; omega⟩

/-- Integer translation in the cyclic additive group of coordinates. -/
def shift (a : Fin L) (z : ℤ) : Fin L := a + z • (1 : Fin L)

theorem next_eq_add_one (a : Fin L) : next L a = a + (1 : Fin L) := by
  apply Fin.ext
  change (a.val + 1) % L = (a.val + 1 % L) % L
  exact (Nat.add_mod_mod a.val 1 L).symm

theorem prev_eq_sub_one (a : Fin L) : prev L a = a - (1 : Fin L) := by
  apply (eq_sub_iff_add_eq).mpr
  rw [← next_eq_add_one]
  exact Stabilizer.Lattice.next_prev L a

@[simp] theorem shift_zero (a : Fin L) : shift L a 0 = a := by simp [shift]

theorem shift_next_start (a : Fin L) (z : ℤ) :
    shift L (next L a) z = shift L a (z + 1) := by
  simp only [shift, next_eq_add_one, add_zsmul, one_zsmul]
  abel

theorem shift_prev_start (a : Fin L) (z : ℤ) :
    shift L (prev L a) z = shift L a (z - 1) := by
  simp only [shift, prev_eq_sub_one, sub_zsmul, one_zsmul]
  abel

/-- Every cyclic path has an integer displacement of absolute size at most its length. -/
theorem walk_displacement {a b : Fin L} (p : (periodicGraph L).Walk a b) :
    ∃ z : ℤ, -(p.length : ℤ) ≤ z ∧ z ≤ (p.length : ℤ) ∧ b = shift L a z := by
  induction p with
  | nil => exact ⟨0, by simp, by simp, by simp⟩
  | @cons a b c hab p ih =>
    obtain ⟨z, hzlo, hzhi, heq⟩ := ih
    rcases hab.2 with he | he | he
    · refine ⟨z, ?_, ?_, ?_⟩
      · simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
        omega
      · simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
        omega
      · simpa only [he] using heq
    · refine ⟨z + 1, ?_, ?_, ?_⟩
      · simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
        omega
      · simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
        omega
      · calc
          c = shift L b z := heq
          _ = shift L (next L a) z := by rw [he]
          _ = shift L a (z + 1) := shift_next_start L a z
    · refine ⟨z - 1, ?_, ?_, ?_⟩
      · simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
        omega
      · simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
        omega
      · calc
          c = shift L b z := heq
          _ = shift L (prev L a) z := by rw [he]
          _ = shift L a (z - 1) := shift_prev_start L a z

/-- A metric-radius bound supplies a bounded signed displacement. -/
theorem displacement_of_dist_le (a b : Fin L) (r : ℕ)
    (h : (periodicGraph L).dist a b ≤ r) :
    ∃ z : ℤ, -(r : ℤ) ≤ z ∧ z ≤ (r : ℤ) ∧ b = shift L a z := by
  obtain ⟨p, hp⟩ := (periodicGraph_connected L).exists_walk_length_eq_dist a b
  obtain ⟨z, hlo, hhi, hz⟩ := walk_displacement L p
  have hr : (p.length : ℤ) ≤ (r : ℤ) := by exact_mod_cast hp.le.trans h
  exact ⟨z, by omega, by omega, hz⟩

/-- The cyclic interval is an image of only 2r+1 integer displacements. -/
def coordinateInterval (a : Fin L) (r : ℕ) : Finset (Fin L) :=
  (Finset.Icc (-(r : ℤ)) (r : ℤ)).image (shift L a)

theorem integer_interval_card (r : ℕ) :
    (Finset.Icc (-(r : ℤ)) (r : ℤ)).card = 2 * r + 1 := by
  rw [Int.card_Icc]
  omega

theorem coordinateInterval_card_le (a : Fin L) (r : ℕ) :
    (coordinateInterval L a r).card ≤ 2 * r + 1 := by
  exact Finset.card_image_le.trans_eq (integer_interval_card r)

theorem mem_coordinateInterval_of_dist_le (a b : Fin L) (r : ℕ)
    (h : (periodicGraph L).dist a b ≤ r) : b ∈ coordinateInterval L a r := by
  obtain ⟨z, hlo, hhi, hz⟩ := displacement_of_dist_le L a b r h
  exact Finset.mem_image.mpr ⟨z, Finset.mem_Icc.mpr ⟨hlo, hhi⟩, hz.symm⟩

/-- A cyclic coordinate box contains both edge orientations at every tail. -/
noncomputable def upperBox (q : Fin (2 * L * L)) (r : ℕ) : Finset (Fin (2 * L * L)) :=
  let B := (coordinateInterval L (tail L q).1 r).product
    (coordinateInterval L (tail L q).2 r)
  B.image (fun xy => hEdge L xy.1 xy.2) ∪ B.image (fun xy => vEdge L xy.1 xy.2)

/-- The upper box has at most twice (2r+1)² qubits, including periodic collisions. -/
theorem upperBox_card_le (q : Fin (2 * L * L)) (r : ℕ) :
    (upperBox L q r).card ≤ 2 * (2 * r + 1) ^ 2 := by
  classical
  let B := (coordinateInterval L (tail L q).1 r).product
    (coordinateInterval L (tail L q).2 r)
  have hB : B.card ≤ (2 * r + 1) * (2 * r + 1) := by
    calc
      B.card = (coordinateInterval L (tail L q).1 r).card *
          (coordinateInterval L (tail L q).2 r).card := Finset.card_product _ _
      _ ≤ (2 * r + 1) * (2 * r + 1) :=
        Nat.mul_le_mul (coordinateInterval_card_le L _ r) (coordinateInterval_card_le L _ r)
  change (B.image (fun xy => hEdge L xy.1 xy.2) ∪
    B.image (fun xy => vEdge L xy.1 xy.2)).card ≤ _
  calc
    _ ≤ (B.image (fun xy => hEdge L xy.1 xy.2)).card +
        (B.image (fun xy => vEdge L xy.1 xy.2)).card := Finset.card_union_le _ _
    _ ≤ B.card + B.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ ≤ (2 * r + 1) * (2 * r + 1) + (2 * r + 1) * (2 * r + 1) := Nat.add_le_add hB hB
    _ = 2 * (2 * r + 1) ^ 2 := by ring

/-- The ordinary graph ball at an integer radius. -/
noncomputable def natBall (q : Fin (2 * L * L)) (r : ℕ) : Finset (Fin (2 * L * L)) := by
  classical
  exact Finset.univ.filter (fun v => (graph L).dist q v ≤ r)

@[simp] theorem mem_natBall (q v : Fin (2 * L * L)) (r : ℕ) :
    v ∈ natBall L q r ↔ (graph L).dist q v ≤ r := by
  classical
  simp [natBall]

/-- Actual graph balls lie in the bounded-displacement cyclic coordinate box. -/
theorem natBall_subset_upperBox (q : Fin (2 * L * L)) (r : ℕ) :
    natBall L q r ⊆ upperBox L q r := by
  classical
  intro v hv
  have hd := (mem_natBall L q v r).mp hv
  have hx := mem_coordinateInterval_of_dist_le L (tail L q).1 (tail L v).1 r
    ((periodic_x_dist_le L q v).trans hd)
  have hy := mem_coordinateInterval_of_dist_le L (tail L q).2 (tail L v).2 r
    ((periodic_y_dist_le L q v).trans hd)
  rcases qubit_is_horizontal_or_vertical L v with ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩
  · simp only [tail_hEdge] at hx hy
    exact Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨(a, b), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩)
  · simp only [tail_vEdge] at hx hy
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(a, b), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩)

/-- Uniform quadratic upper growth for every center and every integer radius. -/
theorem natBall_card_le (q : Fin (2 * L * L)) (r : ℕ) :
    (natBall L q r).card ≤ 2 * (2 * r + 1) ^ 2 :=
  (Finset.card_le_card (natBall_subset_upperBox L q r)).trans (upperBox_card_le L q r)

end FractionalDimension.ToricPeriodicMetric
