import FractionalDimension.ToricPeriodicMetric

/-!
# Uniform lower ball counts in the actual toric check graph

A translated horizontal-qubit rectangle lies in every graph ball.  Its side
length is capped before the periodic wrap, so distinct rectangle indices give
distinct physical qubits.  The center may have either edge orientation.
-/

namespace FractionalDimension.ToricEndpointBallLower

open QuantumInformation
open QuantumInformation.StabilizerGroup.ToricCodeN
open ToricEndpointCode ToricEndpointGeometry ToricEndpointBallCounts ToricPeriodicMetric

variable (L : ℕ) [Fact (2 ≤ L)]

local instance : NeZero L := ⟨by have h : 2 ≤ L := Fact.out; omega⟩

open scoped Fin.NatCast in
/-- Natural translations agree with the actual cyclic residue of the step count. -/
theorem shift_nat_eq (a : Fin L) (i : ℕ) :
    shift L a (i : ℤ) = a + Fin.ofNat L i := by
  change a + (i : ℤ) • (1 : Fin L) = a + (i : Fin L)
  simp

theorem shift_nat_injective_of_lt (a : Fin L) {i j : ℕ}
    (hi : i < L) (hj : j < L)
    (h : shift L a (i : ℤ) = shift L a (j : ℤ)) : i = j := by
  rw [shift_nat_eq, shift_nat_eq] at h
  have hf := add_left_cancel h
  have hv := congrArg Fin.val hf
  simpa only [Fin.val_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using hv

theorem next_shift (a : Fin L) (z : ℤ) :
    next L (shift L a z) = shift L a (z + 1) := by
  simp only [next_eq_add_one, shift, add_zsmul, one_zsmul]
  abel

/-- Translation does not change the length of an actual horizontal grid walk. -/
theorem shifted_x_walk (a b : Fin L) (i : ℕ) :
    ∃ p : (graph L).Walk (hEdge L a b) (hEdge L (shift L a (i : ℤ)) b), p.length = i := by
  induction i with
  | zero =>
    have hz : shift L a ((0 : ℕ) : ℤ) = a := ToricPeriodicMetric.shift_zero L a
    rw [hz]
    exact ⟨.nil, rfl⟩
  | succ i ih =>
    obtain ⟨p, hp⟩ := ih
    have hn : next L (shift L a (i : ℤ)) = shift L a ((i + 1 : ℕ) : ℤ) := by
      simpa only [Nat.cast_add, Nat.cast_one] using next_shift L a (i : ℤ)
    have ha := horizontal_x_adj L (shift L a (i : ℤ)) b
    rw [hn] at ha
    exact ⟨p.append (.cons ha .nil), by simp [hp]⟩

theorem shifted_y_walk (a b : Fin L) (j : ℕ) :
    ∃ p : (graph L).Walk (hEdge L a b) (hEdge L a (shift L b (j : ℤ))), p.length = j := by
  induction j with
  | zero =>
    have hz : shift L b ((0 : ℕ) : ℤ) = b := ToricPeriodicMetric.shift_zero L b
    rw [hz]
    exact ⟨.nil, rfl⟩
  | succ j ih =>
    obtain ⟨p, hp⟩ := ih
    have hn : next L (shift L b (j : ℤ)) = shift L b ((j + 1 : ℕ) : ℤ) := by
      simpa only [Nat.cast_add, Nat.cast_one] using next_shift L b (j : ℤ)
    have ha := horizontal_y_adj L a (shift L b (j : ℤ))
    rw [hn] at ha
    exact ⟨p.append (.cons ha .nil), by simp [hp]⟩

theorem shifted_rectangle_walk (a b : Fin L) (i j : ℕ) :
    ∃ p : (graph L).Walk (hEdge L a b)
      (hEdge L (shift L a (i : ℤ)) (shift L b (j : ℤ))), p.length = i + j := by
  obtain ⟨p, hp⟩ := shifted_x_walk L a b i
  obtain ⟨q, hq⟩ := shifted_y_walk L (shift L a (i : ℤ)) b j
  exact ⟨p.append q, by simp [hp, hq]⟩

/-- Changing the edge orientation at a fixed tail costs at most one check edge. -/
theorem center_horizontal_walk (q : Fin (2 * L * L)) :
    ∃ p : (graph L).Walk q (hEdge L (tail L q).1 (tail L q).2), p.length ≤ 1 := by
  rcases qubit_is_horizontal_or_vertical L q with ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩
  · have ht : tail L (hEdge L a b) = (a, b) :=
      ToricEndpointBallCounts.tail_hEdge L a b
    rw [ht]
    exact ⟨.nil, by simp⟩
  · have ht : tail L (vEdge L a b) = (a, b) :=
      ToricEndpointBallCounts.tail_vEdge L a b
    rw [ht]
    exact ⟨.cons (horizontal_vertical_adj L a b).symm .nil, by simp⟩

/-- The image of a finite square of forward cyclic translations. -/
noncomputable def rectangle (q : Fin (2 * L * L)) (t : ℕ) : Finset (Fin (2 * L * L)) :=
  Finset.univ.image (fun ij : Fin (t + 1) × Fin (t + 1) =>
    hEdge L (shift L (tail L q).1 (ij.1.val : ℤ))
      (shift L (tail L q).2 (ij.2.val : ℤ)))

/-- The rectangle has no periodic collisions when its side is at most L. -/
theorem rectangle_card (q : Fin (2 * L * L)) (t : ℕ) (ht : t < L) :
    (rectangle L q t).card = (t + 1) ^ 2 := by
  classical
  have hf : Function.Injective (fun ij : Fin (t + 1) × Fin (t + 1) =>
      hEdge L (shift L (tail L q).1 (ij.1.val : ℤ))
        (shift L (tail L q).2 (ij.2.val : ℤ))) := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ heq
    have hxy := (hEdge_eq_iff L _ _ _ _).mp heq
    apply Prod.ext
    · apply Fin.ext
      exact shift_nat_injective_of_lt L _ (by have := i.isLt; omega)
        (by have := i'.isLt; omega) hxy.1
    · apply Fin.ext
      exact shift_nat_injective_of_lt L _ (by have := j.isLt; omega)
        (by have := j'.isLt; omega) hxy.2
  unfold rectangle
  rw [Finset.card_image_of_injective _ hf]
  simp [pow_two]

/-- The translated rectangle lies inside the actual graph ball. -/
theorem rectangle_subset_natBall (q : Fin (2 * L * L)) (t r : ℕ)
    (hr : 1 + 2 * t ≤ r) : rectangle L q t ⊆ natBall L q r := by
  classical
  intro v hv
  obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨p, hp⟩ := center_horizontal_walk L q
  obtain ⟨w, hw⟩ := shifted_rectangle_walk L (tail L q).1 (tail L q).2 i.val j.val
  apply (mem_natBall L q _ r).mpr
  have hd := (graph L).dist_le (p.append w)
  have hlength : (p.append w).length ≤ r := by
    rw [SimpleGraph.Walk.length_append, hw]
    have hi := i.isLt
    have hj := j.isLt
    omega
  exact hd.trans hlength

theorem rectangle_lower_bound (q : Fin (2 * L * L)) (t r : ℕ)
    (ht : t < L) (hr : 1 + 2 * t ≤ r) :
    (t + 1) ^ 2 ≤ (natBall L q r).card := by
  rw [← rectangle_card L q t ht]
  exact Finset.card_le_card (rectangle_subset_natBall L q t r hr)

/-- Uniform quadratic lower growth, all centers, up to the proved 4L diameter bound. -/
theorem natBall_card_lower (q : Fin (2 * L * L)) (r : ℕ)
    (hr : 1 ≤ r) (hrL : r ≤ 4 * L) :
    (r : ℝ) ^ 2 / 16 ≤ ((natBall L q r).card : ℝ) := by
  let t := min (L - 1) ((r - 1) / 2)
  have hL : 2 ≤ L := Fact.out
  have ht : t < L := by
    have h := Nat.min_le_left (L - 1) ((r - 1) / 2)
    dsimp [t]
    omega
  have htr : 1 + 2 * t ≤ r := by
    have h := Nat.min_le_right (L - 1) ((r - 1) / 2)
    dsimp [t]
    omega
  have hsize : r ≤ 4 * (t + 1) := by
    dsimp [t]
    by_cases hmin : L - 1 ≤ (r - 1) / 2
    · rw [Nat.min_eq_left hmin]
      omega
    · rw [Nat.min_eq_right (by omega)]
      omega
  have hsizeR : (r : ℝ) ≤ 4 * ((t + 1 : ℕ) : ℝ) := by exact_mod_cast hsize
  have hsquare : (r : ℝ) ^ 2 ≤ (4 * ((t + 1 : ℕ) : ℝ)) ^ 2 :=
    (sq_le_sq₀ (Nat.cast_nonneg _) (by positivity)).mpr hsizeR
  have hcount : (((t + 1 : ℕ) : ℝ)) ^ 2 ≤ ((natBall L q r).card : ℝ) := by
    exact_mod_cast rectangle_lower_bound L q t r ht htr
  nlinarith

end FractionalDimension.ToricEndpointBallLower
