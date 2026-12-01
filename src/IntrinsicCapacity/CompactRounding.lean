import IntrinsicCapacity.CompactTentKernel

/-! Actual compact-kernel occupation control gives a finite-fiber integer map.
This is the deterministic last step, with the occupation bound proved elsewhere. -/
namespace CSSHilbert.CompactRounding
open CSSHilbert.GaussianRounding CSSHilbert.GateGeometricPullback
open CSSHilbert.CompactTentKernel
open scoped BigOperators
noncomputable section
variable {n p : ℕ}

theorem fiber_mass_bound (ε : ℝ) (hε : 0 < ε) (hn : 0 < n)
    (F : Fin n → Target p) (z : Lattice p) :
    ((fiber (roundedMap ε F) z).card : ℝ) * compactCellLower p ε ≤
      (n : ℝ) * compactOccupation ε F (cellCenter ε z) := by
  classical
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  calc
    ((fiber (roundedMap ε F) z).card : ℝ) * compactCellLower p ε =
        ∑ x ∈ fiber (roundedMap ε F) z, compactCellLower p ε := by simp
    _ ≤ ∑ x ∈ fiber (roundedMap ε F) z, compactKernel ε (F x) (cellCenter ε z) := by
      apply Finset.sum_le_sum
      intro x hx
      have hz := (Finset.mem_filter.mp hx).2
      simpa only [hz] using compactKernel_cell_lower ε hε F x
    _ ≤ ∑ x, compactKernel ε (F x) (cellCenter ε z) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun x _ _ => compactKernel_nonneg ε hε (F x) (cellCenter ε z))
    _ = (n : ℝ) * compactOccupation ε F (cellCenter ε z) := by
      unfold compactOccupation
      field_simp

theorem compactCellLower_inverse (p : ℕ) (ε : ℝ) :
    (compactCellLower p ε)⁻¹ = (2 : ℝ)^p * ε^p := by
  simp [compactCellLower, div_eq_mul_inv, mul_inv_rev, inv_pow, mul_comm]

theorem exists_latticeMap_of_occupation (G : SimpleGraph (Fin n))
    (ε B T : ℝ) (hε : 0 < ε) (hεB : ε ≤ B) (hT : 0 ≤ T) (hn : 0 < n)
    (F : Fin n → Target p)
    (hFlipschitz : ∀ {x y}, G.Adj x y → ∀ i, |F x i - F y i| ≤ ε)
    (hFrange : ∀ x i, |F x i| ≤ B)
    (hoccupation : ∀ y : Target p, (∀ i, |y i| ≤ 2 * B) →
      compactOccupation ε F y ≤ T) :
    ∃ φ : Fin n → Lattice p,
      (∀ {x y}, G.Adj x y → LatticeClose 1 (φ x) (φ y)) ∧
      ∀ z, ((fiber φ z).card : ℝ) ≤ (2 : ℝ)^p * ε^p * (n : ℝ) * T := by
  classical
  refine ⟨roundedMap ε F, roundedMap_edge_lipschitz G ε hε F hFlipschitz, ?_⟩
  intro z
  have hb : ((fiber (roundedMap ε F) z).card : ℝ) ≤
      (n : ℝ) * T / compactCellLower p ε := by
    apply (le_div_iff₀ (compactCellLower_pos p ε hε)).mpr
    by_cases hz : (fiber (roundedMap ε F) z).Nonempty
    · obtain ⟨x, hx⟩ := hz
      have hzx := (Finset.mem_filter.mp hx).2
      have hrange : ∀ i, |cellCenter ε z i| ≤ 2 * B := by
        intro i
        simpa only [hzx] using cellCenter_range hε hεB F hFrange x i
      exact (fiber_mass_bound ε hε hn F z).trans
        (mul_le_mul_of_nonneg_left (hoccupation _ hrange) (Nat.cast_nonneg _))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hz]
      simp only [Finset.card_empty, Nat.cast_zero, zero_mul]
      exact mul_nonneg (Nat.cast_nonneg _) hT
  convert hb using 1
  rw [div_eq_mul_inv, compactCellLower_inverse]
  ring

end
end CSSHilbert.CompactRounding
