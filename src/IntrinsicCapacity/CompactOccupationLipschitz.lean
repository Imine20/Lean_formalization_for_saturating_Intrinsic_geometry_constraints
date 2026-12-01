import IntrinsicCapacity.ActualOccupationMoments

/-!
# Deterministic target-space modulus of the actual compact occupation

The product triangular kernel has a global coordinate Lipschitz bound.  It
holds for every field realization, so finite target grids suffice to control
the entire occupation function with a finite, epsilon-dependent depth.
-/

namespace CSSHilbert.CompactTentKernel

open scoped BigOperators
noncomputable section

private theorem abs_prod_sub_prod_le {ι : Type*} (S : Finset ι) (f g : ι → ℝ)
    (hf0 : ∀ i ∈ S, 0 ≤ f i) (hf1 : ∀ i ∈ S, f i ≤ 1)
    (hg0 : ∀ i ∈ S, 0 ≤ g i) (hg1 : ∀ i ∈ S, g i ≤ 1) :
    |(∏ i ∈ S, f i) - (∏ i ∈ S, g i)| ≤ ∑ i ∈ S, |f i - g i| := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
      have hfS0 : ∀ j ∈ S, 0 ≤ f j := fun j hj => hf0 j (Finset.mem_insert_of_mem hj)
      have hfS1 : ∀ j ∈ S, f j ≤ 1 := fun j hj => hf1 j (Finset.mem_insert_of_mem hj)
      have hgS0 : ∀ j ∈ S, 0 ≤ g j := fun j hj => hg0 j (Finset.mem_insert_of_mem hj)
      have hgS1 : ∀ j ∈ S, g j ≤ 1 := fun j hj => hg1 j (Finset.mem_insert_of_mem hj)
      have hF0 : 0 ≤ ∏ j ∈ S, f j := Finset.prod_nonneg hfS0
      have hF1 : (∏ j ∈ S, f j) ≤ 1 := Finset.prod_le_one₀ hfS0 hfS1
      have hgi0 := hg0 i (Finset.mem_insert_self _ _)
      have hgi1 := hg1 i (Finset.mem_insert_self _ _)
      rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
      calc
        _ = |(f i - g i) * (∏ j ∈ S, f j) + g i * ((∏ j ∈ S, f j) - ∏ j ∈ S, g j)| := by congr 1; ring
        _ ≤ |(f i - g i) * (∏ j ∈ S, f j)| + |g i * ((∏ j ∈ S, f j) - ∏ j ∈ S, g j)| := abs_add_le _ _
        _ = |f i - g i| * (∏ j ∈ S, f j) + g i * |(∏ j ∈ S, f j) - ∏ j ∈ S, g j| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hF0, abs_of_nonneg hgi0]
        _ ≤ |f i - g i| + |(∏ j ∈ S, f j) - ∏ j ∈ S, g j| := by
          exact add_le_add (by simpa using mul_le_mul_of_nonneg_left hF1 (abs_nonneg (f i - g i)))
            (by simpa using mul_le_mul_of_nonneg_right hgi1 (abs_nonneg _))
        _ ≤ _ := add_le_add le_rfl (ih hfS0 hfS1 hgS0 hgS1)

theorem compactKernel_target_lipschitz {p : ℕ} (ε : ℝ) (hε : 0 < ε)
    (a y z : Fin p → ℝ) (D : ℝ) (hD : ∀ i, |y i - z i| ≤ D) :
    |compactKernel ε a y - compactKernel ε a z| ≤ (p : ℝ) * D / ε ^ (p + 1) := by
  have hp := abs_prod_sub_prod_le Finset.univ
    (fun i => triangle ((a i - y i) / ε)) (fun i => triangle ((a i - z i) / ε))
    (fun i _ => triangle_nonneg _) (fun i _ => triangle_le_one _)
    (fun i _ => triangle_nonneg _) (fun i _ => triangle_le_one _)
  have hc (i : Fin p) : |triangle ((a i - y i) / ε) - triangle ((a i - z i) / ε)| ≤ D / ε := by
    apply (triangle_lipschitz _ _).trans
    have he : (a i - y i) / ε - (a i - z i) / ε = -(y i - z i) / ε := by ring
    rw [he, abs_div, abs_neg, abs_of_pos hε]
    exact div_le_div_of_nonneg_right (hD i) hε.le
  unfold compactKernel
  rw [← sub_div, abs_div, abs_of_pos (pow_pos hε p)]
  calc
    _ ≤ (∑ i : Fin p, |triangle ((a i - y i) / ε) - triangle ((a i - z i) / ε)|) / ε ^ p :=
      div_le_div_of_nonneg_right hp (pow_nonneg hε.le p)
    _ ≤ (∑ _i : Fin p, D / ε) / ε ^ p :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ => hc i)) (pow_nonneg hε.le p)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_succ]
      field_simp

theorem compactOccupation_target_lipschitz {n p : ℕ} (hn : 0 < n)
    (ε : ℝ) (hε : 0 < ε) (F : Fin n → Fin p → ℝ) (y z : Fin p → ℝ)
    (D : ℝ) (hD : ∀ i, |y i - z i| ≤ D) :
    |compactOccupation ε F y - compactOccupation ε F z| ≤ (p : ℝ) * D / ε ^ (p + 1) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold compactOccupation
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hn0]
  calc
    _ ≤ (∑ x, |compactKernel ε (F x) y - compactKernel ε (F x) z|) / (n : ℝ) :=
      div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hn0.le
    _ ≤ (∑ _x : Fin n, (p : ℝ) * D / ε ^ (p + 1)) / (n : ℝ) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => compactKernel_target_lipschitz ε hε (F x) y z D hD)) hn0.le
    _ = _ := by simp [ne_of_gt hn0]

end
end CSSHilbert.CompactTentKernel
