import IntrinsicCapacity.UniformBoxKernel
import Mathlib.MeasureTheory.Integral.Pi

/-!
# L1 differences of actual finite product densities

The proof uses the common mass `min f g` of two probability densities and a
finite product inequality.  It avoids assuming a product total-variation bound
and works for any finite number of target coordinates.
-/

namespace CSSHilbert.CompactTentKernel

open MeasureTheory Set
open scoped BigOperators
noncomputable section

private theorem abs_sub_eq_sub_min (a b : ℝ) : |a - b| = a + b - 2 * min a b := by
  by_cases hab : a ≤ b
  · rw [abs_of_nonpos (sub_nonpos.mpr hab), min_eq_left hab]
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hab)), min_eq_right (le_of_not_ge hab)]
    ring

theorem integral_abs_sub_density (f g : ℝ → ℝ) (hf : Integrable f) (hg : Integrable g)
    (hf1 : (∫ t, f t) = 1) (hg1 : (∫ t, g t) = 1) :
    (∫ t, |f t - g t|) = 2 - 2 * (∫ t, min (f t) (g t)) := by
  have hmin : Integrable (fun t => min (f t) (g t)) := hf.inf hg
  have he : (fun t => |f t - g t|) = (fun t => (f t + g t) - 2 * min (f t) (g t)) := by
    funext t
    exact abs_sub_eq_sub_min _ _
  have hadd := integral_add hf hg
  have hsub := integral_sub (hf.add hg) (hmin.const_mul 2)
  dsimp only [Pi.add_apply, Pi.sub_apply] at hadd hsub
  rw [he, hsub, hadd, integral_const_mul, hf1, hg1]
  ring

private theorem one_sub_prod_le_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∏ i ∈ s, a i ≤ ∑ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      have hi0 := ha0 i (Finset.mem_insert_self _ _)
      have hi1 := ha1 i (Finset.mem_insert_self _ _)
      have hs0 : ∀ j ∈ s, 0 ≤ a j := fun j hj => ha0 j (Finset.mem_insert_of_mem hj)
      have hs1 : ∀ j ∈ s, a j ≤ 1 := fun j hj => ha1 j (Finset.mem_insert_of_mem hj)
      have hp1 : ∏ j ∈ s, a j ≤ 1 := Finset.prod_le_one₀ hs0 hs1
      have hbound := ih hs0 hs1
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      nlinarith [mul_nonneg (sub_nonneg.mpr hi1) (sub_nonneg.mpr hp1)]

/-- L1 difference of probability product densities is at most the sum of their
actual one-coordinate L1 differences. -/
theorem l1_product_difference_le_sum {ι : Type*} [Fintype ι]
    (f g : ι → ℝ → ℝ) (hf : ∀ i, Integrable (f i)) (hg : ∀ i, Integrable (g i))
    (hf0 : ∀ i t, 0 ≤ f i t) (hg0 : ∀ i t, 0 ≤ g i t)
    (hf1 : ∀ i, (∫ t, f i t) = 1) (hg1 : ∀ i, (∫ t, g i t) = 1) :
    (∫ x : ι → ℝ, |(∏ i, f i (x i)) - (∏ i, g i (x i))|) ≤
      ∑ i, ∫ t : ℝ, |f i t - g i t| := by
  classical
  let m : ι → ℝ := fun i => ∫ t, min (f i t) (g i t)
  have hmInt : ∀ i, Integrable (fun t => min (f i t) (g i t)) := fun i => (hf i).inf (hg i)
  have hm0 : ∀ i, 0 ≤ m i := fun i => integral_nonneg (fun t => le_min (hf0 i t) (hg0 i t))
  have hm1 : ∀ i, m i ≤ 1 := by
    intro i
    calc
      m i ≤ ∫ t, f i t := integral_mono (hmInt i) (hf i) (fun t => min_le_left _ _)
      _ = 1 := hf1 i
  have hF : Integrable (fun x : ι → ℝ => ∏ i, f i (x i)) := Integrable.fintype_prod hf
  have hG : Integrable (fun x : ι → ℝ => ∏ i, g i (x i)) := Integrable.fintype_prod hg
  have hM : Integrable (fun x : ι → ℝ => ∏ i, min (f i (x i)) (g i (x i))) :=
    Integrable.fintype_prod hmInt
  have habs : Integrable (fun x : ι → ℝ => |(∏ i, f i (x i)) - (∏ i, g i (x i))|) := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using (hF.sub hG).norm
  have hbound : Integrable (fun x : ι → ℝ =>
      ((∏ i, f i (x i)) + (∏ i, g i (x i))) - 2 * ∏ i, min (f i (x i)) (g i (x i))) :=
    (hF.add hG).sub (hM.const_mul 2)
  have hp (x : ι → ℝ) : |(∏ i, f i (x i)) - (∏ i, g i (x i))| ≤
      ((∏ i, f i (x i)) + (∏ i, g i (x i))) - 2 * ∏ i, min (f i (x i)) (g i (x i)) := by
    have h₁ : (∏ i, min (f i (x i)) (g i (x i))) ≤ ∏ i, f i (x i) :=
      Finset.prod_le_prod₀ (fun i _ => le_min (hf0 i _) (hg0 i _)) (fun i _ => min_le_left _ _)
    have h₂ : (∏ i, min (f i (x i)) (g i (x i))) ≤ ∏ i, g i (x i) :=
      Finset.prod_le_prod₀ (fun i _ => le_min (hf0 i _) (hg0 i _)) (fun i _ => min_le_right _ _)
    rw [abs_sub_eq_sub_min]
    have hm := le_min h₁ h₂
    linarith
  have hmono := integral_mono habs hbound hp
  have hadd := integral_add hF hG
  have hsub := integral_sub (hF.add hG) (hM.const_mul 2)
  dsimp only [Pi.add_apply, Pi.sub_apply] at hadd hsub
  rw [hsub, hadd, integral_const_mul, integral_fintype_prod_volume_eq_prod f,
    integral_fintype_prod_volume_eq_prod g,
    integral_fintype_prod_volume_eq_prod (fun (i : ι) (t : ℝ) => min (f i t) (g i t))] at hmono
  simp only [hf1, hg1, Finset.prod_const_one] at hmono
  have hprod := one_sub_prod_le_sum Finset.univ m (fun i _ => hm0 i) (fun i _ => hm1 i)
  calc
    (∫ x : ι → ℝ, |(∏ i, f i (x i)) - (∏ i, g i (x i))|) ≤ 2 - 2 * ∏ i, m i := by
      simpa only [m, one_add_one_eq_two] using hmono
    _ = 2 * (1 - ∏ i, m i) := by ring
    _ ≤ 2 * ∑ i, (1 - m i) := mul_le_mul_of_nonneg_left hprod (by norm_num)
    _ = ∑ i, ∫ t : ℝ, |f i t - g i t| := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_abs_sub_density (f i) (g i) (hf i) (hg i) (hf1 i) (hg1 i)]
      dsimp only [m]
      ring

end
end CSSHilbert.CompactTentKernel
