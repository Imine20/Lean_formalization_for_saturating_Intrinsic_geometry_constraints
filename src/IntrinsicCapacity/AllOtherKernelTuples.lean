import IntrinsicCapacity.FunctionalKernelMoment
import IntrinsicCapacity.NormalizedKernelTupleBound

namespace CSSHilbert.NormalizedGraphMetric
open scoped BigOperators
open Classical
noncomputable section
variable {V : Type*}

def nearestOtherDistance (rho : V → V → ℝ) {q : ℕ}
    (x : Fin q → V) (i : Fin q) : ℝ :=
  if h : (Finset.univ.erase i).Nonempty then
    ((Finset.univ.erase i).image (fun j => rho (x i) (x j))).min'
      (Finset.image_nonempty.mpr h)
  else 1

theorem otherIndices_nonempty {q : ℕ} (hq : 2 ≤ q) (i : Fin q) :
    (Finset.univ.erase i).Nonempty := by
  apply Finset.card_pos.mp
  rw [Finset.card_erase_of_mem (Finset.mem_univ i)]
  simp only [Finset.card_univ,Fintype.card_fin]
  omega

theorem nearestOtherDistance_choice (rho : V → V → ℝ) {q : ℕ} (hq : 2 ≤ q)
    (x : Fin q → V) (i : Fin q) :
    ∃ j : Fin q, j ≠ i ∧ nearestOtherDistance rho x i = rho (x i) (x j) := by
  have hi := otherIndices_nonempty hq i
  have hmem := Finset.min'_mem ((Finset.univ.erase i).image (fun j => rho (x i) (x j)))
    (Finset.image_nonempty.mpr hi)
  obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hmem
  refine ⟨j,(Finset.mem_erase.mp hj).1,?_⟩
  simpa only [nearestOtherDistance,dif_pos hi] using he.symm

theorem nearestOtherDistance_le (rho : V → V → ℝ) {q : ℕ}
    (x : Fin q → V) (i j : Fin q) (hji : j ≠ i) :
    nearestOtherDistance rho x i ≤ rho (x i) (x j) := by
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji,Finset.mem_univ _⟩
  have hi : (Finset.univ.erase i).Nonempty := ⟨j,hj⟩
  unfold nearestOtherDistance
  rw [dif_pos hi]
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨j,hj,rfl⟩)

theorem nearestOtherDistance_nonneg (rho : V → V → ℝ) (hrho : ∀ a b, 0 ≤ rho a b)
    {q : ℕ} (x : Fin q → V) (i : Fin q) : 0 ≤ nearestOtherDistance rho x i := by
  unfold nearestOtherDistance
  split_ifs with hi
  · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp (Finset.min'_mem
      ((Finset.univ.erase i).image (fun j => rho (x i) (x j))) (Finset.image_nonempty.mpr hi))
    rw [← he]
    exact hrho _ _
  · norm_num

theorem nearestOtherDistance_le_one (rho : V → V → ℝ) (hrho : ∀ a b, rho a b ≤ 1)
    {q : ℕ} (x : Fin q → V) (i : Fin q) : nearestOtherDistance rho x i ≤ 1 := by
  by_cases hi : (Finset.univ.erase i).Nonempty
  · obtain ⟨j,hj⟩ := hi
    exact (nearestOtherDistance_le rho x i j (Finset.mem_erase.mp hj).1).trans (hrho _ _)
  · simp [nearestOtherDistance,hi]

theorem nearestOtherDistance_resolved (rho : V → V → ℝ) (ell : ℝ) (hell : ell ≤ 1)
    (hrho : ∀ a b, rho a b = 0 ∨ ell ≤ rho a b)
    {q : ℕ} (x : Fin q → V) (i : Fin q) :
    nearestOtherDistance rho x i = 0 ∨ ell ≤ nearestOtherDistance rho x i := by
  unfold nearestOtherDistance
  split_ifs with hi
  · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp (Finset.min'_mem
      ((Finset.univ.erase i).image (fun j => rho (x i) (x j))) (Finset.image_nonempty.mpr hi))
    rw [← he]
    exact hrho _ _
  · exact Or.inr hell

theorem allOther_tuple_kernel_sum {n : ℕ} (rho : Fin n → Fin n → ℝ)
    (hsym : ∀ a b, rho a b = rho b a) (k : ℝ → ℝ) (hk : ∀ r, 0 ≤ k r)
    (C : ℝ) (hC : 1 ≤ C)
    (hrow : ∀ a, (∑ y : Fin n, (k (rho a y))^2) ≤ (n : ℝ)*C)
    (hn : 0 < n) (q : ℕ) (hq : 2 ≤ q) :
    (∑ x : Fin q → Fin n, ∏ i, k (nearestOtherDistance rho x i)) ≤
      (q : ℝ)^q * (n : ℝ)^q * C^q := by
  have hh := FunctionalKernelSum.neighbor_product_sum_le
    (fun a b => k (rho a b)) (fun a b => hk _) (fun a b => congrArg k (hsym a b)) C hC
    (fun a => by simpa only [Fintype.card_fin,hsym] using hrow a)
    (by simpa using hn)
    (fun x i => k (nearestOtherDistance rho x i)) (fun x i => by
      obtain ⟨j,hji,he⟩ := nearestOtherDistance_choice rho hq x i
      exact ⟨j,hji,congrArg k he⟩)
  simpa only [Fintype.card_fin] using hh

theorem regularizedKernel_square (alpha epsilon z r : ℝ) (he : 0 ≤ epsilon) :
    (regularizedKernel alpha epsilon z r)^2 = regularizedKernel alpha epsilon (2*z) r := by
  unfold regularizedKernel
  calc
    (max epsilon (r^alpha) ^ (-z))^2 =
        (max epsilon (r^alpha) ^ (-z))^(2 : ℝ) := (Real.rpow_natCast _ 2).symm
    _ = max epsilon (r^alpha) ^ ((-z)*2) :=
      (Real.rpow_mul (he.trans (le_max_left _ _)) _ _).symm
    _ = _ := by congr 1 <;> ring

theorem normalizedGraph_allOther_kernel_sum {n : ℕ} (G : SimpleGraph (Fin n))
    (R beta Cb alpha epsilon z : ℝ)
    (hn : 0 < n) (hR : 1 ≤ R) (hb : 1 < beta)
    (hscale : (n : ℝ) = R^beta) (hCb : 1 ≤ Cb)
    (hball : ∀ x (k : ℕ), 1 ≤ k →
      ((FractionalDimension.CapacityMetric.ambientBall G x k).card : ℝ) ≤ Cb * (k : ℝ)^beta)
    (ha : 1 ≤ alpha) (hz : 0 < z) (hgap : alpha*(2*z) < beta)
    (he : 1/R ≤ epsilon) (q : ℕ) (hq : 2 ≤ q) :
    (∑ x : Fin q → Fin n, ∏ i,
      regularizedKernel alpha epsilon z (nearestOtherDistance (normalizedDistance G R) x i)) /
      (n : ℝ)^q ≤ (q : ℝ)^q * (kernelMassConstant Cb beta alpha (2*z))^q := by
  have hRp : 0 < R := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have he0 : 0 ≤ epsilon := (one_div_pos.mpr hRp).le.trans he
  have hC := kernelMassConstant_ge_one Cb beta alpha (2*z) (by linarith) hgap
  have hrow : ∀ a : Fin n,
      (∑ y : Fin n, (regularizedKernel alpha epsilon z (normalizedDistance G R a y))^2) ≤
      (n : ℝ) * kernelMassConstant Cb beta alpha (2*z) := by
    intro a
    simp only [regularizedKernel_square alpha epsilon z _ he0]
    have hh := normalizedGraph_kernel_sum G R beta Cb alpha epsilon (2*z)
      hn hR hb hscale hCb hball ha (by linarith) hgap he a
    simpa only [kernelMassConstant,mul_comm] using (div_le_iff₀ hn0).mp hh
  have hh := allOther_tuple_kernel_sum (normalizedDistance G R) (normalizedDistance_comm G R)
    (regularizedKernel alpha epsilon z) (fun r => regularizedKernel_nonneg alpha epsilon z r he0)
    (kernelMassConstant Cb beta alpha (2*z)) hC hrow hn q hq
  apply (div_le_iff₀ (pow_pos hn0 q)).mpr
  simpa only [mul_assoc,mul_left_comm,mul_comm] using hh

end
end CSSHilbert.NormalizedGraphMetric
