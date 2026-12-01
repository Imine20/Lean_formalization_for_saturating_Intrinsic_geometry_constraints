import IntrinsicCapacity.NormalizedMassKernels
import IntrinsicCapacity.FiniteDyadicFields

/-! Finite dyadic domination of the actual regularized occupation kernel. -/
namespace CSSHilbert.NormalizedGraphMetric
open FiniteTentFields
open scoped BigOperators Classical
noncomputable section

theorem exists_dyadic_kernel_cutoff (alpha epsilon : ℝ)
    (ha : 0 < alpha) (he : 0 < epsilon) :
    ∃ J : ℕ, dyadicRadius J ^ alpha ≤ epsilon ∧
      ∀ j < J, epsilon < dyadicRadius j ^ alpha := by
  have ha1 : (1/2 : ℝ)^alpha < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) ha
  obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one he ha1
  have hex : ∃ j : ℕ, dyadicRadius j ^ alpha ≤ epsilon :=
    ⟨J, by simpa only [dyadicRadius_rpow] using hJ.le⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  intro j hj
  exact lt_of_not_ge (Nat.find_min hex hj)

theorem regularizedKernel_dyadic_bound (alpha epsilon z r : ℝ)
    (ha : 0 < alpha) (hz : 0 ≤ z) (hr : 0 ≤ r)
    (J : ℕ) (hJ : dyadicRadius J ^ alpha ≤ epsilon) :
    regularizedKernel alpha epsilon z r ≤
      1 + ∑ j ∈ Finset.range J,
        if r ≤ dyadicRadius j then dyadicRadius (j+1) ^ (-(alpha*z)) else 0 := by
  let a := max epsilon (r^alpha)
  have hex : ∃ j : ℕ, dyadicRadius j ^ alpha ≤ a :=
    ⟨J, hJ.trans (le_max_left _ _)⟩
  let j := Nat.find hex
  have hj : dyadicRadius j ^ alpha ≤ a := Nat.find_spec hex
  have hjJ : j ≤ J := Nat.find_min' hex (hJ.trans (le_max_left _ _))
  have ha0 : 0 < a := (Real.rpow_pos_of_pos (dyadicRadius_pos j) alpha).trans_le hj
  have hsum0 : 0 ≤ ∑ k ∈ Finset.range J,
      if r ≤ dyadicRadius k then dyadicRadius (k+1)^(-(alpha*z)) else 0 := by
    apply Finset.sum_nonneg
    intro k _
    split_ifs
    · exact Real.rpow_nonneg (dyadicRadius_pos _).le _
    · exact le_rfl
  have hpow : regularizedKernel alpha epsilon z r ≤ dyadicRadius j ^ (-(alpha*z)) := by
    have hp := Real.rpow_le_rpow_of_nonpos
      (Real.rpow_pos_of_pos (dyadicRadius_pos j) alpha) hj (neg_nonpos.mpr hz)
    rw [← Real.rpow_mul (dyadicRadius_pos j).le] at hp
    have he : alpha * (-z) = -(alpha*z) := by ring
    simpa only [regularizedKernel, he] using hp
  by_cases hj0 : j = 0
  · have hle : regularizedKernel alpha epsilon z r ≤ 1 := by
      simpa only [hj0, dyadicRadius, pow_zero, Real.one_rpow] using hpow
    linarith
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    have hklt : k < j := by omega
    have hprev : a < dyadicRadius k ^ alpha := lt_of_not_ge (Nat.find_min hex hklt)
    have hrl : r ≤ dyadicRadius k :=
      ((Real.rpow_lt_rpow_iff hr (dyadicRadius_pos k).le ha).mp
        ((le_max_right epsilon (r^alpha)).trans_lt hprev)).le
    have hmem : k ∈ Finset.range J := Finset.mem_range.mpr (by omega)
    have hsingle : dyadicRadius (k+1)^(-(alpha*z)) ≤
        ∑ l ∈ Finset.range J,
          if r ≤ dyadicRadius l then dyadicRadius (l+1)^(-(alpha*z)) else 0 := by
      have hs := Finset.single_le_sum
        (fun l (_ : l ∈ Finset.range J) => show
          0 ≤ (if r ≤ dyadicRadius l then dyadicRadius (l+1)^(-(alpha*z)) else 0) from by
            split_ifs
            · exact Real.rpow_nonneg (dyadicRadius_pos _).le _
            · exact le_rfl) hmem
      simpa only [ite_eq_left hrl] using hs
    rw [hk] at hpow
    linarith

theorem dyadic_kernel_layer (alpha z beta : ℝ) (j : ℕ) :
    dyadicRadius (j+1)^(-(alpha*z)) * dyadicRadius j ^ beta =
      2^(alpha*z) * dyadicRadius j ^ (beta-alpha*z) := by
  rw [dyadicRadius_succ, Real.div_rpow (dyadicRadius_pos j).le (by norm_num),
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) (alpha*z), div_inv_eq_mul]
  calc
    _ = 2^(alpha*z) * (dyadicRadius j ^ (-(alpha*z)) * dyadicRadius j ^ beta) := by ring
    _ = _ := by
      rw [← Real.rpow_add (dyadicRadius_pos j)]
      congr 2
      ring

end
end CSSHilbert.NormalizedGraphMetric
