import IntrinsicCapacity.NormalizedGraphMetric

/-! Normalized counting-mass estimates in the actual truncated graph metric. -/
namespace CSSHilbert.NormalizedGraphMetric
open FractionalDimension.CapacityMetric
open scoped BigOperators Classical
noncomputable section

def normalizedBall {n : ℕ} (G : SimpleGraph (Fin n)) (R : ℝ)
    (x : Fin n) (t : ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun y => normalizedDistance G R x y ≤ t)

@[simp] theorem mem_normalizedBall {n : ℕ} (G : SimpleGraph (Fin n)) (R : ℝ)
    (x y : Fin n) (t : ℝ) :
    y ∈ normalizedBall G R x t ↔ normalizedDistance G R x y ≤ t := by
  simp [normalizedBall]

theorem normalizedBall_mass {n : ℕ} (G : SimpleGraph (Fin n))
    (R beta Cb : ℝ) (hn : 0 < n) (hR : 1 ≤ R) (hb : 1 < beta)
    (hscale : (n : ℝ) = R ^ beta) (hCb : 1 ≤ Cb)
    (hball : ∀ x (k : ℕ), 1 ≤ k →
      ((ambientBall G x k).card : ℝ) ≤ Cb * (k : ℝ) ^ beta)
    (x : Fin n) (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    ((normalizedBall G R x t).card : ℝ) / n ≤ Cb * (t + 1/R)^beta := by
  have hRp : 0 < R := by linarith
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn
  have hC0 : 0 ≤ Cb := by linarith
  have hb0 : 0 ≤ beta := by linarith
  by_cases htlt : t < 1
  · have hsub : normalizedBall G R x t ⊆ ambientBall G x (⌊R*t⌋₊+1) := by
      intro y hy
      have hm := (normalizedDistance_le_iff G R hRp x y t htlt).mp
        ((mem_normalizedBall G R x y t).mp hy)
      apply (inBall_nat_iff).mp
      refine ⟨hm.1, ?_⟩
      have hf : R*t < (⌊R*t⌋₊ : ℝ)+1 := Nat.lt_floor_add_one (R*t)
      push_cast
      linarith [hm.2]
    have hf : ((⌊R*t⌋₊+1 : ℕ) : ℝ) ≤ R*t+1 := by
      have he := Nat.floor_le (mul_nonneg hRp.le ht)
      push_cast
      linarith
    have he : (t + 1/R)*R = R*t+1 := by field_simp
    apply (div_le_iff₀ hnp).mpr
    calc
      ((normalizedBall G R x t).card : ℝ) ≤
          ((ambientBall G x (⌊R*t⌋₊+1)).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ ≤ Cb * (((⌊R*t⌋₊+1 : ℕ) : ℝ)^beta) := hball x _ (by omega)
      _ ≤ Cb * (R*t+1)^beta :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hf hb0) hC0
      _ = Cb * ((t+1/R)*R)^beta := by rw [he]
      _ = Cb * (t+1/R)^beta * n := by
        rw [Real.mul_rpow (by positivity) hRp.le, ← hscale]
        ring
  · have he : t = 1 := le_antisymm ht1 (le_of_not_gt htlt)
    have hc : ((normalizedBall G R x t).card : ℝ) ≤ n := by
      have hh : (normalizedBall G R x t).card ≤ n := by simpa using Finset.card_le_univ (normalizedBall G R x t)
      exact_mod_cast hh
    have hdiv : ((normalizedBall G R x t).card : ℝ) / n ≤ 1 :=
      (div_le_iff₀ hnp).mpr (by simpa using hc)
    have hp : 1 ≤ (t+1/R)^beta := by
      apply Real.one_le_rpow
      · rw [he]
        have hpos : (0 : ℝ) ≤ 1/R := (one_div_pos.mpr hRp).le
        linarith
      · exact hb0
    have hprod : 1 ≤ Cb * (t+1/R)^beta := by nlinarith
    exact hdiv.trans hprod

/-- Above the normalized mesh scale the mass bound is a pure power law. -/
theorem normalizedBall_mass_above_mesh {n : ℕ} (G : SimpleGraph (Fin n))
    (R beta Cb : ℝ) (hn : 0 < n) (hR : 1 ≤ R) (hb : 1 < beta)
    (hscale : (n : ℝ) = R ^ beta) (hCb : 1 ≤ Cb)
    (hball : ∀ x (k : ℕ), 1 ≤ k →
      ((ambientBall G x k).card : ℝ) ≤ Cb * (k : ℝ) ^ beta)
    (x : Fin n) (t : ℝ) (ht : 1/R ≤ t) (ht1 : t ≤ 1) :
    ((normalizedBall G R x t).card : ℝ) / n ≤ (Cb * 2^beta) * t^beta := by
  have hRp : 0 < R := by linarith
  have ht0 : 0 ≤ t := (one_div_pos.mpr hRp).le.trans ht
  calc
    _ ≤ Cb * (t+1/R)^beta := normalizedBall_mass G R beta Cb hn hR hb hscale hCb hball x t ht0 ht1
    _ ≤ Cb * (2*t)^beta := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)) (by linarith)
    _ = _ := by rw [Real.mul_rpow (by norm_num) ht0]; ring

/-- The regularized occupation kernel used in the finite moment estimates. -/
def regularizedKernel (alpha epsilon z r : ℝ) : ℝ :=
  (max epsilon (r^alpha)) ^ (-z)

end
end CSSHilbert.NormalizedGraphMetric
