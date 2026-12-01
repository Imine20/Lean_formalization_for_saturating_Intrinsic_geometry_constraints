import Mathlib.Analysis.MeanInequalities
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Existence of all exponents needed for occupation chaining

When the target dimension p is strictly below beta, choose the finite-field
regularity alpha above one, genuine conjugate exponents, a positive mixed
increment exponent, and an even moment order exceeding the target dimension.
Every strict kernel summability gap is proved simultaneously.
-/

namespace CSSHilbert.NormalizedGraphMetric

noncomputable section

theorem exists_occupation_moment_parameters (p : ℕ) (hp : 1 ≤ p)
    (beta : ℝ) (hbeta : (p : ℝ) < beta) :
    ∃ alpha a b gamma : ℝ, ∃ q : ℕ,
      1 < alpha ∧ a.HolderConjugate b ∧ 0 < gamma ∧ gamma ≤ 1 ∧
      alpha * (p : ℝ) < beta ∧ alpha * ((p : ℝ) * a) < beta ∧
      alpha * (2 * (gamma * b)) < beta ∧ Even q ∧ 2 ≤ q ∧ (p : ℝ) < gamma * (q : ℝ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hp)
  have hb0 : 0 < beta := hp0.trans hbeta
  have hratio : 1 < beta / (p : ℝ) := (lt_div_iff₀ hp0).mpr (by simpa using hbeta)
  obtain ⟨alpha, halpha1, halpha⟩ := exists_between hratio
  have halpha0 : 0 < alpha := by linarith
  have hgap0 : alpha * (p : ℝ) < beta := (lt_div_iff₀ hp0).mp halpha
  have hprod0 : 0 < alpha * (p : ℝ) := mul_pos halpha0 hp0
  have hratioa : 1 < beta / (alpha * (p : ℝ)) :=
    (lt_div_iff₀ hprod0).mpr (by simpa using hgap0)
  obtain ⟨a, ha1, ha⟩ := exists_between hratioa
  let b : ℝ := Real.conjExponent a
  have hab : a.HolderConjugate b := Real.HolderConjugate.conjExponent ha1
  have hgap1 : alpha * ((p : ℝ) * a) < beta := by
    have hh := (lt_div_iff₀ hprod0).mp ha
    nlinarith
  have hden : 0 < 2 * alpha * b := mul_pos (mul_pos (by norm_num) halpha0) hab.symm.pos
  have hmingamma : 0 < min (1 : ℝ) (beta / (2 * alpha * b)) :=
    lt_min (by norm_num) (div_pos hb0 hden)
  obtain ⟨gamma, hgamma0, hgamma⟩ := exists_between hmingamma
  have hgamma1 : gamma ≤ 1 := (hgamma.trans_le (min_le_left _ _)).le
  have hgap2 : alpha * (2 * (gamma * b)) < beta := by
    have hh := (lt_div_iff₀ hden).mp (hgamma.trans_le (min_le_right _ _))
    nlinarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((p : ℝ) / gamma)
  let q : ℕ := 2 * (N + 1)
  have hqeven : Even q := ⟨N + 1, by dsimp only [q]; omega⟩
  have hq2 : 2 ≤ q := by dsimp only [q]; omega
  have hqbig : (p : ℝ) < gamma * (q : ℝ) := by
    have hprod := (div_lt_iff₀ hgamma0).mp hN
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    dsimp only [q]
    push_cast
    nlinarith
  exact ⟨alpha, a, b, gamma, q, halpha1, hab, hgamma0, hgamma1,
    hgap0, hgap1, hgap2, hqeven, hq2, hqbig⟩

end
end CSSHilbert.NormalizedGraphMetric
