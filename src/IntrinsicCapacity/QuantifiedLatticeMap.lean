import IntrinsicCapacity.GraphOccupationCubeSample
import IntrinsicCapacity.TwoHalfFieldUniformBounds
import IntrinsicCapacity.OccupationMomentParameters
import IntrinsicCapacity.CompactRounding

/-!
# A genuinely quantified small-fiber lattice map

The sole geometric inputs are the original uniform component cover and the
original polynomial ball bound.  Exponents, finite scale depth, actual random
coefficients, finite target grids and lattice rounding are all constructed by
proved existence results.  The map constant is uniform in family index, size
and normalization radius, including the bounded-radius part of the family.
-/

namespace CSSHilbert.NormalizedGraphMetric

open MeasureTheory FractionalDimension.CapacityMetric
open CSSHilbert.FiniteTentFields CSSHilbert.CompactTentKernel CSSHilbert.FiniteTargetGrid
open CSSHilbert.GateGeometricPullback CSSHilbert.CompactRounding
noncomputable section

theorem exists_field_resolution (R : ℝ) (hR : 0 < R) :
    ∃ J : ℕ, dyadicRadius J ≤ (1 / R) / 8 := by
  obtain ⟨J, hJ⟩ := exists_nat_gt (8 * R)
  have htwo : (J : ℝ) < (2 : ℝ) ^ J := by exact_mod_cast (Nat.lt_two_pow_self : J < 2 ^ J)
  have hpow : 0 < (2 : ℝ) ^ J := pow_pos (by norm_num) J
  refine ⟨J, ?_⟩
  unfold dyadicRadius
  rw [div_pow, one_pow]
  have hsmall : 1 / (2 : ℝ) ^ J ≤ 1 / (8 * R) :=
    one_div_le_one_div_of_le (by positivity) (hJ.trans htwo).le
  convert hsmall using 1 <;> ring

/-- Every graph in the original uniformly covered family has an actual integer
map with bounded edge stretch and the required sharp fiber-size exponent. -/
theorem uniform_exists_latticeMap {n : ℕ → ℕ}
    {G : (m : ℕ) → SimpleGraph (Fin (n m))} {s : ℝ}
    (hcover : UniformComponentCover n G s) (p : ℕ) (hp : 1 ≤ p)
    (beta Cb : ℝ) (hbeta : (p : ℝ) < beta) (hCb : 1 ≤ Cb) :
    ∃ F : ℝ, 0 < F ∧ ∀ (m : ℕ) (R : ℝ), 0 < n m → 1 ≤ R →
      (n m : ℝ) = R ^ beta →
      (∀ x (k : ℕ), 1 ≤ k → ((ambientBall (G m) x k).card : ℝ) ≤ Cb * (k : ℝ) ^ beta) →
      ∃ φ : Fin (n m) → Lattice p,
        (∀ {x y}, (G m).Adj x y → LatticeClose 1 (φ x) (φ y)) ∧
        ∀ z, ((fiber φ z).card : ℝ) ≤ F * (n m : ℝ) / R ^ p := by
  classical
  have hb : 1 < beta := lt_of_le_of_lt (by exact_mod_cast hp) hbeta
  obtain ⟨alpha, a, b, gamma, q, ha, hab, hg, hg1, hgap0, hgap1, hgap2, hqe, hq, hbig⟩ :=
    exists_occupation_moment_parameters p hp beta hbeta
  obtain ⟨r, hr, hr1, hratio⟩ := exists_grid_decay p q (by omega) (gamma * (q : ℝ)) hbig
  obtain ⟨M, hM, hfields⟩ := uniform_twoHalfField_ae_bounds hcover
  let t : ℝ := 1 - decayRatio alpha
  have ht : 0 < t := sub_pos.mpr (decayRatio_lt_one alpha ha)
  let L : ℝ := 1 + 4 * M / t
  let B : ℝ := 1 + 2 * M / t
  have hL : 1 ≤ L := by
    have hh : 0 ≤ 4 * M / t := by positivity
    dsimp only [L]
    linarith
  have hL0 : 0 < L := by linarith
  have hB : 1 ≤ B := by
    have hh : 0 ≤ 2 * M / t := by positivity
    dsimp only [B]
    linarith
  have hB0 : 0 < B := by linarith
  let T : ℝ := max 1 (occupationCubeConstant p q alpha beta Cb gamma a b (2 * B) r)
  have hT : 1 ≤ T := le_max_left _ _
  have hT0 : 0 < T := by linarith
  let F : ℝ := (2 : ℝ) ^ p * L ^ p * T
  have hF0 : 0 < F := by dsimp only [F]; positivity
  have hLpF : L ^ p ≤ F := by
    have htwo : (1 : ℝ) ≤ 2 ^ p := one_le_pow₀ (by norm_num)
    calc
      L ^ p = 1 * L ^ p * 1 := by ring
      _ ≤ (2 : ℝ) ^ p * L ^ p * T := mul_le_mul
        (mul_le_mul_of_nonneg_right htwo (pow_nonneg hL0.le p)) hT (by positivity) (by positivity)
  refine ⟨F, hF0, ?_⟩
  intro m R hn hR hscale hball
  have hRp : 0 < R := by linarith
  have hn0 : (0 : ℝ) < n m := by exact_mod_cast hn
  have hRpow : 0 < R ^ p := pow_pos hRp p
  by_cases hlarge : L ≤ R
  · letI := graphMetric (G m) R hRp
    have hmetric : ∀ x y : Fin (n m), dist x y = normalizedDistance (G m) R x y := fun _ _ => rfl
    obtain ⟨J, hfine⟩ := exists_field_resolution R hRp
    let epsilon : ℝ := L / R
    have he0 : 0 < epsilon := div_pos hL0 hRp
    have he : 1 / R ≤ epsilon := div_le_div_of_nonneg_right hL hRp.le
    have he1 : epsilon ≤ 1 := (div_le_iff₀ hRp).mpr (by simpa using hlarge)
    let P := fun ξ : ((Fin p → CoefficientIndex J (Fin (n m)) → ℝ) ×
        (Fin p → CoefficientIndex J (Fin (n m)) → ℝ)) =>
      (∀ x k, |twoHalfField p J alpha ξ x k| ≤ 2 * M / t) ∧
      ∀ x y k, |twoHalfField p J alpha ξ x k - twoHalfField p J alpha ξ y k| ≤
        (4 * M / t) * dist x y
    have hP : ∀ᵐ ξ ∂(vectorCoefficientLaw p J (Fin (n m))).prod
        (vectorCoefficientLaw p J (Fin (n m))), P ξ := hfields m R hRp p J alpha ha
    obtain ⟨ξ, hξ, hocc⟩ := normalizedGraph_exists_cube_occupation_sample
      (G m) R beta Cb alpha epsilon gamma a b (2 * B) r hmetric hn hR hb hscale hCb hball
      p q J hp hq hqe ha.le hg hg1 hab hgap0 hgap1 hgap2 he he1 hfine
      (by positivity) hr hr1 hratio P hP
    have hLip : ∀ {x y : Fin (n m)}, (G m).Adj x y → ∀ i,
        |twoHalfField p J alpha ξ x i - twoHalfField p J alpha ξ y i| ≤ epsilon := by
      intro x y hxy i
      have hh := hξ.2 x y i
      rw [hmetric, normalizedDistance_edge (G m) R hR hxy] at hh
      have hcoef : 4 * M / t ≤ L := by dsimp only [L]; linarith
      exact hh.trans ((mul_le_mul_of_nonneg_right hcoef (one_div_pos.mpr hRp).le).trans_eq (by
        dsimp only [epsilon]; ring))
    have hRange : ∀ x i, |twoHalfField p J alpha ξ x i| ≤ B := by
      intro x i
      exact (hξ.1 x i).trans (by dsimp only [B]; linarith)
    obtain ⟨φ, hedge, hfiber⟩ := exists_latticeMap_of_occupation (G m) epsilon B T he0
      (he1.trans hB) hT0.le hn (twoHalfField p J alpha ξ) hLip hRange (by
        intro y hy
        exact (hocc y (fun i => abs_le.mp (hy i))).trans (le_max_right _ _))
    refine ⟨φ, hedge, ?_⟩
    intro z
    convert hfiber z using 1
    dsimp only [F, epsilon]
    rw [div_pow]
    ring
  · let φ : Fin (n m) → Lattice p := fun _ _ => 0
    have hpow : R ^ p ≤ F :=
      (pow_le_pow_left₀ hRp.le (le_of_not_ge hlarge) p).trans hLpF
    refine ⟨φ, ?_, ?_⟩
    · intro x y _ i
      change |(0 : ℤ) - 0| ≤ 1
      norm_num
    · intro z
      have hcard : ((fiber φ z).card : ℝ) ≤ (n m : ℝ) := by
        exact_mod_cast (show (fiber φ z).card ≤ n m from
          (Finset.card_le_card (Finset.subset_univ _)).trans_eq (by simp))
      apply hcard.trans
      apply (le_div_iff₀ hRpow).mpr
      nlinarith

end
end CSSHilbert.NormalizedGraphMetric
