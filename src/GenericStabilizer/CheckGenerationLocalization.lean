import GenericStabilizer.CheckGenerationAnnulus
import GenericStabilizer.QuadraticFillingRecurrence

/-! A quadratic bound for the actual listed checks implies quantitative
localization of a minimal word in the unchanged interaction graph. -/
namespace GenericStabilizer.CheckGeneration
open FractionalDimension
open scoped BigOperators Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} {C : BinaryStabilizer n}

/-- Quantitative generation in the original indexed check list. -/
def HasQuadraticGeneration (G : GeneratingPresentation C) (A cutoff : ℝ) : Prop :=
  ∀ p ∈ C.stabilizer, (pauliWeight p : ℝ) < cutoff →
    ∃ S : Finset (Fin G.generatorCount),
      checkSum G S = p ∧ (S.card : ℝ) ≤ A * (pauliWeight p : ℝ)^2

theorem Minimal.real_card_bound {G : GeneratingPresentation C}
    {T : Finset (Fin G.generatorCount)} (hT : Minimal G T) {A cutoff : ℝ}
    (hgen : HasQuadraticGeneration G A cutoff)
    (hw : (pauliWeight (checkSum G T) : ℝ) < cutoff) :
    (T.card : ℝ) ≤ A * (pauliWeight (checkSum G T) : ℝ)^2 := by
  obtain ⟨S, hS, hc⟩ := hgen _ (checkSum_mem G T) hw
  exact (by exact_mod_cast hT S hS : (T.card : ℝ) ≤ S.card).trans hc

theorem Minimal.weight_lower_bound {G : GeneratingPresentation C}
    {T : Finset (Fin G.generatorCount)} (hT : Minimal G T) {A cutoff y : ℝ}
    (hA : 0 < A) (hy : 0 ≤ y) (hgen : HasQuadraticGeneration G A cutoff)
    (hc : A * y^2 ≤ (T.card : ℝ)) :
    min cutoff y ≤ (pauliWeight (checkSum G T) : ℝ) := by
  by_cases hw : (pauliWeight (checkSum G T) : ℝ) < cutoff
  · have hb := hT.real_card_bound hgen hw
    have hsq : y^2 ≤ (pauliWeight (checkSum G T) : ℝ)^2 :=
      (mul_le_mul_iff_right₀ hA).mp (hc.trans hb)
    have hyw : y ≤ (pauliWeight (checkSum G T) : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (pauliWeight (checkSum G T))]
    exact (min_le_right _ _).trans hyw
  · exact (min_le_left _ _).trans (le_of_not_gt hw)

/-- The annular growth comparison is derived from actual partial Pauli words. -/
theorem Minimal.prefix_growth {G : GeneratingPresentation C}
    {T : Finset (Fin G.generatorCount)} (hT : Minimal G T)
    {A cutoff : ℝ} (hA : 0 < A) (hc : 0 ≤ cutoff)
    (hgen : HasQuadraticGeneration G A cutoff)
    (Delta : ℕ) (hD : 0 < Delta)
    (hweight : ∀ j : Fin G.generatorCount, pauliWeight (G.generator j) ≤ Delta)
    (v : Fin n) (R : ℕ)
    (hseed : ∃ j ∈ T, nonidentityAt (G.generator j) v)
    (havoid : ∀ q : Fin n, G.graph.edist v q ≤ (R : ℕ∞) →
      ¬nonidentityAt (checkSum G T) q) :
    ∀ r : ℕ, r ≤ R →
      A * (QuadraticFillingRecurrence.sequence A Delta cutoff r)^2 ≤
        ((nearChecks G T v r).card : ℝ) := by
  have hDr : (0 : ℝ) < Delta := by exact_mod_cast hD
  intro r
  induction r with
  | zero =>
    intro _
    obtain ⟨j, hj, hjv⟩ := hseed
    have hj0 : j ∈ nearChecks G T v 0 := by
      exact (mem_nearChecks G T v 0 j).mpr ⟨hj, v, hjv, by simp⟩
    have hcard : (1 : ℝ) ≤ (nearChecks G T v 0).card := by
      exact_mod_cast Finset.card_pos.mpr ⟨j, hj0⟩
    have hs := Real.sq_sqrt hA.le
    have hsn : Real.sqrt A ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hA)
    have he : A * (1 / Real.sqrt A)^2 = 1 := by
      field_simp
      nlinarith
    simpa only [QuadraticFillingRecurrence.sequence, he] using hcard
  | succ r ih =>
    intro hr
    have hir := ih (Nat.le_of_succ_le hr)
    let y := QuadraticFillingRecurrence.sequence A Delta cutoff r
    have hy : 0 ≤ y := QuadraticFillingRecurrence.sequence_nonneg _ _ _ hA r
    have hmin : min cutoff y ≤
        (pauliWeight (checkSum G (nearChecks G T v r)) : ℝ) :=
      (hT.subset (nearChecks_subset G T v r)).weight_lower_bound hA hy hgen hir
    have hwt := partial_weight_le_new_checks G T v r Delta hweight
      (fun q hq => havoid q (hq.trans (by exact_mod_cast hr)))
    have hwtR : (pauliWeight (checkSum G (nearChecks G T v r)) : ℝ) ≤
        (Delta : ℝ) * ((nearChecks G T v (r+1) \ nearChecks G T v r).card : ℝ) := by
      exact_mod_cast hwt
    have hcard := Finset.card_sdiff_add_card_eq_card
      (nearChecks_mono G T v (Nat.le_succ r))
    have hcardR : ((nearChecks G T v (r+1) \ nearChecks G T v r).card : ℝ) +
        ((nearChecks G T v r).card : ℝ) = ((nearChecks G T v (r+1)).card : ℝ) := by
      exact_mod_cast hcard
    have hdiv : min cutoff y / (Delta : ℝ) ≤
        ((nearChecks G T v (r+1) \ nearChecks G T v r).card : ℝ) := by
      apply (div_le_iff₀ hDr).mpr
      nlinarith [hmin.trans hwtR]
    have hz : 0 ≤ y^2 + min cutoff y / (A * Delta) :=
      add_nonneg (sq_nonneg _) (div_nonneg (le_min hc hy) (mul_pos hA hDr).le)
    have hs := Real.sq_sqrt hz
    have he : A * (y^2 + min cutoff y / (A * Delta)) =
        A * y^2 + min cutoff y / Delta := by
      field_simp
    change A * (Real.sqrt (y^2 + min cutoff y / (A * Delta)))^2 ≤ _
    rw [hs, he]
    linarith

/-- Every nonidentity site of every check in a minimal short word lies near
the support of its resulting stabilizer. Disconnected components are covered
by the extended graph distance, without a connectedness assumption. -/
theorem Minimal.site_near_sum {G : GeneratingPresentation C}
    {T : Finset (Fin G.generatorCount)} (hT : Minimal G T)
    {A cutoff : ℝ} (hA : 0 < A) (hgen : HasQuadraticGeneration G A cutoff)
    (Delta : ℕ) (hD : 0 < Delta)
    (hweight : ∀ j : Fin G.generatorCount, pauliWeight (G.generator j) ≤ Delta)
    (hw : (pauliWeight (checkSum G T) : ℝ) < cutoff)
    (v : Fin n) (R : ℕ)
    (hseed : ∃ j ∈ T, nonidentityAt (G.generator j) v)
    (hR : (pauliWeight (checkSum G T) : ℝ) <
      QuadraticFillingRecurrence.speed A Delta * ((R : ℝ)+1)) :
    ∃ q : Fin n, nonidentityAt (checkSum G T) q ∧
      G.graph.edist v q ≤ (R : ℕ∞) := by
  by_contra h
  have havoid : ∀ q : Fin n, G.graph.edist v q ≤ (R : ℕ∞) →
      ¬nonidentityAt (checkSum G T) q := by
    intro q hq hp
    exact h ⟨q, hp, hq⟩
  have hc : 0 ≤ cutoff := (Nat.cast_nonneg _).trans hw.le
  have hgrow := hT.prefix_growth hA hc hgen Delta hD hweight v R hseed havoid R le_rfl
  have hcard := hT.real_card_bound hgen hw
  have hsub : ((nearChecks G T v R).card : ℝ) ≤ T.card := by
    exact_mod_cast Finset.card_le_card (nearChecks_subset G T v R)
  have hsq : (QuadraticFillingRecurrence.sequence A Delta cutoff R)^2 ≤
      (pauliWeight (checkSum G T) : ℝ)^2 :=
    (mul_le_mul_iff_right₀ hA).mp (hgrow.trans (hsub.trans hcard))
  have hy : QuadraticFillingRecurrence.sequence A Delta cutoff R ≤
      (pauliWeight (checkSum G T) : ℝ) := by
    nlinarith [QuadraticFillingRecurrence.sequence_nonneg A Delta cutoff hA R,
      Nat.cast_nonneg (α := ℝ) (pauliWeight (checkSum G T))]
  have hlinear := QuadraticFillingRecurrence.linear_growth_below_cutoff
    A Delta cutoff hA (by exact_mod_cast hD) hc R (hy.trans_lt hw)
  linarith

end
end GenericStabilizer.CheckGeneration
