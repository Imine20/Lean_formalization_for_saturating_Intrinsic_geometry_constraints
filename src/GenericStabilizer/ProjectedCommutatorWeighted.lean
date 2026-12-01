import GenericStabilizer.ProjectedCommutatorDistance
import GenericStabilizer.InteractionWeightedContactSeeds
import GenericStabilizer.CheckHamiltonianSWOffDiagonal
import GenericStabilizer.InteractionCommutator

/-! Physical projected commutators with independent old and current locality weights. -/
set_option backward.isDefEq.respectTransparency false
namespace GenericStabilizer.ProjectedCommutatorWeighted
open CSSHilbert FractionalDimension PauliInteractionNorm InteractionWeightedOverlap
open InteractionWeightedContact InteractionCommutator ProjectedCommutatorGeometry
open CoherentPauliLift CoherentPauliLift.LocalSupport CheckGeneration
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {C : BinaryStabilizer n} {ι ϑ : Type*} [Fintype ι] [Fintype ϑ]
variable (K : CoherentPauliLift C) (G : GeneratingPresentation C)

/-- The inner interaction retains its own weight while the outer size pays only
its own weight loss. This is needed for historical SW layers. -/
theorem halfOverlap_mixed_le (κ' κD κA : ℝ) (hκ : κ' < κD)
    (X : ι → Finset (Fin n)) (Y : ϑ → Finset (Fin n))
    (a : ι → ℝ) (b : ϑ → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (d B : ℝ) (hB0 : 0 ≤ B)
    (hd : ∀ q, weightedStrength κD X a q ≤ d)
    (hB : ∀ q, weightedStrength κA Y b q ≤ B) (q : Fin n) :
    halfOverlap κ' κA X Y a b q ≤ B / (κD - κ') * d := by
  have hloss : 0 < κD - κ' := sub_pos.mpr hκ
  calc
    halfOverlap κ' κA X Y a b q ≤ B / (κD - κ') * weightedStrength κD X a q := by
      rw [weightedStrength, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      by_cases hqi : q ∈ X i
      · simp only [if_pos hqi]
        calc
          _ ≤ (Real.exp (κ' * (X i).card) * a i) * ((X i).card * B) :=
            mul_le_mul_of_nonneg_left (overlapStrength_le κA Y b hb B hB (X i))
              (mul_nonneg (Real.exp_pos _).le (ha i))
          _ = ((X i).card * Real.exp (κ' * (X i).card)) * a i * B := by ring
          _ ≤ (Real.exp (κD * (X i).card) / (κD - κ')) * a i * B :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (card_exp_weight_loss κD κ' hκ (X i).card) (ha i)) hB0
          _ = B / (κD - κ') * (Real.exp (κD * (X i).card) * a i) := by ring
      · simp only [if_neg hqi, mul_zero, le_refl]
    _ ≤ B / (κD - κ') * d :=
      mul_le_mul_of_nonneg_left (hd q) (div_nonneg hB0 hloss.le)

/-- The actual local off-diagonal part of one physical commutator. -/
def projectedPair (R S : Finset (Fin n)) (D A : Module.End ℂ (Hilbert n)) :
    Module.End ℂ (Hilbert n) :=
  localOffDiagonal K G (containedChecks G (R ∪ S)) (D * A - A * D)

theorem projectedPair_norm_le (R S : Finset (Fin n)) (D A : Module.End ℂ (Hilbert n)) :
    operatorNorm (projectedPair K G R S D A) ≤ 6 * operatorNorm D * operatorNorm A := by
  have h := (localOffDiagonal_norm_le K G (containedChecks G (R ∪ S)) (D * A - A * D)).trans
    (mul_le_mul_of_nonneg_left (operatorNorm_commutator_le D A) (by norm_num))
  dsimp only [projectedPair]
  nlinarith [h]

theorem projectedPair_eq_zero_of_disjoint (R S : Finset (Fin n))
    (D A : Module.End ℂ (Hilbert n)) (hD : OperatorSupported D R)
    (hA : OperatorSupported A S) (hdisj : Disjoint R S) :
    projectedPair K G R S D A = 0 := by
  have hc : D * A - A * D = 0 := sub_eq_zero.mpr (commute_of_disjoint hD hA hdisj)
  simp [projectedPair, localOffDiagonal, localBlockDiagonal, hc]

private theorem union_exp_le (κ' κ : ℝ) (hκ' : 0 ≤ κ') (hκ : κ' ≤ κ)
    (R S : Finset (Fin n)) :
    Real.exp (κ' * (R ∪ S).card) ≤ Real.exp (κ' * R.card) * Real.exp (κ * S.card) := by
  have hc : ((R ∪ S).card : ℝ) ≤ (R.card : ℝ) + S.card := by
    exact_mod_cast Finset.card_union_le R S
  have hs : (0 : ℝ) ≤ S.card := by positivity
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith

/-- Split the physical site indicator into its two orientations. Only the
second orientation keeps the actual nonvanishing condition. -/
theorem projectedPair_site_bound (κ' κA : ℝ) (hκ' : 0 ≤ κ') (hκA : κ' ≤ κA)
    (R S : Finset (Fin n)) (D A : Module.End ℂ (Hilbert n))
    (hD : OperatorSupported D R) (hA : OperatorSupported A S) (q : Fin n) :
    (if q ∈ R ∪ S then Real.exp (κ' * (R ∪ S).card) *
      operatorNorm (projectedPair K G R S D A) else 0) ≤
    6 * ((if q ∈ R then Real.exp (κ' * R.card) * operatorNorm D *
      (if ¬ Disjoint R S then Real.exp (κA * S.card) * operatorNorm A else 0) else 0) +
      (if q ∈ S then Real.exp (κA * S.card) * operatorNorm A *
      (if projectedPair K G R S D A ≠ 0 then Real.exp (κ' * R.card) * operatorNorm D else 0)
      else 0)) := by
  have hd0 := operatorNorm_nonneg D
  have ha0 := operatorNorm_nonneg A
  by_cases hz : projectedPair K G R S D A = 0
  · rw [hz, operatorNorm_zero, mul_zero]
    split_ifs <;> positivity
  · have hdisj : ¬ Disjoint R S := fun hd => hz (projectedPair_eq_zero_of_disjoint K G R S D A hD hA hd)
    simp only [if_pos hdisj, if_pos hz]
    have hb : Real.exp (κ' * (R ∪ S).card) * operatorNorm (projectedPair K G R S D A) ≤
        6 * (Real.exp (κ' * R.card) * operatorNorm D) *
          (Real.exp (κA * S.card) * operatorNorm A) := by
      calc
        _ ≤ (Real.exp (κ' * R.card) * Real.exp (κA * S.card)) *
            (6 * operatorNorm D * operatorNorm A) :=
          mul_le_mul (union_exp_le κ' κA hκ' hκA R S) (projectedPair_norm_le K G R S D A)
            (operatorNorm_nonneg _) (by positivity)
        _ = _ := by ring
    by_cases hqR : q ∈ R
    · rw [if_pos (Finset.mem_union_left S hqR), if_pos hqR]
      have hn : 0 ≤ (if q ∈ S then Real.exp (κA * S.card) * operatorNorm A *
          (Real.exp (κ' * R.card) * operatorNorm D) else 0) := by split_ifs <;> positivity
      nlinarith
    · by_cases hqS : q ∈ S
      · rw [if_pos (Finset.mem_union_right R hqS), if_neg hqR, if_pos hqS]
        nlinarith
      · simp [hqR, hqS]

/-- The second oriented sum is controlled by real violated-check sites and the
proved filling-speed distance constraint. -/
theorem projectedPair_contact_sum_le
    {Ag cutoff : ℝ} (hAg : 0 < Ag) (hgen : HasQuadraticGeneration G Ag cutoff)
    (Delta : ℕ) (hDelta : 0 < Delta)
    (hweight : ∀ j, pauliWeight (G.generator j) ≤ Delta)
    (κ' κD : ℝ) (hκD : κ' ≤ κD) (d Ck : ℝ) (hd0 : 0 ≤ d) (hCk0 : 0 ≤ Ck)
    (X : ι → Finset (Fin n)) (D : ι → Module.End ℂ (Hilbert n))
    (u : ι → Finset (Fin G.generatorCount))
    (hcorr : ∀ i, D i ≠ 0 → C.Correctable (X i))
    (hsmall : ∀ i, D i ≠ 0 → ((X i).card : ℝ) < cutoff)
    (hDlocal : ∀ i, StronglySupported K G (D i) (X i))
    (hDsyndrome : ∀ i, HasCheckSyndrome K G (u i) (D i))
    (hDself : ∀ i, star (D i) = D i)
    (hDblock : ∀ i, Commute (D i) (localCheckProjector K G (containedChecks G (X i))))
    (hd : ∀ q, normAt κD X D q ≤ d)
    (S : Finset (Fin n)) (v : Finset (Fin G.generatorCount)) (A : Module.End ℂ (Hilbert n))
    (hAsyndrome : HasCheckSyndrome K G v A) (hAself : star A = -A)
    (hkernel : ∀ x : Fin n, (∑ y : Fin n, if G.graph.Reachable x y then
      Real.exp (-(κD - κ') * QuadraticFillingRecurrence.speed Ag Delta *
        (G.graph.dist x y : ℝ)) else 0) ≤ Ck) :
    (∑ i : ι, if projectedPair K G (X i) S (D i) A ≠ 0 then
      Real.exp (κ' * (X i).card) * operatorNorm (D i) else 0) ≤
        (v.card : ℝ) * Delta * d * Ck := by
  have hcontact (i : ι) (hi : projectedPair K G (X i) S (D i) A ≠ 0) :
      ∃ z ∈ syndromeSeeds G v, Contact (X i) G.graph.Reachable G.graph.dist
        (QuadraticFillingRecurrence.speed Ag Delta) z.2 := by
    have hDn : D i ≠ 0 := by
      intro hz
      exact hi (by simp [projectedPair, localOffDiagonal, localBlockDiagonal, hz])
    have hn : localBlockDiagonal K G (containedChecks G (X i ∪ S)) (D i * A - A * D i) ≠
        D i * A - A * D i := by
      intro he
      exact hi (by simp [projectedPair, localOffDiagonal, he])
    obtain ⟨j, hj, x, hx, y, hy, hr, hs⟩ := nonzero_projected_commutator_linear_distance K G
      hAg hgen Delta hDelta hweight (X i) S (hcorr i hDn) (hsmall i hDn) (u i) v (D i) A
      (hDlocal i) (hDsyndrome i) hAsyndrome (hDself i) hAself (hDblock i) hn
    exact ⟨⟨j, x⟩, (mem_syndromeSeeds G v j x).mpr ⟨hj, hx⟩, y, hy, hr, hs⟩
  have h := eligible_weight_le_seed_kernel κ' κD hκD X (fun i => operatorNorm (D i))
    (fun i => operatorNorm_nonneg _) G.graph.Reachable G.graph.dist
    (QuadraticFillingRecurrence.speed Ag Delta) d Ck hd0 hd
    (syndromeSeeds G v) (fun z => z.2) (fun z hz => hkernel z.2)
    (fun i => projectedPair K G (X i) S (D i) A ≠ 0) hcontact
  have hcard : ((syndromeSeeds G v).card : ℝ) ≤ (v.card : ℝ) * Delta := by
    exact_mod_cast card_syndromeSeeds_le G v Delta hweight
  have hh := h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard hd0) hCk0)
  convert hh using 1
  apply Finset.sum_congr rfl
  intro i hi
  by_cases he : projectedPair K G (X i) S (D i) A ≠ 0
  · exact (ite_eq_left he).trans (ite_eq_left he).symm
  · exact (ite_eq_right he).trans (ite_eq_right he).symm

end
end GenericStabilizer.ProjectedCommutatorWeighted
