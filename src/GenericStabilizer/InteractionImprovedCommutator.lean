import GenericStabilizer.ProjectedCommutatorWeighted

/-! The improved commutator estimate for the genuine syndrome SW generator. -/
namespace GenericStabilizer.InteractionImprovedCommutator
open CSSHilbert FractionalDimension PauliInteractionNorm InteractionWeightedOverlap
open InteractionCommutator ProjectedCommutatorWeighted
open CoherentPauliLift CoherentPauliLift.LocalSupport CheckGeneration
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {C : BinaryStabilizer n} {ι ϑ : Type*} [Fintype ι] [Fintype ϑ]
variable (K : CoherentPauliLift C) (G : GeneratingPresentation C)

def swTerm (Y : ϑ → Finset (Fin n)) (v : ϑ → Finset (Fin G.generatorCount))
    (V : ϑ → Module.End ℂ (Hilbert n)) (j : ϑ) : Module.End ℂ (Hilbert n) :=
  localSWGenerator K G (containedChecks G (Y j)) (v j) (V j)

def offTerm (Y : ϑ → Finset (Fin n)) (V : ϑ → Module.End ℂ (Hilbert n))
    (j : ϑ) : Module.End ℂ (Hilbert n) :=
  localOffDiagonal K G (containedChecks G (Y j)) (V j)

def improvedPair (X : ι → Finset (Fin n)) (Y : ϑ → Finset (Fin n))
    (D : ι → Module.End ℂ (Hilbert n)) (v : ϑ → Finset (Fin G.generatorCount))
    (V : ϑ → Module.End ℂ (Hilbert n)) (ij : ι × ϑ) : Module.End ℂ (Hilbert n) :=
  projectedPair K G (X ij.1) (Y ij.2) (D ij.1) (swTerm K G Y v V ij.2)

theorem swTerm_norm_le_offTerm (Y : ϑ → Finset (Fin n))
    (v : ϑ → Finset (Fin G.generatorCount)) (V : ϑ → Module.End ℂ (Hilbert n)) (j : ϑ) :
    operatorNorm (swTerm K G Y v V j) ≤ 2 * operatorNorm (offTerm K G Y V j) := by
  unfold swTerm offTerm
  rw [← localSWGenerator_offDiagonal K G (containedChecks G (Y j)) (v j) (V j)]
  exact localSWGenerator_norm_le K G _ _ _

theorem normAt_swTerm_le (κ : ℝ) (Y : ϑ → Finset (Fin n))
    (v : ϑ → Finset (Fin G.generatorCount)) (V : ϑ → Module.End ℂ (Hilbert n)) (q : Fin n) :
    normAt κ Y (swTerm K G Y v V) q ≤ 2 * normAt κ Y (offTerm K G Y V) q := by
  unfold normAt weightedStrength
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  by_cases hq : q ∈ Y j
  · simp only [if_pos hq]
    have h := mul_le_mul_of_nonneg_left (swTerm_norm_le_offTerm K G Y v V j) (Real.exp_pos (κ * (Y j).card)).le
    nlinarith
  · simp [hq]

/-- The full physical improved estimate. The old D layer and the current V
layer retain independent weights. Its constant depends polynomially on the
old-layer weight loss whenever the actual distance kernel has that bound. -/
theorem normAt_improvedPair_le
    {Ag cutoff : ℝ} (hAg : 0 < Ag) (hgen : HasQuadraticGeneration G Ag cutoff)
    (Delta : ℕ) (hDelta : 0 < Delta)
    (hweight : ∀ j, pauliWeight (G.generator j) ≤ Delta)
    (κ' κD κA : ℝ) (hκ' : 0 ≤ κ') (hκD : κ' < κD) (hκA : κ' ≤ κA)
    (d w Ck : ℝ) (hd0 : 0 ≤ d) (hw0 : 0 ≤ w) (hCk0 : 0 ≤ Ck)
    (X : ι → Finset (Fin n)) (Y : ϑ → Finset (Fin n))
    (D : ι → Module.End ℂ (Hilbert n)) (V : ϑ → Module.End ℂ (Hilbert n))
    (u : ι → Finset (Fin G.generatorCount)) (v : ϑ → Finset (Fin G.generatorCount))
    (hcorr : ∀ i, D i ≠ 0 → C.Correctable (X i))
    (hsmall : ∀ i, D i ≠ 0 → ((X i).card : ℝ) < cutoff)
    (hDlocal : ∀ i, StronglySupported K G (D i) (X i))
    (hDsyndrome : ∀ i, HasCheckSyndrome K G (u i) (D i))
    (hDself : ∀ i, star (D i) = D i)
    (hDblock : ∀ i, Commute (D i) (localCheckProjector K G (containedChecks G (X i))))
    (hVlocal : ∀ j, StronglySupported K G (V j) (Y j))
    (hVsyndrome : ∀ j, HasCheckSyndrome K G (v j) (V j))
    (hVself : ∀ j, star (V j) = V j)
    (hd : ∀ q, normAt κD X D q ≤ d)
    (hw : ∀ q, normAt κA Y (offTerm K G Y V) q ≤ w)
    (hkernel : ∀ x : Fin n, (∑ y : Fin n, if G.graph.Reachable x y then
      Real.exp (-(κD - κ') * QuadraticFillingRecurrence.speed Ag Delta *
        (G.graph.dist x y : ℝ)) else 0) ≤ Ck) (q : Fin n) :
    normAt κ' (pairSupport X Y) (improvedPair K G X Y D v V) q ≤
      12 * d * w * (1 / (κD - κ') + Delta * Ck) := by
  let A := swTerm K G Y v V
  have hAlocal (j : ϑ) : StronglySupported K G (A j) (Y j) :=
    localSWGenerator_stronglySupported K G (Y j) (v j) (V j) (hVlocal j)
  have hAsyn (j : ϑ) : HasCheckSyndrome K G (v j) (A j) :=
    localSWGenerator_syndrome K G _ _ _ (hVsyndrome j)
  have hAself (j : ϑ) : star (A j) = -A j :=
    localSWGenerator_anti_self K G _ _ _ (hVself j)
  have hAnorm (x : Fin n) : normAt κA Y A x ≤ 2 * w :=
    (normAt_swTerm_le K G κA Y v V x).trans (mul_le_mul_of_nonneg_left (hw x) (by norm_num))
  let eligible (i : ι) (j : ϑ) := projectedPair K G (X i) (Y j) (D i) (A j) ≠ 0
  let leftTerm (i : ι) (j : ϑ) : ℝ := if q ∈ X i then
    Real.exp (κ' * (X i).card) * operatorNorm (D i) *
      (if ¬ Disjoint (X i) (Y j) then Real.exp (κA * (Y j).card) * operatorNorm (A j) else 0) else 0
  let rightTerm (i : ι) (j : ϑ) : ℝ := if q ∈ Y j then
    Real.exp (κA * (Y j).card) * operatorNorm (A j) *
      (if eligible i j then Real.exp (κ' * (X i).card) * operatorNorm (D i) else 0) else 0
  have hleft : (∑ i : ι, ∑ j : ϑ, leftTerm i j) ≤ (2 * w) / (κD - κ') * d := by
    have he : (∑ i : ι, ∑ j : ϑ, leftTerm i j) =
        halfOverlap κ' κA X Y (fun i => operatorNorm (D i)) (fun j => operatorNorm (A j)) q := by
      unfold halfOverlap overlapStrength
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hqi : q ∈ X i <;> simp only [leftTerm, hqi, ↓reduceIte,
        Finset.mul_sum, Finset.sum_const_zero]
    rw [he]
    exact halfOverlap_mixed_le κ' κD κA hκD X Y _ _
      (fun i => operatorNorm_nonneg _) (fun j => operatorNorm_nonneg _)
      d (2 * w) (by positivity) hd hAnorm q
  have hright : (∑ i : ι, ∑ j : ϑ, rightTerm i j) ≤ 2 * Delta * d * Ck * w := by
    rw [Finset.sum_comm]
    calc
      _ ≤ (2 * Delta * d * Ck) * normAt κA Y (offTerm K G Y V) q := by
        rw [normAt, weightedStrength, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro j hj
        by_cases hqj : q ∈ Y j
        · simp only [rightTerm, hqj, ↓reduceIte, ← Finset.mul_sum]
          have hc := projectedPair_contact_sum_le K G hAg hgen Delta hDelta hweight
            κ' κD hκD.le d Ck hd0 hCk0 X D u hcorr hsmall hDlocal hDsyndrome hDself hDblock hd
            (Y j) (v j) (A j) (hAsyn j) (hAself j) hkernel
          have hcard := card_mul_localSWGenerator_norm_le K G (containedChecks G (Y j)) (v j) (V j)
          have hfac : 0 ≤ Real.exp (κA * (Y j).card) * operatorNorm (A j) :=
            mul_nonneg (Real.exp_pos _).le (operatorNorm_nonneg _)
          calc
            _ ≤ (Real.exp (κA * (Y j).card) * operatorNorm (A j)) *
                ((v j).card * Delta * d * Ck) := mul_le_mul_of_nonneg_left hc hfac
            _ = (Real.exp (κA * (Y j).card) * Delta * d * Ck) *
                ((v j).card * operatorNorm (A j)) := by ring
            _ ≤ (Real.exp (κA * (Y j).card) * Delta * d * Ck) *
                (2 * operatorNorm (offTerm K G Y V j)) :=
              mul_le_mul_of_nonneg_left hcard (by positivity)
            _ = _ := by ring
        · simp [rightTerm, hqj]
      _ ≤ 2 * Delta * d * Ck * w := mul_le_mul_of_nonneg_left (hw q) (by positivity)
  calc
    normAt κ' (pairSupport X Y) (improvedPair K G X Y D v V) q ≤
        ∑ i : ι, ∑ j : ϑ, 6 * (leftTerm i j + rightTerm i j) := by
      rw [normAt, weightedStrength, Fintype.sum_prod_type]
      exact Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun j hj =>
        projectedPair_site_bound K G κ' κA hκ' hκA (X i) (Y j) (D i) (A j)
          (hDlocal i).1 (hAlocal j).1 q))
    _ = 6 * ((∑ i : ι, ∑ j : ϑ, leftTerm i j) + (∑ i : ι, ∑ j : ϑ, rightTerm i j)) := by
      simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ 6 * ((2 * w) / (κD - κ') * d + 2 * Delta * d * Ck * w) :=
      mul_le_mul_of_nonneg_left (add_le_add hleft hright) (by norm_num)
    _ = _ := by ring

end
end GenericStabilizer.InteractionImprovedCommutator
