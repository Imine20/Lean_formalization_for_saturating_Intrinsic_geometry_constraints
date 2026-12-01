import GenericStabilizer.InteractionIntegratedTail
import GenericStabilizer.InteractionImprovedCommutator

/-! One actual finite-interaction SW rotation, with concrete local remainders. -/
set_option backward.isDefEq.respectTransparency false
namespace GenericStabilizer.InteractionSWStep
open CSSHilbert FractionalDimension PauliInteractionNorm
open CoherentPauliLift CoherentPauliLift.LocalSupport
open InteractionCommutator InteractionWeightedOverlap InteractionImprovedCommutator
open InteractionCoalescing InteractionConjugation InteractionSeries
open scoped BigOperators Classical
noncomputable section
universe u
variable {n : ℕ} {C : BinaryStabilizer n} {ι ϑ : Type u} [Fintype ι] [Fintype ϑ]
variable (K : CoherentPauliLift C) (G : GeneratingPresentation C)

def blockTerm (Y : ϑ → Finset (Fin n)) (V : ϑ → Module.End ℂ (Hilbert n))
    (j : ϑ) : Module.End ℂ (Hilbert n) :=
  localBlockDiagonal K G (containedChecks G (Y j)) (V j)

def negativeSW (Y : ϑ → Finset (Fin n)) (v : ϑ → Finset (Fin G.generatorCount))
    (V : ϑ → Module.End ℂ (Hilbert n)) (j : ϑ) : Module.End ℂ (Hilbert n) :=
  -swTerm K G Y v V j

def negativeOff (Y : ϑ → Finset (Fin n)) (V : ϑ → Module.End ℂ (Hilbert n))
    (j : ϑ) : Module.End ℂ (Hilbert n) := -offTerm K G Y V j

def stepTail (X : ι → Finset (Fin n)) (Y : ϑ → Finset (Fin n))
    (u : ι → Finset (Fin G.generatorCount)) (v : ϑ → Finset (Fin G.generatorCount))
    (D : ι → Module.End ℂ (Hilbert n)) (V : ϑ → Module.End ℂ (Hilbert n))
    (z : Label G) : Module.End ℂ (Hilbert n) :=
  integratedTail G Y Y v v (negativeSW K G Y v V) (negativeOff K G Y V) z +
    conjugationTail G Y X v u (negativeSW K G Y v V) D 2 z +
    conjugationTail G Y Y v v (negativeSW K G Y v V) V 1 z

theorem normAt_neg (κ : ℝ) (X : ι → Finset (Fin n))
    (T : ι → Module.End ℂ (Hilbert n)) (q : Fin n) :
    normAt κ X (fun i => -T i) q = normAt κ X T q := by
  simp only [normAt, weightedStrength, operatorNorm_neg]

theorem normAt_add_le (κ : ℝ) (X : ι → Finset (Fin n))
    (T U : ι → Module.End ℂ (Hilbert n)) (q : Fin n) :
    normAt κ X (fun i => T i + U i) q ≤ normAt κ X T q + normAt κ X U q := by
  unfold normAt weightedStrength
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  by_cases hq : q ∈ X i
  · simp only [if_pos hq]
    have h := mul_le_mul_of_nonneg_left (operatorNorm_add_le (T i) (U i)) (Real.exp_pos (κ * (X i).card)).le
    simpa only [mul_add] using h
  · simp [hq]

theorem normAt_three_add_le (κ : ℝ) (X : ι → Finset (Fin n))
    (T U V : ι → Module.End ℂ (Hilbert n)) (q : Fin n) :
    normAt κ X (fun i => T i + U i + V i) q ≤
      (normAt κ X T q + normAt κ X U q) + normAt κ X V q := by
  exact (normAt_add_le κ X (fun i => T i + U i) V q).trans
    (add_le_add (normAt_add_le κ X T U q) le_rfl)

theorem sum_SW_equation (Y : ϑ → Finset (Fin n))
    (v : ϑ → Finset (Fin G.generatorCount)) (V : ϑ → Module.End ℂ (Hilbert n))
    (hself : ∀ j, star (V j) = V j) (hstrong : ∀ j, StronglySupported K G (V j) (Y j))
    (hsyndrome : ∀ j, HasCheckSyndrome K G (v j) (V j)) :
    checkHamiltonian K G * (∑ j, swTerm K G Y v V j) -
      (∑ j, swTerm K G Y v V j) * checkHamiltonian K G + ∑ j, V j =
      ∑ j, blockTerm K G Y V j := by
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun j hj =>
    localSW_equation_of_strongSupport K G (Y j) (v j) (V j) (hself j) (hstrong j) (hsyndrome j))

theorem negativeOff_sum_eq_commutator (Y : ϑ → Finset (Fin n))
    (v : ϑ → Finset (Fin G.generatorCount)) (V : ϑ → Module.End ℂ (Hilbert n))
    (hself : ∀ j, star (V j) = V j) (hstrong : ∀ j, StronglySupported K G (V j) (Y j))
    (hsyndrome : ∀ j, HasCheckSyndrome K G (v j) (V j)) :
    (∑ j, negativeOff K G Y V j) =
      (∑ j, negativeSW K G Y v V j) * checkHamiltonian K G -
        checkHamiltonian K G * (∑ j, negativeSW K G Y v V j) := by
  have h := sum_SW_equation K G Y v V hself hstrong hsyndrome
  simp only [negativeOff, offTerm, localOffDiagonal, negativeSW, Finset.sum_neg_distrib,
    Finset.sum_sub_distrib, neg_mul, mul_neg]
  change -((∑ j, V j) - ∑ j, blockTerm K G Y V j) = _
  rw [← h]
  abel

/-- Exact algebra before any norm estimate or support truncation. -/
theorem physical_SW_identity (H D V A B : Module.End ℂ (Hilbert n))
    (hSW : H * A - A * H + V = B) :
    physicalConjugate (-A) (H + D + V) = H + D + B + (D * A - A * D) +
      physicalSecondRemainder (-A) H + physicalSecondRemainder (-A) D +
        physicalFirstRemainder (-A) V := by
  rw [← hSW]
  unfold physicalSecondRemainder physicalFirstRemainder physicalConjugate
  noncomm_ring

/-- The explicitly constructed fixed-label interaction is precisely the total
nonlinear remainder in one genuine SW rotation. -/
theorem sum_stepTail_identity
    (X : ι → Finset (Fin n)) (Y : ϑ → Finset (Fin n))
    (u : ι → Finset (Fin G.generatorCount)) (v : ϑ → Finset (Fin G.generatorCount))
    (D : ι → Module.End ℂ (Hilbert n)) (V : ϑ → Module.End ℂ (Hilbert n))
    (hself : ∀ j, star (V j) = V j) (hstrong : ∀ j, StronglySupported K G (V j) (Y j))
    (hsyndrome : ∀ j, HasCheckSyndrome K G (v j) (V j))
    (hsH : ∀ z, Summable (fun k => operatorNorm
      (integratedLayer G Y Y v v (negativeSW K G Y v V) (negativeOff K G Y V) k z)))
    (hsD : ∀ z, Summable (fun k => operatorNorm
      (coalescedLayer G Y X v u (negativeSW K G Y v V) D (k + 2) z)))
    (hsV : ∀ z, Summable (fun k => operatorNorm
      (coalescedLayer G Y Y v v (negativeSW K G Y v V) V (k + 1) z))) :
    physicalConjugate (∑ j, negativeSW K G Y v V j)
        (checkHamiltonian K G + (∑ i, D i) + ∑ j, V j) =
      checkHamiltonian K G + (∑ i, D i) + (∑ j, blockTerm K G Y V j) +
        (∑ ij : ι × ϑ, pairCommutator D (swTerm K G Y v V) ij) +
        ∑ z : Label G, stepTail K G X Y u v D V z := by
  have hH := sum_integratedTail G Y Y v v (negativeSW K G Y v V) (negativeOff K G Y V)
    (checkHamiltonian K G) (negativeOff_sum_eq_commutator K G Y v V hself hstrong hsyndrome) hsH
  have hD := sum_conjugationTail_second G Y X v u (negativeSW K G Y v V) D hsD
  have hV := sum_conjugationTail_first G Y Y v v (negativeSW K G Y v V) V hsV
  simp only [stepTail, Finset.sum_add_distrib, hH, hD, hV, pairCommutator_sum,
    negativeSW, Finset.sum_neg_distrib]
  have h := physical_SW_identity (checkHamiltonian K G) (∑ i, D i) (∑ j, V j)
    (∑ j, swTerm K G Y v V j) (∑ j, blockTerm K G Y V j)
    (sum_SW_equation K G Y v V hself hstrong hsyndrome)
  simpa only [add_assoc] using h

set_option backward.isDefEq.respectTransparency true in
/-- Quantitative local bound on that same concrete nonlinear remainder. -/
theorem stepTail_normAt_le (κ' κ : ℝ) (hκ' : 0 ≤ κ') (hκ : κ' < κ)
    (X : ι → Finset (Fin n)) (Y : ϑ → Finset (Fin n))
    (u : ι → Finset (Fin G.generatorCount)) (v : ϑ → Finset (Fin G.generatorCount))
    (D : ι → Module.End ℂ (Hilbert n)) (V : ϑ → Module.End ℂ (Hilbert n))
    (hD : ∀ i, OperatorSupported (D i) (X i))
    (hV : ∀ j, StronglySupported K G (V j) (Y j))
    (d eta w : ℝ) (hd0 : 0 ≤ d) (heta0 : 0 ≤ eta) (hw0 : 0 ≤ w)
    (hd : ∀ q, normAt κ X D q ≤ d) (heta : ∀ q, normAt κ Y V q ≤ eta)
    (hw : ∀ q, normAt κ Y (offTerm K G Y V) q ≤ w)
    (hsmall : Real.exp 1 * (8 * w / (κ - κ')) < 1) (q : Fin n) :
    let rho := Real.exp 1 * (8 * w / (κ - κ'))
    normAt κ' Prod.fst (stepTail K G X Y u v D V) q ≤
      rho * w / (1 - rho) + rho ^ 2 * d / (1 - rho) + rho * eta / (1 - rho) := by
  let A := negativeSW K G Y v V
  have hA (j : ϑ) : OperatorSupported (A j) (Y j) :=
    ((localSWGenerator_stronglySupported K G (Y j) (v j) (V j) (hV j)).neg).1
  have hO (j : ϑ) : OperatorSupported (negativeOff K G Y V j) (Y j) :=
    ((localOffDiagonal_stronglySupported K G (Y j) (V j) (hV j)).neg).1
  have hAn (x : Fin n) : normAt κ Y A x ≤ 2 * w := by
    rw [show A = fun j => -swTerm K G Y v V j from rfl, normAt_neg]
    exact (normAt_swTerm_le K G κ Y v V x).trans (mul_le_mul_of_nonneg_left (hw x) (by norm_num))
  have hOn (x : Fin n) : normAt κ Y (negativeOff K G Y V) x ≤ w := by
    rw [show negativeOff K G Y V = fun j => -offTerm K G Y V j from rfl, normAt_neg]
    exact hw x
  have he : 4 * (2 * w) / (κ - κ') = 8 * w / (κ - κ') := by ring
  have hs : Real.exp 1 * (4 * (2 * w) / (κ - κ')) < 1 := by simpa only [he] using hsmall
  have hi := integratedTail_normAt_le G Y Y v v A (negativeOff K G Y V)
    κ' κ hκ' hκ hA hO (2 * w) w (by positivity) hw0 hAn hOn hs q
  have h2 := conjugationTail_normAt_le G Y X v u A D κ' κ hκ' hκ hA hD
    (2 * w) d (by positivity) hd0 hAn hd hs 2 (by omega) q
  have h1 := conjugationTail_normAt_le G Y Y v v A V κ' κ hκ' hκ hA (fun j => (hV j).1)
    (2 * w) eta (by positivity) heta0 hAn heta hs 1 le_rfl q
  let I := integratedTail G Y Y v v A (negativeOff K G Y V)
  let D2 := conjugationTail G Y X v u A D 2
  let V1 := conjugationTail G Y Y v v A V 1
  let rho := Real.exp 1 * (8 * w / (κ - κ'))
  have hi' : normAt κ' Prod.fst I q ≤ rho * w / (1 - rho) := by
    simpa only [he] using hi
  have h2' : normAt κ' Prod.fst D2 q ≤ rho ^ 2 * d / (1 - rho) := by
    simpa only [he] using h2
  have h1' : normAt κ' Prod.fst V1 q ≤ rho * eta / (1 - rho) := by
    simpa only [he, pow_one] using h1
  have htail : stepTail K G X Y u v D V = (fun z => I z + D2 z + V1 z) := rfl
  rw [htail]
  have hadd := normAt_three_add_le κ' Prod.fst I D2 V1 q
  exact hadd.trans (add_le_add (add_le_add hi' h2') h1')

end
end GenericStabilizer.InteractionSWStep
