import GenericStabilizer.InteractionSWNormalForm
import GenericStabilizer.InteractionFiniteNorm

/-! Actual linear splitting of the diagonal history inside projected commutators. -/
set_option backward.isDefEq.respectTransparency false
namespace GenericStabilizer.InteractionSWHistoryAlgebra
open CSSHilbert FractionalDimension PauliInteractionNorm
open CoherentPauliLift CoherentPauliLift.LocalSupport
open InteractionCommutator InteractionImprovedCommutator ProjectedCommutatorWeighted
open InteractionFiniteNorm InteractionSWStep
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {C : BinaryStabilizer n} {ι ϑ σ : Type*} [Fintype ι] [Fintype ϑ]
variable (K : CoherentPauliLift C) (G : GeneratingPresentation C)

theorem projectedPair_sum_left (R S : Finset (Fin n)) (s : Finset σ)
    (D : σ → Module.End ℂ (Hilbert n)) (A : Module.End ℂ (Hilbert n)) :
    projectedPair K G R S (∑ i ∈ s, D i) A = ∑ i ∈ s, projectedPair K G R S (D i) A := by
  unfold projectedPair
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact map_sum (localOffLinear K G (containedChecks G (R ∪ S))) _ s

theorem improvedPair_sum_left (X : ι → Finset (Fin n)) (Y : ϑ → Finset (Fin n))
    (s : Finset σ) (D : σ → ι → Module.End ℂ (Hilbert n))
    (v : ϑ → Finset (Fin G.generatorCount)) (V : ϑ → Module.End ℂ (Hilbert n)) (ij : ι × ϑ) :
    improvedPair K G X Y (fun i => ∑ h ∈ s, D h i) v V ij =
      ∑ h ∈ s, improvedPair K G X Y (D h) v V ij :=
  projectedPair_sum_left K G (X ij.1) (Y ij.2) s (fun h => D h ij.1) (swTerm K G Y v V ij.2)

theorem normAt_improved_history_le (κ : ℝ) (X : ι → Finset (Fin n)) (Y : ϑ → Finset (Fin n))
    (s : Finset σ) (D : σ → ι → Module.End ℂ (Hilbert n))
    (v : ϑ → Finset (Fin G.generatorCount)) (V : ϑ → Module.End ℂ (Hilbert n)) (q : Fin n) :
    normAt κ (pairSupport X Y) (improvedPair K G X Y (fun i => ∑ h ∈ s, D h i) v V) q ≤
      ∑ h ∈ s, normAt κ (pairSupport X Y) (improvedPair K G X Y (D h) v V) q := by
  have he : improvedPair K G X Y (fun i => ∑ h ∈ s, D h i) v V =
      fun ij => ∑ h ∈ s, improvedPair K G X Y (D h) v V ij := by
    funext ij
    exact improvedPair_sum_left K G X Y s D v V ij
  rw [he]
  exact normAt_sum_le κ (pairSupport X Y) s (fun h => improvedPair K G X Y (D h) v V) q

/-- Recent layers use the ordinary physical commutator estimate; their small
history tail, rather than an unproved improvement, supplies the contraction. -/
theorem normAt_improvedPair_coarse_le (κ' κ : ℝ) (hκ' : 0 ≤ κ') (hκ : κ' < κ)
    (X : ι → Finset (Fin n)) (Y : ϑ → Finset (Fin n))
    (D : ι → Module.End ℂ (Hilbert n)) (V : ϑ → Module.End ℂ (Hilbert n))
    (v : ϑ → Finset (Fin G.generatorCount))
    (hD : ∀ i, OperatorSupported (D i) (X i))
    (hV : ∀ j, StronglySupported K G (V j) (Y j))
    (d w : ℝ) (hd0 : 0 ≤ d) (hw0 : 0 ≤ w)
    (hd : ∀ q, normAt κ X D q ≤ d)
    (hw : ∀ q, normAt κ Y (offTerm K G Y V) q ≤ w) (q : Fin n) :
    normAt κ' (pairSupport X Y) (improvedPair K G X Y D v V) q ≤ 24 * d * w / (κ - κ') := by
  have hA (j : ϑ) : OperatorSupported (swTerm K G Y v V j) (Y j) :=
    (localSWGenerator_stronglySupported K G _ _ _ (hV j)).1
  have hAn (x : Fin n) : normAt κ Y (swTerm K G Y v V) x ≤ 2 * w :=
    (normAt_swTerm_le K G κ Y v V x).trans (mul_le_mul_of_nonneg_left (hw x) (by norm_num))
  have hp := normAt_pairCommutator_le κ' κ hκ' hκ X Y D (swTerm K G Y v V)
    hD hA d (2 * w) hd0 (by positivity) hd hAn q
  have ho := normAt_localOffDiagonal_le K G κ' (pairSupport X Y)
    (pairCommutator D (swTerm K G Y v V)) q
  calc
    _ ≤ 3 * normAt κ' (pairSupport X Y) (pairCommutator D (swTerm K G Y v V)) q := ho
    _ ≤ 3 * (4 * d * (2 * w) / (κ - κ')) := mul_le_mul_of_nonneg_left hp (by norm_num)
    _ = _ := by ring

/-- The same ordinary estimate controls the unprojected raw commutator. -/
theorem normAt_SW_commutator_le (κ' κ : ℝ) (hκ' : 0 ≤ κ') (hκ : κ' < κ)
    (X : ι → Finset (Fin n)) (Y : ϑ → Finset (Fin n))
    (D : ι → Module.End ℂ (Hilbert n)) (V : ϑ → Module.End ℂ (Hilbert n))
    (v : ϑ → Finset (Fin G.generatorCount))
    (hD : ∀ i, OperatorSupported (D i) (X i))
    (hV : ∀ j, StronglySupported K G (V j) (Y j))
    (d w : ℝ) (hd0 : 0 ≤ d) (hw0 : 0 ≤ w)
    (hd : ∀ q, normAt κ X D q ≤ d)
    (hw : ∀ q, normAt κ Y (offTerm K G Y V) q ≤ w) (q : Fin n) :
    normAt κ' (pairSupport X Y) (pairCommutator D (swTerm K G Y v V)) q ≤
      8 * d * w / (κ - κ') := by
  have hA (j : ϑ) : OperatorSupported (swTerm K G Y v V j) (Y j) :=
    (localSWGenerator_stronglySupported K G _ _ _ (hV j)).1
  have hAn (x : Fin n) : normAt κ Y (swTerm K G Y v V) x ≤ 2 * w :=
    (normAt_swTerm_le K G κ Y v V x).trans (mul_le_mul_of_nonneg_left (hw x) (by norm_num))
  have h := normAt_pairCommutator_le κ' κ hκ' hκ X Y D (swTerm K G Y v V)
    hD hA d (2 * w) hd0 (by positivity) hd hAn q
  convert h using 1 <;> ring

end
end GenericStabilizer.InteractionSWHistoryAlgebra
