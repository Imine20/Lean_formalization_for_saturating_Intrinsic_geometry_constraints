import GenericStabilizer.InteractionNestedCommutator
import GenericStabilizer.CheckHamiltonianSWConjugation

/-!
# The finite interaction expansion is the actual exponential series

Each finite nested interaction sums exactly to the corresponding iterated
commutator of the full physical operators.  This module transfers that
identity to the Banach-algebra Hadamard expansion, including its true tails.
-/
set_option backward.isDefEq.respectTransparency false

namespace GenericStabilizer.InteractionNestedConjugationBridge
open CSSHilbert FractionalDimension PauliInteractionNorm
open InteractionCommutator InteractionNestedCommutator OperatorConjugation
open CoherentPauliLift CoherentPauliLift.LocalSupport
open scoped BigOperators Classical
noncomputable section
universe u
variable {n : ℕ} {ι ϑ : Type u} [Fintype ι] [Fintype ϑ]

/-- No separate formal commutator is used in the analytic expansion. -/
theorem nestedOperator_toCLM (A B : Module.End ℂ (Hilbert n)) (r : ℕ) :
    LinearMap.toContinuousLinearMap (nestedOperator A B r) =
      (commutatorMap (LinearMap.toContinuousLinearMap A) ^ r)
        (LinearMap.toContinuousLinearMap B) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change LinearMap.toContinuousLinearMap A *
        LinearMap.toContinuousLinearMap (nestedOperator A B r) -
      LinearMap.toContinuousLinearMap (nestedOperator A B r) *
        LinearMap.toContinuousLinearMap A = _
    rw [ih, pow_succ', mul_apply_eq_comp, commutatorMap_apply]

/-- A finite expansion layer with its true exponential coefficient. -/
def layer (T : ι → Module.End ℂ (Hilbert n)) (U : ϑ → Module.End ℂ (Hilbert n))
    (r : ℕ) : Module.End ℂ (Hilbert n) :=
  ((r.factorial : ℂ)⁻¹) • ∑ z : Index ι ϑ r, nestedTerm T U r z

theorem layer_toCLM (T : ι → Module.End ℂ (Hilbert n))
    (U : ϑ → Module.End ℂ (Hilbert n)) (r : ℕ) :
    LinearMap.toContinuousLinearMap (layer T U r) =
      ((r.factorial : ℂ)⁻¹) •
        ((commutatorMap (LinearMap.toContinuousLinearMap (∑ i : ι, T i)) ^ r)
          (LinearMap.toContinuousLinearMap (∑ j : ϑ, U j))) := by
  rw [layer, map_smul, nestedTerm_sum, nestedOperator_toCLM]

theorem toCLM_mul (A B : Module.End ℂ (Hilbert n)) :
    LinearMap.toContinuousLinearMap (A * B) =
      LinearMap.toContinuousLinearMap A * LinearMap.toContinuousLinearMap B := by
  ext v
  rfl

theorem physicalConjugate_toCLM (A B : Module.End ℂ (Hilbert n)) :
    LinearMap.toContinuousLinearMap (physicalConjugate A B) =
      NormedSpace.exp (LinearMap.toContinuousLinearMap A) *
        LinearMap.toContinuousLinearMap B *
          NormedSpace.exp (-LinearMap.toContinuousLinearMap A) := by
  rw [physicalConjugate, toCLM_mul, toCLM_mul]
  change NormedSpace.exp (LinearMap.toContinuousLinearMap A) *
      LinearMap.toContinuousLinearMap B * NormedSpace.exp (LinearMap.toContinuousLinearMap (-A)) = _
  rw [map_neg]

/-- The actual full conjugate is the convergent sum of the finite interaction layers. -/
theorem layers_hasSum (T : ι → Module.End ℂ (Hilbert n))
    (U : ϑ → Module.End ℂ (Hilbert n)) :
    HasSum (fun r : ℕ => LinearMap.toContinuousLinearMap (layer T U r))
      (LinearMap.toContinuousLinearMap
        (physicalConjugate (∑ i : ι, T i) (∑ j : ϑ, U j))) := by
  simpa only [layer_toCLM, physicalFirstRemainder, physicalSecondRemainder,
    map_sub, physicalConjugate_toCLM, toCLM_mul] using conjugation_hasSum
    (LinearMap.toContinuousLinearMap (∑ i : ι, T i))
    (LinearMap.toContinuousLinearMap (∑ j : ϑ, U j))

/-- The nonconstant layers sum to the true first remainder. -/
theorem layers_first_tail_hasSum (T : ι → Module.End ℂ (Hilbert n))
    (U : ϑ → Module.End ℂ (Hilbert n)) :
    HasSum (fun r : ℕ => LinearMap.toContinuousLinearMap (layer T U (r + 1)))
      (LinearMap.toContinuousLinearMap
        (physicalFirstRemainder (∑ i : ι, T i) (∑ j : ϑ, U j))) := by
  simpa only [layer_toCLM, physicalFirstRemainder, physicalSecondRemainder,
    map_sub, physicalConjugate_toCLM, toCLM_mul] using conjugation_first_tail_hasSum
    (LinearMap.toContinuousLinearMap (∑ i : ι, T i))
    (LinearMap.toContinuousLinearMap (∑ j : ϑ, U j))

/-- The quadratic and higher layers sum to the true second remainder. -/
theorem layers_second_tail_hasSum (T : ι → Module.End ℂ (Hilbert n))
    (U : ϑ → Module.End ℂ (Hilbert n)) :
    HasSum (fun r : ℕ => LinearMap.toContinuousLinearMap (layer T U (r + 2)))
      (LinearMap.toContinuousLinearMap
        (physicalSecondRemainder (∑ i : ι, T i) (∑ j : ϑ, U j))) := by
  simpa only [layer_toCLM, physicalFirstRemainder, physicalSecondRemainder,
    map_sub, physicalConjugate_toCLM, toCLM_mul] using conjugation_second_tail_hasSum
    (LinearMap.toContinuousLinearMap (∑ i : ι, T i))
    (LinearMap.toContinuousLinearMap (∑ j : ϑ, U j))

/-- Positive-order commutators on an empty region are zero, including scalar inputs. -/
theorem nestedTerm_zero_of_empty_support
    (X : ι → Finset (Fin n)) (Y : ϑ → Finset (Fin n))
    (T : ι → Module.End ℂ (Hilbert n)) (U : ϑ → Module.End ℂ (Hilbert n))
    (hT : ∀ i, OperatorSupported (T i) (X i)) (hU : ∀ j, OperatorSupported (U j) (Y j))
    (r : ℕ) (z : Index ι ϑ (r + 1)) (hz : nestedSupport X Y (r + 1) z = ∅) :
    nestedTerm T U (r + 1) z = 0 := by
  change X z.1 ∪ nestedSupport X Y r z.2 = ∅ at hz
  have hd : Disjoint (X z.1) (nestedSupport X Y r z.2) := by
    rw [(Finset.union_eq_empty.mp hz).1]
    exact Finset.disjoint_empty_left _
  exact sub_eq_zero.mpr (commute_of_disjoint (hT z.1)
    (nestedTerm_supported X Y T U hT hU r z.2) hd)

end
end GenericStabilizer.InteractionNestedConjugationBridge
