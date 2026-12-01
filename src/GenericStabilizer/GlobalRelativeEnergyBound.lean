import GenericStabilizer.LocalProjectorEnergyBound
import GenericStabilizer.InteractionCommutator

/-!
# True global relative-energy bound from local-vacuum annihilation

A nonidentity listed check contains a physical qubit, so its incident term
norms are bounded by the per-qubit interaction strength. Identity entries of
the original list have exactly zero penalty and need no artificial support
choice. This gives a genuine relative quadratic-form estimate for the sum of
all centered terms, retaining all list indices and multiplicities.
-/
namespace GenericStabilizer.GlobalRelativeEnergyBound
open CSSHilbert FractionalDimension CoherentPauliLift CoherentPauliLift.LocalSupport
open PauliInteractionNorm InteractionCommutator InteractionWeightedOverlap LocalProjectorEnergyBound
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {C : BinaryStabilizer n}
variable (K : CoherentPauliLift C) (G : GeneratingPresentation C)
variable {ι : Type*} [Fintype ι]

theorem checkPenalty_eq_zero_of_empty_support (j : Fin G.generatorCount)
    (hj : checkSupport G j = ∅) : checkPenalty K (checkLabel G j) = 0 := by
  have hcoords (q : Fin n) : (G.generator j).1 q = 0 ∧ (G.generator j).2 q = 0 := by
    have hn : ¬ nonidentityAt (G.generator j) q := by
      intro hq
      have hm := (mem_checkSupport G j q).mpr hq
      rw [hj] at hm
      exact Finset.notMem_empty q hm
    simpa only [nonidentityAt, not_or, not_not] using hn
  have hgen : G.generator j = 0 := Prod.ext
    (funext (fun q => (hcoords q).1)) (funext (fun q => (hcoords q).2))
  have hz : checkLabel G j = 0 := Subtype.ext hgen
  rw [checkPenalty, hz, K.map_zero, sub_self, smul_zero]

private theorem check_incidence_le (κ : ℝ) (hκ : 0 ≤ κ)
    (S : ι → Finset (Fin n)) (D : ι → Module.End ℂ (Hilbert n))
    (W : ℝ) (hW : ∀ q, normAt κ S D q ≤ W)
    (j : Fin G.generatorCount) (hj : (checkSupport G j).Nonempty) :
    (∑ i : ι, if j ∈ containedChecks G (S i) then operatorNorm (D i) else 0) ≤ W := by
  obtain ⟨q, hq⟩ := hj
  calc
    (∑ i : ι, if j ∈ containedChecks G (S i) then operatorNorm (D i) else 0) ≤ normAt κ S D q := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases hji : j ∈ containedChecks G (S i)
      · have hqi : q ∈ S i := (mem_containedChecks G (S i) j).mp hji hq
        simp only [if_pos hji, if_pos hqi]
        have he : 1 ≤ Real.exp (κ * (S i).card) := Real.one_le_exp_iff.mpr (by positivity)
        calc
          operatorNorm (D i) = 1 * operatorNorm (D i) := (one_mul _).symm
          _ ≤ Real.exp (κ * (S i).card) * operatorNorm (D i) :=
            mul_le_mul_of_nonneg_right he (operatorNorm_nonneg _)
      · rw [if_neg hji]
        by_cases hqi : q ∈ S i
        · rw [if_pos hqi]
          exact mul_nonneg (Real.exp_pos _).le (operatorNorm_nonneg _)
        · rw [if_neg hqi]
    _ ≤ W := hW q

private theorem check_double_sum
    (J : ι → Finset (Fin G.generatorCount)) (a : ι → ℝ) (e : Fin G.generatorCount → ℝ) :
    (∑ i : ι, a i * (∑ j ∈ J i, e j)) =
      ∑ j : Fin G.generatorCount, (∑ i : ι, if j ∈ J i then a i else 0) * e j := by
  have he (i : ι) : (∑ j ∈ J i, e j) = ∑ j : Fin G.generatorCount, if j ∈ J i then e j else 0 := by
    simp
  simp_rw [he, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hij : j ∈ J i <;> simp [hij]

/-- The sum of actual locally annihilating terms is relatively form-bounded
 by the unchanged full check Hamiltonian with the uniform local strength W. -/
theorem global_quadraticForm_bound (κ : ℝ) (hκ : 0 ≤ κ)
    (S : ι → Finset (Fin n)) (D : ι → Module.End ℂ (Hilbert n))
    (hleft : ∀ i, localCheckProjector K G (containedChecks G (S i)) * D i = 0)
    (hright : ∀ i, D i * localCheckProjector K G (containedChecks G (S i)) = 0)
    (W : ℝ) (hW : ∀ q, normAt κ S D q ≤ W) (f : Hilbert n) :
    ‖inner ℂ f ((∑ i : ι, D i) f)‖ ≤ W * (inner ℂ f (checkHamiltonian K G f)).re := by
  calc
    ‖inner ℂ f ((∑ i : ι, D i) f)‖ = ‖∑ i : ι, inner ℂ f (D i f)‖ := by
      rw [LinearMap.sum_apply, inner_sum]
    _ ≤ ∑ i : ι, ‖inner ℂ f (D i f)‖ := norm_sum_le _ _
    _ ≤ ∑ i : ι, operatorNorm (D i) *
        (∑ j ∈ containedChecks G (S i), ‖checkPenalty K (checkLabel G j) f‖ ^ 2) :=
      Finset.sum_le_sum (fun i _ => quadraticForm_bound_of_local_annihilation K G
        (containedChecks G (S i)) (D i) (hleft i) (hright i) f)
    _ = ∑ j : Fin G.generatorCount,
        (∑ i : ι, if j ∈ containedChecks G (S i) then operatorNorm (D i) else 0) *
          ‖checkPenalty K (checkLabel G j) f‖ ^ 2 :=
      check_double_sum G (fun i => containedChecks G (S i)) (fun i => operatorNorm (D i)) _
    _ ≤ ∑ j : Fin G.generatorCount, W * ‖checkPenalty K (checkLabel G j) f‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro j hj
      by_cases hempty : checkSupport G j = ∅
      · rw [checkPenalty_eq_zero_of_empty_support K G j hempty]
        simp
      · exact mul_le_mul_of_nonneg_right
          (check_incidence_le G κ hκ S D W hW j (Finset.nonempty_iff_ne_empty.mpr hempty))
          (sq_nonneg _)
    _ = W * (inner ℂ f (checkHamiltonian K G f)).re := by
      rw [checkHamiltonian_energy_eq_sum K G f, Finset.mul_sum]

/-- Two-sided real energy bounds for the actual perturbed operator sum. -/
theorem relative_energy_interval (κ : ℝ) (hκ : 0 ≤ κ)
    (S : ι → Finset (Fin n)) (D : ι → Module.End ℂ (Hilbert n))
    (hleft : ∀ i, localCheckProjector K G (containedChecks G (S i)) * D i = 0)
    (hright : ∀ i, D i * localCheckProjector K G (containedChecks G (S i)) = 0)
    (W : ℝ) (hW : ∀ q, normAt κ S D q ≤ W) (f : Hilbert n) :
    (1 - W) * (inner ℂ f (checkHamiltonian K G f)).re ≤
      (inner ℂ f ((checkHamiltonian K G + ∑ i : ι, D i) f)).re ∧
    (inner ℂ f ((checkHamiltonian K G + ∑ i : ι, D i) f)).re ≤
      (1 + W) * (inner ℂ f (checkHamiltonian K G f)).re := by
  have hb := global_quadraticForm_bound K G κ hκ S D hleft hright W hW f
  have ha := (Complex.abs_re_le_norm (inner ℂ f ((∑ i : ι, D i) f))).trans hb
  have hab := abs_le.mp ha
  simp only [LinearMap.add_apply, inner_add_right, Complex.add_re]
  constructor <;> nlinarith [hab.1, hab.2]

end
end GenericStabilizer.GlobalRelativeEnergyBound
