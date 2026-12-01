import GenericStabilizer.GlobalRelativeEnergyBound
import GenericStabilizer.RelativeEnergySpectralGap

/-! The relative form estimate is controlled by actual listed-check incidence.
The local projectors may use buffered regions; their volume never enters an
exponential interaction weight. -/
namespace GenericStabilizer.CheckIncidenceRelativeEnergy
open CSSHilbert FractionalDimension CoherentPauliLift CoherentPauliLift.LocalSupport
open LocalProjectorIndistinguishability LocalProjectorEnergyBound
open GlobalRelativeEnergyBound RelativeEnergySpectralGap PauliInteractionNorm
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {C : BinaryStabilizer n}
variable (K : CoherentPauliLift C) (G : GeneratingPresentation C)
variable {ι : Type*} [Fintype ι]

theorem check_double_sum
    (J : ι → Finset (Fin G.generatorCount)) (a : ι → ℝ) (e : Fin G.generatorCount → ℝ) :
    (∑ i : ι, a i * (∑ j ∈ J i, e j)) =
      ∑ j : Fin G.generatorCount, (∑ i : ι, if j ∈ J i then a i else 0) * e j := by
  have he (i : ι) : (∑ j ∈ J i, e j) = ∑ j : Fin G.generatorCount, if j ∈ J i then e j else 0 := by simp
  simp_rw [he,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hij : j ∈ J i <;> simp [hij]

theorem global_quadraticForm_bound
    (J : ι → Finset (Fin G.generatorCount)) (D : ι → Module.End ℂ (Hilbert n))
    (hleft : ∀ i, localCheckProjector K G (J i) * D i = 0)
    (hright : ∀ i, D i * localCheckProjector K G (J i) = 0)
    (W : ℝ) (hW : ∀ j, (checkSupport G j).Nonempty →
      (∑ i : ι, if j ∈ J i then operatorNorm (D i) else 0) ≤ W)
    (f : Hilbert n) :
    ‖inner ℂ f ((∑ i : ι, D i) f)‖ ≤ W * (inner ℂ f (checkHamiltonian K G f)).re := by
  calc
    _ = ‖∑ i : ι, inner ℂ f (D i f)‖ := by rw [LinearMap.sum_apply,inner_sum]
    _ ≤ ∑ i : ι, ‖inner ℂ f (D i f)‖ := norm_sum_le _ _
    _ ≤ ∑ i : ι, operatorNorm (D i) * (∑ j ∈ J i, ‖checkPenalty K (checkLabel G j) f‖^2) :=
      Finset.sum_le_sum (fun i _ => quadraticForm_bound_of_local_annihilation K G (J i)
        (D i) (hleft i) (hright i) f)
    _ = ∑ j : Fin G.generatorCount, (∑ i : ι, if j ∈ J i then operatorNorm (D i) else 0) *
        ‖checkPenalty K (checkLabel G j) f‖^2 := check_double_sum G J (fun i => operatorNorm (D i)) _
    _ ≤ ∑ j : Fin G.generatorCount, W * ‖checkPenalty K (checkLabel G j) f‖^2 := by
      apply Finset.sum_le_sum
      intro j hj
      by_cases hempty : checkSupport G j = ∅
      · rw [checkPenalty_eq_zero_of_empty_support K G j hempty]
        simp
      · exact mul_le_mul_of_nonneg_right (hW j (Finset.nonempty_iff_ne_empty.mpr hempty)) (sq_nonneg _)
    _ = _ := by rw [checkHamiltonian_energy_eq_sum K G f,Finset.mul_sum]

theorem relative_energy_interval
    (J : ι → Finset (Fin G.generatorCount)) (D : ι → Module.End ℂ (Hilbert n))
    (hleft : ∀ i, localCheckProjector K G (J i) * D i = 0)
    (hright : ∀ i, D i * localCheckProjector K G (J i) = 0)
    (W : ℝ) (hW : ∀ j, (checkSupport G j).Nonempty →
      (∑ i : ι, if j ∈ J i then operatorNorm (D i) else 0) ≤ W) (f : Hilbert n) :
    (1-W) * (inner ℂ f (checkHamiltonian K G f)).re ≤
      (inner ℂ f ((checkHamiltonian K G+∑ i : ι,D i) f)).re ∧
    (inner ℂ f ((checkHamiltonian K G+∑ i : ι,D i) f)).re ≤
      (1+W) * (inner ℂ f (checkHamiltonian K G f)).re := by
  have hb := global_quadraticForm_bound K G J D hleft hright W hW f
  have ha := (Complex.abs_re_le_norm (inner ℂ f ((∑ i : ι,D i) f))).trans hb
  have hab := abs_le.mp ha
  simp only [LinearMap.add_apply,inner_add_right,Complex.add_re]
  constructor <;> nlinarith [hab.1,hab.2]

theorem total_mul_global_zero
    (J : ι → Finset (Fin G.generatorCount)) (D : ι → Module.End ℂ (Hilbert n))
    (hright : ∀ i, D i * localCheckProjector K G (J i) = 0) :
    (checkHamiltonian K G+∑ i : ι,D i) * projector K = 0 := by
  rw [add_mul,checkHamiltonian_mul_projector,zero_add,Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro i hi
  calc
    D i * projector K = D i * (localCheckProjector K G (J i) * projector K) := by
      rw [localProjector_mul_global]
    _ = 0 := by rw [← mul_assoc,hright,zero_mul]

theorem global_mul_total_zero
    (J : ι → Finset (Fin G.generatorCount)) (D : ι → Module.End ℂ (Hilbert n))
    (hleft : ∀ i, localCheckProjector K G (J i) * D i = 0) :
    projector K * (checkHamiltonian K G+∑ i : ι,D i) = 0 := by
  rw [mul_add,projector_mul_checkHamiltonian,zero_add,Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro i hi
  calc
    projector K * D i = (projector K * localCheckProjector K G (J i)) * D i := by
      rw [global_mul_localProjector]
    _ = 0 := by rw [mul_assoc,hleft,mul_zero]

theorem relative_total_coercive
    (J : ι → Finset (Fin G.generatorCount)) (D : ι → Module.End ℂ (Hilbert n))
    (hleft : ∀ i, localCheckProjector K G (J i) * D i = 0)
    (hright : ∀ i, D i * localCheckProjector K G (J i) = 0)
    (W : ℝ) (hW1 : W < 1) (hW : ∀ j, (checkSupport G j).Nonempty →
      (∑ i : ι, if j ∈ J i then operatorNorm (D i) else 0) ≤ W) (f : Hilbert n) :
    (1-W)*‖(1-projector K) f‖^2 ≤
      (inner ℂ f ((checkHamiltonian K G+∑ i : ι,D i) f)).re :=
  (mul_le_mul_of_nonneg_left (checkHamiltonian_coercive K G f) (by linarith)).trans
    (relative_energy_interval K G J D hleft hright W hW f).1

end
end GenericStabilizer.CheckIncidenceRelativeEnergy
