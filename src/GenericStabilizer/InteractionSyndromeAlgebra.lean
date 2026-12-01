import GenericStabilizer.PauliSelfAdjointRefinement
import GenericStabilizer.InteractionNestedCommutator

/-! Exact listed-check syndromes under actual physical interaction algebra. -/
namespace GenericStabilizer.InteractionSyndromeAlgebra
open CSSHilbert FractionalDimension CoherentPauliLift PauliInteractionNorm
open InteractionCommutator InteractionNestedCommutator
open scoped BigOperators Classical symmDiff
noncomputable section
variable {n : ℕ} {C : BinaryStabilizer n}
variable (K : CoherentPauliLift C) (G : GeneratingPresentation C)
variable {u v : Finset (Fin G.generatorCount)} {T U : Module.End ℂ (Hilbert n)}

theorem syndrome_zero (u : Finset (Fin G.generatorCount)) : HasCheckSyndrome K G u 0 := by
  intro j
  simp

theorem syndrome_sub (hT : HasCheckSyndrome K G u T) (hU : HasCheckSyndrome K G u U) :
    HasCheckSyndrome K G u (T - U) := by
  have hn : HasCheckSyndrome K G u (-U) := by simpa using syndrome_smul K G hU (-1)
  simpa only [sub_eq_add_neg] using syndrome_add K G hT hn

/-- Products carry precisely the symmetric difference of the original check syndromes. -/
theorem syndrome_mul (hT : HasCheckSyndrome K G u T) (hU : HasCheckSyndrome K G v U) :
    HasCheckSyndrome K G (u ∆ v) (T * U) := by
  intro j
  rw [← mul_assoc, hT j, smul_mul_assoc, mul_assoc, hU j, mul_smul_comm,
    smul_smul, checkSign_symmDiff, mul_assoc]

theorem syndrome_commutator (hT : HasCheckSyndrome K G u T) (hU : HasCheckSyndrome K G v U) :
    HasCheckSyndrome K G (u ∆ v) (T * U - U * T) := by
  have hUT : HasCheckSyndrome K G (u ∆ v) (U * T) := by
    simpa only [symmDiff_comm] using syndrome_mul K G hU hT
  exact syndrome_sub K G (syndrome_mul K G hT hU) hUT

/-- Finite aggregation of actual operators with the same syndrome preserves it. -/
theorem syndrome_sum {ι : Type*} (s : Finset ι) (A : ι → Module.End ℂ (Hilbert n))
    (u : Finset (Fin G.generatorCount)) (hA : ∀ i ∈ s, HasCheckSyndrome K G u (A i)) :
    HasCheckSyndrome K G u (∑ i ∈ s, A i) := by
  intro j
  simp only [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
  exact Finset.sum_congr rfl (fun i hi => hA i hi j)

universe u
variable {ι ϑ : Type u} [Fintype ι] [Fintype ϑ]

noncomputable def nestedSyndrome (a : ι → Finset (Fin G.generatorCount))
    (b : ϑ → Finset (Fin G.generatorCount)) :
    (r : ℕ) → Index ι ϑ r → Finset (Fin G.generatorCount)
  | 0 => b
  | r + 1 => fun z => a z.1 ∆ nestedSyndrome a b r z.2

theorem nestedTerm_syndrome
    (a : ι → Finset (Fin G.generatorCount)) (b : ϑ → Finset (Fin G.generatorCount))
    (T : ι → Module.End ℂ (Hilbert n)) (U : ϑ → Module.End ℂ (Hilbert n))
    (hT : ∀ i, HasCheckSyndrome K G (a i) (T i))
    (hU : ∀ j, HasCheckSyndrome K G (b j) (U j))
    (r : ℕ) (z : Index ι ϑ r) :
    HasCheckSyndrome K G (nestedSyndrome G a b r z) (nestedTerm T U r z) := by
  induction r with
  | zero => exact hU z
  | succ r ih => exact syndrome_commutator K G (hT z.1) (ih z.2)

end
end GenericStabilizer.InteractionSyndromeAlgebra
