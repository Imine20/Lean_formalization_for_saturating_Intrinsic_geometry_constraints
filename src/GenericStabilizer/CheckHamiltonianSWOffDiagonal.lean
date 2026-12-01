import GenericStabilizer.CheckHamiltonianSWNorm
import GenericStabilizer.CheckHamiltonianSWLocalSupport
import GenericStabilizer.InteractionSyndromeAlgebra

/-!
# The actual off-diagonal SW maps and their check-syndrome denominator

The generator depends only on the true local off-diagonal part.  Its norm is
bounded by that part divided by the number of violated original checks; the
resulting cancellation of the syndrome cardinality is essential for the
improved projected-commutator estimate.
-/
namespace GenericStabilizer.CoherentPauliLift
open CSSHilbert FractionalDimension PauliInteractionNorm InteractionSyndromeAlgebra
open LocalSupport
open scoped BigOperators Classical symmDiff
noncomputable section
variable {n : ℕ} {C : BinaryStabilizer n}
variable (K : CoherentPauliLift C) (G : GeneratingPresentation C)

def localOffDiagonal (J : Finset (Fin G.generatorCount))
    (V : Module.End ℂ (Hilbert n)) : Module.End ℂ (Hilbert n) :=
  V - localBlockDiagonal K G J V

theorem localOffDiagonal_norm_le (J : Finset (Fin G.generatorCount))
    (V : Module.End ℂ (Hilbert n)) : operatorNorm (localOffDiagonal K G J V) ≤ 3 * operatorNorm V := by
  exact (operatorNorm_sub_le V (localBlockDiagonal K G J V)).trans <| by
    have h := localBlockDiagonal_norm_le K G J V
    linarith

/-- The exact constructed generator discards the local block-diagonal part. -/
theorem localSWGenerator_offDiagonal (J u : Finset (Fin G.generatorCount))
    (V : Module.End ℂ (Hilbert n)) :
    localSWGenerator K G J u (localOffDiagonal K G J V) = localSWGenerator K G J u V := by
  unfold localSWGenerator localOffDiagonal
  have h := localBlockDiagonal_commute K G J V
  congr 1
  rw [mul_sub, sub_mul, h]
  abel

/-- The genuine syndrome energy denominator acts on the off-diagonal norm. -/
theorem localSWGenerator_norm_le_offDiagonal_div (J u : Finset (Fin G.generatorCount))
    (V : Module.End ℂ (Hilbert n)) :
    operatorNorm (localSWGenerator K G J u V) ≤
      2 * operatorNorm (localOffDiagonal K G J V) / (u.card : ℝ) := by
  rw [← localSWGenerator_offDiagonal K G J u V]
  exact localSWGenerator_norm_le_div K G J u (localOffDiagonal K G J V)

/-- The number of violated checks cancels without any loss depending on support size. -/
theorem card_mul_localSWGenerator_norm_le (J u : Finset (Fin G.generatorCount))
    (V : Module.End ℂ (Hilbert n)) :
    (u.card : ℝ) * operatorNorm (localSWGenerator K G J u V) ≤
      2 * operatorNorm (localOffDiagonal K G J V) := by
  by_cases hu : u.Nonempty
  · have hc : (0 : ℝ) < u.card := by exact_mod_cast Finset.card_pos.mpr hu
    have h := (le_div_iff₀ hc).mp (localSWGenerator_norm_le_offDiagonal_div K G J u V)
    nlinarith
  · have hz : u = ∅ := Finset.not_nonempty_iff_eq_empty.mp hu
    rw [hz, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact mul_nonneg (by norm_num) (operatorNorm_nonneg _)

/-- Every local vacuum projection has empty syndrome with respect to the full list. -/
theorem localCheckProjector_empty_syndrome (J : Finset (Fin G.generatorCount)) :
    HasCheckSyndrome K G ∅ (localCheckProjector K G J) := by
  intro j
  simp only [checkSign, Finset.notMem_empty, ite_false, one_smul]
  rw [check_op_eq_one_sub_two_penalty, sub_mul, mul_sub, one_mul, mul_one,
    smul_mul_assoc, mul_smul_comm, checkPenalty_commute_localCheckProjector]

theorem localBlockDiagonal_syndrome (J u : Finset (Fin G.generatorCount))
    (V : Module.End ℂ (Hilbert n)) (hV : HasCheckSyndrome K G u V) :
    HasCheckSyndrome K G u (localBlockDiagonal K G J V) := by
  have hP := localCheckProjector_empty_syndrome K G J
  have hI : HasCheckSyndrome K G ∅ 1 := by intro j; simp [checkSign]
  have hQ := syndrome_sub K G hI hP
  have hleft := syndrome_mul K G (syndrome_mul K G hP hV) hP
  have hright := syndrome_mul K G (syndrome_mul K G hQ hV) hQ
  exact syndrome_add K G (by simpa using hleft) (by simpa using hright)

theorem localOffDiagonal_syndrome (J u : Finset (Fin G.generatorCount))
    (V : Module.End ℂ (Hilbert n)) (hV : HasCheckSyndrome K G u V) :
    HasCheckSyndrome K G u (localOffDiagonal K G J V) :=
  syndrome_sub K G hV (localBlockDiagonal_syndrome K G J u V hV)

theorem localSWGenerator_syndrome (J u : Finset (Fin G.generatorCount))
    (V : Module.End ℂ (Hilbert n)) (hV : HasCheckSyndrome K G u V) :
    HasCheckSyndrome K G u (localSWGenerator K G J u V) := by
  have hP := localCheckProjector_empty_syndrome K G J
  have hleft : (∅ ∆ u) = u := by ext j; simp [Finset.mem_symmDiff]
  have hright : (u ∆ ∅) = u := by ext j; simp [Finset.mem_symmDiff]
  exact syndrome_smul K G (syndrome_sub K G
    (by simpa only [hleft] using syndrome_mul K G hP hV)
    (by simpa only [hright] using syndrome_mul K G hV hP)) _

theorem localOffDiagonal_stronglySupported (R : Finset (Fin n))
    (V : Module.End ℂ (Hilbert n)) (hV : StronglySupported K G V R) :
    StronglySupported K G (localOffDiagonal K G (containedChecks G R) V) R :=
  hV.sub (localBlockDiagonal_stronglySupported K G R V hV)

end
end GenericStabilizer.CoherentPauliLift
