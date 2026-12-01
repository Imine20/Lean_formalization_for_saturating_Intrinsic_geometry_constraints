import GenericStabilizer.BufferedCheckIncidence
import GenericStabilizer.LocalProjectorExtension

/-! Each actual local block-diagonal term admits a real energy shift and a
centered term annihilating its linear generation buffer vacuum. -/
namespace GenericStabilizer.BufferedLocalCentering
open CSSHilbert FractionalDimension CSSHilbert.OperatorSpread
open CoherentPauliLift CoherentPauliLift.LocalSupport
open PauliInteractionNorm BufferedCheckIncidence ProjectedCommutatorGeometry
open LocalProjectorIndistinguishability LocalProjectorRealScalar LocalProjectorExtension
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {C : BinaryStabilizer n}
variable (K : CoherentPauliLift C) (G : GeneratingPresentation C)

def bufferSpeed (A : ℝ) (Delta : ℕ) : ℝ := min (QuadraticFillingRecurrence.speed A Delta) 1

theorem bufferSpeed_pos {A : ℝ} (hA : 0 < A) (Delta : ℕ) (hD : 0 < Delta) :
    0 < bufferSpeed A Delta :=
  lt_min (QuadraticFillingRecurrence.speed_pos A Delta hA (by exact_mod_cast hD)) (by norm_num)

/-- Empty-support scalar terms are retained and then exactly centered, rather
than being bounded by a per-site norm that does not see them. -/
theorem empty_supported_scalar (T : Module.End ℂ (Hilbert n)) (hT : OperatorSupported T ∅) :
    ∃ c : ℂ, T = c • 1 := by
  have hp0 (p : Pauli n) (hp : Supported p ∅) : p = 0 := by
    apply Prod.ext <;> funext q
    · exact (hp q (Finset.notMem_empty q)).1
    · exact (hp q (Finset.notMem_empty q)).2
  have hsum : (∑ p : Pauli n, pauliTerm T p) = pauliTerm T 0 := by
    apply Finset.sum_eq_single 0
    · intro p hp hn
      exact pauliTerm_zero_of_not_supported hT p (fun hs => hn (hp0 p hs))
    · intro hn
      exact (hn (Finset.mem_univ _)).elim
  refine ⟨pauliCoeff T 0 0,?_⟩
  calc
    T = ∑ p : Pauli n, pauliTerm T p := (pauliTerms_sum T).symm
    _ = pauliTerm T 0 := hsum
    _ = _ := by simp [pauliTerm,P] <;> rfl

theorem containedChecks_subset_buffer (speed : ℝ) (R : Finset (Fin n)) :
    containedChecks G R ⊆ bufferChecks G speed R := by
  intro j hj
  apply (mem_containedChecks G _ j).mpr
  exact ((mem_containedChecks G R j).mp hj).trans
    (subset_graphNeighborhood G.graph R (generationRadius speed R))

theorem buffer_scalar {A cutoff : ℝ} (hA : 0 < A)
    (hgen : CheckGeneration.HasQuadraticGeneration G A cutoff)
    (Delta : ℕ) (hD : 0 < Delta)
    (hweight : ∀ j, pauliWeight (G.generator j) ≤ Delta)
    (R : Finset (Fin n)) (hcorr : C.Correctable R) (hR : (R.card : ℝ) < cutoff)
    (T : Module.End ℂ (Hilbert n)) (hT : OperatorSupported T R) :
    ∃ c : ℂ, localCheckProjector K G (bufferChecks G (bufferSpeed A Delta) R)*T*
        localCheckProjector K G (bufferChecks G (bufferSpeed A Delta) R) =
      c • localCheckProjector K G (bufferChecks G (bufferSpeed A Delta) R) := by
  by_cases hEmpty : R = ∅
  · subst R
    obtain ⟨c,hc⟩ := empty_supported_scalar T hT
    refine ⟨c,?_⟩
    rw [hc,mul_smul_comm,smul_mul_assoc,mul_one,localCheckProjector_sq]
  · have hnonempty : R.Nonempty := Finset.nonempty_iff_ne_empty.mpr hEmpty
    have hcard : (1 : ℝ) ≤ R.card := by exact_mod_cast Finset.card_pos.mpr hnonempty
    have hv := bufferSpeed_pos hA Delta hD
    have hv1 : bufferSpeed A Delta ≤ 1 := min_le_right _ _
    have hrad : 1 ≤ generationRadius (bufferSpeed A Delta) R := by
      apply Nat.le_floor
      apply (le_div_iff₀ hv).mpr
      simpa only [Nat.cast_one,one_mul] using hv1.trans hcard
    have hlocal : (R.card : ℝ) < QuadraticFillingRecurrence.speed A Delta *
        ((generationRadius (bufferSpeed A Delta) R : ℝ)+1) :=
      (card_lt_speed_radius _ hv R).trans_le
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
    exact local_operator_scalar_of_quadratic_generation K G hA hgen Delta hD hweight
      R hcorr hR _ hrad hlocal T hT

/-- The exact same original term and full-list buffer give the real shift,
physical self-adjoint centered operator and both local-vacuum annihilations. -/
theorem exists_centered {A cutoff : ℝ} (hA : 0 < A)
    (hgen : CheckGeneration.HasQuadraticGeneration G A cutoff)
    (Delta : ℕ) (hD : 0 < Delta)
    (hweight : ∀ j, pauliWeight (G.generator j) ≤ Delta)
    (R : Finset (Fin n)) (hcorr : C.Correctable R) (hR : (R.card : ℝ) < cutoff)
    (T : Module.End ℂ (Hilbert n)) (hT : StronglySupported K G T R) (hself : star T = T)
    (hblock : Commute T (localCheckProjector K G (containedChecks G R))) :
    ∃ c : ℝ,
      star (T-(c : ℂ) • 1) = T-(c : ℂ) • 1 ∧
      operatorNorm (T-(c : ℂ) • 1) ≤ 2*operatorNorm T ∧
      (T-(c : ℂ) • 1)*localCheckProjector K G (bufferChecks G (bufferSpeed A Delta) R) = 0 ∧
      localCheckProjector K G (bufferChecks G (bufferSpeed A Delta) R)*(T-(c : ℂ) • 1) = 0 := by
  obtain ⟨c,hc⟩ := buffer_scalar K G hA hgen Delta hD hweight R hcorr hR T hT.1
  have hcomm := commute_larger_localProjector K G R _
    (containedChecks_subset_buffer G (bufferSpeed A Delta) R) T hT hblock
  have hh := centered_properties K G _ T hself c hc hcomm.eq.symm
  exact ⟨c.re,hh.2⟩

/-- Zero terms on large labels do not require a fictitious correctability
hypothesis. Only the actual nonzero operators use the small-region theorem. -/
theorem exists_centered_of_active {A cutoff : ℝ} (hA : 0 < A)
    (hgen : CheckGeneration.HasQuadraticGeneration G A cutoff)
    (Delta : ℕ) (hD : 0 < Delta)
    (hweight : ∀ j, pauliWeight (G.generator j) ≤ Delta)
    (R : Finset (Fin n)) (T : Module.End ℂ (Hilbert n))
    (hactive : T ≠ 0 → C.Correctable R ∧ (R.card : ℝ) < cutoff)
    (hT : StronglySupported K G T R) (hself : star T = T)
    (hblock : Commute T (localCheckProjector K G (containedChecks G R))) :
    ∃ c : ℝ,
      star (T-(c : ℂ) • 1) = T-(c : ℂ) • 1 ∧
      operatorNorm (T-(c : ℂ) • 1) ≤ 2*operatorNorm T ∧
      (T-(c : ℂ) • 1)*localCheckProjector K G (bufferChecks G (bufferSpeed A Delta) R) = 0 ∧
      localCheckProjector K G (bufferChecks G (bufferSpeed A Delta) R)*(T-(c : ℂ) • 1) = 0 := by
  by_cases hz : T = 0
  · refine ⟨0,?_⟩
    simp [hz,operatorNorm_zero]
  · exact exists_centered K G hA hgen Delta hD hweight R
      (hactive hz).1 (hactive hz).2 T hT hself hblock

end
end GenericStabilizer.BufferedLocalCentering
