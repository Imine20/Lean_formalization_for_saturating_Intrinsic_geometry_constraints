import GenericStabilizer.LocalProjectedCommutator
import GenericStabilizer.CheckGenerationLocal

/-!
# Nonvanishing projected commutators meet a nearby violated check

The actual quadratic generation theorem supplies a linear-radius buffer.
Contraposing the proved cancellation theorem forces a nonzero projected
commutator to meet a physical qubit of the generator's actual check syndrome.
-/
namespace GenericStabilizer.ProjectedCommutatorGeometry
open CSSHilbert FractionalDimension CSSHilbert.OperatorSpread
open CoherentPauliLift CoherentPauliLift.LocalSupport CheckGeneration LocalProjectedCommutator
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {C : BinaryStabilizer n}
variable (K : CoherentPauliLift C) (G : GeneratingPresentation C)

/-- A nonzero physical operator cannot violate an identity entry of the full list. -/
theorem syndrome_checkSupport_nonempty
    (v : Finset (Fin G.generatorCount)) (A : Module.End ℂ (Hilbert n))
    (hA : HasCheckSyndrome K G v A) (hAn : A ≠ 0)
    (j : Fin G.generatorCount) (hj : j ∈ v) : (checkSupport G j).Nonempty := by
  by_contra hn
  have he : checkSupport G j = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
  have hcoords (q : Fin n) : (G.generator j).1 q = 0 ∧ (G.generator j).2 q = 0 := by
    have hnq : ¬ nonidentityAt (G.generator j) q := by
      intro hq
      have hm := (mem_checkSupport G j q).mpr hq
      rw [he] at hm
      exact Finset.notMem_empty q hm
    simpa only [nonidentityAt, not_or, not_not] using hnq
  have hzero : G.generator j = 0 := Prod.ext
    (funext (fun q => (hcoords q).1)) (funext (fun q => (hcoords q).2))
  have hz : checkLabel G j = 0 := Subtype.ext hzero
  have hc := hA j
  rw [hz, K.map_zero, checkSign, if_pos hj, one_mul, mul_one, neg_one_smul] at hc
  have htwo : (2 : ℂ) • A = 0 := by
    calc
      _ = A + A := two_smul _ _
      _ = A + -A := congrArg (fun T => A + T) hc
      _ = 0 := add_neg_cancel _
  exact hAn ((smul_eq_zero.mp htwo).resolve_left (by norm_num))

/-- Nonvanishing of the actual projected commutator forces an actual syndrome
check into the generated buffer. -/
theorem nonzero_projected_commutator_check_near
    {Ag cutoff : ℝ} (hAg : 0 < Ag) (hgen : HasQuadraticGeneration G Ag cutoff)
    (Delta : ℕ) (hDelta : 0 < Delta)
    (hweight : ∀ j, pauliWeight (G.generator j) ≤ Delta)
    (R S : Finset (Fin n)) (hcorr : C.Correctable R) (hsmall : (R.card : ℝ) < cutoff)
    (r : ℕ) (hr : (R.card : ℝ) < QuadraticFillingRecurrence.speed Ag Delta * ((r : ℝ) + 1))
    (u v : Finset (Fin G.generatorCount)) (D A : Module.End ℂ (Hilbert n))
    (hDlocal : StronglySupported K G D R) (hD : HasCheckSyndrome K G u D)
    (hA : HasCheckSyndrome K G v A) (hDself : star D = D) (hAself : star A = -A)
    (hblock : Commute D (localCheckProjector K G (containedChecks G R)))
    (hnonzero : localBlockDiagonal K G (containedChecks G (R ∪ S)) (D * A - A * D) ≠
      D * A - A * D) :
    ∃ j ∈ v, checkSupport G j ⊆ graphNeighborhood G.graph R r := by
  by_contra hn
  have havoid : Disjoint (containedChecks G (graphNeighborhood G.graph R r)) v := by
    apply Finset.disjoint_left.mpr
    intro j hj hjv
    exact hn ⟨j, hjv, (mem_containedChecks G _ j).mp hj⟩
  have hlocal : containedChecks G R ⊆ containedChecks G (graphNeighborhood G.graph R r) := by
    intro j hj
    exact (mem_containedChecks G _ j).mpr
      (((mem_containedChecks G R j).mp hj).trans (subset_graphNeighborhood G.graph R r))
  have hlarge : containedChecks G R ⊆ containedChecks G (R ∪ S) := by
    intro j hj
    exact (mem_containedChecks G _ j).mpr
      (((mem_containedChecks G R j).mp hj).trans Finset.subset_union_left)
  have hJgen : ∀ p, Supported p R → p ∈ C.stabilizer →
      ∃ Q : Finset (Fin G.generatorCount),
        Q ⊆ containedChecks G (graphNeighborhood G.graph R r) ∧ checkSum G Q = p := by
    intro p hp hs
    obtain ⟨Q, hQ, hinc⟩ := local_generation_of_card G hAg hgen Delta hDelta hweight
      R hsmall r hr p hs hp
    exact ⟨Q, hinc, hQ⟩
  have hz := far_commutator_mul_localProjector_zero K G R _ _ hlocal hlarge
    hcorr hJgen u v havoid D A hDlocal hD hA hblock
  exact hnonzero (localBlockDiagonal_eq_of_commutator_annihilation K G _ D A hDself hAself hz)

/-- The forced check contributes a real physical qubit at graph distance at most r. -/
theorem nonzero_projected_commutator_site_near
    {Ag cutoff : ℝ} (hAg : 0 < Ag) (hgen : HasQuadraticGeneration G Ag cutoff)
    (Delta : ℕ) (hDelta : 0 < Delta)
    (hweight : ∀ j, pauliWeight (G.generator j) ≤ Delta)
    (R S : Finset (Fin n)) (hcorr : C.Correctable R) (hsmall : (R.card : ℝ) < cutoff)
    (r : ℕ) (hr : (R.card : ℝ) < QuadraticFillingRecurrence.speed Ag Delta * ((r : ℝ) + 1))
    (u v : Finset (Fin G.generatorCount)) (D A : Module.End ℂ (Hilbert n))
    (hDlocal : StronglySupported K G D R) (hD : HasCheckSyndrome K G u D)
    (hA : HasCheckSyndrome K G v A) (hDself : star D = D) (hAself : star A = -A)
    (hblock : Commute D (localCheckProjector K G (containedChecks G R)))
    (hnonzero : localBlockDiagonal K G (containedChecks G (R ∪ S)) (D * A - A * D) ≠
      D * A - A * D) :
    ∃ j ∈ v, ∃ x ∈ checkSupport G j, ∃ y ∈ R, G.graph.edist x y ≤ (r : ℕ∞) := by
  have hAn : A ≠ 0 := by
    intro hAz
    apply hnonzero
    simp [hAz, localBlockDiagonal]
  obtain ⟨j, hjv, hjR⟩ := nonzero_projected_commutator_check_near K G hAg hgen Delta
    hDelta hweight R S hcorr hsmall r hr u v D A hDlocal hD hA hDself hAself hblock hnonzero
  obtain ⟨x, hx⟩ := syndrome_checkSupport_nonempty K G v A hA hAn j hjv
  obtain ⟨y, hy, hxy⟩ := mem_graphNeighborhood.mp (hjR hx)
  exact ⟨j, hjv, x, hx, y, hy, by simpa only [SimpleGraph.edist_comm] using hxy⟩

end
end GenericStabilizer.ProjectedCommutatorGeometry
