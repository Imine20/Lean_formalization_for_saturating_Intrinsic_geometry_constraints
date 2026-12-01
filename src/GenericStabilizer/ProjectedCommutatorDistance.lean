import GenericStabilizer.ProjectedCommutatorGeometry
import Mathlib.Algebra.Order.Floor.Semiring

/-! A nonzero projected commutator pays a linear graph-distance cost in its term size. -/
namespace GenericStabilizer.ProjectedCommutatorGeometry
open CSSHilbert FractionalDimension CSSHilbert.OperatorSpread
open CoherentPauliLift CoherentPauliLift.LocalSupport CheckGeneration
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {C : BinaryStabilizer n}
variable (K : CoherentPauliLift C) (G : GeneratingPresentation C)

/-- Radius chosen from the real filling speed, not from an unproved locality certificate. -/
def generationRadius (speed : ℝ) (R : Finset (Fin n)) : ℕ := ⌊(R.card : ℝ) / speed⌋₊

theorem card_lt_speed_radius (speed : ℝ) (hspeed : 0 < speed) (R : Finset (Fin n)) :
    (R.card : ℝ) < speed * ((generationRadius speed R : ℝ) + 1) := by
  have h := Nat.lt_floor_add_one ((R.card : ℝ) / speed)
  have h' := (div_lt_iff₀ hspeed).mp h
  simpa only [generationRadius, mul_comm speed] using h'

theorem speed_radius_le_card (speed : ℝ) (hspeed : 0 < speed) (R : Finset (Fin n)) :
    speed * (generationRadius speed R : ℝ) ≤ R.card := by
  have h := Nat.floor_le (show 0 ≤ (R.card : ℝ) / speed by positivity)
  have h' := (le_div_iff₀ hspeed).mp h
  simpa only [generationRadius, mul_comm speed] using h'

/-- A real violated-check site is reachable from a site of D, and the size of
 D is at least filling-speed times that graph distance. Disconnected vertices
 cannot become spurious distance-zero witnesses. -/
theorem nonzero_projected_commutator_linear_distance
    {Ag cutoff : ℝ} (hAg : 0 < Ag) (hgen : HasQuadraticGeneration G Ag cutoff)
    (Delta : ℕ) (hDelta : 0 < Delta)
    (hweight : ∀ j, pauliWeight (G.generator j) ≤ Delta)
    (R S : Finset (Fin n)) (hcorr : C.Correctable R) (hsmall : (R.card : ℝ) < cutoff)
    (u v : Finset (Fin G.generatorCount)) (D A : Module.End ℂ (Hilbert n))
    (hDlocal : StronglySupported K G D R) (hD : HasCheckSyndrome K G u D)
    (hA : HasCheckSyndrome K G v A) (hDself : star D = D) (hAself : star A = -A)
    (hblock : Commute D (localCheckProjector K G (containedChecks G R)))
    (hnonzero : localBlockDiagonal K G (containedChecks G (R ∪ S)) (D * A - A * D) ≠
      D * A - A * D) :
    ∃ j ∈ v, ∃ x ∈ checkSupport G j, ∃ y ∈ R,
      G.graph.Reachable x y ∧
        QuadraticFillingRecurrence.speed Ag Delta * (G.graph.dist x y : ℝ) ≤ R.card := by
  let speed := QuadraticFillingRecurrence.speed Ag Delta
  have hs : 0 < speed := QuadraticFillingRecurrence.speed_pos Ag Delta hAg (by exact_mod_cast hDelta)
  let r := generationRadius speed R
  obtain ⟨j, hj, x, hx, y, hy, hdist⟩ := nonzero_projected_commutator_site_near K G
    hAg hgen Delta hDelta hweight R S hcorr hsmall r (card_lt_speed_radius speed hs R)
    u v D A hDlocal hD hA hDself hAself hblock hnonzero
  have hfinite : G.graph.edist x y ≠ ⊤ := by
    intro htop
    rw [htop] at hdist
    simpa using hdist
  have hreach := G.graph.reachable_of_edist_ne_top hfinite
  have hnat : G.graph.dist x y ≤ r := by
    have h := (G.graph.natCast_dist_le_edist (u := x) (v := y)).trans hdist
    exact_mod_cast h
  refine ⟨j, hj, x, hx, y, hy, hreach, ?_⟩
  exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hnat) hs.le).trans
    (speed_radius_le_card speed hs R)

end
end GenericStabilizer.ProjectedCommutatorGeometry
