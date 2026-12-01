import GenericStabilizer.InteractionWeightedContact
import GenericStabilizer.ProjectedCommutatorKernel
import GenericStabilizer.ProjectedCommutatorDistance
import GenericStabilizer.InteractionCommutator

/-! The linear generation buffer is paid for by the original exponential
interaction weight. No exponential of the buffer volume is introduced. -/
namespace GenericStabilizer.BufferedCheckIncidence
open CSSHilbert FractionalDimension CSSHilbert.OperatorSpread
open CoherentPauliLift CoherentPauliLift.LocalSupport
open PauliInteractionNorm InteractionCommutator InteractionWeightedOverlap
open InteractionWeightedContact ProjectedCommutatorGeometry ProjectedCommutatorShell
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {C : BinaryStabilizer n}
variable (G : GeneratingPresentation C)

def buffer (speed : ℝ) (S : Finset (Fin n)) : Finset (Fin n) :=
  graphNeighborhood G.graph S (generationRadius speed S)

def bufferChecks (speed : ℝ) (S : Finset (Fin n)) : Finset (Fin G.generatorCount) :=
  containedChecks G (buffer G speed S)

/-- Membership in the genuine graph buffer supplies a real reachable contact
whose distance is paid for by the size of the original support. -/
theorem buffer_mem_contact (speed : ℝ) (hspeed : 0 < speed)
    (S : Finset (Fin n)) (q : Fin n) (hq : q ∈ buffer G speed S) :
    Contact S G.graph.Reachable G.graph.dist speed q := by
  obtain ⟨y,hy,hnear⟩ := mem_graphNeighborhood.mp hq
  have hdist : G.graph.edist q y ≤ (generationRadius speed S : ℕ∞) := by
    simpa only [SimpleGraph.edist_comm] using hnear
  have hfinite : G.graph.edist q y ≠ ⊤ := by
    intro ht
    rw [ht] at hdist
    simpa using hdist
  have hreach := G.graph.reachable_of_edist_ne_top hfinite
  have hnat : G.graph.dist q y ≤ generationRadius speed S := by
    have hh := (G.graph.natCast_dist_le_edist (u := q) (v := y)).trans hdist
    exact_mod_cast hh
  refine ⟨y,hy,hreach,?_⟩
  exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hnat) hspeed.le).trans
    (speed_radius_le_card speed hspeed S)

/-- A nonempty original check is charged to one of its actual physical sites.
The full-list check index, including multiplicity, is retained. -/
theorem centered_check_incidence_le {ι : Type*} [Fintype ι]
    (κ speed : ℝ) (hκ : 0 < κ) (hspeed : 0 < speed)
    (β : ℝ) (k : ℕ) (hβ : β ≤ (k : ℝ)) (Cb : ℝ) (hCb : 0 ≤ Cb)
    (hballs : ∀ (x : Fin n) (r : ℕ), 1 ≤ r →
      ((CliqueBlowupSpheres.ball G.graph x r).card : ℝ) ≤ Cb*(r : ℝ)^β)
    (S : ι → Finset (Fin n)) (T D : ι → Module.End ℂ (Hilbert n))
    (hD : ∀ i, operatorNorm (D i) ≤ 2*operatorNorm (T i))
    (d : ℝ) (hd : 0 ≤ d) (hT : ∀ q, normAt κ S T q ≤ d)
    (j : Fin G.generatorCount) (hj : (checkSupport G j).Nonempty) :
    (∑ i : ι, if j ∈ bufferChecks G speed (S i) then operatorNorm (D i) else 0) ≤
      2*d*shellBound k Cb speed κ κ := by
  obtain ⟨q,hq⟩ := hj
  have hpoint (i : ι) :
      (if j ∈ bufferChecks G speed (S i) then operatorNorm (D i) else 0) ≤
      2*(if Contact (S i) G.graph.Reachable G.graph.dist speed q then
        Real.exp (0*(S i).card)*operatorNorm (T i) else 0) := by
    by_cases hi : j ∈ bufferChecks G speed (S i)
    · have hqi : q ∈ buffer G speed (S i) :=
        (mem_containedChecks G _ j).mp hi hq
      have hc := buffer_mem_contact G speed hspeed (S i) q hqi
      simpa only [if_pos hi,if_pos hc,zero_mul,Real.exp_zero,one_mul] using hD i
    · rw [if_neg hi]
      by_cases hc : Contact (S i) G.graph.Reachable G.graph.dist speed q
      · simp only [if_pos hc,zero_mul,Real.exp_zero,one_mul]
        exact mul_nonneg (by norm_num) (operatorNorm_nonneg _)
      · simp only [if_neg hc,mul_zero,le_refl]
  have hcontact := contactWeight_le_kernel 0 κ hκ.le S (fun i => operatorNorm (T i))
    (fun i => operatorNorm_nonneg _) G.graph.Reachable G.graph.dist speed d hT q
  have hkernel := graph_distance_kernel_le G.graph β k hβ Cb speed κ κ
    hCb hspeed hκ le_rfl hballs q
  simp only [sub_zero] at hcontact
  calc
    _ ≤ ∑ i : ι, 2*(if Contact (S i) G.graph.Reachable G.graph.dist speed q then
        Real.exp (0*(S i).card)*operatorNorm (T i) else 0) :=
      Finset.sum_le_sum (fun i _ => hpoint i)
    _ = 2*contactWeight 0 S (fun i => operatorNorm (T i)) G.graph.Reachable G.graph.dist speed q := by
      unfold contactWeight
      rw [Finset.mul_sum]
    _ ≤ 2*(d*shellBound k Cb speed κ κ) :=
      mul_le_mul_of_nonneg_left
        (hcontact.trans (mul_le_mul_of_nonneg_left hkernel hd)) (by norm_num)
    _ = _ := by ring

end
end GenericStabilizer.BufferedCheckIncidence
