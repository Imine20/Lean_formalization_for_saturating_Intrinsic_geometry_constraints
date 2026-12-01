import IntrinsicCapacity.ComponentIntrinsicDimension
import IntrinsicCapacity.QuantifiedLatticeMap

/-! The gate-dependent capacity inequality for the original generating graph.
All random-field, occupation, map and colored-partition witnesses are derived
inside the proof. Constants precede every family index and physical gate. -/

namespace FractionalDimension.CapacityGate
open CapacityMetric CSSHilbert CSSHilbert.OperatorSpread CSSHilbert.LogicalCodeAction
open CSSHilbert.IntegerKuhnPartition CSSHilbert.NormalizedGraphMetric
open GenericStabilizer
noncomputable section

theorem capacity_gate {n : ℕ → ℕ} (C : (m : ℕ) → BinaryStabilizer (n m))
    (P : (m : ℕ) → GeneratingPresentation (C m)) (hlogical : ∀ m, (C m).HasLogical)
    {β Cb : ℝ} (p : ℕ) (hp : 1 ≤ p) (hβ : (p : ℝ) < β)
    (hcover : ∃ s, UniformComponentCover n (fun m => (P m).graph) s)
    (hupper : ∀ m x (r : ℕ), 1 ≤ r →
      ((ambientBall (P m).graph x r).card : ℝ) ≤ Cb * (r : ℝ) ^ β)
    (r : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ m (L : CoherentPauliLift (C m)) (U : CodeGate L),
      SpreadAtMost (P m).graph r U.val → ¬ CliffordHierarchy L p U →
      ((C m).ordinaryDistance (hlogical m) : ℝ) ^ (β / (β - p)) ≤ K * n m := by
  obtain ⟨s, hs⟩ := hcover
  obtain ⟨F, hF, hmap⟩ := uniform_exists_latticeMap hs p hp β (max 1 Cb) hβ (le_max_left _ _)
  let K : ℝ := ((latticePieceBound p (2 ^ p * r) : ℝ) * F) ^ (β / (β - p))
  have hK : 0 < K := by
    apply Real.rpow_pos_of_pos
    apply mul_pos _ hF
    exact_mod_cast (show 0 < latticePieceBound p (2 ^ p * r) by
      unfold latticePieceBound
      positivity)
  refine ⟨K, hK, ?_⟩
  intro m L U hspread hgate
  have hn := qubit_count_pos (C m) (hlogical m)
  have hβ0 : 0 < β := lt_of_le_of_lt (Nat.cast_nonneg p) hβ
  obtain ⟨hR, hnR⟩ := block_root_scale hn hβ0
  obtain ⟨φ, hedge, hfiber⟩ := hmap m ((n m : ℝ) ^ (1 / β)) hn hR hnR (by
    intro x k hk
    exact (hupper m x k hk).trans (mul_le_mul_of_nonneg_right (le_max_right 1 Cb)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
  exact gate_power_bound_of_map L (P m) p hp β F ((n m : ℝ) ^ (1 / β)) hβ hF.le
    (lt_of_lt_of_le (by norm_num) hR) hnR φ hedge hfiber U r hspread hgate
    _ ((C m).ordinaryDistance_certified (hlogical m))

/-- The manuscript's integer h formulation, uniformly for every gate of the
fixed spread bound. h<=floor(beta) is expressed by its equivalent real inequality. -/
theorem capacity_gate_of_finite_dimension {n : ℕ → ℕ}
    (C : (m : ℕ) → BinaryStabilizer (n m))
    (P : (m : ℕ) → GeneratingPresentation (C m)) (hlogical : ∀ m, (C m).HasLogical)
    {β Cb : ℝ}
    (hdim : AssouadDim n (fun m => (P m).graph) ≠ ⊤)
    (hupper : ∀ m x (r : ℕ), 1 ≤ r →
      ((ambientBall (P m).graph x r).card : ℝ) ≤ Cb * (r : ℝ) ^ β)
    (h : ℕ) (hh : 3 ≤ h) (hhβ : (h : ℝ) ≤ β) (r : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ m (L : CoherentPauliLift (C m)) (U : CodeGate L),
      SpreadAtMost (P m).graph r U.val → ¬ CliffordHierarchy L (h - 1) U →
      ((C m).ordinaryDistance (hlogical m) : ℝ) ^ (β / (β + 1 - h)) ≤ K * n m := by
  have hp : 1 ≤ h - 1 := by omega
  have hcast : ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hβp : ((h - 1 : ℕ) : ℝ) < β := by rw [hcast]; linarith
  have hden : β - ((h - 1 : ℕ) : ℝ) = β + 1 - h := by rw [hcast]; ring
  simpa only [hden] using capacity_gate C P hlogical (h - 1) hp hβp
    (exists_componentCover_of_AssouadDim_ne_top hdim) hupper r

theorem capacity_gate_of_component_dimension {n : ℕ → ℕ}
    (C : (m : ℕ) → BinaryStabilizer (n m))
    (P : (m : ℕ) → GeneratingPresentation (C m)) (hlogical : ∀ m, (C m).HasLogical)
    {β Cb : ℝ}
    (hdim : ComponentAssouadDim n (fun m => (P m).graph) ≠ ⊤)
    (hupper : ∀ m x (r : ℕ), 1 ≤ r →
      ((ambientBall (P m).graph x r).card : ℝ) ≤ Cb * (r : ℝ) ^ β)
    (h : ℕ) (hh : 3 ≤ h) (hhβ : (h : ℝ) ≤ β) (r : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ m (L : CoherentPauliLift (C m)) (U : CodeGate L),
      SpreadAtMost (P m).graph r U.val → ¬ CliffordHierarchy L (h - 1) U →
      ((C m).ordinaryDistance (hlogical m) : ℝ) ^ (β / (β + 1 - h)) ≤ K * n m := by
  have hp : 1 ≤ h - 1 := by omega
  have hcast : ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hβp : ((h - 1 : ℕ) : ℝ) < β := by rw [hcast]; linarith
  have hden : β - ((h - 1 : ℕ) : ℝ) = β + 1 - h := by rw [hcast]; ring
  simpa only [hden] using capacity_gate C P hlogical (h - 1) hp hβp
    (exists_componentCover_of_ComponentAssouadDim_ne_top hdim) hupper r

end
end FractionalDimension.CapacityGate
