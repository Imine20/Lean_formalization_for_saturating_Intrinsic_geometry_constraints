import GenericStabilizer.CheckHamiltonianLocal
import IntrinsicCapacity.OperatorSpread

/-!
# Actual operator locality and strong support for the full check list

Support means commutation with the physical single-site probes outside the
region. Disjoint support implies literal operator commutation. Enlarging a
region by one actual check-graph step contains every full support of a listed
check that can fail to commute with an operator originally supported there.
All statements preserve original list indices and multiplicities.
-/

namespace GenericStabilizer.CoherentPauliLift.LocalSupport

open CSSHilbert FractionalDimension CSSHilbert.OperatorSpread
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {C : BinaryStabilizer n}

/-- Addition preserves a common physical support. -/
theorem supported_add {T U : Module.End ℂ (Hilbert n)} {R : Finset (Fin n)}
    (hT : OperatorSupported T R) (hU : OperatorSupported U R) : OperatorSupported (T + U) R := by
  intro i hi
  constructor
  · simp only [LinearMap.comp_add, LinearMap.add_comp, (hT i hi).1, (hU i hi).1]
  · simp only [LinearMap.comp_add, LinearMap.add_comp, (hT i hi).2, (hU i hi).2]

theorem supported_smul (a : ℂ) {T : Module.End ℂ (Hilbert n)} {R : Finset (Fin n)}
    (hT : OperatorSupported T R) : OperatorSupported (a • T) R := by
  intro i hi
  constructor
  · simp only [LinearMap.comp_smul, LinearMap.smul_comp, (hT i hi).1]
  · simp only [LinearMap.comp_smul, LinearMap.smul_comp, (hT i hi).2]

theorem supported_sub {T U : Module.End ℂ (Hilbert n)} {R : Finset (Fin n)}
    (hT : OperatorSupported T R) (hU : OperatorSupported U R) : OperatorSupported (T - U) R := by
  have hneg : OperatorSupported (-U) R := by simpa using supported_smul (-1) hU
  simpa only [sub_eq_add_neg] using supported_add hT hneg

/-- Composition of arbitrary physical operators is supported on the union. -/
theorem supported_mul_union {T U : Module.End ℂ (Hilbert n)} {R S : Finset (Fin n)}
    (hT : OperatorSupported T R) (hU : OperatorSupported U S) : OperatorSupported (T * U) (R ∪ S) :=
  supported_mul (supported_mono Finset.subset_union_left hT)
    (supported_mono Finset.subset_union_right hU)

/-- The physical commutator has support in the same union. -/
theorem supported_commutator {T U : Module.End ℂ (Hilbert n)} {R S : Finset (Fin n)}
    (hT : OperatorSupported T R) (hU : OperatorSupported U S) :
    OperatorSupported (T * U - U * T) (R ∪ S) := by
  apply supported_sub (supported_mul_union hT hU)
  exact supported_mul (supported_mono Finset.subset_union_right hU)
    (supported_mono Finset.subset_union_left hT)

/-- A locally supported arbitrary operator commutes with a disjoint Pauli. -/
theorem commute_pauli_of_disjoint {T : Module.End ℂ (Hilbert n)}
    {R S : Finset (Fin n)} (hT : OperatorSupported T R) (p : Pauli n)
    (hp : Supported p S) (hRS : Disjoint R S) : T * P p.1 p.2 = P p.1 p.2 * T := by
  classical
  rw [local_pauli_expansion T R hT]
  simp only [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  by_cases hab : Supported (a, b) R
  · simp only [hab, ↓reduceIte, smul_mul_assoc, mul_smul_comm]
    rw [P_commute_of_symplectic_zero (a, b) p
      (symplectic_eq_zero_of_disjoint_support hRS hab hp)]
  · simp only [hab, ↓reduceIte, zero_mul, mul_zero]

/-- Arbitrary operators on disjoint physical regions literally commute. -/
theorem commute_of_disjoint {T U : Module.End ℂ (Hilbert n)}
    {R S : Finset (Fin n)} (hT : OperatorSupported T R) (hU : OperatorSupported U S)
    (hRS : Disjoint R S) : Commute T U := by
  classical
  change T * U = U * T
  rw [local_pauli_expansion U S hU]
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  by_cases hab : Supported (a, b) S
  · simp only [hab, ↓reduceIte, mul_smul_comm, smul_mul_assoc]
    rw [commute_pauli_of_disjoint hT (a, b) hab hRS]
  · simp only [hab, ↓reduceIte, zero_mul, mul_zero]

/-- Exact physical support of one originally indexed listed check. -/
def checkSupport (G : GeneratingPresentation C) (j : Fin G.generatorCount) : Finset (Fin n) :=
  Finset.univ.filter (nonidentityAt (G.generator j))

@[simp] theorem mem_checkSupport (G : GeneratingPresentation C) (j : Fin G.generatorCount) (q : Fin n) :
    q ∈ checkSupport G j ↔ nonidentityAt (G.generator j) q := by simp [checkSupport]

theorem check_binary_supported (G : GeneratingPresentation C) (j : Fin G.generatorCount) :
    Supported (G.generator j) (checkSupport G j) := by
  intro q hq
  have hn : ¬ nonidentityAt (G.generator j) q := fun h => hq ((mem_checkSupport G j q).mpr h)
  simpa only [nonidentityAt, not_or, not_not] using hn

/-- Coherent phases do not enlarge the literal support of a listed check. -/
theorem check_operator_supported (K : CoherentPauliLift C)
    (G : GeneratingPresentation C) (j : Fin G.generatorCount) :
    OperatorSupported (K.op (checkLabel G j)) (checkSupport G j) := by
  obtain ⟨k, hk⟩ := K.phased (checkLabel G j)
  rw [hk]
  exact supported_smul _ ((pauli_supported_iff _ _ _).mpr (check_binary_supported G j))

/-- The closed one-step ball, without any connectedness assumption. -/
def oneBall (G : GeneratingPresentation C) (q : Fin n) : Finset (Fin n) :=
  insert q (Finset.univ.filter (G.graph.Adj q))

@[simp] theorem mem_oneBall (G : GeneratingPresentation C) (q v : Fin n) :
    v ∈ oneBall G q ↔ v = q ∨ G.graph.Adj q v := by simp [oneBall]

def closedNeighborhood (G : GeneratingPresentation C) (R : Finset (Fin n)) : Finset (Fin n) :=
  R.biUnion (oneBall G)

@[simp] theorem mem_closedNeighborhood (G : GeneratingPresentation C)
    (R : Finset (Fin n)) (v : Fin n) :
    v ∈ closedNeighborhood G R ↔ ∃ q ∈ R, v = q ∨ G.graph.Adj q v := by
  simp [closedNeighborhood]

theorem subset_closedNeighborhood (G : GeneratingPresentation C) (R : Finset (Fin n)) :
    R ⊆ closedNeighborhood G R := by
  intro q hq
  exact (mem_closedNeighborhood G R q).mpr ⟨q, hq, Or.inl rfl⟩

/-- A check touching R lies entirely in N₁(R), since its actual support is a clique. -/
theorem touching_check_subset (G : GeneratingPresentation C) (R : Finset (Fin n))
    (j : Fin G.generatorCount) (htouch : ∃ q ∈ R, q ∈ checkSupport G j) :
    checkSupport G j ⊆ closedNeighborhood G R := by
  obtain ⟨q, hqR, hq⟩ := htouch
  intro v hv
  apply (mem_closedNeighborhood G R v).mpr
  refine ⟨q, hqR, ?_⟩
  by_cases hqv : q = v
  · exact Or.inl hqv.symm
  · exact Or.inr ⟨hqv, j, (mem_checkSupport G j q).mp hq, (mem_checkSupport G j v).mp hv⟩

/-- A check extending beyond the one-step enlargement is disjoint from the old region. -/
theorem disjoint_check_of_not_subset (G : GeneratingPresentation C) (R : Finset (Fin n))
    (j : Fin G.generatorCount) (hn : ¬ checkSupport G j ⊆ closedNeighborhood G R) :
    Disjoint R (checkSupport G j) := by
  apply Finset.disjoint_left.mpr
  intro q hqR hq
  exact hn (touching_check_subset G R j ⟨q, hqR, hq⟩)

/-- Strong support includes the full support of every noncommuting listed check. -/
def StronglySupported (K : CoherentPauliLift C) (G : GeneratingPresentation C)
    (T : Module.End ℂ (Hilbert n)) (S : Finset (Fin n)) : Prop :=
  OperatorSupported T S ∧ ∀ j, ¬ checkSupport G j ⊆ S → Commute T (K.op (checkLabel G j))

/-- Ordinary support becomes strong support in one actual check-graph step. -/
theorem stronglySupported_neighborhood (K : CoherentPauliLift C) (G : GeneratingPresentation C)
    {T : Module.End ℂ (Hilbert n)} {R : Finset (Fin n)} (hT : OperatorSupported T R) :
    StronglySupported K G T (closedNeighborhood G R) := by
  refine ⟨supported_mono (subset_closedNeighborhood G R) hT, ?_⟩
  intro j hj
  exact commute_of_disjoint hT (check_operator_supported K G j)
    (disjoint_check_of_not_subset G R j hj)

def violationChecks (G : GeneratingPresentation C) (p : Pauli n) : Finset (Fin G.generatorCount) :=
  Finset.univ.filter (fun j => symplectic p (G.generator j) ≠ 0)

/-- Every nonzero syndrome check of a supported Pauli is contained in N₁(R). -/
theorem violation_support_subset (G : GeneratingPresentation C) {p : Pauli n}
    {R : Finset (Fin n)} (hp : Supported p R) {j : Fin G.generatorCount}
    (hj : j ∈ violationChecks G p) : checkSupport G j ⊆ closedNeighborhood G R := by
  by_contra hn
  have hdis := disjoint_check_of_not_subset G R j hn
  exact (Finset.mem_filter.mp hj).2
    (symplectic_eq_zero_of_disjoint_support hdis hp (check_binary_supported G j))

/-- A uniform degree bound controls the volume increase of strong support. -/
theorem closedNeighborhood_card_le (G : GeneratingPresentation C) (D : ℕ)
    (hD : ∀ q, (Finset.univ.filter (G.graph.Adj q)).card ≤ D) (R : Finset (Fin n)) :
    (closedNeighborhood G R).card ≤ (D + 1) * R.card := by
  have hq (q : Fin n) : (oneBall G q).card ≤ D + 1 := by
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (hD q) 1)
  calc
    (closedNeighborhood G R).card ≤ ∑ q ∈ R, (oneBall G q).card := Finset.card_biUnion_le
    _ ≤ ∑ q ∈ R, (D + 1) := Finset.sum_le_sum (fun q _ => hq q)
    _ = (D + 1) * R.card := by simp [Nat.mul_comm]

/-- The terms whose enlarged supports contain i all meet the same one-step ball at i. -/
theorem neighborhood_mem_iff_meets_oneBall (G : GeneratingPresentation C) (R : Finset (Fin n))
    (i : Fin n) : i ∈ closedNeighborhood G R ↔ ∃ q ∈ oneBall G i, q ∈ R := by
  rw [mem_closedNeighborhood]
  constructor
  · rintro ⟨q, hqR, hiq | hqi⟩
    · exact ⟨q, (mem_oneBall G i q).mpr (Or.inl hiq.symm), hqR⟩
    · exact ⟨q, (mem_oneBall G i q).mpr (Or.inr hqi.symm), hqR⟩
  · rintro ⟨q, hqi, hqR⟩
    rcases (mem_oneBall G i q).mp hqi with hqi | hiq
    · exact ⟨q, hqR, Or.inl hqi.symm⟩
    · exact ⟨q, hqR, Or.inr hiq.symm⟩

end
end GenericStabilizer.CoherentPauliLift.LocalSupport
