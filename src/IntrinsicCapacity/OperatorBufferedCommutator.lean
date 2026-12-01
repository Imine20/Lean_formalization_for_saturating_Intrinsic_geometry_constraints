import IntrinsicCapacity.OperatorSpread

/-!
# Buffered support exclusion for finite Pauli commutators

This module proves the physical support induction in the buffered-hierarchy
argument.  It uses the actual invertible Hilbert-space operators, their
both-direction spread bounds, and actual Pauli representatives.  No Clifford
hierarchy conclusion or geometric partition is assumed or asserted here.
-/

namespace CSSHilbert.OperatorSpread

open CSSHilbert

noncomputable section
variable {n : ℕ}

/-- An operator support cleaned away from the radius-`r` buffer of `R` has
its own radius-`r` neighborhood disjoint from `R`. -/
theorem graphNeighborhood_subset_compl (G : SimpleGraph (Fin n))
    (A R : Finset (Fin n)) (r : ℕ)
    (hA : A ⊆ (graphNeighborhood G R r)ᶜ) :
    graphNeighborhood G A r ⊆ Rᶜ := by
  intro x hx
  obtain ⟨y, hy, hyx⟩ := mem_graphNeighborhood.mp hx
  apply Finset.mem_compl.mpr
  intro hxR
  apply (Finset.mem_compl.mp (hA hy))
  apply mem_graphNeighborhood.mpr
  refine ⟨x, hxR, ?_⟩
  simpa only [SimpleGraph.edist_comm] using hyx

/-- Commuting with a Pauli cleaned off the appropriate buffer removes `R`
from the existing support without restoring earlier excluded regions. -/
theorem commutator_supported_sdiff {G : SimpleGraph (Fin n)} {r : ℕ}
    (U : OperatorUnits n) (a b : Bits n) (S R : Finset (Fin n))
    (hU : OperatorSupported (U : Module.End ℂ (Hilbert n)) S)
    (hspread : SpreadAtMost G r U)
    (hP : FractionalDimension.Supported (a, b) (graphNeighborhood G R r)ᶜ) :
    OperatorSupported
      (groupCommutator U (pauliUnit a b) : Module.End ℂ (Hilbert n)) (S \ R) := by
  have h := commutator_supported U a b S (graphNeighborhood G R r)ᶜ hU hspread hP
  apply supported_mono _ h
  intro x hx
  obtain ⟨hxS, hxN⟩ := Finset.mem_inter.mp hx
  apply Finset.mem_sdiff.mpr
  refine ⟨hxS, ?_⟩
  exact Finset.mem_compl.mp
    (graphNeighborhood_subset_compl G (graphNeighborhood G R r)ᶜ R r
      (fun _ hy => hy) hxN)

/-- Since a Pauli has spread zero, one commutator doubles the preceding bound. -/
theorem commutator_spread_pauli {G : SimpleGraph (Fin n)} {r : ℕ}
    {U : OperatorUnits n} (hU : SpreadAtMost G r U) (a b : Bits n) :
    SpreadAtMost G (2 * r) (groupCommutator U (pauliUnit a b)) := by
  simpa only [Nat.add_zero] using hU.groupCommutator (spreadAtMost_pauli G a b)

/-- The actual finite nested group commutator, with zero-based Pauli indices. -/
noncomputable def iteratedPauliCommutator (U : OperatorUnits n) (P : ℕ → Bits n × Bits n) :
    ℕ → OperatorUnits n
  | 0 => U
  | j + 1 => groupCommutator (iteratedPauliCommutator U P j)
      (pauliUnit (P j).1 (P j).2)

/-- The support remaining after successively removing the assigned regions. -/
noncomputable def remainingSupport (S : Finset (Fin n)) (Q : ℕ → Finset (Fin n)) :
    ℕ → Finset (Fin n)
  | 0 => S
  | j + 1 => remainingSupport S Q j \ Q j

/-- Every finite iterated commutator has the explicit, both-direction spread bound. -/
theorem iteratedPauliCommutator_spread {G : SimpleGraph (Fin n)} {r : ℕ}
    {U : OperatorUnits n} (hU : SpreadAtMost G r U)
    (P : ℕ → Bits n × Bits n) (j : ℕ) :
    SpreadAtMost G (2 ^ j * r) (iteratedPauliCommutator U P j) := by
  induction j with
  | zero => simpa only [iteratedPauliCommutator, pow_zero, one_mul] using hU
  | succ j ih =>
      simpa only [iteratedPauliCommutator, pow_succ, Nat.mul_assoc,
        Nat.mul_left_comm, Nat.mul_comm] using
        commutator_spread_pauli ih (P j).1 (P j).2

/-- Membership in the remaining support records every earlier support exclusion. -/
theorem mem_remainingSupport (S : Finset (Fin n)) (Q : ℕ → Finset (Fin n))
    (j : ℕ) (x : Fin n) :
    x ∈ remainingSupport S Q j ↔ x ∈ S ∧ ∀ i < j, x ∉ Q i := by
  induction j with
  | zero => simp [remainingSupport]
  | succ j ih =>
      simp only [remainingSupport, Finset.mem_sdiff, ih]
      constructor
      · rintro ⟨⟨hxS, hprev⟩, hxQ⟩
        refine ⟨hxS, ?_⟩
        intro i hi
        by_cases hij : i < j
        · exact hprev i hij
        · have hij' : i = j := by omega
          simpa only [hij'] using hxQ
      · rintro ⟨hxS, hall⟩
        exact ⟨⟨hxS, fun i hi => hall i (Nat.lt_succ_of_lt hi)⟩,
          hall j (Nat.lt_succ_self j)⟩

/-- Physical support shrinks at each step when each Pauli has been cleaned off
the buffer covering the preceding commutator's spread. -/
theorem iteratedPauliCommutator_supported {G : SimpleGraph (Fin n)} {r : ℕ}
    (U : OperatorUnits n) (P : ℕ → Bits n × Bits n)
    (S : Finset (Fin n)) (Q : ℕ → Finset (Fin n)) (q : ℕ)
    (hU : OperatorSupported (U : Module.End ℂ (Hilbert n)) S)
    (hspread : SpreadAtMost G r U)
    (hclean : ∀ j < q,
      FractionalDimension.Supported (P j) (graphNeighborhood G (Q j) (2 ^ j * r))ᶜ) :
    OperatorSupported (iteratedPauliCommutator U P q : Module.End ℂ (Hilbert n))
      (remainingSupport S Q q) := by
  have hstep : ∀ j, j ≤ q →
      OperatorSupported (iteratedPauliCommutator U P j : Module.End ℂ (Hilbert n))
        (remainingSupport S Q j) := by
    intro j
    induction j with
    | zero =>
        intro hj
        simpa only [iteratedPauliCommutator, remainingSupport] using hU
    | succ j ih =>
        intro hj
        have hprev := ih (Nat.le_trans (Nat.le_succ j) hj)
        have hr := iteratedPauliCommutator_spread hspread P j
        have hp := hclean j (Nat.lt_of_succ_le hj)
        simpa only [iteratedPauliCommutator, remainingSupport] using
          commutator_supported_sdiff (iteratedPauliCommutator U P j)
            (P j).1 (P j).2 (remainingSupport S Q j) (Q j) hprev hr hp
  exact hstep q le_rfl

/-- A cover by the excluded regions and `R` puts the remaining support inside `R`.
The regions need not be disjoint for this support conclusion. -/
theorem remainingSupport_subset_of_cover (S R : Finset (Fin n))
    (Q : ℕ → Finset (Fin n)) (q : ℕ)
    (hcover : ∀ x ∈ S, x ∈ R ∨ ∃ j < q, x ∈ Q j) :
    remainingSupport S Q q ⊆ R := by
  intro x hx
  obtain ⟨hxS, hexcluded⟩ := (mem_remainingSupport S Q q x).mp hx
  rcases hcover x hxS with hxR | ⟨j, hj, hxQ⟩
  · exact hxR
  · exact False.elim (hexcluded j hj hxQ)

/-- The final physical nested commutator is supported in the unremoved region
of any such buffered cover.  Correctability and logical hierarchy conclusions
can now be applied separately to this actual supported operator. -/
theorem iteratedPauliCommutator_supported_of_cover {G : SimpleGraph (Fin n)} {r : ℕ}
    (U : OperatorUnits n) (P : ℕ → Bits n × Bits n)
    (S R : Finset (Fin n)) (Q : ℕ → Finset (Fin n)) (q : ℕ)
    (hU : OperatorSupported (U : Module.End ℂ (Hilbert n)) S)
    (hspread : SpreadAtMost G r U)
    (hclean : ∀ j < q,
      FractionalDimension.Supported (P j) (graphNeighborhood G (Q j) (2 ^ j * r))ᶜ)
    (hcover : ∀ x ∈ S, x ∈ R ∨ ∃ j < q, x ∈ Q j) :
    OperatorSupported (iteratedPauliCommutator U P q : Module.End ℂ (Hilbert n)) R := by
  exact supported_mono (remainingSupport_subset_of_cover S R Q q hcover)
    (iteratedPauliCommutator_supported U P S Q q hU hspread hclean)

end
end CSSHilbert.OperatorSpread
