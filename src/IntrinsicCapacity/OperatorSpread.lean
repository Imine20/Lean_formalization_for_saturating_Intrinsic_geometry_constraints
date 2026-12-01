import LocalConsequences
import Bridge.StabilizerGroup
import GenericStabilizer.PauliCompressionDistanceV1
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Physical operator support and two-sided graph spread

The underlying operators are the existing endomorphisms of the actual complex
qubit Hilbert space.  The graph neighborhood uses extended distance, so no
finite neighborhood crosses a connected component.  Both conjugation directions
are included in `SpreadAtMost`; this definition therefore applies directly to
physical unitaries, as well as to invertible linear operators.

This module supplies support/spread infrastructure.  It makes no claim about
Clifford hierarchy membership or the gate-dependent distance theorem.
-/

namespace CSSHilbert.OperatorSpread

open CSSHilbert

noncomputable section
variable {n : ℕ}

/-- Enlarging a physical support preserves support. -/
theorem supported_mono {T : Module.End ℂ (Hilbert n)}
    {A B : Finset (Fin n)} (hAB : A ⊆ B) (hT : OperatorSupported T A) :
    OperatorSupported T B := by
  intro i hi
  exact hT i (fun h => hi (hAB h))

/-- Support in two regions is support in their intersection. -/
theorem supported_inter {T : Module.End ℂ (Hilbert n)}
    {A B : Finset (Fin n)} (hA : OperatorSupported T A)
    (hB : OperatorSupported T B) : OperatorSupported T (A ∩ B) := by
  intro i hi
  by_cases ha : i ∈ A
  · exact hB i (fun hb => hi (Finset.mem_inter.mpr ⟨ha, hb⟩))
  · exact hA i ha

/-- Every physical operator is supported in the whole finite system. -/
theorem supported_univ (T : Module.End ℂ (Hilbert n)) :
    OperatorSupported T Finset.univ := by
  intro i hi
  exact False.elim (hi (Finset.mem_univ i))

/-- Multiplication is composition in the actual physical operator algebra. -/
theorem supported_mul {T U : Module.End ℂ (Hilbert n)}
    {A : Finset (Fin n)} (hT : OperatorSupported T A)
    (hU : OperatorSupported U A) : OperatorSupported (T * U) A :=
  CSSHilbert.supported_comp T U A hT hU

/-- Closed graph neighborhood, with infinite distance between components. -/
def graphNeighborhood (G : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (r : ℕ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun x => ∃ y ∈ A, G.edist y x ≤ (r : ℕ∞))

@[simp] theorem mem_graphNeighborhood {G : SimpleGraph (Fin n)}
    {A : Finset (Fin n)} {r : ℕ} {x : Fin n} :
    x ∈ graphNeighborhood G A r ↔ ∃ y ∈ A, G.edist y x ≤ (r : ℕ∞) := by
  classical
  simp [graphNeighborhood]

theorem subset_graphNeighborhood (G : SimpleGraph (Fin n))
    (A : Finset (Fin n)) (r : ℕ) : A ⊆ graphNeighborhood G A r := by
  intro x hx
  exact mem_graphNeighborhood.mpr ⟨x, hx, by simp⟩

@[simp] theorem graphNeighborhood_zero (G : SimpleGraph (Fin n))
    (A : Finset (Fin n)) : graphNeighborhood G A 0 = A := by
  classical
  apply Finset.Subset.antisymm
  · intro x hx
    obtain ⟨y, hy, hyx⟩ := mem_graphNeighborhood.mp hx
    have he : G.edist y x = 0 := le_antisymm (by simpa using hyx) bot_le
    have hyx' : y = x := SimpleGraph.edist_eq_zero_iff.mp he
    simpa only [hyx'] using hy
  · exact subset_graphNeighborhood G A 0

@[simp] theorem graphNeighborhood_empty (G : SimpleGraph (Fin n)) (r : ℕ) :
    graphNeighborhood G ∅ r = ∅ := by
  classical
  ext x
  simp

theorem graphNeighborhood_mono {G : SimpleGraph (Fin n)}
    {A B : Finset (Fin n)} {r s : ℕ} (hAB : A ⊆ B) (hrs : r ≤ s) :
    graphNeighborhood G A r ⊆ graphNeighborhood G B s := by
  intro x hx
  obtain ⟨y, hy, hyx⟩ := mem_graphNeighborhood.mp hx
  refine mem_graphNeighborhood.mpr ⟨y, hAB hy, hyx.trans ?_⟩
  exact_mod_cast hrs

/-- Successive graph buffers lie in the buffer with the sum of radii. -/
theorem graphNeighborhood_comp (G : SimpleGraph (Fin n))
    (A : Finset (Fin n)) (r s : ℕ) :
    graphNeighborhood G (graphNeighborhood G A r) s ⊆
      graphNeighborhood G A (r + s) := by
  intro x hx
  obtain ⟨y, hy, hyx⟩ := mem_graphNeighborhood.mp hx
  obtain ⟨z, hz, hzy⟩ := mem_graphNeighborhood.mp hy
  refine mem_graphNeighborhood.mpr ⟨z, hz, ?_⟩
  calc
    G.edist z x ≤ G.edist z y + G.edist y x := G.edist_triangle
    _ ≤ (r : ℕ∞) + (s : ℕ∞) := add_le_add hzy hyx
    _ = ((r + s : ℕ) : ℕ∞) := by simp

/-- Physical conjugation by an invertible operator. -/
def conjugate (U : OperatorUnits n) (T : Module.End ℂ (Hilbert n)) :
    Module.End ℂ (Hilbert n) :=
  (U : Module.End ℂ (Hilbert n)) * T * (↑U⁻¹ : Module.End ℂ (Hilbert n))

@[simp] theorem conjugate_one (T : Module.End ℂ (Hilbert n)) :
    conjugate 1 T = T := by
  simp [conjugate]

theorem conjugate_mul (U V : OperatorUnits n) (T : Module.End ℂ (Hilbert n)) :
    conjugate (U * V) T = conjugate U (conjugate V T) := by
  simp [conjugate, mul_assoc]

/-- Both a physical operation and its inverse must obey the support bound. -/
def SpreadAtMost (G : SimpleGraph (Fin n)) (r : ℕ) (U : OperatorUnits n) : Prop :=
  ∀ (A : Finset (Fin n)) (T : Module.End ℂ (Hilbert n)),
    OperatorSupported T A →
      OperatorSupported (conjugate U T) (graphNeighborhood G A r) ∧
      OperatorSupported (conjugate U⁻¹ T) (graphNeighborhood G A r)

theorem SpreadAtMost.mono {G : SimpleGraph (Fin n)} {r s : ℕ}
    {U : OperatorUnits n} (h : SpreadAtMost G r U) (hrs : r ≤ s) :
    SpreadAtMost G s U := by
  intro A T hT
  have hh := h A T hT
  exact ⟨supported_mono (graphNeighborhood_mono (fun _ hx => hx) hrs) hh.1,
    supported_mono (graphNeighborhood_mono (fun _ hx => hx) hrs) hh.2⟩

theorem SpreadAtMost.inv {G : SimpleGraph (Fin n)} {r : ℕ}
    {U : OperatorUnits n} (h : SpreadAtMost G r U) : SpreadAtMost G r U⁻¹ := by
  intro A T hT
  exact ⟨(h A T hT).2, by simpa only [inv_inv] using (h A T hT).1⟩

@[simp] theorem spreadAtMost_inv_iff {G : SimpleGraph (Fin n)} {r : ℕ}
    {U : OperatorUnits n} : SpreadAtMost G r U⁻¹ ↔ SpreadAtMost G r U := by
  constructor
  · intro h
    simpa only [inv_inv] using h.inv
  · exact SpreadAtMost.inv

theorem spreadAtMost_one (G : SimpleGraph (Fin n)) : SpreadAtMost G 0 1 := by
  intro A T hT
  simpa [conjugate] using And.intro hT hT

/-- Spread bounds add under composition, in both conjugation directions. -/
theorem SpreadAtMost.mul {G : SimpleGraph (Fin n)} {r s : ℕ}
    {U V : OperatorUnits n} (hU : SpreadAtMost G r U)
    (hV : SpreadAtMost G s V) : SpreadAtMost G (r + s) (U * V) := by
  intro A T hT
  constructor
  · rw [conjugate_mul]
    have h := (hU _ _ (hV A T hT).1).1
    apply supported_mono _ h
    simpa only [Nat.add_comm s r] using graphNeighborhood_comp G A s r
  · rw [mul_inv_rev, conjugate_mul]
    have h := (hV _ _ (hU A T hT).2).2
    exact supported_mono (graphNeighborhood_comp G A r s) h

/-- Group commutator of actual invertible physical operators. -/
def groupCommutator (U V : OperatorUnits n) : OperatorUnits n := U * V * U⁻¹ * V⁻¹

/-- The basic quantitative spread estimate for a nested-commutator argument. -/
theorem SpreadAtMost.groupCommutator {G : SimpleGraph (Fin n)} {r s : ℕ}
    {U V : OperatorUnits n} (hU : SpreadAtMost G r U)
    (hV : SpreadAtMost G s V) :
    SpreadAtMost G (2 * (r + s)) (groupCommutator U V) := by
  have h := ((hU.mul hV).mul hU.inv).mul hV.inv
  simpa only [CSSHilbert.OperatorSpread.groupCommutator, two_mul, Nat.add_assoc, Nat.add_left_comm,
    Nat.add_comm] using h


open scoped BigOperators

/-- The actual supported operator algebra, regarded as a complex submodule. -/
def supportedSubmodule (A : Finset (Fin n)) :
    Submodule ℂ (Module.End ℂ (Hilbert n)) where
  carrier := {T | OperatorSupported T A}
  zero_mem' := by intro i hi; simp
  add_mem' := by
    intro T U hT hU i hi
    constructor
    · simp only [LinearMap.comp_add, LinearMap.add_comp, (hT i hi).1, (hU i hi).1]
    · simp only [LinearMap.comp_add, LinearMap.add_comp, (hT i hi).2, (hU i hi).2]
  smul_mem' := by
    intro c T hT i hi
    constructor
    · simp only [LinearMap.comp_smul, LinearMap.smul_comp, (hT i hi).1]
    · simp only [LinearMap.comp_smul, LinearMap.smul_comp, (hT i hi).2]

/-- Inverting a supported invertible operator does not enlarge its support. -/
theorem supported_inv {U : OperatorUnits n} {A : Finset (Fin n)}
    (hU : OperatorSupported (U : Module.End ℂ (Hilbert n)) A) :
    OperatorSupported (↑U⁻¹ : Module.End ℂ (Hilbert n)) A := by
  intro i hi
  constructor
  · have h : (X (Pi.single i 1)) * (U : Module.End ℂ (Hilbert n)) =
        (U : Module.End ℂ (Hilbert n)) * X (Pi.single i 1) := (hU i hi).1
    have h' := congrArg (fun T : Module.End ℂ (Hilbert n) =>
      (↑U⁻¹ : Module.End ℂ (Hilbert n)) * T * (↑U⁻¹ : Module.End ℂ (Hilbert n))) h
    change X (Pi.single i 1) * (↑U⁻¹ : Module.End ℂ (Hilbert n)) =
      (↑U⁻¹ : Module.End ℂ (Hilbert n)) * X (Pi.single i 1)
    simpa [mul_assoc] using h'.symm
  · have h : (Z (Pi.single i 1)) * (U : Module.End ℂ (Hilbert n)) =
        (U : Module.End ℂ (Hilbert n)) * Z (Pi.single i 1) := (hU i hi).2
    have h' := congrArg (fun T : Module.End ℂ (Hilbert n) =>
      (↑U⁻¹ : Module.End ℂ (Hilbert n)) * T * (↑U⁻¹ : Module.End ℂ (Hilbert n))) h
    change Z (Pi.single i 1) * (↑U⁻¹ : Module.End ℂ (Hilbert n)) =
      (↑U⁻¹ : Module.End ℂ (Hilbert n)) * Z (Pi.single i 1)
    simpa [mul_assoc] using h'.symm

/-- Conjugation is a complex-linear operation on the actual operator space. -/
def conjugationLinear (U : OperatorUnits n) :
    Module.End ℂ (Hilbert n) →ₗ[ℂ] Module.End ℂ (Hilbert n) where
  toFun := conjugate U
  map_add' T V := by simp [conjugate, mul_add, add_mul]
  map_smul' c T := by simp [conjugate]

@[simp] theorem conjugate_neg (U : OperatorUnits n) (T : Module.End ℂ (Hilbert n)) :
    conjugate U (-T) = -conjugate U T := by simp [conjugate]

@[simp] theorem conjugate_inv_conjugate (U : OperatorUnits n)
    (T : Module.End ℂ (Hilbert n)) : conjugate U⁻¹ (conjugate U T) = T := by
  simp [conjugate, mul_assoc]

/-- Physical Pauli conjugation fixes or negates every physical Pauli. -/
theorem conjugate_pauli_eq_or_neg (a b c d : Bits n) :
    conjugate (pauliUnit a b) (P c d) = P c d ∨
      conjugate (pauliUnit a b) (P c d) = -(P c d) := by
  by_cases hs : FractionalDimension.symplectic (a, b) (c, d) = 0
  · left
    have h : (pauliUnit a b : Module.End ℂ (Hilbert n)) * P c d =
        P c d * (pauliUnit a b : Module.End ℂ (Hilbert n)) :=
      GenericStabilizer.P_commute_of_symplectic_zero (a, b) (c, d) hs
    simp only [conjugate, h, mul_assoc, Units.mul_inv, mul_one]
  · right
    have h : (pauliUnit a b : Module.End ℂ (Hilbert n)) * P c d =
        -(P c d * (pauliUnit a b : Module.End ℂ (Hilbert n))) :=
      GenericStabilizer.P_anticommute_of_symplectic_ne_zero (a, b) (c, d) hs
    simp only [conjugate, h, neg_mul, mul_assoc, Units.mul_inv, mul_one]

/-- The inverse Pauli operation has the same local conjugation property. -/
theorem conjugate_inv_pauli_eq_or_neg (a b c d : Bits n) :
    conjugate (pauliUnit a b)⁻¹ (P c d) = P c d ∨
      conjugate (pauliUnit a b)⁻¹ (P c d) = -(P c d) := by
  rcases conjugate_pauli_eq_or_neg a b c d with h | h
  · left
    have he := congrArg (conjugate (pauliUnit a b)⁻¹) h
    simpa only [conjugate_inv_conjugate] using he.symm
  · right
    have he := congrArg (conjugate (pauliUnit a b)⁻¹) h
    rw [conjugate_inv_conjugate, conjugate_neg] at he
    exact neg_eq_iff_eq_neg.mp he.symm

/-- A linear conjugation preserving all local Pauli basis elements preserves
all supported operators; the Pauli basis is the existing concrete expansion. -/
theorem supported_conjugate_of_pauli (U : OperatorUnits n) (A : Finset (Fin n))
    (hPauli : ∀ a b : Bits n, FractionalDimension.Supported (a, b) A →
      OperatorSupported (conjugate U (P a b)) A)
    (T : Module.End ℂ (Hilbert n)) (hT : OperatorSupported T A) :
    OperatorSupported (conjugate U T) A := by
  classical
  change conjugationLinear U T ∈ supportedSubmodule A
  rw [local_pauli_expansion T A hT, map_sum]
  apply Submodule.sum_mem
  intro a _
  rw [map_sum]
  apply Submodule.sum_mem
  intro b _
  split_ifs with hp
  · rw [map_smul]
    apply Submodule.smul_mem
    exact hPauli a b hp
  · rw [map_zero]
    exact Submodule.zero_mem _

/-- Pauli conjugation preserves the original physical support exactly. -/
theorem supported_conjugate_pauli (a b : Bits n) (T : Module.End ℂ (Hilbert n))
    {A : Finset (Fin n)} (hT : OperatorSupported T A) :
    OperatorSupported (conjugate (pauliUnit a b) T) A := by
  apply supported_conjugate_of_pauli (pauliUnit a b) A _ T hT
  intro c d hp
  have hlocal := (pauli_supported_iff c d A).mpr hp
  rcases conjugate_pauli_eq_or_neg a b c d with h | h
  · rw [h]
    exact hlocal
  · rw [h]
    exact (supportedSubmodule A).neg_mem hlocal

/-- Every physical Pauli has spread zero in both directions on any graph. -/
theorem spreadAtMost_pauli (G : SimpleGraph (Fin n)) (a b : Bits n) :
    SpreadAtMost G 0 (pauliUnit a b) := by
  intro A T hT
  simp only [graphNeighborhood_zero]
  constructor
  · exact supported_conjugate_pauli a b T hT
  · apply supported_conjugate_of_pauli (pauliUnit a b)⁻¹ A _ T hT
    intro c d hp
    have hlocal := (pauli_supported_iff c d A).mpr hp
    rcases conjugate_inv_pauli_eq_or_neg a b c d with h | h
    · rw [h]
      exact hlocal
    · rw [h]
      exact (supportedSubmodule A).neg_mem hlocal

/-- The group commutator with a Pauli is supported simultaneously in the
original support of the operation and in the buffered Pauli support. -/
theorem commutator_supported {G : SimpleGraph (Fin n)} {r : ℕ}
    (U : OperatorUnits n) (a b : Bits n) (S A : Finset (Fin n))
    (hU : OperatorSupported (U : Module.End ℂ (Hilbert n)) S)
    (hspread : SpreadAtMost G r U) (hP : FractionalDimension.Supported (a, b) A) :
    OperatorSupported
      (groupCommutator U (pauliUnit a b) : Module.End ℂ (Hilbert n))
      (S ∩ graphNeighborhood G A r) := by
  apply supported_inter
  · have hconj := supported_conjugate_pauli a b
      (↑U⁻¹ : Module.End ℂ (Hilbert n)) (supported_inv hU)
    have hproduct := supported_mul hU hconj
    simpa only [groupCommutator, Units.val_mul, conjugate, mul_assoc] using hproduct
  · have hPauli : OperatorSupported (pauliUnit a b : Module.End ℂ (Hilbert n)) A :=
      (pauli_supported_iff a b A).mpr hP
    have hinverse := supported_mono (subset_graphNeighborhood G A r) (supported_inv hPauli)
    have hconj := (hspread A (pauliUnit a b : Module.End ℂ (Hilbert n)) hPauli).1
    have hproduct := supported_mul hconj hinverse
    simpa only [groupCommutator, Units.val_mul, conjugate, mul_assoc] using hproduct

end
end CSSHilbert.OperatorSpread
