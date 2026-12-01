import GenericStabilizer.InteractionSWRegularity
import GenericStabilizer.InteractionSWEmptySupport
import GenericStabilizer.InteractionFiniteNorm

/-! A literal recursive sequence of physical operators for the SW iteration.
Every state is defined before any convergence or stability theorem is asserted. -/
set_option backward.isDefEq.respectTransparency false
namespace GenericStabilizer.InteractionSWFlow
open CSSHilbert FractionalDimension PauliInteractionNorm
open CoherentPauliLift CoherentPauliLift.LocalSupport
open InteractionCoalescing InteractionSWStep InteractionSWNormalForm InteractionFiniteNorm
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {C : BinaryStabilizer n}
variable (K : CoherentPauliLift C) (G : GeneratingPresentation C)

structure State where
  perturbation : Label G → Module.End ℂ (Hilbert n)
  diagonal : Label G → Module.End ℂ (Hilbert n)
  error : Module.End ℂ (Hilbert n)
  rotation : Module.End ℂ (Hilbert n)

def initial (V : Label G → Module.End ℂ (Hilbert n)) : State G where
  perturbation := V
  diagonal := fun _ => 0
  error := 0
  rotation := 1

def step (cutoff : ℝ) (S : State G) : State G where
  perturbation := smallNext K G Prod.fst Prod.fst Prod.snd Prod.snd S.diagonal S.perturbation cutoff
  diagonal := fun z => S.diagonal z + blockTerm K G Prod.fst S.perturbation z
  error := errorNext K G Prod.fst Prod.fst Prod.snd Prod.snd S.diagonal S.perturbation cutoff S.error
  rotation := physicalExp (∑ z : Label G, negativeSW K G Prod.fst Prod.snd S.perturbation z) * S.rotation

noncomputable def flow (cutoff : ℝ) (V : Label G → Module.End ℂ (Hilbert n)) : ℕ → State G
  | 0 => initial G V
  | m + 1 => step K G cutoff (flow cutoff V m)

@[simp] theorem flow_zero (cutoff : ℝ) (V : Label G → Module.End ℂ (Hilbert n)) :
    flow K G cutoff V 0 = initial G V := rfl

@[simp] theorem flow_succ (cutoff : ℝ) (V : Label G → Module.End ℂ (Hilbert n)) (m : ℕ) :
    flow K G cutoff V (m + 1) = step K G cutoff (flow K G cutoff V m) := rfl

def stateHamiltonian (S : State G) : Module.End ℂ (Hilbert n) :=
  checkHamiltonian K G + (∑ z : Label G, S.diagonal z) +
    (∑ z : Label G, S.perturbation z) + S.error

def layer (cutoff : ℝ) (V : Label G → Module.End ℂ (Hilbert n)) (m : ℕ) :
    Label G → Module.End ℂ (Hilbert n) :=
  blockTerm K G Prod.fst (flow K G cutoff V m).perturbation

/-- The diagonal history is the actual finite sum of the actual earlier block increments. -/
theorem diagonal_eq_sum_layers (cutoff : ℝ) (V : Label G → Module.End ℂ (Hilbert n))
    (m : ℕ) (z : Label G) :
    (flow K G cutoff V m).diagonal z = ∑ i ∈ Finset.range m, layer K G cutoff V i z := by
  induction m with
  | zero => simp [flow, initial]
  | succ m ih =>
    simp only [flow_succ, step, Finset.sum_range_succ, ih, layer]

/-- Unitarity of the accumulated rotation follows from the actual exponentials. -/
theorem step_rotation_unitary (cutoff : ℝ) (S : State G)
    (hV : ∀ z, star (S.perturbation z) = S.perturbation z)
    (hS : S.rotation ∈ unitary (Module.End ℂ (Hilbert n))) :
    (step K G cutoff S).rotation ∈ unitary (Module.End ℂ (Hilbert n)) := by
  exact (unitary (Module.End ℂ (Hilbert n))).mul_mem
    (physicalExp_unitary _ (negativeSW_sum_anti_self K G Prod.fst Prod.snd S.perturbation hV)) hS

/-- The scalar quantities used in the bootstrap are norms of these exact operators. -/
def perturbationSize (weights : ℕ → ℝ) (cutoff : ℝ)
    (V : Label G → Module.End ℂ (Hilbert n)) (m : ℕ) : ℝ :=
  localNorm (weights m) Prod.fst (flow K G cutoff V m).perturbation

def offDiagonalSize (weights : ℕ → ℝ) (cutoff : ℝ)
    (V : Label G → Module.End ℂ (Hilbert n)) (m : ℕ) : ℝ :=
  localNorm (weights m) Prod.fst
    (InteractionImprovedCommutator.offTerm K G Prod.fst (flow K G cutoff V m).perturbation)

def diagonalSize (weights : ℕ → ℝ) (cutoff : ℝ)
    (V : Label G → Module.End ℂ (Hilbert n)) (m : ℕ) : ℝ :=
  localNorm (weights m) Prod.fst (flow K G cutoff V m).diagonal

def errorSize (cutoff : ℝ) (V : Label G → Module.End ℂ (Hilbert n)) (m : ℕ) : ℝ :=
  operatorNorm (flow K G cutoff V m).error

end
end GenericStabilizer.InteractionSWFlow
