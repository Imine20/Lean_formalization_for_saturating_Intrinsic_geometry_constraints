import FractionalDimension.SaturationAllBetaInputs
import GenericStabilizer.CheckHamiltonianLocal

/-!
# The original positive CSS Hamiltonian on the all-exponent family

The lift is the explicit positive CSS matrix lift, transported only along the
proved equality of the binary code families. Every original listed check is
retained. Local indistinguishability is stated with its actual eventual
quantifier here; the following tail-family module removes the finite prefix.
-/
namespace FractionalDimension.SaturationHamiltonianFacts
open CSSHilbert GenericStabilizer GenericStabilizer.CoherentPauliLift Filter
open scoped BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u

variable {C : StabilizerFamily}

/-- The prescribed positive CSS lift, with no choice of stabilizer signs. -/
def canonicalLift (M : CSSMatrixFamily) (hMC : M.toStabilizerFamily = C)
    (m : ℕ) : CoherentPauliLift (C.code m) := by
  cases hMC
  exact matrixCSS (M.HX m) (M.HZ m) (M.orthogonal m)

/-- The original positive CSS code, in the common physical-qubit space. -/
def physicalCode (M : CSSMatrixFamily) (hMC : M.toStabilizerFamily = C)
    (m : ℕ) : Submodule ℂ (Hilbert (C.n m)) := by
  cases hMC
  exact cosetCode (CSSDistance.rowSpace (M.HX m)) (CSSDistance.rowSpace (M.HZ m))

theorem canonicalLift_codeSpace (M : CSSMatrixFamily)
    (hMC : M.toStabilizerFamily = C) (m : ℕ) :
    codeSpace (canonicalLift M hMC m) = physicalCode M hMC m := by
  cases hMC
  exact canonicalCSS_codeSpace (CSSDistance.rowSpace (M.HX m))
    (CSSDistance.rowSpace (M.HZ m))
    (matrix_orthogonality (M.HX m) (M.HZ m) (M.orthogonal m))
    (CSSDistance.stabilizer_eq_prod_rowSpaces (M.HX m) (M.HZ m) (M.orthogonal m))

theorem canonicalLift_listed_operator (M : CSSMatrixFamily)
    (hMC : M.toStabilizerFamily = C) (P : PresentationFamily C)
    (m : ℕ) (j : Fin (P m).presentation.generatorCount) :
    (canonicalLift M hMC m).op (checkLabel (P m).presentation j) =
      CSSHilbert.P ((P m).presentation.generator j).1
        ((P m).presentation.generator j).2 := by
  cases hMC
  rfl

/-- Literal equality with the full listed positive-check sum, including repeats. -/
theorem canonicalLift_hamiltonian (M : CSSMatrixFamily)
    (hMC : M.toStabilizerFamily = C) (P : PresentationFamily C) (m : ℕ) :
    checkHamiltonian (canonicalLift M hMC m) (P m).presentation =
      ∑ j : Fin (P m).presentation.generatorCount,
        (1 / 2 : ℂ) • (1 - CSSHilbert.P ((P m).presentation.generator j).1
          ((P m).presentation.generator j).2) := by
  cases hMC
  rfl

/-- The same full check graph is connected at every family index. -/
theorem graph_connected (P : PresentationFamily C) (m : ℕ) :
    (P m).presentation.graph.Connected := (P m).connected

/-- Kernel, exact ground-space dimension, and unit unperturbed gap. -/
theorem unperturbed (M : CSSMatrixFamily) (hMC : M.toStabilizerFamily = C)
    (P : PresentationFamily C) (m : ℕ) :
    let K := canonicalLift M hMC m
    let H := checkHamiltonian K (P m).presentation
    star H = H ∧
      LinearMap.ker H = physicalCode M hMC m ∧
      Module.finrank ℂ (LinearMap.ker H) = 2 ^ (C.code m).encodedQubits ∧
      ∀ ev : ℂ, ev ∈ spectrum ℂ H → ev = 0 ∨ (ev.im = 0 ∧ 1 ≤ ev.re) := by
  dsimp only
  refine ⟨checkHamiltonian_self _ _, ?_, checkHamiltonian_ker_dimension _ _,
    fun _ hev => checkHamiltonian_spectrum_gap _ _ hev⟩
  rw [checkHamiltonian_ker, canonicalLift_codeSpace]

/-- Correctable balls compress every supported operator to a scalar. -/
theorem local_scalar (M : CSSMatrixFamily) (hMC : M.toStabilizerFamily = C)
    (P : PresentationFamily C) (m : ℕ) (q : Fin (C.n m)) (r : ℕ)
    (hc : (C.code m).Correctable (LocalizedBound.ball (P m).presentation.graph q r))
    (T : Module.End ℂ (Hilbert (C.n m)))
    (hT : OperatorSupported T (LocalizedBound.ball (P m).presentation.graph q r)) :
    ∃ c : ℂ, projector (canonicalLift M hMC m) * T *
      projector (canonicalLift M hMC m) = c • projector (canonicalLift M hMC m) :=
  checkHamiltonian_local_scalar _ _ hc T hT

/-- The existing geometric input gives a genuine positive-radius tail. -/
theorem exists_local_scalar_tail (M : CSSMatrixFamily)
    (hMC : M.toStabilizerFamily = C) (P : PresentationFamily C)
    {beta : ℝ} {L : ℕ → ℕ} (hin : SaturationAllBetaInputs.Inputs C P beta L) :
    ∃ c0 : ℝ, 0 < c0 ∧ ∃ N : ℕ, ∀ m (q : Fin (C.n (N + m))) (r : ℕ),
      (r : ℝ) ≤ c0 * (L (N + m) : ℝ) →
      (C.code (N + m)).Correctable
        (LocalizedBound.ball (P (N + m)).presentation.graph q r) ∧
      ∀ T : Module.End ℂ (Hilbert (C.n (N + m))),
        OperatorSupported T (LocalizedBound.ball (P (N + m)).presentation.graph q r) →
        ∃ c : ℂ, projector (canonicalLift M hMC (N + m)) * T *
          projector (canonicalLift M hMC (N + m)) =
            c • projector (canonicalLift M hMC (N + m)) := by
  obtain ⟨c0, hc0, hevent⟩ := hin.local_correctability
  obtain ⟨N, hN⟩ := eventually_atTop.mp hevent
  refine ⟨c0, hc0, N, ?_⟩
  intro m q r hr
  have hc := hN (N + m) (Nat.le_add_right N m) q r hr
  exact ⟨hc, fun T hT => local_scalar M hMC P (N + m) q r hc T hT⟩

end
end FractionalDimension.SaturationHamiltonianFacts
