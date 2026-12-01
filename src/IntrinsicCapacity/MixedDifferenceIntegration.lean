import IntrinsicCapacity.MixedBlockDifferences

/-!
# Mixed differences commute with genuine expectation

The finite recursion commutes with integration whenever every evaluated
observation is integrable.  This is the exact algebraic bridge used when an
independent remainder is averaged after coefficient isolation.
-/

namespace CSSHilbert.CompactTentKernel

open MeasureTheory
noncomputable section

variable {Ω E : Type*} [MeasurableSpace Ω] [Sub E]

theorem mixedDifference_integrable (μ : Measure Ω) (q : ℕ) (h : Fin q → E)
    (f : Ω → (Fin q → E) → ℝ) (hf : ∀ u, Integrable (fun ω => f ω u) μ)
    (y : Fin q → E) : Integrable (fun ω => mixedDifference q h (f ω) y) μ := by
  induction q with
  | zero => exact hf y
  | succ q ih =>
      exact ih (fun i => h i.succ)
        (fun ω u => f ω (Fin.cons (y 0 - h 0) u) - f ω (Fin.cons (y 0) u))
        (fun u => (hf (Fin.cons (y 0 - h 0) u)).sub (hf (Fin.cons (y 0) u)))
        (fun i => y i.succ)

theorem mixedDifference_integral (μ : Measure Ω) (q : ℕ) (h : Fin q → E)
    (f : Ω → (Fin q → E) → ℝ) (hf : ∀ u, Integrable (fun ω => f ω u) μ)
    (y : Fin q → E) :
    mixedDifference q h (fun u => ∫ ω, f ω u ∂μ) y =
      ∫ ω, mixedDifference q h (f ω) y ∂μ := by
  induction q with
  | zero => rfl
  | succ q ih =>
      simp only [mixedDifference]
      have he : (fun u : Fin q → E =>
          (∫ ω, f ω (Fin.cons (y 0 - h 0) u) ∂μ) - (∫ ω, f ω (Fin.cons (y 0) u) ∂μ)) =
          (fun u : Fin q → E =>
            ∫ ω, f ω (Fin.cons (y 0 - h 0) u) - f ω (Fin.cons (y 0) u) ∂μ) := by
        funext u
        exact (integral_sub (hf _) (hf _)).symm
      rw [he]
      exact ih (fun i => h i.succ)
        (fun ω u => f ω (Fin.cons (y 0 - h 0) u) - f ω (Fin.cons (y 0) u))
        (fun u => (hf (Fin.cons (y 0 - h 0) u)).sub (hf (Fin.cons (y 0) u)))
        (fun i => y i.succ)

end
end CSSHilbert.CompactTentKernel
