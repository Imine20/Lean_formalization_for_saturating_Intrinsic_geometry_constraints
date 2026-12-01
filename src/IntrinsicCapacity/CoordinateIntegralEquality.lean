import IntrinsicCapacity.CoordinateAveraging

/-!
# Lifting actual conditional integral identities

An equality after integrating one genuinely independent product coordinate
implies equality of full expectations.  This is proved by finite marginals and
the real/nonnegative integral correspondence, not assumed as independence.
-/

namespace CSSHilbert.FiniteTentFields

open MeasureTheory
open scoped ENNReal Classical
noncomputable section

/-- A nonnegative measurable integrand can be replaced by another when their
actual one-coordinate conditional integrals agree everywhere. -/
theorem integral_eq_of_coordinate_integrals {ι : Type*} [Fintype ι]
    (a : ι) (f g : (ι → ℝ) → ℝ)
    (hf : Measurable f) (hg : Measurable g)
    (hf0 : ∀ ξ, 0 ≤ f ξ) (hg0 : ∀ ξ, 0 ≤ g ξ)
    (hfi : Integrable f (coefficientLaw ι)) (hgi : Integrable g (coefficientLaw ι))
    (hfc : ∀ ξ, Integrable (fun t => f (Function.update ξ a t)) unitBoxLaw)
    (hgc : ∀ ξ, Integrable (fun t => g (Function.update ξ a t)) unitBoxLaw)
    (hcond : ∀ ξ, (∫ t, f (Function.update ξ a t) ∂unitBoxLaw) =
      ∫ t, g (Function.update ξ a t) ∂unitBoxLaw) :
    (∫ ξ, f ξ ∂coefficientLaw ι) = ∫ ξ, g ξ ∂coefficientLaw ι := by
  apply (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hf0) (integral_nonneg hg0)).mp
  rw [ofReal_integral_eq_lintegral_ofReal hfi (Filter.Eventually.of_forall hf0),
    ofReal_integral_eq_lintegral_ofReal hgi (Filter.Eventually.of_forall hg0)]
  apply lintegral_eq_of_lmarginal_eq ({a} : Finset ι) hf.ennreal_ofReal hg.ennreal_ofReal
  rw [lmarginal_singleton, lmarginal_singleton]
  funext ξ
  rw [← ofReal_integral_eq_lintegral_ofReal (hfc ξ)
      (Filter.Eventually.of_forall (fun t => hf0 (Function.update ξ a t))),
    ← ofReal_integral_eq_lintegral_ofReal (hgc ξ)
      (Filter.Eventually.of_forall (fun t => hg0 (Function.update ξ a t))), hcond ξ]

end
end CSSHilbert.FiniteTentFields
