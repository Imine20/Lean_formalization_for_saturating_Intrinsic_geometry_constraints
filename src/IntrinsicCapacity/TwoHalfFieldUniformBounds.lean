import IntrinsicCapacity.ActualOccupationMoments
import IntrinsicCapacity.NormalizedNetPacking

/-! Almost-sure range and Lipschitz bounds for the constructed two-half field,
with the overlap constant derived from the original uniform component cover. -/

namespace CSSHilbert.FiniteTentFields

open MeasureTheory Filter
noncomputable section
variable {V : Type*} [Fintype V] [MetricSpace V]

theorem vectorField_ae_bounds (p J : ℕ) (α M : ℝ) (hα : 1 < α) (hM : 0 ≤ M)
    (hoverlap : ∀ j : Fin (J + 1), ∀ x : V,
      ((activeCenters (dyadicNet j.val) (dyadicRadius j.val) x).card : ℝ) ≤ M) :
    ∀ᵐ ξ ∂vectorCoefficientLaw p J V, ∀ k : Fin p,
      (∀ x, |vectorField p J α ξ x k| ≤ M / (1 - decayRatio α)) ∧
      ∀ x y, |vectorField p J α ξ x k - vectorField p J α ξ y k| ≤
        (2 * M / (1 - decayRatio α)) * dist x y := by
  change ∀ᵐ ξ ∂Measure.pi (fun _ : Fin p => coefficientLaw (CoefficientIndex J V)),
    ∀ k : Fin p, _
  exact eventually_all.2 (fun k =>
    (Measure.tendsto_eval_ae_ae
      (μ := fun _ : Fin p => coefficientLaw (CoefficientIndex J V)) (i := k)).eventually
      (linearField_ae_bounds J α M hα hM hoverlap))

theorem twoHalfField_ae_bounds (p J : ℕ) (α M : ℝ) (hα : 1 < α) (hM : 0 ≤ M)
    (hoverlap : ∀ j : Fin (J + 1), ∀ x : V,
      ((activeCenters (dyadicNet j.val) (dyadicRadius j.val) x).card : ℝ) ≤ M) :
    ∀ᵐ ξ ∂(vectorCoefficientLaw p J V).prod (vectorCoefficientLaw p J V),
      (∀ x k, |twoHalfField p J α ξ x k| ≤ 2 * M / (1 - decayRatio α)) ∧
      ∀ x y k, |twoHalfField p J α ξ x k - twoHalfField p J α ξ y k| ≤
        (4 * M / (1 - decayRatio α)) * dist x y := by
  have hv := vectorField_ae_bounds p J α M hα hM hoverlap
  have hfst := (Measure.quasiMeasurePreserving_fst
    (μ := vectorCoefficientLaw p J V) (ν := vectorCoefficientLaw p J V)).tendsto_ae.eventually hv
  have hsnd := (Measure.quasiMeasurePreserving_snd
    (μ := vectorCoefficientLaw p J V) (ν := vectorCoefficientLaw p J V)).tendsto_ae.eventually hv
  filter_upwards [hfst, hsnd] with ξ h₁ h₂
  constructor
  · intro x k
    exact (abs_add_le _ _).trans ((add_le_add ((h₁ k).1 x) ((h₂ k).1 x)).trans_eq (by ring))
  · intro x y k
    have heq : twoHalfField p J α ξ x k - twoHalfField p J α ξ y k =
        (vectorField p J α ξ.1 x k - vectorField p J α ξ.1 y k) +
        (vectorField p J α ξ.2 x k - vectorField p J α ξ.2 y k) := by
      unfold twoHalfField
      ring
    rw [heq]
    exact (abs_add_le _ _).trans ((add_le_add ((h₁ k).2 x y) ((h₂ k).2 x y)).trans_eq (by ring))

end
end CSSHilbert.FiniteTentFields

namespace CSSHilbert.NormalizedGraphMetric

open MeasureTheory FractionalDimension.CapacityMetric CSSHilbert.FiniteTentFields
noncomputable section

/-- One uniform constant controls every actual field in the whole graph family. -/
theorem uniform_twoHalfField_ae_bounds {n : ℕ → ℕ}
    {G : (m : ℕ) → SimpleGraph (Fin (n m))} {s : ℝ}
    (hcover : UniformComponentCover n G s) :
    ∃ M : ℝ, 0 < M ∧ ∀ (m : ℕ) (R : ℝ) (hR : 0 < R)
      (p J : ℕ) (α : ℝ), 1 < α →
      letI := graphMetric (G m) R hR
      ∀ᵐ ξ ∂(vectorCoefficientLaw p J (Fin (n m))).prod
        (vectorCoefficientLaw p J (Fin (n m))),
        (∀ x k, |twoHalfField p J α ξ x k| ≤ 2 * M / (1 - decayRatio α)) ∧
        ∀ x y k, |twoHalfField p J α ξ x k - twoHalfField p J α ξ y k| ≤
          (4 * M / (1 - decayRatio α)) * dist x y := by
  obtain ⟨M, hM, hov⟩ := uniform_chosenNet_overlap hcover
  refine ⟨M, hM, ?_⟩
  intro m R hR p J α hα
  letI := graphMetric (G m) R hR
  apply twoHalfField_ae_bounds p J α M hα hM.le
  intro j x
  exact hov m R hR (dyadicRadius j.val) (dyadicRadius_pos j.val)
    (dyadicRadius_le_one j.val) x

end
end CSSHilbert.NormalizedGraphMetric
