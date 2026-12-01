import IntrinsicCapacity.TwoHalfMetricBound
import IntrinsicCapacity.FiniteOccupationExpansion

/-!
# Moments of the actual compact occupation of the actual two-half field

All tuple integrability premises of the finite moment expansion are proved
from the bounded compact kernel and the genuine coefficient probability law.
Thus these identities apply to the constructed field itself, including every
finite scale cutoff, rather than to an abstract occupation certificate.
-/

namespace CSSHilbert.CompactTentKernel

open MeasureTheory
open scoped BigOperators
noncomputable section
variable {p : ℕ}

theorem compactKernel_le (ε : ℝ) (hε : 0 < ε) (a y : Fin p → ℝ) :
    compactKernel ε a y ≤ 1 / ε ^ p := by
  apply div_le_div_of_nonneg_right _ (pow_nonneg hε.le p)
  exact Finset.prod_le_one₀ (fun i _ => triangle_nonneg _) (fun i _ => triangle_le_one _)

theorem compactKernel_continuous_left (ε : ℝ) (y : Fin p → ℝ) :
    Continuous (fun a => compactKernel ε a y) := by
  unfold compactKernel
  apply Continuous.div_const
  apply continuous_finsetProd
  intro i _
  have harg : Continuous (fun a : Fin p → ℝ => (a i - y i) / ε) := by fun_prop
  exact triangle_continuous.comp harg

end
end CSSHilbert.CompactTentKernel

namespace CSSHilbert.FiniteTentFields

open MeasureTheory
open CSSHilbert.CompactTentKernel
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [MetricSpace V]

def twoHalfField (p J : ℕ) (α : ℝ)
    (ξ : (Fin p → CoefficientIndex J V → ℝ) × (Fin p → CoefficientIndex J V → ℝ))
    (x : V) (k : Fin p) : ℝ := vectorField p J α ξ.1 x k + vectorField p J α ξ.2 x k

theorem twoHalfField_continuous (p J : ℕ) (α : ℝ) (x : V) :
    Continuous (fun ξ => twoHalfField p J α ξ x) := by
  unfold twoHalfField vectorField
  apply continuous_pi
  intro k
  exact ((linearField_continuous J α x).comp ((continuous_apply k).comp continuous_fst)).add
    ((linearField_continuous J α x).comp ((continuous_apply k).comp continuous_snd))

theorem compact_tuple_integrable (p q J : ℕ) (α ε : ℝ) (hε : 0 < ε)
    (x : Fin q → V) (y : Fin q → Fin p → ℝ) :
    Integrable (fun ξ => ∏ i, compactKernel ε (twoHalfField p J α ξ (x i)) (y i))
      ((vectorCoefficientLaw p J V).prod (vectorCoefficientLaw p J V)) := by
  have hm : Measurable (fun ξ => ∏ i, compactKernel ε (twoHalfField p J α ξ (x i)) (y i)) :=
    Finset.measurable_prod Finset.univ (fun i _ =>
      ((compactKernel_continuous_left ε (y i)).comp (twoHalfField_continuous p J α (x i))).measurable)
  apply Integrable.of_bound hm.aestronglyMeasurable ((1 / ε ^ p) ^ q)
  exact Filter.Eventually.of_forall (fun ξ => by
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg
      (fun i _ => compactKernel_nonneg ε hε _ _))]
    calc
      _ ≤ ∏ _i : Fin q, 1 / ε ^ p := Finset.prod_le_prod₀
        (fun i _ => compactKernel_nonneg ε hε _ _) (fun i _ => compactKernel_le ε hε _ _)
      _ = _ := by simp)

variable {n : ℕ} [MetricSpace (Fin n)]

/-- Exact even increment moments for the actual two-half compact occupation. -/
theorem compactOccupation_increment_moment (p q J : ℕ) (hq : Even q)
    (α ε : ℝ) (hε : 0 < ε) (y h : Fin p → ℝ) :
    (∫ ξ, |compactOccupation ε (twoHalfField p J α ξ) (y - h) -
      compactOccupation ε (twoHalfField p J α ξ) y| ^ q
      ∂(vectorCoefficientLaw p J (Fin n)).prod (vectorCoefficientLaw p J (Fin n))) =
      (∑ x : Fin q → Fin n,
        mixedDifference q (fun _ => h) (twoHalfJointKernel p q J α ε x) (fun _ => y)) / (n : ℝ) ^ q := by
  exact integral_empirical_increment_even_pow _
    (fun ξ x y => compactKernel ε (twoHalfField p J α ξ x) y) hq
    (fun x y => compact_tuple_integrable p q J α ε hε x y) y h

/-- Exact point moments for the same concrete occupation function. -/
theorem compactOccupation_point_moment (p q J : ℕ) (α ε : ℝ) (hε : 0 < ε)
    (y : Fin p → ℝ) :
    (∫ ξ, compactOccupation ε (twoHalfField p J α ξ) y ^ q
      ∂(vectorCoefficientLaw p J (Fin n)).prod (vectorCoefficientLaw p J (Fin n))) =
      (∑ x : Fin q → Fin n, twoHalfJointKernel p q J α ε x (fun _ => y)) / (n : ℝ) ^ q := by
  exact integral_empirical_pow _ (fun ξ x y => compactKernel ε (twoHalfField p J α ξ x) y) y
    (fun x => compact_tuple_integrable p q J α ε hε x (fun _ => y))

end
end CSSHilbert.FiniteTentFields
