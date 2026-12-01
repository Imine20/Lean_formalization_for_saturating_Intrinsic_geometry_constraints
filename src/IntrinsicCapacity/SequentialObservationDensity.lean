import IntrinsicCapacity.ObservationDensityStep

/-!
# Sequential density elimination for the genuine finite field

A prefix induction applies either the proved smoothing bound or an actual
isolated coefficient at each observation.  The hypotheses record only the
selected slot's positive amplitude and its literal zeros at earlier samples;
they do not assume a density estimate.  Metric isolation will supply these
slots in the quantified-field application.
-/

namespace CSSHilbert.FiniteTentFields

open MeasureTheory
open CSSHilbert.CompactTentKernel
open scoped BigOperators ENNReal Classical
noncomputable section
variable {V : Type*} [Fintype V] [MetricSpace V]

def observationPrefix (q t : ℕ) : Finset (Fin q) := Finset.univ.filter (fun i => i.val < t)

@[simp] theorem mem_observationPrefix {q t : ℕ} {i : Fin q} : i ∈ observationPrefix q t ↔ i.val < t := by
  simp [observationPrefix]

@[simp] theorem observationPrefix_zero (q : ℕ) : observationPrefix q 0 = ∅ := by
  simp [observationPrefix]

@[simp] theorem observationPrefix_full (q : ℕ) : observationPrefix q q = Finset.univ := by
  ext i
  simp [observationPrefix, i.isLt]

theorem observationPrefix_succ (q t : ℕ) (ht : t < q) :
    observationPrefix q (t + 1) = insert ⟨t, ht⟩ (observationPrefix q t) := by
  ext i
  simp only [mem_observationPrefix, Finset.mem_insert, Fin.ext_iff]
  omega

theorem observation_density_sequential (q J : ℕ) (α ε : ℝ) (hε : 0 < ε)
    (x : Fin q → V) (y : Fin q → ℝ) (C : Fin q → ℝ≥0∞)
    (hstep : ∀ i : Fin q, ENNReal.ofReal (1 / ε) ≤ C i ∨
      ∃ a : CoefficientIndex J V,
        0 < coefficientAmplitude J α (x i) a ∧
        ENNReal.ofReal (1 / coefficientAmplitude J α (x i) a) ≤ C i ∧
        ∀ j : Fin q, j < i → coefficientAmplitude J α (x j) a = 0) :
    (∫⁻ ξ, observationProduct Finset.univ J α ε x y ξ
      ∂coefficientLaw (CoefficientIndex J V)) ≤ ∏ i, C i := by
  have hprefix : ∀ t : ℕ, t ≤ q →
      (∫⁻ ξ, observationProduct (observationPrefix q t) J α ε x y ξ
        ∂coefficientLaw (CoefficientIndex J V)) ≤ ∏ i ∈ observationPrefix q t, C i := by
    intro t
    induction t with
    | zero =>
        intro _
        simp [observationProduct]
    | succ t ih =>
        intro htq
        have ht : t < q := by omega
        let i : Fin q := ⟨t, ht⟩
        have hi : i ∉ observationPrefix q t := by simp [i]
        have hprev := ih (by omega : t ≤ q)
        have hnext :
            (∫⁻ ξ, observationFactor J α ε (y i) (x i) ξ *
              observationProduct (observationPrefix q t) J α ε x y ξ
              ∂coefficientLaw (CoefficientIndex J V)) ≤
            C i * ∫⁻ ξ, observationProduct (observationPrefix q t) J α ε x y ξ
              ∂coefficientLaw (CoefficientIndex J V) := by
          rcases hstep i with hnoise | ⟨a, ha, hC, hzero⟩
          · exact (observation_density_smoothing (observationPrefix q t) J α ε hε x y (x i) (y i)).trans
              (mul_le_mul' hnoise le_rfl)
          · apply (observation_density_eliminate (observationPrefix q t) J α ε hε x y (x i) (y i) a ha ?_).trans
              (mul_le_mul' hC le_rfl)
            intro j hj
            exact hzero j (by simpa only [Fin.lt_iff_val_lt_val, i] using mem_observationPrefix.mp hj)
        have hprod : observationProduct (observationPrefix q (t + 1)) J α ε x y =
            fun ξ => observationFactor J α ε (y i) (x i) ξ *
              observationProduct (observationPrefix q t) J α ε x y ξ := by
          funext ξ
          rw [observationPrefix_succ q t ht]
          exact Finset.prod_insert hi
        rw [hprod, observationPrefix_succ q t ht, Finset.prod_insert hi]
        exact hnext.trans (mul_le_mul' le_rfl hprev)
  simpa only [observationPrefix_full] using hprefix q le_rfl

end
end CSSHilbert.FiniteTentFields
