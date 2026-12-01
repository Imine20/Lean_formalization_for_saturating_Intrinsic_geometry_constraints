import IntrinsicCapacity.SequentialObservationDensity

/-!
# Joint scalar observation-density bound from actual metric isolation

Every coefficient selection in the sequential density theorem is now supplied
by the proved finite-net isolation construction.  Zero separation uses the
noise bound, so repeated observations are fully included.  The scale cutoff
only needs to resolve the minimum positive sample separation.
-/

namespace CSSHilbert.FiniteTentFields

open MeasureTheory
open CSSHilbert.CompactTentKernel
open scoped BigOperators ENNReal Classical
noncomputable section
variable {V : Type*} [Fintype V] [MetricSpace V]

/-- A genuine scalar joint density bound, derived from the actual metric field
for arbitrary observation tuples, including repeats. -/
theorem observation_density_of_metric_separation (q J : ℕ) (α ε ℓ : ℝ)
    (hα : 0 < α) (hε : 0 < ε) (hℓ : 0 < ℓ)
    (hfine : dyadicRadius J ≤ ℓ / 8)
    (x : Fin q → V) (y δ : Fin q → ℝ)
    (hδ0 : ∀ i, 0 ≤ δ i) (hδone : ∀ i, δ i ≤ 1)
    (hresolved : ∀ i, δ i = 0 ∨ ℓ ≤ δ i)
    (hseparation : ∀ i j : Fin q, j < i → δ i ≤ dist (x i) (x j)) :
    (∫⁻ ξ, observationProduct Finset.univ J α ε x y ξ
      ∂coefficientLaw (CoefficientIndex J V)) ≤
      ∏ i, ENNReal.ofReal ((2 * (8 : ℝ) ^ α) / max ε (δ i ^ α)) := by
  let H : ℝ := 2 * (8 : ℝ) ^ α
  have hHpos : 0 < H := by
    apply mul_pos (by norm_num)
    exact Real.rpow_pos_of_pos (by norm_num) α
  have hHone : 1 ≤ H := by
    have hp : (1 : ℝ) ≤ (8 : ℝ) ^ α := Real.one_le_rpow (by norm_num) hα.le
    dsimp only [H]
    linarith
  apply observation_density_sequential q J α ε hε x y
    (fun i => ENNReal.ofReal (H / max ε (δ i ^ α)))
  intro i
  by_cases hsmall : δ i ^ α < ε
  · left
    rw [max_eq_left hsmall.le]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hHone hε.le)
  · have hscale : ε ≤ δ i ^ α := le_of_not_gt hsmall
    have hδpow : 0 < δ i ^ α := hε.trans_le hscale
    have hδne : δ i ≠ 0 := by
      intro hzero
      rw [hzero, Real.zero_rpow (ne_of_gt hα)] at hδpow
      linarith
    have hδpos : 0 < δ i := lt_of_le_of_ne (hδ0 i) (Ne.symm hδne)
    have hℓδ : ℓ ≤ δ i := (hresolved i).resolve_left hδne
    let S : Finset V := (observationPrefix q i.val).image x
    have hS : ∀ v ∈ S, δ i ≤ dist (x i) v := by
      intro v hv
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
      exact hseparation i j (by simpa only [Fin.lt_iff_val_lt_val] using mem_observationPrefix.mp hj)
    obtain ⟨a, hamp, hzero⟩ := exists_isolating_coefficient J α (δ i) hα.le hδpos
      (hδone i) (by linarith) (x i) S hS
    have hamp' : δ i ^ α / H ≤ coefficientAmplitude J α (x i) a := hamp
    have ha : 0 < coefficientAmplitude J α (x i) a :=
      (div_pos hδpow hHpos).trans_le hamp'
    right
    refine ⟨a, ha, ?_, ?_⟩
    · rw [max_eq_right hscale]
      apply ENNReal.ofReal_le_ofReal
      apply (div_le_div_iff₀ ha hδpow).mpr
      have hmul := (div_le_iff₀ hHpos).mp hamp'
      nlinarith
    · intro j hj
      apply hzero (x j)
      exact Finset.mem_image.mpr ⟨j, mem_observationPrefix.mpr (by simpa only [Fin.lt_iff_val_lt_val] using hj), rfl⟩

end
end CSSHilbert.FiniteTentFields
