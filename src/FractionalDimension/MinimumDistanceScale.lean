import FractionalDimension.CompletedExternalInputs

/-!
# Minimum intrinsic dimension from an actual distance scale

This module extends the existing distance-exponent argument to every real
`1 < beta`, without changing `ConstructionInputs` or its existing callers.
The hypotheses are a genuine distance lower bound, growing block size and a
specified presentation with a proved uniform cover.  The separator and
distance-ceiling inputs are the existing proved results, not assumptions.
-/

open Filter

namespace FractionalDimension.MinimumDistanceScale

/-- Comparing the distance exponents needs only positive dimensions, not
`2 < beta`.  Both coefficients are uniform before the sequence index. -/
theorem beta_le_of_eventual_bounds
    (n : ℕ → ℕ) (d : ℕ → ℝ) (beta s : ℝ)
    (hn : Tendsto n atTop atTop) (hbeta : 0 < beta) (hs : 0 < s)
    (hlower : ∃ a : ℝ, 0 < a ∧ ∀ᶠ m in atTop,
      a * (n m : ℝ) ^ (1 - 1 / beta) ≤ d m)
    (hupper : ∃ b : ℝ, 0 < b ∧ ∀ᶠ m in atTop,
      d m ≤ b * (n m : ℝ) ^ (1 - 1 / s)) :
    beta ≤ s := by
  obtain ⟨a, ha, hlo⟩ := hlower
  obtain ⟨b, _hb, hup⟩ := hupper
  have hpowers := exponent_le_of_eventually_power_bounds n d
    (1 - 1 / beta) (1 - 1 / s) a b hn ha hlo hup
  by_contra hnot
  have hsbeta : s < beta := lt_of_not_ge hnot
  have hinverse : 1 / beta < 1 / s :=
    (div_lt_div_iff₀ hbeta hs).mpr (by simpa using hsbeta)
  linarith

/-- Every connected generating presentation has dimension at least `beta`
when the actual code family has distance at least a positive constant times
`n ^ (1 - 1 / beta)`.  Arbitrary redundant or mixed generators are allowed. -/
theorem all_presentations_dimension_lower
    {C : StabilizerFamily} {beta : ℝ}
    (hbeta : 1 < beta) (hn : Tendsto C.n atTop atTop)
    (d : ℕ → ℕ)
    (hlogical : ∀ m, (C.code m).HasLogical)
    (hd : ∀ m, (C.code m).DistanceAtLeast (d m))
    (hlower : ∃ a : ℝ, 0 < a ∧ ∀ᶠ m in atTop,
      a * (C.n m : ℝ) ^ (1 - 1 / beta) ≤ (d m : ℝ))
    (P : PresentationFamily C) :
    (beta : EReal) ≤ AssouadDim C.n (presentationGraphs P) := by
  apply le_AssouadDim_of_no_small_exponent hbeta
  intro s hs hsbeta hcover
  have hspos : 0 < s := lt_trans zero_lt_one hs
  have hinvpos : 0 < 1 / s := one_div_pos.mpr hspos
  have hinvlt : 1 / s < 1 := by
    simpa using one_div_lt_one_div_of_lt zero_lt_one hs
  have hcpos : 0 < 1 - 1 / s := sub_pos.mpr hinvlt
  have hclt : 1 - 1 / s < 1 := by linarith
  have hsep : HereditarySeparators C.n (presentationGraphs P) (1 - 1 / s) :=
    externalInputs_proved.assouad_separator C.n (presentationGraphs P) s hs hcover
  obtain ⟨A, hA, hupper⟩ :=
    externalInputs_proved.bgkl_distance C.n C.code d
      (fun m => (P m).presentation) (1 - 1 / s)
      hlogical hd hcpos hclt hsep
  have hbeta_le : beta ≤ s :=
    beta_le_of_eventual_bounds C.n (fun m => (d m : ℝ)) beta s hn
      (lt_trans zero_lt_one hbeta) hspos hlower
      ⟨A, hA, Eventually.of_forall hupper⟩
  exact (not_lt_of_ge hbeta_le) hsbeta

/-- A presentation achieving the matching cover exponent attains the minimum
intrinsic dimension.  This includes `beta = 2` once its concrete family and
geometric estimates have been constructed. -/
theorem minimum_dimension_eq_and_attained
    {C : StabilizerFamily} {beta : ℝ}
    (hbeta : 1 < beta) (hn : Tendsto C.n atTop atTop)
    (d : ℕ → ℕ)
    (hlogical : ∀ m, (C.code m).HasLogical)
    (hd : ∀ m, (C.code m).DistanceAtLeast (d m))
    (hlower : ∃ a : ℝ, 0 < a ∧ ∀ᶠ m in atTop,
      a * (C.n m : ℝ) ^ (1 - 1 / beta) ≤ (d m : ℝ))
    (specified : PresentationFamily C)
    (hcover : UniformCover C.n (presentationGraphs specified) beta) :
    minimumIntrinsicDimension C = (beta : EReal) ∧
      AssouadDim C.n (presentationGraphs specified) = (beta : EReal) := by
  have hall (P : PresentationFamily C) :
      (beta : EReal) ≤ AssouadDim C.n (presentationGraphs P) :=
    all_presentations_dimension_lower hbeta hn d hlogical hd hlower P
  have hspecified :
      AssouadDim C.n (presentationGraphs specified) = (beta : EReal) :=
    le_antisymm (AssouadDim_le_of_cover hcover) (hall specified)
  refine ⟨?_, hspecified⟩
  apply le_antisymm
  · exact (iInf_le (fun P : PresentationFamily C =>
      AssouadDim C.n (presentationGraphs P)) specified).trans
      (AssouadDim_le_of_cover hcover)
  · exact le_iInf hall

end FractionalDimension.MinimumDistanceScale
