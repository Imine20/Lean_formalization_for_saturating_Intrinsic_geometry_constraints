import GenericStabilizer.FiniteRangePerturbationStability

/-! The manuscript's maximum per-site perturbation strength is exactly the
actual finite localNorm at weight zero. Empty systems use the natural zero
supremum; for n>0 the maximum is attained at an actual physical qubit. -/
namespace GenericStabilizer.PerturbationLocalStrength
open CSSHilbert FractionalDimension PauliInteractionNorm
open CoherentPauliLift CoherentPauliLift.LocalSupport CheckGeneration
open CoherentPauliLift.InteractionSupportCounting
open InteractionFiniteNorm InteractionCommutator InteractionWeightedOverlap
open InteractionSWStability InteractionSWInitialRefinement SpectralBandTransfer
open FiniteRangePerturbationStability
open scoped BigOperators Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
variable {n : ℕ} {ι : Type u} [Fintype ι]

theorem normAt_zero_eq_incidence (X : ι → Finset (Fin n))
    (T : ι → Module.End ℂ (Hilbert n)) (q : Fin n) :
    normAt 0 X T q = incidence X (fun i => operatorNorm (T i)) q := by
  simp only [normAt,weightedStrength,incidence,zero_mul,Real.exp_zero,one_mul]

theorem incidence_le_localNorm_zero (X : ι → Finset (Fin n))
    (T : ι → Module.End ℂ (Hilbert n)) (q : Fin n) :
    incidence X (fun i => operatorNorm (T i)) q ≤ localNorm 0 X T := by
  rw [← normAt_zero_eq_incidence]
  exact normAt_le_localNorm 0 X T q

theorem localNorm_zero_le_iff (X : ι → Finset (Fin n))
    (T : ι → Module.End ℂ (Hilbert n)) (η : ℝ) (hη : 0 ≤ η) :
    localNorm 0 X T ≤ η ↔ ∀ q, incidence X (fun i => operatorNorm (T i)) q ≤ η := by
  constructor
  · intro h q
    exact (incidence_le_localNorm_zero X T q).trans h
  · intro h
    apply localNorm_le 0 X T η hη
    intro q
    simpa only [normAt_zero_eq_incidence] using h q

/-- The finite supremum is attained; this is the literal maximum in the
manuscript's definition, rather than merely an available upper bound. -/
theorem exists_site_eq_localNorm_zero (hn : 0 < n) (X : ι → Finset (Fin n))
    (T : ι → Module.End ℂ (Hilbert n)) :
    ∃ q : Fin n, incidence X (fun i => operatorNorm (T i)) q = localNorm 0 X T := by
  let f : Fin n → NNReal := fun q =>
    ⟨normAt 0 X T q,weightedStrength_nonneg 0 X _ (fun i => operatorNorm_nonneg _) q⟩
  have hU : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0,hn⟩,Finset.mem_univ _⟩
  obtain ⟨q,hq,he⟩ := Finset.exists_mem_eq_sup Finset.univ hU f
  have hh := congrArg (fun x : NNReal => (x : ℝ)) he
  change localNorm 0 X T = normAt 0 X T q at hh
  rw [normAt_zero_eq_incidence] at hh
  exact ⟨q,hh.symm⟩

theorem localNorm_zero_isGreatest (hn : 0 < n) (X : ι → Finset (Fin n))
    (T : ι → Module.End ℂ (Hilbert n)) :
    IsGreatest (Set.range (incidence X (fun i => operatorNorm (T i)))) (localNorm 0 X T) := by
  obtain ⟨q,hq⟩ := exists_site_eq_localNorm_zero hn X T
  refine ⟨⟨q,hq⟩,?_⟩
  rintro r ⟨q,rfl⟩
  exact incidence_le_localNorm_zero X T q

/-- The finite-range stability theorem with η instantiated to the actual
maximum local perturbation strength, uniformly for t in [0,1]. -/
theorem exists_stability_at_actual_strength
    (Ag beta Cb : ℝ) (Delta k degree range : ℕ)
    (hAg : 0 < Ag) (hCb : 0 ≤ Cb) (hDelta : 0 < Delta) (hbeta : beta ≤ (k : ℝ)) :
    ∃ η₀ : ℝ, 0 < η₀ ∧
      ∀ (n : ℕ) (C : BinaryStabilizer n) (K : CoherentPauliLift C)
        (G : GeneratingPresentation C) (cutoff : ℝ),
      (((degree+1)*range : ℕ) : ℝ) < cutoff →
      HasQuadraticGeneration G Ag cutoff →
      (∀ j, pauliWeight (G.generator j) ≤ Delta) →
      (∀ R : Finset (Fin n), (R.card : ℝ) < cutoff → C.Correctable R) →
      (∀ q, (Finset.univ.filter (G.graph.Adj q)).card ≤ degree) →
      (∀ (x : Fin n) (r : ℕ), 1 ≤ r →
        ((CliqueBlowupSpheres.ball G.graph x r).card : ℝ) ≤ Cb*(r : ℝ)^beta) →
      ∀ (ι : Type u) [Fintype ι] (X : ι → Finset (Fin n))
        (T : ι → Module.End ℂ (Hilbert n)) (hself : ∀ i, star (T i) = T i),
      (∀ i, OperatorSupported (T i) (X i)) → (∀ i, (X i).card ≤ range) →
      localNorm 0 X T ≤ η₀ →
      tailBound n cutoff (3*refinementFactor degree range*localNorm 0 X T) ≤ 1/8 →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ∃ c : ℝ,
        (Finset.univ.filter (fun i => c-tailBound n cutoff (3*refinementFactor degree range*localNorm 0 X T) ≤
          eigenvalueList (perturbedHamiltonian K G t T) (perturbedHamiltonian_self K G t T hself) i ∧
          eigenvalueList (perturbedHamiltonian K G t T) (perturbedHamiltonian_self K G t T hself) i ≤
            c+tailBound n cutoff (3*refinementFactor degree range*localNorm 0 X T))).card = 2^C.encodedQubits ∧
        (∀ z : ℂ, z ∈ spectrum ℂ (perturbedHamiltonian K G t T) →
          z.im = 0 ∧ ((c-tailBound n cutoff (3*refinementFactor degree range*localNorm 0 X T) ≤ z.re ∧
            z.re ≤ c+tailBound n cutoff (3*refinementFactor degree range*localNorm 0 X T)) ∨
            c+3/4-tailBound n cutoff (3*refinementFactor degree range*localNorm 0 X T) ≤ z.re)) := by
  obtain ⟨η₀,hη₀,hstable⟩ := exists_finite_range_stability_threshold Ag beta Cb Delta k degree range
    hAg hCb hDelta hbeta
  refine ⟨η₀,hη₀,?_⟩
  intro n C K G cutoff hcut hgen hweight hcorr hdegree hballs ι inst X T hself hsupport hX hsmall htail t ht0 ht1
  exact hstable n C K G cutoff hcut hgen hweight hcorr hdegree hballs ι X T hself
    hsupport hX (localNorm 0 X T) (localNorm_nonneg _ _ _) hsmall
    (incidence_le_localNorm_zero X T) htail t ht0 ht1

end
end GenericStabilizer.PerturbationLocalStrength
