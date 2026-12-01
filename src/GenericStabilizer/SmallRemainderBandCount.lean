import GenericStabilizer.SmallRemainderEnergy

/-!
# Exact finite low-band multiplicity by actual spectral subspace comparison

Projection onto the original zero space injects every spectral subspace below
γ-ε. Conversely, low spectral coordinates inject the original zero space.
The two dimension bounds give exact multiplicity and exclude every spectral
value in the interval (ε,γ-ε), without assuming a perturbation theorem.
-/
namespace GenericStabilizer.SmallRemainderBandCount
open CSSHilbert PauliInteractionNorm SpectralCoordinateBounds SmallRemainderEnergy
open scoped BigOperators Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} {ι : Type*} [Fintype ι]
variable (H Pj E : Module.End ℂ (Hilbert n)) (γ ε : ℝ)
variable (hE : operatorNorm E ≤ ε)
variable (hcoercive : ∀ f, γ * ‖(1 - Pj) f‖ ^ 2 ≤ (inner ℂ f (H f)).re)
variable (b : OrthonormalBasis ι ℂ (Hilbert n)) (hsym : (H + E).IsSymmetric)
variable (e : ι → ℝ) (he : ∀ i, (H + E) (b i) = (e i : ℂ) • b i)

include hE hcoercive hsym he in
/-- Every spectral subspace strictly below γ-ε injects into the original zero space. -/
theorem band_card_le (J : Finset ι) (t : ℝ) (ht : t < γ - ε)
    (hJ : ∀ i ∈ J, e i ≤ t) : J.card ≤ Module.finrank ℂ (LinearMap.range Pj) := by
  let F : bandSpace b J →ₗ[ℂ] LinearMap.range Pj :=
    Pj.rangeRestrict.comp (bandSpace b J).subtype
  have hinj : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro f hf
    have hPf : Pj f.val = 0 := congrArg Subtype.val hf
    apply Subtype.ext
    by_contra hne
    have hlow := total_energy_lower_of_Pzero H Pj E γ ε hE hcoercive f.val hPf
    have hu := bandSpace_energy_le b (H + E) hsym e he J t hJ f.property
    have hpos : 0 < (γ - ε - t) * ‖f.val‖ ^ 2 :=
      mul_pos (sub_pos.mpr ht) (sq_pos_of_pos (norm_pos_iff.mpr hne))
    nlinarith
  have hd := LinearMap.finrank_le_finrank_of_injective hinj
  simpa only [bandSpace_finrank] using hd

/-- The literal low spectral indices, each repeated according to the orthonormal eigenbasis. -/
def lowIndices (e : ι → ℝ) (ε : ℝ) : Finset ι := Finset.univ.filter (fun i => e i ≤ ε)

@[simp] theorem mem_lowIndices (i : ι) : i ∈ lowIndices e ε ↔ e i ≤ ε := by
  simp [lowIndices]

include hE hsym he in
/-- Low spectral coordinates inject the actual original zero space, giving the reverse rank bound. -/
theorem rank_le_low_card (hHP : H * Pj = 0) :
    Module.finrank ℂ (LinearMap.range Pj) ≤ (lowIndices e ε).card := by
  let J := lowIndices e ε
  let F : LinearMap.range Pj →ₗ[ℂ] (J → ℂ) :=
    LinearMap.pi (fun i : J => (innerSL ℂ (b i.val)).toLinearMap.comp (LinearMap.range Pj).subtype)
  have hinj : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro f hf
    apply Subtype.ext
    by_contra hne
    have hs : ∀ i, inner ℂ (b i) f.val ≠ 0 → ε < e i := by
      intro i hi
      by_contra hnot
      have himem : i ∈ J := (mem_lowIndices ε e i).mpr (le_of_not_gt hnot)
      have hz := congrFun hf ⟨i, himem⟩
      change inner ℂ (b i) f.val = 0 at hz
      exact hi hz
    have hl := energy_gt_of_coordinate_support b (H + E) hsym e he ε f.val hne hs
    have hu := total_energy_upper_on_range H Pj E ε hE hHP f.val f.property
    exact (not_lt_of_ge hu) hl
  have hd := LinearMap.finrank_le_finrank_of_injective hinj
  simpa only [Module.finrank_pi, Fintype.card_coe, J] using hd

include hE hcoercive hsym he in
/-- The low band has exactly the original ground-space dimension. -/
theorem low_card_eq_rank (hHP : H * Pj = 0) (hsep : ε < γ - ε) :
    (lowIndices e ε).card = Module.finrank ℂ (LinearMap.range Pj) := by
  apply le_antisymm
  · exact band_card_le H Pj E γ ε hE hcoercive b hsym e he (lowIndices e ε) ε hsep
      (fun i hi => (mem_lowIndices ε e i).mp hi)
  · exact rank_le_low_card H Pj E ε hE b hsym e he hHP

include hE hcoercive hsym he in
/-- No further eigenvalue can lie between ε and γ-ε: inserting it would exceed the rank. -/
theorem eigenvalue_dichotomy (hHP : H * Pj = 0) (hsep : ε < γ - ε) (i : ι) :
    e i ≤ ε ∨ γ - ε ≤ e i := by
  by_cases hi : e i ≤ ε
  · exact Or.inl hi
  right
  by_contra hnot
  have hilt : e i < γ - ε := lt_of_not_ge hnot
  have hni : i ∉ lowIndices e ε := fun h => hi ((mem_lowIndices ε e i).mp h)
  have hJ : ∀ j ∈ insert i (lowIndices e ε), e j ≤ e i := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact le_rfl
    · exact ((mem_lowIndices ε e j).mp hj).trans (le_of_not_ge hi)
  have hc := band_card_le H Pj E γ ε hE hcoercive b hsym e he
    (insert i (lowIndices e ε)) (e i) hilt hJ
  rw [Finset.card_insert_of_notMem hni, low_card_eq_rank H Pj E γ ε hE hcoercive b hsym e he hHP hsep] at hc
  omega

include hE hcoercive hsym he in
/-- The closed interval [-ε,ε] has exactly the original rank, counting all multiplicities. -/
theorem interval_card_eq_rank (hγ : 0 ≤ γ) (hHP : H * Pj = 0) (hsep : ε < γ - ε) :
    (Finset.univ.filter (fun i => -ε ≤ e i ∧ e i ≤ ε)).card = Module.finrank ℂ (LinearMap.range Pj) := by
  have hlo (i : ι) : -ε ≤ e i := eigenvalue_lower H Pj E γ ε hγ hE hcoercive
    (e i) (b i) (by exact b.orthonormal.ne_zero i) (he i)
  have hset : Finset.univ.filter (fun i => -ε ≤ e i ∧ e i ≤ ε) = lowIndices e ε := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_lowIndices]
    constructor
    · exact And.right
    · intro h
      exact ⟨hlo i, h⟩
  rw [hset]
  exact low_card_eq_rank H Pj E γ ε hE hcoercive b hsym e he hHP hsep

end
end GenericStabilizer.SmallRemainderBandCount
