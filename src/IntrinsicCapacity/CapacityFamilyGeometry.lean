import IntrinsicCapacity.CapacityNoGate
import IntrinsicCapacity.GateCapacityPower

/-! The finite intrinsic dimension hypothesis supplies the actual uniform
component cover. The block-size root is an exact real power, including n=1. -/

namespace FractionalDimension.CapacityMetric
noncomputable section

theorem UniformCover.componentCover {n : ℕ → ℕ}
    {G : (m : ℕ) → SimpleGraph (Fin (n m))} {s : ℝ}
    (h : UniformCover n G s) : UniformComponentCover n G s := by
  obtain ⟨hc, C, hC, hcover⟩ := h
  refine ⟨C, hC, ?_⟩
  intro m q r R hr hrR
  obtain ⟨Z, hZ, hcard⟩ := hcover m q r R hr hrR
  refine ⟨Z, ?_, hcard⟩
  intro v hv
  obtain ⟨z, hz, hdist⟩ := hZ v hv.2
  exact ⟨z, hz, (hc m).preconnected z v, hdist⟩

theorem exists_cover_of_AssouadDim_ne_top {n : ℕ → ℕ}
    {G : (m : ℕ) → SimpleGraph (Fin (n m))}
    (h : AssouadDim n G ≠ ⊤) :
    ∃ s : ℝ, UniformCover n G s := by
  by_contra hn
  apply h
  have he : coveringExponents n G = ∅ := by
    ext d
    simp only [coveringExponents, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨s, hs, he⟩
    exact hn ⟨s, hs⟩
  simp [AssouadDim, he]

theorem exists_componentCover_of_AssouadDim_ne_top {n : ℕ → ℕ}
    {G : (m : ℕ) → SimpleGraph (Fin (n m))}
    (h : AssouadDim n G ≠ ⊤) :
    ∃ s : ℝ, UniformComponentCover n G s := by
  obtain ⟨s, hs⟩ := exists_cover_of_AssouadDim_ne_top h
  exact ⟨s, UniformCover.componentCover hs⟩

theorem qubit_count_pos {n : ℕ} (C : BinaryStabilizer n) (h : C.HasLogical) : 0 < n :=
  lt_of_lt_of_le (C.ordinaryDistance_pos h) (C.ordinaryDistance_le_qubits h)

/-- The radius normalization used by the actual random map. -/
theorem block_root_scale {n : ℕ} (hn : 0 < n) {β : ℝ} (hβ : 0 < β) :
    1 ≤ (n : ℝ) ^ (1 / β) ∧
    (n : ℝ) = ((n : ℝ) ^ (1 / β)) ^ β := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  constructor
  · exact Real.one_le_rpow hn1 (by positivity)
  · rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ n)]
    have he : (1 / β) * β = 1 := by field_simp
    rw [he, Real.rpow_one]

end
end FractionalDimension.CapacityMetric
