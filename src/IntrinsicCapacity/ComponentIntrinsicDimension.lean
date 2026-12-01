import IntrinsicCapacity.CapacityFamilyGeometry

/-!
# The manuscript's componentwise intrinsic dimension

The original connected-family dimension remains appropriate for minimizing
over connected generating presentations.  The capacity theorem also allows
disconnected specified graphs.  Here the admissible exponents use the actual
extended graph metric componentwise, exactly as in the manuscript dimension definition, without
requiring that the infimum be attained.  On connected families this dimension
is proved equal to the original definition.
-/

namespace FractionalDimension.CapacityMetric

noncomputable section

/-- Admissible exponents for all components of all specified graphs, with one
common covering constant for each exponent. -/
def componentCoverExponents (n : ℕ → ℕ)
    (G : (m : ℕ) → SimpleGraph (Fin (n m))) : Set EReal :=
  {d | ∃ s : ℝ, UniformComponentCover n G s ∧ d = (s : EReal)}

/-- The family-uniform componentwise Assouad dimension in the manuscript.
The empty set of admissible exponents has infimum top. -/
def ComponentAssouadDim (n : ℕ → ℕ)
    (G : (m : ℕ) → SimpleGraph (Fin (n m))) : EReal :=
  sInf (componentCoverExponents n G)

/-- A finite admissible exponent bounds the infimum, without claiming that it
attains that infimum. -/
theorem ComponentAssouadDim_le_of_cover {n : ℕ → ℕ}
    {G : (m : ℕ) → SimpleGraph (Fin (n m))} {s : ℝ}
    (h : UniformComponentCover n G s) : ComponentAssouadDim n G ≤ (s : EReal) :=
  sInf_le ⟨s, h, rfl⟩

/-- Finite intrinsic dimension yields some actual uniform exponent; the
endpoint need not be admissible. -/
theorem exists_componentCover_of_ComponentAssouadDim_ne_top {n : ℕ → ℕ}
    {G : (m : ℕ) → SimpleGraph (Fin (n m))}
    (h : ComponentAssouadDim n G ≠ ⊤) : ∃ s : ℝ, UniformComponentCover n G s := by
  by_contra hn
  apply h
  have he : componentCoverExponents n G = ∅ := by
    ext d
    simp only [componentCoverExponents, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨s, hs, _⟩
    exact hn ⟨s, hs⟩
  simp [ComponentAssouadDim, he]

theorem componentAssouadDim_ne_top_iff {n : ℕ → ℕ}
    {G : (m : ℕ) → SimpleGraph (Fin (n m))} :
    ComponentAssouadDim n G ≠ ⊤ ↔ ∃ s : ℝ, UniformComponentCover n G s := by
  constructor
  · exact exists_componentCover_of_ComponentAssouadDim_ne_top
  · rintro ⟨s, hs⟩
    exact ne_of_lt ((ComponentAssouadDim_le_of_cover hs).trans_lt (EReal.coe_lt_top s))

/-- On connected families the componentwise covering witness is a witness for
the original all-scale covering predicate. -/
theorem UniformComponentCover.connectedCover {n : ℕ → ℕ}
    {G : (m : ℕ) → SimpleGraph (Fin (n m))} {s : ℝ}
    (h : UniformComponentCover n G s) (hc : ConnectedFamily n G) : UniformCover n G s := by
  obtain ⟨C, hC, hcover⟩ := h
  refine ⟨hc, C, hC, ?_⟩
  intro m q r R hr hrR
  obtain ⟨Z, hZ, hcard⟩ := hcover m q r R hr hrR
  refine ⟨Z, ?_, hcard⟩
  intro v hv
  obtain ⟨z, hz, hdist⟩ := hZ v ⟨hc m q v, hv⟩
  exact ⟨z, hz, hdist.2⟩

theorem componentCover_iff_uniformCover_of_connected {n : ℕ → ℕ}
    {G : (m : ℕ) → SimpleGraph (Fin (n m))} (hc : ConnectedFamily n G) (s : ℝ) :
    UniformComponentCover n G s ↔ UniformCover n G s :=
  ⟨fun h => h.connectedCover hc, fun h => UniformCover.componentCover h⟩

theorem componentCoverExponents_eq_of_connected {n : ℕ → ℕ}
    {G : (m : ℕ) → SimpleGraph (Fin (n m))} (hc : ConnectedFamily n G) :
    componentCoverExponents n G = coveringExponents n G := by
  ext d
  constructor
  · rintro ⟨s, hs, he⟩
    exact ⟨s, hs.connectedCover hc, he⟩
  · rintro ⟨s, hs, he⟩
    exact ⟨s, UniformCover.componentCover hs, he⟩

/-- No connected-case theorem changes its dimension when used through the
componentwise capacity entry point. -/
theorem ComponentAssouadDim_eq_AssouadDim_of_connected {n : ℕ → ℕ}
    {G : (m : ℕ) → SimpleGraph (Fin (n m))} (hc : ConnectedFamily n G) :
    ComponentAssouadDim n G = AssouadDim n G := by
  unfold ComponentAssouadDim AssouadDim
  rw [componentCoverExponents_eq_of_connected hc]

end
end FractionalDimension.CapacityMetric
