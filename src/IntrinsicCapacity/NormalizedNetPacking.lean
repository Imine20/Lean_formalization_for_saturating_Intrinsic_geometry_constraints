import IntrinsicCapacity.NormalizedGraphMetric
import IntrinsicCapacity.FiniteFieldBounds

/-!
# Actual normalized-net overlap from the uniform component cover

This supplies the deterministic tent-field overlap hypothesis directly from
the same uniform component cover used by the no-gate capacity theorem.  The
coarse scale one is included: a nonzero tent must lie in the original connected
component even at that scale.
-/

namespace CSSHilbert.NormalizedGraphMetric

open FractionalDimension.CapacityMetric CSSHilbert.FiniteTentFields
noncomputable section

/-- The strict subunit-ball formula includes the coarse radius one. -/
theorem normalizedDistance_lt_iff {N : ℕ} (G : SimpleGraph (Fin N)) (R : ℝ)
    (hR : 0 < R) (x y : Fin N) (r : ℝ) (hr : r ≤ 1) :
    normalizedDistance G R x y < r ↔ G.Reachable x y ∧ (G.dist x y : ℝ) < R * r := by
  classical
  by_cases hreach : G.Reachable x y
  · simp only [normalizedDistance, hreach, ite_true, true_and]
    rw [min_lt_iff]
    constructor
    · rintro (h | h)
      · have hb := (div_lt_iff₀ hR).mp h
        simpa only [mul_comm] using hb
      · linarith
    · intro h
      left
      apply (div_lt_iff₀ hR).mpr
      simpa only [mul_comm] using h
  · simp [normalizedDistance, hreach, not_lt_of_ge hr]

/-- Pointwise packing for an actual normalized separated net, at every positive
real scale at most one. -/
theorem normalized_net_overlap_of_cover {N : ℕ} (G : SimpleGraph (Fin N))
    (s C : ℝ)
    (hcover : ∀ (q : Fin N) (a b : ℝ), 0 < a → a < b →
      ∃ Y : Finset (Fin N),
        (∀ v, InBall G q v b → ∃ y ∈ Y, InBall G y v a) ∧
        (Y.card : ℝ) ≤ C * (b / a) ^ s)
    (R : ℝ) (hR : 0 < R) (r : ℝ) (hr : 0 < r) (hrone : r ≤ 1)
    (Z : Finset (Fin N))
    (hsep : ∀ v ∈ Z, ∀ w ∈ Z, v ≠ w → r / 2 < normalizedDistance G R v w)
    (x : Fin N) :
    ((Z.filter (fun z => normalizedDistance G R x z < r)).card : ℝ) ≤ C * (8 : ℝ) ^ s := by
  classical
  have hRr : 0 < R * r := mul_pos hR hr
  obtain ⟨Y, hycover, hycard⟩ := hcover x (R * r / 8) (R * r) (by positivity) (by linarith)
  let T := Z.filter (fun z => normalizedDistance G R x z < r)
  have hmap (v : Fin N) (hv : v ∈ T) : ∃ y ∈ Y, InBall G y v (R * r / 8) := by
    apply hycover
    have hvball := (normalizedDistance_lt_iff G R hR x v r hrone).mp (Finset.mem_filter.mp hv).2
    exact ⟨hvball.1, hvball.2.le⟩
  let f (v : Fin N) := if hv : v ∈ T then Classical.choose (hmap v hv) else v
  have hf (v : Fin N) (hv : v ∈ T) : f v ∈ Y ∧ InBall G (f v) v (R * r / 8) := by
    simp only [f, dite_eq_left hv]
    exact Classical.choose_spec (hmap v hv)
  have hcount : T.card ≤ Y.card := by
    apply Finset.card_le_card_of_injOn f (fun v hv => (hf v hv).1)
    intro v hv w hw heq
    by_contra hne
    have hfar := hsep v (Finset.mem_filter.mp hv).1 w (Finset.mem_filter.mp hw).1 hne
    obtain ⟨hvreach, hvbound⟩ := (hf v hv).2
    have hwball := (hf w hw).2
    rw [← heq] at hwball
    obtain ⟨hwreach, hwbound⟩ := hwball
    have hreach : G.Reachable v w := hvreach.symm.trans hwreach
    have htri : (G.dist v w : ℝ) ≤ (G.dist v (f v) : ℝ) + (G.dist (f v) w : ℝ) := by
      exact_mod_cast hvreach.symm.dist_triangle_left w
    rw [SimpleGraph.dist_comm (G := G) (u := v) (v := f v)] at htri
    have hdist : (G.dist v w : ℝ) ≤ R * r / 4 := by linarith
    have hdiv : (G.dist v w : ℝ) / R ≤ r / 4 := by
      apply (div_le_iff₀ hR).mpr
      nlinarith
    have hnorm : normalizedDistance G R v w ≤ r / 4 := by
      simp only [normalizedDistance, hreach, ite_true]
      exact (min_le_left _ _).trans hdiv
    linarith
  calc
    (T.card : ℝ) ≤ (Y.card : ℝ) := by exact_mod_cast hcount
    _ ≤ C * (R * r / (R * r / 8)) ^ s := hycard
    _ = C * (8 : ℝ) ^ s := by
      congr 2
      field_simp

/-- The actual finite tent net satisfies the overlap bound uniformly over the
whole graph family and every retained scale. -/
theorem uniform_chosenNet_overlap {n : ℕ → ℕ}
    {G : (m : ℕ) → SimpleGraph (Fin (n m))} {s : ℝ}
    (hcover : UniformComponentCover n G s) :
    ∃ M : ℝ, 0 < M ∧ ∀ (m : ℕ) (R : ℝ) (hR : 0 < R) (r : ℝ)
      (hr : 0 < r), r ≤ 1 →
      letI := graphMetric (G m) R hR
      ∀ x : Fin (n m),
        ((activeCenters (chosenNet (r / 2) (by positivity)) r x).card : ℝ) ≤ M := by
  classical
  obtain ⟨C, hC, hcoverC⟩ := hcover
  refine ⟨C * (8 : ℝ) ^ s, mul_pos hC (Real.rpow_pos_of_pos (by norm_num) s), ?_⟩
  intro m R hR r hr hrone
  letI := graphMetric (G m) R hR
  intro x
  apply normalized_net_overlap_of_cover (G m) s C (hcoverC m) R hR r hr hrone
  exact chosenNet_separated (r / 2) (by positivity)

end
end CSSHilbert.NormalizedGraphMetric
