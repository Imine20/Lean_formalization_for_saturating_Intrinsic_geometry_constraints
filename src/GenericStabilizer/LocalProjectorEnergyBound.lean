import GenericStabilizer.LocalProjectorNorm

/-!
# Actual local-vacuum excitation and relative quadratic-form bounds

The complement of a local-check vacuum is bounded by the sum of the included
check penalties. This is proved on actual Hilbert vectors by an orthogonal
projection decomposition. Operators annihilating the local vacuum on both
sides consequently have a relative quadratic-form bound with their true norm.
-/
namespace GenericStabilizer.LocalProjectorEnergyBound
open CSSHilbert FractionalDimension CoherentPauliLift PauliInteractionNorm
open scoped BigOperators Classical IsMulCommutative
noncomputable section
variable {n : ℕ}

private theorem apply_norm_le (T : Module.End ℂ (Hilbert n)) (f : Hilbert n) :
    ‖T f‖ ≤ operatorNorm T * ‖f‖ :=
  (LinearMap.toContinuousLinearMap T).le_opNorm f

private theorem projection_complement_orthogonal (Q : Module.End ℂ (Hilbert n))
    (hself : star Q = Q) (hsq : Q * Q = Q) (f g : Hilbert n) :
    inner ℂ (Q f) ((1 - Q) g) = 0 := by
  have h := LinearMap.adjoint_inner_right Q f ((1 - Q) g)
  change inner ℂ f (star Q ((1 - Q) g)) = inner ℂ (Q f) ((1 - Q) g) at h
  rw [hself] at h
  rw [← h]
  have hz : Q * (1 - Q) = 0 := by rw [mul_sub, mul_one, hsq, sub_self]
  change inner ℂ f ((Q * (1 - Q)) g) = 0
  rw [hz, LinearMap.zero_apply, inner_zero_right]

private theorem complement_contraction (Q : Module.End ℂ (Hilbert n))
    (hself : star Q = Q) (hsq : Q * Q = Q) (g : Hilbert n) : ‖(1 - Q) g‖ ≤ ‖g‖ := by
  calc
    _ ≤ operatorNorm (1 - Q) * ‖g‖ := apply_norm_le _ _
    _ ≤ 1 * ‖g‖ := mul_le_mul_of_nonneg_right
      (operatorNorm_complement_projection_le Q hself hsq) (norm_nonneg g)
    _ = ‖g‖ := one_mul _

/-- Adding one check costs at most that check's actual violation energy. -/
private theorem insert_complement_bound (Q Pj : Module.End ℂ (Hilbert n))
    (hself : star Q = Q) (hsq : Q * Q = Q) (f : Hilbert n) :
    ‖(1 - (1 - Q) * Pj) f‖ ^ 2 ≤ ‖Q f‖ ^ 2 + ‖(1 - Pj) f‖ ^ 2 := by
  have he : 1 - (1 - Q) * Pj = Q + (1 - Q) * (1 - Pj) := by noncomm_ring
  rw [he, LinearMap.add_apply, Module.End.mul_apply]
  have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
    (projection_complement_orthogonal Q hself hsq f ((1 - Pj) f))
  have h := complement_contraction Q hself hsq ((1 - Pj) f)
  nlinarith [norm_nonneg ((1 - Q) ((1 - Pj) f)), norm_nonneg ((1 - Pj) f)]

variable {C : BinaryStabilizer n} (K : CoherentPauliLift C) (G : GeneratingPresentation C)

/-- The actual local-vacuum complement is controlled by the included check energies. -/
theorem local_complement_norm_sq_le (J : Finset (Fin G.generatorCount)) (f : Hilbert n) :
    ‖(1 - localCheckProjector K G J) f‖ ^ 2 ≤
      ∑ j ∈ J, ‖checkPenalty K (checkLabel G j) f‖ ^ 2 := by
  induction J using Finset.induction_on with
  | empty => simp [localCheckProjector, localCheckProjectorA]
  | @insert j J hj ih =>
    have he : localCheckProjector K G (insert j J) =
        (1 - checkPenalty K (checkLabel G j)) * localCheckProjector K G J := by
      unfold localCheckProjector localCheckProjectorA
      rw [Finset.prod_insert hj]
      rfl
    rw [he, Finset.sum_insert hj]
    exact (insert_complement_bound (checkPenalty K (checkLabel G j))
      (localCheckProjector K G J) (checkPenalty_self K _) (checkPenalty_sq K _) f).trans
        (add_le_add (le_refl _) ih)

/-- If a physical term annihilates the local vacuum on both sides, its
 quadratic form sees only local check excitations. No norm bound is assumed. -/
theorem quadraticForm_bound_of_local_annihilation
    (J : Finset (Fin G.generatorCount)) (D : Module.End ℂ (Hilbert n))
    (hleft : localCheckProjector K G J * D = 0)
    (hright : D * localCheckProjector K G J = 0) (f : Hilbert n) :
    ‖inner ℂ f (D f)‖ ≤ operatorNorm D *
      (∑ j ∈ J, ‖checkPenalty K (checkLabel G j) f‖ ^ 2) := by
  let Q : Module.End ℂ (Hilbert n) := 1 - localCheckProjector K G J
  have hQself : star Q = Q := by simp only [Q, star_sub, star_one, localCheckProjector_self]
  have hQD : Q * D = D := by
    dsimp only [Q]
    rw [sub_mul, one_mul, hleft, sub_zero]
  have hDQ : D * Q = D := by
    dsimp only [Q]
    rw [mul_sub, mul_one, hright, sub_zero]
  have hquad : inner ℂ f (D f) = inner ℂ (Q f) (D (Q f)) := by
    have h := LinearMap.adjoint_inner_right Q f (D (Q f))
    change inner ℂ f (star Q (D (Q f))) = inner ℂ (Q f) (D (Q f)) at h
    rw [hQself] at h
    have he : Q (D (Q f)) = D f := by
      change ((Q * D) * Q) f = D f
      rw [hQD, hDQ]
    rwa [he] at h
  calc
    ‖inner ℂ f (D f)‖ = ‖inner ℂ (Q f) (D (Q f))‖ := congrArg norm hquad
    _ ≤ ‖Q f‖ * ‖D (Q f)‖ := norm_inner_le_norm _ _
    _ ≤ ‖Q f‖ * (operatorNorm D * ‖Q f‖) :=
      mul_le_mul_of_nonneg_left (apply_norm_le D (Q f)) (norm_nonneg _)
    _ = operatorNorm D * ‖Q f‖ ^ 2 := by ring
    _ ≤ operatorNorm D * (∑ j ∈ J, ‖checkPenalty K (checkLabel G j) f‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (local_complement_norm_sq_le K G J f) (operatorNorm_nonneg D)

/-- The right-hand side uses the very same actual check-Hamiltonian energy. -/
theorem checkHamiltonian_energy_eq_sum (f : Hilbert n) :
    (inner ℂ f (checkHamiltonian K G f)).re =
      ∑ j : Fin G.generatorCount, ‖checkPenalty K (checkLabel G j) f‖ ^ 2 := by
  rw [checkHamiltonian, LinearMap.sum_apply, inner_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [checkPenalty_inner, inner_self_eq_norm_sq_to_K]
  calc
    _ = (Complex.ofReal (‖checkPenalty K (checkLabel G j) f‖ ^ 2)).re :=
      congrArg Complex.re (Complex.ofReal_pow ‖checkPenalty K (checkLabel G j) f‖ 2).symm
    _ = _ := Complex.ofReal_re _

end
end GenericStabilizer.LocalProjectorEnergyBound
