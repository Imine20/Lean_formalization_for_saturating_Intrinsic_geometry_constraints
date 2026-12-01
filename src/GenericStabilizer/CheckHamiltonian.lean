import GenericStabilizer.CoherentPauliLiftV2

/-!
# The Hamiltonian of an actual finite stabilizer presentation

The operators below are the literal check penalties (I - S_j) / 2 and their
sum. Repeated, redundant and identity generators remain allowed. The kernel
identification is derived from positivity and the given binary span equality;
it is not included as input data.
-/

namespace GenericStabilizer
open CSSHilbert FractionalDimension
open scoped BigOperators
noncomputable section
variable {n : ℕ} {C : BinaryStabilizer n}

namespace CoherentPauliLift
variable (L : CoherentPauliLift C)

/-- The negative-one eigenspace projector of one actual signed stabilizer. -/
def checkPenalty (s : C.stabilizer) : Module.End ℂ (Hilbert n) :=
  (1 / 2 : ℂ) • (1 - L.op s)

@[simp] theorem checkPenalty_apply (s : C.stabilizer) (f : Hilbert n) :
    checkPenalty L s f = (1 / 2 : ℂ) • (f - L.op s f) := rfl

@[simp] theorem checkPenalty_self (s : C.stabilizer) :
    star (checkPenalty L s) = checkPenalty L s := by
  simp [checkPenalty]

@[simp] theorem checkPenalty_sq (s : C.stabilizer) :
    checkPenalty L s * checkPenalty L s = checkPenalty L s := by
  have h : (1 - L.op s) * (1 - L.op s) =
      (1 - L.op s) + (1 - L.op s) := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, op_mul_self]
    abel
  unfold checkPenalty
  rw [smul_mul_smul, h, smul_add, ← add_smul]
  norm_num

theorem checkPenalty_commute (s t : C.stabilizer) :
    checkPenalty L s * checkPenalty L t =
      checkPenalty L t * checkPenalty L s := by
  simp only [checkPenalty, smul_mul_smul, sub_mul, mul_sub, one_mul, mul_one]
  rw [op_commute L s t]
  congr 1
  abel

@[simp] theorem checkPenalty_mul_projector (s : C.stabilizer) :
    checkPenalty L s * projector L = 0 := by
  simp [checkPenalty, sub_mul, op_mul_projector]

@[simp] theorem projector_mul_checkPenalty (s : C.stabilizer) :
    projector L * checkPenalty L s = 0 := by
  have h := congrArg star (checkPenalty_mul_projector L s)
  simpa only [star_mul, projector_self, checkPenalty_self, star_zero] using h

theorem checkPenalty_apply_eq_zero_iff (s : C.stabilizer) (f : Hilbert n) :
    checkPenalty L s f = 0 ↔ L.op s f = f := by
  rw [checkPenalty_apply]
  constructor
  · intro h
    have hz : f - L.op s f = 0 :=
      (smul_eq_zero.mp h).resolve_left (by norm_num)
    exact (sub_eq_zero.mp hz).symm
  · intro h
    rw [h, sub_self, smul_zero]

/-- The energy of a check is a squared norm, obtained from its adjoint and square. -/
theorem checkPenalty_inner (s : C.stabilizer) (f : Hilbert n) :
    inner ℂ f (checkPenalty L s f) =
      inner ℂ (checkPenalty L s f) (checkPenalty L s f) := by
  have h := LinearMap.adjoint_inner_right (checkPenalty L s) f (checkPenalty L s f)
  change inner ℂ f (star (checkPenalty L s) (checkPenalty L s f)) = _ at h
  rw [checkPenalty_self] at h
  have hs := LinearMap.congr_fun (checkPenalty_sq L s) f
  change checkPenalty L s (checkPenalty L s f) = checkPenalty L s f at hs
  rwa [hs] at h

theorem checkPenalty_energy_nonneg (s : C.stabilizer) (f : Hilbert n) :
    0 ≤ (inner ℂ f (checkPenalty L s f)).re := by
  rw [checkPenalty_inner]
  exact inner_self_nonneg (𝕜 := ℂ) (x := checkPenalty L s f)

/-- The actual signed label of a named generator in a finite presentation. -/
def checkLabel (G : GeneratingPresentation C) (j : Fin G.generatorCount) :
    C.stabilizer := ⟨G.generator j, G.generator_mem j⟩

/-- The literal sum over the listed generators, with multiplicities retained. -/
def checkHamiltonian (G : GeneratingPresentation C) : Module.End ℂ (Hilbert n) :=
  ∑ j : Fin G.generatorCount, checkPenalty L (checkLabel G j)

@[simp] theorem checkHamiltonian_self (G : GeneratingPresentation C) :
    star (checkHamiltonian L G) = checkHamiltonian L G := by
  classical
  simp [checkHamiltonian]

@[simp] theorem checkHamiltonian_mul_projector (G : GeneratingPresentation C) :
    checkHamiltonian L G * projector L = 0 := by
  classical
  simp [checkHamiltonian, Finset.sum_mul]

@[simp] theorem projector_mul_checkHamiltonian (G : GeneratingPresentation C) :
    projector L * checkHamiltonian L G = 0 := by
  have h := congrArg star (checkHamiltonian_mul_projector L G)
  simpa only [star_mul, projector_self, checkHamiltonian_self, star_zero] using h

theorem checkHamiltonian_commute_checkPenalty (G : GeneratingPresentation C)
    (s : C.stabilizer) :
    checkHamiltonian L G * checkPenalty L s =
      checkPenalty L s * checkHamiltonian L G := by
  classical
  simp only [checkHamiltonian, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => checkPenalty_commute L (checkLabel G j) s)

/-- Labels whose actual operators fix a specified vector form a binary submodule. -/
def fixedLabels (f : Hilbert n) : Submodule F2 (Pauli n) where
  carrier := {s | ∃ hs : s ∈ C.stabilizer, L.op ⟨s, hs⟩ f = f}
  zero_mem' := by
    refine ⟨C.stabilizer.zero_mem, ?_⟩
    change L.op 0 f = f
    rw [L.map_zero]
    rfl
  add_mem' := by
    rintro s t ⟨hs, hsf⟩ ⟨ht, htf⟩
    refine ⟨C.stabilizer.add_mem hs ht, ?_⟩
    change L.op ((⟨s, hs⟩ : C.stabilizer) + ⟨t, ht⟩) f = f
    rw [L.map_add, Module.End.mul_apply, htf, hsf]
  smul_mem' := by
    intro c s hs
    fin_cases c
    · change (0 : F2) • s ∈ {s | ∃ hs : s ∈ C.stabilizer, L.op ⟨s, hs⟩ f = f}
      rw [zero_smul]
      refine ⟨C.stabilizer.zero_mem, ?_⟩
      change L.op 0 f = f
      rw [L.map_zero]
      rfl
    · change (1 : F2) • s ∈ {s | ∃ hs : s ∈ C.stabilizer, L.op ⟨s, hs⟩ f = f}
      simpa using hs

/-- Fixing the listed generators is equivalent to fixing the entire stabilizer. -/
theorem mem_codeSpace_iff_checks (G : GeneratingPresentation C) (f : Hilbert n) :
    f ∈ codeSpace L ↔ ∀ j : Fin G.generatorCount, L.op (checkLabel G j) f = f := by
  constructor
  · intro hf j
    exact hf (checkLabel G j)
  · intro hf
    have hspan : C.stabilizer ≤ fixedLabels L f := by
      rw [← G.span_eq]
      apply Submodule.span_le.mpr
      rintro s ⟨j, rfl⟩
      exact ⟨G.generator_mem j, hf j⟩
    intro s
    obtain ⟨hs, hsf⟩ := hspan s.property
    exact hsf

/-- The quadratic form of the Hamiltonian is the sum of the check squared norms. -/
theorem checkHamiltonian_energy (G : GeneratingPresentation C) (f : Hilbert n) :
    (inner ℂ f (checkHamiltonian L G f)).re =
      ∑ j : Fin G.generatorCount,
        (inner ℂ (checkPenalty L (checkLabel G j) f)
          (checkPenalty L (checkLabel G j) f)).re := by
  classical
  simp only [checkHamiltonian, LinearMap.sum_apply, inner_sum, Complex.re_sum,
    checkPenalty_inner]

theorem checkHamiltonian_energy_nonneg (G : GeneratingPresentation C) (f : Hilbert n) :
    0 ≤ (inner ℂ f (checkHamiltonian L G f)).re := by
  rw [checkHamiltonian_energy]
  exact Finset.sum_nonneg (fun j _ => inner_self_nonneg (𝕜 := ℂ) (x := checkPenalty L (checkLabel G j) f))

/-- Zero energy forces every listed positive check to vanish. -/
theorem checkHamiltonian_apply_eq_zero_iff (G : GeneratingPresentation C)
    (f : Hilbert n) :
    checkHamiltonian L G f = 0 ↔
      ∀ j : Fin G.generatorCount, checkPenalty L (checkLabel G j) f = 0 := by
  classical
  constructor
  · intro hf
    have he : (∑ j : Fin G.generatorCount,
        (inner ℂ (checkPenalty L (checkLabel G j) f)
          (checkPenalty L (checkLabel G j) f)).re) = 0 := by
      rw [← checkHamiltonian_energy, hf]
      simp
    have heach := (Finset.sum_eq_zero_iff_of_nonneg
      (fun (j : Fin G.generatorCount) (_ : j ∈ Finset.univ) =>
        (inner_self_nonneg (𝕜 := ℂ) (x := checkPenalty L (checkLabel G j) f) : 0 ≤ (inner ℂ
          (checkPenalty L (checkLabel G j) f)
          (checkPenalty L (checkLabel G j) f)).re))).mp he
    intro j
    exact (re_inner_self_nonpos (𝕜 := ℂ)).mp (le_of_eq (heach j (Finset.mem_univ j)))
  · intro hf
    simp [checkHamiltonian, LinearMap.sum_apply, hf]

/-- The kernel is exactly the physical stabilizer code, for the actual listed checks. -/
theorem checkHamiltonian_ker (G : GeneratingPresentation C) :
    LinearMap.ker (checkHamiltonian L G) = codeSpace L := by
  ext f
  rw [LinearMap.mem_ker, checkHamiltonian_apply_eq_zero_iff, mem_codeSpace_iff_checks]
  exact forall_congr' (fun j => checkPenalty_apply_eq_zero_iff L (checkLabel G j) f)

end CoherentPauliLift
end
end GenericStabilizer
