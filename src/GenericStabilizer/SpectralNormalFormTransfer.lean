import GenericStabilizer.SmallRemainderSpectralBand
import GenericStabilizer.CheckHamiltonianSWConjugation
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

/-!
# Actual normal-form transfer, including spectral multiplicity

For a literal unit U with U A U⁻¹=cI+B, the original eigenspace at z+c is
linearly equivalent to the eigenspace of B at z. No unitarity or spectral
stability premise is needed for this algebraic transport.
-/
namespace GenericStabilizer.SpectralNormalFormTransfer
open CSSHilbert
open scoped BigOperators Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ}
variable (A B : Module.End ℂ (Hilbert n)) (U : (Module.End ℂ (Hilbert n))ˣ) (c : ℂ)
variable (hform : (U : Module.End ℂ (Hilbert n)) * A * (↑U⁻¹ : Module.End ℂ (Hilbert n)) = c • 1 + B)

include hform in
theorem intertwining : (U : Module.End ℂ (Hilbert n)) * A =
    (c • 1 + B) * (U : Module.End ℂ (Hilbert n)) := by
  rw [← hform]
  simp only [mul_assoc, Units.inv_mul, mul_one]

include hform in
/-- Exact eigenvector transport with the scalar energy origin retained. -/
theorem eigen_eq_iff (z : ℂ) (f : Hilbert n) :
    A f = (z + c) • f ↔ B ((U : Module.End ℂ (Hilbert n)) f) =
      z • ((U : Module.End ℂ (Hilbert n)) f) := by
  have h := LinearMap.congr_fun (intertwining A B U c hform) f
  change (U : Module.End ℂ (Hilbert n)) (A f) =
    c • ((U : Module.End ℂ (Hilbert n)) f) + B ((U : Module.End ℂ (Hilbert n)) f) at h
  constructor
  · intro hf
    rw [hf, map_smul] at h
    calc
      B ((U : Module.End ℂ (Hilbert n)) f) =
          (c • ((U : Module.End ℂ (Hilbert n)) f) + B ((U : Module.End ℂ (Hilbert n)) f)) -
            c • ((U : Module.End ℂ (Hilbert n)) f) := by abel
      _ = (z + c) • ((U : Module.End ℂ (Hilbert n)) f) - c • ((U : Module.End ℂ (Hilbert n)) f) := by rw [← h]
      _ = _ := by module
  · intro hf
    have heq : (U : Module.End ℂ (Hilbert n)) (A f) =
        (U : Module.End ℂ (Hilbert n)) ((z + c) • f) := by
      rw [h, hf, map_smul]
      module
    exact (LinearMap.GeneralLinearGroup.toLinearEquiv U).injective heq

/-- Literal linear equivalence of the physical eigenspaces, including repeated eigenvalues. -/
def eigenspaceEquiv (z : ℂ) :
    Module.End.eigenspace A (z + c) ≃ₗ[ℂ] Module.End.eigenspace B z where
  toFun f := ⟨(U : Module.End ℂ (Hilbert n)) f.val,
    Module.End.mem_eigenspace_iff.mpr ((eigen_eq_iff A B U c hform z f.val).mp
      (Module.End.mem_eigenspace_iff.mp f.property))⟩
  invFun g := ⟨(↑U⁻¹ : Module.End ℂ (Hilbert n)) g.val, by
    apply Module.End.mem_eigenspace_iff.mpr
    apply (eigen_eq_iff A B U c hform z _).mpr
    have hu : (U : Module.End ℂ (Hilbert n)) ((↑U⁻¹ : Module.End ℂ (Hilbert n)) g.val) = g.val := by
      change ((U : Module.End ℂ (Hilbert n)) * (↑U⁻¹ : Module.End ℂ (Hilbert n))) g.val = g.val
      simp
    rw [hu]
    exact Module.End.mem_eigenspace_iff.mp g.property⟩
  left_inv f := by
    apply Subtype.ext
    change ((↑U⁻¹ : Module.End ℂ (Hilbert n)) * (U : Module.End ℂ (Hilbert n))) f.val = f.val
    simp
  right_inv g := by
    apply Subtype.ext
    change ((U : Module.End ℂ (Hilbert n)) * (↑U⁻¹ : Module.End ℂ (Hilbert n))) g.val = g.val
    simp
  map_add' f g := Subtype.ext ((U : Module.End ℂ (Hilbert n)).map_add f.val g.val)
  map_smul' a f := Subtype.ext ((U : Module.End ℂ (Hilbert n)).map_smul a f.val)

include hform in
theorem eigenspace_finrank (z : ℂ) :
    Module.finrank ℂ (Module.End.eigenspace A (z + c)) =
      Module.finrank ℂ (Module.End.eigenspace B z) :=
  (eigenspaceEquiv A B U c hform z).finrank_eq

include hform in
/-- Actual spectrum transport under the same conjugation and energy shift. -/
theorem spectrum_iff (z : ℂ) : z + c ∈ spectrum ℂ A ↔ z ∈ spectrum ℂ B := by
  rw [← spectrum.units_conjugate (u := U), hform]
  change z + c ∈ spectrum ℂ (algebraMap ℂ (Module.End ℂ (Hilbert n)) c + B) ↔ z ∈ spectrum ℂ B
  exact spectrum.add_mem_add_iff

/-- Equality of every finite fiber count preserves every filtered multiplicity count. -/
theorem filter_card_eq_of_fiber_card_eq {α β τ : Type*} [Fintype α] [Fintype β]
    (f : α → τ) (g : β → τ)
    (h : ∀ z, (Finset.univ.filter (fun a => f a = z)).card =
      (Finset.univ.filter (fun b => g b = z)).card) (p : τ → Prop) :
    (Finset.univ.filter (fun a => p (f a))).card = (Finset.univ.filter (fun b => p (g b))).card := by
  let ef : ∀ z, {a // f a = z} ≃ {b // g b = z} := fun z => Fintype.equivOfCardEq (by
    simpa only [Fintype.card_subtype] using h z)
  let e : α ≃ β := Equiv.ofFiberEquiv ef
  apply Finset.card_equiv e
  intro a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have he : g (e a) = f a := Equiv.ofFiberEquiv_map ef a
  rw [he]

end
end GenericStabilizer.SpectralNormalFormTransfer
