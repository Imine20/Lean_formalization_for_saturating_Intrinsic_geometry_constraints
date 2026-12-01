import QuantumInformation.Applications.Toric.WrappingInvariants
import QuantumInformation.Applications.Toric.DualWrappingInvariants

/-!
# Missing coordinate slices eliminate toric homology

These are consequences of the existing complete wrapping-invariant
isomorphisms. They need no bound on the number of edges in the support.
-/

namespace FractionalDimension.ToricWrappingZero

open QuantumInformation.Stabilizer.Lattice
open scoped ToricChain

variable (L : ℕ) [Fact (0 < L)]

/-- A cycle with both wrapping parities zero is a genuine boundary. -/
theorem boundary_of_wrap_zero (c : C1 L) (hc : c ∈ toricCycles L)
    (hh : hAt L (zeroCoord L) c = 0) (hv : vAt L (zeroCoord L) c = 0) :
    c ∈ toricBoundaries L := by
  have hq : (Submodule.Quotient.mk ⟨c, hc⟩ : toricH1 L) =
      Submodule.Quotient.mk (0 : toricCycles L) := by
    apply phi_injective (L := L)
    rw [phi_liftQ_eq, phi_liftQ_eq]
    change (hAt L (zeroCoord L) c, vAt L (zeroCoord L) c) =
      (hAt L (zeroCoord L) 0, vAt L (zeroCoord L) 0)
    rw [hh, hv]
    simp [hAt, vAt]
  have hq0 : (Submodule.Quotient.mk ⟨c, hc⟩ : toricH1 L) = 0 :=
    hq.trans (Submodule.Quotient.mk_zero _)
  have hm : (⟨c, hc⟩ : toricCycles L) ∈
      Submodule.comap (toricCycles L).subtype (toricBoundaries L) :=
    (Submodule.Quotient.mk_eq_zero _).mp hq0
  exact hm

/-- A dual cycle with both dual wrapping parities zero is a dual boundary. -/
theorem dualBoundary_of_wrap_zero (c : C1 L) (hc : c ∈ toricDualCycles L)
    (hh : hRowAt L (zeroCoord L) c = 0) (hv : vColAt L (zeroCoord L) c = 0) :
    c ∈ toricDualBoundaries L := by
  have hq : (Submodule.Quotient.mk ⟨c, hc⟩ : toricDualH1 L) =
      Submodule.Quotient.mk (0 : toricDualCycles L) := by
    apply phiDual_injective (L := L)
    rw [phiDual_liftQ_eq, phiDual_liftQ_eq]
    change (hRowAt L (zeroCoord L) c, vColAt L (zeroCoord L) c) =
      (hRowAt L (zeroCoord L) 0, vColAt L (zeroCoord L) 0)
    rw [hh, hv]
    simp [hRowAt, vColAt]
  have hq0 : (Submodule.Quotient.mk ⟨c, hc⟩ : toricDualH1 L) = 0 :=
    hq.trans (Submodule.Quotient.mk_zero _)
  have hm : (⟨c, hc⟩ : toricDualCycles L) ∈
      Submodule.comap (toricDualCycles L).subtype (toricDualBoundaries L) :=
    (Submodule.Quotient.mk_eq_zero _).mp hq0
  exact hm

/-- Missing a horizontal column and a vertical row kills primal homology. -/
theorem boundary_of_empty_slices (c : C1 L) (hc : c ∈ toricCycles L)
    (x y : Fin L) (hx : ∀ b, c (.h x b) = 0) (hy : ∀ a, c (.v a y) = 0) :
    c ∈ toricBoundaries L := by
  apply boundary_of_wrap_zero L c hc
  · rw [hAt_independent_on_cycles L ⟨c, hc⟩ (zeroCoord L) x]
    exact Finset.sum_eq_zero (fun b _ => hx b)
  · rw [vAt_independent_on_cycles L ⟨c, hc⟩ (zeroCoord L) y]
    exact Finset.sum_eq_zero (fun a _ => hy a)

/-- Missing a horizontal row and a vertical column kills dual homology. -/
theorem dualBoundary_of_empty_slices (c : C1 L) (hc : c ∈ toricDualCycles L)
    (x y : Fin L) (hy : ∀ a, c (.h a y) = 0) (hx : ∀ b, c (.v x b) = 0) :
    c ∈ toricDualBoundaries L := by
  apply dualBoundary_of_wrap_zero L c hc
  · rw [hRowAt_independent_on_dualCycles L ⟨c, hc⟩ (zeroCoord L) y]
    exact Finset.sum_eq_zero (fun a _ => hy a)
  · rw [vColAt_independent_on_dualCycles L ⟨c, hc⟩ (zeroCoord L) x]
    exact Finset.sum_eq_zero (fun b _ => hx b)

end FractionalDimension.ToricWrappingZero
