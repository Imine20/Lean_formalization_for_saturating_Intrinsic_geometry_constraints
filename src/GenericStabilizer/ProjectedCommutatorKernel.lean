import GenericStabilizer.ProjectedCommutatorShell
import FractionalDimension.CliqueBlowupSpheres

/-! Actual graph ball growth controls the reachable-distance kernel. -/
namespace GenericStabilizer.ProjectedCommutatorShell
open FractionalDimension
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ}

/-- A real growth exponent is rounded upward only in the analytic shell bound;
the underlying graph and its finite metric balls are unchanged. -/
theorem graph_distance_kernel_le (G : SimpleGraph (Fin n)) (beta : ℝ) (k : ℕ)
    (hbeta : beta ≤ (k : ℝ)) (Cb v loss upper : ℝ)
    (hCb : 0 ≤ Cb) (hv : 0 < v) (hloss : 0 < loss) (hupper : loss ≤ upper)
    (hballs : ∀ (x : Fin n) (r : ℕ), 1 ≤ r →
      ((CliqueBlowupSpheres.ball G x r).card : ℝ) ≤ Cb * (r : ℝ) ^ beta)
    (x : Fin n) :
    (∑ y : Fin n, if G.Reachable x y then Real.exp (-loss * v * (G.dist x y : ℝ)) else 0) ≤
      shellBound k Cb v loss upper := by
  let W := Finset.univ.filter (fun y : Fin n => G.Reachable x y)
  have hfiber (r : ℕ) : ((W.filter (fun y => G.dist x y = r)).card : ℝ) ≤
      Cb * ((r : ℝ) + 1) ^ k := by
    have hsub : W.filter (fun y => G.dist x y = r) ⊆ CliqueBlowupSpheres.ball G x (r + 1) := by
      intro y hy
      have he := (Finset.mem_filter.mp hy).2
      apply (CliqueBlowupSpheres.mem_ball G x y (r + 1)).mpr
      omega
    have hcard : ((W.filter (fun y => G.dist x y = r)).card : ℝ) ≤
        ((CliqueBlowupSpheres.ball G x (r + 1)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hp := Real.rpow_le_rpow_of_exponent_le
      (show (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) by exact_mod_cast (Nat.le_add_left 1 r)) hbeta
    have h := hcard.trans ((hballs x (r + 1) (by omega)).trans (mul_le_mul_of_nonneg_left hp hCb))
    simpa only [Real.rpow_natCast, Nat.cast_add, Nat.cast_one] using h
  have h := finite_distance_kernel_le W (G.dist x) k Cb v loss upper hCb hv hloss hupper hfiber
  simpa only [W, Finset.sum_filter] using h

end
end GenericStabilizer.ProjectedCommutatorShell
