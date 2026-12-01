import IntrinsicCapacity.MixedDifferenceIntegration

/-!
# Translation covariance of the literal mixed-difference recursion
-/

namespace CSSHilbert.CompactTentKernel

noncomputable section
variable {E : Type*} [AddCommGroup E]

private theorem cons_sub_vector {q : ℕ} (a : E) (u : Fin q → E) (r : Fin (q + 1) → E) :
    (Fin.cons a u : Fin (q + 1) → E) - r = Fin.cons (a - r 0) (fun i => u i - r i.succ) := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

theorem mixedDifference_translate (q : ℕ) (h r y : Fin q → E) (f : (Fin q → E) → ℝ) :
    mixedDifference q h (fun u => f (u - r)) y = mixedDifference q h f (y - r) := by
  induction q with
  | zero => rfl
  | succ q ih =>
      simp only [mixedDifference]
      let g : (Fin q → E) → ℝ := fun u =>
        f (Fin.cons ((y 0 - r 0) - h 0) u) - f (Fin.cons (y 0 - r 0) u)
      have he : (fun u : Fin q → E =>
          f ((Fin.cons (y 0 - h 0) u : Fin (q + 1) → E) - r) -
            f ((Fin.cons (y 0) u : Fin (q + 1) → E) - r)) =
          (fun u => g (u - (fun i => r i.succ))) := by
        funext u
        rw [cons_sub_vector, cons_sub_vector, sub_right_comm (y 0) (h 0) (r 0)]
        rfl
      rw [he, ih]
      rfl

end
end CSSHilbert.CompactTentKernel
