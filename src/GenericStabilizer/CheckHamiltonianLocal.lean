import GenericStabilizer.CheckHamiltonianGap
import GenericStabilizer.PauliCompressionDistanceV1
import FractionalDimension.ActualLocalizedPhysicalScale
import FractionalDimension.PhysicalMinimum

/-!
# Canonical CSS checks and the unperturbed local ground space

The CSS lift used here is fixed explicitly: its operator at the label (a,b)
is P a b, with coefficient +1. Orthogonality proves its group law. Every
entry of the supplied full presentation is retained in the Hamiltonian.
Existing distance and sphere estimates then imply scalar compression for
all operators on balls of radius proportional to the construction scale.
This module contains no assertion about a perturbed Hamiltonian.
-/

namespace GenericStabilizer
open CSSHilbert FractionalDimension
open FractionalDimension.ActualParameterScales
open scoped BigOperators
noncomputable section
variable {n : ℕ} {C : BinaryStabilizer n}

namespace CoherentPauliLift

/-- The canonical, coefficient-+1 lift of a CSS stabilizer, without a sign choice. -/
def canonicalCSS (CX CZ : Submodule F2 (Bits n)) (horth : CX ≤ perp CZ)
    (hs : C.stabilizer = CX.prod CZ) : CoherentPauliLift C where
  op s := P s.val.1 s.val.2
  map_zero := by
    change P 0 0 = 1
    exact congrArg Units.val (pauliUnit_zero (n := n))
  map_add := by
    intro s t
    have hs' : s.val ∈ CX.prod CZ := hs ▸ s.property
    have ht' : t.val ∈ CX.prod CZ := hs ▸ t.property
    change P (s.val.1 + t.val.1) (s.val.2 + t.val.2) =
      P s.val.1 s.val.2 * P t.val.1 t.val.2
    exact (congrArg Units.val
      (pauliUnit_mul s.val.1 s.val.2 t.val.1 t.val.2 (horth ht'.1 s.val.2 hs'.2))).symm
  phased := by
    intro s
    exact ⟨0, by simp [phase]⟩

@[simp] theorem canonicalCSS_op (CX CZ : Submodule F2 (Bits n))
    (horth : CX ≤ perp CZ) (hs : C.stabilizer = CX.prod CZ) (s : C.stabilizer) :
    (canonicalCSS CX CZ horth hs).op s = P s.val.1 s.val.2 := rfl

/-- The canonical lift fixes precisely the original positive CSS code. -/
theorem canonicalCSS_codeSpace (CX CZ : Submodule F2 (Bits n))
    (horth : CX ≤ perp CZ) (hs : C.stabilizer = CX.prod CZ) :
    codeSpace (canonicalCSS CX CZ horth hs) = cosetCode CX CZ := by
  ext f
  constructor
  · intro hf
    refine ⟨(z_fixed_iff CZ f).mp ?_, ?_⟩
    · intro b hb
      have h := hf ⟨(0, b), by rw [hs]; exact ⟨CX.zero_mem, hb⟩⟩
      change P 0 b f = f at h
      simpa [P] using h
    · intro a ha x
      have h := hf ⟨(a, 0), by rw [hs]; exact ⟨ha, CZ.zero_mem⟩⟩
      have hx : X a f = f := by
        change P a 0 f = f at h
        simpa [P] using h
      exact congrArg (fun g : Hilbert n => g x) hx
  · intro hf s
    have hs' : s.val ∈ CX.prod CZ := hs ▸ s.property
    exact stabilizer_identity CX CZ s.val.1 s.val.2 hs'.1 hs'.2 ⟨f, hf⟩

/-- The same orthogonal projector is used in the old CSS and new check interfaces. -/
theorem canonicalCSS_projector (CX CZ : Submodule F2 (Bits n))
    (horth : CX ≤ perp CZ) (hs : C.stabilizer = CX.prod CZ) :
    projector (canonicalCSS CX CZ horth hs) =
      (cosetCode CX CZ).starProjection.toLinearMap := by
  unfold projector
  exact congrArg (fun K : Submodule ℂ (Hilbert n) => K.starProjection.toLinearMap)
    (canonicalCSS_codeSpace CX CZ horth hs)

/-- Canonical lift for the literal orthogonal matrices of the construction. -/
def matrixCSS {xChecks zChecks : ℕ}
    (HX : Matrix (Fin xChecks) (Fin n) F2)
    (HZ : Matrix (Fin zChecks) (Fin n) F2) (orth : HX * HZ.transpose = 0) :
    CoherentPauliLift (CSSMatrices.toBinaryStabilizer HX HZ orth) :=
  canonicalCSS (CSSDistance.rowSpace HX) (CSSDistance.rowSpace HZ)
    (matrix_orthogonality HX HZ orth)
    (CSSDistance.stabilizer_eq_prod_rowSpaces HX HZ orth)

@[simp] theorem matrixCSS_listed_operator {xChecks zChecks : ℕ}
    (HX : Matrix (Fin xChecks) (Fin n) F2)
    (HZ : Matrix (Fin zChecks) (Fin n) F2) (orth : HX * HZ.transpose = 0)
    (G : GeneratingPresentation (CSSMatrices.toBinaryStabilizer HX HZ orth))
    (j : Fin G.generatorCount) :
    (matrixCSS HX HZ orth).op (checkLabel G j) =
      P (G.generator j).1 (G.generator j).2 := rfl

/-- The full given list generates the fixed canonical physical CSS subgroup. -/
theorem matrixCSS_list_generates {xChecks zChecks : ℕ}
    (HX : Matrix (Fin xChecks) (Fin n) F2)
    (HZ : Matrix (Fin zChecks) (Fin n) F2) (orth : HX * HZ.transpose = 0)
    (G : GeneratingPresentation (CSSMatrices.toBinaryStabilizer HX HZ orth)) :
    Subgroup.closure (Set.range (fun j : Fin G.generatorCount =>
      pauliUnit (G.generator j).1 (G.generator j).2)) =
        actualStabilizer (CSSDistance.rowSpace HX) (CSSDistance.rowSpace HZ)
          (matrix_orthogonality HX HZ orth) :=
  closure_mixed _ _ _ G.generator
    (G.span_eq.trans (CSSDistance.stabilizer_eq_prod_rowSpaces HX HZ orth))

/-- Literal equality with the prescribed sum, retaining all list multiplicities. -/
theorem matrixCSS_checkHamiltonian {xChecks zChecks : ℕ}
    (HX : Matrix (Fin xChecks) (Fin n) F2)
    (HZ : Matrix (Fin zChecks) (Fin n) F2) (orth : HX * HZ.transpose = 0)
    (G : GeneratingPresentation (CSSMatrices.toBinaryStabilizer HX HZ orth)) :
    checkHamiltonian (matrixCSS HX HZ orth) G =
      ∑ j : Fin G.generatorCount,
        (1 / 2 : ℂ) • (1 - P (G.generator j).1 (G.generator j).2) := rfl

/-- The literal Hamiltonian kernel has the expected number of ground states. -/
theorem checkHamiltonian_ker_dimension (L : CoherentPauliLift C)
    (G : GeneratingPresentation C) :
    Module.finrank ℂ (LinearMap.ker (checkHamiltonian L G)) = 2 ^ C.encodedQubits := by
  rw [checkHamiltonian_ker]
  exact physical_dimension_pow L

/-- Binary correctability gives scalar compression on the actual ground-space projector. -/
theorem checkHamiltonian_local_scalar (L : CoherentPauliLift C)
    (R : Finset (Fin n)) (hR : C.Correctable R)
    (T : Module.End ℂ (Hilbert n)) (hT : OperatorSupported T R) :
    ∃ c : ℂ, projector L * T * projector L = c • projector L :=
  (correctable_iff_all_local_sandwich_scalar L R).mp hR T hT

/-- All-operator local indistinguishability from actual sphere bounds. -/
theorem checkHamiltonian_ball_local_scalar (L : CoherentPauliLift C)
    (G : GeneratingPresentation C) (hconn : G.graph.Connected)
    (d R : ℕ) (hd : C.DistanceAtLeast d) (hd1 : 1 < d)
    (Cs a : ℝ) (hCs : 0 ≤ Cs) (ha : 0 ≤ a)
    (hupper : ∀ q s, 1 ≤ s → s ≤ R →
      ((LocalizedBound.sphere G.graph q s).card : ℝ) ≤ Cs * (s : ℝ) ^ a)
    (hsmall : Cs * (R : ℝ) ^ a < (d : ℝ)) :
    ∀ q r, r ≤ R → ∀ T : Module.End ℂ (Hilbert n),
      OperatorSupported T (LocalizedBound.ball G.graph q r) →
        ∃ c : ℂ, projector L * T * projector L = c • projector L := by
  intro q r hr T hT
  exact checkHamiltonian_local_scalar L _
    (LocalizedBound.correctable_ball_of_sphere_power_bound G hconn d R hd hd1
      Cs a hCs ha hupper hsmall q r hr) T hT

/-- Extract the correctable balls implicit in the already proved physical-scale application. -/
theorem localizedApplication_correctable_balls {F : StabilizerFamily}
    (G : PresentationFamily F) {beta : ℝ} (hbeta : 1 < beta)
    (hlog : ∀ m, (F.code m).HasLogical) (scale : ℕ → ℕ)
    (hlocal : ActualLocalizedPhysicalScale.LocalizedApplication F G beta hlog scale) :
    ∃ eta A B : ℝ, 0 < eta ∧ 0 < A ∧ 0 < B ∧
      ∀ᶠ m in Filter.atTop,
        A * (scale m : ℝ) ≤ (⌊eta * (distance F hlog m : ℝ) ^ (1 / (beta - 1))⌋₊ : ℝ) ∧
        (⌊eta * (distance F hlog m : ℝ) ^ (1 / (beta - 1))⌋₊ : ℝ) ≤ B * (scale m : ℝ) ∧
        ∀ q r, r ≤ ⌊eta * (distance F hlog m : ℝ) ^ (1 / (beta - 1))⌋₊ →
          (F.code m).Correctable (LocalizedBound.ball (G m).presentation.graph q r) := by
  rcases hlocal with
    ⟨cs, Cs, Cd, eta, A, B, hcs, hCs, hCd, heta, hA, hB, hd, hshell, heup, hesmall, hrest⟩
  refine ⟨eta, A, B, heta, hA, hB, ?_⟩
  dsimp only at hrest
  filter_upwards [hrest] with m hm
  refine ⟨hm.2.2.1, hm.2.2.2.1, ?_⟩
  let R : ℕ := ⌊eta * (distance F hlog m : ℝ) ^ (1 / (beta - 1))⌋₊
  have hdpos : 0 < (distance F hlog m : ℝ) := by
    exact_mod_cast (show 0 < distance F hlog m by omega)
  have hsmall : Cs * ((2 * R : ℕ) : ℝ) ^ (beta - 1) < (distance F hlog m : ℝ) := by
    have hh := LocalizedBound.floor_scale_sphere_small eta (distance F hlog m : ℝ)
      (beta - 1) Cs heta.le hdpos (by linarith) hCs.le hesmall
    change Cs * ((2 * R : ℕ) : ℝ) ^ (beta - 1) < (distance F hlog m : ℝ)
    push_cast
    change Cs * (2 * (R : ℝ)) ^ (beta - 1) ≤ (distance F hlog m : ℝ) / 2 at hh
    linarith
  have hballs := LocalizedBound.correctable_ball_of_sphere_power_bound
    (G m).presentation (G m).connected (distance F hlog m) (2 * R)
    ((F.code m).ordinaryDistance_certified (hlog m)) hm.1 Cs (beta - 1)
    hCs.le (by linarith) (by
      intro q s hs hsR
      exact (hshell m q s hs (by
        have hrange : 6 * R ≤ scale m / 4 := hm.2.2.2.2.1
        omega)).2) hsmall
  intro q r hr
  exact hballs q r (by change r ≤ R at hr; omega)

/-- Same matrix family and same entire presentation: dimension, gap and local indistinguishability.
The lift is canonical and its literal check list is identified above. -/
theorem matrixFamily_unperturbed_local (M : CSSMatrixFamily)
    (G : PresentationFamily M.toStabilizerFamily) {beta : ℝ} (hbeta : 1 < beta)
    (hlog : ∀ m, (M.toStabilizerFamily.code m).HasLogical) (scale : ℕ → ℕ)
    (hlocal : ActualLocalizedPhysicalScale.LocalizedApplication
      M.toStabilizerFamily G beta hlog scale) :
    (∀ m,
      let L := matrixCSS (M.HX m) (M.HZ m) (M.orthogonal m)
      star (checkHamiltonian L (G m).presentation) = checkHamiltonian L (G m).presentation ∧
      Module.finrank ℂ (LinearMap.ker (checkHamiltonian L (G m).presentation)) =
        2 ^ (M.toStabilizerFamily.code m).encodedQubits ∧
      ∀ ev : ℂ, ev ∈ spectrum ℂ (checkHamiltonian L (G m).presentation) →
        ev = 0 ∨ (ev.im = 0 ∧ 1 ≤ ev.re)) ∧
    ∃ eta A B : ℝ, 0 < eta ∧ 0 < A ∧ 0 < B ∧
      ∀ᶠ m in Filter.atTop,
        A * (scale m : ℝ) ≤
          (⌊eta * (distance M.toStabilizerFamily hlog m : ℝ) ^ (1 / (beta - 1))⌋₊ : ℝ) ∧
        (⌊eta * (distance M.toStabilizerFamily hlog m : ℝ) ^ (1 / (beta - 1))⌋₊ : ℝ) ≤
          B * (scale m : ℝ) ∧
        ∀ q r, r ≤ ⌊eta * (distance M.toStabilizerFamily hlog m : ℝ) ^ (1 / (beta - 1))⌋₊ →
          ∀ T : Module.End ℂ (Hilbert (M.n m)),
            OperatorSupported T (LocalizedBound.ball (G m).presentation.graph q r) →
              let L := matrixCSS (M.HX m) (M.HZ m) (M.orthogonal m)
              ∃ c : ℂ, projector L * T * projector L = c • projector L := by
  constructor
  · intro m
    dsimp only
    exact ⟨checkHamiltonian_self _ _, checkHamiltonian_ker_dimension _ _,
      fun _ hev => checkHamiltonian_spectrum_gap _ _ hev⟩
  · obtain ⟨eta, A, B, heta, hA, hB, hballs⟩ :=
      localizedApplication_correctable_balls G hbeta hlog scale hlocal
    refine ⟨eta, A, B, heta, hA, hB, ?_⟩
    filter_upwards [hballs] with m hm
    refine ⟨hm.1, hm.2.1, ?_⟩
    intro q r hr T hT
    exact checkHamiltonian_local_scalar _ _ (hm.2.2 q r hr) T hT

end CoherentPauliLift
end
end GenericStabilizer
