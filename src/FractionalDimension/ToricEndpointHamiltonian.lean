import FractionalDimension.ToricEndpointLocalCorrectability
import FractionalDimension.ToricQuadraticGeneration
import FractionalDimension.OriginalFiveUnperturbed

/-!
# The same full-list toric Hamiltonian and exact physical check generation

The matrix presentation below copies the original full generator values and
indices definitionally; only its span proof is transported across the proved
code equality. Canonical positive CSS lifts therefore give precisely the
original Hamiltonian, with four ground states, gap at least one, linear-radius
local indistinguishability, and quadratic exact operator generation.
-/

namespace FractionalDimension.ToricEndpointHamiltonian

open ToricEndpointCode ToricEndpointGeometry ToricEndpointMain
open ToricEndpointCSS ToricEndpointRank ToricEndpointLocalCorrectability
open ToricQuadraticGeneration
open GenericStabilizer GenericStabilizer.CoherentPauliLift CSSHilbert
open scoped BigOperators

/-- The original literal full list, now typed by the equal explicit CSS matrix code. -/
noncomputable def matrixPresentation : PresentationFamily matrices.toStabilizerFamily := fun m =>
  { presentation :=
      { generatorCount := (fullPresentation (sideLength m)).generatorCount
        generator := (fullPresentation (sideLength m)).generator
        span_eq := by
          change Submodule.span F2 (Set.range (fullPresentation (sideLength m)).generator) =
            (CSSMatrices.toBinaryStabilizer (ToricEndpointCSS.HX (sideLength m))
              (ToricEndpointCSS.HZ (sideLength m)) (ToricEndpointCSS.orthogonal (sideLength m))).stabilizer
          rw [toBinaryStabilizer_eq_code]
          exact (fullPresentation (sideLength m)).span_eq }
    connected := connected (sideLength m) }

theorem matrixPresentation_graph (m : ℕ) :
    (matrixPresentation m).presentation.graph = graph (sideLength m) := rfl

theorem matrix_hasLogical (m : ℕ) : (matrices.toStabilizerFamily.code m).HasLogical := by
  change (CSSMatrices.toBinaryStabilizer (ToricEndpointCSS.HX (sideLength m))
    (ToricEndpointCSS.HZ (sideLength m)) (ToricEndpointCSS.orthogonal (sideLength m))).HasLogical
  rw [toBinaryStabilizer_eq_code]
  exact hasLogical (sideLength m)

noncomputable def lift (m : ℕ) :
    CoherentPauliLift (n := matrices.n m) (matrices.toStabilizerFamily.code m) :=
  matrixCSS (matrices.HX m) (matrices.HZ m) (matrices.orthogonal m)

noncomputable def hamiltonian (m : ℕ) := checkHamiltonian (lift m) (matrixPresentation m).presentation

/-- Literal operator equality, with every original check occurrence retained. -/
theorem hamiltonian_full_list (m : ℕ) :
    hamiltonian m = ∑ j : Fin (fullPresentation (sideLength m)).generatorCount,
      (1 / 2 : ℂ) • (1 - P ((fullPresentation (sideLength m)).generator j).1
        ((fullPresentation (sideLength m)).generator j).2) := rfl

theorem matrix_encodedQubits (m : ℕ) : (matrices.toStabilizerFamily.code m).encodedQubits = 2 := by
  change (CSSMatrices.toBinaryStabilizer (ToricEndpointCSS.HX (sideLength m))
    (ToricEndpointCSS.HZ (sideLength m)) (ToricEndpointCSS.orthogonal (sideLength m))).encodedQubits = 2
  rw [toBinaryStabilizer_eq_code]
  exact encodedQubits_eq_two (sideLength m)

theorem kernel_eq_code (m : ℕ) : LinearMap.ker (hamiltonian m) = codeSpace (lift m) :=
  checkHamiltonian_ker _ _

theorem kernel_dimension_four (m : ℕ) : Module.finrank ℂ (LinearMap.ker (hamiltonian m)) = 4 := by
  have hd : Module.finrank ℂ (LinearMap.ker (hamiltonian m)) =
      2 ^ (matrices.toStabilizerFamily.code m).encodedQubits :=
    checkHamiltonian_ker_dimension (lift m) (matrixPresentation m).presentation
  rw [matrix_encodedQubits] at hd
  norm_num at hd
  exact hd

theorem spectrum_gap (m : ℕ) (ev : ℂ) (hev : ev ∈ spectrum ℂ (hamiltonian m)) :
    ev = 0 ∨ (ev.im = 0 ∧ 1 ≤ ev.re) := checkHamiltonian_spectrum_gap _ _ hev

theorem matrix_ball_correctable (m : ℕ) (q : Fin (matrices.n m)) (r : ℕ)
    (hr : (r : ℝ) ≤ (1 / 4 : ℝ) * (sideLength m : ℝ)) :
    (matrices.toStabilizerFamily.code m).Correctable
      (LocalizedBound.ball (matrixPresentation m).presentation.graph q r) := by
  change (CSSMatrices.toBinaryStabilizer (ToricEndpointCSS.HX (sideLength m))
    (ToricEndpointCSS.HZ (sideLength m)) (ToricEndpointCSS.orthogonal (sideLength m))).Correctable
    (LocalizedBound.ball (graph (sideLength m)) q r)
  rw [toBinaryStabilizer_eq_code]
  exact linear_radius_correctable (sideLength m) q r (by linarith)

/-- All operators supported in a radius L/4 ball compress to a scalar. -/
theorem local_scalar (m : ℕ) (q : Fin (matrices.n m)) (r : ℕ)
    (hr : (r : ℝ) ≤ (1 / 4 : ℝ) * (sideLength m : ℝ))
    (T : Module.End ℂ (Hilbert (matrices.n m)))
    (hT : OperatorSupported T (LocalizedBound.ball (matrixPresentation m).presentation.graph q r)) :
    ∃ c : ℂ, projector (lift m) * T * projector (lift m) = c • projector (lift m) :=
  checkHamiltonian_local_scalar (lift m) _ (matrix_ball_correctable m q r hr) T hT

/-- The endpoint satisfies the same unperturbed interface as the strict beta>2 construction. -/
theorem unperturbed : OriginalFiveUnperturbed.Unperturbed matrices matrixPresentation 2
    matrix_hasLogical sideLength := by
  constructor
  · intro m
    exact ⟨checkHamiltonian_ker _ _, checkHamiltonian_ker_dimension _ _,
      fun _ hev => checkHamiltonian_spectrum_gap _ _ hev⟩
  · refine ⟨1 / 4, by norm_num, Filter.Eventually.of_forall (fun m => ?_)⟩
    intro q r hr
    exact ⟨matrix_ball_correctable m q r hr, fun T hT => local_scalar m q r hr T hT⟩

private theorem subtype_list_sum {n : ℕ} {C : BinaryStabilizer n} (xs : List C.stabilizer) :
    (xs.sum).val = (xs.map Subtype.val).sum := by
  induction xs with
  | nil => rfl
  | cons s xs ih =>
    simp only [List.sum_cons, List.map_cons, Submodule.coe_add, ih]

/-- Coherent lifts preserve a listed sum as an exact ordered operator product. -/
theorem op_list_sum {n : ℕ} {C : BinaryStabilizer n} (K : CoherentPauliLift C)
    (xs : List C.stabilizer) : K.op xs.sum = (xs.map K.op).prod := by
  induction xs with
  | nil => exact K.map_zero
  | cons s xs ih => simp only [List.sum_cons, K.map_add, List.map_cons, List.prod_cons, ih]

/-- A binary full-list expression transfers with its exact physical phase. -/
theorem op_product_of_check_sum {n : ℕ} {C : BinaryStabilizer n} (K : CoherentPauliLift C)
    (G : GeneratingPresentation C) (S : Finset (Fin G.generatorCount))
    (p : C.stabilizer) (hp : p.val = ∑ j ∈ S, G.generator j) :
    (S.toList.map (fun j => K.op (checkLabel G j))).prod = K.op p := by
  have hsum : (S.toList.map (checkLabel G)).sum = p := by
    apply Subtype.ext
    rw [subtype_list_sum, List.map_map]
    change (S.toList.map G.generator).sum = p.val
    rw [Finset.sum_map_toList]
    exact hp.symm
  have h := op_list_sum K (S.toList.map (checkLabel G))
  rw [hsum, List.map_map] at h
  exact h.symm

/-- Actual canonical positive CSS operators admit a quadratic product of the
original full-list check operators, with length and phase both retained. -/
theorem exists_small_physical_check_product (m : ℕ)
    (p : (matrices.toStabilizerFamily.code m).stabilizer)
    (hsmall : pauliWeight p.val < sideLength m) :
    ∃ js : List (Fin (matrixPresentation m).presentation.generatorCount),
      js.length ≤ 2 * pauliWeight p.val ^ 2 ∧
      (js.map (fun j => (lift m).op (checkLabel (matrixPresentation m).presentation j))).prod =
        (lift m).op p := by
  have hp : p.val ∈ (code (sideLength m)).stabilizer := by
    have hp := p.property
    change p.val ∈ (CSSMatrices.toBinaryStabilizer (ToricEndpointCSS.HX (sideLength m))
      (ToricEndpointCSS.HZ (sideLength m)) (ToricEndpointCSS.orthogonal (sideLength m))).stabilizer at hp
    rwa [toBinaryStabilizer_eq_code] at hp
  obtain ⟨S, hcard, hsum⟩ := exists_small_full_check_set (sideLength m) p.val hp hsmall
  refine ⟨S.toList, ?_, ?_⟩
  · calc
      S.toList.length = S.card := Finset.length_toList S
      _ ≤ 2 * pauliWeight p.val ^ 2 := hcard
  · exact op_product_of_check_sum (lift m) (matrixPresentation m).presentation S p hsum

end FractionalDimension.ToricEndpointHamiltonian
