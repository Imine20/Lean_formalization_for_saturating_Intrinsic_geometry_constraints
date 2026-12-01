import FractionalDimension.ToricEndpointBallLower
import FractionalDimension.ToricEndpointRank
import FractionalDimension.ToricEndpointParticipation
import FractionalDimension.AhlforsCovering
import FractionalDimension.MinimumDistanceScale

/-!
# The complete two-dimensional toric geometry and intrinsic minimum

All bounds refer to the actual full star/plaquette check graph on the same
physical binary code whose attained minimum and rank were computed earlier.
The real-radius ball constants are uniform in L and in the center.  The
minimum is taken over every connected generating presentation of that code.
-/

namespace FractionalDimension.ToricEndpointAhlfors

open ToricEndpointCode ToricEndpointGeometry ToricEndpointBallCounts
open ToricPeriodicMetric ToricEndpointBallLower ToricEndpointRank
open AhlforsCovering Filter

variable (L : ℕ) [Fact (2 ≤ L)]

/-- At its diameter the connected graph ball is the entire physical qubit set. -/
theorem natBall_diam_eq_univ (q : Fin (2 * L * L)) :
    natBall L q (graph L).diam = Finset.univ := by
  classical
  letI : Nonempty (Fin (2 * L * L)) := ⟨origin L⟩
  have hdiam := (graph L).connected_iff_ediam_ne_top.mp (connected L)
  apply Finset.eq_univ_iff_forall.mpr
  intro v
  exact (mem_natBall L q v _).mpr ((graph L).dist_le_diam hdiam)

/-- Quadratic upper ball growth and total volume force a linear diameter lower bound. -/
theorem sideLength_le_three_diam : L ≤ 3 * (graph L).diam := by
  have hcount := natBall_card_le L (origin L) (graph L).diam
  rw [natBall_diam_eq_univ, Finset.card_univ, Fintype.card_fin] at hcount
  have hside : L ≤ 2 * (graph L).diam + 1 := by nlinarith
  have hL : 2 ≤ L := Fact.out
  omega

theorem diameter_bounds : (L : ℝ) / 3 ≤ ((graph L).diam : ℝ) ∧
    ((graph L).diam : ℝ) ≤ 4 * (L : ℝ) := by
  constructor
  · have h : (L : ℝ) ≤ 3 * ((graph L).diam : ℝ) := by
      exact_mod_cast sideLength_le_three_diam L
    linarith
  · exact_mod_cast diam_le_four_mul L

theorem realBall_eq_natBall_floor (q : Fin (2 * L * L)) (t : ℝ) (ht : 0 ≤ t) :
    realBall (graph L) q t = natBall L q ⌊t⌋₊ := by
  classical
  ext v
  rw [mem_realBall, mem_natBall]
  exact (Nat.le_floor_iff ht).symm

/-- Every real-radius ball with radius at least one has at most 18t² qubits. -/
theorem realBall_card_upper (q : Fin (2 * L * L)) (t : ℝ) (ht : 1 ≤ t) :
    ((realBall (graph L) q t).card : ℝ) ≤ 18 * t ^ 2 := by
  rw [realBall_eq_natBall_floor L q t (by linarith)]
  have hc : ((natBall L q ⌊t⌋₊).card : ℝ) ≤ 2 * (2 * (⌊t⌋₊ : ℝ) + 1) ^ 2 := by
    exact_mod_cast natBall_card_le L q ⌊t⌋₊
  have hfloor := Nat.floor_le (show 0 ≤ t by linarith)
  have hlin : 2 * (⌊t⌋₊ : ℝ) + 1 ≤ 3 * t := by linarith
  have hsq : (2 * (⌊t⌋₊ : ℝ) + 1) ^ 2 ≤ (3 * t) ^ 2 :=
    (sq_le_sq₀ (by positivity) (by positivity)).mpr hlin
  nlinarith

/-- The same uniform lower estimate holds up to the explicit diameter upper bound 4L. -/
theorem realBall_card_lower (q : Fin (2 * L * L)) (t : ℝ)
    (ht : 1 ≤ t) (htL : t ≤ 4 * (L : ℝ)) :
    t ^ 2 / 64 ≤ ((realBall (graph L) q t).card : ℝ) := by
  rw [realBall_eq_natBall_floor L q t (by linarith)]
  have hr : 1 ≤ ⌊t⌋₊ := (Nat.one_le_floor_iff t).mpr ht
  have hfloor := Nat.floor_le (show 0 ≤ t by linarith)
  have hrL : ⌊t⌋₊ ≤ 4 * L := by exact_mod_cast hfloor.trans htL
  have hcount := natBall_card_lower L q ⌊t⌋₊ hr hrL
  have hrR : (1 : ℝ) ≤ (⌊t⌋₊ : ℝ) := by exact_mod_cast hr
  have hlin : t ≤ 2 * (⌊t⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one t]
  have hsq : t ^ 2 ≤ (2 * (⌊t⌋₊ : ℝ)) ^ 2 :=
    (sq_le_sq₀ (by linarith) (by positivity)).mpr hlin
  nlinarith

/-- The literal full check graph is Ahlfors-2 up to its actual diameter. -/
theorem ahlfors_two (q : Fin (2 * L * L)) (t : ℝ)
    (ht : 1 ≤ t) (htD : t ≤ ((graph L).diam : ℝ)) :
    t ^ 2 / 64 ≤ ((realBall (graph L) q t).card : ℝ) ∧
      ((realBall (graph L) q t).card : ℝ) ≤ 18 * t ^ 2 := by
  exact ⟨realBall_card_lower L q t ht (htD.trans (diameter_bounds L).2),
    realBall_card_upper L q t ht⟩

/-- Uniform graph degree follows from the radius-one actual ball bound. -/
theorem neighbor_card_le_eighteen (q : Fin (2 * L * L)) :
    Nat.card {v : Fin (2 * L * L) // (graph L).Adj q v} ≤ 18 := by
  classical
  let f : {v : Fin (2 * L * L) // (graph L).Adj q v} → natBall L q 1 := fun v =>
    ⟨v.val, (mem_natBall L q v.val 1).mpr (by
      simpa using (graph L).dist_le (.cons v.property .nil))⟩
  have hf : Function.Injective f := by
    intro u v h
    apply Subtype.ext
    exact congrArg (fun z : natBall L q 1 => z.val) h
  have hc := Nat.card_le_card_of_injective f hf
  have hball : (natBall L q 1).card ≤ 18 := by
    simpa using natBall_card_le L q 1
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using hc.trans (by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using hball)

/-- The specified connected presentation of every member uses the literal full list. -/
noncomputable def presentationFamily : PresentationFamily family :=
  fun m => admissiblePresentation (sideLength m)

/-- The same family admits a uniform all-real-scale cover of exponent two. -/
theorem uniformCover_two : UniformCover family.n (presentationGraphs presentationFamily) 2 := by
  apply AhlforsCovering.uniformCover_of_ball_counts
    (s := 2) (c := 1 / 64) (C := 18) (by norm_num) (by norm_num) (by norm_num)
    (presentationGraphs_connected presentationFamily) (fun m => 4 * (sideLength m : ℝ))
  · intro m v w
    change ((graph (sideLength m)).dist v w : ℝ) ≤ 4 * (sideLength m : ℝ)
    exact_mod_cast dist_le_four_mul (sideLength m) v w
  · intro m v t ht htL
    change (1 / 64 : ℝ) * t ^ (2 : ℝ) ≤
      ((realBall (graph (sideLength m)) v t).card : ℝ)
    rw [Real.rpow_two]
    have h := realBall_card_lower (sideLength m) v t ht htL
    nlinarith
  · intro m v t ht
    change ((realBall (graph (sideLength m)) v t).card : ℝ) ≤ 18 * t ^ (2 : ℝ)
    rw [Real.rpow_two]
    exact realBall_card_upper (sideLength m) v t ht

/-- A true distance lower scale in block size, valid at every index. -/
theorem family_distance_lower_scale :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ m in atTop,
      a * (family.n m : ℝ) ^ (1 - 1 / (2 : ℝ)) ≤ (sideLength m : ℝ) := by
  refine ⟨1 / 2, by norm_num, Eventually.of_forall (fun m => ?_)⟩
  have hn : (family.n m : ℝ) ≤ (2 * (sideLength m : ℝ)) ^ 2 := by
    change ((2 * sideLength m * sideLength m : ℕ) : ℝ) ≤ _
    push_cast
    nlinarith [sq_nonneg (sideLength m : ℝ)]
  have hsqrt : Real.sqrt (family.n m : ℝ) ≤ 2 * (sideLength m : ℝ) :=
    (Real.sqrt_le_left (by positivity)).mpr hn
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  linarith

/-- Every connected generator presentation, including arbitrary redundant or
mixed checks, has intrinsic covering dimension at least two. -/
theorem all_presentations_dimension_lower (P : PresentationFamily family) :
    (2 : EReal) ≤ AssouadDim family.n (presentationGraphs P) :=
  MinimumDistanceScale.all_presentations_dimension_lower (by norm_num : (1 : ℝ) < 2)
    family_size_tendsto sideLength family_hasLogical
    (fun m => distanceAtLeast (sideLength m)) family_distance_lower_scale P

/-- The endpoint family has minimum intrinsic dimension exactly two, attained
by its actual full star/plaquette presentation. -/
theorem minimum_dimension_eq_and_attained :
    minimumIntrinsicDimension family = (2 : EReal) ∧
      AssouadDim family.n (presentationGraphs presentationFamily) = (2 : EReal) :=
  MinimumDistanceScale.minimum_dimension_eq_and_attained (by norm_num : (1 : ℝ) < 2)
    family_size_tendsto sideLength family_hasLogical
    (fun m => distanceAtLeast (sideLength m)) family_distance_lower_scale
    presentationFamily uniformCover_two

end FractionalDimension.ToricEndpointAhlfors
