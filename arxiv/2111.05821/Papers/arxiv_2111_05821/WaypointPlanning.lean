module

public import PaperLib.Analysis.ODE.HurwitzISS
public import PaperLib.Optimization.Combinatorial.ShortestPath
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2111_05821.CollectiveDynamics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Convex.Segment
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Optimal Waypoint Path Planning and Hurwitz Error Decay

Formalization of the graph search, linear time allocation, quintic blending, variation-of-constants
integral, and `O(T_j^{-4})` Hurwitz error decay of Section 5 (`Path Planning`) of Hamid Emadi,
Harshvardhan Uppaluru, Hashem Ashrafiuon, and Hossein Rastgoftar, *Collision-Free Continuum
Deformation Coordination of a Multi-Quadcopter System Using Cooperative Localization*
(`arXiv:2111.05821`, 2021-11-10). Safe travel-time thresholds, small-`T` tracking-safety violation,
hover-margin rotor safety, and `Optimization.bisectionIter` convergence live in
`Papers.arxiv_2111_05821.WaypointSafety`.

1. **Shortest-path waypoint graphs & linear time allocation**: `euclideanArcCost`,
   `isConservativeWeight_euclideanArcCost`, `exists_shortest_waypoint_walk`, `segmentLength`,
   `totalPathLength`, `linearSegmentTime`, `sum_linearSegmentTime_eq`, and convex obstacle
   avoidance (`quinticSegmentTraj_mem_segment`, `piecewiseQuinticTraj_mem_iUnion_segment`).
2. **Quintic time-blend polynomial & leader trajectories**: `quinticUnit`, `quinticBlend`,
   `quinticBlendVel`, `quinticBlendAccel`, `quinticBlendJerk`, `quinticBlendSnap`, boundary value
   and derivative vanishing laws, degree-`≤ 5` uniqueness (`eq_quinticUnit_of_boundary_conds`),
   `abs_quinticBlendSnap_le`, `quinticSegmentTraj`, `quinticSegmentSnap`,
   `norm_quinticSegmentSnap_le`, `homogeneousDeform_quinticSegmentTraj_eq`, and
   `piecewiseQuinticTraj`.
3. **Repaired variation-of-constants integral (Eq. 23)**: `toEuclideanCLM_exp_smul`,
   `collectiveError_eq_variationOfConstants`, `collectiveError_eq_variationOfConstants_zero_init`,
   and the compatibility link to Erratum 2 (`erratum_errorDynamics_HT_dim_and_sign`).
4. **Hurwitz `O(T_j^{-4})` tracking error decay**: `agentPosError_norm_le_errorJet_norm`,
   `exists_iss_bound_collectiveSysA`, `continuous_toLp_errorForcing_quintic`, and
   `exists_trackingError_decay_quintic`.

## Main declarations

- `Papers.arxiv_2111_05821.euclideanArcCost`,
  `Papers.arxiv_2111_05821.isConservativeWeight_euclideanArcCost`,
  `Papers.arxiv_2111_05821.exists_shortest_waypoint_walk`,
  `Papers.arxiv_2111_05821.segmentLength`,
  `Papers.arxiv_2111_05821.totalPathLength`, `Papers.arxiv_2111_05821.linearSegmentTime`,
  `Papers.arxiv_2111_05821.sum_linearSegmentTime_eq`,
  `Papers.arxiv_2111_05821.linearSegmentTime_pos`,
  `Papers.arxiv_2111_05821.tendsto_linearSegmentTime_atTop`
- `Papers.arxiv_2111_05821.quinticUnit`, `Papers.arxiv_2111_05821.quinticBlend`,
  `Papers.arxiv_2111_05821.quinticBlendVel`, `Papers.arxiv_2111_05821.quinticBlendAccel`,
  `Papers.arxiv_2111_05821.quinticBlendJerk`, `Papers.arxiv_2111_05821.quinticBlendSnap`,
  `Papers.arxiv_2111_05821.eq_quinticUnit_of_boundary_conds`,
  `Papers.arxiv_2111_05821.abs_quinticBlendSnap_le`,
  `Papers.arxiv_2111_05821.quinticSegmentTraj`, `Papers.arxiv_2111_05821.quinticSegmentSnap`,
  `Papers.arxiv_2111_05821.norm_quinticSegmentSnap_le`,
  `Papers.arxiv_2111_05821.quinticSegmentTraj_mem_segment`,
  `Papers.arxiv_2111_05821.piecewiseQuinticTraj`
- `Papers.arxiv_2111_05821.toEuclideanCLM_exp_smul`,
  `Papers.arxiv_2111_05821.collectiveError_eq_variationOfConstants`,
  `Papers.arxiv_2111_05821.collectiveError_eq_variationOfConstants_zero_init`
- `Papers.arxiv_2111_05821.agentPosError_norm_le_errorJet_norm`,
  `Papers.arxiv_2111_05821.exists_iss_bound_collectiveSysA`,
  `Papers.arxiv_2111_05821.continuous_toLp_errorForcing_quintic`,
  `Papers.arxiv_2111_05821.exists_trackingError_decay_quintic`

## Source correspondence

- `mainECC.tex`, Section 5 (Path Planning,
  lines 377–397): `exists_shortest_waypoint_walk`, `linearSegmentTime`, `quinticBlend`,
  `quinticSegmentTraj`, `collectiveError_eq_variationOfConstants_zero_init`
  (network error variation of constants, lines 383–396), and `exists_trackingError_decay_quintic`.

## Formalization Notes

- **Erratum 2 propagation (`mainECC.tex:394`)**: Equation carries
  forward `+ (I₃ ⊗ Hᵀ)` from Eq. (15) (`mainECC.tex:347`); by
  `erratum_errorDynamics_HT_dim_and_sign`, the dimension- and sign-consistent integrand uses
  `- errorForcingVec W₀ (S₄ η)` (with `- (I₃ ⊗ H)`). Eq. (23) also suppresses the homogeneous
  initial-error term `exp ((t - t₀) • A_SYS) *ᵥ E_jet t₀`, which vanishes when `E_jet t₀ = 0`.
-/

public section

open Filter MeasureTheory NormedSpace Polynomial Set Topology
open scoped Kronecker Matrix

namespace Papers.arxiv_2111_05821

section WaypointGraphAndAllocation

/-- Nonnegative Euclidean step cost between embedded node positions on a `Quiver V`. -/
noncomputable def euclideanArcCost {V : Type*} [Quiver V]
    (pos : V → EuclideanSpace ℝ (Fin 3)) {u v : V} (_ : u ⟶ v) : ℝ :=
  dist (pos u) (pos v)

lemma euclideanArcCost_def {V : Type*} [Quiver V] (pos : V → EuclideanSpace ℝ (Fin 3))
    {u v : V} (e : u ⟶ v) : euclideanArcCost pos e = dist (pos u) (pos v) := by rfl

@[simp, grind =] theorem euclideanArcCost_apply {V : Type*} [Quiver V]
    (pos : V → EuclideanSpace ℝ (Fin 3)) {u v : V} (e : u ⟶ v) :
    euclideanArcCost pos e = dist (pos u) (pos v) := by rfl

/-- Zero potential is feasible for `euclideanArcCost pos`. -/
theorem isFeasiblePotential_zero_euclideanArcCost {V : Type*} [Quiver V]
    (pos : V → EuclideanSpace ℝ (Fin 3)) :
    Quiver.IsFeasiblePotential (euclideanArcCost pos) (0 : V → ℝ) := fun _ _ _ ↦ by
  simp [dist_nonneg]

/-- Euclidean arc weights are conservative (no negative-weight cycles). -/
theorem isConservativeWeight_euclideanArcCost {V : Type*} [Quiver V]
    (pos : V → EuclideanSpace ℝ (Fin 3)) :
    Quiver.IsConservativeWeight (euclideanArcCost pos) :=
  (isFeasiblePotential_zero_euclideanArcCost pos).isConservativeWeight

/-- On a finite waypoint quiver, any reachable target admits a simple walk minimizing total
Euclidean travel distance and attaining `Quiver.shortestPathDist`. -/
theorem exists_shortest_waypoint_walk {V : Type*} [Quiver V] [Fintype V]
    [∀ u v : V, Finite (u ⟶ v)] (pos : V → EuclideanSpace ℝ (Fin 3)) {s t : V}
    (hreach : Nonempty (Quiver.Path s t)) :
    ∃ p : Quiver.Path s t,
      p.vertices.Nodup ∧ p.length < Fintype.card V ∧
        (∀ q : Quiver.Path s t,
          p.addWeight (euclideanArcCost pos) ≤ q.addWeight (euclideanArcCost pos)) ∧
        ((p.addWeight (euclideanArcCost pos) : ℝ) : WithTop ℝ) =
          Quiver.shortestPathDist (euclideanArcCost pos) s t := by
  let _ := fun u v : V ↦ Fintype.ofFinite (u ⟶ v)
  obtain ⟨p, -, hnd, hlt, -, -, hmin, -, -, hsp⟩ :=
    (isConservativeWeight_euclideanArcCost pos).exists_path_isFeasiblePotential_eq hreach
  exact ⟨p, hnd, hlt, hmin, hsp⟩

/-- Euclidean length of segment `j` between waypoints `Γ j.castSucc` and `Γ j.succ`. -/
noncomputable def segmentLength {n : ℕ} (Γ : Fin (n + 1) → EuclideanSpace ℝ (Fin 3))
    (j : Fin n) : ℝ :=
  dist (Γ j.castSucc) (Γ j.succ)

lemma segmentLength_def {n : ℕ} (Γ : Fin (n + 1) → EuclideanSpace ℝ (Fin 3)) (j : Fin n) :
    segmentLength Γ j = dist (Γ j.castSucc) (Γ j.succ) := by rfl

@[simp, grind =] theorem segmentLength_apply {n : ℕ}
    (Γ : Fin (n + 1) → EuclideanSpace ℝ (Fin 3)) (j : Fin n) :
    segmentLength Γ j = dist (Γ j.castSucc) (Γ j.succ) := by rfl

/-- Total Euclidean length of the waypoint sequence `Γ`. -/
noncomputable def totalPathLength {n : ℕ} (Γ : Fin (n + 1) → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ j : Fin n, segmentLength Γ j

lemma totalPathLength_def {n : ℕ} (Γ : Fin (n + 1) → EuclideanSpace ℝ (Fin 3)) :
    totalPathLength Γ = ∑ j : Fin n, segmentLength Γ j := by rfl

/-- Every segment length is nonnegative. -/
theorem segmentLength_nonneg {n : ℕ} (Γ : Fin (n + 1) → EuclideanSpace ℝ (Fin 3)) (j : Fin n) :
    0 ≤ segmentLength Γ j := dist_nonneg

/-- Total path length is nonnegative. -/
theorem totalPathLength_nonneg {n : ℕ} (Γ : Fin (n + 1) → EuclideanSpace ℝ (Fin 3)) :
    0 ≤ totalPathLength Γ := Finset.sum_nonneg fun j _ ↦ segmentLength_nonneg Γ j

/-- Positive segment length implies positive total path length. -/
theorem totalPathLength_pos_of_segmentLength_pos {n : ℕ}
    {Γ : Fin (n + 1) → EuclideanSpace ℝ (Fin 3)} {j : Fin n} (hj : 0 < segmentLength Γ j) :
    0 < totalPathLength Γ :=
  lt_of_lt_of_le hj (Finset.single_le_sum (fun k _ ↦ segmentLength_nonneg Γ k) (Finset.mem_univ j))

/-- Linearly allocated segment travel time `T_j = (‖Γ_{j+1} - Γ_j‖ / D) * T`. -/
noncomputable def linearSegmentTime {n : ℕ} (Γ : Fin (n + 1) → EuclideanSpace ℝ (Fin 3))
    (T : ℝ) (j : Fin n) : ℝ :=
  (segmentLength Γ j / totalPathLength Γ) * T

lemma linearSegmentTime_def {n : ℕ} (Γ : Fin (n + 1) → EuclideanSpace ℝ (Fin 3))
    (T : ℝ) (j : Fin n) :
    linearSegmentTime Γ T j = (segmentLength Γ j / totalPathLength Γ) * T := by rfl

/-- Linearly allocated segment times sum to the total travel time `T` when `0 < totalPathLength Γ`.
-/
theorem sum_linearSegmentTime_eq {n : ℕ} {Γ : Fin (n + 1) → EuclideanSpace ℝ (Fin 3)}
    (hD : 0 < totalPathLength Γ) (T : ℝ) : ∑ j : Fin n, linearSegmentTime Γ T j = T := by
  simp only [linearSegmentTime_def, div_mul_eq_mul_div, ← Finset.sum_div, ← Finset.sum_mul,
    ← totalPathLength_def]
  exact mul_div_cancel_left₀ T hD.ne'

/-- Allocated segment time `linearSegmentTime Γ T j` is positive whenever `0 < segmentLength Γ j`
and `0 < T`. -/
theorem linearSegmentTime_pos {n : ℕ} {Γ : Fin (n + 1) → EuclideanSpace ℝ (Fin 3)} {T : ℝ}
    {j : Fin n} (hj : 0 < segmentLength Γ j) (hT : 0 < T) :
    0 < linearSegmentTime Γ T j := by
  have hD := totalPathLength_pos_of_segmentLength_pos hj
  rw [linearSegmentTime_def]; positivity

/-- For any segment with positive length, `linearSegmentTime Γ T j → +∞` as `T → +∞`. -/
theorem tendsto_linearSegmentTime_atTop {n : ℕ} {Γ : Fin (n + 1) → EuclideanSpace ℝ (Fin 3)}
    {j : Fin n} (hj : 0 < segmentLength Γ j) :
    Tendsto (fun T : ℝ ↦ linearSegmentTime Γ T j) atTop atTop := by
  have hD := totalPathLength_pos_of_segmentLength_pos hj
  have hc : 0 < segmentLength Γ j / totalPathLength Γ := div_pos hj hD
  have hfn : (fun T : ℝ ↦ linearSegmentTime Γ T j) =
      fun T ↦ (segmentLength Γ j / totalPathLength Γ) * T :=
    funext fun _ ↦ rfl
  rw [hfn]
  exact tendsto_id.const_mul_atTop hc

/-- Cumulative start time of segment `j : Fin n` under segment durations `T_seg`. -/
def segmentStartTime {n : ℕ} (T_seg : Fin n → ℝ) (j : Fin n) : ℝ :=
  ∑ k ∈ Finset.Iio j, T_seg k

lemma segmentStartTime_def {n : ℕ} (T_seg : Fin n → ℝ) (j : Fin n) :
    segmentStartTime T_seg j = ∑ k ∈ Finset.Iio j, T_seg k := by rfl

@[simp, grind =] theorem segmentStartTime_zero {n : ℕ} (T_seg : Fin (n + 1) → ℝ) :
    segmentStartTime T_seg 0 = 0 := by
  have hbot : (0 : Fin (n + 1)) = ⊥ := rfl
  simp [segmentStartTime_def, hbot]

/-- Recurrence `segmentStartTime T_seg j.succ = segmentStartTime T_seg j.castSucc +
T_seg j.castSucc` for consecutive segments. -/
theorem segmentStartTime_succ {n : ℕ} (T_seg : Fin (n + 1) → ℝ) (j : Fin n) :
    segmentStartTime T_seg j.succ = segmentStartTime T_seg j.castSucc + T_seg j.castSucc := by
  simp only [segmentStartTime_def]
  have hIio : Finset.Iio j.succ = insert j.castSucc (Finset.Iio j.castSucc) := by
    ext k
    simp only [Finset.mem_Iio, Finset.mem_insert, Fin.lt_def, Fin.ext_iff, Fin.val_succ,
      Fin.val_castSucc]
    omega
  rw [hIio, Finset.sum_insert (by simp [Finset.mem_Iio]), add_comm]

end WaypointGraphAndAllocation

section QuinticBlend

/-- Normalized minimum-jerk quintic polynomial `6 u⁵ - 15 u⁴ + 10 u³` on `[0, 1]`. -/
def quinticUnit (u : ℝ) : ℝ := 6 * u ^ 5 - 15 * u ^ 4 + 10 * u ^ 3

lemma quinticUnit_def (u : ℝ) : quinticUnit u = 6 * u ^ 5 - 15 * u ^ 4 + 10 * u ^ 3 := by rfl
@[simp, grind =] theorem quinticUnit_zero : quinticUnit 0 = 0 := by norm_num [quinticUnit_def]
@[simp, grind =] theorem quinticUnit_one : quinticUnit 1 = 1 := by norm_num [quinticUnit_def]

/-- Time-rescaled quintic blend `β(T_j, t) = quinticUnit (t / T_j)` (Eq. 22). -/
noncomputable def quinticBlend (T_j t : ℝ) : ℝ := quinticUnit (t / T_j)

lemma quinticBlend_def (T_j t : ℝ) : quinticBlend T_j t = quinticUnit (t / T_j) := by rfl

/-- Explicit monomial expansion `(6 / T_j⁵) t⁵ - (15 / T_j⁴) t⁴ + (10 / T_j³) t³` when `T_j ≠ 0`. -/
theorem quinticBlend_eq_expanded {T_j : ℝ} (hT : T_j ≠ 0) (t : ℝ) :
    quinticBlend T_j t =
      (6 / T_j ^ 5) * t ^ 5 - (15 / T_j ^ 4) * t ^ 4 + (10 / T_j ^ 3) * t ^ 3 := by
  rw [quinticBlend_def, quinticUnit_def]; field_simp [hT]

@[simp, grind =] theorem quinticBlend_zero (T_j : ℝ) : quinticBlend T_j 0 = 0 := by
  simp [quinticBlend_def]

@[simp, grind =] theorem quinticBlend_self {T_j : ℝ} (hT : T_j ≠ 0) : quinticBlend T_j T_j = 1 := by
  simp [quinticBlend_def, hT]

/-- First time derivative `(30 / T_j⁵) t² (t - T_j)²` of `quinticBlend T_j`. -/
noncomputable def quinticBlendVel (T_j t : ℝ) : ℝ :=
  (30 / T_j ^ 5) * t ^ 2 * (t - T_j) ^ 2

/-- Second time derivative `(60 / T_j⁵) t (t - T_j) (2t - T_j)` of `quinticBlend T_j`. -/
noncomputable def quinticBlendAccel (T_j t : ℝ) : ℝ :=
  (60 / T_j ^ 5) * t * (t - T_j) * (2 * t - T_j)

/-- Third time derivative `(360 / T_j⁵) t² - (360 / T_j⁴) t + 60 / T_j³` of `quinticBlend T_j`. -/
noncomputable def quinticBlendJerk (T_j t : ℝ) : ℝ :=
  (360 / T_j ^ 5) * t ^ 2 - (360 / T_j ^ 4) * t + 60 / T_j ^ 3

/-- Fourth time derivative `(720 / T_j⁵) t - 360 / T_j⁴` of `quinticBlend T_j`. -/
noncomputable def quinticBlendSnap (T_j t : ℝ) : ℝ :=
  (720 / T_j ^ 5) * t - 360 / T_j ^ 4

lemma quinticBlendVel_def (T_j t : ℝ) :
    quinticBlendVel T_j t = (30 / T_j ^ 5) * t ^ 2 * (t - T_j) ^ 2 := by rfl
lemma quinticBlendAccel_def (T_j t : ℝ) :
    quinticBlendAccel T_j t = (60 / T_j ^ 5) * t * (t - T_j) * (2 * t - T_j) := by rfl
lemma quinticBlendJerk_def (T_j t : ℝ) :
    quinticBlendJerk T_j t = (360 / T_j ^ 5) * t ^ 2 - (360 / T_j ^ 4) * t + 60 / T_j ^ 3 := by rfl
lemma quinticBlendSnap_def (T_j t : ℝ) :
    quinticBlendSnap T_j t = (720 / T_j ^ 5) * t - 360 / T_j ^ 4 := by rfl

@[simp, grind =] theorem quinticBlendVel_zero (T_j : ℝ) : quinticBlendVel T_j 0 = 0 := by
  simp [quinticBlendVel_def]
@[simp, grind =] theorem quinticBlendVel_self (T_j : ℝ) : quinticBlendVel T_j T_j = 0 := by
  simp [quinticBlendVel_def]
@[simp, grind =] theorem quinticBlendAccel_zero (T_j : ℝ) : quinticBlendAccel T_j 0 = 0 := by
  simp [quinticBlendAccel_def]
@[simp, grind =] theorem quinticBlendAccel_self (T_j : ℝ) : quinticBlendAccel T_j T_j = 0 := by
  simp [quinticBlendAccel_def]

/-- First derivative of `quinticBlend T_j` when `T_j ≠ 0`. -/
theorem hasDerivAt_quinticBlend {T_j : ℝ} (hT : T_j ≠ 0) (t : ℝ) :
    HasDerivAt (quinticBlend T_j) (quinticBlendVel T_j t) t := by
  rw [show quinticBlend T_j = fun s ↦
      (6 / T_j ^ 5) * s ^ 5 - (15 / T_j ^ 4) * s ^ 4 + (10 / T_j ^ 3) * s ^ 3 from
    funext (quinticBlend_eq_expanded hT)]
  have h5 := ((hasDerivAt_id t).fun_pow 5).const_mul (6 / T_j ^ 5)
  have h4 := ((hasDerivAt_id t).fun_pow 4).const_mul (15 / T_j ^ 4)
  have h3 := ((hasDerivAt_id t).fun_pow 3).const_mul (10 / T_j ^ 3)
  refine ((h5.sub h4).add h3).congr_deriv ?_
  rw [quinticBlendVel_def]; simp only [id_eq]; field_simp [hT]; ring

/-- Second derivative of `quinticBlend T_j` when `T_j ≠ 0`. -/
theorem hasDerivAt_quinticBlendVel {T_j : ℝ} (hT : T_j ≠ 0) (t : ℝ) :
    HasDerivAt (quinticBlendVel T_j) (quinticBlendAccel T_j t) t := by
  rw [show quinticBlendVel T_j = fun s ↦
      (30 / T_j ^ 5) * s ^ 4 - (60 / T_j ^ 4) * s ^ 3 + (30 / T_j ^ 3) * s ^ 2 from by
    ext s; rw [quinticBlendVel_def]; field_simp [hT]; ring]
  have h4 := ((hasDerivAt_id t).fun_pow 4).const_mul (30 / T_j ^ 5)
  have h3 := ((hasDerivAt_id t).fun_pow 3).const_mul (60 / T_j ^ 4)
  have h2 := ((hasDerivAt_id t).fun_pow 2).const_mul (30 / T_j ^ 3)
  refine ((h4.sub h3).add h2).congr_deriv ?_
  rw [quinticBlendAccel_def]; simp only [id_eq]; field_simp [hT]; ring

/-- Third derivative of `quinticBlend T_j`. -/
theorem hasDerivAt_quinticBlendAccel {T_j : ℝ} (hT : T_j ≠ 0) (t : ℝ) :
    HasDerivAt (quinticBlendAccel T_j) (quinticBlendJerk T_j t) t := by
  rw [show quinticBlendAccel T_j = fun s ↦
      (120 / T_j ^ 5) * s ^ 3 - (180 / T_j ^ 4) * s ^ 2 + (60 / T_j ^ 3) * s from by
    ext s; rw [quinticBlendAccel_def]; field_simp [hT]; ring]
  have h3 := ((hasDerivAt_id t).fun_pow 3).const_mul (120 / T_j ^ 5)
  have h2 := ((hasDerivAt_id t).fun_pow 2).const_mul (180 / T_j ^ 4)
  have h1 := (hasDerivAt_id t).const_mul (60 / T_j ^ 3)
  refine ((h3.sub h2).add h1).congr_deriv ?_
  rw [quinticBlendJerk_def]; simp only [id_eq]; field_simp [hT]; ring

/-- Fourth derivative of `quinticBlend T_j`. -/
theorem hasDerivAt_quinticBlendJerk (T_j t : ℝ) :
    HasDerivAt (quinticBlendJerk T_j) (quinticBlendSnap T_j t) t := by
  rw [show quinticBlendJerk T_j = fun s ↦
      (360 / T_j ^ 5) * s ^ 2 - (360 / T_j ^ 4) * s + 60 / T_j ^ 3 from rfl]
  have h2 := ((hasDerivAt_id t).fun_pow 2).const_mul (360 / T_j ^ 5)
  have h1 := (hasDerivAt_id t).const_mul (360 / T_j ^ 4)
  refine ((h2.sub h1).add_const (60 / T_j ^ 3)).congr_deriv ?_
  rw [quinticBlendSnap_def]; simp only [id_eq]; ring

/-- `quinticBlend T_j` is monotone nondecreasing on `ℝ` whenever `0 < T_j`. -/
theorem monotone_quinticBlend {T_j : ℝ} (hT : 0 < T_j) : Monotone (quinticBlend T_j) := by
  refine monotone_of_deriv_nonneg (fun t ↦ (hasDerivAt_quinticBlend hT.ne' t).differentiableAt)
    fun t ↦ ?_
  rw [(hasDerivAt_quinticBlend hT.ne' t).deriv, quinticBlendVel_def]
  positivity

/-- For `0 < T_j` and `t ∈ [0, T_j]`, `quinticBlend T_j t ∈ [0, 1]`. -/
theorem quinticBlend_mem_Icc {T_j t : ℝ} (hT : 0 < T_j) (ht : t ∈ Icc 0 T_j) :
    quinticBlend T_j t ∈ Icc 0 1 := by
  have hm := monotone_quinticBlend hT
  exact ⟨quinticBlend_zero T_j ▸ hm ht.1, quinticBlend_self hT.ne' ▸ hm ht.2⟩

/-- Sharp `60 / T_j³` bound on `|quinticBlendJerk T_j t|` over `[0, T_j]` when `0 < T_j`. -/
theorem abs_quinticBlendJerk_le {T_j t : ℝ} (hT : 0 < T_j) (ht : t ∈ Icc 0 T_j) :
    |quinticBlendJerk T_j t| ≤ 60 / T_j ^ 3 := by
  rw [quinticBlendJerk_def, abs_le]
  have hfac : (360 / T_j ^ 5) * t ^ 2 - (360 / T_j ^ 4) * t + 60 / T_j ^ 3 =
      (60 / T_j ^ 3) * (1 - 6 * (t / T_j) * (1 - t / T_j)) := by field_simp [hT.ne']; ring
  have hu0 : 0 ≤ t / T_j := div_nonneg ht.1 hT.le
  have hu1 : t / T_j ≤ 1 := (div_le_one hT).mpr ht.2
  have hquad_lo : 6 * (t / T_j) * (1 - t / T_j) ≤ 3 / 2 := by
    nlinarith [sq_nonneg (t / T_j - 1 / 2)]
  have hquad_hi : 0 ≤ 6 * (t / T_j) * (1 - t / T_j) := by nlinarith
  have hpos : 0 < 60 / T_j ^ 3 := by positivity
  rw [hfac]; constructor <;> nlinarith

/-- Sharp `360 / T_j⁴` bound on `|quinticBlendSnap T_j t|` over `[0, T_j]` when `0 < T_j`. -/
theorem abs_quinticBlendSnap_le {T_j t : ℝ} (hT : 0 < T_j) (ht : t ∈ Icc 0 T_j) :
    |quinticBlendSnap T_j t| ≤ 360 / T_j ^ 4 := by
  rw [quinticBlendSnap_def]
  have hfac : (720 / T_j ^ 5) * t - 360 / T_j ^ 4 =
      (360 / T_j ^ 4) * (2 * (t / T_j) - 1) := by field_simp [hT.ne']; ring
  have hu0 : 0 ≤ t / T_j := div_nonneg ht.1 hT.le
  have hu1 : t / T_j ≤ 1 := (div_le_one hT).mpr ht.2
  rw [hfac, abs_mul, abs_of_pos (by positivity : 0 < 360 / T_j ^ 4)]
  exact mul_le_of_le_one_right (by positivity) (abs_le.mpr ⟨by linarith, by linarith⟩)

/-- **Hermite uniqueness of the quintic blend**: `6 X⁵ - 15 X⁴ + 10 X³` is the unique real
polynomial of degree `≤ 5` satisfying `(0, 0, 0)` at `u = 0` and `(1, 0, 0)` at `u = 1`. -/
theorem eq_quinticUnit_of_boundary_conds {p : ℝ[X]} (hdeg : p.natDegree ≤ 5)
    (hp0 : p.eval 0 = 0) (hp1 : p.eval 1 = 1)
    (hd0 : deriv (fun u ↦ p.eval u) 0 = 0) (hd1 : deriv (fun u ↦ p.eval u) 1 = 0)
    (hdd0 : deriv (deriv (fun u ↦ p.eval u)) 0 = 0)
    (hdd1 : deriv (deriv (fun u ↦ p.eval u)) 1 = 0) :
    p = C 6 * X ^ 5 - C 15 * X ^ 4 + C 10 * X ^ 3 := by
  have hexp : p = C (p.coeff 0) + C (p.coeff 1) * X + C (p.coeff 2) * X ^ 2 +
      C (p.coeff 3) * X ^ 3 + C (p.coeff 4) * X ^ 4 + C (p.coeff 5) * X ^ 5 := by
    ext k
    rcases k with _ | _ | _ | _ | _ | _ | k
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp [coeff_eq_zero_of_natDegree_lt (show p.natDegree < k + 6 by omega)]
  have hfun : (fun u : ℝ ↦ p.eval u) = fun u ↦ p.coeff 0 + p.coeff 1 * u +
      p.coeff 2 * u ^ 2 + p.coeff 3 * u ^ 3 + p.coeff 4 * u ^ 4 + p.coeff 5 * u ^ 5 := by
    ext u; conv_lhs => rw [hexp]; simp
  let d1 : ℝ → ℝ := fun u ↦ p.coeff 1 + 2 * p.coeff 2 * u + 3 * p.coeff 3 * u ^ 2 +
    4 * p.coeff 4 * u ^ 3 + 5 * p.coeff 5 * u ^ 4
  let d2 : ℝ → ℝ := fun u ↦ 2 * p.coeff 2 + 6 * p.coeff 3 * u +
    12 * p.coeff 4 * u ^ 2 + 20 * p.coeff 5 * u ^ 3
  have hd1_eq : ∀ u : ℝ, HasDerivAt (fun x ↦ p.eval x) (d1 u) u := fun u ↦ by
    rw [hfun]
    have ha := (hasDerivAt_const u (p.coeff 0)).add ((hasDerivAt_id u).const_mul (p.coeff 1))
    have hb := ((hasDerivAt_id u).fun_pow 2).const_mul (p.coeff 2)
    have hc := ((hasDerivAt_id u).fun_pow 3).const_mul (p.coeff 3)
    have he := ((hasDerivAt_id u).fun_pow 4).const_mul (p.coeff 4)
    have hf := ((hasDerivAt_id u).fun_pow 5).const_mul (p.coeff 5)
    refine (((ha.add hb).add hc).add he |>.add hf).congr_deriv ?_
    dsimp [d1]; ring
  have hderiv_eq : deriv (fun x ↦ p.eval x) = d1 := funext fun u ↦ (hd1_eq u).deriv
  have hd2_eq : ∀ u : ℝ, HasDerivAt d1 (d2 u) u := fun u ↦ by
    have ha := (hasDerivAt_const u (p.coeff 1)).add ((hasDerivAt_id u).const_mul (2 * p.coeff 2))
    have hb := ((hasDerivAt_id u).fun_pow 2).const_mul (3 * p.coeff 3)
    have hc := ((hasDerivAt_id u).fun_pow 3).const_mul (4 * p.coeff 4)
    have he := ((hasDerivAt_id u).fun_pow 4).const_mul (5 * p.coeff 5)
    refine (((ha.add hb).add hc).add he).congr_deriv ?_
    dsimp [d2]; ring
  have hc0 : p.coeff 0 = 0 := by
    have h0 := congrFun hfun 0
    linarith [hp0, h0]
  have hc1 : p.coeff 1 = 0 := by
    rw [hderiv_eq] at hd0; dsimp [d1] at hd0; linarith
  have hc2 : p.coeff 2 = 0 := by
    have h2 : deriv (deriv (fun x ↦ p.eval x)) 0 = d2 0 := by
      rw [hderiv_eq]; exact (hd2_eq 0).deriv
    rw [h2] at hdd0; dsimp [d2] at hdd0; linarith
  have he1 : p.coeff 3 + p.coeff 4 + p.coeff 5 = 1 := by
    have h1 := congrFun hfun 1
    linarith [hp1, h1]
  have he2 : 3 * p.coeff 3 + 4 * p.coeff 4 + 5 * p.coeff 5 = 0 := by
    rw [hderiv_eq] at hd1; dsimp [d1] at hd1; rw [hc1, hc2] at hd1; linarith
  have he3 : 6 * p.coeff 3 + 12 * p.coeff 4 + 20 * p.coeff 5 = 0 := by
    have h2 : deriv (deriv (fun x ↦ p.eval x)) 1 = d2 1 := by
      rw [hderiv_eq]; exact (hd2_eq 1).deriv
    rw [h2] at hdd1; dsimp [d2] at hdd1; rw [hc2] at hdd1; linarith
  have hc3 : p.coeff 3 = 10 := by linarith
  have hc4 : p.coeff 4 = -15 := by linarith
  have hc5 : p.coeff 5 = 6 := by linarith
  rw [hexp, hc0, hc1, hc2, hc3, hc4, hc5]
  simp only [map_zero, zero_mul, add_zero, zero_add, C_neg]; ring

end QuinticBlend

section WaypointTrajectories

/-- Quintic segment trajectory `(1 - β(t)) Γ₀ + β(t) Γ₁` between waypoints `Γ₀, Γ₁ ∈ ℝ³` (Eq. 22).
-/
noncomputable def quinticSegmentTraj (Γ₀ Γ₁ : EuclideanSpace ℝ (Fin 3)) (T_j t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  (1 - quinticBlend T_j t) • Γ₀ + quinticBlend T_j t • Γ₁

lemma quinticSegmentTraj_def (Γ₀ Γ₁ : EuclideanSpace ℝ (Fin 3)) (T_j t : ℝ) :
    quinticSegmentTraj Γ₀ Γ₁ T_j t =
      (1 - quinticBlend T_j t) • Γ₀ + quinticBlend T_j t • Γ₁ := by rfl

/-- Displacement representation `Γ₀ + quinticBlend T_j t • (Γ₁ - Γ₀)`. -/
theorem quinticSegmentTraj_eq_add_smul (Γ₀ Γ₁ : EuclideanSpace ℝ (Fin 3)) (T_j t : ℝ) :
    quinticSegmentTraj Γ₀ Γ₁ T_j t = Γ₀ + quinticBlend T_j t • (Γ₁ - Γ₀) := by
  rw [quinticSegmentTraj_def, sub_smul, one_smul, smul_sub]; abel

@[simp, grind =] theorem quinticSegmentTraj_zero (Γ₀ Γ₁ : EuclideanSpace ℝ (Fin 3)) (T_j : ℝ) :
    quinticSegmentTraj Γ₀ Γ₁ T_j 0 = Γ₀ := by
  simp [quinticSegmentTraj_def]

@[simp, grind =] theorem quinticSegmentTraj_self (Γ₀ Γ₁ : EuclideanSpace ℝ (Fin 3)) {T_j : ℝ}
    (hT : T_j ≠ 0) : quinticSegmentTraj Γ₀ Γ₁ T_j T_j = Γ₁ := by
  simp [quinticSegmentTraj_def, hT]

/-- For `0 < T_j` and `t ∈ [0, T_j]`, `quinticSegmentTraj Γ₀ Γ₁ T_j t` lies on the line segment
`segment ℝ Γ₀ Γ₁`. -/
theorem quinticSegmentTraj_mem_segment (Γ₀ Γ₁ : EuclideanSpace ℝ (Fin 3)) {T_j t : ℝ}
    (hT : 0 < T_j) (ht : t ∈ Icc 0 T_j) :
    quinticSegmentTraj Γ₀ Γ₁ T_j t ∈ segment ℝ Γ₀ Γ₁ := by
  have hmem := quinticBlend_mem_Icc hT ht
  exact ⟨1 - quinticBlend T_j t, quinticBlend T_j t, sub_nonneg.mpr hmem.2, hmem.1,
    sub_add_cancel _ _, rfl⟩

/-- If `Γ₀, Γ₁` lie in a convex obstacle-free set `safeSet` disjoint from `obs`, then
`quinticSegmentTraj Γ₀ Γ₁ T_j t` stays in `safeSet` and avoids `obs` for all `t ∈ [0, T_j]`. -/
theorem quinticSegmentTraj_mem_convex_and_disjoint {safeSet obs : Set (EuclideanSpace ℝ (Fin 3))}
    (hconv : Convex ℝ safeSet) (hdisj : Disjoint safeSet obs) {Γ₀ Γ₁ : EuclideanSpace ℝ (Fin 3)}
    (h0 : Γ₀ ∈ safeSet) (h1 : Γ₁ ∈ safeSet) {T_j t : ℝ} (hT : 0 < T_j) (ht : t ∈ Icc 0 T_j) :
    quinticSegmentTraj Γ₀ Γ₁ T_j t ∈ safeSet ∧ quinticSegmentTraj Γ₀ Γ₁ T_j t ∉ obs := by
  have hmem := hconv.segment_subset h0 h1 (quinticSegmentTraj_mem_segment Γ₀ Γ₁ hT ht)
  exact ⟨hmem, Set.disjoint_left.mp hdisj hmem⟩

/-- Under pure-translation rigid-body waypoints `d₀, d₁`, leader trajectories following
`homogeneousDeform (fun _ _ ↦ 1) (quinticSegmentTraj d₀ d₁ T_j) 0 t r₀` coincide with
`quinticSegmentTraj` between `r₀ + (d₀ - dInit)` and `r₀ + (d₁ - dInit)` up to offset
`dInit - d₀`. -/
theorem homogeneousDeform_quinticSegmentTraj_eq (d₀ d₁ dInit : EuclideanSpace ℝ (Fin 3))
    (T_j t : ℝ) (r₀ : EuclideanSpace ℝ (Fin 3)) :
    homogeneousDeform (fun _ _ ↦ 1) (quinticSegmentTraj d₀ d₁ T_j) 0 t r₀ =
      quinticSegmentTraj (r₀ + (d₀ - dInit)) (r₀ + (d₁ - dInit)) T_j t +
        (dInit - quinticSegmentTraj d₀ d₁ T_j 0) := by
  rw [homogeneousDeform_def, Matrix.one_mulVec]
  simp only [quinticSegmentTraj_eq_add_smul, quinticBlend_zero, zero_smul, add_zero]
  ext c; simp; ring

/-- First time derivative of `quinticSegmentTraj Γ₀ Γ₁ T_j`. -/
noncomputable def quinticSegmentVel (Γ₀ Γ₁ : EuclideanSpace ℝ (Fin 3)) (T_j t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  quinticBlendVel T_j t • (Γ₁ - Γ₀)
/-- Second time derivative of `quinticSegmentTraj Γ₀ Γ₁ T_j`. -/
noncomputable def quinticSegmentAccel (Γ₀ Γ₁ : EuclideanSpace ℝ (Fin 3)) (T_j t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  quinticBlendAccel T_j t • (Γ₁ - Γ₀)
/-- Third time derivative of `quinticSegmentTraj Γ₀ Γ₁ T_j`. -/
noncomputable def quinticSegmentJerk (Γ₀ Γ₁ : EuclideanSpace ℝ (Fin 3)) (T_j t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  quinticBlendJerk T_j t • (Γ₁ - Γ₀)
/-- Fourth time derivative (snap) of `quinticSegmentTraj Γ₀ Γ₁ T_j`. -/
noncomputable def quinticSegmentSnap (Γ₀ Γ₁ : EuclideanSpace ℝ (Fin 3)) (T_j t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  quinticBlendSnap T_j t • (Γ₁ - Γ₀)

lemma quinticSegmentVel_def (Γ₀ Γ₁ : EuclideanSpace ℝ (Fin 3)) (T_j t : ℝ) :
    quinticSegmentVel Γ₀ Γ₁ T_j t = quinticBlendVel T_j t • (Γ₁ - Γ₀) := by rfl
lemma quinticSegmentAccel_def (Γ₀ Γ₁ : EuclideanSpace ℝ (Fin 3)) (T_j t : ℝ) :
    quinticSegmentAccel Γ₀ Γ₁ T_j t = quinticBlendAccel T_j t • (Γ₁ - Γ₀) := by rfl
lemma quinticSegmentJerk_def (Γ₀ Γ₁ : EuclideanSpace ℝ (Fin 3)) (T_j t : ℝ) :
    quinticSegmentJerk Γ₀ Γ₁ T_j t = quinticBlendJerk T_j t • (Γ₁ - Γ₀) := by rfl
lemma quinticSegmentSnap_def (Γ₀ Γ₁ : EuclideanSpace ℝ (Fin 3)) (T_j t : ℝ) :
    quinticSegmentSnap Γ₀ Γ₁ T_j t = quinticBlendSnap T_j t • (Γ₁ - Γ₀) := by rfl

@[simp, grind =] lemma quinticSegmentSnap_apply (Γ₀ Γ₁ : EuclideanSpace ℝ (Fin 3)) (T_j t : ℝ)
    (c : Fin 3) :
    quinticSegmentSnap Γ₀ Γ₁ T_j t c = quinticBlendSnap T_j t * (Γ₁ c - Γ₀ c) := by rfl

theorem hasDerivAt_quinticSegmentTraj (Γ₀ Γ₁ : EuclideanSpace ℝ (Fin 3)) {T_j : ℝ} (hT : T_j ≠ 0)
    (t : ℝ) : HasDerivAt (quinticSegmentTraj Γ₀ Γ₁ T_j) (quinticSegmentVel Γ₀ Γ₁ T_j t) t := by
  rw [show quinticSegmentTraj Γ₀ Γ₁ T_j = fun s ↦ Γ₀ + quinticBlend T_j s • (Γ₁ - Γ₀) from
    funext (quinticSegmentTraj_eq_add_smul Γ₀ Γ₁ T_j)]
  exact ((hasDerivAt_quinticBlend hT t).smul_const (Γ₁ - Γ₀)).const_add Γ₀

theorem hasDerivAt_quinticSegmentVel (Γ₀ Γ₁ : EuclideanSpace ℝ (Fin 3)) {T_j : ℝ} (hT : T_j ≠ 0)
    (t : ℝ) : HasDerivAt (quinticSegmentVel Γ₀ Γ₁ T_j) (quinticSegmentAccel Γ₀ Γ₁ T_j t) t :=
  (hasDerivAt_quinticBlendVel hT t).smul_const (Γ₁ - Γ₀)

theorem hasDerivAt_quinticSegmentAccel (Γ₀ Γ₁ : EuclideanSpace ℝ (Fin 3)) {T_j : ℝ} (hT : T_j ≠ 0)
    (t : ℝ) : HasDerivAt (quinticSegmentAccel Γ₀ Γ₁ T_j) (quinticSegmentJerk Γ₀ Γ₁ T_j t) t :=
  (hasDerivAt_quinticBlendAccel hT t).smul_const (Γ₁ - Γ₀)

theorem hasDerivAt_quinticSegmentJerk (Γ₀ Γ₁ : EuclideanSpace ℝ (Fin 3)) (T_j t : ℝ) :
    HasDerivAt (quinticSegmentJerk Γ₀ Γ₁ T_j) (quinticSegmentSnap Γ₀ Γ₁ T_j t) t :=
  (hasDerivAt_quinticBlendJerk T_j t).smul_const (Γ₁ - Γ₀)

/-- `O(T_j⁻⁴)` uniform bound on the fourth derivative (snap) along `[0, T_j]`. -/
theorem norm_quinticSegmentSnap_le (Γ₀ Γ₁ : EuclideanSpace ℝ (Fin 3)) {T_j t : ℝ} (hT : 0 < T_j)
    (ht : t ∈ Icc 0 T_j) :
    ‖quinticSegmentSnap Γ₀ Γ₁ T_j t‖ ≤ (360 / T_j ^ 4) * dist Γ₀ Γ₁ := by
  rw [quinticSegmentSnap, norm_smul, Real.norm_eq_abs, dist_comm, dist_eq_norm]
  exact mul_le_mul_of_nonneg_right (abs_quinticBlendSnap_le hT ht) (norm_nonneg _)

/-- Multi-segment piecewise-quintic waypoint trajectory along `Γ : Fin (n + 1) → ℝ³` with segment
durations `T_seg : Fin n → ℝ`. -/
noncomputable def piecewiseQuinticTraj {n : ℕ} (Γ : Fin (n + 1) → EuclideanSpace ℝ (Fin 3))
    (T_seg : Fin n → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) := by
  classical
  exact if h : ∃ j : Fin n, t ∈ Icc (segmentStartTime T_seg j)
      (segmentStartTime T_seg j + T_seg j) then
    let j := h.choose
    quinticSegmentTraj (Γ j.castSucc) (Γ j.succ) (T_seg j) (t - segmentStartTime T_seg j)
  else if t ≤ 0 then Γ 0 else Γ (Fin.last n)

/-- On any active segment interval `[t_j, t_j + T_j]` with strictly positive durations,
`piecewiseQuinticTraj` agrees with the shifted single-segment `quinticSegmentTraj`. -/
theorem piecewiseQuinticTraj_eq_on_segment {n : ℕ} (Γ : Fin (n + 1) → EuclideanSpace ℝ (Fin 3))
    {T_seg : Fin n → ℝ} (hT : ∀ j : Fin n, 0 < T_seg j) {j : Fin n} {t : ℝ}
    (ht : t ∈ Icc (segmentStartTime T_seg j) (segmentStartTime T_seg j + T_seg j)) :
    piecewiseQuinticTraj Γ T_seg t =
      quinticSegmentTraj (Γ j.castSucc) (Γ j.succ) (T_seg j) (t - segmentStartTime T_seg j) := by
  classical
  have hex : ∃ k : Fin n, t ∈ Icc (segmentStartTime T_seg k)
      (segmentStartTime T_seg k + T_seg k) := ⟨j, ht⟩
  rw [piecewiseQuinticTraj, dite_eq_left_of_eq_true (eq_true hex)]
  dsimp only
  set k := hex.choose
  have hk : t ∈ Icc (segmentStartTime T_seg k) (segmentStartTime T_seg k + T_seg k) :=
    hex.choose_spec
  have hmono : ∀ a b : Fin n, a < b →
      segmentStartTime T_seg a + T_seg a ≤ segmentStartTime T_seg b := by
    intro a b hab
    have hsub : insert a (Finset.Iio a) ⊆ Finset.Iio b := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_Iio.mpr hab
      · exact Finset.mem_Iio.mpr ((Finset.mem_Iio.mp hx).trans hab)
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦ (hT x).le
    rwa [Finset.sum_insert (by simp [Finset.mem_Iio]), add_comm] at hle
  rcases lt_trichotomy k j with hkj | rfl | hjk
  · have hbound := hmono k j hkj
    have hteq : t = segmentStartTime T_seg k + T_seg k := le_antisymm hk.2 (ht.1.trans' hbound)
    have hteq2 : t = segmentStartTime T_seg j := le_antisymm (hteq ▸ hbound) ht.1
    have hkj1 : k.1 + 1 ≤ j.1 := hkj
    have hconsec : segmentStartTime T_seg k + T_seg k = segmentStartTime T_seg j →
        k.1 + 1 = j.1 := by
      intro heq
      by_contra hne
      have hmid : k.1 + 1 < j.1 := lt_of_le_of_ne hkj1 hne
      let mid : Fin n := ⟨k.1 + 1, lt_trans hmid j.isLt⟩
      have h1 := hmono k mid (Fin.lt_def.mpr (Nat.lt_succ_self _))
      have h2 := hmono mid j (Fin.lt_def.mpr hmid)
      linarith [hT mid]
    have hsucc : k.succ = j.castSucc := Fin.ext (hconsec (by linarith))
    conv_lhs => rw [hteq]; simp only [add_sub_cancel_left, quinticSegmentTraj_self _ _ (hT k).ne']
    conv_rhs => rw [hteq2]; simp only [sub_self, quinticSegmentTraj_zero]
    rw [hsucc]
  · rfl
  · have hbound := hmono j k hjk
    have hteq : t = segmentStartTime T_seg j + T_seg j := le_antisymm ht.2 (hk.1.trans' hbound)
    have hteq2 : t = segmentStartTime T_seg k := le_antisymm (hteq ▸ hbound) hk.1
    have hjk1 : j.1 + 1 ≤ k.1 := hjk
    have hconsec : segmentStartTime T_seg j + T_seg j = segmentStartTime T_seg k →
        j.1 + 1 = k.1 := by
      intro heq
      by_contra hne
      have hmid : j.1 + 1 < k.1 := lt_of_le_of_ne hjk1 hne
      let mid : Fin n := ⟨j.1 + 1, lt_trans hmid k.isLt⟩
      have h1 := hmono j mid (Fin.lt_def.mpr (Nat.lt_succ_self _))
      have h2 := hmono mid k (Fin.lt_def.mpr hmid)
      linarith [hT mid]
    have hsucc : j.succ = k.castSucc := Fin.ext (hconsec (by linarith))
    conv_lhs => rw [hteq2]; simp only [sub_self, quinticSegmentTraj_zero]
    conv_rhs => rw [hteq]; simp only [add_sub_cancel_left, quinticSegmentTraj_self _ _ (hT j).ne']
    rw [hsucc]

/-- Every point on `piecewiseQuinticTraj Γ T_seg` lies in the union of waypoint segments
`⋃ j, segment ℝ (Γ j.castSucc) (Γ j.succ)` (for `n ≥ 1`, positive `T_seg`). -/
theorem piecewiseQuinticTraj_mem_iUnion_segment {n : ℕ} (hn : 1 ≤ n)
    (Γ : Fin (n + 1) → EuclideanSpace ℝ (Fin 3)) {T_seg : Fin n → ℝ} (hT : ∀ j : Fin n, 0 < T_seg j)
    (t : ℝ) :
    piecewiseQuinticTraj Γ T_seg t ∈ ⋃ j : Fin n, segment ℝ (Γ j.castSucc) (Γ j.succ) := by
  classical
  by_cases hex : ∃ j : Fin n, t ∈ Icc (segmentStartTime T_seg j)
      (segmentStartTime T_seg j + T_seg j)
  · rcases hex with ⟨j, hj⟩
    rw [piecewiseQuinticTraj_eq_on_segment Γ hT hj]
    exact Set.mem_iUnion.mpr ⟨j, quinticSegmentTraj_mem_segment _ _ (hT j)
      ⟨sub_nonneg.mpr hj.1, sub_le_iff_le_add'.mpr hj.2⟩⟩
  · rw [piecewiseQuinticTraj, dite_eq_right_of_eq_false (eq_false hex)]
    split_ifs
    · let j₀ : Fin n := ⟨0, hn⟩
      exact Set.mem_iUnion.mpr ⟨j₀, left_mem_segment ℝ (Γ j₀.castSucc) (Γ j₀.succ)⟩
    · let jL : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
      have hjL : jL.succ = Fin.last n := Fin.ext (by dsimp [jL]; omega)
      exact Set.mem_iUnion.mpr ⟨jL, hjL ▸ right_mem_segment ℝ (Γ jL.castSucc) (Γ jL.succ)⟩

end WaypointTrajectories

section VariationOfConstantsAndDecay

/-- `Matrix.toEuclideanCLM (𝕜 := ℝ)` intertwines matrix exponentials with operator exponentials
on `EuclideanSpace ℝ ι`. -/
theorem toEuclideanCLM_exp_smul {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ℝ)
    (A : Matrix ι ι ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (r • A)) =
      NormedSpace.exp (r • Matrix.toEuclideanCLM (𝕜 := ℝ) A) := by
  let e : Matrix ι ι ℝ ≃ₐ[ℝ] (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
    (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)).toAlgEquiv
  let eInv : (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) →L[ℝ] Matrix ι ι ℝ :=
    e.symm.toLinearEquiv.toContinuousLinearMap
  have hsum := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (e (r • A))
  have hmap : HasSum (fun n : ℕ ↦ (n.factorial : ℚ)⁻¹ • (r • A) ^ n)
      (eInv (NormedSpace.exp (e (r • A)))) := by
    have hm := hsum.map eInv eInv.continuous
    refine hm.congr_fun fun n ↦ ?_
    change (n.factorial : ℚ)⁻¹ • (r • A) ^ n = eInv ((n.factorial : ℝ)⁻¹ • (e (r • A)) ^ n)
    rw [map_smul]
    have hpow : eInv ((e (r • A)) ^ n) = (r • A) ^ n := by
      change e.symm ((e (r • A)) ^ n) = (r • A) ^ n
      rw [← map_pow e, e.symm_apply_apply]
    rw [hpow, inv_natCast_smul_eq ℚ ℝ]
  have hexp : NormedSpace.exp (r • A) = eInv (NormedSpace.exp (e (r • A))) := by
    rw [NormedSpace.exp_eq_tsum_rat]; exact hmap.tsum_eq
  have he : e (NormedSpace.exp (r • A)) = NormedSpace.exp (e (r • A)) := by
    rw [hexp]; exact e.apply_symm_apply _
  simpa only [e, StarAlgEquiv.coe_toAlgEquiv, map_smul] using he

private lemma toLp_exp_smul_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ℝ)
    (A : Matrix ι ι ℝ) (v : ι → ℝ) :
    WithLp.toLp 2 (NormedSpace.exp (r • A) *ᵥ v) =
      NormedSpace.exp (r • Matrix.toEuclideanCLM (𝕜 := ℝ) A) (WithLp.toLp 2 v) := by
  rw [← Matrix.toEuclideanCLM_toLp, toEuclideanCLM_exp_smul]

private noncomputable def toEuclideanMap (ι : Type*) [Fintype ι] :
    (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι :=
  (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toLinearMap.toContinuousLinearMap

private noncomputable def ofEuclideanMap (ι : Type*) [Fintype ι] :
    EuclideanSpace ℝ ι →L[ℝ] (ι → ℝ) :=
  (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap.toContinuousLinearMap

private noncomputable def errorForcingCLM {m : ℕ} (W₀ : Matrix (Fin m) (Fin 3) ℝ) :
    (Fin 3 × Fin 3 → ℝ) →L[ℝ] (Fin 4 × (Fin 3 × AgentIdx m) → ℝ) :=
  ({ toFun := errorForcingVec W₀
     map_add' := fun x y ↦ by
       ext ⟨r, i⟩; fin_cases r <;> simp [errorForcingVec_def, Matrix.mulVec_add]
     map_smul' := fun c x ↦ by
       ext ⟨r, i⟩; fin_cases r <;> simp [errorForcingVec_def, Matrix.mulVec_smul] } :
    (Fin 3 × Fin 3 → ℝ) →ₗ[ℝ] (Fin 4 × (Fin 3 × AgentIdx m) → ℝ)).toContinuousLinearMap

private lemma intervalIntegrable_clm_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {f : ℝ → E} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) : IntervalIntegrable (fun s ↦ L (f s)) volume a b :=
  ⟨L.integrable_comp hf.1, L.integrable_comp hf.2⟩

private lemma intervalIntegrable_exp_apply_toLp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {g : ℝ → EuclideanSpace ℝ ι} {t₀ t : ℝ} (ht : t₀ ≤ t)
    (hg : IntervalIntegrable g volume t₀ t) :
    IntervalIntegrable (fun η ↦ NormedSpace.exp ((t - η) • Matrix.toEuclideanCLM (𝕜 := ℝ) A)
      (g η)) volume t₀ t := by
  let F : ℝ → (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
    fun η ↦ NormedSpace.exp ((t - η) • Matrix.toEuclideanCLM (𝕜 := ℝ) A)
  have hF_cont : Continuous F :=
    (differentiable_exp_smul_const ℝ
      (Matrix.toEuclideanCLM (𝕜 := ℝ) A)).continuous.comp (continuous_const.sub continuous_id)
  have hg_on : IntegrableOn g (Icc t₀ t) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp hg
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc (a := t₀) (b := t)).exists_bound_of_continuousOn hF_cont.continuousOn
  have hmeas : AEStronglyMeasurable (fun η ↦ F η (g η)) (volume.restrict (Icc t₀ t)) :=
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      (hF_cont.aestronglyMeasurable.prodMk hg_on.aestronglyMeasurable)
  refine (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
    ((hg_on.norm.const_mul (max C 0)).mono' hmeas ?_)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with η hη
  calc ‖F η (g η)‖ ≤ ‖F η‖ * ‖g η‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ max C 0 * ‖g η‖ := mul_le_mul_of_nonneg_right ((hC η hη).trans (le_max_left C 0))
        (norm_nonneg _)

/-- **Repaired variation-of-constants formula (Eq. 23)**: any solution of the collective state-space
system (`hasDerivAt_collectiveError`) on `[t₀, ∞)` with locally integrable leader snap `S₄`
satisfies the Duhamel integral representation in `E_jet = X_jet - blockDiag4H W₀ *ᵥ S_jet` using
`- errorForcingVec W₀ (S₄ η)`. -/
theorem collectiveError_eq_variationOfConstants {m : ℕ} (K₁ K₂ K₃ K₄ : ℝ)
    (W₀ : Matrix (Fin m) (Fin 3) ℝ) {X_jet : ℝ → Fin 4 × (Fin 3 × AgentIdx m) → ℝ}
    {S_jet : ℝ → Fin 4 × (Fin 3 × Fin 3) → ℝ} {S₄ : ℝ → Fin 3 × Fin 3 → ℝ} {t₀ t : ℝ}
    (ht : t₀ ≤ t)
    (hX : ∀ s ≥ t₀, HasDerivAt X_jet
      (collectiveSysA K₁ K₂ K₃ K₄ W₀ *ᵥ X_jet s +
        collectiveSysB K₁ K₂ K₃ K₄ m *ᵥ S_jet s) s)
    (hS : ∀ s ≥ t₀, HasDerivAt S_jet (shiftJet4 (S_jet s) (S₄ s)) s)
    (hS₄ : ∀ T > t₀, IntervalIntegrable S₄ volume t₀ T) :
    let E_jet := fun s ↦ X_jet s - blockDiag4H W₀ *ᵥ S_jet s
    let A := collectiveSysA K₁ K₂ K₃ K₄ W₀
    E_jet t = NormedSpace.exp ((t - t₀) • A) *ᵥ E_jet t₀ -
      ∫ η in t₀..t, NormedSpace.exp ((t - η) • A) *ᵥ errorForcingVec W₀ (S₄ η) := by
  intro E_jet A
  let toE := toEuclideanMap (Fin 4 × (Fin 3 × AgentIdx m))
  let ofE := ofEuclideanMap (Fin 4 × (Fin 3 × AgentIdx m))
  let forcing : ℝ → EuclideanSpace ℝ (Fin 4 × (Fin 3 × AgentIdx m)) :=
    fun s ↦ -(toE (errorForcingVec W₀ (S₄ s)))
  let E_lp : ℝ → EuclideanSpace ℝ (Fin 4 × (Fin 3 × AgentIdx m)) := fun s ↦ toE (E_jet s)
  have hderiv : ∀ s ≥ t₀,
      HasDerivAt E_lp (Matrix.toEuclideanCLM (𝕜 := ℝ) A (E_lp s) + forcing s) s := by
    intro s hs
    have hE := hasDerivAt_collectiveError K₁ K₂ K₃ K₄ W₀ (hX s hs) (hS s hs)
    refine (toE.hasFDerivAt.comp_hasDerivAt s hE).congr_deriv ?_
    change toE (A *ᵥ E_jet s - errorForcingVec W₀ (S₄ s)) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) A (toE (E_jet s)) + -(toE (errorForcingVec W₀ (S₄ s)))
    rw [map_sub, sub_eq_add_neg]; rfl
  have hf_int : ∀ T > t₀, IntervalIntegrable forcing volume t₀ T := fun T hT ↦
    (intervalIntegrable_clm_comp toE (intervalIntegrable_clm_comp (errorForcingCLM W₀)
      (hS₄ T hT))).neg
  have hsol : ODE.IsLinearCaratheodorySolFrom (Matrix.toEuclideanCLM (𝕜 := ℝ) A) forcing t₀ E_lp :=
    ODE.IsLinearCaratheodorySolFrom.of_hasDerivAt hderiv hf_int
  have hvoc := congrArg ofE (hsol.eq_variationOfConstants ht)
  have hint_neg : IntervalIntegrable
      (fun η ↦ NormedSpace.exp ((t - η) • Matrix.toEuclideanCLM (𝕜 := ℝ) A) (forcing η))
      volume t₀ t :=
    intervalIntegrable_exp_apply_toLp A ht (hsol.intervalIntegrable ht)
  have hcomm := ofE.intervalIntegral_comp_comm hint_neg
  have hmat_integrand :
      (fun η ↦ ofE (NormedSpace.exp ((t - η) • Matrix.toEuclideanCLM (𝕜 := ℝ) A) (forcing η))) =
        fun η ↦ -(NormedSpace.exp ((t - η) • A) *ᵥ errorForcingVec W₀ (S₄ η)) := by
    ext η
    have hto : forcing η = -(WithLp.toLp 2 (errorForcingVec W₀ (S₄ η))) := rfl
    have hof : ∀ v : EuclideanSpace ℝ (Fin 4 × (Fin 3 × AgentIdx m)), ofE v = v.ofLp := fun _ ↦ rfl
    rw [hof, hto, map_neg, ← toLp_exp_smul_mulVec]; rfl
  have hlhs : ofE (E_lp t) = E_jet t := rfl
  have hinit : ofE (NormedSpace.exp ((t - t₀) • Matrix.toEuclideanCLM (𝕜 := ℝ) A)
      (E_lp t₀)) = NormedSpace.exp ((t - t₀) • A) *ᵥ E_jet t₀ := by
    have hof : ∀ v : EuclideanSpace ℝ (Fin 4 × (Fin 3 × AgentIdx m)), ofE v = v.ofLp := fun _ ↦ rfl
    have hto : E_lp t₀ = WithLp.toLp 2 (E_jet t₀) := rfl
    rw [hof, hto, ← toLp_exp_smul_mulVec]
  rw [map_add, hlhs, hinit, ← hcomm, hmat_integrand, intervalIntegral.integral_neg,
    ← sub_eq_add_neg] at hvoc
  exact hvoc

/-- Zero-initial-error specialization of `collectiveError_eq_variationOfConstants`, recovering the
repaired form of Eq. (23). -/
theorem collectiveError_eq_variationOfConstants_zero_init {m : ℕ} (K₁ K₂ K₃ K₄ : ℝ)
    (W₀ : Matrix (Fin m) (Fin 3) ℝ) {X_jet : ℝ → Fin 4 × (Fin 3 × AgentIdx m) → ℝ}
    {S_jet : ℝ → Fin 4 × (Fin 3 × Fin 3) → ℝ} {S₄ : ℝ → Fin 3 × Fin 3 → ℝ} {t₀ t : ℝ}
    (ht : t₀ ≤ t) (h0 : X_jet t₀ = blockDiag4H W₀ *ᵥ S_jet t₀)
    (hX : ∀ s ≥ t₀, HasDerivAt X_jet
      (collectiveSysA K₁ K₂ K₃ K₄ W₀ *ᵥ X_jet s +
        collectiveSysB K₁ K₂ K₃ K₄ m *ᵥ S_jet s) s)
    (hS : ∀ s ≥ t₀, HasDerivAt S_jet (shiftJet4 (S_jet s) (S₄ s)) s)
    (hS₄ : ∀ T > t₀, IntervalIntegrable S₄ volume t₀ T) :
    let E_jet := fun s ↦ X_jet s - blockDiag4H W₀ *ᵥ S_jet s
    let A := collectiveSysA K₁ K₂ K₃ K₄ W₀
    E_jet t = - ∫ η in t₀..t, NormedSpace.exp ((t - η) • A) *ᵥ errorForcingVec W₀ (S₄ η) := by
  have hvoc := collectiveError_eq_variationOfConstants K₁ K₂ K₃ K₄ W₀ ht hX hS hS₄
  have hE0 : X_jet t₀ - blockDiag4H W₀ *ᵥ S_jet t₀ = 0 := sub_eq_zero.mpr h0
  simpa [hE0] using hvoc

end VariationOfConstantsAndDecay

section ErrorDecayAndSafety

/-- Individual agent position tracking error norm is bounded by the full collective error-jet
Euclidean norm. -/
theorem agentPosError_norm_le_errorJet_norm {m : ℕ} (a : AgentIdx m)
    {r_err : EuclideanSpace ℝ (Fin 3)} {E : Fin 4 × (Fin 3 × AgentIdx m) → ℝ}
    (h : ∀ c : Fin 3, r_err c = E (0, (c, a))) :
    ‖r_err‖ ≤ ‖WithLp.toLp 2 E‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_four]
  have h0 : ∑ c : Fin 3, r_err c ^ 2 ≤ ∑ c : Fin 3, ∑ b : AgentIdx m, E (0, (c, b)) ^ 2 := by
    refine Finset.sum_le_sum fun c _ ↦ ?_
    rw [h c]
    exact Finset.single_le_sum (f := fun b : AgentIdx m ↦ E (0, (c, b)) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a)
  have hrem : 0 ≤ (∑ c : Fin 3, ∑ b : AgentIdx m, E (1, (c, b)) ^ 2) +
      (∑ c : Fin 3, ∑ b : AgentIdx m, E (2, (c, b)) ^ 2) +
      (∑ c : Fin 3, ∑ b : AgentIdx m, E (3, (c, b)) ^ 2) :=
    add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

/-- Uniform linear operator bound `‖toLp 2 (errorForcingVec W₀ s₄)‖ ≤ C_H * ‖toLp 2 s₄‖`. -/
theorem exists_bound_errorForcingVec {m : ℕ} (W₀ : Matrix (Fin m) (Fin 3) ℝ) :
    ∃ C_H : ℝ, 0 < C_H ∧ ∀ s₄ : Fin 3 × Fin 3 → ℝ,
      ‖WithLp.toLp 2 (errorForcingVec W₀ s₄)‖ ≤ C_H * ‖WithLp.toLp 2 s₄‖ := by
  let L_H : EuclideanSpace ℝ (Fin 3 × Fin 3) →L[ℝ]
      EuclideanSpace ℝ (Fin 4 × (Fin 3 × AgentIdx m)) :=
    (toEuclideanMap _).comp ((errorForcingCLM W₀).comp (ofEuclideanMap _))
  refine ⟨‖L_H‖ + 1, by positivity, fun s₄ ↦ ?_⟩
  have hle : ‖L_H (WithLp.toLp 2 s₄)‖ ≤ ‖L_H‖ * ‖WithLp.toLp 2 s₄‖ := L_H.le_opNorm _
  have hgrow : ‖L_H‖ * ‖WithLp.toLp 2 s₄‖ ≤ (‖L_H‖ + 1) * ‖WithLp.toLp 2 s₄‖ :=
    mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  change ‖L_H (WithLp.toLp 2 s₄)‖ ≤ (‖L_H‖ + 1) * ‖WithLp.toLp 2 s₄‖
  exact hle.trans hgrow

/-- Leader 4-jet along a quintic segment between `Γ₀, Γ₁ : Fin 3 → ℝ³` over duration `T_j`. -/
noncomputable def quinticLeaderSJet (Γ₀ Γ₁ : Fin 3 → EuclideanSpace ℝ (Fin 3)) (T_j t : ℝ) :
    Fin 4 × (Fin 3 × Fin 3) → ℝ :=
  fun (r, (c, j)) ↦ match r with
    | 0 => quinticSegmentTraj (Γ₀ j) (Γ₁ j) T_j t c
    | 1 => quinticSegmentVel (Γ₀ j) (Γ₁ j) T_j t c
    | 2 => quinticSegmentAccel (Γ₀ j) (Γ₁ j) T_j t c
    | 3 => quinticSegmentJerk (Γ₀ j) (Γ₁ j) T_j t c

/-- Leader 4th-derivative (snap) vector along a quintic segment over duration `T_j`. -/
noncomputable def quinticLeaderS₄ (Γ₀ Γ₁ : Fin 3 → EuclideanSpace ℝ (Fin 3)) (T_j t : ℝ) :
    Fin 3 × Fin 3 → ℝ :=
  fun (c, j) ↦ quinticSegmentSnap (Γ₀ j) (Γ₁ j) T_j t c

lemma quinticLeaderS₄_def (Γ₀ Γ₁ : Fin 3 → EuclideanSpace ℝ (Fin 3)) (T_j t : ℝ) :
    quinticLeaderS₄ Γ₀ Γ₁ T_j t = fun (c, j) ↦ quinticSegmentSnap (Γ₀ j) (Γ₁ j) T_j t c := by rfl

@[simp, grind =] lemma quinticLeaderS₄_apply (Γ₀ Γ₁ : Fin 3 → EuclideanSpace ℝ (Fin 3))
    (T_j t : ℝ) (c j : Fin 3) :
    quinticLeaderS₄ Γ₀ Γ₁ T_j t (c, j) = quinticSegmentSnap (Γ₀ j) (Γ₁ j) T_j t c := by rfl

/-- Time derivative of `quinticLeaderSJet Γ₀ Γ₁ T_j` equals
`shiftJet4 (quinticLeaderSJet ...) (quinticLeaderS₄ ...)` when `T_j ≠ 0`. -/
theorem hasDerivAt_quinticLeaderSJet (Γ₀ Γ₁ : Fin 3 → EuclideanSpace ℝ (Fin 3)) {T_j : ℝ}
    (hT : T_j ≠ 0) (t : ℝ) :
    HasDerivAt (quinticLeaderSJet Γ₀ Γ₁ T_j)
      (shiftJet4 (quinticLeaderSJet Γ₀ Γ₁ T_j t) (quinticLeaderS₄ Γ₀ Γ₁ T_j t)) t := by
  refine hasDerivAt_pi.2 fun ⟨r, c, j⟩ ↦ ?_
  let projC : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) c).comp (ofEuclideanMap (Fin 3))
  fin_cases r
  · exact (projC.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_quinticSegmentTraj (Γ₀ j) (Γ₁ j) hT t)).congr_deriv
      (by dsimp; rw [shiftJet4_apply_zero]; rfl)
  · exact (projC.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_quinticSegmentVel (Γ₀ j) (Γ₁ j) hT t)).congr_deriv
      (by dsimp; rw [shiftJet4_apply_one]; rfl)
  · exact (projC.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_quinticSegmentAccel (Γ₀ j) (Γ₁ j) hT t)).congr_deriv
      (by dsimp; rw [shiftJet4_apply_two]; rfl)
  · exact (projC.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_quinticSegmentJerk (Γ₀ j) (Γ₁ j) T_j t)).congr_deriv
      (by dsimp; rw [shiftJet4_apply_three]; rfl)

/-- Continuity of `quinticLeaderS₄ Γ₀ Γ₁ T_j` on `ℝ`. -/
theorem continuous_quinticLeaderS₄ (Γ₀ Γ₁ : Fin 3 → EuclideanSpace ℝ (Fin 3)) (T_j : ℝ) :
    Continuous (quinticLeaderS₄ Γ₀ Γ₁ T_j) := by
  refine continuous_pi fun ⟨c, j⟩ ↦ ?_
  change Continuous fun t ↦ quinticBlendSnap T_j t * (Γ₁ j - Γ₀ j) c
  exact ((continuous_const.mul continuous_id).sub continuous_const).mul continuous_const

/-- Continuity of the `EuclideanSpace` forcing vector along a quintic segment. -/
theorem continuous_toLp_errorForcing_quintic {m : ℕ} (W₀ : Matrix (Fin m) (Fin 3) ℝ)
    (Γ₀ Γ₁ : Fin 3 → EuclideanSpace ℝ (Fin 3)) (T_j : ℝ) :
    Continuous (fun s ↦
      WithLp.toLp 2 (errorForcingVec W₀ (quinticLeaderS₄ Γ₀ Γ₁ T_j s))) :=
  (toEuclideanMap _).continuous.comp
    ((errorForcingCLM W₀).continuous.comp (continuous_quinticLeaderS₄ Γ₀ Γ₁ T_j))

/-- `O(T_j⁻⁴)` Euclidean-norm bound on `quinticLeaderS₄ Γ₀ Γ₁ T_j t` for `t ∈ [0, T_j]`. -/
theorem norm_toLp_quinticLeaderS₄_le (Γ₀ Γ₁ : Fin 3 → EuclideanSpace ℝ (Fin 3)) {T_j t : ℝ}
    (hT : 0 < T_j) (ht : t ∈ Icc 0 T_j) :
    ‖WithLp.toLp 2 (quinticLeaderS₄ Γ₀ Γ₁ T_j t)‖ ≤
      (360 / T_j ^ 4) * Real.sqrt (∑ j : Fin 3, dist (Γ₀ j) (Γ₁ j) ^ 2) := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), EuclideanSpace.real_norm_sq_eq]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hsnap := norm_quinticSegmentSnap_le (Γ₀ j) (Γ₁ j) hT ht
  have hsq : ‖quinticSegmentSnap (Γ₀ j) (Γ₁ j) T_j t‖ ^ 2 ≤
      ((360 / T_j ^ 4) * dist (Γ₀ j) (Γ₁ j)) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (quinticSegmentSnap (Γ₀ j) (Γ₁ j) T_j t),
      show 0 ≤ (360 / T_j ^ 4) * dist (Γ₀ j) (Γ₁ j) by positivity]) hsnap
  rw [EuclideanSpace.real_norm_sq_eq] at hsq
  simpa only [quinticLeaderS₄, mul_pow] using hsq

/-- Exponential ISS bound for `collectiveSysA` on finite intervals `[t₀, t]` under the minimal
quartic Routh–Hurwitz gains. -/
theorem exists_iss_bound_collectiveSysA {m : ℕ} {K₁ K₂ K₃ K₄ : ℝ}
    (W₀ : Matrix (Fin m) (Fin 3) ℝ)
    (hRH : 0 < K₁ ∧ 0 < K₃ ∧ 0 < K₄ ∧ K₁ ^ 2 * K₄ < (K₁ * K₂ - K₃) * K₃) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧
      ∀ (E_jet : ℝ → Fin 4 × (Fin 3 × AgentIdx m) → ℝ)
        (g : ℝ → Fin 4 × (Fin 3 × AgentIdx m) → ℝ) (t₀ t M : ℝ),
        ODE.IsLinearCaratheodorySolFrom
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (collectiveSysA K₁ K₂ K₃ K₄ W₀))
          (fun s ↦ WithLp.toLp 2 (g s)) t₀ (fun s ↦ WithLp.toLp 2 (E_jet s)) →
        t₀ ≤ t → 0 ≤ M → (∀ s ∈ Icc t₀ t, ‖WithLp.toLp 2 (g s)‖ ≤ M) →
        ‖WithLp.toLp 2 (E_jet t)‖ ≤
          C * Real.exp (-α * (t - t₀)) * ‖WithLp.toLp 2 (E_jet t₀)‖ + (C / α) * M := by
  have hHurwitz :
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (collectiveSysA K₁ K₂ K₃ K₄ W₀)).IsHurwitzStable :=
    (Matrix.isHurwitzStable_toEuclideanCLM_iff (collectiveSysA K₁ K₂ K₃ K₄ W₀)).mpr
      ((isHurwitzStable_collectiveSysA_iff K₁ K₂ K₃ K₄ W₀).mpr hRH)
  obtain ⟨C, α, hC, hα, hiss⟩ := ODE.exists_iss_bound_of_isHurwitzStable hHurwitz
  exact ⟨C, α, hC, hα, fun E_jet g t₀ t M hsol ht hM hgM ↦
    hiss (fun s ↦ WithLp.toLp 2 (E_jet s)) (fun s ↦ WithLp.toLp 2 (g s)) t₀ t M hsol ht hM
      (ae_restrict_of_forall_mem measurableSet_Icc hgM)⟩

private lemma agent_pos_error_norm_le_of_desiredStack {m : ℕ}
    (W₀ : Matrix (Fin m) (Fin 3) ℝ) (rLd : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 3))
    (X_jet : ℝ → Fin 4 × (Fin 3 × AgentIdx m) → ℝ)
    (S_jet : ℝ → Fin 4 × (Fin 3 × Fin 3) → ℝ) (t : ℝ)
    (hS0 : (fun k ↦ S_jet t (0, k)) = leaderDesiredStack rLd t) (a : AgentIdx m) :
    let r : AgentIdx m → ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun b s ↦ WithLp.toLp 2 fun c ↦ X_jet s (0, (c, b))
    let r_d : AgentIdx m → ℝ → EuclideanSpace ℝ (Fin 3) :=
      Sum.elim rLd (followerDesiredPos (fun x y ↦ W₀ x y) rLd)
    ‖r a t - r_d a t‖ ≤ ‖WithLp.toLp 2 (X_jet t - blockDiag4H W₀ *ᵥ S_jet t)‖ := by
  refine agentPosError_norm_le_errorJet_norm a fun c ↦ ?_
  have hvec := desiredConcatVec_leaderDesiredStack W₀ rLd t
  simp only [Pi.sub_apply, WithLp.ofLp_sub, blockDiag4H_mulVec, hS0, ← desiredConcatVec_def]
  rcases a with j | i
  · simp [Sum.elim_inl, hvec.1 c j]
  · simp [Sum.elim_inr, hvec.2 c i]

/-- **Hurwitz `O(T_j⁻⁴)` tracking error decay along a quintic segment**: under minimal quartic
Routh–Hurwitz gains, there exist `C₀, C_err, α > 0` (independent of `T_j > 0`, trajectory
`X_jet`, and `t ∈ [0, T_j]`) such that every solution of the collective state-space dynamics on
`[0, ∞)` tracking `quinticLeaderSJet Γ₀ Γ₁ T_j` satisfies
`‖r a t - r_d a t‖ ≤ C₀ * exp (-α * t) * ‖toLp 2 (E_jet 0)‖ + C_err / T_j ^ 4` on `[0, T_j]`. -/
theorem exists_trackingError_decay_quintic {m : ℕ} {K₁ K₂ K₃ K₄ : ℝ}
    (W₀ : Matrix (Fin m) (Fin 3) ℝ) (Γ₀ Γ₁ : Fin 3 → EuclideanSpace ℝ (Fin 3))
    (hRH : 0 < K₁ ∧ 0 < K₃ ∧ 0 < K₄ ∧ K₁ ^ 2 * K₄ < (K₁ * K₂ - K₃) * K₃) :
    ∃ C₀ C_err α : ℝ, 0 < C₀ ∧ 0 < C_err ∧ 0 < α ∧
      ∀ (T_j : ℝ), 0 < T_j →
        ∀ (X_jet : ℝ → Fin 4 × (Fin 3 × AgentIdx m) → ℝ),
          (∀ t ≥ (0 : ℝ), HasDerivAt X_jet
            (collectiveSysA K₁ K₂ K₃ K₄ W₀ *ᵥ X_jet t +
              collectiveSysB K₁ K₂ K₃ K₄ m *ᵥ quinticLeaderSJet Γ₀ Γ₁ T_j t) t) →
          let E_jet := fun s ↦ X_jet s - blockDiag4H W₀ *ᵥ quinticLeaderSJet Γ₀ Γ₁ T_j s
          let rLd := fun j s ↦ quinticSegmentTraj (Γ₀ j) (Γ₁ j) T_j s
          let r : AgentIdx m → ℝ → EuclideanSpace ℝ (Fin 3) :=
            fun a s ↦ WithLp.toLp 2 fun c ↦ X_jet s (0, (c, a))
          let r_d : AgentIdx m → ℝ → EuclideanSpace ℝ (Fin 3) :=
            Sum.elim rLd (followerDesiredPos (fun a b ↦ W₀ a b) rLd)
          ∀ t ∈ Icc 0 T_j, ∀ a : AgentIdx m,
            ‖r a t - r_d a t‖ ≤ ‖WithLp.toLp 2 (E_jet t)‖ ∧
            ‖WithLp.toLp 2 (E_jet t)‖ ≤
              C₀ * Real.exp (-α * t) * ‖WithLp.toLp 2 (E_jet 0)‖ + C_err / T_j ^ 4 := by
  obtain ⟨C_iss, α, hC, hα, hiss⟩ := exists_iss_bound_collectiveSysA W₀ hRH
  obtain ⟨C_H, hCH, hFH⟩ := exists_bound_errorForcingVec W₀
  let DΓ : ℝ := Real.sqrt (∑ j : Fin 3, dist (Γ₀ j) (Γ₁ j) ^ 2)
  refine ⟨C_iss, (C_iss / α) * (C_H * 360 * (DΓ + 1)), α, hC, by positivity, hα,
    fun T_j hT X_jet hX t ht a ↦ ?_⟩
  dsimp only
  let E_jet := fun s ↦ X_jet s - blockDiag4H W₀ *ᵥ quinticLeaderSJet Γ₀ Γ₁ T_j s
  let rLd := fun j s ↦ quinticSegmentTraj (Γ₀ j) (Γ₁ j) T_j s
  let r : AgentIdx m → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun b s ↦ WithLp.toLp 2 fun c ↦ X_jet s (0, (c, b))
  let r_d : AgentIdx m → ℝ → EuclideanSpace ℝ (Fin 3) :=
    Sum.elim rLd (followerDesiredPos (fun a b ↦ W₀ a b) rLd)
  let toE := toEuclideanMap (Fin 4 × (Fin 3 × AgentIdx m))
  let g_err : ℝ → Fin 4 × (Fin 3 × AgentIdx m) → ℝ :=
    fun s ↦ -(errorForcingVec W₀ (quinticLeaderS₄ Γ₀ Γ₁ T_j s))
  have hderiv : ∀ s ≥ (0 : ℝ), HasDerivAt (fun τ ↦ toE (E_jet τ))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (collectiveSysA K₁ K₂ K₃ K₄ W₀) (toE (E_jet s)) +
        toE (g_err s)) s := fun s hs ↦ by
    have hE := hasDerivAt_collectiveError K₁ K₂ K₃ K₄ W₀ (hX s hs)
      (hasDerivAt_quinticLeaderSJet Γ₀ Γ₁ hT.ne' s)
    refine (toE.hasFDerivAt.comp_hasDerivAt s hE).congr_deriv ?_
    change toE (collectiveSysA K₁ K₂ K₃ K₄ W₀ *ᵥ E_jet s -
        errorForcingVec W₀ (quinticLeaderS₄ Γ₀ Γ₁ T_j s)) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (collectiveSysA K₁ K₂ K₃ K₄ W₀) (toE (E_jet s)) +
        toE (g_err s)
    rw [map_sub, sub_eq_add_neg]; rfl
  have hg_cont : Continuous (fun s ↦ toE (g_err s)) :=
    ((toE.continuous.comp (errorForcingCLM W₀).continuous).comp
      (continuous_quinticLeaderS₄ Γ₀ Γ₁ T_j)).neg
  have hsol : ODE.IsLinearCaratheodorySolFrom
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (collectiveSysA K₁ K₂ K₃ K₄ W₀))
      (fun s ↦ toE (g_err s)) 0 (fun τ ↦ toE (E_jet τ)) :=
    ODE.IsLinearCaratheodorySolFrom.of_hasDerivAt hderiv
      fun T _ ↦ hg_cont.intervalIntegrable 0 T
  let M : ℝ := (C_H * 360 * (DΓ + 1)) / T_j ^ 4
  have hM : 0 ≤ M := by positivity
  have hgM : ∀ s ∈ Icc 0 t, ‖WithLp.toLp 2 (g_err s)‖ ≤ M := fun s hs ↦ by
    have hsT : s ∈ Icc 0 T_j := ⟨hs.1, hs.2.trans ht.2⟩
    calc ‖WithLp.toLp 2 (g_err s)‖
        = ‖WithLp.toLp 2 (errorForcingVec W₀ (quinticLeaderS₄ Γ₀ Γ₁ T_j s))‖ := by
          simp [g_err, WithLp.toLp_neg, norm_neg]
      _ ≤ C_H * ‖WithLp.toLp 2 (quinticLeaderS₄ Γ₀ Γ₁ T_j s)‖ := hFH _
      _ ≤ C_H * ((360 / T_j ^ 4) * DΓ) :=
          mul_le_mul_of_nonneg_left (norm_toLp_quinticLeaderS₄_le Γ₀ Γ₁ hT hsT) hCH.le
      _ ≤ M := by
          dsimp [M]; rw [div_mul_eq_mul_div, mul_div_assoc', ← mul_assoc]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity)
  have hiss_t := hiss E_jet g_err 0 t M hsol ht.1 hM hgM
  have h_pos_le : ‖r a t - r_d a t‖ ≤ ‖WithLp.toLp 2 (E_jet t)‖ :=
    agent_pos_error_norm_le_of_desiredStack W₀ rLd X_jet (quinticLeaderSJet Γ₀ Γ₁ T_j) t
      (by ext ⟨c, j⟩; simp [quinticLeaderSJet, leaderDesiredStack_apply, rLd]) a
  refine ⟨h_pos_le, ?_⟩
  simpa only [sub_zero, M, mul_div_assoc'] using hiss_t

end ErrorDecayAndSafety

attribute [nolint defsWithUnderscore] euclideanArcCost segmentLength totalPathLength
  linearSegmentTime segmentStartTime quinticUnit quinticBlend quinticBlendVel quinticBlendAccel
  quinticBlendJerk quinticBlendSnap quinticSegmentTraj quinticSegmentVel quinticSegmentAccel
  quinticSegmentJerk quinticSegmentSnap piecewiseQuinticTraj quinticLeaderSJet quinticLeaderS₄

end Papers.arxiv_2111_05821

end
