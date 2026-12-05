module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared Coleman, Evangelos Kranakis, Danny
   Krizanc, Oscar Morales-Ponce, "Message Delivery in the Plane by Robots with Different
   Speeds", arXiv:2109.12185, https://arxiv.org/abs/2109.12185. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Model for Planar Message Delivery by Robots with Different Speeds

Formalization of the planar face-to-face (F2F) message-delivery model ("pony express in the plane")
from Section 1.1 (`sec:model`, `main.tex:134-176`) of Jared Coleman, Evangelos Kranakis, Danny
Krizanc, and Oscar Morales-Ponce, *Message Delivery in the Plane by Robots with Different Speeds*
(`arXiv:2109.12185`).

## Main definitions

* `Plane`: the Euclidean plane `EuclideanSpace ℝ (Fin 2)` with helper constructor `mkPlane`.
* `rectDist`: the rectilinear (`L¹`) distance `|p 0 - q 0| + |p 1 - q 1|` on `Plane`.
* `Instance`: a planar message-delivery instance with source `S`, destination `D`, and `n` robots
  having initial positions and nonnegative maximum speeds.
* `IsValidTrajectory`: continuous speed-bounded robot trajectories `f : ℝ → Plane` satisfying
  `f 0 = p₀` and `d (f t) (f t') ≤ v * |t - t'|` for all `t, t' ≥ 0`.
* `DeliverySchedule`: a complete collection of valid robot trajectories together with a finite
  face-to-face handover chain transporting the message from `source` to `dest`.
* `optTime`, `optEucl`, `optRect`: optimal delivery times under a general metric `d`, Euclidean
  distance `dist`, and rectilinear distance `rectDist`.
* `OnlineAlgorithm`: causal online algorithms under F2F communication, inhabited by the
  non-cooperative Algorithm 4 (`alg4Online`, `alg4Time`).

## Main results

* `dist_le_rectDist`, `rectDist_le_sqrt_two_mul_dist`: metric comparison on `Plane`.
* `DeliverySchedule.exists_injective_carriers`: finite handover chains can be shortcut to use
  distinct robots without increasing delivery time.
* `exists_strictly_increasing_speed_chain`: handover chains under any triangle-inequality metric
  can be shortcut to use distinct robots in strictly increasing order of speed.
* `exists_schedule_of_chain_eucl`, `exists_schedule_of_chain_rect`: piecewise-linear trajectory
  realizability from handover points and times.
* `optTime_le_of_schedule`, `optEucl_nonneg`, `optRect_nonneg`, `optEucl_le_optRect`: core bounds.
-/

public section

namespace Papers.arxiv_2109_12185

/-! ### Section 1: The Euclidean Plane and Rectilinear Distance -/

/-- The Euclidean plane `ℝ²` equipped with its canonical Euclidean inner-product metric. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Construct a point `(x, y)` in `Plane`. -/
@[expose] noncomputable def mkPlane (x y : ℝ) : Plane :=
  WithLp.toLp 2 ![x, y]

/-- First coordinate of `mkPlane x y`. -/
@[simp] theorem mkPlane_zero (x y : ℝ) : mkPlane x y 0 = x := by
  simp [mkPlane]

/-- Second coordinate of `mkPlane x y`. -/
@[simp] theorem mkPlane_one (x y : ℝ) : mkPlane x y 1 = y := by
  simp [mkPlane]

/-- Extensionality for points in `Plane`. -/
theorem plane_ext {p q : Plane} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- Squared Euclidean distance on `Plane` in Cartesian coordinates. -/
theorem dist_sq_plane (p q : Plane) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

/-- Euclidean distance on `Plane` in Cartesian coordinates. -/
theorem dist_plane (p q : Plane) :
    dist p q = Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
  rw [← Real.sqrt_sq dist_nonneg, dist_sq_plane]

/-- Coordinatewise Euclidean norm squared on `Plane`. -/
theorem norm_sq_plane (p : Plane) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

/-- Coordinatewise inner product on `Plane`. -/
theorem inner_plane (p q : Plane) : inner ℝ p q = p 0 * q 0 + p 1 * q 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, mul_comm]

/-- Rectilinear (`L¹`) distance between two points in `Plane`. -/
noncomputable def rectDist (p q : Plane) : ℝ :=
  |p 0 - q 0| + |p 1 - q 1|

/-- Explicit formula for `rectDist` on `mkPlane`. -/
@[simp] theorem rectDist_mkPlane (x₁ y₁ x₂ y₂ : ℝ) :
    rectDist (mkPlane x₁ y₁) (mkPlane x₂ y₂) = |x₁ - x₂| + |y₁ - y₂| := by
  simp [rectDist]

/-- Rectilinear distance is nonnegative. -/
theorem rectDist_nonneg (p q : Plane) : 0 ≤ rectDist p q := by
  unfold rectDist
  positivity

/-- Rectilinear distance from a point to itself is zero. -/
@[simp] theorem rectDist_self (p : Plane) : rectDist p p = 0 := by
  simp [rectDist]

/-- Rectilinear distance is symmetric. -/
theorem rectDist_comm (p q : Plane) : rectDist p q = rectDist q p := by
  simp only [rectDist, abs_sub_comm]

/-- Triangle inequality for rectilinear distance. -/
theorem rectDist_triangle (p q r : Plane) : rectDist p r ≤ rectDist p q + rectDist q r := by
  unfold rectDist
  have h0 : |p 0 - r 0| ≤ |p 0 - q 0| + |q 0 - r 0| := abs_sub_le (p 0) (q 0) (r 0)
  have h1 : |p 1 - r 1| ≤ |p 1 - q 1| + |q 1 - r 1| := abs_sub_le (p 1) (q 1) (r 1)
  linarith

/-- Rectilinear distance vanishes if and only if the two points coincide. -/
theorem rectDist_eq_zero_iff (p q : Plane) : rectDist p q = 0 ↔ p = q := by
  constructor
  · intro h
    unfold rectDist at h
    have h0 : |p 0 - q 0| = 0 := by linarith [abs_nonneg (p 0 - q 0), abs_nonneg (p 1 - q 1)]
    have h1 : |p 1 - q 1| = 0 := by linarith [abs_nonneg (p 0 - q 0), abs_nonneg (p 1 - q 1)]
    exact plane_ext (sub_eq_zero.mp (abs_eq_zero.mp h0)) (sub_eq_zero.mp (abs_eq_zero.mp h1))
  · rintro rfl
    exact rectDist_self p

/-- Rectilinear distance is positively homogeneous along affine segments. -/
theorem rectDist_lineMap (p q : Plane) (a b : ℝ) :
    rectDist ((1 - a) • p + a • q) ((1 - b) • p + b • q) = |b - a| * rectDist p q := by
  unfold rectDist
  have h0 : ((1 - a) • p + a • q) 0 - ((1 - b) • p + b • q) 0 = (b - a) * (p 0 - q 0) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have h1 : ((1 - a) • p + a • q) 1 - ((1 - b) • p + b • q) 1 = (b - a) * (p 1 - q 1) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [h0, h1, abs_mul, abs_mul, mul_add]

/-- Euclidean distance is positively homogeneous along affine segments. -/
theorem dist_lineMap (p q : Plane) (a b : ℝ) :
    dist ((1 - a) • p + a • q) ((1 - b) • p + b • q) = |b - a| * dist p q := by
  have hsub : ((1 - a) • p + a • q) - ((1 - b) • p + b • q) = (b - a) • (p - q) := by
    ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, ← dist_eq_norm]

/-- Euclidean distance is bounded above by rectilinear distance. -/
theorem dist_le_rectDist (p q : Plane) : dist p q ≤ rectDist p q := by
  rw [← sq_le_sq₀ dist_nonneg (rectDist_nonneg p q), dist_sq_plane]
  unfold rectDist
  have h0 : (p 0 - q 0) ^ 2 = |p 0 - q 0| ^ 2 := (sq_abs _).symm
  have h1 : (p 1 - q 1) ^ 2 = |p 1 - q 1| ^ 2 := (sq_abs _).symm
  have hmul : 0 ≤ |p 0 - q 0| * |p 1 - q 1| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  nlinarith

/-- Rectilinear distance is bounded above by `√2` times Euclidean distance. -/
theorem rectDist_le_sqrt_two_mul_dist (p q : Plane) :
    rectDist p q ≤ Real.sqrt 2 * dist p q := by
  have hnonneg : 0 ≤ Real.sqrt 2 * dist p q := mul_nonneg (Real.sqrt_nonneg 2) dist_nonneg
  rw [← sq_le_sq₀ (rectDist_nonneg p q) hnonneg, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    dist_sq_plane]
  unfold rectDist
  have h0 : |p 0 - q 0| ^ 2 = (p 0 - q 0) ^ 2 := sq_abs _
  have h1 : |p 1 - q 1| ^ 2 = (p 1 - q 1) ^ 2 := sq_abs _
  nlinarith [sq_nonneg (|p 0 - q 0| - |p 1 - q 1|)]

/-! ### Section 2: Problem Instances, Trajectories, and F2F Delivery Schedules -/

/-- An instance of the planar message-delivery problem with `n` robots. -/
@[ext]
structure Instance (n : ℕ) where
  /-- The source point `S` where the message originates. -/
  source : Plane
  /-- The destination point `D` to which the message must be delivered. -/
  dest : Plane
  /-- Initial starting positions of the `n` robots. -/
  pos : Fin n → Plane
  /-- Maximum speeds of the `n` robots. -/
  speed : Fin n → ℝ
  /-- Every robot has a nonnegative maximum speed. -/
  speed_nonneg : ∀ i, 0 ≤ speed i

/-- A trajectory `f : ℝ → Plane` is valid for a robot starting at `p₀` with maximum speed `v` under
distance function `d` if `f 0 = p₀` and `d (f t) (f t') ≤ v * |t - t'|` for all `t, t' ≥ 0`. -/
def IsValidTrajectory (d : Plane → Plane → ℝ) (p₀ : Plane) (v : ℝ) (f : ℝ → Plane) : Prop :=
  f 0 = p₀ ∧ ∀ t t', 0 ≤ t → 0 ≤ t' → d (f t) (f t') ≤ v * |t - t'|

/-- Constructor for `IsValidTrajectory`. -/
theorem isValidTrajectory_of_bounds {d : Plane → Plane → ℝ} {p₀ : Plane} {v : ℝ} {f : ℝ → Plane}
    (h0 : f 0 = p₀) (hbound : ∀ t t', 0 ≤ t → 0 ≤ t' → d (f t) (f t') ≤ v * |t - t'|) :
    IsValidTrajectory d p₀ v f :=
  ⟨h0, hbound⟩

/-- A valid trajectory starts at `p₀` at time `0`. -/
theorem IsValidTrajectory.at_zero {d : Plane → Plane → ℝ} {p₀ : Plane} {v : ℝ} {f : ℝ → Plane}
    (hf : IsValidTrajectory d p₀ v f) : f 0 = p₀ := hf.1

/-- Speed-boundedness of a valid trajectory between any two nonnegative timestamps. -/
theorem IsValidTrajectory.dist_le {d : Plane → Plane → ℝ} {p₀ : Plane} {v : ℝ} {f : ℝ → Plane}
    (hf : IsValidTrajectory d p₀ v f) {t t' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t') :
    d (f t) (f t') ≤ v * |t - t'| := hf.2 t t' ht ht'

/-- A valid Euclidean trajectory is Lipschitz on `[0, ∞)` with constant `v.toNNReal`. -/
theorem IsValidTrajectory.lipschitzOnWith_eucl {p₀ : Plane} {v : ℝ} {f : ℝ → Plane}
    (hv : 0 ≤ v) (hf : IsValidTrajectory dist p₀ v f) :
    LipschitzOnWith v.toNNReal f (Set.Ici 0) := by
  intro t ht t' ht'
  rw [edist_dist, edist_dist]
  have hle : dist (f t) (f t') ≤ v * dist t t' := by
    simpa only [Real.dist_eq] using hf.2 t t' ht ht'
  calc
    ENNReal.ofReal (dist (f t) (f t'))
        ≤ ENNReal.ofReal (v * dist t t') := ENNReal.ofReal_le_ofReal hle
    _ = ENNReal.ofReal v * ENNReal.ofReal (dist t t') := ENNReal.ofReal_mul hv
    _ = (v.toNNReal : ENNReal) * ENNReal.ofReal (dist t t') := rfl

/-- A valid Euclidean trajectory is continuous on `[0, ∞)`. -/
theorem IsValidTrajectory.continuousOn_eucl {p₀ : Plane} {v : ℝ} {f : ℝ → Plane}
    (hv : 0 ≤ v) (hf : IsValidTrajectory dist p₀ v f) :
    ContinuousOn f (Set.Ici 0) :=
  (hf.lipschitzOnWith_eucl hv).continuousOn

/-- A valid speed-0 Euclidean trajectory starting at `p₀` stays at `p₀` for all `t ≥ 0`. -/
theorem IsValidTrajectory.eq_start_of_speed_zero {p₀ : Plane} {f : ℝ → Plane}
    (hf : IsValidTrajectory dist p₀ 0 f) {t : ℝ} (ht : 0 ≤ t) : f t = p₀ := by
  have h0 : dist (f t) (f 0) ≤ 0 := by simpa using hf.2 t 0 ht le_rfl
  have h1 : dist (f t) (f 0) = 0 := le_antisymm h0 dist_nonneg
  rw [dist_eq_zero.mp h1, hf.1]

/-- A constant trajectory staying at `p₀` is valid under any metric with `d p₀ p₀ = 0`. -/
theorem isValidTrajectory_const {d : Plane → Plane → ℝ} (hd : ∀ p, d p p = 0)
    (p₀ : Plane) {v : ℝ} (hv : 0 ≤ v) :
    IsValidTrajectory d p₀ v (fun _ ↦ p₀) := by
  refine ⟨rfl, fun t t' _ _ ↦ ?_⟩
  rw [hd p₀]
  exact mul_nonneg hv (abs_nonneg _)

/-- A valid rectilinear trajectory is also a valid Euclidean trajectory with the same speed. -/
theorem IsValidTrajectory.to_eucl {p₀ : Plane} {v : ℝ} {f : ℝ → Plane}
    (hf : IsValidTrajectory rectDist p₀ v f) :
    IsValidTrajectory dist p₀ v f :=
  ⟨hf.1, fun t t' ht ht' ↦ le_trans (dist_le_rectDist _ _) (hf.2 t t' ht ht')⟩

/-- A valid Euclidean trajectory slowed down by a factor of `√2` (time-rescaled `t ↦ f (t / √2)`)
is a valid rectilinear trajectory with the same speed. -/
theorem IsValidTrajectory.scale_sqrt_two_rect {p₀ : Plane} {v : ℝ} {f : ℝ → Plane}
    (hf : IsValidTrajectory dist p₀ v f) :
    IsValidTrajectory rectDist p₀ v (fun t ↦ f (t / Real.sqrt 2)) := by
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨by simp [hf.1], fun t t' ht ht' ↦ ?_⟩
  calc
    rectDist (f (t / Real.sqrt 2)) (f (t' / Real.sqrt 2))
        ≤ Real.sqrt 2 * dist (f (t / Real.sqrt 2)) (f (t' / Real.sqrt 2)) :=
      rectDist_le_sqrt_two_mul_dist _ _
    _ ≤ Real.sqrt 2 * (v * |t / Real.sqrt 2 - t' / Real.sqrt 2|) := by
      gcongr
      exact hf.2 _ _ (div_nonneg ht hsq2.le) (div_nonneg ht' hsq2.le)
    _ = v * |t - t'| := by
      rw [← sub_div, abs_div, abs_of_pos hsq2]
      field_simp [hsq2.ne']

/-- A complete face-to-face message-delivery schedule for an instance `I` under distance `d`.
Each robot follows a valid speed-bounded trajectory, and a finite sequence of `k ≥ 1` carrier legs
transfers the message from `I.source` to `I.dest` via co-located handovers. -/
structure DeliverySchedule (d : Plane → Plane → ℝ) {n : ℕ} (I : Instance n) where
  /-- Robot trajectories indexed by robot `i : Fin n` and time `t : ℝ`. -/
  traj : Fin n → ℝ → Plane
  /-- Every robot obeys its starting position and speed bound. -/
  valid_traj : ∀ i, IsValidTrajectory d (I.pos i) (I.speed i) (traj i)
  /-- Number of message-carrying legs. -/
  hops : ℕ
  /-- At least one carrier leg is required to pick up at `S` and deliver to `D`. -/
  hops_pos : 0 < hops
  /-- Robot carrying the message during each leg `j : Fin hops`. -/
  carriers : Fin hops → Fin n
  /-- Nondecreasing handover timestamps `t₀ ≤ t₁ ≤ ... ≤ t_hops`. -/
  times : Fin (hops + 1) → ℝ
  /-- Pickup time is nonnegative. -/
  t0_nonneg : 0 ≤ times 0
  /-- Handover timestamps are nondecreasing. -/
  times_mono : Monotone times
  /-- First carrier picks up the message at `I.source` at time `times 0`. -/
  pickup : traj (carriers ⟨0, hops_pos⟩) (times 0) = I.source
  /-- Consecutive carriers are co-located at each handover time `times (j + 1)`. -/
  handover : ∀ (j : ℕ) (hj : j + 1 < hops),
    traj (carriers ⟨j, Nat.lt_of_succ_lt hj⟩) (times ⟨j + 1, Nat.lt_succ_of_lt hj⟩) =
      traj (carriers ⟨j + 1, hj⟩) (times ⟨j + 1, Nat.lt_succ_of_lt hj⟩)
  /-- Final carrier delivers the message at `I.dest` at time `times hops`. -/
  deliver : traj (carriers ⟨hops - 1, Nat.sub_lt hops_pos Nat.one_pos⟩)
    (times ⟨hops, Nat.lt_succ_self hops⟩) = I.dest

/-- Total delivery time of a schedule. -/
def DeliverySchedule.totalTime {d : Plane → Plane → ℝ} {n : ℕ} {I : Instance n}
    (s : DeliverySchedule d I) : ℝ :=
  s.times ⟨s.hops, Nat.lt_succ_self s.hops⟩

/-- Characterization of `totalTime` as the final timestamp `s.times ⟨s.hops, _⟩`. -/
theorem DeliverySchedule.totalTime_eq {d : Plane → Plane → ℝ} {n : ℕ} {I : Instance n}
    (s : DeliverySchedule d I) :
    s.totalTime = s.times ⟨s.hops, Nat.lt_succ_self s.hops⟩ := by
  rfl

/-- Every timestamp in a delivery schedule is at most `s.totalTime`. -/
theorem DeliverySchedule.time_le_totalTime {d : Plane → Plane → ℝ} {n : ℕ} {I : Instance n}
    (s : DeliverySchedule d I) (j : Fin (s.hops + 1)) : s.times j ≤ s.totalTime :=
  s.times_mono (Fin.le_last j)

/-- The final carrier is at `I.dest` at time `s.totalTime`. -/
theorem DeliverySchedule.deliver_at_totalTime {d : Plane → Plane → ℝ} {n : ℕ} {I : Instance n}
    (s : DeliverySchedule d I) :
    s.traj (s.carriers ⟨s.hops - 1, Nat.sub_lt s.hops_pos Nat.one_pos⟩) s.totalTime = I.dest :=
  s.deliver

/-- The `j`-th handover point (`q 0 = S`, `q hops = D`) of a delivery schedule. -/
def DeliverySchedule.point {d : Plane → Plane → ℝ} {n : ℕ} {I : Instance n}
    (s : DeliverySchedule d I) (j : Fin (s.hops + 1)) : Plane :=
  if h : j.val < s.hops then
    s.traj (s.carriers ⟨j.val, h⟩) (s.times j)
  else
    I.dest

/-- Every timestamp in a delivery schedule is nonnegative. -/
theorem DeliverySchedule.time_nonneg {d : Plane → Plane → ℝ} {n : ℕ} {I : Instance n}
    (s : DeliverySchedule d I) (j : Fin (s.hops + 1)) : 0 ≤ s.times j :=
  le_trans s.t0_nonneg (s.times_mono (Fin.zero_le j))

/-- The total delivery time of any schedule is nonnegative. -/
theorem DeliverySchedule.totalTime_nonneg {d : Plane → Plane → ℝ} {n : ℕ} {I : Instance n}
    (s : DeliverySchedule d I) : 0 ≤ s.totalTime :=
  s.time_nonneg _

/-- The initial point of a schedule is `I.source`. -/
theorem DeliverySchedule.point_zero {d : Plane → Plane → ℝ} {n : ℕ} {I : Instance n}
    (s : DeliverySchedule d I) : s.point 0 = I.source := by
  unfold DeliverySchedule.point
  simp [s.hops_pos, s.pickup]

/-- The final point of a schedule is `I.dest`. -/
theorem DeliverySchedule.point_last {d : Plane → Plane → ℝ} {n : ℕ} {I : Instance n}
    (s : DeliverySchedule d I) : s.point ⟨s.hops, Nat.lt_succ_self s.hops⟩ = I.dest := by
  unfold DeliverySchedule.point
  simp

/-- At the start of leg `j`, carrier `j` is located at `s.point j`. -/
theorem DeliverySchedule.traj_start_eq_point {d : Plane → Plane → ℝ} {n : ℕ} {I : Instance n}
    (s : DeliverySchedule d I) (j : Fin s.hops) :
    s.traj (s.carriers j) (s.times j.castSucc) = s.point j.castSucc := by
  unfold DeliverySchedule.point
  simp [j.isLt]

/-- At the end of leg `j`, carrier `j` is located at `s.point j.succ`. -/
theorem DeliverySchedule.traj_end_eq_point {d : Plane → Plane → ℝ} {n : ℕ} {I : Instance n}
    (s : DeliverySchedule d I) (j : Fin s.hops) :
    s.traj (s.carriers j) (s.times j.succ) = s.point j.succ := by
  unfold DeliverySchedule.point
  by_cases hj : j.val + 1 < s.hops
  · simp only [Fin.val_succ, hj, ↓reduceDIte]
    exact s.handover j.val hj
  · have hjeq : j.val = s.hops - 1 := by omega
    have hsucc : j.succ = ⟨s.hops, Nat.lt_succ_self s.hops⟩ := by
      ext
      simp [hjeq]
      omega
    have hjfin : j = ⟨s.hops - 1, Nat.sub_lt s.hops_pos Nat.one_pos⟩ := by
      ext
      exact hjeq
    simp only [Fin.val_succ, hj, ↓reduceDIte]
    rw [hsucc, hjfin]
    exact s.deliver

/-- Distance bound from a carrier's initial position to the start of its leg `j`. -/
theorem DeliverySchedule.dist_start_le {d : Plane → Plane → ℝ} {n : ℕ} {I : Instance n}
    (s : DeliverySchedule d I) (j : Fin s.hops) :
    d (I.pos (s.carriers j)) (s.point j.castSucc) ≤
      I.speed (s.carriers j) * s.times j.castSucc := by
  have hv := (s.valid_traj (s.carriers j))
  have ht := s.time_nonneg j.castSucc
  have h := hv.2 0 (s.times j.castSucc) le_rfl ht
  rw [hv.1, s.traj_start_eq_point j, zero_sub, abs_neg, abs_of_nonneg ht] at h
  exact h

/-- Distance bound across leg `j` of a schedule. -/
theorem DeliverySchedule.dist_leg_le {d : Plane → Plane → ℝ} {n : ℕ} {I : Instance n}
    (s : DeliverySchedule d I) (j : Fin s.hops) :
    d (s.point j.castSucc) (s.point j.succ) ≤
      I.speed (s.carriers j) * (s.times j.succ - s.times j.castSucc) := by
  have hv := (s.valid_traj (s.carriers j))
  have ht1 := s.time_nonneg j.castSucc
  have ht2 := s.time_nonneg j.succ
  have hle : s.times j.castSucc ≤ s.times j.succ := s.times_mono (Fin.castSucc_le_succ j)
  have h := hv.2 (s.times j.castSucc) (s.times j.succ) ht1 ht2
  rw [s.traj_start_eq_point j, s.traj_end_eq_point j, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr hle)] at h
  exact h

/-- Distance bound from a carrier's starting position to the end of its leg `j`. -/
theorem DeliverySchedule.dist_start_end_le {d : Plane → Plane → ℝ} {n : ℕ} {I : Instance n}
    (s : DeliverySchedule d I) (j : Fin s.hops) :
    d (I.pos (s.carriers j)) (s.point j.succ) ≤ I.speed (s.carriers j) * s.times j.succ := by
  have hv := (s.valid_traj (s.carriers j))
  have ht := s.time_nonneg j.succ
  have h := hv.2 0 (s.times j.succ) le_rfl ht
  rw [hv.1, s.traj_end_eq_point j, zero_sub, abs_neg, abs_of_nonneg ht] at h
  exact h

/-- Convert a rectilinear delivery schedule directly into a Euclidean schedule of the same time. -/
def DeliverySchedule.toEucl {n : ℕ} {I : Instance n}
    (s : DeliverySchedule rectDist I) : DeliverySchedule dist I where
  traj := s.traj
  valid_traj i := (s.valid_traj i).to_eucl
  hops := s.hops
  hops_pos := s.hops_pos
  carriers := s.carriers
  times := s.times
  t0_nonneg := s.t0_nonneg
  times_mono := s.times_mono
  pickup := s.pickup
  handover := s.handover
  deliver := s.deliver

/-- `toEucl` preserves total delivery time. -/
@[simp] theorem DeliverySchedule.toEucl_totalTime {n : ℕ} {I : Instance n}
    (s : DeliverySchedule rectDist I) : s.toEucl.totalTime = s.totalTime := by
  simp [DeliverySchedule.totalTime, DeliverySchedule.toEucl]

/-- Scale a Euclidean delivery schedule by `√2` in time to obtain a rectilinear schedule. -/
noncomputable def DeliverySchedule.toRectScaleSqrtTwo {n : ℕ} {I : Instance n}
    (s : DeliverySchedule dist I) : DeliverySchedule rectDist I where
  traj i t := s.traj i (t / Real.sqrt 2)
  valid_traj i := (s.valid_traj i).scale_sqrt_two_rect
  hops := s.hops
  hops_pos := s.hops_pos
  carriers := s.carriers
  times j := Real.sqrt 2 * s.times j
  t0_nonneg := mul_nonneg (Real.sqrt_nonneg 2) s.t0_nonneg
  times_mono := fun a b hab ↦ mul_le_mul_of_nonneg_left (s.times_mono hab) (Real.sqrt_nonneg 2)
  pickup := by
    have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    simpa [mul_div_cancel_left₀ _ hsq2] using s.pickup
  handover := fun j hj ↦ by
    have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    simpa [mul_div_cancel_left₀ _ hsq2] using s.handover j hj
  deliver := by
    have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    simpa [mul_div_cancel_left₀ _ hsq2] using s.deliver

/-- `toRectScaleSqrtTwo` scales the total delivery time by `√2`. -/
@[simp] theorem DeliverySchedule.toRectScaleSqrtTwo_totalTime {n : ℕ} {I : Instance n}
    (s : DeliverySchedule dist I) :
    s.toRectScaleSqrtTwo.totalTime = Real.sqrt 2 * s.totalTime := by
  simp [DeliverySchedule.totalTime, DeliverySchedule.toRectScaleSqrtTwo]

/-! ### Section 3: Piecewise-Linear Trajectory Construction and Chain Realizability -/

/-- A piecewise-linear trajectory visiting `p₀` at `0`, `A` at `t₁`, and `B` at `t₂`, staying
constant after `t₂`. -/
noncomputable def twoSegmentTraj (p₀ A B : Plane) (t₁ t₂ : ℝ) (t : ℝ) : Plane :=
  if t ≤ 0 then p₀
  else if t ≤ t₁ then
    (1 - t / t₁) • p₀ + (t / t₁) • A
  else if t ≤ t₂ then
    (1 - (t - t₁) / (t₂ - t₁)) • A + ((t - t₁) / (t₂ - t₁)) • B
  else B

/-- Helper: piecewise-linear interpolation on `[a, b]` has Lipschitz constant `d A B / (b - a)`
when `d` is homogeneous along affine segments. -/
private theorem seg_dist_bound {d : Plane → Plane → ℝ}
    (hd_self : ∀ p, d p p = 0)
    (hd_comm : ∀ p q, d p q = d q p)
    (hd_tri : ∀ p q r, d p r ≤ d p q + d q r)
    (hd_line : ∀ p q a b, d ((1 - a) • p + a • q) ((1 - b) • p + b • q) = |b - a| * d p q)
    {p₀ A B : Plane} {v t₁ t₂ : ℝ} (hv : 0 ≤ v) (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂)
    (h1 : d p₀ A ≤ v * t₁) (h2 : d A B ≤ v * (t₂ - t₁)) :
    IsValidTrajectory d p₀ v (twoSegmentTraj p₀ A B t₁ t₂) := by
  have hval0 : twoSegmentTraj p₀ A B t₁ t₂ 0 = p₀ := by
    simp [twoSegmentTraj]
  have hclamp : ∀ t, 0 ≤ t →
      twoSegmentTraj p₀ A B t₁ t₂ t =
        if t ≤ t₁ then (1 - min t t₁ / t₁) • p₀ + (min t t₁ / t₁) • A
        else if t ≤ t₂ then
          (1 - (t - t₁) / (t₂ - t₁)) • A + ((t - t₁) / (t₂ - t₁)) • B
        else B := by
    intro t ht
    by_cases ht0 : t ≤ 0
    · have hteq : t = 0 := le_antisymm ht0 ht
      subst hteq
      simp [twoSegmentTraj, ht₁]
    · simp only [twoSegmentTraj, ht0, ↓reduceIte]
      by_cases hle : t ≤ t₁
      · simp [hle]
      · simp [hle]
  -- Check distance for `0 ≤ s ≤ t`
  have hordered : ∀ s t, 0 ≤ s → s ≤ t →
      d (twoSegmentTraj p₀ A B t₁ t₂ s) (twoSegmentTraj p₀ A B t₁ t₂ t) ≤ v * (t - s) := by
    -- Helper for `s, t ∈ [0, t₁]`
    have hseg1 : ∀ a b, 0 ≤ a → a ≤ b → b ≤ t₁ →
        d (twoSegmentTraj p₀ A B t₁ t₂ a) (twoSegmentTraj p₀ A B t₁ t₂ b) ≤ v * (b - a) := by
      intro a b ha hab hb
      by_cases ht10 : t₁ = 0
      · have ha0 : a = 0 := by linarith
        have hb0 : b = 0 := by linarith
        subst ha0; subst hb0
        simp [hd_self]
      · have ht1p : 0 < t₁ := lt_of_le_of_ne ht₁ (Ne.symm ht10)
        have hfa : twoSegmentTraj p₀ A B t₁ t₂ a = (1 - a / t₁) • p₀ + (a / t₁) • A := by
          by_cases ha0 : a ≤ 0
          · have : a = 0 := le_antisymm ha0 ha
            subst this; simp [twoSegmentTraj]
          · simp [twoSegmentTraj, ha0, le_trans hab hb]
        have hfb : twoSegmentTraj p₀ A B t₁ t₂ b = (1 - b / t₁) • p₀ + (b / t₁) • A := by
          by_cases hb0 : b ≤ 0
          · have : b = 0 := le_antisymm hb0 (le_trans ha hab)
            subst this; simp [twoSegmentTraj]
          · simp [twoSegmentTraj, hb0, hb]
        rw [hfa, hfb, hd_line, ← sub_div, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hab) ht1p.le)]
        calc
          (b - a) / t₁ * d p₀ A ≤ (b - a) / t₁ * (v * t₁) := by gcongr
          _ = v * (b - a) := by field_simp [ht1p.ne']
    -- Helper for value at `t₁`
    have hAt1 : twoSegmentTraj p₀ A B t₁ t₂ t₁ = A ∨ (t₁ = 0 ∧ d p₀ A = 0) := by
      by_cases ht10 : t₁ = 0
      · right
        refine ⟨ht10, ?_⟩
        have hle0 : d p₀ A ≤ 0 := by simpa [ht10] using h1
        have hge0 : 0 ≤ d p₀ A := by
          have := hd_tri p₀ A p₀
          rw [hd_self, hd_comm A p₀] at this
          linarith
        exact le_antisymm hle0 hge0
      · left
        have ht1p : 0 < t₁ := lt_of_le_of_ne ht₁ (Ne.symm ht10)
        simp [twoSegmentTraj, not_le.mpr ht1p, div_self ht1p.ne']
    have hft1_dist_A : d (twoSegmentTraj p₀ A B t₁ t₂ t₁) A = 0 := by
      rcases hAt1 with h | ⟨ht10, hd0⟩
      · rw [h, hd_self]
      · rw [ht10] at hval0 ⊢
        rw [hval0, hd0]
    -- Helper for `s, t ∈ [t₁, t₂]`
    have hseg2 : ∀ a b, t₁ ≤ a → a ≤ b → b ≤ t₂ →
        d (twoSegmentTraj p₀ A B t₁ t₂ a) (twoSegmentTraj p₀ A B t₁ t₂ b) ≤ v * (b - a) := by
      intro a b ha hab hb
      by_cases h12 : t₂ = t₁
      · have hae : a = t₁ := by linarith
        have hbe : b = t₁ := by linarith
        subst hae; subst hbe
        simp [hd_self]
      · have hdiffp : 0 < t₂ - t₁ := sub_pos.mpr (lt_of_le_of_ne ht₁₂ (Ne.symm h12))
        have hd_a : d (twoSegmentTraj p₀ A B t₁ t₂ a)
            ((1 - (a - t₁) / (t₂ - t₁)) • A + ((a - t₁) / (t₂ - t₁)) • B) = 0 := by
          by_cases ha1 : a ≤ t₁
          · have hae : a = t₁ := le_antisymm ha1 ha
            subst hae
            simpa using hft1_dist_A
          · have ha0 : ¬ a ≤ 0 := by linarith
            simp [twoSegmentTraj, ha0, ha1, le_trans hab hb, hd_self]
        have hd_b : d (twoSegmentTraj p₀ A B t₁ t₂ b)
            ((1 - (b - t₁) / (t₂ - t₁)) • A + ((b - t₁) / (t₂ - t₁)) • B) = 0 := by
          by_cases hb1 : b ≤ t₁
          · have hbe : b = t₁ := le_antisymm hb1 (le_trans ha hab)
            subst hbe
            simpa using hft1_dist_A
          · have hb0 : ¬ b ≤ 0 := by linarith
            simp [twoSegmentTraj, hb0, hb1, hb, hd_self]
        let pa := (1 - (a - t₁) / (t₂ - t₁)) • A + ((a - t₁) / (t₂ - t₁)) • B
        let pb := (1 - (b - t₁) / (t₂ - t₁)) • A + ((b - t₁) / (t₂ - t₁)) • B
        calc
          d (twoSegmentTraj p₀ A B t₁ t₂ a) (twoSegmentTraj p₀ A B t₁ t₂ b)
              ≤ d (twoSegmentTraj p₀ A B t₁ t₂ a) pa + d pa (twoSegmentTraj p₀ A B t₁ t₂ b) :=
            hd_tri _ _ _
          _ ≤ 0 + (d pa pb + d pb (twoSegmentTraj p₀ A B t₁ t₂ b)) := by
            rw [hd_a]
            linarith [hd_tri pa pb (twoSegmentTraj p₀ A B t₁ t₂ b)]
          _ = d pa pb := by rw [hd_comm pb _, hd_b]; ring
          _ = |(b - t₁) / (t₂ - t₁) - (a - t₁) / (t₂ - t₁)| * d A B := hd_line A B _ _
          _ = (b - a) / (t₂ - t₁) * d A B := by
            have hsub : (b - t₁) / (t₂ - t₁) - (a - t₁) / (t₂ - t₁) = (b - a) / (t₂ - t₁) := by
              ring
            rw [hsub, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hab) hdiffp.le)]
          _ ≤ (b - a) / (t₂ - t₁) * (v * (t₂ - t₁)) := by gcongr
          _ = v * (b - a) := by field_simp [hdiffp.ne']
    -- Helper for value at `t₂`
    have hft2_dist_B : d (twoSegmentTraj p₀ A B t₁ t₂ t₂) B = 0 := by
      by_cases h12 : t₂ = t₁
      · rw [h12]
        have hle0 : d A B ≤ 0 := by simpa [h12] using h2
        have hge0 : 0 ≤ d A B := by
          have := hd_tri A B A
          rw [hd_self, hd_comm B A] at this
          linarith
        have hdAB : d A B = 0 := le_antisymm hle0 hge0
        have hle := hd_tri (twoSegmentTraj p₀ A B t₁ t₁ t₁) A B
        have hge : 0 ≤ d (twoSegmentTraj p₀ A B t₁ t₁ t₁) B := by
          have := hd_tri (twoSegmentTraj p₀ A B t₁ t₁ t₁) B (twoSegmentTraj p₀ A B t₁ t₁ t₁)
          rw [hd_self, hd_comm B _] at this
          linarith
        rw [h12] at hft1_dist_A
        linarith
      · have hdiffp : 0 < t₂ - t₁ := sub_pos.mpr (lt_of_le_of_ne ht₁₂ (Ne.symm h12))
        have ht20 : ¬ t₂ ≤ 0 := by linarith
        have ht21 : ¬ t₂ ≤ t₁ := by linarith
        simp [twoSegmentTraj, ht20, ht21, div_self hdiffp.ne', hd_self]
    -- Helper for `s, t ≥ t₂`
    have hseg3 : ∀ a b, t₂ ≤ a → a ≤ b →
        d (twoSegmentTraj p₀ A B t₁ t₂ a) (twoSegmentTraj p₀ A B t₁ t₂ b) ≤ v * (b - a) := by
      intro a b ha hab
      have hda : d (twoSegmentTraj p₀ A B t₁ t₂ a) B = 0 := by
        by_cases ha2 : a ≤ t₂
        · have hae : a = t₂ := le_antisymm ha2 ha
          subst hae; exact hft2_dist_B
        · have ha0 : ¬ a ≤ 0 := by linarith
          have ha1 : ¬ a ≤ t₁ := by linarith
          simp [twoSegmentTraj, ha0, ha1, ha2, hd_self]
      have hdb : d (twoSegmentTraj p₀ A B t₁ t₂ b) B = 0 := by
        by_cases hb2 : b ≤ t₂
        · have hbe : b = t₂ := le_antisymm hb2 (le_trans ha hab)
          subst hbe; exact hft2_dist_B
        · have hb0 : ¬ b ≤ 0 := by linarith
          have hb1 : ¬ b ≤ t₁ := by linarith
          simp [twoSegmentTraj, hb0, hb1, hb2, hd_self]
      have hle : d (twoSegmentTraj p₀ A B t₁ t₂ a) (twoSegmentTraj p₀ A B t₁ t₂ b) ≤ 0 := by
        have := hd_tri (twoSegmentTraj p₀ A B t₁ t₂ a) B (twoSegmentTraj p₀ A B t₁ t₂ b)
        rw [hda, hd_comm B _, hdb] at this
        linarith
      exact le_trans hle (mul_nonneg hv (sub_nonneg.mpr hab))
    -- Glue the three regions `[0, t₁]`, `[t₁, t₂]`, `[t₂, ∞)`
    intro s t hs hst
    by_cases hs1 : s ≤ t₁
    · by_cases ht1' : t ≤ t₁
      · exact hseg1 s t hs hst ht1'
      · by_cases ht2' : t ≤ t₂
        · have h1' := hseg1 s t₁ hs hs1 le_rfl
          have h2' := hseg2 t₁ t le_rfl (le_of_not_ge ht1') ht2'
          linarith [hd_tri (twoSegmentTraj p₀ A B t₁ t₂ s) (twoSegmentTraj p₀ A B t₁ t₂ t₁)
            (twoSegmentTraj p₀ A B t₁ t₂ t)]
        · have h1' := hseg1 s t₁ hs hs1 le_rfl
          have h2' := hseg2 t₁ t₂ le_rfl ht₁₂ le_rfl
          have h3' := hseg3 t₂ t le_rfl (le_of_not_ge ht2')
          have htA := hd_tri (twoSegmentTraj p₀ A B t₁ t₂ s) (twoSegmentTraj p₀ A B t₁ t₂ t₁)
            (twoSegmentTraj p₀ A B t₁ t₂ t)
          have htB := hd_tri (twoSegmentTraj p₀ A B t₁ t₂ t₁) (twoSegmentTraj p₀ A B t₁ t₂ t₂)
            (twoSegmentTraj p₀ A B t₁ t₂ t)
          linarith
    · by_cases hs2 : s ≤ t₂
      · by_cases ht2' : t ≤ t₂
        · exact hseg2 s t (le_of_not_ge hs1) hst ht2'
        · have h2' := hseg2 s t₂ (le_of_not_ge hs1) hs2 le_rfl
          have h3' := hseg3 t₂ t le_rfl (le_of_not_ge ht2')
          linarith [hd_tri (twoSegmentTraj p₀ A B t₁ t₂ s) (twoSegmentTraj p₀ A B t₁ t₂ t₂)
            (twoSegmentTraj p₀ A B t₁ t₂ t)]
      · exact hseg3 s t (le_of_not_ge hs2) hst
  refine ⟨hval0, fun t t' ht ht' ↦ ?_⟩
  rcases le_total t t' with hle | hle
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hordered t t' ht hle
  · rw [hd_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hordered t' t ht' hle

/-- Value of `twoSegmentTraj` at `t₁` when `p₀ = A` if `t₁ = 0`. -/
theorem twoSegmentTraj_at_t1 {p₀ A B : Plane} {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁)
    (h0 : t₁ = 0 → p₀ = A) :
    twoSegmentTraj p₀ A B t₁ t₂ t₁ = A := by
  by_cases ht10 : t₁ = 0
  · rw [ht10]; simp [twoSegmentTraj, h0 ht10]
  · have ht1p : 0 < t₁ := lt_of_le_of_ne ht₁ (Ne.symm ht10)
    simp [twoSegmentTraj, not_le.mpr ht1p, div_self ht1p.ne']

/-- Value of `twoSegmentTraj` at `t₂` when `A = B` if `t₂ = t₁` and `p₀ = A` if `t₁ = 0`. -/
theorem twoSegmentTraj_at_t2 {p₀ A B : Plane} {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂)
    (h0 : t₁ = 0 → p₀ = A) (h12 : t₂ = t₁ → A = B) :
    twoSegmentTraj p₀ A B t₁ t₂ t₂ = B := by
  by_cases heq : t₂ = t₁
  · rw [heq, twoSegmentTraj_at_t1 ht₁ h0, h12 heq]
  · have hdiffp : 0 < t₂ - t₁ := sub_pos.mpr (lt_of_le_of_ne ht₁₂ (Ne.symm heq))
    have ht20 : ¬ t₂ ≤ 0 := by linarith
    have ht21 : ¬ t₂ ≤ t₁ := by linarith
    simp [twoSegmentTraj, ht20, ht21, div_self hdiffp.ne']

/-- `twoSegmentTraj` is a valid Euclidean trajectory under the natural segment distance bounds. -/
theorem isValidTrajectory_twoSegment_eucl {p₀ A B : Plane} {v t₁ t₂ : ℝ}
    (hv : 0 ≤ v) (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂)
    (h1 : dist p₀ A ≤ v * t₁) (h2 : dist A B ≤ v * (t₂ - t₁)) :
    IsValidTrajectory dist p₀ v (twoSegmentTraj p₀ A B t₁ t₂) :=
  seg_dist_bound dist_self dist_comm dist_triangle dist_lineMap hv ht₁ ht₁₂ h1 h2

/-- `twoSegmentTraj` is a valid rectilinear trajectory under the natural segment distance bounds. -/
theorem isValidTrajectory_twoSegment_rect {p₀ A B : Plane} {v t₁ t₂ : ℝ}
    (hv : 0 ≤ v) (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂)
    (h1 : rectDist p₀ A ≤ v * t₁) (h2 : rectDist A B ≤ v * (t₂ - t₁)) :
    IsValidTrajectory rectDist p₀ v (twoSegmentTraj p₀ A B t₁ t₂) :=
  seg_dist_bound rectDist_self rectDist_comm rectDist_triangle rectDist_lineMap hv ht₁ ht₁₂ h1 h2

/-- Realizability of a distinct-robot handover chain as a Euclidean `DeliverySchedule`. -/
theorem exists_schedule_of_chain_eucl {n k : ℕ} (I : Instance n) (hk : 0 < k)
    (c : Fin k → Fin n) (hc : Function.Injective c)
    (q : Fin (k + 1) → Plane) (t : Fin (k + 1) → ℝ)
    (ht0 : 0 ≤ t 0) (ht_mono : Monotone t)
    (hq0 : q 0 = I.source) (hqk : q ⟨k, Nat.lt_succ_self k⟩ = I.dest)
    (hstart : ∀ j : Fin k, dist (I.pos (c j)) (q j.castSucc) ≤ I.speed (c j) * t j.castSucc)
    (hleg : ∀ j : Fin k, dist (q j.castSucc) (q j.succ) ≤
      I.speed (c j) * (t j.succ - t j.castSucc)) :
    ∃ s : DeliverySchedule dist I, s.totalTime = t ⟨k, Nat.lt_succ_self k⟩ := by
  classical
  let f : Fin n → ℝ → Plane := fun i ↦
    if h : ∃ j : Fin k, c j = i then
      let j := Classical.choose h
      twoSegmentTraj (I.pos i) (q j.castSucc) (q j.succ) (t j.castSucc) (t j.succ)
    else
      fun _ ↦ I.pos i
  have hf_eq : ∀ j : Fin k, f (c j) =
      twoSegmentTraj (I.pos (c j)) (q j.castSucc) (q j.succ) (t j.castSucc) (t j.succ) := by
    intro j
    have hex : ∃ j' : Fin k, c j' = c j := ⟨j, rfl⟩
    simp only [f, hex, ↓reduceDIte]
    have hch : Classical.choose hex = j := hc (Classical.choose_spec hex)
    rw [hch]
  have hvalid : ∀ i, IsValidTrajectory dist (I.pos i) (I.speed i) (f i) := by
    intro i
    by_cases hex : ∃ j : Fin k, c j = i
    · obtain ⟨j, rfl⟩ := hex
      rw [hf_eq j]
      exact isValidTrajectory_twoSegment_eucl (I.speed_nonneg (c j))
        (le_trans ht0 (ht_mono (Fin.zero_le j.castSucc)))
        (ht_mono (Fin.castSucc_le_succ j)) (hstart j) (hleg j)
    · simp only [f, hex, ↓reduceDIte]
      exact isValidTrajectory_const dist_self (I.pos i) (I.speed_nonneg i)
  have hAtStart : ∀ j : Fin k, f (c j) (t j.castSucc) = q j.castSucc := by
    intro j
    rw [hf_eq j]
    refine twoSegmentTraj_at_t1 (le_trans ht0 (ht_mono (Fin.zero_le j.castSucc))) (fun h0 ↦ ?_)
    have hd : dist (I.pos (c j)) (q j.castSucc) ≤ 0 := by simpa [h0] using hstart j
    exact dist_eq_zero.mp (le_antisymm hd dist_nonneg)
  have hAtEnd : ∀ j : Fin k, f (c j) (t j.succ) = q j.succ := by
    intro j
    rw [hf_eq j]
    refine twoSegmentTraj_at_t2 (le_trans ht0 (ht_mono (Fin.zero_le j.castSucc)))
      (ht_mono (Fin.castSucc_le_succ j)) (fun h0 ↦ ?_) (fun h12 ↦ ?_)
    · have hd : dist (I.pos (c j)) (q j.castSucc) ≤ 0 := by simpa [h0] using hstart j
      exact dist_eq_zero.mp (le_antisymm hd dist_nonneg)
    · have hd : dist (q j.castSucc) (q j.succ) ≤ 0 := by simpa [h12] using hleg j
      exact dist_eq_zero.mp (le_antisymm hd dist_nonneg)
  refine ⟨⟨f, hvalid, k, hk, c, t, ht0, ht_mono, ?_, ?_, ?_⟩, rfl⟩
  · simpa [hq0] using hAtStart ⟨0, hk⟩
  · intro j hj
    have h1 := hAtEnd ⟨j, Nat.lt_of_succ_lt hj⟩
    have h2 := hAtStart ⟨j + 1, hj⟩
    exact h1.trans h2.symm
  · have hlast : (⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ : Fin k).succ =
        ⟨k, Nat.lt_succ_self k⟩ := by
      ext; simp; omega
    have h1 := hAtEnd ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
    rw [hlast, hqk] at h1
    exact h1

/-- Realizability of a distinct-robot handover chain as a rectilinear `DeliverySchedule`. -/
theorem exists_schedule_of_chain_rect {n k : ℕ} (I : Instance n) (hk : 0 < k)
    (c : Fin k → Fin n) (hc : Function.Injective c)
    (q : Fin (k + 1) → Plane) (t : Fin (k + 1) → ℝ)
    (ht0 : 0 ≤ t 0) (ht_mono : Monotone t)
    (hq0 : q 0 = I.source) (hqk : q ⟨k, Nat.lt_succ_self k⟩ = I.dest)
    (hstart : ∀ j : Fin k, rectDist (I.pos (c j)) (q j.castSucc) ≤ I.speed (c j) * t j.castSucc)
    (hleg : ∀ j : Fin k, rectDist (q j.castSucc) (q j.succ) ≤
      I.speed (c j) * (t j.succ - t j.castSucc)) :
    ∃ s : DeliverySchedule rectDist I, s.totalTime = t ⟨k, Nat.lt_succ_self k⟩ := by
  classical
  let f : Fin n → ℝ → Plane := fun i ↦
    if h : ∃ j : Fin k, c j = i then
      let j := Classical.choose h
      twoSegmentTraj (I.pos i) (q j.castSucc) (q j.succ) (t j.castSucc) (t j.succ)
    else
      fun _ ↦ I.pos i
  have hf_eq : ∀ j : Fin k, f (c j) =
      twoSegmentTraj (I.pos (c j)) (q j.castSucc) (q j.succ) (t j.castSucc) (t j.succ) := by
    intro j
    have hex : ∃ j' : Fin k, c j' = c j := ⟨j, rfl⟩
    simp only [f, hex, ↓reduceDIte]
    have hch : Classical.choose hex = j := hc (Classical.choose_spec hex)
    rw [hch]
  have hvalid : ∀ i, IsValidTrajectory rectDist (I.pos i) (I.speed i) (f i) := by
    intro i
    by_cases hex : ∃ j : Fin k, c j = i
    · obtain ⟨j, rfl⟩ := hex
      rw [hf_eq j]
      exact isValidTrajectory_twoSegment_rect (I.speed_nonneg (c j))
        (le_trans ht0 (ht_mono (Fin.zero_le j.castSucc)))
        (ht_mono (Fin.castSucc_le_succ j)) (hstart j) (hleg j)
    · simp only [f, hex, ↓reduceDIte]
      exact isValidTrajectory_const rectDist_self (I.pos i) (I.speed_nonneg i)
  have hAtStart : ∀ j : Fin k, f (c j) (t j.castSucc) = q j.castSucc := by
    intro j
    rw [hf_eq j]
    refine twoSegmentTraj_at_t1 (le_trans ht0 (ht_mono (Fin.zero_le j.castSucc))) (fun h0 ↦ ?_)
    have hd : rectDist (I.pos (c j)) (q j.castSucc) ≤ 0 := by simpa [h0] using hstart j
    exact (rectDist_eq_zero_iff _ _).mp (le_antisymm hd (rectDist_nonneg _ _))
  have hAtEnd : ∀ j : Fin k, f (c j) (t j.succ) = q j.succ := by
    intro j
    rw [hf_eq j]
    refine twoSegmentTraj_at_t2 (le_trans ht0 (ht_mono (Fin.zero_le j.castSucc)))
      (ht_mono (Fin.castSucc_le_succ j)) (fun h0 ↦ ?_) (fun h12 ↦ ?_)
    · have hd : rectDist (I.pos (c j)) (q j.castSucc) ≤ 0 := by simpa [h0] using hstart j
      exact (rectDist_eq_zero_iff _ _).mp (le_antisymm hd (rectDist_nonneg _ _))
    · have hd : rectDist (q j.castSucc) (q j.succ) ≤ 0 := by simpa [h12] using hleg j
      exact (rectDist_eq_zero_iff _ _).mp (le_antisymm hd (rectDist_nonneg _ _))
  refine ⟨⟨f, hvalid, k, hk, c, t, ht0, ht_mono, ?_, ?_, ?_⟩, rfl⟩
  · simpa [hq0] using hAtStart ⟨0, hk⟩
  · intro j hj
    have h1 := hAtEnd ⟨j, Nat.lt_of_succ_lt hj⟩
    have h2 := hAtStart ⟨j + 1, hj⟩
    exact h1.trans h2.symm
  · have hlast : (⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ : Fin k).succ =
        ⟨k, Nat.lt_succ_self k⟩ := by
      ext; simp; omega
    have h1 := hAtEnd ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
    rw [hlast, hqk] at h1
    exact h1

/-! ### Section 4: Deduplication and Monotone-Speed Shortcutting -/

/-- Any delivery schedule can be shortcut to one with injective `carriers` (using at most `n`
distinct robots) and the exact same total delivery time, keeping the same robot trajectories. -/
theorem DeliverySchedule.exists_injective_carriers {d : Plane → Plane → ℝ} {n : ℕ}
    {I : Instance n} (s : DeliverySchedule d I) :
    ∃ s' : DeliverySchedule d I,
      Function.Injective s'.carriers ∧ s'.hops ≤ n ∧ s'.totalTime = s.totalTime := by
  classical
  -- Strong induction on `s.hops`
  suffices h : ∀ m (s : DeliverySchedule d I), s.hops = m →
      ∃ s' : DeliverySchedule d I,
        Function.Injective s'.carriers ∧ s'.hops ≤ n ∧ s'.totalTime = s.totalTime from
    h s.hops s rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro s hm
    by_cases hinj : Function.Injective s.carriers
    · have hle : s.hops ≤ n := by
        simpa [Fintype.card_fin] using Fintype.card_le_of_injective s.carriers hinj
      exact ⟨s, hinj, hle, rfl⟩
    · -- Find `a < b` with `s.carriers a = s.carriers b`
      have hex : ∃ a b : Fin s.hops, a < b ∧ s.carriers a = s.carriers b := by
        simp only [Function.Injective, not_forall] at hinj
        obtain ⟨a, b, hab, hne⟩ := hinj
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ⟨a, b, hlt, hab⟩
        · exact ⟨b, a, hgt, hab.symm⟩
      obtain ⟨a, b, hab, hcab⟩ := hex
      -- Delete legs `a+1, ..., b` so new hop count is `k' = s.hops - (b - a) < s.hops`
      let k' : ℕ := s.hops - (b.val - a.val)
      have hk'_pos : 0 < k' := by omega
      have hk'_lt : k' < m := by omega
      -- Index map `idxC : Fin k' → Fin s.hops`: `j ≤ a ↦ j`, `j > a ↦ j + (b - a)`
      let idxC : Fin k' → Fin s.hops := fun j ↦
        if hj : j.val ≤ a.val then ⟨j.val, by omega⟩
        else ⟨j.val + (b.val - a.val), by omega⟩
      -- Time index map `idxT : Fin (k' + 1) → Fin (s.hops + 1)`: `j ≤ a ↦ j`, `j > a ↦ j + (b - a)`
      let idxT : Fin (k' + 1) → Fin (s.hops + 1) := fun j ↦
        if hj : j.val ≤ a.val then ⟨j.val, by omega⟩
        else ⟨j.val + (b.val - a.val), by omega⟩
      have hidxT_mono : Monotone idxT := by
        intro x y hxy
        change (idxT x).val ≤ (idxT y).val
        dsimp [idxT]
        split_ifs <;> simp <;> omega
      have hidxT0 : idxT 0 = 0 := by
        ext; simp [idxT]
      have hidxTlast : idxT ⟨k', Nat.lt_succ_self k'⟩ = ⟨s.hops, Nat.lt_succ_self s.hops⟩ := by
        ext
        have hgt : ¬ k' ≤ a.val := by omega
        simp [idxT, hgt]
        omega
      let s1 : DeliverySchedule d I :=
        { traj := s.traj
          valid_traj := s.valid_traj
          hops := k'
          hops_pos := hk'_pos
          carriers := fun j ↦ s.carriers (idxC j)
          times := fun j ↦ s.times (idxT j)
          t0_nonneg := by rw [hidxT0]; exact s.t0_nonneg
          times_mono := s.times_mono.comp hidxT_mono
          pickup := by
            have h0 : idxC ⟨0, hk'_pos⟩ = ⟨0, s.hops_pos⟩ := by
              ext; simp [idxC]
            rw [h0, hidxT0]
            exact s.pickup
          handover := fun j hj ↦ by
            by_cases hja : j + 1 ≤ a.val
            · have hja' : j ≤ a.val := by omega
              have hc1 : idxC ⟨j, Nat.lt_of_succ_lt hj⟩ = ⟨j, by omega⟩ := by
                ext; simp [idxC, hja']
              have hc2 : idxC ⟨j + 1, hj⟩ = ⟨j + 1, by omega⟩ := by
                ext; simp [idxC, hja]
              have ht : idxT ⟨j + 1, Nat.lt_succ_of_lt hj⟩ = ⟨j + 1, by omega⟩ := by
                ext; simp [idxT, hja]
              rw [hc1, hc2, ht]
              exact s.handover j (by omega)
            · by_cases hj_eq : j = a.val
              · have hc1 : idxC ⟨j, Nat.lt_of_succ_lt hj⟩ = a := by
                  ext; simp [idxC, hj_eq]
                have hc2 : idxC ⟨j + 1, hj⟩ = ⟨b.val + 1, by omega⟩ := by
                  ext; simp [idxC, hja]; omega
                have ht : idxT ⟨j + 1, Nat.lt_succ_of_lt hj⟩ = ⟨b.val + 1, by omega⟩ := by
                  ext; simp [idxT, hja]; omega
                rw [hc1, hc2, ht, hcab]
                exact s.handover b.val (by omega)
              · have hja' : ¬ j ≤ a.val := by omega
                have hc1 : idxC ⟨j, Nat.lt_of_succ_lt hj⟩ = ⟨j + (b.val - a.val), by omega⟩ := by
                  ext; simp [idxC, hja']
                have hc2 : idxC ⟨j + 1, hj⟩ = ⟨j + 1 + (b.val - a.val), by omega⟩ := by
                  ext; simp [idxC, hja]
                have ht : idxT ⟨j + 1, Nat.lt_succ_of_lt hj⟩ =
                    ⟨j + 1 + (b.val - a.val), by omega⟩ := by
                  ext; simp [idxT, hja]
                rw [hc1, hc2, ht]
                have hstep : j + (b.val - a.val) + 1 = j + 1 + (b.val - a.val) := by omega
                simpa only [hstep] using s.handover (j + (b.val - a.val)) (by omega)
          deliver := by
            rw [hidxTlast]
            by_cases hlast : k' - 1 ≤ a.val
            · have hka : k' - 1 = a.val := by omega
              have hbe : b.val = s.hops - 1 := by omega
              have hclast : idxC ⟨k' - 1, Nat.sub_lt hk'_pos Nat.one_pos⟩ = a := by
                ext; simp [idxC, hka]
              rw [hclast, hcab]
              have hbfin : b = ⟨s.hops - 1, Nat.sub_lt s.hops_pos Nat.one_pos⟩ := by
                ext; exact hbe
              rw [hbfin]
              exact s.deliver
            · have hclast : idxC ⟨k' - 1, Nat.sub_lt hk'_pos Nat.one_pos⟩ =
                  ⟨s.hops - 1, Nat.sub_lt s.hops_pos Nat.one_pos⟩ := by
                ext; simp [idxC, hlast]; omega
              rw [hclast]
              exact s.deliver }
      have hs1_time : s1.totalTime = s.totalTime := by
        change s.times (idxT ⟨k', Nat.lt_succ_self k'⟩) = s.times ⟨s.hops, Nat.lt_succ_self s.hops⟩
        rw [hidxTlast]
      obtain ⟨s', hinj', hle', ht'⟩ := ih k' hk'_lt s1 rfl
      exact ⟨s', hinj', hle', ht'.trans hs1_time⟩

/-- Any handover chain satisfying distance bounds under a metric `d` with triangle inequality can be
compressed to a chain with strictly increasing speeds (`I.speed (c j) < I.speed (c (j + 1))`), hence
distinct robots (`k' ≤ n`), without increasing total delivery time. -/
theorem exists_strictly_increasing_speed_chain {d : Plane → Plane → ℝ}
    (hd_tri : ∀ p q r, d p r ≤ d p q + d q r)
    {n : ℕ} {I : Instance n} (s : DeliverySchedule d I) :
    ∃ (k : ℕ) (_ : 0 < k) (c : Fin k → Fin n) (q : Fin (k + 1) → Plane) (t : Fin (k + 1) → ℝ),
      StrictMono (fun j ↦ I.speed (c j)) ∧
      k ≤ n ∧
      0 ≤ t 0 ∧ Monotone t ∧
      q 0 = I.source ∧ q ⟨k, Nat.lt_succ_self k⟩ = I.dest ∧
      t ⟨k, Nat.lt_succ_self k⟩ = s.totalTime ∧
      (∀ j : Fin k, d (I.pos (c j)) (q j.castSucc) ≤ I.speed (c j) * t j.castSucc) ∧
      (∀ j : Fin k, d (q j.castSucc) (q j.succ) ≤ I.speed (c j) * (t j.succ - t j.castSucc)) := by
  -- Induct on the length of a valid abstract chain
  suffices hchain : ∀ (k : ℕ) (hk : 0 < k) (c : Fin k → Fin n) (q : Fin (k + 1) → Plane)
      (t : Fin (k + 1) → ℝ),
      0 ≤ t 0 → Monotone t →
      q 0 = I.source → q ⟨k, Nat.lt_succ_self k⟩ = I.dest →
      (∀ j : Fin k, d (I.pos (c j)) (q j.castSucc) ≤ I.speed (c j) * t j.castSucc) →
      (∀ j : Fin k, d (q j.castSucc) (q j.succ) ≤ I.speed (c j) * (t j.succ - t j.castSucc)) →
      ∃ (k' : ℕ) (hk' : 0 < k') (c' : Fin k' → Fin n) (q' : Fin (k' + 1) → Plane)
          (t' : Fin (k' + 1) → ℝ),
        StrictMono (fun j ↦ I.speed (c' j)) ∧ k' ≤ n ∧
        0 ≤ t' 0 ∧ Monotone t' ∧
        q' 0 = I.source ∧ q' ⟨k', Nat.lt_succ_self k'⟩ = I.dest ∧
        t' ⟨k', Nat.lt_succ_self k'⟩ = t ⟨k, Nat.lt_succ_self k⟩ ∧
        (∀ j : Fin k', d (I.pos (c' j)) (q' j.castSucc) ≤ I.speed (c' j) * t' j.castSucc) ∧
        (∀ j : Fin k', d (q' j.castSucc) (q' j.succ) ≤
          I.speed (c' j) * (t' j.succ - t' j.castSucc)) by
    exact hchain s.hops s.hops_pos s.carriers s.point s.times s.t0_nonneg s.times_mono
      s.point_zero s.point_last s.dist_start_le s.dist_leg_le
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk c q t ht0 ht_mono hq0 hqk hstart hleg
    by_cases hsm : StrictMono (fun j ↦ I.speed (c j))
    · have hinj : Function.Injective c := fun a b hab ↦
        hsm.injective (by simp [hab])
      have hle : k ≤ n := by
        simpa [Fintype.card_fin] using Fintype.card_le_of_injective c hinj
      exact ⟨k, hk, c, q, t, hsm, hle, ht0, ht_mono, hq0, hqk, rfl, hstart, hleg⟩
    · -- There is an adjacent pair `j, j + 1` with `I.speed (c (j + 1)) ≤ I.speed (c j)`
      have hex : ∃ (j : ℕ) (hj : j + 1 < k),
          I.speed (c ⟨j + 1, hj⟩) ≤ I.speed (c ⟨j, Nat.lt_of_succ_lt hj⟩) := by
        by_contra hall
        push Not at hall
        apply hsm
        intro a b hab
        have hstep : ∀ d (ha : a.val + d < k),
            a.val < a.val + d → I.speed (c a) < I.speed (c ⟨a.val + d, ha⟩) := by
          intro d
          induction d with
          | zero => intro _ hlt; omega
          | succ d ihd =>
            intro ha _
            by_cases hd0 : d = 0
            · subst hd0
              exact hall a.val ha
            · have h1 := ihd (by omega) (by omega)
              have h2 := hall (a.val + d) (by omega)
              exact lt_trans h1 h2
        have hdiff : a.val + (b.val - a.val) = b.val := by omega
        have hb : (⟨a.val + (b.val - a.val), by omega⟩ : Fin k) = b := Fin.ext hdiff
        rw [← hb]
        exact hstep (b.val - a.val) (by omega) (by omega)
      obtain ⟨j₀, hj₀, hspd⟩ := hex
      -- Merge legs `j₀` and `j₀ + 1` into a single leg carried by `c j₀`!
      let k' : ℕ := k - 1
      have hk'_pos : 0 < k' := by omega
      have hk'_lt : k' < k := by omega
      let skipC : Fin k' → Fin k := fun j ↦
        if hj : j.val ≤ j₀ then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩
      let skipP : Fin (k' + 1) → Fin (k + 1) := fun j ↦
        if hj : j.val ≤ j₀ then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩
      have hskipP_mono : Monotone skipP := by
        intro a b hab
        change (skipP a).val ≤ (skipP b).val
        dsimp [skipP]
        split_ifs <;> simp <;> omega
      have hskipP0 : skipP 0 = 0 := by ext; simp [skipP]
      have hskipPlast : skipP ⟨k', Nat.lt_succ_self k'⟩ = ⟨k, Nat.lt_succ_self k⟩ := by
        ext
        have hgt : ¬ k' ≤ j₀ := by omega
        simp [skipP, hgt]
        omega
      have hrec := ih k' hk'_lt hk'_pos (fun j ↦ c (skipC j)) (fun j ↦ q (skipP j))
        (fun j ↦ t (skipP j)) (by rw [hskipP0]; exact ht0) (ht_mono.comp hskipP_mono)
        (by rw [hskipP0]; exact hq0) (by rw [hskipPlast]; exact hqk)
      obtain ⟨k'', hk'', c', q', t', hsm', hle', ht0', htm', hq0', hqk', hlast', hst', hlg'⟩ :=
        hrec (fun j ↦ by
          by_cases hj : j.val ≤ j₀
          · have hc_eq : skipC j = ⟨j.val, by omega⟩ := by ext; simp [skipC, hj]
            have hp_eq : skipP j.castSucc = (⟨j.val, by omega⟩ : Fin k).castSucc := by
              ext; simp [skipP, hj]
            rw [hc_eq, hp_eq]
            exact hstart ⟨j.val, by omega⟩
          · have hc_eq : skipC j = ⟨j.val + 1, by omega⟩ := by ext; simp [skipC, hj]
            have hp_eq : skipP j.castSucc = (⟨j.val + 1, by omega⟩ : Fin k).castSucc := by
              ext; simp [skipP, hj]
            rw [hc_eq, hp_eq]
            exact hstart ⟨j.val + 1, by omega⟩)
        (fun j ↦ by
          by_cases hjlt : j.val < j₀
          · have hle : j.val ≤ j₀ := le_of_lt hjlt
            have hle1 : j.val + 1 ≤ j₀ := hjlt
            have hc_eq : skipC j = ⟨j.val, by omega⟩ := by ext; simp [skipC, hle]
            have hp1 : skipP j.castSucc = (⟨j.val, by omega⟩ : Fin k).castSucc := by
              ext; simp [skipP, hle]
            have hp2 : skipP j.succ = (⟨j.val, by omega⟩ : Fin k).succ := by
              ext; simp [skipP, hle1]
            rw [hc_eq, hp1, hp2]
            exact hleg ⟨j.val, by omega⟩
          · by_cases hjeq : j.val = j₀
            · have hc_eq : skipC j = ⟨j₀, Nat.lt_of_succ_lt hj₀⟩ := by
                ext; simp [skipC, hjeq]
              have hp1 : skipP j.castSucc = (⟨j₀, Nat.lt_of_succ_lt hj₀⟩ : Fin k).castSucc := by
                ext; simp [skipP, hjeq]
              have hp2 : skipP j.succ = (⟨j₀ + 1, hj₀⟩ : Fin k).succ := by
                ext; simp [skipP, hjeq]
              rw [hc_eq, hp1, hp2]
              have hleg1 := hleg ⟨j₀, Nat.lt_of_succ_lt hj₀⟩
              have hleg2 := hleg ⟨j₀ + 1, hj₀⟩
              have hmid_eq : (⟨j₀, Nat.lt_of_succ_lt hj₀⟩ : Fin k).succ =
                  (⟨j₀ + 1, hj₀⟩ : Fin k).castSucc := by ext; simp
              rw [hmid_eq] at hleg1
              have hdt2 : 0 ≤ t (⟨j₀ + 1, hj₀⟩ : Fin k).succ -
                  t (⟨j₀ + 1, hj₀⟩ : Fin k).castSucc :=
                sub_nonneg.mpr (ht_mono (Fin.castSucc_le_succ _))
              have hleg2' : d (q (⟨j₀ + 1, hj₀⟩ : Fin k).castSucc)
                  (q (⟨j₀ + 1, hj₀⟩ : Fin k).succ) ≤
                  I.speed (c ⟨j₀, Nat.lt_of_succ_lt hj₀⟩) *
                    (t (⟨j₀ + 1, hj₀⟩ : Fin k).succ - t (⟨j₀ + 1, hj₀⟩ : Fin k).castSucc) :=
                le_trans hleg2 (mul_le_mul_of_nonneg_right hspd hdt2)
              calc
                d (q (⟨j₀, Nat.lt_of_succ_lt hj₀⟩ : Fin k).castSucc)
                    (q (⟨j₀ + 1, hj₀⟩ : Fin k).succ)
                    ≤ d (q (⟨j₀, Nat.lt_of_succ_lt hj₀⟩ : Fin k).castSucc)
                        (q (⟨j₀ + 1, hj₀⟩ : Fin k).castSucc) +
                      d (q (⟨j₀ + 1, hj₀⟩ : Fin k).castSucc)
                        (q (⟨j₀ + 1, hj₀⟩ : Fin k).succ) := hd_tri _ _ _
                _ ≤ I.speed (c ⟨j₀, Nat.lt_of_succ_lt hj₀⟩) *
                      (t (⟨j₀ + 1, hj₀⟩ : Fin k).castSucc -
                        t (⟨j₀, Nat.lt_of_succ_lt hj₀⟩ : Fin k).castSucc) +
                    I.speed (c ⟨j₀, Nat.lt_of_succ_lt hj₀⟩) *
                      (t (⟨j₀ + 1, hj₀⟩ : Fin k).succ -
                        t (⟨j₀ + 1, hj₀⟩ : Fin k).castSucc) := add_le_add hleg1 hleg2'
                _ = I.speed (c ⟨j₀, Nat.lt_of_succ_lt hj₀⟩) *
                      (t (⟨j₀ + 1, hj₀⟩ : Fin k).succ -
                        t (⟨j₀, Nat.lt_of_succ_lt hj₀⟩ : Fin k).castSucc) := by ring
            · have hgt : ¬ j.val ≤ j₀ := by omega
              have hgt1 : ¬ j.val + 1 ≤ j₀ := by omega
              have hc_eq : skipC j = ⟨j.val + 1, by omega⟩ := by ext; simp [skipC, hgt]
              have hp1 : skipP j.castSucc = (⟨j.val + 1, by omega⟩ : Fin k).castSucc := by
                ext; simp [skipP, hgt]
              have hp2 : skipP j.succ = (⟨j.val + 1, by omega⟩ : Fin k).succ := by
                ext; simp [skipP, hgt1]
              rw [hc_eq, hp1, hp2]
              exact hleg ⟨j.val + 1, by omega⟩)
      rw [hskipPlast] at hlast'
      exact ⟨k'', hk'', c', q', t', hsm', hle', ht0', htm', hq0', hqk', hlast', hst', hlg'⟩

/-! ### Section 5: Optimal Delivery Times and Solo Delivery Bounds -/

/-- Optimal delivery time of an instance `I` under distance function `d`. -/
noncomputable def optTime (d : Plane → Plane → ℝ) {n : ℕ} (I : Instance n) : ℝ :=
  sInf {T : ℝ | ∃ s : DeliverySchedule d I, s.totalTime = T}

/-- Optimal Euclidean delivery time `Opt_Eucl` of an instance `I`. -/
noncomputable def optEucl {n : ℕ} (I : Instance n) : ℝ :=
  optTime dist I

/-- Optimal rectilinear delivery time `Opt_Rect` of an instance `I`. -/
noncomputable def optRect {n : ℕ} (I : Instance n) : ℝ :=
  optTime rectDist I

/-- The set of achievable delivery times is bounded below by `0`. -/
theorem bddBelow_deliveryTimes (d : Plane → Plane → ℝ) {n : ℕ} (I : Instance n) :
    BddBelow {T : ℝ | ∃ s : DeliverySchedule d I, s.totalTime = T} :=
  ⟨0, by rintro T ⟨s, rfl⟩; exact s.totalTime_nonneg⟩

/-- Any valid delivery schedule upper-bounds `optTime`. -/
theorem optTime_le_of_schedule {d : Plane → Plane → ℝ} {n : ℕ} {I : Instance n}
    (s : DeliverySchedule d I) : optTime d I ≤ s.totalTime :=
  csInf_le (bddBelow_deliveryTimes d I) ⟨s, rfl⟩

/-- Any valid Euclidean schedule upper-bounds `optEucl`. -/
theorem optEucl_le_of_schedule {n : ℕ} {I : Instance n}
    (s : DeliverySchedule dist I) : optEucl I ≤ s.totalTime :=
  optTime_le_of_schedule s

/-- Any valid rectilinear schedule upper-bounds `optRect`. -/
theorem optRect_le_of_schedule {n : ℕ} {I : Instance n}
    (s : DeliverySchedule rectDist I) : optRect I ≤ s.totalTime :=
  optTime_le_of_schedule s

/-- Optimal delivery time is always nonnegative. -/
theorem optTime_nonneg (d : Plane → Plane → ℝ) {n : ℕ} (I : Instance n) :
    0 ≤ optTime d I := by
  by_cases hne : ({T : ℝ | ∃ s : DeliverySchedule d I, s.totalTime = T}).Nonempty
  · exact le_csInf hne (by rintro T ⟨s, rfl⟩; exact s.totalTime_nonneg)
  · rw [optTime, Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

/-- Optimal Euclidean delivery time is nonnegative. -/
theorem optEucl_nonneg {n : ℕ} (I : Instance n) : 0 ≤ optEucl I :=
  optTime_nonneg dist I

/-- Optimal rectilinear delivery time is nonnegative. -/
theorem optRect_nonneg {n : ℕ} (I : Instance n) : 0 ≤ optRect I :=
  optTime_nonneg rectDist I

/-- A single robot `i` with positive speed can deliver the message solo in Euclidean time
`(dist (I.pos i) I.source + dist I.source I.dest) / I.speed i`. -/
theorem exists_solo_schedule_eucl {n : ℕ} (I : Instance n) (i : Fin n) (hi : 0 < I.speed i) :
    ∃ s : DeliverySchedule dist I,
      s.totalTime = (dist (I.pos i) I.source + dist I.source I.dest) / I.speed i := by
  let t0 : ℝ := dist (I.pos i) I.source / I.speed i
  let t1 : ℝ := (dist (I.pos i) I.source + dist I.source I.dest) / I.speed i
  have ht0 : 0 ≤ t0 := div_nonneg dist_nonneg hi.le
  have ht01 : t0 ≤ t1 := by
    dsimp [t0, t1]
    exact div_le_div_of_nonneg_right (by linarith [dist_nonneg (x := I.source) (y := I.dest)]) hi.le
  let q : Fin 2 → Plane := ![I.source, I.dest]
  let t : Fin 2 → ℝ := ![t0, t1]
  have hmono : Monotone t := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [t]
  refine exists_schedule_of_chain_eucl I Nat.one_pos (fun _ ↦ i)
    (fun a b _ ↦ Subsingleton.elim a b) q t ht0 hmono rfl rfl ?_ ?_
  · intro j
    fin_cases j
    change dist (I.pos i) I.source ≤ I.speed i * (dist (I.pos i) I.source / I.speed i)
    rw [mul_div_cancel₀ _ hi.ne']
  · intro j
    fin_cases j
    change dist I.source I.dest ≤
      I.speed i * ((dist (I.pos i) I.source + dist I.source I.dest) / I.speed i -
        dist (I.pos i) I.source / I.speed i)
    have hdiff : (dist (I.pos i) I.source + dist I.source I.dest) / I.speed i -
        dist (I.pos i) I.source / I.speed i = dist I.source I.dest / I.speed i := by ring
    rw [hdiff, mul_div_cancel₀ _ hi.ne']

/-- A single robot `i` with positive speed can deliver the message solo in rectilinear time
`(rectDist (I.pos i) I.source + rectDist I.source I.dest) / I.speed i`. -/
theorem exists_solo_schedule_rect {n : ℕ} (I : Instance n) (i : Fin n) (hi : 0 < I.speed i) :
    ∃ s : DeliverySchedule rectDist I,
      s.totalTime = (rectDist (I.pos i) I.source + rectDist I.source I.dest) / I.speed i := by
  let t0 : ℝ := rectDist (I.pos i) I.source / I.speed i
  let t1 : ℝ := (rectDist (I.pos i) I.source + rectDist I.source I.dest) / I.speed i
  have ht0 : 0 ≤ t0 := div_nonneg (rectDist_nonneg _ _) hi.le
  have ht01 : t0 ≤ t1 := by
    dsimp [t0, t1]
    exact div_le_div_of_nonneg_right
      (by linarith [rectDist_nonneg I.source I.dest]) hi.le
  let q : Fin 2 → Plane := ![I.source, I.dest]
  let t : Fin 2 → ℝ := ![t0, t1]
  have hmono : Monotone t := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [t]
  refine exists_schedule_of_chain_rect I Nat.one_pos (fun _ ↦ i)
    (fun a b _ ↦ Subsingleton.elim a b) q t ht0 hmono rfl rfl ?_ ?_
  · intro j
    fin_cases j
    change rectDist (I.pos i) I.source ≤ I.speed i * (rectDist (I.pos i) I.source / I.speed i)
    rw [mul_div_cancel₀ _ hi.ne']
  · intro j
    fin_cases j
    change rectDist I.source I.dest ≤
      I.speed i * ((rectDist (I.pos i) I.source + rectDist I.source I.dest) / I.speed i -
        rectDist (I.pos i) I.source / I.speed i)
    have hdiff : (rectDist (I.pos i) I.source + rectDist I.source I.dest) / I.speed i -
        rectDist (I.pos i) I.source / I.speed i = rectDist I.source I.dest / I.speed i := by ring
    rw [hdiff, mul_div_cancel₀ _ hi.ne']

/-- If at least one robot has positive speed, then Euclidean schedules exist. -/
theorem deliveryTimes_eucl_nonempty {n : ℕ} {I : Instance n} (hpos : ∃ i, 0 < I.speed i) :
    ({T : ℝ | ∃ s : DeliverySchedule dist I, s.totalTime = T}).Nonempty := by
  obtain ⟨i, hi⟩ := hpos
  obtain ⟨s, hs⟩ := exists_solo_schedule_eucl I i hi
  exact ⟨s.totalTime, s, rfl⟩

/-- If at least one robot has positive speed, then rectilinear schedules exist. -/
theorem deliveryTimes_rect_nonempty {n : ℕ} {I : Instance n} (hpos : ∃ i, 0 < I.speed i) :
    ({T : ℝ | ∃ s : DeliverySchedule rectDist I, s.totalTime = T}).Nonempty := by
  obtain ⟨i, hi⟩ := hpos
  obtain ⟨s, hs⟩ := exists_solo_schedule_rect I i hi
  exact ⟨s.totalTime, s, rfl⟩

/-- Lower-bounding `optEucl` by showing every Euclidean schedule takes at least `B`. -/
theorem le_optEucl {n : ℕ} {I : Instance n} (hpos : ∃ i, 0 < I.speed i) {B : ℝ}
    (hB : ∀ s : DeliverySchedule dist I, B ≤ s.totalTime) :
    B ≤ optEucl I :=
  le_csInf (deliveryTimes_eucl_nonempty hpos) (by rintro T ⟨s, rfl⟩; exact hB s)

/-- Lower-bounding `optRect` by showing every rectilinear schedule takes at least `B`. -/
theorem le_optRect {n : ℕ} {I : Instance n} (hpos : ∃ i, 0 < I.speed i) {B : ℝ}
    (hB : ∀ s : DeliverySchedule rectDist I, B ≤ s.totalTime) :
    B ≤ optRect I :=
  le_csInf (deliveryTimes_rect_nonempty hpos) (by rintro T ⟨s, rfl⟩; exact hB s)

/-- Solo delivery upper bound for `optEucl`. -/
theorem optEucl_le_solo {n : ℕ} (I : Instance n) (i : Fin n) (hi : 0 < I.speed i) :
    optEucl I ≤ (dist (I.pos i) I.source + dist I.source I.dest) / I.speed i := by
  obtain ⟨s, hs⟩ := exists_solo_schedule_eucl I i hi
  simpa [hs] using optEucl_le_of_schedule s

/-- Solo delivery upper bound for `optRect`. -/
theorem optRect_le_solo {n : ℕ} (I : Instance n) (i : Fin n) (hi : 0 < I.speed i) :
    optRect I ≤ (rectDist (I.pos i) I.source + rectDist I.source I.dest) / I.speed i := by
  obtain ⟨s, hs⟩ := exists_solo_schedule_rect I i hi
  simpa [hs] using optRect_le_of_schedule s

/-- Optimal Euclidean delivery time is at most optimal rectilinear delivery time. -/
theorem optEucl_le_optRect {n : ℕ} {I : Instance n} (hpos : ∃ i, 0 < I.speed i) :
    optEucl I ≤ optRect I :=
  le_optRect hpos (fun s ↦ by simpa using optEucl_le_of_schedule s.toEucl)

/-- If `I.source ≠ I.dest` and at least one robot has positive speed, then `0 < optEucl I`. -/
theorem optEucl_pos {n : ℕ} {I : Instance n} (hSD : I.source ≠ I.dest)
    (hpos : ∃ i, 0 < I.speed i) : 0 < optEucl I := by
  obtain ⟨i₀, hi₀⟩ := hpos
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  let vmax : ℝ := Finset.univ.sup' hne (fun i : Fin n ↦ I.speed i)
  have hvmax_pos : 0 < vmax :=
    lt_of_lt_of_le hi₀ (Finset.le_sup' (fun j : Fin n ↦ I.speed j) (Finset.mem_univ i₀))
  have hbound : dist I.source I.dest / vmax ≤ optEucl I := by
    refine le_optEucl ⟨i₀, hi₀⟩ fun s ↦ ?_
    have htele : ∀ m (hm : m ≤ s.hops),
        dist (s.point 0) (s.point ⟨m, Nat.lt_succ_of_le hm⟩) ≤
          vmax * (s.times ⟨m, Nat.lt_succ_of_le hm⟩ - s.times 0) := by
      intro m
      induction m with
      | zero =>
        intro _
        simp
      | succ m ihm =>
        intro hm
        have hprev := ihm (Nat.le_of_succ_le hm)
        let j : Fin s.hops := ⟨m, hm⟩
        have hleg := s.dist_leg_le j
        have hvle : I.speed (s.carriers j) ≤ vmax :=
          Finset.le_sup' (fun i : Fin n ↦ I.speed i) (Finset.mem_univ _)
        have hdt : 0 ≤ s.times j.succ - s.times j.castSucc :=
          sub_nonneg.mpr (s.times_mono (Fin.castSucc_le_succ j))
        have hstep : dist (s.point j.castSucc) (s.point j.succ) ≤
            vmax * (s.times j.succ - s.times j.castSucc) :=
          le_trans hleg (mul_le_mul_of_nonneg_right hvle hdt)
        have htri := dist_triangle (s.point 0) (s.point j.castSucc) (s.point j.succ)
        have hprev' : dist (s.point 0) (s.point j.castSucc) ≤
            vmax * (s.times j.castSucc - s.times 0) := hprev
        change dist (s.point 0) (s.point j.succ) ≤ vmax * (s.times j.succ - s.times 0)
        linarith
    have hfull := htele s.hops le_rfl
    rw [s.point_zero, s.point_last] at hfull
    have hdist_le : dist I.source I.dest ≤ vmax * s.totalTime := by
      have ht0 := s.t0_nonneg
      unfold DeliverySchedule.totalTime
      nlinarith
    exact (div_le_iff₀ hvmax_pos).mpr (by linarith)
  exact lt_of_lt_of_le (div_pos (dist_pos.mpr hSD) hvmax_pos) hbound

/-! ### Section 6: Online Algorithms and Algorithm 4 (Non-Cooperative Online Algorithm) -/

/-- A causal online algorithm for `n` robots in the face-to-face communication model:
it assigns a valid Euclidean delivery schedule to every solvable instance, and before robot `i`
meets any other robot in either of two instances sharing `source`, `dest`, `pos i`, and `speed i`,
robot `i` must follow the identical trajectory in both instances. -/
structure OnlineAlgorithm (n : ℕ) where
  /-- The Euclidean delivery schedule produced on any solvable instance. -/
  run : (I : Instance n) → (∃ i, 0 < I.speed i) → DeliverySchedule dist I
  /-- F2F information causality: robot `i` cannot distinguish two instances sharing `(S, D)` and
  its own initial position and speed prior to meeting another robot. -/
  causal : ∀ (I₁ I₂ : Instance n) (h₁ : ∃ i, 0 < I₁.speed i) (h₂ : ∃ i, 0 < I₂.speed i)
      (i : Fin n) (t : ℝ),
      0 ≤ t →
      I₁.source = I₂.source → I₁.dest = I₂.dest →
      I₁.pos i = I₂.pos i → I₁.speed i = I₂.speed i →
      (∀ s ∈ Set.Ico 0 t, ∀ j ≠ i,
        (run I₁ h₁).traj i s ≠ (run I₁ h₁).traj j s ∧
        (run I₂ h₂).traj i s ≠ (run I₂ h₂).traj j s) →
      ∀ s ∈ Set.Icc 0 t, (run I₁ h₁).traj i s = (run I₂ h₂).traj i s

/-- Delivery time of Algorithm 4 (`alg:approx1`, `main.tex:1092-1099`): each robot independently
travels directly to `S`, acquires the message, and carries it directly to `D`, so delivery occurs
at the minimum solo delivery time over all positive-speed robots. -/
noncomputable def alg4Time {n : ℕ} (I : Instance n) : ℝ :=
  sInf {T : ℝ | ∃ i : Fin n, 0 < I.speed i ∧
    T = (dist (I.pos i) I.source + dist I.source I.dest) / I.speed i}

/-- `alg4Time I` is bounded above by the solo delivery time of any positive-speed robot `i`. -/
theorem alg4Time_le {n : ℕ} (I : Instance n) (i : Fin n) (hi : 0 < I.speed i) :
    alg4Time I ≤ (dist (I.pos i) I.source + dist I.source I.dest) / I.speed i := by
  refine csInf_le ⟨0, ?_⟩ ⟨i, hi, rfl⟩
  rintro T ⟨j, hj, rfl⟩
  exact div_nonneg (add_nonneg dist_nonneg dist_nonneg) hj.le

/-- `alg4Time I` is attained by some positive-speed robot when one exists. -/
theorem exists_alg4_attainer {n : ℕ} {I : Instance n} (hpos : ∃ i, 0 < I.speed i) :
    ∃ i : Fin n, 0 < I.speed i ∧
      alg4Time I = (dist (I.pos i) I.source + dist I.source I.dest) / I.speed i := by
  classical
  let S_idx : Finset (Fin n) := Finset.univ.filter (fun i ↦ 0 < I.speed i)
  have hSne : S_idx.Nonempty := by
    obtain ⟨i, hi⟩ := hpos
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let g : Fin n → ℝ := fun i ↦ (dist (I.pos i) I.source + dist I.source I.dest) / I.speed i
  obtain ⟨i₀, hi₀S, hmin⟩ := S_idx.exists_min_image g hSne
  have hi₀ : 0 < I.speed i₀ := (Finset.mem_filter.mp hi₀S).2
  refine ⟨i₀, hi₀, le_antisymm (alg4Time_le I i₀ hi₀) ?_⟩
  refine le_csInf ⟨g i₀, i₀, hi₀, rfl⟩ ?_
  rintro T ⟨j, hj, rfl⟩
  exact hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)

/-- `alg4Time I` is lower-bounded by `B` if every positive-speed robot takes at least `B`. -/
theorem le_alg4Time {n : ℕ} {I : Instance n} (hpos : ∃ i, 0 < I.speed i) {B : ℝ}
    (hB : ∀ i : Fin n, 0 < I.speed i →
      B ≤ (dist (I.pos i) I.source + dist I.source I.dest) / I.speed i) :
    B ≤ alg4Time I := by
  obtain ⟨i₀, hi₀, heq⟩ := exists_alg4_attainer hpos
  rw [heq]
  exact hB i₀ hi₀

/-- Non-cooperative trajectory of robot `i` under Algorithm 4: move straight to `S` at full speed,
then straight to `D` at full speed (or stay put if speed is `0`). -/
noncomputable def alg4Traj (S D p₀ : Plane) (v : ℝ) : ℝ → Plane :=
  if 0 < v then
    twoSegmentTraj p₀ S D (dist p₀ S / v) ((dist p₀ S + dist S D) / v)
  else
    fun _ ↦ p₀

/-- `alg4Traj` is a valid Euclidean trajectory for any `v ≥ 0`. -/
theorem isValidTrajectory_alg4Traj (S D p₀ : Plane) {v : ℝ} (hv : 0 ≤ v) :
    IsValidTrajectory dist p₀ v (alg4Traj S D p₀ v) := by
  unfold alg4Traj
  split_ifs with hpos
  · refine isValidTrajectory_twoSegment_eucl hv (div_nonneg dist_nonneg hpos.le)
      (div_le_div_of_nonneg_right (by linarith [dist_nonneg (x := S) (y := D)]) hpos.le) ?_ ?_
    · rw [mul_div_cancel₀ _ hpos.ne']
    · have hsub : (dist p₀ S + dist S D) / v - dist p₀ S / v = dist S D / v := by ring
      rw [hsub, mul_div_cancel₀ _ hpos.ne']
  · exact isValidTrajectory_const dist_self p₀ hv

/-- Algorithm 4 (`alg:approx1`) instantiated as a genuine causal `OnlineAlgorithm n` whose delivery
time on every solvable instance equals `alg4Time I`. -/
noncomputable def alg4Online (n : ℕ) : OnlineAlgorithm n where
  run I hpos :=
    let i₀ := Classical.choose (exists_alg4_attainer hpos)
    let hi₀ : 0 < I.speed i₀ := (Classical.choose_spec (exists_alg4_attainer hpos)).1
    let t0 : ℝ := dist (I.pos i₀) I.source / I.speed i₀
    let t1 : ℝ := (dist (I.pos i₀) I.source + dist I.source I.dest) / I.speed i₀
    { traj := fun i ↦ alg4Traj I.source I.dest (I.pos i) (I.speed i)
      valid_traj := fun i ↦ isValidTrajectory_alg4Traj I.source I.dest (I.pos i) (I.speed_nonneg i)
      hops := 1
      hops_pos := Nat.one_pos
      carriers := fun _ ↦ i₀
      times := ![t0, t1]
      t0_nonneg := div_nonneg dist_nonneg hi₀.le
      times_mono := fun a b hab ↦ by
        fin_cases a <;> fin_cases b
        · exact le_rfl
        · exact div_le_div_of_nonneg_right
            (by linarith [dist_nonneg (x := I.source) (y := I.dest)]) hi₀.le
        · exact absurd hab (by decide)
        · exact le_rfl
      pickup := by
        simp only [alg4Traj, hi₀, ↓reduceIte, Matrix.cons_val_zero]
        refine twoSegmentTraj_at_t1 (div_nonneg dist_nonneg hi₀.le) fun h0 ↦ ?_
        have hd0 : dist (I.pos i₀) I.source = 0 := (div_eq_zero_iff.mp h0).resolve_right hi₀.ne'
        exact dist_eq_zero.mp hd0
      handover := fun j hj ↦ by omega
      deliver := by
        change alg4Traj I.source I.dest (I.pos i₀) (I.speed i₀) t1 = I.dest
        simp only [alg4Traj, hi₀, ↓reduceIte]
        refine twoSegmentTraj_at_t2 (div_nonneg dist_nonneg hi₀.le)
          (div_le_div_of_nonneg_right
            (by linarith [dist_nonneg (x := I.source) (y := I.dest)]) hi₀.le)
          (fun h0 ↦ dist_eq_zero.mp ((div_eq_zero_iff.mp h0).resolve_right hi₀.ne'))
          (fun h12 ↦ ?_)
        have hsub : dist I.source I.dest / I.speed i₀ = 0 := by
          have : t1 - t0 = dist I.source I.dest / I.speed i₀ := by dsimp [t0, t1]; ring
          linarith
        exact dist_eq_zero.mp ((div_eq_zero_iff.mp hsub).resolve_right hi₀.ne') }
  causal I₁ I₂ _ _ i _ _ hS hD hp hv _ s _ := by
    simp [hS, hD, hp, hv]

/-- The total delivery time of `alg4Online` on any solvable instance equals `alg4Time I`. -/
@[simp] theorem alg4Online_totalTime {n : ℕ} (I : Instance n) (hpos : ∃ i, 0 < I.speed i) :
    ((alg4Online n).run I hpos).totalTime = alg4Time I := by
  dsimp [alg4Online, DeliverySchedule.totalTime]
  exact (Classical.choose_spec (exists_alg4_attainer hpos)).2.symm

end Papers.arxiv_2109_12185
