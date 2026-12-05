module

public import PaperLib.Optimization.Convex.QuasiconvexBisection.Bisection
public import Papers.arxiv_2111_05821.QuadcopterDynamics
public import Papers.arxiv_2111_05821.WaypointPlanning

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Closed-Loop Quintic Safety Thresholds, Rotor Margins, and Bisection

Formalization of the tracking-error safety condition (Eq. `safety r`), hover-margin rotor-speed
safety (Eq. `safety omega`), small-`T` tracking-safety violation lower bound, and bisection
algorithm convergence (`Optimization.bisectionIter`) from Sections 2 and 5 of Hamid Emadi,
Harshvardhan Uppaluru, Hashem Ashrafiuon, and Hossein Rastgoftar, *Collision-Free Continuum
Deformation Coordination of a Multi-Quadcopter System Using Cooperative Localization*
(`arXiv:2111.05821`, 2021-11-10):

1. **Clamped quintic reference trajectories & safety threshold**:
   `clampedQuinticDesiredPos`, `clampedQuinticDesiredPos_eq_homogeneousDeform`,
   `clampedQuinticDesiredPos_dist_ge`, `IsQuinticTrackingSafeAt`,
   `exists_safeTime_trackingSafety`, and `exists_collisionFree_of_sufficient_time`.
2. **Duhamel cutoff solutions & small-`T` violation**:
   `duhamelCutoffSol` and `exists_unsafeTime_trackingSafety`, proving that whenever
   `δ < 9 * dist (Γ₀ j₀) (Γ₁ j₀)` there exists `lo > 0` violating `IsQuinticTrackingSafeAt`
   via a 4th-order Taylor expansion of `NormedSpace.exp`.
3. **Hover-margin rotor-speed safety (`safety omega`)**:
   `exists_rotorSpeedSafety_near_hover`.
4. **Bisection algorithm on `Optimization.bisectionIter`**:
   `bisectionIter_mem_Icc`, `bisectionIter_invariant`, `exists_tendsto_bisectionIter`,
   `tendsto_bisectionIter_eq_sInf`, `IsFormalTimeSafe`, and
   `exists_bisection_formalTimeSafe`.
5. **Non-vacuity witness**: `witnessWaypoints` and `witness_waypoint_planning`.

## Main declarations

- `Papers.arxiv_2111_05821.clampedQuinticDesiredPos`,
  `Papers.arxiv_2111_05821.clampedQuinticDesiredPos_eq_homogeneousDeform`,
  `Papers.arxiv_2111_05821.clampedQuinticDesiredPos_dist_ge`,
  `Papers.arxiv_2111_05821.IsQuinticTrackingSafeAt`,
  `Papers.arxiv_2111_05821.exists_safeTime_trackingSafety`,
  `Papers.arxiv_2111_05821.exists_collisionFree_of_sufficient_time`,
  `Papers.arxiv_2111_05821.duhamelCutoffSol`,
  `Papers.arxiv_2111_05821.exists_unsafeTime_trackingSafety`,
  `Papers.arxiv_2111_05821.exists_rotorSpeedSafety_near_hover`
- `Papers.arxiv_2111_05821.bisectionIter_mem_Icc`,
  `Papers.arxiv_2111_05821.bisectionIter_invariant`,
  `Papers.arxiv_2111_05821.exists_tendsto_bisectionIter`,
  `Papers.arxiv_2111_05821.tendsto_bisectionIter_eq_sInf`,
  `Papers.arxiv_2111_05821.IsFormalTimeSafe`,
  `Papers.arxiv_2111_05821.exists_bisection_formalTimeSafe`
- `Papers.arxiv_2111_05821.witnessWaypoints`,
  `Papers.arxiv_2111_05821.witness_waypoint_planning`

## Source correspondence

- `mainECC.tex`, Section 2 (`\label{safety omega}`, lines 191–198) and Section 5 (`\label{Sec:
  path planning}`,
  lines 397–400): `exists_safeTime_trackingSafety`, `exists_unsafeTime_trackingSafety`,
  `exists_rotorSpeedSafety_near_hover`, and bisection convergence via
  `Optimization.bisectionIter` (`tendsto_bisectionIter_eq_sInf`).

## Formalization Notes

None (inherits the repaired error dynamics from `CollectiveDynamics` and `WaypointPlanning`).
-/

public section

open Filter MeasureTheory NormedSpace PaperLib Set Topology
open scoped Matrix

namespace Papers.arxiv_2111_05821

section ClampedQuinticAndSafeTime

/-- Single-segment desired 3D trajectory clamped at `Γ₀` for `t ≤ 0` and `Γ₁` for `t ≥ T_j`,
with followers positioned by `followerDesiredPos` from weights `W₀`. -/
noncomputable def clampedQuinticDesiredPos {m : ℕ} (W₀ : Matrix (Fin m) (Fin 3) ℝ)
    (Γ₀ Γ₁ : Fin 3 → EuclideanSpace ℝ (Fin 3)) (T_j : ℝ) :
    AgentIdx m → ℝ → EuclideanSpace ℝ (Fin 3) :=
  let rLd : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun j t ↦ quinticSegmentTraj (Γ₀ j) (Γ₁ j) T_j (max 0 (min t T_j))
  Sum.elim rLd (followerDesiredPos (fun i j ↦ W₀ i j) rLd)

/-- Unfolding identity for `clampedQuinticDesiredPos`. -/
theorem clampedQuinticDesiredPos_def {m : ℕ} (W₀ : Matrix (Fin m) (Fin 3) ℝ)
    (Γ₀ Γ₁ : Fin 3 → EuclideanSpace ℝ (Fin 3)) (T_j : ℝ) :
    clampedQuinticDesiredPos W₀ Γ₀ Γ₁ T_j =
      let rLd : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 3) :=
        fun j t ↦ quinticSegmentTraj (Γ₀ j) (Γ₁ j) T_j (max 0 (min t T_j))
      Sum.elim rLd (followerDesiredPos (fun i j ↦ W₀ i j) rLd) := by
  unfold clampedQuinticDesiredPos; rfl

@[simp, grind =]
theorem clampedQuinticDesiredPos_inl {m : ℕ} (W₀ : Matrix (Fin m) (Fin 3) ℝ)
    (Γ₀ Γ₁ : Fin 3 → EuclideanSpace ℝ (Fin 3)) (T_j : ℝ) (j : Fin 3) (t : ℝ) :
    clampedQuinticDesiredPos W₀ Γ₀ Γ₁ T_j (Sum.inl j) t =
      quinticSegmentTraj (Γ₀ j) (Γ₁ j) T_j (max 0 (min t T_j)) := by
  unfold clampedQuinticDesiredPos; rfl

@[simp, grind =]
theorem clampedQuinticDesiredPos_inr {m : ℕ} (W₀ : Matrix (Fin m) (Fin 3) ℝ)
    (Γ₀ Γ₁ : Fin 3 → EuclideanSpace ℝ (Fin 3)) (T_j : ℝ) (i : Fin m) (t : ℝ) :
    clampedQuinticDesiredPos W₀ Γ₀ Γ₁ T_j (Sum.inr i) t =
      followerDesiredPos (fun a b ↦ W₀ a b)
        (fun j s ↦ quinticSegmentTraj (Γ₀ j) (Γ₁ j) T_j (max 0 (min s T_j))) i t := by
  unfold clampedQuinticDesiredPos; rfl

/-- When leader endpoints equal `embedXY (rL₀ j) + d₀` and `embedXY (rL₀ j) + d₁` and `W₀` is the
barycentric submatrix `barycentricWeightSubmatrix rL₀ rF₀`, `clampedQuinticDesiredPos` agrees
with pure-translation `homogeneousDeform` for every agent and every time `t`. -/
theorem clampedQuinticDesiredPos_eq_homogeneousDeform {m : ℕ}
    {rL₀ : Fin 3 → EuclideanSpace ℝ (Fin 2)} {rF₀ : Fin m → EuclideanSpace ℝ (Fin 2)}
    {W₀ : Matrix (Fin m) (Fin 3) ℝ} (hInd : AffineIndependent ℝ rL₀)
    (hW : W₀ = barycentricWeightSubmatrix rL₀ rF₀)
    (d₀ d₁ : EuclideanSpace ℝ (Fin 3)) (T_j : ℝ)
    (a : AgentIdx m) (t : ℝ) :
    clampedQuinticDesiredPos W₀ (fun j ↦ embedXY (rL₀ j) + d₀)
        (fun j ↦ embedXY (rL₀ j) + d₁) T_j a t =
      homogeneousDeform (fun _ _ ↦ 1)
        (fun s ↦ quinticSegmentTraj d₀ d₁ T_j (max 0 (min s T_j))) 0 t
        (embedXY (Sum.elim rL₀ rF₀ a) + d₀) := by
  let d : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun s ↦ quinticSegmentTraj d₀ d₁ T_j (max 0 (min s T_j))
  have hd0 : d 0 = d₀ := by
    dsimp [d]
    rw [max_eq_left (min_le_left 0 T_j), quinticSegmentTraj_zero]
  have hhom : ∀ r₀ : EuclideanSpace ℝ (Fin 3),
      homogeneousDeform (fun _ _ ↦ 1) d 0 t (r₀ + d₀) = r₀ + d t := fun r₀ ↦ by
    rw [homogeneousDeform_def, Matrix.one_mulVec, hd0]
    ext c; simp
  have hlead : ∀ j : Fin 3,
      quinticSegmentTraj (embedXY (rL₀ j) + d₀) (embedXY (rL₀ j) + d₁) T_j
          (max 0 (min t T_j)) =
        embedXY (rL₀ j) + d t := fun j ↦ by
    dsimp [d]
    rw [quinticSegmentTraj_eq_add_smul, quinticSegmentTraj_eq_add_smul]
    ext c; simp; ring
  rcases a with j | i
  · rw [clampedQuinticDesiredPos_inl, hlead j, Sum.elim_inl, hhom]
  · rw [clampedQuinticDesiredPos_inr, followerDesiredPos_def, Sum.elim_inr, hhom]
    simp_rw [hlead]
    have hsum : ∑ j : Fin 3, W₀ i j = 1 :=
      hW ▸ sum_barycentricWeightSubmatrix_row hInd rF₀ i
    have hrec : ∑ j : Fin 3, W₀ i j • embedXY (rL₀ j) = embedXY (rF₀ i) := by
      simp_rw [hW, barycentricWeightSubmatrix_apply]
      exact barycentricWeights_embedXY_reconstruct hInd (rF₀ i)
    calc ∑ j : Fin 3, W₀ i j • (embedXY (rL₀ j) + d t)
        = (∑ j : Fin 3, W₀ i j • embedXY (rL₀ j)) + (∑ j : Fin 3, W₀ i j) • d t := by
          simp_rw [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul]
      _ = embedXY (rF₀ i) + d t := by rw [hrec, hsum, one_smul]

/-- Under translation waypoints `d₀, d₁` and barycentric weights `barycentricWeightSubmatrix`,
pairwise separation `2 * δ ≤ dist` of `clampedQuinticDesiredPos` holds uniformly in `t : ℝ`
whenever the planar reference configuration is `2 * δ`-separated. -/
theorem clampedQuinticDesiredPos_dist_ge {m : ℕ}
    {rL₀ : Fin 3 → EuclideanSpace ℝ (Fin 2)} {rF₀ : Fin m → EuclideanSpace ℝ (Fin 2)}
    {W₀ : Matrix (Fin m) (Fin 3) ℝ} (hInd : AffineIndependent ℝ rL₀)
    (hW : W₀ = barycentricWeightSubmatrix rL₀ rF₀)
    (d₀ d₁ : EuclideanSpace ℝ (Fin 3)) (T_j : ℝ) {δ : ℝ}
    (hsep : ∀ i k : AgentIdx m, i ≠ k →
      2 * δ ≤ dist (embedXY (Sum.elim rL₀ rF₀ i)) (embedXY (Sum.elim rL₀ rF₀ k)))
    (t : ℝ) {i k : AgentIdx m} (hik : i ≠ k) :
    2 * δ ≤ dist
      (clampedQuinticDesiredPos W₀ (fun j ↦ embedXY (rL₀ j) + d₀)
        (fun j ↦ embedXY (rL₀ j) + d₁) T_j i t)
      (clampedQuinticDesiredPos W₀ (fun j ↦ embedXY (rL₀ j) + d₀)
        (fun j ↦ embedXY (rL₀ j) + d₁) T_j k t) := by
  rw [clampedQuinticDesiredPos_eq_homogeneousDeform hInd hW d₀ d₁ T_j i t,
    clampedQuinticDesiredPos_eq_homogeneousDeform hInd hW d₀ d₁ T_j k t,
    dist_homogeneousDeform_eq, Matrix.one_mulVec]
  have hnorm : ‖WithLp.toLp 2 ((embedXY (Sum.elim rL₀ rF₀ i) + d₀) -
      (embedXY (Sum.elim rL₀ rF₀ k) + d₀)).ofLp‖ =
      dist (embedXY (Sum.elim rL₀ rF₀ i)) (embedXY (Sum.elim rL₀ rF₀ k)) := by
    rw [← dist_eq_norm, dist_add_right]
  rw [hnorm]
  exact hsep i k hik

/-- Convex-hull containment of followers along `clampedQuinticDesiredPos`. -/
theorem clampedQuinticDesiredPos_mem_convexHull {m : ℕ} {W₀ : Matrix (Fin m) (Fin 3) ℝ}
    (Γ₀ Γ₁ : Fin 3 → EuclideanSpace ℝ (Fin 3)) (T_j : ℝ) (i : Fin m) (t : ℝ)
    (hnonneg : ∀ j : Fin 3, 0 ≤ W₀ i j) (hsum : ∑ j : Fin 3, W₀ i j = 1) :
    clampedQuinticDesiredPos W₀ Γ₀ Γ₁ T_j (Sum.inr i) t ∈
      convexHull ℝ (Set.range fun j : Fin 3 ↦
        clampedQuinticDesiredPos W₀ Γ₀ Γ₁ T_j (Sum.inl j) t) := by
  rw [clampedQuinticDesiredPos_inr]
  exact followerDesiredPos_mem_convexHull hnonneg hsum

/-- Coupled closed-loop tracking-safety specification at segment duration `T_j`: `0 < T_j` and
every Carathéodory solution `E_jet` with zero initial error driven by the clamped quintic snap
on `[0, T_j]` keeps `r - clampedQuinticDesiredPos W₀ Γ₀ Γ₁ T_j` strictly within radius `δ`. -/
def IsQuinticTrackingSafeAt {m : ℕ} (K₁ K₂ K₃ K₄ : ℝ) (W₀ : Matrix (Fin m) (Fin 3) ℝ)
    (Γ₀ Γ₁ : Fin 3 → EuclideanSpace ℝ (Fin 3)) (δ T_j : ℝ) : Prop :=
  0 < T_j ∧
    ∀ (r : AgentIdx m → ℝ → EuclideanSpace ℝ (Fin 3))
      (E_jet : ℝ → Fin 4 × (Fin 3 × AgentIdx m) → ℝ),
      (∀ t ≥ 0, ∀ a : AgentIdx m, ∀ c : Fin 3,
        r a t c - clampedQuinticDesiredPos W₀ Γ₀ Γ₁ T_j a t c = E_jet t (0, (c, a))) →
      E_jet 0 = 0 →
      ODE.IsLinearCaratheodorySolFrom
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (collectiveSysA K₁ K₂ K₃ K₄ W₀))
        (Set.indicator (Icc 0 T_j) fun s ↦
          -(WithLp.toLp 2 (errorForcingVec W₀ (quinticLeaderS₄ Γ₀ Γ₁ T_j s))))
        0 (fun s ↦ WithLp.toLp 2 (E_jet s)) →
      SatisfiesTrackingSafety r (clampedQuinticDesiredPos W₀ Γ₀ Γ₁ T_j) δ 0

/-- Unfolding identity for `IsQuinticTrackingSafeAt`. -/
theorem isQuinticTrackingSafeAt_def {m : ℕ} (K₁ K₂ K₃ K₄ : ℝ)
    (W₀ : Matrix (Fin m) (Fin 3) ℝ) (Γ₀ Γ₁ : Fin 3 → EuclideanSpace ℝ (Fin 3)) (δ T_j : ℝ) :
    IsQuinticTrackingSafeAt K₁ K₂ K₃ K₄ W₀ Γ₀ Γ₁ δ T_j =
      (0 < T_j ∧
        ∀ (r : AgentIdx m → ℝ → EuclideanSpace ℝ (Fin 3))
          (E_jet : ℝ → Fin 4 × (Fin 3 × AgentIdx m) → ℝ),
          (∀ t ≥ 0, ∀ a : AgentIdx m, ∀ c : Fin 3,
            r a t c - clampedQuinticDesiredPos W₀ Γ₀ Γ₁ T_j a t c = E_jet t (0, (c, a))) →
          E_jet 0 = 0 →
          ODE.IsLinearCaratheodorySolFrom
            (Matrix.toEuclideanCLM (𝕜 := ℝ) (collectiveSysA K₁ K₂ K₃ K₄ W₀))
            (Set.indicator (Icc 0 T_j) fun s ↦
              -(WithLp.toLp 2 (errorForcingVec W₀ (quinticLeaderS₄ Γ₀ Γ₁ T_j s))))
            0 (fun s ↦ WithLp.toLp 2 (E_jet s)) →
          SatisfiesTrackingSafety r (clampedQuinticDesiredPos W₀ Γ₀ Γ₁ T_j) δ 0) := by
  unfold IsQuinticTrackingSafeAt; rfl

@[simp, grind =]
theorem isQuinticTrackingSafeAt_iff {m : ℕ} {K₁ K₂ K₃ K₄ : ℝ}
    {W₀ : Matrix (Fin m) (Fin 3) ℝ} {Γ₀ Γ₁ : Fin 3 → EuclideanSpace ℝ (Fin 3)} {δ T_j : ℝ} :
    IsQuinticTrackingSafeAt K₁ K₂ K₃ K₄ W₀ Γ₀ Γ₁ δ T_j ↔
      0 < T_j ∧
        ∀ (r : AgentIdx m → ℝ → EuclideanSpace ℝ (Fin 3))
          (E_jet : ℝ → Fin 4 × (Fin 3 × AgentIdx m) → ℝ),
          (∀ t ≥ 0, ∀ a : AgentIdx m, ∀ c : Fin 3,
            r a t c - clampedQuinticDesiredPos W₀ Γ₀ Γ₁ T_j a t c = E_jet t (0, (c, a))) →
          E_jet 0 = 0 →
          ODE.IsLinearCaratheodorySolFrom
            (Matrix.toEuclideanCLM (𝕜 := ℝ) (collectiveSysA K₁ K₂ K₃ K₄ W₀))
            (Set.indicator (Icc 0 T_j) fun s ↦
              -(WithLp.toLp 2 (errorForcingVec W₀ (quinticLeaderS₄ Γ₀ Γ₁ T_j s))))
            0 (fun s ↦ WithLp.toLp 2 (E_jet s)) →
          SatisfiesTrackingSafety r (clampedQuinticDesiredPos W₀ Γ₀ Γ₁ T_j) δ 0 := by
  unfold IsQuinticTrackingSafeAt; rfl

/-- **Safety threshold existence (`safety r`, `mainECC.tex:397`)**: for any `δ > 0` and minimal
quartic Routh–Hurwitz gains, there exists `T₀ > 0` such that `IsQuinticTrackingSafeAt` holds
for every `T_j ≥ T₀` (coupling `r_d` directly to `clampedQuinticDesiredPos W₀ Γ₀ Γ₁ T_j`). -/
theorem exists_safeTime_trackingSafety {m : ℕ} {K₁ K₂ K₃ K₄ δ : ℝ}
    (W₀ : Matrix (Fin m) (Fin 3) ℝ) (Γ₀ Γ₁ : Fin 3 → EuclideanSpace ℝ (Fin 3))
    (hRH : 0 < K₁ ∧ 0 < K₃ ∧ 0 < K₄ ∧ K₁ ^ 2 * K₄ < (K₁ * K₂ - K₃) * K₃) (hδ : 0 < δ) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T_j ≥ T₀, IsQuinticTrackingSafeAt K₁ K₂ K₃ K₄ W₀ Γ₀ Γ₁ δ T_j := by
  obtain ⟨C_iss, α, hC, hα, hiss⟩ := exists_iss_bound_collectiveSysA W₀ hRH
  obtain ⟨C_H, hCH, hFH⟩ := exists_bound_errorForcingVec W₀
  let DΓ : ℝ := Real.sqrt (∑ j : Fin 3, dist (Γ₀ j) (Γ₁ j) ^ 2)
  let K_err : ℝ := (C_iss / α) * (C_H * 360 * (DΓ + 1)) + 1
  have hKerr : 0 < K_err := by positivity
  let T₀ : ℝ := max 1 ((2 * K_err / δ) + 1)
  have hT₀ : 0 < T₀ := by positivity
  refine ⟨T₀, hT₀, fun T_j hTj ↦ ?_⟩
  have hT_pos : 0 < T_j := lt_of_lt_of_le hT₀ hTj
  refine ⟨hT_pos, fun r E_jet hdiff hE0 hsol a t ht ↦ ?_⟩
  have hT_ge1 : 1 ≤ T_j := (le_max_left _ _).trans hTj
  let g_ind : ℝ → Fin 4 × (Fin 3 × AgentIdx m) → ℝ :=
    Set.indicator (Icc 0 T_j) fun s ↦ -(errorForcingVec W₀ (quinticLeaderS₄ Γ₀ Γ₁ T_j s))
  have hg_eq : (fun s ↦ WithLp.toLp 2 (g_ind s)) =
      Set.indicator (Icc 0 T_j) (fun s ↦
        -(WithLp.toLp 2 (errorForcingVec W₀ (quinticLeaderS₄ Γ₀ Γ₁ T_j s)))) := by
    ext s i
    by_cases hs : s ∈ Icc 0 T_j <;> simp [g_ind, hs]
  have hsol' : ODE.IsLinearCaratheodorySolFrom
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (collectiveSysA K₁ K₂ K₃ K₄ W₀))
      (fun s ↦ WithLp.toLp 2 (g_ind s)) 0 (fun s ↦ WithLp.toLp 2 (E_jet s)) :=
    hg_eq ▸ hsol
  let M : ℝ := (C_H * 360 * (DΓ + 1)) / T_j ^ 4
  have hgM : ∀ s ∈ Icc 0 t, ‖WithLp.toLp 2 (g_ind s)‖ ≤ M := fun s _ ↦ by
    by_cases hs : s ∈ Icc 0 T_j
    · calc ‖WithLp.toLp 2 (g_ind s)‖
          = ‖WithLp.toLp 2 (errorForcingVec W₀ (quinticLeaderS₄ Γ₀ Γ₁ T_j s))‖ := by
            simp [g_ind, hs, WithLp.toLp_neg, norm_neg]
        _ ≤ C_H * ‖WithLp.toLp 2 (quinticLeaderS₄ Γ₀ Γ₁ T_j s)‖ := hFH _
        _ ≤ C_H * ((360 / T_j ^ 4) * DΓ) :=
            mul_le_mul_of_nonneg_left (norm_toLp_quinticLeaderS₄_le Γ₀ Γ₁ hT_pos hs) hCH.le
        _ ≤ M := by
            dsimp [M]; rw [div_mul_eq_mul_div, mul_div_assoc', ← mul_assoc]
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity)
    · rw [show g_ind s = 0 from Set.indicator_of_notMem hs _,
        show (WithLp.toLp 2 (0 : Fin 4 × (Fin 3 × AgentIdx m) → ℝ)) = 0 from rfl, norm_zero]
      positivity
  have hiss_t := hiss E_jet g_ind 0 t M hsol' ht (by positivity) hgM
  have hE0_norm : ‖WithLp.toLp 2 (E_jet 0)‖ = 0 := by rw [hE0]; simp
  rw [hE0_norm, mul_zero, zero_add] at hiss_t
  have hagent : ‖r a t - clampedQuinticDesiredPos W₀ Γ₀ Γ₁ T_j a t‖ ≤
      ‖WithLp.toLp 2 (E_jet t)‖ :=
    agentPosError_norm_le_errorJet_norm a fun c ↦ by simpa using hdiff t ht a c
  have hpow4 : T_j ≤ T_j ^ 4 := by
    calc T_j = T_j * 1 := (mul_one _).symm
      _ ≤ T_j * T_j ^ 3 := mul_le_mul_of_nonneg_left (one_le_pow₀ hT_ge1) hT_pos.le
      _ = T_j ^ 4 := by ring
  have hlt : (C_iss / α) * M < δ := by
    have hM_lt : (C_iss / α) * M ≤ K_err / T_j := by
      calc (C_iss / α) * M = ((C_iss / α) * (C_H * 360 * (DΓ + 1))) / T_j ^ 4 := by
            dsimp [M]; ring
        _ ≤ K_err / T_j ^ 4 :=
            div_le_div_of_nonneg_right (by dsimp [K_err]; linarith) (by positivity)
        _ ≤ K_err / T_j := div_le_div_of_nonneg_left hKerr.le hT_pos hpow4
    have hT_big : 2 * K_err / δ < T_j := by
      have : (2 * K_err / δ) + 1 ≤ T₀ := le_max_right _ _
      linarith
    have hdiv : K_err / T_j < δ / 2 := by
      rw [div_lt_iff₀ hT_pos]
      have h1 : 2 * K_err < δ * T_j := by linarith [(div_lt_iff₀ hδ).mp hT_big]
      linarith
    linarith
  exact lt_of_le_of_lt (hagent.trans hiss_t) hlt

/-- End-to-end collision-free continuum coordination combining `exists_safeTime_trackingSafety`
with `collisionFree_of_satisfiesTrackingSafety` on `clampedQuinticDesiredPos`. -/
theorem exists_collisionFree_of_sufficient_time {m : ℕ} {K₁ K₂ K₃ K₄ δ : ℝ}
    (W₀ : Matrix (Fin m) (Fin 3) ℝ) (Γ₀ Γ₁ : Fin 3 → EuclideanSpace ℝ (Fin 3))
    (hRH : 0 < K₁ ∧ 0 < K₃ ∧ 0 < K₄ ∧ K₁ ^ 2 * K₄ < (K₁ * K₂ - K₃) * K₃) (hδ : 0 < δ) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T_j ≥ T₀,
      let r_d := clampedQuinticDesiredPos W₀ Γ₀ Γ₁ T_j
      ∀ (r : AgentIdx m → ℝ → EuclideanSpace ℝ (Fin 3))
        (E_jet : ℝ → Fin 4 × (Fin 3 × AgentIdx m) → ℝ),
        (∀ t ≥ 0, ∀ a : AgentIdx m, ∀ c : Fin 3, r a t c - r_d a t c = E_jet t (0, (c, a))) →
        E_jet 0 = 0 →
        ODE.IsLinearCaratheodorySolFrom
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (collectiveSysA K₁ K₂ K₃ K₄ W₀))
          (Set.indicator (Icc 0 T_j) fun s ↦
            -(WithLp.toLp 2 (errorForcingVec W₀ (quinticLeaderS₄ Γ₀ Γ₁ T_j s))))
          0 (fun s ↦ WithLp.toLp 2 (E_jet s)) →
        (∀ t ≥ 0, ∀ i k : AgentIdx m, i ≠ k → 2 * δ ≤ dist (r_d i t) (r_d k t)) →
        SatisfiesTrackingSafety r r_d δ 0 ∧
          ∀ t ≥ 0, ∀ i k : AgentIdx m, i ≠ k → r i t ≠ r k t := by
  obtain ⟨T₀, hT₀, hsafe⟩ := exists_safeTime_trackingSafety W₀ Γ₀ Γ₁ hRH hδ
  refine ⟨T₀, hT₀, fun T_j hTj ↦ ?_⟩
  dsimp only
  intro r E_jet hdiff hE0 hsol hsep
  have htr := (hsafe T_j hTj).2 r E_jet hdiff hE0 hsol
  exact ⟨htr, collisionFree_of_satisfiesTrackingSafety htr hsep⟩

/-- Duhamel cutoff trajectory solving `x'(t) = A (x t) + Set.indicator (Icc 0 T) g₀ t` from
zero initial state `x 0 = 0`, for any continuous forcing `g₀ : ℝ → E` and `T > 0`. -/
theorem duhamelCutoffSol {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) {g₀ : ℝ → E} (hg₀ : Continuous g₀)
    {T : ℝ} (hT : 0 < T) :
    let g := Set.indicator (Icc 0 T) g₀
    let y₀ : ℝ → E := fun t ↦ ∫ s in (0 : ℝ)..t, NormedSpace.exp ((-s) • A) (g₀ s)
    let x : ℝ → E := fun t ↦ NormedSpace.exp (t • A) (if t ≤ T then y₀ t else y₀ T)
    x 0 = 0 ∧ ODE.IsLinearCaratheodorySolFrom A g 0 x := by
  intro g y₀ x
  have hexp_cont : Continuous (fun s : ℝ ↦ NormedSpace.exp ((-s) • A)) :=
    (differentiable_exp_smul_const ℝ A).continuous.comp continuous_neg
  have hintg_cont : Continuous (fun s : ℝ ↦ NormedSpace.exp ((-s) • A) (g₀ s)) :=
    isBoundedBilinearMap_apply.continuous.comp (hexp_cont.prodMk hg₀)
  have hy₀_deriv : ∀ t : ℝ, HasDerivAt y₀ (NormedSpace.exp ((-t) • A) (g₀ t)) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hintg_cont.intervalIntegrable 0 t)
      (hintg_cont.stronglyMeasurableAtFilter volume (nhds t)) hintg_cont.continuousAt
  have hy₀_cont : Continuous y₀ :=
    continuous_iff_continuousAt.mpr fun t ↦ (hy₀_deriv t).continuousAt
  let x₀ : ℝ → E := fun t ↦ NormedSpace.exp (t • A) (y₀ t)
  have hx₀_deriv : ∀ t : ℝ, HasDerivAt x₀ (A (x₀ t) + g₀ t) t := fun t ↦ by
    have hAexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A))
        (A * NormedSpace.exp (t • A)) t :=
      hasDerivAt_exp_smul_const' A t
    refine (HasDerivAt.clm_apply hAexp (hy₀_deriv t)).congr_deriv ?_
    change A (x₀ t) + NormedSpace.exp (t • A) (NormedSpace.exp ((-t) • A) (g₀ t)) =
      A (x₀ t) + g₀ t
    rw [← ContinuousLinearMap.exp_add_smul_apply, add_neg_cancel, zero_smul,
      NormedSpace.exp_zero, one_apply_eq_self]
  have hy_cont : Continuous (fun t : ℝ ↦ if t ≤ T then y₀ t else y₀ T) :=
    continuous_if_le continuous_id continuous_const hy₀_cont.continuousOn continuousOn_const
      fun t ht ↦ by rw [ht]
  have hx_cont : Continuous x :=
    isBoundedBilinearMap_apply.continuous.comp
      ((differentiable_exp_smul_const ℝ A).continuous.prodMk hy_cont)
  have hx0 : x 0 = 0 := by simp [x, y₀, hT.le]
  have hg_int : ∀ S > (0 : ℝ), IntervalIntegrable g volume 0 S := fun S hS ↦
    (intervalIntegrable_iff_integrableOn_Icc_of_le hS.le).mpr
      ((hg₀.integrableOn_Icc).indicator measurableSet_Icc)
  have hx_leT : ∀ t ∈ Icc (0 : ℝ) T, x t = x 0 + ∫ s in (0 : ℝ)..t, (A (x s) + g s) := by
    intro t ht
    have hrhs0 : IntervalIntegrable (fun s ↦ A (x₀ s) + g₀ s) volume 0 t :=
      ((A.continuous.comp (continuous_iff_continuousAt.mpr fun s ↦
        (hx₀_deriv s).continuousAt)).add hg₀).intervalIntegrable 0 t
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hx₀_deriv s) hrhs0
    have hcon : EqOn (fun s ↦ A (x₀ s) + g₀ s) (fun s ↦ A (x s) + g s) (uIcc 0 t) := by
      intro s hs
      rw [uIcc_of_le ht.1] at hs
      have hsT : s ≤ T := hs.2.trans ht.2
      simp [x, x₀, g, hs.1, hsT]
    have hx0_zero : x₀ 0 = 0 := by simp [x₀, y₀]
    rw [intervalIntegral.integral_congr hcon] at hftc
    have hxt : x t = x₀ t := by simp [x, x₀, ht.2]
    rw [hxt, hx0, zero_add, hftc, hx0_zero, sub_zero]
  refine ⟨hx0, ODE.isLinearCaratheodorySolFrom_iff.mpr
    ⟨hx_cont.continuousOn, fun S hS ↦ ⟨hg_int S hS, fun t ht ↦ ?_⟩⟩⟩
  by_cases htT : t ≤ T
  · exact hx_leT t ⟨ht.1, htT⟩
  · have hTlt : T < t := not_le.mp htT
    let x₁ : ℝ → E := fun s ↦ NormedSpace.exp (s • A) (y₀ T)
    have hx₁_deriv : ∀ s : ℝ, HasDerivAt x₁ (A (x₁ s)) s := fun s ↦ by
      have hAexp : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • A))
          (A * NormedSpace.exp (s • A)) s :=
        hasDerivAt_exp_smul_const' A s
      simpa [x₁] using HasDerivAt.clm_apply hAexp (hasDerivAt_const s (y₀ T))
    have hx₁_int : IntervalIntegrable (fun s ↦ A (x₁ s)) volume T t :=
      (A.continuous.comp ((differentiable_exp_smul_const ℝ A).continuous.clm_apply
        continuous_const)).intervalIntegrable T t
    have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hx₁_deriv s) hx₁_int
    have hcon1 : ∀ᵐ s, s ∈ uIoc T t → A (x₁ s) = A (x s) + g s := by
      filter_upwards with s hs
      rw [uIoc_of_le hTlt.le] at hs
      have hnot : ¬ s ≤ T := not_le.mpr hs.1
      simp [x, x₁, g, hnot]
    rw [intervalIntegral.integral_congr_ae hcon1] at hftc1
    have h_rhs : IntervalIntegrable (fun s ↦ A (x s) + g s) volume 0 t :=
      ((A.continuous.comp hx_cont).intervalIntegrable 0 t).add
        ((hg_int S hS).mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le ht.1 ht.2)))
    have hsplit : (∫ s in (0 : ℝ)..t, (A (x s) + g s)) =
        (∫ s in (0 : ℝ)..T, (A (x s) + g s)) + ∫ s in T..t, (A (x s) + g s) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (h_rhs.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hT.le hTlt.le)))
        (h_rhs.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le hT.le hTlt.le) right_mem_uIcc))).symm
    have hxT := hx_leT T ⟨hT.le, le_rfl⟩
    rw [hx0, zero_add] at hxT
    have hxT_eq : x₁ T = x T := by simp [x, x₁]
    have hxt_eq : x₁ t = x t := by simp [x, x₁, htT]
    rw [hx0, zero_add, hsplit, ← hxT, add_comm (x T), ← hxT_eq, ← hxt_eq, hftc1, sub_add_cancel]

private lemma norm_exp_sub_cubic_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (B : E →L[ℝ] E) {r : ℝ} (hr : 0 ≤ r) :
    ‖NormedSpace.exp (r • B) -
        (1 + r • B + (2⁻¹ : ℝ) • (r • B) ^ 2 + (6⁻¹ : ℝ) • (r • B) ^ 3)‖ ≤
      (r * ‖B‖) ^ 4 * Real.exp (r * ‖B‖) := by
  have hsum := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (r • B)
  have htail := (hasSum_nat_add_iff' 4).mpr hsum
  have hpart : ∑ i ∈ Finset.range 4, ((i.factorial : ℝ)⁻¹ • (r • B) ^ i) =
      1 + r • B + (2⁻¹ : ℝ) • (r • B) ^ 2 + (6⁻¹ : ℝ) • (r • B) ^ 3 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, pow_one,
      Nat.factorial_succ]
    norm_num
  rw [← hpart, ← htail.tsum_eq]
  have hscalar : HasSum (fun k : ℕ ↦ (r * ‖B‖) ^ 4 * ((k.factorial : ℝ)⁻¹ * (r * ‖B‖) ^ k))
      ((r * ‖B‖) ^ 4 * Real.exp (r * ‖B‖)) := by
    have hs := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (r * ‖B‖)).mul_left ((r * ‖B‖) ^ 4)
    simpa only [← Real.exp_eq_exp_ℝ, smul_eq_mul] using hs
  refine tsum_of_norm_bounded hscalar fun k ↦ ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have hfac : (k.factorial : ℝ) ≤ ((k + 4).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega)
  have hinv : (((k + 4).factorial : ℝ))⁻¹ ≤ (k.factorial : ℝ)⁻¹ :=
    inv_anti₀ (by positivity) hfac
  have hpow : ‖(r • B) ^ (k + 4)‖ ≤ (r * ‖B‖) ^ (k + 4) := by
    calc ‖(r • B) ^ (k + 4)‖ ≤ ‖r • B‖ ^ (k + 4) := norm_pow_le' _ (by omega)
      _ = (r * ‖B‖) ^ (k + 4) := by rw [norm_smul, Real.norm_of_nonneg hr]
  calc (((k + 4).factorial : ℝ))⁻¹ * ‖(r • B) ^ (k + 4)‖
      ≤ (k.factorial : ℝ)⁻¹ * (r * ‖B‖) ^ (k + 4) :=
        mul_le_mul hinv hpow (norm_nonneg _) (by positivity)
    _ = (r * ‖B‖) ^ 4 * ((k.factorial : ℝ)⁻¹ * (r * ‖B‖) ^ k) := by
        rw [pow_add]; ring

private lemma cubic_poly_apply_neg_forcing {m : ℕ} (K₁ K₂ K₃ K₄ : ℝ)
    (W₀ : Matrix (Fin m) (Fin 3) ℝ) (s₄ : Fin 3 × Fin 3 → ℝ) (r : ℝ) (c j₀ : Fin 3) :
    let A := collectiveSysA K₁ K₂ K₃ K₄ W₀
    let M := Matrix.toEuclideanCLM (𝕜 := ℝ) A
    let P3 := (1 : _ →L[ℝ] _) + r • M + (2⁻¹ : ℝ) • (r • M) ^ 2 + (6⁻¹ : ℝ) • (r • M) ^ 3
    let v := -(WithLp.toLp 2 (errorForcingVec W₀ s₄))
    (P3 v).ofLp (0, (c, Sum.inl j₀)) = (r ^ 3 / 6) * (-s₄ (c, j₀)) := by
  intro A M P3 v
  let fv := -(errorForcingVec W₀ s₄)
  have hv_eq : v = WithLp.toLp 2 fv := rfl
  have hM : ∀ w : Fin 4 × (Fin 3 × AgentIdx m) → ℝ,
      M (WithLp.toLp 2 w) = WithLp.toLp 2 (A *ᵥ w) := fun w ↦ by
    rw [← Matrix.toEuclideanCLM_toLp]
  have hM2 : (M ^ 2) (WithLp.toLp 2 fv) = WithLp.toLp 2 (A *ᵥ (A *ᵥ fv)) := by
    rw [pow_two]; exact congrArg M (hM fv) |>.trans (hM _)
  have hM3 : (M ^ 3) (WithLp.toLp 2 fv) = WithLp.toLp 2 (A *ᵥ (A *ᵥ (A *ᵥ fv))) := by
    rw [pow_succ]; exact congrArg M hM2 |>.trans (hM _)
  have h0 : fv (0, (c, Sum.inl j₀)) = 0 := by simp [fv, errorForcingVec_apply_zero]
  have h1 : (A *ᵥ fv) (0, (c, Sum.inl j₀)) = 0 := by
    rw [collectiveSysA_mulVec]; simp [fv, errorForcingVec_apply_one]
  have h2 : (A *ᵥ (A *ᵥ fv)) (0, (c, Sum.inl j₀)) = 0 := by
    rw [collectiveSysA_mulVec, collectiveSysA_mulVec]; simp [fv, errorForcingVec_apply_two]
  have h3 : (A *ᵥ (A *ᵥ (A *ᵥ fv))) (0, (c, Sum.inl j₀)) = -s₄ (c, j₀) := by
    rw [collectiveSysA_mulVec, collectiveSysA_mulVec, collectiveSysA_mulVec]
    simp [fv, errorForcingVec_apply_three, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Matrix.one_apply, followerExtensionMatrix_apply_inl]
  rw [hv_eq]
  simp only [P3, add_apply, one_apply_eq_self, smul_apply, smul_pow, hM, hM2, hM3,
    WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h0, h1, h2, h3]
  ring

/-- **Small-`T` tracking-safety violation**: whenever a leader has displacement `dist > δ / 9`,
there exists a positive duration `lo > 0` for which `IsQuinticTrackingSafeAt` fails via an
explicit Duhamel cutoff trajectory whose position tracking error approaches `9 * dist`. -/
theorem exists_unsafeTime_trackingSafety {m : ℕ} (K₁ K₂ K₃ K₄ : ℝ)
    (W₀ : Matrix (Fin m) (Fin 3) ℝ) (Γ₀ Γ₁ : Fin 3 → EuclideanSpace ℝ (Fin 3))
    {δ : ℝ} (hdisp : ∃ j₀ : Fin 3, δ < 9 * dist (Γ₀ j₀) (Γ₁ j₀)) :
    ∃ lo : ℝ, 0 < lo ∧ ¬ IsQuinticTrackingSafeAt K₁ K₂ K₃ K₄ W₀ Γ₀ Γ₁ δ lo := by
  rcases hdisp with ⟨j₀, hj₀⟩
  obtain ⟨C_H, hCH, hFH⟩ := exists_bound_errorForcingVec W₀
  let A := collectiveSysA K₁ K₂ K₃ K₄ W₀
  let M := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  let DΓ : ℝ := Real.sqrt (∑ j : Fin 3, dist (Γ₀ j) (Γ₁ j) ^ 2)
  let C_rem : ℝ := ‖M‖ ^ 4 * (C_H * (360 * DΓ))
  have hCrem : 0 ≤ C_rem := by positivity
  let lo : ℝ := min 1 ((9 * dist (Γ₀ j₀) (Γ₁ j₀) - δ) / (2 * (C_rem * Real.exp ‖M‖ + 1)))
  have hlo : 0 < lo := by
    have hnum : 0 < 9 * dist (Γ₀ j₀) (Γ₁ j₀) - δ := sub_pos.mpr hj₀
    have hden : 0 < 2 * (C_rem * Real.exp ‖M‖ + 1) := by positivity
    exact lt_min one_pos (div_pos hnum hden)
  have hlo1 : lo ≤ 1 := min_le_left _ _
  refine ⟨lo, hlo, fun ⟨_, hsafe⟩ ↦ ?_⟩
  let g₀ : ℝ → EuclideanSpace ℝ (Fin 4 × (Fin 3 × AgentIdx m)) :=
    fun s ↦ -(WithLp.toLp 2 (errorForcingVec W₀ (quinticLeaderS₄ Γ₀ Γ₁ lo s)))
  have hg₀_cont : Continuous g₀ := (continuous_toLp_errorForcing_quintic W₀ Γ₀ Γ₁ lo).neg
  obtain ⟨hx0, hx_sol⟩ := duhamelCutoffSol M hg₀_cont hlo
  let y₀ : ℝ → EuclideanSpace ℝ (Fin 4 × (Fin 3 × AgentIdx m)) :=
    fun t ↦ ∫ s in (0 : ℝ)..t, NormedSpace.exp ((-s) • M) (g₀ s)
  let x : ℝ → EuclideanSpace ℝ (Fin 4 × (Fin 3 × AgentIdx m)) :=
    fun t ↦ NormedSpace.exp (t • M) (if t ≤ lo then y₀ t else y₀ lo)
  let E_jet : ℝ → Fin 4 × (Fin 3 × AgentIdx m) → ℝ := fun t i ↦ (x t).ofLp i
  let r_d := clampedQuinticDesiredPos W₀ Γ₀ Γ₁ lo
  let r : AgentIdx m → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun a t ↦ r_d a t + WithLp.toLp 2 (fun c ↦ E_jet t (0, (c, a)))
  have hdiff : ∀ t ≥ 0, ∀ a : AgentIdx m, ∀ c : Fin 3,
      r a t c - r_d a t c = E_jet t (0, (c, a)) := fun _ _ _ _ ↦ by simp [r]
  have hE0 : E_jet 0 = 0 := by
    have hx0' : x 0 = 0 := hx0
    ext i; change (x 0).ofLp i = 0; rw [hx0']; rfl
  have hsol : ODE.IsLinearCaratheodorySolFrom M
      (Set.indicator (Icc 0 lo) fun s ↦
        -(WithLp.toLp 2 (errorForcingVec W₀ (quinticLeaderS₄ Γ₀ Γ₁ lo s))))
      0 (fun s ↦ WithLp.toLp 2 (E_jet s)) := by
    simpa [E_jet, g₀, x, y₀] using hx_sol
  have htr := hsafe r E_jet hdiff hE0 hsol (Sum.inl j₀) lo hlo.le
  let P3 : ℝ → (EuclideanSpace ℝ (Fin 4 × (Fin 3 × AgentIdx m)) →L[ℝ]
      EuclideanSpace ℝ (Fin 4 × (Fin 3 × AgentIdx m))) :=
    fun τ ↦ (1 : _ →L[ℝ] _) + τ • M + (2⁻¹ : ℝ) • (τ • M) ^ 2 + (6⁻¹ : ℝ) • (τ • M) ^ 3
  let rem : ℝ → (EuclideanSpace ℝ (Fin 4 × (Fin 3 × AgentIdx m)) →L[ℝ]
      EuclideanSpace ℝ (Fin 4 × (Fin 3 × AgentIdx m))) :=
    fun τ ↦ NormedSpace.exp (τ • M) - P3 τ
  have hexp_neg_cont : Continuous (fun s : ℝ ↦ NormedSpace.exp ((-s) • M) (g₀ s)) :=
    isBoundedBilinearMap_apply.continuous.comp
      (((differentiable_exp_smul_const ℝ M).continuous.comp continuous_neg).prodMk hg₀_cont)
  have hP3_cont : Continuous (fun s : ℝ ↦ P3 (lo - s) (g₀ s)) := by
    have hτ : Continuous (fun s : ℝ ↦ lo - s) := continuous_const.sub continuous_id
    have hM1 : Continuous (fun s : ℝ ↦ M (g₀ s)) := M.continuous.comp hg₀_cont
    have hM2 : Continuous (fun s : ℝ ↦ M (M (g₀ s))) := M.continuous.comp hM1
    have hM3 : Continuous (fun s : ℝ ↦ M (M (M (g₀ s)))) := M.continuous.comp hM2
    have hpe : ∀ s : ℝ, P3 (lo - s) (g₀ s) = g₀ s + (lo - s) • M (g₀ s) +
        ((2⁻¹ : ℝ) * (lo - s) ^ 2) • M (M (g₀ s)) +
        ((6⁻¹ : ℝ) * (lo - s) ^ 3) • M (M (M (g₀ s))) := fun s ↦ by
      dsimp only [P3]
      simp only [add_apply, one_apply_eq_self, smul_apply, pow_two, pow_three,
        mul_apply_eq_comp, map_smul, smul_smul, mul_assoc]
    simp_rw [hpe]
    exact ((hg₀_cont.add (hτ.smul hM1)).add
      ((continuous_const.mul (hτ.pow 2)).smul hM2)).add
      ((continuous_const.mul (hτ.pow 3)).smul hM3)
  have hexp_sub_cont : Continuous (fun s : ℝ ↦ NormedSpace.exp ((lo - s) • M) (g₀ s)) :=
    isBoundedBilinearMap_apply.continuous.comp
      (((differentiable_exp_smul_const ℝ M).continuous.comp
        (continuous_const.sub continuous_id)).prodMk hg₀_cont)
  have hrem_cont : Continuous (fun s : ℝ ↦ rem (lo - s) (g₀ s)) := by
    have heq : (fun s : ℝ ↦ rem (lo - s) (g₀ s)) =
        fun s ↦ NormedSpace.exp ((lo - s) • M) (g₀ s) - P3 (lo - s) (g₀ s) := rfl
    rw [heq]
    exact hexp_sub_cont.sub hP3_cont
  have hxT_eq : x lo =
      (∫ s in (0 : ℝ)..lo, P3 (lo - s) (g₀ s)) +
        ∫ s in (0 : ℝ)..lo, rem (lo - s) (g₀ s) := by
    have hy_eq : x lo = NormedSpace.exp (lo • M) (∫ s in (0 : ℝ)..lo,
        NormedSpace.exp ((-s) • M) (g₀ s)) := by
      simp [x, y₀]
    have hcomm := (NormedSpace.exp (lo • M)).intervalIntegral_comp_comm
      (hexp_neg_cont.intervalIntegrable (μ := volume) 0 lo)
    have heq : (fun s : ℝ ↦ NormedSpace.exp (lo • M) (NormedSpace.exp ((-s) • M) (g₀ s))) =
        fun s : ℝ ↦ NormedSpace.exp ((lo - s) • M) (g₀ s) := funext fun s ↦ by
      rw [← ContinuousLinearMap.exp_add_smul_apply, ← sub_eq_add_neg]
    have hsplit : (fun s : ℝ ↦ NormedSpace.exp ((lo - s) • M) (g₀ s)) =
        fun s ↦ P3 (lo - s) (g₀ s) + rem (lo - s) (g₀ s) := funext fun s ↦ by
      simp only [rem, sub_apply, add_sub_cancel]
    rw [hy_eq, ← hcomm, heq, hsplit]
    exact intervalIntegral.integral_add (hP3_cont.intervalIntegrable 0 lo)
      (hrem_cont.intervalIntegrable 0 lo)
  let proj : EuclideanSpace ℝ (Fin 4 × (Fin 3 × AgentIdx m)) →L[ℝ]
      EuclideanSpace ℝ (Fin 3) :=
    ({ toFun := fun v ↦ WithLp.toLp 2 (fun c : Fin 3 ↦ v.ofLp (0, (c, Sum.inl j₀)))
       map_add' := fun u v ↦ by ext c; simp
       map_smul' := fun r v ↦ by ext c; simp } :
      EuclideanSpace ℝ (Fin 4 × (Fin 3 × AgentIdx m)) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin 3)).toContinuousLinearMap
  have hproj_norm : ∀ v, ‖proj v‖ ≤ ‖v‖ := fun v ↦
    agentPosError_norm_le_errorJet_norm (Sum.inl j₀) fun _ ↦ rfl
  have hproj_P3 : ∀ s : ℝ, proj (P3 (lo - s) (g₀ s)) =
      (((lo - s) ^ 3 / 6) * (-quinticBlendSnap lo s)) • (Γ₁ j₀ - Γ₀ j₀) := fun s ↦ by
    ext c
    have hc := cubic_poly_apply_neg_forcing K₁ K₂ K₃ K₄ W₀ (quinticLeaderS₄ Γ₀ Γ₁ lo s)
      (lo - s) c j₀
    change (P3 (lo - s) (g₀ s)).ofLp (0, (c, Sum.inl j₀)) = _
    rw [show g₀ s = -(WithLp.toLp 2 (errorForcingVec W₀ (quinticLeaderS₄ Γ₀ Γ₁ lo s))) from rfl,
      hc, quinticLeaderS₄_apply, quinticSegmentSnap_apply]
    simp only [PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
    ring
  have hint_snap : ∫ s in (0 : ℝ)..lo, ((lo - s) ^ 3 / 6) * (-quinticBlendSnap lo s) = 9 := by
    let F : ℝ → ℝ := fun s ↦ (15 / lo ^ 4) * (lo - s) ^ 4 - (24 / lo ^ 5) * (lo - s) ^ 5
    have hF_deriv : ∀ s : ℝ, HasDerivAt F (((lo - s) ^ 3 / 6) * (-quinticBlendSnap lo s)) s :=
      fun s ↦ by
      have hTs : HasDerivAt (fun u ↦ lo - u) (-1) s := (hasDerivAt_id s).const_sub lo
      have h4 := (hTs.pow 4).const_mul (15 / lo ^ 4)
      have h5 := (hTs.pow 5).const_mul (24 / lo ^ 5)
      refine (h4.sub h5).congr_deriv ?_
      rw [quinticBlendSnap_def]; field_simp [hlo.ne']; ring
    have hcont : Continuous (fun s ↦ ((lo - s) ^ 3 / 6) * (-quinticBlendSnap lo s)) :=
      (((continuous_const.sub continuous_id).pow 3).div_const 6).mul
        (((continuous_const.mul continuous_id).sub continuous_const).neg)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hF_deriv s)
      (hcont.intervalIntegrable 0 lo)]
    dsimp [F]
    have h1 : (15 / lo ^ 4) * lo ^ 4 = 15 := by field_simp [hlo.ne']
    have h2 : (24 / lo ^ 5) * lo ^ 5 = 24 := by field_simp [hlo.ne']
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      sub_zero, zero_sub]
    linarith
  have hmain_int :
      proj (∫ s in (0 : ℝ)..lo, P3 (lo - s) (g₀ s)) = (9 : ℝ) • (Γ₁ j₀ - Γ₀ j₀) := by
    rw [← proj.intervalIntegral_comp_comm (hP3_cont.intervalIntegrable 0 lo)]
    simp_rw [hproj_P3]
    rw [intervalIntegral.integral_smul_const, hint_snap]
  have hrem_bound : ∀ s ∈ uIcc (0 : ℝ) lo,
      ‖rem (lo - s) (g₀ s)‖ ≤ C_rem * Real.exp ‖M‖ := fun s hs ↦ by
    rw [uIcc_of_le hlo.le] at hs
    have hτ0 : 0 ≤ lo - s := sub_nonneg.mpr hs.2
    have hτ_le : lo - s ≤ lo := sub_le_self lo hs.1
    have hτ_le1 : lo - s ≤ 1 := hτ_le.trans hlo1
    have hrem_op := norm_exp_sub_cubic_le M hτ0
    have hgs_bound : ‖g₀ s‖ ≤ C_H * ((360 / lo ^ 4) * DΓ) := by
      calc ‖g₀ s‖
          = ‖WithLp.toLp 2 (errorForcingVec W₀ (quinticLeaderS₄ Γ₀ Γ₁ lo s))‖ := by
            simp [g₀, norm_neg]
        _ ≤ C_H * ‖WithLp.toLp 2 (quinticLeaderS₄ Γ₀ Γ₁ lo s)‖ := hFH _
        _ ≤ C_H * ((360 / lo ^ 4) * DΓ) :=
            mul_le_mul_of_nonneg_left (norm_toLp_quinticLeaderS₄_le Γ₀ Γ₁ hlo hs) hCH.le
    have hexp_le : Real.exp ((lo - s) * ‖M‖) ≤ Real.exp ‖M‖ := by
      rw [Real.exp_le_exp]
      exact mul_le_of_le_one_left (norm_nonneg M) hτ_le1
    have hpow_le : (lo - s) ^ 4 ≤ lo ^ 4 := by
      gcongr
    calc ‖rem (lo - s) (g₀ s)‖
        ≤ ‖rem (lo - s)‖ * ‖g₀ s‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (((lo - s) * ‖M‖) ^ 4 * Real.exp ((lo - s) * ‖M‖)) *
            (C_H * ((360 / lo ^ 4) * DΓ)) :=
          mul_le_mul hrem_op hgs_bound (norm_nonneg _) (by positivity)
      _ ≤ (lo ^ 4 * ‖M‖ ^ 4 * Real.exp ‖M‖) * (C_H * ((360 / lo ^ 4) * DΓ)) := by
          gcongr
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right hpow_le (by positivity)
      _ = C_rem * Real.exp ‖M‖ := by
          dsimp [C_rem]; field_simp [hlo.ne']
  have hrem_int : ‖proj (∫ s in (0 : ℝ)..lo, rem (lo - s) (g₀ s))‖ ≤
      lo * (C_rem * Real.exp ‖M‖) := by
    calc ‖proj (∫ s in (0 : ℝ)..lo, rem (lo - s) (g₀ s))‖
        ≤ ‖∫ s in (0 : ℝ)..lo, rem (lo - s) (g₀ s)‖ := hproj_norm _
      _ ≤ ∫ s in (0 : ℝ)..lo, ‖rem (lo - s) (g₀ s)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hlo.le
      _ ≤ ∫ _ in (0 : ℝ)..lo, C_rem * Real.exp ‖M‖ :=
          intervalIntegral.integral_mono_on hlo.le
            (hrem_cont.norm.intervalIntegrable 0 lo) intervalIntegrable_const fun s hs ↦
              hrem_bound s (by rwa [uIcc_of_le hlo.le])
      _ = lo * (C_rem * Real.exp ‖M‖) := by
          simp [sub_zero, smul_eq_mul]; ring
  have hproj_x : proj (x lo) = r (Sum.inl j₀) lo - r_d (Sum.inl j₀) lo := by
    ext c; simp [proj, r, E_jet]
  have hsplit_main : (9 : ℝ) • (Γ₁ j₀ - Γ₀ j₀) =
      (r (Sum.inl j₀) lo - r_d (Sum.inl j₀) lo) -
        proj (∫ s in (0 : ℝ)..lo, rem (lo - s) (g₀ s)) := by
    rw [← hproj_x, hxT_eq, map_add, hmain_int]; abel
  have h9norm : 9 * dist (Γ₀ j₀) (Γ₁ j₀) = ‖(9 : ℝ) • (Γ₁ j₀ - Γ₀ j₀)‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), dist_comm, dist_eq_norm]
  have hlow : 9 * dist (Γ₀ j₀) (Γ₁ j₀) ≤
      ‖r (Sum.inl j₀) lo - r_d (Sum.inl j₀) lo‖ +
        lo * (C_rem * Real.exp ‖M‖) := by
    rw [h9norm, hsplit_main]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl hrem_int)
  have hrem_small : lo * (C_rem * Real.exp ‖M‖) ≤ (9 * dist (Γ₀ j₀) (Γ₁ j₀) - δ) / 2 := by
    have hle : lo ≤ (9 * dist (Γ₀ j₀) (Γ₁ j₀) - δ) / (2 * (C_rem * Real.exp ‖M‖ + 1)) :=
      min_le_right _ _
    have hden : 0 < C_rem * Real.exp ‖M‖ + 1 := by positivity
    calc lo * (C_rem * Real.exp ‖M‖)
        ≤ ((9 * dist (Γ₀ j₀) (Γ₁ j₀) - δ) / (2 * (C_rem * Real.exp ‖M‖ + 1))) *
            (C_rem * Real.exp ‖M‖ + 1) :=
          mul_le_mul hle (by linarith) (by positivity)
            (div_nonneg (sub_pos.mpr hj₀).le (by positivity))
      _ = (9 * dist (Γ₀ j₀) (Γ₁ j₀) - δ) / 2 := by
          field_simp [hden.ne']
  linarith

/-- **Hover-margin rotor-speed safety (`safety omega`)**: under `p.IsPhysical` and
`hoverRotorSpeed p < ωMax`, there exists `ε > 0` such that any thrust/torque input within `ε`
of the hover equilibrium `(p.m * p.g, 0, 0, 0)` yields four strictly positive rotor angular speeds
at most `ωMax`. -/
theorem exists_rotorSpeedSafety_near_hover {p : RigidQuadcopter} (hp : p.IsPhysical)
    {ωMax : ℝ} (hω : hoverRotorSpeed p < ωMax) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (p_t τφ τθ τψ : ℝ),
      |p_t - p.m * p.g| < ε → |τφ| < ε → |τθ| < ε → |τψ| < ε →
      let ωSq := rotorMixingMatrixInv p.b p.l p.k *ᵥ ![p_t, τφ, τθ, τψ]
      (∀ j : Fin 4, 0 < ωSq j ∧ 0 < Real.sqrt (ωSq j) ∧ Real.sqrt (ωSq j) ≤ ωMax) ∧
        rotorMixingMatrix p.b p.l p.k *ᵥ (fun j ↦ Real.sqrt (ωSq j) ^ 2) =
          ![p_t, τφ, τθ, τψ] := by
  let M_inv := rotorMixingMatrixInv p.b p.l p.k
  let M := rotorMixingMatrix p.b p.l p.k
  have hM_inv : M * M_inv = 1 := rotorMixingMatrix_mul_inv hp.b_ne_zero hp.l_ne_zero hp.k_ne_zero
  have hinv_M : M_inv * M = 1 := rotorMixingMatrix_inv_mul hp.b_ne_zero hp.l_ne_zero hp.k_ne_zero
  have hhover_sq : M_inv *ᵥ ![p.m * p.g, 0, 0, 0] = fun _ ↦ hoverRotorSpeedSq p := by
    calc M_inv *ᵥ ![p.m * p.g, 0, 0, 0]
        = M_inv *ᵥ (M *ᵥ (fun _ ↦ hoverRotorSpeed p ^ 2)) := by
          rw [rotorMixingMatrix_hover hp]
      _ = (M_inv * M) *ᵥ (fun _ ↦ hoverRotorSpeed p ^ 2) := Matrix.mulVec_mulVec _ _ _
      _ = fun _ ↦ hoverRotorSpeed p ^ 2 := by rw [hinv_M, Matrix.one_mulVec]
      _ = fun _ ↦ hoverRotorSpeedSq p := by simp [hoverRotorSpeed_sq hp]
  have hpos_hov := hoverRotorSpeed_pos hp
  have hlt_sq : hoverRotorSpeedSq p < ωMax ^ 2 := by
    rw [← hoverRotorSpeed_sq hp]
    exact sq_lt_sq' (by linarith [hpos_hov.2]) hω
  let margin : ℝ := min (hoverRotorSpeedSq p) (ωMax ^ 2 - hoverRotorSpeedSq p)
  have hmargin : 0 < margin := lt_min hpos_hov.1 (sub_pos.mpr hlt_sq)
  let C_inv : ℝ := (∑ j : Fin 4, ∑ r : Fin 4, |M_inv j r|) + 1
  have hCinv : 0 < C_inv := by positivity
  let ε : ℝ := margin / (2 * C_inv)
  have hε : 0 < ε := by positivity
  refine ⟨ε, hε, fun p_t τφ τθ τψ hp_t hφ hθ hψ ↦ ?_⟩
  dsimp only
  let ωSq := M_inv *ᵥ ![p_t, τφ, τθ, τψ]
  let δu : Fin 4 → ℝ := ![p_t - p.m * p.g, τφ, τθ, τψ]
  have hδu : ∀ r : Fin 4, |δu r| < ε := fun r ↦ by
    fin_cases r <;> simpa [δu] using ‹_›
  have hsplit : ![p_t, τφ, τθ, τψ] = ![p.m * p.g, 0, 0, 0] + δu := by
    ext r; fin_cases r <;> simp [δu]
  have hbound : ∀ j : Fin 4, |ωSq j - hoverRotorSpeedSq p| ≤ margin / 2 := fun j ↦ by
    have hdiff : ωSq j - hoverRotorSpeedSq p = (M_inv *ᵥ δu) j := by
      dsimp [ωSq]; rw [hsplit, Matrix.mulVec_add, Pi.add_apply, hhover_sq]; ring
    rw [hdiff, Matrix.mulVec, dotProduct]
    calc |∑ r : Fin 4, M_inv j r * δu r|
        ≤ ∑ r : Fin 4, |M_inv j r * δu r| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ r : Fin 4, |M_inv j r| * |δu r| := by simp only [abs_mul]
      _ ≤ ∑ r : Fin 4, |M_inv j r| * ε :=
          Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hδu r).le (abs_nonneg _)
      _ = (∑ r : Fin 4, |M_inv j r|) * ε := (Finset.sum_mul _ _ _).symm
      _ ≤ C_inv * ε := by
          refine mul_le_mul_of_nonneg_right ?_ hε.le
          have hj : ∑ r : Fin 4, |M_inv j r| ≤ ∑ i : Fin 4, ∑ r : Fin 4, |M_inv i r| :=
            Finset.single_le_sum (f := fun i : Fin 4 ↦ ∑ r : Fin 4, |M_inv i r|)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
          linarith
      _ = margin / 2 := by dsimp [ε]; field_simp [hCinv.ne']
  have hj_bounds : ∀ j : Fin 4, 0 < ωSq j ∧ 0 < Real.sqrt (ωSq j) ∧ Real.sqrt (ωSq j) ≤ ωMax :=
    fun j ↦ by
    have hb := abs_le.mp (hbound j)
    have hlo : 0 < ωSq j := by
      linarith [min_le_left (hoverRotorSpeedSq p) (ωMax ^ 2 - hoverRotorSpeedSq p)]
    have hhi : ωSq j ≤ ωMax ^ 2 := by
      linarith [min_le_right (hoverRotorSpeedSq p) (ωMax ^ 2 - hoverRotorSpeedSq p)]
    refine ⟨hlo, Real.sqrt_pos.mpr hlo, ?_⟩
    exact Real.sqrt_le_iff.mpr ⟨by linarith [hpos_hov.2], hhi⟩
  refine ⟨hj_bounds, ?_⟩
  have hsq : (fun j : Fin 4 ↦ Real.sqrt (ωSq j) ^ 2) = ωSq := funext fun j ↦
    Real.sq_sqrt (hj_bounds j).1.le
  rw [hsq]
  dsimp [ωSq]
  rw [Matrix.mulVec_mulVec, hM_inv, Matrix.one_mulVec]

end ClampedQuinticAndSafeTime

section BisectionSafety

/-- Every bracket of `Optimization.bisectionIter` lies in `[lo, hi]` when `lo ≤ hi`. -/
theorem bisectionIter_mem_Icc (safe : ℝ → Prop) {lo hi : ℝ} (h : lo ≤ hi) (k : ℕ) :
    lo ≤ (Optimization.bisectionIter safe lo hi k).1 ∧
      (Optimization.bisectionIter safe lo hi k).2 ≤ hi := by
  have hmono : (Optimization.bisectionIter safe lo hi 0).1 ≤
      (Optimization.bisectionIter safe lo hi k).1 :=
    Optimization.bisectionIter_fst_mono safe h (Nat.zero_le k)
  have hanti : (Optimization.bisectionIter safe lo hi k).2 ≤
      (Optimization.bisectionIter safe lo hi 0).2 :=
    Optimization.bisectionIter_snd_anti safe h (Nat.zero_le k)
  rw [Optimization.bisectionIter_zero] at hmono hanti
  exact ⟨hmono, hanti⟩

/-- Bracket invariant for `Optimization.bisectionIter`: if `¬ safe lo` and `safe hi`, then every
iterate satisfies `¬ safe l_k` and `safe u_k`. -/
theorem bisectionIter_invariant (safe : ℝ → Prop) {lo hi : ℝ} (hlo : ¬ safe lo) (hhi : safe hi)
    (k : ℕ) :
    ¬ safe (Optimization.bisectionIter safe lo hi k).1 ∧
      safe (Optimization.bisectionIter safe lo hi k).2 := by
  induction k with
  | zero => simpa using ⟨hlo, hhi⟩
  | succ k ih =>
    rw [Optimization.bisectionIter_succ]
    set lu := Optimization.bisectionIter safe lo hi k
    by_cases hmid : safe ((lu.1 + lu.2) / 2)
    · rw [Optimization.bisectionStep_of_pos hmid]
      exact ⟨ih.1, hmid⟩
    · rw [Optimization.bisectionStep_of_neg hmid]
      exact ⟨hmid, ih.2⟩

/-- **Convergence of `Optimization.bisectionIter` (`mainECC.tex:400`)**: both endpoints converge to
a common threshold `T* ∈ [lo, hi]` with geometric error bound `|u_k - T*| ≤ (hi - lo) / 2 ^ k`. -/
theorem exists_tendsto_bisectionIter (safe : ℝ → Prop) {lo hi : ℝ} (h : lo ≤ hi) :
    ∃ T_star ∈ Icc lo hi,
      Tendsto (fun k ↦ (Optimization.bisectionIter safe lo hi k).1) atTop (𝓝 T_star) ∧
      Tendsto (fun k ↦ (Optimization.bisectionIter safe lo hi k).2) atTop (𝓝 T_star) ∧
      ∀ k : ℕ, |(Optimization.bisectionIter safe lo hi k).2 - T_star| ≤ (hi - lo) / 2 ^ k := by
  let a : ℕ → ℝ := fun k ↦ (Optimization.bisectionIter safe lo hi k).1
  let b : ℕ → ℝ := fun k ↦ (Optimization.bisectionIter safe lo hi k).2
  have ha_mono := Optimization.bisectionIter_fst_mono safe h
  have ha_bdd : BddAbove (range a) := by
    refine ⟨hi, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact (Optimization.bisectionIter_fst_le_snd safe h k).trans
      (bisectionIter_mem_Icc safe h k).2
  let T_star := ⨆ k : ℕ, a k
  have ha_lim : Tendsto a atTop (𝓝 T_star) := tendsto_atTop_ciSup ha_mono ha_bdd
  have hT_lo : lo ≤ T_star := by
    simpa [a] using le_ciSup ha_bdd 0
  have hT_hi : T_star ≤ hi := ciSup_le fun k ↦
    (Optimization.bisectionIter_fst_le_snd safe h k).trans (bisectionIter_mem_Icc safe h k).2
  have hlen_lim : Tendsto (fun k : ℕ ↦ (hi - lo) / 2 ^ k) atTop (𝓝 0) := by
    have hpow : Tendsto (fun k : ℕ ↦ ((1 / 2 : ℝ) ^ k)) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa only [one_div, inv_pow, ← div_eq_mul_inv, mul_zero] using hpow.const_mul (hi - lo)
  have hb_lim : Tendsto b atTop (𝓝 T_star) := by
    have hsum : (fun k ↦ a k + (hi - lo) / 2 ^ k) = b := funext fun k ↦ by
      have hk := Optimization.bisectionIter_width safe lo hi k
      linarith
    simpa only [hsum, add_zero] using ha_lim.add hlen_lim
  refine ⟨T_star, ⟨hT_lo, hT_hi⟩, ha_lim, hb_lim, fun k ↦ ?_⟩
  have hbk : T_star ≤ b k := ciSup_le fun j ↦ by
    rcases le_total k j with hkj | hjk
    · exact (Optimization.bisectionIter_fst_le_snd safe h j).trans
        (Optimization.bisectionIter_snd_anti safe h hkj)
    · exact (ha_mono hjk).trans (Optimization.bisectionIter_fst_le_snd safe h k)
  rw [abs_of_nonneg (sub_nonneg.mpr hbk)]
  have hw := Optimization.bisectionIter_width safe lo hi k
  have hle : a k ≤ T_star := le_ciSup ha_bdd k
  dsimp only [a, b] at hle ⊢
  linarith

/-- When `safe` is upward-closed on `[lo, hi]` with `¬ safe lo` and `safe hi`, the limit of
`Optimization.bisectionIter` equals `sInf {t ∈ Icc lo hi | safe t}` and every `T ∈ (T*, hi]`
satisfies `safe T`. -/
theorem tendsto_bisectionIter_eq_sInf {safe : ℝ → Prop} {lo hi : ℝ} (h : lo ≤ hi)
    (hlo : ¬ safe lo) (hhi : safe hi)
    (hup : ∀ x y : ℝ, lo ≤ x → x ≤ y → y ≤ hi → safe x → safe y) :
    let T_star := ⨆ k : ℕ, (Optimization.bisectionIter safe lo hi k).1
    T_star = sInf {t ∈ Icc lo hi | safe t} ∧
      ∀ T ∈ Ioc T_star hi, safe T := by
  intro T_star
  let S : Set ℝ := {t ∈ Icc lo hi | safe t}
  obtain ⟨T', _, ha_lim, hb_lim, _⟩ := exists_tendsto_bisectionIter safe h
  have ha_bdd : BddAbove (range fun k ↦ (Optimization.bisectionIter safe lo hi k).1) := by
    refine ⟨hi, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact (Optimization.bisectionIter_fst_le_snd safe h k).trans
      (bisectionIter_mem_Icc safe h k).2
  have hT_eq : T_star = T' :=
    tendsto_nhds_unique (tendsto_atTop_ciSup (Optimization.bisectionIter_fst_mono safe h) ha_bdd)
      ha_lim
  have hlow : T_star ∈ lowerBounds S := by
    intro x hx
    rw [hT_eq]
    refine le_of_tendsto ha_lim (Eventually.of_forall fun k ↦ ?_)
    by_contra hlt; push Not at hlt
    have hmem := bisectionIter_mem_Icc safe h k
    have hle := (Optimization.bisectionIter_fst_le_snd safe h k).trans hmem.2
    have hinv := bisectionIter_invariant safe hlo hhi k
    exact hinv.1 (hup x _ hx.1.1 hlt.le hle hx.2)
  have hglb : IsGLB S T_star := by
    refine ⟨hlow, fun y hy ↦ ?_⟩
    rw [hT_eq]
    refine ge_of_tendsto hb_lim (Eventually.of_forall fun k ↦ ?_)
    have hmem := bisectionIter_mem_Icc safe h k
    have hord := hmem.1.trans (Optimization.bisectionIter_fst_le_snd safe h k)
    have hinv := bisectionIter_invariant safe hlo hhi k
    exact hy ⟨⟨hord, hmem.2⟩, hinv.2⟩
  refine ⟨(hglb.csInf_eq ⟨hi, ⟨⟨h, le_rfl⟩, hhi⟩⟩).symm, fun T hT ↦ ?_⟩
  have hT_lt : T' < T := hT_eq ▸ hT.1
  obtain ⟨k, hk⟩ := ((tendsto_order.mp hb_lim).2 T hT_lt).exists
  have hmem := bisectionIter_mem_Icc safe h k
  have hord := hmem.1.trans (Optimization.bisectionIter_fst_le_snd safe h k)
  have hinv := bisectionIter_invariant safe hlo hhi k
  exact hup (Optimization.bisectionIter safe lo hi k).2 T hord hk.le hT.2 hinv.2

/-- Formal combined safety predicate for bisection over candidate travel time `T`:
1. `0 < T`,
2. every travel time `T' ≥ T` satisfies `IsQuinticTrackingSafeAt` (Eq. `safety r`), and
3. the physical quadcopter admits a positive hover neighborhood satisfying
   `SatisfiesRotorSpeedSafety` (Eq. `safety omega`). -/
def IsFormalTimeSafe {m : ℕ} (K₁ K₂ K₃ K₄ : ℝ) (W₀ : Matrix (Fin m) (Fin 3) ℝ)
    (Γ₀ Γ₁ : Fin 3 → EuclideanSpace ℝ (Fin 3)) (δ : ℝ) (p : RigidQuadcopter) (ωMax : ℝ)
    (T : ℝ) : Prop :=
  0 < T ∧
    (∀ T' ≥ T, IsQuinticTrackingSafeAt K₁ K₂ K₃ K₄ W₀ Γ₀ Γ₁ δ T') ∧
    (∃ ε : ℝ, 0 < ε ∧ ∀ (p_t τφ τθ τψ : ℝ),
      |p_t - p.m * p.g| < ε → |τφ| < ε → |τθ| < ε → |τψ| < ε →
      ∀ (ω : AgentIdx m → Fin 4 → ℝ → ℝ),
        (∀ i t j, ω i j t = Real.sqrt
          ((rotorMixingMatrixInv p.b p.l p.k *ᵥ ![p_t, τφ, τθ, τψ]) j)) →
        SatisfiesRotorSpeedSafety ω ωMax 0)

/-- Unfolding identity for `IsFormalTimeSafe`. -/
theorem isFormalTimeSafe_def {m : ℕ} (K₁ K₂ K₃ K₄ : ℝ) (W₀ : Matrix (Fin m) (Fin 3) ℝ)
    (Γ₀ Γ₁ : Fin 3 → EuclideanSpace ℝ (Fin 3)) (δ : ℝ) (p : RigidQuadcopter) (ωMax : ℝ)
    (T : ℝ) :
    IsFormalTimeSafe K₁ K₂ K₃ K₄ W₀ Γ₀ Γ₁ δ p ωMax T =
      (0 < T ∧
        (∀ T' ≥ T, IsQuinticTrackingSafeAt K₁ K₂ K₃ K₄ W₀ Γ₀ Γ₁ δ T') ∧
        (∃ ε : ℝ, 0 < ε ∧ ∀ (p_t τφ τθ τψ : ℝ),
          |p_t - p.m * p.g| < ε → |τφ| < ε → |τθ| < ε → |τψ| < ε →
          ∀ (ω : AgentIdx m → Fin 4 → ℝ → ℝ),
            (∀ i t j, ω i j t = Real.sqrt
              ((rotorMixingMatrixInv p.b p.l p.k *ᵥ ![p_t, τφ, τθ, τψ]) j)) →
            SatisfiesRotorSpeedSafety ω ωMax 0)) := by
  unfold IsFormalTimeSafe; rfl

@[simp, grind =]
theorem isFormalTimeSafe_iff {m : ℕ} {K₁ K₂ K₃ K₄ : ℝ} {W₀ : Matrix (Fin m) (Fin 3) ℝ}
    {Γ₀ Γ₁ : Fin 3 → EuclideanSpace ℝ (Fin 3)} {δ : ℝ} {p : RigidQuadcopter} {ωMax : ℝ}
    {T : ℝ} :
    IsFormalTimeSafe K₁ K₂ K₃ K₄ W₀ Γ₀ Γ₁ δ p ωMax T ↔
      0 < T ∧
        (∀ T' ≥ T, IsQuinticTrackingSafeAt K₁ K₂ K₃ K₄ W₀ Γ₀ Γ₁ δ T') ∧
        (∃ ε : ℝ, 0 < ε ∧ ∀ (p_t τφ τθ τψ : ℝ),
          |p_t - p.m * p.g| < ε → |τφ| < ε → |τθ| < ε → |τψ| < ε →
          ∀ (ω : AgentIdx m → Fin 4 → ℝ → ℝ),
            (∀ i t j, ω i j t = Real.sqrt
              ((rotorMixingMatrixInv p.b p.l p.k *ᵥ ![p_t, τφ, τθ, τψ]) j)) →
            SatisfiesRotorSpeedSafety ω ωMax 0) := by
  unfold IsFormalTimeSafe; rfl

/-- `IsFormalTimeSafe` is upward-closed in the candidate travel time `T`. -/
theorem isFormalTimeSafe_mono {m : ℕ} {K₁ K₂ K₃ K₄ : ℝ} {W₀ : Matrix (Fin m) (Fin 3) ℝ}
    {Γ₀ Γ₁ : Fin 3 → EuclideanSpace ℝ (Fin 3)} {δ : ℝ} {p : RigidQuadcopter} {ωMax : ℝ}
    {x y : ℝ} (hxy : x ≤ y) (hx : IsFormalTimeSafe K₁ K₂ K₃ K₄ W₀ Γ₀ Γ₁ δ p ωMax x) :
    IsFormalTimeSafe K₁ K₂ K₃ K₄ W₀ Γ₀ Γ₁ δ p ωMax y :=
  ⟨hx.1.trans_le hxy, fun T' hT' ↦ hx.2.1 T' (hxy.trans hT'), hx.2.2⟩

/-- **Formal bisection existence & `sInf` convergence (`mainECC.tex:400`)**: under minimal
Routh–Hurwitz gains, nontrivial waypoint displacement (`δ < 9 * dist`), physical parameters,
and `hoverRotorSpeed p < ωMax`, there exists a valid initial bracket `0 < lo < hi` on which
`¬ IsFormalTimeSafe ... lo` and `IsFormalTimeSafe ... hi`, and `Optimization.bisectionIter`
converges to `sInf {t ∈ Icc lo hi | IsFormalTimeSafe ... t}` with every `T ∈ (T*, hi]` safe. -/
theorem exists_bisection_formalTimeSafe {m : ℕ} {K₁ K₂ K₃ K₄ δ ωMax : ℝ}
    (W₀ : Matrix (Fin m) (Fin 3) ℝ) (Γ₀ Γ₁ : Fin 3 → EuclideanSpace ℝ (Fin 3))
    (p : RigidQuadcopter)
    (hRH : 0 < K₁ ∧ 0 < K₃ ∧ 0 < K₄ ∧ K₁ ^ 2 * K₄ < (K₁ * K₂ - K₃) * K₃)
    (hδ : 0 < δ) (hdisp : ∃ j₀ : Fin 3, δ < 9 * dist (Γ₀ j₀) (Γ₁ j₀))
    (hp : p.IsPhysical) (hω : hoverRotorSpeed p < ωMax) :
    let safe := IsFormalTimeSafe K₁ K₂ K₃ K₄ W₀ Γ₀ Γ₁ δ p ωMax
    ∃ lo hi : ℝ, 0 < lo ∧ lo < hi ∧ ¬ safe lo ∧ safe hi ∧
      let T_star := ⨆ k : ℕ, (Optimization.bisectionIter safe lo hi k).1
      T_star ∈ Icc lo hi ∧
        Tendsto (fun k ↦ (Optimization.bisectionIter safe lo hi k).1) atTop (𝓝 T_star) ∧
        Tendsto (fun k ↦ (Optimization.bisectionIter safe lo hi k).2) atTop (𝓝 T_star) ∧
        T_star = sInf {t ∈ Icc lo hi | safe t} ∧
        ∀ T ∈ Ioc T_star hi, safe T := by
  intro safe
  obtain ⟨lo, hlo_pos, hunsafe⟩ := exists_unsafeTime_trackingSafety K₁ K₂ K₃ K₄ W₀ Γ₀ Γ₁ hdisp
  obtain ⟨T₀, hT₀, hsafe⟩ := exists_safeTime_trackingSafety W₀ Γ₀ Γ₁ hRH hδ
  obtain ⟨ε, hε, hrot⟩ := exists_rotorSpeedSafety_near_hover hp hω
  let hi : ℝ := max (lo + 1) T₀
  have hlo_lt_hi : lo < hi := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hnot_safe : ¬ safe lo := fun hs ↦ hunsafe (hs.2.1 lo le_rfl)
  have hhi_safe : safe hi := by
    refine ⟨hlo_pos.trans hlo_lt_hi, fun T' hT' ↦ hsafe T' ((le_max_right _ _).trans hT'),
      ε, hε, fun p_t τφ τθ τψ hp_t hφ hθ hψ ω hωeq i j t _ ↦ ?_⟩
    have hjb := (hrot p_t τφ τθ τψ hp_t hφ hθ hψ).1 j
    rw [hωeq i t j]
    exact ⟨hjb.2.1, hjb.2.2⟩
  obtain ⟨T', hT'mem, ha_lim, hb_lim, _⟩ := exists_tendsto_bisectionIter safe hlo_lt_hi.le
  have hbdd : BddAbove (range fun k ↦ (Optimization.bisectionIter safe lo hi k).1) := by
    refine ⟨hi, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact (Optimization.bisectionIter_fst_le_snd safe hlo_lt_hi.le k).trans
      (bisectionIter_mem_Icc safe hlo_lt_hi.le k).2
  have hT_eq : (⨆ k : ℕ, (Optimization.bisectionIter safe lo hi k).1) = T' :=
    tendsto_nhds_unique
      (tendsto_atTop_ciSup (Optimization.bisectionIter_fst_mono safe hlo_lt_hi.le) hbdd) ha_lim
  have hsInf := tendsto_bisectionIter_eq_sInf hlo_lt_hi.le hnot_safe hhi_safe
    fun _ _ _ hxy _ hx ↦ isFormalTimeSafe_mono hxy hx
  refine ⟨lo, hi, hlo_pos, hlo_lt_hi, hnot_safe, hhi_safe, ?_, ?_, ?_, hsInf.1, hsInf.2⟩
  · simpa only [hT_eq] using hT'mem
  · simpa only [hT_eq] using ha_lim
  · simpa only [hT_eq] using hb_lim

end BisectionSafety

section Witness

/-- Concrete 3-waypoint path `(0,0,0) → (3,0,0) → (3,4,0)` in `ℝ³` (`length = 3 + 4 = 7`). -/
noncomputable def witnessWaypoints : Fin 3 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.toLp 2 ![0, 0, 0]
  | 1 => WithLp.toLp 2 ![3, 0, 0]
  | 2 => WithLp.toLp 2 ![3, 4, 0]

private lemma witnessWaypoints_seg_lengths :
    segmentLength witnessWaypoints 0 = 3 ∧ segmentLength witnessWaypoints 1 = 4 ∧
      totalPathLength witnessWaypoints = 7 := by
  have h0 : segmentLength witnessWaypoints 0 = 3 := by
    rw [segmentLength_apply, EuclideanSpace.dist_eq, Fin.sum_univ_three]
    norm_num [witnessWaypoints, Real.dist_eq]
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1 : segmentLength witnessWaypoints 1 = 4 := by
    rw [segmentLength_apply, EuclideanSpace.dist_eq, Fin.sum_univ_three]
    norm_num [witnessWaypoints, Real.dist_eq]
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨h0, h1, ?_⟩
  rw [totalPathLength_def, Fin.sum_univ_two, h0, h1]; norm_num

/-- Joint non-vacuity witness for Section 5 on `witnessWaypoints`, `witnessLeaders`, `witnessW₀`,
`K = (10, 35, 50, 35)`, `standardQuadcopter`, `δ = 0.5`, and `ω_r^max = 750`, including
coupled tracking safety (`IsQuinticTrackingSafeAt`), small-`T` safety violation, and formal
`Optimization.bisectionIter` convergence on `IsFormalTimeSafe`. -/
theorem witness_waypoint_planning :
    let Γ₀ : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
      fun j ↦ embedXY (witnessLeaders j) + witnessWaypoints 0
    let Γ₁ : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
      fun j ↦ embedXY (witnessLeaders j) + witnessWaypoints 1
    let safe := IsFormalTimeSafe 10 35 50 35 witnessW₀ Γ₀ Γ₁ 0.5 standardQuadcopter 750
    totalPathLength witnessWaypoints = 7 ∧
      (∀ T : ℝ, 0 < T →
        linearSegmentTime witnessWaypoints T 0 + linearSegmentTime witnessWaypoints T 1 = T) ∧
      (∀ t ∈ Icc (0 : ℝ) 10,
        quinticSegmentTraj (witnessWaypoints 0) (witnessWaypoints 1) 10 t ∈
          segment ℝ (witnessWaypoints 0) (witnessWaypoints 1) ∧
        ‖quinticSegmentSnap (witnessWaypoints 0) (witnessWaypoints 1) 10 t‖ ≤
          360 / 10 ^ 4 * 3) ∧
      (∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T_j ≥ T₀,
        IsQuinticTrackingSafeAt 10 35 50 35 witnessW₀ Γ₀ Γ₁ 0.5 T_j) ∧
      (∃ lo : ℝ, 0 < lo ∧ ¬ IsQuinticTrackingSafeAt 10 35 50 35 witnessW₀ Γ₀ Γ₁ 0.5 lo) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ (p_t τφ τθ τψ : ℝ),
        |p_t - standardQuadcopter.m * standardQuadcopter.g| < ε →
        |τφ| < ε → |τθ| < ε → |τψ| < ε →
        let ωSq := rotorMixingMatrixInv standardQuadcopter.b
          standardQuadcopter.l standardQuadcopter.k *ᵥ ![p_t, τφ, τθ, τψ]
        ∀ j : Fin 4, 0 < ωSq j ∧ 0 < Real.sqrt (ωSq j) ∧ Real.sqrt (ωSq j) ≤ 750) ∧
      (∃ lo hi : ℝ, 0 < lo ∧ lo < hi ∧ ¬ safe lo ∧ safe hi ∧
        let T_star := ⨆ k : ℕ, (Optimization.bisectionIter safe lo hi k).1
        T_star ∈ Icc lo hi ∧
          Tendsto (fun k ↦ (Optimization.bisectionIter safe lo hi k).1) atTop (𝓝 T_star) ∧
          Tendsto (fun k ↦ (Optimization.bisectionIter safe lo hi k).2) atTop (𝓝 T_star) ∧
          T_star = sInf {t ∈ Icc lo hi | safe t} ∧
          ∀ T ∈ Ioc T_star hi, safe T) := by
  intro Γ₀ Γ₁ safe
  obtain ⟨h0, _, htot⟩ := witnessWaypoints_seg_lengths
  have hRH : 0 < (10 : ℝ) ∧ 0 < (50 : ℝ) ∧ 0 < (35 : ℝ) ∧
      (10 : ℝ) ^ 2 * 35 < (10 * 35 - 50) * 50 := by norm_num
  have hdist0 : dist (Γ₀ 0) (Γ₁ 0) = 3 := by
    simpa [Γ₀, Γ₁, dist_add_left] using h0
  have hdisp : ∃ j₀ : Fin 3, (0.5 : ℝ) < 9 * dist (Γ₀ j₀) (Γ₁ j₀) := ⟨0, by rw [hdist0]; norm_num⟩
  obtain ⟨T₀, hT₀, hsafe⟩ := exists_safeTime_trackingSafety witnessW₀ Γ₀ Γ₁ hRH
    (by norm_num : (0 : ℝ) < 0.5)
  obtain ⟨lo₀, hlo₀, hunsafe⟩ := exists_unsafeTime_trackingSafety 10 35 50 35 witnessW₀ Γ₀ Γ₁ hdisp
  obtain ⟨ε, hε, hrot⟩ := exists_rotorSpeedSafety_near_hover isPhysical_standardQuadcopter
    hoverRotorSpeed_lt_750_standard.2
  have hbis := exists_bisection_formalTimeSafe witnessW₀ Γ₀ Γ₁ standardQuadcopter hRH
    (by norm_num : (0 : ℝ) < 0.5) hdisp isPhysical_standardQuadcopter
    hoverRotorSpeed_lt_750_standard.2
  refine ⟨htot, fun T _ ↦ ?_, fun t ht ↦ ?_, ⟨T₀, hT₀, hsafe⟩, ⟨lo₀, hlo₀, hunsafe⟩,
    ⟨ε, hε, fun p_t τφ τθ τψ hp hφ hθ hψ ↦ (hrot p_t τφ τθ τψ hp hφ hθ hψ).1⟩, hbis⟩
  · have hsum := sum_linearSegmentTime_eq (by rw [htot]; norm_num) T
    simpa only [Fin.sum_univ_two] using hsum
  · have hdist : dist (witnessWaypoints 0) (witnessWaypoints 1) = 3 := h0
    exact ⟨quinticSegmentTraj_mem_segment _ _ (by norm_num) ht,
      (norm_quinticSegmentSnap_le (witnessWaypoints 0) (witnessWaypoints 1)
        (by norm_num) ht).trans_eq (by rw [hdist])⟩

end Witness

end Papers.arxiv_2111_05821

end
