/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zehao Dou, Yuanzhi Li, "On the One-sided
   Convergence of Adam-type Algorithms in Non-convex Non-concave Min-max Optimization",
   arXiv:2109.14213 (v1), https://arxiv.org/abs/2109.14213. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2109_14213.Basic

import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Tactic.Positivity

/-!
# Stochastic Extra-Gradient (SEG) with Variable Mini-Batch Sizes

Formalization of the Stochastic Extra-Gradient (SEG) algorithm with iteration-dependent mini-batch
sizes and its non-asymptotic convergence analysis for constrained and unconstrained Minty
Variational Inequalities in Dou and Li (`arXiv:2109.14213v1`), *On the One-sided Convergence of
Adam-type Algorithms in Non-convex Non-concave Min-max Optimization* (Appendix D, Section D.1):

1. **Constrained MVI and projected gradient mapping**: `IsStandardMVIOn`, `segGradMapNorm`,
   reduction to `IsStandardMVI` and `α * ‖V z‖` on `Set.univ`.
2. **Hilbert projection properties**: obtuse-angle characterization `lemma_proj_inner_le_zero`,
   sharp squared-distance inequality `lemma_proj_dist_sq_le`, and non-expansiveness
   `lemma_proj_nonexpansive`.
3. **Batch SEG trajectory model and constructive recursion**: `SEGRun` using
   `UnboundedBatchOracleEval` (without bounded-gradient or bounded-domain assumptions), automatic
   propagation of measurability and `L²` integrability across iterations, and constructive
   realization `segTrajectoryZ` / `segTrajectoryZHat` from arbitrary martingale-difference oracle
   perturbations.
4. **Per-step Extra-Gradient descent inequality**: `lemma_seg` and `segGradMapNorm_sq_le`.
5. **Convergence theorems and sample-complexity schedules**: `thm_seg_constrained`,
   `thm_seg_constrained_of_pos`, `thm_seg_unconstrained`, deterministic-initialization corollaries,
   constant-batch complexity `remark_seg_const_batch`, linearly increasing batch bound
   `remark_seg_linear_batch`, and a concrete 2D bilinear saddle-game stochastic witness
   `exists_nontrivial_segRun_planarSkew`.

## Main declarations

- `IsStandardMVIOn`, `isStandardMVIOn_def`, `isStandardMVIOn_iff`, `isStandardMVIOn_univ_iff`:
  constrained Minty Variational Inequality condition on a subset `Z ⊆ E`.
- `segGradMapNorm`, `segGradMapNorm_def`, `segGradMapNorm_apply`, `segGradMapNorm_univ`:
  projected gradient-mapping residual norm `r_α(z) = ‖z - Π_Z(z + α • V z)‖`.
- `lemma_proj_inner_le_zero`, `lemma_proj_dist_sq_le`, `lemma_proj_nonexpansive`:
  metric projection variational and contraction inequalities.
- `SEGRun`, `segTrajectoryZ`, `segTrajectoryZHat`, `segRun_segTrajectory`:
  stochastic Extra-Gradient execution with variable mini-batch sizes and constructive trajectory
  builder.
- `lemma_seg`, `segGradMapNorm_sq_le`: pointwise Extra-Gradient descent and residual bounds.
- `thm_seg_constrained`, `thm_seg_constrained_of_pos`, `thm_seg_unconstrained`,
  `thm_seg_constrained_const_init`, `thm_seg_unconstrained_const_init`:
  non-asymptotic convergence of projected and unconstrained SEG.
- `remark_seg_const_batch`, `remark_seg_linear_batch`: sample-complexity bounds for constant and
  linearly increasing mini-batch schedules.
- `exists_nontrivial_segRun_planarSkew`: concrete stochastic 2D saddle-game non-vacuity witness on
  the unit closed ball in `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

- `main.tex:632-645, 762-768` (``): `SEGRun`, `segTrajectoryZ`,
  `segTrajectoryZHat`, `segRun_segTrajectory`.
- `main.tex:674-692` (``): `IsStandardMVIOn`, `segGradMapNorm`,
  `segGradMapNorm_univ`, `thm_seg_constrained`, `thm_seg_constrained_of_pos`,
  `thm_seg_unconstrained`, `thm_seg_constrained_const_init`, `thm_seg_unconstrained_const_init`.
- `main.tex:693-695` (Remark following ``): `remark_seg_const_batch`,
  `remark_seg_linear_batch`.
- `main.tex:771-775` (``): `lemma_proj_inner_le_zero`, `lemma_proj_dist_sq_le`,
  `lemma_proj_nonexpansive`.
- `main.tex:777-838` (``): `lemma_seg_step`, `lemma_seg`.
- `main.tex:840-873` (`` and proof of ``):
  `segGradMapNorm_sq_le`, `thm_seg_constrained`.

## Formalization notes

- In `main.tex:772` (`` (1)) of `arXiv:2109.14213v1`, the first inequality is
  written with a reversed direction sign as `‖x - Π_Z(x)‖^2 + ‖Π_Z(x) - z‖^2 ≥ ‖x - z‖^2`,
  whereas `main.tex:789` immediately uses the valid `≤` inequality
  `‖Π_Z(x) - z*‖^2 ≤ ‖x - z*‖^2 - ‖x - Π_Z(x)‖^2`. `lemma_proj_dist_sq_le` proves the sharp `≤`
  bound (see `Papers/arxiv_2109_14213/README.md` Formalization Notes §3).
-/

public section

namespace Papers.arxiv_2109_14213

open scoped InnerProductSpace MeasureTheory ProbabilityTheory BigOperators NNReal ENNReal
open MeasureTheory ProbabilityTheory

/-! ### Constrained Minty Variational Inequality and Gradient Mapping -/

section ConstrainedMVIAndGradMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Constrained Minty Variational Inequality condition for `-V` on a subset `Z ⊆ E`:
`zStar ∈ Z` and `⟪V z, z - zStar⟫_ℝ ≤ 0` (equivalently `0 ≤ ⟪-V z, z - zStar⟫_ℝ`) for every
`z ∈ Z`. -/
def IsStandardMVIOn (Z : Set E) (V : E → E) (zStar : E) : Prop :=
  zStar ∈ Z ∧ ∀ z ∈ Z, ⟪V z, z - zStar⟫_ℝ ≤ 0

/-- Definitional unfolding of `IsStandardMVIOn`. -/
theorem isStandardMVIOn_def (Z : Set E) (V : E → E) (zStar : E) :
    IsStandardMVIOn Z V zStar = (zStar ∈ Z ∧ ∀ z ∈ Z, ⟪V z, z - zStar⟫_ℝ ≤ 0) := by
  unfold IsStandardMVIOn; rfl

/-- Logical equivalence unfolding `IsStandardMVIOn`. -/
@[simp, grind =] theorem isStandardMVIOn_iff {Z : Set E} {V : E → E} {zStar : E} :
    IsStandardMVIOn Z V zStar ↔ zStar ∈ Z ∧ ∀ z ∈ Z, ⟪V z, z - zStar⟫_ℝ ≤ 0 := by
  unfold IsStandardMVIOn; exact Iff.rfl

/-- Reformulation of `IsStandardMVIOn` in terms of `-V`. -/
theorem isStandardMVIOn_iff_neg_nonneg {Z : Set E} {V : E → E} {zStar : E} :
    IsStandardMVIOn Z V zStar ↔ zStar ∈ Z ∧ ∀ z ∈ Z, 0 ≤ ⟪-V z, z - zStar⟫_ℝ := by
  simp only [isStandardMVIOn_iff, inner_neg_left, neg_nonneg]

/-- On `Set.univ`, `IsStandardMVIOn` coincides with the unconstrained `IsStandardMVI` predicate. -/
theorem isStandardMVIOn_univ_iff {V : E → E} {zStar : E} :
    IsStandardMVIOn (Set.univ : Set E) V zStar ↔ IsStandardMVI V zStar := by
  simp only [isStandardMVIOn_iff, Set.mem_univ, true_and, forall_const, isStandardMVI_iff]

/-- Projected gradient-mapping residual norm `r_α(z) = ‖z - Π_Z(z + α • V z)‖` on a nonempty
complete convex subset `Z ⊆ E`. -/
noncomputable def segGradMapNorm (Z : Set E) (hne : Z.Nonempty) (hcomp : IsComplete Z)
    (hconv : Convex ℝ Z) (V : E → E) (α : ℝ) (z : E) : ℝ :=
  ‖z - GameTheory.hilbertProjection Z hne hcomp hconv (z + α • V z)‖

/-- Definitional unfolding of `segGradMapNorm`. -/
theorem segGradMapNorm_def (Z : Set E) (hne : Z.Nonempty) (hcomp : IsComplete Z)
    (hconv : Convex ℝ Z) (V : E → E) (α : ℝ) (z : E) :
    segGradMapNorm Z hne hcomp hconv V α z =
      ‖z - GameTheory.hilbertProjection Z hne hcomp hconv (z + α • V z)‖ := by
  unfold segGradMapNorm; rfl

/-- Evaluation of `segGradMapNorm`. -/
@[simp, grind =] theorem segGradMapNorm_apply (Z : Set E) (hne : Z.Nonempty) (hcomp : IsComplete Z)
    (hconv : Convex ℝ Z) (V : E → E) (α : ℝ) (z : E) :
    segGradMapNorm Z hne hcomp hconv V α z =
      ‖z - GameTheory.hilbertProjection Z hne hcomp hconv (z + α • V z)‖ := by
  unfold segGradMapNorm; rfl

/-- Nonnegativity of `segGradMapNorm`. -/
theorem segGradMapNorm_nonneg (Z : Set E) (hne : Z.Nonempty) (hcomp : IsComplete Z)
    (hconv : Convex ℝ Z) (V : E → E) (α : ℝ) (z : E) :
    0 ≤ segGradMapNorm Z hne hcomp hconv V α z := by
  rw [segGradMapNorm_apply]
  exact norm_nonneg _

/-- On the unconstrained space `Set.univ` with `0 ≤ α`, the projection is the identity and
`segGradMapNorm` reduces to `α * ‖V z‖`. -/
theorem segGradMapNorm_univ (hne : (Set.univ : Set E).Nonempty)
    (hcomp : IsComplete (Set.univ : Set E)) (hconv : Convex ℝ (Set.univ : Set E))
    (V : E → E) {α : ℝ} (hα : 0 ≤ α) (z : E) :
    segGradMapNorm (Set.univ : Set E) hne hcomp hconv V α z = α * ‖V z‖ := by
  rw [segGradMapNorm_apply, GameTheory.hilbertProjection_eq_self hne hcomp hconv (Set.mem_univ _)]
  have hsub : z - (z + α • V z) = -(α • V z) := by abel
  rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg hα]

end ConstrainedMVIAndGradMap

/-! ### Metric Projection Properties -/

section ProjectionLemmas

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Obtuse-angle variational inequality for the Hilbert metric projection onto `Z`:
for every `x : E` and `z ∈ Z`, `⟪Π_Z(x) - x, Π_Z(x) - z⟫_ℝ ≤ 0`. -/
theorem lemma_proj_inner_le_zero {Z : Set E} (hne : Z.Nonempty) (hcomp : IsComplete Z)
    (hconv : Convex ℝ Z) (x : E) {z : E} (hz : z ∈ Z) :
    ⟪GameTheory.hilbertProjection Z hne hcomp hconv x - x,
      GameTheory.hilbertProjection Z hne hcomp hconv x - z⟫_ℝ ≤ 0 := by
  have h := GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv x hz
  have h1 : GameTheory.hilbertProjection Z hne hcomp hconv x - x =
      -(x - GameTheory.hilbertProjection Z hne hcomp hconv x) := by abel
  have h2 : GameTheory.hilbertProjection Z hne hcomp hconv x - z =
      -(z - GameTheory.hilbertProjection Z hne hcomp hconv x) := by abel
  rw [h1, h2, inner_neg_left, inner_neg_right, neg_neg]
  exact h

/-- Sharp squared-distance inequality for the Hilbert metric projection onto `Z`:
for every `x : E` and `z ∈ Z`, `‖x - Π_Z(x)‖ ^ 2 + ‖Π_Z(x) - z‖ ^ 2 ≤ ‖x - z‖ ^ 2`. -/
theorem lemma_proj_dist_sq_le {Z : Set E} (hne : Z.Nonempty) (hcomp : IsComplete Z)
    (hconv : Convex ℝ Z) (x : E) {z : E} (hz : z ∈ Z) :
    ‖x - GameTheory.hilbertProjection Z hne hcomp hconv x‖ ^ 2 +
      ‖GameTheory.hilbertProjection Z hne hcomp hconv x - z‖ ^ 2 ≤ ‖x - z‖ ^ 2 := by
  set p := GameTheory.hilbertProjection Z hne hcomp hconv x
  have hinner : ⟪x - p, z - p⟫_ℝ ≤ 0 :=
    GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv x hz
  have hneg : p - z = -(z - p) := by abel
  have hsplit : x - z = (x - p) + (p - z) := by abel
  have hexp : ‖x - z‖ ^ 2 = ‖x - p‖ ^ 2 + 2 * ⟪x - p, p - z⟫_ℝ + ‖p - z‖ ^ 2 := by
    rw [hsplit, norm_add_sq_real]
  have hge : 0 ≤ ⟪x - p, p - z⟫_ℝ := by
    rw [hneg, inner_neg_right]
    linarith
  linarith

/-- Non-expansiveness of the Hilbert metric projection onto `Z`:
`‖Π_Z(x) - Π_Z(y)‖ ≤ ‖x - y‖` for all `x, y : E`. -/
theorem lemma_proj_nonexpansive {Z : Set E} (hne : Z.Nonempty) (hcomp : IsComplete Z)
    (hconv : Convex ℝ Z) (x y : E) :
    ‖GameTheory.hilbertProjection Z hne hcomp hconv x -
      GameTheory.hilbertProjection Z hne hcomp hconv y‖ ≤ ‖x - y‖ := by
  have h := (GameTheory.lipschitzWith_one_hilbertProjection Z hne hcomp hconv).dist_le_mul x y
  simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using h

end ProjectionLemmas

/-! ### Stochastic Extra-Gradient Execution and Constructive Trajectory -/

section SEGRunModel

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}

/-- Execution of the Stochastic Extra-Gradient (SEG) algorithm with iteration-dependent mini-batch
sizes `M k` (`0 ≤ k < N`) on a filtered probability space `(Ω, ℱ, μ)`. In iteration `k`, filtration
index `2 * k` precedes the shadow oracle evaluation `g k` at `z k`, and filtration index
`2 * k + 1` precedes the extrapolation oracle evaluation `gHat k` at `zHat (k + 1)`. -/
structure SEGRun [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ℱ : Filtration ℕ mΩ) (μ : Measure Ω)
    (Z : Set E) (hne : Z.Nonempty) (hcomp : IsComplete Z) (hconv : Convex ℝ Z)
    (V : E → E) (η : ℝ) (M : ℕ → ℕ) (σ : ℝ) (N : ℕ)
    (z zHat g gHat : ℕ → Ω → E) : Prop where
  /-- Positive mini-batch size in every active iteration `0 ≤ k < N`. -/
  batch_pos : ∀ k < N, 1 ≤ M k
  /-- The initial iterate `z 0` lies in `Z` pointwise. -/
  z0_mem : ∀ ω, z 0 ω ∈ Z
  /-- The initial iterate `z 0` is `ℱ 0`-strongly measurable. -/
  z0_meas : StronglyMeasurable[ℱ 0] (z 0)
  /-- The initial iterate `z 0` belongs to `L²(μ)`. -/
  z0_L2 : MemLp (z 0) 2 μ
  /-- Unbiased mini-batch SFO evaluation `g k` at `z k` with variance `≤ σ² / M k`. -/
  oracle_g : ∀ k < N, UnboundedBatchOracleEval ℱ (2 * k) μ V (z k) (g k) (M k) σ
  /-- Shadow projection update `ẑ_{k+1} = Π_Z(z_k + η • g_k)`. -/
  shadow_step : ∀ k < N, ∀ ω,
    zHat (k + 1) ω = GameTheory.hilbertProjection Z hne hcomp hconv (z k ω + η • g k ω)
  /-- Unbiased mini-batch SFO evaluation `ĝ_k` at `ẑ_{k+1}` with variance `≤ σ² / M k`. -/
  oracle_gHat : ∀ k < N,
    UnboundedBatchOracleEval ℱ (2 * k + 1) μ V (zHat (k + 1)) (gHat k) (M k) σ
  /-- Real projection update `z_{k+1} = Π_Z(z_k + η • ĝ_k)`. -/
  real_step : ∀ k < N, ∀ ω,
    z (k + 1) ω = GameTheory.hilbertProjection Z hne hcomp hconv (z k ω + η • gHat k ω)

private lemma memLp_comp_of_norm_sub_le [NormedAddCommGroup E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {F : E → E} {C : ℝ} (hC : 0 ≤ C)
    (hLip : ∀ u v, ‖F u - F v‖ ≤ C * ‖u - v‖) {u : Ω → E} (hu : MemLp u 2 μ) :
    MemLp (fun ω ↦ F (u ω)) 2 μ := by
  have hLip' : LipschitzWith ⟨C, hC⟩ F :=
    lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      exact hLip x y
  have hmeas : AEStronglyMeasurable (fun ω ↦ F (u ω) - F 0) μ :=
    (hLip'.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable).sub
      aestronglyMeasurable_const
  have hu_sq : Integrable (fun ω ↦ ‖u ω‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  have hf_sq : Integrable (fun ω ↦ ‖F (u ω) - F 0‖ ^ 2) μ := by
    refine (hu_sq.const_mul (C ^ 2)).mono' (hmeas.norm.pow 2)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hle : ‖F (u ω) - F 0‖ ≤ C * ‖u ω‖ := by simpa only [sub_zero] using hLip (u ω) 0
    have hsq : ‖F (u ω) - F 0‖ ^ 2 ≤ (C * ‖u ω‖) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (F (u ω) - F 0), mul_nonneg hC (norm_nonneg (u ω))]) hle
    linarith [mul_pow C ‖u ω‖ 2]
  have hsub : MemLp (fun ω ↦ F (u ω) - F 0) 2 μ :=
    (memLp_two_iff_integrable_sq_norm hmeas).mpr hf_sq
  exact (hsub.add (memLp_const (F 0))).ae_eq
    (Filter.Eventually.of_forall fun ω ↦ sub_add_cancel _ _)

/-- Every real iterate `z k` (`k ≤ N`) of an `SEGRun` lies in `Z`. -/
theorem SEGRun.z_mem [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    {Z : Set E} {hne : Z.Nonempty} {hcomp : IsComplete Z} {hconv : Convex ℝ Z}
    {V : E → E} {η : ℝ} {M : ℕ → ℕ} {σ : ℝ} {N : ℕ} {z zHat g gHat : ℕ → Ω → E}
    (hrun : SEGRun ℱ μ Z hne hcomp hconv V η M σ N z zHat g gHat)
    {k : ℕ} (hk : k ≤ N) (ω : Ω) : z k ω ∈ Z := by
  cases k with
  | zero => exact hrun.z0_mem ω
  | succ k' =>
    rw [hrun.real_step k' (Nat.lt_of_succ_le hk) ω]
    exact GameTheory.hilbertProjection_mem Z hne hcomp hconv _

/-- Every shadow iterate `zHat (k + 1)` (`k < N`) of an `SEGRun` lies in `Z`. -/
theorem SEGRun.zHat_mem [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    {Z : Set E} {hne : Z.Nonempty} {hcomp : IsComplete Z} {hconv : Convex ℝ Z}
    {V : E → E} {η : ℝ} {M : ℕ → ℕ} {σ : ℝ} {N : ℕ} {z zHat g gHat : ℕ → Ω → E}
    (hrun : SEGRun ℱ μ Z hne hcomp hconv V η M σ N z zHat g gHat)
    {k : ℕ} (hk : k < N) (ω : Ω) : zHat (k + 1) ω ∈ Z := by
  rw [hrun.shadow_step k hk ω]
  exact GameTheory.hilbertProjection_mem Z hne hcomp hconv _

/-- Every real iterate `z k` (`k ≤ N`) of an `SEGRun` is `ℱ (2 * k)`-strongly measurable. -/
theorem SEGRun.stronglyMeasurable_z [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    {Z : Set E} {hne : Z.Nonempty} {hcomp : IsComplete Z} {hconv : Convex ℝ Z}
    {V : E → E} {η : ℝ} {M : ℕ → ℕ} {σ : ℝ} {N : ℕ} {z zHat g gHat : ℕ → Ω → E}
    (hrun : SEGRun ℱ μ Z hne hcomp hconv V η M σ N z zHat g gHat)
    {k : ℕ} (hk : k ≤ N) : StronglyMeasurable[ℱ (2 * k)] (z k) := by
  induction k with
  | zero => simpa only [Nat.mul_zero] using hrun.z0_meas
  | succ k' ih =>
    have hk' : k' < N := Nat.lt_of_succ_le hk
    have hz_prev : StronglyMeasurable[ℱ (2 * (k' + 1))] (z k') :=
      (ih hk'.le).mono (ℱ.mono (by omega))
    have hgHat : StronglyMeasurable[ℱ (2 * (k' + 1))] (gHat k') := by
      simpa only [show 2 * k' + 1 + 1 = 2 * (k' + 1) by omega] using
        (hrun.oracle_gHat k' hk').g_meas
    have hstep_eq : z (k' + 1) = fun ω ↦
        GameTheory.hilbertProjection Z hne hcomp hconv (z k' ω + η • gHat k' ω) :=
      funext (hrun.real_step k' hk')
    rw [hstep_eq]
    exact (GameTheory.continuous_hilbertProjection Z hne hcomp hconv).comp_stronglyMeasurable
      (hz_prev.add (hgHat.const_smul η))

/-- Every shadow iterate `zHat (k + 1)` (`k < N`) of an `SEGRun` is `ℱ (2 * k + 1)`-strongly
measurable. -/
theorem SEGRun.stronglyMeasurable_zHat [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    {Z : Set E} {hne : Z.Nonempty} {hcomp : IsComplete Z} {hconv : Convex ℝ Z}
    {V : E → E} {η : ℝ} {M : ℕ → ℕ} {σ : ℝ} {N : ℕ} {z zHat g gHat : ℕ → Ω → E}
    (hrun : SEGRun ℱ μ Z hne hcomp hconv V η M σ N z zHat g gHat)
    {k : ℕ} (hk : k < N) : StronglyMeasurable[ℱ (2 * k + 1)] (zHat (k + 1)) :=
  (hrun.oracle_gHat k hk).z_meas

/-- Under `L`-Lipschitz continuity of `V` on a finite-measure space, every real iterate `z k`
(`k ≤ N`) of an `SEGRun` belongs to `L²(μ)` without assuming bounded gradients or bounded domain. -/
theorem SEGRun.memLp_z [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsFiniteMeasure μ]
    {Z : Set E} {hne : Z.Nonempty} {hcomp : IsComplete Z} {hconv : Convex ℝ Z}
    {V : E → E} {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ u v, ‖V u - V v‖ ≤ L * ‖u - v‖)
    {η : ℝ} {M : ℕ → ℕ} {σ : ℝ} {N : ℕ} {z zHat g gHat : ℕ → Ω → E}
    (hrun : SEGRun ℱ μ Z hne hcomp hconv V η M σ N z zHat g gHat)
    {k : ℕ} (hk : k ≤ N) : MemLp (z k) 2 μ := by
  induction k with
  | zero => exact hrun.z0_L2
  | succ k' ih =>
    have hk' : k' < N := Nat.lt_of_succ_le hk
    have hz_prev : MemLp (z k') 2 μ := ih hk'.le
    have hVz : MemLp (fun ω ↦ V (z k' ω)) 2 μ :=
      memLp_comp_of_norm_sub_le hL hLip hz_prev
    have hg : MemLp (g k') 2 μ :=
      ((hrun.oracle_g k' hk').err_L2.add hVz).ae_eq
        (Filter.Eventually.of_forall fun ω ↦ sub_add_cancel _ _)
    have hzHat : MemLp (zHat (k' + 1)) 2 μ := by
      have hstep : zHat (k' + 1) = fun ω ↦
          GameTheory.hilbertProjection Z hne hcomp hconv (z k' ω + η • g k' ω) :=
        funext (hrun.shadow_step k' hk')
      rw [hstep]
      exact memLp_comp_of_norm_sub_le zero_le_one
        (fun u v ↦ by simpa only [one_mul] using lemma_proj_nonexpansive hne hcomp hconv u v)
        (hz_prev.add (hg.const_smul η))
    have hVzHat : MemLp (fun ω ↦ V (zHat (k' + 1) ω)) 2 μ :=
      memLp_comp_of_norm_sub_le hL hLip hzHat
    have hgHat : MemLp (gHat k') 2 μ :=
      ((hrun.oracle_gHat k' hk').err_L2.add hVzHat).ae_eq
        (Filter.Eventually.of_forall fun ω ↦ sub_add_cancel _ _)
    have hreal : z (k' + 1) = fun ω ↦
        GameTheory.hilbertProjection Z hne hcomp hconv (z k' ω + η • gHat k' ω) :=
      funext (hrun.real_step k' hk')
    rw [hreal]
    exact memLp_comp_of_norm_sub_le zero_le_one
      (fun u v ↦ by simpa only [one_mul] using lemma_proj_nonexpansive hne hcomp hconv u v)
      (hz_prev.add (hgHat.const_smul η))

/-- Under `L`-Lipschitz continuity of `V` on a finite-measure space, every shadow iterate
`zHat (k + 1)` (`k < N`) of an `SEGRun` belongs to `L²(μ)`. -/
theorem SEGRun.memLp_zHat [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsFiniteMeasure μ]
    {Z : Set E} {hne : Z.Nonempty} {hcomp : IsComplete Z} {hconv : Convex ℝ Z}
    {V : E → E} {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ u v, ‖V u - V v‖ ≤ L * ‖u - v‖)
    {η : ℝ} {M : ℕ → ℕ} {σ : ℝ} {N : ℕ} {z zHat g gHat : ℕ → Ω → E}
    (hrun : SEGRun ℱ μ Z hne hcomp hconv V η M σ N z zHat g gHat)
    {k : ℕ} (hk : k < N) : MemLp (zHat (k + 1)) 2 μ := by
  have hz_prev : MemLp (z k) 2 μ := hrun.memLp_z hL hLip hk.le
  have hVz : MemLp (fun ω ↦ V (z k ω)) 2 μ := memLp_comp_of_norm_sub_le hL hLip hz_prev
  have hg : MemLp (g k) 2 μ :=
    ((hrun.oracle_g k hk).err_L2.add hVz).ae_eq
      (Filter.Eventually.of_forall fun ω ↦ sub_add_cancel _ _)
  have hstep : zHat (k + 1) = fun ω ↦
      GameTheory.hilbertProjection Z hne hcomp hconv (z k ω + η • g k ω) :=
    funext (hrun.shadow_step k hk)
  rw [hstep]
  exact memLp_comp_of_norm_sub_le zero_le_one
    (fun u v ↦ by simpa only [one_mul] using lemma_proj_nonexpansive hne hcomp hconv u v)
    (hz_prev.add (hg.const_smul η))

/-- Real-iterate trajectory `z_k` constructed recursively from initial state `z₀` and mini-batch
oracle perturbations `ξ`, `ξHat`. -/
noncomputable def segTrajectoryZ [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Z : Set E) (hne : Z.Nonempty) (hcomp : IsComplete Z) (hconv : Convex ℝ Z)
    (V : E → E) (η : ℝ) (z₀ : Ω → E) (ξ ξHat : ℕ → Ω → E) : ℕ → Ω → E
  | 0 => z₀
  | k + 1 => fun ω ↦
      let zPrev := segTrajectoryZ Z hne hcomp hconv V η z₀ ξ ξHat k ω
      let zShadow := GameTheory.hilbertProjection Z hne hcomp hconv
        (zPrev + η • (V zPrev + ξ k ω))
      GameTheory.hilbertProjection Z hne hcomp hconv (zPrev + η • (V zShadow + ξHat k ω))

/-- Shadow-iterate trajectory `ẑ_k` accompanying `segTrajectoryZ`. -/
noncomputable def segTrajectoryZHat [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Z : Set E) (hne : Z.Nonempty) (hcomp : IsComplete Z) (hconv : Convex ℝ Z)
    (V : E → E) (η : ℝ) (z₀ : Ω → E) (ξ ξHat : ℕ → Ω → E) : ℕ → Ω → E
  | 0 => z₀
  | k + 1 => fun ω ↦
      let zPrev := segTrajectoryZ Z hne hcomp hconv V η z₀ ξ ξHat k ω
      GameTheory.hilbertProjection Z hne hcomp hconv (zPrev + η • (V zPrev + ξ k ω))

@[simp, grind =] theorem segTrajectoryZ_zero [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Z : Set E) (hne : Z.Nonempty) (hcomp : IsComplete Z) (hconv : Convex ℝ Z)
    (V : E → E) (η : ℝ) (z₀ : Ω → E) (ξ ξHat : ℕ → Ω → E) :
    segTrajectoryZ Z hne hcomp hconv V η z₀ ξ ξHat 0 = z₀ := by
  simp only [segTrajectoryZ]

@[simp, grind =] theorem segTrajectoryZHat_succ [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Z : Set E) (hne : Z.Nonempty) (hcomp : IsComplete Z) (hconv : Convex ℝ Z)
    (V : E → E) (η : ℝ) (z₀ : Ω → E) (ξ ξHat : ℕ → Ω → E) (k : ℕ) (ω : Ω) :
    segTrajectoryZHat Z hne hcomp hconv V η z₀ ξ ξHat (k + 1) ω =
      GameTheory.hilbertProjection Z hne hcomp hconv
        (segTrajectoryZ Z hne hcomp hconv V η z₀ ξ ξHat k ω +
          η • (V (segTrajectoryZ Z hne hcomp hconv V η z₀ ξ ξHat k ω) + ξ k ω)) := by
  simp only [segTrajectoryZHat]

@[simp, grind =] theorem segTrajectoryZ_succ [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Z : Set E) (hne : Z.Nonempty) (hcomp : IsComplete Z) (hconv : Convex ℝ Z)
    (V : E → E) (η : ℝ) (z₀ : Ω → E) (ξ ξHat : ℕ → Ω → E) (k : ℕ) (ω : Ω) :
    segTrajectoryZ Z hne hcomp hconv V η z₀ ξ ξHat (k + 1) ω =
      GameTheory.hilbertProjection Z hne hcomp hconv
        (segTrajectoryZ Z hne hcomp hconv V η z₀ ξ ξHat k ω +
          η • (V (segTrajectoryZHat Z hne hcomp hconv V η z₀ ξ ξHat (k + 1) ω) + ξHat k ω)) := by
  simp only [segTrajectoryZ, segTrajectoryZHat]

/-- Constructive realization of `SEGRun`: for any `L`-Lipschitz operator `V` and zero-mean `L²`
martingale-difference batch perturbations `ξ`, `ξHat` with variance `≤ σ² / M k`, the recursively
defined sequences `segTrajectoryZ` and `segTrajectoryZHat` satisfy `SEGRun`. -/
theorem segRun_segTrajectory [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Set E} {hne : Z.Nonempty} {hcomp : IsComplete Z} {hconv : Convex ℝ Z}
    {V : E → E} {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ u v, ‖V u - V v‖ ≤ L * ‖u - v‖)
    {η : ℝ} {M : ℕ → ℕ} {σ : ℝ} {N : ℕ} (hM : ∀ k < N, 1 ≤ M k)
    {z₀ : Ω → E} (hz0_mem : ∀ ω, z₀ ω ∈ Z) (hz0_meas : StronglyMeasurable[ℱ 0] z₀)
    (hz0_L2 : MemLp z₀ 2 μ) {ξ ξHat : ℕ → Ω → E}
    (hξ_meas : ∀ k < N, StronglyMeasurable[ℱ (2 * k + 1)] (ξ k))
    (hξ_L2 : ∀ k < N, MemLp (ξ k) 2 μ)
    (hξ_unb : ∀ k < N, μ[ξ k | ℱ (2 * k)] =ᵐ[μ] 0)
    (hξ_var : ∀ k < N, ∫ ω, ‖ξ k ω‖ ^ 2 ∂μ ≤ σ ^ 2 / (M k : ℝ))
    (hξHat_meas : ∀ k < N, StronglyMeasurable[ℱ (2 * k + 2)] (ξHat k))
    (hξHat_L2 : ∀ k < N, MemLp (ξHat k) 2 μ)
    (hξHat_unb : ∀ k < N, μ[ξHat k | ℱ (2 * k + 1)] =ᵐ[μ] 0)
    (hξHat_var : ∀ k < N, ∫ ω, ‖ξHat k ω‖ ^ 2 ∂μ ≤ σ ^ 2 / (M k : ℝ)) :
    SEGRun ℱ μ Z hne hcomp hconv V η M σ N
      (segTrajectoryZ Z hne hcomp hconv V η z₀ ξ ξHat)
      (segTrajectoryZHat Z hne hcomp hconv V η z₀ ξ ξHat)
      (fun k ω ↦ V (segTrajectoryZ Z hne hcomp hconv V η z₀ ξ ξHat k ω) + ξ k ω)
      (fun k ω ↦ V (segTrajectoryZHat Z hne hcomp hconv V η z₀ ξ ξHat (k + 1) ω) + ξHat k ω) := by
  set z := segTrajectoryZ Z hne hcomp hconv V η z₀ ξ ξHat
  set zHat := segTrajectoryZHat Z hne hcomp hconv V η z₀ ξ ξHat
  have hLip' : LipschitzWith ⟨L, hL⟩ V :=
    lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      exact hLip x y
  have hV_cont : Continuous V := hLip'.continuous
  have hproj_cont : Continuous (GameTheory.hilbertProjection Z hne hcomp hconv) :=
    GameTheory.continuous_hilbertProjection Z hne hcomp hconv
  have hz_prop : ∀ k ≤ N, StronglyMeasurable[ℱ (2 * k)] (z k) ∧ MemLp (z k) 2 μ := by
    intro k hk
    induction k with
    | zero =>
      rw [show z 0 = z₀ from segTrajectoryZ_zero Z hne hcomp hconv V η z₀ ξ ξHat]
      exact ⟨by simpa only [Nat.mul_zero] using hz0_meas, hz0_L2⟩
    | succ k' ih =>
      have hk' : k' < N := Nat.lt_of_succ_le hk
      obtain ⟨hz_m, hz_l2⟩ := ih hk'.le
      have hVz_m : StronglyMeasurable[ℱ (2 * k' + 1)] (fun ω ↦ V (z k' ω)) :=
        (hV_cont.comp_stronglyMeasurable hz_m).mono (ℱ.mono (by omega))
      have hzHat_eq : zHat (k' + 1) = fun ω ↦
          GameTheory.hilbertProjection Z hne hcomp hconv
            (z k' ω + η • (V (z k' ω) + ξ k' ω)) :=
        funext (segTrajectoryZHat_succ Z hne hcomp hconv V η z₀ ξ ξHat k')
      have hzHat_m : StronglyMeasurable[ℱ (2 * k' + 1)] (zHat (k' + 1)) := by
        rw [hzHat_eq]
        exact hproj_cont.comp_stronglyMeasurable
          ((hz_m.mono (ℱ.mono (by omega))).add ((hVz_m.add (hξ_meas k' hk')).const_smul η))
      have hVzHat_m : StronglyMeasurable[ℱ (2 * (k' + 1))] (fun ω ↦ V (zHat (k' + 1) ω)) :=
        (hV_cont.comp_stronglyMeasurable hzHat_m).mono (ℱ.mono (by omega))
      have hz_next_eq : z (k' + 1) = fun ω ↦
          GameTheory.hilbertProjection Z hne hcomp hconv
            (z k' ω + η • (V (zHat (k' + 1) ω) + ξHat k' ω)) :=
        funext (segTrajectoryZ_succ Z hne hcomp hconv V η z₀ ξ ξHat k')
      have hz_next_m : StronglyMeasurable[ℱ (2 * (k' + 1))] (z (k' + 1)) := by
        rw [hz_next_eq]
        exact hproj_cont.comp_stronglyMeasurable
          ((hz_m.mono (ℱ.mono (by omega))).add ((hVzHat_m.add (hξHat_meas k' hk')).const_smul η))
      have hVz_l2 : MemLp (fun ω ↦ V (z k' ω)) 2 μ := memLp_comp_of_norm_sub_le hL hLip hz_l2
      have hzHat_l2 : MemLp (zHat (k' + 1)) 2 μ := by
        rw [hzHat_eq]
        exact memLp_comp_of_norm_sub_le zero_le_one
          (fun u v ↦ by simpa only [one_mul] using lemma_proj_nonexpansive hne hcomp hconv u v)
          (hz_l2.add ((hVz_l2.add (hξ_L2 k' hk')).const_smul η))
      have hVzHat_l2 : MemLp (fun ω ↦ V (zHat (k' + 1) ω)) 2 μ :=
        memLp_comp_of_norm_sub_le hL hLip hzHat_l2
      have hz_next_l2 : MemLp (z (k' + 1)) 2 μ := by
        rw [hz_next_eq]
        exact memLp_comp_of_norm_sub_le zero_le_one
          (fun u v ↦ by simpa only [one_mul] using lemma_proj_nonexpansive hne hcomp hconv u v)
          (hz_l2.add ((hVzHat_l2.add (hξHat_L2 k' hk')).const_smul η))
      exact ⟨hz_next_m, hz_next_l2⟩
  refine ⟨hM, fun ω ↦ ?_, ?_, ?_, ?_,
    fun k _ ω ↦ segTrajectoryZHat_succ Z hne hcomp hconv V η z₀ ξ ξHat k ω, ?_,
    fun k _ ω ↦ segTrajectoryZ_succ Z hne hcomp hconv V η z₀ ξ ξHat k ω⟩
  · rw [show z 0 = z₀ from segTrajectoryZ_zero Z hne hcomp hconv V η z₀ ξ ξHat]
    exact hz0_mem ω
  · rw [show z 0 = z₀ from segTrajectoryZ_zero Z hne hcomp hconv V η z₀ ξ ξHat]
    exact hz0_meas
  · rw [show z 0 = z₀ from segTrajectoryZ_zero Z hne hcomp hconv V η z₀ ξ ξHat]
    exact hz0_L2
  · intro k hk
    obtain ⟨hz_m, hz_l2⟩ := hz_prop k hk.le
    have hVz_l2 : MemLp (fun ω ↦ V (z k ω)) 2 μ := memLp_comp_of_norm_sub_le hL hLip hz_l2
    have hVz_int : Integrable (fun ω ↦ V (z k ω)) μ := hVz_l2.integrable (by norm_num)
    have hξ_int : Integrable (ξ k) μ := (hξ_L2 k hk).integrable (by norm_num)
    refine ⟨hM k hk, hz_m,
      ((hV_cont.comp_stronglyMeasurable hz_m).mono (ℱ.mono (by omega))).add (hξ_meas k hk),
      hVz_int.add hξ_int, hVz_int, ?_, ?_, ?_⟩
    · simpa only [add_sub_cancel_left] using hξ_L2 k hk
    · simpa only [add_sub_cancel_left] using hξ_unb k hk
    · simpa only [add_sub_cancel_left] using hξ_var k hk
  · intro k hk
    obtain ⟨hz_m, hz_l2⟩ := hz_prop k hk.le
    have hVz_m : StronglyMeasurable[ℱ (2 * k + 1)] (fun ω ↦ V (z k ω)) :=
      (hV_cont.comp_stronglyMeasurable hz_m).mono (ℱ.mono (by omega))
    have hzHat_eq : zHat (k + 1) = fun ω ↦
        GameTheory.hilbertProjection Z hne hcomp hconv
          (z k ω + η • (V (z k ω) + ξ k ω)) :=
      funext (segTrajectoryZHat_succ Z hne hcomp hconv V η z₀ ξ ξHat k)
    have hzHat_m : StronglyMeasurable[ℱ (2 * k + 1)] (zHat (k + 1)) := by
      rw [hzHat_eq]
      exact hproj_cont.comp_stronglyMeasurable
        ((hz_m.mono (ℱ.mono (by omega))).add ((hVz_m.add (hξ_meas k hk)).const_smul η))
    have hVz_l2 : MemLp (fun ω ↦ V (z k ω)) 2 μ := memLp_comp_of_norm_sub_le hL hLip hz_l2
    have hzHat_l2 : MemLp (zHat (k + 1)) 2 μ := by
      rw [hzHat_eq]
      exact memLp_comp_of_norm_sub_le zero_le_one
        (fun u v ↦ by simpa only [one_mul] using lemma_proj_nonexpansive hne hcomp hconv u v)
        (hz_l2.add ((hVz_l2.add (hξ_L2 k hk)).const_smul η))
    have hVzHat_l2 : MemLp (fun ω ↦ V (zHat (k + 1) ω)) 2 μ :=
      memLp_comp_of_norm_sub_le hL hLip hzHat_l2
    have hVzHat_int : Integrable (fun ω ↦ V (zHat (k + 1) ω)) μ :=
      hVzHat_l2.integrable (by norm_num)
    have hξHat_int : Integrable (ξHat k) μ := (hξHat_L2 k hk).integrable (by norm_num)
    refine ⟨hM k hk, hzHat_m,
      ((hV_cont.comp_stronglyMeasurable hzHat_m).mono (ℱ.mono (by omega))).add (hξHat_meas k hk),
      hVzHat_int.add hξHat_int, hVzHat_int, ?_, ?_, ?_⟩
    · simpa only [add_sub_cancel_left] using hξHat_L2 k hk
    · simpa only [add_sub_cancel_left] using hξHat_unb k hk
    · simpa only [add_sub_cancel_left] using hξHat_var k hk

end SEGRunModel

/-! ### Per-Step Extra-Gradient Descent and Residual Inequalities -/

section PerStepInequalities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma norm_add_sq_le_two (u v : E) : ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h1 := norm_add_sq_real u v
  have h2 := norm_sub_sq_real u v
  have hnn : 0 ≤ ‖u - v‖ ^ 2 := sq_nonneg _
  linarith

private lemma norm_add3_sq_le_three (u v w : E) :
    ‖u + v + w‖ ^ 2 ≤ 3 * (‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2) := by
  have h1 : ‖(u + v) + w‖ ^ 2 = ‖u + v‖ ^ 2 + 2 * ⟪u + v, w⟫_ℝ + ‖w‖ ^ 2 :=
    norm_add_sq_real (u + v) w
  have h2 : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * ⟪u, v⟫_ℝ + ‖v‖ ^ 2 := norm_add_sq_real u v
  have h3 : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, v⟫_ℝ + ‖v‖ ^ 2 := norm_sub_sq_real u v
  have h4 : ‖u - w‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, w⟫_ℝ + ‖w‖ ^ 2 := norm_sub_sq_real u w
  have h5 : ‖v - w‖ ^ 2 = ‖v‖ ^ 2 - 2 * ⟪v, w⟫_ℝ + ‖w‖ ^ 2 := norm_sub_sq_real v w
  rw [inner_add_left] at h1
  have hnn1 : 0 ≤ ‖u - v‖ ^ 2 := sq_nonneg _
  have hnn2 : 0 ≤ ‖u - w‖ ^ 2 := sq_nonneg _
  have hnn3 : 0 ≤ ‖v - w‖ ^ 2 := sq_nonneg _
  linarith

/-- Deterministic one-step Extra-Gradient descent inequality on a nonempty complete convex set `Z`:
for `ẑ = Π_Z(zPrev + η • g)` and `zNext = Π_Z(zPrev + η • ĝ)` under `IsStandardMVIOn Z V zStar`
and `L`-Lipschitz `V`,
`‖zNext - zStar‖² ≤ ‖zPrev - zStar‖² - (1 - 6 η² L²) ‖zPrev - ẑ‖² - ‖zNext - ẑ‖²`
`+ 6 η² (‖g - V zPrev‖² + ‖ĝ - V ẑ‖²) + 2 ⟪ẑ - zStar, η • (ĝ - V ẑ)⟫`. -/
theorem lemma_seg_step {Z : Set E} (hne : Z.Nonempty) (hcomp : IsComplete Z) (hconv : Convex ℝ Z)
    {V : E → E} {L : ℝ} (hLip : ∀ u v, ‖V u - V v‖ ≤ L * ‖u - v‖)
    {η : ℝ} (hη : 0 ≤ η) {zStar : E} (hmvi : IsStandardMVIOn Z V zStar)
    (zPrev g gHat : E) :
    let zHat := GameTheory.hilbertProjection Z hne hcomp hconv (zPrev + η • g)
    let zNext := GameTheory.hilbertProjection Z hne hcomp hconv (zPrev + η • gHat)
    ‖zNext - zStar‖ ^ 2 ≤
      ‖zPrev - zStar‖ ^ 2 - (1 - 6 * η ^ 2 * L ^ 2) * ‖zPrev - zHat‖ ^ 2 - ‖zNext - zHat‖ ^ 2 +
        6 * η ^ 2 * (‖g - V zPrev‖ ^ 2 + ‖gHat - V zHat‖ ^ 2) +
        2 * ⟪zHat - zStar, η • (gHat - V zHat)⟫_ℝ := by
  intro zHat zNext
  obtain ⟨hzStar_mem, hmvi_le⟩ := isStandardMVIOn_iff.mp hmvi
  have hzHat_mem : zHat ∈ Z := GameTheory.hilbertProjection_mem Z hne hcomp hconv _
  have hzNext_mem : zNext ∈ Z := GameTheory.hilbertProjection_mem Z hne hcomp hconv _
  have hproj1 : ‖(zPrev + η • gHat) - zNext‖ ^ 2 + ‖zNext - zStar‖ ^ 2 ≤
      ‖(zPrev + η • gHat) - zStar‖ ^ 2 :=
    lemma_proj_dist_sq_le hne hcomp hconv (zPrev + η • gHat) hzStar_mem
  have hexp_diff : ‖(zPrev + η • gHat) - zStar‖ ^ 2 - ‖(zPrev + η • gHat) - zNext‖ ^ 2 =
      ‖zPrev - zStar‖ ^ 2 - ‖zPrev - zNext‖ ^ 2 + 2 * ⟪zNext - zStar, η • gHat⟫_ℝ := by
    have ha : (zPrev + η • gHat) - zStar = (zPrev - zStar) + η • gHat := by abel
    have hb : (zPrev + η • gHat) - zNext = (zPrev - zNext) + η • gHat := by abel
    have hab : (zPrev - zStar) - (zPrev - zNext) = zNext - zStar := by abel
    have h1 : ‖(zPrev + η • gHat) - zStar‖ ^ 2 =
        ‖zPrev - zStar‖ ^ 2 + 2 * ⟪zPrev - zStar, η • gHat⟫_ℝ + ‖η • gHat‖ ^ 2 := by
      rw [ha, norm_add_sq_real]
    have h2 : ‖(zPrev + η • gHat) - zNext‖ ^ 2 =
        ‖zPrev - zNext‖ ^ 2 + 2 * ⟪zPrev - zNext, η • gHat⟫_ℝ + ‖η • gHat‖ ^ 2 := by
      rw [hb, norm_add_sq_real]
    have h3 : ⟪zPrev - zStar, η • gHat⟫_ℝ - ⟪zPrev - zNext, η • gHat⟫_ℝ =
        ⟪zNext - zStar, η • gHat⟫_ℝ := by
      rw [← inner_sub_left, hab]
    linarith
  have hsplit_norm : ‖zPrev - zNext‖ ^ 2 =
      ‖zPrev - zHat‖ ^ 2 + 2 * ⟪zPrev - zHat, zHat - zNext⟫_ℝ + ‖zNext - zHat‖ ^ 2 := by
    have hs : zPrev - zNext = (zPrev - zHat) + (zHat - zNext) := by abel
    rw [hs, norm_add_sq_real, norm_sub_rev zHat zNext]
  have hsplit_inner : 2 * ⟪zNext - zStar, η • gHat⟫_ℝ =
      2 * ⟪zHat - zStar, η • V zHat⟫_ℝ + 2 * ⟪zHat - zStar, η • (gHat - V zHat)⟫_ℝ -
        2 * ⟪zHat - zNext, η • gHat⟫_ℝ := by
    have hs1 : zNext - zStar = (zHat - zStar) - (zHat - zNext) := by abel
    have hs2 : gHat = V zHat + (gHat - V zHat) := by abel
    conv_lhs => rw [hs1, inner_sub_left]
    conv in ⟪zHat - zStar, η • gHat⟫_ℝ => rw [hs2, smul_add, inner_add_right]
    ring
  have hmvi_term : 2 * ⟪zHat - zStar, η • V zHat⟫_ℝ ≤ 0 := by
    rw [inner_smul_right, real_inner_comm]
    have hmul : η * ⟪V zHat, zHat - zStar⟫_ℝ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hη (hmvi_le zHat hzHat_mem)
    linarith
  have hproj2 : ⟪zHat - zNext, zHat - (zPrev + η • g)⟫_ℝ ≤ 0 := by
    rw [real_inner_comm]
    exact lemma_proj_inner_le_zero hne hcomp hconv (zPrev + η • g) hzNext_mem
  have hcomb_cross : -2 * ⟪zPrev - zHat, zHat - zNext⟫_ℝ - 2 * ⟪zHat - zNext, η • gHat⟫_ℝ ≤
      2 * ⟪zHat - zNext, η • (g - gHat)⟫_ℝ := by
    have hid : -(zPrev - zHat) - η • gHat = (zHat - (zPrev + η • g)) + η • (g - gHat) := by
      rw [smul_sub]; abel
    have hcomm : ⟪zPrev - zHat, zHat - zNext⟫_ℝ = ⟪zHat - zNext, zPrev - zHat⟫_ℝ :=
      real_inner_comm _ _
    have hlhs : -2 * ⟪zPrev - zHat, zHat - zNext⟫_ℝ - 2 * ⟪zHat - zNext, η • gHat⟫_ℝ =
        2 * ⟪zHat - zNext, -(zPrev - zHat) - η • gHat⟫_ℝ := by
      rw [hcomm]
      simp only [inner_sub_right, inner_neg_right]
      ring
    rw [hlhs, hid, inner_add_right]
    linarith
  have hnonexp : ‖zHat - zNext‖ ≤ η * ‖g - gHat‖ := by
    calc
      ‖zHat - zNext‖ ≤ ‖(zPrev + η • g) - (zPrev + η • gHat)‖ :=
        lemma_proj_nonexpansive hne hcomp hconv (zPrev + η • g) (zPrev + η • gHat)
      _ = ‖η • (g - gHat)‖ := by congr 1; rw [smul_sub]; abel
      _ = η * ‖g - gHat‖ := by rw [norm_smul, Real.norm_of_nonneg hη]
  have hcs_step : 2 * ⟪zHat - zNext, η • (g - gHat)⟫_ℝ ≤ 2 * η ^ 2 * ‖g - gHat‖ ^ 2 := by
    calc
      2 * ⟪zHat - zNext, η • (g - gHat)⟫_ℝ
          ≤ 2 * (‖zHat - zNext‖ * ‖η • (g - gHat)‖) :=
            mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) zero_le_two
      _ = ‖zHat - zNext‖ * (2 * η * ‖g - gHat‖) := by
            rw [norm_smul, Real.norm_of_nonneg hη]; ring
      _ ≤ (η * ‖g - gHat‖) * (2 * η * ‖g - gHat‖) :=
            mul_le_mul_of_nonneg_right hnonexp (by positivity)
      _ = 2 * η ^ 2 * ‖g - gHat‖ ^ 2 := by ring
  have hg_diff_sq : ‖g - gHat‖ ^ 2 ≤
      3 * L ^ 2 * ‖zPrev - zHat‖ ^ 2 + 3 * (‖g - V zPrev‖ ^ 2 + ‖gHat - V zHat‖ ^ 2) := by
    have hdecomp : g - gHat = (V zPrev - V zHat) + (g - V zPrev) + -(gHat - V zHat) := by abel
    have h3 := norm_add3_sq_le_three (V zPrev - V zHat) (g - V zPrev) (-(gHat - V zHat))
    rw [← hdecomp, norm_neg] at h3
    have hVlip : ‖V zPrev - V zHat‖ ^ 2 ≤ L ^ 2 * ‖zPrev - zHat‖ ^ 2 := by
      have hh := hLip zPrev zHat
      have hsq : ‖V zPrev - V zHat‖ ^ 2 ≤ (L * ‖zPrev - zHat‖) ^ 2 := by
        nlinarith [norm_nonneg (V zPrev - V zHat)]
      linarith [mul_pow L ‖zPrev - zHat‖ 2]
    linarith
  have hmul_g : 2 * η ^ 2 * ‖g - gHat‖ ^ 2 ≤
      6 * η ^ 2 * L ^ 2 * ‖zPrev - zHat‖ ^ 2 +
        6 * η ^ 2 * (‖g - V zPrev‖ ^ 2 + ‖gHat - V zHat‖ ^ 2) := by
    have hnn : 0 ≤ 2 * η ^ 2 := by positivity
    nlinarith
  linarith

/-- Pointwise per-iteration Extra-Gradient descent inequality along an `SEGRun` trajectory for any
active step `k < N` and sample `ω : Ω`. -/
theorem lemma_seg {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    {Z : Set E} {hne : Z.Nonempty} {hcomp : IsComplete Z} {hconv : Convex ℝ Z}
    {V : E → E} {L : ℝ} (hLip : ∀ u v, ‖V u - V v‖ ≤ L * ‖u - v‖)
    {η : ℝ} (hη : 0 ≤ η) {zStar : E} (hmvi : IsStandardMVIOn Z V zStar)
    {M : ℕ → ℕ} {σ : ℝ} {N : ℕ} {z zHat g gHat : ℕ → Ω → E}
    (hrun : SEGRun ℱ μ Z hne hcomp hconv V η M σ N z zHat g gHat)
    {k : ℕ} (hk : k < N) (ω : Ω) :
    ‖z (k + 1) ω - zStar‖ ^ 2 ≤
      ‖z k ω - zStar‖ ^ 2 - (1 - 6 * η ^ 2 * L ^ 2) * ‖z k ω - zHat (k + 1) ω‖ ^ 2 -
        ‖z (k + 1) ω - zHat (k + 1) ω‖ ^ 2 +
        6 * η ^ 2 * (‖g k ω - V (z k ω)‖ ^ 2 + ‖gHat k ω - V (zHat (k + 1) ω)‖ ^ 2) +
        2 * ⟪zHat (k + 1) ω - zStar, η • (gHat k ω - V (zHat (k + 1) ω))⟫_ℝ := by
  rw [hrun.shadow_step k hk ω, hrun.real_step k hk ω]
  exact lemma_seg_step hne hcomp hconv hLip hη hmvi (z k ω) (g k ω) (gHat k ω)

/-- Pointwise bound relating the squared gradient-mapping residual `segGradMapNorm` at `z_k` to the
shadow step displacement `‖z_k - ẑ_{k+1}‖²` and shadow oracle error `‖g_k - V(z_k)‖²`. -/
theorem segGradMapNorm_sq_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    {Z : Set E} {hne : Z.Nonempty} {hcomp : IsComplete Z} {hconv : Convex ℝ Z}
    {V : E → E} {η : ℝ} {M : ℕ → ℕ} {σ : ℝ} {N : ℕ} {z zHat g gHat : ℕ → Ω → E}
    (hrun : SEGRun ℱ μ Z hne hcomp hconv V η M σ N z zHat g gHat)
    {k : ℕ} (hk : k < N) (ω : Ω) :
    (segGradMapNorm Z hne hcomp hconv V η (z k ω)) ^ 2 ≤
      2 * ‖z k ω - zHat (k + 1) ω‖ ^ 2 + 2 * η ^ 2 * ‖g k ω - V (z k ω)‖ ^ 2 := by
  rw [segGradMapNorm_apply]
  set p := GameTheory.hilbertProjection Z hne hcomp hconv (z k ω + η • V (z k ω))
  have hsplit : z k ω - p = (z k ω - zHat (k + 1) ω) + (zHat (k + 1) ω - p) := by abel
  have h2 := norm_add_sq_le_two (z k ω - zHat (k + 1) ω) (zHat (k + 1) ω - p)
  rw [← hsplit] at h2
  have hproj : ‖zHat (k + 1) ω - p‖ ≤ |η| * ‖g k ω - V (z k ω)‖ := by
    rw [hrun.shadow_step k hk ω]
    calc
      ‖GameTheory.hilbertProjection Z hne hcomp hconv (z k ω + η • g k ω) - p‖
          ≤ ‖(z k ω + η • g k ω) - (z k ω + η • V (z k ω))‖ :=
            lemma_proj_nonexpansive hne hcomp hconv _ _
      _ = ‖η • (g k ω - V (z k ω))‖ := by congr 1; rw [smul_sub]; abel
      _ = |η| * ‖g k ω - V (z k ω)‖ := by rw [norm_smul, Real.norm_eq_abs]
  have hproj_sq : ‖zHat (k + 1) ω - p‖ ^ 2 ≤ η ^ 2 * ‖g k ω - V (z k ω)‖ ^ 2 := by
    have hsq : ‖zHat (k + 1) ω - p‖ ^ 2 ≤ (|η| * ‖g k ω - V (z k ω)‖) ^ 2 := by
      nlinarith [norm_nonneg (zHat (k + 1) ω - p),
        mul_nonneg (abs_nonneg η) (norm_nonneg (g k ω - V (z k ω)))]
    calc
      ‖zHat (k + 1) ω - p‖ ^ 2 ≤ |η| ^ 2 * ‖g k ω - V (z k ω)‖ ^ 2 := by
        linarith [mul_pow |η| ‖g k ω - V (z k ω)‖ 2]
      _ = η ^ 2 * ‖g k ω - V (z k ω)‖ ^ 2 := by rw [sq_abs]
  linarith

end PerStepInequalities

/-! ### Convergence of Constrained and Unconstrained SEG and Complexity Schedules -/

section ConvergenceTheorems

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma integral_segGradMapNorm_sq_step {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Set E} {hne : Z.Nonempty} {hcomp : IsComplete Z}
    {hconv : Convex ℝ Z} {V : E → E} {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ u v, ‖V u - V v‖ ≤ L * ‖u - v‖) {η : ℝ} (hη : 0 ≤ η) (hηL : η * L ≤ 1 / 4)
    {zStar : E} (hmvi : IsStandardMVIOn Z V zStar) {M : ℕ → ℕ} {σ : ℝ} {N : ℕ}
    {z zHat g gHat : ℕ → Ω → E}
    (hrun : SEGRun ℱ μ Z hne hcomp hconv V η M σ N z zHat g gHat) {k : ℕ} (hk : k < N) :
    ∫ ω, (segGradMapNorm Z hne hcomp hconv V η (z k ω)) ^ 2 ∂μ ≤
      4 * (∫ ω, ‖z k ω - zStar‖ ^ 2 ∂μ - ∫ ω, ‖z (k + 1) ω - zStar‖ ^ 2 ∂μ) +
        50 * η ^ 2 * (σ ^ 2 / (M k : ℝ)) := by
  have hcoeff : 1 / 2 ≤ 1 - 6 * η ^ 2 * L ^ 2 := by
    have hprod_nn : 0 ≤ η * L := mul_nonneg hη hL
    have hsq : (η * L) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
      sq_le_sq' (by linarith) hηL
    nlinarith
  have hz_k : MemLp (z k) 2 μ := hrun.memLp_z hL hLip hk.le
  have hz_succ : MemLp (z (k + 1)) 2 μ := hrun.memLp_z hL hLip (Nat.succ_le_of_lt hk)
  have hzHat : MemLp (zHat (k + 1)) 2 μ := hrun.memLp_zHat hL hLip hk
  have hVz_k : MemLp (fun ω ↦ V (z k ω)) 2 μ := memLp_comp_of_norm_sub_le hL hLip hz_k
  have hgrad_memLp : MemLp (fun ω ↦
      z k ω - GameTheory.hilbertProjection Z hne hcomp hconv (z k ω + η • V (z k ω))) 2 μ :=
    hz_k.sub (memLp_comp_of_norm_sub_le zero_le_one
      (fun u v ↦ by simpa only [one_mul] using lemma_proj_nonexpansive hne hcomp hconv u v)
      (hz_k.add (hVz_k.const_smul η)))
  have hint_grad : Integrable (fun ω ↦ (segGradMapNorm Z hne hcomp hconv V η (z k ω)) ^ 2) μ := by
    simpa only [segGradMapNorm_apply] using hgrad_memLp.integrable_norm_pow (by norm_num)
  have hint_zk : Integrable (fun ω ↦ ‖z k ω - zStar‖ ^ 2) μ :=
    (hz_k.sub (memLp_const zStar)).integrable_norm_pow (by norm_num)
  have hint_zsucc : Integrable (fun ω ↦ ‖z (k + 1) ω - zStar‖ ^ 2) μ :=
    (hz_succ.sub (memLp_const zStar)).integrable_norm_pow (by norm_num)
  have herr_k := (hrun.oracle_g k hk).err_L2
  have herrHat_k := (hrun.oracle_gHat k hk).err_L2
  have hint_err : Integrable (fun ω ↦ ‖g k ω - V (z k ω)‖ ^ 2) μ :=
    herr_k.integrable_norm_pow (by norm_num)
  have hint_errHat : Integrable (fun ω ↦ ‖gHat k ω - V (zHat (k + 1) ω)‖ ^ 2) μ :=
    herrHat_k.integrable_norm_pow (by norm_num)
  have hu_L2 : MemLp (fun ω ↦ zHat (k + 1) ω - zStar) 2 μ := hzHat.sub (memLp_const zStar)
  have hu_meas : StronglyMeasurable[ℱ (2 * k + 1)] (fun ω ↦ zHat (k + 1) ω - zStar) :=
    (hrun.stronglyMeasurable_zHat hk).sub stronglyMeasurable_const
  have hint_cross : Integrable (fun ω ↦
      ⟪gHat k ω - V (zHat (k + 1) ω), zHat (k + 1) ω - zStar⟫_ℝ) μ :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 herrHat_k hu_L2)
  have hcross_zero : ∫ ω, ⟪gHat k ω - V (zHat (k + 1) ω), zHat (k + 1) ω - zStar⟫_ℝ ∂μ = 0 :=
    (hrun.oracle_gHat k hk).integral_err_inner_eq_zero hu_meas hu_L2
  let f1 : Ω → ℝ := fun ω ↦ 4 * ‖z k ω - zStar‖ ^ 2 - 4 * ‖z (k + 1) ω - zStar‖ ^ 2
  let f2 : Ω → ℝ := fun ω ↦ 26 * η ^ 2 * ‖g k ω - V (z k ω)‖ ^ 2 +
    24 * η ^ 2 * ‖gHat k ω - V (zHat (k + 1) ω)‖ ^ 2
  let f3 : Ω → ℝ := fun ω ↦ (8 * η) * ⟪gHat k ω - V (zHat (k + 1) ω), zHat (k + 1) ω - zStar⟫_ℝ
  have hint_rhs1 : Integrable f1 μ := (hint_zk.const_mul 4).sub (hint_zsucc.const_mul 4)
  have hint_rhs2 : Integrable f2 μ :=
    (hint_err.const_mul (26 * η ^ 2)).add (hint_errHat.const_mul (24 * η ^ 2))
  have hint_rhs3 : Integrable f3 μ := hint_cross.const_mul (8 * η)
  have hint_rhs : Integrable (fun ω ↦ f1 ω + f2 ω + f3 ω) μ :=
    (hint_rhs1.add hint_rhs2).add hint_rhs3
  have hpt : ∀ ω, (segGradMapNorm Z hne hcomp hconv V η (z k ω)) ^ 2 ≤ f1 ω + f2 ω + f3 ω := by
    intro ω
    have hstep := lemma_seg hLip hη hmvi hrun hk ω
    have hres := segGradMapNorm_sq_le hrun hk ω
    have hhalf : (1 / 2) * ‖z k ω - zHat (k + 1) ω‖ ^ 2 ≤
        (1 - 6 * η ^ 2 * L ^ 2) * ‖z k ω - zHat (k + 1) ω‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
    have hnn_step : 0 ≤ ‖z (k + 1) ω - zHat (k + 1) ω‖ ^ 2 := sq_nonneg _
    have hinner_eq : 2 * ⟪zHat (k + 1) ω - zStar, η • (gHat k ω - V (zHat (k + 1) ω))⟫_ℝ =
        (2 * η) * ⟪gHat k ω - V (zHat (k + 1) ω), zHat (k + 1) ω - zStar⟫_ℝ := by
      rw [inner_smul_right, real_inner_comm]
      ring
    dsimp only [f1, f2, f3]
    linarith
  have hint_le : ∫ ω, (segGradMapNorm Z hne hcomp hconv V η (z k ω)) ^ 2 ∂μ ≤
      ∫ ω, (f1 ω + f2 ω + f3 ω) ∂μ :=
    integral_mono hint_grad hint_rhs hpt
  have hf1_int : ∫ ω, f1 ω ∂μ =
      4 * (∫ ω, ‖z k ω - zStar‖ ^ 2 ∂μ - ∫ ω, ‖z (k + 1) ω - zStar‖ ^ 2 ∂μ) := by
    dsimp only [f1]
    rw [integral_sub (hint_zk.const_mul 4) (hint_zsucc.const_mul 4),
      integral_const_mul, integral_const_mul]
    ring
  have hf2_int : ∫ ω, f2 ω ∂μ =
      26 * η ^ 2 * (∫ ω, ‖g k ω - V (z k ω)‖ ^ 2 ∂μ) +
        24 * η ^ 2 * (∫ ω, ‖gHat k ω - V (zHat (k + 1) ω)‖ ^ 2 ∂μ) := by
    dsimp only [f2]
    rw [integral_add (hint_err.const_mul (26 * η ^ 2)) (hint_errHat.const_mul (24 * η ^ 2)),
      integral_const_mul, integral_const_mul]
  have hf3_int : ∫ ω, f3 ω ∂μ = 0 := by
    dsimp only [f3]
    rw [integral_const_mul, hcross_zero, mul_zero]
  have hint_rhs12 : Integrable (fun ω ↦ f1 ω + f2 ω) μ := hint_rhs1.add hint_rhs2
  have hrhs_eval : ∫ ω, (f1 ω + f2 ω + f3 ω) ∂μ =
      4 * (∫ ω, ‖z k ω - zStar‖ ^ 2 ∂μ - ∫ ω, ‖z (k + 1) ω - zStar‖ ^ 2 ∂μ) +
        26 * η ^ 2 * (∫ ω, ‖g k ω - V (z k ω)‖ ^ 2 ∂μ) +
        24 * η ^ 2 * (∫ ω, ‖gHat k ω - V (zHat (k + 1) ω)‖ ^ 2 ∂μ) := by
    rw [integral_add hint_rhs12 hint_rhs3,
      integral_add hint_rhs1 hint_rhs2, hf1_int, hf2_int, hf3_int]
    ring
  have hvar1 : ∫ ω, ‖g k ω - V (z k ω)‖ ^ 2 ∂μ ≤ σ ^ 2 / (M k : ℝ) :=
    (hrun.oracle_g k hk).var_le
  have hvar2 : ∫ ω, ‖gHat k ω - V (zHat (k + 1) ω)‖ ^ 2 ∂μ ≤ σ ^ 2 / (M k : ℝ) :=
    (hrun.oracle_gHat k hk).var_le
  have h26 : 26 * η ^ 2 * (∫ ω, ‖g k ω - V (z k ω)‖ ^ 2 ∂μ) ≤
      26 * η ^ 2 * (σ ^ 2 / (M k : ℝ)) :=
    mul_le_mul_of_nonneg_left hvar1 (by positivity)
  have h24 : 24 * η ^ 2 * (∫ ω, ‖gHat k ω - V (zHat (k + 1) ω)‖ ^ 2 ∂μ) ≤
      24 * η ^ 2 * (σ ^ 2 / (M k : ℝ)) :=
    mul_le_mul_of_nonneg_left hvar2 (by positivity)
  linarith

/-- Non-asymptotic convergence of constrained Stochastic Extra-Gradient (`SEGRun`) under
`IsStandardMVIOn Z V zStar`, `L`-Lipschitz continuity (`0 ≤ L`), and step-size bound
`η * L ≤ 1 / 4` (`0 ≤ η`, valid including `L = 0`):
`(1 / N) ∑_{k < N} E[r_η(z_k)²] ≤ 4 E[‖z_0 - z*‖²] / N + (50 η² / N) ∑_{k < N} σ² / M_k`. -/
theorem thm_seg_constrained {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Set E} {hne : Z.Nonempty} {hcomp : IsComplete Z} {hconv : Convex ℝ Z}
    {V : E → E} {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ u v, ‖V u - V v‖ ≤ L * ‖u - v‖)
    {η : ℝ} (hη : 0 ≤ η) (hηL : η * L ≤ 1 / 4)
    {zStar : E} (hmvi : IsStandardMVIOn Z V zStar)
    {M : ℕ → ℕ} {σ : ℝ} {N : ℕ} (hN : 1 ≤ N)
    {z zHat g gHat : ℕ → Ω → E}
    (hrun : SEGRun ℱ μ Z hne hcomp hconv V η M σ N z zHat g gHat) :
    (1 / (N : ℝ)) * ∑ k ∈ Finset.range N,
        ∫ ω, (segGradMapNorm Z hne hcomp hconv V η (z k ω)) ^ 2 ∂μ ≤
      4 * (∫ ω, ‖z 0 ω - zStar‖ ^ 2 ∂μ) / (N : ℝ) +
        50 * η ^ 2 / (N : ℝ) * ∑ k ∈ Finset.range N, σ ^ 2 / (M k : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hsum_le :
      ∑ k ∈ Finset.range N, ∫ ω, (segGradMapNorm Z hne hcomp hconv V η (z k ω)) ^ 2 ∂μ ≤
        ∑ k ∈ Finset.range N,
          (4 * (∫ ω, ‖z k ω - zStar‖ ^ 2 ∂μ - ∫ ω, ‖z (k + 1) ω - zStar‖ ^ 2 ∂μ) +
            50 * η ^ 2 * (σ ^ 2 / (M k : ℝ))) :=
    Finset.sum_le_sum fun k hk ↦
      integral_segGradMapNorm_sq_step hL hLip hη hηL hmvi hrun (Finset.mem_range.mp hk)
  have htel :
      ∑ k ∈ Finset.range N,
          (∫ ω, ‖z k ω - zStar‖ ^ 2 ∂μ - ∫ ω, ‖z (k + 1) ω - zStar‖ ^ 2 ∂μ) =
        ∫ ω, ‖z 0 ω - zStar‖ ^ 2 ∂μ - ∫ ω, ‖z N ω - zStar‖ ^ 2 ∂μ :=
    Finset.sum_range_sub' (fun k ↦ ∫ ω, ‖z k ω - zStar‖ ^ 2 ∂μ) N
  have hzN_nn : 0 ≤ ∫ ω, ‖z N ω - zStar‖ ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hsum_bound :
      ∑ k ∈ Finset.range N, ∫ ω, (segGradMapNorm Z hne hcomp hconv V η (z k ω)) ^ 2 ∂μ ≤
        4 * (∫ ω, ‖z 0 ω - zStar‖ ^ 2 ∂μ) +
          50 * η ^ 2 * ∑ k ∈ Finset.range N, σ ^ 2 / (M k : ℝ) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, htel] at hsum_le
    linarith
  have hdiv := mul_le_mul_of_nonneg_left hsum_bound (one_div_nonneg.mpr hN_pos.le)
  calc
    (1 / (N : ℝ)) * ∑ k ∈ Finset.range N,
        ∫ ω, (segGradMapNorm Z hne hcomp hconv V η (z k ω)) ^ 2 ∂μ
        ≤ (1 / (N : ℝ)) *
            (4 * (∫ ω, ‖z 0 ω - zStar‖ ^ 2 ∂μ) +
              50 * η ^ 2 * ∑ k ∈ Finset.range N, σ ^ 2 / (M k : ℝ)) := hdiv
    _ = 4 * (∫ ω, ‖z 0 ω - zStar‖ ^ 2 ∂μ) / (N : ℝ) +
          50 * η ^ 2 / (N : ℝ) * ∑ k ∈ Finset.range N, σ ^ 2 / (M k : ℝ) := by
        ring

/-- Constrained Stochastic Extra-Gradient convergence stated with `0 < L` and `η ≤ 1 / (4 * L)`. -/
theorem thm_seg_constrained_of_pos {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Set E} {hne : Z.Nonempty} {hcomp : IsComplete Z} {hconv : Convex ℝ Z}
    {V : E → E} {L : ℝ} (hL : 0 < L) (hLip : ∀ u v, ‖V u - V v‖ ≤ L * ‖u - v‖)
    {η : ℝ} (hη : 0 ≤ η) (hη_le : η ≤ 1 / (4 * L))
    {zStar : E} (hmvi : IsStandardMVIOn Z V zStar)
    {M : ℕ → ℕ} {σ : ℝ} {N : ℕ} (hN : 1 ≤ N)
    {z zHat g gHat : ℕ → Ω → E}
    (hrun : SEGRun ℱ μ Z hne hcomp hconv V η M σ N z zHat g gHat) :
    (1 / (N : ℝ)) * ∑ k ∈ Finset.range N,
        ∫ ω, (segGradMapNorm Z hne hcomp hconv V η (z k ω)) ^ 2 ∂μ ≤
      4 * (∫ ω, ‖z 0 ω - zStar‖ ^ 2 ∂μ) / (N : ℝ) +
        50 * η ^ 2 / (N : ℝ) * ∑ k ∈ Finset.range N, σ ^ 2 / (M k : ℝ) := by
  have hηL : η * L ≤ 1 / 4 := by
    calc
      η * L ≤ (1 / (4 * L)) * L := mul_le_mul_of_nonneg_right hη_le hL.le
      _ = 1 / 4 := by field_simp [hL.ne']
  exact thm_seg_constrained hL.le hLip hη hηL hmvi hN hrun

/-- Constrained SEG convergence from a deterministic initial state `z 0 = fun _ ↦ z₀`:
`(1 / N) ∑_{k < N} E[r_η(z_k)²] ≤ 4 ‖z₀ - z*‖² / N + (50 η² / N) ∑_{k < N} σ² / M_k`. -/
theorem thm_seg_constrained_const_init {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {Z : Set E} {hne : Z.Nonempty} {hcomp : IsComplete Z} {hconv : Convex ℝ Z}
    {V : E → E} {L : ℝ} (hL : 0 < L) (hLip : ∀ u v, ‖V u - V v‖ ≤ L * ‖u - v‖)
    {η : ℝ} (hη : 0 ≤ η) (hη_le : η ≤ 1 / (4 * L))
    {z₀ zStar : E} (hmvi : IsStandardMVIOn Z V zStar)
    {M : ℕ → ℕ} {σ : ℝ} {N : ℕ} (hN : 1 ≤ N)
    {z zHat g gHat : ℕ → Ω → E} (hz0 : z 0 = fun _ ↦ z₀)
    (hrun : SEGRun ℱ μ Z hne hcomp hconv V η M σ N z zHat g gHat) :
    (1 / (N : ℝ)) * ∑ k ∈ Finset.range N,
        ∫ ω, (segGradMapNorm Z hne hcomp hconv V η (z k ω)) ^ 2 ∂μ ≤
      4 * ‖z₀ - zStar‖ ^ 2 / (N : ℝ) +
        50 * η ^ 2 / (N : ℝ) * ∑ k ∈ Finset.range N, σ ^ 2 / (M k : ℝ) := by
  have h := thm_seg_constrained_of_pos hL hLip hη hη_le hmvi hN hrun
  have hint0 : ∫ ω, ‖z 0 ω - zStar‖ ^ 2 ∂μ = ‖z₀ - zStar‖ ^ 2 := by
    simp only [hz0, integral_const, probReal_univ, one_smul]
  rwa [hint0] at h

/-- Unconstrained Stochastic Extra-Gradient convergence on `Z = Set.univ` (`0 < η`, `0 < L`,
`η ≤ 1 / (4 * L)`):
`(1 / N) ∑_{k < N} E[‖V(z_k)‖²] ≤ 4 E[‖z_0 - z*‖²] / (η² N) + (50 / N) ∑_{k < N} σ² / M_k`. -/
theorem thm_seg_unconstrained {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {hne : (Set.univ : Set E).Nonempty} {hcomp : IsComplete (Set.univ : Set E)}
    {hconv : Convex ℝ (Set.univ : Set E)}
    {V : E → E} {L : ℝ} (hL : 0 < L) (hLip : ∀ u v, ‖V u - V v‖ ≤ L * ‖u - v‖)
    {η : ℝ} (hη : 0 < η) (hη_le : η ≤ 1 / (4 * L))
    {zStar : E} (hmvi : IsStandardMVI V zStar)
    {M : ℕ → ℕ} {σ : ℝ} {N : ℕ} (hN : 1 ≤ N)
    {z zHat g gHat : ℕ → Ω → E}
    (hrun : SEGRun ℱ μ (Set.univ : Set E) hne hcomp hconv V η M σ N z zHat g gHat) :
    (1 / (N : ℝ)) * ∑ k ∈ Finset.range N, ∫ ω, ‖V (z k ω)‖ ^ 2 ∂μ ≤
      4 * (∫ ω, ‖z 0 ω - zStar‖ ^ 2 ∂μ) / (η ^ 2 * (N : ℝ)) +
        50 / (N : ℝ) * ∑ k ∈ Finset.range N, σ ^ 2 / (M k : ℝ) := by
  have hcon := thm_seg_constrained_of_pos hL hLip hη.le hη_le
    (isStandardMVIOn_univ_iff.mpr hmvi) hN hrun
  have hlhs :
      (1 / (N : ℝ)) * ∑ k ∈ Finset.range N,
          ∫ ω, (segGradMapNorm (Set.univ : Set E) hne hcomp hconv V η (z k ω)) ^ 2 ∂μ =
        η ^ 2 * ((1 / (N : ℝ)) * ∑ k ∈ Finset.range N, ∫ ω, ‖V (z k ω)‖ ^ 2 ∂μ) := by
    have hterm : ∀ k, ∫ ω,
        (segGradMapNorm (Set.univ : Set E) hne hcomp hconv V η (z k ω)) ^ 2 ∂μ =
          η ^ 2 * ∫ ω, ‖V (z k ω)‖ ^ 2 ∂μ := by
      intro k
      have hpt : (fun ω ↦
          (segGradMapNorm (Set.univ : Set E) hne hcomp hconv V η (z k ω)) ^ 2) =
          fun ω ↦ η ^ 2 * ‖V (z k ω)‖ ^ 2 := by
        ext ω
        rw [segGradMapNorm_univ hne hcomp hconv V hη.le (z k ω)]
        ring
      rw [hpt, integral_const_mul]
    simp_rw [hterm, ← Finset.mul_sum]
    ring
  have hrhs :
      4 * (∫ ω, ‖z 0 ω - zStar‖ ^ 2 ∂μ) / (N : ℝ) +
          50 * η ^ 2 / (N : ℝ) * ∑ k ∈ Finset.range N, σ ^ 2 / (M k : ℝ) =
        η ^ 2 * (4 * (∫ ω, ‖z 0 ω - zStar‖ ^ 2 ∂μ) / (η ^ 2 * (N : ℝ)) +
          50 / (N : ℝ) * ∑ k ∈ Finset.range N, σ ^ 2 / (M k : ℝ)) := by
    have hη_ne : η ≠ 0 := hη.ne'
    have hN_ne : (N : ℝ) ≠ 0 := by positivity
    field_simp [hη_ne, hN_ne]
  rw [hlhs, hrhs] at hcon
  exact le_of_mul_le_mul_left hcon (sq_pos_of_pos hη)

/-- Unconstrained SEG convergence from a deterministic initial state `z 0 = fun _ ↦ z₀`. -/
theorem thm_seg_unconstrained_const_init {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {hne : (Set.univ : Set E).Nonempty} {hcomp : IsComplete (Set.univ : Set E)}
    {hconv : Convex ℝ (Set.univ : Set E)}
    {V : E → E} {L : ℝ} (hL : 0 < L) (hLip : ∀ u v, ‖V u - V v‖ ≤ L * ‖u - v‖)
    {η : ℝ} (hη : 0 < η) (hη_le : η ≤ 1 / (4 * L))
    {z₀ zStar : E} (hmvi : IsStandardMVI V zStar)
    {M : ℕ → ℕ} {σ : ℝ} {N : ℕ} (hN : 1 ≤ N)
    {z zHat g gHat : ℕ → Ω → E} (hz0 : z 0 = fun _ ↦ z₀)
    (hrun : SEGRun ℱ μ (Set.univ : Set E) hne hcomp hconv V η M σ N z zHat g gHat) :
    (1 / (N : ℝ)) * ∑ k ∈ Finset.range N, ∫ ω, ‖V (z k ω)‖ ^ 2 ∂μ ≤
      4 * ‖z₀ - zStar‖ ^ 2 / (η ^ 2 * (N : ℝ)) +
        50 / (N : ℝ) * ∑ k ∈ Finset.range N, σ ^ 2 / (M k : ℝ) := by
  have h := thm_seg_unconstrained hL hLip hη hη_le hmvi hN hrun
  have hint0 : ∫ ω, ‖z 0 ω - zStar‖ ^ 2 ∂μ = ‖z₀ - zStar‖ ^ 2 := by
    simp only [hz0, integral_const, probReal_univ, one_smul]
  rwa [hint0] at h

/-- Constant mini-batch sample-complexity guarantee for unconstrained SEG at step size
`η = 1 / (4 * L)` (`0 < L`, `0 < ε`, `1 ≤ m`, `1 ≤ N`): when
`128 * L² * E[‖z_0 - z*‖²] / ε² ≤ N` and `100 * σ² / ε² ≤ m`, the average expected squared
operator norm is at most `ε²` with `2 * m * N` total SFO evaluations (`m * N` batch units). -/
theorem remark_seg_const_batch {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {hne : (Set.univ : Set E).Nonempty} {hcomp : IsComplete (Set.univ : Set E)}
    {hconv : Convex ℝ (Set.univ : Set E)}
    {V : E → E} {L : ℝ} (hL : 0 < L) (hLip : ∀ u v, ‖V u - V v‖ ≤ L * ‖u - v‖)
    {zStar : E} (hmvi : IsStandardMVI V zStar)
    {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    {σ ε : ℝ} (hε : 0 < ε)
    {z zHat g gHat : ℕ → Ω → E}
    (hN_ge : 128 * L ^ 2 * (∫ ω, ‖z 0 ω - zStar‖ ^ 2 ∂μ) / ε ^ 2 ≤ (N : ℝ))
    (hm_ge : 100 * σ ^ 2 / ε ^ 2 ≤ (m : ℝ))
    (hrun : SEGRun ℱ μ (Set.univ : Set E) hne hcomp hconv V (1 / (4 * L)) (fun _ ↦ m) σ N
      z zHat g gHat) :
    (1 / (N : ℝ)) * ∑ k ∈ Finset.range N, ∫ ω, ‖V (z k ω)‖ ^ 2 ∂μ ≤ ε ^ 2 ∧
      (∑ _k ∈ Finset.range N, m = m * N) ∧
      (∑ _k ∈ Finset.range N, 2 * m = 2 * m * N) := by
  have hη_pos : (0 : ℝ) < 1 / (4 * L) := by positivity
  have hmain := thm_seg_unconstrained hL hLip hη_pos le_rfl hmvi hN hrun
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hε_sq : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hN_mul : 128 * L ^ 2 * (∫ ω, ‖z 0 ω - zStar‖ ^ 2 ∂μ) ≤ ε ^ 2 * (N : ℝ) := by
    have hh := (div_le_iff₀ hε_sq).mp hN_ge
    linarith
  have hm_mul : 100 * σ ^ 2 ≤ ε ^ 2 * (m : ℝ) := by
    have hh := (div_le_iff₀ hε_sq).mp hm_ge
    linarith
  have hterm1 :
      4 * (∫ ω, ‖z 0 ω - zStar‖ ^ 2 ∂μ) / ((1 / (4 * L)) ^ 2 * (N : ℝ)) ≤ ε ^ 2 / 2 := by
    have heq : 4 * (∫ ω, ‖z 0 ω - zStar‖ ^ 2 ∂μ) / ((1 / (4 * L)) ^ 2 * (N : ℝ)) =
        (128 * L ^ 2 * (∫ ω, ‖z 0 ω - zStar‖ ^ 2 ∂μ)) / (2 * (N : ℝ)) := by
      field_simp [hL.ne', hN_pos.ne']
      ring
    rw [heq, div_le_div_iff₀ (by positivity) zero_lt_two]
    linarith
  have hterm2 :
      50 / (N : ℝ) * ∑ _k ∈ Finset.range N, σ ^ 2 / (m : ℝ) ≤ ε ^ 2 / 2 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have heq : 50 / (N : ℝ) * ((N : ℝ) * (σ ^ 2 / (m : ℝ))) =
        (100 * σ ^ 2) / (2 * (m : ℝ)) := by
      field_simp [hN_pos.ne', hm_pos.ne']
      ring
    rw [heq, div_le_div_iff₀ (by positivity) zero_lt_two]
    linarith
  refine ⟨by linarith, ?_, ?_⟩
  · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    exact Nat.mul_comm N m
  · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    ring

/-- Linearly increasing mini-batch schedule `M k = k + 1` for unconstrained SEG at step size
`η = 1 / (4 * L)` (`0 < L`, `1 ≤ N`):
`(1 / N) ∑_{k < N} E[‖V(z_k)‖²] ≤ 64 L² E[‖z_0 - z*‖²] / N + 50 σ² (1 + log N) / N`, with
cumulative batch sum `∑_{k < N} (k + 1) = N * (N + 1) / 2`. -/
theorem remark_seg_linear_batch {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {hne : (Set.univ : Set E).Nonempty} {hcomp : IsComplete (Set.univ : Set E)}
    {hconv : Convex ℝ (Set.univ : Set E)}
    {V : E → E} {L : ℝ} (hL : 0 < L) (hLip : ∀ u v, ‖V u - V v‖ ≤ L * ‖u - v‖)
    {zStar : E} (hmvi : IsStandardMVI V zStar)
    {N : ℕ} (hN : 1 ≤ N) {σ : ℝ}
    {z zHat g gHat : ℕ → Ω → E}
    (hrun : SEGRun ℱ μ (Set.univ : Set E) hne hcomp hconv V (1 / (4 * L)) (fun k ↦ k + 1) σ N
      z zHat g gHat) :
    (1 / (N : ℝ)) * ∑ k ∈ Finset.range N, ∫ ω, ‖V (z k ω)‖ ^ 2 ∂μ ≤
        64 * L ^ 2 * (∫ ω, ‖z 0 ω - zStar‖ ^ 2 ∂μ) / (N : ℝ) +
          50 * σ ^ 2 * (1 + Real.log (N : ℝ)) / (N : ℝ) ∧
      ∑ k ∈ Finset.range N, (k + 1) = N * (N + 1) / 2 := by
  have hη_pos : (0 : ℝ) < 1 / (4 * L) := by positivity
  have hmain := thm_seg_unconstrained hL hLip hη_pos le_rfl hmvi hN hrun
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hterm1 :
      4 * (∫ ω, ‖z 0 ω - zStar‖ ^ 2 ∂μ) / ((1 / (4 * L)) ^ 2 * (N : ℝ)) =
        64 * L ^ 2 * (∫ ω, ‖z 0 ω - zStar‖ ^ 2 ∂μ) / (N : ℝ) := by
    field_simp [hL.ne', hN_pos.ne']
    ring
  have hsum_reindex :
      ∑ k ∈ Finset.range N, σ ^ 2 / ((k + 1 : ℕ) : ℝ) =
        σ ^ 2 * ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (t : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
    · intro k hk
      have hk_lt : k < N := Finset.mem_range.mp hk
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro k₁ _ k₂ _ h; omega
    · intro t ht
      obtain ⟨ht1, ht2⟩ := Finset.mem_Icc.mp ht
      exact ⟨t - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _
      ring
  have hharm := sum_Icc_one_inv_le_one_add_log hN
  have hterm2 :
      50 / (N : ℝ) * ∑ k ∈ Finset.range N, σ ^ 2 / ((k + 1 : ℕ) : ℝ) ≤
        50 * σ ^ 2 * (1 + Real.log (N : ℝ)) / (N : ℝ) := by
    rw [hsum_reindex]
    have hmul : σ ^ 2 * ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (t : ℝ) ≤
        σ ^ 2 * (1 + Real.log (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hharm (sq_nonneg σ)
    have hmul2 := mul_le_mul_of_nonneg_left hmul (show (0 : ℝ) ≤ 50 / (N : ℝ) by positivity)
    calc
      50 / (N : ℝ) * (σ ^ 2 * ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (t : ℝ))
          ≤ 50 / (N : ℝ) * (σ ^ 2 * (1 + Real.log (N : ℝ))) := hmul2
      _ = 50 * σ ^ 2 * (1 + Real.log (N : ℝ)) / (N : ℝ) := by ring
  refine ⟨by linarith, ?_⟩
  have htwice : ∀ n : ℕ, 2 * ∑ k ∈ Finset.range n, (k + 1) = n * (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n' ih =>
      rw [Finset.sum_range_succ, Nat.mul_add, ih]
      ring
  exact (Nat.div_eq_of_eq_mul_right zero_lt_two (htwice N).symm).symm

end ConvergenceTheorems

/-! ### Non-Vacuity Witness on a Constrained 2D Bilinear Saddle Game -/

section NonVacuityWitness

private noncomputable def segCoinFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq | 0 => ⊥ | _ + 1 => ⊤
  mono' i j _ := by cases i with | zero => exact bot_le | succ _ => cases j <;> [omega; rfl]
  le' _ _ _ := trivial

private noncomputable def segCoinMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_segCoinMeasure : IsProbabilityMeasure segCoinMeasure where
  measure_univ := by
    simp only [segCoinMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    exact ENNReal.inv_two_add_inv_two

private noncomputable def segUnitVec0 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 0]

private noncomputable def segRademacherNoise : ℕ → Bool → EuclideanSpace ℝ (Fin 2)
  | 0, true => segUnitVec0
  | 0, false => -segUnitVec0
  | _ + 1, _ => 0

/-- Concrete intended-domain non-vacuity witness on the compact convex unit ball
`Metric.closedBall 0 1` in `EuclideanSpace ℝ (Fin 2)` for the non-strictly-monotone bilinear
saddle-game operator `V = -GameTheory.planarSkew` (`L = 1`, `η = 1 / 4`, `σ = 1`, `N = 1`,
`M = fun _ ↦ 1`), starting at `z₀ = (1, 0) ≠ 0` with unit-variance Rademacher stochastic noise:
all hypotheses of `SEGRun` and `thm_seg_constrained_of_pos` hold jointly with genuinely random
shadow iterates. -/
theorem exists_nontrivial_segRun_planarSkew :
    let Z : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let hne : Z.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    let hcomp : IsComplete Z := (ProperSpace.isCompact_closedBall 0 1).isComplete
    let hconv : Convex ℝ Z := convex_closedBall 0 1
    let V : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ -GameTheory.planarSkew x
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (z zHat g gHat : ℕ → Bool → EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure μ ∧
      IsStandardMVIOn Z V 0 ∧
      (∀ u v, ‖V u - V v‖ ≤ 1 * ‖u - v‖) ∧
      (∀ ω, ‖z 0 ω‖ = 1) ∧
      (∫ ω, ‖g 0 ω - V (z 0 ω)‖ ^ 2 ∂μ = 1) ∧
      zHat 1 true ≠ zHat 1 false ∧
      SEGRun ℱ μ Z hne hcomp hconv V (1 / 4) (fun _ ↦ 1) 1 1 z zHat g gHat ∧
      (1 / (1 : ℝ)) * ∑ k ∈ Finset.range 1,
          ∫ ω, (segGradMapNorm Z hne hcomp hconv V (1 / 4) (z k ω)) ^ 2 ∂μ ≤ 4 + 50 / 16 := by
  intro Z hne hcomp hconv V
  let : IsProbabilityMeasure segCoinMeasure := isProbabilityMeasure_segCoinMeasure
  have he₀_norm : ‖segUnitVec0‖ = 1 := by
    have hsq : ‖segUnitVec0‖ ^ 2 = 1 := by
      rw [norm_sq_eq_sum_sq, Fin.sum_univ_two]
      simp [segUnitVec0]
    nlinarith [norm_nonneg segUnitVec0]
  let z₀ : Bool → EuclideanSpace ℝ (Fin 2) := fun _ ↦ segUnitVec0
  let z := segTrajectoryZ Z hne hcomp hconv V (1 / 4) z₀ segRademacherNoise (fun _ _ ↦ 0)
  let zHat := segTrajectoryZHat Z hne hcomp hconv V (1 / 4) z₀ segRademacherNoise (fun _ _ ↦ 0)
  let g : ℕ → Bool → EuclideanSpace ℝ (Fin 2) := fun k ω ↦ V (z k ω) + segRademacherNoise k ω
  let gHat : ℕ → Bool → EuclideanSpace ℝ (Fin 2) := fun k ω ↦ V (zHat (k + 1) ω) + 0
  have hmvi : IsStandardMVIOn Z V 0 := by
    refine isStandardMVIOn_iff.mpr ⟨Metric.mem_closedBall_self zero_le_one, fun x _ ↦ ?_⟩
    simp only [V, sub_zero, inner_neg_left, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_two, Fin.isValue, GameTheory.planarSkew_apply_zero,
      GameTheory.planarSkew_apply_one]
    linarith
  have hLip : ∀ u v, ‖V u - V v‖ ≤ 1 * ‖u - v‖ := by
    intro u v
    have hh := GameTheory.lipschitzWith_one_planarSkew.dist_le_mul u v
    have hneg : V u - V v = -(GameTheory.planarSkew u - GameTheory.planarSkew v) := by
      dsimp only [V]; abel
    rw [hneg, norm_neg]
    simpa only [NNReal.coe_one, dist_eq_norm] using hh
  have hz0_mem : ∀ ω, z₀ ω ∈ Z := by
    intro _
    simp only [Z, z₀, Metric.mem_closedBall, dist_zero_right, he₀_norm, le_rfl]
  have hint_err0 : ∫ ω, ‖segRademacherNoise 0 ω‖ ^ 2 ∂segCoinMeasure = 1 := by
    have hnorm_rad : ∀ b, ‖segRademacherNoise 0 b‖ ^ 2 = 1 := by
      rintro (_ | _)
      · simp [segRademacherNoise, he₀_norm]
      · simp [segRademacherNoise, he₀_norm]
    simp_rw [hnorm_rad]
    simp only [integral_const, probReal_univ, one_smul]
  have hunb0 : segCoinMeasure[segRademacherNoise 0 | segCoinFiltration 0] =ᵐ[segCoinMeasure] 0 := by
    change segCoinMeasure[segRademacherNoise 0 | ⊥] =ᵐ[segCoinMeasure] 0
    rw [condExp_bot]
    refine Filter.Eventually.of_forall fun _ ↦ ?_
    simp only [Pi.zero_apply, segCoinMeasure]
    rw [integral_add_measure
        (Integrable.smul_measure Integrable.of_finite (by simp))
        (Integrable.smul_measure Integrable.of_finite (by simp)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp only [ENNReal.toReal_inv, segRademacherNoise, smul_neg, add_neg_cancel]
  have hrad0_eq : segRademacherNoise 0 = fun b ↦
      Set.indicator ({true} : Set Bool) (fun _ ↦ segUnitVec0) b +
        Set.indicator ({false} : Set Bool) (fun _ ↦ -segUnitVec0) b := by
    ext (_ | _) <;> simp [segRademacherNoise]
  have hmeas_top : ∀ s : Set Bool, MeasurableSet[segCoinFiltration 1] s := fun _ ↦ trivial
  have hnull_bool : ∀ s : Set Bool, NullMeasurableSet s segCoinMeasure :=
    fun _ ↦ MeasurableSet.nullMeasurableSet trivial
  have hrad0_meas : StronglyMeasurable[segCoinFiltration 1] (segRademacherNoise 0) := by
    rw [hrad0_eq]
    exact (stronglyMeasurable_const.indicator (hmeas_top _)).add
      (stronglyMeasurable_const.indicator (hmeas_top _))
  have hrun : SEGRun segCoinFiltration segCoinMeasure Z hne hcomp hconv V (1 / 4) (fun _ ↦ 1) 1 1
      z zHat g gHat := by
    refine segRun_segTrajectory zero_le_one hLip (fun _ _ ↦ le_rfl) hz0_mem
      stronglyMeasurable_const (memLp_const segUnitVec0) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      exact hrad0_meas
    · intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      rw [hrad0_eq]
      exact ((memLp_const segUnitVec0).indicator (hnull_bool _)).add
        ((memLp_const (-segUnitVec0)).indicator (hnull_bool _))
    · intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      exact hunb0
    · intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      rw [hint_err0]
      norm_num
    · intro _ _
      exact stronglyMeasurable_zero
    · intro _ _
      exact memLp_const 0
    · intro k _
      change segCoinMeasure[(0 : Bool → EuclideanSpace ℝ (Fin 2)) |
        segCoinFiltration (2 * k + 1)] =ᵐ[segCoinMeasure] 0
      rw [condExp_zero]
    · intro _ _
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero]
      positivity
  have hconv_bound := thm_seg_constrained_const_init (z₀ := segUnitVec0) one_pos hLip
    (by positivity) (by norm_num) hmvi le_rfl rfl hrun
  have hzHat_ne : zHat 1 true ≠ zHat 1 false := by
    let uF : EuclideanSpace ℝ (Fin 2) := z₀ false + (1 / 4 : ℝ) • (V (z₀ false) +
      segRademacherNoise 0 false)
    have huF_coord0 : uF 0 = 3 / 4 := by
      simp only [uF, z₀, V, segUnitVec0, segRademacherNoise, PiLp.add_apply, PiLp.smul_apply,
        PiLp.neg_apply, smul_eq_mul, GameTheory.planarSkew_apply_zero, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num
    have huF_coord1 : uF 1 = -1 / 4 := by
      simp only [uF, z₀, V, segUnitVec0, segRademacherNoise, PiLp.add_apply, PiLp.smul_apply,
        PiLp.neg_apply, smul_eq_mul, GameTheory.planarSkew_apply_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num
    have huF_mem : uF ∈ Z := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖uF‖ ^ 2 = (uF 0) ^ 2 + (uF 1) ^ 2 := by
        rw [norm_sq_eq_sum_sq, Fin.sum_univ_two]
      rw [huF_coord0, huF_coord1] at hsq
      nlinarith [norm_nonneg uF]
    have hzF : zHat 1 false = uF :=
      GameTheory.hilbertProjection_eq_self hne hcomp hconv huF_mem
    let uT : EuclideanSpace ℝ (Fin 2) := z₀ true + (1 / 4 : ℝ) • (V (z₀ true) +
      segRademacherNoise 0 true)
    have huT_coord0 : uT 0 = 5 / 4 := by
      simp only [uT, z₀, V, segUnitVec0, segRademacherNoise, PiLp.add_apply, PiLp.smul_apply,
        PiLp.neg_apply, smul_eq_mul, GameTheory.planarSkew_apply_zero, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num
    have huT_coord1 : uT 1 = -1 / 4 := by
      simp only [uT, z₀, V, segUnitVec0, segRademacherNoise, PiLp.add_apply, PiLp.smul_apply,
        PiLp.neg_apply, smul_eq_mul, GameTheory.planarSkew_apply_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num
    intro heq
    have hpT : zHat 1 true = uF := heq.trans hzF
    have hinner := GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv uT
      (show segUnitVec0 ∈ Z from hz0_mem true)
    change ⟪uT - zHat 1 true, segUnitVec0 - zHat 1 true⟫_ℝ ≤ 0 at hinner
    rw [hpT] at hinner
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_two, Fin.isValue, PiLp.sub_apply, huT_coord0, huT_coord1, huF_coord0,
      huF_coord1, segUnitVec0, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hinner
    norm_num at hinner
  refine ⟨segCoinMeasure, segCoinFiltration, z, zHat, g, gHat, isProbabilityMeasure_segCoinMeasure,
    hmvi, hLip, fun _ ↦ he₀_norm, ?_, hzHat_ne, hrun, ?_⟩
  · simpa only [g, add_sub_cancel_left] using hint_err0
  · have hsimp : 4 * ‖segUnitVec0 - 0‖ ^ 2 / ((1 : ℕ) : ℝ) +
        50 * (1 / 4 : ℝ) ^ 2 / ((1 : ℕ) : ℝ) * ∑ _k ∈ Finset.range 1, 1 ^ 2 / ((1 : ℕ) : ℝ) =
        4 + 50 / 16 := by
      rw [sub_zero, he₀_norm]
      norm_num
    simpa only [Nat.cast_one] using hconv_bound.trans_eq hsimp

end NonVacuityWitness

end Papers.arxiv_2109_14213
