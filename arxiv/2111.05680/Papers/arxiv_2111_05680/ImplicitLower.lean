module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Hong Dai, Liwei Zhang, "Stability for
   Constrained Minimax Optimization", arXiv:2111.05680v1, https://arxiv.org/abs/2111.05680.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_05680.UpperDefs

import PaperLib.Optimization.NonlinearProgramming.Sensitivity
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ImplicitContDiff
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Implicit Lower-Level JUC Trajectories (`lem:imp`)

Formalizes lower-level sensitivity calculus and the implicit `$C^1$` / `$C^2$` trajectory
theorem from Section 2 of Dai and Zhang (2021, `arXiv:2111.05680v1`): around
a point satisfying `HasLowerJUC` under `$C^2$` (resp. `$C^3$`) lower-level data, there is a
local `$C^1$` (resp. `$C^2$`) solution branch `(y(x), \mu(x), \lambda(x))` preserving
`HasLowerJUC` and the active inequality set.

## Main declarations

- `lowerHessianY`, `fderiv_y_lagrangian`, `fderiv2_y_lagrangian`, `continuousAt_lowerHessianY`:
  first and second `y`-derivatives of the lower Lagrangian.
- `exists_lowerJUC_trajectory`, `exists_lowerJUC_trajectory_contDiffTwo`: implicit trajectory
  theorem.
-/

public section

open Filter Set Matrix
open scoped BigOperators ContDiff Topology

namespace Papers.arxiv_2111_05680

/-! ### 1. Lower-Level Lagrangian Calculus Helpers -/

section Helpers

/-- Filter limit of continuous linear maps applied to convergent vectors. -/
theorem tendsto_clm_apply {α E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {l : Filter α} {L : α → E →L[ℝ] F}
    {L₀ : E →L[ℝ] F} {v : α → E} {v₀ : E} (hL : Tendsto L l (𝓝 L₀))
    (hv : Tendsto v l (𝓝 v₀)) : Tendsto (fun a ↦ L a (v a)) l (𝓝 (L₀ v₀)) :=
  (continuousAt_fst.clm_apply continuousAt_snd).tendsto.comp (hL.prodMk_nhds hv)

/-- Partial `fderiv` in the first factor of a `$C^{m+1}$` map is `$C^m$`. -/
theorem contDiffAt_fst_fderiv {X Y G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {m n : ℕ∞ω} {F : X × Y → G} {x₀ : X} {y₀ : Y} (hF : ContDiffAt ℝ n F (x₀, y₀))
    (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (fun q : X × Y ↦ fderiv ℝ (fun x' ↦ F (x', q.2)) q.1) (x₀, y₀) :=
  ((hF.comp (y₀, x₀) (contDiffAt_snd.prodMk contDiffAt_fst)).fderiv_slice hmn).comp (x₀, y₀)
    (contDiffAt_snd.prodMk contDiffAt_fst)

/-- Continuity of the second `y`-derivative along a `$C^2$` map on `X × Y`. -/
theorem continuousAt_snd_snd_fderiv {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : X × Y → ℝ} {x₀ : X}
    {y₀ : Y} (hF : ContDiffAt ℝ 2 F (x₀, y₀)) :
    ContinuousAt (fun q : X × Y ↦ fderiv ℝ (fun y' ↦ fderiv ℝ (fun z ↦ F (q.1, z)) y') q.2)
      (x₀, y₀) :=
  ((hF.fderiv_slice (m := 1) le_rfl).fderiv_slice (m := 0) le_rfl).continuousAt

/-- Persistence of `$C^2$` regularity of lower-level functions along a continuous graph
`(x, y x)`. -/
theorem eventually_contDiffAt_lower_graph {X Y ιH ιG ιh ιg : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [Finite ιh] [Finite ιg] (P : ConstrainedMinimax X Y ιH ιG ιh ιg) {x₀ : X} {y : X → Y}
    (hf : ContDiffAt ℝ 2 (fun p : X × Y ↦ P.obj p.1 p.2) (x₀, y x₀))
    (hh : ∀ i, ContDiffAt ℝ 2 (fun p : X × Y ↦ P.lowerEq i p.1 p.2) (x₀, y x₀))
    (hg : ∀ j, ContDiffAt ℝ 2 (fun p : X × Y ↦ P.lowerIneq j p.1 p.2) (x₀, y x₀))
    (hy : ContinuousAt y x₀) :
    ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ 2 (fun p : X × Y ↦ P.obj p.1 p.2) (x, y x) ∧
      (∀ i, ContDiffAt ℝ 2 (fun p : X × Y ↦ P.lowerEq i p.1 p.2) (x, y x)) ∧
      (∀ j, ContDiffAt ℝ 2 (fun p : X × Y ↦ P.lowerIneq j p.1 p.2) (x, y x)) :=
  (continuousAt_id.prodMk hy).eventually ((hf.eventually (by simp)).and
    ((Filter.eventually_all.2 fun i ↦ (hh i).eventually (by simp)).and
      (Filter.eventually_all.2 fun j ↦ (hg j).eventually (by simp))))

/-- Extracting `y`-differentiability of `f, h, g` from joint `$C^2$` regularity at `(x, y)`. -/
theorem lower_differentiableAt_y {X Y ιH ιG ιh ιg : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (P : ConstrainedMinimax X Y ιH ιG ιh ιg) {x : X} {y : Y}
    (hf : ContDiffAt ℝ 2 (fun p : X × Y ↦ P.obj p.1 p.2) (x, y))
    (hh : ∀ i, ContDiffAt ℝ 2 (fun p : X × Y ↦ P.lowerEq i p.1 p.2) (x, y))
    (hg : ∀ j, ContDiffAt ℝ 2 (fun p : X × Y ↦ P.lowerIneq j p.1 p.2) (x, y)) :
    DifferentiableAt ℝ (P.obj x) y ∧ (∀ i, DifferentiableAt ℝ (P.lowerEq i x) y) ∧
      (∀ j, DifferentiableAt ℝ (P.lowerIneq j x) y) :=
  ⟨(hf.comp y (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt two_ne_zero,
    fun i ↦ ((hh i).comp y (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt two_ne_zero,
    fun j ↦ ((hg j).comp y (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt two_ne_zero⟩

/-- Fréchet derivative of a weighted combination `f + \sum a_i h_i - \sum b_j g_j`. -/
theorem fderiv_combo {E ι₁ ι₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι₁] [Fintype ι₂] (f : E → ℝ) (h : ι₁ → E → ℝ) (g : ι₂ → E → ℝ)
    (a : ι₁ → ℝ) (b : ι₂ → ℝ) (z : E) (hf : DifferentiableAt ℝ f z)
    (hh : ∀ i, DifferentiableAt ℝ (h i) z) (hg : ∀ j, DifferentiableAt ℝ (g j) z) :
    fderiv ℝ (fun w ↦ f w + (∑ i : ι₁, a i * h i w) - (∑ j : ι₂, b j * g j w)) z =
      fderiv ℝ f z + (∑ i : ι₁, a i • fderiv ℝ (h i) z) -
        (∑ j : ι₂, b j • fderiv ℝ (g j) z) :=
  ((hf.hasFDerivAt.add (HasFDerivAt.fun_sum fun i _ ↦ (hh i).hasFDerivAt.const_mul (a i))).sub
    (HasFDerivAt.fun_sum fun j _ ↦ (hg j).hasFDerivAt.const_mul (b j))).fderiv

/-- First `y`-derivative of the lower Lagrangian `P.lagrangian x y \mu \lambda`. -/
theorem fderiv_y_lagrangian {X Y ιH ιG ιh ιg : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [Fintype ιh] [Fintype ιg] (P : ConstrainedMinimax X Y ιH ιG ιh ιg)
    (x : X) (y : Y) (μ : ιh → ℝ) (lam : ιg → ℝ) (hf : DifferentiableAt ℝ (P.obj x) y)
    (hh : ∀ i, DifferentiableAt ℝ (P.lowerEq i x) y)
    (hg : ∀ j, DifferentiableAt ℝ (P.lowerIneq j x) y) :
    fderiv ℝ (fun y' ↦ P.lagrangian x y' μ lam) y = fderiv ℝ (P.obj x) y +
      (∑ i : ιh, μ i • fderiv ℝ (P.lowerEq i x) y) -
      (∑ j : ιg, lam j • fderiv ℝ (P.lowerIneq j x) y) := by
  simp only [P.lagrangian_apply]; exact fderiv_combo _ _ _ μ lam y hf hh hg

/-- Second `y`-derivative of the lower Lagrangian `P.lagrangian x y \mu \lambda`. -/
theorem fderiv2_y_lagrangian {X Y ιH ιG ιh ιg : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Fintype ιh] [Fintype ιg]
    (P : ConstrainedMinimax X Y ιH ιG ιh ιg) (x : X) (y : Y) (μ : ιh → ℝ) (lam : ιg → ℝ)
    (hf : ContDiffAt ℝ 2 (fun p : X × Y ↦ P.obj p.1 p.2) (x, y))
    (hh : ∀ i, ContDiffAt ℝ 2 (fun p : X × Y ↦ P.lowerEq i p.1 p.2) (x, y))
    (hg : ∀ j, ContDiffAt ℝ 2 (fun p : X × Y ↦ P.lowerIneq j p.1 p.2) (x, y)) :
    fderiv ℝ (fun y' ↦ fderiv ℝ (fun z ↦ P.lagrangian x z μ lam) y') y =
      fderiv ℝ (fun y' ↦ fderiv ℝ (P.obj x) y') y +
        (∑ i : ιh, μ i • fderiv ℝ (fun y' ↦ fderiv ℝ (P.lowerEq i x) y') y) -
        (∑ j : ιg, lam j • fderiv ℝ (fun y' ↦ fderiv ℝ (P.lowerIneq j x) y') y) := by
  have hfc := hf.comp y (contDiffAt_const.prodMk contDiffAt_id)
  have hhc := fun i ↦ (hh i).comp y (contDiffAt_const.prodMk contDiffAt_id)
  have hgc := fun j ↦ (hg j).comp y (contDiffAt_const.prodMk contDiffAt_id)
  have hev : (fun y' ↦ fderiv ℝ (fun z ↦ P.lagrangian x z μ lam) y') =ᶠ[𝓝 y] fun y' ↦
      fderiv ℝ (P.obj x) y' + (∑ i : ιh, μ i • fderiv ℝ (P.lowerEq i x) y') -
        (∑ j : ιg, lam j • fderiv ℝ (P.lowerIneq j x) y') := by
    filter_upwards [(hfc.eventually (by simp)).mono fun _ h ↦ h.differentiableAt two_ne_zero,
      Filter.eventually_all.2 fun i ↦
        ((hhc i).eventually (by simp)).mono fun _ h ↦ h.differentiableAt two_ne_zero,
      Filter.eventually_all.2 fun j ↦
        ((hgc j).eventually (by simp)).mono fun _ h ↦ h.differentiableAt two_ne_zero]
      with y' hyf hyh hyg using fderiv_y_lagrangian P x y' μ lam hyf hyh hyg
  rw [hev.fderiv_eq]
  exact (((((hfc.fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero).hasFDerivAt).fun_add (HasFDerivAt.fun_sum fun i _ ↦
    ((((hhc i).fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero).hasFDerivAt).const_smul (μ i))).fun_sub
      (HasFDerivAt.fun_sum fun j _ ↦
        ((((hgc j).fderiv_right (m := 1) (by norm_num)).differentiableAt
          one_ne_zero).hasFDerivAt).const_smul (lam j))).fderiv

/-- Continuous bilinear form `\nabla^2_{yy} L(x, y, \mu, \lambda)` as a function of
`((x, y), (\mu, \lambda))`. -/
@[expose] noncomputable def lowerHessianY {X Y ιH ιG ιh ιg : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Fintype ιh] [Fintype ιg]
    (P : ConstrainedMinimax X Y ιH ιG ιh ιg) (p : (X × Y) × (ιh → ℝ) × (ιg → ℝ)) :
    Y →L[ℝ] StrongDual ℝ Y :=
  fderiv ℝ (fun y' ↦ fderiv ℝ (P.obj p.1.1) y') p.1.2 +
    (∑ i : ιh, p.2.1 i • fderiv ℝ (fun y' ↦ fderiv ℝ (P.lowerEq i p.1.1) y') p.1.2) -
    (∑ j : ιg, p.2.2 j • fderiv ℝ (fun y' ↦ fderiv ℝ (P.lowerIneq j p.1.1) y') p.1.2)

/-- Definitional unfolding of `lowerHessianY`. -/
theorem lowerHessianY_def {X Y ιH ιG ιh ιg : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Fintype ιh] [Fintype ιg]
    (P : ConstrainedMinimax X Y ιH ιG ιh ιg) (p : (X × Y) × (ιh → ℝ) × (ιg → ℝ)) :
    lowerHessianY P p = fderiv ℝ (fun y' ↦ fderiv ℝ (P.obj p.1.1) y') p.1.2 +
      (∑ i : ιh, p.2.1 i • fderiv ℝ (fun y' ↦ fderiv ℝ (P.lowerEq i p.1.1) y') p.1.2) -
      (∑ j : ιg, p.2.2 j • fderiv ℝ (fun y' ↦ fderiv ℝ (P.lowerIneq j p.1.1) y') p.1.2) :=
  rfl

/-- Continuity of `lowerHessianY P` at `((x₀, y₀), (\mu₀, \lambda₀))` under `$C^2$` data. -/
theorem continuousAt_lowerHessianY {X Y ιH ιG ιh ιg : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Fintype ιh] [Fintype ιg]
    (P : ConstrainedMinimax X Y ιH ιG ιh ιg) {x₀ : X} {y₀ : Y} (μ₀ : ιh → ℝ) (lam₀ : ιg → ℝ)
    (hf : ContDiffAt ℝ 2 (fun p : X × Y ↦ P.obj p.1 p.2) (x₀, y₀))
    (hh : ∀ i, ContDiffAt ℝ 2 (fun p : X × Y ↦ P.lowerEq i p.1 p.2) (x₀, y₀))
    (hg : ∀ j, ContDiffAt ℝ 2 (fun p : X × Y ↦ P.lowerIneq j p.1 p.2) (x₀, y₀)) :
    ContinuousAt (lowerHessianY P) ((x₀, y₀), (μ₀, lam₀)) :=
  (((continuousAt_snd_snd_fderiv hf).tendsto.comp continuousAt_fst.tendsto).add
    (tendsto_finsetSum Finset.univ fun (i : ιh) _ ↦
      ((continuous_apply i).tendsto μ₀ |>.comp continuousAt_snd.fst.tendsto).smul
        ((continuousAt_snd_snd_fderiv (hh i)).tendsto.comp continuousAt_fst.tendsto))).sub
    (tendsto_finsetSum Finset.univ fun (j : ιg) _ ↦
      ((continuous_apply j).tendsto lam₀ |>.comp continuousAt_snd.snd.tendsto).smul
        ((continuousAt_snd_snd_fderiv (hg j)).tendsto.comp continuousAt_fst.tendsto))

/-- Basis expansion of a Euclidean vector in `EuclideanSpace ℝ \iota`. -/
theorem sum_ofLp_smul_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℝ ι) : ∑ k : ι, v.ofLp k • EuclideanSpace.single k (1 : ℝ) = v := by
  ext j; simp [Pi.single_apply]

/-- Restriction of a `Fintype` sum to a `Finset` when outside terms vanish. -/
theorem sum_finset_eq_univ {ι M : Type*} [Fintype ι] [AddCommMonoid M]
    (α : Finset ι) (f : ι → M) (h0 : ∀ j, j ∉ α → f j = 0) :
    (∑ j : α, f j.1) = ∑ j : ι, f j := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ α),
    Finset.sum_eq_zero fun j hj ↦ h0 j (Finset.mem_filter.1 hj).2, add_zero,
    Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_subtype α (fun _ ↦ Iff.rfl)]

end Helpers

/-! ### 2. Implicit Lower-Level JUC Trajectory (`lem:imp`) -/

section ImplicitTrajectory

private lemma eventually_lowerSSOSC_of_trajectory {X Y ιH ιG ιh ιg : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] [Fintype ιh] [Fintype ιg] (P : ConstrainedMinimax X Y ιH ιG ιh ιg)
    {xStar : X} {yStar : Y} {μStar : ιh → ℝ} {lamStar : ιg → ℝ}
    (hf : ContDiffAt ℝ 2 (fun p : X × Y ↦ P.obj p.1 p.2) (xStar, yStar))
    (hh : ∀ i, ContDiffAt ℝ 2 (fun p : X × Y ↦ P.lowerEq i p.1 p.2) (xStar, yStar))
    (hg : ∀ j, ContDiffAt ℝ 2 (fun p : X × Y ↦ P.lowerIneq j p.1 p.2) (xStar, yStar))
    (hstrict : P.HasLowerStrictCompl xStar yStar lamStar)
    (hssosc : P.HasLowerSSOSC xStar yStar μStar lamStar)
    {y : X → Y} {μ : X → ιh → ℝ} {lam : X → ιg → ℝ}
    (hy0 : y xStar = yStar) (hμ0 : μ xStar = μStar) (hlam0 : lam xStar = lamStar)
    (hy_cont : ContinuousAt y xStar) (hμ_cont : ContinuousAt μ xStar)
    (hlam_cont : ContinuousAt lam xStar)
    (hkkt_sc : ∀ᶠ x in 𝓝 xStar, P.HasLowerKKT x (y x) (μ x) (lam x) ∧
      P.HasLowerStrictCompl x (y x) (lam x) ∧ P.lowerActive x (y x) = P.lowerActive xStar yStar) :
    ∀ᶠ x in 𝓝 xStar, P.HasLowerSSOSC x (y x) (μ x) (lam x) := by
  obtain ⟨hf_d, hh_d, hg_d⟩ := lower_differentiableAt_y P hf hh hg
  have hxy_cd := eventually_contDiffAt_lower_graph P (hy0.symm ▸ hf) (fun i ↦ hy0.symm ▸ hh i)
    (fun j ↦ hy0.symm ▸ hg j) hy_cont
  have hxy_diff := hxy_cd.mono fun _ hx ↦ lower_differentiableAt_y P hx.1 hx.2.1 hx.2.2
  by_contra hnot
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.eventually_nhds_iff.1 (hkkt_sc.and (hxy_diff.and hxy_cd))
  have hnot_ball : ∀ n : ℕ, ∃ x ∈ Metric.ball xStar (min r₀ (1 / (n + 1 : ℝ))),
      ¬ P.HasLowerSSOSC x (y x) (μ x) (lam x) := fun n ↦ by
    by_contra hall; push Not at hall
    exact hnot (Metric.eventually_nhds_iff.2 ⟨min r₀ (1 / (n + 1 : ℝ)),
      lt_min hr₀ (one_div_pos.2 (Nat.cast_add_one_pos n)), hall⟩)
  choose x hx_mem hnot_ssosc using hnot_ball
  have hx_tend : Tendsto x atTop (𝓝 xStar) := tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero
    (fun _ ↦ dist_nonneg) (fun n ↦ (Metric.mem_ball.1 (hx_mem n)).le.trans (min_le_right _ _))
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hd_ex : ∀ n : ℕ, ∃ d ∈ P.lowerCriticalCone (x n) (y (x n)), d ≠ 0 ∧ 0 ≤ fderiv ℝ
      (fun y' ↦ fderiv ℝ (fun z ↦ P.lagrangian (x n) z (μ (x n)) (lam (x n))) y')
        (y (x n)) d d := fun n ↦ by
    have h := hnot_ssosc n; rw [P.hasLowerSSOSC_iff] at h; push Not at h; exact h
  choose d hd_cone hd_ne hd_nn using hd_ex
  let u : ℕ → Y := fun n ↦ ‖d n‖⁻¹ • d n
  obtain ⟨uStar, huStar_mem, φ, hφ_mono, hu_tend⟩ := (isCompact_sphere (0 : Y) 1).tendsto_subseq
    (x := u) fun n ↦ by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (hd_ne n))]
  have huStar_ne : uStar ≠ 0 := fun h0 ↦ by
    rw [Metric.mem_sphere, h0, dist_self] at huStar_mem; norm_num at huStar_mem
  have hxφ := hx_tend.comp hφ_mono.tendsto_atTop
  have hyφ : Tendsto (fun m ↦ y (x (φ m))) atTop (𝓝 yStar) := hy0 ▸ hy_cont.tendsto.comp hxφ
  have hμφ : Tendsto (fun m ↦ μ (x (φ m))) atTop (𝓝 μStar) := hμ0 ▸ hμ_cont.tendsto.comp hxφ
  have hlamφ : Tendsto (fun m ↦ lam (x (φ m))) atTop (𝓝 lamStar) :=
    hlam0 ▸ hlam_cont.tendsto.comp hxφ
  have hu_mem : ∀ n : ℕ, d n ∈ (P.lowerProgram (x n)).activeKernel (y (x n)) := fun n ↦ by
    have hi := hball₀ ((Metric.mem_ball.1 (hx_mem n)).trans_le (min_le_left _ _))
    have hk := hi.1.1.lowerCriticalCone_eq_activeKernel hi.1.2.1 hi.2.1.1 hi.2.1.2.1 hi.2.1.2.2
    have hdm := hd_cone n; rwa [hk] at hdm
  have huStar_eq : ∀ i : ιh, fderiv ℝ (P.lowerEq i xStar) yStar uStar = 0 := fun i ↦
    tendsto_nhds_unique (tendsto_clm_apply
      (((hh i).fderiv_slice (m := 1) le_rfl).continuousAt.tendsto.comp (hxφ.prodMk_nhds hyφ))
      hu_tend) (tendsto_const_nhds.congr fun m ↦ by
        have h0 := ((Optimization.NonlinearProgram.mem_activeKernel_iff _).1 (hu_mem (φ m))).1 i
        rw [funext (P.lowerProgram_eqCon (x (φ m)) i)] at h0; simp [u, map_smul, h0])
  have huStar_ineq : ∀ j ∈ P.lowerActive xStar yStar,
      fderiv ℝ (P.lowerIneq j xStar) yStar uStar = 0 := fun j hj ↦
    tendsto_nhds_unique (tendsto_clm_apply
      (((hg j).fderiv_slice (m := 1) le_rfl).continuousAt.tendsto.comp (hxφ.prodMk_nhds hyφ))
      hu_tend) (tendsto_const_nhds.congr fun m ↦ by
        have hi := hball₀ ((Metric.mem_ball.1 (hx_mem (φ m))).trans_le (min_le_left _ _))
        have h0 := ((Optimization.NonlinearProgram.mem_activeKernel_iff _).1
          (hu_mem (φ m))).2 j (by simpa [hi.1.2.2] using hj)
        rw [funext (P.lowerProgram_ineqCon (x (φ m)) j), fderiv_fun_neg, neg_apply,
          neg_eq_zero] at h0
        simp [u, map_smul, h0])
  have huStar_cone : uStar ∈ P.lowerCriticalCone xStar yStar := by
    have hk := (hkkt_sc.self_of_nhds).1; rw [hy0, hμ0, hlam0] at hk
    have hkr := hk.lowerCriticalCone_eq_activeKernel hstrict hf_d hh_d hg_d
    have hmem : uStar ∈ ((P.lowerProgram xStar).activeKernel yStar : Set Y) := by
      rw [SetLike.mem_coe, Optimization.NonlinearProgram.mem_activeKernel_iff]
      refine ⟨huStar_eq, fun j hj ↦ ?_⟩
      rw [funext (P.lowerProgram_ineqCon xStar j), fderiv_fun_neg, neg_apply, neg_eq_zero]
      exact huStar_ineq j (by simpa using hj)
    rwa [← hkr] at hmem
  have hH_tend : Tendsto (fun m ↦ lowerHessianY P
      ((x (φ m), y (x (φ m))), (μ (x (φ m)), lam (x (φ m))))) atTop
      (𝓝 (fderiv ℝ (fun y' ↦ fderiv ℝ (fun z ↦ P.lagrangian xStar z μStar lamStar) y')
        yStar)) := by
    rw [fderiv2_y_lagrangian P xStar yStar μStar lamStar hf hh hg]
    exact (continuousAt_lowerHessianY P μStar lamStar hf hh hg).tendsto.comp
      ((hxφ.prodMk_nhds hyφ).prodMk_nhds (hμφ.prodMk_nhds hlamφ))
  have hnn_lim : 0 ≤ fderiv ℝ (fun y' ↦
      fderiv ℝ (fun z ↦ P.lagrangian xStar z μStar lamStar) y') yStar uStar uStar := by
    refine ge_of_tendsto (tendsto_clm_apply (tendsto_clm_apply hH_tend hu_tend) hu_tend)
      (Eventually.of_forall fun m ↦ ?_)
    have hm := (hball₀ ((Metric.mem_ball.1 (hx_mem (φ m))).trans_le (min_le_left _ _))).2.2
    dsimp only [Function.comp_apply, lowerHessianY]
    rw [← fderiv2_y_lagrangian P (x (φ m)) (y (x (φ m))) (μ (x (φ m))) (lam (x (φ m)))
      hm.1 hm.2.1 hm.2.2]
    have hsc : fderiv ℝ (fun y' ↦ fderiv ℝ (fun z ↦ P.lagrangian (x (φ m)) z
        (μ (x (φ m))) (lam (x (φ m)))) y') (y (x (φ m))) (u (φ m)) (u (φ m)) =
        (‖d (φ m)‖⁻¹) ^ 2 * fderiv ℝ (fun y' ↦ fderiv ℝ (fun z ↦ P.lagrangian (x (φ m)) z
          (μ (x (φ m))) (lam (x (φ m)))) y') (y (x (φ m))) (d (φ m)) (d (φ m)) := by
      simp only [u, map_smul, smul_apply, smul_eq_mul]; ring
    rw [hsc]; exact mul_nonneg (sq_nonneg _) (hd_nn (φ m))
  linarith [hssosc uStar huStar_cone huStar_ne]

private lemma exists_lowerJUC_trajectory_aux {X Y ιH ιG ιh ιg : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] [Fintype ιh] [Fintype ιg] (P : ConstrainedMinimax X Y ιH ιG ιh ιg)
    (xStar : X) (yStar : Y) (μStar : ιh → ℝ) (lamStar : ιg → ℝ) (k : ℕ) (hk : 1 ≤ k)
    (hf : ContDiffAt ℝ ((k + 1 : ℕ) : ℕ∞ω) (fun p : X × Y ↦ P.obj p.1 p.2) (xStar, yStar))
    (hh : ∀ i : ιh,
      ContDiffAt ℝ ((k + 1 : ℕ) : ℕ∞ω) (fun p : X × Y ↦ P.lowerEq i p.1 p.2) (xStar, yStar))
    (hg : ∀ j : ιg,
      ContDiffAt ℝ ((k + 1 : ℕ) : ℕ∞ω) (fun p : X × Y ↦ P.lowerIneq j p.1 p.2) (xStar, yStar))
    (hjuc : P.HasLowerJUC xStar yStar μStar lamStar) :
    ∃ δ₀ > (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∃ y : X → Y, ∃ μ : X → ιh → ℝ, ∃ lam : X → ιg → ℝ,
      y xStar = yStar ∧ μ xStar = μStar ∧ lam xStar = lamStar ∧
      (∀ x ∈ Metric.closedBall xStar δ₀,
        ContDiffAt ℝ k y x ∧ ContDiffAt ℝ k μ x ∧ ContDiffAt ℝ k lam x) ∧
      (∀ x ∈ Metric.closedBall xStar δ₀, y x ∈ Metric.closedBall yStar ε₀ ∧
        μ x ∈ Metric.closedBall μStar ε₀ ∧ lam x ∈ Metric.closedBall lamStar ε₀) ∧
      (∀ x ∈ Metric.closedBall xStar δ₀, P.HasLowerJUC x (y x) (μ x) (lam x)) ∧
      (∀ x ∈ Metric.closedBall xStar δ₀,
        (∀ j ∈ P.lowerActive xStar yStar, P.lowerIneq j x (y x) = 0 ∧ 0 < lam x j) ∧
        (∀ j, j ∉ P.lowerActive xStar yStar → P.lowerIneq j x (y x) < 0 ∧ lam x j = 0)) := by
  classical
  have h2le : (2 : ℕ∞ω) ≤ ((k + 1 : ℕ) : ℕ∞ω) := by norm_cast; omega
  have hkle : (k : ℕ∞ω) + 1 ≤ ((k + 1 : ℕ) : ℕ∞ω) := by norm_cast
  have hk_le : (k : ℕ∞ω) ≤ ((k + 1 : ℕ) : ℕ∞ω) := by norm_cast; omega
  have hf2 := hf.of_le h2le; have hh2 := fun i ↦ (hh i).of_le h2le
  have hg2 := fun j ↦ (hg j).of_le h2le
  rcases hjuc with ⟨hkkt_star, hlicq_star, hsc_star, hssosc_star⟩
  obtain ⟨hf_d, hh_d, hg_d⟩ := lower_differentiableAt_y P hf2 hh2 hg2
  have hkkt_prog := (P.hasLowerKKT_iff_lowerProgram hf_d hh_d hg_d).1 hkkt_star
  let A := {j : ιg // j ∈ (P.lowerProgram xStar).activeSet yStar}
  let Z := Y × (ιh → ℝ) × (A → ℝ); let W := StrongDual ℝ Y × (ιh → ℝ) × (A → ℝ)
  let zStar : Z := (yStar, μStar, fun j : A ↦ lamStar j.1)
  let Φ : X × Z → W := fun q ↦
    (fderiv ℝ (fun y' ↦ -P.obj q.1 y') q.2.1 -
        (∑ i : ιh, q.2.2.1 i • fderiv ℝ (fun y' ↦ P.lowerEq i q.1 y') q.2.1) -
        (∑ j : A, q.2.2.2 j • fderiv ℝ (fun y' ↦ -P.lowerIneq j.1 q.1 y') q.2.1),
      fun i ↦ P.lowerEq i q.1 q.2.1, fun j ↦ -P.lowerIneq j.1 q.1 q.2.1)
  have hΦ_cd : ContDiffAt ℝ (k : ℕ∞ω) Φ (xStar, zStar) := by
    have hq : ContDiffAt ℝ (k : ℕ∞ω) (id : X × Z → X × Z) (xStar, zStar) := contDiffAt_id
    have hxy := hq.fst.prodMk hq.snd.fst
    have hμq := hq.snd.snd.fst; have hlamq := hq.snd.snd.snd
    refine (((((hf.neg.fderiv_slice hkle).comp (xStar, zStar) hxy).sub (ContDiffAt.sum fun i _ ↦
      (contDiffAt_pi.1 hμq i).smul (((hh i).fderiv_slice hkle).comp (xStar, zStar) hxy))).sub
      (ContDiffAt.sum fun (j : A) _ ↦ (contDiffAt_pi.1 hlamq j).smul
        (((hg j.1).neg.fderiv_slice hkle).comp (xStar, zStar) hxy))).prodMk
      ((contDiffAt_pi.2 fun i ↦ ((hh i).of_le hk_le).comp (xStar, zStar) hxy).prodMk
        (contDiffAt_pi.2 fun (j : A) ↦ ((hg j.1).neg.of_le hk_le).comp (xStar, zStar) hxy)))
  have hΦ_eq_act : (fun z : Z ↦ Φ (xStar, z)) = (P.lowerProgram xStar).activeKKTMap yStar := by
    funext z
    have ho : (P.lowerProgram xStar).obj = fun y' ↦ -P.obj xStar y' :=
      funext (P.lowerProgram_obj xStar)
    have he : ∀ i, (P.lowerProgram xStar).eqCon i = fun y' ↦ P.lowerEq i xStar y' :=
      fun i ↦ funext (P.lowerProgram_eqCon xStar i)
    have hg' : ∀ j, (P.lowerProgram xStar).ineqCon j = fun y' ↦ -P.lowerIneq j xStar y' :=
      fun j ↦ funext (P.lowerProgram_ineqCon xStar j)
    simp only [Φ, Optimization.NonlinearProgram.activeKKTMap_apply, finsum_eq_sum_of_fintype,
      ho, he, hg']
    convert rfl
  have hΦ_zero : Φ (xStar, zStar) = 0 := by
    change (fun z : Z ↦ Φ (xStar, z)) zStar = 0; rw [hΦ_eq_act]
    exact (P.lowerProgram xStar).activeKKTMap_eq_zero_of_isKKTPoint hkkt_prog
  have hkn0 : (k : ℕ∞ω) ≠ 0 := by simp [show k ≠ 0 by omega]
  have hΦ_inv : (fderiv ℝ Φ (xStar, zStar) ∘L ContinuousLinearMap.inr ℝ X Z).IsInvertible := by
    have hcomp : HasFDerivAt (fun z : Z ↦ Φ (xStar, z))
        (fderiv ℝ Φ (xStar, zStar) ∘L ContinuousLinearMap.inr ℝ X Z) zStar :=
      (hΦ_cd.differentiableAt hkn0).hasFDerivAt.comp zStar (hasFDerivAt_prodMk_right xStar zStar)
    have hE := (P.lowerProgram xStar).hasFDerivAt_activeKKTMap_equiv
      ((hf2.comp yStar (contDiffAt_const.prodMk contDiffAt_id)).neg)
      (fun i ↦ (hh2 i).comp yStar (contDiffAt_const.prodMk contDiffAt_id))
      (fun j ↦ ((hg2 j).comp yStar (contDiffAt_const.prodMk contDiffAt_id)).neg)
      ((P.hasLowerLICQ_iff_lowerProgram xStar yStar).1 hlicq_star) hkkt_prog
      ((hkkt_star.hasLowerSSOSC_iff_lowerProgram hsc_star hf_d hh_d hg_d).1 hssosc_star)
    rw [← hΦ_eq_act] at hE; rw [hcomp.unique hE]; exact ContinuousLinearMap.isInvertible_equiv
  let ψ : X → Z := hΦ_cd.implicitFunction hkn0 hΦ_inv
  have hψ_self : ψ xStar = zStar := hΦ_cd.implicitFunction_apply_self hkn0 hΦ_inv
  have hψ_cd_star : ContDiffAt ℝ (k : ℕ∞ω) ψ xStar :=
    hΦ_cd.contDiffAt_implicitFunction hkn0 hΦ_inv
  have hψ_ev : ∀ᶠ x in 𝓝 xStar, Φ (x, ψ x) = 0 := by
    simpa [hΦ_zero] using hΦ_cd.eventually_apply_implicitFunction hkn0 hΦ_inv
  let y : X → Y := fun x ↦ (ψ x).1; let μ : X → ιh → ℝ := fun x ↦ (ψ x).2.1
  let lam : X → ιg → ℝ := fun x j ↦
    if hj : j ∈ (P.lowerProgram xStar).activeSet yStar then (ψ x).2.2 ⟨j, hj⟩ else 0
  have hy0 : y xStar = yStar := congr_arg Prod.fst hψ_self
  have hμ0 : μ xStar = μStar := congr_arg (fun z : Z ↦ z.2.1) hψ_self
  have hlam0 : lam xStar = lamStar := by
    ext j; dsimp only [lam]; split_ifs with hj
    · simpa [zStar] using congr_fun (congr_arg (fun z : Z ↦ z.2.2) hψ_self) ⟨j, hj⟩
    · exact (hkkt_prog.lam_eq_zero_of_not_mem_activeSet hj).symm
  have hcd_all : ∀ᶠ x in 𝓝 xStar, ContDiffAt ℝ (k : ℕ∞ω) y x ∧
      ContDiffAt ℝ (k : ℕ∞ω) μ x ∧ ContDiffAt ℝ (k : ℕ∞ω) lam x :=
    (hψ_cd_star.eventually (by simp)).mono fun x hx ↦
      ⟨contDiffAt_fst.comp x hx, contDiffAt_fst.comp x (contDiffAt_snd.comp x hx),
        contDiffAt_pi.2 fun j ↦ by
          by_cases hj : j ∈ (P.lowerProgram xStar).activeSet yStar
          · exact (contDiffAt_pi.1 (contDiffAt_snd.comp x (contDiffAt_snd.comp x hx))
              ⟨j, hj⟩).congr_of_eventuallyEq
                (Eventually.of_forall fun x' ↦ by simp only [lam, hj, ↓reduceDIte]; rfl)
          · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
              (Eventually.of_forall fun x' ↦ by simp only [lam, hj, ↓reduceDIte])⟩
  have hy_cont : ContinuousAt y xStar := hψ_cd_star.continuousAt.fst
  have hμ_cont : ContinuousAt μ xStar := hψ_cd_star.continuousAt.snd.fst
  have hlam_cont : ContinuousAt lam xStar := hcd_all.self_of_nhds.2.2.continuousAt
  have hxy_cont : ContinuousAt (fun x ↦ (x, y x)) xStar := continuousAt_id.prodMk hy_cont
  have hxy_diff := (eventually_contDiffAt_lower_graph P (hy0.symm ▸ hf2)
    (fun i ↦ hy0.symm ▸ hh2 i) (fun j ↦ hy0.symm ▸ hg2 j) hy_cont).mono fun _ hx ↦
      lower_differentiableAt_y P hx.1 hx.2.1 hx.2.2
  have hact_ev : ∀ᶠ x in 𝓝 xStar,
      (∀ j ∈ P.lowerActive xStar yStar, P.lowerIneq j x (y x) = 0 ∧ 0 < lam x j) ∧
      (∀ j, j ∉ P.lowerActive xStar yStar → P.lowerIneq j x (y x) < 0 ∧ lam x j = 0) := by
    have hpos_ev : ∀ᶠ x in 𝓝 xStar, ∀ j ∈ P.lowerActive xStar yStar, 0 < lam x j :=
      Filter.eventually_all.2 fun j ↦ by
        by_cases hj : j ∈ P.lowerActive xStar yStar
        · have hpos : 0 < lamStar j := by linarith [(P.mem_lowerActive_iff).1 hj, hsc_star j]
          exact ((tendsto_pi_nhds.1 hlam_cont.tendsto j).eventually
            (Ioi_mem_nhds (hlam0 ▸ hpos))).mono fun _ hx _ ↦ hx
        · exact Eventually.of_forall fun _ hm ↦ absurd hm hj
    have hneg_ev : ∀ᶠ x in 𝓝 xStar,
        ∀ j, j ∉ P.lowerActive xStar yStar → P.lowerIneq j x (y x) < 0 :=
      Filter.eventually_all.2 fun j ↦ by
        by_cases hj : j ∈ P.lowerActive xStar yStar
        · exact Eventually.of_forall fun _ hm ↦ absurd hj hm
        · have hlt := lt_of_le_of_ne (hkkt_star.1.2 j) ((P.mem_lowerActive_iff).not.1 hj)
          have hcg : ContinuousAt (fun x ↦ P.lowerIneq j x (y x)) xStar :=
            (hg2 j).continuousAt.comp_of_eq hxy_cont (by simp [hy0])
          exact (hcg.tendsto.eventually (Iio_mem_nhds (hy0 ▸ hlt))).mono fun _ hx _ ↦ hx
    filter_upwards [hψ_ev, hpos_ev, hneg_ev] with x hΦx hpos hneg
    refine ⟨fun j hj ↦ ⟨neg_eq_zero.1 (congr_fun (congr_arg (fun w : W ↦ w.2.2) hΦx)
      ⟨j, by simpa using hj⟩), hpos j hj⟩, fun j hj ↦ ⟨hneg j hj, by
      simp only [lam, show ¬ j ∈ (P.lowerProgram xStar).activeSet yStar by
        simpa using hj, ↓reduceDIte]⟩⟩
  have hkkt_sc_ev : ∀ᶠ x in 𝓝 xStar, P.HasLowerKKT x (y x) (μ x) (lam x) ∧
      P.HasLowerStrictCompl x (y x) (lam x) ∧
      P.lowerActive x (y x) = P.lowerActive xStar yStar := by
    filter_upwards [hψ_ev, hact_ev, hxy_diff] with x hΦx hact ⟨hfd, hhd, hgd⟩
    have hstat : fderiv ℝ (fun y' ↦ P.lagrangian x y' (μ x) (lam x)) (y x) = 0 := by
      have h1 := congr_arg Prod.fst hΦx; dsimp only [Φ, Prod.fst_zero] at h1
      let Afin := Finset.univ.filter fun j ↦ j ∈ (P.lowerProgram xStar).activeSet yStar
      let eA : A ≃ Afin := Equiv.subtypeEquiv (Equiv.refl ιg) fun j ↦ by simp [Afin]
      have h0 : ∀ j, j ∉ Afin → lam x j • fderiv ℝ (P.lowerIneq j x) (y x) = 0 := fun j hj ↦ by
        rw [(hact.2 j (by simpa [Afin] using hj)).2, zero_smul]
      have hsum_lam :
          (∑ j : A, (ψ x).2.2 j • fderiv ℝ (fun y' ↦ -P.lowerIneq j.1 x y') (y x)) =
          -(∑ j : ιg, lam x j • fderiv ℝ (P.lowerIneq j x) (y x)) := by
        rw [← sum_finset_eq_univ Afin _ h0, ← Finset.sum_neg_distrib]
        exact Fintype.sum_equiv eA _ _ fun j ↦ by
          have hj : (eA j).1 ∈ (P.lowerProgram xStar).activeSet yStar := j.2
          have hl : lam x (eA j).1 = (ψ x).2.2 j := by
            dsimp only [lam]; rw [dite_eq_left_of_eq_true (eq_true hj)]; rfl
          rw [hl, fderiv_fun_neg, smul_neg]
          rfl
      rw [fderiv_fun_neg, hsum_lam, sub_neg_eq_add] at h1
      rw [fderiv_y_lagrangian P x (y x) (μ x) (lam x) hfd hhd hgd]
      ext v; have hv := congr_arg (fun L : StrongDual ℝ Y ↦ L v) h1
      simp only [add_apply, sub_apply, neg_apply, zero_apply] at hv ⊢; linarith
    refine ⟨⟨⟨fun i ↦ congr_fun (congr_arg (fun w : W ↦ w.2.1) hΦx) i, fun j ↦ by
        by_cases hj : j ∈ P.lowerActive xStar yStar
        · exact (hact.1 j hj).1.le
        · exact (hact.2 j hj).1.le⟩,
      fun j ↦ by
        by_cases hj : j ∈ P.lowerActive xStar yStar
        · exact (hact.1 j hj).2.le
        · rw [(hact.2 j hj).2],
      fun j ↦ by
        by_cases hj : j ∈ P.lowerActive xStar yStar
        · rw [(hact.1 j hj).1, mul_zero]
        · rw [(hact.2 j hj).2, zero_mul],
      hstat⟩, fun j ↦ by
        by_cases hj : j ∈ P.lowerActive xStar yStar
        · linarith [(hact.1 j hj).1, (hact.1 j hj).2]
        · linarith [(hact.2 j hj).1, (hact.2 j hj).2],
      by ext j; simp only [P.mem_lowerActive_iff]
         exact ⟨fun h0 ↦ by by_contra hj; linarith [(hact.2 j hj).1], fun hj ↦ (hact.1 j hj).1⟩⟩
  have hlicq_ev : ∀ᶠ x in 𝓝 xStar, P.HasLowerLICQ x (y x) := by
    let ΦL : X → (ιh ⊕ A) → StrongDual ℝ Y := fun x ↦ Sum.elim
      (fun i : ιh ↦ fderiv ℝ (P.lowerEq i x) (y x))
      (fun j : A ↦ fderiv ℝ (P.lowerIneq j.1 x) (y x))
    have hΦL_cont : ContinuousAt ΦL xStar := continuousAt_pi.2 fun p ↦ match p with
      | .inl i => ((hh2 i).fderiv_slice (m := 1) le_rfl).continuousAt.comp_of_eq hxy_cont
          (by simp [hy0])
      | .inr j => ((hg2 j.1).fderiv_slice (m := 1) le_rfl).continuousAt.comp_of_eq hxy_cont
          (by simp [hy0])
    have hΦL_star : LinearIndependent ℝ (ΦL xStar) := by
      let e : (ιh ⊕ {j : ιg // j ∈ P.lowerActive xStar yStar}) ≃ (ιh ⊕ A) :=
        Equiv.sumCongr (Equiv.refl ιh) (Equiv.subtypeEquiv (Equiv.refl ιg) fun _ ↦ by simp)
      have hv_eq : Sum.elim (fun i : ιh ↦ fderiv ℝ (P.lowerEq i xStar) yStar)
          (fun j : {j : ιg // j ∈ P.lowerActive xStar yStar} ↦
            fderiv ℝ (P.lowerIneq j.1 xStar) yStar) = ΦL xStar ∘ e := by
        ext p v; rcases p with i | j <;> [simp [e, ΦL, hy0];
          exact congr_arg (fun w : Y ↦ fderiv ℝ (P.lowerIneq j.1 xStar) w v) hy0.symm]
      rw [P.hasLowerLICQ_iff, hv_eq] at hlicq_star
      exact (linearIndependent_equiv' e rfl).1 hlicq_star
    filter_upwards [hkkt_sc_ev, hΦL_cont.eventually hΦL_star.eventually] with x ⟨_, _, hact_eq⟩ hl
    let e : (ιh ⊕ {j : ιg // j ∈ P.lowerActive x (y x)}) ≃ (ιh ⊕ A) :=
      Equiv.sumCongr (Equiv.refl ιh) (Equiv.subtypeEquiv (Equiv.refl ιg) fun _ ↦ by
        simp [hact_eq])
    have hv_eq : Sum.elim (fun i : ιh ↦ fderiv ℝ (P.lowerEq i x) (y x))
        (fun j : {j : ιg // j ∈ P.lowerActive x (y x)} ↦ fderiv ℝ (P.lowerIneq j.1 x) (y x)) =
        ΦL x ∘ e := by ext p; cases p <;> rfl
    rw [P.hasLowerLICQ_iff, hv_eq]; exact (linearIndependent_equiv' e rfl).2 hl
  have hssosc_ev := eventually_lowerSSOSC_of_trajectory P hf2 hh2 hg2 hsc_star hssosc_star
    hy0 hμ0 hlam0 hy_cont hμ_cont hlam_cont hkkt_sc_ev
  have hball_ev : ∀ᶠ x in 𝓝 xStar, y x ∈ Metric.closedBall yStar (1 : ℝ) ∧
      μ x ∈ Metric.closedBall μStar (1 : ℝ) ∧ lam x ∈ Metric.closedBall lamStar (1 : ℝ) :=
    ((hy_cont.tendsto.eventually (Metric.ball_mem_nhds _ zero_lt_one)).mono fun _ hx ↦
      Metric.ball_subset_closedBall (hy0 ▸ hx)).and
      (((hμ_cont.tendsto.eventually (Metric.ball_mem_nhds _ zero_lt_one)).mono fun _ hx ↦
        Metric.ball_subset_closedBall (hμ0 ▸ hx)).and
        ((hlam_cont.tendsto.eventually (Metric.ball_mem_nhds _ zero_lt_one)).mono fun _ hx ↦
          Metric.ball_subset_closedBall (hlam0 ▸ hx)))
  obtain ⟨r, hr, hrball⟩ := Metric.eventually_nhds_iff.1
    (hcd_all.and (hball_ev.and (hkkt_sc_ev.and (hlicq_ev.and (hssosc_ev.and hact_ev)))))
  refine ⟨r / 2, half_pos hr, 1, zero_lt_one, y, μ, lam, hy0, hμ0, hlam0,
    fun x hx ↦ (hrball (lt_of_le_of_lt (Metric.mem_closedBall.1 hx) (half_lt_self hr))).1,
    fun x hx ↦ (hrball (lt_of_le_of_lt (Metric.mem_closedBall.1 hx) (half_lt_self hr))).2.1,
    fun x hx ↦ ?_,
    fun x hx ↦ (hrball (lt_of_le_of_lt (Metric.mem_closedBall.1 hx) (half_lt_self hr))).2.2.2.2.2⟩
  have hi := (hrball (lt_of_le_of_lt (Metric.mem_closedBall.1 hx) (half_lt_self hr))).2.2
  exact ⟨hi.1.1, hi.2.1, hi.1.2.1, hi.2.2.1⟩

/-- **Implicit lower-level JUC trajectory**: under `$C^2$` regularity at
`(xStar, yStar)` and `HasLowerJUC`, there exists a local `$C^1$` trajectory `(y, μ, lam)` solving
`HasLowerJUC` with active-set persistence. -/
theorem exists_lowerJUC_trajectory {X Y ιH ιG ιh ιg : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] [Fintype ιh] [Fintype ιg] (P : ConstrainedMinimax X Y ιH ιG ιh ιg)
    {xStar : X} {yStar : Y} {μStar : ιh → ℝ} {lamStar : ιg → ℝ}
    (hf : ContDiffAt ℝ 2 (fun p : X × Y ↦ P.obj p.1 p.2) (xStar, yStar))
    (hh : ∀ i : ιh, ContDiffAt ℝ 2 (fun p : X × Y ↦ P.lowerEq i p.1 p.2) (xStar, yStar))
    (hg : ∀ j : ιg, ContDiffAt ℝ 2 (fun p : X × Y ↦ P.lowerIneq j p.1 p.2) (xStar, yStar))
    (hjuc : P.HasLowerJUC xStar yStar μStar lamStar) :
    ∃ δ₀ > (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∃ y : X → Y, ∃ μ : X → ιh → ℝ, ∃ lam : X → ιg → ℝ,
      y xStar = yStar ∧ μ xStar = μStar ∧ lam xStar = lamStar ∧
      (∀ x ∈ Metric.closedBall xStar δ₀,
        ContDiffAt ℝ 1 y x ∧ ContDiffAt ℝ 1 μ x ∧ ContDiffAt ℝ 1 lam x) ∧
      (∀ x ∈ Metric.closedBall xStar δ₀, y x ∈ Metric.closedBall yStar ε₀ ∧
        μ x ∈ Metric.closedBall μStar ε₀ ∧ lam x ∈ Metric.closedBall lamStar ε₀) ∧
      (∀ x ∈ Metric.closedBall xStar δ₀, P.HasLowerJUC x (y x) (μ x) (lam x)) ∧
      (∀ x ∈ Metric.closedBall xStar δ₀,
        (∀ j ∈ P.lowerActive xStar yStar, P.lowerIneq j x (y x) = 0 ∧ 0 < lam x j) ∧
        (∀ j, j ∉ P.lowerActive xStar yStar → P.lowerIneq j x (y x) < 0 ∧ lam x j = 0)) := by
  simpa using exists_lowerJUC_trajectory_aux P xStar yStar μStar lamStar 1 le_rfl hf hh hg hjuc

/-- **`$C^2$` implicit lower-level JUC trajectory** (`\label{lem:imp}` under `$C^3$` data): under
`$C^3$` regularity at `(xStar, yStar)` and `HasLowerJUC`, `(y, μ, lam)` is `$C^2$` on
`Metric.closedBall xStar δ₀`. -/
theorem exists_lowerJUC_trajectory_contDiffTwo {X Y ιH ιG ιh ιg : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] [Fintype ιh] [Fintype ιg] (P : ConstrainedMinimax X Y ιH ιG ιh ιg)
    {xStar : X} {yStar : Y} {μStar : ιh → ℝ} {lamStar : ιg → ℝ}
    (hf : ContDiffAt ℝ 3 (fun p : X × Y ↦ P.obj p.1 p.2) (xStar, yStar))
    (hh : ∀ i : ιh, ContDiffAt ℝ 3 (fun p : X × Y ↦ P.lowerEq i p.1 p.2) (xStar, yStar))
    (hg : ∀ j : ιg, ContDiffAt ℝ 3 (fun p : X × Y ↦ P.lowerIneq j p.1 p.2) (xStar, yStar))
    (hjuc : P.HasLowerJUC xStar yStar μStar lamStar) :
    ∃ δ₀ > (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∃ y : X → Y, ∃ μ : X → ιh → ℝ, ∃ lam : X → ιg → ℝ,
      y xStar = yStar ∧ μ xStar = μStar ∧ lam xStar = lamStar ∧
      (∀ x ∈ Metric.closedBall xStar δ₀,
        ContDiffAt ℝ 2 y x ∧ ContDiffAt ℝ 2 μ x ∧ ContDiffAt ℝ 2 lam x) ∧
      (∀ x ∈ Metric.closedBall xStar δ₀, y x ∈ Metric.closedBall yStar ε₀ ∧
        μ x ∈ Metric.closedBall μStar ε₀ ∧ lam x ∈ Metric.closedBall lamStar ε₀) ∧
      (∀ x ∈ Metric.closedBall xStar δ₀, P.HasLowerJUC x (y x) (μ x) (lam x)) ∧
      (∀ x ∈ Metric.closedBall xStar δ₀,
        (∀ j ∈ P.lowerActive xStar yStar, P.lowerIneq j x (y x) = 0 ∧ 0 < lam x j) ∧
        (∀ j, j ∉ P.lowerActive xStar yStar → P.lowerIneq j x (y x) < 0 ∧ lam x j = 0)) := by
  simpa using
    exists_lowerJUC_trajectory_aux P xStar yStar μStar lamStar 2 (by norm_num) hf hh hg hjuc

end ImplicitTrajectory

end Papers.arxiv_2111_05680
