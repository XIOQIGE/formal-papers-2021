/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Grafke, Sebastian Scholtes, Alfred
   Wagner, Maria G. Westdickenberg, "Numerics and analysis of Cahn--Hilliard critical points",
   arXiv:2104.03689, https://arxiv.org/abs/2104.03689. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_03689.Basic
public import Papers.arxiv_2104_03689.ExtremalTriples

import Papers.arxiv_2104_03689.OriginNonDegeneracy

/-!
# Domain-Variation Coefficient Bounds and Theorem `\label{convex5new}` Disproof

Formalizes the second-order Taylor remainder bounds and the `v2` domain-variation Laplacian
coefficient identities and positivity bounds (`GSWW_arxiv_v2.tex:1570–1586, 2011–2020`) from
Section 4.1 of Grafke, Scholtes, Wagner, and Westdickenberg (`arXiv:2104.03689v2`), together with
formal disproofs of the unadjusted joint hypotheses of Theorem `\label{convex5new}`
(`GSWW_arxiv_v2.tex:780–786`) both directly from local maximality
(`not_joint_convex5new_hypotheses`) and under Steiner symmetry in every dimension `d ≥ 1`
(`not_joint_convex5_hypotheses`).

## Main declarations

* `exists_second_order_remainder`, `second_order_taylor_bound`: exact second-order Lagrange
  remainder along segments and quadratic Taylor error bound.
* `v2_case_lt_one_laplacian_coeff_eq_and_pos`, `v2_case_eq_one_laplacian_coeff_pos`:
  decoupled `v2` domain-variation Laplacian algebraic identity and positivity bounds
  (`GSWW_arxiv_v2.tex:1570–1586, 2011–2020`) on an abstract nonlinearity `f : ℝ → ℝ`.
* `not_joint_convex5new_hypotheses`: direct disproof showing that the literal hypotheses of
  Theorem `\label{convex5new}` (`GSWW_arxiv_v2.tex:780–786`) — `SatisfiesCahnHilliardEL`,
  `IsLocalMax u 0`, `c_star < u 0`, and `HypothesisH2` (`f(c_*) ≥ 0`, `f' > 0` on
  `(c_*, u(0))`) — are jointly inconsistent (`False`) for every `d : ℕ`, `p > 0`, `φ > 0`.
* `not_joint_convex5_hypotheses`: Steiner-symmetric disproof in every `d ≥ 1`.
* Concrete non-vacuity witnesses and the `d = 2` disproof specialization are formalized in
  `Papers.arxiv_2104_03689.Witnesses`.

## Source correspondence

* `GSWW_arxiv_v2.tex` (`arXiv:2104.03689v2`):
  * `GSWW_arxiv_v2.tex:1570–1586`:
    `v2_case_lt_one_laplacian_coeff_eq_and_pos`.
  * `GSWW_arxiv_v2.tex:1882–2026`: `v2_case_eq_one_laplacian_coeff_pos`
    (`GSWW_arxiv_v2.tex:2011–2020`).
  * `GSWW_arxiv_v2.tex:780–786`: `not_joint_convex5new_hypotheses` and
    `not_joint_convex5_hypotheses` (refuting the unadjusted joint hypotheses; the convexity
    conclusion and its quasiconcavity corollary on `S_{c_*}` are deliberately omitted as
    downstream dependents).

## Formalization notes

Theorem `\label{convex5new}` (`GSWW_arxiv_v2.tex:780–786`) assumes Hypothesis `(H2)` (`f(c_*) ≥ 0`
and `f'(c) > 0` on `(c_*, u(0))`, giving `f(u(0)) > 0`) alongside `\label{eleq}` (`Δ u = f(u)`)
and a maximum of `u` at `0` (`Δ u(0) ≤ 0`), which together imply `False`
(`not_joint_convex5new_hypotheses`, and under Steiner symmetry `not_joint_convex5_hypotheses`).
Consequently, the superlevel-convexity conclusion of Theorem `\label{convex5new}` and its
quasiconcavity corollary are omitted; see `Papers/arxiv_2104_03689/README.md`.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace Laplacian Metric Set Topology
open scoped ContDiff RealInnerProductSpace

namespace Papers.arxiv_2104_03689

/-! ### Second-Order Taylor Remainder -/

/-- Exact second-order Lagrange remainder along a line segment: if `u` is `C²` on an open set `U`
containing the closed segment `[x₀, x₀ + h]`, then there exists `t₀ ∈ (0, 1)` such that
`u(x₀ + h) - u(x₀) - fderiv ℝ u x₀ h = (1 / 2) * fderiv ℝ (fderiv ℝ u) (x₀ + t₀ • h) h h`. -/
theorem exists_second_order_remainder {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hcd : ContDiffOn ℝ 2 u U)
    {x₀ h : EuclideanSpace ℝ (Fin d)}
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, x₀ + t • h ∈ U) :
    ∃ t₀ ∈ Ioo (0 : ℝ) 1,
      u (x₀ + h) - u x₀ - fderiv ℝ u x₀ h =
        (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ u) (x₀ + t₀ • h) h h := by
  let ψ : ℝ → ℝ := fun t ↦ u (x₀ + t • h)
  let ψ' : ℝ → ℝ := fun t ↦ fderiv ℝ u (x₀ + t • h) h
  let ψ'' : ℝ → ℝ := fun t ↦ fderiv ℝ (fderiv ℝ u) (x₀ + t • h) h h
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ x₀ + s • h) h t := fun t ↦ by
    have hd : HasDerivAt (fun s : ℝ ↦ x₀ + s • h) (0 + (1 : ℝ) • h) t :=
      (hasDerivAt_const t x₀).add ((hasDerivAt_id t).smul_const h)
    simpa using hd
  have hψ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt ψ (ψ' t) t := by
    intro t ht
    have hdiff : DifferentiableAt ℝ u (x₀ + t • h) :=
      (hcd.contDiffAt (hU.mem_nhds (hseg t ht))).differentiableAt (by norm_num)
    exact hdiff.hasFDerivAt.comp_hasDerivAt t (hline t)
  have hψ'_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt ψ' (ψ'' t) t := by
    intro t ht
    have hucd : ContDiffAt ℝ 2 u (x₀ + t • h) := hcd.contDiffAt (hU.mem_nhds (hseg t ht))
    have hfd1 : DifferentiableAt ℝ (fderiv ℝ u) (x₀ + t • h) :=
      (hucd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hcomp : HasFDerivAt (fun s : ℝ ↦ fderiv ℝ u (x₀ + s • h))
        ((fderiv ℝ (fderiv ℝ u) (x₀ + t • h)).comp
          (ContinuousLinearMap.toSpanSingleton ℝ h)) t :=
      hfd1.hasFDerivAt.comp t (hline t).hasFDerivAt
    have hclm := hcomp.clm_apply (hasFDerivAt_const h t)
    have hval := congrFun (congrArg DFunLike.coe hclm.fderiv) 1
    simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul] at hval
    have hd := hclm.differentiableAt.hasDerivAt
    rw [deriv, hval] at hd
    exact hd
  let F : ℝ → ℝ := fun t ↦ ψ 1 - ψ t - (1 - t) * ψ' t
  let F' : ℝ → ℝ := fun t ↦ -(1 - t) * ψ'' t
  let G : ℝ → ℝ := fun t ↦ (1 - t) ^ 2
  let G' : ℝ → ℝ := fun t ↦ -2 * (1 - t)
  have hF_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt F (F' t) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) * ψ' s)
        ((-1) * ψ' t + (1 - t) * ψ'' t) t :=
      ((hasDerivAt_id t).const_sub 1).mul (hψ'_deriv t ht)
    have h2 : HasDerivAt (fun s : ℝ ↦ ψ 1 - ψ s - (1 - s) * ψ' s)
        (0 - ψ' t - ((-1) * ψ' t + (1 - t) * ψ'' t)) t :=
      ((hasDerivAt_const t (ψ 1)).sub (hψ_deriv t ht)).sub h1
    refine h2.congr_deriv ?_
    dsimp only [F']
    ring
  have hG_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt G (G' t) t := by
    intro t _
    have h1 := ((hasDerivAt_id t).const_sub 1).pow 2
    refine h1.congr_deriv ?_
    dsimp only [G', id_eq]
    ring
  obtain ⟨t₀, ht₀, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope F F' zero_lt_one
    (fun t ht ↦ (hF_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hF_deriv t (Ioo_subset_Icc_self ht))
    G G'
    (fun t ht ↦ (hG_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hG_deriv t (Ioo_subset_Icc_self ht))
  have h1mt : 1 - t₀ ≠ 0 := sub_ne_zero.mpr ht₀.2.ne'
  have hF1 : F 1 = 0 := by simp [F]
  have hF0 : F 0 = u (x₀ + h) - u x₀ - fderiv ℝ u x₀ h := by
    simp [F, ψ, ψ']
  have hG1 : G 1 = 0 := by simp [G]
  have hG0 : G 0 = 1 := by simp [G]
  rw [hF1, hF0, hG1, hG0] at hratio
  dsimp only [F', G'] at hratio
  refine ⟨t₀, ht₀, ?_⟩
  have hcancel : (1 - t₀) * (u (x₀ + h) - u x₀ - fderiv ℝ u x₀ h) =
      (1 - t₀) * ((1 / 2 : ℝ) * ψ'' t₀) := by
    linear_combination -(1 / 2 : ℝ) * hratio
  exact mul_left_cancel₀ h1mt hcancel

/-- Quadratic error bound from `exists_second_order_remainder`: for any `ε > 0`, near `x₀` we have
`|u(x₀ + h) - u(x₀) - fderiv ℝ u x₀ h - (1/2) * D²u(x₀)(h, h)| ≤ ε * ‖h‖²`. -/
theorem second_order_taylor_bound {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hcd : ContDiffOn ℝ 2 u U)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ h : EuclideanSpace ℝ (Fin d), ‖h‖ < δ →
      x₀ + h ∈ U ∧
      |u (x₀ + h) - u x₀ - fderiv ℝ u x₀ h -
          (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ u) x₀ h h| ≤ ε * ‖h‖ ^ 2 := by
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  have hd2_cont : ContinuousAt (fderiv ℝ (fderiv ℝ u)) x₀ :=
    (((hcd.contDiffAt (hU.mem_nhds hx₀)).fderiv_right (m := 1) (by norm_num)).fderiv_right
      (m := 0) (by norm_num)).continuousAt
  obtain ⟨r₁, hr₁, hr₁_bound⟩ := Metric.eventually_nhds_iff.mp
    (Metric.tendsto_nhds.mp hd2_cont.tendsto (2 * ε) (by positivity))
  refine ⟨min r₀ r₁, lt_min hr₀ hr₁, fun h hh ↦ ?_⟩
  have hh_r₀ : ‖h‖ < r₀ := lt_of_lt_of_le hh (min_le_left _ _)
  have hh_r₁ : ‖h‖ < r₁ := lt_of_lt_of_le hh (min_le_right _ _)
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x₀ + t • h ∈ U := by
    intro t ht
    refine hr₀_sub ?_
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg h) ht.2) hh_r₀
  have hx₀h : x₀ + h ∈ U := by
    simpa using hseg 1 (right_mem_Icc.mpr zero_le_one)
  obtain ⟨t₀, ht₀, hrem⟩ := exists_second_order_remainder hU hcd hseg
  refine ⟨hx₀h, ?_⟩
  rw [hrem]
  have hdist : dist (x₀ + t₀ • h) x₀ < r₁ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht₀.1.le]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg h) ht₀.2.le) hh_r₁
  have hnorm_diff : ‖fderiv ℝ (fderiv ℝ u) (x₀ + t₀ • h) - fderiv ℝ (fderiv ℝ u) x₀‖ < 2 * ε := by
    simpa [dist_eq_norm] using hr₁_bound hdist
  have hbilin :
      |(1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ u) (x₀ + t₀ • h) h h -
        (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ u) x₀ h h| ≤
      (1 / 2 : ℝ) * (‖fderiv ℝ (fderiv ℝ u) (x₀ + t₀ • h) - fderiv ℝ (fderiv ℝ u) x₀‖ *
        ‖h‖ * ‖h‖) := by
    have hsub :
        (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ u) (x₀ + t₀ • h) h h -
        (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ u) x₀ h h =
        (1 / 2 : ℝ) * ((fderiv ℝ (fderiv ℝ u) (x₀ + t₀ • h) - fderiv ℝ (fderiv ℝ u) x₀) h h) := by
      simp [mul_sub]
    rw [hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), ← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      ((fderiv ℝ (fderiv ℝ u) (x₀ + t₀ • h) - fderiv ℝ (fderiv ℝ u) x₀).le_opNorm₂ h h)
      (by norm_num)
  have hmul : (1 / 2 : ℝ) * (‖fderiv ℝ (fderiv ℝ u) (x₀ + t₀ • h) - fderiv ℝ (fderiv ℝ u) x₀‖ *
      ‖h‖ * ‖h‖) ≤ ε * ‖h‖ ^ 2 := by
    have h1 : ‖fderiv ℝ (fderiv ℝ u) (x₀ + t₀ • h) - fderiv ℝ (fderiv ℝ u) x₀‖ * ‖h‖ * ‖h‖ ≤
        (2 * ε) * ‖h‖ * ‖h‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hnorm_diff.le (norm_nonneg h)) (norm_nonneg h)
    nlinarith [sq_nonneg ‖h‖]
  exact hbilin.trans hmul

/-! ### `v2` Domain-Variation Laplacian Lemmas and Theorem `\label{convex5new}` Disproofs -/

/-- **Domain-variation Laplacian coefficient identity and positivity**: When `0 < a`, `0 < b`,
and either `b < 1 < a` or `a < 1 < b`, the rational coefficient
`1 - b² ((a - b) / (a - 1)) + (b² / a²) ((1 - b) / (a - 1))` factors as
`(1 / a²) (1 - b)(a - b)(ab + a + b)`, and under `HypothesisH2` for `c_* < u(z₀) < u(y₀) ≤ u(0)`
the leading Laplacian combination
`f(u(y₀)) - f(u(z₀)) + (1 / a²) f(u(z₀)) (1 - b)(a - b)(ab + a + b)` is strictly positive. See
`Papers/arxiv_2104_03689/README.md`. -/
theorem v2_case_lt_one_laplacian_coeff_eq_and_pos {d : ℕ} {p c_star a b : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {f : ℝ → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hsign : (b < 1 ∧ 1 < a) ∨ (1 < b ∧ a < 1))
    (hH2 : HypothesisH2 p u f c_star) {y₀ z₀ : EuclideanSpace ℝ (Fin d)}
    (hz : c_star < u z₀) (hzy : u z₀ < u y₀) (hy0 : u y₀ ≤ u 0) :
    1 - b ^ 2 * ((a - b) / (a - 1)) + (b ^ 2 / a ^ 2) * ((1 - b) / (a - 1)) =
      (1 / a ^ 2) * (1 - b) * (a - b) * (a * b + a + b) ∧
    0 < f (u y₀) - f (u z₀) +
      (1 / a ^ 2) * f (u z₀) * (1 - b) * (a - b) * (a * b + a + b) := by
  have ha1_ne : a - 1 ≠ 0 := by
    rcases hsign with ⟨_, ha1⟩ | ⟨_, ha1⟩ <;> linarith
  have heq : 1 - b ^ 2 * ((a - b) / (a - 1)) + (b ^ 2 / a ^ 2) * ((1 - b) / (a - 1)) =
      (1 / a ^ 2) * (1 - b) * (a - b) * (a * b + a + b) := by
    field_simp [ha.ne', ha1_ne]
    ring
  have hfz_pos : 0 < f (u z₀) := hypothesisH2_pos_of_mem_Ioc hH2 ⟨hz, hzy.le.trans hy0⟩
  have hfy_gt_fz : f (u z₀) < f (u y₀) :=
    hypothesisH2_strictMonoOn hH2 ⟨hz.le, hzy.le.trans hy0⟩ ⟨(hz.trans hzy).le, hy0⟩ hzy
  have hprod_pos : 0 < (1 - b) * (a - b) := by
    rcases hsign with ⟨hb1, ha1⟩ | ⟨hb1, ha1⟩
    · exact mul_pos (by linarith) (by linarith)
    · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  have hterm_pos : 0 < (1 / a ^ 2) * f (u z₀) * (1 - b) * (a - b) * (a * b + a + b) := by
    rw [show (1 / a ^ 2) * f (u z₀) * (1 - b) * (a - b) * (a * b + a + b) =
      ((1 / a ^ 2) * f (u z₀)) * ((1 - b) * (a - b)) * (a * b + a + b) by ring]
    exact mul_pos (mul_pos (mul_pos (by positivity) hfz_pos) hprod_pos) (by positivity)
  exact ⟨heq, by linarith⟩

/-- **Domain-variation Laplacian positivity in the endpoint scaling case**: For `0 < b` with
`b ≠ 1` and `c_* < u(z₀) < u(y₀) ≤ u(0)`, since `2 b³ - 3 b² + 1 = (b - 1)² (2 b + 1) > 0`,
`HypothesisH2` implies `(2 b³ - 3 b² + 1) f(u(z₀)) + (f(u(y₀)) - f(u(z₀))) > 0`. See
`Papers/arxiv_2104_03689/README.md`. -/
theorem v2_case_eq_one_laplacian_coeff_pos {d : ℕ} {p c_star b : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {f : ℝ → ℝ}
    (hb : 0 < b) (hb1 : b ≠ 1) (hH2 : HypothesisH2 p u f c_star)
    {y₀ z₀ : EuclideanSpace ℝ (Fin d)}
    (hz : c_star < u z₀) (hzy : u z₀ < u y₀) (hy0 : u y₀ ≤ u 0) :
    0 < (2 * b ^ 3 - 3 * b ^ 2 + 1) * f (u z₀) + (f (u y₀) - f (u z₀)) := by
  have hfz_pos : 0 < f (u z₀) := hypothesisH2_pos_of_mem_Ioc hH2 ⟨hz, hzy.le.trans hy0⟩
  have hfy_gt_fz : f (u z₀) < f (u y₀) :=
    hypothesisH2_strictMonoOn hH2 ⟨hz.le, hzy.le.trans hy0⟩ ⟨(hz.trans hzy).le, hy0⟩ hzy
  have hpoly_pos : 0 < 2 * b ^ 3 - 3 * b ^ 2 + 1 := by
    rw [show 2 * b ^ 3 - 3 * b ^ 2 + 1 = (b - 1) ^ 2 * (2 * b + 1) by ring]
    exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hb1)) (by positivity)
  have hterm_pos : 0 < (2 * b ^ 3 - 3 * b ^ 2 + 1) * f (u z₀) := mul_pos hpoly_pos hfz_pos
  linarith

/-- **Direct inconsistency of the unadjusted superlevel-convexity hypotheses**: For any dimension
`d : ℕ`, `p > 0`, and `φ > 0`, no `C²` solution `u` of `Δ u = f(u)` with a local maximum at `0`
and `c_* < u(0)` can simultaneously satisfy `HypothesisH2` (`f(c_*) ≥ 0` and `f'(c) > 0` for
`c ∈ (c_*, u(0))`), because local maximality implies `Δ u(0) ≤ 0` while `HypothesisH2` yields
`Δ u(0) = f(u(0)) > 0`. Neither `IsSteinerSymmetricAtOrigin` nor `1 ≤ d` is required. See
`Papers/arxiv_2104_03689/README.md`. -/
theorem not_joint_convex5new_hypotheses {d : ℕ} {p φ lamPhi lamOmega c_star : ℝ}
    (hp : 0 < p) (hφ : 0 < φ) {G χ : ℝ → ℝ} (_hG : ContDiff ℝ ∞ G) (_hχ : ContDiff ℝ ∞ χ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hcd : ContDiffOn ℝ 2 u (fundamentalCube d p))
    (hmax : IsLocalMax u 0) (hc_lt : c_star < u 0)
    (hel : SatisfiesCahnHilliardEL p φ lamPhi lamOmega G χ u)
    (hH2 : HypothesisH2 p u (elNonlinearity φ lamPhi lamOmega G χ) c_star) :
    False := by
  have hopen := isOpen_fundamentalCube d p
  have h0mem := zero_mem_fundamentalCube (d := d) hp
  have hlap_pos : 0 < Δ u 0 := by
    rw [(satisfiesCahnHilliardEL_iff_laplacian_eq hφ.ne').mp hel 0 h0mem]
    exact hypothesisH2_pos_of_mem_Ioc hH2 ⟨hc_lt, le_rfl⟩
  let orthB := EuclideanSpace.basisFun (Fin d) ℝ
  have hhess_nonpos : ∀ j : Fin d, fderiv ℝ (fderiv ℝ u) 0 (orthB j) (orthB j) ≤ 0 := by
    intro j
    by_contra hpos
    push Not at hpos
    set c₂ : ℝ := fderiv ℝ (fderiv ℝ u) 0 (orthB j) (orthB j)
    obtain ⟨r₁, hr₁, hball_max⟩ := Metric.eventually_nhds_iff.mp hmax
    obtain ⟨δ, hδ, htay⟩ := second_order_taylor_bound hopen hcd h0mem (by positivity : 0 < c₂ / 4)
    let t : ℝ := min (r₁ / 2) (δ / 2)
    have ht_pos : 0 < t := lt_min (half_pos hr₁) (half_pos hδ)
    have ht_lt_r₁ : t < r₁ := (min_le_left _ _).trans_lt (half_lt_self hr₁)
    have ht_lt_δ : t < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
    have hbj_norm : ‖orthB j‖ = 1 := orthB.norm_eq_one j
    have hpos_norm : ‖t • orthB j‖ = t := by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le, hbj_norm, mul_one]
    have hneg_norm : ‖(-t) • orthB j‖ = t := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos, hbj_norm, mul_one]
    obtain ⟨_, h1⟩ := htay (t • orthB j) (by rwa [hpos_norm])
    obtain ⟨_, h2⟩ := htay ((-t) • orthB j) (by rwa [hneg_norm])
    have hu1 : u (t • orthB j) ≤ u 0 := hball_max (by rwa [dist_zero_right, hpos_norm])
    have hu2 : u ((-t) • orthB j) ≤ u 0 := hball_max (by rwa [dist_zero_right, hneg_norm])
    simp only [zero_add, map_smul, smul_apply, smul_eq_mul, hpos_norm, hneg_norm,
      neg_mul, mul_neg, neg_neg] at h1 h2
    have hb1 := (abs_le.mp h1).1
    have hb2 := (abs_le.mp h2).1
    have hquad : 0 < (1 / 2 : ℝ) * c₂ * t ^ 2 := by positivity
    change -(c₂ / 4 * t ^ 2) ≤ u (t • orthB j) - u 0 - t * fderiv ℝ u 0 (orthB j) -
      (1 / 2 : ℝ) * (t * (t * c₂)) at hb1
    change -(c₂ / 4 * t ^ 2) ≤ u ((-t) • orthB j) - u 0 - -(t * fderiv ℝ u 0 (orthB j)) -
      (1 / 2 : ℝ) * (t * (t * c₂)) at hb2
    have hsq : t * (t * c₂) = c₂ * t ^ 2 := by ring
    linarith
  have hlap_nonpos : Δ u 0 ≤ 0 := by
    rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis u orthB) 0]
    refine Finset.sum_nonpos fun j _ ↦ ?_
    rw [iteratedFDeriv_two_apply]
    exact hhess_nonpos j
  linarith

/-- **Inconsistency of the unadjusted joint hypotheses in `d ≥ 1`**: For any dimension `d ≥ 1`,
no Steiner-symmetric solution `u` of `Δ u = f(u)` with unique maximum at `0` can simultaneously
satisfy `HypothesisH1` (`c_* < u(0)`) and `HypothesisH2` (`f(c_*) ≥ 0` and `f'(c) > 0` for
`c ∈ (c_*, u(0))`), because strict concavity at the origin yields `Δ u(0) < 0` whereas
`Δ u(x) = f(u(x)) > 0` for `x ≠ 0` close to `0`. See `Papers/arxiv_2104_03689/README.md`. -/
theorem not_joint_convex5_hypotheses {d : ℕ} (hd : 1 ≤ d) {p φ lamPhi lamOmega c_star : ℝ}
    (hp : 0 < p) (hφ : 0 < φ) {G χ : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (hχ : ContDiff ℝ ∞ χ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsSteinerSymmetricAtOrigin p u)
    (hel : SatisfiesCahnHilliardEL p φ lamPhi lamOmega G χ u)
    (hH1 : HypothesisH1 p u c_star)
    (hH2 : HypothesisH2 p u (elNonlinearity φ lamPhi lamOmega G χ) c_star) :
    False := by
  have hlap0_neg : Δ u 0 < 0 := by
    let orthB := EuclideanSpace.basisFun (Fin d) ℝ
    rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis u orthB) 0]
    obtain ⟨i₀⟩ : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    calc ∑ j : Fin d, iteratedFDeriv ℝ 2 u 0 ![orthB j, orthB j]
        < ∑ _j : Fin d, (0 : ℝ) := by
          refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
          · rw [iteratedFDeriv_two_apply]
            have hnorm : ‖orthB j‖ = 1 := orthB.norm_eq_one j
            exact (second_directional_deriv_neg_at_zero hp hφ hG hχ hu hel hnorm).le
          · rw [iteratedFDeriv_two_apply]
            have hnorm : ‖orthB i₀‖ = 1 := orthB.norm_eq_one i₀
            exact second_directional_deriv_neg_at_zero hp hφ hG hχ hu hel hnorm
      _ = 0 := by simp
  have hopen := isOpen_fundamentalCube d p
  have h0mem := zero_mem_fundamentalCube (d := d) hp
  have hlap_cont : ContinuousAt (Δ u) 0 :=
    ((hu.1.of_le (by simp)).continuousOn_laplacian hopen).continuousAt (hopen.mem_nhds h0mem)
  have hev_neg : ∀ᶠ x in 𝓝 (0 : EuclideanSpace ℝ (Fin d)), Δ u x < 0 :=
    hlap_cont.tendsto.eventually (Iio_mem_nhds hlap0_neg)
  have hev_in : ∀ᶠ x in 𝓝 (0 : EuclideanSpace ℝ (Fin d)), c_star < u x :=
    (hu.1.continuousOn.continuousAt (hopen.mem_nhds h0mem)).tendsto.eventually
      (Ioi_mem_nhds hH1.1)
  have hev_cube : ∀ᶠ x in 𝓝 (0 : EuclideanSpace ℝ (Fin d)), x ∈ fundamentalCube d p :=
    hopen.mem_nhds h0mem
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hev_neg.and (hev_in.and hev_cube))
  let x₁ : EuclideanSpace ℝ (Fin d) := (δ / 2) • EuclideanSpace.single ⟨0, by omega⟩ 1
  have hx₁_dist : dist x₁ 0 < δ := by
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      PiLp.norm_single, norm_one, mul_one]
    linarith
  have hx₁_ne : x₁ ≠ 0 := by
    refine smul_ne_zero (by positivity) fun h ↦ ?_
    have h0 := congrFun (congrArg WithLp.ofLp h) ⟨0, by omega⟩
    simp at h0
  obtain ⟨hx₁_lap, hx₁_gt, hx₁_cube⟩ := hball hx₁_dist
  have hx₁_lt : u x₁ < u 0 := hu.2.2.1 x₁ hx₁_cube hx₁_ne
  have hf_pos : 0 < elNonlinearity φ lamPhi lamOmega G χ (u x₁) :=
    hypothesisH2_pos_of_mem_Ioc hH2 ⟨hx₁_gt, hx₁_lt.le⟩
  have h_el_x₁ : Δ u x₁ = elNonlinearity φ lamPhi lamOmega G χ (u x₁) :=
    (satisfiesCahnHilliardEL_iff_laplacian_eq hφ.ne').mp hel x₁ hx₁_cube
  linarith

end Papers.arxiv_2104_03689
