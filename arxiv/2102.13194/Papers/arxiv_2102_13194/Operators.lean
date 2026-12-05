/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinz H. Bauschke, Shambhavi Singh, Xianfu
   Wang, "Finding best approximation pairs for two intersections of closed convex sets",
   arXiv:2102.13194, https://arxiv.org/abs/2102.13194. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_13194.Problem

public import Mathlib.Analysis.Convex.Strong

/-!
# Proximity, Subdifferential, and Argmax Operators

This module formalizes Section 4 (`\label{sec:proxes}`) and the distance-subgradient formula
Equation `(3.23)` (`\label{e:210126a}`) of Bauschke, Singh, and Wang, *Finding best
approximation pairs for two intersections of closed convex sets* (`arXiv:2102.13194`).

## Main declarations

* `Papers.«arxiv-2102.13194».unitBall`, `Papers.«arxiv-2102.13194».genSign`, and
  `Papers.«arxiv-2102.13194».genSignSet`: the closed unit ball $\mathbb{B}$ and generalized
  single- and set-valued signum operators $\mathrm{sign}$ and $\mathrm{Sign}$ with
  $\mathrm{sign}(x) \in \mathrm{Sign}(x) = \partial \|\cdot\|(x)$.
* `Papers.«arxiv-2102.13194».smul_genSign_sub_convexProj_mem_subdifferential`: subgradient formula
  $L\,\mathrm{sign}(z - P_C(z)) \in \partial (L\,d_C)(z)$ for a nonempty closed convex set $C$.
* `Papers.«arxiv-2102.13194».quadDiffObj`, `Papers.«arxiv-2102.13194».quadDiffProx`,
  `Papers.«arxiv-2102.13194».quadDiffGrad`, `Papers.«arxiv-2102.13194».proximalMap_quadDiffObj`,
  `Papers.«arxiv-2102.13194».hasGradientAt_quadDiffObj`, and
  `Papers.«arxiv-2102.13194».lipschitzWith_quadDiffGrad`: closed-form proximal operator and
  Lipschitz gradient of $h(x, y) = \frac{\alpha}{2} \|x - y\|^2$ (Proposition 4.1).
* `Papers.«arxiv-2102.13194».normDiffObj`, `Papers.«arxiv-2102.13194».normDiffSubgrad`,
  `Papers.«arxiv-2102.13194».normDiffProx`, `Papers.«arxiv-2102.13194».lipschitzWith_normDiffObj`,
  `Papers.«arxiv-2102.13194».subdifferential_normDiffObj_eq`, and
  `Papers.«arxiv-2102.13194».proximalMap_normDiffObj`: Lipschitz constant, subdifferential, and
  closed-form proximal operator of $h(x, y) = \alpha \|x - y\|$ (Proposition 4.2).
* `Papers.«arxiv-2102.13194».perturbedQuadObj`, `Papers.«arxiv-2102.13194».perturbedQuadMax`,
  `Papers.«arxiv-2102.13194».strongConvexOn_perturbedQuadObj`, and
  `Papers.«arxiv-2102.13194».isMaxOn_perturbedQuadObj_iff`: strong convexity of
  $f_0(x, y) = \frac{\alpha}{2} \|x - y\|^2 + \frac{\varepsilon}{2} (\|x\|^2 + \|y\|^2)$ and
  closed-form unique maximizer of $\langle (u, v), (x, y) \rangle - f_0(x, y)$ (Proposition 4.3).

## Source correspondence

Read against `arxiv_final.tex` (`arXiv:2102.13194`):

* Section 3.5 (`\label{e:210126a}`, lines 1178–1182):
  `smul_genSign_sub_convexProj_mem_subdifferential`.
* Section 4.1 (`\label{e:sS}`, Proposition 4.1, Proposition 4.2 / `\label{p:prox1}`,
  `\label{e:210126b}`, `\label{e:210120b}`, lines 1212–1461): `unitBall`, `genSign`,
  `genSignSet`, `genSign_mem_genSignSet`, `genSignSet_eq_subdifferential_norm`, `quadDiffObj`,
  `quadDiffProx`, `quadDiffGrad`, `proximalMap_quadDiffObj`, `hasGradientAt_quadDiffObj`,
  `gradient_quadDiffObj`, `lipschitzWith_quadDiffGrad_two_mul`, `lipschitzWith_quadDiffGrad`,
  `normDiffObj`, `normDiffSubgrad`, `normDiffProx`, `lipschitzWith_normDiffObj`,
  `normDiffSubgrad_mem_subdifferential`, `subdifferential_normDiffObj_eq`,
  `proximalMap_normDiffObj`.
* Section 4.2 (`\label{e:210211a}`, Proposition 4.3 / `\label{p:210211b}`, lines 1464–1540):
  `perturbedQuadObj`, `perturbedQuadMax`, `strongConvexOn_perturbedQuadObj`,
  `isMaxOn_perturbedQuadMax`, `existsUnique_isMaxOn_perturbedQuadObj`,
  `isMaxOn_perturbedQuadObj_iff`.

## Formalization notes

None for Section 4; see `README.md#formalization-notes` for a subscript typo in Section 3.3.
-/

public section

noncomputable section

open Set Topology
open scoped ENNReal NNReal InnerProductSpace Gradient

namespace Papers.arxiv_2102_13194

/-! ### Generalized signum operators and norm subdifferential (Equation `(4.1)`) -/

section SignOperators

/-- Standard closed unit ball $\mathbb{B} := \{y \in Y \mid \|y\| \le 1\}$. -/
def unitBall (Y : Type*) [NormedAddCommGroup Y] : Set Y :=
  {y : Y | ‖y‖ ≤ 1}

variable {Y : Type*} [NormedAddCommGroup Y]

/-- Membership characterization of `unitBall`. -/
@[simp] theorem mem_unitBall_iff {y : Y} : y ∈ unitBall Y ↔ ‖y‖ ≤ 1 := Iff.rfl

section SignNormedSpace

variable [NormedSpace ℝ Y]

/-- Generalized single-valued signum operator $\mathrm{sign}(x) = x / \|x\|$ for $x \ne 0$
and $\mathrm{sign}(0) = 0$. -/
def genSign (x : Y) : Y :=
  (‖x‖)⁻¹ • x

/-- Definitional unfolding of `genSign`. -/
theorem genSign_def (x : Y) : genSign x = (‖x‖)⁻¹ • x := by
  unfold genSign
  rfl

/-- `genSign 0 = 0`. -/
@[simp] theorem genSign_zero : genSign (0 : Y) = 0 := by
  simp [genSign]

/-- `genSign x = (‖x‖)⁻¹ • x` for `x ≠ 0`. -/
theorem genSign_of_ne_zero {x : Y} (_ : x ≠ 0) : genSign x = (‖x‖)⁻¹ • x := by
  unfold genSign
  rfl

/-- `‖genSign x‖ ≤ 1` for every `x : Y`. -/
theorem norm_genSign_le_one (x : Y) : ‖genSign x‖ ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  · simp only [genSign, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
    rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-- `‖genSign x‖ = 1` whenever `x ≠ 0`. -/
theorem norm_genSign_of_ne_zero {x : Y} (hx : x ≠ 0) : ‖genSign x‖ = 1 := by
  simp only [genSign, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)

/-- Generalized set-valued signum operator $\mathrm{Sign}(x)$ from Equation `(4.1)`:
$\{x / \|x\|\}$ if $x \ne 0$, and $\mathbb{B}$ if $x = 0$. -/
def genSignSet (x : Y) : Set Y := by
  classical exact if x = 0 then unitBall Y else {genSign x}

/-- `genSignSet 0 = unitBall Y`. -/
@[simp] theorem genSignSet_zero : genSignSet (0 : Y) = unitBall Y := by
  classical
  unfold genSignSet
  split_ifs with h
  · rfl
  · exact absurd rfl h

/-- `genSignSet x = {genSign x}` when `x ≠ 0`. -/
theorem genSignSet_of_ne_zero {x : Y} (hx : x ≠ 0) : genSignSet x = {genSign x} := by
  classical
  unfold genSignSet
  split_ifs with h
  · exact absurd h hx
  · rfl

/-- `genSign x ∈ genSignSet x` for every `x : Y`. -/
theorem genSign_mem_genSignSet (x : Y) : genSign x ∈ genSignSet x := by
  by_cases hx : x = 0
  · simp [hx]
  · simp [genSignSet_of_ne_zero hx]

end SignNormedSpace

section SignInner

variable [InnerProductSpace ℝ Y]

/-- `⟪x, genSign x⟫_ℝ = ‖x‖` for every `x : Y`. -/
@[simp] theorem inner_self_genSign (x : Y) : ⟪x, genSign x⟫_ℝ = ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  · simp only [genSign, inner_smul_right, real_inner_self_eq_norm_sq]
    have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    field_simp [hnorm]

/-- `⟪genSign x, x⟫_ℝ = ‖x‖` for every `x : Y`. -/
@[simp] theorem inner_genSign_self (x : Y) : ⟪genSign x, x⟫_ℝ = ‖x‖ := by
  rw [real_inner_comm, inner_self_genSign]

/-- Subdifferential of the Hilbert norm equals `genSignSet`:
$\partial \|\cdot\|(x) = \mathrm{Sign}(x)$ (Equation `(4.2)`). -/
theorem genSignSet_eq_subdifferential_norm (x : Y) :
    genSignSet x = TauCeti.subdifferential (innerₗ Y) (fun y : Y ↦ (‖y‖ : EReal)) x := by
  ext s
  rw [TauCeti.mem_subdifferential_coe_iff]
  simp only [innerₗ_apply_apply]
  by_cases hx : x = 0
  · subst hx
    simp only [genSignSet_zero, mem_unitBall_iff, norm_zero, zero_add, sub_zero]
    constructor
    · intro hs y
      calc ⟪y, s⟫_ℝ ≤ ‖y‖ * ‖s‖ := real_inner_le_norm y s
        _ ≤ ‖y‖ * 1 := mul_le_mul_of_nonneg_left hs (norm_nonneg y)
        _ = ‖y‖ := mul_one _
    · intro hall
      have hss := hall s
      rw [real_inner_self_eq_norm_sq] at hss
      nlinarith [norm_nonneg s]
  · rw [genSignSet_of_ne_zero hx, mem_singleton_iff]
    constructor
    · rintro rfl y
      rw [inner_sub_left, inner_self_genSign]
      have hle : ⟪y, genSign x⟫_ℝ ≤ ‖y‖ := by
        calc ⟪y, genSign x⟫_ℝ ≤ ‖y‖ * ‖genSign x‖ := real_inner_le_norm _ _
          _ = ‖y‖ * 1 := by rw [norm_genSign_of_ne_zero hx]
          _ = ‖y‖ := mul_one _
      linarith
    · intro hall
      have h0 := hall 0
      simp only [zero_sub, inner_neg_left, norm_zero] at h0
      have h2 := hall ((2 : ℝ) • x)
      have h2sub : (2 : ℝ) • x - x = x := by module
      rw [h2sub, norm_smul, Real.norm_of_nonneg (by norm_num)] at h2
      have hxs : ⟪x, s⟫_ℝ = ‖x‖ := by linarith
      have hs_norm : ‖s‖ ≤ 1 := by
        have hxs2 := hall (x + s)
        rw [add_sub_cancel_left, real_inner_self_eq_norm_sq] at hxs2
        have htri : ‖x + s‖ ≤ ‖x‖ + ‖s‖ := norm_add_le x s
        nlinarith [norm_nonneg s]
      have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hsq : ‖s - genSign x‖ ^ 2 ≤ 0 := by
        rw [norm_sub_sq_real, genSign_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ (ne_of_gt hnorm_pos), inner_smul_right, real_inner_comm, hxs,
          inv_mul_cancel₀ (ne_of_gt hnorm_pos)]
        have hs_sq : ‖s‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg s]
        linarith
      have hsq0 : ‖s - genSign x‖ = 0 := by
        nlinarith [sq_nonneg ‖s - genSign x‖, norm_nonneg (s - genSign x)]
      exact sub_eq_zero.mp (norm_eq_zero.mp hsq0)

/-- Subgradient selection for scaled distance functions $L \, d_C$ (`L ≥ 0`) on a nonempty
closed convex set $C$ (Equation `(3.23)`):
$L\,\mathrm{sign}(z - P_C(z)) \in \partial (L\,d_C)(z)$. -/
theorem smul_genSign_sub_convexProj_mem_subdifferential [CompleteSpace Y] {C : Set Y}
    (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C) {L : ℝ} (hL : 0 ≤ L) (z : Y) :
    L • genSign (z - convexProj C z) ∈
      TauCeti.subdifferential (innerₗ Y) (fun w : Y ↦ (L * Metric.infDist w C : EReal)) z := by
  simp only [← EReal.coe_mul]
  rw [TauCeti.mem_subdifferential_coe_iff]
  intro w
  simp only [innerₗ_apply_apply, infDist_eq_norm_sub_convexProj hne hclosed hconv]
  set p := convexProj C z
  set q := convexProj C w
  set u := z - p
  by_cases hu : u = 0
  · simp only [hu, norm_zero, mul_zero]
    rw [genSign_zero, smul_zero, inner_zero_right, zero_add]
    exact mul_nonneg hL (norm_nonneg _)
  · have hupos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hqp : ⟪u, q - p⟫_ℝ ≤ 0 :=
      inner_sub_convexProj_nonpos hne hclosed hconv z (convexProj_mem hne hclosed hconv w)
    have hdecomp : u = (z - w) + (w - q) + (q - p) := by simp only [u]; abel
    have hsq : ‖u‖ ^ 2 ≤ ⟪u, z - w⟫_ℝ + ‖u‖ * ‖w - q‖ := by
      calc ‖u‖ ^ 2 = ⟪u, u⟫_ℝ := (real_inner_self_eq_norm_sq u).symm
        _ = ⟪u, (z - w) + (w - q) + (q - p)⟫_ℝ := by rw [← hdecomp]
        _ = ⟪u, z - w⟫_ℝ + ⟪u, w - q⟫_ℝ + ⟪u, q - p⟫_ℝ := by
            rw [inner_add_right, inner_add_right]
        _ ≤ ⟪u, z - w⟫_ℝ + ‖u‖ * ‖w - q‖ := by
            linarith [real_inner_le_norm u (w - q)]
    have hdiv : ‖u‖ + ⟪w - z, genSign u⟫_ℝ ≤ ‖w - q‖ := by
      have hinner_wz : ⟪w - z, genSign u⟫_ℝ = -(‖u‖⁻¹ * ⟪u, z - w⟫_ℝ) := by
        have hwz : w - z = -(z - w) := by abel
        rw [hwz, genSign_def, inner_neg_left, inner_smul_right, real_inner_comm]
      rw [hinner_wz]
      have hmul : ‖u‖ * (‖u‖ - ‖u‖⁻¹ * ⟪u, z - w⟫_ℝ) ≤ ‖u‖ * ‖w - q‖ := by
        have h1 : ‖u‖ * (‖u‖ - ‖u‖⁻¹ * ⟪u, z - w⟫_ℝ) = ‖u‖ ^ 2 - ⟪u, z - w⟫_ℝ := by
          field_simp [ne_of_gt hupos]
        linarith
      exact le_of_mul_le_mul_left (by linarith) hupos
    calc L * ‖u‖ + ⟪w - z, L • genSign u⟫_ℝ
        = L * (‖u‖ + ⟪w - z, genSign u⟫_ℝ) := by rw [inner_smul_right]; ring
      _ ≤ L * ‖w - q‖ := mul_le_mul_of_nonneg_left hdiv hL

end SignInner

end SignOperators

/-! ### Proposition 4.1: Quadratic difference objective $h(x, y) = \frac{\alpha}{2} \|x - y\|^2$ -/

section QuadDiff

variable {Y : Type*} [NormedAddCommGroup Y]

/-- Smooth quadratic difference objective $h(x, y) = \frac{\alpha}{2} \|x - y\|^2$ on
$X = \mathrm{WithLp}\,2\,(Y \times Y)$ (Proposition 4.1). -/
def quadDiffObj (α : ℝ) (z : WithLp 2 (Y × Y)) : ℝ :=
  α * (1 / 2) * ‖z.ofLp.1 - z.ofLp.2‖ ^ 2

/-- Definitional unfolding of `quadDiffObj`. -/
theorem quadDiffObj_def (α : ℝ) (z : WithLp 2 (Y × Y)) :
    quadDiffObj α z = α * (1 / 2) * ‖z.ofLp.1 - z.ofLp.2‖ ^ 2 := by
  unfold quadDiffObj
  rfl

section QuadDiffOps

variable [NormedSpace ℝ Y]

/-- Closed-form proximal operator of `quadDiffObj α` from Equation `(4.4)`:
$\mathrm{prox}_h(x, y) = \frac{1}{2\alpha + 1}((1+\alpha)x + \alpha y, \alpha x + (1+\alpha)y)$. -/
def quadDiffProx (α : ℝ) (z : WithLp 2 (Y × Y)) : WithLp 2 (Y × Y) :=
  (1 / (2 * α + 1)) •
    WithLp.toLp 2 ((1 + α) • z.ofLp.1 + α • z.ofLp.2, α • z.ofLp.1 + (1 + α) • z.ofLp.2)

/-- Definitional unfolding of `quadDiffProx`. -/
theorem quadDiffProx_def (α : ℝ) (z : WithLp 2 (Y × Y)) :
    quadDiffProx α z = (1 / (2 * α + 1)) •
      WithLp.toLp 2 ((1 + α) • z.ofLp.1 + α • z.ofLp.2, α • z.ofLp.1 + (1 + α) • z.ofLp.2) := by
  unfold quadDiffProx
  rfl

/-- Gradient operator $\nabla h(x, y) = (\alpha(x - y), \alpha(y - x))$ of `quadDiffObj α`
from Proposition 4.1. -/
def quadDiffGrad (α : ℝ) (z : WithLp 2 (Y × Y)) : WithLp 2 (Y × Y) :=
  WithLp.toLp 2 (α • (z.ofLp.1 - z.ofLp.2), α • (z.ofLp.2 - z.ofLp.1))

/-- Definitional unfolding of `quadDiffGrad`. -/
theorem quadDiffGrad_def (α : ℝ) (z : WithLp 2 (Y × Y)) :
    quadDiffGrad α z = WithLp.toLp 2 (α • (z.ofLp.1 - z.ofLp.2), α • (z.ofLp.2 - z.ofLp.1)) := by
  unfold quadDiffGrad
  rfl

end QuadDiffOps

section QuadDiffInner

variable [InnerProductSpace ℝ Y]

private theorem quadDiffObj_sub_identity (α : ℝ) (p w : WithLp 2 (Y × Y)) :
    quadDiffObj α w - quadDiffObj α p - ⟪w - p, quadDiffGrad α p⟫_ℝ =
      α * (1 / 2) * ‖(w.ofLp.1 - w.ofLp.2) - (p.ofLp.1 - p.ofLp.2)‖ ^ 2 := by
  simp only [quadDiffObj_def, quadDiffGrad_def, WithLp.prod_inner_apply, WithLp.ofLp_sub,
    Prod.fst_sub, Prod.snd_sub]
  have hid1 : w.ofLp.1 - w.ofLp.2 =
      (p.ofLp.1 - p.ofLp.2) + ((w.ofLp.1 - w.ofLp.2) - (p.ofLp.1 - p.ofLp.2)) := by abel
  have hnorm1 : ‖w.ofLp.1 - w.ofLp.2‖ ^ 2 =
      ‖p.ofLp.1 - p.ofLp.2‖ ^ 2 +
        2 * ⟪p.ofLp.1 - p.ofLp.2, (w.ofLp.1 - w.ofLp.2) - (p.ofLp.1 - p.ofLp.2)⟫_ℝ +
        ‖(w.ofLp.1 - w.ofLp.2) - (p.ofLp.1 - p.ofLp.2)‖ ^ 2 := by
    conv_lhs => rw [hid1, norm_add_sq_real]
  have hinner_eq :
      ⟪w.ofLp.1 - p.ofLp.1, α • (p.ofLp.1 - p.ofLp.2)⟫_ℝ +
          ⟪w.ofLp.2 - p.ofLp.2, α • (p.ofLp.2 - p.ofLp.1)⟫_ℝ =
        α * ⟪p.ofLp.1 - p.ofLp.2, (w.ofLp.1 - w.ofLp.2) - (p.ofLp.1 - p.ofLp.2)⟫_ℝ := by
    have hp21 : p.ofLp.2 - p.ofLp.1 = -(p.ofLp.1 - p.ofLp.2) := by abel
    rw [hp21, smul_neg, inner_neg_right, inner_smul_right, inner_smul_right,
      real_inner_comm (p.ofLp.1 - p.ofLp.2) (w.ofLp.1 - p.ofLp.1),
      real_inner_comm (p.ofLp.1 - p.ofLp.2) (w.ofLp.2 - p.ofLp.2)]
    have hsub : (w.ofLp.1 - w.ofLp.2) - (p.ofLp.1 - p.ofLp.2) =
        (w.ofLp.1 - p.ofLp.1) - (w.ofLp.2 - p.ofLp.2) := by abel
    rw [hsub]
    simp only [inner_sub_left, inner_sub_right]
    ring
  rw [hnorm1, hinner_eq]
  ring

private theorem sub_quadDiffProx_eq_quadDiffGrad {α : ℝ} (hα : 0 < α) (z : WithLp 2 (Y × Y)) :
    z - quadDiffProx α z = quadDiffGrad α (quadDiffProx α z) := by
  have hden : 2 * α + 1 ≠ 0 := by linarith
  apply WithLp.ofLp_injective
  ext
  · simp only [quadDiffProx_def, quadDiffGrad_def, WithLp.ofLp_sub, WithLp.ofLp_smul,
      Prod.fst_sub, Prod.smul_fst, Prod.smul_snd]
    apply smul_right_injective Y hden
    dsimp only
    rw [smul_sub, smul_smul, mul_one_div_cancel hden, one_smul, smul_comm (2 * α + 1) α,
      smul_sub, smul_smul, smul_smul, mul_one_div_cancel hden, one_smul, one_smul]
    module
  · simp only [quadDiffProx_def, quadDiffGrad_def, WithLp.ofLp_sub, WithLp.ofLp_smul,
      Prod.snd_sub, Prod.smul_fst, Prod.smul_snd]
    apply smul_right_injective Y hden
    dsimp only
    rw [smul_sub, smul_smul, mul_one_div_cancel hden, one_smul, smul_comm (2 * α + 1) α,
      smul_sub, smul_smul, smul_smul, mul_one_div_cancel hden, one_smul, one_smul]
    module

/-- `quadDiffObj α` is convex on `Set.univ` for `0 ≤ α`. -/
theorem convexOn_quadDiffObj {α : ℝ} (hα : 0 ≤ α) :
    ConvexOn ℝ (Set.univ : Set (WithLp 2 (Y × Y))) (quadDiffObj α) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  set p := a • x + b • y
  have hsub := quadDiffObj_sub_identity α p x
  have hsuby := quadDiffObj_sub_identity α p y
  have hnonneg1 : 0 ≤ α * (1 / 2) *
      ‖(x.ofLp.1 - x.ofLp.2) - (p.ofLp.1 - p.ofLp.2)‖ ^ 2 :=
    mul_nonneg (mul_nonneg hα (by norm_num)) (sq_nonneg _)
  have hnonneg2 : 0 ≤ α * (1 / 2) *
      ‖(y.ofLp.1 - y.ofLp.2) - (p.ofLp.1 - p.ofLp.2)‖ ^ 2 :=
    mul_nonneg (mul_nonneg hα (by norm_num)) (sq_nonneg _)
  have hx_ge : quadDiffObj α p + ⟪x - p, quadDiffGrad α p⟫_ℝ ≤ quadDiffObj α x := by linarith
  have hy_ge : quadDiffObj α p + ⟪y - p, quadDiffGrad α p⟫_ℝ ≤ quadDiffObj α y := by linarith
  have hlin : a * ⟪x - p, quadDiffGrad α p⟫_ℝ + b * ⟪y - p, quadDiffGrad α p⟫_ℝ = 0 := by
    have hcomb : a • (x - p) + b • (y - p) = 0 := by
      have hp1 : (1 : ℝ) • p = (a + b) • p := by rw [hab]
      calc a • (x - p) + b • (y - p)
          = (a • x + b • y) - (a + b) • p := by module
        _ = p - (1 : ℝ) • p := by rw [← hp1]
        _ = 0 := by module
    calc a * ⟪x - p, quadDiffGrad α p⟫_ℝ + b * ⟪y - p, quadDiffGrad α p⟫_ℝ
        = ⟪a • (x - p) + b • (y - p), quadDiffGrad α p⟫_ℝ := by
            rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
              RCLike.conj_to_real]
      _ = 0 := by rw [hcomb, inner_zero_left]
  simp only [smul_eq_mul]
  have ha_mul := mul_le_mul_of_nonneg_left hx_ge ha
  have hb_mul := mul_le_mul_of_nonneg_left hy_ge hb
  calc quadDiffObj α p
      = (a + b) * quadDiffObj α p + (a * ⟪x - p, quadDiffGrad α p⟫_ℝ +
          b * ⟪y - p, quadDiffGrad α p⟫_ℝ) := by rw [hab, hlin]; ring
    _ = a * (quadDiffObj α p + ⟪x - p, quadDiffGrad α p⟫_ℝ) +
          b * (quadDiffObj α p + ⟪y - p, quadDiffGrad α p⟫_ℝ) := by ring
    _ ≤ a * quadDiffObj α x + b * quadDiffObj α y := add_le_add ha_mul hb_mul

/-- Proposition 4.1 (part 1): for `α > 0`, the proximal operator of `quadDiffObj α` is
given in closed form by `quadDiffProx α`. -/
theorem proximalMap_quadDiffObj [CompleteSpace Y] {α : ℝ} (hα : 0 < α) (z : WithLp 2 (Y × Y)) :
    TauCeti.proximalMap (fun w ↦ (quadDiffObj α w : EReal)) 1 z = quadDiffProx α z := by
  symm
  have hproper : TauCeti.IsProper (fun w : WithLp 2 (Y × Y) ↦ (quadDiffObj α w : EReal)) :=
    TauCeti.isProper_coe _
  have hconv_epi : Convex ℝ {q : WithLp 2 (Y × Y) × ℝ | (quadDiffObj α q.1 : EReal) ≤ q.2} := by
    convert (convexOn_quadDiffObj (le_of_lt hα)).convex_epigraph using 1
    ext q
    simp
  have hcont : Continuous (fun w : WithLp 2 (Y × Y) ↦ (quadDiffObj α w : EReal)) := by
    refine EReal.continuous_coe_iff.mpr ?_
    have hlip : LipschitzWith 1 (fun w : WithLp 2 (Y × Y) ↦ w.ofLp) := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro w₁ w₂
      simp only [NNReal.coe_one, one_mul, dist_eq_norm, Prod.norm_def, Prod.fst_sub, Prod.snd_sub,
        max_le_iff]
      have hsq : ‖w₁ - w₂‖ ^ 2 = ‖w₁.ofLp.1 - w₂.ofLp.1‖ ^ 2 + ‖w₁.ofLp.2 - w₂.ofLp.2‖ ^ 2 :=
        WithLp.prod_norm_sq_eq_of_L2 (w₁ - w₂)
      exact ⟨by nlinarith [sq_nonneg ‖w₁.ofLp.2 - w₂.ofLp.2‖, norm_nonneg (w₁ - w₂),
          norm_nonneg (w₁.ofLp.1 - w₂.ofLp.1)],
        by nlinarith [sq_nonneg ‖w₁.ofLp.1 - w₂.ofLp.1‖, norm_nonneg (w₁ - w₂),
          norm_nonneg (w₁.ofLp.2 - w₂.ofLp.2)]⟩
    have hcont_sub : Continuous (fun w : WithLp 2 (Y × Y) ↦ w.ofLp.1 - w.ofLp.2) :=
      (continuous_fst.comp hlip.continuous).sub (continuous_snd.comp hlip.continuous)
    unfold quadDiffObj
    exact continuous_const.mul (hcont_sub.norm.pow 2)
  have instCS : CompleteSpace (WithLp 2 (Y × Y)) :=
    (WithLp.uniformEquivProd 2 Y Y).completeSpace_iff.2 inferInstance
  rw [@TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent _ _ _ instCS _ _ hproper hconv_epi
    hcont.lowerSemicontinuous zero_lt_one,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hproper hconv_epi zero_lt_one,
    TauCeti.mem_subdifferential_coe_iff]
  intro w
  simp only [NNReal.coe_one, inv_one, one_smul, innerₗ_apply_apply]
  rw [sub_quadDiffProx_eq_quadDiffGrad hα]
  have hid := quadDiffObj_sub_identity α (quadDiffProx α z) w
  have hnonneg : 0 ≤ α * (1 / 2) *
      ‖(w.ofLp.1 - w.ofLp.2) - ((quadDiffProx α z).ofLp.1 - (quadDiffProx α z).ofLp.2)‖ ^ 2 :=
    mul_nonneg (mul_nonneg (le_of_lt hα) (by norm_num)) (sq_nonneg _)
  linarith

/-- Fréchet gradient of `quadDiffObj α`: $\nabla h(x, y) = (\alpha(x - y), \alpha(y - x))$
(Proposition 4.1). -/
theorem hasGradientAt_quadDiffObj [CompleteSpace Y] (α : ℝ) (z : WithLp 2 (Y × Y)) :
    HasGradientAt (quadDiffObj α) (quadDiffGrad α z) z := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero]
  have h_id : ∀ h : WithLp 2 (Y × Y),
      quadDiffObj α (z + h) - quadDiffObj α z - ⟪quadDiffGrad α z, h⟫_ℝ =
        α * (1 / 2) * ‖h.ofLp.1 - h.ofLp.2‖ ^ 2 := by
    intro h
    have hid := quadDiffObj_sub_identity α z (z + h)
    have hsub1 : (z + h).ofLp.1 - (z + h).ofLp.2 - (z.ofLp.1 - z.ofLp.2) =
        h.ofLp.1 - h.ofLp.2 := by
      simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add]
      abel
    rw [hsub1, add_sub_cancel_left, real_inner_comm] at hid
    exact hid
  simp_rw [h_id]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  by_cases hα0 : α = 0
  · filter_upwards with h
    simp [hα0, mul_nonneg (le_of_lt hc) (norm_nonneg h)]
  · have hαpos : 0 < |α| := abs_pos.mpr hα0
    filter_upwards [Metric.ball_mem_nhds (0 : WithLp 2 (Y × Y))
      (div_pos hc (mul_pos (by norm_num : (0 : ℝ) < 2) hαpos))] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    rw [Real.norm_eq_abs]
    have hnorm_sub : ‖h.ofLp.1 - h.ofLp.2‖ ≤ 2 * ‖h‖ := by
      have hsq : ‖h‖ ^ 2 = ‖h.ofLp.1‖ ^ 2 + ‖h.ofLp.2‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 h
      have h1 : ‖h.ofLp.1‖ ≤ ‖h‖ := by
        nlinarith [sq_nonneg ‖h.ofLp.2‖, norm_nonneg h.ofLp.1, norm_nonneg h]
      have h2 : ‖h.ofLp.2‖ ≤ ‖h‖ := by
        nlinarith [sq_nonneg ‖h.ofLp.1‖, norm_nonneg h.ofLp.2, norm_nonneg h]
      calc ‖h.ofLp.1 - h.ofLp.2‖ ≤ ‖h.ofLp.1‖ + ‖h.ofLp.2‖ := norm_sub_le _ _
        _ ≤ 2 * ‖h‖ := by linarith
    calc |α * (1 / 2) * ‖h.ofLp.1 - h.ofLp.2‖ ^ 2|
        = |α| * (1 / 2) * ‖h.ofLp.1 - h.ofLp.2‖ ^ 2 := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
              abs_of_nonneg (sq_nonneg ‖h.ofLp.1 - h.ofLp.2‖)]
      _ ≤ |α| * (1 / 2) * (2 * ‖h‖) ^ 2 := by gcongr
      _ = (2 * |α| * ‖h‖) * ‖h‖ := by ring
      _ ≤ c * ‖h‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg h)
          have hmul : 2 * |α| * ‖h‖ < c := by
            calc 2 * |α| * ‖h‖ < 2 * |α| * (c / (2 * |α|)) :=
                  mul_lt_mul_of_pos_left hh (mul_pos (by norm_num) hαpos)
              _ = c := mul_div_cancel₀ c (ne_of_gt (mul_pos (by norm_num) hαpos))
          exact le_of_lt hmul

/-- `gradient (quadDiffObj α) z = quadDiffGrad α z`. -/
theorem gradient_quadDiffObj [CompleteSpace Y] (α : ℝ) (z : WithLp 2 (Y × Y)) :
    gradient (quadDiffObj α) z = quadDiffGrad α z :=
  (hasGradientAt_quadDiffObj α z).gradient

/-- Sharp Lipschitz constant `2 * α` for `quadDiffGrad α` when `0 ≤ α`. -/
theorem lipschitzWith_quadDiffGrad_two_mul {α : ℝ} (hα : 0 ≤ α) :
    LipschitzWith (Real.toNNReal (2 * α)) (quadDiffGrad (Y := Y) α) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro z w
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
  have hsq : ‖quadDiffGrad α z - quadDiffGrad α w‖ ^ 2 ≤ (2 * α * ‖z - w‖) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2 (quadDiffGrad α z - quadDiffGrad α w), mul_pow,
      WithLp.prod_norm_sq_eq_of_L2 (z - w)]
    simp only [quadDiffGrad_def, WithLp.fst, WithLp.snd, WithLp.ofLp_sub, Prod.fst_sub,
      Prod.snd_sub]
    have hd1 : α • (z.ofLp.1 - z.ofLp.2) - α • (w.ofLp.1 - w.ofLp.2) =
        α • ((z.ofLp.1 - w.ofLp.1) - (z.ofLp.2 - w.ofLp.2)) := by module
    have hd2 : α • (z.ofLp.2 - z.ofLp.1) - α • (w.ofLp.2 - w.ofLp.1) =
        -(α • ((z.ofLp.1 - w.ofLp.1) - (z.ofLp.2 - w.ofLp.2))) := by module
    rw [hd1, hd2, norm_neg, norm_smul, Real.norm_of_nonneg hα]
    have htri : ‖(z.ofLp.1 - w.ofLp.1) - (z.ofLp.2 - w.ofLp.2)‖ ≤
        ‖z.ofLp.1 - w.ofLp.1‖ + ‖z.ofLp.2 - w.ofLp.2‖ := norm_sub_le _ _
    have hsq_tri : ‖(z.ofLp.1 - w.ofLp.1) - (z.ofLp.2 - w.ofLp.2)‖ ^ 2 ≤
        2 * (‖z.ofLp.1 - w.ofLp.1‖ ^ 2 + ‖z.ofLp.2 - w.ofLp.2‖ ^ 2) := by
      nlinarith [sq_nonneg (‖z.ofLp.1 - w.ofLp.1‖ - ‖z.ofLp.2 - w.ofLp.2‖),
        norm_nonneg ((z.ofLp.1 - w.ofLp.1) - (z.ofLp.2 - w.ofLp.2))]
    nlinarith [sq_nonneg α]
  nlinarith [norm_nonneg (quadDiffGrad α z - quadDiffGrad α w),
    mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hα) (norm_nonneg (z - w))]

/-- Proposition 4.1 (part 2): `quadDiffGrad α` is `(1 + 2 * α)`-Lipschitz continuous
for `0 ≤ α`. -/
theorem lipschitzWith_quadDiffGrad {α : ℝ} (hα : 0 ≤ α) :
    LipschitzWith (Real.toNNReal (1 + 2 * α)) (quadDiffGrad (Y := Y) α) :=
  (lipschitzWith_quadDiffGrad_two_mul hα).weaken
    (Real.toNNReal_le_toNNReal (by linarith))

end QuadDiffInner

end QuadDiff

/-! ### Proposition 4.2: Nonsmooth norm-difference objective $h(x, y) = \alpha \|x - y\|$ -/

section NormDiff

variable {Y : Type*} [NormedAddCommGroup Y]

/-- Nonsmooth norm-difference objective $h(x, y) = \alpha \|x - y\|$ on
$X = \mathrm{WithLp}\,2\,(Y \times Y)$ (Proposition 4.2). -/
def normDiffObj (α : ℝ) (z : WithLp 2 (Y × Y)) : ℝ :=
  α * ‖z.ofLp.1 - z.ofLp.2‖

/-- Definitional unfolding of `normDiffObj`. -/
theorem normDiffObj_def (α : ℝ) (z : WithLp 2 (Y × Y)) :
    normDiffObj α z = α * ‖z.ofLp.1 - z.ofLp.2‖ := by
  unfold normDiffObj
  rfl

/-- Proposition 4.2 (part 1): `normDiffObj α` is `α * √2`-Lipschitz for `0 ≤ α`. -/
theorem lipschitzWith_normDiffObj {α : ℝ} (hα : 0 ≤ α) :
    LipschitzWith (Real.toNNReal (α * Real.sqrt 2)) (normDiffObj (Y := Y) α) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro z w
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
  have hsub_le : |‖z.ofLp.1 - z.ofLp.2‖ - ‖w.ofLp.1 - w.ofLp.2‖| ≤
      ‖(z.ofLp.1 - w.ofLp.1) - (z.ofLp.2 - w.ofLp.2)‖ := by
    have heq : (z.ofLp.1 - z.ofLp.2) - (w.ofLp.1 - w.ofLp.2) =
        (z.ofLp.1 - w.ofLp.1) - (z.ofLp.2 - w.ofLp.2) := by abel
    rw [← heq]
    exact abs_norm_sub_norm_le _ _
  have hnorm_le : ‖(z.ofLp.1 - w.ofLp.1) - (z.ofLp.2 - w.ofLp.2)‖ ≤ Real.sqrt 2 * ‖z - w‖ := by
    have hsq : ‖(z.ofLp.1 - w.ofLp.1) - (z.ofLp.2 - w.ofLp.2)‖ ^ 2 ≤
        (Real.sqrt 2 * ‖z - w‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), WithLp.prod_norm_sq_eq_of_L2]
      simp only [WithLp.fst, WithLp.snd, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub]
      have htri : ‖(z.ofLp.1 - w.ofLp.1) - (z.ofLp.2 - w.ofLp.2)‖ ≤
          ‖z.ofLp.1 - w.ofLp.1‖ + ‖z.ofLp.2 - w.ofLp.2‖ := norm_sub_le _ _
      nlinarith [sq_nonneg (‖z.ofLp.1 - w.ofLp.1‖ - ‖z.ofLp.2 - w.ofLp.2‖),
        norm_nonneg ((z.ofLp.1 - w.ofLp.1) - (z.ofLp.2 - w.ofLp.2))]
    nlinarith [norm_nonneg ((z.ofLp.1 - w.ofLp.1) - (z.ofLp.2 - w.ofLp.2)),
      mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg (z - w))]
  calc |normDiffObj α z - normDiffObj α w|
      = |α * (‖z.ofLp.1 - z.ofLp.2‖ - ‖w.ofLp.1 - w.ofLp.2‖)| := by
          simp only [normDiffObj_def]
          rw [← mul_sub]
    _ = α * |‖z.ofLp.1 - z.ofLp.2‖ - ‖w.ofLp.1 - w.ofLp.2‖| := by rw [abs_mul, abs_of_nonneg hα]
    _ ≤ α * (Real.sqrt 2 * ‖z - w‖) :=
        mul_le_mul_of_nonneg_left (le_trans hsub_le hnorm_le) hα
    _ = α * Real.sqrt 2 * ‖z - w‖ := by ring

section NormDiffOps

variable [NormedSpace ℝ Y]

/-- Subgradient selection $(x, y) \mapsto \alpha(\mathrm{sign}(x - y), -\mathrm{sign}(x - y))$
for `normDiffObj α` (Equation `(4.7)`). -/
def normDiffSubgrad (α : ℝ) (z : WithLp 2 (Y × Y)) : WithLp 2 (Y × Y) :=
  WithLp.toLp 2 (α • genSign (z.ofLp.1 - z.ofLp.2), -(α • genSign (z.ofLp.1 - z.ofLp.2)))

/-- Closed-form proximal operator of `normDiffObj α` from Equation `(4.8)`:
$\mathrm{prox}_h(x, y) = (x, y) - \frac{1}{\max\{2, \|x - y\|/\alpha\}}(x - y, y - x)$. -/
def normDiffProx (α : ℝ) (z : WithLp 2 (Y × Y)) : WithLp 2 (Y × Y) :=
  z - (1 / max 2 (‖z.ofLp.1 - z.ofLp.2‖ / α)) •
    WithLp.toLp 2 (z.ofLp.1 - z.ofLp.2, z.ofLp.2 - z.ofLp.1)

/-- Definitional unfolding of `normDiffProx`. -/
theorem normDiffProx_def (α : ℝ) (z : WithLp 2 (Y × Y)) :
    normDiffProx α z =
      z - (1 / max 2 (‖z.ofLp.1 - z.ofLp.2‖ / α)) •
        WithLp.toLp 2 (z.ofLp.1 - z.ofLp.2, z.ofLp.2 - z.ofLp.1) := by
  unfold normDiffProx
  rfl

end NormDiffOps

section NormDiffInner

variable [InnerProductSpace ℝ Y]

/-- Proposition 4.2 (part 2, Equation `(4.7)`): for `α > 0`,
$\partial h(x, y) = \{\alpha(s, -s) \mid s \in \mathrm{Sign}(x - y)\}$. -/
theorem subdifferential_normDiffObj_eq {α : ℝ} (hα : 0 < α) (z : WithLp 2 (Y × Y)) :
    TauCeti.subdifferential (innerₗ (WithLp 2 (Y × Y)))
        (fun w ↦ (normDiffObj α w : EReal)) z =
      {g : WithLp 2 (Y × Y) | ∃ s ∈ genSignSet (z.ofLp.1 - z.ofLp.2),
        g = WithLp.toLp 2 (α • s, -(α • s))} := by
  ext g
  rw [TauCeti.mem_subdifferential_coe_iff, Set.mem_ofPred]
  simp only [innerₗ_apply_apply, normDiffObj_def, WithLp.prod_inner_apply, WithLp.ofLp_sub,
    Prod.fst_sub, Prod.snd_sub]
  constructor
  · intro hall
    have hdiag : ∀ u : Y, ⟪u, g.ofLp.1 + g.ofLp.2⟫_ℝ ≤ 0 := by
      intro u
      have h := hall (WithLp.toLp 2 (z.ofLp.1 + u, z.ofLp.2 + u))
      simp only [add_sub_add_right_eq_sub, add_sub_cancel_left, ← inner_add_right] at h
      linarith
    have hg12 : g.ofLp.2 = -g.ofLp.1 := by
      have hpos := hdiag (g.ofLp.1 + g.ofLp.2)
      rw [real_inner_self_eq_norm_sq] at hpos
      have h0 : g.ofLp.1 + g.ofLp.2 = 0 := norm_eq_zero.mp (by
        nlinarith [sq_nonneg ‖g.ofLp.1 + g.ofLp.2‖, norm_nonneg (g.ofLp.1 + g.ofLp.2)])
      exact eq_neg_of_add_eq_zero_right h0
    refine ⟨α⁻¹ • g.ofLp.1, ?_, ?_⟩
    · rw [genSignSet_eq_subdifferential_norm, TauCeti.mem_subdifferential_coe_iff]
      intro v
      simp only [innerₗ_apply_apply]
      have h := hall (WithLp.toLp 2 (z.ofLp.1 + (v - (z.ofLp.1 - z.ofLp.2)), z.ofLp.2))
      simp only [add_sub_cancel_left, sub_self, inner_zero_left, add_zero] at h
      have hdiff : z.ofLp.1 + (v - (z.ofLp.1 - z.ofLp.2)) - z.ofLp.2 = v := by abel
      rw [hdiff] at h
      rw [inner_smul_right]
      have hmul : α * (‖z.ofLp.1 - z.ofLp.2‖ + α⁻¹ * ⟪v - (z.ofLp.1 - z.ofLp.2), g.ofLp.1⟫_ℝ) ≤
          α * ‖v‖ := by
        calc α * (‖z.ofLp.1 - z.ofLp.2‖ + α⁻¹ * ⟪v - (z.ofLp.1 - z.ofLp.2), g.ofLp.1⟫_ℝ)
            = α * ‖z.ofLp.1 - z.ofLp.2‖ + ⟪v - (z.ofLp.1 - z.ofLp.2), g.ofLp.1⟫_ℝ := by
                field_simp [ne_of_gt hα]
          _ ≤ α * ‖v‖ := h
      exact le_of_mul_le_mul_left hmul hα
    · apply WithLp.ofLp_injective
      ext
      · symm
        exact smul_inv_smul₀ (ne_of_gt hα) g.ofLp.1
      · symm
        rw [hg12]
        exact congrArg Neg.neg (smul_inv_smul₀ (ne_of_gt hα) g.ofLp.1)
  · rintro ⟨s, hs, rfl⟩ w
    rw [genSignSet_eq_subdifferential_norm, TauCeti.mem_subdifferential_coe_iff] at hs
    have hsw := hs (w.ofLp.1 - w.ofLp.2)
    simp only [innerₗ_apply_apply] at hsw ⊢
    have hinner : ⟪w.ofLp.1 - z.ofLp.1, α • s⟫_ℝ + ⟪w.ofLp.2 - z.ofLp.2, -(α • s)⟫_ℝ =
        α * ⟪(w.ofLp.1 - w.ofLp.2) - (z.ofLp.1 - z.ofLp.2), s⟫_ℝ := by
      rw [inner_neg_right, inner_smul_right, inner_smul_right, ← sub_eq_add_neg, ← mul_sub,
        ← inner_sub_left]
      have hd : (w.ofLp.1 - z.ofLp.1) - (w.ofLp.2 - z.ofLp.2) =
          (w.ofLp.1 - w.ofLp.2) - (z.ofLp.1 - z.ofLp.2) := by abel
      rw [hd]
    rw [hinner]
    nlinarith [mul_le_mul_of_nonneg_left hsw (le_of_lt hα)]

/-- `normDiffSubgrad α z` belongs to the subdifferential of `normDiffObj α` at `z`
for `α > 0`. -/
theorem normDiffSubgrad_mem_subdifferential {α : ℝ} (hα : 0 < α) (z : WithLp 2 (Y × Y)) :
    normDiffSubgrad α z ∈
      TauCeti.subdifferential (innerₗ (WithLp 2 (Y × Y)))
        (fun w ↦ (normDiffObj α w : EReal)) z := by
  rw [subdifferential_normDiffObj_eq hα]
  exact ⟨genSign (z.ofLp.1 - z.ofLp.2), genSign_mem_genSignSet _, rfl⟩

/-- Proposition 4.2 (part 3, Equation `(4.8)`): for `α > 0`,
$\mathrm{prox}_h(x, y) = (x, y) - \frac{1}{\max\{2, \|x - y\|/\alpha\}}(x - y, y - x)$. -/
theorem proximalMap_normDiffObj [CompleteSpace Y] {α : ℝ} (hα : 0 < α) (z : WithLp 2 (Y × Y)) :
    TauCeti.proximalMap (fun w ↦ (normDiffObj α w : EReal)) 1 z = normDiffProx α z := by
  symm
  have hproper : TauCeti.IsProper (fun w : WithLp 2 (Y × Y) ↦ (normDiffObj α w : EReal)) :=
    TauCeti.isProper_coe _
  have hconv_epi : Convex ℝ {q : WithLp 2 (Y × Y) × ℝ | (normDiffObj α q.1 : EReal) ≤ q.2} := by
    rintro ⟨x, r⟩ hx ⟨y, s⟩ hy a b ha hb hab
    simp only [Set.mem_ofPred, EReal.coe_le_coe_iff, normDiffObj_def, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hx hy ⊢
    have hsub : (a • x + b • y).ofLp.1 - (a • x + b • y).ofLp.2 =
        a • (x.ofLp.1 - x.ofLp.2) + b • (y.ofLp.1 - y.ofLp.2) := by
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd]
      module
    rw [hsub]
    calc α * ‖a • (x.ofLp.1 - x.ofLp.2) + b • (y.ofLp.1 - y.ofLp.2)‖
        ≤ α * (‖a • (x.ofLp.1 - x.ofLp.2)‖ + ‖b • (y.ofLp.1 - y.ofLp.2)‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) (le_of_lt hα)
      _ = a * (α * ‖x.ofLp.1 - x.ofLp.2‖) + b * (α * ‖y.ofLp.1 - y.ofLp.2‖) := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
            ring
      _ ≤ a * r + b * s := by nlinarith
  have hcont : Continuous (fun w : WithLp 2 (Y × Y) ↦ (normDiffObj α w : EReal)) :=
    EReal.continuous_coe_iff.mpr (lipschitzWith_normDiffObj (le_of_lt hα)).continuous
  have instCS : CompleteSpace (WithLp 2 (Y × Y)) :=
    (WithLp.uniformEquivProd 2 Y Y).completeSpace_iff.2 inferInstance
  rw [@TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent _ _ _ instCS _ _ hproper hconv_epi
    hcont.lowerSemicontinuous zero_lt_one,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hproper hconv_epi zero_lt_one,
    subdifferential_normDiffObj_eq hα]
  simp only [NNReal.coe_one, inv_one, one_smul, Set.mem_ofPred]
  set p := normDiffProx α z
  by_cases hcase : ‖z.ofLp.1 - z.ofLp.2‖ ≤ 2 * α
  · have hmax : max 2 (‖z.ofLp.1 - z.ofLp.2‖ / α) = 2 :=
      max_eq_left ((div_le_iff₀ hα).mpr hcase)
    have hp12 : p.ofLp.1 - p.ofLp.2 = 0 := by
      simp only [p, normDiffProx_def, hmax, WithLp.ofLp_sub, WithLp.ofLp_smul, Prod.fst_sub,
        Prod.snd_sub, Prod.smul_fst, Prod.smul_snd]
      module
    refine ⟨(1 / (2 * α)) • (z.ofLp.1 - z.ofLp.2), ?_, ?_⟩
    · rw [hp12, genSignSet_zero, mem_unitBall_iff, norm_smul,
        Real.norm_of_nonneg (by positivity)]
      rw [div_mul_eq_mul_div, one_mul, div_le_one (by linarith)]
      exact hcase
    · apply WithLp.ofLp_injective
      ext
      · simp only [p, normDiffProx_def, hmax, WithLp.ofLp_sub, WithLp.ofLp_smul, Prod.fst_sub,
          Prod.smul_fst]
        have hfrac : α * (1 / (2 * α)) = 1 / 2 := by field_simp
        rw [smul_smul, hfrac]
        module
      · simp only [p, normDiffProx_def, hmax, WithLp.ofLp_sub, WithLp.ofLp_smul, Prod.snd_sub,
          Prod.smul_snd]
        have hfrac : α * (1 / (2 * α)) = 1 / 2 := by field_simp
        rw [smul_smul, hfrac]
        module
  · push Not at hcase
    have hnorm_pos : 0 < ‖z.ofLp.1 - z.ofLp.2‖ := by linarith
    have hmax : max 2 (‖z.ofLp.1 - z.ofLp.2‖ / α) = ‖z.ofLp.1 - z.ofLp.2‖ / α :=
      max_eq_right (le_of_lt ((lt_div_iff₀ hα).mpr hcase))
    have hc_pos : 0 < 1 - 2 * α / ‖z.ofLp.1 - z.ofLp.2‖ := by
      rw [sub_pos, div_lt_one hnorm_pos]
      exact hcase
    have hp12 : p.ofLp.1 - p.ofLp.2 =
        (1 - 2 * α / ‖z.ofLp.1 - z.ofLp.2‖) • (z.ofLp.1 - z.ofLp.2) := by
      simp only [p, normDiffProx_def, hmax, one_div_div, WithLp.ofLp_sub, WithLp.ofLp_smul,
        Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd]
      have h21 : z.ofLp.2 - z.ofLp.1 = -(z.ofLp.1 - z.ofLp.2) := by abel
      rw [h21]
      module
    have hsign_eq : genSign (p.ofLp.1 - p.ofLp.2) = genSign (z.ofLp.1 - z.ofLp.2) := by
      rw [hp12, genSign_def, genSign_def, norm_smul, Real.norm_of_nonneg (le_of_lt hc_pos),
        mul_inv_rev, smul_smul, inv_mul_cancel_right₀ (ne_of_gt hc_pos)]
    refine ⟨genSign (p.ofLp.1 - p.ofLp.2), genSign_mem_genSignSet _, ?_⟩
    rw [hsign_eq]
    apply WithLp.ofLp_injective
    ext
    · simp only [p, normDiffProx_def, genSign_def, WithLp.ofLp_sub,
        WithLp.ofLp_smul, Prod.fst_sub, Prod.smul_fst]
      rw [hmax, one_div_div, smul_smul, ← div_eq_mul_inv]
      module
    · simp only [p, normDiffProx_def, genSign_def, WithLp.ofLp_sub,
        WithLp.ofLp_smul, Prod.snd_sub, Prod.smul_snd]
      rw [hmax, one_div_div, smul_smul, ← div_eq_mul_inv]
      have h21 : z.ofLp.2 - z.ofLp.1 = -(z.ofLp.1 - z.ofLp.2) := by abel
      rw [h21]
      module

end NormDiffInner

end NormDiff

/-! ### Proposition 4.3: Strongly convex perturbed objective and argmax formula -/

section ArgmaxOperator

variable {Y : Type*} [NormedAddCommGroup Y]

/-- Perturbed $\varepsilon$-strongly convex objective
$f_0(x, y) = \frac{\alpha}{2} \|x - y\|^2 + \frac{\varepsilon}{2} (\|x\|^2 + \|y\|^2)$
from Equation `(3.12)` and Equation `(4.9)`. -/
def perturbedQuadObj (α ε : ℝ) (z : WithLp 2 (Y × Y)) : ℝ :=
  α * (1 / 2) * ‖z.ofLp.1 - z.ofLp.2‖ ^ 2 + ε * (1 / 2) * (‖z.ofLp.1‖ ^ 2 + ‖z.ofLp.2‖ ^ 2)

/-- Definitional unfolding of `perturbedQuadObj`. -/
theorem perturbedQuadObj_def (α ε : ℝ) (z : WithLp 2 (Y × Y)) :
    perturbedQuadObj α ε z =
      α * (1 / 2) * ‖z.ofLp.1 - z.ofLp.2‖ ^ 2 +
        ε * (1 / 2) * (‖z.ofLp.1‖ ^ 2 + ‖z.ofLp.2‖ ^ 2) := by
  unfold perturbedQuadObj
  rfl

section ArgmaxOps

variable [NormedSpace ℝ Y]

/-- Closed-form unique maximizer of $(x, y) \mapsto \langle (u, v), (x, y) \rangle - f_0(x, y)$
from Proposition 4.3 (`\label{p:210211b}`):
$\frac{1}{(2\alpha + \varepsilon)\varepsilon}((\alpha + \varepsilon)u + \alpha v,
(\alpha + \varepsilon)v + \alpha u)$. -/
def perturbedQuadMax (α ε : ℝ) (w : WithLp 2 (Y × Y)) : WithLp 2 (Y × Y) :=
  (1 / ((2 * α + ε) * ε)) •
    WithLp.toLp 2 ((α + ε) • w.ofLp.1 + α • w.ofLp.2, (α + ε) • w.ofLp.2 + α • w.ofLp.1)

/-- Definitional unfolding of `perturbedQuadMax`. -/
theorem perturbedQuadMax_def (α ε : ℝ) (w : WithLp 2 (Y × Y)) :
    perturbedQuadMax α ε w =
      (1 / ((2 * α + ε) * ε)) •
        WithLp.toLp 2 ((α + ε) • w.ofLp.1 + α • w.ofLp.2,
          (α + ε) • w.ofLp.2 + α • w.ofLp.1) := by
  unfold perturbedQuadMax
  rfl

end ArgmaxOps

section ArgmaxInner

variable [InnerProductSpace ℝ Y]

private theorem perturbedQuadMax_linear_system {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (w : WithLp 2 (Y × Y)) :
    (α + ε) • (perturbedQuadMax α ε w).ofLp.1 - α • (perturbedQuadMax α ε w).ofLp.2 = w.ofLp.1 ∧
      (α + ε) • (perturbedQuadMax α ε w).ofLp.2 - α • (perturbedQuadMax α ε w).ofLp.1 =
        w.ofLp.2 := by
  have hden : (2 * α + ε) * ε ≠ 0 := by positivity
  constructor
  · simp only [perturbedQuadMax_def, WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd]
    apply smul_right_injective Y hden
    dsimp only
    rw [smul_sub, smul_comm ((2 * α + ε) * ε) (α + ε), smul_comm ((2 * α + ε) * ε) α,
      smul_smul, smul_smul, mul_assoc (α + ε), mul_one_div_cancel hden, mul_one,
      smul_smul ((2 * α + ε) * ε), mul_one_div_cancel hden, one_smul]
    module
  · simp only [perturbedQuadMax_def, WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd]
    apply smul_right_injective Y hden
    dsimp only
    rw [smul_sub, smul_comm ((2 * α + ε) * ε) (α + ε), smul_comm ((2 * α + ε) * ε) α,
      smul_smul, smul_smul, mul_assoc (α + ε), mul_one_div_cancel hden, mul_one,
      smul_smul ((2 * α + ε) * ε), mul_one_div_cancel hden, one_smul]
    module

private theorem perturbedQuadObj_gap_identity {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (w z : WithLp 2 (Y × Y)) :
    (⟪w, perturbedQuadMax α ε w⟫_ℝ - perturbedQuadObj α ε (perturbedQuadMax α ε w)) -
        (⟪w, z⟫_ℝ - perturbedQuadObj α ε z) =
      α * (1 / 2) *
          ‖(z.ofLp.1 - z.ofLp.2) - ((perturbedQuadMax α ε w).ofLp.1 -
            (perturbedQuadMax α ε w).ofLp.2)‖ ^ 2 +
        ε * (1 / 2) * (‖z.ofLp.1 - (perturbedQuadMax α ε w).ofLp.1‖ ^ 2 +
          ‖z.ofLp.2 - (perturbedQuadMax α ε w).ofLp.2‖ ^ 2) := by
  set z₀ := perturbedQuadMax α ε w
  obtain ⟨hw1, hw2⟩ := perturbedQuadMax_linear_system hα hε w
  change (α + ε) • z₀.ofLp.1 - α • z₀.ofLp.2 = w.ofLp.1 at hw1
  change (α + ε) • z₀.ofLp.2 - α • z₀.ofLp.1 = w.ofLp.2 at hw2
  have hw_inner : ⟪w, z₀ - z⟫_ℝ =
      α * ⟪z₀.ofLp.1 - z₀.ofLp.2, (z₀.ofLp.1 - z.ofLp.1) - (z₀.ofLp.2 - z.ofLp.2)⟫_ℝ +
        ε * (⟪z₀.ofLp.1, z₀.ofLp.1 - z.ofLp.1⟫_ℝ + ⟪z₀.ofLp.2, z₀.ofLp.2 - z.ofLp.2⟫_ℝ) := by
    rw [WithLp.prod_inner_apply, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, ← hw1, ← hw2]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, RCLike.conj_to_real]
    ring
  have hd_norm : ‖z.ofLp.1 - z.ofLp.2‖ ^ 2 - ‖z₀.ofLp.1 - z₀.ofLp.2‖ ^ 2 =
      ‖(z.ofLp.1 - z.ofLp.2) - (z₀.ofLp.1 - z₀.ofLp.2)‖ ^ 2 -
        2 * ⟪z₀.ofLp.1 - z₀.ofLp.2, (z₀.ofLp.1 - z.ofLp.1) - (z₀.ofLp.2 - z.ofLp.2)⟫_ℝ := by
    have h1 : z.ofLp.1 - z.ofLp.2 =
        (z₀.ofLp.1 - z₀.ofLp.2) + ((z.ofLp.1 - z.ofLp.2) - (z₀.ofLp.1 - z₀.ofLp.2)) := by abel
    have h2 : (z.ofLp.1 - z.ofLp.2) - (z₀.ofLp.1 - z₀.ofLp.2) =
        -((z₀.ofLp.1 - z.ofLp.1) - (z₀.ofLp.2 - z.ofLp.2)) := by abel
    conv_lhs => rw [h1, norm_add_sq_real]
    rw [h2, inner_neg_right, norm_neg]
    ring
  have hx_norm : ‖z.ofLp.1‖ ^ 2 - ‖z₀.ofLp.1‖ ^ 2 =
      ‖z.ofLp.1 - z₀.ofLp.1‖ ^ 2 - 2 * ⟪z₀.ofLp.1, z₀.ofLp.1 - z.ofLp.1⟫_ℝ := by
    have h1 : z.ofLp.1 = z₀.ofLp.1 + (z.ofLp.1 - z₀.ofLp.1) := by abel
    have h2 : z.ofLp.1 - z₀.ofLp.1 = -(z₀.ofLp.1 - z.ofLp.1) := by abel
    conv_lhs => rw [h1, norm_add_sq_real]
    rw [h2, inner_neg_right, norm_neg]
    ring
  have hy_norm : ‖z.ofLp.2‖ ^ 2 - ‖z₀.ofLp.2‖ ^ 2 =
      ‖z.ofLp.2 - z₀.ofLp.2‖ ^ 2 - 2 * ⟪z₀.ofLp.2, z₀.ofLp.2 - z.ofLp.2⟫_ℝ := by
    have h1 : z.ofLp.2 = z₀.ofLp.2 + (z.ofLp.2 - z₀.ofLp.2) := by abel
    have h2 : z.ofLp.2 - z₀.ofLp.2 = -(z₀.ofLp.2 - z.ofLp.2) := by abel
    conv_lhs => rw [h1, norm_add_sq_real]
    rw [h2, inner_neg_right, norm_neg]
    ring
  have hsub_inner : ⟪w, z₀⟫_ℝ - ⟪w, z⟫_ℝ = ⟪w, z₀ - z⟫_ℝ := (inner_sub_right w z₀ z).symm
  have hd_scaled := congrArg (fun t ↦ α * (1 / 2) * t) hd_norm
  have hx_scaled := congrArg (fun t ↦ ε * (1 / 2) * t) hx_norm
  have hy_scaled := congrArg (fun t ↦ ε * (1 / 2) * t) hy_norm
  simp only [perturbedQuadObj_def]
  linarith

/-- `perturbedQuadObj α ε` is `ε`-strongly convex on `Set.univ` for `0 ≤ α` and `0 ≤ ε`. -/
theorem strongConvexOn_perturbedQuadObj {α ε : ℝ} (hα : 0 ≤ α) (_hε : 0 ≤ ε) :
    StrongConvexOn (Set.univ : Set (WithLp 2 (Y × Y))) ε (perturbedQuadObj α ε) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hcomb : ∀ u v : Y,
      ‖a • u + b • v‖ ^ 2 + a * b * ‖u - v‖ ^ 2 = a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 := by
    intro u v
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
      Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    have ha1 : a * a = a * (1 - b) := by
      calc a * a = a * (a + b - b) := by ring
        _ = a * (1 - b) := by rw [hab]
    have hb1 : b * b = b * (1 - a) := by
      calc b * b = b * (a + b - a) := by ring
        _ = b * (1 - a) := by rw [hab]
    calc (a * ‖u‖) ^ 2 + 2 * (a * (b * ⟪u, v⟫_ℝ)) + (b * ‖v‖) ^ 2 +
          a * b * (‖u‖ ^ 2 - 2 * ⟪u, v⟫_ℝ + ‖v‖ ^ 2)
        = (a * a + a * b) * ‖u‖ ^ 2 + (b * b + a * b) * ‖v‖ ^ 2 := by ring
      _ = a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 := by rw [ha1, hb1]; ring
  simp only [perturbedQuadObj_def, smul_eq_mul, WithLp.ofLp_add, WithLp.ofLp_smul,
    WithLp.ofLp_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
    Prod.snd_sub, WithLp.prod_norm_sq_eq_of_L2, WithLp.fst, WithLp.snd]
  have hd : a • x.ofLp.1 + b • y.ofLp.1 - (a • x.ofLp.2 + b • y.ofLp.2) =
      a • (x.ofLp.1 - x.ofLp.2) + b • (y.ofLp.1 - y.ofLp.2) := by module
  rw [hd]
  have hc0 := congrArg (fun t ↦ α * (1 / 2) * t)
    (hcomb (x.ofLp.1 - x.ofLp.2) (y.ofLp.1 - y.ofLp.2))
  have hc1 := congrArg (fun t ↦ ε * (1 / 2) * t) (hcomb x.ofLp.1 y.ofLp.1)
  have hc2 := congrArg (fun t ↦ ε * (1 / 2) * t) (hcomb x.ofLp.2 y.ofLp.2)
  have hnonneg : 0 ≤ α * (1 / 2) * (a * b * ‖(x.ofLp.1 - x.ofLp.2) - (y.ofLp.1 - y.ofLp.2)‖ ^ 2) :=
    mul_nonneg (mul_nonneg hα (by norm_num))
      (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _))
  linarith

/-- Proposition 4.3 (`\label{p:210211b}`): `perturbedQuadMax α ε w` is a global maximizer
of `z ↦ ⟪w, z⟫_ℝ - perturbedQuadObj α ε z` when `α > 0` and `ε > 0`. -/
theorem isMaxOn_perturbedQuadMax {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) (w : WithLp 2 (Y × Y)) :
    IsMaxOn (fun z ↦ ⟪w, z⟫_ℝ - perturbedQuadObj α ε z) Set.univ (perturbedQuadMax α ε w) := by
  rw [isMaxOn_iff]
  intro z _
  have hgap := perturbedQuadObj_gap_identity hα hε w z
  have hnonneg : 0 ≤
      α * (1 / 2) *
          ‖(z.ofLp.1 - z.ofLp.2) - ((perturbedQuadMax α ε w).ofLp.1 -
            (perturbedQuadMax α ε w).ofLp.2)‖ ^ 2 +
        ε * (1 / 2) * (‖z.ofLp.1 - (perturbedQuadMax α ε w).ofLp.1‖ ^ 2 +
          ‖z.ofLp.2 - (perturbedQuadMax α ε w).ofLp.2‖ ^ 2) := by
    positivity
  linarith

/-- Proposition 4.3 (`\label{p:210211b}`): `perturbedQuadMax α ε w` is the unique global
maximizer of `z ↦ ⟪w, z⟫_ℝ - perturbedQuadObj α ε z`. -/
theorem isMaxOn_perturbedQuadObj_iff {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (w z : WithLp 2 (Y × Y)) :
    IsMaxOn (fun z' ↦ ⟪w, z'⟫_ℝ - perturbedQuadObj α ε z') Set.univ z ↔
      z = perturbedQuadMax α ε w := by
  constructor
  · intro hzmax
    rw [isMaxOn_iff] at hzmax
    have h1 := hzmax (perturbedQuadMax α ε w) (mem_univ _)
    have hgap := perturbedQuadObj_gap_identity hα hε w z
    have ht1 : 0 ≤ α * (1 / 2) *
        ‖(z.ofLp.1 - z.ofLp.2) - ((perturbedQuadMax α ε w).ofLp.1 -
          (perturbedQuadMax α ε w).ofLp.2)‖ ^ 2 := by
      positivity
    have hε2 : 0 < ε * (1 / 2) := by positivity
    have ht2 : 0 ≤ ε * (1 / 2) * ‖z.ofLp.1 - (perturbedQuadMax α ε w).ofLp.1‖ ^ 2 := by
      positivity
    have ht3 : 0 ≤ ε * (1 / 2) * ‖z.ofLp.2 - (perturbedQuadMax α ε w).ofLp.2‖ ^ 2 := by
      positivity
    have hsq1 : ‖z.ofLp.1 - (perturbedQuadMax α ε w).ofLp.1‖ ^ 2 = 0 := by nlinarith
    have hsq2 : ‖z.ofLp.2 - (perturbedQuadMax α ε w).ofLp.2‖ ^ 2 = 0 := by nlinarith
    have heq1 : z.ofLp.1 = (perturbedQuadMax α ε w).ofLp.1 :=
      sub_eq_zero.mp (norm_eq_zero.mp
        (by nlinarith [norm_nonneg (z.ofLp.1 - (perturbedQuadMax α ε w).ofLp.1)]))
    have heq2 : z.ofLp.2 = (perturbedQuadMax α ε w).ofLp.2 :=
      sub_eq_zero.mp (norm_eq_zero.mp
        (by nlinarith [norm_nonneg (z.ofLp.2 - (perturbedQuadMax α ε w).ofLp.2)]))
    apply WithLp.ofLp_injective
    ext
    · exact heq1
    · exact heq2
  · rintro rfl
    exact isMaxOn_perturbedQuadMax hα hε w

/-- Existence and uniqueness of the global maximizer in Proposition 4.3 (`\label{p:210211b}`). -/
theorem existsUnique_isMaxOn_perturbedQuadObj {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (w : WithLp 2 (Y × Y)) :
    ∃! z : WithLp 2 (Y × Y),
      IsMaxOn (fun z' ↦ ⟪w, z'⟫_ℝ - perturbedQuadObj α ε z') Set.univ z :=
  ⟨perturbedQuadMax α ε w, isMaxOn_perturbedQuadMax hα hε w,
    fun z hz ↦ (isMaxOn_perturbedQuadObj_iff hα hε w z).mp hz⟩

end ArgmaxInner

end ArgmaxOperator

end Papers.arxiv_2102_13194
