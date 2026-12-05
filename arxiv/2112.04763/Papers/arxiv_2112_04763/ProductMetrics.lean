module

/- Source paper attribution (adapted work):
Title: Obstructions to extension of Wasserstein distances for variable masses
Authors: Luca Lombardini, Francesco Rossi
Source: arXiv:2112.04763 (https://arxiv.org/abs/2112.04763),
  Proc. Amer. Math. Soc. (2022), DOI: https://doi.org/10.1090/proc/16030
Copyright: Copyright (c) 2021-2022 Luca Lombardini and Francesco Rossi (retained under license).
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
  legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
Disclaimer of warranties: Provided as-is without warranties per Section 5 of CC BY 4.0.
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: No endorsement by the original authors or publisher is implied. -/

public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Order.IntermediateValue

import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Metrics on Product Spaces

This file formalizes Section 2 (`Gen_Sec`) of Luca Lombardini and Francesco Rossi,
*Obstructions to extension of Wasserstein distances for variable masses* (`arXiv:2112.04763`),
establishing rigidity and extension obstructions for metrics on product spaces $X \times Y$ and
pointed extensions $\{0\} \cup (\mathbb{R}_{>0} \times Y)$ whose restriction to each fiber
$\{x\} \times Y$ is a positive scalar multiple $f(x) d_Y$ of $d_Y$.

## Main declarations

- `Papers.arxiv_2112_04763.abs_sub_mul_dist_le_of_fiber_metric`: local oscillation estimate
  $|f(x_1) - f(x_2)| \, d_Y(y_1, y_2) \le 4 C$ on a ball where vertical distances are bounded by
  $C$.
- `Papers.arxiv_2112_04763.exists_const_scaling_of_fiber_metric_unbounded`: on a connected metric
  space $X$ and an unbounded metric space $Y$, any metric on $X \times Y$ scaling fibers by
  $f : X \to \mathbb{R}_{>0}$ with locally uniformly bounded vertical distances must have constant
  scaling $f \equiv \lambda$.
- `Papers.arxiv_2112_04763.scaledAddProdDist`, `Papers.arxiv_2112_04763.scaledAddProdMetricSpace`:
  additive product metric $d_X(x_1, x_2) + \lambda d_Y(y_1, y_2)$ with constant scaling
  $\lambda > 0$.
- `Papers.arxiv_2112_04763.discreteFiberDist`, `Papers.arxiv_2112_04763.discreteFiberMetricSpace`:
  bounded-diameter fiber-scaled metric with non-constant bounded scaling $f$, together with an
  explicit non-constant witness on $\mathbb{R} \times [0, 1]$.
- `Papers.arxiv_2112_04763.minScalingProdDist`,
  `Papers.arxiv_2112_04763.minScalingProdMetricSpace`: product metric
  $|x_1 - x_2| + \min\{f(x_1), f(x_2)\} d_Y(y_1, y_2)$ on $\mathbb{R}_{>0} \times Y$ for bounded
  $Y$ and monotone Lipschitz $f$ with Lipschitz constant at most $1 / \mathrm{diam}(Y)$.
- `Papers.arxiv_2112_04763.ediam_lt_top_of_tendsto_zero_two_points`: if a metric on
  $\{0\} \cup (\mathbb{R}_{>0} \times Y)$ restricts to a locally vertically bounded fiber-scaled
  metric on $\mathbb{R}_{>0} \times Y$ and sends $(x, p_i) \to 0$ as $x \searrow 0$ for two
  distinct points $p_1 \ne p_2 \in Y$, then $\mathrm{ediam}(Y) < \infty$.
- `Papers.arxiv_2112_04763.ediam_lt_top_and_diam_le_of_fiber_and_bounded_zero`: if a metric on
  $\{0\} \cup (\mathbb{R}_{>0} \times Y)$ scales a single fiber $\{x_0\} \times Y$ by
  $\lambda_0 > 0$ and has $\sup_{y \in Y} d((x_0, y), 0) \le \Lambda$, then
  $\mathrm{ediam}(Y) < \infty$ and $\mathrm{diam}(Y) \le 2\Lambda / \lambda_0$.
- `Papers.arxiv_2112_04763.minScalingProdWithZeroDist`,
  `Papers.arxiv_2112_04763.minScalingProdWithZeroMetricSpace`: extension of
  `Papers.arxiv_2112_04763.minScalingProdMetricSpace` to $\{0\} \cup (\mathbb{R}_{>0} \times Y)$
  when $f(x) \to 0$ as $x \searrow 0$.

## Source correspondence

- `\label{Teo1}`: `Papers.arxiv_2112_04763.abs_sub_mul_dist_le_of_fiber_metric`,
  `Papers.arxiv_2112_04763.exists_const_scaling_of_fiber_metric_unbounded`
- Product metric example (Section 2, lines 277–281): `Papers.arxiv_2112_04763.scaledAddProdDist`,
  `Papers.arxiv_2112_04763.scaledAddProdMetricSpace`,
  `Papers.arxiv_2112_04763.scaledAddProdMetricSpace_fiber`,
  `Papers.arxiv_2112_04763.scaledAddProdMetricSpace_unif`
- Bounded-diameter discrete-fiber remark (Section 2, lines 285–296):
  `Papers.arxiv_2112_04763.discreteFiberDist`,
  `Papers.arxiv_2112_04763.discreteFiberMetricSpace`,
  `Papers.arxiv_2112_04763.discreteFiberMetricSpace_fiber`,
  `Papers.arxiv_2112_04763.discreteFiberMetricSpace_unif`,
  `Papers.arxiv_2112_04763.exists_nonconst_discreteFiberMetricSpace`
- `\label{bded_prop}`: `Papers.arxiv_2112_04763.minScalingProdDist`,
  `Papers.arxiv_2112_04763.lip_mul_diam_iff_div_le`,
  `Papers.arxiv_2112_04763.minScalingProdMetricSpace`,
  `Papers.arxiv_2112_04763.minScalingProdMetricSpace_fiber`,
  `Papers.arxiv_2112_04763.minScalingProdMetricSpace_unif_lip`
- `\label{cor_to0}`: `Papers.arxiv_2112_04763.ediam_lt_top_of_tendsto_zero_two_points`,
  `Papers.arxiv_2112_04763.isBounded_univ_of_tendsto_zero_two_points`
- `\label{bded_lem}`: `Papers.arxiv_2112_04763.ediam_lt_top_and_diam_le_of_fiber_and_bounded_zero`
- `\label{bded_rmk}`: `Papers.arxiv_2112_04763.minScalingProdWithZeroDist`,
  `Papers.arxiv_2112_04763.minScalingProdWithZeroMetricSpace`
-/

open Set Filter Bornology
open scoped Topology

namespace Papers.arxiv_2112_04763

@[expose] public section

/-! ### Rigidity of fiber-scaled product metrics -/

section FiberRigidity

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- Quantitative local oscillation bound for a fiber-scaled product metric: if `dM` scales each
fiber `{x} × Y` by `f x` and satisfies `dM (x₀, y) (x, y) ≤ C` for `x ∈ ball x₀ r` and all `y`,
then `|f x₁ - f x₂| * dist y₁ y₂ ≤ 4 * C` for all `x₁, x₂ ∈ ball x₀ r` and `y₁, y₂ : Y`. -/
theorem abs_sub_mul_dist_le_of_fiber_metric (dM : MetricSpace (X × Y)) (f : X → ℝ)
    (x₀ : X) (r C : ℝ)
    (h_fiber : ∀ x y₁ y₂, dM.dist (x, y₁) (x, y₂) = f x * dist y₁ y₂)
    (h_unif : ∀ x ∈ Metric.ball x₀ r, ∀ y : Y, dM.dist (x₀, y) (x, y) ≤ C) :
    ∀ x₁ ∈ Metric.ball x₀ r, ∀ x₂ ∈ Metric.ball x₀ r, ∀ y₁ y₂ : Y,
      |f x₁ - f x₂| * dist y₁ y₂ ≤ 4 * C := by
  intro x₁ hx₁ x₂ hx₂ y₁ y₂
  have h_vert : ∀ u ∈ Metric.ball x₀ r, ∀ v ∈ Metric.ball x₀ r, ∀ y : Y,
      dM.dist (u, y) (v, y) ≤ 2 * C := by
    intro u hu v hv y
    have h1 := dM.dist_triangle (u, y) (x₀, y) (v, y)
    have h2 : dM.dist (u, y) (x₀, y) ≤ C := by
      rw [dM.dist_comm]
      exact h_unif u hu y
    have h3 : dM.dist (x₀, y) (v, y) ≤ C := h_unif v hv y
    linarith
  have h_one_side : ∀ u ∈ Metric.ball x₀ r, ∀ v ∈ Metric.ball x₀ r,
      (f u - f v) * dist y₁ y₂ ≤ 4 * C := by
    intro u hu v hv
    have h_tri1 := dM.dist_triangle (u, y₁) (v, y₁) (u, y₂)
    have h_tri2 := dM.dist_triangle (v, y₁) (v, y₂) (u, y₂)
    have h_f1 : dM.dist (u, y₁) (u, y₂) = f u * dist y₁ y₂ := h_fiber u y₁ y₂
    have h_f2 : dM.dist (v, y₁) (v, y₂) = f v * dist y₁ y₂ := h_fiber v y₁ y₂
    have h_v1 : dM.dist (u, y₁) (v, y₁) ≤ 2 * C := h_vert u hu v hv y₁
    have h_v2 : dM.dist (v, y₂) (u, y₂) ≤ 2 * C := h_vert v hv u hu y₂
    linarith
  have h_pos : (f x₁ - f x₂) * dist y₁ y₂ ≤ 4 * C := h_one_side x₁ hx₁ x₂ hx₂
  have h_neg : -(f x₁ - f x₂) * dist y₁ y₂ ≤ 4 * C := by
    have h := h_one_side x₂ hx₂ x₁ hx₁
    linarith
  rcases le_or_gt 0 (f x₁ - f x₂) with hle | hlt
  · rw [abs_of_nonneg hle]
    exact h_pos
  · rw [abs_of_neg hlt]
    exact h_neg

/-- If `X` is a preconnected metric space, `Y` is an unbounded metric space, and `dM` is a metric
on `X × Y` whose restriction to each fiber `{x} × Y` equals `f x * dist` with locally uniformly
bounded vertical distances, then the scaling function `f` is globally constant. -/
theorem exists_const_scaling_of_fiber_metric_unbounded [PreconnectedSpace X]
    (dM : MetricSpace (X × Y)) (f : X → ℝ) (hf_pos : ∀ x, 0 < f x)
    (h_fiber : ∀ x y₁ y₂, dM.dist (x, y₁) (x, y₂) = f x * dist y₁ y₂)
    (h_unif : ∀ x₀ : X, ∃ r > 0, ∃ C > 0,
      ∀ x ∈ Metric.ball x₀ r, ∀ y : Y, dM.dist (x₀, y) (x, y) ≤ C)
    (hY : Metric.ediam (Set.univ : Set Y) = ⊤) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ x : X, f x = lam := by
  by_cases hX : Nonempty X
  · obtain ⟨x_base⟩ := hX
    have h_loc_const : IsLocallyConstant f := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro x₀
      obtain ⟨r, hr, C, _hC, hbound⟩ := h_unif x₀
      filter_upwards [Metric.ball_mem_nhds x₀ hr] with x hx
      by_contra hne
      have hdiff_pos : 0 < |f x - f x₀| := abs_pos.mpr (sub_ne_zero.mpr hne)
      have h_dist_bdd : ∀ y₁ ∈ (Set.univ : Set Y), ∀ y₂ ∈ (Set.univ : Set Y),
          dist y₁ y₂ ≤ (4 * C) / |f x - f x₀| := by
        intro y₁ _ y₂ _
        have h_est := abs_sub_mul_dist_le_of_fiber_metric dM f x₀ r C h_fiber hbound
          x hx x₀ (Metric.mem_ball_self hr) y₁ y₂
        exact (le_div_iff₀' hdiff_pos).mpr h_est
      have h_ediam_le : Metric.ediam (Set.univ : Set Y) ≤
          ENNReal.ofReal ((4 * C) / |f x - f x₀|) :=
        Metric.ediam_le_of_forall_dist_le h_dist_bdd
      have h_ne_top : Metric.ediam (Set.univ : Set Y) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top h_ediam_le
      exact h_ne_top hY
    refine ⟨f x_base, hf_pos x_base, fun x ↦ ?_⟩
    exact h_loc_const.apply_eq_of_preconnectedSpace x x_base
  · refine ⟨1, one_pos, fun x ↦ ?_⟩
    exact (hX ⟨x⟩).elim

end FiberRigidity

/-! ### Additive scaled product metric -/

section ScaledAddProd

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- Additive product distance `dist p.1 q.1 + lam * dist p.2 q.2` on `X × Y`. -/
def scaledAddProdDist (lam : ℝ) (p q : X × Y) : ℝ :=
  dist p.1 q.1 + lam * dist p.2 q.2

lemma scaledAddProdDist_def (lam : ℝ) (p q : X × Y) :
    scaledAddProdDist lam p q = dist p.1 q.1 + lam * dist p.2 q.2 := rfl

@[simp]
lemma scaledAddProdDist_self (lam : ℝ) (p : X × Y) :
    scaledAddProdDist lam p p = 0 := by
  simp [scaledAddProdDist]

lemma scaledAddProdDist_comm (lam : ℝ) (p q : X × Y) :
    scaledAddProdDist lam p q = scaledAddProdDist lam q p := by
  simp only [scaledAddProdDist, dist_comm]

lemma scaledAddProdDist_triangle (lam : ℝ) (hlam : 0 ≤ lam) (p q r : X × Y) :
    scaledAddProdDist lam p r ≤ scaledAddProdDist lam p q + scaledAddProdDist lam q r := by
  simp only [scaledAddProdDist]
  have h1 := dist_triangle p.1 q.1 r.1
  have h2 := mul_le_mul_of_nonneg_left (dist_triangle p.2 q.2 r.2) hlam
  linarith

/-- Metric space structure on `X × Y` given by the additive scaled product distance
`dist p.1 q.1 + lam * dist p.2 q.2` for `lam > 0`. -/
@[instance_reducible]
noncomputable def scaledAddProdMetricSpace (lam : ℝ) (hlam : 0 < lam) : MetricSpace (X × Y) where
  dist := scaledAddProdDist lam
  dist_self := scaledAddProdDist_self lam
  dist_comm := scaledAddProdDist_comm lam
  dist_triangle := scaledAddProdDist_triangle lam hlam.le
  eq_of_dist_eq_zero := by
    intro p q h
    simp only [scaledAddProdDist] at h
    have h1 : 0 ≤ dist p.1 q.1 := dist_nonneg
    have h2 : 0 ≤ lam * dist p.2 q.2 := mul_nonneg hlam.le dist_nonneg
    have hd1 : dist p.1 q.1 = 0 := by linarith
    have hd2 : lam * dist p.2 q.2 = 0 := by linarith
    have hd2' : dist p.2 q.2 = 0 := (mul_eq_zero.mp hd2).resolve_left hlam.ne'
    exact Prod.ext (dist_eq_zero.mp hd1) (dist_eq_zero.mp hd2')

@[simp]
lemma scaledAddProdMetricSpace_dist (lam : ℝ) (hlam : 0 < lam) (p q : X × Y) :
    (scaledAddProdMetricSpace (X := X) (Y := Y) lam hlam).dist p q =
      dist p.1 q.1 + lam * dist p.2 q.2 := rfl

/-- The additive scaled product metric scales every fiber `{x} × Y` by the constant `lam`. -/
theorem scaledAddProdMetricSpace_fiber (lam : ℝ) (hlam : 0 < lam) (x : X) (y₁ y₂ : Y) :
    (scaledAddProdMetricSpace (X := X) (Y := Y) lam hlam).dist (x, y₁) (x, y₂) =
      lam * dist y₁ y₂ := by
  simp

/-- The additive scaled product metric satisfies the local uniform vertical boundedness condition
with `r = 1` and `C = 1`. -/
theorem scaledAddProdMetricSpace_unif (lam : ℝ) (hlam : 0 < lam) (x₀ : X) :
    ∃ r > 0, ∃ C > 0, ∀ x ∈ Metric.ball x₀ r, ∀ y : Y,
      (scaledAddProdMetricSpace (X := X) (Y := Y) lam hlam).dist (x₀, y) (x, y) ≤ C := by
  refine ⟨1, one_pos, 1, one_pos, fun x hx y ↦ ?_⟩
  simp only [scaledAddProdMetricSpace_dist, dist_self, mul_zero, add_zero]
  rw [dist_comm]
  exact (Metric.mem_ball.mp hx).le

end ScaledAddProd

/-! ### Discrete-fiber metric on bounded spaces with non-constant scaling -/

section DiscreteFiber

section DistDef

variable {X Y : Type*} [MetricSpace Y]

/-- Distance function on `X × Y` scaling fibers `{x} × Y` by `f x` and assigning the constant
inter-fiber distance `(sSup (Set.range f)) * Metric.diam Set.univ` between distinct fibers. -/
noncomputable def discreteFiberDist (f : X → ℝ) (p q : X × Y) : ℝ :=
  by
    classical
    exact if p.1 = q.1 then f p.1 * dist p.2 q.2
      else sSup (Set.range f) * Metric.diam (Set.univ : Set Y)

lemma discreteFiberDist_def (f : X → ℝ) (p q : X × Y) :
    discreteFiberDist f p q =
      (by classical
        exact if p.1 = q.1 then f p.1 * dist p.2 q.2
          else sSup (Set.range f) * Metric.diam (Set.univ : Set Y)) := rfl

@[simp]
lemma discreteFiberDist_eq (f : X → ℝ) (x : X) (y₁ y₂ : Y) :
    discreteFiberDist f (x, y₁) (x, y₂) = f x * dist y₁ y₂ := by
  classical
  simp [discreteFiberDist]

@[simp]
lemma discreteFiberDist_ne (f : X → ℝ) {x₁ x₂ : X} (hne : x₁ ≠ x₂) (y₁ y₂ : Y) :
    discreteFiberDist f (x₁, y₁) (x₂, y₂) =
      sSup (Set.range f) * Metric.diam (Set.univ : Set Y) := by
  classical
  simp [discreteFiberDist, hne]

/-- Metric space structure on `X × Y` induced by `discreteFiberDist f` when `Y` is bounded with
positive diameter and `f : X → ℝ` is positive and bounded above. -/
@[instance_reducible]
noncomputable def discreteFiberMetricSpace (f : X → ℝ)
    (hY_bdd : Bornology.IsBounded (Set.univ : Set Y))
    (hY_diam : 0 < Metric.diam (Set.univ : Set Y))
    (hf_pos : ∀ x, 0 < f x) (hf_bdd : BddAbove (Set.range f)) :
    MetricSpace (X × Y) where
  dist := discreteFiberDist f
  dist_self p := by
    classical
    simp [discreteFiberDist]
  dist_comm p q := by
    classical
    by_cases h : p.1 = q.1
    · simp [discreteFiberDist, h, dist_comm]
    · have h' : q.1 ≠ p.1 := Ne.symm h
      simp [discreteFiberDist, h, h']
  dist_triangle p q r := by
    rcases p with ⟨x₁, y₁⟩
    rcases q with ⟨x₂, y₂⟩
    rcases r with ⟨x₃, y₃⟩
    have hf_le_sup : ∀ x : X, f x ≤ sSup (Set.range f) :=
      fun x ↦ le_csSup hf_bdd ⟨x, rfl⟩
    have h_sup_pos : 0 < sSup (Set.range f) :=
      lt_of_lt_of_le (hf_pos x₁) (hf_le_sup x₁)
    have h_M_nonneg : 0 ≤ sSup (Set.range f) * Metric.diam (Set.univ : Set Y) :=
      mul_nonneg h_sup_pos.le hY_diam.le
    have h_dist_le_M : ∀ x : X, ∀ a b : Y,
        f x * dist a b ≤ sSup (Set.range f) * Metric.diam (Set.univ : Set Y) := fun x a b ↦
      mul_le_mul (hf_le_sup x)
        (Metric.dist_le_diam_of_mem hY_bdd (Set.mem_univ a) (Set.mem_univ b))
        dist_nonneg h_sup_pos.le
    by_cases h13 : x₁ = x₃
    · subst h13
      by_cases h12 : x₁ = x₂
      · subst h12
        rw [discreteFiberDist_eq, discreteFiberDist_eq, discreteFiberDist_eq]
        have h_tri := mul_le_mul_of_nonneg_left (dist_triangle y₁ y₂ y₃) (hf_pos x₁).le
        linarith
      · have h21 : x₂ ≠ x₁ := Ne.symm h12
        rw [discreteFiberDist_eq, discreteFiberDist_ne f h12, discreteFiberDist_ne f h21]
        linarith [h_dist_le_M x₁ y₁ y₃]
    · by_cases h12 : x₁ = x₂
      · subst h12
        rw [discreteFiberDist_ne f h13, discreteFiberDist_eq, discreteFiberDist_ne f h13]
        have h_nn : 0 ≤ f x₁ * dist y₁ y₂ := mul_nonneg (hf_pos x₁).le dist_nonneg
        linarith
      · by_cases h23 : x₂ = x₃
        · subst h23
          rw [discreteFiberDist_ne f h13, discreteFiberDist_ne f h12, discreteFiberDist_eq]
          have h_nn : 0 ≤ f x₂ * dist y₂ y₃ := mul_nonneg (hf_pos x₂).le dist_nonneg
          linarith
        · rw [discreteFiberDist_ne f h13, discreteFiberDist_ne f h12, discreteFiberDist_ne f h23]
          linarith
  eq_of_dist_eq_zero := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
    by_cases h1 : x₁ = x₂
    · subst h1
      rw [discreteFiberDist_eq] at h
      have h2 : dist y₁ y₂ = 0 := (mul_eq_zero.mp h).resolve_left (hf_pos x₁).ne'
      exact Prod.ext rfl (dist_eq_zero.mp h2)
    · rw [discreteFiberDist_ne f h1] at h
      have h_sup_pos : 0 < sSup (Set.range f) :=
        lt_of_lt_of_le (hf_pos x₁) (le_csSup hf_bdd ⟨x₁, rfl⟩)
      exact absurd h (mul_pos h_sup_pos hY_diam).ne'

@[simp]
lemma discreteFiberMetricSpace_dist (f : X → ℝ)
    (hY_bdd : Bornology.IsBounded (Set.univ : Set Y))
    (hY_diam : 0 < Metric.diam (Set.univ : Set Y))
    (hf_pos : ∀ x, 0 < f x) (hf_bdd : BddAbove (Set.range f)) (p q : X × Y) :
    (discreteFiberMetricSpace f hY_bdd hY_diam hf_pos hf_bdd).dist p q =
      discreteFiberDist f p q := rfl

/-- The discrete-fiber metric scales every fiber `{x} × Y` by `f x`. -/
theorem discreteFiberMetricSpace_fiber (f : X → ℝ)
    (hY_bdd : Bornology.IsBounded (Set.univ : Set Y))
    (hY_diam : 0 < Metric.diam (Set.univ : Set Y))
    (hf_pos : ∀ x, 0 < f x) (hf_bdd : BddAbove (Set.range f)) (x : X) (y₁ y₂ : Y) :
    (discreteFiberMetricSpace f hY_bdd hY_diam hf_pos hf_bdd).dist (x, y₁) (x, y₂) =
      f x * dist y₁ y₂ := by
  simp

end DistDef

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- The discrete-fiber metric satisfies the uniform vertical boundedness condition globally
(hence locally around every `x₀ : X`). -/
theorem discreteFiberMetricSpace_unif (f : X → ℝ)
    (hY_bdd : Bornology.IsBounded (Set.univ : Set Y))
    (hY_diam : 0 < Metric.diam (Set.univ : Set Y))
    (hf_pos : ∀ x, 0 < f x) (hf_bdd : BddAbove (Set.range f)) (x₀ : X) :
    ∃ r > 0, ∃ C > 0, ∀ x ∈ Metric.ball x₀ r, ∀ y : Y,
      (discreteFiberMetricSpace f hY_bdd hY_diam hf_pos hf_bdd).dist (x₀, y) (x, y) ≤ C := by
  have h_sup_pos : 0 < sSup (Set.range f) :=
    lt_of_lt_of_le (hf_pos x₀) (le_csSup hf_bdd ⟨x₀, rfl⟩)
  refine ⟨1, one_pos, sSup (Set.range f) * Metric.diam (Set.univ : Set Y),
    mul_pos h_sup_pos hY_diam, fun x _ y ↦ ?_⟩
  by_cases h : x₀ = x
  · subst h
    simp only [discreteFiberMetricSpace_dist, discreteFiberDist_eq, dist_self, mul_zero]
    exact (mul_pos h_sup_pos hY_diam).le
  · simp only [discreteFiberMetricSpace_dist, discreteFiberDist_ne f h, le_refl]

/-- Explicit non-constant witness on `ℝ × Set.Icc (0 : ℝ) 1` showing that the unboundedness
hypothesis on `Y` in `exists_const_scaling_of_fiber_metric_unbounded` is necessary. -/
theorem exists_nonconst_discreteFiberMetricSpace :
    ∃ (dM : MetricSpace (ℝ × Set.Icc (0 : ℝ) 1)) (f : ℝ → ℝ),
      (∀ x, 0 < f x) ∧
      (∀ x y₁ y₂, dM.dist (x, y₁) (x, y₂) = f x * dist y₁ y₂) ∧
      (∀ x₀ : ℝ, ∃ r > 0, ∃ C > 0,
        ∀ x ∈ Metric.ball x₀ r, ∀ y : Set.Icc (0 : ℝ) 1, dM.dist (x₀, y) (x, y) ≤ C) ∧
      ¬∃ lam : ℝ, ∀ x : ℝ, f x = lam := by
  let f : ℝ → ℝ := fun x ↦ 1 + 1 / (1 + x ^ 2)
  have hf_pos : ∀ x : ℝ, 0 < f x := fun x ↦ by
    have hdenom : 0 < 1 + x ^ 2 := by positivity
    have hfrac : 0 < 1 / (1 + x ^ 2) := div_pos one_pos hdenom
    linarith
  have hf_bdd : BddAbove (Set.range f) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨x, rfl⟩
    have h1 : (1 : ℝ) ≤ 1 + x ^ 2 := by nlinarith
    have hfrac : 1 / (1 + x ^ 2) ≤ 1 := (div_le_one (by positivity)).mpr h1
    change 1 + 1 / (1 + x ^ 2) ≤ 2
    linarith
  have hY_bdd : Bornology.IsBounded (Set.univ : Set (Set.Icc (0 : ℝ) 1)) := by
    rw [Metric.isBounded_iff]
    refine ⟨1, fun y₁ _ y₂ _ ↦ ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq, abs_le]
    constructor <;> linarith [y₁.2.1, y₁.2.2, y₂.2.1, y₂.2.2]
  have hY_diam : 0 < Metric.diam (Set.univ : Set (Set.Icc (0 : ℝ) 1)) := by
    let y₀ : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
    let y₁ : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
    have hdist : dist y₀ y₁ = 1 := by
      simp [y₀, y₁, Subtype.dist_eq, Real.dist_eq]
    have hle : dist y₀ y₁ ≤ Metric.diam (Set.univ : Set (Set.Icc (0 : ℝ) 1)) :=
      Metric.dist_le_diam_of_mem hY_bdd (Set.mem_univ y₀) (Set.mem_univ y₁)
    linarith
  refine ⟨discreteFiberMetricSpace (X := ℝ) f hY_bdd hY_diam hf_pos hf_bdd, f, hf_pos,
    discreteFiberMetricSpace_fiber (X := ℝ) f hY_bdd hY_diam hf_pos hf_bdd,
    discreteFiberMetricSpace_unif (X := ℝ) f hY_bdd hY_diam hf_pos hf_bdd, ?_⟩
  rintro ⟨lam, hlam⟩
  have h0 : f 0 = lam := hlam 0
  have h1 : f 1 = lam := hlam 1
  have h01 : f 0 = f 1 := h0.trans h1.symm
  norm_num [f] at h01

end DiscreteFiber

/-! ### Minimum-scaling product metric on `ℝ_{>0} × Y` -/

section MinScalingProd

variable {Y : Type*} [MetricSpace Y]

/-- Product distance `|(p.1 : ℝ) - q.1| + min (f p.1) (f q.1) * dist p.2 q.2` on
`Set.Ioi (0 : ℝ) × Y`. -/
def minScalingProdDist (f : Set.Ioi (0 : ℝ) → ℝ) (p q : Set.Ioi (0 : ℝ) × Y) : ℝ :=
  |(p.1 : ℝ) - q.1| + min (f p.1) (f q.1) * dist p.2 q.2

lemma minScalingProdDist_def (f : Set.Ioi (0 : ℝ) → ℝ) (p q : Set.Ioi (0 : ℝ) × Y) :
    minScalingProdDist f p q = |(p.1 : ℝ) - q.1| + min (f p.1) (f q.1) * dist p.2 q.2 := rfl

@[simp]
lemma minScalingProdDist_self (f : Set.Ioi (0 : ℝ) → ℝ) (p : Set.Ioi (0 : ℝ) × Y) :
    minScalingProdDist f p p = 0 := by
  simp [minScalingProdDist]

lemma minScalingProdDist_comm (f : Set.Ioi (0 : ℝ) → ℝ) (p q : Set.Ioi (0 : ℝ) × Y) :
    minScalingProdDist f p q = minScalingProdDist f q p := by
  simp only [minScalingProdDist, abs_sub_comm, min_comm, dist_comm]

/-- Equivalence between the cleared-denominator Lipschitz condition
`|f x₁ - f x₂| * Metric.diam Set.univ ≤ |(x₁ : ℝ) - x₂|` and the quotient form
`|f x₁ - f x₂| / |(x₁ : ℝ) - x₂| ≤ 1 / Metric.diam Set.univ` when `0 < Metric.diam Set.univ`. -/
theorem lip_mul_diam_iff_div_le (f : Set.Ioi (0 : ℝ) → ℝ)
    (hY_diam : 0 < Metric.diam (Set.univ : Set Y)) :
    (∀ x₁ x₂ : Set.Ioi (0 : ℝ),
        |f x₁ - f x₂| * Metric.diam (Set.univ : Set Y) ≤ |(x₁ : ℝ) - x₂|) ↔
      (∀ x₁ x₂ : Set.Ioi (0 : ℝ), x₁ ≠ x₂ →
        |f x₁ - f x₂| / |(x₁ : ℝ) - x₂| ≤ 1 / Metric.diam (Set.univ : Set Y)) := by
  constructor
  · intro h x₁ x₂ hne
    have hpos : 0 < |(x₁ : ℝ) - x₂| :=
      abs_pos.mpr (sub_ne_zero.mpr (fun heq ↦ hne (Subtype.ext heq)))
    rw [div_le_div_iff₀ hpos hY_diam, one_mul]
    exact h x₁ x₂
  · intro h x₁ x₂
    by_cases hne : x₁ = x₂
    · subst hne
      simp
    · have hpos : 0 < |(x₁ : ℝ) - x₂| :=
        abs_pos.mpr (sub_ne_zero.mpr (fun heq ↦ hne (Subtype.ext heq)))
      have hdiv := h x₁ x₂ hne
      rw [div_le_div_iff₀ hpos hY_diam, one_mul] at hdiv
      exact hdiv

private lemma minScalingProdDist_triangle_of_le (hY : Bornology.IsBounded (Set.univ : Set Y))
    (f : Set.Ioi (0 : ℝ) → ℝ) (hf_pos : ∀ x, 0 < f x) (hf_mono : Monotone f)
    (hf_lip : ∀ x₁ x₂ : Set.Ioi (0 : ℝ),
      |f x₁ - f x₂| * Metric.diam (Set.univ : Set Y) ≤ |(x₁ : ℝ) - x₂|)
    {x₁ x₂ x₃ : Set.Ioi (0 : ℝ)} (h12 : x₁ ≤ x₂) (y₁ y₂ y₃ : Y) :
    minScalingProdDist f (x₁, y₁) (x₂, y₂) ≤
      minScalingProdDist f (x₁, y₁) (x₃, y₃) + minScalingProdDist f (x₃, y₃) (x₂, y₂) := by
  have h12_val : (x₁ : ℝ) ≤ x₂ := h12
  have hf12 : min (f x₁) (f x₂) = f x₁ := min_eq_left (hf_mono h12)
  have h_lhs : minScalingProdDist f (x₁, y₁) (x₂, y₂) =
      ((x₂ : ℝ) - x₁) + f x₁ * dist y₁ y₂ := by
    simp only [minScalingProdDist, hf12, abs_sub_comm (x₁ : ℝ) x₂,
      abs_of_nonneg (sub_nonneg.mpr h12_val)]
  rw [h_lhs]
  rcases le_or_gt x₁ x₃ with h13 | h31
  · have hf1_le_13 : f x₁ ≤ min (f x₁) (f x₃) := le_min le_rfl (hf_mono h13)
    have hf1_le_32 : f x₁ ≤ min (f x₃) (f x₂) := le_min (hf_mono h13) (hf_mono h12)
    have h_abs : (x₂ : ℝ) - x₁ ≤ |(x₁ : ℝ) - x₃| + |(x₃ : ℝ) - x₂| := by
      calc (x₂ : ℝ) - x₁ = ((x₃ : ℝ) - x₁) + ((x₂ : ℝ) - x₃) := by ring
        _ ≤ |(x₃ : ℝ) - x₁| + |(x₂ : ℝ) - x₃| := add_le_add (le_abs_self _) (le_abs_self _)
        _ = |(x₁ : ℝ) - x₃| + |(x₃ : ℝ) - x₂| := by rw [abs_sub_comm, abs_sub_comm (x₂ : ℝ) x₃]
    have h_d1 : f x₁ * dist y₁ y₃ ≤ min (f x₁) (f x₃) * dist y₁ y₃ :=
      mul_le_mul_of_nonneg_right hf1_le_13 dist_nonneg
    have h_d2 : f x₁ * dist y₃ y₂ ≤ min (f x₃) (f x₂) * dist y₃ y₂ :=
      mul_le_mul_of_nonneg_right hf1_le_32 dist_nonneg
    have h_triY := mul_le_mul_of_nonneg_left (dist_triangle y₁ y₃ y₂) (hf_pos x₁).le
    simp only [minScalingProdDist]
    linarith
  · have h31_le : x₃ ≤ x₁ := h31.le
    have h32_le : x₃ ≤ x₂ := h31_le.trans h12
    have h31_val : (x₃ : ℝ) ≤ x₁ := h31_le
    have h32_val : (x₃ : ℝ) ≤ x₂ := h32_le
    have hf13 : min (f x₁) (f x₃) = f x₃ := min_eq_right (hf_mono h31_le)
    have hf32 : min (f x₃) (f x₂) = f x₃ := min_eq_left (hf_mono h32_le)
    have h_rhs1 : minScalingProdDist f (x₁, y₁) (x₃, y₃) =
        ((x₁ : ℝ) - x₃) + f x₃ * dist y₁ y₃ := by
      simp only [minScalingProdDist, hf13, abs_of_nonneg (sub_nonneg.mpr h31_val)]
    have h_rhs2 : minScalingProdDist f (x₃, y₃) (x₂, y₂) =
        ((x₂ : ℝ) - x₃) + f x₃ * dist y₃ y₂ := by
      simp only [minScalingProdDist, hf32, abs_sub_comm (x₃ : ℝ) x₂,
        abs_of_nonneg (sub_nonneg.mpr h32_val)]
    rw [h_rhs1, h_rhs2]
    have h_triY : f x₃ * dist y₁ y₂ ≤ f x₃ * (dist y₁ y₃ + dist y₃ y₂) :=
      mul_le_mul_of_nonneg_left (dist_triangle y₁ y₃ y₂) (hf_pos x₃).le
    have h_diff_nonneg : 0 ≤ f x₁ - f x₃ := sub_nonneg.mpr (hf_mono h31_le)
    have h_diam : dist y₁ y₂ ≤ Metric.diam (Set.univ : Set Y) :=
      Metric.dist_le_diam_of_mem hY (Set.mem_univ y₁) (Set.mem_univ y₂)
    have h_lip_bound : (f x₁ - f x₃) * dist y₁ y₂ ≤ (x₁ : ℝ) - x₃ := by
      calc (f x₁ - f x₃) * dist y₁ y₂
          ≤ (f x₁ - f x₃) * Metric.diam (Set.univ : Set Y) :=
            mul_le_mul_of_nonneg_left h_diam h_diff_nonneg
        _ = |f x₁ - f x₃| * Metric.diam (Set.univ : Set Y) := by
            rw [abs_of_nonneg h_diff_nonneg]
        _ ≤ |(x₁ : ℝ) - x₃| := hf_lip x₁ x₃
        _ = (x₁ : ℝ) - x₃ := abs_of_nonneg (sub_nonneg.mpr h31_val)
    linarith

lemma minScalingProdDist_triangle (hY : Bornology.IsBounded (Set.univ : Set Y))
    (f : Set.Ioi (0 : ℝ) → ℝ) (hf_pos : ∀ x, 0 < f x) (hf_mono : Monotone f)
    (hf_lip : ∀ x₁ x₂ : Set.Ioi (0 : ℝ),
      |f x₁ - f x₂| * Metric.diam (Set.univ : Set Y) ≤ |(x₁ : ℝ) - x₂|)
    (p q r : Set.Ioi (0 : ℝ) × Y) :
    minScalingProdDist f p r ≤ minScalingProdDist f p q + minScalingProdDist f q r := by
  rcases p with ⟨x₁, y₁⟩
  rcases q with ⟨x₃, y₃⟩
  rcases r with ⟨x₂, y₂⟩
  rcases le_total x₁ x₂ with h12 | h21
  · exact minScalingProdDist_triangle_of_le hY f hf_pos hf_mono hf_lip h12 y₁ y₂ y₃
  · rw [minScalingProdDist_comm f (x₁, y₁) (x₂, y₂),
      minScalingProdDist_comm f (x₁, y₁) (x₃, y₃),
      minScalingProdDist_comm f (x₃, y₃) (x₂, y₂), add_comm]
    exact minScalingProdDist_triangle_of_le hY f hf_pos hf_mono hf_lip h21 y₂ y₁ y₃

/-- Metric space structure on `Set.Ioi (0 : ℝ) × Y` given by `minScalingProdDist f` when `Y` is
bounded and `f : Set.Ioi (0 : ℝ) → ℝ` is positive, monotone, and satisfies
`|f x₁ - f x₂| * Metric.diam Set.univ ≤ |(x₁ : ℝ) - x₂|`. -/
@[instance_reducible]
noncomputable def minScalingProdMetricSpace (hY : Bornology.IsBounded (Set.univ : Set Y))
    (f : Set.Ioi (0 : ℝ) → ℝ) (hf_pos : ∀ x, 0 < f x) (hf_mono : Monotone f)
    (hf_lip : ∀ x₁ x₂ : Set.Ioi (0 : ℝ),
      |f x₁ - f x₂| * Metric.diam (Set.univ : Set Y) ≤ |(x₁ : ℝ) - x₂|) :
    MetricSpace (Set.Ioi (0 : ℝ) × Y) where
  dist := minScalingProdDist f
  dist_self := minScalingProdDist_self f
  dist_comm := minScalingProdDist_comm f
  dist_triangle := minScalingProdDist_triangle hY f hf_pos hf_mono hf_lip
  eq_of_dist_eq_zero := by
    intro p q h
    simp only [minScalingProdDist] at h
    have hmin_pos : 0 < min (f p.1) (f q.1) := lt_min (hf_pos p.1) (hf_pos q.1)
    have h1 : 0 ≤ |(p.1 : ℝ) - q.1| := abs_nonneg _
    have h2 : 0 ≤ min (f p.1) (f q.1) * dist p.2 q.2 := mul_nonneg hmin_pos.le dist_nonneg
    have habs : |(p.1 : ℝ) - q.1| = 0 := by linarith
    have hd : min (f p.1) (f q.1) * dist p.2 q.2 = 0 := by linarith
    have hfst : p.1 = q.1 := Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp habs))
    have hsnd : p.2 = q.2 := dist_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left hmin_pos.ne')
    exact Prod.ext hfst hsnd

@[simp]
lemma minScalingProdMetricSpace_dist (hY : Bornology.IsBounded (Set.univ : Set Y))
    (f : Set.Ioi (0 : ℝ) → ℝ) (hf_pos : ∀ x, 0 < f x) (hf_mono : Monotone f)
    (hf_lip : ∀ x₁ x₂ : Set.Ioi (0 : ℝ),
      |f x₁ - f x₂| * Metric.diam (Set.univ : Set Y) ≤ |(x₁ : ℝ) - x₂|)
    (p q : Set.Ioi (0 : ℝ) × Y) :
    (minScalingProdMetricSpace hY f hf_pos hf_mono hf_lip).dist p q =
      |(p.1 : ℝ) - q.1| + min (f p.1) (f q.1) * dist p.2 q.2 := rfl

/-- The minimum-scaling product metric scales every fiber `{x} × Y` by `f x`. -/
theorem minScalingProdMetricSpace_fiber (hY : Bornology.IsBounded (Set.univ : Set Y))
    (f : Set.Ioi (0 : ℝ) → ℝ) (hf_pos : ∀ x, 0 < f x) (hf_mono : Monotone f)
    (hf_lip : ∀ x₁ x₂ : Set.Ioi (0 : ℝ),
      |f x₁ - f x₂| * Metric.diam (Set.univ : Set Y) ≤ |(x₁ : ℝ) - x₂|)
    (x : Set.Ioi (0 : ℝ)) (y₁ y₂ : Y) :
    (minScalingProdMetricSpace hY f hf_pos hf_mono hf_lip).dist (x, y₁) (x, y₂) =
      f x * dist y₁ y₂ := by
  simp

/-- Along vertical sections `y : Y`, the minimum-scaling product metric equals `|(x₁ : ℝ) - x₂|`. -/
theorem minScalingProdMetricSpace_vertical (hY : Bornology.IsBounded (Set.univ : Set Y))
    (f : Set.Ioi (0 : ℝ) → ℝ) (hf_pos : ∀ x, 0 < f x) (hf_mono : Monotone f)
    (hf_lip : ∀ x₁ x₂ : Set.Ioi (0 : ℝ),
      |f x₁ - f x₂| * Metric.diam (Set.univ : Set Y) ≤ |(x₁ : ℝ) - x₂|)
    (x₁ x₂ : Set.Ioi (0 : ℝ)) (y : Y) :
    (minScalingProdMetricSpace hY f hf_pos hf_mono hf_lip).dist (x₁, y) (x₂, y) =
      |(x₁ : ℝ) - x₂| := by
  simp

/-- The minimum-scaling product metric satisfies the stronger local uniform Lipschitz vertical
bound around every `x₀ ∈ Set.Ioi (0 : ℝ)`. -/
theorem minScalingProdMetricSpace_unif_lip (hY : Bornology.IsBounded (Set.univ : Set Y))
    (f : Set.Ioi (0 : ℝ) → ℝ) (hf_pos : ∀ x, 0 < f x) (hf_mono : Monotone f)
    (hf_lip : ∀ x₁ x₂ : Set.Ioi (0 : ℝ),
      |f x₁ - f x₂| * Metric.diam (Set.univ : Set Y) ≤ |(x₁ : ℝ) - x₂|)
    (x₀ : Set.Ioi (0 : ℝ)) :
    ∃ r > 0, ∃ C > 0, ∀ x₁ ∈ Metric.ball x₀ r, ∀ x₂ ∈ Metric.ball x₀ r, ∀ y : Y,
      (minScalingProdMetricSpace hY f hf_pos hf_mono hf_lip).dist (x₁, y) (x₂, y) ≤
        C * |(x₁ : ℝ) - x₂| := by
  refine ⟨1, one_pos, 1, one_pos, fun x₁ _ x₂ _ y ↦ ?_⟩
  simp

end MinScalingProd

/-! ### Obstructions to pointed extensions `{0} ∪ (ℝ_{>0} × Y)` -/

private lemma comap_val_nhdsGT_zero_neBot :
    Filter.NeBot (Filter.comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) (𝓝[>] (0 : ℝ))) := by
  rw [Filter.comap_neBot_iff]
  intro t ht
  obtain ⟨u, hu_mem, hu_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp ht
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hu_mem
  refine ⟨⟨ε / 2, half_pos hε⟩, hu_sub ⟨hball ?_, half_pos hε⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
  linarith

section PointedObstructions

variable {Y : Type*} [MetricSpace Y]

/-- If a metric `dM0` on `Option (Set.Ioi (0 : ℝ) × Y)` restricts to a fiber-scaled locally
vertically bounded metric on `Set.Ioi (0 : ℝ) × Y` and sends `(x, p₁)` and `(x, p₂)` to `none`
as `x ↘ 0` for two distinct points `p₁ ≠ p₂`, then `Metric.ediam Set.univ < ⊤`. -/
theorem ediam_lt_top_of_tendsto_zero_two_points
    (dM0 : MetricSpace (Option (Set.Ioi (0 : ℝ) × Y)))
    (f : Set.Ioi (0 : ℝ) → ℝ) (hf_pos : ∀ x, 0 < f x)
    (h_fiber : ∀ x y₁ y₂, dM0.dist (some (x, y₁)) (some (x, y₂)) = f x * dist y₁ y₂)
    (h_unif : ∀ x₀ : Set.Ioi (0 : ℝ), ∃ r > 0, ∃ C > 0,
      ∀ x ∈ Metric.ball x₀ r, ∀ y : Y, dM0.dist (some (x₀, y)) (some (x, y)) ≤ C)
    (p₁ p₂ : Y) (hp : p₁ ≠ p₂)
    (hlim₁ : Filter.Tendsto (fun x : Set.Ioi (0 : ℝ) ↦ dM0.dist none (some (x, p₁)))
      (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0))
    (hlim₂ : Filter.Tendsto (fun x : Set.Ioi (0 : ℝ) ↦ dM0.dist none (some (x, p₂)))
      (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0)) :
    Metric.ediam (Set.univ : Set Y) < ⊤ := by
  by_contra h_not_lt
  have hY_top : Metric.ediam (Set.univ : Set Y) = ⊤ := top_unique (not_lt.mp h_not_lt)
  let dM : MetricSpace (Set.Ioi (0 : ℝ) × Y) :=
    MetricSpace.induced Option.some (Option.some_injective _) dM0
  have h_preconn : PreconnectedSpace (Set.Ioi (0 : ℝ)) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioi
  obtain ⟨lam, hlam_pos, hlam_eq⟩ :=
    exists_const_scaling_of_fiber_metric_unbounded dM f hf_pos h_fiber h_unif hY_top
  have h_sum_lim : Filter.Tendsto
      (fun x : Set.Ioi (0 : ℝ) ↦
        dM0.dist none (some (x, p₁)) + dM0.dist none (some (x, p₂)))
      (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) := by
    simpa only [add_zero] using hlim₁.add hlim₂
  have h_const_pos : 0 < lam * dist p₁ p₂ := mul_pos hlam_pos (dist_pos.mpr hp)
  have h_ev_lt : ∀ᶠ x : Set.Ioi (0 : ℝ) in Filter.comap Subtype.val (𝓝[>] (0 : ℝ)),
      dM0.dist none (some (x, p₁)) + dM0.dist none (some (x, p₂)) < lam * dist p₁ p₂ :=
    h_sum_lim.eventually (gt_mem_nhds h_const_pos)
  have h_neBot := comap_val_nhdsGT_zero_neBot
  obtain ⟨x, hx⟩ := h_ev_lt.exists
  have h_tri := dM0.dist_triangle (some (x, p₁)) none (some (x, p₂))
  rw [h_fiber x p₁ p₂, hlam_eq x, dM0.dist_comm (some (x, p₁)) none] at h_tri
  linarith

/-- Boundedness form of `ediam_lt_top_of_tendsto_zero_two_points`. -/
theorem isBounded_univ_of_tendsto_zero_two_points
    (dM0 : MetricSpace (Option (Set.Ioi (0 : ℝ) × Y)))
    (f : Set.Ioi (0 : ℝ) → ℝ) (hf_pos : ∀ x, 0 < f x)
    (h_fiber : ∀ x y₁ y₂, dM0.dist (some (x, y₁)) (some (x, y₂)) = f x * dist y₁ y₂)
    (h_unif : ∀ x₀ : Set.Ioi (0 : ℝ), ∃ r > 0, ∃ C > 0,
      ∀ x ∈ Metric.ball x₀ r, ∀ y : Y, dM0.dist (some (x₀, y)) (some (x, y)) ≤ C)
    (p₁ p₂ : Y) (hp : p₁ ≠ p₂)
    (hlim₁ : Filter.Tendsto (fun x : Set.Ioi (0 : ℝ) ↦ dM0.dist none (some (x, p₁)))
      (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0))
    (hlim₂ : Filter.Tendsto (fun x : Set.Ioi (0 : ℝ) ↦ dM0.dist none (some (x, p₂)))
      (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0)) :
    Bornology.IsBounded (Set.univ : Set Y) := by
  have hlt := ediam_lt_top_of_tendsto_zero_two_points dM0 f hf_pos h_fiber h_unif p₁ p₂ hp
    hlim₁ hlim₂
  exact Metric.isBounded_iff_ediam_ne_top.mpr hlt.ne

/-- If a metric `dM0` on `Option (Set.Ioi (0 : ℝ) × Y)` scales a single fiber `{x₀} × Y` by
`lam₀ > 0` and satisfies `dM0 (some (x₀, y)) none ≤ Λ` for all `y : Y`, then
`Metric.ediam Set.univ < ⊤` and (for `0 ≤ Λ`) `Metric.diam Set.univ ≤ 2 * Λ / lam₀`. -/
theorem ediam_lt_top_and_diam_le_of_fiber_and_bounded_zero
    (dM0 : MetricSpace (Option (Set.Ioi (0 : ℝ) × Y)))
    (x₀ : Set.Ioi (0 : ℝ)) (lam₀ : ℝ) (hlam₀ : 0 < lam₀)
    (h_fiber : ∀ y₁ y₂, dM0.dist (some (x₀, y₁)) (some (x₀, y₂)) = lam₀ * dist y₁ y₂)
    (Λ : ℝ) (hΛ : ∀ y : Y, dM0.dist (some (x₀, y)) none ≤ Λ) :
    Metric.ediam (Set.univ : Set Y) < ⊤ ∧
      (0 ≤ Λ → Metric.diam (Set.univ : Set Y) ≤ 2 * Λ / lam₀) := by
  have h_dist_le : ∀ y₁ ∈ (Set.univ : Set Y), ∀ y₂ ∈ (Set.univ : Set Y),
      dist y₁ y₂ ≤ 2 * Λ / lam₀ := by
    intro y₁ _ y₂ _
    have h_tri := dM0.dist_triangle (some (x₀, y₁)) none (some (x₀, y₂))
    rw [h_fiber y₁ y₂, dM0.dist_comm none (some (x₀, y₂))] at h_tri
    have h1 := hΛ y₁
    have h2 := hΛ y₂
    have hmul : lam₀ * dist y₁ y₂ ≤ 2 * Λ := by linarith
    exact (le_div_iff₀' hlam₀).mpr hmul
  have h_ediam_le : Metric.ediam (Set.univ : Set Y) ≤ ENNReal.ofReal (2 * Λ / lam₀) :=
    Metric.ediam_le_of_forall_dist_le h_dist_le
  refine ⟨lt_of_le_of_lt h_ediam_le ENNReal.ofReal_lt_top, fun hΛ_nonneg ↦ ?_⟩
  exact Metric.diam_le_of_forall_dist_le (div_nonneg (mul_nonneg zero_le_two hΛ_nonneg) hlam₀.le)
    h_dist_le

end PointedObstructions

/-! ### Pointed extension of the minimum-scaling metric -/

section MinScalingProdWithZero

variable {Y : Type*} [MetricSpace Y]

/-- Pointed extension of `minScalingProdDist f` to `Option (Set.Ioi (0 : ℝ) × Y)` sending the
distance between `none` and `some (x, y)` to `(x : ℝ)`. -/
def minScalingProdWithZeroDist (f : Set.Ioi (0 : ℝ) → ℝ) :
    Option (Set.Ioi (0 : ℝ) × Y) → Option (Set.Ioi (0 : ℝ) × Y) → ℝ
  | none, none => 0
  | none, some (x, _) => (x : ℝ)
  | some (x, _), none => (x : ℝ)
  | some p, some q => minScalingProdDist f p q

@[simp]
lemma minScalingProdWithZeroDist_none_none (f : Set.Ioi (0 : ℝ) → ℝ) :
    minScalingProdWithZeroDist (Y := Y) f none none = 0 := rfl

@[simp]
lemma minScalingProdWithZeroDist_none_some (f : Set.Ioi (0 : ℝ) → ℝ) (x : Set.Ioi (0 : ℝ)) (y : Y) :
    minScalingProdWithZeroDist f none (some (x, y)) = (x : ℝ) := rfl

@[simp]
lemma minScalingProdWithZeroDist_some_none (f : Set.Ioi (0 : ℝ) → ℝ) (x : Set.Ioi (0 : ℝ)) (y : Y) :
    minScalingProdWithZeroDist f (some (x, y)) none = (x : ℝ) := rfl

@[simp]
lemma minScalingProdWithZeroDist_some_some (f : Set.Ioi (0 : ℝ) → ℝ)
    (p q : Set.Ioi (0 : ℝ) × Y) :
    minScalingProdWithZeroDist f (some p) (some q) = minScalingProdDist f p q := rfl

private lemma mul_diam_le_val_of_tendsto_zero
    (f : Set.Ioi (0 : ℝ) → ℝ)
    (hf_lip : ∀ x₁ x₂ : Set.Ioi (0 : ℝ),
      |f x₁ - f x₂| * Metric.diam (Set.univ : Set Y) ≤ |(x₁ : ℝ) - x₂|)
    (hf_zero : Filter.Tendsto f (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0))
    (x : Set.Ioi (0 : ℝ)) :
    f x * Metric.diam (Set.univ : Set Y) ≤ (x : ℝ) := by
  let L := Filter.comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) (𝓝[>] (0 : ℝ))
  have h_neBot : Filter.NeBot L := comap_val_nhdsGT_zero_neBot
  have h_lhs : Filter.Tendsto
      (fun t : Set.Ioi (0 : ℝ) ↦ |f x - f t| * Metric.diam (Set.univ : Set Y)) L
      (𝓝 (|f x - 0| * Metric.diam (Set.univ : Set Y))) :=
    ((tendsto_const_nhds.sub hf_zero).abs).mul tendsto_const_nhds
  have h_val : Filter.Tendsto (fun t : Set.Ioi (0 : ℝ) ↦ (t : ℝ)) L (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (Filter.tendsto_comap.mono_right nhdsWithin_le_nhds)
      (Filter.Eventually.of_forall fun t ↦ t.2) |>.mono_right nhdsWithin_le_nhds
  have h_rhs : Filter.Tendsto (fun t : Set.Ioi (0 : ℝ) ↦ |(x : ℝ) - (t : ℝ)|) L
      (𝓝 (|(x : ℝ) - 0|)) :=
    (tendsto_const_nhds.sub h_val).abs
  have h_le : |f x - 0| * Metric.diam (Set.univ : Set Y) ≤ |(x : ℝ) - 0| :=
    le_of_tendsto_of_tendsto h_lhs h_rhs (Filter.Eventually.of_forall fun t ↦ hf_lip x t)
  simp only [sub_zero, abs_of_pos x.2] at h_le
  exact le_trans (mul_le_mul_of_nonneg_right (le_abs_self (f x)) Metric.diam_nonneg) h_le

/-- Metric space structure on `Option (Set.Ioi (0 : ℝ) × Y)` extending
`minScalingProdMetricSpace` with `dist none (some (x, y)) = x`, assuming `Y` is bounded and
`f : Set.Ioi (0 : ℝ) → ℝ` is positive, monotone, satisfies
`|f x₁ - f x₂| * Metric.diam Set.univ ≤ |(x₁ : ℝ) - x₂|`, and tends to `0` as `x ↘ 0`. -/
@[instance_reducible]
noncomputable def minScalingProdWithZeroMetricSpace
    (hY : Bornology.IsBounded (Set.univ : Set Y))
    (f : Set.Ioi (0 : ℝ) → ℝ) (hf_pos : ∀ x, 0 < f x) (hf_mono : Monotone f)
    (hf_lip : ∀ x₁ x₂ : Set.Ioi (0 : ℝ),
      |f x₁ - f x₂| * Metric.diam (Set.univ : Set Y) ≤ |(x₁ : ℝ) - x₂|)
    (hf_zero : Filter.Tendsto f (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0)) :
    MetricSpace (Option (Set.Ioi (0 : ℝ) × Y)) where
  dist := minScalingProdWithZeroDist f
  dist_self p := by
    cases p with
    | none => rfl
    | some p => exact minScalingProdDist_self f p
  dist_comm p q := by
    cases p with
    | none =>
      cases q with
      | none => rfl
      | some q => rfl
    | some p =>
      cases q with
      | none => rfl
      | some q => exact minScalingProdDist_comm f p q
  dist_triangle p q r := by
    cases p with
    | none =>
      cases q with
      | none =>
        cases r with
        | none => simp
        | some r => simp
      | some q =>
        rcases q with ⟨xq, yq⟩
        cases r with
        | none =>
          simp only [minScalingProdWithZeroDist_none_none, minScalingProdWithZeroDist_none_some,
            minScalingProdWithZeroDist_some_none]
          linarith [Set.mem_Ioi.mp xq.2]
        | some r =>
          rcases r with ⟨xr, yr⟩
          simp only [minScalingProdWithZeroDist_none_some,
            minScalingProdWithZeroDist_some_some, minScalingProdDist]
          have h1 : (xr : ℝ) - xq ≤ |(xq : ℝ) - xr| := by
            rw [abs_sub_comm]
            exact le_abs_self _
          have h2 : 0 ≤ min (f xq) (f xr) * dist yq yr :=
            mul_nonneg (le_min (hf_pos xq).le (hf_pos xr).le) dist_nonneg
          linarith
    | some p =>
      rcases p with ⟨xp, yp⟩
      cases q with
      | none =>
        cases r with
        | none => simp
        | some r =>
          rcases r with ⟨xr, yr⟩
          simp only [minScalingProdWithZeroDist_some_some, minScalingProdWithZeroDist_some_none,
            minScalingProdWithZeroDist_none_some, minScalingProdDist]
          have h_diam : dist yp yr ≤ Metric.diam (Set.univ : Set Y) :=
            Metric.dist_le_diam_of_mem hY (Set.mem_univ yp) (Set.mem_univ yr)
          rcases le_total xp xr with hpr | hrp
          · have hpr_val : (xp : ℝ) ≤ xr := hpr
            have hmin : min (f xp) (f xr) = f xp := min_eq_left (hf_mono hpr)
            have habs : |(xp : ℝ) - xr| = (xr : ℝ) - xp := by
              rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hpr_val)]
            have hf_le : f xp * dist yp yr ≤ (xp : ℝ) :=
              le_trans (mul_le_mul_of_nonneg_left h_diam (hf_pos xp).le)
                (mul_diam_le_val_of_tendsto_zero f hf_lip hf_zero xp)
            rw [hmin, habs]
            linarith [Set.mem_Ioi.mp xp.2]
          · have hrp_val : (xr : ℝ) ≤ xp := hrp
            have hmin : min (f xp) (f xr) = f xr := min_eq_right (hf_mono hrp)
            have habs : |(xp : ℝ) - xr| = (xp : ℝ) - xr :=
              abs_of_nonneg (sub_nonneg.mpr hrp_val)
            have hf_le : f xr * dist yp yr ≤ (xr : ℝ) :=
              le_trans (mul_le_mul_of_nonneg_left h_diam (hf_pos xr).le)
                (mul_diam_le_val_of_tendsto_zero f hf_lip hf_zero xr)
            rw [hmin, habs]
            linarith [Set.mem_Ioi.mp xr.2]
      | some q =>
        rcases q with ⟨xq, yq⟩
        cases r with
        | none =>
          simp only [minScalingProdWithZeroDist_some_none,
            minScalingProdWithZeroDist_some_some, minScalingProdDist]
          have h1 : (xp : ℝ) - xq ≤ |(xp : ℝ) - xq| := le_abs_self _
          have h2 : 0 ≤ min (f xp) (f xq) * dist yp yq :=
            mul_nonneg (le_min (hf_pos xp).le (hf_pos xq).le) dist_nonneg
          linarith
        | some r =>
          exact minScalingProdDist_triangle hY f hf_pos hf_mono hf_lip (xp, yp) (xq, yq) r
  eq_of_dist_eq_zero := by
    intro p q h
    cases p with
    | none =>
      cases q with
      | none => rfl
      | some q =>
        rcases q with ⟨xq, yq⟩
        simp only [minScalingProdWithZeroDist_none_some] at h
        exact absurd h (ne_of_gt xq.2)
    | some p =>
      rcases p with ⟨xp, yp⟩
      cases q with
      | none =>
        simp only [minScalingProdWithZeroDist_some_none] at h
        exact absurd h (ne_of_gt xp.2)
      | some q =>
        simp only [minScalingProdWithZeroDist_some_some] at h
        have heq := (minScalingProdMetricSpace hY f hf_pos hf_mono hf_lip).eq_of_dist_eq_zero h
        exact congrArg Option.some heq

@[simp]
lemma minScalingProdWithZeroMetricSpace_dist_none_none
    (hY : Bornology.IsBounded (Set.univ : Set Y))
    (f : Set.Ioi (0 : ℝ) → ℝ) (hf_pos : ∀ x, 0 < f x) (hf_mono : Monotone f)
    (hf_lip : ∀ x₁ x₂ : Set.Ioi (0 : ℝ),
      |f x₁ - f x₂| * Metric.diam (Set.univ : Set Y) ≤ |(x₁ : ℝ) - x₂|)
    (hf_zero : Filter.Tendsto f (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0)) :
    (minScalingProdWithZeroMetricSpace hY f hf_pos hf_mono hf_lip hf_zero).dist none none = 0 :=
  rfl

@[simp]
lemma minScalingProdWithZeroMetricSpace_dist_none_some
    (hY : Bornology.IsBounded (Set.univ : Set Y))
    (f : Set.Ioi (0 : ℝ) → ℝ) (hf_pos : ∀ x, 0 < f x) (hf_mono : Monotone f)
    (hf_lip : ∀ x₁ x₂ : Set.Ioi (0 : ℝ),
      |f x₁ - f x₂| * Metric.diam (Set.univ : Set Y) ≤ |(x₁ : ℝ) - x₂|)
    (hf_zero : Filter.Tendsto f (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0))
    (x : Set.Ioi (0 : ℝ)) (y : Y) :
    (minScalingProdWithZeroMetricSpace hY f hf_pos hf_mono hf_lip hf_zero).dist none (some (x, y)) =
      (x : ℝ) := rfl

@[simp]
lemma minScalingProdWithZeroMetricSpace_dist_some_none
    (hY : Bornology.IsBounded (Set.univ : Set Y))
    (f : Set.Ioi (0 : ℝ) → ℝ) (hf_pos : ∀ x, 0 < f x) (hf_mono : Monotone f)
    (hf_lip : ∀ x₁ x₂ : Set.Ioi (0 : ℝ),
      |f x₁ - f x₂| * Metric.diam (Set.univ : Set Y) ≤ |(x₁ : ℝ) - x₂|)
    (hf_zero : Filter.Tendsto f (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0))
    (x : Set.Ioi (0 : ℝ)) (y : Y) :
    (minScalingProdWithZeroMetricSpace hY f hf_pos hf_mono hf_lip hf_zero).dist (some (x, y)) none =
      (x : ℝ) := rfl

@[simp]
lemma minScalingProdWithZeroMetricSpace_dist_some_some
    (hY : Bornology.IsBounded (Set.univ : Set Y))
    (f : Set.Ioi (0 : ℝ) → ℝ) (hf_pos : ∀ x, 0 < f x) (hf_mono : Monotone f)
    (hf_lip : ∀ x₁ x₂ : Set.Ioi (0 : ℝ),
      |f x₁ - f x₂| * Metric.diam (Set.univ : Set Y) ≤ |(x₁ : ℝ) - x₂|)
    (hf_zero : Filter.Tendsto f (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0))
    (p q : Set.Ioi (0 : ℝ) × Y) :
    (minScalingProdWithZeroMetricSpace hY f hf_pos hf_mono hf_lip hf_zero).dist (some p) (some q) =
      minScalingProdDist f p q := rfl

end MinScalingProdWithZero

end

end Papers.arxiv_2112_04763
