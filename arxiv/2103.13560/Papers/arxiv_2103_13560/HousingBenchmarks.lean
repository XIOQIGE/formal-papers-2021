module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Run Chen, Andrew L. Liu, "Distributed and
   Asynchronous Algorithms for N-block Convex Optimization with Coupling Constraints",
   arXiv:2103.13560 (v1), https://arxiv.org/abs/2103.13560. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_13560.GraphOptimization
public import Papers.arxiv_2103_13560.LinearConvergence

/-!
# Housing Regression Strong Convexity and Non-Vacuous Convergence Benchmarks

This module formalizes the mathematical strong-convexity structure of the Section 4.3 housing price
regression vertex objective ($h_i = f_i + r$) from `arXiv:2103.13560v1`, proves that neither the
rank-1 squared loss $f_i$ nor the intercept-free slope regularizer $r$ is individually strongly
convex on $\mathbb{R}^4$ (`README.md#formalization-notes` Item 3) while their sum $f_i + r$ in
Equation (34)
(`eq: Strongly Convex P_graph`) is strongly convex for every $\mu > 0$, and provides
concrete non-vacuous benchmark instantiations certifying that every hypothesis of synchronous
global convergence (Theorem 2.4), synchronous Q-linear convergence (Theorem 2.5), and repaired
asynchronous sublinear convergence (Theorem 3.2 on Problem Reformulation 2) holds jointly on
intended-domain problem instances, under standard Lean axioms.

## Main declarations

- **Section 4.3 housing regression loss, regularizer, and combined strong convexity**:
  - `Papers.arxiv_2103_13560.housingLossObj`,
    `Papers.arxiv_2103_13560.housingRegObj`,
    `Papers.arxiv_2103_13560.housingVertexObj`,
    `Papers.arxiv_2103_13560.housingVertexObj_eq_add`,
    `Papers.arxiv_2103_13560.not_strongConvexOn_housingLossObj`,
    `Papers.arxiv_2103_13560.not_strongConvexOn_housingRegObj`,
    `Papers.arxiv_2103_13560.housingVertexObj_strongConvexOn`.
- **Non-vacuous theorem benchmarks**:
  - `Papers.arxiv_2103_13560.benchmark_twoBlock_sync_linear_and_global`,
    `Papers.arxiv_2103_13560.benchmark_graphRef2_async_sublinear`.

## Source correspondence

- Section 4.3 housing price prediction loss $f_i$, regularizer $r$, and vertex objective $f_i + r$
  (`main.tex` lines 631–639, Problem (31) `eq: P_graph` and Equation (34)
  `eq: Strongly Convex P_graph`):
  `housingLossObj`, `housingRegObj`, `housingVertexObj`, `housingVertexObj_eq_add`,
  `not_strongConvexOn_housingLossObj`, `not_strongConvexOn_housingRegObj`,
  `housingVertexObj_strongConvexOn`.
- Concrete non-vacuous benchmark instantiations of `thm: N-PCPM global convergence`,
  `thm: N-PCPM linear convergence`, and `thm: sub-linear convergence` on
  `eq: Strongly Convex P_graph`:
  `benchmark_twoBlock_sync_linear_and_global`, `benchmark_graphRef2_async_sublinear`.

## Formalization Notes

Section 4.3 (`main.tex` lines 631–639) remarks in prose that the per-vertex squared prediction
loss $f_i(\mathbf{x}_i)$ and the slope regularizer $r(\mathbf{x}_i) = \mu(x_{i1}^2 + x_{i2}^2 +
x_{i3}^2)$ are each strongly convex on $\mathbb{R}^4$. Individually neither is strongly convex on
$\mathbb{R}^4$ (`not_strongConvexOn_housingLossObj`, `not_strongConvexOn_housingRegObj`), whereas
their sum $h_i = f_i + r$ — which is the actual vertex subproblem objective in Problem (31) and
Equation (34) (`eq: Strongly Convex P_graph`) — is strongly convex on $\mathbb{R}^4$ for
every $\mu > 0$ (`housingVertexObj_strongConvexOn`); see `README.md#formalization-notes` Item 3.
-/

public noncomputable section

namespace Papers.arxiv_2103_13560

open Set Filter
open scoped RealInnerProductSpace

section HousingStrongConvexity

/-! ### 1. Section 4.3 Housing Regression Loss, Regularizer, and Combined Strong Convexity -/

/-- Per-vertex squared linear-regression prediction loss on $\mathbb{R}^4$:
$$f_i(\mathbf{x}_i) = \big(x_{i,0} + \sum_{r=1}^3 c_{i,r} x_{i,r} - y_i\big)^2.$$ -/
@[nolint defsWithUnderscore]
def housingLossObj (feat : EuclideanSpace ℝ (Fin 3)) (price : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (x.ofLp 0 + (∑ r : Fin 3, feat.ofLp r * x.ofLp r.succ) - price) ^ 2

@[simp]
theorem housingLossObj_def (feat : EuclideanSpace ℝ (Fin 3)) (price : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    housingLossObj feat price x =
      (x.ofLp 0 + (∑ r : Fin 3, feat.ofLp r * x.ofLp r.succ) - price) ^ 2 := by
  unfold housingLossObj; rfl

/-- Slope-only $\ell_2$ regularizer on $\mathbb{R}^4$:
$$r(\mathbf{x}_i) = \mu \sum_{r=1}^3 x_{i,r}^2,$$
which leaves the intercept coordinate $x_{i,0}$ unpenalized. -/
@[nolint defsWithUnderscore]
def housingRegObj (μ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  μ * ∑ r : Fin 3, (x.ofLp r.succ) ^ 2

@[simp]
theorem housingRegObj_def (μ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    housingRegObj μ x = μ * ∑ r : Fin 3, (x.ofLp r.succ) ^ 2 := by
  unfold housingRegObj; rfl

/-- Combined housing-regression vertex objective (`housingLossObj + housingRegObj`) on
$\mathbb{R}^4$:
$$h_i(\mathbf{x}_i) = \big(x_{i,0} + \sum_{r=1}^3 c_{i,r} x_{i,r} - y_i\big)^2 +
  \mu \sum_{r=1}^3 x_{i,r}^2,$$
combining the rank-1 prediction squared error with $\ell_2$ regularization of the slope
coefficients $(x_{i,1}, x_{i,2}, x_{i,3})$. -/
@[nolint defsWithUnderscore]
def housingVertexObj (feat : EuclideanSpace ℝ (Fin 3)) (price μ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (x.ofLp 0 + (∑ r : Fin 3, feat.ofLp r * x.ofLp r.succ) - price) ^ 2 +
    μ * ∑ r : Fin 3, (x.ofLp r.succ) ^ 2

@[simp]
theorem housingVertexObj_def (feat : EuclideanSpace ℝ (Fin 3)) (price μ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    housingVertexObj feat price μ x =
      (x.ofLp 0 + (∑ r : Fin 3, feat.ofLp r * x.ofLp r.succ) - price) ^ 2 +
        μ * ∑ r : Fin 3, (x.ofLp r.succ) ^ 2 := by
  unfold housingVertexObj; rfl

/-- Decomposition of `housingVertexObj` as `housingLossObj + housingRegObj`. -/
theorem housingVertexObj_eq_add (feat : EuclideanSpace ℝ (Fin 3)) (price μ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    housingVertexObj feat price μ x = housingLossObj feat price x + housingRegObj μ x := by
  simp [housingVertexObj_def, housingLossObj_def, housingRegObj_def]

/-- **Failure of individual strong convexity for `housingLossObj`**:
the rank-1 squared loss is constant along the nontrivial null direction
$(-c_{i,1}, 1, 0, 0) \in \mathbb{R}^4$, hence is not $\sigma$-strongly convex on $\mathbb{R}^4$
for any $\sigma > 0$. -/
theorem not_strongConvexOn_housingLossObj (feat : EuclideanSpace ℝ (Fin 3)) (price : ℝ)
    {σ : ℝ} (hσ : 0 < σ) :
    ¬ StrongConvexOn Set.univ σ (housingLossObj feat price) := by
  intro hsc
  let y : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 fun k : Fin 4 ↦
    if k = 0 then -(feat.ofLp 0) else if k = 1 then 1 else 0
  have hmid := hsc.2 (mem_univ (0 : EuclideanSpace ℝ (Fin 4))) (mem_univ y)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hlin_zero : ∀ t : ℝ,
      (t • y).ofLp 0 + (∑ r : Fin 3, feat.ofLp r * (t • y).ofLp r.succ) = 0 := fun t ↦ by
    rw [Fin.sum_univ_three]
    simp [y]
    ring
  have h0 : housingLossObj feat price 0 = price ^ 2 := by simp [housingLossObj_def]
  have hy : housingLossObj feat price y = price ^ 2 := by
    have h1 := hlin_zero 1
    rw [one_smul] at h1
    rw [housingLossObj_def, h1]; ring
  have hhalf : housingLossObj feat price ((1 / 2 : ℝ) • (0 : EuclideanSpace ℝ (Fin 4)) +
      (1 / 2 : ℝ) • y) = price ^ 2 := by
    rw [smul_zero, zero_add, housingLossObj_def, hlin_zero (1 / 2)]; ring
  have hnorm_ge : (1 : ℝ) ≤ ‖(0 : EuclideanSpace ℝ (Fin 4)) - y‖ ^ 2 := by
    rw [zero_sub, norm_neg, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [Real.norm_eq_abs, sq_abs, y]
    norm_num
    positivity
  dsimp only at hmid
  rw [hhalf, h0, hy] at hmid
  simp only [smul_eq_mul] at hmid
  have hmul : σ / 8 ≤
      (1 / 2 : ℝ) * (1 / 2 : ℝ) * (σ / 2 * ‖(0 : EuclideanSpace ℝ (Fin 4)) - y‖ ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left hnorm_ge (show 0 ≤ σ / 8 by positivity)]
  linarith

/-- **Failure of individual strong convexity for `housingRegObj`**:
the slope-only regularizer vanishes identically along the intercept axis
$(t, 0, 0, 0) \in \mathbb{R}^4$, hence is not $\sigma$-strongly convex on $\mathbb{R}^4$ for any
$\sigma > 0$. -/
theorem not_strongConvexOn_housingRegObj (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ¬ StrongConvexOn Set.univ σ (housingRegObj μ) := by
  intro hsc
  let y : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 fun k : Fin 4 ↦ if k = 0 then 1 else 0
  have hmid := hsc.2 (mem_univ (0 : EuclideanSpace ℝ (Fin 4))) (mem_univ y)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have h0 : housingRegObj μ 0 = 0 := by simp [housingRegObj_def]
  have hy : housingRegObj μ y = 0 := by
    rw [housingRegObj_def, Fin.sum_univ_three]
    simp [y]
  have hhalf : housingRegObj μ ((1 / 2 : ℝ) • (0 : EuclideanSpace ℝ (Fin 4)) +
      (1 / 2 : ℝ) • y) = 0 := by
    rw [smul_zero, zero_add, housingRegObj_def, Fin.sum_univ_three]
    simp [y]
  have hnorm_eq : ‖(0 : EuclideanSpace ℝ (Fin 4)) - y‖ ^ 2 = 1 := by
    rw [zero_sub, norm_neg, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp [y]
  dsimp only at hmid
  rw [hhalf, h0, hy, hnorm_eq] at hmid
  simp only [smul_eq_mul] at hmid
  linarith

/-- **Strong convexity of the combined housing-regression vertex objective**:
even though neither the rank-1 squared loss $f_i$ nor the intercept-free regularizer $r$ is
individually strongly convex, their sum $h_i = f_i + r$ is $\sigma$-strongly convex on
$\mathbb{R}^4$ for every $\mu > 0$, with explicit modulus
$$\sigma = \frac{2 \mu}{1 + \mu + 2 \|\mathbf{c}_i\|^2} > 0.$$ -/
theorem housingVertexObj_strongConvexOn (feat : EuclideanSpace ℝ (Fin 3)) (price : ℝ)
    {μ : ℝ} (hμ : 0 < μ) :
    StrongConvexOn Set.univ ((2 * μ) / (1 + μ + 2 * ‖feat‖ ^ 2))
      (housingVertexObj feat price μ) := by
  have hden_pos : 0 < 1 + μ + 2 * ‖feat‖ ^ 2 := by positivity
  let σ : ℝ := (2 * μ) / (1 + μ + 2 * ‖feat‖ ^ 2)
  have hσ_pos : 0 < σ := div_pos (by positivity) hden_pos
  have hquad : ∀ v : EuclideanSpace ℝ (Fin 4),
      (σ / 2) * ‖v‖ ^ 2 ≤
        (v.ofLp 0 + ∑ r : Fin 3, feat.ofLp r * v.ofLp r.succ) ^ 2 +
          μ * ∑ r : Fin 3, (v.ofLp r.succ) ^ 2 := by
    intro v
    set v0 : ℝ := v.ofLp 0
    set s : ℝ := ∑ r : Fin 3, feat.ofLp r * v.ofLp r.succ
    set sv : ℝ := ∑ r : Fin 3, (v.ofLp r.succ) ^ 2
    have hsv_nn : 0 ≤ sv := Finset.sum_nonneg fun r _ ↦ sq_nonneg _
    have hcs : s ^ 2 ≤ ‖feat‖ ^ 2 * sv := by
      let vTail : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun r : Fin 3 ↦ v.ofLp r.succ)
      have hs_inner : s = inner ℝ feat vTail := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp [vTail, RCLike.inner_apply, conj_trivial, mul_comm]
      have hvT_sq : ‖vTail‖ ^ 2 = sv := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [vTail, sv, Real.norm_eq_abs, sq_abs]
      rw [hs_inner, ← hvT_sq]
      calc (inner ℝ feat vTail) ^ 2 ≤ |inner ℝ feat vTail| ^ 2 := by rw [sq_abs]
        _ ≤ (‖feat‖ * ‖vTail‖) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm feat vTail) 2
        _ = ‖feat‖ ^ 2 * ‖vTail‖ ^ 2 := by ring
    have hv_norm : ‖v‖ ^ 2 = v0 ^ 2 + sv := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
      simp [v0, sv, Real.norm_eq_abs, sq_abs]
    have hk_bound : (σ / 2) * v0 ^ 2 ≤ (v0 + s) ^ 2 + (μ - σ / 2) * sv := by
      let k : ℝ := σ / 2
      have hk_eq : k = μ / (1 + μ + 2 * ‖feat‖ ^ 2) := by dsimp only [k, σ]; ring
      let u : ℝ := 1 + 2 * ‖feat‖ ^ 2
      have hu_pos : 0 < u := by positivity
      have h1mk : 1 - k = u / (u + μ) := by
        rw [hk_eq]; dsimp only [u]
        have hden : 1 + μ + 2 * ‖feat‖ ^ 2 ≠ 0 := by positivity
        field_simp [hden]; ring
      have h1mk_pos : 0 < 1 - k := by rw [h1mk]; positivity
      have h_comp : (v0 + s) ^ 2 - k * v0 ^ 2 + (k / (1 - k)) * s ^ 2 =
          (1 - k) * (v0 + s / (1 - k)) ^ 2 := by
        field_simp [h1mk_pos.ne']; ring
      have hratio : k / (1 - k) = μ / u := by
        rw [h1mk, hk_eq]; dsimp only [u]
        have hden : 1 + μ + 2 * ‖feat‖ ^ 2 ≠ 0 := by positivity
        field_simp [hden, hu_pos.ne']; ring
      have h_sq_ge : k * v0 ^ 2 - (μ / u) * s ^ 2 ≤ (v0 + s) ^ 2 := by
        rw [← hratio]
        linarith [h_comp, mul_nonneg h1mk_pos.le (sq_nonneg (v0 + s / (1 - k)))]
      have hmuk : μ - k = μ * (μ + 2 * ‖feat‖ ^ 2) / (u + μ) := by
        rw [hk_eq]; dsimp only [u]
        have hden : 1 + μ + 2 * ‖feat‖ ^ 2 ≠ 0 := by positivity
        field_simp [hden]; ring
      have h_feat_le : (μ / u) * s ^ 2 ≤ (μ - k) * sv := by
        have h1 : (μ / u) * s ^ 2 ≤ (μ / u) * (‖feat‖ ^ 2 * sv) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
        have h2 : (μ / u) * ‖feat‖ ^ 2 ≤ μ - k := by
          rw [hmuk, mul_comm, ← mul_div_assoc, div_le_div_iff₀ hu_pos (by positivity)]
          have hμ_nn : 0 ≤ μ := hμ.le
          have hf_nn : 0 ≤ ‖feat‖ ^ 2 := sq_nonneg _
          have hdiff : u * (μ * (μ + 2 * ‖feat‖ ^ 2)) - μ * ‖feat‖ ^ 2 * (u + μ) =
              μ ^ 2 + μ * ‖feat‖ ^ 2 + μ ^ 2 * ‖feat‖ ^ 2 + 2 * μ * (‖feat‖ ^ 2) ^ 2 := by
            dsimp only [u]; ring
          linarith [sq_nonneg μ, mul_nonneg hμ_nn hf_nn, mul_nonneg (sq_nonneg μ) hf_nn,
            mul_nonneg hμ_nn (sq_nonneg (‖feat‖ ^ 2))]
        calc (μ / u) * s ^ 2 ≤ (μ / u) * (‖feat‖ ^ 2 * sv) := h1
          _ = ((μ / u) * ‖feat‖ ^ 2) * sv := by ring
          _ ≤ (μ - k) * sv := mul_le_mul_of_nonneg_right h2 hsv_nn
      change k * v0 ^ 2 ≤ (v0 + s) ^ 2 + (μ - k) * sv
      linarith
    rw [hv_norm, mul_add]
    linarith
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  let L : EuclideanSpace ℝ (Fin 4) → ℝ := fun z ↦
    z.ofLp 0 + ∑ r : Fin 3, feat.ofLp r * z.ofLp r.succ
  have hL_aff : L (a • x + b • y) = a * L x + b * L y := by
    change (a * x.ofLp 0 + b * y.ofLp 0) +
        ∑ r : Fin 3, feat.ofLp r * (a * x.ofLp r.succ + b * y.ofLp r.succ) =
      a * (x.ofLp 0 + ∑ r : Fin 3, feat.ofLp r * x.ofLp r.succ) +
        b * (y.ofLp 0 + ∑ r : Fin 3, feat.ofLp r * y.ofLp r.succ)
    have hab_c : ∀ r : Fin 3,
        feat.ofLp r * (a * x.ofLp r.succ + b * y.ofLp r.succ) =
          a * (feat.ofLp r * x.ofLp r.succ) + b * (feat.ofLp r * y.ofLp r.succ) := fun r ↦ by ring
    simp_rw [hab_c, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  have hsq_id : ∀ u w : ℝ, (a * u + b * w - price) ^ 2 =
      a * (u - price) ^ 2 + b * (w - price) ^ 2 - a * b * (u - w) ^ 2 := fun u w ↦ by
    calc (a * u + b * w - price) ^ 2
        = ((a + b) * price - (a * u + b * w)) ^ 2 := by rw [hab]; ring
      _ = (a * (u - price) + b * (w - price)) ^ 2 := by ring
      _ = (a + b) * (a * (u - price) ^ 2 + b * (w - price) ^ 2) -
            a * b * ((u - price) - (w - price)) ^ 2 := by ring
      _ = a * (u - price) ^ 2 + b * (w - price) ^ 2 - a * b * (u - w) ^ 2 := by
          rw [hab]; ring
  have htail_id : (∑ r : Fin 3, ((a • x + b • y).ofLp r.succ) ^ 2) =
      a * (∑ r : Fin 3, (x.ofLp r.succ) ^ 2) + b * (∑ r : Fin 3, (y.ofLp r.succ) ^ 2) -
        a * b * ∑ r : Fin 3, ((x - y).ofLp r.succ) ^ 2 := by
    have hpt : ∀ r : Fin 3, ((a • x + b • y).ofLp r.succ) ^ 2 =
        a * (x.ofLp r.succ) ^ 2 + b * (y.ofLp r.succ) ^ 2 -
          a * b * ((x - y).ofLp r.succ) ^ 2 := by
      intro r
      have h1 : (a • x + b • y).ofLp r.succ = a * x.ofLp r.succ + b * y.ofLp r.succ := rfl
      have h2 : (x - y).ofLp r.succ = x.ofLp r.succ - y.ofLp r.succ := rfl
      rw [h1, h2]
      calc (a * x.ofLp r.succ + b * y.ofLp r.succ) ^ 2
          = (a + b) * (a * (x.ofLp r.succ) ^ 2 + b * (y.ofLp r.succ) ^ 2) -
              a * b * (x.ofLp r.succ - y.ofLp r.succ) ^ 2 := by ring
        _ = a * (x.ofLp r.succ) ^ 2 + b * (y.ofLp r.succ) ^ 2 -
              a * b * (x.ofLp r.succ - y.ofLp r.succ) ^ 2 := by rw [hab]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hdiff_L : L x - L y = (x - y).ofLp 0 + ∑ r : Fin 3, feat.ofLp r * (x - y).ofLp r.succ := by
    simp only [L, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]; ring
  have hobj_eq : housingVertexObj feat price μ (a • x + b • y) =
      a * housingVertexObj feat price μ x + b * housingVertexObj feat price μ y -
        a * b * ((L x - L y) ^ 2 + μ * ∑ r : Fin 3, ((x - y).ofLp r.succ) ^ 2) := by
    dsimp only [housingVertexObj]
    change (L (a • x + b • y) - price) ^ 2 +
      μ * ∑ r : Fin 3, ((a • x + b • y).ofLp r.succ) ^ 2 = _
    rw [hL_aff, hsq_id (L x) (L y), htail_id]
    change _ = a * ((L x - price) ^ 2 + μ * ∑ r : Fin 3, (x.ofLp r.succ) ^ 2) +
      b * ((L y - price) ^ 2 + μ * ∑ r : Fin 3, (y.ofLp r.succ) ^ 2) -
      a * b * ((L x - L y) ^ 2 + μ * ∑ r : Fin 3, ((x - y).ofLp r.succ) ^ 2)
    ring
  have hq := hquad (x - y)
  rw [← hdiff_L] at hq
  have hmul_ab := mul_le_mul_of_nonneg_left hq (mul_nonneg ha hb)
  rw [hobj_eq]
  simp only [smul_eq_mul]
  linarith

end HousingStrongConvexity

section NonVacuityBenchmarks

/-! ### 2. Non-Vacuous Benchmark Instantiations of Theorems 2.4, 2.5, and Repaired 3.2 -/

/-- **Non-vacuous benchmark for synchronous global and Q-linear convergence**:
on the coupled 2-block problem $\min \frac{1}{2} x_0^2 + \frac{1}{2} x_1^2$ subject to
$x_0 - x_1 = 0$ (a 2-vertex, 1-edge graph problem with $A_0 = 1$, $A_1 = -1$, $b = 0$,
$\sigma_i = 1$, $A_{\max} = 1$, $\varepsilon = 1/4$, $\rho = 1/4$), every hypothesis of
`pcpm_global_convergence` and `pcpm_linear_convergence` (closed convex nonempty domains, Slater CQ,
saddle-point existence, `IsAdmissibleStepSize`, and `HasLipschitzInvSaddle` with modulus $2$) is
jointly satisfied, yielding both asymptotic convergence to $(0, 0, 0)$ and explicit geometric
Q-linear contraction from $k \ge \bar{k}$. -/
theorem benchmark_twoBlock_sync_linear_and_global :
    let X : ∀ _ : Fin 2, Set (EuclideanSpace ℝ (Fin 1)) := fun _ ↦ Set.univ
    let f : ∀ _ : Fin 2, EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun _ xi ↦ (1 / 2 : ℝ) * (xi.ofLp 0) ^ 2
    let A : ∀ _ : Fin 2, Matrix (Fin 1) (Fin 1) ℝ :=
      fun i ↦ if i = 0 then (1 : Matrix (Fin 1) (Fin 1) ℝ) else -(1 : Matrix (Fin 1) (Fin 1) ℝ)
    let b : EuclideanSpace ℝ (Fin 1) := 0
    let g := emptyIneq (fun _ : Fin 2 ↦ 1)
    let s₀ : PCPMState 2 1 0 (fun _ : Fin 2 ↦ 1) :=
      { x := fun _ ↦ WithLp.toLp 2 (fun _ ↦ (1 : ℝ)), lam := 0, mu := 0 }
    ∃ (xStar : BlockVec (fun _ : Fin 2 ↦ 1)) (lamStar : EuclideanSpace ℝ (Fin 1))
      (muStar : EuclideanSpace ℝ (Fin 0)) (θ : ℝ) (kBar : ℕ),
      IsSaddlePoint X f A b g xStar lamStar muStar ∧
      0 < θ ∧ θ < 1 ∧
      (∀ k ≥ kBar,
        pcpmSaddleDistSq (pcpmIter X f A b g (1 / 4) s₀ (k + 1)) xStar lamStar muStar ≤
          θ ^ 2 * pcpmSaddleDistSq (pcpmIter X f A b g (1 / 4) s₀ k) xStar lamStar muStar) ∧
      (Tendsto (fun k ↦ (pcpmIter X f A b g (1 / 4) s₀ k).x) atTop (nhds xStar) ∧
        Tendsto (fun k ↦ (pcpmIter X f A b g (1 / 4) s₀ k).lam) atTop (nhds lamStar) ∧
        Tendsto (fun k ↦ (pcpmIter X f A b g (1 / 4) s₀ k).mu) atTop (nhds muStar)) := by
  let X : ∀ _ : Fin 2, Set (EuclideanSpace ℝ (Fin 1)) := fun _ ↦ Set.univ
  let f : ∀ _ : Fin 2, EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun _ xi ↦ (1 / 2 : ℝ) * (xi.ofLp 0) ^ 2
  let A : ∀ _ : Fin 2, Matrix (Fin 1) (Fin 1) ℝ :=
    fun i ↦ if i = 0 then (1 : Matrix (Fin 1) (Fin 1) ℝ) else -(1 : Matrix (Fin 1) (Fin 1) ℝ)
  let b : EuclideanSpace ℝ (Fin 1) := 0
  let g := emptyIneq (fun _ : Fin 2 ↦ 1)
  let xStar : BlockVec (fun _ : Fin 2 ↦ 1) := 0
  let lamStar : EuclideanSpace ℝ (Fin 1) := 0
  let muStar : EuclideanSpace ℝ (Fin 0) := 0
  let s₀ : PCPMState 2 1 0 (fun _ : Fin 2 ↦ 1) :=
    { x := fun _ ↦ WithLp.toLp 2 (fun _ ↦ (1 : ℝ)), lam := 0, mu := 0 }
  have hf_sc : ∀ i : Fin 2, StrongConvexOn Set.univ 1 (f i) := fun _ ↦ by
    refine ⟨convex_univ, fun x _ y _ a c ha hc hac ↦ ?_⟩
    dsimp only [f]
    simp only [smul_eq_mul]
    have hsq : ((a • x + c • y).ofLp 0) ^ 2 =
        a * (x.ofLp 0) ^ 2 + c * (y.ofLp 0) ^ 2 - a * c * (x.ofLp 0 - y.ofLp 0) ^ 2 := by
      have hid : (a • x + c • y).ofLp 0 = a * x.ofLp 0 + c * y.ofLp 0 := rfl
      rw [hid]
      calc (a * x.ofLp 0 + c * y.ofLp 0) ^ 2
          = (a + c) * (a * (x.ofLp 0) ^ 2 + c * (y.ofLp 0) ^ 2) -
              a * c * (x.ofLp 0 - y.ofLp 0) ^ 2 := by ring
        _ = a * (x.ofLp 0) ^ 2 + c * (y.ofLp 0) ^ 2 - a * c * (x.ofLp 0 - y.ofLp 0) ^ 2 := by
            rw [hac]; ring
    have hnorm : ‖x - y‖ ^ 2 = (x.ofLp 0 - y.ofLp 0) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_one, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    rw [hsq, hnorm]; linarith
  have hf_conv : ∀ i : Fin 2, ConvexOn ℝ (X i) (f i) := fun i ↦
    (hf_sc i).convexOn (fun r ↦ mul_nonneg (by norm_num) (sq_nonneg r))
  have haMax : aMax A = 1 := by
    rw [aMax_def]
    have hnorm : ∀ i : Fin 2, ‖toEuclideanCLM (A i)‖ = 1 := fun i ↦ by
      fin_cases i
      · have heq : toEuclideanCLM (A 0) = ContinuousLinearMap.id ℝ _ := by ext z j; simp [A]
        change ‖toEuclideanCLM (A 0)‖ = 1
        rw [heq, ContinuousLinearMap.norm_id]
      · have heq : toEuclideanCLM (A 1) = -ContinuousLinearMap.id ℝ _ := by ext z j; simp [A]
        change ‖toEuclideanCLM (A 1)‖ = 1
        rw [heq, norm_neg, ContinuousLinearMap.norm_id]
    have hsup : (Finset.univ.sup fun i : Fin 2 ↦ ‖toEuclideanCLM (A i)‖₊) =
        ‖toEuclideanCLM (A 0)‖₊ := by
      apply le_antisymm
      · refine Finset.sup_le fun i _ ↦ ?_
        change (‖toEuclideanCLM (A i)‖₊ : ℝ) ≤ ‖toEuclideanCLM (A 0)‖₊
        simp only [coe_nnNorm, hnorm i, hnorm 0, le_refl]
      · exact Finset.le_sup (f := fun i : Fin 2 ↦ ‖toEuclideanCLM (A i)‖₊) (Finset.mem_univ 0)
    rw [hsup, coe_nnNorm, hnorm 0]
  have hlip : HasLipschitzCoupling X g (fun _ _ ↦ 0) :=
    fun j _ ↦ Fin.elim0 j
  have hadm : IsAdmissibleStepSize 2 0 (aMax A) (lMax (N := 2) (M := 0) (fun _ _ ↦ 0))
      (1 / 4) (1 / 4) := by
    have hlmax0 : lMax (N := 2) (M := 0) (fun _ _ ↦ (0 : ℝ)) = 0 := by rw [lMax_def]; simp
    rw [isAdmissibleStepSize_def, haMax, hlmax0]
    norm_num
  have hxsad : IsSaddlePoint X f A b g xStar lamStar muStar := by
    refine ⟨fun _ ↦ mem_univ _, mem_nonnegOrthant_iff.mpr fun j ↦ Fin.elim0 j,
      fun _ _ _ ↦ by simp [lagrangian_def, xStar, lamStar, b], fun x _ ↦ ?_⟩
    simp only [lagrangian_def, xStar, lamStar, muStar, b, Fin.sum_univ_two, Finset.sum_empty,
      Pi.zero_apply, WithLp.ofLp_zero, sq, mul_zero, inner_zero_left, add_zero, f,
      Finset.univ_eq_empty]
    exact add_nonneg (mul_nonneg (by norm_num) (mul_self_nonneg _))
      (mul_nonneg (by norm_num) (mul_self_nonneg _))
  have hinv_sad : HasLipschitzInvSaddle X f A b g xStar lamStar muStar 1 2 := by
    refine ⟨hxsad, fun x' lam' mu' hsad' ↦ ?_, by norm_num, by norm_num,
      fun u v w x lam mu hmem _ ↦ ?_⟩
    · have hopt' := hsad'.isPrimalOptimal
      have hmin_v := hopt'.2 hxsad.isPrimalOptimal.1
      change ∑ i : Fin 2, f i (x' i) ≤ ∑ i : Fin 2, f i (xStar i) at hmin_v
      have h0 : ∑ i : Fin 2, f i (xStar i) = 0 := by simp [xStar, f]
      have h1 : ∑ i : Fin 2, f i (x' i) =
          (1 / 2 : ℝ) * ((x' 0).ofLp 0) ^ 2 + (1 / 2 : ℝ) * ((x' 1).ofLp 0) ^ 2 := by
        simp [Fin.sum_univ_two, f]
      rw [h0, h1] at hmin_v
      have hx00 : (x' 0).ofLp 0 = 0 := by nlinarith [sq_nonneg ((x' 1).ofLp 0)]
      have hx01 : (x' 1).ofLp 0 = 0 := by nlinarith [sq_nonneg ((x' 0).ofLp 0)]
      have hx'_eq : x' = xStar := by
        ext i r; fin_cases i <;> fin_cases r <;> simp [xStar, hx00, hx01]
      have hlin_eval : ∀ z : BlockVec (fun _ : Fin 2 ↦ 1),
          (linearCoupling A z).ofLp 0 = (z 0).ofLp 0 - (z 1).ofLp 0 := by
        intro z
        rw [linearCoupling_def, Fin.sum_univ_two, PiLp.add_apply, toEuclideanCLM_apply,
          toEuclideanCLM_apply]
        simp [A, sub_eq_add_neg]
      have hinner1 : ∀ p q : EuclideanSpace ℝ (Fin 1),
          inner ℝ p q = p.ofLp 0 * q.ofLp 0 := fun p q ↦ by
        simp [PiLp.inner_apply, mul_comm]
      have hlam'_eq : lam' = lamStar := by
        let z0 : BlockVec (fun _ : Fin 2 ↦ 1) :=
          fun i ↦ if i = 0 then WithLp.toLp 2 (fun _ ↦ -(lam'.ofLp 0)) else 0
        have hmin0 := hsad'.2.2.2 z0 (fun _ ↦ mem_univ _)
        rw [hx'_eq] at hmin0
        simp only [lagrangian_def, Fin.sum_univ_two, Fin.sum_univ_zero, add_zero, PiLp.sub_apply,
          hinner1, hlin_eval] at hmin0
        have hfx : f 0 (xStar 0) + f 1 (xStar 1) = 0 := by simp [f, xStar]
        have hfz : f 0 (z0 0) + f 1 (z0 1) = (1 / 2 : ℝ) * (lam'.ofLp 0) ^ 2 := by
          simp [f, z0]
        have hlz : (z0 0).ofLp 0 - (z0 1).ofLp 0 = -(lam'.ofLp 0) := by simp [z0]
        have hlx : (xStar 0).ofLp 0 - (xStar 1).ofLp 0 = 0 := by simp [xStar]
        rw [hfx, hfz, hlz, hlx] at hmin0
        have hl0 : lam'.ofLp 0 = 0 := by
          have hb0 : (b : EuclideanSpace ℝ (Fin 1)).ofLp 0 = 0 := rfl
          rw [hb0] at hmin0
          nlinarith
        ext j; fin_cases j; simp [lamStar, hl0]
      exact ⟨hx'_eq, hlam'_eq, by ext j; exact Fin.elim0 j⟩
    · rw [mem_invSaddleMap_iff] at hmem
      rcases hmem with ⟨_, _, hdu, hpr⟩
      have hlin_eval : ∀ z : BlockVec (fun _ : Fin 2 ↦ 1),
          (linearCoupling A z).ofLp 0 = (z 0).ofLp 0 - (z 1).ofLp 0 := by
        intro z
        rw [linearCoupling_def, Fin.sum_univ_two, PiLp.add_apply, toEuclideanCLM_apply,
          toEuclideanCLM_apply]
        simp [A, sub_eq_add_neg]
      have hinner1 : ∀ p q : EuclideanSpace ℝ (Fin 1),
          inner ℝ p q = p.ofLp 0 * q.ofLp 0 := fun p q ↦ by
        simp [PiLp.inner_apply, mul_comm]
      have hu_quad : ∀ i₀ : Fin 2, ∀ t : ℝ, 0 ≤
          ((x i₀).ofLp 0 + (if i₀ = 0 then lam.ofLp 0 else -lam.ofLp 0) - (u i₀).ofLp 0) * t +
            (1 / 2 : ℝ) * t ^ 2 := by
        intro i₀ t
        let y : BlockVec (fun _ : Fin 2 ↦ 1) :=
          fun i ↦ if i = i₀ then x i₀ + WithLp.toLp 2 (fun _ ↦ t) else x i
        have h := hpr y (fun _ ↦ mem_univ _)
        simp only [lagrangian_def, Fin.sum_univ_two, Fin.sum_univ_zero, add_zero, PiLp.sub_apply,
          hinner1, hlin_eval, f] at h
        have hb0 : (b : EuclideanSpace ℝ (Fin 1)).ofLp 0 = 0 := rfl
        rw [hb0] at h
        fin_cases i₀
        · simp only [Fin.zero_eta, Fin.isValue, ite_true] at y ⊢
          have hy0 : (y 0).ofLp 0 = (x 0).ofLp 0 + t := by simp [y]
          have hy1 : (y 1).ofLp 0 = (x 1).ofLp 0 := by simp [y]
          have h' : (1 / 2 : ℝ) * ((x 0).ofLp 0) ^ 2 + (1 / 2 : ℝ) * ((x 1).ofLp 0) ^ 2 +
              lam.ofLp 0 * ((x 0).ofLp 0 - (x 1).ofLp 0 - 0) -
              ((x 0).ofLp 0 * (u 0).ofLp 0 + (x 1).ofLp 0 * (u 1).ofLp 0) ≤
              (1 / 2 : ℝ) * ((x 0).ofLp 0 + t) ^ 2 + (1 / 2 : ℝ) * ((x 1).ofLp 0) ^ 2 +
              lam.ofLp 0 * (((x 0).ofLp 0 + t) - (x 1).ofLp 0 - 0) -
              (((x 0).ofLp 0 + t) * (u 0).ofLp 0 + (x 1).ofLp 0 * (u 1).ofLp 0) := by
            simpa only [Fin.isValue, hy0, hy1] using h
          have hid : (1 / 2 : ℝ) * ((x 0).ofLp 0 + t) ^ 2 + (1 / 2 : ℝ) * ((x 1).ofLp 0) ^ 2 +
              lam.ofLp 0 * (((x 0).ofLp 0 + t) - (x 1).ofLp 0 - 0) -
              (((x 0).ofLp 0 + t) * (u 0).ofLp 0 + (x 1).ofLp 0 * (u 1).ofLp 0) -
              ((1 / 2 : ℝ) * ((x 0).ofLp 0) ^ 2 + (1 / 2 : ℝ) * ((x 1).ofLp 0) ^ 2 +
              lam.ofLp 0 * ((x 0).ofLp 0 - (x 1).ofLp 0 - 0) -
              ((x 0).ofLp 0 * (u 0).ofLp 0 + (x 1).ofLp 0 * (u 1).ofLp 0)) =
              ((x 0).ofLp 0 + lam.ofLp 0 - (u 0).ofLp 0) * t + (1 / 2 : ℝ) * t ^ 2 := by ring
          rw [← hid]; exact sub_nonneg.mpr h'
        · simp only [Fin.mk_one, Fin.isValue, Fin.reduceEq, ite_false] at y ⊢
          have hy0 : (y 0).ofLp 0 = (x 0).ofLp 0 := by simp [y]
          have hy1 : (y 1).ofLp 0 = (x 1).ofLp 0 + t := by simp [y]
          have h' : (1 / 2 : ℝ) * ((x 0).ofLp 0) ^ 2 + (1 / 2 : ℝ) * ((x 1).ofLp 0) ^ 2 +
              lam.ofLp 0 * ((x 0).ofLp 0 - (x 1).ofLp 0 - 0) -
              ((x 0).ofLp 0 * (u 0).ofLp 0 + (x 1).ofLp 0 * (u 1).ofLp 0) ≤
              (1 / 2 : ℝ) * ((x 0).ofLp 0) ^ 2 + (1 / 2 : ℝ) * ((x 1).ofLp 0 + t) ^ 2 +
              lam.ofLp 0 * ((x 0).ofLp 0 - ((x 1).ofLp 0 + t) - 0) -
              ((x 0).ofLp 0 * (u 0).ofLp 0 + ((x 1).ofLp 0 + t) * (u 1).ofLp 0) := by
            simpa only [Fin.isValue, hy0, hy1] using h
          have hid : (1 / 2 : ℝ) * ((x 0).ofLp 0) ^ 2 + (1 / 2 : ℝ) * ((x 1).ofLp 0 + t) ^ 2 +
              lam.ofLp 0 * ((x 0).ofLp 0 - ((x 1).ofLp 0 + t) - 0) -
              ((x 0).ofLp 0 * (u 0).ofLp 0 + ((x 1).ofLp 0 + t) * (u 1).ofLp 0) -
              ((1 / 2 : ℝ) * ((x 0).ofLp 0) ^ 2 + (1 / 2 : ℝ) * ((x 1).ofLp 0) ^ 2 +
              lam.ofLp 0 * ((x 0).ofLp 0 - (x 1).ofLp 0 - 0) -
              ((x 0).ofLp 0 * (u 0).ofLp 0 + (x 1).ofLp 0 * (u 1).ofLp 0)) =
              ((x 1).ofLp 0 + (-lam.ofLp 0) - (u 1).ofLp 0) * t + (1 / 2 : ℝ) * t ^ 2 := by ring
          rw [← hid]; exact sub_nonneg.mpr h'
      have hu_eq : (x 0).ofLp 0 + lam.ofLp 0 = (u 0).ofLp 0 ∧
          (x 1).ofLp 0 - lam.ofLp 0 = (u 1).ofLp 0 := by
        constructor
        · by_contra hne
          let c := (x 0).ofLp 0 + lam.ofLp 0 - (u 0).ofLp 0
          have hc : 0 < c ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
          have h0 := hu_quad 0 (-c); simp only [ite_true] at h0; nlinarith
        · by_contra hne
          let c := (x 1).ofLp 0 - lam.ofLp 0 - (u 1).ofLp 0
          have hc : 0 < c ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
          have h1 := hu_quad 1 (-c); simp only [Fin.reduceEq, ite_false] at h1; nlinarith
      have hlam_eq : (x 0).ofLp 0 - (x 1).ofLp 0 = -v.ofLp 0 := by
        have h1 := hdu (lam + (linearCoupling A x - b + v)) 0
          (mem_nonnegOrthant_iff.mpr fun j ↦ Fin.elim0 j)
        have hmuw : inner ℝ mu w = 0 := by
          rw [PiLp.inner_apply]; simp [Finset.univ_eq_empty]
        simp only [lagrangian_def, Finset.sum_empty, Finset.univ_eq_empty, add_zero,
          inner_zero_left, hmuw, inner_add_left] at h1
        have hlin_zero : linearCoupling A x - b + v = 0 := by
          by_contra hne
          have hpos : 0 < ‖linearCoupling A x - b + v‖ ^ 2 :=
            sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne)
          have h2 : inner ℝ (linearCoupling A x - b + v) (linearCoupling A x - b + v) ≤ 0 := by
            rw [inner_add_right, inner_add_left, inner_add_left]
            linarith
          rw [real_inner_self_eq_norm_sq] at h2
          linarith
        have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0) hlin_zero
        rw [PiLp.add_apply, PiLp.sub_apply, hlin_eval] at h0
        have hb0 : (b : EuclideanSpace ℝ (Fin 1)).ofLp 0 = 0 := rfl
        rw [hb0] at h0
        change (x 0).ofLp 0 - (x 1).ofLp 0 - 0 + v.ofLp 0 = 0 at h0
        linarith
      set dx0 := (x 0).ofLp 0; set dx1 := (x 1).ofLp 0; set dl := lam.ofLp 0
      set du0 := (u 0).ofLp 0; set du1 := (u 1).ofLp 0; set dv := v.ofLp 0
      have e0 : dx0 + dl = du0 := hu_eq.1
      have e1 : dx1 - dl = du1 := hu_eq.2
      have e2 : dx0 - dx1 = -dv := hlam_eq
      have hsq_bound : dx0 ^ 2 + dx1 ^ 2 + dl ^ 2 ≤ 4 * (du0 ^ 2 + du1 ^ 2 + dv ^ 2) := by
        have hdx0 : 2 * dx0 = du0 + du1 - dv := by linarith [e0, e1, e2]
        have hdx1 : 2 * dx1 = du0 + du1 + dv := by linarith [e0, e1, e2]
        have h2l : 2 * dl = du0 - du1 + dv := by linarith [e0, e1, e2]
        have h_dx : 4 * (dx0 ^ 2 + dx1 ^ 2) = 2 * ((du0 + du1) ^ 2 + dv ^ 2) := by
          rw [show 4 * (dx0 ^ 2 + dx1 ^ 2) = (2 * dx0) ^ 2 + (2 * dx1) ^ 2 by ring, hdx0, hdx1]
          ring
        have h_dl : 4 * dl ^ 2 = (du0 - du1 + dv) ^ 2 := by
          rw [show 4 * dl ^ 2 = (2 * dl) ^ 2 by ring, h2l]
        have h_a : (du0 + du1) ^ 2 ≤ 2 * (du0 ^ 2 + du1 ^ 2) := by
          nlinarith [sq_nonneg (du0 - du1)]
        have h_b : (du0 - du1 + dv) ^ 2 ≤ 3 * ((du0 - du1) ^ 2 + dv ^ 2) := by
          nlinarith [sq_nonneg ((du0 - du1) - 2 * dv)]
        have h_c : (du0 - du1) ^ 2 ≤ 2 * (du0 ^ 2 + du1 ^ 2) := by
          nlinarith [sq_nonneg (du0 + du1)]
        linarith [sq_nonneg du0, sq_nonneg du1, sq_nonneg dv]
      have hlhs : blockNormSq (x - xStar) + ‖lam - lamStar‖ ^ 2 + ‖mu - muStar‖ ^ 2 =
          dx0 ^ 2 + dx1 ^ 2 + dl ^ 2 := by
        have hx_eq : blockNormSq (x - xStar) = dx0 ^ 2 + dx1 ^ 2 := by
          rw [blockNormSq_def]
          simp [xStar, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, dx0, dx1,
            Real.norm_eq_abs, sq_abs]
        have hl_eq : ‖lam - lamStar‖ ^ 2 = dl ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [lamStar, dl, Real.norm_eq_abs, sq_abs]
        have hm_eq : ‖mu - muStar‖ ^ 2 = 0 := by rw [EuclideanSpace.norm_sq_eq]; simp
        linarith
      have hrhs : blockNormSq u + ‖v‖ ^ 2 + ‖w‖ ^ 2 = du0 ^ 2 + du1 ^ 2 + dv ^ 2 := by
        have hu_eq' : blockNormSq u = du0 ^ 2 + du1 ^ 2 := by
          rw [blockNormSq_def]
          simp [Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, du0, du1, Real.norm_eq_abs, sq_abs]
        have hv_eq : ‖v‖ ^ 2 = dv ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [dv, Real.norm_eq_abs, sq_abs]
        have hw_eq : ‖w‖ ^ 2 = 0 := by rw [EuclideanSpace.norm_sq_eq]; simp
        linarith
      rw [hlhs, hrhs]; norm_num at hsq_bound ⊢; exact hsq_bound
  obtain ⟨θ, hθ0, hθ1, kBar, hlin⟩ := pcpm_linear_convergence hinv_sad (fun _ ↦ ⟨0, mem_univ _⟩)
    (fun _ ↦ isClosed_univ) (fun _ ↦ convex_univ) hf_conv
    (fun _ ↦ Continuous.continuousOn (by dsimp [f]; fun_prop))
    (fun j _ ↦ Fin.elim0 j) (fun j _ ↦ Fin.elim0 j) hlip (by norm_num) hadm s₀
  obtain ⟨x', lam', mu', _, _, hx'_tend, hlam'_tend, hmu'_tend⟩ := pcpm_global_convergence
    hxsad (fun _ ↦ ⟨0, mem_univ _⟩) (fun _ ↦ isClosed_univ) hf_conv
    (fun _ ↦ Continuous.continuousOn (by dsimp [f]; fun_prop))
    (fun j _ ↦ Fin.elim0 j) (fun j _ ↦ Fin.elim0 j) hlip (by norm_num) hadm s₀
  have hdist0 : Tendsto (fun k ↦ pcpmSaddleDistSq (pcpmIter X f A b g (1 / 4) s₀ k)
      xStar lamStar muStar) atTop (nhds 0) := by
    have hshift : Tendsto (fun j ↦ pcpmSaddleDistSq (pcpmIter X f A b g (1 / 4) s₀ (kBar + j))
        xStar lamStar muStar) atTop (nhds 0) := by
      have hle_pow : ∀ j : ℕ,
          pcpmSaddleDistSq (pcpmIter X f A b g (1 / 4) s₀ (kBar + j)) xStar lamStar muStar ≤
            (θ ^ 2) ^ j * pcpmSaddleDistSq (pcpmIter X f A b g (1 / 4) s₀ kBar)
              xStar lamStar muStar := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          rw [← add_assoc, pow_succ', mul_assoc]
          exact (hlin (kBar + j) (by omega)).trans
            (mul_le_mul_of_nonneg_left ih (sq_nonneg θ))
      have hpow0 : Tendsto (fun j ↦ (θ ^ 2) ^ j *
          pcpmSaddleDistSq (pcpmIter X f A b g (1 / 4) s₀ kBar) xStar lamStar muStar)
          atTop (nhds 0) := by
        have hθ2_lt : θ ^ 2 < 1 := by nlinarith
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg θ) hθ2_lt).mul_const _
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow0
        (fun _ ↦ pcpmSaddleDistSq_nonneg _ _ _ _) hle_pow
    exact (tendsto_add_atTop_iff_nat kBar).mp (by simpa only [Nat.add_comm] using hshift)
  have hdist_lim : Tendsto (fun k ↦ pcpmSaddleDistSq (pcpmIter X f A b g (1 / 4) s₀ k)
      xStar lamStar muStar) atTop
      (nhds (pcpmSaddleDistSq ⟨x', lam', mu'⟩ xStar lamStar muStar)) := by
    have hx_t : Tendsto (fun k ↦ ∑ i : Fin 2,
        ‖(pcpmIter X f A b g (1 / 4) s₀ k).x i - xStar i‖ ^ 2) atTop
        (nhds (∑ i : Fin 2, ‖x' i - xStar i‖ ^ 2)) := by
      simp only [Fin.sum_univ_two]
      exact (((tendsto_pi_nhds.mp hx'_tend 0).sub_const _).norm.pow 2).add
        (((tendsto_pi_nhds.mp hx'_tend 1).sub_const _).norm.pow 2)
    have hl_t : Tendsto (fun k ↦ ‖(pcpmIter X f A b g (1 / 4) s₀ k).lam - lamStar‖ ^ 2)
        atTop (nhds (‖lam' - lamStar‖ ^ 2)) :=
      (hlam'_tend.sub_const _).norm.pow 2
    have hm_t : Tendsto (fun k ↦ ‖(pcpmIter X f A b g (1 / 4) s₀ k).mu - muStar‖ ^ 2)
        atTop (nhds (‖mu' - muStar‖ ^ 2)) :=
      (hmu'_tend.sub_const _).norm.pow 2
    change Tendsto (fun k ↦
        (∑ i : Fin 2, ‖(pcpmIter X f A b g (1 / 4) s₀ k).x i - xStar i‖ ^ 2) +
          ‖(pcpmIter X f A b g (1 / 4) s₀ k).lam - lamStar‖ ^ 2 +
            ‖(pcpmIter X f A b g (1 / 4) s₀ k).mu - muStar‖ ^ 2)
      atTop (nhds ((∑ i : Fin 2, ‖x' i - xStar i‖ ^ 2) +
        ‖lam' - lamStar‖ ^ 2 + ‖mu' - muStar‖ ^ 2))
    exact (hx_t.add hl_t).add hm_t
  have heq0 : pcpmSaddleDistSq ⟨x', lam', mu'⟩ xStar lamStar muStar = 0 :=
    tendsto_nhds_unique hdist_lim hdist0
  rw [pcpmSaddleDistSq_eq_zero_iff] at heq0
  rcases heq0 with ⟨rfl, rfl, rfl⟩
  exact ⟨xStar, lamStar, muStar, θ, kBar, hxsad, hθ0, hθ1, hlin, hx'_tend, hlam'_tend, hmu'_tend⟩

/-- **Non-vacuous benchmark for asynchronous $O(1/K)$ sublinear convergence on the edge-slack
graph reformulation**:
on a 2-vertex, 1-edge graph ($V = 2, p = 1, d = 1$, $h_0(x) = \frac{1}{2} x^2$,
$h_1(x) = \frac{1}{2} (x - 1)^2$, $\omega = 1, w_0 = 1$, giving $V + p = 3$ blocks with
$\sigma_{\min} = 1$, $A_{\max} = 1$, $\tau = 2$, $\rho = 1/96$, active schedule
updating all blocks on even steps and block 0 on odd steps), every hypothesis of
`graphRef2_asyncPCPM_sublinear_convergence` holds jointly on a non-degenerate graph instance,
certifying explicit $O(1/K)$ ergodic convergence on the 3-block asynchronous trajectory. -/
theorem benchmark_graphRef2_async_sublinear :
    let X : Fin 2 → Set (EuclideanSpace ℝ (Fin 1)) := fun _ ↦ Set.univ
    let h : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun v xv ↦ if v = 0 then (1 / 2 : ℝ) * (xv.ofLp 0) ^ 2
        else (1 / 2 : ℝ) * (xv.ofLp 0 - 1) ^ 2
    let ω : ℝ := 1
    let w : Fin 1 → ℝ := fun _ ↦ 1
    let edges : Fin 1 → Fin 2 × Fin 2 := fun _ ↦ (0, 1)
    let xOpt : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      fun v ↦ if v = 0 then WithLp.toLp 2 (fun _ ↦ (2 / 5 : ℝ))
        else WithLp.toLp 2 (fun _ ↦ (3 / 5 : ℝ))
    let active : ℕ → Finset (Fin (2 + 1)) :=
      fun k ↦ if k % 2 = 0 then Finset.univ else {0}
    let ρ : ℝ := 1 / 96
    let x₀ : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let z₀ : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let lam₀ : EuclideanSpace ℝ (Fin (1 * 1)) := 0
    ∃ lamStar : EuclideanSpace ℝ (Fin (1 * 1)),
      IsLinearSaddlePoint (graphRef2X X) (graphRef2F h ω w) (graphRef2A 1 edges) 0
        (graphRef2Pack xOpt (fun e ↦ xOpt (edges e).1 - xOpt (edges e).2)) lamStar ∧
      ∀ K : ℕ, 0 < K →
        ‖linearCoupling (graphRef2A 1 edges)
          (asyncErgodicAvg (graphRef2X X) (graphRef2F h ω w) (graphRef2A 1 edges) 0 ρ active
            (asyncPCPMInit (graphRef2A 1 edges) 0 ρ (graphRef2Pack x₀ z₀) lam₀) K) - 0‖ ≤
          (((1 / (2 * ρ)) * (‖lam₀ - lamStar‖ + 1) ^ 2 +
            ((2 : ℝ) / (2 * ρ) * blockNormSq (graphRef2Pack x₀ z₀ -
              graphRef2Pack xOpt (fun e ↦ xOpt (edges e).1 - xOpt (edges e).2)) +
              (2 : ℝ) * 3 * ρ *
                ‖linearCoupling (graphRef2A 1 edges) (graphRef2Pack x₀ z₀) - 0‖ ^ 2 / 2))) /
            (K : ℝ) := by
  let X : Fin 2 → Set (EuclideanSpace ℝ (Fin 1)) := fun _ ↦ Set.univ
  let h : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun v xv ↦ if v = 0 then (1 / 2 : ℝ) * (xv.ofLp 0) ^ 2
      else (1 / 2 : ℝ) * (xv.ofLp 0 - 1) ^ 2
  let ω : ℝ := 1
  let w : Fin 1 → ℝ := fun _ ↦ 1
  let edges : Fin 1 → Fin 2 × Fin 2 := fun _ ↦ (0, 1)
  let xOpt : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    fun v ↦ if v = 0 then WithLp.toLp 2 (fun _ ↦ (2 / 5 : ℝ))
      else WithLp.toLp 2 (fun _ ↦ (3 / 5 : ℝ))
  let active : ℕ → Finset (Fin 3) := fun k ↦ if k % 2 = 0 then Finset.univ else {0}
  let ρ : ℝ := 1 / 96
  let x₀ : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let z₀ : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let lam₀ : EuclideanSpace ℝ (Fin 1) := 0
  have hopt : IsGraphOptimal X h ω w edges xOpt := by
    rw [isGraphOptimal_def]
    refine ⟨fun _ ↦ mem_univ _, fun y _ ↦ ?_⟩
    have hy01 : ‖y (edges 0).1 - y (edges 0).2‖ ^ 2 = ((y 0).ofLp 0 - (y 1).ofLp 0) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [edges, Real.norm_eq_abs, sq_abs]
    have hx01 : ‖xOpt (edges 0).1 - xOpt (edges 0).2‖ ^ 2 = (1 / 5 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [edges, xOpt, Real.norm_eq_abs, sq_abs]; norm_num
    have hx0 : (xOpt 0).ofLp 0 = 2 / 5 := rfl
    have hx1 : (xOpt 1).ofLp 0 = 3 / 5 := rfl
    have hh0 : ∀ z, h 0 z = (1 / 2 : ℝ) * (z.ofLp 0) ^ 2 := fun _ ↦ rfl
    have hh1 : ∀ z, h 1 z = (1 / 2 : ℝ) * (z.ofLp 0 - 1) ^ 2 := fun _ ↦ rfl
    have hw0 : w 0 = 1 := rfl
    have hω0 : ω = 1 := rfl
    rw [graphObj_def, graphObj_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_one,
      Fin.sum_univ_one, hy01, hx01]
    simp only [Fin.isValue]
    rw [hh0, hh0, hh1, hh1, hx0, hx1, hw0, hω0]
    have hdiff : (1 / 2 : ℝ) * (y 0).ofLp 0 ^ 2 + (1 / 2 : ℝ) * ((y 1).ofLp 0 - 1) ^ 2 +
        1 * (1 * ((y 0).ofLp 0 - (y 1).ofLp 0) ^ 2) -
        ((1 / 2 : ℝ) * (2 / 5) ^ 2 + (1 / 2 : ℝ) * (3 / 5 - 1) ^ 2 + 1 * (1 * (1 / 5) ^ 2)) =
      (1 / 2 : ℝ) * ((y 0).ofLp 0 - 2 / 5) ^ 2 + (1 / 2 : ℝ) * ((y 1).ofLp 0 - 3 / 5) ^ 2 +
        (((y 0).ofLp 0 - 2 / 5) - ((y 1).ofLp 0 - 3 / 5)) ^ 2 := by ring
    have hnn : 0 ≤ (1 / 2 : ℝ) * ((y 0).ofLp 0 - 2 / 5) ^ 2 +
        (1 / 2 : ℝ) * ((y 1).ofLp 0 - 3 / 5) ^ 2 +
        (((y 0).ofLp 0 - 2 / 5) - ((y 1).ofLp 0 - 3 / 5)) ^ 2 := by positivity
    linarith
  have hstrong : HasStrongConvexObjectives X h (fun _ ↦ 1) := by
    intro v
    refine ⟨by norm_num, ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩, ?_⟩
    · have hid : ∀ u w c : ℝ, (a * u + b * w - c) ^ 2 =
          a * (u - c) ^ 2 + b * (w - c) ^ 2 - a * b * (u - w) ^ 2 := fun u w c ↦ by
        calc (a * u + b * w - c) ^ 2
            = (a * u + b * w - (a + b) * c) ^ 2 := by rw [hab, one_mul]
          _ = (a * (u - c) + b * (w - c)) ^ 2 := by ring
          _ = (a + b) * (a * (u - c) ^ 2 + b * (w - c) ^ 2) - a * b * (u - w) ^ 2 := by ring
          _ = a * (u - c) ^ 2 + b * (w - c) ^ 2 - a * b * (u - w) ^ 2 := by rw [hab]; ring
      have hnorm : ‖x - y‖ ^ 2 = (x.ofLp 0 - y.ofLp 0) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
      have hxy : (a • x + b • y).ofLp 0 = a * x.ofLp 0 + b * y.ofLp 0 := rfl
      fin_cases v
      · change (1 / 2 : ℝ) * ((a • x + b • y).ofLp 0) ^ 2 ≤
            a * ((1 / 2 : ℝ) * (x.ofLp 0) ^ 2) + b * ((1 / 2 : ℝ) * (y.ofLp 0) ^ 2) -
              a * b * ((1 : ℝ) / 2 * ‖x - y‖ ^ 2)
        rw [hxy, hnorm]; linarith [hid (x.ofLp 0) (y.ofLp 0) 0]
      · change (1 / 2 : ℝ) * ((a • x + b • y).ofLp 0 - 1) ^ 2 ≤
            a * ((1 / 2 : ℝ) * (x.ofLp 0 - 1) ^ 2) + b * ((1 / 2 : ℝ) * (y.ofLp 0 - 1) ^ 2) -
              a * b * ((1 : ℝ) / 2 * ‖x - y‖ ^ 2)
        rw [hxy, hnorm]; linarith [hid (x.ofLp 0) (y.ofLp 0) 1]
    · fin_cases v
      · exact (by fun_prop : Continuous fun xv : EuclideanSpace ℝ (Fin 1) ↦
          (1 / 2 : ℝ) * (xv.ofLp 0) ^ 2).continuousOn
      · exact (by fun_prop : Continuous fun xv : EuclideanSpace ℝ (Fin 1) ↦
          (1 / 2 : ℝ) * (xv.ofLp 0 - 1) ^ 2).continuousOn
  have hnd : HasNonincreasingDelays 2 active := by
    let p : Fin 3 → ℕ := fun i ↦ if i = 0 then 1 else 2
    refine hasNonincreasingDelays_of_hasPeriodicDelays (⟨by norm_num, ?_, ?_⟩ :
      HasPeriodicDelays 2 p active)
    · intro i; fin_cases i <;> simp [p]
    · intro k i; fin_cases i <;> by_cases hk : k % 2 = 0 <;>
        simp [p, active, hk, Nat.dvd_iff_mod_eq_zero]
  have haMax_le : aMax (graphRef2A 1 edges) ≤ 1 := by
    rw [aMax_def]
    have hnorm_le : ∀ i : Fin 3, ‖toEuclideanCLM (graphRef2A 1 edges i)‖ ≤ 1 := fun i ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun z ↦ ?_
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      have huniv : (Finset.univ : Finset (Fin (1 * 1))) = {0} := by decide
      rw [huniv, Finset.sum_singleton, Finset.sum_singleton]
      simp only [Real.norm_eq_abs, sq_abs]
      rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, ofLp_toEuclideanCLM,
        Matrix.mulVec, dotProduct, Fin.sum_univ_one]
      have hsymm : finProdFinEquiv.symm (0 : Fin (1 * 1)) = (0, 0) := rfl
      rw [graphRef2A_apply]
      fin_cases i <;> simp [edges, hsymm]
    have hsup_nn :
        (Finset.univ.sup fun i : Fin 3 ↦ ‖toEuclideanCLM (graphRef2A 1 edges i)‖₊) ≤
          (1 : NNReal) :=
      Finset.sup_le fun i _ ↦ hnorm_le i
    exact_mod_cast hsup_nn
  have hstep :
      (max (3 * ((2 : ℕ) : ℝ) - 2) 2 ^ 2 * ((2 + 1 : ℕ) : ℝ) * aMax (graphRef2A 1 edges) ^ 2) *
          ρ ≤
        sigmaMin (fun i : Fin 3 ↦
          if hi : i.1 < 2 then (1 : ℝ) else 2 * ω * w ⟨i.1 - 2, by omega⟩) := by
    have hsig : sigmaMin (fun i : Fin 3 ↦
        if hi : i.1 < 2 then (1 : ℝ) else 2 * ω * w ⟨i.1 - 2, by omega⟩) = 1 := by
      rw [sigmaMin_eq_inf']
      have hsup : (Finset.univ.sup' Finset.univ_nonempty fun i : Fin 3 ↦
          OrderDual.toDual (if hi : i.1 < 2 then (1 : ℝ) else 2 * ω * w ⟨i.1 - 2, by omega⟩)) =
          OrderDual.toDual (1 : ℝ) := by
        apply le_antisymm
        · refine Finset.sup'_le _ _ fun i _ ↦ ?_
          fin_cases i
          · rw [OrderDual.toDual_le_toDual]
            change (1 : ℝ) ≤
              if hi : (0 : Fin 3).1 < 2 then (1 : ℝ)
              else 2 * ω * w ⟨(0 : Fin 3).1 - 2, by omega⟩
            rw [dite_eq_left_iff.mpr fun h ↦ absurd (by omega : (0 : Fin 3).1 < 2) h]
          · rw [OrderDual.toDual_le_toDual]
            change (1 : ℝ) ≤
              if hi : (1 : Fin 3).1 < 2 then (1 : ℝ)
              else 2 * ω * w ⟨(1 : Fin 3).1 - 2, by omega⟩
            rw [dite_eq_left_iff.mpr fun h ↦ absurd (by omega : (1 : Fin 3).1 < 2) h]
          · rw [OrderDual.toDual_le_toDual]
            change (1 : ℝ) ≤
              if hi : (2 : Fin 3).1 < 2 then (1 : ℝ)
              else 2 * ω * w ⟨(2 : Fin 3).1 - 2, by omega⟩
            rw [dite_eq_right_iff.mpr fun h ↦ absurd h (by omega : ¬ ((2 : Fin 3).1 < 2))]
            norm_num [ω, w]
        · exact Finset.le_sup' (f := fun i : Fin 3 ↦ OrderDual.toDual
            (if hi : i.1 < 2 then (1 : ℝ) else 2 * ω * w ⟨i.1 - 2, by omega⟩))
            (Finset.mem_univ 0)
      exact congrArg OrderDual.ofDual hsup
    rw [hsig]
    have ha_sq : aMax (graphRef2A 1 edges) ^ 2 ≤ 1 := by
      have ha_nn : 0 ≤ aMax (graphRef2A 1 edges) := aMax_nonneg _
      nlinarith [haMax_le]
    have hcoef : max (3 * ((2 : ℕ) : ℝ) - 2) 2 ^ 2 * ((2 + 1 : ℕ) : ℝ) = 48 := by norm_num
    rw [hcoef]; dsimp only [ρ]; linarith
  obtain ⟨lamStar, hsaddle, hconv⟩ := graphRef2_asyncPCPM_sublinear_convergence
    (fun _ ↦ isClosed_univ) ⟨fun _ ↦ 0, fun _ ↦ interior_subset_intrinsicInterior (by simp)⟩
    hopt hstrong (by norm_num : 0 < ω) (fun _ ↦ by norm_num [w]) hnd (by norm_num [ρ])
    hstep x₀ (fun _ ↦ mem_univ _) z₀ lam₀
  exact ⟨lamStar, hsaddle, fun K hK ↦ (hconv K hK).2.1⟩

end NonVacuityBenchmarks

end Papers.arxiv_2103_13560
