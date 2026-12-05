module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan T. R. Rosenman, Santiago Olivella,
   "Recalibration of Predictive Models as Approximate Probabilistic Updates", arXiv:2112.06674
   (v1), https://arxiv.org/abs/2112.06674. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.CrossEntropy.Bernoulli
public import PaperLib.Statistics.Sequential.InformationBound
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Topology.Order.IntermediateValue

/-!
# The Logit Shift, Existence and Uniqueness, KL Divergence Optimality, and Logistic Intercept Shift

This module formalizes the logit-shift recalibration operator, the unique solvability of the
aggregate calibration equation, and the two variational and regression characterizations from
`arXiv:2112.06674v1` (Section 1, Section 5, Appendix A, and Appendix B):

1. **Unit and aggregate logit-shift functions**:
   - `logitShiftUnit`: the single-unit logit-shift map
     $f(x, s) = \frac{1}{1 + \frac{1 - x}{x} s}$, together with its rational form
     $\frac{x}{x + (1 - x)s}$, odds ratio $\frac{f(x, s)}{1 - f(x, s)} = \frac{x}{(1 - x)s}$,
     strict decrease in the shift parameter $s \in [0, \infty)$, and strict order preservation in
     the prior probability $x \in (0, 1)$ for $s > 0$.
   - `logitShiftVecSum` and `logitShiftSum`: the vector-shift aggregate
     $g(\boldsymbol{x}, \boldsymbol{s}) = \sum_{i \in \mathcal{V}} f(x_i, s_i)$ and uniform-swing
     aggregate $h(\alpha) = \sum_{i \in \mathcal{V}} f(p_i, \alpha)$, with componentwise strict
     antitonicity, continuity, boundary values $h(0) = |\mathcal{V}|$ and
     $\lim_{\alpha \to \infty} h(\alpha) = 0$, and unique root existence
     `existsUnique_pos_logitShiftSum_eq` for $0 < D < |\mathcal{V}|$.
   - `logitShiftAlpha`, `logitShiftScore`, and `logitShiftScoreUnit`: the unique recalibration
     multiplier $\alpha > 0$ solving $h(\alpha) = D$ and the resulting recalibrated scores
     $\tilde{p}_i = f(p_i, \alpha)$ (in $\mathbb{R}$ and in `unitInterval`).
2. **Minimum Kullback–Leibler divergence characterization**:
   - `bernoulliKLTerm`, `logitShiftKLObj`, and `logitShiftLagrangian`: the Bernoulli
     Kullback–Leibler divergence objective and Lagrangian for the constrained recalibration
     problem, bridged to canonical `InformationTheory.binaryKLDiv`, `InformationTheory.binaryKL`,
     and `InformationTheory.klDiv` on `Optimization.CrossEntropy.bernoulliProdMeasure`
     (`bernoulliKLTerm_eq_binaryKLDiv`, `logitShiftKLObj_eq_sum_binaryKLDiv`,
     `logitShiftKLObj_eq_toReal_klDiv_bernoulliProdMeasure`).
   - `slater_condition_optProb`: strict interior feasibility (Slater's condition) for
     $0 < D < |\mathcal{V}|$.
   - `hasDerivAt_logitShiftLagrangian_coord` and `deriv_logitShiftLagrangian_at_logitShiftScore`:
     the Karush–Kuhn–Tucker stationarity identity at
     $(\{\tilde{p}_i\}, \{0\}, \{0\}, \log \alpha)$.
   - `logitShiftKLObj_le_of_sum_eq`, `logitShiftKLObj_eq_iff_of_sum_eq`,
     `klDiv_bernoulliProdMeasure_le_of_sum_eq`, and `klDiv_bernoulliProdMeasure_eq_iff_of_sum_eq`:
     global minimization and strict uniqueness of $\{\tilde{p}_i\}$ over all feasible probability
     vectors $\{\tilde{x}_i\} \in [0, 1]^{\mathcal{V}}$ with $\sum_{i \in \mathcal{V}} \tilde{x}_i
     = D$.
3. **Logistic regression intercept-shift characterization**:
   - `logisticProb` and `logitShiftUnit_logisticProb`: equivalence between applying the logit
     shift with parameter $\alpha > 0$ and shifting a logistic regression intercept $\beta_0$ to
     $\beta_0 - \log \alpha$, together with `logitShiftUnit_logisticProb_ne_add_log` refuting the
     sign typo $+\log \alpha$ in the Section 1 summary for all $\alpha > 0$, $\alpha \ne 1$.

## Main declarations

- `Papers.arxiv_2112_06674.logitShiftUnit`
- `Papers.arxiv_2112_06674.logitShiftVecSum`
- `Papers.arxiv_2112_06674.logitShiftSum`
- `Papers.arxiv_2112_06674.existsUnique_pos_logitShiftSum_eq`
- `Papers.arxiv_2112_06674.logitShiftAlpha`
- `Papers.arxiv_2112_06674.logitShiftScore`
- `Papers.arxiv_2112_06674.logitShiftScoreUnit`
- `Papers.arxiv_2112_06674.bernoulliKLTerm`
- `Papers.arxiv_2112_06674.bernoulliKLTerm_eq_binaryKLDiv`
- `Papers.arxiv_2112_06674.logitShiftKLObj`
- `Papers.arxiv_2112_06674.logitShiftKLObj_eq_sum_binaryKLDiv`
- `Papers.arxiv_2112_06674.logitShiftKLObj_eq_toReal_klDiv_bernoulliProdMeasure`
- `Papers.arxiv_2112_06674.slater_condition_optProb`
- `Papers.arxiv_2112_06674.logitShiftLagrangian`
- `Papers.arxiv_2112_06674.deriv_logitShiftLagrangian_at_logitShiftScore`
- `Papers.arxiv_2112_06674.logitShiftKLObj_le_of_sum_eq`
- `Papers.arxiv_2112_06674.logitShiftKLObj_eq_iff_of_sum_eq`
- `Papers.arxiv_2112_06674.klDiv_bernoulliProdMeasure_le_of_sum_eq`
- `Papers.arxiv_2112_06674.klDiv_bernoulliProdMeasure_eq_iff_of_sum_eq`
- `Papers.arxiv_2112_06674.logisticProb`
- `Papers.arxiv_2112_06674.logitShiftUnit_logisticProb`
- `Papers.arxiv_2112_06674.logitShiftUnit_logisticProb_ne_add_log`

## Source correspondence

- `main.tex` (`arXiv:2112.06674v1`):
  - Section 1 (`\label{eq:basicSwing}`, lines 72–74): `logitShiftSum`,
    `existsUnique_pos_logitShiftSum_eq`, `logitShiftAlpha`, `logitShiftScore`,
    `logitShiftScoreUnit`, `logitShiftSum_logitShiftAlpha`, `sum_logitShiftScore`,
    `logitShiftKLObj_eq_toReal_klDiv_bernoulliProdMeasure`,
    `klDiv_bernoulliProdMeasure_le_of_sum_eq`, `klDiv_bernoulliProdMeasure_eq_iff_of_sum_eq`,
    `logitShiftUnit_logisticProb_ne_add_log`.
  - Section 3.1 (`f(x, s)`): `logitShiftUnit`, `logitShiftUnit_def`, `logitShiftUnit_eq_div`.
  - Section 5 (order preservation of recalibrated scores): `logitShiftUnit_le_logitShiftUnit_iff`,
    `logitShiftUnit_lt_logitShiftUnit_iff`, `logitShiftScore_le_logitShiftScore_iff`,
    `logitShiftScore_lt_logitShiftScore_iff`.
  - Appendix A (`\label{sec:char}`, lines 305–330): `bernoulliKLTerm`,
    `bernoulliKLTerm_eq_binaryKLDiv`, `logitShiftKLObj`, `logitShiftKLObj_eq_sum_binaryKLDiv`,
    `logitShiftKLObj_eq_toReal_klDiv_bernoulliProdMeasure`, `slater_condition_optProb`,
    `logitShiftLagrangian`, `hasDerivAt_logitShiftLagrangian_coord`,
    `deriv_logitShiftLagrangian_at_logitShiftScore`, `logitShiftKLObj_le_of_sum_eq`,
    `logitShiftKLObj_eq_iff_of_sum_eq`, `klDiv_bernoulliProdMeasure_le_of_sum_eq`,
    `klDiv_bernoulliProdMeasure_eq_iff_of_sum_eq`, `logisticProb`,
    `logitShiftUnit_logisticProb_eq_one_div`, `logitShiftUnit_logisticProb_eq_shifted_exp`,
    `logitShiftUnit_logisticProb`.
  - Appendix B: `logitShiftVecSum`, `logitShiftVecSum_lt_of_le_of_lt`.

## Formalization notes

- Section 1 (line 74 of `main.tex`, `arXiv:2112.06674v1`) states
  that when $p_i$ comes from a logistic regression, the logit shift shifts the intercept by
  $\log(\alpha)$, whereas the explicit derivation in Appendix A (lines 326–330) obtains an
  intercept shift of $-\log(\alpha)$. The correct identity is proved in
  `logitShiftUnit_logisticProb`, and the strict inequality against $+\log(\alpha)$ for all
  $\alpha > 0$ with $\alpha \ne 1$ is proved in `logitShiftUnit_logisticProb_ne_add_log`.
-/

@[expose] public section

noncomputable section

open Finset Filter Real Set
open scoped BigOperators ENNReal Topology unitInterval

namespace Papers.arxiv_2112_06674

/-! ### 1. Single-unit logit-shift transformation -/

section UnitLogitShift

/-- The single-unit logit-shift function $f(x, s) = \frac{1}{1 + \frac{1 - x}{x} s}$ mapping a
prior probability $x$ and nonnegative shift factor $s$ to the recalibrated probability. -/
def logitShiftUnit (x s : ℝ) : ℝ :=
  1 / (1 + (1 - x) / x * s)

/-- Unfolding formula for `logitShiftUnit`. -/
lemma logitShiftUnit_def (x s : ℝ) :
    logitShiftUnit x s = 1 / (1 + (1 - x) / x * s) :=
  rfl

/-- For $x \ne 0$, the single-unit logit shift simplifies to $\frac{x}{x + (1 - x)s}$. -/
theorem logitShiftUnit_eq_div {x : ℝ} (hx : x ≠ 0) (s : ℝ) :
    logitShiftUnit x s = x / (x + (1 - x) * s) := by
  rw [logitShiftUnit_def]
  have hden : 1 + (1 - x) / x * s = (x + (1 - x) * s) / x := by
    field_simp [hx]
  rw [hden, one_div_div]

/-- At shift $s = 0$, the single-unit logit shift evaluates to $1$. -/
@[simp, grind =]
theorem logitShiftUnit_zero (x : ℝ) : logitShiftUnit x 0 = 1 := by
  simp [logitShiftUnit_def]

/-- At shift $s = 1$, the single-unit logit shift fixes any nonzero probability $x \ne 0$. -/
@[simp, grind =]
theorem logitShiftUnit_one {x : ℝ} (hx : x ≠ 0) : logitShiftUnit x 1 = x := by
  rw [logitShiftUnit_eq_div hx]
  ring_nf

/-- When $x \in (0, 1)$ and $s \ge 0$, the denominator $x + (1 - x)s$ is strictly positive. -/
lemma add_one_sub_mul_pos {x s : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hs : 0 ≤ s) :
    0 < x + (1 - x) * s := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  positivity

/-- When $x \in (0, 1)$ and $s \ge 0$, the effective denominator $1 + \frac{1 - x}{x} s$ is
strictly positive. -/
lemma one_add_one_sub_div_mul_pos {x s : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hs : 0 ≤ s) :
    0 < 1 + (1 - x) / x * s := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  positivity

/-- Complementary probability $1 - f(x, s) = \frac{(1 - x)s}{x + (1 - x)s}$ for $x \in (0, 1)$
and $s \ge 0$. -/
theorem one_sub_logitShiftUnit {x s : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hs : 0 ≤ s) :
    1 - logitShiftUnit x s = (1 - x) * s / (x + (1 - x) * s) := by
  have hden : x + (1 - x) * s ≠ 0 := (add_one_sub_mul_pos hx0 hx1 hs).ne'
  rw [logitShiftUnit_eq_div hx0.ne']
  field_simp [hden]
  ring

/-- For $x \in (0, 1)$ and $s > 0$, the logit-shifted value $f(x, s)$ lies strictly in $(0, 1)$. -/
theorem logitShiftUnit_mem_Ioo {x s : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hs : 0 < s) :
    logitShiftUnit x s ∈ Ioo (0 : ℝ) 1 := by
  have hden : 0 < x + (1 - x) * s := add_one_sub_mul_pos hx0 hx1 hs.le
  rw [logitShiftUnit_eq_div hx0.ne']
  refine ⟨div_pos hx0 hden, (div_lt_one hden).mpr ?_⟩
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  linarith [mul_pos h1x hs]

/-- For $x \in (0, 1)$ and $s \ge 0$, the logit-shifted value $f(x, s)$ lies in $(0, 1]$. -/
theorem logitShiftUnit_mem_Ioc {x s : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hs : 0 ≤ s) :
    logitShiftUnit x s ∈ Ioc (0 : ℝ) 1 := by
  have hden : 0 < x + (1 - x) * s := add_one_sub_mul_pos hx0 hx1 hs
  rw [logitShiftUnit_eq_div hx0.ne']
  refine ⟨div_pos hx0 hden, (div_le_one hden).mpr ?_⟩
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  linarith [mul_nonneg h1x.le hs]

/-- Odds ratio of the logit-shifted score: for $x \in (0, 1)$ and $s > 0$,
$\frac{f(x, s)}{1 - f(x, s)} = \frac{x}{\alpha(1 - x)}$. -/
theorem logitShiftUnit_div_one_sub {x s : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hs : 0 < s) :
    logitShiftUnit x s / (1 - logitShiftUnit x s) = x / (s * (1 - x)) := by
  have hden : x + (1 - x) * s ≠ 0 := (add_one_sub_mul_pos hx0 hx1 hs.le).ne'
  have h1x : 1 - x ≠ 0 := (sub_pos.mpr hx1).ne'
  rw [one_sub_logitShiftUnit hx0 hx1 hs.le, logitShiftUnit_eq_div hx0.ne']
  rw [div_div_div_cancel_right₀ hden, mul_comm (1 - x) s]

/-- Strict decrease of $s \mapsto f(x, s)$ on $[0, \infty)$ for any $x \in (0, 1)$. -/
theorem strictAntiOn_logitShiftUnit_right {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    StrictAntiOn (logitShiftUnit x) (Ici 0) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  rw [logitShiftUnit_def, logitShiftUnit_def]
  have hd₁ : 0 < 1 + (1 - x) / x * s₁ := one_add_one_sub_div_mul_pos hx0 hx1 hs₁
  have hd₂ : 0 < 1 + (1 - x) / x * s₂ := one_add_one_sub_div_mul_pos hx0 hx1 hs₂
  rw [one_div_lt_one_div hd₂ hd₁]
  have hratio : 0 < (1 - x) / x := div_pos (sub_pos.mpr hx1) hx0
  linarith [mul_lt_mul_of_pos_left hlt hratio]

/-- Weak decrease of $s \mapsto f(x, s)$ on $[0, \infty)$ for any $x \in (0, 1)$. -/
theorem antitoneOn_logitShiftUnit_right {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    AntitoneOn (logitShiftUnit x) (Ici 0) :=
  (strictAntiOn_logitShiftUnit_right hx0 hx1).antitoneOn

/-- Continuity of $s \mapsto f(x, s)$ on $[0, \infty)$ for any $x \in (0, 1)$. -/
theorem continuousOn_logitShiftUnit_right {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ContinuousOn (logitShiftUnit x) (Ici 0) := by
  rw [ show logitShiftUnit x = fun s ↦ 1 / (1 + (1 - x) / x * s) from rfl]
  refine ContinuousOn.div continuousOn_const ?_ fun s hs ↦
    (one_add_one_sub_div_mul_pos hx0 hx1 hs).ne'
  fun_prop

/-- Exact difference formula for `logitShiftUnit` at two prior probabilities $x, y \in (0, 1)$
and a common shift $s \ge 0$. -/
theorem logitShiftUnit_sub_logitShiftUnit_left {x y s : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hy0 : 0 < y) (hy1 : y < 1) (hs : 0 ≤ s) :
    logitShiftUnit y s - logitShiftUnit x s =
      (y - x) * s / ((y + (1 - y) * s) * (x + (1 - x) * s)) := by
  have hdx : x + (1 - x) * s ≠ 0 := (add_one_sub_mul_pos hx0 hx1 hs).ne'
  have hdy : y + (1 - y) * s ≠ 0 := (add_one_sub_mul_pos hy0 hy1 hs).ne'
  rw [logitShiftUnit_eq_div hx0.ne', logitShiftUnit_eq_div hy0.ne']
  rw [div_sub_div _ _ hdy hdx]
  congr 1
  ring

/-- Order preservation of the logit shift: for $x, y \in (0, 1)$ and $s > 0$,
$f(x, s) \le f(y, s) \iff x \le y$. -/
theorem logitShiftUnit_le_logitShiftUnit_iff {x y s : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hy0 : 0 < y) (hy1 : y < 1) (hs : 0 < s) :
    logitShiftUnit x s ≤ logitShiftUnit y s ↔ x ≤ y := by
  rw [← sub_nonneg, logitShiftUnit_sub_logitShiftUnit_left hx0 hx1 hy0 hy1 hs.le]
  have hden : 0 < (y + (1 - y) * s) * (x + (1 - x) * s) :=
    mul_pos (add_one_sub_mul_pos hy0 hy1 hs.le) (add_one_sub_mul_pos hx0 hx1 hs.le)
  rw [div_nonneg_iff]
  constructor
  · rintro (⟨hnum, _⟩ | ⟨_, hden_neg⟩)
    · have hyx : 0 ≤ y - x := nonneg_of_mul_nonneg_left hnum hs
      linarith
    · linarith
  · intro hxy
    left
    exact ⟨mul_nonneg (sub_nonneg.mpr hxy) hs.le, hden.le⟩

/-- Strict order preservation of the logit shift: for $x, y \in (0, 1)$ and $s > 0$,
$f(x, s) < f(y, s) \iff x < y$. -/
theorem logitShiftUnit_lt_logitShiftUnit_iff {x y s : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hy0 : 0 < y) (hy1 : y < 1) (hs : 0 < s) :
    logitShiftUnit x s < logitShiftUnit y s ↔ x < y := by
  rw [← sub_pos, logitShiftUnit_sub_logitShiftUnit_left hx0 hx1 hy0 hy1 hs.le]
  have hden : 0 < (y + (1 - y) * s) * (x + (1 - x) * s) :=
    mul_pos (add_one_sub_mul_pos hy0 hy1 hs.le) (add_one_sub_mul_pos hx0 hx1 hs.le)
  rw [div_pos_iff]
  constructor
  · rintro (⟨hnum, _⟩ | ⟨_, hden_neg⟩)
    · have hyx : 0 < y - x := pos_of_mul_pos_left hnum hs.le
      linarith
    · linarith
  · intro hxy
    left
    exact ⟨mul_pos (sub_pos.mpr hxy) hs, hden⟩

end UnitLogitShift

/-! ### 2. Aggregate logit-shift function and unique solvability of $h(\alpha) = D$ -/

section AggregateLogitShift

variable {ι : Type*} [Fintype ι]

/-- The vector-shift aggregate function
$g(\boldsymbol{x}, \boldsymbol{s}) = \sum_{i \in \mathcal{V}} f(x_i, s_i)$ summing single-unit
logit shifts across the population. -/
def logitShiftVecSum (x s : ι → ℝ) : ℝ :=
  ∑ i : ι, logitShiftUnit (x i) (s i)

/-- Unfolding formula for `logitShiftVecSum`. -/
lemma logitShiftVecSum_def (x s : ι → ℝ) :
    logitShiftVecSum x s = ∑ i : ι, logitShiftUnit (x i) (s i) :=
  rfl

/-- The uniform-swing aggregate logit-shift function
$h(\alpha) = \sum_{i \in \mathcal{V}} \frac{1}{1 + \frac{1 - p_i}{p_i} \alpha}$. -/
def logitShiftSum (p : ι → ℝ) (α : ℝ) : ℝ :=
  ∑ i : ι, logitShiftUnit (p i) α

/-- Unfolding formula for `logitShiftSum`. -/
lemma logitShiftSum_def (p : ι → ℝ) (α : ℝ) :
    logitShiftSum p α = ∑ i : ι, logitShiftUnit (p i) α :=
  rfl

/-- Evaluating `logitShiftVecSum` at a constant shift vector $\boldsymbol{\alpha} = (\alpha)_i$
recovers `logitShiftSum`. -/
@[simp]
theorem logitShiftVecSum_const (p : ι → ℝ) (α : ℝ) :
    logitShiftVecSum p (fun _ ↦ α) = logitShiftSum p α :=
  rfl

/-- Componentwise weak antitonicity of `logitShiftVecSum`: if $0 \le s_{1,i} \le s_{2,i}$ for all
$i$, then $g(\boldsymbol{p}, \boldsymbol{s}_2) \le g(\boldsymbol{p}, \boldsymbol{s}_1)$. -/
theorem logitShiftVecSum_le_of_le {p s₁ s₂ : ι → ℝ}
    (hp : ∀ i, p i ∈ Ioo (0 : ℝ) 1) (hs₁ : ∀ i, 0 ≤ s₁ i) (hle : ∀ i, s₁ i ≤ s₂ i) :
    logitShiftVecSum p s₂ ≤ logitShiftVecSum p s₁ := by
  rw [logitShiftVecSum_def, logitShiftVecSum_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact antitoneOn_logitShiftUnit_right (hp i).1 (hp i).2 (hs₁ i) ((hs₁ i).trans (hle i)) (hle i)

/-- Componentwise strict antitonicity of `logitShiftVecSum`: if $0 \le s_{1,i} \le s_{2,i}$ for all
$i$ and $s_{1,i_0} < s_{2,i_0}$ for at least one index $i_0$, then
$g(\boldsymbol{p}, \boldsymbol{s}_2) < g(\boldsymbol{p}, \boldsymbol{s}_1)$. -/
theorem logitShiftVecSum_lt_of_le_of_lt {p s₁ s₂ : ι → ℝ}
    (hp : ∀ i, p i ∈ Ioo (0 : ℝ) 1) (hs₁ : ∀ i, 0 ≤ s₁ i) (hle : ∀ i, s₁ i ≤ s₂ i)
    {i₀ : ι} (hlt : s₁ i₀ < s₂ i₀) :
    logitShiftVecSum p s₂ < logitShiftVecSum p s₁ := by
  rw [logitShiftVecSum_def, logitShiftVecSum_def]
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · exact antitoneOn_logitShiftUnit_right (hp i).1 (hp i).2 (hs₁ i) ((hs₁ i).trans (hle i)) (hle i)
  · exact strictAntiOn_logitShiftUnit_right (hp i₀).1 (hp i₀).2
      (hs₁ i₀) ((hs₁ i₀).trans hlt.le) hlt

/-- At $\alpha = 0$, the aggregate logit-shift function equals the population size
$|\mathcal{V}|$. -/
@[simp, grind =]
theorem logitShiftSum_zero (p : ι → ℝ) :
    logitShiftSum p 0 = (Fintype.card ι : ℝ) := by
  simp [logitShiftSum_def]

/-- At $\alpha = 1$, the aggregate logit-shift function equals the prior expected total
$\sum_{i \in \mathcal{V}} p_i$ whenever every $p_i \ne 0$. -/
theorem logitShiftSum_one {p : ι → ℝ} (hp : ∀ i, p i ≠ 0) :
    logitShiftSum p 1 = ∑ i : ι, p i := by
  rw [logitShiftSum_def]
  exact Finset.sum_congr rfl fun i _ ↦ logitShiftUnit_one (hp i)

/-- On a nonempty population with $p_i \in (0, 1)$, $\alpha \mapsto h(\alpha)$ is strictly
decreasing on $[0, \infty)$. -/
theorem strictAntiOn_logitShiftSum [Nonempty ι] {p : ι → ℝ} (hp : ∀ i, p i ∈ Ioo (0 : ℝ) 1) :
    StrictAntiOn (logitShiftSum p) (Ici 0) := by
  intro α₁ hα₁ α₂ hα₂ hlt
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact logitShiftVecSum_lt_of_le_of_lt hp (fun _ ↦ hα₁) (fun _ ↦ hlt.le) (i₀ := i₀) hlt

/-- For $p_i \in (0, 1)$, $\alpha \mapsto h(\alpha)$ is weakly decreasing on $[0, \infty)$. -/
theorem antitoneOn_logitShiftSum {p : ι → ℝ} (hp : ∀ i, p i ∈ Ioo (0 : ℝ) 1) :
    AntitoneOn (logitShiftSum p) (Ici 0) := by
  intro α₁ hα₁ α₂ hα₂ hle
  exact logitShiftVecSum_le_of_le hp (fun _ ↦ hα₁) (fun _ ↦ hle)

/-- For $p_i \in (0, 1)$, $\alpha \mapsto h(\alpha)$ is continuous on $[0, \infty)$. -/
theorem continuousOn_logitShiftSum {p : ι → ℝ} (hp : ∀ i, p i ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (logitShiftSum p) (Ici 0) := by
  have hsum : ∀ s : Finset ι,
      ContinuousOn (fun α : ℝ ↦ ∑ i ∈ s, logitShiftUnit (p i) α) (Ici 0) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      simpa using (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Ici 0))
    | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (continuousOn_logitShiftUnit_right (hp i).1 (hp i).2).add ih
  exact hsum Finset.univ

/-- Upper bound $h(\alpha) \le \frac{1}{\alpha} \sum_{i \in \mathcal{V}} \frac{p_i}{1 - p_i}$ for
$\alpha > 0$ and $p_i \in (0, 1)$. -/
theorem logitShiftSum_le_sum_odds_div {p : ι → ℝ} (hp : ∀ i, p i ∈ Ioo (0 : ℝ) 1)
    {α : ℝ} (hα : 0 < α) :
    logitShiftSum p α ≤ (∑ i : ι, p i / (1 - p i)) / α := by
  rw [logitShiftSum_def, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hp0 : 0 < p i := (hp i).1
  have hp1 : 0 < 1 - p i := sub_pos.mpr (hp i).2
  rw [logitShiftUnit_eq_div hp0.ne', ← div_eq_mul_inv, div_div]
  refine div_le_div_of_nonneg_left hp0.le (mul_pos hp1 hα) ?_
  linarith

/-- **Existence and uniqueness of the logit-shift parameter $\alpha > 0$ solving $h(\alpha) = D$.**
For any prior score vector $p : \iota \to \mathbb{R}$ with $0 < p_i < 1$ for all $i$ and any target
total $0 < D < |\iota|$, there exists a unique $\alpha > 0$ such that
$\sum_{i \in \iota} \frac{1}{1 + \frac{1 - p_i}{p_i} \alpha} = D$. -/
theorem existsUnique_pos_logitShiftSum_eq {p : ι → ℝ} (hp : ∀ i, p i ∈ Ioo (0 : ℝ) 1)
    {D : ℝ} (hD0 : 0 < D) (hD1 : D < (Fintype.card ι : ℝ)) :
    ∃! α : ℝ, 0 < α ∧ logitShiftSum p α = D := by
  have hcard_pos : 0 < Fintype.card ι := by
    have : (0 : ℝ) < (Fintype.card ι : ℝ) := hD0.trans hD1
    exact_mod_cast this
  have : Nonempty ι := Fintype.card_pos_iff.mp hcard_pos
  let M : ℝ := (∑ i : ι, p i / (1 - p i)) / D + 1
  have hsum_nonneg : 0 ≤ ∑ i : ι, p i / (1 - p i) :=
    Finset.sum_nonneg fun i _ ↦ div_nonneg (hp i).1.le (sub_pos.mpr (hp i).2).le
  have hM_pos : 0 < M := by
    dsimp [M]
    positivity
  have hM_le : logitShiftSum p M ≤ D := by
    have h1 := logitShiftSum_le_sum_odds_div hp hM_pos
    have h2 : (∑ i : ι, p i / (1 - p i)) / M ≤ D := by
      rw [div_le_iff₀ hM_pos]
      have hMD : ((∑ i : ι, p i / (1 - p i)) / D + 1) * D =
          (∑ i : ι, p i / (1 - p i)) + D := by
        field_simp [hD0.ne']
      dsimp [M]
      linarith
    exact h1.trans h2
  have hcont : ContinuousOn (logitShiftSum p) (Icc 0 M) :=
    (continuousOn_logitShiftSum hp).mono Icc_subset_Ici_self
  have hD_mem : D ∈ Icc (logitShiftSum p M) (logitShiftSum p 0) := by
    rw [logitShiftSum_zero]
    exact ⟨hM_le, hD1.le⟩
  have hex : ∃ α ∈ Icc 0 M, logitShiftSum p α = D :=
    intermediate_value_Icc' hM_pos.le hcont hD_mem
  rcases hex with ⟨α, hα_mem, hα_eq⟩
  have hα_pos : 0 < α := by
    rcases eq_or_lt_of_le hα_mem.1 with rfl | hpos
    · rw [logitShiftSum_zero] at hα_eq
      linarith
    · exact hpos
  refine ⟨α, ⟨hα_pos, hα_eq⟩, ?_⟩
  rintro α' ⟨hα'_pos, hα'_eq⟩
  have hstrict := strictAntiOn_logitShiftSum hp
  rcases lt_trichotomy α' α with hlt | rfl | hgt
  · have := hstrict hα'_pos.le hα_pos.le hlt
    linarith
  · rfl
  · have := hstrict hα_pos.le hα'_pos.le hgt
    linarith

/-- The canonical logit-shift multiplier $\alpha > 0$ solving $h(\alpha) = D$ when $p_i \in (0, 1)$
for all $i$ and $0 < D < |\iota|$, defaulting to $1$ outside that domain. -/
def logitShiftAlpha (p : ι → ℝ) (D : ℝ) : ℝ :=
  if h : (∀ i, p i ∈ Ioo (0 : ℝ) 1) ∧ 0 < D ∧ D < (Fintype.card ι : ℝ) then
    (existsUnique_pos_logitShiftSum_eq h.1 h.2.1 h.2.2).choose
  else 1

/-- Unfolding formula for `logitShiftAlpha`. -/
lemma logitShiftAlpha_def (p : ι → ℝ) (D : ℝ) :
    logitShiftAlpha p D =
      if h : (∀ i, p i ∈ Ioo (0 : ℝ) 1) ∧ 0 < D ∧ D < (Fintype.card ι : ℝ) then
        (existsUnique_pos_logitShiftSum_eq h.1 h.2.1 h.2.2).choose
      else 1 :=
  rfl

/-- `logitShiftAlpha p D` is always strictly positive. -/
theorem logitShiftAlpha_pos (p : ι → ℝ) (D : ℝ) :
    0 < logitShiftAlpha p D := by
  rw [logitShiftAlpha_def]
  split_ifs with h
  · exact (existsUnique_pos_logitShiftSum_eq h.1 h.2.1 h.2.2).choose_spec.1.1
  · exact zero_lt_one

/-- When $p_i \in (0, 1)$ for all $i$ and $0 < D < |\iota|$, `logitShiftAlpha p D` solves the
logit-shift calibration equation $h(\alpha) = D$. -/
@[simp, grind =]
theorem logitShiftSum_logitShiftAlpha {p : ι → ℝ} (hp : ∀ i, p i ∈ Ioo (0 : ℝ) 1)
    {D : ℝ} (hD0 : 0 < D) (hD1 : D < (Fintype.card ι : ℝ)) :
    logitShiftSum p (logitShiftAlpha p D) = D := by
  have h : (∀ i, p i ∈ Ioo (0 : ℝ) 1) ∧ 0 < D ∧ D < (Fintype.card ι : ℝ) := ⟨hp, hD0, hD1⟩
  rw [logitShiftAlpha_def, dite_eq_left h]
  exact (existsUnique_pos_logitShiftSum_eq h.1 h.2.1 h.2.2).choose_spec.1.2

/-- Any $\alpha > 0$ solving $h(\alpha) = D$ under $p_i \in (0, 1)$ and $0 < D < |\iota|$ equals
`logitShiftAlpha p D`. -/
theorem eq_logitShiftAlpha_of_logitShiftSum_eq {p : ι → ℝ} (hp : ∀ i, p i ∈ Ioo (0 : ℝ) 1)
    {D : ℝ} (hD0 : 0 < D) (hD1 : D < (Fintype.card ι : ℝ))
    {α : ℝ} (hα : 0 < α) (heq : logitShiftSum p α = D) :
    α = logitShiftAlpha p D := by
  have h : (∀ i, p i ∈ Ioo (0 : ℝ) 1) ∧ 0 < D ∧ D < (Fintype.card ι : ℝ) := ⟨hp, hD0, hD1⟩
  rw [logitShiftAlpha_def, dite_eq_left h]
  exact (existsUnique_pos_logitShiftSum_eq h.1 h.2.1 h.2.2).choose_spec.2 α ⟨hα, heq⟩

/-- The recalibrated logit-shift score $\tilde{p}_i = \frac{1}{1 + \frac{1 - p_i}{p_i} \alpha}$
for unit $i$, using $\alpha = \mathrm{logitShiftAlpha}\; p\; D$. -/
def logitShiftScore (p : ι → ℝ) (D : ℝ) (i : ι) : ℝ :=
  logitShiftUnit (p i) (logitShiftAlpha p D)

/-- Unfolding formula for `logitShiftScore`. -/
lemma logitShiftScore_def (p : ι → ℝ) (D : ℝ) (i : ι) :
    logitShiftScore p D i = logitShiftUnit (p i) (logitShiftAlpha p D) :=
  rfl

/-- For $p_i \in (0, 1)$, every recalibrated logit-shift score $\tilde{p}_i$ lies in $(0, 1)$. -/
theorem logitShiftScore_mem_Ioo {p : ι → ℝ} (hp : ∀ i, p i ∈ Ioo (0 : ℝ) 1) (D : ℝ) (i : ι) :
    logitShiftScore p D i ∈ Ioo (0 : ℝ) 1 :=
  logitShiftUnit_mem_Ioo (hp i).1 (hp i).2 (logitShiftAlpha_pos p D)

/-- When $p_i \in (0, 1)$ for all $i$ and $0 < D < |\iota|$, the recalibrated logit-shift scores
$\tilde{p}_i$ sum to the observed total $D$. -/
@[simp, grind =]
theorem sum_logitShiftScore {p : ι → ℝ} (hp : ∀ i, p i ∈ Ioo (0 : ℝ) 1)
    {D : ℝ} (hD0 : 0 < D) (hD1 : D < (Fintype.card ι : ℝ)) :
    ∑ i : ι, logitShiftScore p D i = D :=
  logitShiftSum_logitShiftAlpha hp hD0 hD1

/-- Order preservation of recalibrated logit-shift scores: for $p_k \in (0, 1)$,
$\tilde{p}_i \le \tilde{p}_j \iff p_i \le p_j$. -/
theorem logitShiftScore_le_logitShiftScore_iff {p : ι → ℝ} (hp : ∀ k, p k ∈ Ioo (0 : ℝ) 1)
    (D : ℝ) (i j : ι) :
    logitShiftScore p D i ≤ logitShiftScore p D j ↔ p i ≤ p j :=
  logitShiftUnit_le_logitShiftUnit_iff (hp i).1 (hp i).2 (hp j).1 (hp j).2
    (logitShiftAlpha_pos p D)

/-- Strict order preservation of recalibrated logit-shift scores: for $p_k \in (0, 1)$,
$\tilde{p}_i < \tilde{p}_j \iff p_i < p_j$. -/
theorem logitShiftScore_lt_logitShiftScore_iff {p : ι → ℝ} (hp : ∀ k, p k ∈ Ioo (0 : ℝ) 1)
    (D : ℝ) (i j : ι) :
    logitShiftScore p D i < logitShiftScore p D j ↔ p i < p j :=
  logitShiftUnit_lt_logitShiftUnit_iff (hp i).1 (hp i).2 (hp j).1 (hp j).2
    (logitShiftAlpha_pos p D)

/-- The recalibrated logit-shift score $\tilde{p}_i$ packaged in `unitInterval` via projection
onto $[0, 1]$. When every $p_j \in (0, 1)$, the projection is a no-op because
`logitShiftScore (fun j ↦ (p j : ℝ)) D i ∈ (0, 1)`. -/
def logitShiftScoreUnit (p : ι → unitInterval) (D : ℝ) (i : ι) : unitInterval :=
  Set.projIcc (0 : ℝ) 1 zero_le_one (logitShiftScore (fun j ↦ (p j : ℝ)) D i)

/-- Unfolding formula for `logitShiftScoreUnit`. -/
lemma logitShiftScoreUnit_def (p : ι → unitInterval) (D : ℝ) (i : ι) :
    logitShiftScoreUnit p D i =
      Set.projIcc (0 : ℝ) 1 zero_le_one (logitShiftScore (fun j ↦ (p j : ℝ)) D i) :=
  rfl

/-- When $p_j \in (0, 1)$ for all $j$, the real coercion of `logitShiftScoreUnit p D i` equals
`logitShiftScore (fun j ↦ (p j : ℝ)) D i`. -/
@[simp]
theorem coe_logitShiftScoreUnit {p : ι → unitInterval}
    (hp : ∀ j, (p j : ℝ) ∈ Ioo (0 : ℝ) 1) (D : ℝ) (i : ι) :
    (logitShiftScoreUnit p D i : ℝ) = logitShiftScore (fun j ↦ (p j : ℝ)) D i := by
  rw [logitShiftScoreUnit_def]
  have hmem := logitShiftScore_mem_Ioo hp D i
  exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hmem.1.le, hmem.2.le⟩)

end AggregateLogitShift

/-! ### 3. Minimum Kullback–Leibler divergence characterization (Appendix A) -/

section KLDivergenceCharacterization

variable {ι : Type*} [Fintype ι]

/-- Single-unit Bernoulli Kullback–Leibler divergence term
$-x \log\left(\frac{p}{x}\right) - (1 - x) \log\left(\frac{1 - p}{1 - x}\right)$ from
Optimization Problem (5). Because `Real.log 0 = 0` in Mathlib, at the
endpoints $x = 0$ and $x = 1$ this expression evaluates continuously to $-\log(1 - p)$ and
$-\log p$ respectively. -/
def bernoulliKLTerm (p x : ℝ) : ℝ :=
  -x * Real.log (p / x) - (1 - x) * Real.log ((1 - p) / (1 - x))

/-- Unfolding formula for `bernoulliKLTerm`. -/
lemma bernoulliKLTerm_def (p x : ℝ) :
    bernoulliKLTerm p x = -x * Real.log (p / x) - (1 - x) * Real.log ((1 - p) / (1 - x)) :=
  rfl

/-- Bridge to canonical `InformationTheory.binaryKLDiv`: the single-unit objective term
`bernoulliKLTerm p x` equals `InformationTheory.binaryKLDiv x p`. -/
theorem bernoulliKLTerm_eq_binaryKLDiv (p x : ℝ) :
    bernoulliKLTerm p x = InformationTheory.binaryKLDiv x p := by
  rw [bernoulliKLTerm_def, InformationTheory.binaryKLDiv_def,
    ← inv_div x p, Real.log_inv, ← inv_div (1 - x) (1 - p), Real.log_inv]
  ring

/-- At $x = p$, the Bernoulli KL divergence term vanishes. -/
@[simp, grind =]
theorem bernoulliKLTerm_self (p : ℝ) : bernoulliKLTerm p p = 0 := by
  rw [bernoulliKLTerm_def]
  by_cases hp0 : p = 0
  · subst hp0; simp
  · by_cases hp1 : p = 1
    · subst hp1; simp
    · have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hp1)
      rw [div_self hp0, div_self h1p, Real.log_one]
      ring

/-- Nonnegativity of `bernoulliKLTerm q x` (Gibbs' inequality for Bernoulli laws) for all
$q \in (0, 1)$ and $x \in [0, 1]$. -/
theorem bernoulliKLTerm_nonneg {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ bernoulliKLTerm q x := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  rcases eq_or_lt_of_le hx0 with rfl | hx0_pos
  · rw [bernoulliKLTerm_def]
    simp only [neg_zero, zero_mul, sub_zero, one_mul, div_one, zero_sub, neg_nonneg]
    exact Real.log_nonpos h1q.le (by linarith)
  · rcases eq_or_lt_of_le hx1 with rfl | hx1_lt
    · rw [bernoulliKLTerm_def]
      simp only [neg_one_mul, div_one, sub_self, zero_mul, sub_zero, neg_nonneg]
      exact Real.log_nonpos hq0.le hq1.le
    · have h1x : 0 < 1 - x := sub_pos.mpr hx1_lt
      have hqx : 0 < q / x := div_pos hq0 hx0_pos
      have h1qx : 0 < (1 - q) / (1 - x) := div_pos h1q h1x
      have hlog1 : Real.log (q / x) ≤ q / x - 1 := Real.log_le_sub_one_of_pos hqx
      have hlog2 : Real.log ((1 - q) / (1 - x)) ≤ (1 - q) / (1 - x) - 1 :=
        Real.log_le_sub_one_of_pos h1qx
      have hmul1 : x * Real.log (q / x) ≤ q - x := by
        calc x * Real.log (q / x) ≤ x * (q / x - 1) :=
              mul_le_mul_of_nonneg_left hlog1 hx0_pos.le
          _ = q - x := by field_simp [hx0_pos.ne']
      have hmul2 : (1 - x) * Real.log ((1 - q) / (1 - x)) ≤ (1 - q) - (1 - x) := by
        calc (1 - x) * Real.log ((1 - q) / (1 - x)) ≤ (1 - x) * ((1 - q) / (1 - x) - 1) :=
              mul_le_mul_of_nonneg_left hlog2 h1x.le
          _ = (1 - q) - (1 - x) := by field_simp [h1x.ne']
      rw [bernoulliKLTerm_def]
      linarith

/-- Strict positivity of `bernoulliKLTerm q x` whenever $q \in (0, 1)$, $x \in [0, 1]$, and
$x \ne q$. -/
theorem bernoulliKLTerm_pos_of_ne {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hne : x ≠ q) :
    0 < bernoulliKLTerm q x := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  rcases eq_or_lt_of_le hx0 with rfl | hx0_pos
  · rw [bernoulliKLTerm_def]
    simp only [neg_zero, zero_mul, sub_zero, one_mul, div_one, zero_sub, neg_pos]
    exact Real.log_neg h1q (by linarith)
  · rcases eq_or_lt_of_le hx1 with rfl | hx1_lt
    · rw [bernoulliKLTerm_def]
      simp only [neg_one_mul, div_one, sub_self, zero_mul, sub_zero, neg_pos]
      exact Real.log_neg hq0 hq1
    · have h1x : 0 < 1 - x := sub_pos.mpr hx1_lt
      have hqx : 0 < q / x := div_pos hq0 hx0_pos
      have h1qx : 0 < (1 - q) / (1 - x) := div_pos h1q h1x
      have hqx_ne : q / x ≠ 1 := by
        intro h1
        exact hne ((div_eq_one_iff_eq hx0_pos.ne').mp h1).symm
      have hlog1 : Real.log (q / x) < q / x - 1 :=
        Real.log_lt_sub_one_of_pos hqx hqx_ne
      have hlog2 : Real.log ((1 - q) / (1 - x)) ≤ (1 - q) / (1 - x) - 1 :=
        Real.log_le_sub_one_of_pos h1qx
      have hmul1 : x * Real.log (q / x) < q - x := by
        calc x * Real.log (q / x) < x * (q / x - 1) :=
              mul_lt_mul_of_pos_left hlog1 hx0_pos
          _ = q - x := by field_simp [hx0_pos.ne']
      have hmul2 : (1 - x) * Real.log ((1 - q) / (1 - x)) ≤ (1 - q) - (1 - x) := by
        calc (1 - x) * Real.log ((1 - q) / (1 - x)) ≤ (1 - x) * ((1 - q) / (1 - x) - 1) :=
              mul_le_mul_of_nonneg_left hlog2 h1x.le
          _ = (1 - q) - (1 - x) := by field_simp [h1x.ne']
      rw [bernoulliKLTerm_def]
      linarith

/-- For $q \in (0, 1)$ and $x \in [0, 1]$, `bernoulliKLTerm q x = 0` if and only if $x = q$. -/
theorem bernoulliKLTerm_eq_zero_iff {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    bernoulliKLTerm q x = 0 ↔ x = q := by
  constructor
  · intro h0
    by_contra hne
    exact (bernoulliKLTerm_pos_of_ne hq0 hq1 hx0 hx1 hne).ne' h0
  · rintro rfl
    exact bernoulliKLTerm_self _

/-- Exact Bregman decomposition of `bernoulliKLTerm p x` around the logit-shifted probability
$\tilde{p} = f(p, \alpha)$: for any $p \in (0, 1)$, $\alpha > 0$, and $x \in [0, 1]$,
`bernoulliKLTerm p x - bernoulliKLTerm p (logitShiftUnit p α) =
  bernoulliKLTerm (logitShiftUnit p α) x - (x - logitShiftUnit p α) * log α`. -/
theorem bernoulliKLTerm_sub_logitShiftUnit {p α x : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hα : 0 < α) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    bernoulliKLTerm p x - bernoulliKLTerm p (logitShiftUnit p α) =
      bernoulliKLTerm (logitShiftUnit p α) x - (x - logitShiftUnit p α) * Real.log α := by
  set q := logitShiftUnit p α
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hden : 0 < p + (1 - p) * α := add_one_sub_mul_pos hp0 hp1 hα.le
  have hq_mem : q ∈ Ioo (0 : ℝ) 1 := logitShiftUnit_mem_Ioo hp0 hp1 hα
  have hq0 : 0 < q := hq_mem.1
  have h1q : 0 < 1 - q := sub_pos.mpr hq_mem.2
  have hq_eq : q = p / (p + (1 - p) * α) := logitShiftUnit_eq_div hp0.ne' α
  have h1q_eq : 1 - q = (1 - p) * α / (p + (1 - p) * α) :=
    one_sub_logitShiftUnit hp0 hp1 hα.le
  have hlog_pq : Real.log (p / q) = Real.log (p + (1 - p) * α) := by
    congr 1
    rw [hq_eq, div_div_eq_mul_div, mul_div_cancel_left₀ _ hp0.ne']
  have hlog_1pq : Real.log ((1 - p) / (1 - q)) =
      Real.log (p + (1 - p) * α) - Real.log α := by
    have hratio : (1 - p) / (1 - q) = (p + (1 - p) * α) / α := by
      rw [h1q_eq]
      field_simp [h1p.ne', hα.ne', hden.ne']
    rw [hratio, Real.log_div hden.ne' hα.ne']
  have hq_kl : bernoulliKLTerm p q =
      -Real.log (p + (1 - p) * α) + (1 - q) * Real.log α := by
    rw [bernoulliKLTerm_def, hlog_pq, hlog_1pq]
    ring
  rcases eq_or_lt_of_le hx0 with rfl | hx0_pos
  · have h1 : bernoulliKLTerm p 0 = -Real.log (1 - p) := by
      simp [bernoulliKLTerm_def]
    have h2 : bernoulliKLTerm q 0 = -Real.log (1 - q) := by
      simp [bernoulliKLTerm_def]
    have hsub : Real.log (1 - p) - Real.log (1 - q) =
        Real.log (p + (1 - p) * α) - Real.log α := by
      rw [← Real.log_div h1p.ne' h1q.ne', hlog_1pq]
    rw [h1, h2, hq_kl]
    linarith
  · rcases eq_or_lt_of_le hx1 with rfl | hx1_lt
    · have h1 : bernoulliKLTerm p 1 = -Real.log p := by
        simp [bernoulliKLTerm_def]
      have h2 : bernoulliKLTerm q 1 = -Real.log q := by
        simp [bernoulliKLTerm_def]
      have hsub : Real.log p - Real.log q = Real.log (p + (1 - p) * α) := by
        rw [← Real.log_div hp0.ne' hq0.ne', hlog_pq]
      rw [h1, h2, hq_kl]
      linarith
    · have h1x : 0 < 1 - x := sub_pos.mpr hx1_lt
      have hlog_px : Real.log (p / x) = Real.log (q / x) + Real.log (p / q) := by
        rw [← Real.log_mul (div_pos hq0 hx0_pos).ne' (div_pos hp0 hq0).ne']
        congr 1
        field_simp [hq0.ne', hx0_pos.ne']
      have hlog_1px : Real.log ((1 - p) / (1 - x)) =
          Real.log ((1 - q) / (1 - x)) + Real.log ((1 - p) / (1 - q)) := by
        rw [← Real.log_mul (div_pos h1q h1x).ne' (div_pos h1p h1q).ne']
        congr 1
        field_simp [h1q.ne', h1x.ne']
      rw [bernoulliKLTerm_def p x, bernoulliKLTerm_def q x,
        hlog_px, hlog_1px, hlog_pq, hlog_1pq, hq_kl]
      ring

/-- Derivative of `x ↦ bernoulliKLTerm p x` at any interior point $x \in (0, 1)$ for $p \in (0, 1)$:
$\frac{d}{dx}\left[-x \log\frac{p}{x} - (1 - x)\log\frac{1 - p}{1 - x}\right]
= -\log\left(\frac{p / (1 - p)}{x / (1 - x)}\right)$. -/
theorem hasDerivAt_bernoulliKLTerm {p x : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (bernoulliKLTerm p)
      (-Real.log ((p / (1 - p)) / (x / (1 - x)))) x := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have hnhd : Ioo (0 : ℝ) 1 ∈ 𝓝 x := Ioo_mem_nhds hx0 hx1
  let F : ℝ → ℝ := fun y ↦
    (y * Real.log y - y * Real.log p) +
      ((1 - y) * Real.log (1 - y) - (1 - y) * Real.log (1 - p))
  have hFeq : F =ᶠ[𝓝 x] bernoulliKLTerm p := by
    filter_upwards [hnhd] with y hy
    have hy0 : 0 < y := hy.1
    have h1y : 0 < 1 - y := sub_pos.mpr hy.2
    dsimp [F, bernoulliKLTerm]
    rw [Real.log_div hp0.ne' hy0.ne', Real.log_div h1p.ne' h1y.ne']
    ring
  have hd1 : HasDerivAt (fun y : ℝ ↦ y * Real.log y) (1 * Real.log x + x * x⁻¹) x :=
    (hasDerivAt_id x).mul (Real.hasDerivAt_log hx0.ne')
  have hd2 : HasDerivAt (fun y : ℝ ↦ y * Real.log p) (1 * Real.log p) x :=
    (hasDerivAt_id x).mul_const (Real.log p)
  have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (0 - 1) x :=
    HasDerivAt.sub (hasDerivAt_const x (1 : ℝ)) (hasDerivAt_id x)
  have hd_log1 : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y)) ((1 - x)⁻¹ * (0 - 1)) x :=
    HasDerivAt.comp x (Real.hasDerivAt_log h1x.ne') hsub
  have hd3 : HasDerivAt (fun y : ℝ ↦ (1 - y) * Real.log (1 - y))
      ((0 - 1) * Real.log (1 - x) + (1 - x) * ((1 - x)⁻¹ * (0 - 1))) x :=
    hsub.mul hd_log1
  have hd4 : HasDerivAt (fun y : ℝ ↦ (1 - y) * Real.log (1 - p)) ((0 - 1) * Real.log (1 - p)) x :=
    hsub.mul_const (Real.log (1 - p))
  have hdF := (hd1.sub hd2).add (hd3.sub hd4)
  have hderiv_eq :
      ((1 * Real.log x + x * x⁻¹ - 1 * Real.log p) +
        ((0 - 1) * Real.log (1 - x) + (1 - x) * ((1 - x)⁻¹ * (0 - 1)) -
          (0 - 1) * Real.log (1 - p))) =
      -Real.log ((p / (1 - p)) / (x / (1 - x))) := by
    rw [mul_inv_cancel₀ hx0.ne', ← mul_assoc (1 - x), mul_inv_cancel₀ h1x.ne',
      Real.log_div (div_pos hp0 h1p).ne' (div_pos hx0 h1x).ne',
      Real.log_div hp0.ne' h1p.ne', Real.log_div hx0.ne' h1x.ne']
    ring
  rw [hderiv_eq] at hdF
  exact hdF.congr_of_eventuallyEq hFeq.symm

/-- The summed Bernoulli Kullback–Leibler divergence objective
$\sum_{i \in \mathcal{V}} \left(-\tilde{x}_i \log\frac{p_i}{\tilde{x}_i} -
(1 - \tilde{x}_i) \log\frac{1 - p_i}{1 - \tilde{x}_i}\right)$
from Optimization Problem (5). -/
def logitShiftKLObj (p x : ι → ℝ) : ℝ :=
  ∑ i : ι, bernoulliKLTerm (p i) (x i)

/-- Unfolding formula for `logitShiftKLObj`. -/
lemma logitShiftKLObj_def (p x : ι → ℝ) :
    logitShiftKLObj p x = ∑ i : ι, bernoulliKLTerm (p i) (x i) :=
  rfl

/-- Bridge to canonical `InformationTheory.binaryKLDiv`: the summed objective
`logitShiftKLObj p x` equals `∑ i, InformationTheory.binaryKLDiv (x i) (p i)`. -/
theorem logitShiftKLObj_eq_sum_binaryKLDiv (p x : ι → ℝ) :
    logitShiftKLObj p x = ∑ i : ι, InformationTheory.binaryKLDiv (x i) (p i) := by
  rw [logitShiftKLObj_def]
  exact Finset.sum_congr rfl fun i _ ↦ bernoulliKLTerm_eq_binaryKLDiv (p i) (x i)

/-- Single-unit bridge to canonical `InformationTheory.binaryKL` on `unitInterval`: when
$p \in (0, 1)$, `InformationTheory.binaryKL x p = ENNReal.ofReal (bernoulliKLTerm p x)`. -/
theorem binaryKL_eq_ofReal_bernoulliKLTerm {p x : unitInterval} (hp : (p : ℝ) ∈ Ioo (0 : ℝ) 1) :
    InformationTheory.binaryKL x p = ENNReal.ofReal (bernoulliKLTerm (p : ℝ) (x : ℝ)) := by
  rw [InformationTheory.binaryKL_of_pos_of_lt_one x hp.1 hp.2,
    bernoulliKLTerm_eq_binaryKLDiv, InformationTheory.binaryKLDiv_def]

/-- Product-measure KL bridge in `ℝ≥0∞`: for $p_i \in (0, 1)$, the Mathlib KL divergence between
product Bernoulli measures `bernoulliProdMeasure x` and `bernoulliProdMeasure p` equals
`ENNReal.ofReal (logitShiftKLObj p x)`. -/
theorem klDiv_bernoulliProdMeasure_eq_ofReal_logitShiftKLObj {p x : ι → unitInterval}
    (hp : ∀ i, (p i : ℝ) ∈ Ioo (0 : ℝ) 1) :
    InformationTheory.klDiv
        (Optimization.CrossEntropy.bernoulliProdMeasure x)
        (Optimization.CrossEntropy.bernoulliProdMeasure p) =
      ENNReal.ofReal (logitShiftKLObj (fun i ↦ (p i : ℝ)) (fun i ↦ (x i : ℝ))) := by
  rw [Optimization.CrossEntropy.klDiv_bernoulliProdMeasure, logitShiftKLObj_def,
    ENNReal.ofReal_sum_of_nonneg fun i _ ↦
      bernoulliKLTerm_nonneg (hp i).1 (hp i).2 (x i).2.1 (x i).2.2]
  exact Finset.sum_congr rfl fun i _ ↦ binaryKL_eq_ofReal_bernoulliKLTerm (hp i)

/-- Bridge to canonical Mathlib `InformationTheory.klDiv` on product Bernoulli measures
`Optimization.CrossEntropy.bernoulliProdMeasure` (Section 1 line 72 and Optimization Problem (5)
`\label{optProb}`): for $p_i \in (0, 1)$, the real objective `logitShiftKLObj p x` equals
`(InformationTheory.klDiv (bernoulliProdMeasure x) (bernoulliProdMeasure p)).toReal`. -/
theorem logitShiftKLObj_eq_toReal_klDiv_bernoulliProdMeasure {p x : ι → unitInterval}
    (hp : ∀ i, (p i : ℝ) ∈ Ioo (0 : ℝ) 1) :
    logitShiftKLObj (fun i ↦ (p i : ℝ)) (fun i ↦ (x i : ℝ)) =
      (InformationTheory.klDiv
        (Optimization.CrossEntropy.bernoulliProdMeasure x)
        (Optimization.CrossEntropy.bernoulliProdMeasure p)).toReal := by
  rw [klDiv_bernoulliProdMeasure_eq_ofReal_logitShiftKLObj hp, ENNReal.toReal_ofReal]
  rw [logitShiftKLObj_def]
  exact Finset.sum_nonneg fun i _ ↦
    bernoulliKLTerm_nonneg (hp i).1 (hp i).2 (x i).2.1 (x i).2.2

/-- **Slater's condition / strict interior feasibility for Optimization Problem (5) (Appendix A,
line 321).**
For any $0 < D < |\iota|$, there exists a strictly interior feasible point $x : \iota \to (0, 1)$
satisfying $\sum_{i \in \iota} x_i = D$ (witnessed by the constant vector $x_i = D / |\iota|$). -/
theorem slater_condition_optProb {D : ℝ} (hD0 : 0 < D) (hD1 : D < (Fintype.card ι : ℝ)) :
    ∃ x : ι → ℝ, (∀ i, x i ∈ Ioo (0 : ℝ) 1) ∧ ∑ i : ι, x i = D := by
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := hD0.trans hD1
  refine ⟨fun _ ↦ D / (Fintype.card ι : ℝ),
    fun _ ↦ ⟨div_pos hD0 hcard_pos, (div_lt_one hcard_pos).mpr hD1⟩, ?_⟩
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hcard_pos.ne']

/-- The Lagrangian
$L(\{\tilde{x}_i\}, \{\lambda_i\}, \{\nu_i\}, \gamma) =
\sum_{i \in \mathcal{V}} \mathrm{KL}_i + \sum_{i \in \mathcal{V}} (\lambda_i (\tilde{x}_i - 1) -
\nu_i \tilde{x}_i) + \gamma (\sum_{i \in \mathcal{V}} \tilde{x}_i - D)$
for Optimization Problem (5). -/
def logitShiftLagrangian (p : ι → ℝ) (D : ℝ) (x lam nu : ι → ℝ) (gamma : ℝ) : ℝ :=
  logitShiftKLObj p x +
    (∑ i : ι, (lam i * (x i - 1) - nu i * x i)) +
    gamma * ((∑ i : ι, x i) - D)

/-- Unfolding formula for `logitShiftLagrangian`. -/
lemma logitShiftLagrangian_def (p : ι → ℝ) (D : ℝ) (x lam nu : ι → ℝ) (gamma : ℝ) :
    logitShiftLagrangian p D x lam nu gamma =
      logitShiftKLObj p x +
        (∑ i : ι, (lam i * (x i - 1) - nu i * x i)) +
        gamma * ((∑ i : ι, x i) - D) :=
  rfl

/-- Coordinate partial derivative of the Lagrangian `logitShiftLagrangian` with respect to
$\tilde{x}_i$ at $(\{\tilde{x}_k\}, \{0\}, \{0\}, \gamma)$ for $\tilde{x}_i \in (0, 1)$. -/
theorem hasDerivAt_logitShiftLagrangian_coord [DecidableEq ι] {p x : ι → ℝ}
    (hp : ∀ k, p k ∈ Ioo (0 : ℝ) 1) (D gamma : ℝ) (i : ι) (hxi : x i ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt
      (fun t : ℝ ↦ logitShiftLagrangian p D (Function.update x i t) 0 0 gamma)
      (-Real.log ((p i / (1 - p i)) / (x i / (1 - x i))) + gamma) (x i) := by
  have hsimp : (fun t : ℝ ↦ logitShiftLagrangian p D (Function.update x i t) 0 0 gamma) =
      fun t : ℝ ↦
        (bernoulliKLTerm (p i) t +
          ∑ j ∈ Finset.univ.erase i, bernoulliKLTerm (p j) (x j)) +
          gamma * (t + (∑ j ∈ Finset.univ.erase i, x j) - D) := by
    funext t
    rw [logitShiftLagrangian_def, logitShiftKLObj_def]
    simp only [Pi.zero_apply, zero_mul, sub_zero, Finset.sum_const_zero, add_zero]
    rw [← Finset.add_sum_erase Finset.univ
      (fun j ↦ bernoulliKLTerm (p j) (Function.update x i t j)) (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ
      (fun j ↦ Function.update x i t j) (Finset.mem_univ i)]
    simp only [Function.update_self]
    have h1 : ∑ j ∈ Finset.univ.erase i, bernoulliKLTerm (p j) (Function.update x i t j) =
        ∑ j ∈ Finset.univ.erase i, bernoulliKLTerm (p j) (x j) :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have h2 : ∑ j ∈ Finset.univ.erase i, Function.update x i t j =
        ∑ j ∈ Finset.univ.erase i, x j :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [h1, h2]
  rw [hsimp]
  have hd_kl := (hasDerivAt_bernoulliKLTerm (hp i).1 (hp i).2 hxi.1 hxi.2).add_const
    (∑ j ∈ Finset.univ.erase i, bernoulliKLTerm (p j) (x j))
  have hd_lin : HasDerivAt
      (fun t : ℝ ↦ gamma * (t + (∑ j ∈ Finset.univ.erase i, x j) - D))
      gamma (x i) := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t + (∑ j ∈ Finset.univ.erase i, x j) - D) 1 (x i) := by
      have h2 := ((hasDerivAt_id (x i)).add_const
        (∑ j ∈ Finset.univ.erase i, x j)).sub_const D
      exact h2
    have h3 := h1.const_mul gamma
    rwa [mul_one] at h3
  exact hd_kl.add hd_lin

/-- **Karush–Kuhn–Tucker stationarity identity (Appendix A, lines 317–320).**
At the dual point $(\{\tilde{p}_i\}, \{0\}, \{0\}, \log \alpha)$ where
$\tilde{p}_i = f(p_i, \alpha)$ with $\alpha > 0$ and $p_i \in (0, 1)$, the coordinate gradient of
the Lagrangian vanishes:
$-\log\left(\frac{p_i / (1 - p_i)}{\tilde{p}_i / (1 - \tilde{p}_i)}\right) + \log \alpha =
-\log\left(\frac{p_i / (1 - p_i)}{p_i / (\alpha (1 - p_i))}\right) + \log \alpha = 0$. -/
theorem kkt_stationarity_logitShiftUnit {p_i α : ℝ} (hp0 : 0 < p_i) (hp1 : p_i < 1)
    (hα : 0 < α) :
    -Real.log ((p_i / (1 - p_i)) /
        (logitShiftUnit p_i α / (1 - logitShiftUnit p_i α))) + Real.log α = 0 := by
  have h1p : 0 < 1 - p_i := sub_pos.mpr hp1
  rw [logitShiftUnit_div_one_sub hp0 hp1 hα]
  have hratio : (p_i / (1 - p_i)) / (p_i / (α * (1 - p_i))) = α := by
    field_simp [hp0.ne', h1p.ne', hα.ne']
  rw [hratio, neg_add_cancel]

/-- **Karush–Kuhn–Tucker Lagrangian derivative at `logitShiftScore` (Appendix A, lines 317–320).**
For $p_k \in (0, 1)$, the coordinate derivative of `logitShiftLagrangian` at
$(\{\tilde{p}_k\}, \{0\}, \{0\}, \log \alpha)$ equals $0$. -/
theorem deriv_logitShiftLagrangian_at_logitShiftScore [DecidableEq ι] {p : ι → ℝ}
    (hp : ∀ k, p k ∈ Ioo (0 : ℝ) 1) (D : ℝ) (i : ι) :
    HasDerivAt
      (fun t : ℝ ↦
        logitShiftLagrangian p D (Function.update (logitShiftScore p D) i t) 0 0
          (Real.log (logitShiftAlpha p D)))
      0 (logitShiftScore p D i) := by
  have hmem := logitShiftScore_mem_Ioo hp D i
  have hd := hasDerivAt_logitShiftLagrangian_coord hp D
    (Real.log (logitShiftAlpha p D)) i hmem
  have hzero := kkt_stationarity_logitShiftUnit (hp i).1 (hp i).2 (logitShiftAlpha_pos p D)
  rwa [logitShiftScore_def, hzero] at hd

/-- Exact Pythagorean identity for the summed Bernoulli KL divergence objective: for any
$p_i \in (0, 1)$, $\alpha > 0$ with $\tilde{p}_i = f(p_i, \alpha)$, and any vector
$x : \iota \to [0, 1]$,
$\mathrm{logitShiftKLObj}(p, x) - \mathrm{logitShiftKLObj}(p, \tilde{p}) =
\mathrm{logitShiftKLObj}(\tilde{p}, x) - (\sum_i x_i - \sum_i \tilde{p}_i) \log \alpha$. -/
theorem logitShiftKLObj_sub_logitShiftUnit {p x : ι → ℝ} (hp : ∀ i, p i ∈ Ioo (0 : ℝ) 1)
    {α : ℝ} (hα : 0 < α) (hx : ∀ i, x i ∈ Icc (0 : ℝ) 1) :
    logitShiftKLObj p x - logitShiftKLObj p (fun i ↦ logitShiftUnit (p i) α) =
      logitShiftKLObj (fun i ↦ logitShiftUnit (p i) α) x -
        ((∑ i : ι, x i) - ∑ i : ι, logitShiftUnit (p i) α) * Real.log α := by
  rw [logitShiftKLObj_def, logitShiftKLObj_def, logitShiftKLObj_def, ← Finset.sum_sub_distrib]
  have hterm : ∀ i ∈ (Finset.univ : Finset ι),
      bernoulliKLTerm (p i) (x i) - bernoulliKLTerm (p i) (logitShiftUnit (p i) α) =
        bernoulliKLTerm (logitShiftUnit (p i) α) (x i) -
          (x i - logitShiftUnit (p i) α) * Real.log α := fun i _ ↦
    bernoulliKLTerm_sub_logitShiftUnit (hp i).1 (hp i).2 hα (hx i).1 (hx i).2
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul,
    Finset.sum_sub_distrib]

/-- **Global optimality of the logit-shift scores for Optimization Problem (5) (`\label{optProb}`,
Appendix A, lines 305–322).**
For any prior score vector $p : \iota \to (0, 1)$, any target total $0 < D < |\iota|$, and any
feasible probability vector $\tilde{x} : \iota \to [0, 1]$ satisfying
$\sum_{i \in \iota} \tilde{x}_i = D$, the recalibrated logit-shift vector
$\tilde{p} = \mathrm{logitShiftScore}\; p\; D$ minimizes `logitShiftKLObj p`. -/
theorem logitShiftKLObj_le_of_sum_eq {p x : ι → ℝ} (hp : ∀ i, p i ∈ Ioo (0 : ℝ) 1)
    {D : ℝ} (hD0 : 0 < D) (hD1 : D < (Fintype.card ι : ℝ))
    (hx : ∀ i, x i ∈ Icc (0 : ℝ) 1) (hsum : ∑ i : ι, x i = D) :
    logitShiftKLObj p (logitShiftScore p D) ≤ logitShiftKLObj p x := by
  rw [← sub_nonneg]
  have hpyth := logitShiftKLObj_sub_logitShiftUnit hp (logitShiftAlpha_pos p D) hx
  change 0 ≤ logitShiftKLObj p x - logitShiftKLObj p (fun i ↦ logitShiftUnit (p i) _)
  rw [hpyth, hsum]
  have hsum_p : (∑ i : ι, logitShiftUnit (p i) (logitShiftAlpha p D)) = D :=
    sum_logitShiftScore hp hD0 hD1
  rw [hsum_p, sub_self, zero_mul, sub_zero, logitShiftKLObj_def]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hq := logitShiftScore_mem_Ioo hp D i
  exact bernoulliKLTerm_nonneg hq.1 hq.2 (hx i).1 (hx i).2

/-- **Strict uniqueness of the minimum-KL-divergence solution (Optimization Problem
`\label{optProb}`, Appendix A, lines 305–322).**
Among all feasible vectors $\tilde{x} : \iota \to [0, 1]$ with $\sum_{i \in \iota} \tilde{x}_i = D$,
the KL objective equals the optimal value `logitShiftKLObj p (logitShiftScore p D)` if and only if
$\tilde{x} = \mathrm{logitShiftScore}\; p\; D$. -/
theorem logitShiftKLObj_eq_iff_of_sum_eq {p x : ι → ℝ} (hp : ∀ i, p i ∈ Ioo (0 : ℝ) 1)
    {D : ℝ} (hD0 : 0 < D) (hD1 : D < (Fintype.card ι : ℝ))
    (hx : ∀ i, x i ∈ Icc (0 : ℝ) 1) (hsum : ∑ i : ι, x i = D) :
    logitShiftKLObj p x = logitShiftKLObj p (logitShiftScore p D) ↔
      x = logitShiftScore p D := by
  constructor
  · intro heq
    have hpyth := logitShiftKLObj_sub_logitShiftUnit hp (logitShiftAlpha_pos p D) hx
    have hsum_p : (∑ i : ι, logitShiftUnit (p i) (logitShiftAlpha p D)) = D :=
      sum_logitShiftScore hp hD0 hD1
    have hzero : logitShiftKLObj (logitShiftScore p D) x = 0 := by
      have h1 : logitShiftKLObj p x - logitShiftKLObj p (logitShiftScore p D) = 0 :=
        sub_eq_zero.mpr heq
      change logitShiftKLObj p x - logitShiftKLObj p (fun i ↦ logitShiftUnit (p i) _) = 0 at h1
      rw [hpyth, hsum, hsum_p, sub_self, zero_mul, sub_zero] at h1
      exact h1
    rw [logitShiftKLObj_def] at hzero
    have hall : ∀ i ∈ (Finset.univ : Finset ι),
        bernoulliKLTerm (logitShiftScore p D i) (x i) = 0 := by
      refine (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ ?_).mp hzero
      have hq := logitShiftScore_mem_Ioo hp D i
      exact bernoulliKLTerm_nonneg hq.1 hq.2 (hx i).1 (hx i).2
    funext i
    have hq := logitShiftScore_mem_Ioo hp D i
    exact (bernoulliKLTerm_eq_zero_iff hq.1 hq.2 (hx i).1 (hx i).2).mp
      (hall i (Finset.mem_univ i))
  · rintro rfl
    rfl

/-- **Global optimality on Mathlib's canonical `InformationTheory.klDiv` (Section 1 line 72 and
Optimization Problem (5) `\label{optProb}`).**
Among all product Bernoulli laws `bernoulliProdMeasure x` with `x : ι → unitInterval` satisfying
$\sum_{i \in \iota} x_i = D$, the logit-shifted product law
`bernoulliProdMeasure (logitShiftScoreUnit p D)` minimizes `InformationTheory.klDiv` relative to
`bernoulliProdMeasure p`. -/
theorem klDiv_bernoulliProdMeasure_le_of_sum_eq {p x : ι → unitInterval}
    (hp : ∀ i, (p i : ℝ) ∈ Ioo (0 : ℝ) 1)
    {D : ℝ} (hD0 : 0 < D) (hD1 : D < (Fintype.card ι : ℝ))
    (hsum : ∑ i : ι, (x i : ℝ) = D) :
    InformationTheory.klDiv
        (Optimization.CrossEntropy.bernoulliProdMeasure (logitShiftScoreUnit p D))
        (Optimization.CrossEntropy.bernoulliProdMeasure p) ≤
      InformationTheory.klDiv
        (Optimization.CrossEntropy.bernoulliProdMeasure x)
        (Optimization.CrossEntropy.bernoulliProdMeasure p) := by
  rw [klDiv_bernoulliProdMeasure_eq_ofReal_logitShiftKLObj hp,
    klDiv_bernoulliProdMeasure_eq_ofReal_logitShiftKLObj hp]
  have hcoe : (fun i ↦ (logitShiftScoreUnit p D i : ℝ)) =
      logitShiftScore (fun j ↦ (p j : ℝ)) D :=
    funext fun i ↦ coe_logitShiftScoreUnit hp D i
  rw [hcoe]
  exact ENNReal.ofReal_le_ofReal
    (logitShiftKLObj_le_of_sum_eq hp hD0 hD1 (fun i ↦ (x i).2) hsum)

/-- **Strict uniqueness on Mathlib's canonical `InformationTheory.klDiv` (Section 1 line 72 and
Optimization Problem (5) `\label{optProb}`).**
Among all product Bernoulli laws `bernoulliProdMeasure x` with `x : ι → unitInterval` satisfying
$\sum_{i \in \iota} x_i = D$, `InformationTheory.klDiv` achieves the minimum value at
`logitShiftScoreUnit p D` if and only if `x = logitShiftScoreUnit p D`. -/
theorem klDiv_bernoulliProdMeasure_eq_iff_of_sum_eq {p x : ι → unitInterval}
    (hp : ∀ i, (p i : ℝ) ∈ Ioo (0 : ℝ) 1)
    {D : ℝ} (hD0 : 0 < D) (hD1 : D < (Fintype.card ι : ℝ))
    (hsum : ∑ i : ι, (x i : ℝ) = D) :
    InformationTheory.klDiv
        (Optimization.CrossEntropy.bernoulliProdMeasure x)
        (Optimization.CrossEntropy.bernoulliProdMeasure p) =
      InformationTheory.klDiv
        (Optimization.CrossEntropy.bernoulliProdMeasure (logitShiftScoreUnit p D))
        (Optimization.CrossEntropy.bernoulliProdMeasure p) ↔
      x = logitShiftScoreUnit p D := by
  rw [klDiv_bernoulliProdMeasure_eq_ofReal_logitShiftKLObj hp,
    klDiv_bernoulliProdMeasure_eq_ofReal_logitShiftKLObj hp]
  have hcoe : (fun i ↦ (logitShiftScoreUnit p D i : ℝ)) =
      logitShiftScore (fun j ↦ (p j : ℝ)) D :=
    funext fun i ↦ coe_logitShiftScoreUnit hp D i
  have hnn_x : 0 ≤ logitShiftKLObj (fun i ↦ (p i : ℝ)) (fun i ↦ (x i : ℝ)) := by
    rw [logitShiftKLObj_def]
    exact Finset.sum_nonneg fun i _ ↦
      bernoulliKLTerm_nonneg (hp i).1 (hp i).2 (x i).2.1 (x i).2.2
  have hnn : 0 ≤ logitShiftKLObj (fun i ↦ (p i : ℝ))
      (logitShiftScore (fun j ↦ (p j : ℝ)) D) := by
    rw [logitShiftKLObj_def]
    exact Finset.sum_nonneg fun i _ ↦
      bernoulliKLTerm_nonneg (hp i).1 (hp i).2
        (logitShiftScore_mem_Ioo hp D i).1.le (logitShiftScore_mem_Ioo hp D i).2.le
  rw [hcoe, ENNReal.ofReal_eq_ofReal_iff hnn_x hnn,
    logitShiftKLObj_eq_iff_of_sum_eq hp hD0 hD1 (fun i ↦ (x i).2) hsum]
  constructor
  · intro heq
    funext i
    apply Subtype.ext
    rw [coe_logitShiftScoreUnit hp D i]
    exact congrFun heq i
  · rintro rfl
    exact hcoe

end KLDivergenceCharacterization

/-! ### 4. Logistic regression intercept-shift characterization (Appendix A) -/

section LogisticRegressionCharacterization

variable {κ : Type*} [Fintype κ]

/-- Logistic regression probability
$p_i = \frac{\exp(\beta_0 + X_i \beta)}{1 + \exp(\beta_0 + X_i \beta)}$ with intercept
$\beta_0 \in \mathbb{R}$, covariate vector $X_i \in \mathbb{R}^\kappa$, and coefficient vector
$\beta \in \mathbb{R}^\kappa$ (Appendix A, line 324). -/
def logisticProb (beta0 : ℝ) (X_i beta : κ → ℝ) : ℝ :=
  Real.exp (beta0 + ∑ k : κ, X_i k * beta k) /
    (1 + Real.exp (beta0 + ∑ k : κ, X_i k * beta k))

/-- Unfolding formula for `logisticProb`. -/
lemma logisticProb_def (beta0 : ℝ) (X_i beta : κ → ℝ) :
    logisticProb beta0 X_i beta =
      Real.exp (beta0 + ∑ k : κ, X_i k * beta k) /
        (1 + Real.exp (beta0 + ∑ k : κ, X_i k * beta k)) :=
  rfl

/-- Every logistic regression probability lies strictly in $(0, 1)$. -/
theorem logisticProb_mem_Ioo (beta0 : ℝ) (X_i beta : κ → ℝ) :
    logisticProb beta0 X_i beta ∈ Ioo (0 : ℝ) 1 := by
  rw [logisticProb_def]
  have hexp : 0 < Real.exp (beta0 + ∑ k : κ, X_i k * beta k) := Real.exp_pos _
  have hden : 0 < 1 + Real.exp (beta0 + ∑ k : κ, X_i k * beta k) := by linarith
  exact ⟨div_pos hexp hden, (div_lt_one hden).mpr (by linarith)⟩

/-- First step of the logistic regression derivation (Appendix A, line 326):
$\tilde{p}_i = \frac{1}{1 + \exp(-\beta_0 - X_i \beta)\alpha}$. -/
theorem logitShiftUnit_logisticProb_eq_one_div (beta0 : ℝ) (X_i beta : κ → ℝ) (α : ℝ) :
    logitShiftUnit (logisticProb beta0 X_i beta) α =
      1 / (1 + Real.exp (-beta0 - ∑ k : κ, X_i k * beta k) * α) := by
  let η : ℝ := beta0 + ∑ k : κ, X_i k * beta k
  have hexp : 0 < Real.exp η := Real.exp_pos η
  have hden : 0 < 1 + Real.exp η := by linarith
  have h1 : (1 - logisticProb beta0 X_i beta) / logisticProb beta0 X_i beta =
      Real.exp (-beta0 - ∑ k : κ, X_i k * beta k) := by
    change (1 - Real.exp η / (1 + Real.exp η)) / (Real.exp η / (1 + Real.exp η)) = _
    have hfrac : (1 - Real.exp η / (1 + Real.exp η)) / (Real.exp η / (1 + Real.exp η)) =
        (Real.exp η)⁻¹ := by
      field_simp [hexp.ne', hden.ne']
      ring
    rw [hfrac, ← Real.exp_neg]
    congr 1
    dsimp [η]
    ring
  rw [logitShiftUnit_def, h1]

/-- Second step of the logistic regression derivation (Appendix A, line 327): for $\alpha > 0$,
$\tilde{p}_i = \frac{1}{1 + \exp(-(\beta_0 - \log \alpha) - X_i \beta)}$. -/
theorem logitShiftUnit_logisticProb_eq_shifted_exp (beta0 : ℝ) (X_i beta : κ → ℝ)
    {α : ℝ} (hα : 0 < α) :
    logitShiftUnit (logisticProb beta0 X_i beta) α =
      1 / (1 + Real.exp (-(beta0 - Real.log α) - ∑ k : κ, X_i k * beta k)) := by
  rw [logitShiftUnit_logisticProb_eq_one_div]
  congr 3
  conv_lhs => rw [← Real.exp_log hα, ← Real.exp_add]
  congr 1
  ring

/-- **Third step and main logistic regression intercept-shift characterization (Appendix A,
lines 328–330).**
For any $\alpha > 0$, applying the logit shift with parameter $\alpha$ to
$p_i = \frac{\exp(\beta_0 + X_i \beta)}{1 + \exp(\beta_0 + X_i \beta)}$ yields
$\tilde{p}_i =
\frac{\exp(\beta_0 - \log \alpha + X_i \beta)}{1 + \exp(\beta_0 - \log \alpha + X_i \beta)}$,
i.e. a logistic regression with identical coefficient vector $\beta$ and intercept shifted to
$\beta_0 - \log \alpha$. -/
theorem logitShiftUnit_logisticProb (beta0 : ℝ) (X_i beta : κ → ℝ) {α : ℝ} (hα : 0 < α) :
    logitShiftUnit (logisticProb beta0 X_i beta) α =
      logisticProb (beta0 - Real.log α) X_i beta := by
  rw [logitShiftUnit_logisticProb_eq_shifted_exp beta0 X_i beta hα, logisticProb_def]
  let η' : ℝ := (beta0 - Real.log α) + ∑ k : κ, X_i k * beta k
  have hneg : -(beta0 - Real.log α) - ∑ k : κ, X_i k * beta k = -η' := by
    dsimp [η']
    ring
  rw [hneg, Real.exp_neg]
  have hexp : 0 < Real.exp η' := Real.exp_pos η'
  field_simp [hexp.ne']
  ring

/-- **Counterexample to the Section 1 (line 74) sign typo (`+ \log(\alpha)` vs Appendix A
line 330 `- \log(\alpha)`).**
For any logistic regression parameters $(\beta_0, X_i, \beta)$ and any nontrivial logit shift
$\alpha > 0$ with $\alpha \ne 1$, the logit-shifted probability differs strictly from shifting
the intercept by $+\log \alpha$. -/
theorem logitShiftUnit_logisticProb_ne_add_log (beta0 : ℝ) (X_i beta : κ → ℝ) {α : ℝ}
    (hα : 0 < α) (hα1 : α ≠ 1) :
    logitShiftUnit (logisticProb beta0 X_i beta) α ≠
      logisticProb (beta0 + Real.log α) X_i beta := by
  rw [logitShiftUnit_logisticProb beta0 X_i beta hα, logisticProb_def, logisticProb_def]
  intro heq
  set e₁ := Real.exp (beta0 - Real.log α + ∑ k : κ, X_i k * beta k)
  set e₂ := Real.exp (beta0 + Real.log α + ∑ k : κ, X_i k * beta k)
  have hd₁ : (1 + e₁) ≠ 0 := by positivity
  have hd₂ : (1 + e₂) ≠ 0 := by positivity
  have hexp_eq : e₁ = e₂ := by
    have hcross : e₁ * (1 + e₂) = e₂ * (1 + e₁) := by
      have hmul := (div_eq_div_iff hd₁ hd₂).mp heq
      linarith
    linarith
  have hlin : beta0 - Real.log α + ∑ k : κ, X_i k * beta k =
      beta0 + Real.log α + ∑ k : κ, X_i k * beta k :=
    Real.exp_injective hexp_eq
  have hlog : Real.log α = 0 := by linarith
  rcases Real.log_eq_zero.mp hlog with rfl | rfl | rfl
  · exact hα.ne' rfl
  · exact hα1 rfl
  · linarith

end LogisticRegressionCharacterization

end Papers.arxiv_2112_06674

end
