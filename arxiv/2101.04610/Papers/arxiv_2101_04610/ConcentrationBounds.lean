module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lotte Weedage, Nelly Litvak, Clara
   Stegehuis, "Locating highly connected clusters in large networks with HyperLogLog counters",
   arXiv:2101.04610 (v1), https://arxiv.org/abs/2101.04610, DOI:
   https://doi.org/10.1093/comnet/cnab023. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.VysochanskijPetunin
public import Papers.arxiv_2101_04610.GraphMeasures

import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Chebyshev and Vysochanskij–Petunin Concentration Bounds for HyperBall Estimators

Formalizes the probabilistic error bounds from Section 4 and Appendix B of Weedage, Litvak, and
Stegehuis (`arXiv:2101.04610v1`):

1. **Vysochanskij–Petunin inequality (`th:vpinequality`)**: both threshold forms
   `t > Real.sqrt (8 / 3 * variance X μ)` and `t / Real.sqrt (variance X μ) > Real.sqrt (8 / 3)`.
2. **Single-estimator concentration bounds (`th:cheberrorboundtriangles`,
   `th:trianglevperrorbound`, `eq:eta3`, `eq:triangleexpectation`, `eq:trianglevariance`)**:
   Chebyshev and Vysochanskij–Petunin interval bounds for HyperLogLog cardinality estimators
   satisfying `Var[E] ≤ η^2 N^2`, specialized to triangle ball counts `\Delta_r(v)`.
3. **Relative-error bounds and ratio concentration (`eq:cheb_edge`–`eq:intersection`,
   `th:transitivity_error_chebyshev`, `th:transitivity_error_vp`)**: union-bound and interval
   propagation for ratio estimators `\hat{t}(\mathcal{B}_r(v)) = 3\hat{\Delta}_r(v)/\hat{w}_r(v)`.
4. **Repaired conductance bounds (`th:cheberrorbound`, `th:vperrorbound`) & L834 counterexample**:
   proves the corrected affine-shifted interval `(L(\phi + 1) - 1, U(\phi + 1) - 1)` for
   `\hat{\phi}(\mathcal{B}_r(v)) = 2\hat{E}/\hat{E}^- - 1` (`L = (1 - \epsilon)/(1 + \gamma)`,
   `U = (1 + \epsilon)/(1 - \gamma)`) and constructs a concrete graph counterexample refuting the
   paper's unshifted interval `(L\phi, U\phi)` at `article.tex:834`.

## Main declarations

- `Papers.arxiv_2101_04610.hllDelta1Bound`, `Papers.arxiv_2101_04610.hllDelta2Bound`,
  `Papers.arxiv_2101_04610.hllRelStdDevUpperBound`.
- `Papers.arxiv_2101_04610.vysochanskij_petunin_inequality`,
  `Papers.arxiv_2101_04610.vysochanskij_petunin_inequality_of_div_gt`.
- `Papers.arxiv_2101_04610.chebyshev_bound_single_estimator`,
  `Papers.arxiv_2101_04610.chebyshev_bound_triangle_estimator`,
  `Papers.arxiv_2101_04610.vp_bound_single_estimator`,
  `Papers.arxiv_2101_04610.vp_bound_triangle_estimator`.
- `Papers.arxiv_2101_04610.chebyshev_bound_transitivity_estimator`,
  `Papers.arxiv_2101_04610.vp_bound_transitivity_estimator`.
- `Papers.arxiv_2101_04610.chebyshev_bound_conductance_estimator`,
  `Papers.arxiv_2101_04610.vp_bound_conductance_estimator`,
  `Papers.arxiv_2101_04610.erratum_line834_conductance_interval_counterexample`.

## Source correspondence

- `article.tex` (`arXiv:2101.04610v1`):
  - `\label{th:vpinequality}` (L458–463): `vysochanskij_petunin_inequality`,
    `vysochanskij_petunin_inequality_of_div_gt`.
  - `\label{th:cheberrorboundtriangles}` (L480–486, L843–860) &
    `\label{th:trianglevperrorbound}` (L490–496): `chebyshev_bound_single_estimator`,
    `chebyshev_bound_triangle_estimator`, `vp_bound_single_estimator`,
    `vp_bound_triangle_estimator`.
  - `\label{th:transitivity_error_chebyshev}` (L520–526) & `\label{th:transitivity_error_vp}`
    (L530–536, L862): `chebyshev_bound_transitivity_estimator`,
    `vp_bound_transitivity_estimator`.
  - `\label{th:cheberrorbound}` (L447–454, L788–841) & `\label{th:vperrorbound}` (L467–473):
    `chebyshev_bound_conductance_estimator`, `vp_bound_conductance_estimator`.

## Formalization Notes

- At `article.tex:834` (proof of Theorem 3, and inherited by
  Theorem 5), the paper applies the multiplicative ratio bounds
  `L < (\hat{E}/\hat{E}^-)/(E/E^-) < U` across the affine transformation `x \mapsto 2x - 1` to
  claim `\hat{\phi} \in (L\phi, U\phi)`. Since `2LR - 1 < L(2R - 1)` whenever `L < 1`, the true
  guaranteed interval is `(L(\phi + 1) - 1, U(\phi + 1) - 1)`. See
  `erratum_line834_conductance_interval_counterexample` and `README.md#formalization-notes`.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal

namespace Papers.arxiv_2101_04610

/-! ### 1. HyperLogLog Asymptotic Error Constants and Theorem 4 -/

section ConstantsAndVP

/-- Flajolet–Fusy–Gandouet–Meunier bias-oscillation upper bound `\delta_1 = 5 \cdot 10^{-5}`
for `p \ge 2^4` registers (`article.tex:144, 452, 801`). -/
def hllDelta1Bound : ℝ := 5e-5

/-- Flajolet–Fusy–Gandouet–Meunier standard-error oscillation upper bound
`\delta_2 = 5 \cdot 10^{-4}` for `p \ge 2^4` registers (`article.tex:146, 485, 801`). -/
def hllDelta2Bound : ℝ := 5e-4

/-- Relative standard-error upper bound `\eta = \beta_p + d_2` (`\label{eq:eta3}`,
`article.tex:799, 859`). -/
def hllRelStdDevUpperBound (betaP d2 : ℝ) : ℝ := betaP + d2

/-- **Theorem 4**: Vysochanskij–Petunin inequality for a unimodal
real `L^2` random variable `X` and threshold `\lambda > \sqrt{(8/3)\mathrm{Var}(X)}`. -/
theorem vysochanskij_petunin_inequality {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ)
    (hX_uni : IsKhintchineUnimodal (μ.map X)) {lam : ℝ}
    (hlam : Real.sqrt (8 / 3 * variance X μ) < lam) :
    μ.real {ω | lam ≤ |X ω - μ[X]|} ≤ 4 * variance X μ / (9 * lam ^ 2) :=
  vysochanskij_petunin hX hX_uni hlam

/-- **Theorem 4 (`\label{th:vpinequality}`, ratio form)**: if `\sigma = \sqrt{\mathrm{Var}(X)} > 0`
and `\lambda / \sigma > \sqrt{8/3}`,
`P(|X - \mathrm{E}(X)| \ge \lambda) \le 4\sigma^2 / (9\lambda^2)`. -/
theorem vysochanskij_petunin_inequality_of_div_gt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ)
    (hX_uni : IsKhintchineUnimodal (μ.map X)) (hvar : 0 < variance X μ) {lam : ℝ}
    (hlam : Real.sqrt (8 / 3) < lam / Real.sqrt (variance X μ)) :
    μ.real {ω | lam ≤ |X ω - μ[X]|} ≤ 4 * variance X μ / (9 * lam ^ 2) := by
  have hsd_pos : 0 < Real.sqrt (variance X μ) := Real.sqrt_pos.mpr hvar
  have hmul : Real.sqrt (8 / 3) * Real.sqrt (variance X μ) < lam := (lt_div_iff₀ hsd_pos).mp hlam
  rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 8 / 3)] at hmul
  exact vysochanskij_petunin hX hX_uni hmul

end ConstantsAndVP

/-! ### 2. Single-Estimator Concentration Bounds (Theorems 6 and 7) -/

section SingleEstimatorBounds

private lemma measureReal_abs_sub_integral_ge_le_of_var_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ)
    {v a : ℝ} (hv : variance X μ ≤ v) (ha : 0 < a) :
    μ.real {ω | a ≤ |X ω - μ[X]|} ≤ v / a ^ 2 := by
  have h1 := meas_ge_le_variance_div_sq hX ha
  have h2 : μ.real {ω | a ≤ |X ω - μ[X]|} ≤ variance X μ / a ^ 2 := by
    rw [measureReal_def]
    have hdiv_nn : 0 ≤ variance X μ / a ^ 2 := div_nonneg (variance_nonneg X μ) (sq_nonneg a)
    exact ((ENNReal.toReal_le_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mpr h1).trans_eq
      (ENNReal.toReal_ofReal hdiv_nn)
  exact h2.trans (div_le_div_of_nonneg_right hv (sq_nonneg a))

private lemma measureReal_sub_integral_mem_Ioo_ge_of_tail_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ)
    {a b : ℝ} (htail : μ.real {ω | a ≤ |X ω - μ[X]|} ≤ b) :
    1 - b ≤ μ.real {ω | X ω ∈ Set.Ioo (μ[X] - a) (μ[X] + a)} := by
  have hcompl : {ω : Ω | X ω ∈ Set.Ioo (μ[X] - a) (μ[X] + a)} =
      {ω : Ω | a ≤ |X ω - μ[X]|}ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_compl_iff, not_le, abs_lt]
    constructor
    · rintro ⟨h1, h2⟩; constructor <;> linarith
    · rintro ⟨h1, h2⟩; constructor <;> linarith
  have hnull : NullMeasurableSet {ω : Ω | a ≤ |X ω - μ[X]|} μ :=
    nullMeasurableSet_le aemeasurable_const (hX.aemeasurable.sub_const _).norm
  have hprob : μ.real {ω | a ≤ |X ω - μ[X]|} + μ.real {ω | a ≤ |X ω - μ[X]|}ᶜ = 1 := by
    simp only [measureReal_def]
    have hsum := measure_add_measure_compl₀ hnull
    rw [measure_univ] at hsum
    have h1 : μ {ω | a ≤ |X ω - μ[X]|} ≠ ⊤ := measure_ne_top μ _
    have h2 : μ {ω | a ≤ |X ω - μ[X]|}ᶜ ≠ ⊤ := measure_ne_top μ _
    have htoReal := congrArg ENNReal.toReal hsum
    rw [ENNReal.toReal_add h1 h2, ENNReal.toReal_one] at htoReal
    exact htoReal
  rw [hcompl]
  linarith

/-- **Chebyshev concentration bound for a HyperLogLog estimator (`eq:trianglevariance`,
Appendix B.2)**: if `\mathrm{Var}[\hat{N}] \le \eta^2 N^2` (`\eta \ge 0`), then for any `a > 0`,
`P(\hat{N} \in (\mathrm{E}[\hat{N}] - a, \mathrm{E}[\hat{N}] + a)) \ge 1 - \eta^2 N^2 / a^2`. -/
theorem chebyshev_bound_single_estimator {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {estN : Ω → ℝ} (hestN : MemLp estN 2 μ)
    {N eta a : ℝ} (hvar : variance estN μ ≤ eta ^ 2 * N ^ 2) (ha : 0 < a) :
    1 - eta ^ 2 * N ^ 2 / a ^ 2 ≤
      μ.real {ω | estN ω ∈ Set.Ioo (μ[estN] - a) (μ[estN] + a)} :=
  measureReal_sub_integral_mem_Ioo_ge_of_tail_le hestN
    (measureReal_abs_sub_integral_ge_le_of_var_le hestN hvar ha)

/-- **Theorem 6**: Chebyshev bound for the ball triangle
count estimator `\hat{\Delta}_r(v)`. -/
theorem chebyshev_bound_triangle_estimator {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (v : V) (r : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {estTri : Ω → ℝ} (hestTri : MemLp estTri 2 μ) {eta a : ℝ}
    (hvar : variance estTri μ ≤ eta ^ 2 * ((triangleBallFinset G v r).card : ℝ) ^ 2)
    (ha : 0 < a) :
    1 - eta ^ 2 * ((triangleBallFinset G v r).card : ℝ) ^ 2 / a ^ 2 ≤
      μ.real {ω | estTri ω ∈ Set.Ioo (μ[estTri] - a) (μ[estTri] + a)} :=
  chebyshev_bound_single_estimator hestTri hvar ha

/-- **Vysochanskij–Petunin concentration bound for a unimodal HyperLogLog estimator**:
if `\hat{N}` is unimodal, `\mathrm{Var}[\hat{N}] \le \eta^2 N^2`, and
`\lambda > \sqrt{(8/3)\mathrm{Var}[\hat{N}]}`, then
`P(\hat{N} \in (\mathrm{E}[\hat{N}] - \lambda, \mathrm{E}[\hat{N}] + \lambda)) \ge
1 - 4\eta^2 N^2 / (9\lambda^2)`. -/
theorem vp_bound_single_estimator {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {estN : Ω → ℝ} (hestN : MemLp estN 2 μ)
    (huni : IsKhintchineUnimodal (μ.map estN)) {N eta lam : ℝ}
    (hvar : variance estN μ ≤ eta ^ 2 * N ^ 2)
    (hlam : Real.sqrt (8 / 3 * variance estN μ) < lam) :
    1 - 4 * eta ^ 2 * N ^ 2 / (9 * lam ^ 2) ≤
      μ.real {ω | estN ω ∈ Set.Ioo (μ[estN] - lam) (μ[estN] + lam)} := by
  have hlam_pos : 0 < lam := (Real.sqrt_nonneg _).trans_lt hlam
  have h1 := vysochanskij_petunin hestN huni hlam
  have h2 : 4 * variance estN μ / (9 * lam ^ 2) ≤ 4 * eta ^ 2 * N ^ 2 / (9 * lam ^ 2) := by
    have hnum : 4 * variance estN μ ≤ 4 * eta ^ 2 * N ^ 2 := by linarith
    exact div_le_div_of_nonneg_right hnum (by positivity)
  exact measureReal_sub_integral_mem_Ioo_ge_of_tail_le hestN (h1.trans h2)

/-- **Theorem 7**: Vysochanskij–Petunin bound for the ball
triangle count estimator `\hat{\Delta}_r(v)`. -/
theorem vp_bound_triangle_estimator {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (v : V) (r : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {estTri : Ω → ℝ} (hestTri : MemLp estTri 2 μ)
    (huni : IsKhintchineUnimodal (μ.map estTri)) {eta lam : ℝ}
    (hvar : variance estTri μ ≤ eta ^ 2 * ((triangleBallFinset G v r).card : ℝ) ^ 2)
    (hlam : Real.sqrt (8 / 3 * variance estTri μ) < lam) :
    1 - 4 * eta ^ 2 * ((triangleBallFinset G v r).card : ℝ) ^ 2 / (9 * lam ^ 2) ≤
      μ.real {ω | estTri ω ∈ Set.Ioo (μ[estTri] - lam) (μ[estTri] + lam)} :=
  vp_bound_single_estimator hestTri huni hvar hlam

end SingleEstimatorBounds

/-! ### 3. Relative-Error Propagation and Ratio Estimators (Theorems 8, 9, 3, and 5) -/

section RatioAndConductanceBounds

/-- **Relative-error implication (`eq:estimation_edge`, `article.tex:810-814`)**: if `N > 0`,
`\mathrm{E}[\hat{N}] = N(1 + d_1)` with `|d_1| \le \delta_1`, `|\hat{N} - \mathrm{E}[\hat{N}]| < p`,
then `\hat{N} / N \in (1 - \epsilon, 1 + \epsilon)` for `\epsilon = p / N + \delta_1`. -/
theorem rel_error_mem_Ioo_of_abs_sub_lt {N p d1 delta1 estVal : ℝ}
    (hN : 0 < N) (hd1 : |d1| ≤ delta1)
    (hmean : estVal - N * (1 + d1) ∈ Set.Ioo (-p) p) :
    estVal / N ∈ Set.Ioo (1 - (p / N + delta1)) (1 + (p / N + delta1)) := by
  rw [abs_le] at hd1
  rw [Set.mem_Ioo] at hmean ⊢
  rw [lt_div_iff₀ hN, div_lt_iff₀ hN]
  have h1 : (1 - (p / N + delta1)) * N = N - p - delta1 * N := by field_simp; ring
  have h2 : (1 + (p / N + delta1)) * N = N + p + delta1 * N := by field_simp; ring
  rw [h1, h2]
  have hd_lo : -delta1 * N ≤ d1 * N := mul_le_mul_of_nonneg_right hd1.1 hN.le
  have hd_hi : d1 * N ≤ delta1 * N := mul_le_mul_of_nonneg_right hd1.2 hN.le
  constructor <;> linarith

/-- **Chebyshev relative-error bound (`eq:estimation_edge`, `eq:estimation_directed_edge`)**:
`P(\hat{N} / N \notin (1 - \epsilon, 1 + \epsilon)) \le \eta^2 N^2 / p^2` where
`\epsilon = p / N + \delta_1`. -/
theorem chebyshev_rel_error_single_estimator {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {estN : Ω → ℝ} (hestN : MemLp estN 2 μ)
    {N eta p d1 delta1 : ℝ} (hN : 0 < N) (hp : 0 < p)
    (hmean : μ[estN] = N * (1 + d1)) (hd1 : |d1| ≤ delta1)
    (hvar : variance estN μ ≤ eta ^ 2 * N ^ 2) :
    μ.real {ω | estN ω / N ∉ Set.Ioo (1 - (p / N + delta1)) (1 + (p / N + delta1))} ≤
      eta ^ 2 * N ^ 2 / p ^ 2 := by
  have hsub : {ω | estN ω / N ∉ Set.Ioo (1 - (p / N + delta1)) (1 + (p / N + delta1))} ⊆
      {ω | p ≤ |estN ω - μ[estN]|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hlt
    push Not at hlt
    rw [abs_lt, hmean] at hlt
    exact hω (rel_error_mem_Ioo_of_abs_sub_lt hN hd1 hlt)
  have hmono : μ.real {ω | estN ω / N ∉ Set.Ioo (1 - (p / N + delta1)) (1 + (p / N + delta1))} ≤
      μ.real {ω | p ≤ |estN ω - μ[estN]|} :=
    measureReal_mono hsub (measure_ne_top μ _)
  exact hmono.trans (measureReal_abs_sub_integral_ge_le_of_var_le hestN hvar hp)

/-- **Vysochanskij–Petunin relative-error bound**: for a unimodal estimator `\hat{N}` with
`\lambda > \sqrt{(8/3)\mathrm{Var}[\hat{N}]}`,
`P(\hat{N} / N \notin (1 - \epsilon, 1 + \epsilon)) \le 4\eta^2 N^2 / (9\lambda^2)` where
`\epsilon = \lambda / N + \delta_1`. -/
theorem vp_rel_error_single_estimator {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {estN : Ω → ℝ} (hestN : MemLp estN 2 μ)
    (huni : IsKhintchineUnimodal (μ.map estN))
    {N eta lam d1 delta1 : ℝ} (hN : 0 < N)
    (hmean : μ[estN] = N * (1 + d1)) (hd1 : |d1| ≤ delta1)
    (hvar : variance estN μ ≤ eta ^ 2 * N ^ 2)
    (hlam : Real.sqrt (8 / 3 * variance estN μ) < lam) :
    μ.real {ω | estN ω / N ∉ Set.Ioo (1 - (lam / N + delta1)) (1 + (lam / N + delta1))} ≤
      4 * eta ^ 2 * N ^ 2 / (9 * lam ^ 2) := by
  have hsub : {ω | estN ω / N ∉ Set.Ioo (1 - (lam / N + delta1)) (1 + (lam / N + delta1))} ⊆
      {ω | lam ≤ |estN ω - μ[estN]|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hlt
    push Not at hlt
    rw [abs_lt, hmean] at hlt
    exact hω (rel_error_mem_Ioo_of_abs_sub_lt hN hd1 hlt)
  have hmono : μ.real {ω | estN ω / N ∉ Set.Ioo (1 - (lam / N + delta1)) (1 + (lam / N + delta1))} ≤
      μ.real {ω | lam ≤ |estN ω - μ[estN]|} :=
    measureReal_mono hsub (measure_ne_top μ _)
  have hvp := vysochanskij_petunin hestN huni hlam
  have hnum : 4 * variance estN μ / (9 * lam ^ 2) ≤ 4 * eta ^ 2 * N ^ 2 / (9 * lam ^ 2) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  exact hmono.trans (hvp.trans hnum)

/-- **Ratio interval propagation (`eq:intersection`, `article.tex:831-833`)**: if `A > 0`, `B > 0`,
`0 \le \gamma < 1`, `\hat{A} / A \in (1 - \epsilon, 1 + \epsilon)`, and
`\hat{B} / B \in (1 - \gamma, 1 + \gamma)`, then `\hat{B} > 0` and
`\hat{A} / \hat{B} \in ((1 - \epsilon)/(1 + \gamma) \cdot (A / B),
(1 + \epsilon)/(1 - \gamma) \cdot (A / B))`. -/
theorem ratio_mem_Ioo_of_rel_errors {A B estA estB eps gam : ℝ}
    (hA : 0 < A) (hB : 0 < B) (heps_le : eps ≤ 1) (hgam_nn : 0 ≤ gam) (hgam_lt : gam < 1)
    (h1 : estA / A ∈ Set.Ioo (1 - eps) (1 + eps))
    (h2 : estB / B ∈ Set.Ioo (1 - gam) (1 + gam)) :
    0 < estB ∧
      estA / estB ∈ Set.Ioo
        ((1 - eps) / (1 + gam) * (A / B)) ((1 + eps) / (1 - gam) * (A / B)) := by
  rw [Set.mem_Ioo] at h1 h2 ⊢
  have h1_lo : (1 - eps) * A < estA := (lt_div_iff₀ hA).mp h1.1
  have h1_hi : estA < (1 + eps) * A := (div_lt_iff₀ hA).mp h1.2
  have h2_lo : (1 - gam) * B < estB := (lt_div_iff₀ hB).mp h2.1
  have h2_hi : estB < (1 + gam) * B := (div_lt_iff₀ hB).mp h2.2
  have hestB_pos : 0 < estB := lt_trans (mul_pos (sub_pos.mpr hgam_lt) hB) h2_lo
  have h1_plus_gam : 0 < 1 + gam := by linarith
  have h1_sub_gam : 0 < 1 - gam := sub_pos.mpr hgam_lt
  refine ⟨hestB_pos, ?_, ?_⟩
  · rw [lt_div_iff₀ hestB_pos]
    rcases eq_or_lt_of_le (sub_nonneg.mpr heps_le) with heq | hpos
    · rw [← heq] at h1_lo ⊢; simp only [zero_div, zero_mul] at h1_lo ⊢; linarith
    · have hfac : 0 < (1 - eps) / (1 + gam) * (A / B) :=
        mul_pos (div_pos hpos h1_plus_gam) (div_pos hA hB)
      calc (1 - eps) / (1 + gam) * (A / B) * estB
          < (1 - eps) / (1 + gam) * (A / B) * ((1 + gam) * B) :=
            mul_lt_mul_of_pos_left h2_hi hfac
        _ = (1 - eps) * A := by field_simp
        _ < estA := h1_lo
  · rw [div_lt_iff₀ hestB_pos]
    have h1_plus_eps : 0 < 1 + eps := by
      have : (1 - eps) * A < (1 + eps) * A := h1_lo.trans h1_hi
      have : 1 - eps < 1 + eps := (mul_lt_mul_iff_of_pos_right hA).mp this
      linarith
    have hfac : 0 < (1 + eps) / (1 - gam) * (A / B) :=
      mul_pos (div_pos h1_plus_eps h1_sub_gam) (div_pos hA hB)
    calc estA
        < (1 + eps) * A := h1_hi
      _ = (1 + eps) / (1 - gam) * (A / B) * ((1 - gam) * B) := by field_simp
      _ < (1 + eps) / (1 - gam) * (A / B) * estB := mul_lt_mul_of_pos_left h2_lo hfac

/-- **Affine-shifted ratio interval propagation (repaired `article.tex:834`)**: under the same
hypotheses as `ratio_mem_Ioo_of_rel_errors`, the conductance estimator
`2(\hat{A}/\hat{B}) - 1` lies in `(L(\phi + 1) - 1, U(\phi + 1) - 1)` where `\phi = 2(A/B) - 1`,
`L = (1 - \epsilon)/(1 + \gamma)`, and `U = (1 + \epsilon)/(1 - \gamma)`. -/
theorem affine_ratio_mem_Ioo_of_rel_errors {A B estA estB eps gam : ℝ}
    (hA : 0 < A) (hB : 0 < B) (heps_le : eps ≤ 1) (hgam_nn : 0 ≤ gam) (hgam_lt : gam < 1)
    (h1 : estA / A ∈ Set.Ioo (1 - eps) (1 + eps))
    (h2 : estB / B ∈ Set.Ioo (1 - gam) (1 + gam)) :
    conductanceEstimator estA estB ∈ Set.Ioo
      ((1 - eps) / (1 + gam) * ((2 * (A / B) - 1) + 1) - 1)
      ((1 + eps) / (1 - gam) * ((2 * (A / B) - 1) + 1) - 1) := by
  obtain ⟨hestB_pos, hrat⟩ := ratio_mem_Ioo_of_rel_errors hA hB heps_le hgam_nn hgam_lt h1 h2
  rw [conductanceEstimator_eq_two_mul_div_sub_one hestB_pos.ne', Set.mem_Ioo]
  rw [Set.mem_Ioo] at hrat
  constructor <;> linarith

private lemma measureReal_inter_ge_one_sub_add_compl {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {S T : Set Ω}
    (hS : NullMeasurableSet S μ) (hT : NullMeasurableSet T μ)
    {b1 b2 : ℝ} (hb1 : μ.real Sᶜ ≤ b1) (hb2 : μ.real Tᶜ ≤ b2) :
    1 - (b1 + b2) ≤ μ.real (S ∩ T) := by
  have hunion_compl : (S ∩ T)ᶜ = Sᶜ ∪ Tᶜ := Set.compl_inter S T
  have hnull : NullMeasurableSet (S ∩ T) μ := hS.inter hT
  have hprob : μ.real (S ∩ T) + μ.real (S ∩ T)ᶜ = 1 := by
    simp only [measureReal_def]
    have hsum := measure_add_measure_compl₀ hnull
    rw [measure_univ] at hsum
    have htoReal := congrArg ENNReal.toReal hsum
    rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _), ENNReal.toReal_one] at htoReal
    exact htoReal
  have hsub : μ.real (S ∩ T)ᶜ ≤ μ.real Sᶜ + μ.real Tᶜ := by
    rw [hunion_compl]
    exact measureReal_union_le Sᶜ Tᶜ
  linarith

/-- **Theorem 8**: Chebyshev error bound for the
ball transitivity estimator `\hat{t}(\mathcal{B}_r(v)) = 3\hat{\Delta}_r(v) / \hat{w}_r(v)`. -/
theorem chebyshev_bound_transitivity_estimator {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (v : V) (r : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {estTri estWedge : Ω → ℝ} (hestTri : MemLp estTri 2 μ) (hestWedge : MemLp estWedge 2 μ)
    {eta p1 p2 d1Tri d1Wedge delta1 : ℝ}
    (hTri_pos : 0 < ((triangleBallFinset G v r).card : ℝ))
    (hWedge_pos : 0 < ((wedgeBallFinset G v r).card : ℝ))
    (hp1 : 0 < p1) (hp2 : 0 < p2)
    (hdelta1 : 0 ≤ delta1)
    (heps_le : p1 / ((triangleBallFinset G v r).card : ℝ) + delta1 ≤ 1)
    (hgam_lt : p2 / ((wedgeBallFinset G v r).card : ℝ) + delta1 < 1)
    (hmeanTri : μ[estTri] = ((triangleBallFinset G v r).card : ℝ) * (1 + d1Tri))
    (hmeanWedge : μ[estWedge] = ((wedgeBallFinset G v r).card : ℝ) * (1 + d1Wedge))
    (hd1Tri : |d1Tri| ≤ delta1) (hd1Wedge : |d1Wedge| ≤ delta1)
    (hvarTri : variance estTri μ ≤ eta ^ 2 * ((triangleBallFinset G v r).card : ℝ) ^ 2)
    (hvarWedge : variance estWedge μ ≤ eta ^ 2 * ((wedgeBallFinset G v r).card : ℝ) ^ 2) :
    1 - eta ^ 2 *
        (((triangleBallFinset G v r).card : ℝ) ^ 2 / p1 ^ 2 +
          ((wedgeBallFinset G v r).card : ℝ) ^ 2 / p2 ^ 2) ≤
      μ.real {ω | transitivityEstimator (estTri ω) (estWedge ω) ∈
        Set.Ioo
          ((1 - (p1 / ((triangleBallFinset G v r).card : ℝ) + delta1)) /
              (1 + (p2 / ((wedgeBallFinset G v r).card : ℝ) + delta1)) *
            ballTransitivity G v r)
          ((1 + (p1 / ((triangleBallFinset G v r).card : ℝ) + delta1)) /
              (1 - (p2 / ((wedgeBallFinset G v r).card : ℝ) + delta1)) *
            ballTransitivity G v r)} := by
  set D := ((triangleBallFinset G v r).card : ℝ)
  set W := ((wedgeBallFinset G v r).card : ℝ)
  set eps := p1 / D + delta1
  set gam := p2 / W + delta1
  set S := {ω : Ω | estTri ω / D ∈ Set.Ioo (1 - eps) (1 + eps)}
  set T := {ω : Ω | estWedge ω / W ∈ Set.Ioo (1 - gam) (1 + gam)}
  have hS_null : NullMeasurableSet S μ :=
    (nullMeasurableSet_lt aemeasurable_const (hestTri.aemeasurable.div_const D)).inter
      (nullMeasurableSet_lt (hestTri.aemeasurable.div_const D) aemeasurable_const)
  have hT_null : NullMeasurableSet T μ :=
    (nullMeasurableSet_lt aemeasurable_const (hestWedge.aemeasurable.div_const W)).inter
      (nullMeasurableSet_lt (hestWedge.aemeasurable.div_const W) aemeasurable_const)
  have hS_compl : μ.real Sᶜ ≤ eta ^ 2 * D ^ 2 / p1 ^ 2 :=
    chebyshev_rel_error_single_estimator hestTri hTri_pos hp1 hmeanTri hd1Tri hvarTri
  have hT_compl : μ.real Tᶜ ≤ eta ^ 2 * W ^ 2 / p2 ^ 2 :=
    chebyshev_rel_error_single_estimator hestWedge hWedge_pos hp2 hmeanWedge hd1Wedge hvarWedge
  have hinter : 1 - (eta ^ 2 * D ^ 2 / p1 ^ 2 + eta ^ 2 * W ^ 2 / p2 ^ 2) ≤ μ.real (S ∩ T) :=
    measureReal_inter_ge_one_sub_add_compl hS_null hT_null hS_compl hT_compl
  have hgam_nn : 0 ≤ gam := add_nonneg (div_nonneg hp2.le hWedge_pos.le) hdelta1
  have hsub : S ∩ T ⊆ {ω | transitivityEstimator (estTri ω) (estWedge ω) ∈
      Set.Ioo ((1 - eps) / (1 + gam) * ballTransitivity G v r)
        ((1 + eps) / (1 - gam) * ballTransitivity G v r)} := by
    intro ω ⟨h1, h2⟩
    obtain ⟨_, hrat⟩ :=
      ratio_mem_Ioo_of_rel_errors hTri_pos hWedge_pos heps_le hgam_nn hgam_lt h1 h2
    simp only [Set.mem_ofPred_eq, Set.mem_Ioo, transitivityEstimator_def, ballTransitivity_def,
      D, W] at hrat ⊢
    constructor
    · calc (1 - eps) / (1 + gam) * (3 * D / W)
          = 3 * ((1 - eps) / (1 + gam) * (D / W)) := by ring
        _ < 3 * (estTri ω / estWedge ω) := mul_lt_mul_of_pos_left hrat.1 (by norm_num)
        _ = 3 * estTri ω / estWedge ω := by ring
    · calc 3 * estTri ω / estWedge ω
          = 3 * (estTri ω / estWedge ω) := by ring
        _ < 3 * ((1 + eps) / (1 - gam) * (D / W)) := mul_lt_mul_of_pos_left hrat.2 (by norm_num)
        _ = (1 + eps) / (1 - gam) * (3 * D / W) := by ring
  have hmono : μ.real (S ∩ T) ≤ μ.real {ω | transitivityEstimator (estTri ω) (estWedge ω) ∈
      Set.Ioo ((1 - eps) / (1 + gam) * ballTransitivity G v r)
        ((1 + eps) / (1 - gam) * ballTransitivity G v r)} :=
    measureReal_mono hsub (measure_ne_top μ _)
  have hlin : 1 - eta ^ 2 * (D ^ 2 / p1 ^ 2 + W ^ 2 / p2 ^ 2) =
      1 - (eta ^ 2 * D ^ 2 / p1 ^ 2 + eta ^ 2 * W ^ 2 / p2 ^ 2) := by ring
  linarith

/-- **Theorem 9**: Vysochanskij–Petunin error bound for the
unimodal ball transitivity estimator
`\hat{t}(\mathcal{B}_r(v)) = 3\hat{\Delta}_r(v) / \hat{w}_r(v)`. -/
theorem vp_bound_transitivity_estimator {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (v : V) (r : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {estTri estWedge : Ω → ℝ} (hestTri : MemLp estTri 2 μ) (hestWedge : MemLp estWedge 2 μ)
    (huniTri : IsKhintchineUnimodal (μ.map estTri))
    (huniWedge : IsKhintchineUnimodal (μ.map estWedge))
    {eta lam1 lam2 d1Tri d1Wedge delta1 : ℝ}
    (hTri_pos : 0 < ((triangleBallFinset G v r).card : ℝ))
    (hWedge_pos : 0 < ((wedgeBallFinset G v r).card : ℝ))
    (hdelta1 : 0 ≤ delta1)
    (heps_le : lam1 / ((triangleBallFinset G v r).card : ℝ) + delta1 ≤ 1)
    (hgam_lt : lam2 / ((wedgeBallFinset G v r).card : ℝ) + delta1 < 1)
    (hmeanTri : μ[estTri] = ((triangleBallFinset G v r).card : ℝ) * (1 + d1Tri))
    (hmeanWedge : μ[estWedge] = ((wedgeBallFinset G v r).card : ℝ) * (1 + d1Wedge))
    (hd1Tri : |d1Tri| ≤ delta1) (hd1Wedge : |d1Wedge| ≤ delta1)
    (hvarTri : variance estTri μ ≤ eta ^ 2 * ((triangleBallFinset G v r).card : ℝ) ^ 2)
    (hvarWedge : variance estWedge μ ≤ eta ^ 2 * ((wedgeBallFinset G v r).card : ℝ) ^ 2)
    (hlam1 : Real.sqrt (8 / 3 * variance estTri μ) < lam1)
    (hlam2 : Real.sqrt (8 / 3 * variance estWedge μ) < lam2) :
    1 - 4 / 9 * eta ^ 2 *
        (((triangleBallFinset G v r).card : ℝ) ^ 2 / lam1 ^ 2 +
          ((wedgeBallFinset G v r).card : ℝ) ^ 2 / lam2 ^ 2) ≤
      μ.real {ω | transitivityEstimator (estTri ω) (estWedge ω) ∈
        Set.Ioo
          ((1 - (lam1 / ((triangleBallFinset G v r).card : ℝ) + delta1)) /
              (1 + (lam2 / ((wedgeBallFinset G v r).card : ℝ) + delta1)) *
            ballTransitivity G v r)
          ((1 + (lam1 / ((triangleBallFinset G v r).card : ℝ) + delta1)) /
              (1 - (lam2 / ((wedgeBallFinset G v r).card : ℝ) + delta1)) *
            ballTransitivity G v r)} := by
  set D := ((triangleBallFinset G v r).card : ℝ)
  set W := ((wedgeBallFinset G v r).card : ℝ)
  set eps := lam1 / D + delta1
  set gam := lam2 / W + delta1
  have hlam2_pos : 0 < lam2 := (Real.sqrt_nonneg _).trans_lt hlam2
  set S := {ω : Ω | estTri ω / D ∈ Set.Ioo (1 - eps) (1 + eps)}
  set T := {ω : Ω | estWedge ω / W ∈ Set.Ioo (1 - gam) (1 + gam)}
  have hS_null : NullMeasurableSet S μ :=
    (nullMeasurableSet_lt aemeasurable_const (hestTri.aemeasurable.div_const D)).inter
      (nullMeasurableSet_lt (hestTri.aemeasurable.div_const D) aemeasurable_const)
  have hT_null : NullMeasurableSet T μ :=
    (nullMeasurableSet_lt aemeasurable_const (hestWedge.aemeasurable.div_const W)).inter
      (nullMeasurableSet_lt (hestWedge.aemeasurable.div_const W) aemeasurable_const)
  have hS_compl : μ.real Sᶜ ≤ 4 * eta ^ 2 * D ^ 2 / (9 * lam1 ^ 2) :=
    vp_rel_error_single_estimator hestTri huniTri hTri_pos hmeanTri hd1Tri hvarTri hlam1
  have hT_compl : μ.real Tᶜ ≤ 4 * eta ^ 2 * W ^ 2 / (9 * lam2 ^ 2) :=
    vp_rel_error_single_estimator hestWedge huniWedge hWedge_pos hmeanWedge hd1Wedge hvarWedge hlam2
  have hinter : 1 - (4 * eta ^ 2 * D ^ 2 / (9 * lam1 ^ 2) + 4 * eta ^ 2 * W ^ 2 / (9 * lam2 ^ 2)) ≤
      μ.real (S ∩ T) :=
    measureReal_inter_ge_one_sub_add_compl hS_null hT_null hS_compl hT_compl
  have hgam_nn : 0 ≤ gam := add_nonneg (div_nonneg hlam2_pos.le hWedge_pos.le) hdelta1
  have hsub : S ∩ T ⊆ {ω | transitivityEstimator (estTri ω) (estWedge ω) ∈
      Set.Ioo ((1 - eps) / (1 + gam) * ballTransitivity G v r)
        ((1 + eps) / (1 - gam) * ballTransitivity G v r)} := by
    intro ω ⟨h1, h2⟩
    obtain ⟨_, hrat⟩ :=
      ratio_mem_Ioo_of_rel_errors hTri_pos hWedge_pos heps_le hgam_nn hgam_lt h1 h2
    simp only [Set.mem_ofPred_eq, Set.mem_Ioo, transitivityEstimator_def, ballTransitivity_def,
      D, W] at hrat ⊢
    constructor
    · calc (1 - eps) / (1 + gam) * (3 * D / W)
          = 3 * ((1 - eps) / (1 + gam) * (D / W)) := by ring
        _ < 3 * (estTri ω / estWedge ω) := mul_lt_mul_of_pos_left hrat.1 (by norm_num)
        _ = 3 * estTri ω / estWedge ω := by ring
    · calc 3 * estTri ω / estWedge ω
          = 3 * (estTri ω / estWedge ω) := by ring
        _ < 3 * ((1 + eps) / (1 - gam) * (D / W)) := mul_lt_mul_of_pos_left hrat.2 (by norm_num)
        _ = (1 + eps) / (1 - gam) * (3 * D / W) := by ring
  have hmono : μ.real (S ∩ T) ≤ μ.real {ω | transitivityEstimator (estTri ω) (estWedge ω) ∈
      Set.Ioo ((1 - eps) / (1 + gam) * ballTransitivity G v r)
        ((1 + eps) / (1 - gam) * ballTransitivity G v r)} :=
    measureReal_mono hsub (measure_ne_top μ _)
  have hlin : 1 - 4 / 9 * eta ^ 2 * (D ^ 2 / lam1 ^ 2 + W ^ 2 / lam2 ^ 2) =
      1 - (4 * eta ^ 2 * D ^ 2 / (9 * lam1 ^ 2) + 4 * eta ^ 2 * W ^ 2 / (9 * lam2 ^ 2)) := by ring
  linarith

/-- **Repaired Theorem 3**: Chebyshev error bound for the ball
conductance estimator `\hat{\phi}(\mathcal{B}_r(v)) = (2\hat{E} - \hat{E}^-) / \hat{E}^-`,
with the corrected affine-shifted confidence interval `(L(\phi + 1) - 1, U(\phi + 1) - 1)`. -/
theorem chebyshev_bound_conductance_estimator {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (v : V) (r : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {estEdge estDirEdge : Ω → ℝ} (hestEdge : MemLp estEdge 2 μ)
    (hestDirEdge : MemLp estDirEdge 2 μ)
    {eta p1 p2 d1Edge d1DirEdge delta1 : ℝ}
    (hEdge_pos : 0 < ((edgeBallFinset G v r).card : ℝ))
    (hDirEdge_pos : 0 < (outEdgeBallFinset G v r).card)
    (hp1 : 0 < p1) (hp2 : 0 < p2)
    (hdelta1 : 0 ≤ delta1)
    (heps_le : p1 / ((edgeBallFinset G v r).card : ℝ) + delta1 ≤ 1)
    (hgam_lt : p2 / ((outEdgeBallFinset G v r).card : ℝ) + delta1 < 1)
    (hmeanEdge : μ[estEdge] = ((edgeBallFinset G v r).card : ℝ) * (1 + d1Edge))
    (hmeanDirEdge : μ[estDirEdge] = ((outEdgeBallFinset G v r).card : ℝ) * (1 + d1DirEdge))
    (hd1Edge : |d1Edge| ≤ delta1) (hd1DirEdge : |d1DirEdge| ≤ delta1)
    (hvarEdge : variance estEdge μ ≤ eta ^ 2 * ((edgeBallFinset G v r).card : ℝ) ^ 2)
    (hvarDirEdge : variance estDirEdge μ ≤ eta ^ 2 * ((outEdgeBallFinset G v r).card : ℝ) ^ 2) :
    1 - eta ^ 2 *
        (((edgeBallFinset G v r).card : ℝ) ^ 2 / p1 ^ 2 +
          ((outEdgeBallFinset G v r).card : ℝ) ^ 2 / p2 ^ 2) ≤
      μ.real {ω | conductanceEstimator (estEdge ω) (estDirEdge ω) ∈
        Set.Ioo
          ((1 - (p1 / ((edgeBallFinset G v r).card : ℝ) + delta1)) /
              (1 + (p2 / ((outEdgeBallFinset G v r).card : ℝ) + delta1)) *
            (simplifiedConductance G (nodeBallFinset G v r) + 1) - 1)
          ((1 + (p1 / ((edgeBallFinset G v r).card : ℝ) + delta1)) /
              (1 - (p2 / ((outEdgeBallFinset G v r).card : ℝ) + delta1)) *
            (simplifiedConductance G (nodeBallFinset G v r) + 1) - 1)} := by
  set E := ((edgeBallFinset G v r).card : ℝ)
  set D := ((outEdgeBallFinset G v r).card : ℝ)
  have hD_pos : 0 < D := Nat.cast_pos.mpr hDirEdge_pos
  set eps := p1 / E + delta1
  set gam := p2 / D + delta1
  set S := {ω : Ω | estEdge ω / E ∈ Set.Ioo (1 - eps) (1 + eps)}
  set T := {ω : Ω | estDirEdge ω / D ∈ Set.Ioo (1 - gam) (1 + gam)}
  have hS_null : NullMeasurableSet S μ :=
    (nullMeasurableSet_lt aemeasurable_const (hestEdge.aemeasurable.div_const E)).inter
      (nullMeasurableSet_lt (hestEdge.aemeasurable.div_const E) aemeasurable_const)
  have hT_null : NullMeasurableSet T μ :=
    (nullMeasurableSet_lt aemeasurable_const (hestDirEdge.aemeasurable.div_const D)).inter
      (nullMeasurableSet_lt (hestDirEdge.aemeasurable.div_const D) aemeasurable_const)
  have hS_compl : μ.real Sᶜ ≤ eta ^ 2 * E ^ 2 / p1 ^ 2 :=
    chebyshev_rel_error_single_estimator hestEdge hEdge_pos hp1 hmeanEdge hd1Edge hvarEdge
  have hT_compl : μ.real Tᶜ ≤ eta ^ 2 * D ^ 2 / p2 ^ 2 :=
    chebyshev_rel_error_single_estimator hestDirEdge hD_pos hp2 hmeanDirEdge hd1DirEdge hvarDirEdge
  have hinter : 1 - (eta ^ 2 * E ^ 2 / p1 ^ 2 + eta ^ 2 * D ^ 2 / p2 ^ 2) ≤ μ.real (S ∩ T) :=
    measureReal_inter_ge_one_sub_add_compl hS_null hT_null hS_compl hT_compl
  have hgam_nn : 0 ≤ gam := add_nonneg (div_nonneg hp2.le hD_pos.le) hdelta1
  have hphi_eq : simplifiedConductance G (nodeBallFinset G v r) = 2 * (E / D) - 1 :=
    simplifiedConductance_nodeBall_eq G hDirEdge_pos
  have hsub : S ∩ T ⊆ {ω | conductanceEstimator (estEdge ω) (estDirEdge ω) ∈
      Set.Ioo
        ((1 - eps) / (1 + gam) * (simplifiedConductance G (nodeBallFinset G v r) + 1) - 1)
        ((1 + eps) / (1 - gam) * (simplifiedConductance G (nodeBallFinset G v r) + 1) - 1)} := by
    intro ω ⟨h1, h2⟩
    rw [hphi_eq]
    exact affine_ratio_mem_Ioo_of_rel_errors hEdge_pos hD_pos heps_le hgam_nn hgam_lt h1 h2
  have hmono : μ.real (S ∩ T) ≤ μ.real {ω | conductanceEstimator (estEdge ω) (estDirEdge ω) ∈
      Set.Ioo
        ((1 - eps) / (1 + gam) * (simplifiedConductance G (nodeBallFinset G v r) + 1) - 1)
        ((1 + eps) / (1 - gam) * (simplifiedConductance G (nodeBallFinset G v r) + 1) - 1)} :=
    measureReal_mono hsub (measure_ne_top μ _)
  have hlin : 1 - eta ^ 2 * (E ^ 2 / p1 ^ 2 + D ^ 2 / p2 ^ 2) =
      1 - (eta ^ 2 * E ^ 2 / p1 ^ 2 + eta ^ 2 * D ^ 2 / p2 ^ 2) := by ring
  linarith

/-- **Repaired Theorem 5**: Vysochanskij–Petunin error bound for the
unimodal ball conductance estimator `\hat{\phi}(\mathcal{B}_r(v))`, with the corrected
affine-shifted confidence interval `(L(\phi + 1) - 1, U(\phi + 1) - 1)`. -/
theorem vp_bound_conductance_estimator {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (v : V) (r : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {estEdge estDirEdge : Ω → ℝ} (hestEdge : MemLp estEdge 2 μ)
    (hestDirEdge : MemLp estDirEdge 2 μ)
    (huniEdge : IsKhintchineUnimodal (μ.map estEdge))
    (huniDirEdge : IsKhintchineUnimodal (μ.map estDirEdge))
    {eta lam1 lam2 d1Edge d1DirEdge delta1 : ℝ}
    (hEdge_pos : 0 < ((edgeBallFinset G v r).card : ℝ))
    (hDirEdge_pos : 0 < (outEdgeBallFinset G v r).card)
    (hdelta1 : 0 ≤ delta1)
    (heps_le : lam1 / ((edgeBallFinset G v r).card : ℝ) + delta1 ≤ 1)
    (hgam_lt : lam2 / ((outEdgeBallFinset G v r).card : ℝ) + delta1 < 1)
    (hmeanEdge : μ[estEdge] = ((edgeBallFinset G v r).card : ℝ) * (1 + d1Edge))
    (hmeanDirEdge : μ[estDirEdge] = ((outEdgeBallFinset G v r).card : ℝ) * (1 + d1DirEdge))
    (hd1Edge : |d1Edge| ≤ delta1) (hd1DirEdge : |d1DirEdge| ≤ delta1)
    (hvarEdge : variance estEdge μ ≤ eta ^ 2 * ((edgeBallFinset G v r).card : ℝ) ^ 2)
    (hvarDirEdge : variance estDirEdge μ ≤ eta ^ 2 * ((outEdgeBallFinset G v r).card : ℝ) ^ 2)
    (hlam1 : Real.sqrt (8 / 3 * variance estEdge μ) < lam1)
    (hlam2 : Real.sqrt (8 / 3 * variance estDirEdge μ) < lam2) :
    1 - 4 / 9 * eta ^ 2 *
        (((edgeBallFinset G v r).card : ℝ) ^ 2 / lam1 ^ 2 +
          ((outEdgeBallFinset G v r).card : ℝ) ^ 2 / lam2 ^ 2) ≤
      μ.real {ω | conductanceEstimator (estEdge ω) (estDirEdge ω) ∈
        Set.Ioo
          ((1 - (lam1 / ((edgeBallFinset G v r).card : ℝ) + delta1)) /
              (1 + (lam2 / ((outEdgeBallFinset G v r).card : ℝ) + delta1)) *
            (simplifiedConductance G (nodeBallFinset G v r) + 1) - 1)
          ((1 + (lam1 / ((edgeBallFinset G v r).card : ℝ) + delta1)) /
              (1 - (lam2 / ((outEdgeBallFinset G v r).card : ℝ) + delta1)) *
            (simplifiedConductance G (nodeBallFinset G v r) + 1) - 1)} := by
  set E := ((edgeBallFinset G v r).card : ℝ)
  set D := ((outEdgeBallFinset G v r).card : ℝ)
  have hD_pos : 0 < D := Nat.cast_pos.mpr hDirEdge_pos
  have hlam2_pos : 0 < lam2 := (Real.sqrt_nonneg _).trans_lt hlam2
  set eps := lam1 / E + delta1
  set gam := lam2 / D + delta1
  set S := {ω : Ω | estEdge ω / E ∈ Set.Ioo (1 - eps) (1 + eps)}
  set T := {ω : Ω | estDirEdge ω / D ∈ Set.Ioo (1 - gam) (1 + gam)}
  have hS_null : NullMeasurableSet S μ :=
    (nullMeasurableSet_lt aemeasurable_const (hestEdge.aemeasurable.div_const E)).inter
      (nullMeasurableSet_lt (hestEdge.aemeasurable.div_const E) aemeasurable_const)
  have hT_null : NullMeasurableSet T μ :=
    (nullMeasurableSet_lt aemeasurable_const (hestDirEdge.aemeasurable.div_const D)).inter
      (nullMeasurableSet_lt (hestDirEdge.aemeasurable.div_const D) aemeasurable_const)
  have hS_compl : μ.real Sᶜ ≤ 4 * eta ^ 2 * E ^ 2 / (9 * lam1 ^ 2) :=
    vp_rel_error_single_estimator hestEdge huniEdge hEdge_pos hmeanEdge hd1Edge hvarEdge hlam1
  have hT_compl : μ.real Tᶜ ≤ 4 * eta ^ 2 * D ^ 2 / (9 * lam2 ^ 2) :=
    vp_rel_error_single_estimator hestDirEdge huniDirEdge hD_pos
      hmeanDirEdge hd1DirEdge hvarDirEdge hlam2
  have hinter : 1 - (4 * eta ^ 2 * E ^ 2 / (9 * lam1 ^ 2) + 4 * eta ^ 2 * D ^ 2 / (9 * lam2 ^ 2)) ≤
      μ.real (S ∩ T) :=
    measureReal_inter_ge_one_sub_add_compl hS_null hT_null hS_compl hT_compl
  have hgam_nn : 0 ≤ gam := add_nonneg (div_nonneg hlam2_pos.le hD_pos.le) hdelta1
  have hphi_eq : simplifiedConductance G (nodeBallFinset G v r) = 2 * (E / D) - 1 :=
    simplifiedConductance_nodeBall_eq G hDirEdge_pos
  have hsub : S ∩ T ⊆ {ω | conductanceEstimator (estEdge ω) (estDirEdge ω) ∈
      Set.Ioo
        ((1 - eps) / (1 + gam) * (simplifiedConductance G (nodeBallFinset G v r) + 1) - 1)
        ((1 + eps) / (1 - gam) * (simplifiedConductance G (nodeBallFinset G v r) + 1) - 1)} := by
    intro ω ⟨h1, h2⟩
    rw [hphi_eq]
    exact affine_ratio_mem_Ioo_of_rel_errors hEdge_pos hD_pos heps_le hgam_nn hgam_lt h1 h2
  have hmono : μ.real (S ∩ T) ≤ μ.real {ω | conductanceEstimator (estEdge ω) (estDirEdge ω) ∈
      Set.Ioo
        ((1 - eps) / (1 + gam) * (simplifiedConductance G (nodeBallFinset G v r) + 1) - 1)
        ((1 + eps) / (1 - gam) * (simplifiedConductance G (nodeBallFinset G v r) + 1) - 1)} :=
    measureReal_mono hsub (measure_ne_top μ _)
  have hlin : 1 - 4 / 9 * eta ^ 2 * (E ^ 2 / lam1 ^ 2 + D ^ 2 / lam2 ^ 2) =
      1 - (4 * eta ^ 2 * E ^ 2 / (9 * lam1 ^ 2) + 4 * eta ^ 2 * D ^ 2 / (9 * lam2 ^ 2)) := by ring
  linarith

/-- Comparison between the repaired interval `(L(\phi + 1) - 1, U(\phi + 1) - 1)` and the
paper's unshifted interval `(L\phi, U\phi)` when `L < 1 < U`: the lower endpoint shifts strictly
downward (`L(\phi + 1) - 1 < L\phi`) while the upper endpoint shifts strictly upward
(`U\phi < U(\phi + 1) - 1`). -/
theorem repaired_conductance_interval_endpoints {L U phi : ℝ} (hL : L < 1) (hU : 1 < U) :
    L * (phi + 1) - 1 < L * phi ∧ U * phi < U * (phi + 1) - 1 :=
  ⟨by linarith, by linarith⟩

private def path3Graph : SimpleGraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
  symm := ⟨fun _ _ h ↦ by rcases h with h | h | h | h <;> simp [h]⟩
  loopless := ⟨fun i h ↦ by fin_cases i <;> simp at h⟩

private instance : DecidableRel path3Graph.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

/-- **Counterexample to the unshifted conductance interval at `article.tex:834`**: on the 3-vertex
path graph `P_3` (`0 - 1 - 2`) with ball `S = \mathcal{B}_1(0) = \{0, 1\}`, we have
`|\mathcal{E}_1(0)| = 2`, `|\mathcal{E}_1^-(0)| = 3`, and `\phi_{\mathrm{simp}}(\mathcal{B}_1(0))
= 1/3`. For `\epsilon = \gamma = 1/10` (`L = 9/11`, `U = 11/9`) and realized estimates
`\hat{E} = 37/20`, `\hat{E}^- = 3`, both relative-error events `\hat{E}/E \in (1 - \epsilon,
1 + \epsilon)` and `\hat{E}^- / E^- \in (1 - \gamma, 1 + \gamma)` hold
(`37/40 \in (9/10, 11/10)`), yet `\hat{\phi} = 7/30 \notin (L\phi, U\phi) = (3/11, 11/27)`
while `\hat{\phi} \in (L(\phi + 1) - 1, U(\phi + 1) - 1) = (1/11, 17/27)` holds. -/
theorem erratum_line834_conductance_interval_counterexample :
    ∃ (G : SimpleGraph (Fin 3)) (_ : DecidableRel G.Adj) (v : Fin 3) (r : ℕ)
      (estE estD eps gam : ℝ),
      0 < eps ∧ 0 < gam ∧ gam < 1 ∧
      estE / ((edgeBallFinset G v r).card : ℝ) ∈ Set.Ioo (1 - eps) (1 + eps) ∧
      estD / ((outEdgeBallFinset G v r).card : ℝ) ∈ Set.Ioo (1 - gam) (1 + gam) ∧
      conductanceEstimator estE estD ∉
        Set.Ioo
          ((1 - eps) / (1 + gam) * simplifiedConductance G (nodeBallFinset G v r))
          ((1 + eps) / (1 - gam) * simplifiedConductance G (nodeBallFinset G v r)) ∧
      conductanceEstimator estE estD ∈
        Set.Ioo
          ((1 - eps) / (1 + gam) * (simplifiedConductance G (nodeBallFinset G v r) + 1) - 1)
          ((1 + eps) / (1 - gam) * (simplifiedConductance G (nodeBallFinset G v r) + 1) - 1) := by
  have hB : nodeBallFinset path3Graph 0 1 = {0, 1} := by
    rw [← hyperBallIter_singleton_eq_nodeBallFinset]; decide
  have hE : (edgeBallFinset path3Graph 0 1).card = 2 := by
    rw [edgeBallFinset_def, hB]; decide
  have hD : (outEdgeBallFinset path3Graph 0 1).card = 3 := by
    rw [card_outEdgeBallFinset_eq_vertexVolume, hB, vertexVolume_def]; decide
  have hne : 0 < (outEdgeBallFinset path3Graph 0 1).card := by omega
  have hphi : simplifiedConductance path3Graph (nodeBallFinset path3Graph 0 1) = 1 / 3 := by
    rw [simplifiedConductance_nodeBall_eq path3Graph hne, hE, hD]; norm_num
  refine ⟨path3Graph, inferInstance, 0, 1, 37 / 20, 3, 1 / 10, 1 / 10,
    by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · simp only [hE, Set.mem_Ioo]; constructor <;> norm_num
  · simp only [hD, Set.mem_Ioo]; constructor <;> norm_num
  · simp only [hphi, conductanceEstimator_def, Set.mem_Ioo]; norm_num
  · simp only [hphi, conductanceEstimator_def, Set.mem_Ioo]; constructor <;> norm_num

end RatioAndConductanceBounds

end Papers.arxiv_2101_04610
