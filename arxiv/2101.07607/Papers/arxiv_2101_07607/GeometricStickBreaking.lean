module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pierpaolo De Blasi, Ramsés H. Mena, Igor Prünster, "Asymptotic behavior of the number of distinct
values in a sample from the geometric stick-breaking process", arXiv:2101.07607 (2021-01-19),
https://arxiv.org/abs/2101.07607. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2101_07607.KernelFunction
public import Papers.arxiv_2101_07607.TwoTermExpansion

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Geometric Stick-Breaking Process and Prior-Dependent Logarithmic Growth

This module formalizes Section 3 (`\label{sec:3}`) of De Blasi, Mena, and Prünster
(`arXiv:2101.07607v1`), analyzing the expected number of distinct values $\mathrm{E}(K_n)$ in a
sample from the geometric stick-breaking process with frequencies $w_j = p(1 - p)^j$ ($j \ge 0$,
corresponding to $j + 1$ in 1-indexed notation) and success probability $p \in (0, 1)$:

1. **Geometric stick-breaking frequencies and conditional tail** (`gsbWeight`,
   `tailCountFixed_gsbWeight_of_le`, `tailCountFixed_gsbWeight_of_lt`).
2. **Fixed-$p$ analysis, erratum disproofs, and sharp repairs** (Section 3, Example 1):
   disproving de Haan variation of $\vec\nu(\cdot, 1/2)$ with $\ell(x) = 1$
   (`not_isDeHaanAtZero_tailCountFixed_gsbWeight_one`) and convergence of the unaveraged floor
   remainder (`not_tendsto_expectedDistinctFixed_gsbWeight_sub_floor`), while proving de Haan
   variation of the continuous tail `gsbContTail`, trivial de Haan variation of
   $\vec\nu(\cdot, p)$ with auxiliary function $-\log x$, and the sharp $O(1)$ bound for
   $\mathrm{E}(K_n \mid p)$ (`isBigO_expectedDistinctFixed_gsbWeight_sub`).
3. **Random prior $\pi(p)$ on $(0, 1)$ and kernel integral representation** (`priorMeasure`,
   `gsbSurrogate`, sandwich bounds `gsbSurrogate_le_meanTailCount` and
   `meanTailCount_le_gsbSurrogate_add_one`, and Equation `\label{eq:m(x)}`
   `gsbSurrogate_eq_integral_gsbKernel`).
4. **Uniform prior on $(0, 1)$** (Proposition 1 `\label{prop:pier}` and Remark 1):
   `isBigO_meanTailCount_uniform_sub`, `isDeHaanAtZero_meanTailCount_uniform`,
   `proposition_uniform_prior`, and `isEquivalent_meanTailCount_uniform`.
5. **Gamma-transformed priors $p = e^{-X}$ with $X \sim \mathrm{ga}(m + 1, 1)$**
   (Example 2 `\label{example:1}`, Theorem 2 `\label{th:pier2}`, and Remark 2):
   `gammaExpPrior`, `integral_gammaExpPrior_Ioo`, `integral_mul_gammaExpPrior_one_Ioo`,
   `isBigO_meanTailCount_gammaExpPrior_sub`, `isDeHaanAtZero_meanTailCount_gammaExpPrior`,
   `theorem_gamma_prior`, `example_gamma_two_prior`, `gammaExpPriorReal`,
   `isEquivalent_meanTailCount_gammaExpPriorReal`, and `remark_gamma_prior_real`.

## Main declarations

- `Papers.«arxiv-2101.07607».gsbWeight`, `Papers.«arxiv-2101.07607».hasSum_gsbWeight`,
  `Papers.«arxiv-2101.07607».tailCountFixed_gsbWeight_of_le`,
  `Papers.«arxiv-2101.07607».tailCountFixed_gsbWeight_of_lt`: geometric stick-breaking weights and
  exact conditional counting tail.
- `Papers.«arxiv-2101.07607».not_isDeHaanAtZero_tailCountFixed_gsbWeight_one`,
  `Papers.«arxiv-2101.07607».not_tendsto_expectedDistinctFixed_gsbWeight_sub_floor`,
  `Papers.«arxiv-2101.07607».isDeHaanAtZero_gsbContTail`,
  `Papers.«arxiv-2101.07607».isDeHaanAtZero_tailCountFixed_gsbWeight_log`,
  `Papers.«arxiv-2101.07607».isBigO_expectedDistinctFixed_gsbWeight_sub`: Section 3 Example 1
  disproofs and sharp repairs.
- `Papers.«arxiv-2101.07607».priorMeasure`, `Papers.«arxiv-2101.07607».gsbSurrogate`,
  `Papers.«arxiv-2101.07607».gsbSurrogate_eq_integral_gsbKernel`: prior measure on $(0, 1)$ and
  kernel integral representation of $m(x)$.
- `Papers.«arxiv-2101.07607».isBigO_meanTailCount_uniform_sub`,
  `Papers.«arxiv-2101.07607».isDeHaanAtZero_meanTailCount_uniform`,
  `Papers.«arxiv-2101.07607».proposition_uniform_prior`: Section 3 Proposition 1.
- `Papers.«arxiv-2101.07607».gammaExpPrior`, `Papers.«arxiv-2101.07607».theorem_gamma_prior`,
  `Papers.«arxiv-2101.07607».example_gamma_two_prior`,
  `Papers.«arxiv-2101.07607».gammaExpPriorReal`,
  `Papers.«arxiv-2101.07607».remark_gamma_prior_real`: Section 3 Example 2, Theorem 2, and
  Remark 2.

## Source correspondence

* `knasymptotics-210119.tex` (`arXiv:2101.07607v1`):
  - Equations `\label{eq:geom}` and `\label{eq:vecnu}` (Section 3, lines 288–302):
    `gsbWeight`, `gsbWeight_def`, `gsbWeight_zero`, `gsbWeight_succ`, `gsbWeight_nonneg`,
    `gsbWeight_pos`, `gsbWeight_le_self`, `gsbWeight_strictAnti`, `hasSum_gsbWeight`,
    `tailCountFixed_gsbWeight_of_le`, `tailCountFixed_gsbWeight_of_lt`.
  - Example 1 (Section 3, lines 306–317):
    `not_isDeHaanAtZero_tailCountFixed_gsbWeight_one`,
    `not_tendsto_expectedDistinctFixed_gsbWeight_sub_floor`, `gsbContTail`, `gsbContTail_def`,
    `isDeHaanAtZero_gsbContTail`, `isDeHaanAtZero_tailCountFixed_gsbWeight_log`,
    `isBigO_expectedDistinctFixed_gsbWeight_sub`.
  - Random prior and Equation `\label{eq:m(x)}` (Section 3, lines 318–343):
    `priorMeasure`, `priorMeasure_def`, `isProbabilityMeasure_priorMeasure`,
    `meanTailCount_priorMeasure_eq_integral`, `gsbSurrogate`, `gsbSurrogate_def`,
    `gsbSurrogate_le_meanTailCount`, `meanTailCount_le_gsbSurrogate_add_one`,
    `gsbSurrogate_eq_integral_gsbKernel`.
  - Proposition 1 (`\label{prop:pier}`) and Remark 1 (Section 3, lines 360–422):
    `isProbabilityMeasure_priorMeasure_uniform`, `gsbSurrogate_uniform_eq`,
    `isBigO_meanTailCount_uniform_sub`, `isDeHaanAtZero_meanTailCount_uniform`,
    `proposition_uniform_prior`, `isLittleO_expectedDistinct_uniform`,
    `isEquivalent_meanTailCount_uniform`.
  - Example 2 (`\label{example:1}`), Theorem 2 (`\label{th:pier2}`), and Remark 2
    (Section 3, lines 431–644):
    `gammaExpPrior`, `gammaExpPrior_def`, `gammaExpPrior_zero`, `gammaExpPrior_one`,
    `integral_gammaExpPrior_Ioo`, `isProbabilityMeasure_priorMeasure_gammaExpPrior`,
    `integral_mul_gammaExpPrior_one_Ioo`, `gsbSurrogate_gammaExpPrior_eq`,
    `isBigO_meanTailCount_gammaExpPrior_sub`, `isDeHaanAtZero_meanTailCount_gammaExpPrior`,
    `theorem_gamma_prior`, `isLittleO_expectedDistinct_gammaExpPrior`, `example_gamma_two_prior`,
    `gammaExpPriorReal`, `gammaExpPriorReal_def`, `integral_gammaExpPriorReal_Ioo`,
    `isProbabilityMeasure_priorMeasure_gammaExpPriorReal`,
    `isEquivalent_meanTailCount_gammaExpPriorReal`, `remark_gamma_prior_real`.

## Formalization notes

- Section 3, Example 1 (lines 308–315): The paper states that for fixed $p \in (0, 1)$,
  $\vec\nu(x, p) = \lfloor \log(x / p) / \log(1 - p) + 1 \rfloor \mathbf{1}_{\{p \ge x\}}$
  belongs to de Haan's class at $0^+$ with auxiliary function $\ell(x) = 1$ and index
  $c = 1 / \log(1 - p)$, and deduces $\mathrm{E}(K_n) = \lfloor \log(n p) / |\log(1 - p)| + 1
  \rfloor + \gamma / |\log(1 - p)| + o(1)$. Because of the floor discontinuities, neither
  statement holds: for $p = 1 / 2$, $(\vec\nu(3 x, 1 / 2) - \vec\nu(x, 1 / 2)) / 1$ oscillates
  between $-2$ and $-1$ as $x \to 0^+$ (`not_isDeHaanAtZero_tailCountFixed_gsbWeight_one`), and
  $\mathrm{E}(K_n) - \lfloor \log(n / 2) / \log 2 + 1 \rfloor - \gamma / \log 2$ jumps by $1$
  whenever $n$ crosses a power of $2$
  (`not_tendsto_expectedDistinctFixed_gsbWeight_sub_floor`). The continuous unfloored tail
  `gsbContTail` belongs to de Haan's class with $\ell(x) = 1$ and $c = 1 / \log(1 - p)$
  (`isDeHaanAtZero_gsbContTail`), while $\vec\nu(\cdot, p)$ belongs to de Haan's class with
  auxiliary function $-\log x$ and index $c = 0$
  (`isDeHaanAtZero_tailCountFixed_gsbWeight_log`), yielding
  $\mathrm{E}(K_n) = \log(n p) / |\log(1 - p)| + \gamma / |\log(1 - p)| + O(1)$
  (`isBigO_expectedDistinctFixed_gsbWeight_sub`).
-/

public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology ENNReal

namespace Papers.arxiv_2101_07607

/-! ### 1. Geometric Stick-Breaking Frequencies and Conditional Counting Tail -/

/-- Geometric stick-breaking frequencies $w_j(p) = p(1 - p)^j$ ($j \in \mathbb{N}$, corresponding
to $j + 1$ in 1-based indexing) for success probability $p \in \mathbb{R}$. -/
@[expose] noncomputable def gsbWeight (p : ℝ) (j : ℕ) : ℝ := p * (1 - p) ^ j

/-- Definitional unfolding of `gsbWeight`. -/
lemma gsbWeight_def (p : ℝ) (j : ℕ) : gsbWeight p j = p * (1 - p) ^ j := rfl

/-- Initial geometric stick-breaking frequency $w_0(p) = p$. -/
@[simp, grind =]
lemma gsbWeight_zero (p : ℝ) : gsbWeight p 0 = p := by simp [gsbWeight_def]

/-- Multiplicative recurrence $w_{j+1}(p) = w_j(p)(1 - p)$ for geometric stick-breaking weights. -/
@[simp, grind =]
lemma gsbWeight_succ (p : ℝ) (j : ℕ) : gsbWeight p (j + 1) = gsbWeight p j * (1 - p) := by
  simp [gsbWeight_def, pow_succ, mul_assoc]

/-- Nonnegativity of `gsbWeight p j` for $p \in [0, 1]$. -/
lemma gsbWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (j : ℕ) : 0 ≤ gsbWeight p j :=
  mul_nonneg hp0 (pow_nonneg (sub_nonneg.mpr hp1) j)

/-- Strict positivity of `gsbWeight p j` for $p \in (0, 1)$. -/
lemma gsbWeight_pos {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (j : ℕ) : 0 < gsbWeight p j :=
  mul_pos hp.1 (pow_pos (sub_pos.mpr hp.2) j)

/-- Upper bound $w_j(p) \le p$ for $p \in [0, 1]$. -/
lemma gsbWeight_le_self {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (j : ℕ) : gsbWeight p j ≤ p := by
  rw [gsbWeight_def]
  exact mul_le_of_le_one_right hp0 (pow_le_one₀ (sub_nonneg.mpr hp1) (by linarith))

/-- Strict antitonicity of $j \mapsto w_j(p)$ for $p \in (0, 1)$. -/
lemma gsbWeight_strictAnti {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) : StrictAnti (gsbWeight p) := by
  refine strictAnti_nat_of_succ_lt fun j ↦ ?_
  rw [gsbWeight_succ]; exact mul_lt_of_lt_one_right (gsbWeight_pos hp j) (sub_lt_self 1 hp.1)

/-- For $p \in (0, 1)$, the geometric stick-breaking frequencies sum to $1$. -/
theorem hasSum_gsbWeight {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) : HasSum (gsbWeight p) 1 := by
  have hgeom :=
    (hasSum_geometric_of_lt_one (sub_nonneg.mpr hp.2.le) (sub_lt_self 1 hp.1)).mul_left p
  have hsum_eq : p * (1 - (1 - p))⁻¹ = 1 := by rw [sub_sub_cancel, mul_inv_cancel₀ hp.1.ne']
  rwa [hsum_eq] at hgeom

/-- Exact conditional counting tail `\label{eq:vecnu}` for $0 < x \le p < 1$:
$\vec\nu(x, p) = \lfloor \log(x / p) / \log(1 - p) + 1 \rfloor$. -/
theorem tailCountFixed_gsbWeight_of_le {x p : ℝ} (hx : 0 < x) (hp : p ∈ Ioo (0 : ℝ) 1)
    (hxp : x ≤ p) :
    tailCountFixed (gsbWeight p) x = (⌊Real.log (x / p) / Real.log (1 - p) + 1⌋₊ : ℝ) := by
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp.2
  have hlog1p_neg : Real.log (1 - p) < 0 := Real.log_neg h1p_pos (sub_lt_self 1 hp.1)
  have hxp_pos : 0 < x / p := div_pos hx hp.1
  have hu_nn : 0 ≤ Real.log (x / p) / Real.log (1 - p) :=
    div_nonneg_of_nonpos (Real.log_nonpos hxp_pos.le ((div_le_one hp.1).mpr hxp)) hlog1p_neg.le
  set N : ℕ := ⌊Real.log (x / p) / Real.log (1 - p)⌋₊
  have hset : {j : ℕ | x ≤ gsbWeight p j} = (Finset.range (N + 1) : Set ℕ) := by
    ext j
    simp only [mem_ofPred_eq, gsbWeight_def, Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff, N,
      Nat.le_floor_iff hu_nn]
    rw [← div_le_iff₀' hp.1, ← Real.log_le_log_iff hxp_pos (pow_pos h1p_pos j), Real.log_pow,
      le_div_iff_of_neg hlog1p_neg]
  rw [tailCountFixed_def, hset, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_range,
    ← Nat.floor_add_one hu_nn]

/-- For $p < x$, no geometric stick-breaking weight $w_j(p) \le p$ exceeds $x$, so
$\vec\nu(x, p) = 0$. -/
theorem tailCountFixed_gsbWeight_of_lt {x p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hpx : p < x) :
    tailCountFixed (gsbWeight p) x = 0 := by
  have hset : {j : ℕ | x ≤ gsbWeight p j} = ∅ := by
    ext j; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
    exact (gsbWeight_le_self hp.1.le hp.2.le j).trans_lt hpx
  rw [tailCountFixed_def, hset, Nat.card_eq_fintype_card, Fintype.card_of_isEmpty, Nat.cast_zero]

/-! ### 2. Section 3 Example 1: Erratum Disproofs and Sharp Repairs -/

private lemma gsbWeight_half_eq (j : ℕ) : gsbWeight (1 / 2) j = ((1 / 2 : ℝ)) ^ (j + 1) := by
  rw [gsbWeight_def]; norm_num [pow_succ']

private lemma tailCountFixed_gsbWeight_half_of_bounds {x : ℝ} {N : ℕ}
    (hlo : ((1 / 2 : ℝ)) ^ (N + 1) < x) (hhi : x ≤ ((1 / 2 : ℝ)) ^ N) :
    tailCountFixed (gsbWeight (1 / 2)) x = (N : ℝ) := by
  have hset : {j : ℕ | x ≤ gsbWeight (1 / 2) j} = (Finset.range N : Set ℕ) := by
    ext j; simp only [mem_ofPred_eq, gsbWeight_half_eq, Finset.mem_coe, Finset.mem_range]
    refine ⟨fun hj ↦ ?_, fun hj ↦ hhi.trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))⟩
    by_contra hge
    have hpow : ((1 / 2 : ℝ)) ^ (j + 1) ≤ ((1 / 2 : ℝ)) ^ (N + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith
  rw [tailCountFixed_def, hset, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_range]

private lemma tendsto_one_div_natCast_nhdsGT_zero :
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ))) atTop (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · exact (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr
      fun n ↦ (one_div (n : ℝ)).symm
  · filter_upwards [eventually_ge_atTop 1] with n hn; exact one_div_pos.mpr (Nat.cast_pos.mpr hn)

private lemma tendsto_log_one_div_nhdsGT_zero :
    Tendsto (fun x : ℝ ↦ Real.log (1 / x)) (𝓝[>] (0 : ℝ)) atTop := by
  refine (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [Function.comp_apply, Real.log_div one_ne_zero hx.ne', Real.log_one, zero_sub]

/-- **Section 3 Example 1 Erratum Disproof 1**: For $p = 1 / 2$, the counting tail
$\vec\nu(x, 1 / 2)$ does NOT belong to de Haan's class at $0^+$ with auxiliary function
$\ell(x) = 1$: along $\lambda = 3$, $\vec\nu(3 x, 1 / 2) - \vec\nu(x, 1 / 2)$ equals $-2$ along
$x_k = (1 / 2)^{k + 2}$ and $-1$ along $y_k = \frac{5}{8} (1 / 2)^{k + 1}$. -/
theorem not_isDeHaanAtZero_tailCountFixed_gsbWeight_one :
    ¬ ∃ c : ℝ, IsDeHaanAtZero (tailCountFixed (gsbWeight (1 / 2))) (fun _ ↦ 1) c := by
  rintro ⟨c, hc⟩
  have hlim3 := hc.tendsto_sub_div (by norm_num : (0 : ℝ) < 3)
  let x : ℕ → ℝ := fun k ↦ ((1 / 2 : ℝ)) ^ (k + 2)
  let y : ℕ → ℝ := fun k ↦ (5 / 8 : ℝ) * ((1 / 2 : ℝ)) ^ (k + 1)
  have hx_tendsto : Tendsto x atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 2), Eventually.of_forall fun k ↦ pow_pos (by norm_num) _⟩
  have hy_tendsto : Tendsto y atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,
      Eventually.of_forall fun k ↦ mul_pos (by norm_num) (pow_pos (by norm_num) _)⟩
    have h0 := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).comp (tendsto_add_atTop_nat 1)).const_mul (5 / 8 : ℝ)
    rwa [mul_zero] at h0
  have hval_x : ∀ k : ℕ,
      (tailCountFixed (gsbWeight (1 / 2)) (3 * x k) - tailCountFixed (gsbWeight (1 / 2)) (x k)) /
        (1 : ℝ) = -2 := by
    intro k
    have hpos : (0 : ℝ) < ((1 / 2 : ℝ)) ^ (k + 2) := pow_pos (by norm_num) _
    have h1 : tailCountFixed (gsbWeight (1 / 2)) (x k) = ((k + 2 : ℕ) : ℝ) :=
      tailCountFixed_gsbWeight_half_of_bounds
        (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)) le_rfl
    have h2 : tailCountFixed (gsbWeight (1 / 2)) (3 * x k) = (k : ℝ) := by
      have heq1 : ((1 / 2 : ℝ)) ^ (k + 1) = 2 * ((1 / 2 : ℝ)) ^ (k + 2) := by rw [pow_succ']; ring
      have heq2 : ((1 / 2 : ℝ)) ^ k = 4 * ((1 / 2 : ℝ)) ^ (k + 2) := by
        rw [show k + 2 = (k + 1) + 1 by omega, pow_succ', pow_succ']; ring
      exact tailCountFixed_gsbWeight_half_of_bounds
        (by dsimp [x]; linarith) (by dsimp [x]; linarith)
    rw [h1, h2, div_one]; push_cast; ring
  have hval_y : ∀ k : ℕ,
      (tailCountFixed (gsbWeight (1 / 2)) (3 * y k) - tailCountFixed (gsbWeight (1 / 2)) (y k)) /
        (1 : ℝ) = -1 := by
    intro k
    have hpos : (0 : ℝ) < ((1 / 2 : ℝ)) ^ (k + 1) := pow_pos (by norm_num) _
    have h1 : tailCountFixed (gsbWeight (1 / 2)) (y k) = ((k + 1 : ℕ) : ℝ) := by
      have heq : ((1 / 2 : ℝ)) ^ ((k + 1) + 1) = (1 / 2 : ℝ) * ((1 / 2 : ℝ)) ^ (k + 1) := by
        rw [pow_succ']
      exact tailCountFixed_gsbWeight_half_of_bounds
        (by dsimp [y]; linarith) (by dsimp [y]; linarith)
    have h2 : tailCountFixed (gsbWeight (1 / 2)) (3 * y k) = (k : ℝ) := by
      have heq : ((1 / 2 : ℝ)) ^ k = 2 * ((1 / 2 : ℝ)) ^ (k + 1) := by rw [pow_succ']; ring
      exact tailCountFixed_gsbWeight_half_of_bounds
        (by dsimp [y]; linarith) (by dsimp [y]; linarith)
    rw [h1, h2, div_one]; push_cast; ring
  have hlim_x : Tendsto (fun _ : ℕ ↦ (-2 : ℝ)) atTop (𝓝 (c * Real.log 3)) :=
    (hlim3.comp hx_tendsto).congr hval_x
  have hlim_y : Tendsto (fun _ : ℕ ↦ (-1 : ℝ)) atTop (𝓝 (c * Real.log 3)) :=
    (hlim3.comp hy_tendsto).congr hval_y
  have hcontra : (-2 : ℝ) = -1 :=
    (tendsto_nhds_unique tendsto_const_nhds hlim_x).trans
      (tendsto_nhds_unique hlim_y tendsto_const_nhds)
  norm_num at hcontra

private lemma tendsto_expectedDistinctFixed_succ_sub {w : ℕ → ℝ} (hw_pos : ∀ j, 0 < w j)
    (hw_sum : HasSum w 1) :
    Tendsto (fun n : ℕ ↦ expectedDistinctFixed w (n + 1) - expectedDistinctFixed w n)
      atTop (𝓝 0) := by
  have hw_nn : ∀ j, 0 ≤ w j := fun j ↦ (hw_pos j).le
  have hw_le1 : ∀ j, w j ≤ 1 := fun j ↦
    (hw_sum.summable.le_tsum j fun k _ ↦ hw_nn k).trans_eq hw_sum.tsum_eq
  have hdct : Tendsto (fun n : ℕ ↦ ∑' j : ℕ, w j * (1 - w j) ^ n) atTop
      (𝓝 (∑' _j : ℕ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence hw_sum.summable (fun j ↦ ?_) ?_
    · have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr (hw_le1 j))
        (sub_lt_self 1 (hw_pos j))).const_mul (w j)
      rwa [mul_zero] at h0
    · refine Eventually.of_forall fun n j ↦ ?_
      have hnn : 0 ≤ w j * (1 - w j) ^ n :=
        mul_nonneg (hw_nn j) (pow_nonneg (sub_nonneg.mpr (hw_le1 j)) n)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      exact mul_le_of_le_one_right (hw_nn j)
        (pow_le_one₀ (sub_nonneg.mpr (hw_le1 j)) (by linarith [hw_pos j]))
  rw [tsum_zero] at hdct
  refine hdct.congr fun n ↦ ?_
  rw [expectedDistinctFixed_def, expectedDistinctFixed_def,
    ← (summable_one_sub_one_sub_pow hw_nn hw_sum (n + 1)).tsum_sub
      (summable_one_sub_one_sub_pow hw_nn hw_sum n)]
  refine tsum_congr fun j ↦ ?_; rw [pow_succ]; ring

/-- **Section 3 Example 1 Erratum Disproof 2**: For $p = 1 / 2$, the unaveraged floor asymptotic
claimed in Example 1 fails because $\mathrm{E}(K_{n+1}) - \mathrm{E}(K_n) \to 0$ whereas the
floor term jumps by $1$ whenever $n + 1 = 2^{k+1}$. -/
theorem not_tendsto_expectedDistinctFixed_gsbWeight_sub_floor :
    ¬ Tendsto
      (fun n : ℕ ↦
        expectedDistinctFixed (gsbWeight (1 / 2)) n -
          ((⌊Real.log ((n : ℝ) * (1 / 2)) / |Real.log (1 - 1 / 2)| + 1⌋₊ : ℝ) +
            Real.eulerMascheroniConstant / |Real.log (1 - 1 / 2)|))
      atTop (𝓝 0) := by
  intro hlim
  have hp : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  let F : ℕ → ℝ := fun n ↦ (⌊Real.log ((n : ℝ) * (1 / 2)) / |Real.log (1 - 1 / 2)| + 1⌋₊ : ℝ)
  have hdiff_F : Tendsto (fun n : ℕ ↦ F (n + 1) - F n) atTop (𝓝 0) := by
    have h1 := ((hlim.comp (tendsto_add_atTop_nat 1)).sub hlim).neg.add
      (tendsto_expectedDistinctFixed_succ_sub (gsbWeight_pos hp) (hasSum_gsbWeight hp))
    simp only [sub_self, neg_zero, add_zero] at h1
    refine h1.congr fun n ↦ ?_; dsimp only [Function.comp_apply, F]; ring
  have habs_log : |Real.log (1 - (1 / 2 : ℝ))| = Real.log 2 := by
    rw [show 1 - (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv, abs_neg,
      abs_of_pos (Real.log_pos one_lt_two)]
  have hF_pow : ∀ k : ℕ, F (2 ^ (k + 1)) = ((k + 1 : ℕ) : ℝ) := by
    intro k; dsimp only [F]
    rw [habs_log, Nat.cast_pow, Nat.cast_ofNat, pow_succ, mul_assoc,
      show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, mul_one, Real.log_pow,
      mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne', ← Nat.cast_add_one, Nat.floor_natCast]
  have hF_pred : ∀ k : ℕ, 1 ≤ k → F (2 ^ (k + 1) - 1) = (k : ℝ) := by
    intro k hk; dsimp only [F]; rw [habs_log]
    have hcast : ((2 ^ (k + 1) - 1 : ℕ) : ℝ) = (2 : ℝ) ^ (k + 1) - 1 := by
      rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ (k - 1) := one_le_pow₀ one_le_two
    have hlo : (2 : ℝ) ^ (k - 1) ≤ ((2 ^ (k + 1) - 1 : ℕ) : ℝ) * (1 / 2) := by
      rw [hcast, show k + 1 = (k - 1) + 2 by omega, pow_add]; norm_num; linarith
    have hhi : ((2 ^ (k + 1) - 1 : ℕ) : ℝ) * (1 / 2) < (2 : ℝ) ^ k := by
      rw [hcast, pow_succ]; linarith
    have hlog_lo : ((k - 1 : ℕ) : ℝ) ≤
        Real.log (((2 ^ (k + 1) - 1 : ℕ) : ℝ) * (1 / 2)) / Real.log 2 := by
      rw [le_div_iff₀ (Real.log_pos one_lt_two), ← Real.log_pow]
      exact Real.log_le_log (pow_pos zero_lt_two _) hlo
    have hlog_hi : Real.log (((2 ^ (k + 1) - 1 : ℕ) : ℝ) * (1 / 2)) / Real.log 2 < (k : ℝ) := by
      rw [div_lt_iff₀ (Real.log_pos one_lt_two), ← Real.log_pow]
      exact Real.log_lt_log (by rw [hcast, pow_succ]; linarith) hhi
    have hkm1 : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
      rw [← Nat.cast_add_one, Nat.sub_add_cancel hk]
    have hfloor_eq : ⌊Real.log (((2 ^ (k + 1) - 1 : ℕ) : ℝ) * (1 / 2)) / Real.log 2 + 1⌋₊ = k := by
      rw [Nat.floor_eq_iff (by linarith [Nat.cast_nonneg (α := ℝ) (k - 1)])]
      exact ⟨by linarith, by linarith⟩
    rw [hfloor_eq]
  have hsub_seq := hdiff_F.comp ((tendsto_sub_atTop_nat 1).comp
    ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 1)))
  have hseq_one : ∀ᶠ k : ℕ in atTop,
      (fun n : ℕ ↦ F (n + 1) - F n) (2 ^ (k + 1) - 1) = 1 := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [Nat.sub_add_cancel Nat.one_le_two_pow, hF_pow k, hF_pred k hk, Nat.cast_add_one]; ring
  have hcontra : (1 : ℝ) = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' (hseq_one.mono fun _ h ↦ h.symm)) hsub_seq
  norm_num at hcontra

/-- Continuous unfloored tail $\tilde{\nu}(x, p) = \log(x / p) / \log(1 - p) + 1$ for the
geometric stick-breaking weights with success probability $p$. -/
@[expose] noncomputable def gsbContTail (p x : ℝ) : ℝ :=
  Real.log (x / p) / Real.log (1 - p) + 1

/-- Definitional unfolding of `gsbContTail`. -/
lemma gsbContTail_def (p x : ℝ) :
    gsbContTail p x = Real.log (x / p) / Real.log (1 - p) + 1 := rfl

private lemma gsbContTail_nonneg {p x : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hx : 0 < x) (hxp : x ≤ p) :
    0 ≤ gsbContTail p x := by
  have hlog1p_neg : Real.log (1 - p) < 0 := Real.log_neg (sub_pos.mpr hp.2) (sub_lt_self 1 hp.1)
  have hdiv_nn : 0 ≤ Real.log (x / p) / Real.log (1 - p) :=
    div_nonneg_of_nonpos (Real.log_nonpos (div_pos hx hp.1).le ((div_le_one hp.1).mpr hxp))
      hlog1p_neg.le
  rw [gsbContTail_def]; linarith

/-- **Section 3 Example 1 Sharp Repair 1**: For $p \in (0, 1)$, the continuous unfloored tail
`gsbContTail p` belongs to de Haan's class at $0^+$ with auxiliary function $\ell(x) = 1$ and
index $c = 1 / \log(1 - p)$. -/
theorem isDeHaanAtZero_gsbContTail {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    IsDeHaanAtZero (gsbContTail p) (fun _ ↦ 1) (1 / Real.log (1 - p)) := by
  refine ⟨(isSlowlyVaryingAtZero_const zero_lt_one).isSignedSlowlyVaryingAtZero, fun lam hlam ↦ ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [gsbContTail_def, gsbContTail_def, div_one, show lam * x / p = lam * (x / p) by ring,
    Real.log_mul hlam.ne' (div_pos hx hp.1).ne', add_div]; ring

private lemma abs_tailCountFixed_gsbWeight_sub_max_gsbContTail_le {p : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1) {x : ℝ} (hx : 0 < x) :
    |tailCountFixed (gsbWeight p) x - max 0 (gsbContTail p x)| ≤ 1 := by
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp.2
  have hlog1p_neg : Real.log (1 - p) < 0 := Real.log_neg h1p_pos (sub_lt_self 1 hp.1)
  by_cases hxp : x ≤ p
  · have hu_nn := gsbContTail_nonneg hp hx hxp
    rw [max_eq_right hu_nn, tailCountFixed_gsbWeight_of_le hx hp hxp, ← gsbContTail_def, abs_le]
    exact ⟨by linarith [Nat.sub_one_lt_floor (gsbContTail p x)], by linarith [Nat.floor_le hu_nn]⟩
  · push Not at hxp
    have hu_le1 : gsbContTail p x ≤ 1 := by
      have hdiv_nonpos : Real.log (x / p) / Real.log (1 - p) ≤ 0 :=
        div_nonpos_of_nonneg_of_nonpos (Real.log_nonneg ((one_lt_div hp.1).mpr hxp).le)
          hlog1p_neg.le
      rw [gsbContTail_def]; linarith
    rw [tailCountFixed_gsbWeight_of_lt hp hxp, zero_sub, abs_neg,
      abs_of_nonneg (le_max_left 0 _)]
    exact max_le zero_le_one hu_le1

/-- **Section 3 Example 1 Sharp Repair 2a**: For $p \in (0, 1)$, the true counting tail
$\vec\nu(\cdot, p)$ belongs to de Haan's class at $0^+$ with auxiliary function
$\ell(x) = -\log x$ and index $c = 0$. -/
theorem isDeHaanAtZero_tailCountFixed_gsbWeight_log {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    IsDeHaanAtZero (tailCountFixed (gsbWeight p)) (fun x ↦ -Real.log x) 0 := by
  refine ⟨isSignedSlowlyVaryingAtZero_log.neg, fun lam hlam ↦ ?_⟩
  rw [zero_mul]
  have hcont := (isDeHaanAtZero_gsbContTail hp).tendsto_sub_div hlam
  have hlog_top : Tendsto (fun x : ℝ ↦ -Real.log x) (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hinv_zero : Tendsto (fun x : ℝ ↦ (|1 / Real.log (1 - p) * Real.log lam| + 3) *
      (-Real.log x)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      (tendsto_inv_atTop_zero.comp hlog_top).const_mul _
  refine squeeze_zero_norm' ?_ hinv_zero
  have hev_lxp : ∀ᶠ x in 𝓝[>] (0 : ℝ), lam * x < p := by
    refine nhdsWithin_le_nhds ((continuous_const_mul lam).tendsto 0 |>.eventually
      (eventually_lt_nhds ?_))
    simpa only [mul_zero] using hp.1
  filter_upwards [self_mem_nhdsWithin, Metric.tendsto_nhds.mp hcont 1 zero_lt_one,
    nhdsWithin_le_nhds (eventually_lt_nhds hp.1), hev_lxp,
    hlog_top.eventually_ge_atTop 1] with x (hx : 0 < x) hce hxp hlxp hlog1
  have hlog_pos : 0 < -Real.log x := zero_lt_one.trans_le hlog1
  have h1 := abs_tailCountFixed_gsbWeight_sub_max_gsbContTail_le hp hx
  have h2 := abs_tailCountFixed_gsbWeight_sub_max_gsbContTail_le hp (mul_pos hlam hx)
  rw [max_eq_right (gsbContTail_nonneg hp hx hxp.le)] at h1
  rw [max_eq_right (gsbContTail_nonneg hp (mul_pos hlam hx) hlxp.le)] at h2
  rw [div_one, Real.dist_eq] at hce
  have hsub_c : |gsbContTail p (lam * x) - gsbContTail p x| ≤
      |1 / Real.log (1 - p) * Real.log lam| + 1 := by
    linarith [abs_sub_abs_le_abs_sub (gsbContTail p (lam * x) - gsbContTail p x)
      (1 / Real.log (1 - p) * Real.log lam)]
  have htri : |tailCountFixed (gsbWeight p) (lam * x) - tailCountFixed (gsbWeight p) x| ≤
      |1 / Real.log (1 - p) * Real.log lam| + 3 := by
    have hdecomp : tailCountFixed (gsbWeight p) (lam * x) - tailCountFixed (gsbWeight p) x =
        (tailCountFixed (gsbWeight p) (lam * x) - gsbContTail p (lam * x)) +
          ((gsbContTail p (lam * x) - gsbContTail p x) -
            (tailCountFixed (gsbWeight p) x - gsbContTail p x)) := by ring
    rw [hdecomp]
    calc |(tailCountFixed (gsbWeight p) (lam * x) - gsbContTail p (lam * x)) +
            ((gsbContTail p (lam * x) - gsbContTail p x) -
              (tailCountFixed (gsbWeight p) x - gsbContTail p x))|
        ≤ |tailCountFixed (gsbWeight p) (lam * x) - gsbContTail p (lam * x)| +
            |(gsbContTail p (lam * x) - gsbContTail p x) -
              (tailCountFixed (gsbWeight p) x - gsbContTail p x)| := abs_add_le _ _
      _ ≤ |tailCountFixed (gsbWeight p) (lam * x) - gsbContTail p (lam * x)| +
            (|gsbContTail p (lam * x) - gsbContTail p x| +
              |tailCountFixed (gsbWeight p) x - gsbContTail p x|) := by
          gcongr; exact abs_sub _ _
      _ ≤ |1 / Real.log (1 - p) * Real.log lam| + 3 := by linarith
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hlog_pos, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right htri (inv_nonneg.mpr hlog_pos.le)

/-- **Section 3 Example 1 Sharp Repair 2b**: For $p \in (0, 1)$,
$\mathrm{E}(K_n \mid p) = \frac{\log(n p)}{|\log(1 - p)|} + \frac{\gamma}{|\log(1 - p)|} + O(1)$
as $n \to \infty$. -/
theorem isBigO_expectedDistinctFixed_gsbWeight_sub {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    (fun n : ℕ ↦
      expectedDistinctFixed (gsbWeight p) n -
        (Real.log ((n : ℝ) * p) / |Real.log (1 - p)| +
          Real.eulerMascheroniConstant / |Real.log (1 - p)|)) =O[atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
  have hlog1p_neg : Real.log (1 - p) < 0 := Real.log_neg (sub_pos.mpr hp.2) (sub_lt_self 1 hp.1)
  have habs_log1p : |Real.log (1 - p)| = -Real.log (1 - p) := abs_of_neg hlog1p_neg
  let f₀ : ℝ → ℝ := fun x ↦ max 0 (gsbContTail p x)
  have hf₀_nn : ∀ x > 0, 0 ≤ f₀ x := fun x _ ↦ le_max_left 0 _
  have hf₀_anti : AntitoneOn f₀ (Ioi 0) := by
    intro x hx y _ hxy
    refine max_le_max le_rfl ?_
    rw [gsbContTail_def, gsbContTail_def, div_eq_mul_inv (Real.log _), div_eq_mul_inv (Real.log _)]
    exact add_le_add_left (mul_le_mul_of_nonpos_right
      (Real.log_le_log (div_pos hx hp.1) (div_le_div_of_nonneg_right hxy hp.1.le))
      (inv_nonpos.mpr hlog1p_neg.le)) 1
  have hf₀_deHaan : IsDeHaanAtZero f₀ (fun _ ↦ 1) (1 / Real.log (1 - p)) := by
    refine (isDeHaanAtZero_gsbContTail hp).congr_of_isLittleO (isLittleO_iff.mpr fun ε hε ↦ ?_)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds hp.1)] with
      x (hx : 0 < x) hxp
    simp [f₀, max_eq_right (gsbContTail_nonneg hp hx hxp.le), hε.le]
  have hlap := hf₀_deHaan.tendsto_laplace_sub_div hf₀_anti hf₀_nn measurable_const
  have hlap_O : (fun x : ℝ ↦
      (x⁻¹ * ∫ y in Ioi (0 : ℝ), Real.exp (-(x⁻¹ * y)) * f₀ y) - f₀ x) =O[𝓝[>] (0 : ℝ)]
      (fun _ : ℝ ↦ (1 : ℝ)) := by
    refine IsBigO.of_bound (|-(1 / Real.log (1 - p)) * Real.eulerMascheroniConstant| + 1) ?_
    filter_upwards [Metric.tendsto_nhds.mp hlap 1 zero_lt_one] with x hx
    rw [div_one, Real.dist_eq] at hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one]
    linarith [abs_sub_abs_le_abs_sub
      ((x⁻¹ * ∫ y in Ioi (0 : ℝ), Real.exp (-(x⁻¹ * y)) * f₀ y) - f₀ x)
      (-(1 / Real.log (1 - p)) * Real.eulerMascheroniConstant)]
  have hphi_O : (fun x : ℝ ↦
      poissonizedMeanFixed (gsbWeight p) x⁻¹ - f₀ x) =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
    have hdiff_O : (fun x : ℝ ↦ poissonizedMeanFixed (gsbWeight p) x⁻¹ -
        (x⁻¹ * ∫ y in Ioi (0 : ℝ), Real.exp (-(x⁻¹ * y)) * f₀ y)) =O[𝓝[>] (0 : ℝ)]
        (fun _ : ℝ ↦ (1 : ℝ)) := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      have hxinv : 0 < x⁻¹ := inv_pos.mpr hx
      rw [poissonizedMeanFixed_eq_integral (gsbWeight_nonneg hp.1.le hp.2.le)
        (hasSum_gsbWeight hp) hxinv, Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one]
      have hint1 := integrableOn_exp_neg_mul_tailCountFixed (gsbWeight_nonneg hp.1.le hp.2.le)
        (hasSum_gsbWeight hp) hxinv
      have hint2 := hf₀_deHaan.integrableOn_exp_neg_mul hf₀_anti hf₀_nn measurable_const hxinv
      have hsub_int : (x⁻¹ * ∫ y in Ioi (0 : ℝ), Real.exp (-(x⁻¹ * y)) *
            tailCountFixed (gsbWeight p) y) -
          (x⁻¹ * ∫ y in Ioi (0 : ℝ), Real.exp (-(x⁻¹ * y)) * f₀ y) =
          x⁻¹ * ∫ y in Ioi (0 : ℝ), Real.exp (-(x⁻¹ * y)) *
            (tailCountFixed (gsbWeight p) y - f₀ y) := by
        rw [← mul_sub, ← integral_sub hint1 hint2]
        congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by ring
      rw [hsub_int, abs_mul, abs_of_pos hxinv]
      have hnorm_le : |∫ y in Ioi (0 : ℝ), Real.exp (-(x⁻¹ * y)) *
          (tailCountFixed (gsbWeight p) y - f₀ y)| ≤
          ∫ y in Ioi (0 : ℝ), Real.exp (-(x⁻¹ * y)) := by
        rw [← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans ?_
        refine setIntegral_mono_on ((hint1.sub hint2).congr_fun
            (fun y _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioi).norm
          ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hxinv) 0).congr_fun
            (fun y _ ↦ by ring_nf) measurableSet_Ioi)
          measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right (Real.exp_pos _).le
          (abs_tailCountFixed_gsbWeight_sub_max_gsbContTail_le hp hy)
      have hexp_val : (∫ y in Ioi (0 : ℝ), Real.exp (-(x⁻¹ * y))) = x := by
        have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1) (r := x⁻¹) zero_lt_one hxinv
        have hcongr : (∫ y in Ioi (0 : ℝ), Real.exp (-(x⁻¹ * y))) =
            ∫ y in Ioi (0 : ℝ), y ^ ((1 : ℝ) - 1) * Real.exp (-(x⁻¹ * y)) :=
          setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by simp
        rw [hcongr, h, Real.Gamma_one, mul_one, Real.rpow_one, one_div, inv_inv]
      calc x⁻¹ * |∫ y in Ioi (0 : ℝ), Real.exp (-(x⁻¹ * y)) *
              (tailCountFixed (gsbWeight p) y - f₀ y)|
          ≤ x⁻¹ * ∫ y in Ioi (0 : ℝ), Real.exp (-(x⁻¹ * y)) :=
            mul_le_mul_of_nonneg_left hnorm_le hxinv.le
        _ = 1 := by rw [hexp_val, inv_mul_cancel₀ hx.ne']
    exact (hdiff_O.add hlap_O).congr' (Eventually.of_forall fun x ↦ by ring) EventuallyEq.rfl
  have hphi_nat : (fun n : ℕ ↦
      poissonizedMeanFixed (gsbWeight p) n -
        (Real.log ((n : ℝ) * p) / |Real.log (1 - p)| +
          Real.eulerMascheroniConstant / |Real.log (1 - p)|)) =O[atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
    have hcomp := hphi_O.comp_tendsto tendsto_one_div_natCast_nhdsGT_zero
    have hconst : (fun _ : ℕ ↦ 1 - Real.eulerMascheroniConstant / |Real.log (1 - p)|) =O[atTop]
        (fun _ : ℕ ↦ (1 : ℝ)) := isBigO_const_const _ one_ne_zero _
    refine (hcomp.add hconst).congr' ?_ EventuallyEq.rfl
    have hev_p : ∀ᶠ n : ℕ in atTop, 1 / (n : ℝ) ≤ p :=
      tendsto_one_div_natCast_nhdsGT_zero.eventually (nhdsWithin_le_nhds (eventually_le_nhds hp.1))
    filter_upwards [eventually_ge_atTop 1, hev_p] with n hn hnp
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hu_nn := gsbContTail_nonneg hp (one_div_pos.mpr hn_pos) hnp
    dsimp only [Function.comp_apply, f₀]
    rw [max_eq_right hu_nn, gsbContTail_def, one_div, inv_inv, habs_log1p,
      show (n : ℝ)⁻¹ / p = ((n : ℝ) * p)⁻¹ by field_simp [hn_pos.ne', hp.1.ne'], Real.log_inv]
    field_simp [hlog1p_neg.ne]; ring
  have hpoiss_err : (fun n : ℕ ↦
      expectedDistinctFixed (gsbWeight p) n - poissonizedMeanFixed (gsbWeight p) n) =O[atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
    have hlog_div : Tendsto (fun n : ℕ ↦ (2 / (n : ℝ)) *
        (Real.log ((n : ℝ) * p) / |Real.log (1 - p)| +
          Real.eulerMascheroniConstant / |Real.log (1 - p)|)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (2 / |Real.log (1 - p)|) * (Real.log (n : ℝ) / (n : ℝ)))
          atTop (𝓝 0) := by
        have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
          tendsto_natCast_atTop_atTop
        simpa [mul_zero] using h.const_mul (2 / |Real.log (1 - p)|)
      have h2 : Tendsto (fun n : ℕ ↦
          (2 * (Real.log p + Real.eulerMascheroniConstant) / |Real.log (1 - p)|) *
            ((n : ℝ))⁻¹) atTop (𝓝 0) := by
        simpa [mul_zero] using
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
            (2 * (Real.log p + Real.eulerMascheroniConstant) / |Real.log (1 - p)|)
      have hsum := h1.add h2
      rw [add_zero] at hsum
      refine hsum.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [Real.log_mul (Nat.cast_pos.mpr hn).ne' hp.1.ne']; ring
    have hphi_div_O : (fun n : ℕ ↦
        (2 / (n : ℝ)) * poissonizedMeanFixed (gsbWeight p) n) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
      have h2n : (fun n : ℕ ↦ 2 / (n : ℝ)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
        refine IsBigO.of_bound 2 ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
        rw [Real.norm_eq_abs, abs_of_pos (div_pos two_pos (zero_lt_one.trans_le hn1)),
          Real.norm_eq_abs, abs_one, mul_one]
        exact div_le_self zero_le_two hn1
      have hmul : (fun n : ℕ ↦ (2 / (n : ℝ)) *
          (poissonizedMeanFixed (gsbWeight p) n -
            (Real.log ((n : ℝ) * p) / |Real.log (1 - p)| +
              Real.eulerMascheroniConstant / |Real.log (1 - p)|))) =O[atTop]
          (fun _ : ℕ ↦ (1 : ℝ)) := by simpa using h2n.mul hphi_nat
      exact (hmul.add ((isLittleO_one_iff ℝ).mpr hlog_div).isBigO).congr'
        (Eventually.of_forall fun n ↦ by ring) EventuallyEq.rfl
    obtain ⟨C, hC⟩ := isBigO_iff.mp hphi_div_O
    refine isBigO_iff.mpr ⟨C, ?_⟩
    filter_upwards [eventually_ge_atTop 1, hC] with n hn hCn
    have hphi_nn :=
      poissonizedMeanFixed_nonneg (gsbWeight_nonneg hp.1.le hp.2.le) (Nat.cast_nonneg n)
    rw [Real.norm_eq_abs] at hCn ⊢
    rw [abs_of_nonneg (mul_nonneg (div_nonneg zero_le_two (Nat.cast_nonneg n)) hphi_nn)] at hCn
    exact (abs_expectedDistinctFixed_sub_poissonizedMeanFixed_le
      (gsbWeight_nonneg hp.1.le hp.2.le) (hasSum_gsbWeight hp) hn).trans hCn
  exact (hpoiss_err.add hphi_nat).congr' (Eventually.of_forall fun n ↦ by ring) EventuallyEq.rfl

/-! ### 3. Random Prior $\pi(p)$ on $(0, 1)$ and Kernel Integral Representation -/

/-- Prior probability measure on $\mathbb{R}$ supported on $(0, 1)$ with density `dens`. -/
@[expose] noncomputable def priorMeasure (dens : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Ioo (0 : ℝ) 1)).withDensity (fun p ↦ ENNReal.ofReal (dens p))

/-- Definitional unfolding of `priorMeasure`. -/
lemma priorMeasure_def (dens : ℝ → ℝ) :
    priorMeasure dens =
      (volume.restrict (Ioo (0 : ℝ) 1)).withDensity (fun p ↦ ENNReal.ofReal (dens p)) := rfl

/-- Almost everywhere under `priorMeasure dens`, $p \in (0, 1)$. -/
lemma ae_mem_Ioo_priorMeasure (dens : ℝ → ℝ) : ∀ᵐ p ∂priorMeasure dens, p ∈ Ioo (0 : ℝ) 1 :=
  withDensity_absolutelyContinuous _ _ (ae_restrict_mem measurableSet_Ioo)

/-- Almost everywhere under `priorMeasure dens`, `gsbWeight p` consists of nonnegative frequencies
summing to $1$. -/
lemma ae_gsbWeight_valid (dens : ℝ → ℝ) :
    ∀ᵐ p ∂priorMeasure dens, (∀ j, 0 ≤ gsbWeight p j) ∧ HasSum (gsbWeight p) 1 :=
  (ae_mem_Ioo_priorMeasure dens).mono fun _ hp ↦
    ⟨gsbWeight_nonneg hp.1.le hp.2.le, hasSum_gsbWeight hp⟩

/-- Each coordinate $p \mapsto w_j(p)$ is Borel measurable. -/
lemma measurable_gsbWeight (j : ℕ) : Measurable (fun p : ℝ ↦ gsbWeight p j) :=
  measurable_id.mul ((measurable_const.sub measurable_id).pow_const j)

/-- If `dens` is nonnegative on $(0, 1)$ and satisfies $\int_0^1 \pi(p)\,\mathrm{d}p = 1$, then
`priorMeasure dens` is a probability measure. -/
theorem isProbabilityMeasure_priorMeasure {dens : ℝ → ℝ}
    (hd_nn : ∀ p ∈ Ioo (0 : ℝ) 1, 0 ≤ dens p) (hd_int : (∫ p in Ioo (0 : ℝ) 1, dens p) = 1) :
    IsProbabilityMeasure (priorMeasure dens) := by
  have hd_integrable : IntegrableOn dens (Ioo (0 : ℝ) 1) volume := by
    by_contra hnot; rw [integral_undef hnot] at hd_int; norm_num at hd_int
  refine ⟨?_⟩
  rw [priorMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hd_integrable
      ((ae_restrict_mem measurableSet_Ioo).mono hd_nn),
    hd_int, ENNReal.ofReal_one]

/-- Identification of the mean tail count $\vec\nu(x)$ under `priorMeasure dens` with the weighted
integral $\int_0^1 \vec\nu(x, p)\,\pi(p)\,\mathrm{d}p$. -/
theorem meanTailCount_priorMeasure_eq_integral {dens : ℝ → ℝ} (hd_meas : Measurable dens)
    (hd_nn : ∀ p ∈ Ioo (0 : ℝ) 1, 0 ≤ dens p) (x : ℝ) :
    meanTailCount (priorMeasure dens) gsbWeight x =
      ∫ p in Ioo (0 : ℝ) 1, tailCountFixed (gsbWeight p) x * dens p := by
  rw [meanTailCount_def, priorMeasure_def]
  have hwd : (volume.restrict (Ioo (0 : ℝ) 1)).withDensity (fun p ↦ ENNReal.ofReal (dens p)) =
      (volume.restrict (Ioo (0 : ℝ) 1)).withDensity (fun p ↦ (dens p).toNNReal) :=
    withDensity_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun p hp ↦ by
      dsimp only; rw [ENNReal.ofReal_eq_coe_nnreal (hd_nn p hp)]
      exact congrArg ENNReal.ofNNReal (Subtype.ext (Real.coe_toNNReal _ (hd_nn p hp)).symm))
  rw [hwd, integral_withDensity_eq_integral_smul (by fun_prop)]
  refine setIntegral_congr_fun measurableSet_Ioo fun p hp ↦ ?_
  rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal (dens p) (hd_nn p hp), mul_comm]

/-- Continuous surrogate $m(x) = \int_x^1 \frac{\log x - \log p}{\log(1 - p)}\,\pi(p)\,\mathrm{d}p$
for the mean counting tail $\vec\nu(x)$ under prior density `dens`. -/
@[expose] noncomputable def gsbSurrogate (dens : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ p in Ioo x 1, ((Real.log x - Real.log p) / Real.log (1 - p)) * dens p

/-- Definitional unfolding of `gsbSurrogate`. -/
lemma gsbSurrogate_def (dens : ℝ → ℝ) (x : ℝ) :
    gsbSurrogate dens x =
      ∫ p in Ioo x 1, ((Real.log x - Real.log p) / Real.log (1 - p)) * dens p := rfl

private lemma integrableOn_gsbSurrogate_and_tailCount {dens : ℝ → ℝ} (hd_meas : Measurable dens)
    (hd_nn : ∀ p ∈ Ioo (0 : ℝ) 1, 0 ≤ dens p) (hd_int : IntegrableOn dens (Ioo (0 : ℝ) 1) volume)
    {x : ℝ} (hx0 : 0 < x) :
    IntegrableOn (fun p : ℝ ↦ ((Real.log x - Real.log p) / Real.log (1 - p)) * dens p)
        (Ioo x 1) volume ∧
      IntegrableOn (fun p : ℝ ↦ tailCountFixed (gsbWeight p) x * dens p) (Ioo x 1) volume := by
  have hbound_int : IntegrableOn (fun p : ℝ ↦ x⁻¹ * dens p) (Ioo x 1) volume :=
    (hd_int.mono_set (Ioo_subset_Ioo hx0.le le_rfl)).const_mul x⁻¹
  have hm1 : Measurable fun p : ℝ ↦ ((Real.log x - Real.log p) / Real.log (1 - p)) * dens p :=
    (((measurable_const.sub Real.measurable_log).div
      (Real.measurable_log.comp (measurable_const.sub measurable_id))).mul hd_meas)
  have hm_tc : AEStronglyMeasurable
      (fun p : ℝ ↦ tailCountFixed (gsbWeight p) x * dens p) (volume.restrict (Ioo x 1)) := by
    have hm_fl : Measurable
        (fun p : ℝ ↦ (⌊Real.log (x / p) / Real.log (1 - p) + 1⌋₊ : ℝ) * dens p) := by
      have harg : Measurable (fun p : ℝ ↦ Real.log (x / p) / Real.log (1 - p) + 1) :=
        ((Real.measurable_log.comp (measurable_const.div measurable_id)).div
          (Real.measurable_log.comp (measurable_const.sub measurable_id))).add measurable_const
      exact ((measurable_from_top.comp (Nat.floor_mono.measurable.comp harg)).mul hd_meas)
    refine hm_fl.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
    rw [tailCountFixed_gsbWeight_of_le hx0 ⟨hx0.trans hp.1, hp.2⟩ hp.1.le]
  refine ⟨hbound_int.mono' hm1.aestronglyMeasurable ?_, hbound_int.mono' hm_tc ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
    have hp01 : p ∈ Ioo (0 : ℝ) 1 := ⟨hx0.trans hp.1, hp.2⟩
    have hlog1p_neg : Real.log (1 - p) < 0 := Real.log_neg (sub_pos.mpr hp.2) (sub_lt_self 1 hp01.1)
    have hq_nn : 0 ≤ (Real.log x - Real.log p) / Real.log (1 - p) :=
      div_nonneg_of_nonpos (sub_nonpos.mpr (Real.log_le_log hx0 hp.1.le)) hlog1p_neg.le
    have hq_le_tc : (Real.log x - Real.log p) / Real.log (1 - p) ≤
        tailCountFixed (gsbWeight p) x := by
      rw [tailCountFixed_gsbWeight_of_le hx0 hp01 hp.1.le, ← Real.log_div hx0.ne' hp01.1.ne']
      have hu_nn : 0 ≤ Real.log (x / p) / Real.log (1 - p) := by
        rw [Real.log_div hx0.ne' hp01.1.ne']; exact hq_nn
      linarith [Nat.sub_one_lt_floor (Real.log (x / p) / Real.log (1 - p) + 1)]
    have htc_le := tailCountFixed_le_inv (gsbWeight_nonneg hp01.1.le hp01.2.le)
      (hasSum_gsbWeight hp01) hx0
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hq_nn (hd_nn p hp01))]
    exact mul_le_mul_of_nonneg_right (hq_le_tc.trans htc_le) (hd_nn p hp01)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
    have hp01 : p ∈ Ioo (0 : ℝ) 1 := ⟨hx0.trans hp.1, hp.2⟩
    have htc_le := tailCountFixed_le_inv (gsbWeight_nonneg hp01.1.le hp01.2.le)
      (hasSum_gsbWeight hp01) hx0
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (tailCountFixed_nonneg _ _) (hd_nn p hp01))]
    exact mul_le_mul_of_nonneg_right htc_le (hd_nn p hp01)

private lemma integral_Ioo_tailCountFixed_eq_Ioo_x {dens : ℝ → ℝ} (hd_meas : Measurable dens)
    (hd_nn : ∀ p ∈ Ioo (0 : ℝ) 1, 0 ≤ dens p) (hd_int : IntegrableOn dens (Ioo (0 : ℝ) 1) volume)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (∫ p in Ioo (0 : ℝ) 1, tailCountFixed (gsbWeight p) x * dens p) =
      ∫ p in Ioo x 1, tailCountFixed (gsbWeight p) x * dens p := by
  have hint_x1 := (integrableOn_gsbSurrogate_and_tailCount hd_meas hd_nn hd_int hx0).2
  have hint_0x : IntegrableOn (fun p : ℝ ↦ tailCountFixed (gsbWeight p) x * dens p)
      (Ioc 0 x) volume := by
    rw [← integrableOn_congr_set_ae Ioo_ae_eq_Ioc]
    refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (0 : ℝ))).congr_fun
      (fun p hp ↦ ?_) measurableSet_Ioo
    rw [tailCountFixed_gsbWeight_of_lt ⟨hp.1, hp.2.trans hx1⟩ hp.2, zero_mul]
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← Ioc_union_Ioc_eq_Ioc hx0.le hx1.le,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hint_0x
      (hint_x1.congr_set_ae Ioo_ae_eq_Ioc.symm)]
  have hzero : (∫ p in Ioc 0 x, tailCountFixed (gsbWeight p) x * dens p) = 0 := by
    rw [← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_eq_zero_of_forall_eq_zero fun p hp ↦ ?_
    rw [tailCountFixed_gsbWeight_of_lt ⟨hp.1, hp.2.trans hx1⟩ hp.2, zero_mul]
  rw [hzero, zero_add]

/-- Lower sandwich bound $m(x) \le \vec\nu(x)$ for $0 < x < 1$. -/
theorem gsbSurrogate_le_meanTailCount {dens : ℝ → ℝ} (hd_meas : Measurable dens)
    (hd_nn : ∀ p ∈ Ioo (0 : ℝ) 1, 0 ≤ dens p) (hd_int : (∫ p in Ioo (0 : ℝ) 1, dens p) = 1)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    gsbSurrogate dens x ≤ meanTailCount (priorMeasure dens) gsbWeight x := by
  have hd_integrable : IntegrableOn dens (Ioo (0 : ℝ) 1) volume := by
    by_contra hnot; rw [integral_undef hnot] at hd_int; norm_num at hd_int
  obtain ⟨hint1, hint2⟩ :=
    integrableOn_gsbSurrogate_and_tailCount hd_meas hd_nn hd_integrable hx0
  rw [meanTailCount_priorMeasure_eq_integral hd_meas hd_nn,
    integral_Ioo_tailCountFixed_eq_Ioo_x hd_meas hd_nn hd_integrable hx0 hx1, gsbSurrogate_def]
  refine setIntegral_mono_on hint1 hint2 measurableSet_Ioo fun p hp ↦ ?_
  have hp01 : p ∈ Ioo (0 : ℝ) 1 := ⟨hx0.trans hp.1, hp.2⟩
  have hlog1p_neg : Real.log (1 - p) < 0 := Real.log_neg (sub_pos.mpr hp.2) (sub_lt_self 1 hp01.1)
  have hu_nn : 0 ≤ Real.log (x / p) / Real.log (1 - p) :=
    div_nonneg_of_nonpos (Real.log_nonpos (div_pos hx0 hp01.1).le ((div_le_one hp01.1).mpr hp.1.le))
      hlog1p_neg.le
  refine mul_le_mul_of_nonneg_right ?_ (hd_nn p hp01)
  rw [tailCountFixed_gsbWeight_of_le hx0 hp01 hp.1.le, ← Real.log_div hx0.ne' hp01.1.ne']
  linarith [Nat.sub_one_lt_floor (Real.log (x / p) / Real.log (1 - p) + 1)]

/-- Upper sandwich bound $\vec\nu(x) \le m(x) + 1$ for $0 < x < 1$. -/
theorem meanTailCount_le_gsbSurrogate_add_one {dens : ℝ → ℝ} (hd_meas : Measurable dens)
    (hd_nn : ∀ p ∈ Ioo (0 : ℝ) 1, 0 ≤ dens p) (hd_int : (∫ p in Ioo (0 : ℝ) 1, dens p) = 1)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    meanTailCount (priorMeasure dens) gsbWeight x ≤ gsbSurrogate dens x + 1 := by
  have hd_integrable : IntegrableOn dens (Ioo (0 : ℝ) 1) volume := by
    by_contra hnot; rw [integral_undef hnot] at hd_int; norm_num at hd_int
  obtain ⟨hint1, hint2⟩ :=
    integrableOn_gsbSurrogate_and_tailCount hd_meas hd_nn hd_integrable hx0
  have hd_sub : IntegrableOn dens (Ioo x 1) volume :=
    hd_integrable.mono_set (Ioo_subset_Ioo hx0.le le_rfl)
  rw [meanTailCount_priorMeasure_eq_integral hd_meas hd_nn,
    integral_Ioo_tailCountFixed_eq_Ioo_x hd_meas hd_nn hd_integrable hx0 hx1, gsbSurrogate_def]
  have hstep1 : (∫ p in Ioo x 1, tailCountFixed (gsbWeight p) x * dens p) ≤
      ∫ p in Ioo x 1, (((Real.log x - Real.log p) / Real.log (1 - p)) * dens p + dens p) := by
    refine setIntegral_mono_on hint2 (hint1.add hd_sub) measurableSet_Ioo fun p hp ↦ ?_
    have hp01 : p ∈ Ioo (0 : ℝ) 1 := ⟨hx0.trans hp.1, hp.2⟩
    have hlog1p_neg : Real.log (1 - p) < 0 := Real.log_neg (sub_pos.mpr hp.2) (sub_lt_self 1 hp01.1)
    have hu_nn : 0 ≤ Real.log (x / p) / Real.log (1 - p) :=
      div_nonneg_of_nonpos
        (Real.log_nonpos (div_pos hx0 hp01.1).le ((div_le_one hp01.1).mpr hp.1.le))
        hlog1p_neg.le
    have hle :
        tailCountFixed (gsbWeight p) x ≤ (Real.log x - Real.log p) / Real.log (1 - p) + 1 := by
      rw [tailCountFixed_gsbWeight_of_le hx0 hp01 hp.1.le, ← Real.log_div hx0.ne' hp01.1.ne']
      exact Nat.floor_le (by linarith)
    calc tailCountFixed (gsbWeight p) x * dens p
        ≤ ((Real.log x - Real.log p) / Real.log (1 - p) + 1) * dens p :=
          mul_le_mul_of_nonneg_right hle (hd_nn p hp01)
      _ = ((Real.log x - Real.log p) / Real.log (1 - p)) * dens p + dens p := by ring
  have hstep2 : (∫ p in Ioo x 1, dens p) ≤ 1 := by
    calc (∫ p in Ioo x 1, dens p)
        ≤ ∫ p in Ioo (0 : ℝ) 1, dens p :=
          setIntegral_mono_set hd_integrable ((ae_restrict_mem measurableSet_Ioo).mono hd_nn)
            (Eventually.of_forall fun p hp ↦ ⟨hx0.trans hp.1, hp.2⟩)
      _ = 1 := hd_int
  rw [integral_add hint1 hd_sub] at hstep1; linarith

private lemma isBigO_meanTailCount_sub_gsbSurrogate {dens : ℝ → ℝ} (hd_meas : Measurable dens)
    (hd_nn : ∀ p ∈ Ioo (0 : ℝ) 1, 0 ≤ dens p) (hd_int : (∫ p in Ioo (0 : ℝ) 1, dens p) = 1) :
    (fun x : ℝ ↦ meanTailCount (priorMeasure dens) gsbWeight x - gsbSurrogate dens x)
      =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds zero_lt_one)] with
    x (hx0 : 0 < x) hx1
  have hlo := gsbSurrogate_le_meanTailCount hd_meas hd_nn hd_int hx0 hx1
  have hhi := meanTailCount_le_gsbSurrogate_add_one hd_meas hd_nn hd_int hx0 hx1
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hlo), Real.norm_eq_abs, abs_one, mul_one]
  linarith

/-- **Equation `\label{eq:m(x)}`**: Change of variable $t = \log(1 / p)$ expressing the surrogate
$m(x)$ in terms of the geometric stick-breaking kernel $f(t) = e^{-t} / (-\log(1 - e^{-t}))$:
$m(x) = \int_0^{\log(1/x)} (\log(1/x) - t)\,\pi(e^{-t})\,f(t)\,\mathrm{d}t$ for $0 < x < 1$. -/
theorem gsbSurrogate_eq_integral_gsbKernel (dens : ℝ → ℝ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    gsbSurrogate dens x =
      ∫ t in (0 : ℝ)..Real.log (1 / x),
        (Real.log (1 / x) - t) * dens (Real.exp (-t)) * gsbKernel t := by
  let u : ℝ := Real.log (1 / x)
  have hu_pos : 0 < u := Real.log_pos ((one_lt_div hx0).mpr hx1)
  have himg : (fun t : ℝ ↦ Real.exp (-t)) '' Ioo 0 u = Ioo x 1 := by
    ext p
    simp only [mem_image, mem_Ioo, u, Real.log_div one_ne_zero hx0.ne', Real.log_one, zero_sub]
    refine ⟨?_, ?_⟩
    · rintro ⟨t, ⟨_, htu⟩, rfl⟩
      refine ⟨?_, Real.exp_lt_one_iff.mpr (by linarith)⟩
      calc x = Real.exp (Real.log x) := (Real.exp_log hx0).symm
        _ < Real.exp (-t) := Real.exp_lt_exp.mpr (by linarith)
    · rintro ⟨hxp, hp1⟩
      exact ⟨-Real.log p, ⟨neg_pos.mpr (Real.log_neg (hx0.trans hxp) hp1),
        neg_lt_neg (Real.log_lt_log hx0 hxp)⟩, by rw [neg_neg, Real.exp_log (hx0.trans hxp)]⟩
  have hderiv : ∀ t ∈ Ioo 0 u,
      HasDerivWithinAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) (Ioo 0 u) t := by
    intro t _
    have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (Real.exp (-t) * -1) t :=
      (hasDerivAt_id' t).neg.exp
    rw [mul_neg_one] at hd; exact hd.hasDerivWithinAt
  have hlog1x : Real.log (1 / x) = -Real.log x := by
    rw [Real.log_div one_ne_zero hx0.ne', Real.log_one, zero_sub]
  rw [gsbSurrogate_def, ← himg,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv
      (fun _ _ _ _ h ↦ neg_injective (Real.exp_injective h)),
    intervalIntegral.integral_of_le hu_pos.le, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  rw [abs_neg, abs_of_pos (Real.exp_pos (-t)), smul_eq_mul, Real.log_exp,
    gsbKernel_def, ite_eq_right_iff.mpr (fun h ↦ absurd ht.1 (not_lt_of_ge h)), hlog1x]
  have hdiv_eq : (Real.log x - -t) / Real.log (1 - Real.exp (-t)) =
      (-Real.log x - t) / (-Real.log (1 - Real.exp (-t))) := by
    rw [show Real.log x - -t = -(-Real.log x - t) by ring, neg_div, ← div_neg]
  rw [hdiv_eq]; ring

/-! ### 4. Section 3 Proposition 1 and Remark 1: Uniform Prior on $(0, 1)$ -/

private lemma integral_one_Ioo : (∫ _p in Ioo (0 : ℝ) 1, (1 : ℝ)) = 1 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const, smul_eq_mul]; norm_num

/-- Under the uniform density $\pi(p) = 1$, `priorMeasure` is a probability measure. -/
theorem isProbabilityMeasure_priorMeasure_uniform :
    IsProbabilityMeasure (priorMeasure fun _ : ℝ ↦ (1 : ℝ)) :=
  isProbabilityMeasure_priorMeasure (fun _ _ ↦ zero_le_one) integral_one_Ioo

/-- Under the uniform prior $\pi(p) = 1$, $m(x) = {}_1 F(\log(1 / x))$ for $0 < x < 1$. -/
theorem gsbSurrogate_uniform_eq {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    gsbSurrogate (fun _ : ℝ ↦ (1 : ℝ)) x = gsbFracIntegral 1 (Real.log (1 / x)) := by
  rw [gsbSurrogate_eq_integral_gsbKernel _ hx0 hx1, gsbFracIntegral_def,
    show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two, inv_one, one_mul]
  exact intervalIntegral.integral_congr fun t _ ↦ by rw [Real.rpow_one]; ring

/-- **Section 3 Proposition 1 (tail expansion)**: For the uniform prior on $(0, 1)$,
$\vec\nu(x) = \frac{1}{2}(\log(1 / x))^2 - \gamma \log(1 / x) + O(1)$ as $x \to 0^+$. -/
theorem isBigO_meanTailCount_uniform_sub :
    (fun x : ℝ ↦ meanTailCount (priorMeasure fun _ : ℝ ↦ (1 : ℝ)) gsbWeight x -
      ((1 / 2) * (Real.log (1 / x)) ^ 2 - Real.eulerMascheroniConstant * Real.log (1 / x)))
      =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
  have hfrac_O : (fun y : ℝ ↦ gsbFracIntegral 1 y -
      ((1 / 2) * y ^ 2 - Real.eulerMascheroniConstant * y)) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
    (isBigO_gsbFracIntegral_one_sub_sq.add
      (isBigO_const_const (Real.eulerMascheroniConstant ^ 2 / 2) one_ne_zero _)).congr'
      (Eventually.of_forall fun y ↦ by ring) EventuallyEq.rfl
  have hsur_O : (fun x : ℝ ↦ gsbSurrogate (fun _ : ℝ ↦ (1 : ℝ)) x -
      ((1 / 2) * (Real.log (1 / x)) ^ 2 - Real.eulerMascheroniConstant * Real.log (1 / x)))
      =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
    refine (hfrac_O.comp_tendsto tendsto_log_one_div_nhdsGT_zero).congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds zero_lt_one)] with
      x (hx0 : 0 < x) hx1
    dsimp only [Function.comp_apply]; rw [gsbSurrogate_uniform_eq hx0 hx1]
  exact ((isBigO_meanTailCount_sub_gsbSurrogate measurable_const (fun _ _ ↦ zero_le_one)
    integral_one_Ioo).add hsur_O).congr' (Eventually.of_forall fun x ↦ by ring) EventuallyEq.rfl

/-- **Section 3 Proposition 1 (de Haan class membership)**: For the uniform prior on $(0, 1)$,
$\vec\nu(x)$ belongs to de Haan's class at $0^+$ with auxiliary function $\ell(x) = \log x$ and
index $c = 1$. -/
theorem isDeHaanAtZero_meanTailCount_uniform :
    IsDeHaanAtZero (meanTailCount (priorMeasure fun _ : ℝ ↦ (1 : ℝ)) gsbWeight) Real.log 1 := by
  let g : ℝ → ℝ := fun x ↦
    (1 / 2) * (Real.log (1 / x)) ^ 2 - Real.eulerMascheroniConstant * Real.log (1 / x)
  have hg_deHaan : IsDeHaanAtZero g Real.log 1 := by
    refine ⟨isSignedSlowlyVaryingAtZero_log, fun lam hlam ↦ ?_⟩
    rw [one_mul]
    have hconst_lim : Tendsto (fun x : ℝ ↦ Real.log lam +
        ((1 / 2) * (Real.log lam) ^ 2 + Real.eulerMascheroniConstant * Real.log lam) *
          (Real.log x)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 (Real.log lam)) := by
      have h0 := (tendsto_inv_atBot_zero.comp Real.tendsto_log_nhdsGT_zero).const_mul
        ((1 / 2) * (Real.log lam) ^ 2 + Real.eulerMascheroniConstant * Real.log lam)
      rw [mul_zero] at h0; simpa using tendsto_const_nhds.add h0
    refine hconst_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin, Real.tendsto_log_nhdsGT_zero.eventually_lt_atBot (-1)] with
      x (hx : 0 < x) hlogx
    have hlog_ne : Real.log x ≠ 0 := by linarith
    dsimp only [g]
    rw [Real.log_div one_ne_zero (mul_pos hlam hx).ne', Real.log_div one_ne_zero hx.ne',
      Real.log_one, zero_sub, zero_sub, Real.log_mul hlam.ne' hx.ne']
    field_simp [hlog_ne]; ring
  have hdiff_o : (fun x : ℝ ↦
      meanTailCount (priorMeasure fun _ : ℝ ↦ (1 : ℝ)) gsbWeight x - g x) =o[𝓝[>] (0 : ℝ)]
      Real.log := by
    refine isBigO_meanTailCount_uniform_sub.trans_isLittleO ((isLittleO_iff_tendsto' ?_).mpr ?_)
    · filter_upwards [Real.tendsto_log_nhdsGT_zero.eventually_lt_atBot (-1)] with x hx h0; linarith
    · exact (tendsto_inv_atBot_zero.comp Real.tendsto_log_nhdsGT_zero).congr
        fun x ↦ (one_div (Real.log x)).symm
  exact hg_deHaan.congr_of_isLittleO hdiff_o

/-- **Section 3 Proposition 1 (`\label{prop:pier}`)**: Under the uniform prior on $(0, 1)$,
$\lim_{n \to \infty} \frac{\mathrm{E}(K_n) - \frac{1}{2}(\log n)^2}{\log n} = 0$, i.e.
$\mathrm{E}(K_n) = \frac{1}{2}(\log n)^2 + o(\log n)$ as $n \to \infty$. -/
theorem proposition_uniform_prior :
    Tendsto (fun n : ℕ ↦ (expectedDistinct (priorMeasure fun _ : ℝ ↦ (1 : ℝ)) gsbWeight n -
      (1 / 2) * (Real.log (n : ℝ)) ^ 2) / Real.log (n : ℝ)) atTop (𝓝 0) := by
  have : IsProbabilityMeasure (priorMeasure fun _ : ℝ ↦ (1 : ℝ)) :=
    isProbabilityMeasure_priorMeasure_uniform
  have htwo := tendsto_expectedDistinct_two_term_div measurable_gsbWeight
    (ae_gsbWeight_valid _) Real.measurable_log isDeHaanAtZero_meanTailCount_uniform
  have htail_O : (fun n : ℕ ↦
      (meanTailCount (priorMeasure fun _ : ℝ ↦ (1 : ℝ)) gsbWeight (1 / (n : ℝ)) -
        1 * Real.eulerMascheroniConstant * Real.log (1 / (n : ℝ))) -
        (1 / 2) * (Real.log (n : ℝ)) ^ 2) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
    refine (isBigO_meanTailCount_uniform_sub.comp_tendsto
      tendsto_one_div_natCast_nhdsGT_zero).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 1] with n _
    dsimp only [Function.comp_apply]; rw [one_div_one_div, one_div, Real.log_inv]; ring
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have htail_div_zero : Tendsto (fun n : ℕ ↦
      ((meanTailCount (priorMeasure fun _ : ℝ ↦ (1 : ℝ)) gsbWeight (1 / (n : ℝ)) -
        1 * Real.eulerMascheroniConstant * Real.log (1 / (n : ℝ))) -
        (1 / 2) * (Real.log (n : ℝ)) ^ 2) / Real.log (n : ℝ)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / Real.log (n : ℝ)) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp hlog_top).congr fun n ↦ (one_div (Real.log (n : ℝ))).symm
    have h1_o : (fun _ : ℕ ↦ (1 : ℝ)) =o[atTop] (fun n : ℕ ↦ Real.log (n : ℝ)) := by
      refine (isLittleO_iff_tendsto' ?_).mpr hinv
      filter_upwards [hlog_top.eventually_gt_atTop 1] with n hn h0; linarith
    refine (isLittleO_iff_tendsto' ?_).mp (htail_O.trans_isLittleO h1_o)
    filter_upwards [hlog_top.eventually_gt_atTop 1] with n hn h0; linarith
  have hcomb := htwo.neg.add htail_div_zero
  rw [neg_zero, add_zero] at hcomb; refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hlog_ne : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
  rw [one_div, Real.log_inv]; field_simp [hlog_ne]; ring

/-- Little-$o$ form of Proposition 1:
$\mathrm{E}(K_n) - \frac{1}{2}(\log n)^2 = o(\log n)$ as $n \to \infty$ under the uniform prior. -/
theorem isLittleO_expectedDistinct_uniform :
    (fun n : ℕ ↦ expectedDistinct (priorMeasure fun _ : ℝ ↦ (1 : ℝ)) gsbWeight n -
      (1 / 2) * (Real.log (n : ℝ)) ^ 2) =o[atTop] (fun n : ℕ ↦ Real.log (n : ℝ)) := by
  refine (isLittleO_iff_tendsto' ?_).mpr proposition_uniform_prior
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog_top.eventually_gt_atTop 1] with n hn h0; linarith

/-- **Section 3 Remark 1**: Under the uniform prior on $(0, 1)$,
$\vec\nu(x) \sim \frac{1}{2}(\log(1 / x))^2$ as $x \to 0^+$. -/
theorem isEquivalent_meanTailCount_uniform :
    (fun x : ℝ ↦ meanTailCount (priorMeasure fun _ : ℝ ↦ (1 : ℝ)) gsbWeight x) ~[𝓝[>] (0 : ℝ)]
      (fun x : ℝ ↦ (1 / 2) * (Real.log (1 / x)) ^ 2) := by
  refine IsLittleO.isEquivalent ?_
  have hlin_o : (fun x : ℝ ↦ Real.eulerMascheroniConstant * Real.log (1 / x)) =o[𝓝[>] (0 : ℝ)]
      (fun x : ℝ ↦ (1 / 2) * (Real.log (1 / x)) ^ 2) := by
    refine (isLittleO_iff_tendsto' ?_).mpr ?_
    · filter_upwards [tendsto_log_one_div_nhdsGT_zero.eventually_gt_atTop 1] with x hx h0
      have hpos : 0 < (1 / 2 : ℝ) * (Real.log (1 / x)) ^ 2 := by positivity
      linarith
    · have hlim : Tendsto
          (fun x : ℝ ↦ (2 * Real.eulerMascheroniConstant) * (Real.log (1 / x))⁻¹)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hcomp := (tendsto_inv_atTop_zero.comp tendsto_log_one_div_nhdsGT_zero).const_mul
          (2 * Real.eulerMascheroniConstant)
        simpa [mul_zero] using hcomp
      refine hlim.congr' ?_
      filter_upwards [tendsto_log_one_div_nhdsGT_zero.eventually_gt_atTop 1] with x hx
      have hne : Real.log (1 / x) ≠ 0 := by linarith
      field_simp [hne]
  have hconst_o : (fun _ : ℝ ↦ (1 : ℝ)) =o[𝓝[>] (0 : ℝ)]
      (fun x : ℝ ↦ (1 / 2) * (Real.log (1 / x)) ^ 2) := by
    refine (isLittleO_iff_tendsto' ?_).mpr ?_
    · filter_upwards [tendsto_log_one_div_nhdsGT_zero.eventually_gt_atTop 1] with x hx h0
      have hpos : 0 < (1 / 2 : ℝ) * (Real.log (1 / x)) ^ 2 := by positivity
      linarith
    · have hsq : Tendsto (fun x : ℝ ↦ (1 / 2 : ℝ) * (Real.log (1 / x)) ^ 2)
          (𝓝[>] (0 : ℝ)) atTop :=
        ((tendsto_pow_atTop (by omega : 2 ≠ 0)).comp
          tendsto_log_one_div_nhdsGT_zero).const_mul_atTop (by norm_num)
      exact (tendsto_inv_atTop_zero.comp hsq).congr fun x ↦ (one_div _).symm
  exact ((isBigO_meanTailCount_uniform_sub.trans_isLittleO hconst_o).sub hlin_o).congr'
    (Eventually.of_forall fun x ↦ by dsimp only [Pi.sub_apply]; ring) EventuallyEq.rfl

/-! ### 5. Section 3 Example 2, Theorem 2, and Remark 2: Gamma-Transformed Priors -/

/-- Density $\pi_m(p) = (-\log p)^m / m!$ on $(0, 1)$ of $p = e^{-X}$ with
$X \sim \mathrm{ga}(m + 1, 1)$. -/
@[expose] noncomputable def gammaExpPrior (m : ℕ) (p : ℝ) : ℝ :=
  (-Real.log p) ^ m / (m.factorial : ℝ)

/-- Definitional unfolding of `gammaExpPrior`. -/
lemma gammaExpPrior_def (m : ℕ) (p : ℝ) :
    gammaExpPrior m p = (-Real.log p) ^ m / (m.factorial : ℝ) := rfl

/-- For $m = 0$, `gammaExpPrior 0` is the uniform density $1$. -/
@[simp, grind =]
lemma gammaExpPrior_zero (p : ℝ) : gammaExpPrior 0 p = 1 := by simp [gammaExpPrior_def]

/-- For $m = 1$, `gammaExpPrior 1 p = -\log p$ (Example 2). -/
@[simp, grind =]
lemma gammaExpPrior_one (p : ℝ) : gammaExpPrior 1 p = -Real.log p := by simp [gammaExpPrior_def]

/-- Nonnegativity of `gammaExpPrior m p` on $(0, 1]$. -/
lemma gammaExpPrior_nonneg {m : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    0 ≤ gammaExpPrior m p := by
  rw [gammaExpPrior_def]
  have hlog : 0 ≤ -Real.log p := neg_nonneg.mpr (Real.log_nonpos hp0.le hp1)
  positivity

private lemma exp_neg_image_Ioi :
    (fun t : ℝ ↦ Real.exp (-t)) '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by
  ext p; simp only [mem_image, mem_Ioi, mem_Ioo]
  exact ⟨by rintro ⟨t, ht, rfl⟩; exact ⟨Real.exp_pos (-t), Real.exp_lt_one_iff.mpr (by linarith)⟩,
    by rintro ⟨hp0, hp1⟩; exact ⟨-Real.log p, neg_pos.mpr (Real.log_neg hp0 hp1),
      by rw [neg_neg, Real.exp_log hp0]⟩⟩

private lemma exp_neg_injOn : InjOn (fun t : ℝ ↦ Real.exp (-t)) (Ioi (0 : ℝ)) :=
  fun _ _ _ _ h ↦ neg_injective (Real.exp_injective h)

private lemma exp_neg_hasDerivWithinAt (t : ℝ) :
    HasDerivWithinAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) (Ioi (0 : ℝ)) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (Real.exp (-t) * -1) t :=
    (hasDerivAt_id' t).neg.exp
  rw [mul_neg_one] at hd; exact hd.hasDerivWithinAt

/-- Normalization $\int_0^1 \frac{(-\log p)^m}{m!}\,\mathrm{d}p = 1$ for every
$m \in \mathbb{N}$. -/
theorem integral_gammaExpPrior_Ioo (m : ℕ) :
    (∫ p in Ioo (0 : ℝ) 1, gammaExpPrior m p) = 1 := by
  rw [← exp_neg_image_Ioi,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun t _ ↦ exp_neg_hasDerivWithinAt t) exp_neg_injOn]
  have hcongr : (∫ t in Ioi (0 : ℝ), |(-Real.exp (-t))| • gammaExpPrior m (Real.exp (-t))) =
      ((m.factorial : ℝ))⁻¹ * ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ ((m : ℝ) + 1 - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [abs_neg, abs_of_pos (Real.exp_pos (-t)), smul_eq_mul, gammaExpPrior_def, Real.log_exp,
      neg_neg, add_sub_cancel_right, Real.rpow_natCast]; ring
  rw [hcongr, ← Real.Gamma_eq_integral (by positivity : (0 : ℝ) < (m : ℝ) + 1),
    Real.Gamma_nat_eq_factorial, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))]

/-- `priorMeasure (gammaExpPrior m)` is a probability measure for every $m \in \mathbb{N}$. -/
theorem isProbabilityMeasure_priorMeasure_gammaExpPrior (m : ℕ) :
    IsProbabilityMeasure (priorMeasure (gammaExpPrior m)) :=
  isProbabilityMeasure_priorMeasure
    (fun _ hp ↦ gammaExpPrior_nonneg hp.1 hp.2.le) (integral_gammaExpPrior_Ioo m)

/-- **Section 3 Example 2 mean identity**: For $m = 1$, $\pi(p) = -\log p$ satisfies
$\int_0^1 p (-\log p)\,\mathrm{d}p = 1 / 4$. -/
theorem integral_mul_gammaExpPrior_one_Ioo :
    (∫ p in Ioo (0 : ℝ) 1, p * gammaExpPrior 1 p) = 1 / 4 := by
  rw [← exp_neg_image_Ioi,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun t _ ↦ exp_neg_hasDerivWithinAt t) exp_neg_injOn]
  have hcongr : (∫ t in Ioi (0 : ℝ), |(-Real.exp (-t))| •
      (Real.exp (-t) * gammaExpPrior 1 (Real.exp (-t)))) =
      ∫ t in Ioi (0 : ℝ), t ^ ((2 : ℝ) - 1) * Real.exp (-(2 * t)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [abs_neg, abs_of_pos (Real.exp_pos (-t)), smul_eq_mul, gammaExpPrior_one, Real.log_exp,
      neg_neg, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
      show -(2 * t) = -t + -t by ring, Real.exp_add]; ring
  rw [hcongr, Real.integral_rpow_mul_exp_neg_mul_Ioi zero_lt_two zero_lt_two,
    Real.Gamma_two, mul_one, show (1 / (2 : ℝ)) ^ (2 : ℝ) = 1 / 4 by norm_num]

/-- Under `gammaExpPrior m`, the surrogate $m(x)$ equals
$\int_0^{\log(1/x)} (\log(1/x) - t)\frac{t^m}{m!} f(t)\,\mathrm{d}t$. -/
theorem gsbSurrogate_gammaExpPrior_eq (m : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    gsbSurrogate (gammaExpPrior m) x =
      ∫ t in (0 : ℝ)..Real.log (1 / x),
        (Real.log (1 / x) - t) * (t ^ m / (m.factorial : ℝ)) * gsbKernel t := by
  rw [gsbSurrogate_eq_integral_gsbKernel _ hx0 hx1]
  exact intervalIntegral.integral_congr fun t _ ↦ by rw [gammaExpPrior_def, Real.log_exp, neg_neg]

/-- **Section 3 Theorem 2 (tail expansion)**: For $m \ge 1$,
$\vec\nu(x) = \frac{(\log(1/x))^{m+2}}{(m+2)!} + O((\log x)^m)$ as $x \to 0^+$. -/
theorem isBigO_meanTailCount_gammaExpPrior_sub {m : ℕ} (hm : 1 ≤ m) :
    (fun x : ℝ ↦
      meanTailCount (priorMeasure (gammaExpPrior m)) gsbWeight x -
        (Real.log (1 / x)) ^ (m + 2) / ((m + 2).factorial : ℝ)) =O[𝓝[>] (0 : ℝ)]
      (fun x : ℝ ↦ (Real.log x) ^ m) := by
  have hsur_O : (fun x : ℝ ↦
      gsbSurrogate (gammaExpPrior m) x -
        (Real.log (1 / x)) ^ (m + 2) / ((m + 2).factorial : ℝ)) =O[𝓝[>] (0 : ℝ)]
      (fun x : ℝ ↦ (Real.log x) ^ m) := by
    obtain ⟨C, hC⟩ := isBigO_iff.mp
      ((isBigO_double_integral_pow_div_factorial_mul_gsbKernel hm).comp_tendsto
        tendsto_log_one_div_nhdsGT_zero)
    refine isBigO_iff.mpr ⟨C, ?_⟩
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (eventually_lt_nhds zero_lt_one), hC] with x (hx0 : 0 < x) hx1 hCx
    dsimp only [Function.comp_apply] at hCx ⊢; rw [gsbSurrogate_gammaExpPrior_eq m hx0 hx1]
    have hpow_abs : |(Real.log (1 / x)) ^ m| = |(Real.log x) ^ m| := by
      rw [Real.log_div one_ne_zero hx0.ne', Real.log_one, zero_sub, neg_pow, abs_mul,
        abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hCx ⊢; rwa [hpow_abs] at hCx
  have hsand_1 : (fun x : ℝ ↦
      meanTailCount (priorMeasure (gammaExpPrior m)) gsbWeight x -
        gsbSurrogate (gammaExpPrior m) x) =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
    isBigO_meanTailCount_sub_gsbSurrogate (((Real.measurable_log.neg).pow_const m).div_const _)
      (fun _ hp ↦ gammaExpPrior_nonneg hp.1 hp.2.le) (integral_gammaExpPrior_Ioo m)
  have h1_O : (fun _ : ℝ ↦ (1 : ℝ)) =O[𝓝[>] (0 : ℝ)] (fun x : ℝ ↦ (Real.log x) ^ m) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [self_mem_nhdsWithin, tendsto_log_one_div_nhdsGT_zero.eventually_ge_atTop 1] with
      x (hx0 : 0 < x) hlogx
    rw [Real.log_div one_ne_zero hx0.ne', Real.log_one, zero_sub] at hlogx
    have hpow_ge : (1 : ℝ) ≤ |(Real.log x) ^ m| := by
      have h1 : (1 : ℝ) ≤ |-Real.log x| ^ m :=
        one_le_pow₀ (by rwa [abs_of_nonneg (zero_le_one.trans hlogx)])
      rwa [abs_neg, ← abs_pow] at h1
    rw [Real.norm_eq_abs, abs_one, Real.norm_eq_abs, one_mul]; exact hpow_ge
  exact ((hsand_1.trans h1_O).add hsur_O).congr'
    (Eventually.of_forall fun x ↦ by dsimp only [Pi.add_apply]; ring) EventuallyEq.rfl

/-- **Section 3 Theorem 2 (de Haan class membership)**: For $m \ge 1$, $\vec\nu(x)$ belongs to
de Haan's class at $0^+$ with auxiliary function $\ell(x) = (\log x)^{m + 1}$ and index
$c = (-1)^{m + 2} / (m + 1)!$. -/
theorem isDeHaanAtZero_meanTailCount_gammaExpPrior {m : ℕ} (hm : 1 ≤ m) :
    IsDeHaanAtZero (meanTailCount (priorMeasure (gammaExpPrior m)) gsbWeight)
      (fun x : ℝ ↦ (Real.log x) ^ (m + 1))
      ((-1 : ℝ) ^ (m + 2) / ((m + 1).factorial : ℝ)) := by
  let g : ℝ → ℝ := fun x ↦ (Real.log (1 / x)) ^ (m + 2) / ((m + 2).factorial : ℝ)
  have hg_deHaan : IsDeHaanAtZero g (fun x : ℝ ↦ (Real.log x) ^ (m + 1))
      ((-1 : ℝ) ^ (m + 2) / ((m + 1).factorial : ℝ)) := by
    refine ⟨isSignedSlowlyVaryingAtZero_log_pow (m + 1), fun lam hlam ↦ ?_⟩
    let C : ℝ := (1 / ((m + 2).factorial : ℝ)) * ∑ j ∈ Finset.range (m + 1),
      (((m + 2).choose j : ℕ) : ℝ) * |Real.log lam| ^ (m + 2 - j)
    have hrem_zero : Tendsto (fun x : ℝ ↦ C * |(Real.log x)⁻¹|) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa [mul_zero] using
        ((tendsto_inv_atBot_zero.comp Real.tendsto_log_nhdsGT_zero).abs).const_mul C
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [self_mem_nhdsWithin, Real.tendsto_log_nhdsGT_zero.eventually_lt_atBot (-1),
      Metric.tendsto_nhds.mp hrem_zero ε hε] with x (hx : 0 < x) hlogx hCε
    have hlog_ne : Real.log x ≠ 0 := by linarith
    have hinv_le1 : |(Real.log x)⁻¹| ≤ 1 := by
      rw [abs_inv, abs_of_neg (by linarith)]
      exact inv_le_one_iff₀.mpr (Or.inr (by linarith))
    have hfac : ((m + 2).factorial : ℝ) = ((m + 2 : ℕ) : ℝ) * ((m + 1).factorial : ℝ) := by
      rw [show m + 2 = (m + 1) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
    have hm2_ne : ((m + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm1_ne : ((m + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hbin : (Real.log x + Real.log lam) ^ (m + 2) - (Real.log x) ^ (m + 2) =
        ((m + 2 : ℕ) : ℝ) * Real.log lam * (Real.log x) ^ (m + 1) +
          ∑ j ∈ Finset.range (m + 1),
            (((m + 2).choose j : ℕ) : ℝ) * (Real.log x) ^ j * (Real.log lam) ^ (m + 2 - j) := by
      have hch : (((m + 2).choose (m + 1) : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) := by
        rw [show m + 2 = (m + 1) + 1 by omega, Nat.choose_succ_self_right]
      have hsum : ∑ j ∈ Finset.range (m + 1),
          (Real.log x) ^ j * (Real.log lam) ^ (m + 2 - j) * (((m + 2).choose j : ℕ) : ℝ) =
          ∑ j ∈ Finset.range (m + 1),
            (((m + 2).choose j : ℕ) : ℝ) * (Real.log x) ^ j * (Real.log lam) ^ (m + 2 - j) :=
        Finset.sum_congr rfl fun j _ ↦ by ring
      rw [add_pow, Finset.sum_range_succ, Finset.sum_range_succ, hch, Nat.choose_self,
        Nat.sub_self, show m + 2 - (m + 1) = 1 by omega, pow_zero, pow_one, Nat.cast_one,
        mul_one, hsum]
      ring
    have hsum_div : (∑ j ∈ Finset.range (m + 1),
        (((m + 2).choose j : ℕ) : ℝ) * (Real.log x) ^ j * (Real.log lam) ^ (m + 2 - j)) /
        (Real.log x) ^ (m + 1) =
        ∑ j ∈ Finset.range (m + 1),
          (((m + 2).choose j : ℕ) : ℝ) * (Real.log lam) ^ (m + 2 - j) *
            ((Real.log x)⁻¹) ^ (m + 1 - j) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [inv_pow, ← div_eq_mul_inv, show m + 1 = j + (m + 1 - j) by omega, pow_add,
        Nat.add_sub_cancel_left]
      have hpj : (Real.log x) ^ j ≠ 0 := pow_ne_zero j hlog_ne
      have hpr : (Real.log x) ^ (m + 1 - j) ≠ 0 := pow_ne_zero _ hlog_ne
      field_simp [hpj, hpr]
    have hquot_eq : (g (lam * x) - g x) / (Real.log x) ^ (m + 1) -
        ((-1 : ℝ) ^ (m + 2) / ((m + 1).factorial : ℝ)) * Real.log lam =
        ((-1 : ℝ) ^ (m + 2) / ((m + 2).factorial : ℝ)) *
          ∑ j ∈ Finset.range (m + 1),
            (((m + 2).choose j : ℕ) : ℝ) * (Real.log lam) ^ (m + 2 - j) *
              ((Real.log x)⁻¹) ^ (m + 1 - j) := by
      have hg_diff : g (lam * x) - g x =
          ((-1 : ℝ) ^ (m + 2) / ((m + 2).factorial : ℝ)) *
            ((Real.log x + Real.log lam) ^ (m + 2) - (Real.log x) ^ (m + 2)) := by
        dsimp only [g]
        rw [Real.log_div one_ne_zero (mul_pos hlam hx).ne', Real.log_div one_ne_zero hx.ne',
          Real.log_one, zero_sub, zero_sub, Real.log_mul hlam.ne' hx.ne',
          show -(Real.log lam + Real.log x) = (-1 : ℝ) * (Real.log x + Real.log lam) by ring,
          show -Real.log x = (-1 : ℝ) * Real.log x by ring, mul_pow, mul_pow]
        ring
      rw [hg_diff, hbin, mul_div_assoc, add_div,
        mul_div_cancel_right₀ _ (pow_ne_zero (m + 1) hlog_ne), hsum_div, hfac]
      field_simp [hm2_ne, hm1_ne]; ring
    rw [Real.dist_eq, hquot_eq, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))]
    have hsum_le : |∑ j ∈ Finset.range (m + 1),
        (((m + 2).choose j : ℕ) : ℝ) * (Real.log lam) ^ (m + 2 - j) *
          ((Real.log x)⁻¹) ^ (m + 1 - j)| ≤
        (∑ j ∈ Finset.range (m + 1),
          (((m + 2).choose j : ℕ) : ℝ) * |Real.log lam| ^ (m + 2 - j)) * |(Real.log x)⁻¹| := by
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
      have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow, abs_pow]
      have hpow_le : |(Real.log x)⁻¹| ^ (m + 1 - j) ≤ |(Real.log x)⁻¹| := by
        simpa using pow_le_pow_of_le_one (abs_nonneg _) hinv_le1 (by omega : 1 ≤ m + 1 - j)
      exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by dsimp [C]; positivity)] at hCε
    calc (1 / ((m + 2).factorial : ℝ)) * |∑ j ∈ Finset.range (m + 1),
            (((m + 2).choose j : ℕ) : ℝ) * (Real.log lam) ^ (m + 2 - j) *
              ((Real.log x)⁻¹) ^ (m + 1 - j)|
        ≤ C * |(Real.log x)⁻¹| := by
          dsimp [C]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ < ε := hCε
  have hdiff_o : (fun x : ℝ ↦
      meanTailCount (priorMeasure (gammaExpPrior m)) gsbWeight x - g x) =o[𝓝[>] (0 : ℝ)]
      (fun x : ℝ ↦ (Real.log x) ^ (m + 1)) := by
    refine (isBigO_meanTailCount_gammaExpPrior_sub hm).trans_isLittleO
      ((isLittleO_iff_tendsto' ?_).mpr ?_)
    · filter_upwards [Real.tendsto_log_nhdsGT_zero.eventually_lt_atBot (-1)] with x hx h0
      exact absurd h0 (pow_ne_zero (m + 1) (by linarith))
    · refine (tendsto_inv_atBot_zero.comp Real.tendsto_log_nhdsGT_zero).congr' ?_
      filter_upwards [Real.tendsto_log_nhdsGT_zero.eventually_lt_atBot (-1)] with x hx
      have hne : Real.log x ≠ 0 := by linarith
      dsimp only [Function.comp_apply]; rw [pow_succ]; field_simp [hne]
  exact hg_deHaan.congr_of_isLittleO hdiff_o

/-- **Section 3 Theorem 2 (`\label{th:pier2}`)**: For $m \ge 1$ and $p = e^{-X}$ with
$X \sim \mathrm{ga}(m + 1, 1)$,
$\mathrm{E}(K_n) = \frac{(\log n)^{m + 2}}{(m + 2)!} +
\gamma \frac{(\log n)^{m + 1}}{(m + 1)!} + o((\log n)^{m + 1})$ as $n \to \infty$. -/
theorem theorem_gamma_prior {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun n : ℕ ↦
      (expectedDistinct (priorMeasure (gammaExpPrior m)) gsbWeight n -
        ((Real.log (n : ℝ)) ^ (m + 2) / ((m + 2).factorial : ℝ) +
          Real.eulerMascheroniConstant *
            ((Real.log (n : ℝ)) ^ (m + 1) / ((m + 1).factorial : ℝ)))) /
        (Real.log (n : ℝ)) ^ (m + 1)) atTop (𝓝 0) := by
  have : IsProbabilityMeasure (priorMeasure (gammaExpPrior m)) :=
    isProbabilityMeasure_priorMeasure_gammaExpPrior m
  have htwo := tendsto_expectedDistinct_two_term_div measurable_gsbWeight
    (ae_gsbWeight_valid _) (Real.measurable_log.pow_const (m + 1))
    (isDeHaanAtZero_meanTailCount_gammaExpPrior hm)
  have htail_O : (fun n : ℕ ↦
      (meanTailCount (priorMeasure (gammaExpPrior m)) gsbWeight (1 / (n : ℝ)) -
        ((-1 : ℝ) ^ (m + 2) / ((m + 1).factorial : ℝ)) * Real.eulerMascheroniConstant *
          (Real.log (1 / (n : ℝ))) ^ (m + 1)) -
        ((Real.log (n : ℝ)) ^ (m + 2) / ((m + 2).factorial : ℝ) +
          Real.eulerMascheroniConstant *
            ((Real.log (n : ℝ)) ^ (m + 1) / ((m + 1).factorial : ℝ)))) =O[atTop]
      (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ m) := by
    obtain ⟨C, hC⟩ := isBigO_iff.mp
      ((isBigO_meanTailCount_gammaExpPrior_sub hm).comp_tendsto tendsto_one_div_natCast_nhdsGT_zero)
    refine isBigO_iff.mpr ⟨C, ?_⟩
    filter_upwards [eventually_ge_atTop 1, hC] with n _ hCn
    dsimp only [Function.comp_apply] at hCn
    have hlog1n : Real.log (1 / (n : ℝ)) = (-1 : ℝ) * Real.log (n : ℝ) := by
      rw [one_div, Real.log_inv]; ring
    have hsign_prod : ((-1 : ℝ) ^ (m + 2) / ((m + 1).factorial : ℝ)) *
        Real.eulerMascheroniConstant * (Real.log (1 / (n : ℝ))) ^ (m + 1) =
        -(Real.eulerMascheroniConstant *
          ((Real.log (n : ℝ)) ^ (m + 1) / ((m + 1).factorial : ℝ))) := by
      rw [hlog1n, mul_pow,
        show ((-1 : ℝ) ^ (m + 2) / ((m + 1).factorial : ℝ)) * Real.eulerMascheroniConstant *
            ((-1 : ℝ) ^ (m + 1) * (Real.log (n : ℝ)) ^ (m + 1)) =
          ((-1 : ℝ) ^ (m + 2) * (-1 : ℝ) ^ (m + 1)) *
            (Real.eulerMascheroniConstant *
              ((Real.log (n : ℝ)) ^ (m + 1) / ((m + 1).factorial : ℝ))) by ring,
        ← pow_add, show m + 2 + (m + 1) = 2 * (m + 1) + 1 by omega, pow_succ,
        pow_mul, neg_sq, one_pow]
      ring
    have hnum_eq : meanTailCount (priorMeasure (gammaExpPrior m)) gsbWeight (1 / (n : ℝ)) -
        ((-1 : ℝ) ^ (m + 2) / ((m + 1).factorial : ℝ)) * Real.eulerMascheroniConstant *
          (Real.log (1 / (n : ℝ))) ^ (m + 1) -
        ((Real.log (n : ℝ)) ^ (m + 2) / ((m + 2).factorial : ℝ) +
          Real.eulerMascheroniConstant *
            ((Real.log (n : ℝ)) ^ (m + 1) / ((m + 1).factorial : ℝ))) =
        meanTailCount (priorMeasure (gammaExpPrior m)) gsbWeight (1 / (n : ℝ)) -
          (Real.log (1 / (1 / (n : ℝ)))) ^ (m + 2) / ((m + 2).factorial : ℝ) := by
      rw [hsign_prod, one_div_one_div]; ring
    have hden_abs : |Real.log (1 / (n : ℝ)) ^ m| = |Real.log (n : ℝ) ^ m| := by
      rw [hlog1n, mul_pow, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hnum_eq]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hden_abs] at hCn; exact hCn
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have htail_div_zero : Tendsto (fun n : ℕ ↦
      ((meanTailCount (priorMeasure (gammaExpPrior m)) gsbWeight (1 / (n : ℝ)) -
        ((-1 : ℝ) ^ (m + 2) / ((m + 1).factorial : ℝ)) * Real.eulerMascheroniConstant *
          (Real.log (1 / (n : ℝ))) ^ (m + 1)) -
        ((Real.log (n : ℝ)) ^ (m + 2) / ((m + 2).factorial : ℝ) +
          Real.eulerMascheroniConstant *
            ((Real.log (n : ℝ)) ^ (m + 1) / ((m + 1).factorial : ℝ)))) /
        (Real.log (n : ℝ)) ^ (m + 1)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ m / (Real.log (n : ℝ)) ^ (m + 1))
        atTop (𝓝 0) := by
      refine (tendsto_inv_atTop_zero.comp hlog_top).congr' ?_
      filter_upwards [hlog_top.eventually_gt_atTop 1] with n hn
      have hne : Real.log (n : ℝ) ≠ 0 := by linarith
      dsimp only [Function.comp_apply]
      rw [pow_succ, div_mul_eq_div_div, div_self (pow_ne_zero m hne), one_div]
    have hpow_o : (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ m) =o[atTop]
        (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (m + 1)) := by
      refine (isLittleO_iff_tendsto' ?_).mpr hinv
      filter_upwards [hlog_top.eventually_gt_atTop 1] with n hn h0
      exact absurd h0 (pow_ne_zero (m + 1) (by linarith))
    refine (isLittleO_iff_tendsto' ?_).mp (htail_O.trans_isLittleO hpow_o)
    filter_upwards [hlog_top.eventually_gt_atTop 1] with n hn h0
    exact absurd h0 (pow_ne_zero (m + 1) (by linarith))
  have hcomb := (htwo.const_mul ((-1 : ℝ) ^ (m + 1))).add htail_div_zero
  rw [mul_zero, add_zero] at hcomb; refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n _
  have hs_ne : (-1 : ℝ) ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) (by norm_num)
  have hlog_pow : Real.log (1 / (n : ℝ)) ^ (m + 1) =
      (-1 : ℝ) ^ (m + 1) * (Real.log (n : ℝ)) ^ (m + 1) := by rw [one_div, Real.log_inv, neg_pow]
  rw [hlog_pow, ← mul_div_assoc, mul_div_mul_left _ _ hs_ne, ← add_div, sub_add_sub_cancel]

/-- Little-$o$ form of Theorem 2 for $m \ge 1$. -/
theorem isLittleO_expectedDistinct_gammaExpPrior {m : ℕ} (hm : 1 ≤ m) :
    (fun n : ℕ ↦ expectedDistinct (priorMeasure (gammaExpPrior m)) gsbWeight n -
      ((Real.log (n : ℝ)) ^ (m + 2) / ((m + 2).factorial : ℝ) +
        Real.eulerMascheroniConstant *
          ((Real.log (n : ℝ)) ^ (m + 1) / ((m + 1).factorial : ℝ)))) =o[atTop]
      (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (m + 1)) := by
  refine (isLittleO_iff_tendsto' ?_).mpr (theorem_gamma_prior hm)
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog_top.eventually_gt_atTop 1] with n hn h0
  exact absurd h0 (pow_ne_zero (m + 1) (by linarith))

/-- **Section 3 Example 2 (`\label{example:1}`)**: For $\pi(p) = -\log p$ ($m = 1$),
$\mathrm{E}(K_n) = \frac{1}{6}(\log n)^3 + \frac{1}{2}\gamma (\log n)^2 + o((\log n)^2)$ as
$n \to \infty$. -/
theorem example_gamma_two_prior :
    Tendsto (fun n : ℕ ↦ (expectedDistinct (priorMeasure (gammaExpPrior 1)) gsbWeight n -
      ((1 / 6) * (Real.log (n : ℝ)) ^ 3 + (1 / 2) * Real.eulerMascheroniConstant *
        (Real.log (n : ℝ)) ^ 2)) / (Real.log (n : ℝ)) ^ 2) atTop (𝓝 0) := by
  refine (theorem_gamma_prior (m := 1) le_rfl).congr fun n ↦ ?_
  norm_num [Nat.factorial]; ring

/-- General gamma-transformed density $\pi_\rho(p) = (-\log p)^\rho / \Gamma(\rho + 1)$ on
$(0, 1)$ for $\rho > -1$. -/
@[expose] noncomputable def gammaExpPriorReal (ρ : ℝ) (p : ℝ) : ℝ :=
  (-Real.log p) ^ ρ / Real.Gamma (ρ + 1)

/-- Definitional unfolding of `gammaExpPriorReal`. -/
lemma gammaExpPriorReal_def (ρ : ℝ) (p : ℝ) :
    gammaExpPriorReal ρ p = (-Real.log p) ^ ρ / Real.Gamma (ρ + 1) := rfl

private lemma gammaExpPriorReal_nonneg {ρ p : ℝ} (hρ : -1 < ρ) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    0 ≤ gammaExpPriorReal ρ p := by
  rw [gammaExpPriorReal_def]
  exact div_nonneg (Real.rpow_nonneg (neg_nonneg.mpr (Real.log_nonpos hp0.le hp1)) ρ)
    (Real.Gamma_pos_of_pos (by linarith)).le

/-- Normalization $\int_0^1 \frac{(-\log p)^\rho}{\Gamma(\rho + 1)}\,\mathrm{d}p = 1$ for
$\rho > -1$. -/
theorem integral_gammaExpPriorReal_Ioo {ρ : ℝ} (hρ : -1 < ρ) :
    (∫ p in Ioo (0 : ℝ) 1, gammaExpPriorReal ρ p) = 1 := by
  have hρ1 : 0 < ρ + 1 := by linarith
  rw [← exp_neg_image_Ioi, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun t _ ↦ exp_neg_hasDerivWithinAt t) exp_neg_injOn]
  have hcongr : (∫ t in Ioi (0 : ℝ), |(-Real.exp (-t))| • gammaExpPriorReal ρ (Real.exp (-t))) =
      (Real.Gamma (ρ + 1))⁻¹ * ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ ((ρ + 1) - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [abs_neg, abs_of_pos (Real.exp_pos (-t)), smul_eq_mul, gammaExpPriorReal_def, Real.log_exp,
      neg_neg, add_sub_cancel_right]; ring
  rw [hcongr, ← Real.Gamma_eq_integral hρ1, inv_mul_cancel₀ (Real.Gamma_pos_of_pos hρ1).ne']

/-- `priorMeasure (gammaExpPriorReal ρ)` is a probability measure for every $\rho > -1$. -/
theorem isProbabilityMeasure_priorMeasure_gammaExpPriorReal {ρ : ℝ} (hρ : -1 < ρ) :
    IsProbabilityMeasure (priorMeasure (gammaExpPriorReal ρ)) :=
  isProbabilityMeasure_priorMeasure
    (fun _ hp ↦ gammaExpPriorReal_nonneg hρ hp.1 hp.2.le) (integral_gammaExpPriorReal_Ioo hρ)

/-- **Section 3 Remark 2 (tail equivalence)**: For $\rho > -1$,
$\vec\nu(x) \sim \frac{(\log(1 / x))^{\rho + 2}}{\Gamma(\rho + 3)}$ as $x \to 0^+$. -/
theorem isEquivalent_meanTailCount_gammaExpPriorReal {ρ : ℝ} (hρ : -1 < ρ) :
    (fun x : ℝ ↦ meanTailCount (priorMeasure (gammaExpPriorReal ρ)) gsbWeight x) ~[𝓝[>] (0 : ℝ)]
      (fun x : ℝ ↦ (Real.log (1 / x)) ^ (ρ + 2) / Real.Gamma (ρ + 3)) := by
  have hρ2 : 0 < ρ + 2 := by linarith
  have hG3 : 0 < Real.Gamma (ρ + 3) := Real.Gamma_pos_of_pos (by linarith)
  have hquot_y : Tendsto (fun y : ℝ ↦
      (∫ t in (0 : ℝ)..y, (y - t) * (t ^ ρ / Real.Gamma (ρ + 1)) * gsbKernel t) /
        (y ^ (ρ + 2) / Real.Gamma (ρ + 3))) atTop (𝓝 1) := by
    have hmul :=
      ((tendsto_integral_rpow_mul_gsbKernel_div hρ).mul tendsto_gsbKernel_atTop).const_mul
        (Real.Gamma (ρ + 3))
    rw [mul_one, mul_one_div_cancel hG3.ne'] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have hker_ne : gsbKernel y ≠ 0 := (gsbKernel_pos hy).ne'
    field_simp [hker_ne, hG3.ne']
  have hsur_eq : (fun x : ℝ ↦ gsbSurrogate (gammaExpPriorReal ρ) x) ~[𝓝[>] (0 : ℝ)]
      (fun x : ℝ ↦ (Real.log (1 / x)) ^ (ρ + 2) / Real.Gamma (ρ + 3)) := by
    refine (isEquivalent_iff_tendsto_one ?_).mpr ?_
    · filter_upwards [tendsto_log_one_div_nhdsGT_zero.eventually_gt_atTop 1] with x hx
      exact (div_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hx) _) hG3).ne'
    · refine (hquot_y.comp tendsto_log_one_div_nhdsGT_zero).congr' ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds zero_lt_one)] with
        x (hx0 : 0 < x) hx1
      dsimp only [Function.comp_apply, Pi.div_apply]
      rw [gsbSurrogate_eq_integral_gsbKernel _ hx0 hx1]
      congr 1
      exact intervalIntegral.integral_congr fun t _ ↦ by
        rw [gammaExpPriorReal_def, Real.log_exp, neg_neg]
  have hsand_1 : (fun x : ℝ ↦
      meanTailCount (priorMeasure (gammaExpPriorReal ρ)) gsbWeight x -
        gsbSurrogate (gammaExpPriorReal ρ) x) =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
    isBigO_meanTailCount_sub_gsbSurrogate (((Real.measurable_log.neg).pow_const ρ).div_const _)
      (fun _ hp ↦ gammaExpPriorReal_nonneg hρ hp.1 hp.2.le) (integral_gammaExpPriorReal_Ioo hρ)
  have hdenom_top : Tendsto (fun x : ℝ ↦ (Real.log (1 / x)) ^ (ρ + 2) / Real.Gamma (ρ + 3))
      (𝓝[>] (0 : ℝ)) atTop :=
    ((tendsto_rpow_atTop hρ2).comp tendsto_log_one_div_nhdsGT_zero).atTop_div_const hG3
  have h1_o : (fun _ : ℝ ↦ (1 : ℝ)) =o[𝓝[>] (0 : ℝ)]
      (fun x : ℝ ↦ (Real.log (1 / x)) ^ (ρ + 2) / Real.Gamma (ρ + 3)) := by
    refine (isLittleO_iff_tendsto' ?_).mpr
      ((tendsto_inv_atTop_zero.comp hdenom_top).congr fun x ↦ (one_div _).symm)
    filter_upwards [hdenom_top.eventually_gt_atTop 1] with x hx h0; linarith
  exact (((hsand_1.trans_isLittleO h1_o).add hsur_eq.isLittleO).congr'
    (Eventually.of_forall fun _ ↦ by dsimp only [Pi.add_apply, Pi.sub_apply]; ring)
    EventuallyEq.rfl).isEquivalent

/-- **Section 3 Remark 2 (`\label{sec:3}`)**: For $\rho > -1$ and $p = e^{-X}$ with
$X \sim \mathrm{ga}(1 + \rho, 1)$,
$\mathrm{E}(K_n) \sim \frac{(\log n)^{\rho + 2}}{\Gamma(\rho + 3)}$ as $n \to \infty$. -/
theorem remark_gamma_prior_real {ρ : ℝ} (hρ : -1 < ρ) :
    (fun n : ℕ ↦ expectedDistinct (priorMeasure (gammaExpPriorReal ρ)) gsbWeight n) ~[atTop]
      (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (ρ + 2) / Real.Gamma (ρ + 3)) := by
  have : IsProbabilityMeasure (priorMeasure (gammaExpPriorReal ρ)) :=
    isProbabilityMeasure_priorMeasure_gammaExpPriorReal hρ
  have hG3 : 0 < Real.Gamma (ρ + 3) := Real.Gamma_pos_of_pos (by linarith)
  have hL : IsSlowlyVarying (fun u : ℝ ↦ (Real.log u) ^ (ρ + 2) * (Real.Gamma (ρ + 3))⁻¹) :=
    (isSlowlyVarying_log.rpow_const (ρ + 2)).mul (isSlowlyVarying_const (inv_pos.mpr hG3))
  have hsv_rhs : IsSlowlyVaryingAtZero
      (fun x : ℝ ↦ (Real.log (1 / x)) ^ (ρ + 2) / Real.Gamma (ρ + 3)) := by
    refine (isSlowlyVarying_iff_isSlowlyVaryingAtZero_inv.mp hL).congr ?_
    filter_upwards [self_mem_nhdsWithin] with x _; rw [one_div, div_eq_mul_inv]
  have hsv_tail : IsSlowlyVaryingAtZero
      (meanTailCount (priorMeasure (gammaExpPriorReal ρ)) gsbWeight) := by
    have heq_inv := (isEquivalent_meanTailCount_gammaExpPriorReal hρ).comp_tendsto
      tendsto_inv_atTop_nhdsGT_zero
    have hL_inv : IsSlowlyVarying
        (fun u : ℝ ↦ (Real.log (1 / u⁻¹)) ^ (ρ + 2) / Real.Gamma (ρ + 3)) :=
      (isSlowlyVaryingAtZero_iff_isSlowlyVarying_inv.mp hsv_rhs).congr
        (Eventually.of_forall fun _ ↦ rfl)
    exact isSlowlyVaryingAtZero_iff_isSlowlyVarying_inv.mpr (hL_inv.of_isEquivalent heq_inv)
  have hkarlin := karlin_isEquivalent_expectedDistinct measurable_gsbWeight
    (ae_gsbWeight_valid _) hsv_tail
  have hcomp := (isEquivalent_meanTailCount_gammaExpPriorReal hρ).comp_tendsto
    tendsto_one_div_natCast_nhdsGT_zero
  refine hkarlin.trans (hcomp.congr_right ?_)
  filter_upwards [eventually_ge_atTop 1] with n _; simp only [Function.comp_apply, one_div_one_div]

end Papers.arxiv_2101_07607
