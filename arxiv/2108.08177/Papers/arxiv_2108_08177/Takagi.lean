module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinghui Liu, Zhiyi Tang, "A note on
   circular wirelength for hypercubes", arXiv:2108.08177, https://arxiv.org/abs/2108.08177, DOI:
   https://doi.org/10.1007/s10473-023-0223-3. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
- Authors: Qinghui Liu, Zhiyi Tang
- Title: "A note on circular wirelength for hypercubes"
- Source: arXiv:2108.08177 (v1), https://arxiv.org/abs/2108.08177
  (published DOI: 10.1007/s10473-023-0223-3)
- Copyright: Copyright (c) 2021 Qinghui Liu, Zhiyi Tang (retained under CC BY 4.0)
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer: Provided without warranties of any kind (see CC BY 4.0 Section 5,
  Disclaimer of Warranties and Limitation of Liability).
- Modifications: This Lean 4 formalization is an AI-generated adaptation modified
  from the arXiv preprint above.
- Non-endorsement: Nothing in this formalization implies endorsement by the
  original authors or licensors.
-/

public import PaperLib.Analysis.Convex.TakagiFunction

/-!
# Takagi Partial Sums and Guu's Bivariate Inequalities

This module formalizes the analytic machinery from Section 3 and Section 4 of Qinghui Liu and
Zhiyi Tang, *"A note on circular wirelength for hypercubes"* (`arXiv:2108.08177v1`), connecting
the recursive Takagi increments $\Delta_n(x)$, the Takagi series $T(x)$, and its finite partial
sums $m_n(x)$ to Guu's quadratic $f(x)$, the dyadic sequences $y_n$ and $p_n$, and Guu's
bivariate lower-bound family $a_n(x, y)$.

## Main declarations

* `Papers.arxiv_2108_08177.takagiDelta`: the recursive Takagi increments $\Delta_n(x)$ with
  $\Delta_0(x) = 0$, $\Delta_1(x) = 1/2 - |x - 1/2|$, and
  $\Delta_{n+2}(x) = \Delta_{n+1}(2x - \lfloor 2x \rfloor)/2$, bridged on $[0, 1]$ to
  `Real.distToInt` via `Papers.arxiv_2108_08177.takagiDelta_eq_distToInt_div_two_pow`.
* `Papers.arxiv_2108_08177.takagiSum`: the Takagi series
  $T(x) = \sum_{i=0}^\infty \Delta_{i+1}(x)$, identified on $[0, 1]$ with $\frac{1}{2} T_1(x)$
  (`Real.takagiT 1`, via `Papers.arxiv_2108_08177.takagiSum_eq_half_takagiT`), together with
  continuity, reflection symmetry, and the doubling functional equation
  `Papers.arxiv_2108_08177.takagiSum_two_mul`.
* `Papers.arxiv_2108_08177.takagiPartial`: the $n$-th Takagi partial sum
  $m_n(x) = \sum_{i=1}^n \Delta_i(x)$, with monotonicity, reflection symmetry, doubling identity
  `Papers.arxiv_2108_08177.takagiPartial_two_mul`, dyadic stabilization
  `Papers.arxiv_2108_08177.takagiPartial_dyadic_add`, piecewise affine linearity on dyadic
  intervals `Papers.arxiv_2108_08177.takagiPartial_affine_on_dyadic`, and the $[1/4, 1/2]$ lower
  bound `Papers.arxiv_2108_08177.takagiPartial_ge_half_on_Icc`.
* `Papers.arxiv_2108_08177.guuQuadratic`: Guu's quadratic
  $f(x) = 3/4 - \frac{64}{7}(x - 1/2)^2$, with symmetry, global upper bound $3/4$, negativity on
  $(-\infty, 1/5]$, monotonicity on $(-\infty, 1/2]$, and the symmetric difference inequality
  `Papers.arxiv_2108_08177.guuQuadratic_sub_add_add_ge`.
* `Papers.arxiv_2108_08177.guuY`, `Papers.arxiv_2108_08177.guuP`: the dyadic sequences
  $y_n = \lceil 2^n / 24 \rceil / 2^n$ and $p_n = 1/2 - y_n$, explicit formulas for
  $\lceil 2^n / 24 \rceil$ by parity, odd-index coincidence, even-index step $2^{-N}$, exact
  evaluations `Papers.arxiv_2108_08177.takagiPartial_guuY_and_guuP`, and constant/lower bounds
  on $[p_{N-2}, p_N]$ (`Papers.arxiv_2108_08177.takagiPartial_eq_five_eighths_on_Icc`,
  `Papers.arxiv_2108_08177.five_eighths_le_takagiPartial_on_Icc`).
* `Papers.arxiv_2108_08177.guuBivar`: Guu's bivariate function
  $a_n(x, y) = m_n(y) + m_n(x - y) - 2y$, with monotonicity in $n$, dyadic stabilization, and the
  four-corner dyadic-square minimum bound `Papers.arxiv_2108_08177.guuBivar_ge_min_corners`.

## Source correspondence

Read against `cwl-2021.tex` (`arXiv:2108.08177v1`, Section 3 and Section 4):
* Section 3, Takagi increments and series: `Papers.arxiv_2108_08177.takagiDelta`,
  `Papers.arxiv_2108_08177.takagiDelta_dyadic_eq_zero`,
  `Papers.arxiv_2108_08177.takagiSum`, Lemma 3.1 (`\label{mproperty}`:
  `Papers.arxiv_2108_08177.takagiSum_one_sub`,
  `Papers.arxiv_2108_08177.takagiSum_two_mul`).
* Section 3, partial sums `\eqref{mn(x)}` and `\eqref{m_n(x)}`:
  `Papers.arxiv_2108_08177.takagiPartial`,
  `Papers.arxiv_2108_08177.takagiPartial_one_sub`,
  `Papers.arxiv_2108_08177.takagiPartial_two_mul`,
  `Papers.arxiv_2108_08177.takagiPartial_dyadic_add`,
  `Papers.arxiv_2108_08177.takagiSum_dyadic_eq_takagiPartial`,
  `Papers.arxiv_2108_08177.takagiPartial_affine_on_dyadic`.
* Section 4, proof of Lemma 4.1:
  `Papers.arxiv_2108_08177.takagiPartial_ge_half_on_Icc`.
* Section 1 `\eqref{f-def}` and Section 4 Lemma 4.3:
  `Papers.arxiv_2108_08177.guuQuadratic`,
  `Papers.arxiv_2108_08177.guuQuadratic_neg_of_le_one_fifth`,
  `Papers.arxiv_2108_08177.guuQuadratic_monoOn_Iic_half`,
  `Papers.arxiv_2108_08177.guuQuadratic_sub_add_add_ge`.
* Section 4, Corollary 4.5 (`\label{15.2}`, `\eqref{ypdef}`) and Lemma 4.6 (`\label{15.3}`,
  `\eqref{pnodd}`, `\eqref{pnd}`): `Papers.arxiv_2108_08177.guuY`,
  `Papers.arxiv_2108_08177.guuP`,
  `Papers.arxiv_2108_08177.natCeil_two_pow_div_twentyFour_of_even`,
  `Papers.arxiv_2108_08177.natCeil_two_pow_div_twentyFour_of_odd`,
  `Papers.arxiv_2108_08177.guuP_eq_sub_one_of_odd`,
  `Papers.arxiv_2108_08177.guuP_sub_guuP_sub_two_of_even`,
  `Papers.arxiv_2108_08177.takagiPartial_guuY_and_guuP`,
  `Papers.arxiv_2108_08177.takagiPartial_guuP_of_le`,
  `Papers.arxiv_2108_08177.takagiPartial_eq_five_eighths_on_Icc`,
  `Papers.arxiv_2108_08177.five_eighths_le_takagiPartial_on_Icc`.
* Section 4, `\eqref{andef}` and `\eqref{square}`: `Papers.arxiv_2108_08177.guuBivar`,
  `Papers.arxiv_2108_08177.guuBivar_mono`,
  `Papers.arxiv_2108_08177.guuBivar_dyadic_add`,
  `Papers.arxiv_2108_08177.guuBivar_ge_min_corners`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_08177

open Real
open scoped BigOperators

private lemma two_pow_eq_mul_sub {n k : ℕ} (hk : k ≤ n) :
    (2 : ℝ) ^ n = (2 : ℝ) ^ k * (2 : ℝ) ^ (n - k) := by
  conv_lhs => rw [← Nat.add_sub_of_le hk, pow_add]

private lemma nat_two_pow_eq_mul_sub {n k : ℕ} (hk : k ≤ n) :
    2 ^ n = 2 ^ k * 2 ^ (n - k) := by
  conv_lhs => rw [← Nat.add_sub_of_le hk, pow_add]

/-! ### Takagi increments `takagiDelta` -/

/-- Recursive Takagi increment $\Delta_n(x)$, equal to $0$ at $n = 0$, $1/2 - |x - 1/2|$ at
$n = 1$, and $\Delta_{n+1}(2x - \lfloor 2x \rfloor) / 2$ at index $n + 2$. -/
noncomputable def takagiDelta : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ 0
  | 1 => fun x ↦ 1 / 2 - |x - 1 / 2|
  | n + 2 => fun x ↦ takagiDelta (n + 1) (2 * x - ⌊2 * x⌋) / 2

@[simp, grind =]
theorem takagiDelta_zero (x : ℝ) : takagiDelta 0 x = 0 := by rfl

@[simp, grind =]
theorem takagiDelta_one (x : ℝ) : takagiDelta 1 x = 1 / 2 - |x - 1 / 2| := by rfl

@[simp, grind =]
theorem takagiDelta_succ_succ (n : ℕ) (x : ℝ) :
    takagiDelta (n + 2) x = takagiDelta (n + 1) (2 * x - ⌊2 * x⌋) / 2 := by rfl

private lemma takagiDelta_one_eq_distToInt {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    takagiDelta 1 x = distToInt x := by
  rw [takagiDelta_one]
  rcases le_or_gt x (1 / 2) with h | h
  · rw [distToInt_eq_of_mem_Icc_zero_half ⟨hx.1, h⟩, abs_of_nonpos (by linarith)]; ring
  · rw [distToInt_eq_of_mem_Icc_half_one ⟨h.le, hx.2⟩, abs_of_pos (by linarith)]; ring

private lemma takagiDelta_succ_eq_distToInt_aux :
    ∀ (m : ℕ) {x : ℝ}, x ∈ Set.Icc (0 : ℝ) 1 →
      takagiDelta (m + 1) x = distToInt ((2 : ℝ) ^ m * x) / (2 : ℝ) ^ m
  | 0, _, hx => by simpa only [pow_zero, one_mul, div_one] using takagiDelta_one_eq_distToInt hx
  | m + 1, x, _ => by
    have hy : 2 * x - (⌊2 * x⌋ : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le (2 * x)), by linarith [Int.lt_floor_add_one (2 * x)]⟩
    rw [takagiDelta_succ_succ, takagiDelta_succ_eq_distToInt_aux m hy, div_div, ← pow_succ]
    congr 1
    have harg : (2 : ℝ) ^ m * (2 * x - (⌊2 * x⌋ : ℝ)) =
        (2 : ℝ) ^ (m + 1) * x + ((-((2 : ℤ) ^ m * ⌊2 * x⌋) : ℤ) : ℝ) := by
      push_cast; rw [pow_succ]; ring
    rw [harg, distToInt_add_intCast]

/-- For `1 ≤ n` and `x ∈ [0, 1]`, `takagiDelta n x = distToInt (2 ^ (n - 1) * x) / 2 ^ (n - 1)`. -/
theorem takagiDelta_eq_distToInt_div_two_pow {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    takagiDelta n x = distToInt (2 ^ (n - 1) * x) / 2 ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa only [Nat.add_sub_cancel] using takagiDelta_succ_eq_distToInt_aux m hx

/-- On `[0, 1]`, every Takagi increment `takagiDelta n x` is nonnegative. -/
theorem takagiDelta_nonneg {n : ℕ} {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ takagiDelta n x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [takagiDelta_eq_distToInt_div_two_pow hn hx]
    exact div_nonneg (distToInt_nonneg _) (by positivity)

/-- Reflection symmetry of `takagiDelta n` on `[0, 1]`:
`takagiDelta n (1 - x) = takagiDelta n x`. -/
theorem takagiDelta_one_sub {n : ℕ} {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    takagiDelta n (1 - x) = takagiDelta n x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hx' : 1 - x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    rw [takagiDelta_eq_distToInt_div_two_pow hn hx', takagiDelta_eq_distToInt_div_two_pow hn hx]
    congr 1
    have harg : (2 : ℝ) ^ (n - 1) * (1 - x) =
        -((2 : ℝ) ^ (n - 1) * x) + (((2 ^ (n - 1) : ℕ) : ℤ) : ℝ) := by push_cast; ring
    rw [harg, distToInt_add_intCast, distToInt_neg]

private lemma dyadic_mem_Icc_zero_one {n k : ℕ} (hk : k ≤ 2 ^ n) :
    (k : ℝ) / 2 ^ n ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast hk)⟩

/-- Dyadic vanishing of Takagi increments: for `k ≤ 2 ^ n` and `1 ≤ j`,
`takagiDelta (n + j) (k / 2 ^ n) = 0`. -/
theorem takagiDelta_dyadic_eq_zero {n k j : ℕ} (hk : k ≤ 2 ^ n) (hj : 1 ≤ j) :
    takagiDelta (n + j) ((k : ℝ) / 2 ^ n) = 0 := by
  rw [takagiDelta_eq_distToInt_div_two_pow (by omega) (dyadic_mem_Icc_zero_one hk)]
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  have harg : (2 : ℝ) ^ (n + j - 1) * ((k : ℝ) / 2 ^ n) =
      (((2 ^ (j - 1) * k : ℕ) : ℤ) : ℝ) := by
    rw [show n + j - 1 = n + (j - 1) by omega, pow_add]; push_cast; field_simp [h2n]
  rw [harg, distToInt_intCast, zero_div]

/-! ### The Takagi series `takagiSum` -/

/-- The Takagi series $T(x) = \sum_{i=0}^\infty \Delta_{i+1}(x)$. -/
noncomputable def takagiSum (x : ℝ) : ℝ := ∑' i : ℕ, takagiDelta (i + 1) x

/-- Definitional unfolding lemma for `Papers.arxiv_2108_08177.takagiSum`. -/
theorem takagiSum_def (x : ℝ) : takagiSum x = ∑' i : ℕ, takagiDelta (i + 1) x := by rfl

private lemma takagiDelta_succ_eq_half_takagiT_term (i : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    takagiDelta (i + 1) x =
      (1 / 2 : ℝ) * ((2 * distToInt ((2 : ℝ) ^ i * x)) ^ (1 : ℝ) / (2 : ℝ) ^ i) := by
  rw [takagiDelta_succ_eq_distToInt_aux i hx, rpow_one]; ring

/-- For `x ∈ [0, 1]`, the series `fun i ↦ takagiDelta (i + 1) x` is summable. -/
theorem summable_takagiDelta {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Summable (fun i : ℕ ↦ takagiDelta (i + 1) x) :=
  ((summable_takagiT_term (q := 1) zero_le_one x).mul_left (1 / 2 : ℝ)).congr
    fun i ↦ (takagiDelta_succ_eq_half_takagiT_term i hx).symm

/-- On `[0, 1]`, `takagiSum x` equals `(1 / 2) * Real.takagiT 1 x`. -/
theorem takagiSum_eq_half_takagiT {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    takagiSum x = (1 / 2) * takagiT 1 x := by
  rw [takagiSum_def, takagiT_def, ← tsum_mul_left]
  exact tsum_congr fun i ↦ takagiDelta_succ_eq_half_takagiT_term i hx

/-- `Papers.arxiv_2108_08177.takagiSum` is continuous on `[0, 1]`. -/
theorem continuousOn_takagiSum : ContinuousOn takagiSum (Set.Icc 0 1) :=
  ((continuous_const (y := (1 / 2 : ℝ)).mul
    (continuous_takagiT zero_le_one)).continuousOn).congr fun _ hx ↦ takagiSum_eq_half_takagiT hx

/-- Reflection symmetry of `takagiSum` on `[0, 1]`: `takagiSum (1 - x) = takagiSum x`. -/
theorem takagiSum_one_sub {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    takagiSum (1 - x) = takagiSum x := by
  rw [takagiSum_eq_half_takagiT ⟨by linarith [hx.2], by linarith [hx.1]⟩,
    takagiSum_eq_half_takagiT hx, takagiT_one_sub]

/-- Doubling functional equation for `takagiSum` on `[0, 1 / 2]`:
`takagiSum (2 * x) = 2 * (takagiSum x - x)`. -/
theorem takagiSum_two_mul {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    takagiSum (2 * x) = 2 * (takagiSum x - x) := by
  rw [takagiSum_eq_half_takagiT ⟨hx.1, by linarith [hx.2]⟩,
    takagiSum_eq_half_takagiT ⟨by linarith [hx.1], by linarith [hx.2]⟩,
    takagiT_eq_add_half zero_le_one x, rpow_one, distToInt_eq_of_mem_Icc_zero_half hx]
  ring

/-! ### Takagi partial sums `takagiPartial` -/

/-- The $n$-th Takagi partial sum $m_n(x) = \sum_{i=1}^n \Delta_i(x)$. -/
noncomputable def takagiPartial (n : ℕ) (x : ℝ) : ℝ := ∑ i ∈ Finset.Icc 1 n, takagiDelta i x

/-- Definitional unfolding lemma for `Papers.arxiv_2108_08177.takagiPartial`. -/
theorem takagiPartial_def (n : ℕ) (x : ℝ) :
    takagiPartial n x = ∑ i ∈ Finset.Icc 1 n, takagiDelta i x := by rfl

@[simp, grind =]
theorem takagiPartial_zero (x : ℝ) : takagiPartial 0 x = 0 := by simp [takagiPartial_def]

/-- Step recurrence `takagiPartial (n + 1) x = takagiPartial n x + takagiDelta (n + 1) x`. -/
theorem takagiPartial_succ (n : ℕ) (x : ℝ) :
    takagiPartial (n + 1) x = takagiPartial n x + takagiDelta (n + 1) x := by
  rw [takagiPartial_def, takagiPartial_def, Finset.sum_Icc_succ_top (Nat.le_add_left 1 n)]

/-- On `[0, 1]`, `takagiPartial n x` is nonnegative for every `n : ℕ`. -/
theorem takagiPartial_nonneg {n : ℕ} {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ takagiPartial n x :=
  Finset.sum_nonneg fun _ _ ↦ takagiDelta_nonneg hx

/-- Monotonicity of `takagiPartial` in the truncation index `n` for `x ∈ [0, 1]`. -/
theorem takagiPartial_mono {m n : ℕ} (hmn : m ≤ n) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    takagiPartial m x ≤ takagiPartial n x :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hmn)
    fun _ _ _ ↦ takagiDelta_nonneg hx

/-- Reflection symmetry of `takagiPartial n` on `[0, 1]`:
`takagiPartial n (1 - x) = takagiPartial n x`. -/
theorem takagiPartial_one_sub {n : ℕ} {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    takagiPartial n (1 - x) = takagiPartial n x :=
  Finset.sum_congr rfl fun _ _ ↦ takagiDelta_one_sub hx

private lemma takagiPartial_succ_two_mul_aux :
    ∀ (m : ℕ) {x : ℝ}, x ∈ Set.Icc (0 : ℝ) (1 / 2) →
      takagiPartial m (2 * x) = 2 * (takagiPartial (m + 1) x - x)
  | 0, x, hx => by
    rw [takagiPartial_zero, takagiPartial_succ, takagiPartial_zero, zero_add,
      takagiDelta_one_eq_distToInt ⟨hx.1, by linarith [hx.2]⟩,
      distToInt_eq_of_mem_Icc_zero_half hx]
    ring
  | m + 1, x, hx => by
    rw [takagiPartial_succ m (2 * x), takagiPartial_succ_two_mul_aux m hx,
      takagiPartial_succ (m + 1) x,
      takagiDelta_succ_eq_distToInt_aux (m + 1) ⟨hx.1, by linarith [hx.2]⟩,
      takagiDelta_succ_eq_distToInt_aux m ⟨by linarith [hx.1], by linarith [hx.2]⟩,
      show (2 : ℝ) ^ (m + 1) * x = (2 : ℝ) ^ m * (2 * x) by rw [pow_succ]; ring, pow_succ]
    ring

/-- Doubling identity for `takagiPartial`: for `1 ≤ n` and `x ∈ [0, 1 / 2]`,
`takagiPartial (n - 1) (2 * x) = 2 * (takagiPartial n x - x)`. -/
theorem takagiPartial_two_mul {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    takagiPartial (n - 1) (2 * x) = 2 * (takagiPartial n x - x) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa only [Nat.add_sub_cancel] using takagiPartial_succ_two_mul_aux m hx

/-- Dyadic stabilization of `takagiPartial`: for `k ≤ 2 ^ n`, adding extra terms beyond `n` leaves
`takagiPartial` unchanged at `k / 2 ^ n`. -/
theorem takagiPartial_dyadic_add {n d k : ℕ} (hk : k ≤ 2 ^ n) :
    takagiPartial (n + d) ((k : ℝ) / 2 ^ n) = takagiPartial n ((k : ℝ) / 2 ^ n) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Nat.add_succ, takagiPartial_succ, ih, Nat.add_assoc,
      takagiDelta_dyadic_eq_zero hk (by omega), add_zero]

private lemma takagiPartial_eq_sum_range (n : ℕ) (x : ℝ) :
    takagiPartial n x = ∑ i ∈ Finset.range n, takagiDelta (i + 1) x := by
  induction n with
  | zero => simp
  | succ n ih => rw [takagiPartial_succ, ih, Finset.sum_range_succ]

/-- At any dyadic rational `k / 2 ^ n` with `k ≤ 2 ^ n`, `takagiSum` agrees with
`takagiPartial n`. -/
theorem takagiSum_dyadic_eq_takagiPartial {n k : ℕ} (hk : k ≤ 2 ^ n) :
    takagiSum ((k : ℝ) / 2 ^ n) = takagiPartial n ((k : ℝ) / 2 ^ n) := by
  rw [takagiSum_def, ← (summable_takagiDelta (dyadic_mem_Icc_zero_one hk)).sum_add_tsum_nat_add n,
    takagiPartial_eq_sum_range]
  have hzero : ∀ i : ℕ, takagiDelta (i + n + 1) ((k : ℝ) / 2 ^ n) = 0 := fun i ↦ by
    rw [show i + n + 1 = n + (i + 1) by omega]
    exact takagiDelta_dyadic_eq_zero hk (Nat.le_add_left 1 i)
  simp_rw [hzero, tsum_zero, add_zero]

/-! ### Dyadic piecewise affine linearity of `takagiPartial` -/

private lemma distToInt_affine_on_half_int_Icc (q : ℕ) {u v t : ℝ}
    (hu : u ∈ Set.Icc ((q : ℝ) / 2) (((q + 1 : ℕ) : ℝ) / 2))
    (hv : v ∈ Set.Icc ((q : ℝ) / 2) (((q + 1 : ℕ) : ℝ) / 2))
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    distToInt ((1 - t) * u + t * v) = (1 - t) * distToInt u + t * distToInt v := by
  have hw : (1 - t) * u + t * v ∈ Set.Icc ((q : ℝ) / 2) (((q + 1 : ℕ) : ℝ) / 2) :=
    ⟨by nlinarith [hu.1, hv.1, ht.1, ht.2], by nlinarith [hu.2, hv.2, ht.1, ht.2]⟩
  rcases Nat.even_or_odd q with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · have hform : ∀ z ∈ Set.Icc (((p + p : ℕ) : ℝ) / 2) (((p + p + 1 : ℕ) : ℝ) / 2),
        distToInt z = z - (p : ℝ) := fun z ⟨hz1, hz2⟩ ↦ by
      push_cast at hz1 hz2
      calc distToInt z = distToInt ((z - (p : ℝ)) + ((p : ℤ) : ℝ)) := by congr 1; push_cast; ring
        _ = z - (p : ℝ) := by
          rw [distToInt_add_intCast, distToInt_eq_of_mem_Icc_zero_half ⟨by linarith, by linarith⟩]
    rw [hform _ hw, hform _ hu, hform _ hv]; ring
  · have hform : ∀ z ∈ Set.Icc (((2 * p + 1 : ℕ) : ℝ) / 2) (((2 * p + 1 + 1 : ℕ) : ℝ) / 2),
        distToInt z = (p : ℝ) + 1 - z := fun z ⟨hz1, hz2⟩ ↦ by
      push_cast at hz1 hz2
      calc distToInt z = distToInt ((z - (p : ℝ)) + ((p : ℤ) : ℝ)) := by congr 1; push_cast; ring
        _ = (p : ℝ) + 1 - z := by
          rw [distToInt_add_intCast, distToInt_eq_of_mem_Icc_half_one ⟨by linarith, by linarith⟩]
          ring
    rw [hform _ hw, hform _ hu, hform _ hv]; ring

/-- Each Takagi increment `takagiDelta m` with `m ≤ n` is affine on every dyadic interval
`[k / 2 ^ n, (k + 1) / 2 ^ n]` (`k < 2 ^ n`). -/
theorem takagiDelta_affine_on_dyadic {m n k : ℕ} (hmn : m ≤ n) (hk : k < 2 ^ n) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    takagiDelta m ((1 - t) * ((k : ℝ) / 2 ^ n) + t * (((k + 1 : ℕ) : ℝ) / 2 ^ n)) =
      (1 - t) * takagiDelta m ((k : ℝ) / 2 ^ n) +
        t * takagiDelta m (((k + 1 : ℕ) : ℝ) / 2 ^ n) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · set a : ℝ := (k : ℝ) / 2 ^ n
    set b : ℝ := ((k + 1 : ℕ) : ℝ) / 2 ^ n
    have ha := dyadic_mem_Icc_zero_one hk.le
    have hb := dyadic_mem_Icc_zero_one (Nat.succ_le_of_lt hk)
    have hxt : (1 - t) * a + t * b ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by nlinarith [ha.1, hb.1, ht.1, ht.2], by nlinarith [ha.2, hb.2, ht.1, ht.2]⟩
    rw [takagiDelta_eq_distToInt_div_two_pow hm hxt, takagiDelta_eq_distToInt_div_two_pow hm ha,
      takagiDelta_eq_distToInt_div_two_pow hm hb]
    set d : ℕ := n - m
    set q : ℕ := k / 2 ^ d
    have hpow_split : (2 : ℝ) ^ n = (2 : ℝ) ^ (m - 1) * (2 * (2 : ℝ) ^ d) := by
      rw [two_pow_eq_mul_sub (k := m - 1) (by omega), show n - (m - 1) = d + 1 by omega, pow_succ]
      ring
    have h2m : (2 : ℝ) ^ (m - 1) ≠ 0 := by positivity
    have h2d : (0 : ℝ) < 2 ^ d := by positivity
    have hq_lo : q * 2 ^ d ≤ k := Nat.div_mul_le_self k (2 ^ d)
    have hq_hi : k + 1 ≤ (q + 1) * 2 ^ d := by
      rw [mul_comm]; exact Nat.succ_le_of_lt (Nat.lt_mul_div_succ k (by positivity : 0 < 2 ^ d))
    have hmem : ∀ r : ℕ, q * 2 ^ d ≤ r → r ≤ (q + 1) * 2 ^ d →
        (2 : ℝ) ^ (m - 1) * ((r : ℝ) / 2 ^ n) ∈
          Set.Icc ((q : ℝ) / 2) (((q + 1 : ℕ) : ℝ) / 2) := fun r hr1 hr2 ↦ by
      have hlo : (q : ℝ) * (2 : ℝ) ^ d ≤ (r : ℝ) := by exact_mod_cast hr1
      have hhi : (r : ℝ) ≤ ((q + 1 : ℕ) : ℝ) * (2 : ℝ) ^ d := by exact_mod_cast hr2
      rw [show (2 : ℝ) ^ (m - 1) * ((r : ℝ) / 2 ^ n) = (r : ℝ) / (2 * (2 : ℝ) ^ d) by
        rw [hpow_split]; field_simp [h2m, h2d.ne']]
      exact ⟨(div_le_div_iff₀ two_pos (by positivity)).mpr (by linarith),
        (div_le_div_iff₀ (by positivity) two_pos).mpr (by linarith)⟩
    rw [show (2 : ℝ) ^ (m - 1) * ((1 - t) * a + t * b) =
        (1 - t) * ((2 : ℝ) ^ (m - 1) * a) + t * ((2 : ℝ) ^ (m - 1) * b) by ring,
      distToInt_affine_on_half_int_Icc q
        (hmem k hq_lo (by omega)) (hmem (k + 1) (by omega) hq_hi) ht]
    ring

/-- Piecewise affine linearity of `takagiPartial n` on `[k / 2 ^ n, (k + 1) / 2 ^ n]` for
`k < 2 ^ n` and `t ∈ [0, 1]`. -/
theorem takagiPartial_affine_on_dyadic {n k : ℕ} (hk : k < 2 ^ n) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    takagiPartial n ((1 - t) * ((k : ℝ) / 2 ^ n) + t * (((k + 1 : ℕ) : ℝ) / 2 ^ n)) =
      (1 - t) * takagiPartial n ((k : ℝ) / 2 ^ n) +
        t * takagiPartial n (((k + 1 : ℕ) : ℝ) / 2 ^ n) := by
  rw [takagiPartial_def, takagiPartial_def, takagiPartial_def, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m hm ↦
    takagiDelta_affine_on_dyadic (Finset.mem_Icc.mp hm).2 hk ht

private lemma mem_dyadic_Icc_convex_combo {n k : ℕ} {x : ℝ}
    (hx : x ∈ Set.Icc ((k : ℝ) / 2 ^ n) (((k + 1 : ℕ) : ℝ) / 2 ^ n)) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1,
      x = (1 - t) * ((k : ℝ) / 2 ^ n) + t * (((k + 1 : ℕ) : ℝ) / 2 ^ n) := by
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  refine ⟨(x - (k : ℝ) / 2 ^ n) * 2 ^ n, ⟨mul_nonneg (sub_nonneg.mpr hx.1) h2n.le, ?_⟩, ?_⟩
  · have h1 : x ≤ ((k + 1 : ℕ) : ℝ) / 2 ^ n := hx.2
    push_cast at h1; rw [add_div] at h1
    calc (x - (k : ℝ) / 2 ^ n) * 2 ^ n
        ≤ (1 / 2 ^ n) * 2 ^ n := mul_le_mul_of_nonneg_right (by linarith) h2n.le
      _ = 1 := one_div_mul_cancel h2n.ne'
  · push_cast; field_simp [h2n.ne']; ring

/-- On a dyadic interval `[k / 2 ^ n, (k + 1) / 2 ^ n]` (`k < 2 ^ n`), `takagiPartial n x` is at
least the minimum of its values at the two dyadic endpoints. -/
theorem min_le_takagiPartial_on_dyadic {n k : ℕ} (hk : k < 2 ^ n) {x : ℝ}
    (hx : x ∈ Set.Icc ((k : ℝ) / 2 ^ n) (((k + 1 : ℕ) : ℝ) / 2 ^ n)) :
    min (takagiPartial n ((k : ℝ) / 2 ^ n))
      (takagiPartial n (((k + 1 : ℕ) : ℝ) / 2 ^ n)) ≤ takagiPartial n x := by
  obtain ⟨t, ht, rfl⟩ := mem_dyadic_Icc_convex_combo hx
  rw [takagiPartial_affine_on_dyadic hk ht]
  nlinarith [ht.1, ht.2,
    min_le_left (takagiPartial n ((k : ℝ) / 2 ^ n))
      (takagiPartial n (((k + 1 : ℕ) : ℝ) / 2 ^ n)),
    min_le_right (takagiPartial n ((k : ℝ) / 2 ^ n))
      (takagiPartial n (((k + 1 : ℕ) : ℝ) / 2 ^ n))]

/-- If `takagiPartial n` takes the same value `c` at both endpoints of
`[k / 2 ^ n, (k + 1) / 2 ^ n]` (`k < 2 ^ n`), then `takagiPartial n x = c` on that interval. -/
theorem takagiPartial_eq_on_dyadic {n k : ℕ} (hk : k < 2 ^ n) {c x : ℝ}
    (h0 : takagiPartial n ((k : ℝ) / 2 ^ n) = c)
    (h1 : takagiPartial n (((k + 1 : ℕ) : ℝ) / 2 ^ n) = c)
    (hx : x ∈ Set.Icc ((k : ℝ) / 2 ^ n) (((k + 1 : ℕ) : ℝ) / 2 ^ n)) :
    takagiPartial n x = c := by
  obtain ⟨t, ht, rfl⟩ := mem_dyadic_Icc_convex_combo hx
  rw [takagiPartial_affine_on_dyadic hk ht, h0, h1]; ring

private lemma takagiPartial_two_quarter : takagiPartial 2 (1 / 4) = 1 / 2 := by
  rw [takagiPartial_succ, takagiPartial_succ, takagiPartial_zero,
    takagiDelta_eq_distToInt_div_two_pow (by decide) ⟨by norm_num, by norm_num⟩,
    takagiDelta_eq_distToInt_div_two_pow (by decide) ⟨by norm_num, by norm_num⟩,
    show (2 : ℝ) ^ (1 - 1) * (1 / 4) = 1 / 4 by norm_num,
    distToInt_eq_of_mem_Icc_zero_half ⟨by norm_num, by norm_num⟩,
    show (2 : ℝ) ^ (2 - 1) * (1 / 4) = 1 / 2 by norm_num, distToInt_half]
  norm_num

private lemma takagiPartial_two_half : takagiPartial 2 (1 / 2) = 1 / 2 := by
  rw [takagiPartial_succ, takagiPartial_succ, takagiPartial_zero,
    takagiDelta_eq_distToInt_div_two_pow (by decide) ⟨by norm_num, by norm_num⟩,
    takagiDelta_eq_distToInt_div_two_pow (by decide) ⟨by norm_num, by norm_num⟩,
    show (2 : ℝ) ^ (1 - 1) * (1 / 2) = 1 / 2 by norm_num, distToInt_half,
    show (2 : ℝ) ^ (2 - 1) * (1 / 2) = 1 by norm_num, distToInt_one]
  norm_num

/-- For `2 ≤ n` and `x ∈ [1 / 4, 1 / 2]`, `1 / 2 ≤ takagiPartial n x`. -/
theorem takagiPartial_ge_half_on_Icc {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Icc ((1 : ℝ) / 4) (1 / 2)) :
    1 / 2 ≤ takagiPartial n x := by
  have hx2 : x ∈ Set.Icc (((1 : ℕ) : ℝ) / 2 ^ 2) (((1 + 1 : ℕ) : ℝ) / 2 ^ 2) := by
    refine ⟨?_, ?_⟩ <;> norm_num <;> linarith [hx.1, hx.2]
  have hm2 : takagiPartial 2 x = 1 / 2 :=
    takagiPartial_eq_on_dyadic (by decide : 1 < 2 ^ 2)
      (by simpa only [Nat.cast_one, show (2 : ℝ) ^ 2 = 4 by norm_num] using
        takagiPartial_two_quarter)
      (by simpa only [Nat.cast_add, Nat.cast_one, show ((1 : ℝ) + 1) / 2 ^ 2 = 1 / 2 by norm_num]
        using takagiPartial_two_half) hx2
  linarith [takagiPartial_mono hn (x := x) ⟨by linarith [hx.1], by linarith [hx.2]⟩]

/-! ### Guu's quadratic `guuQuadratic` -/

/-- Guu's quadratic $f(x) = 3/4 - \frac{64}{7}(x - 1/2)^2$. -/
noncomputable def guuQuadratic (x : ℝ) : ℝ := 3 / 4 - 64 / 7 * (x - 1 / 2) ^ 2

/-- Definitional unfolding lemma for `Papers.arxiv_2108_08177.guuQuadratic`. -/
theorem guuQuadratic_def (x : ℝ) :
    guuQuadratic x = 3 / 4 - 64 / 7 * (x - 1 / 2) ^ 2 := by rfl

/-- Reflection symmetry of `guuQuadratic`: `guuQuadratic (1 - x) = guuQuadratic x`. -/
theorem guuQuadratic_one_sub (x : ℝ) : guuQuadratic (1 - x) = guuQuadratic x := by
  rw [guuQuadratic_def, guuQuadratic_def]; ring

/-- Global upper bound `guuQuadratic x ≤ 3 / 4`. -/
theorem guuQuadratic_le_three_fourths (x : ℝ) : guuQuadratic x ≤ 3 / 4 := by
  rw [guuQuadratic_def]; nlinarith [sq_nonneg (x - 1 / 2)]

/-- For `x ≤ 1 / 5`, `guuQuadratic x < 0`. -/
theorem guuQuadratic_neg_of_le_one_fifth {x : ℝ} (hx : x ≤ 1 / 5) : guuQuadratic x < 0 := by
  rw [guuQuadratic_def]; nlinarith [sq_nonneg (x - 1 / 5)]

/-- `guuQuadratic` is monotone increasing on `(-∞, 1 / 2]`. -/
theorem guuQuadratic_monoOn_Iic_half : MonotoneOn guuQuadratic (Set.Iic (1 / 2)) := by
  intro x hx y hy hxy
  rw [Set.mem_Iic] at hx hy; rw [guuQuadratic_def, guuQuadratic_def]; nlinarith

/-- Symmetric difference inequality for `guuQuadratic`: for `0 ≤ t ≤ 7 / 64`,
`2 * guuQuadratic x ≤ guuQuadratic (x - t) + guuQuadratic (x + t) + 2 * t`. -/
theorem guuQuadratic_sub_add_add_ge (x : ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 7 / 64) :
    2 * guuQuadratic x ≤ guuQuadratic (x - t) + guuQuadratic (x + t) + 2 * t := by
  rw [guuQuadratic_def, guuQuadratic_def, guuQuadratic_def]; nlinarith

/-! ### Dyadic sequences `guuY` and `guuP` -/

/-- Guu's dyadic sequence $y_n = \lceil 2^n / 24 \rceil / 2^n$. -/
noncomputable def guuY (n : ℕ) : ℝ := (⌈(2 : ℝ) ^ n / 24⌉₊ : ℝ) / 2 ^ n

/-- Guu's complementary dyadic sequence $p_n = 1 / 2 - y_n$. -/
noncomputable def guuP (n : ℕ) : ℝ := 1 / 2 - guuY n

/-- Definitional unfolding lemma for `Papers.arxiv_2108_08177.guuY`. -/
theorem guuY_def (n : ℕ) : guuY n = (⌈(2 : ℝ) ^ n / 24⌉₊ : ℝ) / 2 ^ n := by rfl

/-- Definitional unfolding lemma for `Papers.arxiv_2108_08177.guuP`. -/
theorem guuP_def (n : ℕ) : guuP n = 1 / 2 - guuY n := by rfl

private lemma three_dvd_two_pow_even_add_two (k : ℕ) : 3 ∣ 2 ^ (2 * k) + 2 := by
  rw [Nat.dvd_iff_mod_eq_zero, pow_mul, Nat.add_mod, Nat.pow_mod]; norm_num

private lemma three_dvd_two_pow_odd_add_one (k : ℕ) : 3 ∣ 2 ^ (2 * k + 1) + 1 := by
  rw [Nat.dvd_iff_mod_eq_zero, pow_succ, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]; norm_num

private lemma natCeil_and_guuY_aux {n rem : ℕ} (hn : 3 ≤ n) (hrem : rem ≤ 2)
    (hdvd : 3 ∣ 2 ^ (n - 3) + rem) :
    ⌈(2 : ℝ) ^ n / 24⌉₊ = (2 ^ (n - 3) + rem) / 3 ∧
      guuY n = 1 / 24 + (rem : ℝ) / (3 * (2 : ℝ) ^ n) := by
  set a : ℕ := (2 ^ (n - 3) + rem) / 3
  have ha_mul : 3 * a = 2 ^ (n - 3) + rem := Nat.mul_div_cancel' hdvd
  have ha1 : 1 ≤ a := by have := @Nat.one_le_two_pow (n - 3); omega
  have ha_real : 3 * (a : ℝ) = (2 : ℝ) ^ (n - 3) + (rem : ℝ) := by exact_mod_cast ha_mul
  have hrem_real : (rem : ℝ) ≤ 2 := by exact_mod_cast hrem
  have hpow : (2 : ℝ) ^ n = 8 * (2 : ℝ) ^ (n - 3) := by rw [two_pow_eq_mul_sub hn]; ring
  have hceil : ⌈(2 : ℝ) ^ n / 24⌉₊ = a := by
    rw [Nat.ceil_eq_iff (by omega), Nat.cast_sub ha1, Nat.cast_one, hpow]
    exact ⟨by linarith, by linarith⟩
  refine ⟨hceil, ?_⟩
  rw [guuY_def, hceil]
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [h2n]; linarith

private lemma even_dvd_three {n : ℕ} (hEven : Even n) (hn : 4 ≤ n) : 3 ∣ 2 ^ (n - 3) + 1 := by
  obtain ⟨r, rfl⟩ := hEven
  rw [show r + r - 3 = 2 * (r - 2) + 1 by omega]
  exact three_dvd_two_pow_odd_add_one (r - 2)

private lemma odd_dvd_three {n : ℕ} (hOdd : Odd n) (hn : 3 ≤ n) : 3 ∣ 2 ^ (n - 3) + 2 := by
  obtain ⟨r, rfl⟩ := hOdd
  rw [show 2 * r + 1 - 3 = 2 * (r - 1) by omega]
  exact three_dvd_two_pow_even_add_two (r - 1)

/-- Explicit formula for `⌈2 ^ n / 24⌉₊` at even `n ≥ 4`:
`⌈(2 : ℝ) ^ n / 24⌉₊ = (2 ^ (n - 3) + 1) / 3`. -/
theorem natCeil_two_pow_div_twentyFour_of_even {n : ℕ} (hEven : Even n) (hn : 4 ≤ n) :
    ⌈(2 : ℝ) ^ n / 24⌉₊ = (2 ^ (n - 3) + 1) / 3 :=
  (natCeil_and_guuY_aux (by omega) (by decide) (even_dvd_three hEven hn)).1

/-- Explicit formula for `⌈2 ^ n / 24⌉₊` at odd `n ≥ 3`:
`⌈(2 : ℝ) ^ n / 24⌉₊ = (2 ^ (n - 3) + 2) / 3`. -/
theorem natCeil_two_pow_div_twentyFour_of_odd {n : ℕ} (hOdd : Odd n) (hn : 3 ≤ n) :
    ⌈(2 : ℝ) ^ n / 24⌉₊ = (2 ^ (n - 3) + 2) / 3 :=
  (natCeil_and_guuY_aux hn (by decide) (odd_dvd_three hOdd hn)).1

private lemma guuY_eq_of_even {n : ℕ} (hEven : Even n) (hn : 4 ≤ n) :
    guuY n = 1 / 24 + 1 / (3 * (2 : ℝ) ^ n) := by
  simpa only [Nat.cast_one] using
    (natCeil_and_guuY_aux (by omega) (by decide) (even_dvd_three hEven hn)).2

private lemma guuY_eq_of_odd {n : ℕ} (hOdd : Odd n) (hn : 3 ≤ n) :
    guuY n = 1 / 24 + 2 / (3 * (2 : ℝ) ^ n) := by
  simpa only [Nat.cast_ofNat] using
    (natCeil_and_guuY_aux hn (by decide) (odd_dvd_three hOdd hn)).2

/-- For odd `N ≥ 4` (equivalently `N ≥ 5`), `guuY N = guuY (N - 1)`. -/
theorem guuY_eq_sub_one_of_odd {N : ℕ} (hOdd : Odd N) (hN : 4 ≤ N) :
    guuY N = guuY (N - 1) := by
  have ⟨r, hr⟩ := hOdd
  rw [guuY_eq_of_odd hOdd (by omega), guuY_eq_of_even ⟨r, by omega⟩ (by omega),
    two_pow_eq_mul_sub (n := N) (k := 1) (by omega)]
  have h2 : (2 : ℝ) ^ (N - 1) ≠ 0 := by positivity
  field_simp [h2]

/-- For odd `N ≥ 4` (equivalently `N ≥ 5`), `guuP N = guuP (N - 1)`. -/
theorem guuP_eq_sub_one_of_odd {N : ℕ} (hOdd : Odd N) (hN : 4 ≤ N) :
    guuP N = guuP (N - 1) := by
  rw [guuP_def, guuP_def, guuY_eq_sub_one_of_odd hOdd hN]

/-- For even `N ≥ 6`, `guuY (N - 2) - guuY N = 1 / 2 ^ N`. -/
theorem guuY_sub_two_sub_guuY_of_even {N : ℕ} (hEven : Even N) (hN : 6 ≤ N) :
    guuY (N - 2) - guuY N = 1 / 2 ^ N := by
  have ⟨r, hr⟩ := hEven
  rw [guuY_eq_of_even ⟨r - 1, by omega⟩ (by omega), guuY_eq_of_even hEven (by omega),
    two_pow_eq_mul_sub (n := N) (k := 2) (by omega)]
  have h2 : (2 : ℝ) ^ (N - 2) ≠ 0 := by positivity
  field_simp [h2]; ring

/-- For even `N ≥ 6`, `guuP N - guuP (N - 2) = 1 / 2 ^ N`. -/
theorem guuP_sub_guuP_sub_two_of_even {N : ℕ} (hEven : Even N) (hN : 6 ≤ N) :
    guuP N - guuP (N - 2) = 1 / 2 ^ N := by
  rw [guuP_def, guuP_def]; linarith [guuY_sub_two_sub_guuY_of_even hEven hN]

/-- For even `N ≥ 6`, `guuY (N - 1) - guuY N = 1 / 2 ^ N`. -/
theorem guuY_sub_one_sub_guuY_of_even {N : ℕ} (hEven : Even N) (hN : 6 ≤ N) :
    guuY (N - 1) - guuY N = 1 / 2 ^ N := by
  have ⟨r, hr⟩ := hEven
  rw [guuY_eq_sub_one_of_odd ⟨r - 1, by omega⟩ (by omega), show N - 1 - 1 = N - 2 by omega]
  exact guuY_sub_two_sub_guuY_of_even hEven hN

/-- Lower bound `1 / 24 ≤ guuY n` for every `n : ℕ`. -/
theorem one_div_twentyFour_le_guuY (n : ℕ) : 1 / 24 ≤ guuY n := by
  rw [guuY_def]
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  calc (1 : ℝ) / 24 = ((2 : ℝ) ^ n / 24) / 2 ^ n := by field_simp [h2n.ne']
    _ ≤ (⌈(2 : ℝ) ^ n / 24⌉₊ : ℝ) / 2 ^ n :=
        div_le_div_of_nonneg_right (Nat.le_ceil _) h2n.le

private lemma natCeil_two_pow_div_twentyFour_le {n : ℕ} (hn : 3 ≤ n) :
    ⌈(2 : ℝ) ^ n / 24⌉₊ ≤ 2 ^ (n - 3) := by
  rw [Nat.ceil_le, Nat.cast_pow, Nat.cast_ofNat, two_pow_eq_mul_sub hn]
  linarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) (n - 3)]

/-- Upper bound `guuY n ≤ 1 / 8` for `3 ≤ n`. -/
theorem guuY_le_one_eighth {n : ℕ} (hn : 3 ≤ n) : guuY n ≤ 1 / 8 := by
  rw [guuY_def]
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hle : (⌈(2 : ℝ) ^ n / 24⌉₊ : ℝ) ≤ (2 : ℝ) ^ (n - 3) := by
    exact_mod_cast natCeil_two_pow_div_twentyFour_le hn
  calc (⌈(2 : ℝ) ^ n / 24⌉₊ : ℝ) / 2 ^ n
      ≤ (2 : ℝ) ^ (n - 3) / 2 ^ n := div_le_div_of_nonneg_right hle h2n.le
    _ = 1 / 8 := by
        rw [two_pow_eq_mul_sub hn]
        have h2 : (2 : ℝ) ^ (n - 3) ≠ 0 := by positivity
        field_simp [h2]; norm_num

/-- Nonnegativity `0 ≤ guuY n` for every `n : ℕ`. -/
theorem guuY_nonneg (n : ℕ) : 0 ≤ guuY n :=
  le_trans (by norm_num) (one_div_twentyFour_le_guuY n)

/-- Antitonicity of `guuY` for indices `≥ 3`: if `3 ≤ m` and `m ≤ n`, then `guuY n ≤ guuY m`. -/
theorem guuY_anti {m n : ℕ} (hm : 3 ≤ m) (hmn : m ≤ n) : guuY n ≤ guuY m := by
  induction hmn with
  | refl => exact le_rfl
  | @step k hmk ih =>
    refine le_trans ?_ ih
    have hk : 3 ≤ k := le_trans hm hmk
    rcases eq_or_ne k 3 with rfl | hk3
    · rw [guuY_eq_of_even (n := 4) (by decide) (by decide),
        guuY_eq_of_odd (n := 3) (by decide) (by decide)]; norm_num
    · rcases Nat.even_or_odd (k + 1) with hEven | hOdd
      · have hn6 : 6 ≤ k + 1 := by have ⟨r, hr⟩ := hEven; omega
        have hdiff := guuY_sub_one_sub_guuY_of_even hEven hn6
        have hpos : (0 : ℝ) ≤ 1 / 2 ^ (k + 1) := by positivity
        simpa only [Nat.add_sub_cancel] using sub_nonneg.mp (hdiff ▸ hpos)
      · rw [guuY_eq_sub_one_of_odd hOdd (by omega), Nat.add_sub_cancel]

/-- Monotonicity of `guuP` for indices `≥ 3`: if `3 ≤ m` and `m ≤ n`, then `guuP m ≤ guuP n`. -/
theorem guuP_mono {m n : ℕ} (hm : 3 ≤ m) (hmn : m ≤ n) : guuP m ≤ guuP n := by
  rw [guuP_def, guuP_def]; linarith [guuY_anti hm hmn]

/-! ### Exact values and interval bounds of `takagiPartial` at `guuY` and `guuP` -/

private lemma takagiPartial_half_sub {k : ℕ} (hk : 1 ≤ k) {z : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) (1 / 4)) :
    takagiPartial k (1 / 2 - z) = takagiPartial k z + 1 / 2 - 2 * z := by
  have h1 := takagiPartial_two_mul hk (x := 1 / 2 - z) ⟨by linarith [hz.2], by linarith [hz.1]⟩
  have h2 := takagiPartial_two_mul hk (x := z) ⟨hz.1, by linarith [hz.2]⟩
  rw [show 2 * (1 / 2 - z) = 1 - 2 * z by ring,
    takagiPartial_one_sub ⟨by linarith [hz.1], by linarith [hz.2]⟩, h2] at h1
  linarith

private lemma sixteen_mul_guuY_even {n : ℕ} (hEven : Even n) (hn : 6 ≤ n) :
    16 * guuY n = 1 / 2 + 4 * guuY (n - 2) := by
  have ⟨r, hr⟩ := hEven
  rw [guuY_eq_of_even hEven (by omega), guuY_eq_of_even ⟨r - 1, by omega⟩ (by omega),
    two_pow_eq_mul_sub (n := n) (k := 2) (by omega)]
  have h2 : (2 : ℝ) ^ (n - 2) ≠ 0 := by positivity
  field_simp [h2]; ring

private lemma takagiPartial_four_mul_guuY :
    ∀ n : ℕ, 3 ≤ n → takagiPartial (n - 2) (4 * guuY n) = 1 / 2
  | 0, hn | 1, hn | 2, hn => absurd hn (by decide)
  | 3, _ => by
    rw [show 4 * guuY 3 = 1 / 2 by rw [guuY_eq_of_odd (n := 3) (by decide) (by decide)]; norm_num,
      show 3 - 2 = 1 by rfl, takagiPartial_succ, takagiPartial_zero, takagiDelta_one]
    norm_num
  | 4, _ => by
    rw [show 4 * guuY 4 = 1 / 4 by rw [guuY_eq_of_even (n := 4) (by decide) (by decide)]; norm_num]
    exact takagiPartial_two_quarter
  | n + 5, _ => by
    rcases Nat.even_or_odd (n + 5) with hEven | hOdd
    · have hn6 : 6 ≤ n + 5 := by have ⟨r, hr⟩ := hEven; omega
      have hy_lo := guuY_nonneg (n + 5)
      have hy_hi : guuY (n + 5) ≤ 3 / 64 := by
        have h6 : guuY 6 = 3 / 64 := by rw [guuY_eq_of_even (by decide) (by decide)]; norm_num
        linarith [guuY_anti (by decide : 3 ≤ 6) hn6]
      have ht1 := takagiPartial_two_mul (n := n + 3) (by omega) (x := 4 * guuY (n + 5))
        ⟨by linarith, by linarith⟩
      have ht2 := takagiPartial_two_mul (n := n + 2) (by omega) (x := 8 * guuY (n + 5))
        ⟨by linarith, by linarith⟩
      rw [show n + 3 - 1 = n + 2 by omega, show 2 * (4 * guuY (n + 5)) = 8 * guuY (n + 5) by ring]
        at ht1
      rw [show n + 2 - 1 = n + 1 by omega, show 2 * (8 * guuY (n + 5)) = 16 * guuY (n + 5) by ring]
        at ht2
      have h16 := sixteen_mul_guuY_even hEven hn6
      rw [show n + 5 - 2 = n + 3 by omega] at h16 ⊢
      have hy_p_lo := guuY_nonneg (n + 3)
      have hy_p_hi : guuY (n + 3) ≤ 1 / 16 := by
        have h4 : guuY 4 = 1 / 16 := by rw [guuY_eq_of_even (by decide) (by decide)]; norm_num
        linarith [guuY_anti (by decide : 3 ≤ 4) (by omega : 4 ≤ n + 3)]
      have hsym : takagiPartial (n + 1) (16 * guuY (n + 5)) =
          takagiPartial (n + 1) (1 / 2 - 4 * guuY (n + 3)) := by
        rw [← takagiPartial_one_sub (x := 16 * guuY (n + 5)) ⟨by linarith, by linarith⟩]
        congr 1; linarith
      have hhalf := takagiPartial_half_sub (k := n + 1) (by omega) (z := 4 * guuY (n + 3))
        ⟨by linarith, by linarith⟩
      have ih := takagiPartial_four_mul_guuY (n + 3) (by omega)
      rw [show n + 3 - 2 = n + 1 by omega] at ih
      linarith
    · rw [guuY_eq_sub_one_of_odd hOdd (by omega), show n + 5 - 1 = n + 4 by omega,
        show n + 5 - 2 = (n + 2) + 1 by omega]
      set c : ℕ := ⌈(2 : ℝ) ^ (n + 4) / 24⌉₊
      have hdyad : 4 * guuY (n + 4) = (c : ℝ) / 2 ^ (n + 2) := by
        change 4 * ((c : ℝ) / 2 ^ (n + 4)) = (c : ℝ) / 2 ^ (n + 2)
        rw [two_pow_eq_mul_sub (n := n + 4) (k := 2) (by omega), show n + 4 - 2 = n + 2 by omega]
        have h2 : (2 : ℝ) ^ (n + 2) ≠ 0 := by positivity
        field_simp [h2]; ring
      have hk_le : c ≤ 2 ^ (n + 2) :=
        le_trans (natCeil_two_pow_div_twentyFour_le (by omega))
          (Nat.pow_le_pow_right (by decide) (by omega))
      rw [hdyad, takagiPartial_dyadic_add hk_le, ← hdyad]
      simpa only [show n + 4 - 2 = n + 2 by omega] using
        takagiPartial_four_mul_guuY (n + 4) (by omega)

/-- For `3 ≤ n`, `takagiPartial n (guuY n) - 2 * guuY n = 1 / 8` and
`takagiPartial n (guuP n) = 5 / 8`. -/
theorem takagiPartial_guuY_and_guuP {n : ℕ} (hn : 3 ≤ n) :
    takagiPartial n (guuY n) - 2 * guuY n = 1 / 8 ∧ takagiPartial n (guuP n) = 5 / 8 := by
  have hy0 := guuY_nonneg n
  have hy8 := guuY_le_one_eighth hn
  have ht1 := takagiPartial_two_mul (by omega : 1 ≤ n) ⟨hy0, by linarith⟩
  have ht2 := takagiPartial_two_mul (by omega : 1 ≤ n - 1) (x := 2 * guuY n)
    ⟨by linarith, by linarith⟩
  rw [show n - 1 - 1 = n - 2 by omega, show 2 * (2 * guuY n) = 4 * guuY n by ring] at ht2
  have h4 := takagiPartial_four_mul_guuY n hn
  have hy_eq : takagiPartial n (guuY n) - 2 * guuY n = 1 / 8 := by linarith
  refine ⟨hy_eq, ?_⟩
  rw [guuP_def, takagiPartial_half_sub (by omega : 1 ≤ n) ⟨hy0, by linarith⟩]; linarith

private lemma guuP_eq_dyadic {N : ℕ} (hN : 3 ≤ N) :
    guuP N = ((2 ^ (N - 1) - ⌈(2 : ℝ) ^ N / 24⌉₊ : ℕ) : ℝ) / 2 ^ N := by
  set c : ℕ := ⌈(2 : ℝ) ^ N / 24⌉₊
  have hc_le : c ≤ 2 ^ (N - 1) :=
    le_trans (natCeil_two_pow_div_twentyFour_le hN) (Nat.pow_le_pow_right (by decide) (by omega))
  change guuP N = ((2 ^ (N - 1) - c : ℕ) : ℝ) / 2 ^ N
  have hy : guuY N = (c : ℝ) / 2 ^ N := rfl
  rw [guuP_def, hy, Nat.cast_sub hc_le, Nat.cast_pow, Nat.cast_ofNat,
    two_pow_eq_mul_sub (n := N) (k := 1) (by omega)]
  have h2 : (2 : ℝ) ^ (N - 1) ≠ 0 := by positivity
  field_simp [h2]

/-- For `4 ≤ N ≤ n`, `takagiPartial n (guuP N) = 5 / 8`. -/
theorem takagiPartial_guuP_of_le {N n : ℕ} (hN : 4 ≤ N) (hNn : N ≤ n) :
    takagiPartial n (guuP N) = 5 / 8 := by
  have hk_bound : 2 ^ (N - 1) - ⌈(2 : ℝ) ^ N / 24⌉₊ ≤ 2 ^ N :=
    le_trans (Nat.sub_le _ _) (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hNn
  rw [guuP_eq_dyadic (by omega), takagiPartial_dyadic_add hk_bound, ← guuP_eq_dyadic (by omega)]
  exact (takagiPartial_guuY_and_guuP (by omega : 3 ≤ N)).2

/-- For even `N ≥ 6`, `takagiPartial N` is identically `5 / 8` on `[guuP (N - 2), guuP N]`. -/
theorem takagiPartial_eq_five_eighths_on_Icc {N : ℕ} (hEven : Even N) (hN : 6 ≤ N) {x : ℝ}
    (hx : x ∈ Set.Icc (guuP (N - 2)) (guuP N)) :
    takagiPartial N x = 5 / 8 := by
  set m : ℕ := 2 ^ (N - 2 - 1) - ⌈(2 : ℝ) ^ (N - 2) / 24⌉₊
  set k : ℕ := 4 * m
  have hp_left : guuP (N - 2) = (k : ℝ) / 2 ^ N := by
    have hp := guuP_eq_dyadic (N := N - 2) (by omega)
    change guuP (N - 2) = (m : ℝ) / 2 ^ (N - 2) at hp
    rw [hp, two_pow_eq_mul_sub (n := N) (k := 2) (by omega)]
    have h2 : (2 : ℝ) ^ (N - 2) ≠ 0 := by positivity
    dsimp only [k]; push_cast; field_simp [h2]; ring
  have hp_right : guuP N = ((k + 1 : ℕ) : ℝ) / 2 ^ N := by
    have hstep := guuP_sub_guuP_sub_two_of_even hEven hN
    rw [show guuP N = guuP (N - 2) + 1 / 2 ^ N by linarith, hp_left, Nat.cast_add, Nat.cast_one,
      add_div]
  have hk_lt : k < 2 ^ N := by
    have hm_le : m ≤ 2 ^ (N - 3) := by rw [show N - 3 = N - 2 - 1 by omega]; exact Nat.sub_le _ _
    have hpow : 2 ^ N = 8 * 2 ^ (N - 3) := by
      rw [nat_two_pow_eq_mul_sub (n := N) (k := 3) (by omega)]; ring
    have hpos : 0 < 2 ^ (N - 3) := by positivity
    dsimp only [k]; omega
  refine takagiPartial_eq_on_dyadic hk_lt
    (hp_left ▸ takagiPartial_guuP_of_le (by omega) (by omega))
    (hp_right ▸ takagiPartial_guuP_of_le (by omega) le_rfl) (by rwa [← hp_left, ← hp_right])

/-- For even `N ≥ 6`, `N ≤ n`, and `x ∈ [guuP (N - 2), guuP N]`, `5 / 8 ≤ takagiPartial n x`. -/
theorem five_eighths_le_takagiPartial_on_Icc {N n : ℕ} (hEven : Even N) (hN : 6 ≤ N)
    (hNn : N ≤ n) {x : ℝ} (hx : x ∈ Set.Icc (guuP (N - 2)) (guuP N)) :
    5 / 8 ≤ takagiPartial n x := by
  have hp_lo : 0 ≤ guuP (N - 2) := by
    rw [guuP_def]; linarith [guuY_le_one_eighth (by omega : 3 ≤ N - 2)]
  have hp_hi : guuP N ≤ 1 := by rw [guuP_def]; linarith [guuY_nonneg N]
  rw [← takagiPartial_eq_five_eighths_on_Icc hEven hN hx]
  exact takagiPartial_mono hNn ⟨le_trans hp_lo hx.1, le_trans hx.2 hp_hi⟩

/-! ### Guu's bivariate function `guuBivar` and dyadic-square four-corner bound -/

/-- Guu's bivariate function $a_n(x, y) = m_n(y) + m_n(x - y) - 2y$. -/
noncomputable def guuBivar (n : ℕ) (x y : ℝ) : ℝ :=
  takagiPartial n y + takagiPartial n (x - y) - 2 * y

/-- Definitional unfolding lemma for `Papers.arxiv_2108_08177.guuBivar`. -/
theorem guuBivar_def (n : ℕ) (x y : ℝ) :
    guuBivar n x y = takagiPartial n y + takagiPartial n (x - y) - 2 * y := by rfl

/-- Monotonicity of `guuBivar` in the truncation index `n` for `0 ≤ y ≤ x ≤ 1`. -/
theorem guuBivar_mono {m n : ℕ} (hmn : m ≤ n) {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x)
    (hx : x ≤ 1) :
    guuBivar m x y ≤ guuBivar n x y := by
  rw [guuBivar_def, guuBivar_def]
  linarith [takagiPartial_mono hmn ⟨hy, le_trans hyx hx⟩,
    takagiPartial_mono hmn (x := x - y) ⟨sub_nonneg.mpr hyx, by linarith⟩]

/-- Dyadic stabilization of `guuBivar`: for `t ≤ k ≤ 2 ^ n`, `guuBivar (n + d)` agrees with
`guuBivar n` at `(k / 2 ^ n, t / 2 ^ n)`. -/
theorem guuBivar_dyadic_add {n d k t : ℕ} (htk : t ≤ k) (hk : k ≤ 2 ^ n) :
    guuBivar (n + d) ((k : ℝ) / 2 ^ n) ((t : ℝ) / 2 ^ n) =
      guuBivar n ((k : ℝ) / 2 ^ n) ((t : ℝ) / 2 ^ n) := by
  rw [guuBivar_def, guuBivar_def,
    show (k : ℝ) / 2 ^ n - (t : ℝ) / 2 ^ n = ((k - t : ℕ) : ℝ) / 2 ^ n by
      rw [← sub_div, Nat.cast_sub htk],
    takagiPartial_dyadic_add (le_trans htk hk),
    takagiPartial_dyadic_add (le_trans (Nat.sub_le k t) hk)]

/-- Four-corner minimum bound for `guuBivar n` on any dyadic square
`[(i - 1) / 2 ^ n, i / 2 ^ n] × [(j - 1) / 2 ^ n, j / 2 ^ n]` with `1 ≤ j < i ≤ 2 ^ n`. -/
theorem guuBivar_ge_min_corners {n i j : ℕ} (hj1 : 1 ≤ j) (hji : j < i) (hi : i ≤ 2 ^ n)
    {x y : ℝ}
    (hx : x ∈ Set.Icc (((i - 1 : ℕ) : ℝ) / 2 ^ n) ((i : ℝ) / 2 ^ n))
    (hy : y ∈ Set.Icc (((j - 1 : ℕ) : ℝ) / 2 ^ n) ((j : ℝ) / 2 ^ n)) :
    min
      (min (guuBivar n (((i - 1 : ℕ) : ℝ) / 2 ^ n) (((j - 1 : ℕ) : ℝ) / 2 ^ n))
           (guuBivar n ((i : ℝ) / 2 ^ n) (((j - 1 : ℕ) : ℝ) / 2 ^ n)))
      (min (guuBivar n (((i - 1 : ℕ) : ℝ) / 2 ^ n) ((j : ℝ) / 2 ^ n))
           (guuBivar n ((i : ℝ) / 2 ^ n) ((j : ℝ) / 2 ^ n))) ≤
      guuBivar n x y := by
  have hi_succ : (i - 1) + 1 = i := by omega
  have hj_succ : (j - 1) + 1 = j := by omega
  obtain ⟨s, hs, hxs⟩ := mem_dyadic_Icc_convex_combo (n := n) (k := i - 1)
    (by simpa only [hi_succ] using hx)
  obtain ⟨t, ht, hyt⟩ := mem_dyadic_Icc_convex_combo (n := n) (k := j - 1)
    (by simpa only [hj_succ] using hy)
  rw [hi_succ] at hxs; rw [hj_succ] at hyt
  have hy_aff : takagiPartial n y =
      (1 - t) * takagiPartial n (((j - 1 : ℕ) : ℝ) / 2 ^ n) +
        t * takagiPartial n ((j : ℝ) / 2 ^ n) := by
    simpa only [hj_succ, ← hyt] using
      takagiPartial_affine_on_dyadic (n := n) (k := j - 1) (by omega) ht
  set d : ℕ := i - j
  have hd_succ : (d - 1) + 1 = d := by omega
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hi_cast : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one]
  have hj_cast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub hj1, Nat.cast_one]
  have hd_cast : (d : ℝ) = (i : ℝ) - (j : ℝ) := Nat.cast_sub hji.le
  have hd_pred_cast : ((d - 1 : ℕ) : ℝ) = (i : ℝ) - (j : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, hd_cast]
  have hc00 : (((i - 1 : ℕ) : ℝ) / 2 ^ n) - (((j - 1 : ℕ) : ℝ) / 2 ^ n) = (d : ℝ) / 2 ^ n := by
    rw [hi_cast, hj_cast, hd_cast]; ring
  have hc11 : ((i : ℝ) / 2 ^ n) - ((j : ℝ) / 2 ^ n) = (d : ℝ) / 2 ^ n := by rw [hd_cast, sub_div]
  have hc01 : (((i - 1 : ℕ) : ℝ) / 2 ^ n) - ((j : ℝ) / 2 ^ n) = ((d - 1 : ℕ) : ℝ) / 2 ^ n := by
    rw [hi_cast, hd_pred_cast]; ring
  have hc10 : ((i : ℝ) / 2 ^ n) - (((j - 1 : ℕ) : ℝ) / 2 ^ n) = ((d + 1 : ℕ) : ℝ) / 2 ^ n := by
    rw [hj_cast, Nat.cast_add, Nat.cast_one, hd_cast]; field_simp [h2n]; ring
  set m := min
    (min (guuBivar n (((i - 1 : ℕ) : ℝ) / 2 ^ n) (((j - 1 : ℕ) : ℝ) / 2 ^ n))
         (guuBivar n ((i : ℝ) / 2 ^ n) (((j - 1 : ℕ) : ℝ) / 2 ^ n)))
    (min (guuBivar n (((i - 1 : ℕ) : ℝ) / 2 ^ n) ((j : ℝ) / 2 ^ n))
         (guuBivar n ((i : ℝ) / 2 ^ n) ((j : ℝ) / 2 ^ n)))
  have hm1 : m ≤ guuBivar n (((i - 1 : ℕ) : ℝ) / 2 ^ n) (((j - 1 : ℕ) : ℝ) / 2 ^ n) :=
    le_trans (min_le_left _ _) (min_le_left _ _)
  have hm2 : m ≤ guuBivar n ((i : ℝ) / 2 ^ n) (((j - 1 : ℕ) : ℝ) / 2 ^ n) :=
    le_trans (min_le_left _ _) (min_le_right _ _)
  have hm3 : m ≤ guuBivar n (((i - 1 : ℕ) : ℝ) / 2 ^ n) ((j : ℝ) / 2 ^ n) :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have hm4 : m ≤ guuBivar n ((i : ℝ) / 2 ^ n) ((j : ℝ) / 2 ^ n) :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  rcases le_total s t with hst | hts
  · have hxy_eq : x - y = (1 - (1 - t + s)) * (((d - 1 : ℕ) : ℝ) / 2 ^ n) +
        (1 - t + s) * ((((d - 1) + 1 : ℕ) : ℝ) / 2 ^ n) := by
      rw [hd_succ, hxs, hyt, hi_cast, hj_cast, hd_pred_cast, hd_cast]; field_simp [h2n]; ring
    have hxy_aff : takagiPartial n (x - y) =
        (t - s) * takagiPartial n (((d - 1 : ℕ) : ℝ) / 2 ^ n) +
          (1 - t + s) * takagiPartial n ((d : ℝ) / 2 ^ n) := by
      have h := takagiPartial_affine_on_dyadic (n := n) (k := d - 1) (by omega)
        (t := 1 - t + s) ⟨by linarith [ht.2, hs.1], by linarith [hst]⟩
      rw [← hxy_eq, hd_succ] at h
      simpa only [show 1 - (1 - t + s) = t - s by ring] using h
    have hcomb : guuBivar n x y =
        (1 - t) * guuBivar n (((i - 1 : ℕ) : ℝ) / 2 ^ n) (((j - 1 : ℕ) : ℝ) / 2 ^ n) +
          (t - s) * guuBivar n (((i - 1 : ℕ) : ℝ) / 2 ^ n) ((j : ℝ) / 2 ^ n) +
            s * guuBivar n ((i : ℝ) / 2 ^ n) ((j : ℝ) / 2 ^ n) := by
      rw [guuBivar_def n x y, guuBivar_def, guuBivar_def, guuBivar_def,
        hc00, hc01, hc11, hy_aff, hxy_aff, hyt]; ring
    rw [hcomb]; nlinarith [ht.2, hst, hs.1, hm1, hm3, hm4]
  · have hxy_eq : x - y = (1 - (s - t)) * ((d : ℝ) / 2 ^ n) +
        (s - t) * (((d + 1 : ℕ) : ℝ) / 2 ^ n) := by
      rw [hxs, hyt, hi_cast, hj_cast, Nat.cast_add, Nat.cast_one, hd_cast]; field_simp [h2n]; ring
    have hxy_aff : takagiPartial n (x - y) =
        (1 - s + t) * takagiPartial n ((d : ℝ) / 2 ^ n) +
          (s - t) * takagiPartial n (((d + 1 : ℕ) : ℝ) / 2 ^ n) := by
      have h := takagiPartial_affine_on_dyadic (n := n) (k := d) (by omega)
        (t := s - t) ⟨by linarith [hts], by linarith [hs.2, ht.1]⟩
      rw [← hxy_eq] at h
      simpa only [show 1 - (s - t) = 1 - s + t by ring] using h
    have hcomb : guuBivar n x y =
        (1 - s) * guuBivar n (((i - 1 : ℕ) : ℝ) / 2 ^ n) (((j - 1 : ℕ) : ℝ) / 2 ^ n) +
          (s - t) * guuBivar n ((i : ℝ) / 2 ^ n) (((j - 1 : ℕ) : ℝ) / 2 ^ n) +
            t * guuBivar n ((i : ℝ) / 2 ^ n) ((j : ℝ) / 2 ^ n) := by
      rw [guuBivar_def n x y, guuBivar_def, guuBivar_def, guuBivar_def,
        hc00, hc10, hc11, hy_aff, hxy_aff, hyt]; ring
    rw [hcomb]; nlinarith [hs.2, hts, ht.1, hm1, hm2, hm4]

end Papers.arxiv_2108_08177
