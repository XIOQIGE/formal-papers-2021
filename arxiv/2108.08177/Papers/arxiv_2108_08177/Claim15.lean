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

public import Papers.arxiv_2108_08177.Isoperimetric
public import Papers.arxiv_2108_08177.Takagi

/-!
# McFunction Bridge, Prefix-Sum Inequalities, and Middle-Type Quadratic Lower Bound

This module formalizes the dyadic Takagi--isoperimetric bridge, Guu's McFunction $m(x)$, the
quarter-cube and prefix-sum edge-boundary inequalities, the exact dyadic boundary values at
$\lceil 2^n / 24 \rceil$, the finite dyadic grid verifications at level $12$, and the middle-type
quadratic lower bound on $\theta(n, k, t)$ from Qinghui Liu and Zhiyi Tang,
*"A note on circular wirelength for hypercubes"* (`arXiv:2108.08177v1`).

## Main declarations

* `Papers.arxiv_2108_08177.takagiPartial_dyadic_eq_minHypercubeTheta`: exact dyadic identity
  $m_n(k / 2^n) = \theta(n, k) / 2^n$ for $k \le 2^n$.
* `Papers.arxiv_2108_08177.mcFunction`,
  `Papers.arxiv_2108_08177.tendsto_minHypercubeTheta_div_two_pow`,
  `Papers.arxiv_2108_08177.mcFunction_eq_takagiSum`,
  `Papers.arxiv_2108_08177.mcFunction_one_sub`, `Papers.arxiv_2108_08177.mcFunction_two_mul`:
  Guu's McFunction $m(x)$, genuine convergence to $T(x)$ on $[0, 1]$, reflection symmetry, and
  doubling identity.
* `Papers.arxiv_2108_08177.minHypercubeTheta_two_pow_pred`,
  `Papers.arxiv_2108_08177.minHypercubeTheta_two_pow_sub_two`,
  `Papers.arxiv_2108_08177.minHypercubeTheta_ge_quarter`,
  `Papers.arxiv_2108_08177.two_mul_sum_minHypercubeTheta_le`:
  quarter-cube lower bound and prefix-sum inequality on $\theta(n, k)$ for $k \le 2^{n-1}$.
* `Papers.arxiv_2108_08177.two_mul_natCeil_div_twentyFour_le_minHypercubeTheta`,
  `Papers.arxiv_2108_08177.minHypercubeTheta_natCeil_div_twentyFour`: exact edge-boundary
  values at $\alpha_n = \lceil 2^n / 24 \rceil$ and $2^{n-1} - \alpha_n$ for $n \ge 3$.
* `Papers.arxiv_2108_08177.guuBivar_twelve_ge_max_guuQuadratic`,
  `Papers.arxiv_2108_08177.guuQuadratic_lt_guuBivar_twelve_170`:
  exact kernel-verified finite grid inequalities for $a_{12}$ against $f$ at denominator $4096$.
* `Papers.arxiv_2108_08177.two_pow_mul_guuBivar_le_minHypercubeThetaOfType`,
  `Papers.arxiv_2108_08177.minHypercubeThetaOfType_ge_guuQuadratic_mid_div`,
  `Papers.arxiv_2108_08177.minHypercubeThetaOfType_ge_guuQuadratic_mid`: bivariate lower bound
  and middle-type quadratic lower bound $2^n f(2^{-n} k) \le \theta(n, k, t)$.

## Source correspondence

Read against `cwl-2021.tex` (`arXiv:2108.08177v1`):
* Section 3 (`\eqref{m}`, Lemma 3.1 `\label{mproperty}`, `\eqref{mn}`, lines 567--600):
  `Papers.arxiv_2108_08177.mcFunction`, `Papers.arxiv_2108_08177.mcFunction_eq_takagiSum`,
  `Papers.arxiv_2108_08177.tendsto_minHypercubeTheta_div_two_pow`,
  `Papers.arxiv_2108_08177.mcFunction_one_sub`, `Papers.arxiv_2108_08177.mcFunction_two_mul`,
  `Papers.arxiv_2108_08177.takagiPartial_dyadic_eq_minHypercubeTheta`.
* Section 4, Lemma 4.1, Theorem 4.2, and Lemma 4.4
  (`\label{15.1}`, lines 604--720): `Papers.arxiv_2108_08177.minHypercubeTheta_two_pow_pred`,
  `Papers.arxiv_2108_08177.minHypercubeTheta_two_pow_sub_two`,
  `Papers.arxiv_2108_08177.minHypercubeTheta_ge_quarter`,
  `Papers.arxiv_2108_08177.two_mul_sum_minHypercubeTheta_le`,
  `Papers.arxiv_2108_08177.two_mul_natCeil_div_twentyFour_le_minHypercubeTheta`,
  `Papers.arxiv_2108_08177.minHypercubeTheta_natCeil_div_twentyFour`.
* Section 1, Theorem 1.2 (`\label{claim15}`, lines 190--195), Section 4 (`\eqref{v1}`,
  `\eqref{v2}`, lines 760--902), and Appendix (lines 1292--1312):
  `Papers.arxiv_2108_08177.two_pow_mul_guuBivar_le_minHypercubeThetaOfType`,
  `Papers.arxiv_2108_08177.guuBivar_twelve_ge_max_guuQuadratic`,
  `Papers.arxiv_2108_08177.guuQuadratic_lt_guuBivar_twelve_170`,
  `Papers.arxiv_2108_08177.minHypercubeThetaOfType_ge_guuQuadratic_mid_div`,
  `Papers.arxiv_2108_08177.minHypercubeThetaOfType_ge_guuQuadratic_mid`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_08177

open Real Finset
open scoped BigOperators

private lemma two_pow_eq_mul_sub {n k : ℕ} (hk : k ≤ n) :
    (2 : ℝ) ^ n = (2 : ℝ) ^ k * (2 : ℝ) ^ (n - k) := by
  conv_lhs => rw [← Nat.add_sub_of_le hk, pow_add]

private lemma dyadic_mem_Icc_zero_one {n k : ℕ} (hk : k ≤ 2 ^ n) :
    (k : ℝ) / 2 ^ n ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast hk)⟩

/-! ### 1. Dyadic Takagi--Isoperimetric Identity and Guu's McFunction -/

private lemma takagiPartial_dyadic_succ_of_le_half {n k : ℕ}
    (ih : ∀ {m : ℕ}, m ≤ 2 ^ n →
      takagiPartial n ((m : ℝ) / 2 ^ n) = (minHypercubeTheta n m : ℝ) / 2 ^ n)
    (hk : k ≤ 2 ^ n) :
    takagiPartial (n + 1) ((k : ℝ) / 2 ^ (n + 1)) =
      (minHypercubeTheta (n + 1) k : ℝ) / 2 ^ (n + 1) := by
  set x : ℝ := (k : ℝ) / 2 ^ (n + 1)
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hk_real : (k : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hk
  have hx : x ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by positivity, by
    dsimp only [x]; rw [pow_succ, div_le_div_iff₀ (by positivity) two_pos]; linarith⟩
  have h2x : 2 * x = (k : ℝ) / 2 ^ n := by dsimp only [x]; rw [pow_succ]; field_simp [h2n.ne']
  have hmul := takagiPartial_two_mul (n := n + 1) (by omega) hx
  rw [Nat.add_sub_cancel, h2x, ih hk] at hmul
  have htheta := minHypercubeTheta_of_le_half (n := n + 1) (by omega)
    (by simpa only [Nat.add_sub_cancel] using hk)
  rw [Nat.add_sub_cancel] at htheta
  have hlin : takagiPartial (n + 1) x =
      ((minHypercubeTheta n k : ℝ) / 2 ^ n) / 2 + x := by linarith
  rw [htheta, Nat.cast_add, hlin]; dsimp only [x]; rw [pow_succ]; field_simp [h2n.ne']

/-- Dyadic bridge identity: for all `n, k : ℕ` with `k ≤ 2 ^ n`,
`takagiPartial n (k / 2 ^ n) = minHypercubeTheta n k / 2 ^ n`. -/
theorem takagiPartial_dyadic_eq_minHypercubeTheta {n k : ℕ} (hk : k ≤ 2 ^ n) :
    takagiPartial n ((k : ℝ) / 2 ^ n) = (minHypercubeTheta n k : ℝ) / 2 ^ n := by
  induction n generalizing k with
  | zero =>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by simpa using hk) with rfl | rfl
    · simp
    · have h0 := minHypercubeTheta_two_pow 0
      rw [pow_zero] at h0; simp [h0]
  | succ n ih =>
    by_cases hle : k ≤ 2 ^ n
    · exact takagiPartial_dyadic_succ_of_le_half ih hle
    · let m : ℕ := 2 ^ (n + 1) - k
      have hm : m ≤ 2 ^ n := by dsimp only [m]; rw [pow_succ']; omega
      have h2n1 : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
      have hsub : 1 - (k : ℝ) / 2 ^ (n + 1) = (m : ℝ) / 2 ^ (n + 1) := by
        dsimp only [m]; rw [Nat.cast_sub hk, Nat.cast_pow, Nat.cast_ofNat]; field_simp [h2n1]
      rw [← takagiPartial_one_sub (dyadic_mem_Icc_zero_one hk), hsub,
        takagiPartial_dyadic_succ_of_le_half ih hm, minHypercubeTheta_sub hk]

/-- Guu's McFunction $m(x) = \lim_{n \to \infty} \theta(n, \lfloor 2^n x \rfloor) / 2^n$. -/
noncomputable def mcFunction (x : ℝ) : ℝ :=
  Filter.limUnder Filter.atTop
    (fun n : ℕ ↦ (minHypercubeTheta n ⌊(2 : ℝ) ^ n * x⌋₊ : ℝ) / 2 ^ n)

/-- Definitional unfolding lemma for `Papers.arxiv_2108_08177.mcFunction`. -/
theorem mcFunction_def (x : ℝ) :
    mcFunction x =
      Filter.limUnder Filter.atTop
        (fun n : ℕ ↦ (minHypercubeTheta n ⌊(2 : ℝ) ^ n * x⌋₊ : ℝ) / 2 ^ n) := by rfl

/-- For every `x ∈ [0, 1]`, `(minHypercubeTheta n ⌊2 ^ n * x⌋₊ : ℝ) / 2 ^ n` converges to
`takagiSum x` as `n → ∞`. -/
theorem tendsto_minHypercubeTheta_div_two_pow {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Filter.Tendsto
      (fun n : ℕ ↦ (minHypercubeTheta n ⌊(2 : ℝ) ^ n * x⌋₊ : ℝ) / 2 ^ n)
      Filter.atTop (nhds (takagiSum x)) := by
  let g : ℕ → ℝ := fun n ↦ (⌊(2 : ℝ) ^ n * x⌋₊ : ℝ) / 2 ^ n
  have hfloor_le : ∀ n : ℕ, ⌊(2 : ℝ) ^ n * x⌋₊ ≤ 2 ^ n := fun n ↦ by
    refine Nat.floor_le_of_le ?_
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact mul_le_of_le_one_right (by positivity) hx.2
  have hg_mem : ∀ n : ℕ, g n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ dyadic_mem_Icc_zero_one (hfloor_le n)
  have hterm : (fun n : ℕ ↦ (minHypercubeTheta n ⌊(2 : ℝ) ^ n * x⌋₊ : ℝ) / 2 ^ n) =
      fun n : ℕ ↦ takagiSum (g n) := funext fun n ↦ by
    rw [← takagiPartial_dyadic_eq_minHypercubeTheta (hfloor_le n),
      ← takagiSum_dyadic_eq_takagiPartial (hfloor_le n)]
  have hg_tendsto : Filter.Tendsto g Filter.atTop (nhds x) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun n : ℕ ↦ x - ((1 : ℝ) / 2) ^ n) (h := fun _ : ℕ ↦ x) ?_ tendsto_const_nhds
      (fun n ↦ ?_) (fun n ↦ ?_)
    · simpa only [sub_zero] using tendsto_const_nhds.sub
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 : ℝ) / 2) (by norm_num) (by norm_num))
    · have hlt : (2 : ℝ) ^ n * x < (⌊(2 : ℝ) ^ n * x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2n : (0 : ℝ) < 2 ^ n := by positivity
      dsimp only [g]; rw [one_div, inv_pow, ← one_div]
      calc x - 1 / (2 : ℝ) ^ n = ((2 : ℝ) ^ n * x - 1) / (2 : ℝ) ^ n := by field_simp [h2n.ne']
        _ ≤ (⌊(2 : ℝ) ^ n * x⌋₊ : ℝ) / 2 ^ n := div_le_div_of_nonneg_right (by linarith) h2n.le
    · dsimp only [g]
      exact (div_le_iff₀' (pow_pos two_pos n)).mpr
        (Nat.floor_le (mul_nonneg (pow_nonneg zero_le_two n) hx.1))
  rw [hterm]
  exact (continuousOn_takagiSum x hx).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within g hg_tendsto
      (Filter.Eventually.of_forall hg_mem))

/-- On `[0, 1]`, Guu's McFunction `mcFunction` agrees with the Takagi series `takagiSum`. -/
theorem mcFunction_eq_takagiSum {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    mcFunction x = takagiSum x := by
  rw [mcFunction_def]; exact (tendsto_minHypercubeTheta_div_two_pow hx).limUnder_eq

/-- Reflection symmetry of `mcFunction` on `[0, 1]`: `mcFunction (1 - x) = mcFunction x`. -/
theorem mcFunction_one_sub {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    mcFunction (1 - x) = mcFunction x := by
  rw [mcFunction_eq_takagiSum ⟨by linarith [hx.2], by linarith [hx.1]⟩,
    mcFunction_eq_takagiSum hx, takagiSum_one_sub hx]

/-- Doubling functional equation for `mcFunction` on `[0, 1 / 2]`:
`mcFunction (2 * x) = 2 * (mcFunction x - x)`. -/
theorem mcFunction_two_mul {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    mcFunction (2 * x) = 2 * (mcFunction x - x) := by
  rw [mcFunction_eq_takagiSum ⟨by linarith [hx.1], by linarith [hx.2]⟩,
    mcFunction_eq_takagiSum ⟨hx.1, by linarith [hx.2]⟩, takagiSum_two_mul hx]

/-! ### 2. Quarter-Cube Lower Bound, Prefix-Sum Inequality, and Dyadic $\lceil 2^n / 24 \rceil$ -/

/-- At half-cube cardinality `2 ^ (n - 1)` (`1 ≤ n`), `minHypercubeTheta n (2 ^ (n - 1))` equals
`2 ^ (n - 1)`. -/
theorem minHypercubeTheta_two_pow_pred {n : ℕ} (hn : 1 ≤ n) :
    minHypercubeTheta n (2 ^ (n - 1)) = 2 ^ (n - 1) := by
  rw [minHypercubeTheta_of_le_half hn le_rfl, minHypercubeTheta_two_pow, zero_add]

/-- At quarter-cube cardinality `2 ^ (n - 2)` (`2 ≤ n`), `minHypercubeTheta n (2 ^ (n - 2))` equals
`2 ^ (n - 1)`. -/
theorem minHypercubeTheta_two_pow_sub_two {n : ℕ} (hn : 2 ≤ n) :
    minHypercubeTheta n (2 ^ (n - 2)) = 2 ^ (n - 1) := by
  rw [minHypercubeTheta_of_le_half (by omega) (Nat.pow_le_pow_right (by decide) (by omega)),
    show n - 2 = (n - 1) - 1 by omega, minHypercubeTheta_two_pow_pred (by omega)]
  have : 2 ^ (n - 1) = 2 * 2 ^ ((n - 1) - 1) := by
    conv_lhs => rw [show n - 1 = ((n - 1) - 1) + 1 by omega, pow_succ']
  omega

/-- For `2 ≤ n` and `2 ^ (n - 2) ≤ k ≤ 2 ^ (n - 1)`,
`minHypercubeTheta n (2 ^ (n - 2)) ≤ minHypercubeTheta n k`. -/
theorem minHypercubeTheta_ge_quarter {n k : ℕ} (hn : 2 ≤ n) (hk1 : 2 ^ (n - 2) ≤ k)
    (hk2 : k ≤ 2 ^ (n - 1)) : minHypercubeTheta n (2 ^ (n - 2)) ≤ minHypercubeTheta n k := by
  rw [minHypercubeTheta_two_pow_sub_two hn]
  have hk_le : k ≤ 2 ^ n := hk2.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hpow_n : (2 : ℝ) ^ n = 4 * (2 : ℝ) ^ (n - 2) := by
    rw [two_pow_eq_mul_sub hn]; norm_num
  have hpow_n1 : (2 : ℝ) ^ (n - 1) = 2 * (2 : ℝ) ^ (n - 2) := by
    conv_lhs => rw [show n - 1 = 1 + (n - 2) by omega, pow_add]; norm_num
  have hk1_r : (2 : ℝ) ^ (n - 2) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hk2_r : (k : ℝ) ≤ (2 : ℝ) ^ (n - 1) := by exact_mod_cast hk2
  have hge := takagiPartial_ge_half_on_Icc hn
    (x := (k : ℝ) / 2 ^ n) ⟨(div_le_div_iff₀ (by norm_num) h2n).mpr (by linarith),
      (div_le_div_iff₀ h2n two_pos).mpr (by linarith)⟩
  rw [takagiPartial_dyadic_eq_minHypercubeTheta hk_le, div_le_div_iff₀ two_pos h2n] at hge
  exact_mod_cast (by push_cast; linarith : ((2 ^ (n - 1) : ℕ) : ℝ) ≤ (minHypercubeTheta n k : ℝ))

/-- Prefix-sum inequality `2 * ∑ i ∈ range (k + 1), minHypercubeTheta n i ≤
(2 * k + 1) * minHypercubeTheta n k` for `1 ≤ n` and `k ≤ 2 ^ (n - 1)`. -/
theorem two_mul_sum_minHypercubeTheta_le {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ 2 ^ (n - 1)) :
    2 * (∑ i ∈ Finset.range (k + 1), minHypercubeTheta n i) ≤
      (2 * k + 1) * minHypercubeTheta n k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; clear hn; simp only [Nat.add_sub_cancel] at hk
  induction m generalizing k with
  | zero =>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by simpa using hk) with rfl | rfl
    · simp
    · rw [Nat.zero_add, sum_range_succ, sum_range_one, minHypercubeTheta_zero,
        show minHypercubeTheta 1 1 = 1 from minHypercubeTheta_two_pow_pred le_rfl]; decide
  | succ m ih =>
    by_cases hk_low : k ≤ 2 ^ m
    · have hstep : ∀ i ∈ range (k + 1),
          minHypercubeTheta (m + 2) i = minHypercubeTheta (m + 1) i + i := fun i hi ↦ by
        have hi_le : i ≤ 2 ^ (m + 2 - 1) := by
          rw [show m + 2 - 1 = m + 1 by omega]
          exact (Nat.lt_succ_iff.mp (mem_range.mp hi)).trans
            (hk_low.trans (Nat.pow_le_pow_right (by decide) (by omega)))
        simpa only [show m + 2 - 1 = m + 1 by omega] using
          minHypercubeTheta_of_le_half (n := m + 2) (by omega) hi_le
      rw [sum_congr rfl hstep, sum_add_distrib, Nat.mul_add,
        hstep k (mem_range.mpr (Nat.lt_succ_self k)), Nat.mul_add]
      have hih := ih hk_low
      have hid := sum_range_id_mul_two (k + 1)
      rw [Nat.add_sub_cancel, mul_comm _ 2] at hid
      have hquad : (k + 1) * k ≤ (2 * k + 1) * k := Nat.mul_le_mul_right k (by omega)
      omega
    · by_contra hnot; push Not at hnot
      have htheta_ge : ∀ j, 2 ^ m ≤ j → j ≤ 2 ^ (m + 1) →
          2 ^ (m + 1) ≤ minHypercubeTheta (m + 2) j := fun j hj1 hj2 ↦ by
        have hq := minHypercubeTheta_ge_quarter (n := m + 2) (by omega)
          (by simpa only [show m + 2 - 2 = m by omega] using hj1)
          (by simpa only [show m + 2 - 1 = m + 1 by omega] using hj2)
        rwa [minHypercubeTheta_two_pow_sub_two (by omega), show m + 2 - 1 = m + 1 by omega] at hq
      have hsplit : range (2 ^ (m + 1) + 1) = range (k + 1) ∪ Ico (k + 1) (2 ^ (m + 1) + 1) := by
        ext i; simp only [mem_range, mem_union, mem_Ico]; omega
      have hdisj : Disjoint (range (k + 1)) (Ico (k + 1) (2 ^ (m + 1) + 1)) :=
        Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
          rw [mem_range] at hi1; rw [mem_Ico] at hi2; omega
      have htail : (2 ^ (m + 1) - k) * 2 ^ (m + 1) ≤
          ∑ i ∈ Ico (k + 1) (2 ^ (m + 1) + 1), minHypercubeTheta (m + 2) i := by
        calc (2 ^ (m + 1) - k) * 2 ^ (m + 1)
            = ∑ _i ∈ Ico (k + 1) (2 ^ (m + 1) + 1), 2 ^ (m + 1) := by
                rw [sum_const, Nat.card_Ico, smul_eq_mul]; congr 1; omega
          _ ≤ ∑ i ∈ Ico (k + 1) (2 ^ (m + 1) + 1), minHypercubeTheta (m + 2) i :=
                sum_le_sum fun i hi ↦ htheta_ge i
                  (by rw [mem_Ico] at hi; omega) (by rw [mem_Ico] at hi; omega)
      have hhead : (2 * k + 1) * 2 ^ (m + 1) <
          2 * ∑ i ∈ range (k + 1), minHypercubeTheta (m + 2) i :=
        lt_of_le_of_lt (Nat.mul_le_mul_left _ (htheta_ge k (by omega) hk)) hnot
      have htotal := sum_minHypercubeTheta_le_half (n := m + 2) (by omega)
      simp only [show m + 2 - 1 = m + 1 by omega,
        show 2 * (m + 2) - 2 = 2 * (m + 1) by omega] at htotal
      have hpow_sq : 2 ^ (2 * (m + 1)) = 2 ^ (m + 1) * 2 ^ (m + 1) := by rw [two_mul, pow_add]
      rw [hsplit, sum_union hdisj, hpow_sq] at htotal
      have halg : (2 * k + 1) * 2 ^ (m + 1) + 2 * ((2 ^ (m + 1) - k) * 2 ^ (m + 1)) =
          2 * (2 ^ (m + 1) * 2 ^ (m + 1)) + 2 ^ (m + 1) := by
        calc (2 * k + 1) * 2 ^ (m + 1) + 2 * ((2 ^ (m + 1) - k) * 2 ^ (m + 1))
            = (2 * (k + (2 ^ (m + 1) - k)) + 1) * 2 ^ (m + 1) := by ring
          _ = 2 * (2 ^ (m + 1) * 2 ^ (m + 1)) + 2 ^ (m + 1) := by rw [Nat.add_sub_of_le hk]; ring
      have hpos : 0 < 2 ^ (m + 1) := by positivity
      omega

private lemma natCeil_two_pow_div_twentyFour_le_sub_three {n : ℕ} (hn : 3 ≤ n) :
    ⌈(2 : ℝ) ^ n / 24⌉₊ ≤ 2 ^ (n - 3) := by
  rw [Nat.ceil_le, Nat.cast_pow, Nat.cast_ofNat, two_pow_eq_mul_sub hn]; norm_num
  linarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) (n - 3)]

private lemma minHypercubeTheta_natCeil_eq {n : ℕ} (hn : 3 ≤ n) :
    minHypercubeTheta n ⌈(2 : ℝ) ^ n / 24⌉₊ = 2 * ⌈(2 : ℝ) ^ n / 24⌉₊ + 2 ^ (n - 3) := by
  have hy := (takagiPartial_guuY_and_guuP hn).1; rw [guuY_def] at hy
  set α : ℕ := ⌈(2 : ℝ) ^ n / 24⌉₊
  have hα_pow : α ≤ 2 ^ n := (natCeil_two_pow_div_twentyFour_le_sub_three hn).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  rw [takagiPartial_dyadic_eq_minHypercubeTheta hα_pow] at hy
  have hpow : (2 : ℝ) ^ n = 8 * (2 : ℝ) ^ (n - 3) := by rw [two_pow_eq_mul_sub hn]; norm_num
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hmul : ((minHypercubeTheta n α : ℝ) - 2 * (α : ℝ)) / (2 : ℝ) ^ n = 1 / 8 := by
    rw [sub_div, mul_div_assoc]; exact hy
  rw [div_eq_iff h2n, hpow] at hmul
  exact_mod_cast (by push_cast; linarith :
    (minHypercubeTheta n α : ℝ) = ((2 * α + 2 ^ (n - 3) : ℕ) : ℝ))

/-- For `3 ≤ n`, `2 * ⌈2 ^ n / 24⌉₊ ≤ minHypercubeTheta n ⌈2 ^ n / 24⌉₊`. -/
theorem two_mul_natCeil_div_twentyFour_le_minHypercubeTheta {n : ℕ} (hn : 3 ≤ n) :
    2 * ⌈(2 : ℝ) ^ n / 24⌉₊ ≤ minHypercubeTheta n ⌈(2 : ℝ) ^ n / 24⌉₊ := by
  rw [minHypercubeTheta_natCeil_eq hn]; exact Nat.le_add_right _ _

/-- For `3 ≤ n` and `α_n = ⌈2 ^ n / 24⌉₊`, `minHypercubeTheta n α_n - 2 * α_n = 2 ^ (n - 3)`
and `minHypercubeTheta n (2 ^ (n - 1) - α_n) = 5 * 2 ^ (n - 3)`. -/
theorem minHypercubeTheta_natCeil_div_twentyFour {n : ℕ} (hn : 3 ≤ n) :
    minHypercubeTheta n ⌈(2 : ℝ) ^ n / 24⌉₊ - 2 * ⌈(2 : ℝ) ^ n / 24⌉₊ = 2 ^ (n - 3) ∧
      minHypercubeTheta n (2 ^ (n - 1) - ⌈(2 : ℝ) ^ n / 24⌉₊) = 5 * 2 ^ (n - 3) := by
  refine ⟨by rw [minHypercubeTheta_natCeil_eq hn, Nat.add_sub_cancel_left], ?_⟩
  have hα_le1 : ⌈(2 : ℝ) ^ n / 24⌉₊ ≤ 2 ^ (n - 1) :=
    (natCeil_two_pow_div_twentyFour_le_sub_three hn).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hp := (takagiPartial_guuY_and_guuP hn).2
  have hp_eq : guuP n = ((2 ^ (n - 1) - ⌈(2 : ℝ) ^ n / 24⌉₊ : ℕ) : ℝ) / 2 ^ n := by
    rw [guuP_def, guuY_def]; set α : ℕ := ⌈(2 : ℝ) ^ n / 24⌉₊
    have h2n1 : (2 : ℝ) ^ (n - 1) ≠ 0 := by positivity
    rw [Nat.cast_sub hα_le1, Nat.cast_pow, Nat.cast_ofNat,
      two_pow_eq_mul_sub (n := n) (k := 1) (by omega)]; field_simp [h2n1]
  set α : ℕ := ⌈(2 : ℝ) ^ n / 24⌉₊
  have hsub_le : 2 ^ (n - 1) - α ≤ 2 ^ n :=
    (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hpow : (2 : ℝ) ^ n = 8 * (2 : ℝ) ^ (n - 3) := by rw [two_pow_eq_mul_sub hn]; norm_num
  rw [hp_eq, takagiPartial_dyadic_eq_minHypercubeTheta hsub_le, div_eq_iff h2n, hpow] at hp
  exact_mod_cast (by push_cast; linarith :
    (minHypercubeTheta n (2 ^ (n - 1) - α) : ℝ) = ((5 * 2 ^ (n - 3) : ℕ) : ℝ))

/-! ### 3. Exact Kernel Verification of the Level-$12$ Grid Inequalities -/

private def takagiScaled (r u : ℕ) : ℤ := 7 * 2 ^ (24 - r) * (thetaRec r u : ℤ)

private def guuBivarScaled (r u v : ℕ) : ℤ :=
  7 * 2 ^ (24 - r) *
    ((thetaRec r v : ℤ) + (thetaRec r (u - v) : ℤ) - 2 * (v : ℤ))

private def guuQuadScaled (k : ℕ) : ℤ := 21 * 2 ^ 22 - 64 * ((k : ℤ) - 2048) ^ 2

private lemma takagiScaled_eq {r u : ℕ} (hr : r ≤ 12) (hu : u ≤ 2 ^ r) :
    (takagiScaled r u : ℝ) = 7 * 4096 ^ 2 * takagiPartial r ((u : ℝ) / 2 ^ r) := by
  rw [takagiPartial_dyadic_eq_minHypercubeTheta hu, minHypercubeTheta_eq_thetaRec hu]
  dsimp only [takagiScaled]; push_cast
  have h24 : (4096 : ℝ) ^ 2 = (2 : ℝ) ^ (24 - r) * (2 : ℝ) ^ r := by
    rw [← pow_add, show 24 - r + r = 24 by omega]; norm_num
  have h2r : (2 : ℝ) ^ r ≠ 0 := by positivity
  rw [h24]; field_simp [h2r]

private lemma guuBivarScaled_eq {r u v : ℕ} (hr : r ≤ 12) (hvu : v ≤ u) (hu : u ≤ 2 ^ r) :
    (guuBivarScaled r u v : ℝ) =
      7 * 4096 ^ 2 * guuBivar r ((u : ℝ) / 2 ^ r) ((v : ℝ) / 2 ^ r) := by
  have hv : v ≤ 2 ^ r := hvu.trans hu
  have huv : u - v ≤ 2 ^ r := (Nat.sub_le u v).trans hu
  rw [guuBivar_def, show (u : ℝ) / 2 ^ r - (v : ℝ) / 2 ^ r = ((u - v : ℕ) : ℝ) / 2 ^ r by
      rw [← sub_div, Nat.cast_sub hvu],
    takagiPartial_dyadic_eq_minHypercubeTheta hv, minHypercubeTheta_eq_thetaRec hv,
    takagiPartial_dyadic_eq_minHypercubeTheta huv, minHypercubeTheta_eq_thetaRec huv]
  dsimp only [guuBivarScaled]; push_cast
  have h24 : (4096 : ℝ) ^ 2 = (2 : ℝ) ^ (24 - r) * (2 : ℝ) ^ r := by
    rw [← pow_add, show 24 - r + r = 24 by omega]; norm_num
  have h2r : (2 : ℝ) ^ r ≠ 0 := by positivity
  rw [h24]; field_simp [h2r]

private lemma guuQuadScaled_eq (k : ℕ) :
    (guuQuadScaled k : ℝ) = 7 * 4096 ^ 2 * guuQuadratic ((k : ℝ) / 4096) := by
  rw [guuQuadratic_def]; dsimp only [guuQuadScaled]; push_cast; ring

private lemma guuQuadratic_dyadic_twelve_mono {a b : ℕ} (hab : a ≤ b) (hb : b ≤ 2048) :
    guuQuadratic ((a : ℝ) / 4096) ≤ guuQuadratic ((b : ℝ) / 4096) := by
  have h1 : (a : ℝ) / 4096 ≤ (b : ℝ) / 4096 :=
    div_le_div_of_nonneg_right (by exact_mod_cast hab) (by norm_num)
  have h2 : (b : ℝ) / 4096 ≤ 1 / 2 := by
    have : (b : ℝ) ≤ 2048 := by exact_mod_cast hb
    linarith
  exact guuQuadratic_monoOn_Iic_half (Set.mem_Iic.mpr (by linarith)) (Set.mem_Iic.mpr h2) h1

private inductive CoverTree where
  | leaf (r u v : ℕ)
  | splitX (m : ℕ) (left right : CoverTree)
  | splitY (m : ℕ) (low high : CoverTree)

private def checkLeafV1 (i_lo i_hi j_lo j_hi r u v : ℕ) : Bool :=
  let s := 2 ^ (12 - r)
  let rhs := guuQuadScaled (min (i_hi + 1) 2048)
  (1 ≤ r) && (r ≤ 12) && (v < u) && (u + 1 ≤ 2 ^ (r - 1)) &&
    (u * s ≤ i_lo) && (i_hi ≤ (u + 1) * s) && (v * s ≤ j_lo) && (j_hi ≤ (v + 1) * s) &&
    (rhs ≤ guuBivarScaled r u v) && (rhs ≤ guuBivarScaled r (u + 1) v) &&
    (rhs ≤ guuBivarScaled r u (v + 1)) && (rhs ≤ guuBivarScaled r (u + 1) (v + 1))

private def checkTreeV1 (i_lo i_hi j_lo j_hi : ℕ) : CoverTree → Bool
  | .leaf r u v => checkLeafV1 i_lo i_hi j_lo j_hi r u v
  | .splitX m left right =>
    (i_lo < m) && (m ≤ i_hi) &&
      checkTreeV1 i_lo (m - 1) j_lo j_hi left && checkTreeV1 m i_hi j_lo j_hi right
  | .splitY m low high =>
    (j_lo < m) && (m ≤ j_hi) &&
      checkTreeV1 i_lo i_hi j_lo (m - 1) low && checkTreeV1 i_lo i_hi m j_hi high

private lemma dyadic_twelve_mem_Icc {r u k : ℕ} (hr : r ≤ 12) (hk1 : u * 2 ^ (12 - r) ≤ k)
    (hk2 : k ≤ (u + 1) * 2 ^ (12 - r)) :
    (k : ℝ) / 4096 ∈ Set.Icc ((u : ℝ) / 2 ^ r) (((u + 1 : ℕ) : ℝ) / 2 ^ r) := by
  have h12 : (4096 : ℝ) = (2 : ℝ) ^ r * (2 : ℝ) ^ (12 - r) := by
    rw [← pow_add, show r + (12 - r) = 12 by omega]; norm_num
  have h2r : (0 : ℝ) < 2 ^ r := by positivity
  have hk1_r : (u : ℝ) * (2 : ℝ) ^ (12 - r) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hk2_r : (k : ℝ) ≤ ((u + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (12 - r) := by exact_mod_cast hk2
  exact ⟨(div_le_div_iff₀ h2r (by norm_num)).mpr (by nlinarith),
    (div_le_div_iff₀ (by norm_num) h2r).mpr (by nlinarith)⟩

private lemma sound_checkLeafV1 {i_lo i_hi j_lo j_hi r u v i j : ℕ}
    (hchk : checkLeafV1 i_lo i_hi j_lo j_hi r u v = true)
    (hi1 : i_lo ≤ i) (hi2 : i ≤ i_hi) (hj1 : j_lo ≤ j) (hj2 : j ≤ j_hi) :
    max (guuQuadratic ((i : ℝ) / 4096)) (guuQuadratic (((i + 1 : ℕ) : ℝ) / 4096)) ≤
      guuBivar 12 ((i : ℝ) / 4096) ((j : ℝ) / 4096) := by
  unfold checkLeafV1 at hchk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hr1, hr12⟩, hvu⟩, hu_half⟩, hi_lo⟩, hi_hi⟩, hj_lo⟩, hj_hi⟩,
    hc00⟩, hc10⟩, hc01⟩, hc11⟩
  have hu_pow : u + 1 ≤ 2 ^ r := hu_half.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hus_2048 : (u + 1) * 2 ^ (12 - r) ≤ 2048 := by
    have hmul : 2 ^ (r - 1) * 2 ^ (12 - r) = 2048 := by
      rw [← pow_add, show r - 1 + (12 - r) = 11 by omega]; decide
    exact (Nat.mul_le_mul_right _ hu_half).trans hmul.le
  have hcorners := guuBivar_ge_min_corners (n := r) (i := u + 1) (j := v + 1)
    (by omega) (by omega) hu_pow
    (by simpa only [Nat.add_sub_cancel] using
      dyadic_twelve_mem_Icc hr12 (hi_lo.trans hi1) (hi2.trans hi_hi))
    (by simpa only [Nat.add_sub_cancel] using
      dyadic_twelve_mem_Icc hr12 (hj_lo.trans hj1) (hj2.trans hj_hi))
  simp only [Nat.add_sub_cancel] at hcorners; set K : ℕ := min (i_hi + 1) 2048
  have hscale_le : ∀ a b : ℕ, b ≤ a → a ≤ 2 ^ r → guuQuadScaled K ≤ guuBivarScaled r a b →
      guuQuadratic ((K : ℝ) / 4096) ≤ guuBivar r ((a : ℝ) / 2 ^ r) ((b : ℝ) / 2 ^ r) := by
    intro a b hba ha hle
    have hreal : (guuQuadScaled K : ℝ) ≤ (guuBivarScaled r a b : ℝ) := by exact_mod_cast hle
    rw [guuQuadScaled_eq, guuBivarScaled_eq hr12 hba ha] at hreal; linarith
  have hK_le_r := (le_min (le_min (hscale_le u v hvu.le (by omega) hc00)
      (hscale_le (u + 1) v (by omega) hu_pow hc10))
    (le_min (hscale_le u (v + 1) (by omega) (by omega) hc01)
      (hscale_le (u + 1) (v + 1) (by omega) hu_pow hc11))).trans hcorners
  have hji : j ≤ i := by have := Nat.mul_le_mul_right (2 ^ (12 - r)) (by omega : v + 1 ≤ u); omega
  have hi_2048 : i ≤ 2048 := (hi2.trans hi_hi).trans hus_2048
  have hi_r : (i : ℝ) ≤ 2048 := by exact_mod_cast hi_2048
  have hr_le_12 : guuBivar r ((i : ℝ) / 4096) ((j : ℝ) / 4096) ≤
      guuBivar 12 ((i : ℝ) / 4096) ((j : ℝ) / 4096) :=
    guuBivar_mono hr12 (by positivity)
      (div_le_div_of_nonneg_right (by exact_mod_cast hji) (by norm_num)) (by linarith)
  have hmax_le : max (guuQuadratic ((i : ℝ) / 4096))
      (guuQuadratic (((i + 1 : ℕ) : ℝ) / 4096)) ≤ guuQuadratic ((K : ℝ) / 4096) := by
    rcases lt_or_eq_of_le hi_2048 with hi_lt | hi_eq
    · exact max_le
        (guuQuadratic_dyadic_twelve_mono (le_min (by omega) (by omega)) (min_le_right _ _))
        (guuQuadratic_dyadic_twelve_mono (le_min (by omega) (by omega)) (min_le_right _ _))
    · conv_rhs => rw [show K = 2048 from le_antisymm (min_le_right _ _) (le_min (by omega) le_rfl),
        show guuQuadratic (((2048 : ℕ) : ℝ) / 4096) = 3 / 4 by rw [guuQuadratic_def]; norm_num]
      exact max_le (guuQuadratic_le_three_fourths _) (guuQuadratic_le_three_fourths _)
  exact hmax_le.trans (hK_le_r.trans hr_le_12)

private lemma sound_checkTreeV1 : ∀ (t : CoverTree) {i_lo i_hi j_lo j_hi i j : ℕ},
    checkTreeV1 i_lo i_hi j_lo j_hi t = true → i_lo ≤ i → i ≤ i_hi → j_lo ≤ j → j ≤ j_hi →
      max (guuQuadratic ((i : ℝ) / 4096)) (guuQuadratic (((i + 1 : ℕ) : ℝ) / 4096)) ≤
        guuBivar 12 ((i : ℝ) / 4096) ((j : ℝ) / 4096)
  | .leaf _ _ _, _, _, _, _, _, _, hchk, hi1, hi2, hj1, hj2 =>
    sound_checkLeafV1 hchk hi1 hi2 hj1 hj2
  | .splitX m left right, _, _, _, _, i, _, hchk, hi1, hi2, hj1, hj2 => by
    unfold checkTreeV1 at hchk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨_, _⟩, hleft⟩, hright⟩; by_cases him : i < m
    · exact sound_checkTreeV1 left hleft hi1 (by omega) hj1 hj2
    · exact sound_checkTreeV1 right hright (by omega) hi2 hj1 hj2
  | .splitY m low high, _, _, _, _, _, j, hchk, hi1, hi2, hj1, hj2 => by
    unfold checkTreeV1 at hchk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨_, _⟩, hlow⟩, hhigh⟩; by_cases hjm : j < m
    · exact sound_checkTreeV1 low hlow hi1 hi2 hj1 (by omega)
    · exact sound_checkTreeV1 high hhigh hi1 hi2 (by omega) hj2

private def coverTreeV1 : CoverTree :=
  .splitX 2048 (.splitX 1024 (.splitY 512 (.splitY 256 (.leaf 4 3 0) (.leaf 4 3 1)) (.splitX 896
    (.leaf 4 3 2) (.leaf 5 7 4))) (.splitX 1536 (.splitX 1280 (.splitY 512 (.leaf 3 2 0) (.splitX
    1152 (.leaf 4 4 2) (.leaf 5 9 4))) (.splitY 512 (.splitY 256 (.leaf 4 5 0) (.leaf 4 5 1))
    (.splitX 1408 (.leaf 5 10 4) (.leaf 5 11 4)))) (.splitX 1792 (.splitY 512 (.splitY 256
    (.splitX 1664 (.leaf 5 12 1) (.leaf 5 13 1)) (.splitX 1664 (.splitY 384 (.leaf 5 12 2)
    (.splitX 1600 (.splitY 448 (.leaf 6 24 6) (.splitX 1568 (.leaf 4 6 1) (.splitY 480 (.leaf 7 49
    14) (.leaf 7 49 15)))) (.splitY 448 (.leaf 6 25 6) (.leaf 6 25 7)))) (.splitY 384 (.leaf 5 13
    2) (.leaf 5 13 3)))) (.splitX 1664 (.splitX 1600 (.splitY 576 (.splitX 1568 (.leaf 4 6 2)
    (.splitY 544 (.leaf 7 49 16) (.leaf 7 49 17))) (.leaf 6 24 9)) (.splitY 576 (.splitX 1632
    (.leaf 6 25 8) (.splitY 544 (.leaf 7 51 16) (.leaf 7 51 17))) (.splitX 1632 (.leaf 6 25 9)
    (.splitY 608 (.splitX 1648 (.leaf 7 51 18) (.splitY 592 (.leaf 8 103 36) (.leaf 8 103 37)))
    (.splitX 1648 (.leaf 8 102 38) (.splitX 1656 (.splitY 616 (.leaf 9 206 76) (.splitX 1652
    (.leaf 10 412 154) (.leaf 10 413 154))) (.splitY 616 (.leaf 9 207 76) (.leaf 9 207 77))))))))
    (.splitX 1728 (.splitY 576 (.leaf 6 26 8) (.splitX 1696 (.splitY 608 (.leaf 7 52 18) (.splitX
    1680 (.leaf 8 104 38) (.leaf 8 105 38))) (.splitY 608 (.leaf 7 53 18) (.leaf 7 53 19))))
    (.splitY 576 (.leaf 6 27 8) (.leaf 6 27 9))))) (.splitY 512 (.splitY 256 (.splitX 1920
    (.splitX 1856 (.splitY 192 (.leaf 6 28 2) (.leaf 6 28 3)) (.splitY 192 (.splitX 1888 (.leaf 7
    58 5) (.leaf 7 59 5)) (.leaf 6 29 3))) (.splitX 1984 (.splitY 192 (.splitX 1952 (.splitX 1936
    (.splitY 176 (.leaf 8 120 10) (.leaf 8 120 11)) (.splitY 176 (.splitX 1944 (.leaf 9 242 21)
    (.leaf 9 243 21)) (.leaf 8 121 11))) (.splitX 1968 (.splitY 176 (.splitX 1960 (.leaf 9 244 21)
    (.leaf 9 245 21)) (.leaf 8 122 11)) (.splitY 176 (.leaf 8 123 10) (.leaf 8 123 11)))) (.leaf 6
    30 3)) (.splitY 192 (.splitX 2016 (.splitX 2000 (.splitY 176 (.leaf 8 124 10) (.leaf 8 124
    11)) (.splitY 176 (.splitX 2008 (.leaf 9 250 21) (.leaf 9 251 21)) (.leaf 8 125 11))) (.splitX
    2032 (.splitY 176 (.splitX 2024 (.splitX 2020 (.splitY 172 (.leaf 10 504 42) (.leaf 10 504
    43)) (.splitY 172 (.splitX 2022 (.leaf 11 1010 85) (.leaf 11 1011 85)) (.leaf 10 505 43)))
    (.splitX 2028 (.splitY 172 (.splitX 2026 (.leaf 12 2024 171) (.leaf 12 2026 171)) (.leaf 10
    506 43)) (.splitY 172 (.leaf 10 507 42) (.leaf 10 507 43)))) (.leaf 8 126 11)) (.splitY 176
    (.splitX 2040 (.splitX 2036 (.splitY 172 (.leaf 10 508 42) (.leaf 10 508 43)) (.splitY 172
    (.splitX 2038 (.leaf 11 1018 85) (.leaf 11 1019 85)) (.leaf 10 509 43))) (.splitX 2044
    (.splitY 172 (.splitX 2042 (.leaf 12 2040 171) (.leaf 12 2042 171)) (.leaf 10 510 43))
    (.splitY 172 (.splitX 2046 (.leaf 12 2044 171) (.leaf 12 2046 171)) (.leaf 10 511 43))))
    (.leaf 8 127 11)))) (.leaf 6 31 3)))) (.leaf 4 7 1)) (.splitX 1920 (.leaf 5 14 4) (.leaf 5 15
    4)))))) (.splitY 512 (.splitY 256 (.splitY 192 (.splitY 176 (.splitY 172 (.leaf 12 2047 171)
    (.leaf 10 511 43)) (.leaf 8 127 11)) (.leaf 6 31 3)) (.leaf 4 7 1)) (.leaf 5 15 4))

private lemma checkTreeV1_coverTreeV1 : checkTreeV1 819 2048 171 619 coverTreeV1 = true := by
  decide

/-- Level-$12$ dyadic grid lower bound: for `819 ≤ i ≤ 2048` and `171 ≤ j ≤ 619`,
`max (guuQuadratic (i / 4096)) (guuQuadratic ((i + 1) / 4096)) ≤
guuBivar 12 (i / 4096) (j / 4096)`. -/
theorem guuBivar_twelve_ge_max_guuQuadratic {i j : ℕ} (hi1 : 819 ≤ i) (hi2 : i ≤ 2048)
    (hj1 : 171 ≤ j) (hj2 : j ≤ 619) :
    max (guuQuadratic ((i : ℝ) / 4096)) (guuQuadratic (((i + 1 : ℕ) : ℝ) / 4096)) ≤
      guuBivar 12 ((i : ℝ) / 4096) ((j : ℝ) / 4096) :=
  sound_checkTreeV1 coverTreeV1 checkTreeV1_coverTreeV1 hi1 hi2 hj1 hj2

private def checkIntervalV2 (i_lo i_hi r u : ℕ) : Bool :=
  let s := 2 ^ (12 - r)
  let base := takagiScaled 12 170 - 7 * 4096 * 340
  let rhs := guuQuadScaled (i_hi + 1)
  (1 ≤ r) && (r ≤ 12) && (u + 1 ≤ 2 ^ r) &&
    (170 + u * s ≤ i_lo) && (i_hi ≤ 170 + (u + 1) * s) && (i_hi + 1 ≤ 2048) &&
    (rhs < base + takagiScaled r u) && (rhs < base + takagiScaled r (u + 1))

private lemma sound_checkIntervalV2 {i_lo i_hi r u i : ℕ}
    (hchk : checkIntervalV2 i_lo i_hi r u = true) (hi1 : i_lo ≤ i) (hi2 : i ≤ i_hi) :
    guuQuadratic (((i + 1 : ℕ) : ℝ) / 4096) < guuBivar 12 ((i : ℝ) / 4096) (170 / 4096) := by
  unfold checkIntervalV2 at hchk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨_, hr12⟩, hu_pow⟩, hi_lo⟩, hi_hi⟩, hihi_2048⟩, hlt0⟩, hlt1⟩
  let m : ℕ := i - 170
  have hm_mem := dyadic_twelve_mem_Icc (r := r) (u := u) (k := m) hr12
    (by dsimp only [m]; omega) (by dsimp only [m]; omega)
  have hmin_le := min_le_takagiPartial_on_dyadic (n := r) (k := u) (by omega) hm_mem
  have hm_4096 : m ≤ 4096 := by
    have := Nat.mul_le_mul_right (2 ^ (12 - r)) hu_pow
    have hmul : 2 ^ r * 2 ^ (12 - r) = 4096 := by
      rw [← pow_add, show r + (12 - r) = 12 by omega]; decide
    dsimp only [m]; omega
  have hmono : takagiPartial r ((m : ℝ) / 4096) ≤ takagiPartial 12 ((m : ℝ) / 4096) :=
    takagiPartial_mono hr12
      ⟨by positivity, (div_le_one (by norm_num)).mpr (by exact_mod_cast hm_4096)⟩
  have hsub : (i : ℝ) / 4096 - 170 / 4096 = (m : ℝ) / 4096 := by
    dsimp only [m]; rw [Nat.cast_sub (by omega : 170 ≤ i), Nat.cast_ofNat, sub_div]
  have hlt0_r : (guuQuadScaled (i_hi + 1) : ℝ) <
      (takagiScaled 12 170 : ℝ) - 7 * 4096 * 340 + (takagiScaled r u : ℝ) := by exact_mod_cast hlt0
  have hlt1_r : (guuQuadScaled (i_hi + 1) : ℝ) <
      (takagiScaled 12 170 : ℝ) - 7 * 4096 * 340 + (takagiScaled r (u + 1) : ℝ) := by
    exact_mod_cast hlt1
  rw [guuQuadScaled_eq, takagiScaled_eq le_rfl (by decide), takagiScaled_eq hr12 (by omega)]
    at hlt0_r
  rw [guuQuadScaled_eq, takagiScaled_eq le_rfl (by decide), takagiScaled_eq hr12 hu_pow] at hlt1_r
  simp only [Nat.cast_ofNat, show (2 : ℝ) ^ 12 = 4096 by norm_num] at hlt0_r hlt1_r
  have hstrict : guuQuadratic (((i_hi + 1 : ℕ) : ℝ) / 4096) <
      guuBivar 12 ((i : ℝ) / 4096) (170 / 4096) := by
    rw [guuBivar_def, hsub]
    rcases min_cases (takagiPartial r ((u : ℝ) / 2 ^ r))
      (takagiPartial r (((u + 1 : ℕ) : ℝ) / 2 ^ r)) with ⟨hmin_eq, _⟩ | ⟨hmin_eq, _⟩ <;>
    · rw [hmin_eq] at hmin_le; linarith
  exact lt_of_le_of_lt (guuQuadratic_dyadic_twelve_mono (Nat.succ_le_succ hi2) hihi_2048) hstrict

private lemma checkIntervalsV2_all :
    (checkIntervalV2 819 1193 3 1 && checkIntervalV2 1194 1449 4 4 &&
      checkIntervalV2 1450 1705 4 5 && checkIntervalV2 1706 1961 4 6 &&
      checkIntervalV2 1962 1963 6 28) = true := by decide

/-- Strict level-$12$ lower bound along `j = 170`: for `819 ≤ i ≤ 1963`,
`guuQuadratic ((i + 1) / 4096) < guuBivar 12 (i / 4096) (170 / 4096)`. -/
theorem guuQuadratic_lt_guuBivar_twelve_170 {i : ℕ} (hi1 : 819 ≤ i) (hi2 : i ≤ 1963) :
    guuQuadratic (((i + 1 : ℕ) : ℝ) / 4096) < guuBivar 12 ((i : ℝ) / 4096) (170 / 4096) := by
  have hall := checkIntervalsV2_all; simp only [Bool.and_eq_true] at hall
  rcases hall with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  by_cases c1 : i ≤ 1193
  · exact sound_checkIntervalV2 h1 hi1 c1
  · by_cases c2 : i ≤ 1449
    · exact sound_checkIntervalV2 h2 (by omega) c2
    · by_cases c3 : i ≤ 1705
      · exact sound_checkIntervalV2 h3 (by omega) c3
      · by_cases c4 : i ≤ 1961
        · exact sound_checkIntervalV2 h4 (by omega) c4
        · exact sound_checkIntervalV2 h5 (by omega) hi2

/-! ### 4. Analytic Subcases for the Middle-Type Quadratic Lower Bound -/

private lemma guuY_twelve_eq : guuY 12 = 171 / 4096 := by
  rw [guuY_def, natCeil_two_pow_div_twentyFour_of_even (by decide) (by decide)]; norm_num

private lemma guuP_four_eq : guuP 4 = 7 / 16 := by
  rw [guuP_def, guuY_def, natCeil_two_pow_div_twentyFour_of_even (by decide) (by decide)]; norm_num

private lemma five_eighths_le_takagiPartial_of_mem_Icc_guuP :
    ∀ (r : ℕ) (_ : 1 ≤ r) {m : ℕ}, 2 * r + 4 ≤ m →
      ∀ {z : ℝ}, z ∈ Set.Icc (guuP 4) (guuP (2 * r + 4)) → 5 / 8 ≤ takagiPartial m z
  | 0, hr => False.elim (absurd hr (by decide))
  | 1, _ => fun hm _ hz ↦
    five_eighths_le_takagiPartial_on_Icc (N := 6) (by decide) (by decide) hm hz
  | r + 2, _ => fun hm z hz ↦ by
    rcases le_total z (guuP (2 * (r + 1) + 4)) with hle | hge
    · exact five_eighths_le_takagiPartial_of_mem_Icc_guuP (r + 1) (by omega) (by omega) ⟨hz.1, hle⟩
    · exact five_eighths_le_takagiPartial_on_Icc (N := 2 * (r + 2) + 4) ⟨r + 4, by omega⟩
        (by omega) hm ⟨hge, hz.2⟩

private lemma three_fourths_le_guuBivar_guuY {m n : ℕ} (hm12 : 12 ≤ m) (hmn : m ≤ n) {x : ℝ}
    (hx1 : 1963 / 4096 ≤ x) (hx2 : x ≤ 1 / 2) : 3 / 4 ≤ guuBivar n x (guuY m) := by
  have hym_le : guuY m ≤ 171 / 4096 := guuY_twelve_eq ▸ guuY_anti (by decide) hm12
  have hz_lo : guuP 4 ≤ x - guuY m := by rw [guuP_four_eq]; linarith
  have hz_hi : x - guuY m ≤ guuP m := by rw [guuP_def]; linarith
  have ht_ge : 5 / 8 ≤ takagiPartial m (x - guuY m) := by
    rcases Nat.even_or_odd m with ⟨q, rfl⟩ | hOdd
    · rw [show guuP (q + q) = guuP (2 * (q - 2) + 4) from congrArg guuP (by omega)] at hz_hi
      exact five_eighths_le_takagiPartial_of_mem_Icc_guuP (q - 2) (by omega) (by omega)
        ⟨hz_lo, hz_hi⟩
    · have hp_odd := guuP_eq_sub_one_of_odd hOdd (by omega)
      obtain ⟨q, rfl⟩ := hOdd
      rw [hp_odd, show 2 * q + 1 - 1 = 2 * (q - 2) + 4 by omega] at hz_hi
      exact five_eighths_le_takagiPartial_of_mem_Icc_guuP (q - 2) (by omega) (by omega)
        ⟨hz_lo, hz_hi⟩
  have hy_val := (takagiPartial_guuY_and_guuP (n := m) (by omega)).1
  have hm_ge : 3 / 4 ≤ guuBivar m x (guuY m) := by rw [guuBivar_def]; linarith
  exact hm_ge.trans (guuBivar_mono hmn (guuY_nonneg m) (by linarith) (by linarith))

private lemma exists_even_guuY_interval {n : ℕ} (hn12 : 12 ≤ n) {y : ℝ}
    (hyn : guuY n < y) (hy12 : y < guuY 12) (hne : ∀ j, 12 ≤ j → j ≤ n → y ≠ guuY j) :
    ∃ J : ℕ, Even J ∧ 14 ≤ J ∧ J ≤ n ∧ guuY J < y ∧ y < guuY (J - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn12; clear hn12
  induction d with
  | zero => exact absurd (hyn.trans hy12) (lt_irrefl _)
  | succ d ih =>
    rcases lt_or_ge (guuY (12 + d)) y with hgt | hle
    · obtain ⟨J, hEven, hJ14, hJle, hlo, hhi⟩ := ih hgt (fun j hj1 hj2 ↦ hne j hj1 (by omega))
      exact ⟨J, hEven, hJ14, by omega, hlo, hhi⟩
    · have hlt_prev : y < guuY (12 + d) := lt_of_le_of_ne hle (hne (12 + d) (by omega) (by omega))
      rcases Nat.even_or_odd (12 + (d + 1)) with hEven | hOdd
      · refine ⟨12 + (d + 1), hEven, by obtain ⟨r, hr⟩ := hEven; omega, le_rfl, hyn, ?_⟩
        simpa only [show 12 + (d + 1) - 1 = 12 + d by omega] using hlt_prev
      · have heq := guuY_eq_sub_one_of_odd hOdd (by omega)
        rw [show 12 + (d + 1) - 1 = 12 + d by omega] at heq; linarith

private lemma nat_index_mem_dyadic_Icc {x D : ℝ} {M : ℕ} (hM : 1 ≤ M) (hx_pos : 0 ≤ x)
    (hx_hi : x ≤ (M : ℝ) / D) (hD : 0 < D) :
    let i := min ⌊D * x⌋₊ (M - 1)
    i ≤ M - 1 ∧ x ∈ Set.Icc ((i : ℝ) / D) (((i + 1 : ℕ) : ℝ) / D) := by
  intro i; refine ⟨min_le_right _ _, ?_⟩
  rcases lt_or_eq_of_le hx_hi with hlt | rfl
  · have hfl_lt : ⌊D * x⌋₊ < M :=
      (Nat.floor_lt (mul_nonneg hD.le hx_pos)).mpr ((lt_div_iff₀' hD).mp hlt)
    rw [show i = ⌊D * x⌋₊ from min_eq_left (by omega)]
    exact ⟨(div_le_iff₀' hD).mpr (Nat.floor_le (mul_nonneg hD.le hx_pos)),
      (le_div_iff₀' hD).mpr (by push_cast; exact (Nat.lt_floor_add_one _).le)⟩
  · have hi_eq : i = M - 1 := by
      dsimp only [i]; rw [mul_div_cancel₀ _ hD.ne', Nat.floor_natCast]
      exact min_eq_right (by omega)
    rw [hi_eq, show M - 1 + 1 = M by omega]
    exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le M 1) hD.le, le_rfl⟩

private lemma guuQuadratic_le_guuBivar_case_i {n : ℕ} (hn12 : 12 ≤ n) {x y : ℝ}
    (hx1 : 1 / 5 < x) (hx2 : x ≤ 1 / 2) (hyx : y ≤ x)
    (hy1 : 171 / 4096 ≤ y) (hy2 : y ≤ 1 / 24 + 7 / 64) : guuQuadratic x ≤ guuBivar n x y := by
  have hi_spec := nat_index_mem_dyadic_Icc (x := x) (D := 4096) (M := 2048) (by decide)
    (by linarith) (by norm_num; linarith) (by norm_num)
  set i : ℕ := min ⌊(4096 : ℝ) * x⌋₊ (2048 - 1)
  have hi_lo : 819 ≤ i := le_min (Nat.le_floor (by push_cast; linarith)) (by decide)
  have hi_hi : i ≤ 2047 := hi_spec.1
  set j : ℕ := ⌊(4096 : ℝ) * y⌋₊
  have hj_lo : 171 ≤ j := Nat.le_floor (by push_cast; linarith)
  have hj_lt : j < 619 := (Nat.floor_lt (by linarith)).mpr (by push_cast; linarith)
  have hy_mem : y ∈ Set.Icc ((j : ℝ) / 4096) (((j + 1 : ℕ) : ℝ) / 4096) :=
    ⟨(div_le_iff₀' (by norm_num)).mpr (Nat.floor_le (by linarith)),
      (le_div_iff₀' (by norm_num)).mpr (by push_cast; exact (Nat.lt_floor_add_one _).le)⟩
  have hsq := guuBivar_ge_min_corners (n := 12) (i := i + 1) (j := j + 1)
    (by omega) (by omega) (by omega)
    (by simpa only [Nat.add_sub_cancel, show (2 : ℝ) ^ 12 = 4096 by norm_num] using hi_spec.2)
    (by simpa only [Nat.add_sub_cancel, show (2 : ℝ) ^ 12 = 4096 by norm_num] using hy_mem)
  simp only [Nat.add_sub_cancel, show (2 : ℝ) ^ 12 = 4096 by norm_num] at hsq
  have ha12 := (le_min
    (le_min ((le_max_right _ _).trans (guuBivar_twelve_ge_max_guuQuadratic
        hi_lo (by omega) hj_lo (by omega)))
      ((le_max_left _ _).trans (guuBivar_twelve_ge_max_guuQuadratic
        (i := i + 1) (by omega) (by omega) hj_lo (by omega))))
    (le_min ((le_max_right _ _).trans (guuBivar_twelve_ge_max_guuQuadratic
        (j := j + 1) hi_lo (by omega) (by omega) (by omega)))
      ((le_max_left _ _).trans (guuBivar_twelve_ge_max_guuQuadratic
        (i := i + 1) (j := j + 1) (by omega) (by omega) (by omega) (by omega))))).trans hsq
  have hci1 : ((i + 1 : ℕ) : ℝ) / 4096 ≤ 1 / 2 := by
    have : ((i + 1 : ℕ) : ℝ) ≤ 2048 := by exact_mod_cast (by omega : i + 1 ≤ 2048)
    linarith
  exact (guuQuadratic_monoOn_Iic_half (Set.mem_Iic.mpr hx2) (Set.mem_Iic.mpr hci1)
    hi_spec.2.2).trans (ha12.trans (guuBivar_mono hn12 (by linarith) hyx (by linarith)))

private lemma guuQuadratic_le_guuBivar_case_ii {n : ℕ} (hn12 : 12 ≤ n) {x y : ℝ}
    (hx1 : 1 / 5 < x) (hx2 : x ≤ 1963 / 4096) (hyx : y ≤ x)
    (hy1 : 1 / 24 ≤ y) (hy2 : y ≤ 171 / 4096) : guuQuadratic x ≤ guuBivar n x y := by
  have hi_spec := nat_index_mem_dyadic_Icc (x := x) (D := 4096) (M := 1963) (by decide)
    (by linarith) (by norm_num; linarith) (by norm_num)
  set i : ℕ := min ⌊(4096 : ℝ) * x⌋₊ (1963 - 1)
  have hi_lo : 819 ≤ i := le_min (Nat.le_floor (by push_cast; linarith)) (by decide)
  have hi_hi : i ≤ 1962 := hi_spec.1
  have hsq := guuBivar_ge_min_corners (n := 12) (i := i + 1) (j := 171) (x := x) (y := y)
    (by decide) (by omega) (by omega)
    (by simpa only [Nat.add_sub_cancel, show (2 : ℝ) ^ 12 = 4096 by norm_num] using hi_spec.2)
    ⟨by norm_num; linarith, by norm_num; linarith⟩
  simp only [Nat.add_sub_cancel, show (171 - 1 : ℕ) = 170 from rfl, Nat.cast_ofNat,
    show (2 : ℝ) ^ 12 = 4096 by norm_num] at hsq
  have hc10 := (guuQuadratic_dyadic_twelve_mono (Nat.le_succ (i + 1)) (by omega)).trans
    (guuQuadratic_lt_guuBivar_twelve_170 (i := i + 1) (by omega) (by omega)).le
  have ha12 := (le_min
    (le_min (guuQuadratic_lt_guuBivar_twelve_170 hi_lo (by omega)).le hc10)
    (le_min ((le_max_right _ _).trans (guuBivar_twelve_ge_max_guuQuadratic
        (j := 171) hi_lo (by omega) le_rfl (by decide)))
      ((le_max_left _ _).trans (guuBivar_twelve_ge_max_guuQuadratic
        (i := i + 1) (j := 171) (by omega) (by omega) le_rfl (by decide))))).trans hsq
  have hci1 : ((i + 1 : ℕ) : ℝ) / 4096 ≤ 1 / 2 := by
    have : ((i + 1 : ℕ) : ℝ) ≤ 1963 := by exact_mod_cast (by omega : i + 1 ≤ 1963)
    linarith
  exact (guuQuadratic_monoOn_Iic_half (Set.mem_Iic.mpr (by linarith))
    (Set.mem_Iic.mpr hci1) hi_spec.2.2).trans
      (ha12.trans (guuBivar_mono hn12 (by linarith) hyx (by linarith)))

private lemma guuQuadratic_le_guuBivar_case_iv {n : ℕ} (hn12 : 12 ≤ n) {x y : ℝ}
    (hx1 : 1963 / 4096 ≤ x) (hx2 : x ≤ 1 / 2) (hyn : guuY n ≤ y) (hy12 : y ≤ guuY 12)
    (hne : ∀ j, 12 ≤ j → j ≤ n → y ≠ guuY j) : guuQuadratic x ≤ guuBivar n x y := by
  obtain ⟨J, hEven, hJ14, hJn, hJ_lo, hJ_hi⟩ := exists_even_guuY_interval hn12
    (lt_of_le_of_ne hyn (hne n hn12 le_rfl).symm) (lt_of_le_of_ne hy12 (hne 12 le_rfl hn12)) hne
  set v : ℕ := ⌈(2 : ℝ) ^ J / 24⌉₊
  have hv_lo : guuY J = (v : ℝ) / 2 ^ J := guuY_def J
  have hv_hi : guuY (J - 1) = ((v + 1 : ℕ) : ℝ) / 2 ^ J := by
    have hstep := guuY_sub_one_sub_guuY_of_even hEven (by omega)
    rw [show guuY (J - 1) = guuY J + 1 / 2 ^ J by linarith, hv_lo, Nat.cast_add, Nat.cast_one,
      add_div]
  let u_min : ℕ := 1963 * 2 ^ (J - 12)
  let u_max : ℕ := 2 ^ (J - 1)
  have h2J : (0 : ℝ) < 2 ^ J := by positivity
  have hu_min_eq : (u_min : ℝ) / 2 ^ J = 1963 / 4096 := by
    have h2J12 : (2 : ℝ) ^ (J - 12) ≠ 0 := by positivity
    dsimp only [u_min]; rw [two_pow_eq_mul_sub (n := J) (k := 12) (by omega)]; push_cast
    field_simp [h2J12]; norm_num
  have hu_max_eq : (u_max : ℝ) / 2 ^ J = 1 / 2 := by
    have h2J1 : (2 : ℝ) ^ (J - 1) ≠ 0 := by positivity
    dsimp only [u_max]; rw [two_pow_eq_mul_sub (n := J) (k := 1) (by omega)]; push_cast
    field_simp [h2J1]
  have hu_spec := nat_index_mem_dyadic_Icc (x := x) (D := (2 : ℝ) ^ J) (M := u_max)
    Nat.one_le_two_pow (by linarith) (hu_max_eq ▸ hx2) h2J
  set u : ℕ := min ⌊(2 : ℝ) ^ J * x⌋₊ (u_max - 1)
  have hu_max_gt : u_min ≤ u_max - 1 := by
    have hpow : u_max = 2048 * 2 ^ (J - 12) := by
      dsimp only [u_max]; rw [show J - 1 = 11 + (J - 12) by omega, pow_add]; ring
    have hpos : 0 < 2 ^ (J - 12) := by positivity
    dsimp only [u_min]; omega
  have hu_lo : u_min ≤ u := le_min
    (Nat.le_floor ((div_le_iff₀' h2J).mp (hu_min_eq.trans_le hx1))) hu_max_gt
  have hu_hi : u + 1 ≤ u_max := by
    have h1 := hu_spec.1; have hpos : 1 ≤ u_max := Nat.one_le_two_pow; omega
  have hu_ge : 1963 / 4096 ≤ (u : ℝ) / 2 ^ J :=
    hu_min_eq ▸ div_le_div_of_nonneg_right (by exact_mod_cast hu_lo) h2J.le
  have hu1_le : ((u + 1 : ℕ) : ℝ) / 2 ^ J ≤ 1 / 2 :=
    hu_max_eq ▸ div_le_div_of_nonneg_right (by exact_mod_cast hu_hi) h2J.le
  have hu_lt_u1 : (u : ℝ) / 2 ^ J ≤ ((u + 1 : ℕ) : ℝ) / 2 ^ J :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ u) h2J.le
  have hv1_lt_u1 : v + 1 < u + 1 := by
    have hv1_hi : ((v + 1 : ℕ) : ℝ) / 2 ^ J ≤ 171 / 4096 := by
      rw [← hv_hi, ← guuY_twelve_eq]; exact guuY_anti (by decide) (by omega)
    exact_mod_cast (div_lt_div_iff_of_pos_right h2J).mp
      (by linarith : ((v + 1 : ℕ) : ℝ) / 2 ^ J < ((u + 1 : ℕ) : ℝ) / 2 ^ J)
  have hu1_pow : u + 1 ≤ 2 ^ J := hu_hi.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hsq := guuBivar_ge_min_corners (n := J) (i := u + 1) (j := v + 1)
    (by omega) hv1_lt_u1 hu1_pow
    (by simpa only [Nat.add_sub_cancel] using hu_spec.2)
    ⟨by simpa only [Nat.add_sub_cancel, ← hv_lo] using hJ_lo.le,
      by simpa only [← hv_hi] using hJ_hi.le⟩
  simp only [Nat.add_sub_cancel, ← hv_lo, ← hv_hi] at hsq
  have haJ : 3 / 4 ≤ guuBivar J x y := (le_min
    (le_min (three_fourths_le_guuBivar_guuY (by omega) le_rfl hu_ge (hu_lt_u1.trans hu1_le))
      (three_fourths_le_guuBivar_guuY (by omega) le_rfl (hu_ge.trans hu_lt_u1) hu1_le))
    (le_min (three_fourths_le_guuBivar_guuY (by omega) (by omega) hu_ge (hu_lt_u1.trans hu1_le))
      (three_fourths_le_guuBivar_guuY (by omega) (by omega)
        (hu_ge.trans hu_lt_u1) hu1_le))).trans hsq
  have hy_le_x : y ≤ x := by rw [guuY_twelve_eq] at hy12; linarith
  exact (guuQuadratic_le_three_fourths x).trans
    (haJ.trans (guuBivar_mono hJn (le_trans (guuY_nonneg n) hyn) hy_le_x (by linarith)))

/-! ### 5. Bivariate Slice Bridge and Middle-Type Quadratic Lower Bound on $\theta(n, k, t)$ -/

/-- Bivariate lower bound on `minHypercubeThetaOfType n k t`: for `1 ≤ n`, `2 * t ≤ k`, and
`k ≤ 2 ^ (n - 1)`, `2 ^ n * guuBivar n (k / 2 ^ n) (t / 2 ^ n) ≤ minHypercubeThetaOfType n k t`. -/
theorem two_pow_mul_guuBivar_le_minHypercubeThetaOfType {n k t : ℕ} (hn : 1 ≤ n)
    (htk : 2 * t ≤ k) (hk : k ≤ 2 ^ (n - 1)) :
    (2 : ℝ) ^ n * guuBivar n ((k : ℝ) / 2 ^ n) ((t : ℝ) / 2 ^ n) ≤
      (minHypercubeThetaOfType n k t : ℝ) := by
  set x : ℝ := (k : ℝ) / 2 ^ n
  set y : ℝ := (t : ℝ) / 2 ^ n
  have h2n1 : (0 : ℝ) < 2 ^ (n - 1) := by positivity
  have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by rw [two_pow_eq_mul_sub hn]; norm_num
  have ht_half : t ≤ 2 ^ (n - 1) := by omega
  have hkt_half : k - t ≤ 2 ^ (n - 1) := by omega
  have hy_mem : y ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by positivity, by
    dsimp only [y]; rw [hpow, div_le_div_iff₀ (by positivity) two_pos]
    have : (t : ℝ) ≤ (2 : ℝ) ^ (n - 1) := by exact_mod_cast ht_half
    linarith⟩
  have hxy_eq : x - y = ((k - t : ℕ) : ℝ) / 2 ^ n := by
    dsimp only [x, y]; rw [← sub_div, Nat.cast_sub (by omega : t ≤ k)]
  have hxy_mem : x - y ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by rw [hxy_eq]; positivity, by
    rw [hxy_eq, hpow, div_le_div_iff₀ (by positivity) two_pos]
    have : ((k - t : ℕ) : ℝ) ≤ (2 : ℝ) ^ (n - 1) := by exact_mod_cast hkt_half
    linarith⟩
  have h2y : 2 * y = (t : ℝ) / 2 ^ (n - 1) := by dsimp only [y]; rw [hpow]; field_simp [h2n1.ne']
  have h2xy : 2 * (x - y) = ((k - t : ℕ) : ℝ) / 2 ^ (n - 1) := by
    rw [hxy_eq, hpow]; field_simp [h2n1.ne']
  have hy_dbl := takagiPartial_two_mul hn hy_mem
  rw [h2y, takagiPartial_dyadic_eq_minHypercubeTheta ht_half] at hy_dbl
  have hxy_dbl := takagiPartial_two_mul hn hxy_mem
  rw [h2xy, takagiPartial_dyadic_eq_minHypercubeTheta hkt_half] at hxy_dbl
  have hident : (2 : ℝ) ^ n * guuBivar n x y =
      ((minHypercubeTheta (n - 1) t + minHypercubeTheta (n - 1) (k - t) +
        (k - 2 * t) : ℕ) : ℝ) := by
    rw [guuBivar_def, Nat.cast_add, Nat.cast_add, Nat.cast_sub htk, Nat.cast_mul,
      Nat.cast_ofNat]
    have h1 : (minHypercubeTheta (n - 1) t : ℝ) =
        (2 : ℝ) ^ (n - 1) * (2 * (takagiPartial n y - y)) := by
      rw [← hy_dbl]; field_simp [h2n1.ne']
    have h2 : (minHypercubeTheta (n - 1) (k - t) : ℝ) =
        (2 : ℝ) ^ (n - 1) * (2 * (takagiPartial n (x - y) - (x - y))) := by
      rw [← hxy_dbl]; field_simp [h2n1.ne']
    have hx_mul : (2 : ℝ) ^ n * x = (k : ℝ) := by dsimp only [x]; field_simp [h2n1.ne', hpow]
    have hy_mul : (2 : ℝ) ^ n * y = (t : ℝ) := by dsimp only [y]; field_simp [h2n1.ne', hpow]
    rw [h1, h2, ← hx_mul, ← hy_mul, hpow]; ring
  rw [hident]; exact_mod_cast minHypercubeThetaOfType_ge hn htk hk

/-- Middle-type quadratic lower bound in division form: for `3 ≤ n`, `0 < t`,
`2 * t ≤ k ≤ 2 ^ (n - 1)`, and `1 / 24 ≤ t / 2 ^ n ≤ 1 / 24 + 7 / 64`,
`2 ^ n * guuQuadratic (k / 2 ^ n) ≤ minHypercubeThetaOfType n k t`. -/
theorem minHypercubeThetaOfType_ge_guuQuadratic_mid_div {n k t : ℕ} (hn : 3 ≤ n) (ht0 : 0 < t)
    (htk : 2 * t ≤ k) (hk : k ≤ 2 ^ (n - 1)) (ht_lo : (1 : ℝ) / 24 ≤ (t : ℝ) / 2 ^ n)
    (ht_hi : (t : ℝ) / 2 ^ n ≤ 1 / 24 + 7 / 64) :
    (2 : ℝ) ^ n * guuQuadratic ((k : ℝ) / 2 ^ n) ≤
      (minHypercubeThetaOfType n k t : ℝ) := by
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hy_pos : 0 < (t : ℝ) / 2 ^ n := div_pos (Nat.cast_pos.mpr ht0) h2n
  rcases le_or_gt ((k : ℝ) / 2 ^ n) (1 / 5) with hx_small | hx_gt
  · linarith [mul_neg_of_pos_of_neg h2n (guuQuadratic_neg_of_le_one_fifth hx_small),
      Nat.cast_nonneg (minHypercubeThetaOfType n k t) (α := ℝ)]
  · refine le_trans ?_ (two_pow_mul_guuBivar_le_minHypercubeThetaOfType (by omega) htk hk)
    refine mul_le_mul_of_nonneg_left ?_ h2n.le
    set x : ℝ := (k : ℝ) / 2 ^ n; set y : ℝ := (t : ℝ) / 2 ^ n
    have hyx : y ≤ x := div_le_div_of_nonneg_right (by exact_mod_cast (by omega : t ≤ k)) h2n.le
    have hx_half : x ≤ 1 / 2 := by
      have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
        rw [two_pow_eq_mul_sub (by omega : 1 ≤ n)]; norm_num
      dsimp only [x]; rw [hpow, div_le_div_iff₀ (by positivity) two_pos]
      have hk_r : (k : ℝ) ≤ (2 : ℝ) ^ (n - 1) := by exact_mod_cast hk
      linarith
    rcases le_or_gt n 12 with hn_le12 | hn_gt12
    · let d : ℕ := 12 - n; let i : ℕ := k * 2 ^ d; let j : ℕ := t * 2 ^ d
      have h12 : (4096 : ℝ) = (2 : ℝ) ^ n * (2 : ℝ) ^ d := by
        rw [← pow_add, show n + d = 12 by omega]; norm_num
      have h2d : (2 : ℝ) ^ d ≠ 0 := by positivity
      have hx_i : x = (i : ℝ) / 4096 := by
        dsimp only [x, i]; rw [h12]; push_cast; field_simp [h2n.ne', h2d]
      have hy_j : y = (j : ℝ) / 4096 := by
        dsimp only [y, j]; rw [h12]; push_cast; field_simp [h2n.ne', h2d]
      have hi1 : 819 ≤ i := by
        have : 4096 < 5 * i := by
          exact_mod_cast (by rw [hx_i] at hx_gt; linarith : (4096 : ℝ) < 5 * (i : ℝ))
        omega
      have hi2 : i ≤ 2048 := by
        have hmul : 2 ^ (n - 1) * 2 ^ d = 2048 := by
          rw [← pow_add, show n - 1 + d = 11 by omega]; decide
        exact (Nat.mul_le_mul_right _ hk).trans hmul.le
      have hj1 : 171 ≤ j := by
        have : 4096 ≤ 24 * j := by
          exact_mod_cast (by rw [hy_j] at ht_lo; linarith : (4096 : ℝ) ≤ 24 * (j : ℝ))
        omega
      have hj2 : j ≤ 619 := by
        have : 192 * j ≤ 29 * 4096 := by
          exact_mod_cast (by rw [hy_j] at ht_hi; linarith : 192 * (j : ℝ) ≤ 29 * 4096)
        omega
      have hstab := guuBivar_dyadic_add (n := n) (d := d) (k := k) (t := t)
        (by omega) (hk.trans (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [show n + d = 12 by omega] at hstab
      change guuQuadratic x ≤ guuBivar n x y
      have hstab' : guuBivar 12 x y = guuBivar n x y := hstab
      rw [← hstab', hx_i, hy_j]
      exact (le_max_left _ _).trans (guuBivar_twelve_ge_max_guuQuadratic hi1 hi2 hj1 hj2)
    · have hn12 : 12 ≤ n := by omega
      rcases le_or_gt (171 / 4096 : ℝ) y with hy_ge171 | hy_lt171
      · exact guuQuadratic_le_guuBivar_case_i hn12 hx_gt hx_half hyx hy_ge171 ht_hi
      · rcases le_or_gt x (1963 / 4096) with hx_le1963 | hx_gt1963
        · exact guuQuadratic_le_guuBivar_case_ii hn12 hx_gt hx_le1963 hyx ht_lo hy_lt171.le
        · by_cases hex : ∃ j, 12 ≤ j ∧ j ≤ n ∧ y = guuY j
          · obtain ⟨j, hj12, hjn, hyj⟩ := hex
            change guuQuadratic x ≤ guuBivar n x y; rw [hyj]
            exact (guuQuadratic_le_three_fourths x).trans
              (three_fourths_le_guuBivar_guuY hj12 hjn hx_gt1963.le hx_half)
          · push Not at hex
            have hceil : ⌈(2 : ℝ) ^ n / 24⌉₊ ≤ t := Nat.ceil_le.mpr (by
              have h := (div_le_div_iff₀ (by norm_num) h2n).mp ht_lo; linarith)
            have hyn : guuY n ≤ y := guuY_def n ▸
              div_le_div_of_nonneg_right (by exact_mod_cast hceil) h2n.le
            exact guuQuadratic_le_guuBivar_case_iv hn12 hx_gt1963.le hx_half hyn
              (guuY_twelve_eq.symm ▸ hy_lt171.le) hex

/-- Middle-type quadratic lower bound on `minHypercubeThetaOfType n k t`: for integers `n, k, t`
with `3 ≤ n`, `0 < t`, `2 * t ≤ k ≤ 2 ^ (n - 1)`, and `1 / 24 ≤ 2 ^ (-n) * t ≤ 1 / 24 + 7 / 64`,
`2 ^ n * guuQuadratic (2 ^ (-n) * k) ≤ minHypercubeThetaOfType n k t`. -/
theorem minHypercubeThetaOfType_ge_guuQuadratic_mid {n k t : ℕ} (hn : 3 ≤ n) (ht0 : 0 < t)
    (htk : 2 * t ≤ k) (hk : k ≤ 2 ^ (n - 1))
    (ht_lo : (1 : ℝ) / 24 ≤ (2 : ℝ) ^ (-(n : ℤ)) * (t : ℝ))
    (ht_hi : (2 : ℝ) ^ (-(n : ℤ)) * (t : ℝ) ≤ 1 / 24 + 7 / 64) :
    (2 : ℝ) ^ n * guuQuadratic ((2 : ℝ) ^ (-(n : ℤ)) * (k : ℝ)) ≤
      (minHypercubeThetaOfType n k t : ℝ) := by
  have hzpow : ∀ m : ℕ, (2 : ℝ) ^ (-(n : ℤ)) * (m : ℝ) = (m : ℝ) / 2 ^ n := fun m ↦ by
    rw [zpow_neg, zpow_natCast, inv_mul_eq_div]
  rw [hzpow t] at ht_lo ht_hi; rw [hzpow k]
  exact minHypercubeThetaOfType_ge_guuQuadratic_mid_div hn ht0 htk hk ht_lo ht_hi

end Papers.arxiv_2108_08177
