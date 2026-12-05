module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hacène Belbachir, Yahia Djemmada, and Slimane Hadj-Brahim, "Unified Bernoulli-Euler polynomials of
Apostol type", arXiv:2102.00137 (v1), https://arxiv.org/abs/2102.00137. Original paper copyright
(c) 2021 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2102_00137.BasicAndGenerating

/-!
# Counterexamples for Statement Discrepancies in `arXiv:2102.00137v1`

This module provides compiling Lean 4 counterexamples on genuine real, complex, and formal
power-series carriers, satisfying all standing hypotheses of Belbachir, Djemmada, and Hadj-Brahim
(`arXiv:2102.00137v1`), documenting the mathematical statement discrepancies summarized in
`README.md#formalization-notes`:

1. **Definition 1 (``, lines 128–142)**: for $\lambda = 2 \in \mathbb{R}_+^*$ and
   $\mu = 3 \in \mathbb{R}_+ \setminus \{1\}$ (so $\lambda = \mu - 1$ with $\mu \ne 2$), the
   denominator $\lambda e^t + (1 - \mu)$ vanishes at $t = 0$ while the numerator
   $2 - \mu + \frac{\mu}{2} t$ evaluates to $-1 \ne 0$, so no formal power series
   $F \in \mathbb{R}\llbracket X \rrbracket$ satisfies
   $(\lambda \exp(X) + (1 - \mu)) F(X) = (2 - \mu + \frac{\mu}{2} X) \exp(x X)$, and the real
   generating function tends to $\infty$ in absolute value as $t \to 0$.
2. **Convergence-region formulas in eq. (1) (``, line 73) and
   Definition 1 (lines 134–141)**: for $\lambda = 2 > 0$, $t = -\ln 2$ satisfies
   $\lvert t + \ln \lambda \rvert = 0 < 2\pi$ while $\lambda e^t - 1 = 0$; similarly, for
   $\lambda = 2, \mu = 0$ ($0 \le \mu < 1$), $z = -\ln 2 + \pi i$ satisfies
   $\lvert \ln(\frac{\lambda}{1 - \mu}) + z \rvert = \pi < 2\pi$ while
   $\lambda e^z + (1 - \mu) = 0$.
3. **Section 5 third theorem (lines 276–287)**: at $n = 2$, $\lambda = 2 > 0$,
   $\mu = 2 \in \mathbb{R}_+ \setminus \{1\}$ ($\lambda \ne \mu - 1$), and $x = 0$, the printed
   matrix $\Upsilon_{n,k}(x, \lambda, \mu)$ (using $\mathfrak{B}_n(\cdot, \lambda)$ in column 1)
   gives left-hand side $6$ whereas the printed right-hand side is $-4$; moreover, even with the
   column-1 parameter repaired to $\frac{\lambda}{1 - \mu}$, the left-hand side is $-2 \ne -4$,
   showing that the coefficient $-n(n - 1)\mu$ on the right-hand side also omits a factor of
   $\frac{1}{2}$.
4. **Section 6 Corollary (``, lines 324–330)**: at $n = 1$, $\lambda = 1 > 0$,
   $\mu = 0 \in \mathbb{R}_+ \setminus \{1\}$, $x = 0$, and $y = 1$,
   $\int_0^1 \mathfrak{V}_1(z; 1; 0)\,\mathrm{d}z = \int_0^1 (z - \frac{1}{2})\,\mathrm{d}z = 0$,
   whereas $\frac{1}{2} \sum_{k=0}^1 \binom{1}{k} \mathfrak{V}_k(0; 1; 0) \cdot 1^{2 - k} =
   \frac{1}{4}$.

## Main declarations

- `Papers.arxiv_2102_00137.not_exists_powerSeries_def1_at_two_three`,
  `Papers.arxiv_2102_00137.tendsto_atTop_abs_genFun_at_two_three`: pole of Definition 1 at
  $t = 0$ for $\lambda = 2, \mu = 3$
- `Papers.arxiv_2102_00137.apostolBernoulli_denom_zero_in_paper_disk`,
  `Papers.arxiv_2102_00137.unifiedApostol_denom_zero_in_paper_disk`: poles inside the stated
  convergence disks of eq. (1) and Definition 1
- `Papers.arxiv_2102_00137.section5_thm3_paper_lhs_at_two_two_zero`,
  `Papers.arxiv_2102_00137.section5_thm3_fixed_lhs_at_two_two_zero`,
  `Papers.arxiv_2102_00137.section5_thm3_counterexample_paper`,
  `Papers.arxiv_2102_00137.section5_thm3_rhs_factor_counterexample`: disproof of the unedited
  Section 5 third theorem and of its unscaled right-hand side at
  $n = 2, \lambda = 2, \mu = 2, x = 0$
- `Papers.arxiv_2102_00137.section6_cor_int1_counterexample`: disproof of the unedited Section 6
  Corollary (``) at $n = 1, \lambda = 1, \mu = 0, x = 0, y = 1$

## Source correspondence

- `ijpa_12_Sep_2020.tex`: lines 72–74, 128–142, 276–287, 324–330

## Formalization Notes

See `README.md#formalization-notes` for full mathematical context and repaired statements.
-/

public section

namespace Papers.arxiv_2102_00137

open Finset Polynomial Filter Topology

/-! ### 1. Pole at $t = 0$ in Definition 1 When $\lambda = \mu - 1$ and $\mu \ne 2$ -/

/-- Counterexample to Definition 1 (``) when $\lambda = \mu - 1$ and $\mu \ne 2$:
for $\lambda = 2 > 0$ and $\mu = 3 \in \mathbb{R}_+ \setminus \{1\}$, no formal power series
$F \in \mathbb{R}\llbracket X \rrbracket$ satisfies the defining generating relation
$(\lambda \exp(X) + (1 - \mu)) F(X) = (2 - \mu + \frac{\mu}{2} X) \exp(x X)$. -/
theorem not_exists_powerSeries_def1_at_two_three (x : ℝ) :
    (0 : ℝ) < 2 ∧ (0 : ℝ) ≤ 3 ∧ (3 : ℝ) ≠ 1 ∧
      ¬ ∃ F : PowerSeries ℝ,
        (PowerSeries.C (2 : ℝ) * PowerSeries.exp ℝ + PowerSeries.C (1 - (3 : ℝ))) * F =
          (PowerSeries.C (2 - (3 : ℝ)) + PowerSeries.C ((3 : ℝ) / 2) * PowerSeries.X) *
            PowerSeries.rescale x (PowerSeries.exp ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  rintro ⟨F, hF⟩
  have h0 := congr_arg PowerSeries.constantCoeff hF
  have hresc : PowerSeries.constantCoeff (PowerSeries.rescale x (PowerSeries.exp ℝ)) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale, pow_zero, one_mul,
      PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_exp]
  simp only [map_mul, map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_exp,
    PowerSeries.constantCoeff_X, hresc, mul_one, mul_zero, add_zero] at h0
  norm_num at h0

/-- Analytic divergence witness for Definition 1 at $\lambda = 2 > 0$, $\mu = 3 \ne 1$, $x = 0$:
as $t \to 0$ through $t \ne 0$, the absolute value of
$\frac{2 - \mu + \frac{\mu}{2} t}{\lambda e^t + (1 - \mu)}$ tends to $+\infty$, so it admits no
finite limit or convergent Maclaurin series around $t = 0$. -/
theorem tendsto_atTop_abs_genFun_at_two_three :
    Tendsto
      (fun t : ℝ ↦ |(2 - (3 : ℝ) + ((3 : ℝ) / 2) * t) / ((2 : ℝ) * Real.exp t + (1 - (3 : ℝ)))|)
      (𝓝[≠] 0) atTop := by
  have hnum : Tendsto (fun t : ℝ ↦ |2 - (3 : ℝ) + ((3 : ℝ) / 2) * t|) (𝓝[≠] 0) (𝓝 1) := by
    have hc : Continuous (fun t : ℝ ↦ |2 - (3 : ℝ) + ((3 : ℝ) / 2) * t|) := by fun_prop
    have h0 : |2 - (3 : ℝ) + ((3 : ℝ) / 2) * (0 : ℝ)| = 1 := by norm_num
    have ht : Tendsto (fun t : ℝ ↦ |2 - (3 : ℝ) + ((3 : ℝ) / 2) * t|) (𝓝[≠] 0)
        (𝓝 (|2 - (3 : ℝ) + ((3 : ℝ) / 2) * (0 : ℝ)|)) :=
      (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    rwa [h0] at ht
  have hden : Tendsto (fun t : ℝ ↦ |(2 : ℝ) * Real.exp t + (1 - (3 : ℝ))|)
      (𝓝[≠] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun t : ℝ ↦ |(2 : ℝ) * Real.exp t + (1 - (3 : ℝ))|) := by fun_prop
      have h0 : |(2 : ℝ) * Real.exp 0 + (1 - (3 : ℝ))| = 0 := by norm_num
      have ht : Tendsto (fun t : ℝ ↦ |(2 : ℝ) * Real.exp t + (1 - (3 : ℝ))|) (𝓝[≠] 0)
          (𝓝 (|(2 : ℝ) * Real.exp 0 + (1 - (3 : ℝ))|)) :=
        (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      rwa [h0] at ht
    · refine eventually_nhdsWithin_of_forall fun t ht ↦ abs_pos.mpr ?_
      intro hz
      have hexp : Real.exp t = Real.exp 0 := by rw [Real.exp_zero]; linarith
      exact ht (Real.exp_injective hexp)
  have hinv : Tendsto (fun t : ℝ ↦ |(2 : ℝ) * Real.exp t + (1 - (3 : ℝ))|⁻¹) (𝓝[≠] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp hden
  refine (Filter.Tendsto.pos_mul_atTop zero_lt_one hnum hinv).congr fun t ↦ ?_
  rw [abs_div, ← div_eq_mul_inv]

/-! ### 2. Poles Inside Stated Convergence Regions in Eq. (1) and Definition 1 -/

/-- At $\lambda = 2 > 0$, $t = -\ln 2$ satisfies the stated inequality
$\lvert t + \ln \lambda \rvert < 2\pi$ of eq. (1) (``), yet the
denominator $\lambda e^t - 1$ vanishes at $t$. -/
theorem apostolBernoulli_denom_zero_in_paper_disk :
    ∃ (lam t : ℝ), 0 < lam ∧ |t + Real.log lam| < 2 * Real.pi ∧ lam * Real.exp t - 1 = 0 := by
  refine ⟨2, -Real.log 2, by norm_num, ?_, ?_⟩
  · simp only [neg_add_cancel, abs_zero]
    exact Real.two_pi_pos
  · rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num

/-- At $\lambda = 2 > 0$ and $\mu = 0$ ($0 \le \mu < 1$), $z = -\ln 2 + \pi i \in \mathbb{C}$
satisfies the stated inequality $\bigl\lvert \ln(\frac{\lambda}{1 - \mu}) + z \bigr\rvert < 2\pi$
of Definition 1 (line 137), yet the denominator $\lambda e^z + (1 - \mu)$ vanishes at $z$. -/
theorem unifiedApostol_denom_zero_in_paper_disk :
    ∃ (lam mu : ℝ) (z : ℂ),
      0 < lam ∧ 0 ≤ mu ∧ mu < 1 ∧
        ‖(Real.log (lam / (1 - mu)) : ℂ) + z‖ < 2 * Real.pi ∧
        (lam : ℂ) * Complex.exp z + (1 - (mu : ℂ)) = 0 := by
  refine ⟨2, 0, -(Real.log 2 : ℂ) + (Real.pi : ℂ) * Complex.I, by norm_num, by norm_num,
    by norm_num, ?_, ?_⟩
  · simp only [sub_zero, div_one, add_neg_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
    linarith [Real.pi_pos]
  · rw [Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
      Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    push_cast
    ring

/-! ### 3. Discrepancy in the Section 5 Third Theorem ($\Upsilon_{n,k}$ and Factor $\frac{1}{2}$) -/

private lemma apostolBernoulliNumber_one_of_ne_one {lam : ℝ} (hlam : lam ≠ 1) :
    apostolBernoulliNumber lam 1 = 1 / (lam - 1) := by
  have hc := congr_arg (PowerSeries.coeff 1) (PowerSeries.mul_apostolBernoulliNumberSeries lam)
  rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ,
    sum_range_one] at hc
  simp only [Nat.sub_zero, Nat.sub_self, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_exp,
    PowerSeries.coeff_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one,
    ↓reduceIte, one_ne_zero, sub_zero, PowerSeries.coeff_X, map_one, mul_one] at hc
  have hb0 : PowerSeries.coeff 0 (PowerSeries.apostolBernoulliNumberSeries lam) = 0 := by
    simpa [apostolBernoulliNumber_def] using apostolBernoulliNumber_zero_of_ne_one hlam
  rw [hb0, mul_zero, add_zero] at hc
  have hb1 : apostolBernoulliNumber lam 1 =
      PowerSeries.coeff 1 (PowerSeries.apostolBernoulliNumberSeries lam) := by
    simp [apostolBernoulliNumber_def]
  have hne : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam
  rw [hb1, eq_div_iff hne, mul_comm]
  exact hc

private lemma apostolBernoulliNumber_two_of_ne_one {lam : ℝ} (hlam : lam ≠ 1) :
    apostolBernoulliNumber lam 2 = -2 * lam / (lam - 1) ^ 2 := by
  have hc := congr_arg (PowerSeries.coeff 2) (PowerSeries.mul_apostolBernoulliNumberSeries lam)
  rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ,
    sum_range_succ, sum_range_one] at hc
  simp only [Nat.sub_zero, Nat.sub_self, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_exp,
    PowerSeries.coeff_one, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one,
    Nat.cast_ofNat, div_one, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, sub_zero,
    PowerSeries.coeff_X, map_one, mul_one] at hc
  have hb0 : PowerSeries.coeff 0 (PowerSeries.apostolBernoulliNumberSeries lam) = 0 := by
    simpa [apostolBernoulliNumber_def] using apostolBernoulliNumber_zero_of_ne_one hlam
  have hb1 : PowerSeries.coeff 1 (PowerSeries.apostolBernoulliNumberSeries lam) =
      1 / (lam - 1) := by
    simpa [apostolBernoulliNumber_def] using apostolBernoulliNumber_one_of_ne_one hlam
  have hb2 : apostolBernoulliNumber lam 2 =
      2 * PowerSeries.coeff 2 (PowerSeries.apostolBernoulliNumberSeries lam) := by
    simp [apostolBernoulliNumber_def, Nat.factorial_two]
  rw [hb0, hb1] at hc
  have hrat : (algebraMap ℚ ℝ (1 / 2) : ℝ) = 1 / 2 := by norm_num
  have h21 : ¬ ((2 : ℕ) = 1) := by decide
  rw [hrat, ite_eq_right_iff.mpr (fun h ↦ absurd h h21)] at hc
  have hne : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam
  have hne2 : (lam - 1) ^ 2 ≠ 0 := pow_ne_zero 2 hne
  rw [hb2, eq_div_iff hne2]
  have hc' : (lam - 1) * PowerSeries.coeff 2 (PowerSeries.apostolBernoulliNumberSeries lam) =
      -(lam / (lam - 1)) := by linear_combination hc
  calc
    2 * PowerSeries.coeff 2 (PowerSeries.apostolBernoulliNumberSeries lam) * (lam - 1) ^ 2
        = 2 * ((lam - 1) * PowerSeries.coeff 2 (PowerSeries.apostolBernoulliNumberSeries lam)) *
            (lam - 1) := by ring
    _ = 2 * -(lam / (lam - 1)) * (lam - 1) := by rw [hc']
    _ = -2 * lam := by field_simp [hne]

private lemma apostolBernoulliFun_zero_arg (n : ℕ) (lam : ℝ) :
    apostolBernoulliFun n 0 lam = apostolBernoulliNumber lam n := by
  rw [apostolBernoulliFun_def, Polynomial.eval_apostolBernoulli_zero]

private lemma apostolBernoulliFun_one_arg (n : ℕ) {lam : ℝ} (hlam : lam ≠ 0) :
    apostolBernoulliFun n 1 lam =
      (1 / lam) * (apostolBernoulliNumber lam n + if n = 1 then 1 else 0) := by
  have hdiff := Polynomial.eval_apostolBernoulli_add_one_sub lam n (0 : ℝ)
  rw [zero_add, Polynomial.eval_apostolBernoulli_zero, ← apostolBernoulliFun_def] at hdiff
  have hrhs : (n : ℝ) * (0 : ℝ) ^ (n - 1) = if n = 1 then 1 else 0 := by
    rcases n with _ | _ | n <;> simp
  rw [hrhs] at hdiff
  field_simp [hlam]
  linarith

/-- Exact evaluation of the left-hand side of the Section 5 third theorem (lines 279–287) with the
paper's printed matrix $\Upsilon_{n,k}$ at $n = 2, \lambda = 2, \mu = 2, x = 0$: the left-hand
side evaluates to $6$. -/
theorem section5_thm3_paper_lhs_at_two_two_zero :
    let lam : ℝ := 2
    let mu : ℝ := 2
    let x : ℝ := 0
    let upsilon_paper (n k : ℕ) (y : ℝ) : ℝ :=
      (mat2x2
        ((lam / (1 - mu)) * apostolBernoulliFun n (y + 1) lam)
        (unifiedApostolFun k y lam mu)
        (apostolBernoulliFun n y lam)
        ((lam / (1 - mu)) * unifiedApostolFun k (y + 1) lam mu)).det
    (mu - 1) * (∑ k ∈ Finset.Icc 1 2, ((2 : ℕ).choose k : ℝ) * upsilon_paper (2 - k) k (x / 2)) +
        (mu / 2 - 1) * apostolDet (lam / (1 - mu)) 2 0 (x / 2) = 6 := by
  have h2ne1 : (2 : ℝ) ≠ 1 := by norm_num
  have h2ne0 : (2 : ℝ) ≠ 0 := by norm_num
  have hb0_0 : apostolBernoulliFun 0 0 2 = 0 := by
    rw [apostolBernoulliFun_zero_arg, apostolBernoulliNumber_zero_of_ne_one h2ne1]
  have hb0_1 : apostolBernoulliFun 0 1 2 = 0 := by
    rw [apostolBernoulliFun_one_arg 0 h2ne0, apostolBernoulliNumber_zero_of_ne_one h2ne1]; norm_num
  have hb1_0 : apostolBernoulliFun 1 0 2 = 1 := by
    rw [apostolBernoulliFun_zero_arg, apostolBernoulliNumber_one_of_ne_one h2ne1]; norm_num
  have hb1_1 : apostolBernoulliFun 1 1 2 = 1 := by
    rw [apostolBernoulliFun_one_arg 1 h2ne0, apostolBernoulliNumber_one_of_ne_one h2ne1]; norm_num
  have hb2_0 : apostolBernoulliFun 2 0 2 = -4 := by
    rw [apostolBernoulliFun_zero_arg, apostolBernoulliNumber_two_of_ne_one h2ne1]; norm_num
  have hb2_1 : apostolBernoulliFun 2 1 2 = -2 := by
    rw [apostolBernoulliFun_one_arg 2 h2ne0, apostolBernoulliNumber_two_of_ne_one h2ne1]; norm_num
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [hIcc]
  simp only [det_mat2x2, unifiedApostolFun_two_right, zero_div, zero_add,
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton]
  norm_num [hb0_0, hb0_1, hb1_0, hb1_1, hb2_0, hb2_1]

/-- Exact evaluation of the left-hand side of the Section 5 third theorem when $\Upsilon_{n,k}$ is
repaired to use $\mathfrak{B}_n(\cdot, \frac{\lambda}{1 - \mu})$ in column 1 at
$n = 2, \lambda = 2, \mu = 2, x = 0$: the left-hand side evaluates to $-2$. -/
theorem section5_thm3_fixed_lhs_at_two_two_zero :
    let lam : ℝ := 2
    let mu : ℝ := 2
    let x : ℝ := 0
    let a : ℝ := lam / (1 - mu)
    let upsilon_fixed (n k : ℕ) (y : ℝ) : ℝ :=
      (mat2x2
        (a * apostolBernoulliFun n (y + 1) a)
        (unifiedApostolFun k y lam mu)
        (apostolBernoulliFun n y a)
        (a * unifiedApostolFun k (y + 1) lam mu)).det
    (mu - 1) * (∑ k ∈ Finset.Icc 1 2, ((2 : ℕ).choose k : ℝ) * upsilon_fixed (2 - k) k (x / 2)) +
        (mu / 2 - 1) * apostolDet a 2 0 (x / 2) = -2 := by
  have h2ne1 : (2 : ℝ) ≠ 1 := by norm_num
  have h2ne0 : (2 : ℝ) ≠ 0 := by norm_num
  have hm2ne1 : (-2 : ℝ) ≠ 1 := by norm_num
  have hm2ne0 : (-2 : ℝ) ≠ 0 := by norm_num
  have ha : (2 : ℝ) / (1 - (2 : ℝ)) = -2 := by norm_num
  have hb0_0 : apostolBernoulliFun 0 0 (-2) = 0 := by
    rw [apostolBernoulliFun_zero_arg, apostolBernoulliNumber_zero_of_ne_one hm2ne1]
  have hb0_1 : apostolBernoulliFun 0 1 (-2) = 0 := by
    rw [apostolBernoulliFun_one_arg 0 hm2ne0, apostolBernoulliNumber_zero_of_ne_one hm2ne1]
    norm_num
  have hb1_0 : apostolBernoulliFun 1 0 (-2) = -1 / 3 := by
    rw [apostolBernoulliFun_zero_arg, apostolBernoulliNumber_one_of_ne_one hm2ne1]; norm_num
  have hb1_1 : apostolBernoulliFun 1 1 (-2) = -1 / 3 := by
    rw [apostolBernoulliFun_one_arg 1 hm2ne0, apostolBernoulliNumber_one_of_ne_one hm2ne1]
    norm_num
  have hv1_0 : apostolBernoulliFun 1 0 2 = 1 := by
    rw [apostolBernoulliFun_zero_arg, apostolBernoulliNumber_one_of_ne_one h2ne1]; norm_num
  have hv1_1 : apostolBernoulliFun 1 1 2 = 1 := by
    rw [apostolBernoulliFun_one_arg 1 h2ne0, apostolBernoulliNumber_one_of_ne_one h2ne1]; norm_num
  have hv2_0 : apostolBernoulliFun 2 0 2 = -4 := by
    rw [apostolBernoulliFun_zero_arg, apostolBernoulliNumber_two_of_ne_one h2ne1]; norm_num
  have hv2_1 : apostolBernoulliFun 2 1 2 = -2 := by
    rw [apostolBernoulliFun_one_arg 2 h2ne0, apostolBernoulliNumber_two_of_ne_one h2ne1]; norm_num
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  dsimp only
  rw [ha, hIcc]
  simp only [det_mat2x2, unifiedApostolFun_two_right, zero_div, zero_add,
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton]
  norm_num [hb0_0, hb0_1, hb1_0, hb1_1, hv1_0, hv1_1, hv2_0, hv2_1]

/-- Counterexample to the unedited Section 5 third theorem (lines 276–287) on genuine domain
parameters ($n = 2 \ge 1$, $\lambda = 2 > 0$, $\mu = 2 \in \mathbb{R}_+ \setminus \{1\}$,
$\lambda \ne \mu - 1$, $x = 0$): the printed left-hand side is $6$, whereas the printed right-hand
side $n(\mu - 2)x^{n-1} - n(n - 1)\mu x^{n-2}$ is $-4$. -/
theorem section5_thm3_counterexample_paper :
    ∃ (lam mu x : ℝ) (n : ℕ),
      0 < lam ∧ 0 ≤ mu ∧ mu ≠ 1 ∧ lam ≠ mu - 1 ∧ 1 ≤ n ∧
        (mu - 1) *
            (∑ k ∈ Finset.Icc 1 n,
              (n.choose k : ℝ) *
                (mat2x2
                  ((lam / (1 - mu)) * apostolBernoulliFun (n - k) (x / 2 + 1) lam)
                  (unifiedApostolFun k (x / 2) lam mu)
                  (apostolBernoulliFun (n - k) (x / 2) lam)
                  ((lam / (1 - mu)) * unifiedApostolFun k (x / 2 + 1) lam mu)).det) +
          (mu / 2 - 1) * apostolDet (lam / (1 - mu)) n 0 (x / 2) ≠
        (n : ℝ) * (mu - 2) * x ^ (n - 1) - (n : ℝ) * ((n - 1 : ℕ) : ℝ) * mu * x ^ (n - 2) := by
  refine ⟨2, 2, 0, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, ?_⟩
  rw [section5_thm3_paper_lhs_at_two_two_zero]
  norm_num

/-- Counterexample showing that even after repairing $\Upsilon_{n,k}$ to use
$\mathfrak{B}_n(\cdot, \frac{\lambda}{1 - \mu})$ in column 1, the printed right-hand side
$n(\mu - 2)x^{n-1} - n(n - 1)\mu x^{n-2}$ of Section 5 (line 280) still disagrees at
$n = 2, \lambda = 2, \mu = 2, x = 0$ ($-2 \ne -4$) because it omits the factor $\frac{1}{2}$. -/
theorem section5_thm3_rhs_factor_counterexample :
    ∃ (lam mu x : ℝ) (n : ℕ),
      0 < lam ∧ 0 ≤ mu ∧ mu ≠ 1 ∧ lam ≠ mu - 1 ∧ 1 ≤ n ∧
        (mu - 1) *
            (∑ k ∈ Finset.Icc 1 n,
              (n.choose k : ℝ) *
                (mat2x2
                  ((lam / (1 - mu)) *
                    apostolBernoulliFun (n - k) (x / 2 + 1) (lam / (1 - mu)))
                  (unifiedApostolFun k (x / 2) lam mu)
                  (apostolBernoulliFun (n - k) (x / 2) (lam / (1 - mu)))
                  ((lam / (1 - mu)) * unifiedApostolFun k (x / 2 + 1) lam mu)).det) +
          (mu / 2 - 1) * apostolDet (lam / (1 - mu)) n 0 (x / 2) ≠
        (n : ℝ) * (mu - 2) * x ^ (n - 1) - (n : ℝ) * ((n - 1 : ℕ) : ℝ) * mu * x ^ (n - 2) := by
  refine ⟨2, 2, 0, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, ?_⟩
  rw [section5_thm3_fixed_lhs_at_two_two_zero]
  norm_num

/-! ### 4. Discrepancy in Section 6 Corollary (``) -/

/-- Counterexample to the unedited Section 6 Corollary (``, line 328) at
$n = 1, \lambda = 1 > 0, \mu = 0 \in \mathbb{R}_+ \setminus \{1\}, x = 0, y = 1$:
$\int_0^1 \mathfrak{V}_1(z; 1; 0)\,\mathrm{d}z = 0$, whereas the printed right-hand side
$\frac{1}{n + 1} \sum_{k=0}^n \binom{n}{k} \mathfrak{V}_k(x; \lambda; \mu) y^{n + 1 - k}$
evaluates to $\frac{1}{4}$. -/
theorem section6_cor_int1_counterexample :
    ∃ (lam mu x y : ℝ) (n : ℕ),
      0 < lam ∧ 0 ≤ mu ∧ mu ≠ 1 ∧ lam ≠ mu - 1 ∧ 0 < y ∧
        (∫ z in x..(x + y), unifiedApostolFun n z lam mu) ≠
          (1 / ((n : ℝ) + 1)) *
            ∑ k ∈ range (n + 1), (n.choose k : ℝ) * unifiedApostolFun k x lam mu *
              y ^ (n + 1 - k) := by
  refine ⟨1, 0, 0, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have hint : (∫ z in (0 : ℝ)..((0 : ℝ) + 1), unifiedApostolFun 1 z 1 0) = 0 := by
    simp only [zero_add, unifiedApostolFun_one_zero, eulerFun_one]
    have hd : ∀ z ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2 - u / 2) (z - 1 / 2) z := fun z _ ↦ by
      have h1 := ((hasDerivAt_pow 2 z).div_const (2 : ℝ)).sub
        ((hasDerivAt_id z).div_const (2 : ℝ))
      exact h1.congr_deriv (by ring)
    have hcont : Continuous (fun z : ℝ ↦ z - (1 / 2 : ℝ)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
    norm_num
  have hrhs : (1 / ((1 : ℕ) + 1 : ℝ)) *
      (∑ k ∈ range (1 + 1), ((1 : ℕ).choose k : ℝ) * unifiedApostolFun k 0 1 0 *
        (1 : ℝ) ^ (1 + 1 - k)) = 1 / 4 := by
    rw [sum_range_succ, sum_range_one]
    simp only [unifiedApostolFun_one_zero, eulerFun_zero, eulerFun_one]
    norm_num
  rw [hint, hrhs]
  norm_num

end Papers.arxiv_2102_00137
