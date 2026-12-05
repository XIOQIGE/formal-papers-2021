module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James David Nixon, "A Family of Bounded and
   Analytic Hyper-Operators", arXiv:2106.03935, https://arxiv.org/abs/2106.03935. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import PaperLib.Analysis.SpecialFunctions.SectorialStirling
import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import Papers.arxiv_2106_03935.GammaResidues

/-!
# Complex Stirling Asymptotics (`arXiv:2106.03935v1`)

This module formalizes the complex Stirling asymptotics of Section 2 of James David Nixon,
*A Family of Bounded and Analytic Hyper-Operators* (`arXiv:2106.03935v1`), including the
sectorial repair, the unrestricted cut-plane counterexample near negative-integer poles, and the
vertical-line modulus asymptotics for `Complex.Gamma`.

Specifically:
1. **Stirling asymptotic main factor** (`stirlingMainTerm`): defines
   $\sqrt{2\pi}\,z^{z - 1/2} e^{-z}$ on `ℂ` and establishes nonvanishing off `0`.
2. **Sectorial Stirling asymptotics**: proves
   $\Gamma(z) / (\sqrt{2\pi}\,z^{z - 1/2} e^{-z}) \to 1$ as $\|z\| \to \infty$ uniformly on every
   closed sector $|\arg(z)| \le \pi - \delta$ ($0 < \delta < \pi$).
3. **Unrestricted cut-plane counterexample**: constructs a sequence $z_n \in \mathbb{C} \setminus
   (-\infty, 0]$ with $|\arg(z_n)| < \pi$ and $\|z_n\| \to \infty$ near the negative-integer poles
   $-(n + 1)$ along which $\Gamma(z_n) / (\sqrt{2\pi}\,z_n^{z_n - 1/2} e^{-z_n})$ fails to tend to
   $1$, showing that the subsector margin $\delta > 0$ cannot be dropped.
4. **Vertical-line Stirling asymptotics**: proves
   $\|\Gamma(x + i y)\| / (\sqrt{2\pi}\,|y|^{x - 1/2} e^{-\pi |y| / 2}) \to 1$ as $|y| \to \infty$
   (along `Filter.cocompact ℝ`, `Filter.atTop`, and `Filter.atBot`) for every $x \in \mathbb{R}$.

## Main declarations

* `stirlingMainTerm`, `stirlingMainTerm_def`, `stirlingMainTerm_apply`,
  `stirlingMainTerm_ne_zero`: the complex Stirling main factor
  $\sqrt{2\pi}\,z^{z - 1/2} e^{-z}$ and its nonvanishing off the origin.
* `exists_norm_Gamma_div_stirlingMainTerm_sub_one_lt`,
  `tendsto_Gamma_div_stirlingMainTerm_sector`: quantitative and filter forms of Stirling's
  asymptotic theorem on closed sectors $|\arg(z)| \le \pi - \delta$ ($0 < \delta < \pi$).
* `exists_seq_abs_arg_lt_pi_not_tendsto_Gamma_div_stirlingMainTerm`: counterexample sequence
  on the unrestricted cut plane $|\arg(z)| < \pi$.
* `tendsto_norm_Gamma_vertical_stirling_atTop`,
  `tendsto_norm_Gamma_vertical_stirling_atBot`,
  `tendsto_norm_Gamma_vertical_stirling`: vertical-line modulus asymptotics for
  $\|\Gamma(x + i y)\|$.

## Source correspondence

* `arXiv:2106.03935v1`, Section 2 (`\label{sec2}`), Stirling's Theorem (`main.tex` lines 179–191):
  `stirlingMainTerm`, `tendsto_Gamma_div_stirlingMainTerm_sector`,
  `exists_norm_Gamma_div_stirlingMainTerm_sub_one_lt`,
  `exists_seq_abs_arg_lt_pi_not_tendsto_Gamma_div_stirlingMainTerm`,
  `tendsto_norm_Gamma_vertical_stirling`.

* In `arXiv:2106.03935v1`, Section 2, Stirling's Theorem (`main.tex` line 183), the complex
  asymptotic $\Gamma(z) \sim \sqrt{2\pi}\,z^{z - 1/2} e^{-z}$ as $|z| \to \infty$ is stated with
  the unrestricted argument condition $|\arg(z)| < \pi$. Because $\Gamma$ has simple poles at the
  negative integers $-(n + 1)$, points $z_n = -(n + 1) + i \varepsilon_n$ ($\varepsilon_n > 0$
  sufficiently small) satisfy $z_n \ne 0$, $|\arg(z_n)| < \pi$, and $\|z_n\| \to \infty$ while
  $\|\Gamma(z_n) / (\sqrt{2\pi}\,z_n^{z_n - 1/2} e^{-z_n})\| \ge 2$
  (`exists_seq_abs_arg_lt_pi_not_tendsto_Gamma_div_stirlingMainTerm`). Restricting to any
  closed subsector $|\arg(z)| \le \pi - \delta$ with $0 < \delta < \pi$ restores the asymptotic
  (`tendsto_Gamma_div_stirlingMainTerm_sector`), while the vertical-line asymptotic on
  `main.tex` line 189 holds verbatim (`tendsto_norm_Gamma_vertical_stirling`).
-/

public section

namespace Papers.arxiv_2106_03935

open Filter Set Topology
open scoped Real

/-! ### 1. Stirling asymptotic main factor -/

/-- The leading complex Stirling asymptotic factor
$\sqrt{2\pi}\,z^{z - 1/2} e^{-z}$ on `ℂ`. -/
noncomputable def stirlingMainTerm (z : ℂ) : ℂ :=
  (Real.sqrt (2 * Real.pi) : ℂ) * z ^ (z - (1 / 2 : ℂ)) * Complex.exp (-z)

/-- Function-level unfolding of `stirlingMainTerm`. -/
theorem stirlingMainTerm_def :
    stirlingMainTerm = fun z : ℂ ↦
      (Real.sqrt (2 * Real.pi) : ℂ) * z ^ (z - (1 / 2 : ℂ)) * Complex.exp (-z) := by rfl

/-- Pointwise evaluation of `stirlingMainTerm`. -/
@[simp, grind =]
theorem stirlingMainTerm_apply (z : ℂ) :
    stirlingMainTerm z =
      (Real.sqrt (2 * Real.pi) : ℂ) * z ^ (z - (1 / 2 : ℂ)) * Complex.exp (-z) := by rfl

/-- For every nonzero `z : ℂ`, the Stirling main factor `stirlingMainTerm z` is nonzero. -/
theorem stirlingMainTerm_ne_zero {z : ℂ} (hz : z ≠ 0) : stirlingMainTerm z ≠ 0 := by
  rw [stirlingMainTerm_apply, Complex.cpow_def_of_ne_zero hz]
  refine mul_ne_zero (mul_ne_zero ?_ (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)
  exact Complex.ofReal_ne_zero.mpr (by positivity)

private lemma exp_stirlingApprox_zero_eq_stirlingMainTerm {z : ℂ} (hz : z ≠ 0) :
    Complex.exp (Complex.stirlingApprox 0 z) = stirlingMainTerm z := by
  have hsqrt : Complex.exp (((Real.log (2 * Real.pi) / 2 : ℝ) : ℂ)) =
      (Real.sqrt (2 * Real.pi) : ℂ) := by
    rw [← Complex.ofReal_exp, Real.sqrt_eq_rpow,
      Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    congr 2
    ring
  rw [Complex.stirlingApprox_zero, sub_eq_add_neg ((z - 1 / 2) * Complex.log z) z,
    Complex.exp_add, Complex.exp_add, hsqrt, stirlingMainTerm_apply,
    Complex.cpow_def_of_ne_zero hz, mul_comm (Complex.log z) (z - 1 / 2)]
  ring

/-! ### 2. Sectorial Stirling's theorem -/

/-- Quantitative sectorial Stirling approximation: for every `0 < δ < π` and `ε > 0`, there exists
`R > 0` such that `‖Gamma z / stirlingMainTerm z - 1‖ < ε` whenever `R ≤ ‖z‖` and
`|z.arg| ≤ π - δ`. -/
theorem exists_norm_Gamma_div_stirlingMainTerm_sub_one_lt {δ ε : ℝ}
    (hδ0 : 0 < δ) (hδpi : δ < Real.pi) (hε : 0 < ε) :
    ∃ R > 0, ∀ z : ℂ, R ≤ ‖z‖ → |z.arg| ≤ Real.pi - δ →
      ‖Complex.Gamma z / stirlingMainTerm z - 1‖ < ε := by
  set K : ℝ := Complex.stirlingSectorConst 0 δ
  have hK : 0 ≤ K := Complex.stirlingSectorConst_nonneg 0 hδ0 hδpi
  set R : ℝ := max 1 (max K (2 * K / ε + 1))
  have hR0 : 0 < R := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨R, hR0, fun z hzR harg ↦ ?_⟩
  have hzn1 : 1 ≤ ‖z‖ := (le_max_left 1 _).trans hzR
  have hzn_pos : 0 < ‖z‖ := lt_of_lt_of_le one_pos hzn1
  have hz0 : z ≠ 0 := norm_pos_iff.mp hzn_pos
  have hlarge : K ≤ ‖z‖ ^ max 0 1 := by
    rw [Nat.zero_max, pow_one]
    exact ((le_max_left K _).trans (le_max_right 1 _)).trans hzR
  have hbound :=
    Complex.norm_Gamma_div_exp_stirlingApprox_sub_one_le 0 hδ0 hδpi harg hz0 hlarge
  rw [Nat.zero_max, pow_one, exp_stirlingApprox_zero_eq_stirlingMainTerm hz0] at hbound
  have hzn_gt : 2 * K / ε < ‖z‖ := by
    have hle : 2 * K / ε + 1 ≤ ‖z‖ :=
      ((le_max_right K _).trans (le_max_right 1 _)).trans hzR
    linarith
  have hdiv_lt : 2 * K / ‖z‖ < ε := by
    rw [div_lt_iff₀ hzn_pos]
    have hmul : 2 * K < ‖z‖ * ε := (div_lt_iff₀ hε).mp hzn_gt
    linarith
  exact hbound.trans_lt hdiv_lt

/-- **Sectorial Stirling's theorem**: for every `0 < δ < π`,
`Gamma z / stirlingMainTerm z → 1` as `‖z‖ → ∞` within the closed sector
`{z : ℂ | z ≠ 0 ∧ |z.arg| ≤ π - δ}`. -/
theorem tendsto_Gamma_div_stirlingMainTerm_sector {δ : ℝ}
    (hδ0 : 0 < δ) (hδpi : δ < Real.pi) :
    Filter.Tendsto (fun z : ℂ ↦ Complex.Gamma z / stirlingMainTerm z)
      (Bornology.cobounded ℂ ⊓ 𝓟 {z : ℂ | z ≠ 0 ∧ |z.arg| ≤ Real.pi - δ}) (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R, _, hR⟩ := exists_norm_Gamma_div_stirlingMainTerm_sub_one_lt hδ0 hδpi hε
  rw [Filter.eventually_inf_principal]
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop R] with z hzR hz
  rw [dist_eq_norm]
  exact hR z hzR hz.2

/-! ### 3. Counterexample on the unrestricted cut plane `|z.arg| < π` -/

private lemma exists_im_pos_two_le_norm_Gamma_div_stirlingMainTerm (n : ℕ) :
    ∃ t : ℝ, 0 < t ∧
      2 ≤ ‖Complex.Gamma (-((n + 1 : ℕ) : ℂ) + (t : ℂ) * Complex.I) /
        stirlingMainTerm (-((n + 1 : ℕ) : ℂ) + (t : ℂ) * Complex.I)‖ := by
  set m : ℕ := n + 1
  let w : ℝ → ℂ := fun t ↦ -((m : ℕ) : ℂ) + (t : ℂ) * Complex.I
  set M : ℝ := ((m : ℝ) + 3 / 2) * (Real.log ((m : ℝ) + 1) + Real.pi) +
    ((m : ℝ) + 1) + |Real.log (2 * Real.pi) / 2|
  have hmain_le : ∀ t : ℝ, 0 < t → t ≤ 1 → ‖stirlingMainTerm (w t)‖ ≤ Real.exp M := by
    intro t ht0 ht1
    have hwt0 : w t ≠ 0 := fun h ↦ ht0.ne' (by simpa [w] using congrArg Complex.im h)
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
      dsimp only [m]
      push_cast
      linarith
    have hnorm_lo : (m : ℝ) ≤ ‖w t‖ := by
      have hre : (w t).re = -(m : ℝ) := by simp [w]
      have h := Complex.abs_re_le_norm (w t)
      rwa [hre, abs_neg, abs_of_nonneg (by positivity)] at h
    have hnorm_hi : ‖w t‖ ≤ (m : ℝ) + 1 := by
      dsimp only [w]
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg, Complex.norm_natCast, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_of_nonneg ht0.le]
      linarith
    have hlog_norm : ‖Complex.log (w t)‖ ≤ Real.log ((m : ℝ) + 1) + Real.pi := by
      have hre_log : (Complex.log (w t)).re = Real.log ‖w t‖ := Complex.log_re (w t)
      have him_log : (Complex.log (w t)).im = (w t).arg := Complex.log_im (w t)
      have hlog_nn : 0 ≤ Real.log ‖w t‖ := Real.log_nonneg (hm1.trans hnorm_lo)
      have hlog_le : Real.log ‖w t‖ ≤ Real.log ((m : ℝ) + 1) :=
        Real.log_le_log (by linarith) hnorm_hi
      calc ‖Complex.log (w t)‖
          ≤ |(Complex.log (w t)).re| + |(Complex.log (w t)).im| :=
            Complex.norm_le_abs_re_add_abs_im _
        _ = Real.log ‖w t‖ + |(w t).arg| := by rw [hre_log, him_log, abs_of_nonneg hlog_nn]
        _ ≤ Real.log ((m : ℝ) + 1) + Real.pi := add_le_add hlog_le (Complex.abs_arg_le_pi _)
    have happrox_le : ‖Complex.stirlingApprox 0 (w t)‖ ≤ M := by
      rw [Complex.stirlingApprox_zero]
      have h1 : ‖w t - 1 / 2‖ ≤ (m : ℝ) + 3 / 2 := by
        calc ‖w t - 1 / 2‖ ≤ ‖w t‖ + ‖(1 / 2 : ℂ)‖ := norm_sub_le _ _
          _ ≤ ((m : ℝ) + 1) + 1 / 2 := add_le_add hnorm_hi (by norm_num)
          _ = (m : ℝ) + 3 / 2 := by ring
      have h2 : ‖(w t - 1 / 2) * Complex.log (w t)‖ ≤
          ((m : ℝ) + 3 / 2) * (Real.log ((m : ℝ) + 1) + Real.pi) := by
        rw [norm_mul]
        exact mul_le_mul h1 hlog_norm (norm_nonneg _) (by positivity)
      have h3 : ‖(w t - 1 / 2) * Complex.log (w t) - w t +
          ((Real.log (2 * Real.pi) / 2 : ℝ) : ℂ)‖ ≤
          ‖(w t - 1 / 2) * Complex.log (w t)‖ + ‖w t‖ +
            |Real.log (2 * Real.pi) / 2| := by
        refine (norm_add_le _ _).trans ?_
        rw [Complex.norm_real, Real.norm_eq_abs]
        linarith [norm_sub_le ((w t - 1 / 2) * Complex.log (w t)) (w t)]
      dsimp only [M]
      linarith
    rw [← exp_stirlingApprox_zero_eq_stirlingMainTerm hwt0, Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans happrox_le)
  have hw_tendsto : Filter.Tendsto w (𝓝[>] (0 : ℝ)) (𝓝[≠] (-((m : ℕ) : ℂ))) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous w := by fun_prop
      simpa [w] using hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) hcontra
      exact ht.ne' (by simpa [w] using congrArg Complex.im hcontra)
  have hres := ((tendsto_add_natCast_mul_Gamma m).comp hw_tendsto).norm
  have hres_val : ‖(-1 : ℂ) ^ m / (m.factorial : ℂ)‖ = 1 / (m.factorial : ℝ) := by
    rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast]
  rw [hres_val] at hres
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hev1 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      1 / (2 * (m.factorial : ℝ)) < ‖(w t + (m : ℂ)) * Complex.Gamma (w t)‖ :=
    hres.eventually (Ioi_mem_nhds (by
      rw [div_lt_div_iff₀ (by positivity) hfac_pos]
      linarith))
  set δ₀ : ℝ := min 1 (1 / (4 * (m.factorial : ℝ) * Real.exp M))
  have hδ₀_pos : 0 < δ₀ := lt_min one_pos (by positivity)
  have hev2 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo 0 δ₀ := Ioo_mem_nhdsGT hδ₀_pos
  obtain ⟨t, ht_prod, ht_mem⟩ := (hev1.and hev2).exists
  have ht0 : 0 < t := ht_mem.1
  have ht1 : t ≤ 1 := ht_mem.2.le.trans (min_le_left _ _)
  have ht_small : t < 1 / (4 * (m.factorial : ℝ) * Real.exp M) :=
    ht_mem.2.trans_le (min_le_right _ _)
  have hprod_eq : ‖(w t + (m : ℂ)) * Complex.Gamma (w t)‖ = t * ‖Complex.Gamma (w t)‖ := by
    have hadd : w t + (m : ℂ) = (t : ℂ) * Complex.I := by dsimp only [w]; ring
    rw [hadd, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le,
      Complex.norm_I, mul_one]
  rw [hprod_eq] at ht_prod
  have hgam_ge : 2 * Real.exp M ≤ ‖Complex.Gamma (w t)‖ := by
    have hlt1 : 4 * (m.factorial : ℝ) * Real.exp M * t < 1 :=
      (lt_div_iff₀' (by positivity)).mp ht_small
    have hlt2 : 2 * Real.exp M * t < 1 / (2 * (m.factorial : ℝ)) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    have hlt3 : t * (2 * Real.exp M) < t * ‖Complex.Gamma (w t)‖ := by linarith
    exact le_of_lt (lt_of_mul_lt_mul_left hlt3 ht0.le)
  have hwt0 : w t ≠ 0 := fun h ↦ ht0.ne' (by simpa [w] using congrArg Complex.im h)
  have hst_pos : 0 < ‖stirlingMainTerm (w t)‖ :=
    norm_pos_iff.mpr (stirlingMainTerm_ne_zero hwt0)
  refine ⟨t, ht0, ?_⟩
  rw [norm_div, le_div_iff₀ hst_pos]
  calc 2 * ‖stirlingMainTerm (w t)‖
      ≤ 2 * Real.exp M := mul_le_mul_of_nonneg_left (hmain_le t ht0 ht1) zero_le_two
    _ ≤ ‖Complex.Gamma (w t)‖ := hgam_ge

/-- **Counterexample on the unrestricted cut plane `|z.arg| < π`**: there exists a sequence
`z : ℕ → ℂ` with `z n ≠ 0`, `|(z n).arg| < π`, and `‖z n‖ → ∞` along which
`Gamma (z n) / stirlingMainTerm (z n)` does not converge to `1`. -/
theorem exists_seq_abs_arg_lt_pi_not_tendsto_Gamma_div_stirlingMainTerm :
    ∃ z : ℕ → ℂ,
      (∀ n, z n ≠ 0 ∧ |(z n).arg| < Real.pi) ∧
      Filter.Tendsto (fun n ↦ ‖z n‖) Filter.atTop Filter.atTop ∧
      ¬ Filter.Tendsto (fun n ↦ Complex.Gamma (z n) / stirlingMainTerm (z n))
        Filter.atTop (𝓝 1) := by
  choose ε hε_pos hε_ge using exists_im_pos_two_le_norm_Gamma_div_stirlingMainTerm
  let z : ℕ → ℂ := fun n ↦ -((n + 1 : ℕ) : ℂ) + (ε n : ℂ) * Complex.I
  refine ⟨z, fun n ↦ ⟨?_, ?_⟩, ?_, ?_⟩
  · intro h0
    exact (hε_pos n).ne' (by simpa [z] using congrArg Complex.im h0)
  · refine abs_lt.mpr ⟨Complex.neg_pi_lt_arg (z n), lt_of_le_of_ne (Complex.arg_le_pi (z n)) ?_⟩
    rw [ne_eq, Complex.arg_eq_pi_iff]
    rintro ⟨_, him⟩
    exact (hε_pos n).ne' (by simpa [z] using him)
  · refine tendsto_atTop_mono (fun n : ℕ ↦ ?_)
      (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop)
    have hre : (z n).re = -((n : ℝ) + 1) := by simp [z]
    have h := Complex.abs_re_le_norm (z n)
    rwa [hre, abs_neg, abs_of_nonneg (by positivity)] at h
  · intro hlim
    have hnorm : Filter.Tendsto
        (fun n ↦ ‖Complex.Gamma (z n) / stirlingMainTerm (z n)‖) Filter.atTop (𝓝 1) := by
      simpa using hlim.norm
    obtain ⟨n, hn⟩ := (hnorm.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))).exists
    exact not_lt_of_ge (hε_ge n) hn

/-! ### 4. Vertical-line Stirling's theorem -/

/-- Upper-imaginary vertical Stirling limit (`y → +∞`): for every `x : ℝ`,
`‖Gamma (x + y * I)‖ / (√(2 * π) * |y| ^ (x - 1 / 2) * exp (-π * |y| / 2)) → 1`. -/
theorem tendsto_norm_Gamma_vertical_stirling_atTop (x : ℝ) :
    Filter.Tendsto (fun y : ℝ ↦
      ‖Complex.Gamma ((x : ℂ) + (y : ℂ) * Complex.I)‖ /
        (Real.sqrt (2 * Real.pi) * |y| ^ (x - 1 / 2) * Real.exp (-Real.pi * |y| / 2)))
      Filter.atTop (𝓝 1) :=
  (Complex.tendsto_norm_Gamma_add_mul_I_div x).mono_left
    (tendsto_iff_comap.mp tendsto_abs_atTop_atTop)

/-- Lower-imaginary vertical Stirling limit (`y → -∞`): for every `x : ℝ`,
`‖Gamma (x + y * I)‖ / (√(2 * π) * |y| ^ (x - 1 / 2) * exp (-π * |y| / 2)) → 1`. -/
theorem tendsto_norm_Gamma_vertical_stirling_atBot (x : ℝ) :
    Filter.Tendsto (fun y : ℝ ↦
      ‖Complex.Gamma ((x : ℂ) + (y : ℂ) * Complex.I)‖ /
        (Real.sqrt (2 * Real.pi) * |y| ^ (x - 1 / 2) * Real.exp (-Real.pi * |y| / 2)))
      Filter.atBot (𝓝 1) :=
  (Complex.tendsto_norm_Gamma_add_mul_I_div x).mono_left
    (tendsto_iff_comap.mp tendsto_abs_atBot_atTop)

/-- **Vertical-line Stirling's theorem**: for every `x : ℝ`,
`‖Gamma (x + y * I)‖ / (√(2 * π) * |y| ^ (x - 1 / 2) * exp (-π * |y| / 2)) → 1` as `|y| → ∞`
(`Filter.cocompact ℝ`). -/
theorem tendsto_norm_Gamma_vertical_stirling (x : ℝ) :
    Filter.Tendsto (fun y : ℝ ↦
      ‖Complex.Gamma ((x : ℂ) + (y : ℂ) * Complex.I)‖ /
        (Real.sqrt (2 * Real.pi) * |y| ^ (x - 1 / 2) * Real.exp (-Real.pi * |y| / 2)))
      (Filter.cocompact ℝ) (𝓝 1) := by
  rw [cocompact_eq_atBot_atTop]
  exact (tendsto_norm_Gamma_vertical_stirling_atBot x).sup
    (tendsto_norm_Gamma_vertical_stirling_atTop x)

end Papers.arxiv_2106_03935
