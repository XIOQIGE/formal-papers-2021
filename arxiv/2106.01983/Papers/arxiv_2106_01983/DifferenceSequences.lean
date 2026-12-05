module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David E. Radford, "The gamma function and a
   certain sequence of differences", arXiv:2106.01983 (v1), https://arxiv.org/abs/2106.01983.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_01983.ScaledDerivAsymptotics

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Concavity of $\Gamma(x + 1)^{1/x}$ and Monotonicity of Factorial-Root Differences

This module formalizes the global and eventual concavity results for $G(x) = \Gamma(x + 1)^{1/x}$,
the resulting arithmetic inequalities involving $\zeta(2)$, $\psi'(m)$, and the Euler–Mascheroni
approximations, and the main theorems on the factorial-root difference sequences
$\sigma_n = \sqrt[n+1]{(n + 1)!} - \sqrt[n]{n!}$ and
$S_n = e \sqrt[n+1]{(n + 1)!} - e \sqrt[n]{n!}$ from David E. Radford, *The gamma function and a
certain sequence of differences* (`arXiv:2106.01983v1`), under standard Lean axioms.

Combining Gordon's upper trigamma estimate with the integral-test bound for $d(x) = 1 - x f'(x)$,
we bound $x g(x) - x + x d(x)^2$ above by $-D(x) / x$ where
$D(x) = \frac{3 x - 1}{6} - (\ln(1 + x))^2$, deduce $G''(x) < 0$ above the unique threshold
$c \in (17, 18)$ (and globally on $[1, \infty)$ by combining with the continuous Stirling–digamma
estimate on $[1, 18]$), establish the positive-integer corollaries for $\zeta(2)$ tails and
$\psi'(m)$, and prove strict antitonicity, sharp two-sided bounds, and asymptotic limits for
$\sigma_n$, $S_n$, $(S_n - 1) n$, and general interpolating sequences.

## Main declarations

* `Papers.arxiv_2106_01983.mul_trigammaTail_sub_add_deficit_sq_lt`,
  `Papers.arxiv_2106_01983.neg_half_add_inv_six_add_log_sq_eq_neg_concavityAux_div`,
  `Papers.arxiv_2106_01983.deriv2_gammaRoot_neg_of_concavityAux_pos`: analytical upper bound for
  $x g(x) - x + x d(x)^2$ in terms of $D(x) = \frac{3 x - 1}{6} - (\ln(1 + x))^2$ and negativity
  criterion for $G''(x)$.
* `Papers.arxiv_2106_01983.deriv2_gammaRoot_neg_of_concavityThreshold_lt`,
  `Papers.arxiv_2106_01983.strictAntiOn_deriv_gammaRoot_Ici_concavityThreshold`,
  `Papers.arxiv_2106_01983.strictAntiOn_deriv_gammaRoot_Ici_eighteen`,
  `Papers.arxiv_2106_01983.exists_seventeen_lt_lt_eighteen_deriv2_gammaRoot_neg`,
  `Papers.arxiv_2106_01983.gammaRoot_concavity_and_limits`: eventual negativity of $G''(x)$ above
  $c \in (17, 18)$, strict decrease of $G'(x)$ on $[c, \infty)$ and $[18, \infty)$, and the bundled
  concavity-and-asymptotics package for $G(x)$.
* `Papers.arxiv_2106_01983.trigammaTail_add_scaledDerivDeficit_sq_lt_one`,
  `Papers.arxiv_2106_01983.deriv2_gammaRoot_neg_of_one_le`,
  `Papers.arxiv_2106_01983.strictAntiOn_deriv_gammaRoot_Ici_one`,
  `Papers.arxiv_2106_01983.strictConcaveOn_gammaRoot_Ici_one`: global strict concavity of $G$ and
  strict decrease of $G'$ across $[1, \infty)$.
* `Papers.arxiv_2106_01983.natCast_mul_zeta_two_tail_add_euler_deficit_sq_lt_one`,
  `Papers.arxiv_2106_01983.euler_deficit_sq_eq_harmonicRootDiff_sq`,
  `Papers.arxiv_2106_01983.natCast_mul_deriv_digamma_add_euler_deficit_sq_lt`,
  `Papers.arxiv_2106_01983.natCast_mul_polygamma_one_add_euler_deficit_sq_lt`: positive-integer
  inequalities relating $\frac{\pi^2}{6} - \sum_{n=1}^m \frac{1}{n^2}$, $\psi'(m)$, $\gamma$, and
  $C_n$.
* `Papers.arxiv_2106_01983.tendsto_sigmaSeq`, `Papers.arxiv_2106_01983.sigmaSeq_one_lt`,
  `Papers.arxiv_2106_01983.sigmaSeq_succ_lt`, `Papers.arxiv_2106_01983.strictAntiOn_sigmaSeq`,
  `Papers.arxiv_2106_01983.inv_exp_one_lt_sigmaSeq`,
  `Papers.arxiv_2106_01983.tendsto_and_bounds_sigmaSeq`: convergence $\sigma_n \to 1/e$, strict
  decrease, and sharp bounds $0.42 > \sigma_1 > \sigma_2 > \cdots > 1/e$.
* `Papers.arxiv_2106_01983.rescaledSigmaSeq`,
  `Papers.arxiv_2106_01983.tendsto_rescaledSigmaSeq`,
  `Papers.arxiv_2106_01983.strictAntiOn_rescaledSigmaSeq`,
  `Papers.arxiv_2106_01983.tendsto_and_bounds_rescaledSigmaSeq`,
  `Papers.arxiv_2106_01983.tendsto_rescaledSigmaSeq_sub_one_mul_natCast`,
  `Papers.arxiv_2106_01983.exists_seq_interpolating_rescaledSigmaSeq`,
  `Papers.arxiv_2106_01983.bounds_and_tendsto_of_interpolating_rescaledSigmaSeq`: the rescaled
  sequence $S_n = e \sigma_n$, its two-sided $a(n)$-bounds, first-order asymptotic
  $(S_n - 1) n \to 1/2$, and general interpolating sequences.

## Source correspondence

* `` (Section 4, lines 307–313): `mul_trigammaTail_sub_add_deficit_sq_lt`,
  `neg_half_add_inv_six_add_log_sq_eq_neg_concavityAux_div`,
  `mul_trigammaTail_sub_add_deficit_sq_lt_neg_concavityAux_div`,
  `deriv2_gammaRoot_neg_of_concavityAux_pos`.
* `` (Section 4, Proposition 1, lines 314–326):
  `deriv2_gammaRoot_neg_of_concavityThreshold_lt`, `deriv2_gammaRoot_neg_of_five_dec_le`,
  `strictAntiOn_deriv_gammaRoot_Ici_concavityThreshold`,
  `strictAntiOn_deriv_gammaRoot_Ici_eighteen`,
  `exists_seventeen_lt_lt_eighteen_deriv2_gammaRoot_neg`, `gammaRoot_concavity_and_limits`.
* Global concavity on $[1, \infty)$ & ``, ``
  (Section 4, Corollaries 3–4, lines 327–339): `trigammaTail_add_scaledDerivDeficit_sq_lt_one`,
  `deriv2_gammaRoot_neg_of_one_le`, `strictAntiOn_deriv_gammaRoot_Ici_one`,
  `strictConcaveOn_gammaRoot_Ici_one`, `natCast_mul_zeta_two_tail_add_euler_deficit_sq_lt_one`,
  `euler_deficit_sq_eq_harmonicRootDiff_sq`,
  `natCast_mul_zeta_two_tail_add_harmonicRootDiff_sq_lt_one`,
  `trigammaTail_eq_mul_deriv_digamma_sub_inv`,
  `natCast_mul_deriv_digamma_add_euler_deficit_sq_lt`,
  `natCast_mul_polygamma_one_add_euler_deficit_sq_lt`.
* `` & `` (Section 5, Theorem 1, lines 340–353):
  `sigmaSeq_one`, `deriv_gammaRoot_succ_lt_sigmaSeq`, `sigmaSeq_lt_deriv_gammaRoot`,
  `tendsto_sigmaSeq`, `sigmaSeq_one_lt`, `sigmaSeq_succ_lt`, `strictAntiOn_sigmaSeq`,
  `inv_exp_one_lt_sigmaSeq`, `tendsto_and_bounds_sigmaSeq`.
* `` & concluding remarks (Section 5, Theorem 2, lines 355–370):
  `rescaledSigmaSeq`, `rescaledSigmaSeq_eq_exp_mul_sigmaSeq`,
  `exists_mem_Ioo_rescaledSigmaSeq_eq_rescaledGammaRootDeriv`,
  `strictAntiOn_rescaledGammaRootDeriv_Ici_concavityThreshold`,
  `strictAntiOn_rescaledGammaRootDeriv_Ici_eighteen`,
  `strictAntiOn_rescaledGammaRootDeriv_Ici_one`, `tendsto_rescaledSigmaSeq`,
  `rescaledSigmaSeq_one_lt`, `rescaledSigmaSeq_succ_lt`, `strictAntiOn_rescaledSigmaSeq`,
  `one_lt_rescaledSigmaSeq`, `one_add_rescaledDerivRemainder_succ_lt_rescaledSigmaSeq_of_one_le`,
  `rescaledSigmaSeq_lt_one_add_rescaledDerivRemainder_of_one_le`,
  `one_add_rescaledDerivRemainder_succ_lt_rescaledSigmaSeq`,
  `rescaledSigmaSeq_lt_one_add_rescaledDerivRemainder`, `tendsto_rescaledDerivRemainder_natCast`,
  `tendsto_and_bounds_rescaledSigmaSeq`, `rescaledSigmaSeq_eighteen_lt`,
  `mul_rescaledSigmaSeq_sub_one_lt_rescaledDerivRemainder`,
  `tendsto_rescaledSigmaSeq_sub_one_mul_natCast`, `exists_seq_interpolating_rescaledSigmaSeq`,
  `bounds_and_tendsto_of_interpolating_rescaledSigmaSeq`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set
open scoped Nat Topology

namespace Papers.arxiv_2106_01983

/-! ### Concavity of $G(x) = \Gamma(x + 1)^{1/x}$ via $D(x) = \frac{3x - 1}{6} - (\ln(1 + x))^2$ -/

/-- For every $x > 0$,
$x g(x) - x + x d(x)^2 < -\frac{1}{2} + \frac{1}{6 x} + \frac{(\ln(1 + x))^2}{x}$. -/
theorem mul_trigammaTail_sub_add_deficit_sq_lt {x : ℝ} (hx : 0 < x) :
    x * trigammaTail x - x + x * scaledDerivDeficit x ^ 2 <
      -1 / 2 + 1 / (6 * x) + (Real.log (1 + x)) ^ 2 / x := by
  have hg := mul_trigammaTail_sub_lt_neg_half_add hx
  have hd := mul_lt_mul_of_pos_left (scaledDerivDeficit_sq_lt_log_div_sq hx) hx
  have hid : x * (Real.log (1 + x) / x) ^ 2 = (Real.log (1 + x)) ^ 2 / x := by
    field_simp [hx.ne']
  linarith

/-- Algebraic identity $-\frac{1}{2} + \frac{1}{6 x} + \frac{(\ln(1 + x))^2}{x} = -\frac{D(x)}{x}$
for $x > 0$, where $D(x) = \frac{3 x - 1}{6} - (\ln(1 + x))^2$. -/
theorem neg_half_add_inv_six_add_log_sq_eq_neg_concavityAux_div {x : ℝ} (hx : 0 < x) :
    -1 / 2 + 1 / (6 * x) + (Real.log (1 + x)) ^ 2 / x = -concavityAux x / x := by
  rw [concavityAux_def]
  field_simp [hx.ne']
  ring

/-- Upper bound $x g(x) - x + x d(x)^2 < -\frac{D(x)}{x}$ for $x > 0$. -/
theorem mul_trigammaTail_sub_add_deficit_sq_lt_neg_concavityAux_div {x : ℝ} (hx : 0 < x) :
    x * trigammaTail x - x + x * scaledDerivDeficit x ^ 2 < -concavityAux x / x :=
  (mul_trigammaTail_sub_add_deficit_sq_lt hx).trans_eq
    (neg_half_add_inv_six_add_log_sq_eq_neg_concavityAux_div hx)

/-- Whenever $x > 0$ and $D(x) = \frac{3 x - 1}{6} - (\ln(1 + x))^2 > 0$, the second derivative
$G''(x)$ of $G(x) = \Gamma(x + 1)^{1/x}$ is strictly negative. -/
theorem deriv2_gammaRoot_neg_of_concavityAux_pos {x : ℝ} (hx : 0 < x) (hD : 0 < concavityAux x) :
    deriv (deriv gammaRoot) x < 0 := by
  rw [deriv2_gammaRoot_neg_iff_mul_trigammaTail hx]
  exact (mul_trigammaTail_sub_add_deficit_sq_lt_neg_concavityAux_div hx).trans
    (div_neg_of_neg_of_pos (neg_neg_of_pos hD) hx)

/-- For every $x$ strictly above `concavityThreshold`, $G''(x) < 0$. -/
theorem deriv2_gammaRoot_neg_of_concavityThreshold_lt {x : ℝ} (hx : concavityThreshold < x) :
    deriv (deriv gammaRoot) x < 0 := by
  have hx_pos : 0 < x := by linarith [seventeen_lt_concavityThreshold_lt_eighteen.1]
  exact deriv2_gammaRoot_neg_of_concavityAux_pos hx_pos (concavityAux_pos_of_gt hx)

/-- Five-decimal explicit threshold bound: for every $x \ge 17.11651$, $G''(x) < 0$. -/
theorem deriv2_gammaRoot_neg_of_five_dec_le {x : ℝ} (hx : 17.11651 ≤ x) :
    deriv (deriv gammaRoot) x < 0 :=
  deriv2_gammaRoot_neg_of_concavityThreshold_lt
    (lt_of_lt_of_le concavityThreshold_bounds_five_dec.2 hx)

/-- The first derivative $G'(x)$ is strictly decreasing on $[c, \infty)$, where $c$ is
`concavityThreshold`. -/
theorem strictAntiOn_deriv_gammaRoot_Ici_concavityThreshold :
    StrictAntiOn (deriv gammaRoot) (Set.Ici concavityThreshold) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici concavityThreshold) ?_ ?_
  · intro x hx
    have hx_pos : 0 < x := by
      linarith [seventeen_lt_concavityThreshold_lt_eighteen.1, mem_Ici.mp hx]
    exact (differentiableAt_deriv_gammaRoot hx_pos).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici, mem_Ioi] at hx
    exact deriv2_gammaRoot_neg_of_concavityThreshold_lt hx

/-- The first derivative $G'(x)$ is strictly decreasing on $[18, \infty)$. -/
theorem strictAntiOn_deriv_gammaRoot_Ici_eighteen :
    StrictAntiOn (deriv gammaRoot) (Set.Ici 18) :=
  strictAntiOn_deriv_gammaRoot_Ici_concavityThreshold.mono fun _ hx ↦
    le_trans seventeen_lt_concavityThreshold_lt_eighteen.2.le hx

/-- Eventual strict concavity of $G(x) = \Gamma(x + 1)^{1/x}$: there exists $c \in (17, 18)$ such
that $G''(x) < 0$ for all $x > c$ and $G'$ is strictly decreasing on $[c, \infty)$. -/
theorem exists_seventeen_lt_lt_eighteen_deriv2_gammaRoot_neg :
    ∃ c : ℝ, 17 < c ∧ c < 18 ∧ (∀ x : ℝ, c < x → deriv (deriv gammaRoot) x < 0) ∧
      StrictAntiOn (deriv gammaRoot) (Set.Ici c) :=
  ⟨concavityThreshold, seventeen_lt_concavityThreshold_lt_eighteen.1,
    seventeen_lt_concavityThreshold_lt_eighteen.2,
    fun _ hx ↦ deriv2_gammaRoot_neg_of_concavityThreshold_lt hx,
    strictAntiOn_deriv_gammaRoot_Ici_concavityThreshold⟩

/-- Combined eventual concavity and asymptotic limits for $G(x) = \Gamma(x + 1)^{1/x}$:
(a) existence of $c \in (17, 18)$ with $G'' < 0$ on $(c, \infty)$ and $G'$ strictly decreasing on
$[c, \infty)$; (b) $\lim_{x \to \infty} x G''(x) = 0$ and
$\lim_{x \to \infty} x^2 G''(x) = -\frac{1}{2 e}$; and
(c) $\lim_{x \to \infty} G'(x) = \frac{1}{e} = \lim_{x \to \infty} \frac{G(x)}{x}$. -/
theorem gammaRoot_concavity_and_limits :
    (∃ c : ℝ, 17 < c ∧ c < 18 ∧ (∀ x : ℝ, c < x → deriv (deriv gammaRoot) x < 0) ∧
      StrictAntiOn (deriv gammaRoot) (Set.Ici c)) ∧
    (Filter.Tendsto (fun x : ℝ ↦ x * deriv (deriv gammaRoot) x) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun x : ℝ ↦ x ^ 2 * deriv (deriv gammaRoot) x) Filter.atTop
        (nhds (-1 / (2 * Real.exp 1)))) ∧
    (Filter.Tendsto (deriv gammaRoot) Filter.atTop (nhds (1 / Real.exp 1)) ∧
      Filter.Tendsto (fun x : ℝ ↦ gammaRoot x / x) Filter.atTop (nhds (1 / Real.exp 1))) :=
  ⟨exists_seventeen_lt_lt_eighteen_deriv2_gammaRoot_neg,
    ⟨tendsto_mul_deriv2_gammaRoot, tendsto_sq_mul_deriv2_gammaRoot⟩,
    ⟨tendsto_deriv_gammaRoot, tendsto_gammaRoot_div⟩⟩

/-! ### Global concavity on $[1, \infty)$ and positive-integer $\zeta(2)$ / trigamma corollaries -/

/-- Global deficit inequality $g(x) + d(x)^2 < 1$ for every real $x \ge 1$. -/
theorem trigammaTail_add_scaledDerivDeficit_sq_lt_one {x : ℝ} (hx : 1 ≤ x) :
    trigammaTail x + scaledDerivDeficit x ^ 2 < 1 := by
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  rcases le_or_gt x 18 with hx18 | hx18
  · rw [trigammaTail_eq_mul_deriv_digamma_sub hx_pos, scaledDerivDeficit_eq_digamma hx_pos]
    exact trigamma_digamma_deficit_lt_one hx hx18
  · exact (deriv2_gammaRoot_neg_iff_deficit hx_pos).mp
      (deriv2_gammaRoot_neg_of_concavityThreshold_lt
        (seventeen_lt_concavityThreshold_lt_eighteen.2.trans hx18))

/-- For every real $x \ge 1$, the second derivative $G''(x)$ is strictly negative. -/
theorem deriv2_gammaRoot_neg_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    deriv (deriv gammaRoot) x < 0 :=
  (deriv2_gammaRoot_neg_iff_deficit (zero_lt_one.trans_le hx)).mpr
    (trigammaTail_add_scaledDerivDeficit_sq_lt_one hx)

/-- The first derivative $G'(x)$ is strictly decreasing across all of $[1, \infty)$. -/
theorem strictAntiOn_deriv_gammaRoot_Ici_one :
    StrictAntiOn (deriv gammaRoot) (Set.Ici 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 1) ?_ ?_
  · intro x hx
    exact (differentiableAt_deriv_gammaRoot (zero_lt_one.trans_le hx)).continuousAt
      |>.continuousWithinAt
  · intro x hx
    rw [interior_Ici, mem_Ioi] at hx
    exact deriv2_gammaRoot_neg_of_one_le hx.le

/-- The function $G(x) = \Gamma(x + 1)^{1/x}$ is strictly concave on $[1, \infty)$. -/
theorem strictConcaveOn_gammaRoot_Ici_one :
    StrictConcaveOn ℝ (Set.Ici 1) gammaRoot :=
  strictConcaveOn_of_deriv2_neg' (convex_Ici 1)
    (contDiffOn_gammaRoot_Ioi.continuousOn.mono fun _ hx ↦ zero_lt_one.trans_le hx)
    fun _ hx ↦ deriv2_gammaRoot_neg_of_one_le hx

/-- For every positive integer $m \ge 1$,
$m \left(\frac{\pi^2}{6} - \sum_{n=1}^m \frac{1}{n^2}\right) +
\left(\gamma - \frac{1}{m}\left(\sum_{n=1}^{m-1} C_n - \ln m\right)\right)^2 < 1$. -/
theorem natCast_mul_zeta_two_tail_add_euler_deficit_sq_lt_one {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) * (Real.pi ^ 2 / 6 - ∑ n ∈ Finset.Icc 1 m, 1 / (n : ℝ) ^ 2) +
      (Real.eulerMascheroniConstant -
        1 / (m : ℝ) * ((∑ n ∈ Finset.Icc 1 (m - 1), eulerUpperSeq n) - Real.log (m : ℝ))) ^ 2 <
      1 := by
  rw [one_div_mul_eq_div, ← scaledDerivDeficit_natCast_eq_sum_eulerUpperSeq hm,
    ← trigammaTail_natCast hm]
  exact trigammaTail_add_scaledDerivDeficit_sq_lt_one (Nat.one_le_cast.mpr hm)

/-- Squared identity equating $\left(\gamma - \frac{1}{m}\left(\sum_{n=1}^{m-1} C_n -
\ln m\right)\right)^2$ and $(\gamma + 1 - D_m)^2$ for $m \ge 1$. -/
theorem euler_deficit_sq_eq_harmonicRootDiff_sq {m : ℕ} (hm : 1 ≤ m) :
    (Real.eulerMascheroniConstant -
        1 / (m : ℝ) * ((∑ n ∈ Finset.Icc 1 (m - 1), eulerUpperSeq n) - Real.log (m : ℝ))) ^ 2 =
      (Real.eulerMascheroniConstant + 1 - harmonicRootDiff m) ^ 2 := by
  rw [one_div_mul_eq_div, ← scaledDerivDeficit_natCast_eq_sum_eulerUpperSeq hm,
    scaledDerivDeficit_natCast_eq_harmonicRootDiff hm]

/-- Harmonic-root form of the $\zeta(2)$-tail inequality: for every integer $m \ge 1$,
$m \left(\frac{\pi^2}{6} - \sum_{n=1}^m \frac{1}{n^2}\right) + (\gamma + 1 - D_m)^2 < 1$. -/
theorem natCast_mul_zeta_two_tail_add_harmonicRootDiff_sq_lt_one {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) * (Real.pi ^ 2 / 6 - ∑ n ∈ Finset.Icc 1 m, 1 / (n : ℝ) ^ 2) +
      (Real.eulerMascheroniConstant + 1 - harmonicRootDiff m) ^ 2 < 1 := by
  rw [← euler_deficit_sq_eq_harmonicRootDiff_sq hm]
  exact natCast_mul_zeta_two_tail_add_euler_deficit_sq_lt_one hm

/-- Expanded trigamma relation $g(x) = x \psi'(x) - \frac{1}{x}$ for $x > 0$. -/
theorem trigammaTail_eq_mul_deriv_digamma_sub_inv {x : ℝ} (hx : 0 < x) :
    trigammaTail x = x * deriv Real.digamma x - 1 / x := by
  rw [trigammaTail_eq_mul_deriv_digamma_sub hx]
  field_simp [hx.ne']

/-- For every positive integer $m \ge 1$,
$m \psi'(m) + \left(\gamma - \frac{1}{m}\left(\sum_{n=1}^{m-1} C_n - \ln m\right)\right)^2 <
1 + \frac{1}{m}$. -/
theorem natCast_mul_deriv_digamma_add_euler_deficit_sq_lt {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) * deriv Real.digamma (m : ℝ) +
      (Real.eulerMascheroniConstant -
        1 / (m : ℝ) * ((∑ n ∈ Finset.Icc 1 (m - 1), eulerUpperSeq n) - Real.log (m : ℝ))) ^ 2 <
      1 + 1 / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hlt := trigammaTail_add_scaledDerivDeficit_sq_lt_one (Nat.one_le_cast.mpr hm)
  rw [trigammaTail_eq_mul_deriv_digamma_sub_inv hm_pos] at hlt
  rw [one_div_mul_eq_div, ← scaledDerivDeficit_natCast_eq_sum_eulerUpperSeq hm]
  linarith

/-- Polygamma form: for every positive integer $m \ge 1$,
$m \psi_1(m) + \left(\gamma - \frac{1}{m}\left(\sum_{n=1}^{m-1} C_n - \ln m\right)\right)^2 <
1 + \frac{1}{m}$. -/
theorem natCast_mul_polygamma_one_add_euler_deficit_sq_lt {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) * Real.polygamma 1 (m : ℝ) +
      (Real.eulerMascheroniConstant -
        1 / (m : ℝ) * ((∑ n ∈ Finset.Icc 1 (m - 1), eulerUpperSeq n) - Real.log (m : ℝ))) ^ 2 <
      1 + 1 / (m : ℝ) := by
  rw [Real.polygamma_one]
  exact natCast_mul_deriv_digamma_add_euler_deficit_sq_lt hm

/-! ### Monotonicity, bounds, and limit of $\sigma_n = \sqrt[n+1]{(n + 1)!} - \sqrt[n]{n!}$ -/

/-- Exact value $\sigma_1 = \sqrt{2} - 1$. -/
@[simp, grind =]
theorem sigmaSeq_one : sigmaSeq 1 = Real.sqrt 2 - 1 := by
  rw [sigmaSeq_def]
  norm_num [Nat.factorial, ← Real.sqrt_eq_rpow]

/-- Strict derivative lower bound $G'(n + 1) < \sigma_n$ for every integer $n \ge 1$. -/
theorem deriv_gammaRoot_succ_lt_sigmaSeq {n : ℕ} (hn : 1 ≤ n) :
    deriv gammaRoot ((n + 1 : ℕ) : ℝ) < sigmaSeq n := by
  obtain ⟨x, hx, hsig⟩ := exists_mem_Ioo_sigmaSeq_eq_deriv_gammaRoot hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hx1 : x ∈ Set.Ici (1 : ℝ) := le_trans hn1 hx.1.le
  have hsucc1 : ((n + 1 : ℕ) : ℝ) ∈ Set.Ici (1 : ℝ) := by
    change (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ)
    exact_mod_cast (by omega : 1 ≤ n + 1)
  rw [hsig]
  exact strictAntiOn_deriv_gammaRoot_Ici_one hx1 hsucc1
    (by simpa only [Nat.cast_add, Nat.cast_one] using hx.2)

/-- Strict derivative upper bound $\sigma_n < G'(n)$ for every integer $n \ge 1$. -/
theorem sigmaSeq_lt_deriv_gammaRoot {n : ℕ} (hn : 1 ≤ n) :
    sigmaSeq n < deriv gammaRoot (n : ℝ) := by
  obtain ⟨x, hx, hsig⟩ := exists_mem_Ioo_sigmaSeq_eq_deriv_gammaRoot hn
  have hn1 : (n : ℝ) ∈ Set.Ici (1 : ℝ) := Nat.one_le_cast.mpr hn
  have hx1 : x ∈ Set.Ici (1 : ℝ) := le_trans hn1 hx.1.le
  rw [hsig]
  exact strictAntiOn_deriv_gammaRoot_Ici_one hn1 hx1 hx.1

/-- Asymptotic limit $\lim_{n \to \infty} \sigma_n = \frac{1}{e}$. -/
theorem tendsto_sigmaSeq : Filter.Tendsto sigmaSeq Filter.atTop (nhds (1 / Real.exp 1)) := by
  have hhi : Tendsto (fun n : ℕ ↦ deriv gammaRoot (n : ℝ)) atTop (𝓝 (1 / Real.exp 1)) :=
    tendsto_deriv_gammaRoot.comp tendsto_natCast_atTop_atTop
  have hlo : Tendsto (fun n : ℕ ↦ deriv gammaRoot ((n + 1 : ℕ) : ℝ)) atTop (𝓝 (1 / Real.exp 1)) :=
    hhi.comp (tendsto_add_atTop_nat 1)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    (eventually_ge_atTop 1 |>.mono fun _ hn ↦ (deriv_gammaRoot_succ_lt_sigmaSeq hn).le)
    (eventually_ge_atTop 1 |>.mono fun _ hn ↦ (sigmaSeq_lt_deriv_gammaRoot hn).le)

/-- Numerical upper bound $\sigma_1 < 0.42$. -/
theorem sigmaSeq_one_lt : sigmaSeq 1 < 0.42 := by
  rw [sigmaSeq_one]
  have hsq : Real.sqrt 2 < 1.42 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  linarith

/-- Stepwise strict decrease $\sigma_{n + 1} < \sigma_n$ for every integer $n \ge 1$. -/
theorem sigmaSeq_succ_lt {n : ℕ} (hn : 1 ≤ n) : sigmaSeq (n + 1) < sigmaSeq n :=
  (sigmaSeq_lt_deriv_gammaRoot (by omega : 1 ≤ n + 1)).trans (deriv_gammaRoot_succ_lt_sigmaSeq hn)

/-- The sequence $\sigma_n = \sqrt[n+1]{(n + 1)!} - \sqrt[n]{n!}$ is strictly decreasing for
$n \ge 1$. -/
theorem strictAntiOn_sigmaSeq : StrictAntiOn sigmaSeq (Set.Ici 1) := by
  intro a ha b hb hab
  clear hb
  induction hab with
  | refl => exact sigmaSeq_succ_lt ha
  | step hle ih => exact (sigmaSeq_succ_lt (le_trans ha (Nat.le_of_succ_le hle))).trans ih

/-- Every difference $\sigma_n$ with $n \ge 1$ strictly exceeds $\frac{1}{e}$. -/
theorem inv_exp_one_lt_sigmaSeq {n : ℕ} (hn : 1 ≤ n) : 1 / Real.exp 1 < sigmaSeq n := by
  have hle : 1 / Real.exp 1 ≤ sigmaSeq (n + 1) :=
    le_of_tendsto tendsto_sigmaSeq (eventually_ge_atTop (n + 1) |>.mono fun k hk ↦
      strictAntiOn_sigmaSeq.antitoneOn (by change 1 ≤ n + 1; omega) (by change 1 ≤ k; omega) hk)
  exact hle.trans_lt (sigmaSeq_succ_lt hn)

/-- Main properties of $\sigma_n = \sqrt[n+1]{(n + 1)!} - \sqrt[n]{n!}$:
$\lim_{n \to \infty} \sigma_n = \frac{1}{e}$ and
$0.42 > \sigma_1 > \sigma_2 > \sigma_3 > \cdots > \frac{1}{e}$. -/
theorem tendsto_and_bounds_sigmaSeq :
    Filter.Tendsto sigmaSeq Filter.atTop (nhds (1 / Real.exp 1)) ∧
      sigmaSeq 1 < 0.42 ∧
      StrictAntiOn sigmaSeq (Set.Ici 1) ∧
      ∀ n : ℕ, 1 ≤ n → 1 / Real.exp 1 < sigmaSeq n :=
  ⟨tendsto_sigmaSeq, sigmaSeq_one_lt, strictAntiOn_sigmaSeq, fun _ hn ↦ inv_exp_one_lt_sigmaSeq hn⟩

/-! ### The rescaled sequence $S_n = e \sigma_n$ and remainder bounds via $a(n)$ -/

/-- The rescaled factorial-root difference sequence
$S_n = e ((n + 1)!)^{1/(n + 1)} - e (n!)^{1/n}$. -/
def rescaledSigmaSeq (n : ℕ) : ℝ :=
  Real.exp 1 * ((n + 1).factorial : ℝ) ^ (1 / ((n + 1 : ℕ) : ℝ)) -
    Real.exp 1 * (n.factorial : ℝ) ^ (1 / (n : ℝ))

/-- Definitional unfolding of `rescaledSigmaSeq`. -/
theorem rescaledSigmaSeq_def (n : ℕ) :
    rescaledSigmaSeq n =
      Real.exp 1 * ((n + 1).factorial : ℝ) ^ (1 / ((n + 1 : ℕ) : ℝ)) -
        Real.exp 1 * (n.factorial : ℝ) ^ (1 / (n : ℝ)) := (rfl)

/-- Scaling relation $S_n = e \sigma_n$ for all $n \in \mathbb{N}$. -/
theorem rescaledSigmaSeq_eq_exp_mul_sigmaSeq (n : ℕ) :
    rescaledSigmaSeq n = Real.exp 1 * sigmaSeq n := by
  rw [rescaledSigmaSeq_def, sigmaSeq_def, mul_sub]

/-- Exact value $S_1 = e (\sqrt{2} - 1)$. -/
@[simp, grind =]
theorem rescaledSigmaSeq_one : rescaledSigmaSeq 1 = Real.exp 1 * (Real.sqrt 2 - 1) := by
  rw [rescaledSigmaSeq_eq_exp_mul_sigmaSeq, sigmaSeq_one]

/-- Mean Value Theorem representation of $S_n$: for every $n \ge 1$, there exists
$x \in (n, n + 1)$ such that $S_n = A(x) = e G'(x)$. -/
theorem exists_mem_Ioo_rescaledSigmaSeq_eq_rescaledGammaRootDeriv {n : ℕ} (hn : 1 ≤ n) :
    ∃ x ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1), rescaledSigmaSeq n = rescaledGammaRootDeriv x := by
  obtain ⟨x, hx, hsig⟩ := exists_mem_Ioo_sigmaSeq_eq_deriv_gammaRoot hn
  exact ⟨x, hx, by rw [rescaledSigmaSeq_eq_exp_mul_sigmaSeq, hsig, rescaledGammaRootDeriv_def]⟩

/-- The rescaled derivative $A(x) = e G'(x)$ is strictly decreasing on
`Set.Ici concavityThreshold`. -/
theorem strictAntiOn_rescaledGammaRootDeriv_Ici_concavityThreshold :
    StrictAntiOn rescaledGammaRootDeriv (Set.Ici concavityThreshold) := by
  intro x hx y hy hxy
  change rescaledGammaRootDeriv y < rescaledGammaRootDeriv x
  rw [rescaledGammaRootDeriv_def, rescaledGammaRootDeriv_def]
  exact mul_lt_mul_of_pos_left
    (strictAntiOn_deriv_gammaRoot_Ici_concavityThreshold hx hy hxy) (Real.exp_pos 1)

/-- The rescaled derivative $A(x) = e G'(x)$ is strictly decreasing on $[18, \infty)$. -/
theorem strictAntiOn_rescaledGammaRootDeriv_Ici_eighteen :
    StrictAntiOn rescaledGammaRootDeriv (Set.Ici 18) := by
  intro x hx y hy hxy
  change rescaledGammaRootDeriv y < rescaledGammaRootDeriv x
  rw [rescaledGammaRootDeriv_def, rescaledGammaRootDeriv_def]
  exact mul_lt_mul_of_pos_left
    (strictAntiOn_deriv_gammaRoot_Ici_eighteen hx hy hxy) (Real.exp_pos 1)

/-- The rescaled derivative $A(x) = e G'(x)$ is strictly decreasing across all of $[1, \infty)$. -/
theorem strictAntiOn_rescaledGammaRootDeriv_Ici_one :
    StrictAntiOn rescaledGammaRootDeriv (Set.Ici 1) := by
  intro x hx y hy hxy
  change rescaledGammaRootDeriv y < rescaledGammaRootDeriv x
  rw [rescaledGammaRootDeriv_def, rescaledGammaRootDeriv_def]
  exact mul_lt_mul_of_pos_left
    (strictAntiOn_deriv_gammaRoot_Ici_one hx hy hxy) (Real.exp_pos 1)

/-- Asymptotic limit $\lim_{n \to \infty} S_n = 1$. -/
theorem tendsto_rescaledSigmaSeq : Filter.Tendsto rescaledSigmaSeq Filter.atTop (nhds 1) := by
  have h := tendsto_sigmaSeq.const_mul (Real.exp 1)
  rw [mul_one_div_cancel (Real.exp_ne_zero 1)] at h
  exact h.congr fun n ↦ (rescaledSigmaSeq_eq_exp_mul_sigmaSeq n).symm

/-- Numerical upper bound $S_1 < 1.15$. -/
theorem rescaledSigmaSeq_one_lt : rescaledSigmaSeq 1 < 1.15 := by
  rw [rescaledSigmaSeq_eq_exp_mul_sigmaSeq]
  have hpos : 0 < sigmaSeq 1 := sigmaSeq_pos le_rfl
  have hlt : sigmaSeq 1 < 0.42 := sigmaSeq_one_lt
  have hexp : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  nlinarith [Real.exp_pos 1]

/-- Stepwise strict decrease $S_{n + 1} < S_n$ for every integer $n \ge 1$. -/
theorem rescaledSigmaSeq_succ_lt {n : ℕ} (hn : 1 ≤ n) :
    rescaledSigmaSeq (n + 1) < rescaledSigmaSeq n := by
  rw [rescaledSigmaSeq_eq_exp_mul_sigmaSeq, rescaledSigmaSeq_eq_exp_mul_sigmaSeq]
  exact mul_lt_mul_of_pos_left (sigmaSeq_succ_lt hn) (Real.exp_pos 1)

/-- The rescaled sequence $S_n = e \sigma_n$ is strictly decreasing for $n \ge 1$. -/
theorem strictAntiOn_rescaledSigmaSeq : StrictAntiOn rescaledSigmaSeq (Set.Ici 1) := by
  intro a ha b hb hab
  change rescaledSigmaSeq b < rescaledSigmaSeq a
  rw [rescaledSigmaSeq_eq_exp_mul_sigmaSeq, rescaledSigmaSeq_eq_exp_mul_sigmaSeq]
  exact mul_lt_mul_of_pos_left (strictAntiOn_sigmaSeq ha hb hab) (Real.exp_pos 1)

/-- Every term $S_n$ with $n \ge 1$ strictly exceeds $1$. -/
theorem one_lt_rescaledSigmaSeq {n : ℕ} (hn : 1 ≤ n) : 1 < rescaledSigmaSeq n := by
  rw [rescaledSigmaSeq_eq_exp_mul_sigmaSeq]
  have h := mul_lt_mul_of_pos_left (inv_exp_one_lt_sigmaSeq hn) (Real.exp_pos 1)
  rwa [mul_one_div_cancel (Real.exp_ne_zero 1)] at h

/-- Strengthened lower bound $1 + \frac{a(n + 1)}{n + 1} < S_n$ holding for every integer
$n \ge 1$. -/
theorem one_add_rescaledDerivRemainder_succ_lt_rescaledSigmaSeq_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    1 + rescaledDerivRemainder ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) < rescaledSigmaSeq n := by
  obtain ⟨x, hx, hS⟩ := exists_mem_Ioo_rescaledSigmaSeq_eq_rescaledGammaRootDeriv hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hx1 : x ∈ Set.Ici (1 : ℝ) := le_trans hn1 hx.1.le
  have hsucc1 : ((n + 1 : ℕ) : ℝ) ∈ Set.Ici (1 : ℝ) := by
    change (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ)
    exact_mod_cast (by omega : 1 ≤ n + 1)
  have hlt : rescaledGammaRootDeriv ((n + 1 : ℕ) : ℝ) < rescaledGammaRootDeriv x :=
    strictAntiOn_rescaledGammaRootDeriv_Ici_one hx1 hsucc1
      (by simpa only [Nat.cast_add, Nat.cast_one] using hx.2)
  rwa [← hS, rescaledGammaRootDeriv_eq_one_add_div (by positivity)] at hlt

/-- Strengthened upper bound $S_n < 1 + \frac{a(n)}{n}$ holding for every integer $n \ge 1$. -/
theorem rescaledSigmaSeq_lt_one_add_rescaledDerivRemainder_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    rescaledSigmaSeq n < 1 + rescaledDerivRemainder (n : ℝ) / (n : ℝ) := by
  obtain ⟨x, hx, hS⟩ := exists_mem_Ioo_rescaledSigmaSeq_eq_rescaledGammaRootDeriv hn
  have hn1 : (n : ℝ) ∈ Set.Ici (1 : ℝ) := Nat.one_le_cast.mpr hn
  have hx1 : x ∈ Set.Ici (1 : ℝ) := le_trans hn1 hx.1.le
  have hlt : rescaledGammaRootDeriv x < rescaledGammaRootDeriv (n : ℝ) :=
    strictAntiOn_rescaledGammaRootDeriv_Ici_one hn1 hx1 hx.1
  rwa [← hS, rescaledGammaRootDeriv_eq_one_add_div (Nat.cast_pos.mpr hn)] at hlt

/-- Lower remainder bound $1 + \frac{a(n + 1)}{n + 1} < S_n$ for all $n \ge 18$. -/
theorem one_add_rescaledDerivRemainder_succ_lt_rescaledSigmaSeq {n : ℕ} (hn : 18 ≤ n) :
    1 + rescaledDerivRemainder ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) < rescaledSigmaSeq n := by
  obtain ⟨x, hx, hS⟩ :=
    exists_mem_Ioo_rescaledSigmaSeq_eq_rescaledGammaRootDeriv (by omega : 1 ≤ n)
  have hn18 : (18 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hx18 : x ∈ Set.Ici (18 : ℝ) := le_trans hn18 hx.1.le
  have hsucc18 : ((n + 1 : ℕ) : ℝ) ∈ Set.Ici (18 : ℝ) := by
    change (18 : ℝ) ≤ ((n + 1 : ℕ) : ℝ)
    exact_mod_cast (by omega : 18 ≤ n + 1)
  have hlt : rescaledGammaRootDeriv ((n + 1 : ℕ) : ℝ) < rescaledGammaRootDeriv x :=
    strictAntiOn_rescaledGammaRootDeriv_Ici_eighteen hx18 hsucc18
      (by simpa only [Nat.cast_add, Nat.cast_one] using hx.2)
  rwa [← hS, rescaledGammaRootDeriv_eq_one_add_div (by positivity)] at hlt

/-- Upper remainder bound $S_n < 1 + \frac{a(n)}{n}$ for all $n \ge 18$. -/
theorem rescaledSigmaSeq_lt_one_add_rescaledDerivRemainder {n : ℕ} (hn : 18 ≤ n) :
    rescaledSigmaSeq n < 1 + rescaledDerivRemainder (n : ℝ) / (n : ℝ) := by
  obtain ⟨x, hx, hS⟩ :=
    exists_mem_Ioo_rescaledSigmaSeq_eq_rescaledGammaRootDeriv (by omega : 1 ≤ n)
  have hn18 : (n : ℝ) ∈ Set.Ici (18 : ℝ) := by
    change (18 : ℝ) ≤ (n : ℝ)
    exact_mod_cast hn
  have hx18 : x ∈ Set.Ici (18 : ℝ) := le_trans hn18 hx.1.le
  have hlt : rescaledGammaRootDeriv x < rescaledGammaRootDeriv (n : ℝ) :=
    strictAntiOn_rescaledGammaRootDeriv_Ici_eighteen hn18 hx18 hx.1
  rwa [← hS, rescaledGammaRootDeriv_eq_one_add_div (by positivity)] at hlt

/-- Sequential asymptotic limit $\lim_{n \to \infty} a(n) = \frac{1}{2}$. -/
theorem tendsto_rescaledDerivRemainder_natCast :
    Filter.Tendsto (fun n : ℕ ↦ rescaledDerivRemainder (n : ℝ)) Filter.atTop (nhds (1 / 2)) :=
  tendsto_rescaledDerivRemainder.comp tendsto_natCast_atTop_atTop

/-- Main properties of $S_n = e \sqrt[n+1]{(n + 1)!} - e \sqrt[n]{n!}$:
(a) $\lim_{n \to \infty} S_n = 1$;
(b) $1.15 > S_1 > S_2 > S_3 > \cdots > 1$;
(c) $1 + \frac{a(n + 1)}{n + 1} < S_n < 1 + \frac{a(n)}{n}$ for all $n \ge 18$; and
(d) $\lim_{n \to \infty} a(n) = \frac{1}{2}$. -/
theorem tendsto_and_bounds_rescaledSigmaSeq :
    Filter.Tendsto rescaledSigmaSeq Filter.atTop (nhds 1) ∧
      (rescaledSigmaSeq 1 < 1.15 ∧
        StrictAntiOn rescaledSigmaSeq (Set.Ici 1) ∧
        ∀ n : ℕ, 1 ≤ n → 1 < rescaledSigmaSeq n) ∧
      (∀ n : ℕ, 18 ≤ n →
        1 + rescaledDerivRemainder ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) <
          rescaledSigmaSeq n ∧
        rescaledSigmaSeq n < 1 + rescaledDerivRemainder (n : ℝ) / (n : ℝ)) ∧
      Filter.Tendsto (fun n : ℕ ↦ rescaledDerivRemainder (n : ℝ)) Filter.atTop (nhds (1 / 2)) :=
  ⟨tendsto_rescaledSigmaSeq,
    ⟨rescaledSigmaSeq_one_lt, strictAntiOn_rescaledSigmaSeq,
      fun _ hn ↦ one_lt_rescaledSigmaSeq hn⟩,
    fun _ hn ↦ ⟨one_add_rescaledDerivRemainder_succ_lt_rescaledSigmaSeq hn,
      rescaledSigmaSeq_lt_one_add_rescaledDerivRemainder hn⟩,
    tendsto_rescaledDerivRemainder_natCast⟩

/-! ### Concluding remarks: $(S_n - 1) n \to 1/2$ and general interpolating sequences -/

/-- Endpoint upper bound $S_{18} < 1 + \frac{a(18)}{18}$. -/
theorem rescaledSigmaSeq_eighteen_lt :
    rescaledSigmaSeq 18 < 1 + rescaledDerivRemainder 18 / 18 := by
  simpa using rescaledSigmaSeq_lt_one_add_rescaledDerivRemainder (le_refl 18)

/-- Two-sided interpolation $(S_n - 1) n < a(n) < (S_{n - 1} - 1) n$ for all integers $n > 18$. -/
theorem mul_rescaledSigmaSeq_sub_one_lt_rescaledDerivRemainder {n : ℕ} (hn : 18 < n) :
    (rescaledSigmaSeq n - 1) * (n : ℝ) < rescaledDerivRemainder (n : ℝ) ∧
      rescaledDerivRemainder (n : ℝ) < (rescaledSigmaSeq (n - 1) - 1) * (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  refine ⟨?_, ?_⟩
  · have hhi := rescaledSigmaSeq_lt_one_add_rescaledDerivRemainder (by omega : 18 ≤ n)
    exact (lt_div_iff₀ hn_pos).mp (by linarith)
  · have hlo :=
      one_add_rescaledDerivRemainder_succ_lt_rescaledSigmaSeq (n := n - 1) (by omega : 18 ≤ n - 1)
    rw [show n - 1 + 1 = n by omega] at hlo
    exact (div_lt_iff₀ hn_pos).mp (by linarith)

/-- Strengthened two-sided interpolation $(S_n - 1) n < a(n) < (S_{n - 1} - 1) n$ for all integers
$n > 1$. -/
theorem mul_rescaledSigmaSeq_sub_one_lt_rescaledDerivRemainder_of_one_lt {n : ℕ} (hn : 1 < n) :
    (rescaledSigmaSeq n - 1) * (n : ℝ) < rescaledDerivRemainder (n : ℝ) ∧
      rescaledDerivRemainder (n : ℝ) < (rescaledSigmaSeq (n - 1) - 1) * (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  refine ⟨?_, ?_⟩
  · have hhi := rescaledSigmaSeq_lt_one_add_rescaledDerivRemainder_of_one_le (by omega : 1 ≤ n)
    exact (lt_div_iff₀ hn_pos).mp (by linarith)
  · have hlo := one_add_rescaledDerivRemainder_succ_lt_rescaledSigmaSeq_of_one_le
      (n := n - 1) (by omega : 1 ≤ n - 1)
    rw [show n - 1 + 1 = n by omega] at hlo
    exact (div_lt_iff₀ hn_pos).mp (by linarith)

private theorem tendsto_natCast_div_succ :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop))
  rw [sub_zero] at h1
  refine h1.congr fun n ↦ ?_
  push_cast
  field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]
  ring

/-- First-order asymptotic limit $\lim_{n \to \infty} (S_n - 1) n = \frac{1}{2}$. -/
theorem tendsto_rescaledSigmaSeq_sub_one_mul_natCast :
    Filter.Tendsto (fun n : ℕ ↦ (rescaledSigmaSeq n - 1) * (n : ℝ))
      Filter.atTop (nhds (1 / 2)) := by
  have hlo_lim : Tendsto
      (fun n : ℕ ↦ rescaledDerivRemainder ((n + 1 : ℕ) : ℝ) * ((n : ℝ) / ((n + 1 : ℕ) : ℝ)))
      atTop (𝓝 (1 / 2)) := by
    have hm := (tendsto_rescaledDerivRemainder_natCast.comp (tendsto_add_atTop_nat 1)).mul
      tendsto_natCast_div_succ
    rwa [mul_one] at hm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim tendsto_rescaledDerivRemainder_natCast
    (eventually_ge_atTop 18 |>.mono fun n hn ↦ ?_)
    (eventually_ge_atTop 19 |>.mono fun n hn ↦ ?_)
  · have hlt := (mul_rescaledSigmaSeq_sub_one_lt_rescaledDerivRemainder (n := n + 1)
      (by omega : 18 < n + 1)).2
    rw [Nat.add_sub_cancel] at hlt
    have hmul := mul_le_mul_of_nonneg_right hlt.le
      (by positivity : 0 ≤ (n : ℝ) / ((n + 1 : ℕ) : ℝ))
    have hid : (rescaledSigmaSeq n - 1) * ((n + 1 : ℕ) : ℝ) * ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) =
        (rescaledSigmaSeq n - 1) * (n : ℝ) := by
      field_simp [show ((n + 1 : ℕ) : ℝ) ≠ 0 by positivity]
    rwa [hid] at hmul
  · exact (mul_rescaledSigmaSeq_sub_one_lt_rescaledDerivRemainder (by omega : 18 < n)).1.le

/-- There exists a sequence $(\alpha_n)_{n \ge 1}$ satisfying $S_1 < 1 + \alpha_1$ and
$(S_n - 1) n < \alpha_n < (S_{n - 1} - 1) n$ for every integer $n > 1$. -/
theorem exists_seq_interpolating_rescaledSigmaSeq :
    ∃ α : ℕ → ℝ, rescaledSigmaSeq 1 < 1 + α 1 ∧
      ∀ n : ℕ, 1 < n →
        (rescaledSigmaSeq n - 1) * (n : ℝ) < α n ∧
          α n < (rescaledSigmaSeq (n - 1) - 1) * (n : ℝ) := by
  refine ⟨fun n ↦ if n = 1 then rescaledSigmaSeq 1
    else ((rescaledSigmaSeq n + rescaledSigmaSeq (n - 1)) / 2 - 1) * (n : ℝ), by simp, ?_⟩
  intro n hn
  have hne : n ≠ 1 := by omega
  simp only [hne, ↓reduceIte]
  have hn_pos : (0 : ℝ) < n := by positivity
  have hdec : rescaledSigmaSeq n < rescaledSigmaSeq (n - 1) := by
    have h := rescaledSigmaSeq_succ_lt (n := n - 1) (by omega : 1 ≤ n - 1)
    rwa [show n - 1 + 1 = n by omega] at h
  exact ⟨mul_lt_mul_of_pos_right (by linarith) hn_pos,
    mul_lt_mul_of_pos_right (by linarith) hn_pos⟩

/-- Every sequence $(\alpha_n)_{n \ge 1}$ satisfying $S_1 < 1 + \alpha_1$ and
$(S_n - 1) n < \alpha_n < (S_{n - 1} - 1) n$ for all $n > 1$ obeys the global bounds
$1 + \frac{\alpha_{n + 1}}{n + 1} < S_n < 1 + \frac{\alpha_n}{n}$ for all $n \ge 1$ and satisfies
$\lim_{n \to \infty} \alpha_n = \frac{1}{2}$. -/
theorem bounds_and_tendsto_of_interpolating_rescaledSigmaSeq {α : ℕ → ℝ}
    (h1 : rescaledSigmaSeq 1 < 1 + α 1)
    (hn : ∀ n : ℕ, 1 < n →
      (rescaledSigmaSeq n - 1) * (n : ℝ) < α n ∧
        α n < (rescaledSigmaSeq (n - 1) - 1) * (n : ℝ)) :
    (∀ n : ℕ, 1 ≤ n →
      1 + α (n + 1) / ((n + 1 : ℕ) : ℝ) < rescaledSigmaSeq n ∧
        rescaledSigmaSeq n < 1 + α n / (n : ℝ)) ∧
    Filter.Tendsto α Filter.atTop (nhds (1 / 2)) := by
  refine ⟨fun n hn1 ↦ ⟨?_, ?_⟩, ?_⟩
  · have hlt := (hn (n + 1) (by omega : 1 < n + 1)).2
    rw [Nat.add_sub_cancel] at hlt
    have hdiv := (div_lt_iff₀ (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))).mpr hlt
    linarith
  · rcases eq_or_lt_of_le hn1 with rfl | hgt
    · simpa using h1
    · have hlt := (hn n hgt).1
      have hdiv := (lt_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ))).mpr hlt
      linarith
  · have hsub : Tendsto (fun n : ℕ ↦ n - 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun n hbn ↦ by omega⟩
    have hrat : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n - 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
      have hcomp := tendsto_natCast_div_succ.comp hsub
      have hinv := hcomp.inv₀ one_ne_zero
      rw [inv_one] at hinv
      refine hinv.congr' (eventually_ge_atTop 2 |>.mono fun n hn2 ↦ ?_)
      dsimp only [Function.comp_def]
      rw [show n - 1 + 1 = n by omega, inv_div]
    have hhi_lim :
        Tendsto (fun n : ℕ ↦ (rescaledSigmaSeq (n - 1) - 1) * (n : ℝ)) atTop (𝓝 (1 / 2)) := by
      have hm := (tendsto_rescaledSigmaSeq_sub_one_mul_natCast.comp hsub).mul hrat
      rw [mul_one] at hm
      refine hm.congr' (eventually_ge_atTop 2 |>.mono fun n hn2 ↦ ?_)
      dsimp only [Function.comp_def]
      have hne : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hne]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_rescaledSigmaSeq_sub_one_mul_natCast hhi_lim
      (eventually_ge_atTop 2 |>.mono fun n hn2 ↦ (hn n (by omega)).1.le)
      (eventually_ge_atTop 2 |>.mono fun n hn2 ↦ (hn n (by omega)).2.le)

end Papers.arxiv_2106_01983
