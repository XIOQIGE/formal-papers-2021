module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Xinyue Pei, Yingyang Chen, Miaowen Wen, Hua Yu, Erdal Panayirci, H. Vincent Poor,
"Next-Generation Multiple Access Based on NOMA with Power Level Modulation",
arXiv:2107.12668 (v1), https://arxiv.org/abs/2107.12668.
Original paper copyright (c) 2021 the author(s), licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_12668.SystemModel

/-!
# Optimal Constellation Analysis for PS-NOMA

This module formalizes the geometric minimum-Euclidean-distance constellation analysis of
Section III-C (*"Optimal Constellation Analysis"*, Lemma 1, Corollary 1, Equations (45)–(55)) of
X. Pei, Y. Chen, M. Wen, H. Yu, E. Panayirci, and H. V. Poor, *"Next-Generation Multiple Access
Based on NOMA with Power Level Modulation"*, `arXiv:2107.12668v1`, under standard Lean axioms.

In Section III-C, the pairwise Euclidean distances $d_{B, ij}$ between points of the joint
far-user constellation $\mathcal{S}_B^R = \{\alpha_B(l)\mathcal{S}_B(k_B)\}$ (built on the
canonical normalized PAM carrier `InformationTheory.pamPoint` with half-spacing
`InformationTheory.pamSpacing`) are derived via the law of cosines in the complex plane, and the
global constellation minimum distance
$d_{B, \min} = \min_{(l_1, k_1) \ne (l_2, k_2)} |\mathcal{S}_B^R(l_1, k_1) -
\mathcal{S}_B^R(l_2, k_2)|$ (Equation (50)) is evaluated across all $N \ge 2$. Lemma 1 shows that
because $\cos(\pi / N)$ is strictly increasing for $N \ge 2$ and $|\cos(\theta_{l_1} -
\theta_{l_2})| \le \cos(\pi / N)$ for all distinct rays $l_1 \ne l_2$, both the adjacent-ray
Euclidean distance and the global $2$-PAM constellation minimum distance
$d_{B, \min} = \sqrt{2 - 2\cos(\pi / N)}\sqrt{1 - p}$ are strictly decreasing in $N \ge 2$ and
uniquely maximized at $N = 2$ (orthogonal phase rotations $0$ and $\pi / 2$); moreover, for any
$N > 2$ and any (possibly unequal) near-user power profile $p_A$ in $[0, 1/2]^N$, the $N$-level
global minimum distance is strictly dominated both by the $N = 2$ restriction to its first two
rows and by the $N = 2$ equal-power profile at their average power. Corollary 1 shows that at
$N = 2$, the near-user minimum Euclidean distance $d_{A, \min}$ is governed by
$\min_l |\alpha_A(l)|$, whereas for $0 \le p_A(l) \le 1/2$ the far-user minimum distance formula
`minDistBTwo M_B pA` equals `pamSpacing M_B * √(|α_B(0)|² + |α_B(1)|²)`
(`minDistBTwo_eq_of_le_half`), coinciding with `minDistB` for even $M_B \ge 2$.
Consequently, equalizing $p_A$ at its average power $(p_A(0) + p_A(1)) / 2$ preserves $d_{B, \min}$
while strictly increasing $d_{A, \min}$ (`equal_power_pareto_optimal`), whereas equalizing $p_A$ to
$\max(p_A(0), p_A(1))$ ($\min_l |\alpha_B(l)|$) strictly decreases $d_{B, \min}$, disproving
the Corollary 1 proof claim at line 581.

## Main declarations

* `Papers.arxiv_2107_12668.jointConstellationDistB`,
  `Papers.arxiv_2107_12668.norm_sq_mul_exp_I_sub_mul_exp_I`,
  `Papers.arxiv_2107_12668.norm_mul_exp_I_sub_mul_exp_I`,
  `Papers.arxiv_2107_12668.jointConstellationDistB_same_level`,
  `Papers.arxiv_2107_12668.jointConstellationDistB_two_zero_one_same_symbol`,
  `Papers.arxiv_2107_12668.jointConstellationDistB_two_zero_two_same_symbol`,
  `Papers.arxiv_2107_12668.jointConstellationDistB_eight_zero_two_opposite_ne_literal`,
  `Papers.arxiv_2107_12668.jointConstellationDistB_two_first_last_opposite`,
  `Papers.arxiv_2107_12668.jointConstellationDistB_two_orthogonal`:
  pairwise Euclidean distance in $\mathcal{S}_B^R$, complex phase-rotation law of cosines,
  closed-form ray distances (Equations (46)–(49), (53)–(55)), and power-of-two $N = 8$ opposite
  vs. same-sign comparison for Equation (48).
* `Papers.arxiv_2107_12668.minDistB`, `Papers.arxiv_2107_12668.minDistB_le_of_ne`,
  `Papers.arxiv_2107_12668.exists_ne_jointConstellationDistB_eq_minDistB`,
  `Papers.arxiv_2107_12668.abs_cos_phaseRotationAngle_sub_le`,
  `Papers.arxiv_2107_12668.minDistB_two_const`, `Papers.arxiv_2107_12668.adjacentRayDistB`,
  `Papers.arxiv_2107_12668.minDistB_four_two_const_eq_minDistBFirstFour`,
  `Papers.arxiv_2107_12668.minDistB_two_const_lt_of_lt`,
  `Papers.arxiv_2107_12668.minDistB_two_const_eq_two_iff`,
  `Papers.arxiv_2107_12668.minDistB_two_lt_two_of_gt`,
  `Papers.arxiv_2107_12668.minDistB_two_lt_two_const_avg_of_gt`,
  `Papers.arxiv_2107_12668.strictMonoOn_cos_pi_div`:
  global constellation minimum distance $d_{B, \min}$ (Equation (50)), closed form
  $\sqrt{2 - 2\cos(\pi / N)}\sqrt{1 - p}$ for all $N \ge 2$, agreement with $d_{B, 1, \min}$ at
  $N = 4$ (Equation (45)), and Lemma 1 (strict antitonicity in $N \ge 2$ and strict optimality of
  $N = 2$ for both equal and general unequal power profiles).
* `Papers.arxiv_2107_12668.minDistALevel`, `Papers.arxiv_2107_12668.minDistATwo`,
  `Papers.arxiv_2107_12668.minDistBTwo`, `Papers.arxiv_2107_12668.minDistBTwo_le_const_min`,
  `Papers.arxiv_2107_12668.minDistB_two_two_eq_minDistBTwo`,
  `Papers.arxiv_2107_12668.minDistATwo_lt_const_avg_of_ne`,
  `Papers.arxiv_2107_12668.minDistBTwo_lt_const_min_of_ne`,
  `Papers.arxiv_2107_12668.minDistBTwo_const_max_lt_of_ne`,
  `Papers.arxiv_2107_12668.minDistBTwo_same_min_abs_alphaB_lt`,
  `Papers.arxiv_2107_12668.equal_power_pareto_optimal`:
  Corollary 1 minimum Euclidean distances $d_{A, \min}$ (Equation (51)) and $d_{B, \min}$
  (Equation (52)), agreement with `minDistB` at $N = 2$, equal-power Pareto optimality, and
  counterexamples disproving the line-581 $\min(|\alpha_B|)$ claim.

## Source correspondence

* Section III-C, Lemma 1 and Equations (45)–(50) (`xypei_noma_sm_jsac.tex`, lines 522–555):
  `jointConstellationDistB`, `norm_sq_mul_exp_I_sub_mul_exp_I`,
  `norm_mul_exp_I_sub_mul_exp_I`, `jointConstellationDistB_two_same_level`,
  `jointConstellationDistB_two_zero_one_same_symbol`,
  `jointConstellationDistB_two_zero_two_same_symbol`, `minDistB`, `minDistB_le_of_ne`,
  `jointConstellationDistB_eight_zero_two_opposite`, `adjacentRayDistB`,
  `jointConstellationDistB_eight_zero_two_opposite_gt_literal`, `adjacentRayDistB_lt_of_lt`,
  `jointConstellationDistB_eight_zero_two_opposite_ne_literal`, `adjacentRayDistB_lt_two`,
  `jointConstellationDistB_two_first_last_opposite`, `strictMonoOn_cos_pi_div`,
  `exists_ne_jointConstellationDistB_eq_minDistB`, `abs_cos_phaseRotationAngle_sub_le`,
  `minDistB_two_const`, `minDistB_four_two_const_eq_minDistBFirstFour`,
  `minDistB_two_const_lt_of_lt`, `minDistB_two_const_lt_two`, `minDistB_two_const_le_two`,
  `minDistB_two_const_eq_two_iff`, `minDistB_two_lt_two_of_gt`, `minDistBFirstFour`,
  `minDistB_two_lt_two_const_avg_of_gt`, `minDistBFirstFour_const_lt_minDistBTwo`.
* Section III-C, Corollary 1 and Equations (51)–(55) (`xypei_noma_sm_jsac.tex`, lines 556–583):
  `minDistALevel`, `minDistATwo`, `minDistBTwo`, `minDistB_two_two_eq_minDistBTwo`,
  `jointConstellationDistB_two_orthogonal`, `minDistATwo_const`, `minDistBTwo_const`,
  `minDistATwo_le_const_avg`, `minDistATwo_lt_const_avg_of_ne`, `minDistBTwo_le_const_min`,
  `minDistBTwo_lt_const_min_of_ne`, `minDistBTwo_const_max_lt_of_ne`,
  `minDistBTwo_same_min_abs_alphaB_lt`, `equal_power_pareto_optimal`, `minDistATwo_example_lt`.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_12668

open Complex Matrix InformationTheory

/-! ### Pairwise Euclidean Distances in the Joint Constellation $\mathcal{S}_B^R$ -/

/-- Pairwise Euclidean distance $|\mathcal{S}_B^R(l_1, k_1) - \mathcal{S}_B^R(l_2, k_2)|$
between two points of the joint far-user constellation $\mathcal{S}_B^R$. -/
def jointConstellationDistB {N M_B : ℕ} (pA : Fin N → ℝ)
    (l₁ : Fin N) (k₁ : Fin M_B) (l₂ : Fin N) (k₂ : Fin M_B) : ℝ :=
  ‖jointSymbolB pA l₁ k₁ - jointSymbolB pA l₂ k₂‖

/-- Unfolding formula for `jointConstellationDistB`. -/
@[grind =] theorem jointConstellationDistB_def {N M_B : ℕ} (pA : Fin N → ℝ)
    (l₁ : Fin N) (k₁ : Fin M_B) (l₂ : Fin N) (k₂ : Fin M_B) :
    jointConstellationDistB pA l₁ k₁ l₂ k₂ = ‖jointSymbolB pA l₁ k₁ - jointSymbolB pA l₂ k₂‖ :=
  (rfl)

/-- The Euclidean distance from any point of $\mathcal{S}_B^R$ to itself is zero. -/
@[simp]
theorem jointConstellationDistB_self {N M_B : ℕ} (pA : Fin N → ℝ) (l : Fin N) (k : Fin M_B) :
    jointConstellationDistB pA l k l k = 0 := by
  rw [jointConstellationDistB_def, sub_self, norm_zero]

/-- The pairwise Euclidean distance in $\mathcal{S}_B^R$ is symmetric. -/
theorem jointConstellationDistB_comm {N M_B : ℕ} (pA : Fin N → ℝ)
    (l₁ : Fin N) (k₁ : Fin M_B) (l₂ : Fin N) (k₂ : Fin M_B) :
    jointConstellationDistB pA l₁ k₁ l₂ k₂ = jointConstellationDistB pA l₂ k₂ l₁ k₁ := by
  rw [jointConstellationDistB_def, jointConstellationDistB_def, norm_sub_rev]

/-- The pairwise Euclidean distance in $\mathcal{S}_B^R$ is nonnegative. -/
theorem jointConstellationDistB_nonneg {N M_B : ℕ} (pA : Fin N → ℝ)
    (l₁ : Fin N) (k₁ : Fin M_B) (l₂ : Fin N) (k₂ : Fin M_B) :
    0 ≤ jointConstellationDistB pA l₁ k₁ l₂ k₂ := norm_nonneg _

/-- Law of cosines in the complex plane: for real amplitudes $a, b \in \mathbb{R}$ and phase
angles $\theta_1, \theta_2 \in \mathbb{R}$, $|a e^{j\theta_1} - b e^{j\theta_2}|^2 = a^2 + b^2
- 2ab\cos(\theta_1 - \theta_2)$. -/
theorem norm_sq_mul_exp_I_sub_mul_exp_I (a b θ₁ θ₂ : ℝ) :
    ‖(a : ℂ) * Complex.exp (Complex.I * (θ₁ : ℂ)) -
      (b : ℂ) * Complex.exp (Complex.I * (θ₂ : ℂ))‖ ^ 2 =
      a ^ 2 + b ^ 2 - 2 * a * b * Real.cos (θ₁ - θ₂) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hre (θ : ℝ) : (Complex.exp (Complex.I * (θ : ℂ))).re = Real.cos θ := by
    rw [mul_comm, Complex.exp_ofReal_mul_I_re]
  have him (θ : ℝ) : (Complex.exp (Complex.I * (θ : ℂ))).im = Real.sin θ := by
    rw [mul_comm, Complex.exp_ofReal_mul_I_im]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, hre, him, Real.cos_sub]
  have h1 : Real.cos θ₁ ^ 2 + Real.sin θ₁ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ₁
  have h2 : Real.cos θ₂ ^ 2 + Real.sin θ₂ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ₂
  linear_combination a ^ 2 * h1 + b ^ 2 * h2

/-- Square-root form of the law of cosines for complex phase-rotated amplitudes: $|a
e^{j\theta_1} - b e^{j\theta_2}| = \sqrt{a^2 + b^2 - 2ab\cos(\theta_1 - \theta_2)}$. -/
theorem norm_mul_exp_I_sub_mul_exp_I (a b θ₁ θ₂ : ℝ) :
    ‖(a : ℂ) * Complex.exp (Complex.I * (θ₁ : ℂ)) -
      (b : ℂ) * Complex.exp (Complex.I * (θ₂ : ℂ))‖ =
      Real.sqrt (a ^ 2 + b ^ 2 - 2 * a * b * Real.cos (θ₁ - θ₂)) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_mul_exp_I_sub_mul_exp_I]

/-- Polar decomposition of a joint constellation point: $\mathcal{S}_B^R(l, k) =
(\mathcal{S}_B(k)|\alpha_B(l)|)\exp(j\theta_l)$, where $\mathcal{S}_B(k)$ is `pamPoint M_B k`. -/
theorem jointSymbolB_eq_mul_exp {N M_B : ℕ} (pA : Fin N → ℝ) (l : Fin N) (k : Fin M_B) :
    jointSymbolB pA l k =
      ((pamPoint M_B k * ‖alphaB pA l‖ : ℝ) : ℂ) *
        Complex.exp (Complex.I * (phaseRotationAngle N l : ℂ)) := by
  rw [norm_alphaB, jointSymbolB_def, alphaB_eq, phaseRotationFactor_def]
  push_cast; ring

/-- General law-of-cosines formula for the Euclidean distance between any two points
$\mathcal{S}_B^R(l_1, k_1)$ and $\mathcal{S}_B^R(l_2, k_2)$ of $\mathcal{S}_B^R$. -/
theorem jointConstellationDistB_eq_sqrt {N M_B : ℕ} (pA : Fin N → ℝ)
    (l₁ : Fin N) (k₁ : Fin M_B) (l₂ : Fin N) (k₂ : Fin M_B) :
    jointConstellationDistB pA l₁ k₁ l₂ k₂ =
      Real.sqrt ((pamPoint M_B k₁ * ‖alphaB pA l₁‖) ^ 2 +
          (pamPoint M_B k₂ * ‖alphaB pA l₂‖) ^ 2 -
          2 * (pamPoint M_B k₁ * ‖alphaB pA l₁‖) * (pamPoint M_B k₂ * ‖alphaB pA l₂‖) *
            Real.cos (phaseRotationAngle N l₁ - phaseRotationAngle N l₂)) := by
  rw [jointConstellationDistB_def, jointSymbolB_eq_mul_exp, jointSymbolB_eq_mul_exp,
    norm_mul_exp_I_sub_mul_exp_I]

/-- Every $2$-PAM symbol `pamPoint 2 k` has square equal to `pamSpacing 2 ^ 2 = 1`. -/
theorem pamPoint_two_sq (k : Fin 2) : pamPoint 2 k ^ 2 = pamSpacing 2 ^ 2 := by
  fin_cases k <;> simp

/-- For any power level $l \in \mathrm{Fin}\,N$ and symbol indices
$k_1, k_2 \in \mathrm{Fin}\,M_B$ with $M_B \ge 2$, the Euclidean distance between two points on
the same ray $l$ of $\mathcal{S}_B^R$ is $2 |k_1 - k_2| d_B |\alpha_B(l)|$. -/
theorem jointConstellationDistB_same_level {N M_B : ℕ} (pA : Fin N → ℝ)
    (l : Fin N) (k₁ k₂ : Fin M_B) (hMB : 2 ≤ M_B) :
    jointConstellationDistB pA l k₁ l k₂ =
      2 * |(k₁.val : ℝ) - (k₂.val : ℝ)| * pamSpacing M_B * ‖alphaB pA l‖ := by
  rw [jointConstellationDistB_def, jointSymbolB_def, jointSymbolB_def]
  have hsub : alphaB pA l * (pamPoint M_B k₁ : ℂ) - alphaB pA l * (pamPoint M_B k₂ : ℂ) =
      alphaB pA l * ((pamPoint M_B k₁ - pamPoint M_B k₂ : ℝ) : ℂ) := by push_cast; ring
  have hd : 0 ≤ pamSpacing M_B := le_of_lt (pamSpacing_pos hMB)
  rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, pamPoint_sub, abs_mul, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hd]
  ring

/-- Same-ray opposite-sign Euclidean distance $2 d_2 |\alpha_B(l)|$ in $\mathcal{S}_B^R$ for
$2$-PAM ($M_B = 2$). -/
theorem jointConstellationDistB_two_same_level {N : ℕ} (pA : Fin N → ℝ) (l : Fin N) :
    jointConstellationDistB (M_B := 2) pA l 0 l 1 = 2 * pamSpacing 2 * ‖alphaB pA l‖ := by
  rw [jointConstellationDistB_same_level pA l 0 1 (by decide)]; norm_num

/-- Same-sign inter-ray Euclidean distance in $\mathcal{S}_B^R$ for $2$-PAM ($M_B = 2$) between
power levels $l_1$ and $l_2$. -/
theorem jointConstellationDistB_two_same_symbol {N : ℕ} (pA : Fin N → ℝ)
    (l₁ l₂ : Fin N) (k : Fin 2) :
    jointConstellationDistB (M_B := 2) pA l₁ k l₂ k =
      Real.sqrt ((pamSpacing 2 * ‖alphaB pA l₁‖) ^ 2 + (pamSpacing 2 * ‖alphaB pA l₂‖) ^ 2 -
          2 * pamSpacing 2 ^ 2 * (‖alphaB pA l₁‖ * ‖alphaB pA l₂‖) *
            Real.cos (phaseRotationAngle N l₁ - phaseRotationAngle N l₂)) := by
  rw [jointConstellationDistB_eq_sqrt]; congr 1
  have hk : pamPoint 2 k ^ 2 = pamSpacing 2 ^ 2 := pamPoint_two_sq k
  linear_combination
    (‖alphaB pA l₁‖ ^ 2 + ‖alphaB pA l₂‖ ^ 2 -
      2 * (‖alphaB pA l₁‖ * ‖alphaB pA l₂‖) *
        Real.cos (phaseRotationAngle N l₁ - phaseRotationAngle N l₂)) * hk

/-- Opposite-sign inter-ray Euclidean distance in $\mathcal{S}_B^R$ for $2$-PAM ($M_B = 2$)
between $(l_1, 0)$ and $(l_2, 1)$. -/
theorem jointConstellationDistB_two_opposite_symbol {N : ℕ} (pA : Fin N → ℝ) (l₁ l₂ : Fin N) :
    jointConstellationDistB (M_B := 2) pA l₁ 0 l₂ 1 =
      Real.sqrt ((pamSpacing 2 * ‖alphaB pA l₁‖) ^ 2 + (pamSpacing 2 * ‖alphaB pA l₂‖) ^ 2 +
          2 * pamSpacing 2 ^ 2 * (‖alphaB pA l₁‖ * ‖alphaB pA l₂‖) *
            Real.cos (phaseRotationAngle N l₁ - phaseRotationAngle N l₂)) := by
  rw [jointConstellationDistB_eq_sqrt, pamPoint_two_zero, pamPoint_two_one, pamSpacing_two]
  ring_nf

/-- Euclidean distance between same-sign $2$-PAM points on ray $0$ and ray $1$ ($N \ge 2$),
separated by phase angle $\pi / N$. -/
theorem jointConstellationDistB_two_zero_one_same_symbol {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (pA : Fin N → ℝ) (k : Fin 2) :
    jointConstellationDistB (M_B := 2) pA 0 k 1 k =
      Real.sqrt ((pamSpacing 2 * ‖alphaB pA 0‖) ^ 2 + (pamSpacing 2 * ‖alphaB pA 1‖) ^ 2 -
          2 * pamSpacing 2 ^ 2 * (‖alphaB pA 0‖ * ‖alphaB pA 1‖) *
            Real.cos (Real.pi / (N : ℝ))) := by
  rw [jointConstellationDistB_two_same_symbol, phaseRotationAngle_zero, zero_sub, Real.cos_neg]
  have hval : (1 : Fin N).val = 1 := Nat.mod_eq_of_lt hN
  rw [phaseRotationAngle_apply, hval, Nat.cast_one, one_mul]

/-- Euclidean distance between same-sign $2$-PAM points on ray $0$ and ray $2$ ($N \ge 3$),
separated by phase angle $2\pi / N$. -/
theorem jointConstellationDistB_two_zero_two_same_symbol {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    (pA : Fin N → ℝ) (k : Fin 2) :
    jointConstellationDistB (M_B := 2) pA 0 k 2 k =
      Real.sqrt ((pamSpacing 2 * ‖alphaB pA 0‖) ^ 2 + (pamSpacing 2 * ‖alphaB pA 2‖) ^ 2 -
          2 * pamSpacing 2 ^ 2 * (‖alphaB pA 0‖ * ‖alphaB pA 2‖) *
            Real.cos (2 * Real.pi / (N : ℝ))) := by
  rw [jointConstellationDistB_two_same_symbol, phaseRotationAngle_zero, zero_sub, Real.cos_neg]
  have hval : (2 : Fin N).val = 2 := Nat.mod_eq_of_lt hN
  rw [phaseRotationAngle_apply, hval, Nat.cast_ofNat]

/-- At $N = 4$, ray $0$ (angle $0$) and ray $2$ (angle $2\pi / 4 = \pi / 2$) are orthogonal, so
the Euclidean distance between any $2$-PAM symbol $k_1$ on ray $0$ and any $2$-PAM symbol $k_2$
on ray $2$ equals $\sqrt{(d_2|\alpha_B(0)|)^2 + (d_2|\alpha_B(2)|)^2}$. -/
theorem jointConstellationDistB_four_zero_two (pA : Fin 4 → ℝ) (k₁ k₂ : Fin 2) :
    jointConstellationDistB (N := 4) (M_B := 2) pA 0 k₁ 2 k₂ =
      Real.sqrt ((pamSpacing 2 * ‖alphaB pA 0‖) ^ 2 + (pamSpacing 2 * ‖alphaB pA 2‖) ^ 2) := by
  rw [jointConstellationDistB_eq_sqrt, phaseRotationAngle_zero, zero_sub, Real.cos_neg]
  have hangle : phaseRotationAngle 4 2 = Real.pi / 2 := by
    rw [phaseRotationAngle_apply]
    change (2 : ℝ) * Real.pi / (4 : ℝ) = Real.pi / 2; ring
  rw [hangle, Real.cos_pi_div_two, mul_zero, sub_zero]; congr 1
  linear_combination ‖alphaB pA 0‖ ^ 2 * pamPoint_two_sq k₁ +
    ‖alphaB pA 2‖ ^ 2 * pamPoint_two_sq k₂

/-- At the power-of-two level count $N = 8 = 2^3$, the opposite-sign $2$-PAM Euclidean distance
between $(0, 0)$ and $(2, 1)$ carries a plus sign on the $\cos(2\pi / 8)$ cross term. -/
theorem jointConstellationDistB_eight_zero_two_opposite (pA : Fin 8 → ℝ) :
    jointConstellationDistB (N := 8) (M_B := 2) pA 0 0 2 1 =
      Real.sqrt ((pamSpacing 2 * ‖alphaB pA 0‖) ^ 2 + (pamSpacing 2 * ‖alphaB pA 2‖) ^ 2 +
          2 * pamSpacing 2 ^ 2 * (‖alphaB pA 0‖ * ‖alphaB pA 2‖) *
            Real.cos (2 * Real.pi / 8)) := by
  rw [jointConstellationDistB_two_opposite_symbol, phaseRotationAngle_zero, zero_sub,
    Real.cos_neg, phaseRotationAngle_apply]
  change Real.sqrt
      ((pamSpacing 2 * ‖alphaB pA 0‖) ^ 2 + (pamSpacing 2 * ‖alphaB pA 2‖) ^ 2 +
        2 * pamSpacing 2 ^ 2 * (‖alphaB pA 0‖ * ‖alphaB pA 2‖) *
          Real.cos ((2 : ℝ) * Real.pi / (8 : ℝ))) = _
  rfl

/-- At $N = 8 = 2^3$, whenever $p_A(0) < 1$ and $p_A(2) < 1$, the opposite-sign $2$-PAM
Euclidean distance between $(0, 0)$ and $(2, 1)$ is strictly greater than the same-sign
minus-cosine expression $\sqrt{(d_2|\alpha_B(0)|)^2 + (d_2|\alpha_B(2)|)^2 - 2 d_2^2
|\alpha_B(0)||\alpha_B(2)|\cos(2\pi / 8)}$. -/
theorem jointConstellationDistB_eight_zero_two_opposite_gt_literal {pA : Fin 8 → ℝ}
    (hp₀ : pA 0 < 1) (hp₂ : pA 2 < 1) :
    Real.sqrt ((pamSpacing 2 * ‖alphaB pA 0‖) ^ 2 + (pamSpacing 2 * ‖alphaB pA 2‖) ^ 2 -
          2 * pamSpacing 2 ^ 2 * (‖alphaB pA 0‖ * ‖alphaB pA 2‖) *
            Real.cos (2 * Real.pi / 8)) <
      jointConstellationDistB (N := 8) (M_B := 2) pA 0 0 2 1 := by
  rw [jointConstellationDistB_eight_zero_two_opposite]
  have hr₀ : 0 < ‖alphaB pA 0‖ := by rw [norm_alphaB]; exact Real.sqrt_pos.mpr (sub_pos.mpr hp₀)
  have hr₂ : 0 < ‖alphaB pA 2‖ := by rw [norm_alphaB]; exact Real.sqrt_pos.mpr (sub_pos.mpr hp₂)
  have hcos : Real.cos (2 * Real.pi / 8) = Real.sqrt 2 / 2 := by
    rw [show (2 * Real.pi / 8 : ℝ) = Real.pi / 4 by ring, Real.cos_pi_div_four]
  have hcos_pos : 0 < Real.cos (2 * Real.pi / 8) := by rw [hcos]; positivity
  have hcos_le : Real.cos (2 * Real.pi / 8) ≤ 1 := Real.cos_le_one _
  have hd : 0 < pamSpacing 2 := pamSpacing_pos (by decide)
  have hcross : 0 < 2 * pamSpacing 2 ^ 2 * (‖alphaB pA 0‖ * ‖alphaB pA 2‖) *
      Real.cos (2 * Real.pi / 8) := by positivity
  have hsq : 0 ≤ (pamSpacing 2 * ‖alphaB pA 0‖ - pamSpacing 2 * ‖alphaB pA 2‖) ^ 2 :=
    sq_nonneg _
  exact Real.sqrt_lt_sqrt (by nlinarith) (by linarith)

/-- At $N = 8 = 2^3$, whenever $p_A(0) < 1$ and $p_A(2) < 1$, the opposite-sign $2$-PAM
Euclidean distance between $(0, 0)$ and $(2, 1)$ disagrees with the same-sign minus-cosine
expression. -/
theorem jointConstellationDistB_eight_zero_two_opposite_ne_literal {pA : Fin 8 → ℝ}
    (hp₀ : pA 0 < 1) (hp₂ : pA 2 < 1) :
    jointConstellationDistB (N := 8) (M_B := 2) pA 0 0 2 1 ≠
      Real.sqrt ((pamSpacing 2 * ‖alphaB pA 0‖) ^ 2 + (pamSpacing 2 * ‖alphaB pA 2‖) ^ 2 -
          2 * pamSpacing 2 ^ 2 * (‖alphaB pA 0‖ * ‖alphaB pA 2‖) *
            Real.cos (2 * Real.pi / 8)) :=
  (jointConstellationDistB_eight_zero_two_opposite_gt_literal hp₀ hp₂).ne'

/-- Euclidean distance between the negative $2$-PAM symbol on the first ray $(l = 0, k_B = 0)$
and the positive $2$-PAM symbol on the last ray $(l = N - 1, k_B = 1)$ for $N \ge 2$: because
$\theta_{N - 1} = \pi - \pi / N$ and $\cos(\pi - \pi / N) = -\cos(\pi / N)$, the cross term
carries a minus sign with $\cos(\pi / N)$. -/
theorem jointConstellationDistB_two_first_last_opposite {N : ℕ} (hN : 2 ≤ N) (pA : Fin N → ℝ) :
    jointConstellationDistB (M_B := 2) pA ⟨0, by omega⟩ 0 ⟨N - 1, by omega⟩ 1 =
      Real.sqrt ((pamSpacing 2 * ‖alphaB pA ⟨0, by omega⟩‖) ^ 2 +
          (pamSpacing 2 * ‖alphaB pA ⟨N - 1, by omega⟩‖) ^ 2 -
          2 * pamSpacing 2 ^ 2 *
            (‖alphaB pA ⟨0, by omega⟩‖ * ‖alphaB pA ⟨N - 1, by omega⟩‖) *
            Real.cos (Real.pi / (N : ℝ))) := by
  rw [jointConstellationDistB_two_opposite_symbol]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hangle₀ : phaseRotationAngle N ⟨0, by omega⟩ = 0 := by simp [phaseRotationAngle_apply]
  have hangleN : phaseRotationAngle N ⟨N - 1, by omega⟩ = Real.pi - Real.pi / (N : ℝ) := by
    rw [phaseRotationAngle_apply]
    simp only [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    field_simp [hN0]
  rw [hangle₀, hangleN, zero_sub, Real.cos_neg, Real.cos_pi_sub]; ring_nf

/-- Euclidean distance between $(l = 0, k_B = 0)$ and $(l = 3, k_B = 1)$ in the four-level
$2$-PAM joint constellation. -/
theorem jointConstellationDistB_four_zero_three_opposite (pA : Fin 4 → ℝ) :
    jointConstellationDistB (N := 4) (M_B := 2) pA 0 0 3 1 =
      Real.sqrt ((pamSpacing 2 * ‖alphaB pA 0‖) ^ 2 + (pamSpacing 2 * ‖alphaB pA 3‖) ^ 2 -
          2 * pamSpacing 2 ^ 2 * (‖alphaB pA 0‖ * ‖alphaB pA 3‖) *
            Real.cos (Real.pi / 4)) := by
  simpa using jointConstellationDistB_two_first_last_opposite (N := 4) (by decide) pA

/-- At $N = 2$ and $M_B = 2$, the two rays have orthogonal phase angles $0$ and $\pi / 2$, so
the inter-ray Euclidean distance between $(0, k_1)$ and $(1, k_2)$ equals
$\sqrt{(d_2|\alpha_B(0)|)^2 + (d_2|\alpha_B(1)|)^2}$ for all $k_1, k_2 \in \mathrm{Fin}\,2$. -/
theorem jointConstellationDistB_two_orthogonal (pA : Fin 2 → ℝ) (k₁ k₂ : Fin 2) :
    jointConstellationDistB (N := 2) (M_B := 2) pA 0 k₁ 1 k₂ =
      Real.sqrt ((pamSpacing 2 * ‖alphaB pA 0‖) ^ 2 + (pamSpacing 2 * ‖alphaB pA 1‖) ^ 2) := by
  rw [jointConstellationDistB_eq_sqrt, phaseRotationAngle_zero, phaseRotationAngle_two_one,
    zero_sub, Real.cos_neg, Real.cos_pi_div_two, mul_zero, sub_zero]
  congr 1
  linear_combination ‖alphaB pA 0‖ ^ 2 * pamPoint_two_sq k₁ +
    ‖alphaB pA 1‖ ^ 2 * pamPoint_two_sq k₂

/-- Under $p_A(0) \le 1$ and $p_A(1) \le 1$, the orthogonal-ray $2$-PAM Euclidean distance at
$N = 2$ simplifies to $\sqrt{(1 - p_A(0)) + (1 - p_A(1))}$. -/
theorem jointConstellationDistB_two_orthogonal_eq_sqrt_sub {pA : Fin 2 → ℝ}
    (k₁ k₂ : Fin 2) (hp₀ : pA 0 ≤ 1) (hp₁ : pA 1 ≤ 1) :
    jointConstellationDistB (N := 2) (M_B := 2) pA 0 k₁ 1 k₂ =
      Real.sqrt ((1 - pA 0) + (1 - pA 1)) := by
  rw [jointConstellationDistB_two_orthogonal, pamSpacing_two, one_mul, one_mul,
    norm_sq_alphaB hp₀, norm_sq_alphaB hp₁]

/-! ### Global Constellation Minimum Distance and Optimality of $N = 2$ -/

/-- For $N \ge 2$ and $M_B \ge 2$, the off-diagonal set of ordered distinct index pairs in
$(\mathrm{Fin}\,N \times \mathrm{Fin}\,M_B)^2$ is nonempty. -/
theorem offDiag_jointConstellation_nonempty {N M_B : ℕ} (hN : 2 ≤ N) (hMB : 2 ≤ M_B) :
    ((Finset.univ : Finset (Fin N × Fin M_B)).offDiag).Nonempty := by
  refine ⟨((⟨0, lt_of_lt_of_le (by decide) hN⟩, ⟨0, lt_of_lt_of_le (by decide) hMB⟩),
    (⟨1, lt_of_lt_of_le (by decide) hN⟩, ⟨1, lt_of_lt_of_le (by decide) hMB⟩)), ?_⟩
  simp [Finset.mem_offDiag]

/-- The global minimum pairwise Euclidean distance $d_{B, \min} = \min_{(l_1, k_1) \ne (l_2,
k_2)} |\mathcal{S}_B^R(l_1, k_1) - \mathcal{S}_B^R(l_2, k_2)|$ across all distinct index pairs
of $\mathcal{S}_B^R$. -/
def minDistB {N M_B : ℕ} (hN : 2 ≤ N) (hMB : 2 ≤ M_B) (pA : Fin N → ℝ) : ℝ :=
  ((Finset.univ : Finset (Fin N × Fin M_B)).offDiag).inf'
    (offDiag_jointConstellation_nonempty hN hMB)
    (fun pq ↦ jointConstellationDistB pA pq.1.1 pq.1.2 pq.2.1 pq.2.2)

/-- Unfolding formula for `minDistB`. -/
theorem minDistB_def {N M_B : ℕ} (hN : 2 ≤ N) (hMB : 2 ≤ M_B) (pA : Fin N → ℝ) :
    minDistB hN hMB pA =
      ((Finset.univ : Finset (Fin N × Fin M_B)).offDiag).inf'
        (offDiag_jointConstellation_nonempty hN hMB)
        (fun pq ↦ jointConstellationDistB pA pq.1.1 pq.1.2 pq.2.1 pq.2.2) := (rfl)

/-- For any two distinct index pairs $p \ne q$ in $\mathrm{Fin}\,N \times \mathrm{Fin}\,M_B$,
`minDistB hN hMB pA` is bounded above by the pairwise Euclidean distance between $p$ and $q$. -/
theorem minDistB_le_of_ne {N M_B : ℕ} (hN : 2 ≤ N) (hMB : 2 ≤ M_B) (pA : Fin N → ℝ)
    {p q : Fin N × Fin M_B} (hpq : p ≠ q) :
    minDistB hN hMB pA ≤ jointConstellationDistB pA p.1 p.2 q.1 q.2 := by
  have hmem : (p, q) ∈ (Finset.univ : Finset (Fin N × Fin M_B)).offDiag :=
    Finset.mem_offDiag.mpr ⟨Finset.mem_univ p, Finset.mem_univ q, hpq⟩
  rw [minDistB_def]
  exact Finset.inf'_le _ hmem

/-- Greatest-lower-bound characterization of `minDistB` over all distinct constellation index
pairs $p \ne q$. -/
theorem le_minDistB_iff {N M_B : ℕ} (hN : 2 ≤ N) (hMB : 2 ≤ M_B) (pA : Fin N → ℝ) {c : ℝ} :
    c ≤ minDistB hN hMB pA ↔
      ∀ p q : Fin N × Fin M_B, p ≠ q → c ≤ jointConstellationDistB pA p.1 p.2 q.1 q.2 := by
  rw [minDistB_def, Finset.le_inf'_iff]
  refine ⟨fun h p q hpq ↦ h (p, q) (Finset.mem_offDiag.mpr ⟨Finset.mem_univ p, Finset.mem_univ q,
    hpq⟩), fun h pq hpq ↦ h pq.1 pq.2 (Finset.mem_offDiag.mp hpq).2.2⟩

/-- Existence of a pair of distinct index pairs $p \ne q$ in $\mathrm{Fin}\,N \times
\mathrm{Fin}\,M_B$ attaining the global minimum distance `minDistB`. -/
theorem exists_ne_jointConstellationDistB_eq_minDistB {N M_B : ℕ}
    (hN : 2 ≤ N) (hMB : 2 ≤ M_B) (pA : Fin N → ℝ) :
    ∃ p q : Fin N × Fin M_B,
      p ≠ q ∧ jointConstellationDistB pA p.1 p.2 q.1 q.2 = minDistB hN hMB pA := by
  rw [minDistB_def]
  obtain ⟨⟨p, q⟩, hpq, heq⟩ :=
    Finset.exists_mem_eq_inf' (offDiag_jointConstellation_nonempty hN hMB)
      (fun pq : (Fin N × Fin M_B) × (Fin N × Fin M_B) ↦
        jointConstellationDistB pA pq.1.1 pq.1.2 pq.2.1 pq.2.2)
  exact ⟨p, q, (Finset.mem_offDiag.mp hpq).2.2, heq.symm⟩

/-- The global minimum Euclidean distance `minDistB` is nonnegative. -/
theorem minDistB_nonneg {N M_B : ℕ} (hN : 2 ≤ N) (hMB : 2 ≤ M_B) (pA : Fin N → ℝ) :
    0 ≤ minDistB hN hMB pA :=
  (le_minDistB_iff hN hMB pA).mpr fun _ _ _ ↦ jointConstellationDistB_nonneg _ _ _ _ _

/-- For $N \ge 2$, the phase angle $\pi / N$ lies in $(0, \pi / 2] \subseteq [0, \pi]$. -/
theorem pi_div_mem_Icc {N : ℕ} (hN : 2 ≤ N) : Real.pi / (N : ℝ) ∈ Set.Icc 0 Real.pi := by
  have hN' : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
  have hpi : 0 < Real.pi := Real.pi_pos
  have hle : Real.pi / (N : ℝ) ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left hpi.le (by norm_num) hN'
  exact ⟨by positivity, by linarith⟩

/-- For $N \ge 2$, the double phase angle $2\pi / N$ lies in $(0, \pi] \subseteq [0, \pi]$. -/
theorem two_pi_div_mem_Icc {N : ℕ} (hN : 2 ≤ N) : 2 * Real.pi / (N : ℝ) ∈ Set.Icc 0 Real.pi := by
  have hN' : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
  have hpi : 0 < Real.pi := Real.pi_pos
  have hle : 2 * Real.pi / (N : ℝ) ≤ 2 * Real.pi / 2 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) hN'
  exact ⟨by positivity, by linarith⟩

/-- Because $\pi / N \in (0, \pi]$ is strictly decreasing in $N$ and $\cos$ is strictly
decreasing on $[0, \pi]$, $\cos(\pi / N)$ is strictly increasing in $N$ for $N \ge 2$. -/
theorem strictMonoOn_cos_pi_div {N₁ N₂ : ℕ} (hN₁ : 2 ≤ N₁) (hlt : N₁ < N₂) :
    Real.cos (Real.pi / (N₁ : ℝ)) < Real.cos (Real.pi / (N₂ : ℝ)) := by
  have hN₂ : 2 ≤ N₂ := le_of_lt (lt_of_le_of_lt hN₁ hlt)
  have hN₁' : (0 : ℝ) < (N₁ : ℝ) := by linarith [Nat.ofNat_le_cast (α := ℝ).mpr hN₁]
  exact Real.strictAntiOn_cos (pi_div_mem_Icc hN₂) (pi_div_mem_Icc hN₁)
    (div_lt_div_of_pos_left Real.pi_pos hN₁' (Nat.cast_lt.mpr hlt))

/-- Likewise, $\cos(2\pi / N)$ is strictly increasing in $N$ for $N \ge 2$. -/
theorem strictMonoOn_cos_two_pi_div {N₁ N₂ : ℕ} (hN₁ : 2 ≤ N₁) (hlt : N₁ < N₂) :
    Real.cos (2 * Real.pi / (N₁ : ℝ)) < Real.cos (2 * Real.pi / (N₂ : ℝ)) := by
  have hN₂ : 2 ≤ N₂ := le_of_lt (lt_of_le_of_lt hN₁ hlt)
  have hN₁' : (0 : ℝ) < (N₁ : ℝ) := by linarith [Nat.ofNat_le_cast (α := ℝ).mpr hN₁]
  have hpi : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
  exact Real.strictAntiOn_cos (two_pi_div_mem_Icc hN₂) (two_pi_div_mem_Icc hN₁)
    (div_lt_div_of_pos_left hpi hN₁' (Nat.cast_lt.mpr hlt))

private lemma abs_cos_mul_pi_div_le {N d : ℕ} (hN : 2 ≤ N) (hd1 : 1 ≤ d) (hd2 : d ≤ N - 1) :
    |Real.cos ((d : ℝ) * Real.pi / (N : ℝ))| ≤ Real.cos (Real.pi / (N : ℝ)) := by
  have hN' : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  have hd1' : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd1
  have hd2' : (d : ℝ) ≤ (N : ℝ) - 1 := by
    have hle := (Nat.cast_le (α := ℝ)).mpr hd2
    rwa [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at hle
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlo : Real.pi / (N : ℝ) ≤ (d : ℝ) * Real.pi / (N : ℝ) := by
    rw [show Real.pi / (N : ℝ) = 1 * Real.pi / (N : ℝ) by ring]
    exact div_le_div_of_nonneg_right (by nlinarith) hN0.le
  have hhi : (d : ℝ) * Real.pi / (N : ℝ) ≤ Real.pi - Real.pi / (N : ℝ) := by
    have hsub : Real.pi - Real.pi / (N : ℝ) = ((N : ℝ) - 1) * Real.pi / (N : ℝ) := by
      field_simp [hN0.ne']
    rw [hsub]
    exact div_le_div_of_nonneg_right (by nlinarith) hN0.le
  have hmem1 : Real.pi / (N : ℝ) ∈ Set.Icc 0 Real.pi := pi_div_mem_Icc hN
  have hmemd : (d : ℝ) * Real.pi / (N : ℝ) ∈ Set.Icc 0 Real.pi :=
    ⟨le_trans hmem1.1 hlo, le_trans hhi (by linarith [hmem1.1])⟩
  have hmem_sub : Real.pi - Real.pi / (N : ℝ) ∈ Set.Icc 0 Real.pi :=
    ⟨by linarith [hmem1.2], by linarith [hmem1.1]⟩
  refine abs_le.mpr ⟨?_, Real.strictAntiOn_cos.antitoneOn hmem1 hmemd hlo⟩
  have hanti := Real.strictAntiOn_cos.antitoneOn hmemd hmem_sub hhi
  rwa [Real.cos_pi_sub] at hanti

/-- For $N \ge 2$ and any two distinct power levels $l_1 \ne l_2$ in $\mathrm{Fin}\,N$, the
magnitude of the cosine of their phase angle difference satisfies $|\cos(\theta_{l_1} -
\theta_{l_2})| \le \cos(\pi / N)$. -/
theorem abs_cos_phaseRotationAngle_sub_le {N : ℕ} (hN : 2 ≤ N) {l₁ l₂ : Fin N} (hne : l₁ ≠ l₂) :
    |Real.cos (phaseRotationAngle N l₁ - phaseRotationAngle N l₂)| ≤
      Real.cos (Real.pi / (N : ℝ)) := by
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hsub : phaseRotationAngle N l₂ - phaseRotationAngle N l₁ =
        ((l₂.val - l₁.val : ℕ) : ℝ) * Real.pi / (N : ℝ) := by
      simp only [phaseRotationAngle_apply, Nat.cast_sub hlt.le]; ring
    rw [← Real.cos_neg, neg_sub, hsub]
    exact abs_cos_mul_pi_div_le hN (by omega) (by omega)
  · have hsub : phaseRotationAngle N l₁ - phaseRotationAngle N l₂ =
        ((l₁.val - l₂.val : ℕ) : ℝ) * Real.pi / (N : ℝ) := by
      simp only [phaseRotationAngle_apply, Nat.cast_sub hgt.le]; ring
    rw [hsub]
    exact abs_cos_mul_pi_div_le hN (by omega) (by omega)

/-- Closed-form global minimum Euclidean distance of the $N$-level $2$-PAM joint constellation
$\mathcal{S}_B^R$ under equal near-user power allocation $p_A(l) = p \le 1$: for every
$N \ge 2$, $d_{B, \min} = \sqrt{2 - 2\cos(\pi / N)}\sqrt{1 - p}$. -/
theorem minDistB_two_const {N : ℕ} (hN : 2 ≤ N) {p : ℝ} (hp : p ≤ 1) :
    minDistB (M_B := 2) hN (by decide) (fun _ : Fin N ↦ p) =
      Real.sqrt (2 - 2 * Real.cos (Real.pi / (N : ℝ))) * Real.sqrt (1 - p) := by
  set pA : Fin N → ℝ := fun _ ↦ p
  have hsub : 0 ≤ 1 - p := sub_nonneg.mpr hp
  have hr : 0 ≤ Real.sqrt (1 - p) := Real.sqrt_nonneg _
  have h2cos : 0 ≤ 2 - 2 * Real.cos (Real.pi / (N : ℝ)) := by
    linarith [Real.cos_le_one (Real.pi / (N : ℝ))]
  apply le_antisymm
  · let l₀ : Fin N := ⟨0, by omega⟩
    let l₁ : Fin N := ⟨1, by omega⟩
    have hne : (l₀, (0 : Fin 2)) ≠ (l₁, (0 : Fin 2)) := by simp [l₀, l₁]
    calc
      minDistB (M_B := 2) hN (by decide) pA
        ≤ jointConstellationDistB pA l₀ 0 l₁ 0 := minDistB_le_of_ne hN (by decide) pA hne
      _ = Real.sqrt (2 - 2 * Real.cos (Real.pi / (N : ℝ))) * Real.sqrt (1 - p) := by
          rw [jointConstellationDistB_two_same_symbol, pamSpacing_two, one_mul, one_mul, one_pow,
            norm_sq_alphaB hp, norm_sq_alphaB hp, norm_alphaB, norm_alphaB,
            Real.mul_self_sqrt hsub]
          have hangle : phaseRotationAngle N l₀ - phaseRotationAngle N l₁ =
              -(Real.pi / (N : ℝ)) := by
            simp only [phaseRotationAngle_apply, l₀, l₁, Nat.cast_zero, zero_mul, zero_div,
              Nat.cast_one, one_mul, zero_sub]
          rw [hangle, Real.cos_neg,
            show 1 - p + (1 - p) - 2 * 1 * (1 - p) * Real.cos (Real.pi / (N : ℝ)) =
              (2 - 2 * Real.cos (Real.pi / (N : ℝ))) * (1 - p) by ring,
            Real.sqrt_mul h2cos]
  · rw [le_minDistB_iff]
    rintro ⟨l₁, k₁⟩ ⟨l₂, k₂⟩ hpq
    by_cases hl : l₁ = l₂
    · subst hl
      have hk : k₁ ≠ k₂ := fun h ↦ hpq (congrArg (Prod.mk l₁) h)
      have hadj : |(k₁.val : ℝ) - (k₂.val : ℝ)| = 1 := by
        fin_cases k₁ <;> fin_cases k₂ <;> first | contradiction | norm_num
      rw [jointConstellationDistB_same_level pA l₁ k₁ k₂ (by decide), hadj, mul_one,
        pamSpacing_two, mul_one, norm_alphaB]
      have hle2 : Real.sqrt (2 - 2 * Real.cos (Real.pi / (N : ℝ))) ≤ 2 := by
        calc
          Real.sqrt (2 - 2 * Real.cos (Real.pi / (N : ℝ)))
            ≤ Real.sqrt (2 ^ 2) :=
              Real.sqrt_le_sqrt (by linarith [Real.neg_one_le_cos (Real.pi / (N : ℝ))])
          _ = 2 := Real.sqrt_sq (by norm_num)
      exact mul_le_mul_of_nonneg_right hle2 hr
    · rw [jointConstellationDistB_eq_sqrt, norm_alphaB, norm_alphaB, ← Real.sqrt_mul h2cos]
      apply Real.sqrt_le_sqrt
      have hk₁ : pamPoint 2 k₁ ^ 2 = 1 := by rw [pamPoint_two_sq, pamSpacing_two, one_pow]
      have hk₂ : pamPoint 2 k₂ ^ 2 = 1 := by rw [pamPoint_two_sq, pamSpacing_two, one_pow]
      have hks : |pamPoint 2 k₁ * pamPoint 2 k₂| = 1 := by
        rw [abs_mul]; fin_cases k₁ <;> fin_cases k₂ <;> simp
      have hcos_le :
          (pamPoint 2 k₁ * pamPoint 2 k₂) *
              Real.cos (phaseRotationAngle N l₁ - phaseRotationAngle N l₂) ≤
            Real.cos (Real.pi / (N : ℝ)) := by
        calc
          (pamPoint 2 k₁ * pamPoint 2 k₂) *
              Real.cos (phaseRotationAngle N l₁ - phaseRotationAngle N l₂)
            ≤ |(pamPoint 2 k₁ * pamPoint 2 k₂) *
                Real.cos (phaseRotationAngle N l₁ - phaseRotationAngle N l₂)| := le_abs_self _
          _ = |Real.cos (phaseRotationAngle N l₁ - phaseRotationAngle N l₂)| := by
              rw [abs_mul, hks, one_mul]
          _ ≤ Real.cos (Real.pi / (N : ℝ)) := abs_cos_phaseRotationAngle_sub_le hN hl
      have hsq : Real.sqrt (1 - p) ^ 2 = 1 - p := Real.sq_sqrt hsub
      have hexp :
          (pamPoint 2 k₁ * Real.sqrt (1 - p)) ^ 2 + (pamPoint 2 k₂ * Real.sqrt (1 - p)) ^ 2 -
              2 * (pamPoint 2 k₁ * Real.sqrt (1 - p)) * (pamPoint 2 k₂ * Real.sqrt (1 - p)) *
                Real.cos (phaseRotationAngle N l₁ - phaseRotationAngle N l₂) =
            (2 - 2 * ((pamPoint 2 k₁ * pamPoint 2 k₂) *
              Real.cos (phaseRotationAngle N l₁ - phaseRotationAngle N l₂))) * (1 - p) := by
        linear_combination
          (1 - p) * hk₁ + (1 - p) * hk₂ +
            (pamPoint 2 k₁ ^ 2 + pamPoint 2 k₂ ^ 2 - 2 * (pamPoint 2 k₁ * pamPoint 2 k₂) *
              Real.cos (phaseRotationAngle N l₁ - phaseRotationAngle N l₂)) * hsq
      rw [hexp]
      exact mul_le_mul_of_nonneg_right (by linarith) hsub

/-- Strict antitonicity of the global minimum constellation distance `minDistB` in the number
of power levels $N \ge 2$ for $2$-PAM far-user modulation under equal near-user power $p < 1$. -/
theorem minDistB_two_const_lt_of_lt {N₁ N₂ : ℕ} {p : ℝ}
    (hN₁ : 2 ≤ N₁) (hlt : N₁ < N₂) (hp : p < 1) :
    minDistB (M_B := 2) (by omega) (by decide) (fun _ : Fin N₂ ↦ p) <
      minDistB (M_B := 2) hN₁ (by decide) (fun _ : Fin N₁ ↦ p) := by
  rw [minDistB_two_const (by omega) hp.le, minDistB_two_const hN₁ hp.le]
  have hcos := strictMonoOn_cos_pi_div hN₁ hlt
  have h2cos : 0 ≤ 2 - 2 * Real.cos (Real.pi / (N₂ : ℝ)) := by
    linarith [Real.cos_le_one (Real.pi / (N₂ : ℝ))]
  have hr : 0 < Real.sqrt (1 - p) := Real.sqrt_pos.mpr (sub_pos.mpr hp)
  exact mul_lt_mul_of_pos_right (Real.sqrt_lt_sqrt h2cos (by linarith)) hr

/-- Strict optimality of $N = 2$ for the global constellation minimum distance `minDistB`: for
every $N > 2$ and equal near-user power $p < 1$, the $N$-level global minimum distance is
strictly smaller than at $N = 2$. -/
theorem minDistB_two_const_lt_two {N : ℕ} {p : ℝ} (hN : 2 < N) (hp : p < 1) :
    minDistB (M_B := 2) (by omega) (by decide) (fun _ : Fin N ↦ p) <
      minDistB (N := 2) (M_B := 2) (by decide) (by decide) (fun _ : Fin 2 ↦ p) :=
  minDistB_two_const_lt_of_lt le_rfl hN hp

/-- For every $N \ge 2$ and equal near-user power $p \le 1$, the $N$-level global minimum
distance `minDistB` is bounded above by the $N = 2$ global minimum distance. -/
theorem minDistB_two_const_le_two {N : ℕ} {p : ℝ} (hN : 2 ≤ N) (hp : p ≤ 1) :
    minDistB (M_B := 2) hN (by decide) (fun _ : Fin N ↦ p) ≤
      minDistB (N := 2) (M_B := 2) (by decide) (by decide) (fun _ : Fin 2 ↦ p) := by
  rw [minDistB_two_const hN hp, minDistB_two_const (by decide) hp, Nat.cast_ofNat,
    Real.cos_pi_div_two, mul_zero, sub_zero]
  have hr : 0 ≤ Real.sqrt (1 - p) := Real.sqrt_nonneg _
  have hN' : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpos : 0 ≤ Real.pi / (N : ℝ) := by positivity
  have hcos : 0 ≤ Real.cos (Real.pi / (N : ℝ)) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, div_le_div_of_nonneg_left hpi.le (by norm_num) hN'⟩
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) hr

/-- Uniqueness of the maximizer $N = 2$ for the global constellation minimum distance
`minDistB` among all $N \ge 2$ when $p < 1$. -/
theorem minDistB_two_const_eq_two_iff {N : ℕ} {p : ℝ} (hN : 2 ≤ N) (hp : p < 1) :
    minDistB (M_B := 2) hN (by decide) (fun _ : Fin N ↦ p) =
      minDistB (N := 2) (M_B := 2) (by decide) (by decide) (fun _ : Fin 2 ↦ p) ↔ N = 2 := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by subst h; rfl⟩
  rcases eq_or_lt_of_le hN with rfl | hlt
  · rfl
  · exact False.elim ((ne_of_lt (minDistB_two_const_lt_two hlt hp)) heq)

/-- Adjacent-ray Euclidean distance function $\sqrt{(d_B r_1)^2 + (d_B r_2)^2 - 2 d_B^2 r_1 r_2
\cos(\pi / N)}$ for half-distance $d_B$, far-user amplitude moduli $r_1, r_2$, and $N$ power
levels. -/
def adjacentRayDistB (dB r₁ r₂ : ℝ) (N : ℕ) : ℝ :=
  Real.sqrt
    ((dB * r₁) ^ 2 + (dB * r₂) ^ 2 - 2 * dB ^ 2 * (r₁ * r₂) * Real.cos (Real.pi / (N : ℝ)))

/-- Unfolding formula for `adjacentRayDistB`. -/
@[grind =] theorem adjacentRayDistB_def (dB r₁ r₂ : ℝ) (N : ℕ) : adjacentRayDistB dB r₁ r₂ N =
      Real.sqrt
        ((dB * r₁) ^ 2 + (dB * r₂) ^ 2 - 2 * dB ^ 2 * (r₁ * r₂) * Real.cos (Real.pi / (N : ℝ))) :=
  (rfl)

/-- Same-sign Euclidean distance between ray $0$ and ray $1$ expressed via `adjacentRayDistB`. -/
theorem jointConstellationDistB_two_zero_one_eq_adjacentRayDistB {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (pA : Fin N → ℝ) (k : Fin 2) :
    jointConstellationDistB (M_B := 2) pA 0 k 1 k =
      adjacentRayDistB (pamSpacing 2) ‖alphaB pA 0‖ ‖alphaB pA 1‖ N :=
  jointConstellationDistB_two_zero_one_same_symbol hN pA k

/-- Opposite-sign Euclidean distance between ray $0$ and ray $N - 1$ expressed via
`adjacentRayDistB`. -/
theorem jointConstellationDistB_two_first_last_eq_adjacentRayDistB {N : ℕ} (hN : 2 ≤ N)
    (pA : Fin N → ℝ) :
    jointConstellationDistB (M_B := 2) pA ⟨0, by omega⟩ 0 ⟨N - 1, by omega⟩ 1 =
      adjacentRayDistB (pamSpacing 2)
        ‖alphaB pA ⟨0, by omega⟩‖ ‖alphaB pA ⟨N - 1, by omega⟩‖ N :=
  jointConstellationDistB_two_first_last_opposite hN pA

/-- At $N = 2$, `adjacentRayDistB` reduces to the orthogonal-ray distance
$\sqrt{(d_B r_1)^2 + (d_B r_2)^2}$. -/
@[simp] theorem adjacentRayDistB_two (dB r₁ r₂ : ℝ) :
    adjacentRayDistB dB r₁ r₂ 2 = Real.sqrt ((dB * r₁) ^ 2 + (dB * r₂) ^ 2) := by
  rw [adjacentRayDistB_def, Nat.cast_ofNat, Real.cos_pi_div_two, mul_zero, sub_zero]

/-- For positive half-distance $d_B > 0$ and positive amplitudes $r_1, r_2 > 0$, the
adjacent-ray Euclidean distance `adjacentRayDistB dB r₁ r₂ N` is strictly decreasing in
$N \ge 2$. -/
theorem adjacentRayDistB_lt_of_lt {dB r₁ r₂ : ℝ} {N₁ N₂ : ℕ}
    (hdB : 0 < dB) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hN₁ : 2 ≤ N₁) (hlt : N₁ < N₂) :
    adjacentRayDistB dB r₁ r₂ N₂ < adjacentRayDistB dB r₁ r₂ N₁ := by
  rw [adjacentRayDistB_def, adjacentRayDistB_def]
  have hcos := strictMonoOn_cos_pi_div hN₁ hlt
  have hcos_le := Real.cos_le_one (Real.pi / (N₂ : ℝ))
  have hcoef : 0 < 2 * dB ^ 2 * (r₁ * r₂) := by positivity
  have hsq : 0 ≤ (dB * r₁ - dB * r₂) ^ 2 := sq_nonneg _
  exact Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)

/-- For $d_B > 0$, $r_1, r_2 > 0$, and any $N > 2$, the adjacent-ray Euclidean distance at $N$
power levels is strictly smaller than at $N = 2$. -/
theorem adjacentRayDistB_lt_two {dB r₁ r₂ : ℝ} {N : ℕ}
    (hdB : 0 < dB) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hN : 2 < N) :
    adjacentRayDistB dB r₁ r₂ N < adjacentRayDistB dB r₁ r₂ 2 :=
  adjacentRayDistB_lt_of_lt hdB hr₁ hr₂ le_rfl hN

/-- For $d_B > 0$, $r_1, r_2 > 0$, and $N \ge 2$, `adjacentRayDistB dB r₁ r₂ N ≤
adjacentRayDistB dB r₁ r₂ 2`. -/
theorem adjacentRayDistB_le_two {dB r₁ r₂ : ℝ} {N : ℕ}
    (hdB : 0 < dB) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hN : 2 ≤ N) :
    adjacentRayDistB dB r₁ r₂ N ≤ adjacentRayDistB dB r₁ r₂ 2 := by
  rcases eq_or_lt_of_le hN with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (adjacentRayDistB_lt_two hdB hr₁ hr₂ hlt)

/-- For $d_B > 0$, $r_1, r_2 > 0$, and $N \ge 2$, `adjacentRayDistB dB r₁ r₂ N` attains the
upper bound `adjacentRayDistB dB r₁ r₂ 2` if and only if $N = 2$. -/
theorem adjacentRayDistB_eq_two_iff {dB r₁ r₂ : ℝ} {N : ℕ}
    (hdB : 0 < dB) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hN : 2 ≤ N) :
    adjacentRayDistB dB r₁ r₂ N = adjacentRayDistB dB r₁ r₂ 2 ↔ N = 2 := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by subst h; rfl⟩
  rcases eq_or_lt_of_le hN with rfl | hlt
  · rfl
  · exact False.elim ((ne_of_lt (adjacentRayDistB_lt_two hdB hr₁ hr₂ hlt)) heq)

/-- Minimum Euclidean distance from the reference point $(l = 0, k_B = 0)$ to the candidate
points $(0, 1)$, $(1, 0)$, $(2, 1)$, and $(3, 1)$ in the four-level $2$-PAM joint
constellation. -/
def minDistBFirstFour (pA : Fin 4 → ℝ) : ℝ :=
  min (min (jointConstellationDistB (N := 4) (M_B := 2) pA 0 0 0 1)
      (jointConstellationDistB (N := 4) (M_B := 2) pA 0 0 1 0))
    (min (jointConstellationDistB (N := 4) (M_B := 2) pA 0 0 2 1)
      (jointConstellationDistB (N := 4) (M_B := 2) pA 0 0 3 1))

/-- Unfolding formula for `minDistBFirstFour`. -/
@[grind =] theorem minDistBFirstFour_def (pA : Fin 4 → ℝ) : minDistBFirstFour pA =
      min (min (jointConstellationDistB (N := 4) (M_B := 2) pA 0 0 0 1)
          (jointConstellationDistB (N := 4) (M_B := 2) pA 0 0 1 0))
        (min (jointConstellationDistB (N := 4) (M_B := 2) pA 0 0 2 1)
          (jointConstellationDistB (N := 4) (M_B := 2) pA 0 0 3 1)) := (rfl)

/-- For equal near-user power allocation $p_A(l) = p \le 1$ at $N = 4$ with $2$-PAM, the
reference-point minimum Euclidean distance `minDistBFirstFour` equals
$\sqrt{2 - \sqrt{2}}\sqrt{1 - p}$. -/
theorem minDistBFirstFour_const {p : ℝ} (hp : p ≤ 1) :
    minDistBFirstFour (fun _ ↦ p) = Real.sqrt (2 - Real.sqrt 2) * Real.sqrt (1 - p) := by
  have hsub : 0 ≤ 1 - p := sub_nonneg.mpr hp
  have hr : 0 ≤ Real.sqrt (1 - p) := Real.sqrt_nonneg _
  have hsq (l : Fin 4) : ‖alphaB (fun _ : Fin 4 ↦ p) l‖ ^ 2 = 1 - p := norm_sq_alphaB hp
  have hle2 : Real.sqrt 2 ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
  have h2 : 0 ≤ 2 - Real.sqrt 2 := by linarith
  have hd12 : jointConstellationDistB (N := 4) (M_B := 2) (fun _ ↦ p) 0 0 0 1 =
      2 * Real.sqrt (1 - p) := by
    rw [jointConstellationDistB_two_same_level, pamSpacing_two, mul_one, norm_alphaB]
  have hd13 : jointConstellationDistB (N := 4) (M_B := 2) (fun _ ↦ p) 0 0 1 0 =
      Real.sqrt (2 - Real.sqrt 2) * Real.sqrt (1 - p) := by
    rw [jointConstellationDistB_two_zero_one_same_symbol (by decide) _ 0, pamSpacing_two,
      one_mul, one_mul, one_pow, hsq 0, hsq 1, norm_alphaB, norm_alphaB, Nat.cast_ofNat,
      Real.cos_pi_div_four, Real.mul_self_sqrt hsub,
      show 1 - p + (1 - p) - 2 * 1 * (1 - p) * (Real.sqrt 2 / 2) = (2 - Real.sqrt 2) * (1 - p)
        by ring, Real.sqrt_mul h2]
  have hd16 : jointConstellationDistB (N := 4) (M_B := 2) (fun _ ↦ p) 0 0 2 1 =
      Real.sqrt 2 * Real.sqrt (1 - p) := by
    rw [jointConstellationDistB_four_zero_two _ 0 1, pamSpacing_two, one_mul, one_mul,
      hsq 0, hsq 2, show 1 - p + (1 - p) = 2 * (1 - p) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hd18 : jointConstellationDistB (N := 4) (M_B := 2) (fun _ ↦ p) 0 0 3 1 =
      Real.sqrt (2 - Real.sqrt 2) * Real.sqrt (1 - p) := by
    rw [jointConstellationDistB_four_zero_three_opposite, pamSpacing_two,
      one_mul, one_mul, one_pow, hsq 0, hsq 3, norm_alphaB, norm_alphaB,
      Real.cos_pi_div_four, Real.mul_self_sqrt hsub,
      show 1 - p + (1 - p) - 2 * 1 * (1 - p) * (Real.sqrt 2 / 2) = (2 - Real.sqrt 2) * (1 - p)
        by ring, Real.sqrt_mul h2]
  rw [minDistBFirstFour_def, hd12, hd13, hd16, hd18]
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hle1 : Real.sqrt (2 - Real.sqrt 2) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by linarith)
  rw [min_eq_right (mul_le_mul_of_nonneg_right (le_trans hle1 hle2) hr),
    min_eq_right (mul_le_mul_of_nonneg_right hle1 hr), min_self]

/-- Rotational-symmetry reduction at $N = 4$: for equal near-user power $p \le 1$ and $2$-PAM,
the global minimum distance `minDistB` across all $8 \times 7 = 56$ ordered distinct pairs
coincides with the single-point minimum `minDistBFirstFour`. -/
theorem minDistB_four_two_const_eq_minDistBFirstFour {p : ℝ} (hp : p ≤ 1) :
    minDistB (N := 4) (M_B := 2) (by decide) (by decide) (fun _ : Fin 4 ↦ p) =
      minDistBFirstFour (fun _ ↦ p) := by
  rw [minDistB_two_const (by decide) hp, minDistBFirstFour_const hp, Nat.cast_ofNat,
    Real.cos_pi_div_four]
  congr 2; ring

/-! ### Equal-Amplitude Power Allocation at $N = 2$ -/

/-- Minimum Euclidean distance $2 d_A |\alpha_A(l)|$ between adjacent points of the near-user
constellation $\alpha_A(l)\mathcal{S}_A$ at power level $l \in \mathrm{Fin}\,N$, expressed via
`pamSpacing M_A`. -/
def minDistALevel {N : ℕ} (M_A : ℕ) (pA : Fin N → ℝ) (l : Fin N) : ℝ :=
  2 * pamSpacing M_A * ‖alphaA pA l‖

/-- Unfolding formula for `minDistALevel`. -/
@[grind =] theorem minDistALevel_def {N : ℕ} (M_A : ℕ) (pA : Fin N → ℝ) (l : Fin N) :
    minDistALevel M_A pA l = 2 * pamSpacing M_A * ‖alphaA pA l‖ := (rfl)

/-- Explicit square-root formula $2 d_A \sqrt{p_A(l)}$ for the near-user minimum Euclidean
distance at power level $l$. -/
theorem minDistALevel_eq_sqrt {N : ℕ} (M_A : ℕ) (pA : Fin N → ℝ) (l : Fin N) :
    minDistALevel M_A pA l = 2 * pamSpacing M_A * Real.sqrt (pA l) := by
  rw [minDistALevel_def, norm_alphaA]

/-- The Euclidean distance between two near-user symbols `pamPoint M_A k₁` and `pamPoint M_A k₂`
at power level $l$ is $|k_1 - k_2| \cdot d_{A, \min}(l)$. -/
theorem norm_alphaA_mul_pamPoint_sub {N M_A : ℕ} (pA : Fin N → ℝ) (l : Fin N)
    (k₁ k₂ : Fin M_A) (hMA : 2 ≤ M_A) :
    ‖alphaA pA l * (pamPoint M_A k₁ : ℂ) - alphaA pA l * (pamPoint M_A k₂ : ℂ)‖ =
      |(k₁.val : ℝ) - (k₂.val : ℝ)| * minDistALevel M_A pA l := by
  have hsub : alphaA pA l * (pamPoint M_A k₁ : ℂ) - alphaA pA l * (pamPoint M_A k₂ : ℂ) =
      alphaA pA l * ((pamPoint M_A k₁ - pamPoint M_A k₂ : ℝ) : ℂ) := by push_cast; ring
  have hd : 0 ≤ pamSpacing M_A := le_of_lt (pamSpacing_pos hMA)
  rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, pamPoint_sub, abs_mul, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hd, minDistALevel_def]
  ring

/-- For any two distinct near-user symbols $k_1 \ne k_2$ ($M_A \ge 2$), their Euclidean
distance at level $l$ is bounded below by `minDistALevel M_A pA l`. -/
theorem minDistALevel_le_norm_sub_of_ne {N M_A : ℕ} (pA : Fin N → ℝ) (l : Fin N)
    {k₁ k₂ : Fin M_A} (hMA : 2 ≤ M_A) (hne : k₁ ≠ k₂) :
    minDistALevel M_A pA l ≤
      ‖alphaA pA l * (pamPoint M_A k₁ : ℂ) - alphaA pA l * (pamPoint M_A k₂ : ℂ)‖ := by
  rw [norm_alphaA_mul_pamPoint_sub pA l k₁ k₂ hMA]
  have h1 : (1 : ℝ) ≤ |(k₁.val : ℝ) - (k₂.val : ℝ)| := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hle : (k₁.val : ℝ) + 1 ≤ (k₂.val : ℝ) := by exact_mod_cast hlt
      rw [abs_of_neg (by linarith)]; linarith
    · have hle : (k₂.val : ℝ) + 1 ≤ (k₁.val : ℝ) := by exact_mod_cast hgt
      rw [abs_of_pos (by linarith)]; linarith
  have hd : 0 ≤ pamSpacing M_A := le_of_lt (pamSpacing_pos hMA)
  have hnonneg : 0 ≤ minDistALevel M_A pA l := by rw [minDistALevel_def]; positivity
  simpa using mul_le_mul_of_nonneg_right h1 hnonneg

/-- Adjacent near-user constellation points ($|k_1 - k_2| = 1$) attain the minimum Euclidean
distance `minDistALevel M_A pA l`. -/
theorem norm_alphaA_mul_pamPoint_sub_of_adj {N M_A : ℕ} (pA : Fin N → ℝ) (l : Fin N)
    {k₁ k₂ : Fin M_A} (hMA : 2 ≤ M_A) (hadj : |(k₁.val : ℝ) - (k₂.val : ℝ)| = 1) :
    ‖alphaA pA l * (pamPoint M_A k₁ : ℂ) - alphaA pA l * (pamPoint M_A k₂ : ℂ)‖ =
      minDistALevel M_A pA l := by
  rw [norm_alphaA_mul_pamPoint_sub pA l k₁ k₂ hMA, hadj, one_mul]

/-- Overall near-user minimum Euclidean distance $d_{A, \min} = \min_{l \in \{0, 1\}} (2 d_A
|\alpha_A(l)|)$ across the two power levels at $N = 2$. -/
def minDistATwo (M_A : ℕ) (pA : Fin 2 → ℝ) : ℝ :=
  min (minDistALevel M_A pA 0) (minDistALevel M_A pA 1)

/-- Unfolding formula for `minDistATwo`. -/
@[grind =] theorem minDistATwo_def (M_A : ℕ) (pA : Fin 2 → ℝ) :
    minDistATwo M_A pA = min (minDistALevel M_A pA 0) (minDistALevel M_A pA 1) := (rfl)

/-- For $M_A \ge 2$, the two-level near-user minimum distance equals $2 d_A \min(\sqrt{p_A(0)},
\sqrt{p_A(1)})$. -/
theorem minDistATwo_eq_min_sqrt {M_A : ℕ} (pA : Fin 2 → ℝ) (hMA : 2 ≤ M_A) :
    minDistATwo M_A pA = 2 * pamSpacing M_A * min (Real.sqrt (pA 0)) (Real.sqrt (pA 1)) := by
  have hd : 0 ≤ 2 * pamSpacing M_A := by have := pamSpacing_pos hMA; positivity
  rw [minDistATwo_def, minDistALevel_eq_sqrt, minDistALevel_eq_sqrt, ← mul_min_of_nonneg _ _ hd]

/-- Two-level far-user minimum Euclidean distance formula
$\min\{2 d_B |\alpha_B(0)|, 2 d_B |\alpha_B(1)|, d_B \sqrt{|\alpha_B(0)|^2 + |\alpha_B(1)|^2}\}$
combining the two same-ray adjacent-symbol distances and the orthogonal inter-ray distance at
$N = 2$, expressed via `pamSpacing M_B`. For even $M_B \ge 2$, the origin does not belong to
$\mathcal{S}_B$ (`pamPoint_ne_zero_of_even`) and `minDistBTwo M_B pA` equals the full constellation
minimum distance `minDistB` (as proved for $M_B = 2$ in `minDistB_two_two_eq_minDistBTwo`),
whereas for odd $M_B$ the origin $0 \in \mathcal{S}_B$ causes rays to coincide at $0$. -/
def minDistBTwo (M_B : ℕ) (pA : Fin 2 → ℝ) : ℝ :=
  min (min (2 * pamSpacing M_B * ‖alphaB pA 0‖) (2 * pamSpacing M_B * ‖alphaB pA 1‖))
    (pamSpacing M_B * Real.sqrt (‖alphaB pA 0‖ ^ 2 + ‖alphaB pA 1‖ ^ 2))

/-- Unfolding formula for `minDistBTwo`. -/
@[grind =] theorem minDistBTwo_def (M_B : ℕ) (pA : Fin 2 → ℝ) : minDistBTwo M_B pA =
      min (min (2 * pamSpacing M_B * ‖alphaB pA 0‖) (2 * pamSpacing M_B * ‖alphaB pA 1‖))
        (pamSpacing M_B * Real.sqrt (‖alphaB pA 0‖ ^ 2 + ‖alphaB pA 1‖ ^ 2)) := (rfl)

/-- For $2$-PAM ($M_B = 2$), `minDistBTwo 2 pA` is the minimum of the same-ray distances on
rays $0$ and $1$ and the orthogonal inter-ray distance between rays $0$ and $1$. -/
theorem minDistBTwo_two_eq_min_jointConstellationDistB (pA : Fin 2 → ℝ) : minDistBTwo 2 pA =
      min (min (jointConstellationDistB (N := 2) (M_B := 2) pA 0 0 0 1)
          (jointConstellationDistB (N := 2) (M_B := 2) pA 1 0 1 1))
        (jointConstellationDistB (N := 2) (M_B := 2) pA 0 0 1 1) := by
  rw [minDistBTwo_def, jointConstellationDistB_two_same_level,
    jointConstellationDistB_two_same_level, jointConstellationDistB_two_orthogonal pA 0 1,
    pamSpacing_two, one_mul, one_mul, one_mul]

/-- At $N = 2$ and $M_B = 2$, `minDistBTwo 2 pA` agrees identically with the global minimum
Euclidean distance `minDistB` over all $12$ ordered distinct index pairs of $\mathcal{S}_B^R$. -/
theorem minDistB_two_two_eq_minDistBTwo (pA : Fin 2 → ℝ) :
    minDistB (N := 2) (M_B := 2) (by decide) (by decide) pA = minDistBTwo 2 pA := by
  rw [minDistBTwo_two_eq_min_jointConstellationDistB]
  apply le_antisymm
  · refine le_min (le_min ?_ ?_) ?_
    · exact minDistB_le_of_ne (by decide) (by decide) pA (p := (0, 0)) (q := (0, 1)) (by decide)
    · exact minDistB_le_of_ne (by decide) (by decide) pA (p := (1, 0)) (q := (1, 1)) (by decide)
    · exact minDistB_le_of_ne (by decide) (by decide) pA (p := (0, 0)) (q := (1, 1)) (by decide)
  · rw [le_minDistB_iff]
    rintro ⟨l₁, k₁⟩ ⟨l₂, k₂⟩ hpq
    by_cases hl : l₁ = l₂
    · subst hl
      have hk : k₁ ≠ k₂ := fun h ↦ hpq (congrArg (Prod.mk l₁) h)
      have hsym : jointConstellationDistB (N := 2) (M_B := 2) pA l₁ k₁ l₁ k₂ =
          jointConstellationDistB (N := 2) (M_B := 2) pA l₁ 0 l₁ 1 := by
        fin_cases k₁ <;> fin_cases k₂ <;>
          first | contradiction | rfl | exact jointConstellationDistB_comm pA l₁ 1 l₁ 0
      rw [hsym]
      fin_cases l₁
      · exact le_trans (min_le_left _ _) (min_le_left _ _)
      · exact le_trans (min_le_left _ _) (min_le_right _ _)
    · have horth : jointConstellationDistB (N := 2) (M_B := 2) pA l₁ k₁ l₂ k₂ =
          jointConstellationDistB (N := 2) (M_B := 2) pA 0 0 1 1 := by
        fin_cases l₁ <;> fin_cases l₂
        · contradiction
        · change jointConstellationDistB pA 0 k₁ 1 k₂ = jointConstellationDistB pA 0 0 1 1
          rw [jointConstellationDistB_two_orthogonal, jointConstellationDistB_two_orthogonal]
        · change jointConstellationDistB pA 1 k₁ 0 k₂ = jointConstellationDistB pA 0 0 1 1
          rw [jointConstellationDistB_comm, jointConstellationDistB_two_orthogonal,
            jointConstellationDistB_two_orthogonal]
        · contradiction
      rw [horth]; exact min_le_right _ _

/-- Whenever both power levels satisfy $0 \le p_A(l) \le 1/2$ and $M_B \ge 2$, the
orthogonal-ray distance $d_B \sqrt{(1 - p_A(0)) + (1 - p_A(1))}$ is at most both same-ray
distances, so `minDistBTwo M_B pA` simplifies to $d_B \sqrt{(1 - p_A(0)) + (1 - p_A(1))}$. -/
theorem minDistBTwo_eq_of_le_half {M_B : ℕ} {pA : Fin 2 → ℝ} (hMB : 2 ≤ M_B)
    (hp₀_nonneg : 0 ≤ pA 0) (hp₀_half : pA 0 ≤ 1 / 2)
    (hp₁_nonneg : 0 ≤ pA 1) (hp₁_half : pA 1 ≤ 1 / 2) :
    minDistBTwo M_B pA = pamSpacing M_B * Real.sqrt ((1 - pA 0) + (1 - pA 1)) := by
  have hp₀ : pA 0 ≤ 1 := by linarith
  have hp₁ : pA 1 ≤ 1 := by linarith
  have hd : 0 ≤ pamSpacing M_B := le_of_lt (pamSpacing_pos hMB)
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [minDistBTwo_def, norm_alphaB, norm_alphaB,
    Real.sq_sqrt (sub_nonneg.mpr hp₀), Real.sq_sqrt (sub_nonneg.mpr hp₁)]
  have hle (i : Fin 2) (hsum : (1 - pA 0) + (1 - pA 1) ≤ 4 * (1 - pA i)) :
      pamSpacing M_B * Real.sqrt ((1 - pA 0) + (1 - pA 1)) ≤
        2 * pamSpacing M_B * Real.sqrt (1 - pA i) := by
    have h4 : 2 * pamSpacing M_B * Real.sqrt (1 - pA i) =
        pamSpacing M_B * Real.sqrt (4 * (1 - pA i)) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hsqrt4]; ring
    rw [h4]; exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum) hd
  exact min_eq_right (le_min (hle 0 (by linarith)) (hle 1 (by linarith)))

/-- For an equal near-user power allocation $p_A(0) = p_A(1) = p$, the near-user minimum
Euclidean distance is $2 d_A \sqrt{p}$. -/
@[simp] theorem minDistATwo_const (M_A : ℕ) (p : ℝ) :
    minDistATwo M_A (fun _ ↦ p) = 2 * pamSpacing M_A * Real.sqrt p := by
  rw [minDistATwo_def, minDistALevel_eq_sqrt, minDistALevel_eq_sqrt, min_self]

/-- For an equal near-user power allocation $p_A(0) = p_A(1) = p \le 1$ and $M_B \ge 2$, the
far-user minimum Euclidean distance is $\sqrt{2} d_B \sqrt{1 - p}$. -/
@[simp] theorem minDistBTwo_const {M_B : ℕ} {p : ℝ} (hMB : 2 ≤ M_B) (hp : p ≤ 1) :
    minDistBTwo M_B (fun _ ↦ p) = Real.sqrt 2 * pamSpacing M_B * Real.sqrt (1 - p) := by
  have hd : 0 ≤ pamSpacing M_B := le_of_lt (pamSpacing_pos hMB)
  have hsub : 0 ≤ 1 - p := sub_nonneg.mpr hp
  have hr : 0 ≤ Real.sqrt (1 - p) := Real.sqrt_nonneg _
  rw [minDistBTwo_def, norm_alphaB, norm_alphaB, min_self, Real.sq_sqrt hsub,
    show 1 - p + (1 - p) = 2 * (1 - p) by ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← mul_assoc, mul_comm (pamSpacing M_B) (Real.sqrt 2)]
  have hle : Real.sqrt 2 ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
  exact min_eq_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hd) hr)

/-- For any constant near-user power allocation $p < 1$, the four-level $2$-PAM minimum
distance `minDistBFirstFour (fun _ ↦ p) = √(2 - √2)√(1 - p)` is strictly smaller than the
two-level minimum distance `minDistBTwo 2 (fun _ ↦ p) = √2√(1 - p)`. -/
theorem minDistBFirstFour_const_lt_minDistBTwo {p : ℝ} (hp : p < 1) :
    minDistBFirstFour (fun _ ↦ p) < minDistBTwo 2 (fun _ ↦ p) := by
  rw [← minDistB_four_two_const_eq_minDistBFirstFour hp.le, ← minDistB_two_two_eq_minDistBTwo]
  exact minDistB_two_const_lt_two (by decide) hp

/-- Strict optimality of $N = 2$ for general (possibly unequal) near-user power profiles: for
any $N > 2$ and any profile $p_A : \mathrm{Fin}\,N \to \mathbb{R}$ satisfying
$0 \le p_A(l) \le 1/2$ for all $l$, the $N$-level $2$-PAM global minimum Euclidean distance
`minDistB` is strictly smaller than the $N = 2$ global minimum distance of its first two rows. -/
theorem minDistB_two_lt_two_of_gt {N : ℕ} {pA : Fin N → ℝ} (hN : 2 < N)
    (hp_nonneg : ∀ l, 0 ≤ pA l) (hp_half : ∀ l, pA l ≤ 1 / 2) :
    minDistB (M_B := 2) (by omega) (by decide) pA <
      minDistB (N := 2) (M_B := 2) (by decide) (by decide)
        (fun i : Fin 2 ↦ pA ⟨i.val, by omega⟩) := by
  let l₀ : Fin N := ⟨0, by omega⟩
  let l₁ : Fin N := ⟨1, by omega⟩
  let pA₂ : Fin 2 → ℝ := fun i ↦ pA ⟨i.val, by omega⟩
  have hne : (l₀, (0 : Fin 2)) ≠ (l₁, (0 : Fin 2)) := by simp [l₀, l₁]
  have hp₀ : pA l₀ < 1 := by linarith [hp_half l₀]
  have hp₁ : pA l₁ < 1 := by linarith [hp_half l₁]
  have hr₀ : 0 < ‖alphaB pA l₀‖ := by rw [norm_alphaB]; exact Real.sqrt_pos.mpr (by linarith)
  have hr₁ : 0 < ‖alphaB pA l₁‖ := by rw [norm_alphaB]; exact Real.sqrt_pos.mpr (by linarith)
  have hadj : jointConstellationDistB (M_B := 2) pA l₀ 0 l₁ 0 =
      adjacentRayDistB (pamSpacing 2) ‖alphaB pA l₀‖ ‖alphaB pA l₁‖ N := by
    rw [jointConstellationDistB_two_same_symbol, adjacentRayDistB_def]
    have hangle : phaseRotationAngle N l₀ - phaseRotationAngle N l₁ = -(Real.pi / (N : ℝ)) := by
      simp only [phaseRotationAngle_apply, l₀, l₁, Nat.cast_zero, zero_mul, zero_div,
        Nat.cast_one, one_mul, zero_sub]
    rw [hangle, Real.cos_neg]
  have htwo : adjacentRayDistB (pamSpacing 2) ‖alphaB pA l₀‖ ‖alphaB pA l₁‖ 2 =
      minDistB (N := 2) (M_B := 2) (by decide) (by decide) pA₂ := by
    rw [adjacentRayDistB_two, pamSpacing_two, one_mul, one_mul, norm_sq_alphaB hp₀.le,
      norm_sq_alphaB hp₁.le, minDistB_two_two_eq_minDistBTwo,
      minDistBTwo_eq_of_le_half (by decide) (hp_nonneg l₀) (hp_half l₀)
        (hp_nonneg l₁) (hp_half l₁), pamSpacing_two, one_mul]; rfl
  calc
    minDistB (M_B := 2) (by omega) (by decide) pA
      ≤ jointConstellationDistB (M_B := 2) pA l₀ 0 l₁ 0 :=
        minDistB_le_of_ne (by omega) (by decide) pA hne
    _ = adjacentRayDistB (pamSpacing 2) ‖alphaB pA l₀‖ ‖alphaB pA l₁‖ N := hadj
    _ < adjacentRayDistB (pamSpacing 2) ‖alphaB pA l₀‖ ‖alphaB pA l₁‖ 2 :=
        adjacentRayDistB_lt_two (pamSpacing_pos (by decide)) hr₀ hr₁ hN
    _ = minDistB (N := 2) (M_B := 2) (by decide) (by decide) pA₂ := htwo

/-- For any $N > 2$ and any (possibly unequal) near-user power profile $p_A : \mathrm{Fin}\,N
\to \mathbb{R}$ satisfying $0 \le p_A(l) \le 1/2$ for all $l$, the equal-power two-level
profile at the average power $(p_A(0) + p_A(1)) / 2$ of the first two rows achieves a strictly
larger $2$-PAM global minimum distance `minDistB` than $p_A$. -/
theorem minDistB_two_lt_two_const_avg_of_gt {N : ℕ} {pA : Fin N → ℝ} (hN : 2 < N)
    (hp_nonneg : ∀ l, 0 ≤ pA l) (hp_half : ∀ l, pA l ≤ 1 / 2) :
    minDistB (M_B := 2) (by omega) (by decide) pA <
      minDistB (N := 2) (M_B := 2) (by decide) (by decide)
        (fun _ : Fin 2 ↦ (pA ⟨0, by omega⟩ + pA ⟨1, by omega⟩) / 2) := by
  let l₀ : Fin N := ⟨0, by omega⟩
  let l₁ : Fin N := ⟨1, by omega⟩
  let pA₂ : Fin 2 → ℝ := fun i ↦ pA ⟨i.val, by omega⟩
  have havg_nonneg : 0 ≤ (pA l₀ + pA l₁) / 2 := by linarith [hp_nonneg l₀, hp_nonneg l₁]
  have havg_half : (pA l₀ + pA l₁) / 2 ≤ 1 / 2 := by linarith [hp_half l₀, hp_half l₁]
  have heq : minDistB (N := 2) (M_B := 2) (by decide) (by decide) pA₂ =
      minDistB (N := 2) (M_B := 2) (by decide) (by decide)
        (fun _ : Fin 2 ↦ (pA l₀ + pA l₁) / 2) := by
    rw [minDistB_two_two_eq_minDistBTwo, minDistB_two_two_eq_minDistBTwo,
      minDistBTwo_eq_of_le_half (by decide) (hp_nonneg l₀) (hp_half l₀)
        (hp_nonneg l₁) (hp_half l₁),
      minDistBTwo_eq_of_le_half (by decide) havg_nonneg havg_half havg_nonneg havg_half]
    congr 2
    change (1 - pA l₀) + (1 - pA l₁) = (1 - (pA l₀ + pA l₁) / 2) + (1 - (pA l₀ + pA l₁) / 2)
    ring
  exact heq ▸ minDistB_two_lt_two_of_gt hN hp_nonneg hp_half

/-- Near-user optimality under average power: for $M_A \ge 2$ and any near-user power
allocation $p_A : \mathrm{Fin}\,2 \to \mathbb{R}$, replacing $p_A$ by the equal-power
allocation at the average power $(p_A(0) + p_A(1)) / 2$ weakly increases $d_{A, \min}$. -/
theorem minDistATwo_le_const_avg {M_A : ℕ} (pA : Fin 2 → ℝ) (hMA : 2 ≤ M_A) :
    minDistATwo M_A pA ≤ minDistATwo M_A (fun _ ↦ (pA 0 + pA 1) / 2) := by
  have hd : 0 ≤ 2 * pamSpacing M_A := by have := pamSpacing_pos hMA; positivity
  rw [minDistATwo_eq_min_sqrt pA hMA, minDistATwo_const]
  apply mul_le_mul_of_nonneg_left _ hd
  rcases le_total (pA 0) (pA 1) with hle | hle
  · exact le_trans (min_le_left _ _) (Real.sqrt_le_sqrt (by linarith))
  · exact le_trans (min_le_right _ _) (Real.sqrt_le_sqrt (by linarith))

/-- Strict near-user optimality of equal-power allocations: whenever $p_A(0) \ne p_A(1)$
($M_A \ge 2$, $p_A(0) \ge 0$, $p_A(1) \ge 0$), the equal-power allocation at the average power
$(p_A(0) + p_A(1)) / 2$ achieves a strictly larger near-user minimum Euclidean distance
$d_{A, \min}$ than $p_A$. -/
theorem minDistATwo_lt_const_avg_of_ne {M_A : ℕ} {pA : Fin 2 → ℝ} (hMA : 2 ≤ M_A)
    (hp₀ : 0 ≤ pA 0) (hp₁ : 0 ≤ pA 1) (hne : pA 0 ≠ pA 1) :
    minDistATwo M_A pA < minDistATwo M_A (fun _ ↦ (pA 0 + pA 1) / 2) := by
  have hd : 0 < 2 * pamSpacing M_A := by have := pamSpacing_pos hMA; positivity
  rw [minDistATwo_eq_min_sqrt pA hMA, minDistATwo_const]
  apply mul_lt_mul_of_pos_left _ hd
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact lt_of_le_of_lt (min_le_left _ _) (Real.sqrt_lt_sqrt hp₀ (by linarith))
  · exact lt_of_le_of_lt (min_le_right _ _) (Real.sqrt_lt_sqrt hp₁ (by linarith))

/-- Far-user optimality at the minimum near-user power level: for $M_B \ge 2$ and
$p_A(0) \le 1$, $p_A(1) \le 1$, equalizing both power levels to $\min(p_A(0), p_A(1))$
(maximizing both far-user amplitudes to $\max(|\alpha_B(0)|, |\alpha_B(1)|)$) weakly increases
the far-user minimum Euclidean distance $d_{B, \min}$. -/
theorem minDistBTwo_le_const_min {M_B : ℕ} {pA : Fin 2 → ℝ}
    (hMB : 2 ≤ M_B) (hp₀ : pA 0 ≤ 1) (hp₁ : pA 1 ≤ 1) :
    minDistBTwo M_B pA ≤ minDistBTwo M_B (fun _ ↦ min (pA 0) (pA 1)) := by
  have hpMin : min (pA 0) (pA 1) ≤ 1 := le_trans (min_le_left _ _) hp₀
  have hd : 0 ≤ pamSpacing M_B := le_of_lt (pamSpacing_pos hMB)
  have hle0 : min (pA 0) (pA 1) ≤ pA 0 := min_le_left _ _
  have hle1 : min (pA 0) (pA 1) ≤ pA 1 := min_le_right _ _
  rw [minDistBTwo_const hMB hpMin]
  calc
    minDistBTwo M_B pA
      ≤ pamSpacing M_B * Real.sqrt (‖alphaB pA 0‖ ^ 2 + ‖alphaB pA 1‖ ^ 2) := min_le_right _ _
    _ = pamSpacing M_B * Real.sqrt ((1 - pA 0) + (1 - pA 1)) := by
        rw [norm_sq_alphaB hp₀, norm_sq_alphaB hp₁]
    _ ≤ pamSpacing M_B * Real.sqrt (2 * (1 - min (pA 0) (pA 1))) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hd
    _ = Real.sqrt 2 * pamSpacing M_B * Real.sqrt (1 - min (pA 0) (pA 1)) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring

/-- Strict far-user optimality at the minimum near-user power level: for $M_B \ge 2$,
$p_A(0) \le 1$, $p_A(1) \le 1$, and $p_A(0) \ne p_A(1)$, equalizing both power levels to
$\min(p_A(0), p_A(1))$ strictly increases the far-user minimum Euclidean distance
$d_{B, \min}$. -/
theorem minDistBTwo_lt_const_min_of_ne {M_B : ℕ} {pA : Fin 2 → ℝ}
    (hMB : 2 ≤ M_B) (hp₀ : pA 0 ≤ 1) (hp₁ : pA 1 ≤ 1) (hne : pA 0 ≠ pA 1) :
    minDistBTwo M_B pA < minDistBTwo M_B (fun _ ↦ min (pA 0) (pA 1)) := by
  have hpMin : min (pA 0) (pA 1) ≤ 1 := le_trans (min_le_left _ _) hp₀
  have hd : 0 < pamSpacing M_B := pamSpacing_pos hMB
  have hsum_nonneg : 0 ≤ (1 - pA 0) + (1 - pA 1) := by linarith
  have hsum_lt : (1 - pA 0) + (1 - pA 1) < 2 * (1 - min (pA 0) (pA 1)) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [min_eq_left hlt.le]; linarith
    · rw [min_eq_right hgt.le]; linarith
  rw [minDistBTwo_const hMB hpMin]
  calc
    minDistBTwo M_B pA
      ≤ pamSpacing M_B * Real.sqrt (‖alphaB pA 0‖ ^ 2 + ‖alphaB pA 1‖ ^ 2) := min_le_right _ _
    _ = pamSpacing M_B * Real.sqrt ((1 - pA 0) + (1 - pA 1)) := by
        rw [norm_sq_alphaB hp₀, norm_sq_alphaB hp₁]
    _ < pamSpacing M_B * Real.sqrt (2 * (1 - min (pA 0) (pA 1))) :=
        mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hsum_nonneg hsum_lt) hd
    _ = Real.sqrt 2 * pamSpacing M_B * Real.sqrt (1 - min (pA 0) (pA 1)) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring

/-- Joint Pareto optimality of equal-power allocations at average power: for any unequal power
allocation $p_A$ with $0 \le p_A(l) \le 1/2$ and $p_A(0) \ne p_A(1)$, equalizing the near-user
power across both levels to $(p_A(0) + p_A(1)) / 2$ strictly increases the near-user minimum
distance $d_{A, \min}$ while preserving the exact two-level far-user minimum distance formula
`minDistBTwo M_B pA` (which equals the full constellation minimum distance `minDistB` for even
$M_B \ge 2$, as proved for $M_B = 2$ in `minDistB_two_two_eq_minDistBTwo`, whereas for odd $M_B$
the origin $0 \in \mathcal{S}_B$ causes rays to coincide at $0$). -/
theorem equal_power_pareto_optimal {M_A M_B : ℕ} {pA : Fin 2 → ℝ}
    (hMA : 2 ≤ M_A) (hMB : 2 ≤ M_B) (hp₀_nonneg : 0 ≤ pA 0) (hp₀_half : pA 0 ≤ 1 / 2)
    (hp₁_nonneg : 0 ≤ pA 1) (hp₁_half : pA 1 ≤ 1 / 2) (hne : pA 0 ≠ pA 1) :
    minDistATwo M_A pA < minDistATwo M_A (fun _ ↦ (pA 0 + pA 1) / 2) ∧
      minDistBTwo M_B pA = minDistBTwo M_B (fun _ ↦ (pA 0 + pA 1) / 2) := by
  refine ⟨minDistATwo_lt_const_avg_of_ne hMA hp₀_nonneg hp₁_nonneg hne, ?_⟩
  have havg_nonneg : 0 ≤ (pA 0 + pA 1) / 2 := by linarith
  have havg_half : (pA 0 + pA 1) / 2 ≤ 1 / 2 := by linarith
  rw [minDistBTwo_eq_of_le_half hMB hp₀_nonneg hp₀_half hp₁_nonneg hp₁_half,
    minDistBTwo_eq_of_le_half hMB havg_nonneg havg_half havg_nonneg havg_half]
  congr 2; ring

/-- Concrete amplitude comparison: the equal-amplitude allocation $|\alpha_A(0)| =
|\alpha_A(1)| = 0.2$ ($p_A = [0.04, 0.04]$) achieves a strictly larger near-user minimum
Euclidean distance $d_{A, \min}$ than the unequal-amplitude allocation $|\alpha_A(0)| = 0.2$,
$|\alpha_A(1)| = 0.1$ ($p_A = [0.04, 0.01]$). -/
theorem minDistATwo_example_lt :
    minDistATwo 2 ![4 / 100, 1 / 100] < minDistATwo 2 ![4 / 100, 4 / 100] := by
  have hs4 : Real.sqrt (4 / 100) = 1 / 5 := by
    rw [show (4 / 100 : ℝ) = (1 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs1 : Real.sqrt (1 / 100) = 1 / 10 := by
    rw [show (1 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1 : minDistATwo 2 ![4 / 100, 1 / 100] = 1 / 5 := by
    rw [minDistATwo_eq_min_sqrt _ (by decide), pamSpacing_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hs4, hs1]; norm_num
  have h2 : minDistATwo 2 ![4 / 100, 4 / 100] = 2 / 5 := by
    rw [minDistATwo_eq_min_sqrt _ (by decide), pamSpacing_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hs4]; norm_num
  linarith

/-- Counterexample to the Corollary 1 proof claim (`xypei_noma_sm_jsac.tex`, line 581) that
$d_{B, \min}$ is governed by $\min(|\alpha_B(0)|, |\alpha_B(1)|)$ and improved by equalizing
to $|\alpha_B(0)| = |\alpha_B(1)|$: for $M_B \ge 2$, $0 \le p_A(l) \le 1/2$, and
$p_A(0) \ne p_A(1)$, equalizing both far-user amplitudes to $\min(|\alpha_B(0)|, |\alpha_B(1)|)$
(near-user power $\max(p_A(0), p_A(1))$) strictly decreases $d_{B, \min}$. -/
theorem minDistBTwo_const_max_lt_of_ne {M_B : ℕ} {pA : Fin 2 → ℝ}
    (hMB : 2 ≤ M_B) (hp₀_nonneg : 0 ≤ pA 0) (hp₀_half : pA 0 ≤ 1 / 2)
    (hp₁_nonneg : 0 ≤ pA 1) (hp₁_half : pA 1 ≤ 1 / 2) (hne : pA 0 ≠ pA 1) :
    minDistBTwo M_B (fun _ ↦ max (pA 0) (pA 1)) < minDistBTwo M_B pA := by
  have hd : 0 < pamSpacing M_B := pamSpacing_pos hMB
  have hm_nonneg : 0 ≤ max (pA 0) (pA 1) := le_max_of_le_left hp₀_nonneg
  have hm_half : max (pA 0) (pA 1) ≤ 1 / 2 := max_le hp₀_half hp₁_half
  have hm_lt : (1 - max (pA 0) (pA 1)) + (1 - max (pA 0) (pA 1)) <
      (1 - pA 0) + (1 - pA 1) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [max_eq_right hlt.le]; linarith
    · rw [max_eq_left hgt.le]; linarith
  rw [minDistBTwo_eq_of_le_half hMB hm_nonneg hm_half hm_nonneg hm_half,
    minDistBTwo_eq_of_le_half hMB hp₀_nonneg hp₀_half hp₁_nonneg hp₁_half]
  exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (by linarith) hm_lt) hd

/-- Concrete counterexamples to the Corollary 1 proof claim at line 581 under standing
admissibility assumptions $0 < p_A(l) < 1/2$:
(1) $p_A = [3/10, 4/10]$ and $p_A' = [1/10, 4/10]$ have the exact same
$\min(|\alpha_B(0)|, |\alpha_B(1)|) = \sqrt{3/5}$, yet $d_{B, \min}(p_A) < d_{B, \min}(p_A')$;
(2) equalizing $p_A'$ to its minimum far-user modulus $[4/10, 4/10]$ strictly decreases
$d_{B, \min}$;
(3) the equal-amplitude profile $[2/10, 2/10]$ has strictly smaller $d_{B, \min}$ than the
unequal profile $[1/10, 2/10]$. -/
theorem minDistBTwo_same_min_abs_alphaB_lt :
    let p2 : Fin 2 → ℝ := ![3 / 10, 4 / 10]
    let pb : Fin 2 → ℝ := ![1 / 10, 4 / 10]
    let p1 : Fin 2 → ℝ := ![1 / 10, 2 / 10]
    let p3 : Fin 2 → ℝ := ![2 / 10, 2 / 10]
    min ‖alphaB p2 0‖ ‖alphaB p2 1‖ = min ‖alphaB pb 0‖ ‖alphaB pb 1‖ ∧
      minDistBTwo 2 p2 < minDistBTwo 2 pb ∧
      minDistBTwo 2 (fun _ : Fin 2 ↦ max (pb 0) (pb 1)) < minDistBTwo 2 pb ∧
      minDistBTwo 2 p3 < minDistBTwo 2 p1 := by
  intro p2 pb p1 p3
  have hmin_p2 : min ‖alphaB p2 0‖ ‖alphaB p2 1‖ = Real.sqrt (3 / 5) := by
    rw [norm_alphaB, norm_alphaB]
    simp only [p2, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hle : Real.sqrt (1 - 4 / 10) ≤ Real.sqrt (1 - 3 / 10) := Real.sqrt_le_sqrt (by norm_num)
    rw [min_eq_right hle, show (1 - 4 / 10 : ℝ) = 3 / 5 by norm_num]
  have hmin_pb : min ‖alphaB pb 0‖ ‖alphaB pb 1‖ = Real.sqrt (3 / 5) := by
    rw [norm_alphaB, norm_alphaB]
    simp only [pb, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hle : Real.sqrt (1 - 4 / 10) ≤ Real.sqrt (1 - 1 / 10) := Real.sqrt_le_sqrt (by norm_num)
    rw [min_eq_right hle, show (1 - 4 / 10 : ℝ) = 3 / 5 by norm_num]
  have hd1 : minDistBTwo 2 p2 < minDistBTwo 2 pb := by
    rw [minDistBTwo_eq_of_le_half (by decide) (by dsimp [p2]; norm_num) (by dsimp [p2]; norm_num)
        (by dsimp [p2]; norm_num) (by dsimp [p2]; norm_num),
      minDistBTwo_eq_of_le_half (by decide) (by dsimp [pb]; norm_num) (by dsimp [pb]; norm_num)
        (by dsimp [pb]; norm_num) (by dsimp [pb]; norm_num), pamSpacing_two, one_mul, one_mul]
    simp only [p2, pb, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hd2 : minDistBTwo 2 (fun _ : Fin 2 ↦ max (pb 0) (pb 1)) < minDistBTwo 2 pb :=
    minDistBTwo_const_max_lt_of_ne (by decide) (by dsimp [pb]; norm_num) (by dsimp [pb]; norm_num)
      (by dsimp [pb]; norm_num) (by dsimp [pb]; norm_num) (by dsimp [pb]; norm_num)
  have hd3 : minDistBTwo 2 p3 < minDistBTwo 2 p1 := by
    rw [minDistBTwo_eq_of_le_half (by decide) (by dsimp [p3]; norm_num) (by dsimp [p3]; norm_num)
        (by dsimp [p3]; norm_num) (by dsimp [p3]; norm_num),
      minDistBTwo_eq_of_le_half (by decide) (by dsimp [p1]; norm_num) (by dsimp [p1]; norm_num)
        (by dsimp [p1]; norm_num) (by dsimp [p1]; norm_num), pamSpacing_two, one_mul, one_mul]
    simp only [p3, p1, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨hmin_p2.trans hmin_pb.symm, hd1, hd2, hd3⟩

end Papers.arxiv_2107_12668
