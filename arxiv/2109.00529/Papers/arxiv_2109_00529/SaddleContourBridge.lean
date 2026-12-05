module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R B Paris, "The asymptotic expansion of the
   Bateman and Havelock functions of large order and argument", arXiv:2109.00529,
   https://arxiv.org/abs/2109.00529. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_00529.SaddlePolynomial

/-!
# Contour-to-Laplace Bridge and Double-Saddle Master Expansion for `arXiv:2109.00529v1`

This module combines the complex steepest-descent contour machinery of
`Papers.arxiv_2109_00529.ContourLemma`, the Laplace integral expansion lemmas of
`Papers.arxiv_2109_00529.SaddleLaplace`, and the polynomial Riccati residual bounds of
`Papers.arxiv_2109_00529.SaddlePolynomial` to prove:

1. Exponential-to-power asymptotic comparison `isBigO_exp_neg_mul_rpow_neg`, automatic positive-`a`
   valley bound `norm_integral_Icc_sub_radialPrimitive_isBigO_of_nonneg`, imaginary-axis primitive
   splitting `radialPrimitive_exp_mul_batemanPsi_mul_I`, lower-half-plane horizontal monotonicity
   `batemanPsi_re_le_of_le_of_neg`, real/imaginary derivative projection lemmas `hasDerivAt_re` and
   `hasDerivAt_im`, and parity sum identities `sum_range_even_add_neg` and
   `sum_range_mul_I_pow`.
2. Unified imaginary-axis Laplace expansion `integral_exp_tanh_sub_isBigO` for
   $\int_0^{y_0} \mathrm{e}^{-x s(\tanh \eta - a \eta)}\,\mathrm{d}\eta$ when $s(1 - a) > 0$
   ($s = \pm 1$), covering $0 < a < 1$ ($s = 1$), $a > 1$ ($s = -1$), and negative argument
   $b = -a < 0$ ($s = 1$).
3. Master coalesced double-saddle expansion ($a = 1$, Sections 2.3 and 3.3)
   `hasAllOrdersPoincareExpansion_integral_exp_batemanPsi_one`.
-/

public section

noncomputable section

open Real Complex MeasureTheory Filter Topology Set
open scoped Interval BigOperators Nat

namespace Papers.arxiv_2109_00529

/-! ### 1. Exponential Decay, Valley Bounds, and Parity Sum Identities -/

/-- For every $B > 0$ and $\gamma \in \mathbb{R}$, $\mathrm{e}^{-B x} = O(x^{-\gamma})$ as
$x \to +\infty$. -/
theorem isBigO_exp_neg_mul_rpow_neg {B : ℝ} (hB : 0 < B) (γ : ℝ) :
    (fun x : ℝ ↦ Real.exp (-B * x)) =O[atTop] (fun x : ℝ ↦ x ^ (-γ)) := by
  have hint : IntegrableOn (fun _ : ℝ ↦ Real.exp (-(0 : ℝ) * B) • (1 : ℝ)) (Ioc 0 1) volume := by
    simp only [neg_zero, zero_mul, Real.exp_zero, one_smul]
    exact integrableOn_const (by simp)
  have ho := Asymptotics.isLittleO_exp_mul_smul_setIntegral_rpow_neg measurableSet_Ioc
    measurable_const.aemeasurable hB (ϕ₀ := 0) (fun _ _ ↦ by linarith) hint γ
  refine ho.isBigO.congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [mul_zero, Real.exp_zero, one_smul, MeasureTheory.setIntegral_const,
    MeasureTheory.measureReal_def, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one,
    ENNReal.toReal_one, one_smul, smul_eq_mul, mul_one, neg_mul, neg_mul, mul_comm x B]

/-- If $p + 1 \le M$, $\delta \le 1$, and $\delta \le \frac{1}{2(|C| + 1)}$, then
$C w^M \le \frac{1}{2} w^p$ for all $w \in [0, \delta]$. -/
theorem mul_pow_le_half_pow {p M : ℕ} (hMp : p + 1 ≤ M) {C δ w : ℝ}
    (hδ1 : δ ≤ 1) (hδC : δ ≤ 1 / (2 * (|C| + 1))) (hw0 : 0 ≤ w) (hwδ : w ≤ δ) :
    C * w ^ M ≤ (1 / 2 : ℝ) * w ^ p := by
  have hw1 : w ≤ 1 := hwδ.trans hδ1
  have hpow : w ^ (M - p) ≤ δ :=
    (pow_le_of_le_one hw0 hw1 (by omega : M - p ≠ 0)).trans hwδ
  have hCw : C * w ^ (M - p) ≤ 1 / 2 := by
    calc C * w ^ (M - p) ≤ (|C| + 1) * δ :=
          mul_le_mul ((le_abs_self C).trans (by linarith)) hpow
            (pow_nonneg hw0 _) (by positivity)
      _ ≤ (|C| + 1) * (1 / (2 * (|C| + 1))) :=
          mul_le_mul_of_nonneg_left hδC (by positivity)
      _ = 1 / 2 := by field_simp [show (|C| + 1 : ℝ) ≠ 0 by positivity]
  calc C * w ^ M = (C * w ^ (M - p)) * w ^ p := by
        rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
    _ ≤ (1 / 2 : ℝ) * w ^ p := mul_le_mul_of_nonneg_right hCw (pow_nonneg hw0 p)

/-- Real-part derivative projection for $f : \mathbb{R} \to \mathbb{C}$. -/
theorem hasDerivAt_re {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun w : ℝ ↦ (f w).re) f'.re x := by
  rw [hasDerivAt_iff_isLittleO] at hf ⊢
  refine Asymptotics.IsBigO.trans_isLittleO ?_ hf
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, Eventually.of_forall fun w ↦ ?_⟩
  rw [one_mul, Real.norm_eq_abs]
  have heq : (f w).re - (f x).re - (w - x) • f'.re = (f w - f x - (w - x) • f').re := by
    simp [Complex.real_smul]
  rw [heq]
  exact Complex.abs_re_le_norm _

/-- Imaginary-part derivative projection for $f : \mathbb{R} \to \mathbb{C}$. -/
theorem hasDerivAt_im {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun w : ℝ ↦ (f w).im) f'.im x := by
  rw [hasDerivAt_iff_isLittleO] at hf ⊢
  refine Asymptotics.IsBigO.trans_isLittleO ?_ hf
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, Eventually.of_forall fun w ↦ ?_⟩
  rw [one_mul, Real.norm_eq_abs]
  have heq : (f w).im - (f x).im - (w - x) • f'.im = (f w - f x - (w - x) • f').im := by
    simp [Complex.real_smul]
  rw [heq]
  exact Complex.abs_im_le_norm _

/-- Automatic right-endpoint valley bound on $[0, \pi/2]$ for $a \ge 0$: for any
$z_1 = \xi_0 + i y_1 \in \text{stripS}$ with $\xi_0 \in [0, \pi/2)$ and $y_1 > 0$ and any
$B \in \mathbb{R}$ with $\Re\psi(a, z_1) \le -B$,
$\int_0^{\pi/2} \mathrm{e}^{x\psi(a, u)}\,\mathrm{d}u - G_x(z_1) = O(\mathrm{e}^{-B x})$ as
$x \to +\infty$. -/
theorem norm_integral_Icc_sub_radialPrimitive_isBigO_of_nonneg {a ξ₀ y₁ B : ℝ}
    (ha : 0 ≤ a) (hξ₀_nn : 0 ≤ ξ₀) (hξ₀_lt : ξ₀ < Real.pi / 2) (hy₁ : 0 < y₁)
    (hz₁_re : (batemanPsi a ((ξ₀ : ℂ) + (y₁ : ℂ) * Complex.I)).re ≤ -B) :
    (fun x : ℝ ↦
      (∫ u in (0 : ℝ)..(Real.pi / 2), Complex.exp ((x : ℂ) * batemanPsi a (u : ℂ))) -
        Complex.radialPrimitive
          (fun u ↦ Complex.exp ((x : ℂ) * batemanPsi a u)) 0
          ((ξ₀ : ℂ) + (y₁ : ℂ) * Complex.I)) =O[atTop]
      (fun x : ℝ ↦ Real.exp (-B * x)) := by
  have hcos : 0 < Real.cos ξ₀ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith only [Real.pi_pos, hξ₀_nn], hξ₀_lt⟩
  have hsinh : 0 < Real.sinh y₁ := Real.sinh_pos_iff.mpr hy₁
  have hden : 0 < Real.cos ξ₀ ^ 2 + Real.sinh y₁ ^ 2 :=
    add_pos (sq_pos_of_pos hcos) (sq_pos_of_pos hsinh)
  let θ : ℝ := Real.sinh y₁ ^ 2 / (Real.cos ξ₀ ^ 2 + Real.sinh y₁ ^ 2)
  have hθ0 : 0 < θ := div_pos (sq_pos_of_pos hsinh) hden
  have hθ1 : θ < 1 := (div_lt_one hden).mpr (lt_add_of_pos_left _ (sq_pos_of_pos hcos))
  have hy₁_coth : max a 0 * y₁ - θ * (Real.tanh y₁)⁻¹ ≤ -B := by
    have heq : max a 0 * y₁ - θ * (Real.tanh y₁)⁻¹ =
        (batemanPsi a ((ξ₀ : ℂ) + (y₁ : ℂ) * Complex.I)).re := by
      rw [max_eq_left ha, batemanPsi_re hden.ne', Real.tanh_eq_sinh_div_cosh, inv_div]
      dsimp [θ]
      field_simp [hsinh.ne', hden.ne']
    rw [heq]
    exact hz₁_re
  exact norm_integral_Icc_sub_radialPrimitive_isBigO hξ₀_nn hξ₀_lt hy₁ hθ0 hθ1 hz₁_re hy₁_coth

/-- Along the imaginary axis $u = i y$, `Complex.radialPrimitive` of $\mathrm{e}^{x\psi(a, u)}$ from
$0$ to $i y$ is purely imaginary and equals
$i \int_0^y \mathrm{e}^{x(a \eta - \tanh \eta)}\,\mathrm{d}\eta$. -/
theorem radialPrimitive_exp_mul_batemanPsi_mul_I (a x y : ℝ) :
    Complex.radialPrimitive
        (fun u ↦ Complex.exp ((x : ℂ) * batemanPsi a u)) 0 ((y : ℂ) * Complex.I) =
      Complex.I * ((∫ η in (0 : ℝ)..y, Real.exp (x * (a * η - Real.tanh η)) : ℝ) : ℂ) := by
  have h1 := integral_mul_I_eq_radialPrimitive_sub
    (differentiableOn_exp_mul_batemanPsi a x) (0 : ℝ) y
  rw [Complex.ofReal_zero, zero_mul, Complex.radialPrimitive_self, sub_zero] at h1
  rw [← h1]
  congr 1
  have hcongr :
      (∫ η in (0 : ℝ)..y, Complex.exp ((x : ℂ) * batemanPsi a ((η : ℂ) * Complex.I))) =
        ∫ η in (0 : ℝ)..y, ((Real.exp (x * (a * η - Real.tanh η)) : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr fun η _ ↦ ?_
    rw [batemanPsi_mul_I, ← Complex.ofReal_mul, Complex.ofReal_exp]
  rw [hcongr]
  exact intervalIntegral.integral_ofReal

theorem radialPrimitive_exp_mul_batemanPsi_mul_I_re (a x y : ℝ) :
    (Complex.radialPrimitive
      (fun u ↦ Complex.exp ((x : ℂ) * batemanPsi a u)) 0 ((y : ℂ) * Complex.I)).re = 0 := by
  rw [radialPrimitive_exp_mul_batemanPsi_mul_I]
  simp

theorem radialPrimitive_exp_mul_batemanPsi_mul_I_im (a x y : ℝ) :
    (Complex.radialPrimitive
      (fun u ↦ Complex.exp ((x : ℂ) * batemanPsi a u)) 0 ((y : ℂ) * Complex.I)).im =
      ∫ η in (0 : ℝ)..y, Real.exp (x * (a * η - Real.tanh η)) := by
  rw [radialPrimitive_exp_mul_batemanPsi_mul_I]
  simp

/-- Monotonicity of $\Re\psi(a, \xi + i\eta)$ along horizontal segments in the fourth quadrant
($0 \le \xi \le \xi_0 \le \pi/2$, $\eta < 0$): moving left toward the negative imaginary axis
decreases $\Re\psi(a, \xi + i\eta)$. -/
theorem batemanPsi_re_le_of_le_of_neg (a : ℝ) {ξ ξ₀ η : ℝ}
    (hξ_nn : 0 ≤ ξ) (hξ : ξ ≤ ξ₀) (hξ₀_top : ξ₀ ≤ Real.pi / 2) (hη : η < 0) :
    (batemanPsi a ((ξ : ℂ) + (η : ℂ) * Complex.I)).re ≤
      (batemanPsi a ((ξ₀ : ℂ) + (η : ℂ) * Complex.I)).re := by
  have hsinh : Real.sinh η < 0 := Real.sinh_neg_iff.mpr hη
  have hcosh : 0 < Real.cosh η := Real.cosh_pos η
  have hsinh_sq : 0 < Real.sinh η ^ 2 := sq_pos_of_ne_zero hsinh.ne
  have hden1 : 0 < Real.cos ξ ^ 2 + Real.sinh η ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) hsinh_sq
  have hden0 : 0 < Real.cos ξ₀ ^ 2 + Real.sinh η ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) hsinh_sq
  rw [batemanPsi_re hden1.ne', batemanPsi_re hden0.ne']
  have hcos_le : Real.cos ξ₀ ≤ Real.cos ξ :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨hξ_nn, by linarith [hξ, hξ₀_top, Real.pi_pos]⟩
      ⟨by linarith [hξ_nn, hξ], by linarith [hξ₀_top, Real.pi_pos]⟩ hξ
  have hcos_nn : 0 ≤ Real.cos ξ₀ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hξ₀_top⟩
  have hsq_le : Real.cos ξ₀ ^ 2 ≤ Real.cos ξ ^ 2 :=
    pow_le_pow_left₀ hcos_nn hcos_le 2
  have hprod_pos : 0 < (-Real.sinh η) * Real.cosh η :=
    mul_pos (neg_pos.mpr hsinh) hcosh
  have hdiv_le :
      (-Real.sinh η) * Real.cosh η / (Real.cos ξ ^ 2 + Real.sinh η ^ 2) ≤
        (-Real.sinh η) * Real.cosh η / (Real.cos ξ₀ ^ 2 + Real.sinh η ^ 2) :=
    div_le_div_of_nonneg_left hprod_pos.le hden0 (by linarith only [hsq_le])
  have hneg1 :
      -Real.sinh η * Real.cosh η / (Real.cos ξ ^ 2 + Real.sinh η ^ 2) =
        -(Real.sinh η * Real.cosh η / (Real.cos ξ ^ 2 + Real.sinh η ^ 2)) := by ring
  have hneg0 :
      -Real.sinh η * Real.cosh η / (Real.cos ξ₀ ^ 2 + Real.sinh η ^ 2) =
        -(Real.sinh η * Real.cosh η / (Real.cos ξ₀ ^ 2 + Real.sinh η ^ 2)) := by ring
  linarith only [hdiv_le, hneg1, hneg0]

/-- If $g : \mathbb{R} \to \mathbb{R}$ satisfies $g(0) = 0$ and $g'(0) > 0$, then $g(w) > 0$ on
$(0, \delta_1)$ for some $\delta_1 > 0$. -/
theorem exists_pos_of_hasDerivAt_zero_pos {g : ℝ → ℝ} {g' : ℝ}
    (hg0 : g 0 = 0) (hg : HasDerivAt g g' 0) (hg' : 0 < g') :
    ∃ δ₁ > (0 : ℝ), ∀ w ∈ Ioc 0 δ₁, 0 < g w := by
  obtain ⟨r, hr_pos, hr⟩ :=
    Metric.mem_nhds_iff.mp ((hasDerivAt_iff_isLittleO.mp hg).def (half_pos hg'))
  refine ⟨r / 2, half_pos hr_pos, fun w hw ↦ ?_⟩
  have hw_ball : w ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hw.1]
    exact hw.2.trans_lt (half_lt_self hr_pos)
  have hbound : ‖g w - g 0 - (w - 0) • g'‖ ≤ g' / 2 * ‖w - 0‖ := hr hw_ball
  rw [hg0, sub_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hw.1, abs_le] at hbound
  have hpos : 0 < (g' / 2) * w := mul_pos (half_pos hg') hw.1
  linarith only [hbound.1, hpos]

/-- Symmetric parity cancellation for a polynomial sum at $+w$ and $-w$:
$\sum_{j=0}^{2N} c_j w^j + \sum_{j=0}^{2N} c_j (-w)^j = \sum_{k=0}^N (2 c_{2k}) w^{2k}$. -/
theorem sum_range_even_add_neg (N : ℕ) (c : ℕ → ℂ) (w : ℝ) :
    (∑ j ∈ Finset.range (2 * N + 1), c j * (w : ℂ) ^ j) +
      (∑ j ∈ Finset.range (2 * N + 1), c j * (-(w : ℂ)) ^ j) =
      ∑ k ∈ Finset.range (N + 1), (2 * c (2 * k)) * (w : ℂ) ^ (2 * k) := by
  induction N with
  | zero =>
    simp
    ring
  | succ N ih =>
    have hidx : 2 * (N + 1) + 1 = (2 * N + 1) + 1 + 1 := by omega
    rw [hidx, Finset.sum_range_succ _ ((2 * N + 1) + 1), Finset.sum_range_succ _ (2 * N + 1),
      Finset.sum_range_succ _ ((2 * N + 1) + 1), Finset.sum_range_succ _ (2 * N + 1),
      Finset.sum_range_succ _ (N + 1)]
    have hodd : (-(w : ℂ)) ^ (2 * N + 1) = -((w : ℂ) ^ (2 * N + 1)) :=
      Odd.neg_pow ⟨N, rfl⟩ (w : ℂ)
    have heven : (-(w : ℂ)) ^ ((2 * N + 1) + 1) = (w : ℂ) ^ (2 * (N + 1)) := by
      rw [show (2 * N + 1) + 1 = 2 * (N + 1) by omega]
      exact Even.neg_pow ⟨N + 1, by ring⟩ (w : ℂ)
    have heven_lhs : (w : ℂ) ^ ((2 * N + 1) + 1) = (w : ℂ) ^ (2 * (N + 1)) := by
      rw [show (2 * N + 1) + 1 = 2 * (N + 1) by omega]
    have hc_idx : c ((2 * N + 1) + 1) = c (2 * (N + 1)) := by
      rw [show (2 * N + 1) + 1 = 2 * (N + 1) by omega]
    rw [hodd, heven, heven_lhs, hc_idx]
    linear_combination ih

/-- Decomposition of $\sum_{j=0}^{2N+1} d_j (i z)^j$ into even (real) and odd (imaginary) terms for
$d : \mathbb{N} \to \mathbb{R}$ and $z \in \mathbb{R}$. -/
theorem sum_range_mul_I_pow (N : ℕ) (d : ℕ → ℝ) (z : ℝ) :
    (∑ j ∈ Finset.range (2 * N + 2), (d j : ℂ) * (Complex.I * (z : ℂ)) ^ j) =
      ((∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ k * d (2 * k) * z ^ (2 * k) : ℝ) : ℂ) +
        Complex.I *
          ((∑ k ∈ Finset.range (N + 1),
            (-1 : ℝ) ^ k * d (2 * k + 1) * z ^ (2 * k + 1) : ℝ) : ℂ) := by
  induction N with
  | zero =>
    simp [Finset.sum_range_succ]
    ring
  | succ N ih =>
    have hidx : 2 * (N + 1) + 2 = (2 * N + 2) + 1 + 1 := by omega
    rw [hidx, Finset.sum_range_succ _ ((2 * N + 2) + 1), Finset.sum_range_succ _ (2 * N + 2),
      ih, Finset.sum_range_succ _ (N + 1), Finset.sum_range_succ _ (N + 1)]
    have heven :
        (Complex.I * (z : ℂ)) ^ (2 * N + 2) =
          (((-1 : ℝ) ^ (N + 1) * z ^ (2 * (N + 1)) : ℝ) : ℂ) := by
      rw [mul_pow, show 2 * N + 2 = 2 * (N + 1) by omega, pow_mul Complex.I 2 (N + 1),
        Complex.I_sq]
      push_cast
      ring
    have hodd :
        (Complex.I * (z : ℂ)) ^ ((2 * N + 2) + 1) =
          Complex.I * (((-1 : ℝ) ^ (N + 1) * z ^ (2 * (N + 1) + 1) : ℝ) : ℂ) := by
      rw [pow_succ', heven]
      push_cast
      ring
    have hd_even : d (2 * N + 2) = d (2 * (N + 1)) := by
      rw [show 2 * N + 2 = 2 * (N + 1) by omega]
    have hd_odd : d ((2 * N + 2) + 1) = d (2 * (N + 1) + 1) := by
      rw [show (2 * N + 2) + 1 = 2 * (N + 1) + 1 by omega]
    rw [heven, hodd, hd_even, hd_odd]
    push_cast
    ring

/-- Phase-replacement remainder bound on $[0, \delta]$: if $\Psi$ and $U$ are continuous on
$[0, \delta]$ ($\delta > 0$) and $\|\Psi(w) + w^p\| \le C w^M \le \frac{1}{2} w^p$ on $[0, \delta]$
with $\gamma \le \frac{M + 1}{p} - 1$, then
$\int_0^\delta (\mathrm{e}^{x\Psi(w)} - \mathrm{e}^{-x w^p}) U(w)\,\mathrm{d}w = O(x^{-\gamma})$
as $x \to +\infty$. -/
theorem intervalIntegral_exp_phase_sub_exp_neg_pow_isBigO {p M : ℕ} (hp : 0 < p)
    {δ C γ : ℝ} (hδ : 0 < δ) (hγ : γ ≤ ((M : ℝ) + 1) / (p : ℝ) - 1)
    {Ψ U : ℝ → ℂ} (hΨ_cont : ContinuousOn Ψ (Icc 0 δ)) (hU_cont : ContinuousOn U (Icc 0 δ))
    (hΨ_rem : ∀ w ∈ Icc 0 δ, ‖Ψ w + (w ^ p : ℂ)‖ ≤ C * w ^ M)
    (hΨ_half : ∀ w ∈ Icc 0 δ, C * w ^ M ≤ (1 / 2 : ℝ) * w ^ p) :
    (fun x : ℝ ↦
      ∫ w in (0 : ℝ)..δ,
        (Complex.exp ((x : ℂ) * Ψ w) - ((Real.exp (-(x * w ^ p)) : ℝ) : ℂ)) * U w) =O[atTop]
      (fun x : ℝ ↦ x ^ (-γ)) := by
  rw [Asymptotics.isBigO_iff]
  obtain ⟨KU, hKU⟩ := isCompact_Icc.exists_bound_of_continuousOn hU_cont
  have hKU_nn : 0 ≤ KU := (norm_nonneg (U 0)).trans (hKU 0 (left_mem_Icc.mpr hδ.le))
  let αM : ℝ := ((M : ℝ) + 1) / (p : ℝ)
  let C_int : ℝ := |C| * KU * (p : ℝ)⁻¹ * (2 : ℝ) ^ αM * Real.Gamma αM
  refine ⟨C_int, (eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  have hcont_exp : ContinuousOn
      (fun w : ℝ ↦ Complex.exp ((x : ℂ) * Ψ w) - ((Real.exp (-(x * w ^ p)) : ℝ) : ℂ))
      (Icc 0 δ) := by
    refine (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul hΨ_cont)).sub ?_
    exact (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp ((continuous_const.mul (continuous_pow p)).neg))).continuousOn
  have hcont_diff : ContinuousOn
      (fun w : ℝ ↦ (Complex.exp ((x : ℂ) * Ψ w) - ((Real.exp (-(x * w ^ p)) : ℝ) : ℂ)) * U w)
      (Icc 0 δ) :=
    hcont_exp.mul hU_cont
  have hint_diff : IntegrableOn
      (fun w : ℝ ↦ ‖(Complex.exp ((x : ℂ) * Ψ w) - ((Real.exp (-(x * w ^ p)) : ℝ) : ℂ)) * U w‖)
      (Ioc 0 δ) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.le).mp
      (hcont_diff.norm.intervalIntegrable_of_Icc hδ.le)
  have hint_maj : IntegrableOn
      (fun w : ℝ ↦ |C| * KU * x * (w ^ M * Real.exp (-((x / 2) * w ^ p))))
      (Ioi 0) volume :=
    (integrableOn_pow_mul_exp_neg_mul_pow_Ioi M hp (half_pos hx_pos)).const_mul (|C| * KU * x)
  rw [intervalIntegral.integral_of_le hδ.le,
    Real.norm_of_nonneg (Real.rpow_pos_of_pos hx_pos _).le]
  calc ‖∫ w in Ioc 0 δ,
          (Complex.exp ((x : ℂ) * Ψ w) - ((Real.exp (-(x * w ^ p)) : ℝ) : ℂ)) * U w‖
      ≤ ∫ w in Ioc 0 δ,
          ‖(Complex.exp ((x : ℂ) * Ψ w) - ((Real.exp (-(x * w ^ p)) : ℝ) : ℂ)) * U w‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ w in Ioc 0 δ, |C| * KU * x * (w ^ M * Real.exp (-((x / 2) * w ^ p))) := by
        refine integral_mono_ae hint_diff (hint_maj.mono_set Ioc_subset_Ioi_self) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
        have hw_Icc : w ∈ Icc 0 δ := Ioc_subset_Icc_self hw
        have hw_nn : 0 ≤ w := hw_Icc.1
        rw [norm_mul]
        have hfac :
            Complex.exp ((x : ℂ) * Ψ w) - ((Real.exp (-(x * w ^ p)) : ℝ) : ℂ) =
              ((Real.exp (-(x * w ^ p)) : ℝ) : ℂ) *
                (Complex.exp ((x : ℂ) * (Ψ w + (w ^ p : ℂ))) - 1) := by
          rw [mul_sub, mul_one, Complex.ofReal_exp, ← Complex.exp_add]
          congr 2
          simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_pow]
          ring
        rw [hfac, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        have hcexp := norm_cexp_sub_one_le ((x : ℂ) * (Ψ w + (w ^ p : ℂ)))
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx_pos.le] at hcexp
        have hrem_w : ‖Ψ w + (w ^ p : ℂ)‖ ≤ |C| * w ^ M :=
          (hΨ_rem w hw_Icc).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg hw_nn M))
        have hhalf_w : x * ‖Ψ w + (w ^ p : ℂ)‖ ≤ (x / 2) * w ^ p := by
          calc x * ‖Ψ w + (w ^ p : ℂ)‖ ≤ x * (C * w ^ M) :=
                mul_le_mul_of_nonneg_left (hΨ_rem w hw_Icc) hx_pos.le
            _ ≤ x * ((1 / 2) * w ^ p) :=
                mul_le_mul_of_nonneg_left (hΨ_half w hw_Icc) hx_pos.le
            _ = (x / 2) * w ^ p := by ring
        have hexp_bound :
            Real.exp (-(x * w ^ p)) * ‖Complex.exp ((x : ℂ) * (Ψ w + (w ^ p : ℂ))) - 1‖ ≤
              |C| * x * w ^ M * Real.exp (-((x / 2) * w ^ p)) := by
          calc Real.exp (-(x * w ^ p)) * ‖Complex.exp ((x : ℂ) * (Ψ w + (w ^ p : ℂ))) - 1‖
              ≤ Real.exp (-(x * w ^ p)) *
                  (x * ‖Ψ w + (w ^ p : ℂ)‖ * Real.exp (x * ‖Ψ w + (w ^ p : ℂ)‖)) :=
                mul_le_mul_of_nonneg_left hcexp (Real.exp_pos _).le
            _ ≤ Real.exp (-(x * w ^ p)) *
                  (x * (|C| * w ^ M) * Real.exp ((x / 2) * w ^ p)) := by
                refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
                exact mul_le_mul
                  (mul_le_mul_of_nonneg_left hrem_w hx_pos.le)
                  (Real.exp_le_exp.mpr hhalf_w)
                  (Real.exp_pos _).le
                  (by positivity)
            _ = |C| * x * w ^ M *
                  (Real.exp (-(x * w ^ p)) * Real.exp ((x / 2) * w ^ p)) := by ring
            _ = |C| * x * w ^ M * Real.exp (-((x / 2) * w ^ p)) := by
                rw [← Real.exp_add]
                congr 2; ring
        calc Real.exp (-(x * w ^ p)) *
                ‖Complex.exp ((x : ℂ) * (Ψ w + (w ^ p : ℂ))) - 1‖ * ‖U w‖
            ≤ (|C| * x * w ^ M * Real.exp (-((x / 2) * w ^ p))) * KU :=
              mul_le_mul hexp_bound (hKU w hw_Icc) (norm_nonneg _) (by positivity)
          _ = |C| * KU * x * (w ^ M * Real.exp (-((x / 2) * w ^ p))) := by ring
    _ ≤ ∫ w in Ioi (0 : ℝ), |C| * KU * x * (w ^ M * Real.exp (-((x / 2) * w ^ p))) := by
        refine setIntegral_mono_set hint_maj ?_ Ioc_subset_Ioi_self.eventuallySubset
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with w (hw : 0 < w)
        positivity
    _ = C_int * x ^ (1 - αM) := by
        rw [integral_const_mul,
          integral_pow_mul_exp_neg_mul_pow_Ioi M hp (half_pos hx_pos)]
        have hhalf_rpow : (x / 2) ^ (-αM) = (2 : ℝ) ^ αM * x ^ (-αM) := by
          rw [div_eq_mul_inv, Real.mul_rpow hx_pos.le (by positivity),
            Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_neg, mul_comm]
        have hx_comb : x * x ^ (-αM) = x ^ (1 - αM) := by
          calc x * x ^ (-αM) = x ^ (1 : ℝ) * x ^ (-αM) := by rw [Real.rpow_one]
            _ = x ^ (1 - αM) := by rw [← Real.rpow_add hx_pos]; ring_nf
        dsimp [C_int, αM]
        rw [hhalf_rpow]
        calc |C| * KU * x * ((p : ℝ)⁻¹ * (2 ^ αM * x ^ (-αM)) * Real.Gamma αM)
            = |C| * KU * (p : ℝ)⁻¹ * 2 ^ αM * Real.Gamma αM * (x * x ^ (-αM)) := by ring
          _ = |C| * KU * (p : ℝ)⁻¹ * 2 ^ αM * Real.Gamma αM * x ^ (1 - αM) := by rw [hx_comb]
    _ ≤ C_int * x ^ (-γ) := by
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx ?_)
          (by dsimp [C_int, αM]; positivity)
        dsimp [αM]
        linarith only [hγ]

/-! ### 2. Unified Imaginary-Axis Laplace Expansion (`coeffC`) -/

/-- **Unified Imaginary-Axis Laplace Expansion Lemma.** Let $a, s \in \mathbb{R}$ and $y_0 > 0$
satisfy $s(1 - a) > 0$, and suppose $y \mapsto s(\tanh y - a y)$ is monotone
nondecreasing on $[0, y_0]$. Then for every $N \in \mathbb{N}$,
$\int_0^{y_0} \mathrm{e}^{-x s(\tanh \eta - a \eta)}\,\mathrm{d}\eta -
\sum_{k=0}^{N-1} \frac{(2k)!\,C_k(a)}{(s(1 - a) x)^{2k+1}} = O(x^{-(2N+1)})$ as $x \to +\infty$. -/
theorem integral_exp_tanh_sub_isBigO {a s y₀ : ℝ} (hs_pos : 0 < s * (1 - a))
    (hy₀ : 0 < y₀)
    (hmono : MonotoneOn (fun y : ℝ ↦ s * (Real.tanh y - a * y)) (Icc 0 y₀)) (N : ℕ) :
    (fun x : ℝ ↦
      (∫ η in (0 : ℝ)..y₀, Real.exp (-(x * (s * (Real.tanh η - a * η))))) -
        ∑ k ∈ Finset.range N,
          ((2 * k).factorial : ℝ) * coeffC a k / (s * (1 - a) * x) ^ (2 * k + 1)) =O[atTop]
      (fun x : ℝ ↦ x ^ (-((2 * N + 1 : ℕ) : ℝ))) := by
  have ha_ne : 1 - a ≠ 0 := fun h ↦ by rw [h, mul_zero] at hs_pos; exact lt_irrefl 0 hs_pos
  obtain ⟨δ₀, hδ₀_pos, C, hC_nn, hrem⟩ := exists_phase_rem_coeffC ha_ne N
  let Y : ℝ → ℝ := coeffCPoly a N
  let Y' : ℝ → ℝ := coeffCPolyDeriv a N
  have hY0 : Y 0 = 0 := coeffCPoly_zero a N
  have hY_cont : Continuous Y := continuous_coeffCPoly a N
  have hY'_cont : Continuous Y' := continuous_coeffCPolyDeriv a N
  have hY_deriv : ∀ w : ℝ, HasDerivAt Y (Y' w) w := hasDerivAt_coeffCPoly a N
  have hY'0 : Y' 0 = 1 := coeffCPolyDeriv_zero a N
  obtain ⟨δ₁, hδ₁_pos, hY_pos⟩ :=
    exists_pos_of_hasDerivAt_zero_pos hY0 (hY'0 ▸ hY_deriv 0) zero_lt_one
  have hY_nhds : Y ⁻¹' Ioo (-y₀) y₀ ∈ 𝓝 (0 : ℝ) := by
    refine hY_cont.continuousAt.preimage_mem_nhds ?_
    rw [hY0]
    exact Ioo_mem_nhds (by linarith only [hy₀]) hy₀
  obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ := Metric.mem_nhds_iff.mp hY_nhds
  let C' : ℝ := C / |1 - a|
  have hC'_nn : 0 ≤ C' := div_nonneg hC_nn (abs_nonneg _)
  let δ : ℝ := min (min δ₀ (δ₁ / 2)) (min (δ₂ / 2) (min 1 (1 / (2 * (|C'| + 1)))))
  have hδ_pos : 0 < δ :=
    lt_min (lt_min hδ₀_pos (half_pos hδ₁_pos))
      (lt_min (half_pos hδ₂_pos) (lt_min zero_lt_one (div_pos one_pos (by positivity))))
  have hδ_le_δ₀ : δ ≤ δ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_le_δ₁ : δ ≤ δ₁ :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans (half_lt_self hδ₁_pos).le
  have hδ_lt_δ₂ : δ < δ₂ :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ₂_pos)
  have hδ_le_one : δ ≤ 1 :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hδ_le_C' : δ ≤ 1 / (2 * (|C'| + 1)) :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hYδ_pos : 0 < Y δ := hY_pos δ ⟨hδ_pos, hδ_le_δ₁⟩
  have hYδ_lt_y₀ : Y δ < y₀ := by
    have hmem : δ ∈ Metric.ball (0 : ℝ) δ₂ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
      exact hδ_lt_δ₂
    exact (hδ₂_sub hmem).2
  let Ψ : ℝ → ℂ := fun w ↦ -(((Real.tanh (Y w) - a * Y w) / (1 - a) : ℝ) : ℂ)
  have hΨ_cont : ContinuousOn Ψ (Icc 0 δ) := by
    dsimp [Ψ]
    exact (Complex.continuous_ofReal.comp
      (((Real.continuous_tanh.comp hY_cont).sub (continuous_const.mul hY_cont)).div_const
        (1 - a))).neg.continuousOn
  have hΨ_rem : ∀ w ∈ Icc 0 δ, ‖Ψ w + (w ^ 1 : ℂ)‖ ≤ C' * w ^ (2 * N + 3) := by
    intro w hw
    have hw_δ₀ : w ∈ Icc (-δ₀) δ₀ := ⟨by linarith only [hw.1, hδ₀_pos], hw.2.trans hδ_le_δ₀⟩
    have h1 := hrem w hw_δ₀
    have heq : Ψ w + (w ^ 1 : ℂ) =
        (((a * Y w - Real.tanh (Y w) - (a - 1) * w) / (1 - a) : ℝ) : ℂ) := by
      dsimp [Ψ]
      rw [pow_one, ← Complex.ofReal_neg, ← Complex.ofReal_add, Complex.ofReal_inj]
      field_simp [ha_ne]
      ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_div, div_le_iff₀ (abs_pos.mpr ha_ne)]
    have habs_w : |w| = w := abs_of_nonneg hw.1
    rw [habs_w] at h1
    dsimp [C', Y] at h1 ⊢
    calc |a * coeffCPoly a N w - Real.tanh (coeffCPoly a N w) - (a - 1) * w|
        ≤ C * w ^ (2 * N + 3) := h1
      _ = C / |1 - a| * w ^ (2 * N + 3) * |1 - a| := by
        rw [div_mul_eq_mul_div, div_mul_cancel₀ _ (abs_pos.mpr ha_ne).ne']
  have hΨ_half : ∀ w ∈ Icc 0 δ, C' * w ^ (2 * N + 3) ≤ (1 / 2 : ℝ) * w ^ 1 :=
    fun w hw ↦ mul_pow_le_half_pow (by omega) hδ_le_one hδ_le_C' hw.1 hw.2
  have hpoinc := hasPoincareExpansion_polynomial_laplace (p := 1) (q := 2) one_pos 0 N
    hδ_pos hC'_nn (by omega) hΨ_cont hΨ_rem hΨ_half (fun k ↦ (coeffC a k : ℂ))
  rw [Asymptotics.hasPoincareExpansion_iff] at hpoinc
  have hcomp_lam : Tendsto (fun x : ℝ ↦ s * (1 - a) * x) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hs_pos tendsto_id
  have hpoinc_lam := hpoinc.comp_tendsto hcomp_lam
  have hhead :
      (fun x : ℝ ↦
        (∫ η in (0 : ℝ)..(Y δ), Real.exp (-(x * (s * (Real.tanh η - a * η))))) -
          ∑ k ∈ Finset.range N,
            ((2 * k).factorial : ℝ) * coeffC a k / (s * (1 - a) * x) ^ (2 * k + 1)) =O[atTop]
        (fun x : ℝ ↦ x ^ (-((2 * N + 1 : ℕ) : ℝ))) := by
    have hre_poinc := (Complex.reCLM.isBigO_comp _ _).trans hpoinc_lam
    have hscale_O :
        ((fun x : ℝ ↦ x ^ (-(((1 + 0 + 2 * N : ℕ) : ℝ) / ((1 : ℕ) : ℝ)))) ∘
          fun x : ℝ ↦ s * (1 - a) * x) =O[atTop]
          (fun x : ℝ ↦ x ^ (-((2 * N + 1 : ℕ) : ℝ))) := by
      have h1 :
          (fun x : ℝ ↦ (s * (1 - a)) ^ (-((2 * N + 1 : ℕ) : ℝ)) *
            x ^ (-((2 * N + 1 : ℕ) : ℝ))) =O[atTop]
            (fun x : ℝ ↦ x ^ (-((2 * N + 1 : ℕ) : ℝ))) :=
        (Asymptotics.isBigO_refl _ _).const_mul_left _
      refine h1.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_) EventuallyEq.rfl
      dsimp only [Function.comp_apply]
      have hexp : (((1 + 0 + 2 * N : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) = ((2 * N + 1 : ℕ) : ℝ) := by
        push_cast; ring
      rw [hexp, Real.mul_rpow hs_pos.le hx.le]
    refine (hre_poinc.trans hscale_O).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_) EventuallyEq.rfl
    dsimp only [Function.comp_apply, Complex.reCLM_apply]
    rw [Complex.sub_re]
    congr 1
    · let γ : ℝ → ℂ := fun w ↦ (Y w : ℂ) * Complex.I
      let γ' : ℝ → ℂ := fun w ↦ (Y' w : ℂ) * Complex.I
      have hγ_deriv : ∀ w : ℝ, HasDerivAt γ (γ' w) w := fun w ↦ by
        simpa only [γ, γ', Complex.real_smul] using (hY_deriv w).smul_const Complex.I
      have hγ'_cont : ContinuousOn γ' (uIcc 0 δ) :=
        ((Complex.continuous_ofReal.comp hY'_cont).mul continuous_const).continuousOn
      have hγ_mem : ∀ w ∈ uIcc 0 δ, γ w ∈ stripS := fun w _ ↦ by
        dsimp [γ]
        simpa using add_mul_I_mem_stripS
          ⟨by linarith only [Real.pi_pos], half_pos Real.pi_pos⟩ (Y w)
      have hcurve := integral_curve_eq_radialPrimitive_sub
        (differentiableOn_exp_mul_batemanPsi a (s * x)) (α := 0) (β := δ)
        hγ_mem (fun w _ ↦ hγ_deriv w) hγ'_cont
      have hγ0 : γ 0 = 0 := by simp [γ, hY0]
      rw [hγ0, Complex.radialPrimitive_self, sub_zero] at hcurve
      have hprim_im := radialPrimitive_exp_mul_batemanPsi_mul_I_im a (s * x) (Y δ)
      have hprim_eq :
          (∫ η in (0 : ℝ)..(Y δ), Real.exp ((s * x) * (a * η - Real.tanh η))) =
            ∫ η in (0 : ℝ)..(Y δ), Real.exp (-(x * (s * (Real.tanh η - a * η)))) :=
        intervalIntegral.integral_congr fun η _ ↦ by congr 1; ring
      rw [← hprim_eq, ← hprim_im, ← hcurve]
      have hint1 : IntervalIntegrable
          (fun w : ℝ ↦ Complex.exp (((s * (1 - a) * x : ℝ) : ℂ) * Ψ w) •
            ∑ k ∈ Finset.range (N + 1), (w ^ (0 + 2 * k)) • (coeffC a k : ℂ))
          volume 0 δ := by
        refine ((Complex.continuous_exp.comp_continuousOn
          (continuousOn_const.mul hΨ_cont)).smul ?_).intervalIntegrable_of_Icc hδ_pos.le
        have hcont_sum : Continuous
            (fun w : ℝ ↦ ∑ k ∈ Finset.range (N + 1), (w ^ (0 + 2 * k)) • (coeffC a k : ℂ)) := by
          fun_prop
        exact hcont_sum.continuousOn
      have hint2 : IntervalIntegrable
          (fun w : ℝ ↦ γ' w * Complex.exp (((s * x : ℝ) : ℂ) * batemanPsi a (γ w)))
          volume 0 δ := by
        refine (hγ'_cont.mul (Complex.continuous_exp.comp_continuousOn
          (continuousOn_const.mul ?_))).intervalIntegrable
        have htan_γ : ContinuousOn (fun w : ℝ ↦ Complex.tan (γ w)) (uIcc 0 δ) :=
          differentiableOn_tan_stripS.continuousOn.comp
            ((Complex.continuous_ofReal.comp hY_cont).mul continuous_const).continuousOn hγ_mem
        have hfun : (fun w : ℝ ↦ batemanPsi a (γ w)) =
            fun w : ℝ ↦ Complex.I * (Complex.tan (γ w) - (a : ℂ) * γ w) := by
          ext w; rw [batemanPsi_def]
        rw [hfun]
        exact continuousOn_const.mul (htan_γ.sub (continuousOn_const.mul
          ((Complex.continuous_ofReal.comp hY_cont).mul continuous_const).continuousOn))
      have him_comm :
          (∫ w in (0 : ℝ)..δ,
            γ' w * Complex.exp (((s * x : ℝ) : ℂ) * batemanPsi a (γ w))).im =
          ∫ w in (0 : ℝ)..δ,
            (γ' w * Complex.exp (((s * x : ℝ) : ℂ) * batemanPsi a (γ w))).im :=
        (ContinuousLinearMap.intervalIntegral_comp_comm Complex.imCLM hint2).symm
      have hre_comm :
          (∫ w in (0 : ℝ)..δ,
            Complex.exp (((s * (1 - a) * x : ℝ) : ℂ) * Ψ w) •
              ∑ k ∈ Finset.range (N + 1), (w ^ (0 + 2 * k)) • (coeffC a k : ℂ)).re =
          ∫ w in (0 : ℝ)..δ,
            (Complex.exp (((s * (1 - a) * x : ℝ) : ℂ) * Ψ w) •
              ∑ k ∈ Finset.range (N + 1), (w ^ (0 + 2 * k)) • (coeffC a k : ℂ)).re :=
        (ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM hint1).symm
      rw [him_comm, hre_comm]
      refine intervalIntegral.integral_congr fun w _ ↦ ?_
      dsimp only [γ, γ']
      rw [batemanPsi_mul_I]
      have hexp1 :
          ((s * x : ℝ) : ℂ) * ((a * Y w - Real.tanh (Y w) : ℝ) : ℂ) =
            ((-(x * (s * (Real.tanh (Y w) - a * Y w))) : ℝ) : ℂ) := by
        push_cast; ring
      have hexp2 :
          ((s * (1 - a) * x : ℝ) : ℂ) * Ψ w =
            ((-(x * (s * (Real.tanh (Y w) - a * Y w))) : ℝ) : ℂ) := by
        dsimp [Ψ]
        rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_inj]
        field_simp [ha_ne]
      have hsum_eq :
          (∑ k ∈ Finset.range (N + 1), (w ^ (0 + 2 * k)) • (coeffC a k : ℂ)) =
            ((Y' w : ℝ) : ℂ) := by
        dsimp [Y']
        rw [coeffCPolyDeriv_def]
        push_cast
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [zero_add, mul_comm]
      rw [hexp1, hexp2, hsum_eq, ← Complex.ofReal_exp, smul_eq_mul]
      simp [Complex.mul_im, Complex.mul_re]
      ring
    · rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hlam_pos : 0 < s * (1 - a) * x := mul_pos hs_pos hx
      have h1 : (((1 + 0 + 2 * k : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) = ((2 * k + 1 : ℕ) : ℝ) := by
        push_cast; ring
      have hgamma : Real.Gamma ((2 * k + 1 : ℕ) : ℝ) = ((2 * k).factorial : ℝ) := by
        rw [Nat.cast_add_one, Real.Gamma_nat_eq_factorial]
      rw [h1, Nat.cast_one, inv_one, one_mul, hgamma, Real.rpow_neg hlam_pos.le,
        Real.rpow_natCast, Complex.real_smul, Complex.real_smul]
      have hre_term :
          ((((s * (1 - a) * x) ^ (2 * k + 1))⁻¹ : ℝ) : ℂ) *
            (((2 * k).factorial : ℝ) : ℂ) * (coeffC a k : ℂ) =
          ((((2 * k).factorial : ℝ) * coeffC a k / (s * (1 - a) * x) ^ (2 * k + 1) : ℝ) : ℂ) := by
        push_cast; ring
      rw [← mul_assoc, hre_term, Complex.ofReal_re]
  have htail :
      (fun x : ℝ ↦
        ∫ η in (Y δ)..y₀, Real.exp (-(x * (s * (Real.tanh η - a * η))))) =O[atTop]
        (fun x : ℝ ↦ x ^ (-((2 * N + 1 : ℕ) : ℝ))) := by
    let B : ℝ := (1 / 2 : ℝ) * (s * (1 - a)) * δ
    have hB_pos : 0 < B := by dsimp [B]; positivity
    have hB_le : B ≤ s * (Real.tanh (Y δ) - a * Y δ) := by
      have h1 := hΨ_rem δ ⟨hδ_pos.le, le_rfl⟩
      have h2 := hΨ_half δ ⟨hδ_pos.le, le_rfl⟩
      have h3 : ‖Ψ δ + (δ ^ 1 : ℂ)‖ ≤ (1 / 2 : ℝ) * δ ^ 1 := h1.trans h2
      have hs_ne : s ≠ 0 := fun h ↦ by rw [h, zero_mul] at hs_pos; exact lt_irrefl 0 hs_pos
      have hs_eq : (Real.tanh (Y δ) - a * Y δ) / (1 - a) =
          (s * (Real.tanh (Y δ) - a * Y δ)) / (s * (1 - a)) := by
        field_simp [ha_ne, hs_ne]
      have h4 : |δ - (s * (Real.tanh (Y δ) - a * Y δ)) / (s * (1 - a))| ≤ (1 / 2 : ℝ) * δ := by
        have heq2 : Ψ δ + (δ ^ 1 : ℂ) =
            (((δ - (s * (Real.tanh (Y δ) - a * Y δ)) / (s * (1 - a))) : ℝ) : ℂ) := by
          dsimp [Ψ]
          rw [pow_one, hs_eq]
          push_cast; ring
        rw [heq2, Complex.norm_real, Real.norm_eq_abs, pow_one] at h3
        exact h3
      have h5 := (abs_le.mp h4).2
      have h6 : (1 / 2 : ℝ) * δ ≤ (s * (Real.tanh (Y δ) - a * Y δ)) / (s * (1 - a)) := by
        linarith only [h5]
      rw [le_div_iff₀ hs_pos] at h6
      dsimp [B]
      linarith only [h6]
    have htail_exp :
        (fun x : ℝ ↦
          ∫ η in (Y δ)..y₀, Real.exp (-(x * (s * (Real.tanh η - a * η))))) =O[atTop]
          (fun x : ℝ ↦ Real.exp (-B * x)) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨|y₀ - Y δ|, (eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_⟩
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm (|y₀ - Y δ|)]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun η hη ↦ ?_
      rw [Set.uIoc_of_le hYδ_lt_y₀.le] at hη
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      have hη_ge : B ≤ s * (Real.tanh η - a * η) :=
        hB_le.trans (hmono ⟨hYδ_pos.le, hYδ_lt_y₀.le⟩ ⟨(hYδ_pos.trans hη.1).le, hη.2⟩ hη.1.le)
      have hmul := mul_le_mul_of_nonneg_left hη_ge hx.le
      linarith only [hmul]
    exact htail_exp.trans (isBigO_exp_neg_mul_rpow_neg hB_pos ((2 * N + 1 : ℕ) : ℝ))
  refine (hhead.add htail).congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
  dsimp only
  have hint_full : IntervalIntegrable
      (fun η : ℝ ↦ Real.exp (-(x * (s * (Real.tanh η - a * η))))) volume 0 y₀ :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.mul
        (Real.continuous_tanh.sub (continuous_const.mul continuous_id)))).neg).intervalIntegrable
      0 y₀
  have hint1 : IntervalIntegrable
      (fun η : ℝ ↦ Real.exp (-(x * (s * (Real.tanh η - a * η))))) volume 0 (Y δ) :=
    hint_full.mono_set (Set.uIcc_subset_uIcc_left (by
      rw [Set.uIcc_of_le hy₀.le]
      exact ⟨hYδ_pos.le, hYδ_lt_y₀.le⟩))
  have hint2 : IntervalIntegrable
      (fun η : ℝ ↦ Real.exp (-(x * (s * (Real.tanh η - a * η))))) volume (Y δ) y₀ :=
    hint_full.mono_set (Set.uIcc_subset_uIcc_right (by
      rw [Set.uIcc_of_le hy₀.le]
      exact ⟨hYδ_pos.le, hYδ_lt_y₀.le⟩))
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  ring

/-! ### 3. Master Coalesced Double-Saddle Expansion ($a = 1$, Sections 2.3 and 3.3) -/

/-- **Master Coalesced Double-Saddle Expansion ($a = 1$).** As $x \to +\infty$,
$\int_0^{\pi/2} \mathrm{e}^{x\psi(1, u)}\,\mathrm{d}u$ has the all-orders Poincaré asymptotic
expansion along $x^{-(2k+1)/3}$ with coefficients
$k \mapsto \frac{1}{3}\Gamma\left(\frac{2k+1}{3}\right) B_k$ (Eq. 2.11, ``). -/
theorem hasAllOrdersPoincareExpansion_integral_exp_batemanPsi_one :
    Asymptotics.HasAllOrdersPoincareExpansion atTop
      (fun k (x : ℝ) ↦ x ^ (-(((2 * k + 1 : ℕ) : ℝ) / 3)))
      (fun x : ℝ ↦ ∫ u in (0 : ℝ)..(Real.pi / 2), Complex.exp ((x : ℂ) * batemanPsi 1 (u : ℂ)))
      (fun k : ℕ ↦
        (((1 / 3 : ℝ) * Real.Gamma (((2 * k + 1 : ℕ) : ℝ) / 3)) : ℝ) • coeffB k) := by
  have hpos_N : ∀ N : ℕ, 1 ≤ N →
      Asymptotics.HasPoincareExpansion atTop
        (fun k (x : ℝ) ↦ x ^ (-(((2 * k + 1 : ℕ) : ℝ) / 3)))
        (fun x : ℝ ↦ ∫ u in (0 : ℝ)..(Real.pi / 2), Complex.exp ((x : ℂ) * batemanPsi 1 (u : ℂ)))
        (fun k : ℕ ↦
          (((1 / 3 : ℝ) * Real.Gamma (((2 * k + 1 : ℕ) : ℝ) / 3)) : ℝ) • coeffB k) N := by
    intro N hN
    rw [Asymptotics.hasPoincareExpansion_iff]
    obtain ⟨δ₀, hδ₀_pos, C, hC_nn, hrem⟩ := exists_phase_rem_coeffB hN
    let U : ℝ → ℂ := coeffBPoly N
    let U' : ℝ → ℂ := coeffBPolyDeriv N
    have hU0 : U 0 = 0 := coeffBPoly_zero N
    have hU_cont : Continuous U := continuous_coeffBPoly N
    have hU'_cont : Continuous U' := continuous_coeffBPolyDeriv N
    have hU_deriv : ∀ w : ℝ, HasDerivAt U (U' w) w := hasDerivAt_coeffBPoly N
    have hU'0 : U' 0 = saddleMu := coeffBPolyDeriv_zero N
    have hmu_re : 0 < saddleMu.re := by
      rw [saddleMu_def]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.add_re, Complex.I_re]
      positivity
    have hmu_im : 0 < saddleMu.im := by
      rw [saddleMu_def]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.add_im, Complex.I_im, Complex.I_re]
      positivity
    have hre_deriv : HasDerivAt (fun w : ℝ ↦ (U w).re) saddleMu.re 0 := by
      simpa [hU'0] using hasDerivAt_re (hU_deriv 0)
    have him_deriv : HasDerivAt (fun w : ℝ ↦ (U w).im) saddleMu.im 0 := by
      simpa [hU'0] using hasDerivAt_im (hU_deriv 0)
    obtain ⟨δ₁, hδ₁_pos, hre_pos⟩ :=
      exists_pos_of_hasDerivAt_zero_pos (by simp [hU0]) hre_deriv hmu_re
    obtain ⟨δ₂, hδ₂_pos, him_pos⟩ :=
      exists_pos_of_hasDerivAt_zero_pos (by simp [hU0]) him_deriv hmu_im
    let δ : ℝ := min (min δ₀ (δ₁ / 2)) (min (δ₂ / 2) (min 1 (1 / (2 * (|C| + 1)))))
    have hδ_pos : 0 < δ :=
      lt_min (lt_min hδ₀_pos (half_pos hδ₁_pos))
        (lt_min (half_pos hδ₂_pos) (lt_min zero_lt_one (div_pos one_pos (by positivity))))
    have hδ_le_δ₀ : δ ≤ δ₀ := (min_le_left _ _).trans (min_le_left _ _)
    have hδ_le_δ₁ : δ ≤ δ₁ :=
      ((min_le_left _ _).trans (min_le_right _ _)).trans (half_lt_self hδ₁_pos).le
    have hδ_le_δ₂ : δ ≤ δ₂ :=
      ((min_le_right _ _).trans (min_le_left _ _)).trans (half_lt_self hδ₂_pos).le
    have hδ_le_one : δ ≤ 1 :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    have hδ_le_C : δ ≤ 1 / (2 * (|C| + 1)) :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    have hUδ_strip : U δ ∈ stripS :=
      (hrem δ ⟨by linarith only [hδ_pos, hδ₀_pos], hδ_le_δ₀⟩).1
    have hUδ_re_pos : 0 < (U δ).re := hre_pos δ ⟨hδ_pos, hδ_le_δ₁⟩
    have hUδ_re_lt : (U δ).re < Real.pi / 2 := (mem_stripS_iff.mp hUδ_strip).2
    have hUδ_im_pos : 0 < (U δ).im := him_pos δ ⟨hδ_pos, hδ_le_δ₂⟩
    let Ψ : ℝ → ℂ := fun w ↦ batemanPsi 1 (U w)
    have hΨ_cont : ContinuousOn Ψ (Icc 0 δ) := by
      have htan : ContinuousOn (fun w : ℝ ↦ Complex.tan (U w)) (Icc 0 δ) :=
        differentiableOn_tan_stripS.continuousOn.comp hU_cont.continuousOn
          fun w hw ↦ (hrem w ⟨by linarith only [hw.1, hδ₀_pos], hw.2.trans hδ_le_δ₀⟩).1
      have hfun : Ψ = fun w : ℝ ↦ Complex.I * (Complex.tan (U w) - (1 : ℂ) * U w) := by
        ext w; dsimp [Ψ]; rw [batemanPsi_def, Complex.ofReal_one]
      rw [hfun]
      exact continuousOn_const.mul (htan.sub (continuousOn_const.mul hU_cont.continuousOn))
    have hΨ_rem : ∀ w ∈ Icc 0 δ, ‖Ψ w + (w ^ 3 : ℂ)‖ ≤ C * w ^ (2 * N + 5) := by
      intro w hw
      have h1 := (hrem w ⟨by linarith only [hw.1, hδ₀_pos], hw.2.trans hδ_le_δ₀⟩).2
      rw [abs_of_nonneg hw.1] at h1
      simpa [Ψ] using h1
    have hΨ_half : ∀ w ∈ Icc 0 δ, C * w ^ (2 * N + 5) ≤ (1 / 2 : ℝ) * w ^ 3 :=
      fun w hw ↦ mul_pow_le_half_pow (by omega) hδ_le_one hδ_le_C hw.1 hw.2
    let B : ℝ := (1 / 2 : ℝ) * δ ^ 3
    have hB_pos : 0 < B := by dsimp [B]; positivity
    have hz₁_re : (batemanPsi 1 (U δ)).re ≤ -B := by
      have h1 := (hΨ_rem δ ⟨hδ_pos.le, le_rfl⟩).trans (hΨ_half δ ⟨hδ_pos.le, le_rfl⟩)
      have h2 := (Complex.re_le_norm (Ψ δ + ((δ ^ 3 : ℝ) : ℂ))).trans (by
        simpa only [Complex.ofReal_pow] using h1)
      simp only [Ψ, Complex.add_re, Complex.ofReal_re] at h2
      dsimp [B]
      linarith only [h2]
    have hvalley :
        (fun x : ℝ ↦
          (∫ u in (0 : ℝ)..(Real.pi / 2), Complex.exp ((x : ℂ) * batemanPsi 1 (u : ℂ))) -
            Complex.radialPrimitive
              (fun u ↦ Complex.exp ((x : ℂ) * batemanPsi 1 u)) 0 (U δ)) =O[atTop]
          (fun x : ℝ ↦ x ^ (-(((2 * N + 1 : ℕ) : ℝ) / 3))) := by
      have heta : ((U δ).re : ℂ) + ((U δ).im : ℂ) * Complex.I = U δ :=
        Complex.re_add_im (U δ)
      have h1 := norm_integral_Icc_sub_radialPrimitive_isBigO_of_nonneg
        zero_le_one hUδ_re_pos.le hUδ_re_lt hUδ_im_pos (by rw [heta]; exact hz₁_re)
      rw [heta] at h1
      exact h1.trans (isBigO_exp_neg_mul_rpow_neg hB_pos (((2 * N + 1 : ℕ) : ℝ) / 3))
    have hpoinc := hasPoincareExpansion_polynomial_laplace (p := 3) (q := 2)
      (by norm_num : 0 < 3) 0 N hδ_pos hC_nn (by omega) hΨ_cont hΨ_rem hΨ_half coeffB
    rw [Asymptotics.hasPoincareExpansion_iff] at hpoinc
    have hpoinc' :
        (fun x : ℝ ↦
          Complex.radialPrimitive
            (fun u ↦ Complex.exp ((x : ℂ) * batemanPsi 1 u)) 0 (U δ) -
          ∑ k ∈ Finset.range N,
            (x ^ (-(((2 * k + 1 : ℕ) : ℝ) / 3))) •
              ((((1 / 3 : ℝ) * Real.Gamma (((2 * k + 1 : ℕ) : ℝ) / 3)) : ℝ) • coeffB k)) =O[atTop]
          (fun x : ℝ ↦ x ^ (-(((2 * N + 1 : ℕ) : ℝ) / 3))) := by
      refine hpoinc.congr' (Eventually.of_forall fun x ↦ ?_)
        (Eventually.of_forall fun x ↦ ?_)
      · dsimp only
        have hcurve := integral_curve_eq_radialPrimitive_sub
          (differentiableOn_exp_mul_batemanPsi 1 x) (α := 0) (β := δ)
          (fun w hw ↦ by
            rw [Set.uIcc_of_le hδ_pos.le] at hw
            exact (hrem w ⟨by linarith only [hw.1, hδ₀_pos], hw.2.trans hδ_le_δ₀⟩).1)
          (fun w _ ↦ hU_deriv w) hU'_cont.continuousOn
        have hcurve' :
            (∫ w in (0 : ℝ)..δ, Complex.exp ((x : ℂ) * Ψ w) •
              ∑ k ∈ Finset.range (N + 1), (w ^ (0 + 2 * k)) • coeffB k) =
            Complex.radialPrimitive
              (fun u ↦ Complex.exp ((x : ℂ) * batemanPsi 1 u)) 0 (U δ) := by
          rw [hU0, Complex.radialPrimitive_self, sub_zero] at hcurve
          rw [← hcurve]
          refine intervalIntegral.integral_congr fun w _ ↦ ?_
          dsimp [Ψ, U']
          rw [coeffBPolyDeriv_def, mul_comm]
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [zero_add, Complex.ofReal_pow, mul_comm]
        rw [hcurve']
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hidx : ((1 + 0 + 2 * k : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = ((2 * k + 1 : ℕ) : ℝ) / 3 := by
          push_cast; ring
        rw [hidx, show ((3 : ℕ) : ℝ)⁻¹ = (1 / 3 : ℝ) by norm_num]
      · dsimp only
        have hidx : ((1 + 0 + 2 * N : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = ((2 * N + 1 : ℕ) : ℝ) / 3 := by
          push_cast; ring
        rw [hidx]
    exact (hvalley.add hpoinc').congr_left fun x ↦ sub_add_sub_cancel _ _ _
  have hscale :
      Asymptotics.IsAsymptoticScale atTop
        (fun k (x : ℝ) ↦ x ^ (-(((2 * k + 1 : ℕ) : ℝ) / 3))) := by
    have h1 := Asymptotics.isAsymptoticScale_rpow_neg_add_mul_atTop (1 / 3 : ℝ)
      (by positivity : (0 : ℝ) < 2 / 3)
    intro k
    refine (h1 k).congr' (Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
    · exact congrArg (x ^ ·) (by push_cast; ring)
    · exact congrArg (x ^ ·) (by push_cast; ring)
  rw [Asymptotics.hasAllOrdersPoincareExpansion_iff]
  intro N
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact (hpos_N 1 le_rfl).mono hscale (Nat.zero_le 1)
  · exact hpos_N N hN

end Papers.arxiv_2109_00529

end
