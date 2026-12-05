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

public import Papers.arxiv_2109_00529.SaddleContourBridge

/-!
# Quadratic-Saddle Master Asymptotic Expansions ($0 < a < 1$ and $a > 1$) for `arXiv:2109.00529v1`

This module combines the quadratic-saddle Riccati phase residual lemma
`exists_phase_rem_coeffSaddleNorm` from `Papers.arxiv_2109_00529.SaddlePolynomial` with the
contour-to-Laplace bridge of `Papers.arxiv_2109_00529.SaddleContourBridge` to establish:

1. `intervalIntegral_exp_neg_mul_sq_sum_sub_isBigO`: finite-interval Gaussian Laplace expansion for
   $\int_0^\delta \mathrm{e}^{-x w^2} \sum_{k=0}^N c_k w^{r+2k}\,\mathrm{d}w$.
2. `hasAllOrdersPoincareExpansion_saddle_lt_one`: master imaginary-saddle ($0 < a < 1$) all-orders
   Poincaré asymptotic expansions for both the real part (Section 2.2, Theorem 2 ``) and
   the imaginary part (Section 3.2, Eq. 3.4 `` of Theorem 5) of the steepest-descent
   contour integral from $u_0 = i\,\mathrm{artanh}\sqrt{1-a}$ to $\pi/2$.
3. `integral_exp_batemanPsi_gt_one_sub_isBigO`: master real-saddle + imaginary-axis ($a > 1$)
   complex asymptotic expansion for
   $\frac{2}{\pi} \int_0^{\pi/2} \mathrm{e}^{x\psi(a, u)}\,\mathrm{d}u$, simultaneously yielding
   Section 2.1 Theorem 1 (``, real part) and Section 3.1 Theorem 4 (``,
   imaginary part).
-/

public section

noncomputable section

open Real Complex MeasureTheory Filter Topology Set
open scoped Interval BigOperators Nat

namespace Papers.arxiv_2109_00529

/-! ### 1. Finite-Interval Gaussian Laplace Expansion and Helper Identities -/

/-- Half-integer Gamma evaluation $\Gamma(k + 1/2) = \sqrt{\pi}\,(1/2)_k$ for $k \in \mathbb{N}$. -/
theorem gamma_add_half_eq_sqrt_pi_mul_pochhammerReal (k : ℕ) :
    Real.Gamma ((k : ℝ) + 1 / 2) = Real.sqrt Real.pi * pochhammerReal (1 / 2) k := by
  have h := pochhammerReal_eq_gamma_div (by positivity : (0 : ℝ) < 1 / 2) k
  rw [Real.Gamma_one_half_eq, add_comm (1 / 2 : ℝ) (k : ℝ),
    eq_div_iff (Real.sqrt_pos.mpr Real.pi_pos).ne'] at h
  linarith only [h]

/-- Reflected imaginary-part derivative at $0$: if $f : \mathbb{R} \to \mathbb{C}$ has derivative
$f'$ at $0$, then $w \mapsto -(f(-w)).\mathrm{im}$ has derivative $f'.\mathrm{im}$ at $0$. -/
theorem hasDerivAt_neg_comp_im {f : ℝ → ℂ} {f' : ℂ} (hf : HasDerivAt f f' 0) :
    HasDerivAt (fun w : ℝ ↦ -(f (-w)).im) f'.im 0 := by
  have h1 := hasDerivAt_im hf
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff] at h1 ⊢
  intro c hc
  have hneg : Tendsto (fun w : ℝ ↦ -w) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa only [neg_zero] using continuous_neg.tendsto (0 : ℝ)
  refine (hneg.eventually (h1 hc)).mono fun w hw ↦ ?_
  rw [sub_zero, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg] at hw
  rw [sub_zero, neg_zero, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    show -(f (-w)).im - -(f 0).im - w * f'.im = -((f (-w)).im - (f 0).im - -w * f'.im) by ring,
    abs_neg]
  exact hw

/-- Finite-interval Gaussian Laplace expansion on $[0, \delta]$ ($\delta > 0$): for any
$r, N \in \mathbb{N}$ and $c : \mathbb{N} \to \mathbb{C}$,
$\int_0^\delta \mathrm{e}^{-x w^2} \sum_{k=0}^N c_k w^{r+2k}\,\mathrm{d}w -
\sum_{k=0}^{N-1} \frac{1}{2}\Gamma\left(\frac{1+r+2k}{2}\right) c_k x^{-(1+r+2k)/2} =
O(x^{-(1+r+2N)/2})$ as $x \to +\infty$. -/
theorem intervalIntegral_exp_neg_mul_sq_sum_sub_isBigO (r N : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (c : ℕ → ℂ) :
    (fun x : ℝ ↦
      (∫ w in (0 : ℝ)..δ,
        ((Real.exp (-(x * w ^ 2)) : ℝ) : ℂ) *
          ∑ k ∈ Finset.range (N + 1), c k * (w : ℂ) ^ (r + 2 * k)) -
        ∑ k ∈ Finset.range N,
          (x ^ (-(((1 + r + 2 * k : ℕ) : ℝ) / 2))) •
            ((((1 / 2 : ℝ) * Real.Gamma (((1 + r + 2 * k : ℕ) : ℝ) / 2)) : ℝ) • c k)) =O[atTop]
      (fun x : ℝ ↦ x ^ (-(((1 + r + 2 * N : ℕ) : ℝ) / 2))) := by
  let Ψ₀ : ℝ → ℂ := fun w ↦ -((w ^ 2 : ℝ) : ℂ)
  have hΨ₀_cont : ContinuousOn Ψ₀ (Icc 0 δ) :=
    (Complex.continuous_ofReal.comp (continuous_pow 2)).neg.continuousOn
  have hΨ₀_rem : ∀ w ∈ Icc 0 δ, ‖Ψ₀ w + (w ^ 2 : ℂ)‖ ≤ (0 : ℝ) * w ^ (2 + r + 2 * N) := by
    intro w _; dsimp [Ψ₀]; rw [Complex.ofReal_pow, neg_add_cancel, norm_zero, zero_mul]
  have hΨ₀_half : ∀ w ∈ Icc 0 δ, (0 : ℝ) * w ^ (2 + r + 2 * N) ≤ (1 / 2 : ℝ) * w ^ 2 := by
    intro w _; rw [zero_mul]; positivity
  have hpoinc := hasPoincareExpansion_polynomial_laplace (p := 2) (q := 2)
    (by norm_num : 0 < 2) r N hδ le_rfl (by omega) hΨ₀_cont hΨ₀_rem hΨ₀_half c
  rw [Asymptotics.hasPoincareExpansion_iff] at hpoinc
  refine hpoinc.congr' (Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  congr 1
  · refine intervalIntegral.integral_congr fun w _ ↦ ?_
    have hexp : Complex.exp ((x : ℂ) * Ψ₀ w) = ((Real.exp (-(x * w ^ 2)) : ℝ) : ℂ) := by
      dsimp [Ψ₀]; rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_exp]; ring_nf
    rw [hexp, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.real_smul, Complex.ofReal_pow, mul_comm]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show ((2 : ℕ) : ℝ)⁻¹ = (1 / 2 : ℝ) by norm_num]
    rfl

/-! ### 2. Master Imaginary-Saddle Expansion ($0 < a < 1$, Sections 2.2 and 3.2) -/

/-- **Master Imaginary-Saddle Expansion ($0 < a < 1$).** As $x \to +\infty$, for $0 < a < 1$ and
$u_0 = i\,\mathrm{artanh}\sqrt{1-a}$:
1. The real part
   $\mathrm{e}^{x\Psi(a)} \frac{2}{\pi}
   \Re\left(\int_0^{\pi/2} \mathrm{e}^{x\psi(a, u)}\,\mathrm{d}u - G_x(u_0)\right)$
   has the all-orders Poincaré expansion along $x^{-(2k+1)/2}$ with coefficients
   $k \mapsto \frac{1}{\sqrt{\pi a \sqrt{1-a}}} \left(\frac{1}{2}\right)_k \hat{A}_{2k}(a)$
   (Section 2.2, Theorem 2 ``).
2. The imaginary part
   $\mathrm{e}^{x\Psi(a)} \frac{2}{\pi}
   \Im\left(\int_0^{\pi/2} \mathrm{e}^{x\psi(a, u)}\,\mathrm{d}u - G_x(u_0)\right)$
   has the all-orders Poincaré expansion along $x^{-(k+1)}$ with coefficients
   $k \mapsto \frac{1}{\pi} (-1)^k k!\,\hat{A}_{2k+1}(a)$ (Section 3.2, Eq. 3.4 ``). -/
theorem hasAllOrdersPoincareExpansion_saddle_lt_one {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    Asymptotics.HasAllOrdersPoincareExpansion atTop
      (fun k (x : ℝ) ↦ x ^ (-(((2 * k + 1 : ℕ) : ℝ) / 2)))
      (fun x : ℝ ↦
        Real.exp (x * saddlePsi a) *
          ((2 / Real.pi) *
            ((∫ u in (0 : ℝ)..(Real.pi / 2), Complex.exp ((x : ℂ) * batemanPsi a (u : ℂ))) -
              Complex.radialPrimitive
                (fun u ↦ Complex.exp ((x : ℂ) * batemanPsi a u)) 0
                ((saddleImU0 a : ℂ) * Complex.I)).re))
      (fun k : ℕ ↦
        (1 / Real.sqrt (Real.pi * a * Real.sqrt (1 - a))) *
          pochhammerReal (1 / 2) k * coeffAhatEven a k) ∧
    Asymptotics.HasAllOrdersPoincareExpansion atTop
      (fun k (x : ℝ) ↦ x ^ (-((k + 1 : ℕ) : ℝ)))
      (fun x : ℝ ↦
        Real.exp (x * saddlePsi a) *
          ((2 / Real.pi) *
            ((∫ u in (0 : ℝ)..(Real.pi / 2), Complex.exp ((x : ℂ) * batemanPsi a (u : ℂ))) -
              Complex.radialPrimitive
                (fun u ↦ Complex.exp ((x : ℂ) * batemanPsi a u)) 0
                ((saddleImU0 a : ℂ) * Complex.I)).im))
      (fun k : ℕ ↦
        (1 / Real.pi) * (-1 : ℝ) ^ k * (k.factorial : ℝ) * coeffAhatOdd a k) := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  let s1a : ℝ := Real.sqrt (1 - a)
  have hs1a_pos : 0 < s1a := Real.sqrt_pos.mpr h1a
  have hs1a_sq : s1a ^ 2 = 1 - a := Real.sq_sqrt h1a.le
  let r_a : ℝ := Real.sqrt (s1a / a)
  have hr_a_pos : 0 < r_a := Real.sqrt_pos.mpr (div_pos hs1a_pos ha0)
  have hr_a_sq : r_a ^ 2 = s1a / a := Real.sq_sqrt (div_nonneg hs1a_pos.le ha0.le)
  let lam_a : ℝ := 1 / Real.sqrt (a * s1a)
  have hlam_a_pos : 0 < lam_a := div_pos one_pos (Real.sqrt_pos.mpr (mul_pos ha0 hs1a_pos))
  have hlam_eq : r_a / s1a = lam_a := by
    dsimp [r_a, lam_a]
    rw [Real.sqrt_div hs1a_pos.le, div_div,
      show Real.sqrt s1a / (Real.sqrt a * s1a) = 1 / (Real.sqrt a * Real.sqrt s1a) by
        rw [div_eq_div_iff (mul_ne_zero (Real.sqrt_pos.mpr ha0).ne' hs1a_pos.ne')
          (mul_ne_zero (Real.sqrt_pos.mpr ha0).ne' (Real.sqrt_pos.mpr hs1a_pos).ne')]
        linear_combination Real.sqrt a * Real.sq_sqrt hs1a_pos.le,
      ← Real.sqrt_mul ha0.le]
  let u₀ : ℂ := (saddleImU0 a : ℂ) * Complex.I
  have hu₀_strip : u₀ ∈ stripS := by
    rw [mem_stripS_iff]
    simp only [u₀, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero]
    exact ⟨by linarith only [Real.pi_pos], by linarith only [Real.pi_pos]⟩
  have htan_u₀ : Complex.tan u₀ = Complex.I * (s1a : ℂ) := by
    dsimp [u₀, s1a]; rw [tan_ofReal_mul_I, tanh_saddleImU0 ha0]
  let α : ℂ := (a : ℂ)
  let σ : ℂ := -Complex.I / (s1a : ℂ)
  let ζ : ℂ := Complex.I * (r_a : ℂ)
  let ρ : ℝ := -a / (2 * (1 - a))
  have hs1a_c_ne : (s1a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs1a_pos.ne'
  have ha_c_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha0.ne'
  have h1a_c_ne : ((1 - a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1a.ne'
  have hα_eq : 1 + Complex.tan u₀ ^ 2 = α := by
    rw [htan_u₀, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, hs1a_sq]; dsimp [α]; push_cast; ring
  have hσ_eq : Complex.tan u₀ * σ = 1 := by
    rw [htan_u₀]; dsimp [σ]; rw [mul_div_assoc', div_eq_iff hs1a_c_ne]
    linear_combination -(s1a : ℂ) * Complex.I_sq
  have hρ_eq : (ρ : ℂ) = (1 / 2 : ℂ) * α * σ ^ 2 := by
    dsimp [ρ, α, σ]; rw [div_pow, neg_sq, Complex.I_sq, ← Complex.ofReal_pow, hs1a_sq]
    push_cast; field_simp [h1a_c_ne]
  have hσζ_eq : σ * ζ = (lam_a : ℂ) := by
    dsimp [σ, ζ]; rw [← hlam_eq, Complex.ofReal_div]
    calc (-Complex.I / (s1a : ℂ)) * (Complex.I * (r_a : ℂ))
        = (-(Complex.I ^ 2)) * ((r_a : ℂ) / (s1a : ℂ)) := by ring
      _ = (r_a : ℂ) / (s1a : ℂ) := by rw [Complex.I_sq, neg_neg, one_mul]
  have hquad_coeff : Complex.I * (α * σ * ζ ^ 2) = -1 := by
    dsimp [α, σ, ζ]; rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, hr_a_sq, Complex.ofReal_div]
    calc Complex.I * ((a : ℂ) * (-Complex.I / (s1a : ℂ)) * (-1 * ((s1a : ℂ) / (a : ℂ))))
        = (Complex.I ^ 2) * (((a : ℂ) * (s1a : ℂ)) / ((s1a : ℂ) * (a : ℂ))) := by ring
      _ = -1 := by
          rw [Complex.I_sq, mul_comm (s1a : ℂ) (a : ℂ),
            div_self (mul_ne_zero ha_c_ne hs1a_c_ne), mul_one]
  have hpos_N : ∀ N : ℕ, 1 ≤ N →
      Asymptotics.HasPoincareExpansion atTop
        (fun k (x : ℝ) ↦ x ^ (-(((2 * k + 1 : ℕ) : ℝ) / 2)))
        (fun x : ℝ ↦
          Real.exp (x * saddlePsi a) *
            ((2 / Real.pi) *
              ((∫ u in (0 : ℝ)..(Real.pi / 2), Complex.exp ((x : ℂ) * batemanPsi a (u : ℂ))) -
                Complex.radialPrimitive
                  (fun u ↦ Complex.exp ((x : ℂ) * batemanPsi a u)) 0 u₀).re))
        (fun k : ℕ ↦
          (1 / Real.sqrt (Real.pi * a * Real.sqrt (1 - a))) *
            pochhammerReal (1 / 2) k * coeffAhatEven a k) N ∧
      Asymptotics.HasPoincareExpansion atTop
        (fun k (x : ℝ) ↦ x ^ (-((k + 1 : ℕ) : ℝ)))
        (fun x : ℝ ↦
          Real.exp (x * saddlePsi a) *
            ((2 / Real.pi) *
              ((∫ u in (0 : ℝ)..(Real.pi / 2), Complex.exp ((x : ℂ) * batemanPsi a (u : ℂ))) -
                Complex.radialPrimitive
                  (fun u ↦ Complex.exp ((x : ℂ) * batemanPsi a u)) 0 u₀).im))
        (fun k : ℕ ↦
          (1 / Real.pi) * (-1 : ℝ) ^ k * (k.factorial : ℝ) * coeffAhatOdd a k) N := by
    intro N hN
    let M : ℕ := 2 * N + 1
    have hM : 1 ≤ M := by omega
    obtain ⟨δ₀, hδ₀_pos, C, hC_nn, hrem⟩ :=
      exists_phase_rem_coeffSaddleNorm (ζ := ζ) hu₀_strip hα_eq hσ_eq hρ_eq hM
    let U : ℝ → ℂ := fun w ↦ u₀ + σ * coeffSaddlePoly ρ M (ζ * (w : ℂ))
    let U' : ℝ → ℂ := fun w ↦ σ * ζ * coeffSaddlePolyDeriv ρ M (ζ * (w : ℂ))
    have hU0 : U 0 = u₀ := by simp [U]
    have hU_cont : Continuous U :=
      continuous_const.add (continuous_const.mul
        ((continuous_coeffSaddlePoly ρ M).comp (continuous_const.mul Complex.continuous_ofReal)))
    have hU'_cont : Continuous U' :=
      continuous_const.mul
        ((continuous_coeffSaddlePolyDeriv ρ M).comp
          (continuous_const.mul Complex.continuous_ofReal))
    have hU_deriv : ∀ w : ℝ, HasDerivAt U (U' w) w := fun w ↦
      (((hasDerivAt_coeffSaddlePoly_comp_mul ρ M ζ w).const_mul σ).const_add u₀).congr_deriv
        (by dsimp [U']; ring)
    have hU'0 : U' 0 = (lam_a : ℂ) := by
      dsimp [U']; rw [mul_zero, coeffSaddlePolyDeriv_zero, mul_one, hσζ_eq]
    have hre_deriv : HasDerivAt (fun w : ℝ ↦ (U w).re) lam_a 0 := by
      simpa [hU'0] using hasDerivAt_re (hU_deriv 0)
    have hU0_re : (U 0).re = 0 := by simp [hU0, u₀]
    obtain ⟨δ₁, hδ₁_pos, hre_pos⟩ :=
      exists_pos_of_hasDerivAt_zero_pos hU0_re hre_deriv hlam_a_pos
    have hU0_im : 0 < (U 0).im := by rw [hU0]; simpa [u₀] using saddleImU0_pos ha0 ha1
    have him_nhds : (fun w : ℝ ↦ (U w).im) ⁻¹' Ioi (0 : ℝ) ∈ 𝓝 (0 : ℝ) :=
      (Complex.continuous_im.comp hU_cont).continuousAt.preimage_mem_nhds (Ioi_mem_nhds hU0_im)
    obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ := Metric.mem_nhds_iff.mp him_nhds
    let δ : ℝ := min (min δ₀ (δ₁ / 2)) (min (δ₂ / 2) (min 1 (1 / (2 * (|C| + 1)))))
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
    have hδ_le_C : δ ≤ 1 / (2 * (|C| + 1)) :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    have hUδ_strip : U δ ∈ stripS :=
      (hrem δ ⟨by linarith only [hδ_pos, hδ₀_pos], hδ_le_δ₀⟩).1
    have hUδ_re_pos : 0 < (U δ).re := hre_pos δ ⟨hδ_pos, hδ_le_δ₁⟩
    have hUδ_re_lt : (U δ).re < Real.pi / 2 := (mem_stripS_iff.mp hUδ_strip).2
    have hUδ_im_pos : 0 < (U δ).im := by
      apply hδ₂_sub
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
      exact hδ_lt_δ₂
    let Ψ : ℝ → ℂ := fun w ↦ batemanPsi a (U w) + (saddlePsi a : ℂ)
    have hΨ_cont : ContinuousOn Ψ (Icc 0 δ) := by
      have htan : ContinuousOn (fun w : ℝ ↦ Complex.tan (U w)) (Icc 0 δ) :=
        differentiableOn_tan_stripS.continuousOn.comp hU_cont.continuousOn
          fun w hw ↦ (hrem w ⟨by linarith only [hw.1, hδ₀_pos], hw.2.trans hδ_le_δ₀⟩).1
      have hfun : Ψ = fun w : ℝ ↦
          Complex.I * (Complex.tan (U w) - (a : ℂ) * U w) + (saddlePsi a : ℂ) := by
        ext w; dsimp [Ψ]; rw [batemanPsi_def]
      rw [hfun]
      exact (continuousOn_const.mul
        (htan.sub (continuousOn_const.mul hU_cont.continuousOn))).add continuousOn_const
    have hΨ_eq : ∀ w : ℝ,
        Ψ w + (w ^ 2 : ℂ) =
          Complex.I *
            (Complex.tan (U w) - Complex.tan u₀ - α * (U w - u₀) -
              α * σ * (ζ * (w : ℂ)) ^ 2) := by
      intro w
      have hpsi0 : (saddlePsi a : ℂ) = -batemanPsi a u₀ := by
        dsimp [u₀]; rw [batemanPsi_saddleImU0 ha0, Complex.ofReal_neg, neg_neg]
      dsimp [Ψ, α]
      rw [hpsi0, batemanPsi_def, batemanPsi_def, mul_pow ζ (w : ℂ) 2]
      calc Complex.I * (Complex.tan (U w) - (a : ℂ) * U w) +
              -(Complex.I * (Complex.tan u₀ - (a : ℂ) * u₀)) + (w : ℂ) ^ 2
          = Complex.I * (Complex.tan (U w) - Complex.tan u₀ - (a : ℂ) * (U w - u₀)) -
              (Complex.I * ((a : ℂ) * σ * ζ ^ 2)) * (w : ℂ) ^ 2 := by
            rw [hquad_coeff]; ring
        _ = Complex.I *
              (Complex.tan (U w) - Complex.tan u₀ - (a : ℂ) * (U w - u₀) -
                (a : ℂ) * σ * (ζ ^ 2 * (w : ℂ) ^ 2)) := by ring
    have hΨ_rem : ∀ w ∈ Icc 0 δ, ‖Ψ w + (w ^ 2 : ℂ)‖ ≤ C * w ^ (M + 3) := by
      intro w hw
      have h1 := (hrem w ⟨by linarith only [hw.1, hδ₀_pos], hw.2.trans hδ_le_δ₀⟩).2
      rw [abs_of_nonneg hw.1] at h1
      rw [hΨ_eq w, norm_mul, Complex.norm_I, one_mul]
      exact h1
    have hΨ_half : ∀ w ∈ Icc 0 δ, C * w ^ (M + 3) ≤ (1 / 2 : ℝ) * w ^ 2 :=
      fun w hw ↦ mul_pow_le_half_pow (p := 2) (M := M + 3) (by omega) hδ_le_one hδ_le_C hw.1 hw.2
    let B : ℝ := (1 / 2 : ℝ) * δ ^ 2
    have hB_pos : 0 < B := by dsimp [B]; positivity
    have hz₁_re : (batemanPsi a (U δ)).re ≤ -(saddlePsi a + B) := by
      have h1 := (hΨ_rem δ ⟨hδ_pos.le, le_rfl⟩).trans (hΨ_half δ ⟨hδ_pos.le, le_rfl⟩)
      have h2 := (Complex.re_le_norm (Ψ δ + ((δ ^ 2 : ℝ) : ℂ))).trans (by
        simpa only [Complex.ofReal_pow] using h1)
      simp only [Ψ, Complex.add_re, Complex.ofReal_re] at h2
      dsimp [B]; linarith only [h2]
    have hvalley : ∀ γ : ℝ,
        (fun x : ℝ ↦
          ((Real.exp (x * saddlePsi a) : ℝ) : ℂ) *
            ((∫ u in (0 : ℝ)..(Real.pi / 2), Complex.exp ((x : ℂ) * batemanPsi a (u : ℂ))) -
              Complex.radialPrimitive
                (fun u ↦ Complex.exp ((x : ℂ) * batemanPsi a u)) 0 (U δ))) =O[atTop]
          (fun x : ℝ ↦ x ^ (-γ)) := by
      intro γ
      have heta : ((U δ).re : ℂ) + ((U δ).im : ℂ) * Complex.I = U δ := Complex.re_add_im (U δ)
      have h1 := norm_integral_Icc_sub_radialPrimitive_isBigO_of_nonneg
        ha0.le hUδ_re_pos.le hUδ_re_lt hUδ_im_pos (by rw [heta]; exact hz₁_re)
      rw [heta, Asymptotics.isBigO_iff] at h1
      obtain ⟨K, hK⟩ := h1
      have h2 :
          (fun x : ℝ ↦
            ((Real.exp (x * saddlePsi a) : ℝ) : ℂ) *
              ((∫ u in (0 : ℝ)..(Real.pi / 2), Complex.exp ((x : ℂ) * batemanPsi a (u : ℂ))) -
                Complex.radialPrimitive
                  (fun u ↦ Complex.exp ((x : ℂ) * batemanPsi a u)) 0 (U δ))) =O[atTop]
            (fun x : ℝ ↦ Real.exp (-B * x)) := by
        rw [Asymptotics.isBigO_iff]
        refine ⟨K, hK.mono fun x hx ↦ ?_⟩
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          Real.norm_of_nonneg (Real.exp_pos _).le]
        rw [Real.norm_of_nonneg (Real.exp_pos _).le] at hx
        calc Real.exp (x * saddlePsi a) *
                ‖(∫ u in (0 : ℝ)..(Real.pi / 2), Complex.exp ((x : ℂ) * batemanPsi a (u : ℂ))) -
                  Complex.radialPrimitive
                    (fun u ↦ Complex.exp ((x : ℂ) * batemanPsi a u)) 0 (U δ)‖
            ≤ Real.exp (x * saddlePsi a) * (K * Real.exp (-(saddlePsi a + B) * x)) :=
              mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le
          _ = K * (Real.exp (x * saddlePsi a) * Real.exp (-(saddlePsi a + B) * x)) := by ring
          _ = K * Real.exp (-B * x) := by rw [← Real.exp_add]; congr 2; ring
      exact h2.trans (isBigO_exp_neg_mul_rpow_neg hB_pos γ)
    have hcurve_eq : ∀ x : ℝ,
        ((Real.exp (x * saddlePsi a) : ℝ) : ℂ) *
          (Complex.radialPrimitive
            (fun u ↦ Complex.exp ((x : ℂ) * batemanPsi a u)) 0 (U δ) -
          Complex.radialPrimitive
            (fun u ↦ Complex.exp ((x : ℂ) * batemanPsi a u)) 0 u₀) =
          ∫ w in (0 : ℝ)..δ, Complex.exp ((x : ℂ) * Ψ w) * U' w := by
      intro x
      have hcurve := integral_curve_eq_radialPrimitive_sub
        (differentiableOn_exp_mul_batemanPsi a x) (α := 0) (β := δ)
        (fun w hw ↦ by
          rw [Set.uIcc_of_le hδ_pos.le] at hw
          exact (hrem w ⟨by linarith only [hw.1, hδ₀_pos], hw.2.trans hδ_le_δ₀⟩).1)
        (fun w _ ↦ hU_deriv w) hU'_cont.continuousOn
      rw [hU0] at hcurve
      rw [← hcurve, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun w _ ↦ ?_
      dsimp [Ψ]
      rw [Complex.ofReal_exp, Complex.ofReal_mul, mul_add (x : ℂ), Complex.exp_add]
      ring
    have hU'_split : ∀ w : ℝ,
        U' w =
          ((∑ k ∈ Finset.range (N + 1),
              (lam_a * coeffAhatEven a k) * w ^ (2 * k) : ℝ) : ℂ) +
            Complex.I *
              ((∑ k ∈ Finset.range (N + 1),
                  ((-1 : ℝ) ^ k * coeffAhatOdd a k) * w ^ (2 * k + 1) : ℝ) : ℂ) := by
      intro w
      dsimp [U']
      rw [hσζ_eq, coeffSaddlePolyDeriv_def]
      let d : ℕ → ℝ := fun j ↦ lam_a * coeffSaddleNorm ρ j * r_a ^ j
      have hsum_d :
          (lam_a : ℂ) *
              (∑ j ∈ Finset.range (M + 1), (coeffSaddleNorm ρ j : ℂ) * (ζ * (w : ℂ)) ^ j) =
            ∑ j ∈ Finset.range (2 * N + 2), (d j : ℂ) * (Complex.I * (w : ℂ)) ^ j := by
        rw [Finset.mul_sum, show M + 1 = 2 * N + 2 by omega]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [d, ζ]
        rw [show Complex.I * (r_a : ℂ) * (w : ℂ) = (r_a : ℂ) * (Complex.I * (w : ℂ)) by ring,
          mul_pow (r_a : ℂ) (Complex.I * (w : ℂ)) j]
        push_cast; ring
      rw [hsum_d, sum_range_mul_I_pow N d w]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp [d, ρ]; rw [coeffAhatEven_def, pow_mul r_a 2 k, hr_a_sq]; dsimp [s1a]; ring
      · congr 2
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp [d, ρ]
        rw [coeffAhatOdd_def, pow_add r_a (2 * k) 1, pow_mul r_a 2 k, hr_a_sq, pow_one, ← hlam_eq]
        have hcancel : s1a ^ k / a ^ (k + 1) = (r_a / s1a) * ((s1a / a) ^ k * r_a) := by
          calc s1a ^ k / a ^ (k + 1)
              = (s1a ^ k / a ^ k) * ((s1a / a) / s1a) := by
                rw [pow_succ a k]; field_simp [ha0.ne', hs1a_pos.ne']
            _ = (r_a / s1a) * ((s1a / a) ^ k * r_a) := by
                rw [← div_pow, ← hr_a_sq]; ring
        dsimp [s1a] at hcancel ⊢
        rw [hcancel]; ring
    have hphase_diff : ∀ γ : ℝ, γ ≤ (((M + 3 : ℕ) : ℝ) + 1) / (2 : ℝ) - 1 →
        (fun x : ℝ ↦
          ((Real.exp (x * saddlePsi a) : ℝ) : ℂ) *
            ((∫ u in (0 : ℝ)..(Real.pi / 2), Complex.exp ((x : ℂ) * batemanPsi a (u : ℂ))) -
              Complex.radialPrimitive
                (fun u ↦ Complex.exp ((x : ℂ) * batemanPsi a u)) 0 u₀) -
            ∫ w in (0 : ℝ)..δ,
              ((Real.exp (-(x * w ^ 2)) : ℝ) : ℂ) * U' w) =O[atTop]
          (fun x : ℝ ↦ x ^ (-γ)) := by
      intro γ hγ
      have h1 := hvalley γ
      have h2 := intervalIntegral_exp_phase_sub_exp_neg_pow_isBigO (p := 2) (M := M + 3)
        (by norm_num : 0 < 2) hδ_pos hγ hΨ_cont hU'_cont.continuousOn hΨ_rem hΨ_half
      refine (h1.add h2).congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
      dsimp only
      have hint1 : IntervalIntegrable
          (fun w : ℝ ↦ Complex.exp ((x : ℂ) * Ψ w) * U' w) volume 0 δ :=
        ((Complex.continuous_exp.comp_continuousOn
          (continuousOn_const.mul hΨ_cont)).mul
          hU'_cont.continuousOn).intervalIntegrable_of_Icc hδ_pos.le
      have hint2 : IntervalIntegrable
          (fun w : ℝ ↦ ((Real.exp (-(x * w ^ 2)) : ℝ) : ℂ) * U' w) volume 0 δ :=
        ((Complex.continuous_ofReal.comp
          (Real.continuous_exp.comp
            (continuous_const.mul (continuous_pow 2)).neg)).mul hU'_cont).intervalIntegrable 0 δ
      have hsub := intervalIntegral.integral_sub hint1 hint2
      simp_rw [← sub_mul] at hsub
      rw [hsub, ← hcurve_eq x]; ring
    have hint_split : ∀ x : ℝ,
        (∫ w in (0 : ℝ)..δ, ((Real.exp (-(x * w ^ 2)) : ℝ) : ℂ) * U' w) =
          (∫ w in (0 : ℝ)..δ,
            ((Real.exp (-(x * w ^ 2)) : ℝ) : ℂ) *
              ∑ k ∈ Finset.range (N + 1),
                ((lam_a * coeffAhatEven a k : ℝ) : ℂ) * (w : ℂ) ^ (0 + 2 * k)) +
          Complex.I *
            (∫ w in (0 : ℝ)..δ,
              ((Real.exp (-(x * w ^ 2)) : ℝ) : ℂ) *
                ∑ k ∈ Finset.range (N + 1),
                  (((-1 : ℝ) ^ k * coeffAhatOdd a k : ℝ) : ℂ) * (w : ℂ) ^ (1 + 2 * k)) := by
      intro x
      have hcont_re : Continuous (fun w : ℝ ↦
          ((Real.exp (-(x * w ^ 2)) : ℝ) : ℂ) *
            ∑ k ∈ Finset.range (N + 1),
              ((lam_a * coeffAhatEven a k : ℝ) : ℂ) * (w : ℂ) ^ (0 + 2 * k)) := by fun_prop
      have hcont_im : Continuous (fun w : ℝ ↦
          Complex.I *
            (((Real.exp (-(x * w ^ 2)) : ℝ) : ℂ) *
              ∑ k ∈ Finset.range (N + 1),
                (((-1 : ℝ) ^ k * coeffAhatOdd a k : ℝ) : ℂ) * (w : ℂ) ^ (1 + 2 * k))) := by
        fun_prop
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hcont_re.intervalIntegrable 0 δ)
          (hcont_im.intervalIntegrable 0 δ)]
      refine intervalIntegral.integral_congr fun w _ ↦ ?_
      rw [hU'_split w]; push_cast; simp_rw [zero_add, add_comm 1 (2 * _)]; ring
    have him_re : ∀ (r : ℕ) (d : ℕ → ℝ) (x : ℝ),
        (∫ w in (0 : ℝ)..δ,
          ((Real.exp (-(x * w ^ 2)) : ℝ) : ℂ) *
            ∑ k ∈ Finset.range (N + 1), (d k : ℂ) * (w : ℂ) ^ (r + 2 * k)).im = 0 := by
      intro r d x
      have hcongr :
          (∫ w in (0 : ℝ)..δ,
            ((Real.exp (-(x * w ^ 2)) : ℝ) : ℂ) *
              ∑ k ∈ Finset.range (N + 1), (d k : ℂ) * (w : ℂ) ^ (r + 2 * k)) =
            ∫ w in (0 : ℝ)..δ,
              ((Real.exp (-(x * w ^ 2)) *
                ∑ k ∈ Finset.range (N + 1), d k * w ^ (r + 2 * k) : ℝ) : ℂ) :=
        intervalIntegral.integral_congr fun w _ ↦ by push_cast; rfl
      rw [hcongr, intervalIntegral.integral_ofReal, Complex.ofReal_im]
    constructor
    · rw [Asymptotics.hasPoincareExpansion_iff]
      let γ₁ : ℝ := ((2 * N + 1 : ℕ) : ℝ) / 2
      have hγ₁ : γ₁ ≤ (((M + 3 : ℕ) : ℝ) + 1) / (2 : ℝ) - 1 := by
        dsimp [γ₁, M]; push_cast; linarith
      have hdiff1 := hphase_diff γ₁ hγ₁
      have hgauss1 := intervalIntegral_exp_neg_mul_sq_sum_sub_isBigO 0 N hδ_pos
        (fun k ↦ ((lam_a * coeffAhatEven a k : ℝ) : ℂ))
      rw [Asymptotics.isBigO_iff] at hdiff1 hgauss1 ⊢
      obtain ⟨K₁, hK₁⟩ := hdiff1
      obtain ⟨K₂, hK₂⟩ := hgauss1
      refine ⟨(2 / Real.pi) * (K₁ + K₂), (hK₁.and hK₂).mono fun x ⟨hx₁, hx₂⟩ ↦ ?_⟩
      have hre_int :
          (∫ w in (0 : ℝ)..δ, ((Real.exp (-(x * w ^ 2)) : ℝ) : ℂ) * U' w).re =
            (∫ w in (0 : ℝ)..δ,
              ((Real.exp (-(x * w ^ 2)) : ℝ) : ℂ) *
                ∑ k ∈ Finset.range (N + 1),
                  ((lam_a * coeffAhatEven a k : ℝ) : ℂ) * (w : ℂ) ^ (0 + 2 * k)).re := by
        rw [hint_split x, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          zero_mul, one_mul,
          him_re 1 (fun k ↦ (-1 : ℝ) ^ k * coeffAhatOdd a k) x, sub_zero, add_zero]
      have hre_sum :
          (∑ k ∈ Finset.range N,
            (x ^ (-(((1 + 0 + 2 * k : ℕ) : ℝ) / 2))) •
              ((((1 / 2 : ℝ) * Real.Gamma (((1 + 0 + 2 * k : ℕ) : ℝ) / 2)) : ℝ) •
                ((lam_a * coeffAhatEven a k : ℝ) : ℂ))).re * (2 / Real.pi) =
            ∑ k ∈ Finset.range N,
              (x ^ (-(((2 * k + 1 : ℕ) : ℝ) / 2))) •
                ((1 / Real.sqrt (Real.pi * a * Real.sqrt (1 - a))) *
                  pochhammerReal (1 / 2) k * coeffAhatEven a k) := by
        rw [Complex.re_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hidx1 : ((1 + 0 + 2 * k : ℕ) : ℝ) / 2 = ((2 * k + 1 : ℕ) : ℝ) / 2 := by
          push_cast; ring
        have hidx2 : ((2 * k + 1 : ℕ) : ℝ) / 2 = (k : ℝ) + 1 / 2 := by
          push_cast; ring
        have hpi_pos : 0 < Real.pi := Real.pi_pos
        have hsqrt_pi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi_pos).ne'
        have hsqrt_as : Real.sqrt (a * Real.sqrt (1 - a)) ≠ 0 :=
          (Real.sqrt_pos.mpr (mul_pos ha0 hs1a_pos)).ne'
        have hlam_pi :
            (2 / Real.pi) * ((1 / 2 : ℝ) * (Real.sqrt Real.pi * pochhammerReal (1 / 2) k)) *
                lam_a =
              (1 / Real.sqrt (Real.pi * a * Real.sqrt (1 - a))) * pochhammerReal (1 / 2) k := by
          dsimp [lam_a, s1a]
          rw [mul_assoc Real.pi a, Real.sqrt_mul hpi_pos.le]
          field_simp [hpi_pos.ne', hsqrt_pi, hsqrt_as]
          rw [Real.sq_sqrt hpi_pos.le]
        simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, zero_mul, sub_zero, smul_eq_mul]
        rw [hidx1, hidx2, gamma_add_half_eq_sqrt_pi_mul_pochhammerReal k, ← hidx2]
        calc x ^ (-(((2 * k + 1 : ℕ) : ℝ) / 2)) *
                ((1 / 2) * (Real.sqrt Real.pi * pochhammerReal (1 / 2) k) *
                  (lam_a * coeffAhatEven a k)) * (2 / Real.pi)
            = x ^ (-(((2 * k + 1 : ℕ) : ℝ) / 2)) *
                (((2 / Real.pi) *
                  ((1 / 2) * (Real.sqrt Real.pi * pochhammerReal (1 / 2) k)) * lam_a) *
                  coeffAhatEven a k) := by ring
          _ = x ^ (-(((2 * k + 1 : ℕ) : ℝ) / 2)) *
                (1 / Real.sqrt (Real.pi * a * Real.sqrt (1 - a)) *
                  pochhammerReal (1 / 2) k * coeffAhatEven a k) := by rw [hlam_pi]
      have hidxN : ((1 + 0 + 2 * N : ℕ) : ℝ) / 2 = γ₁ := by dsimp [γ₁]; push_cast; ring
      rw [hidxN] at hx₂
      have hre1 := (Complex.abs_re_le_norm _).trans hx₁
      have hre2 := (Complex.abs_re_le_norm _).trans hx₂
      simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero] at hre1 hre2
      rw [hre_int] at hre1
      rw [← hre_sum, Real.norm_eq_abs]
      have h2pi_pos : 0 < 2 / Real.pi := div_pos zero_lt_two Real.pi_pos
      let A₁ : ℝ :=
        Real.exp (x * saddlePsi a) *
          ((∫ u in (0 : ℝ)..(Real.pi / 2), Complex.exp ((x : ℂ) * batemanPsi a (u : ℂ))) -
            Complex.radialPrimitive (fun u ↦ Complex.exp ((x : ℂ) * batemanPsi a u)) 0 u₀).re
      let B₁ : ℝ :=
        (∫ w in (0 : ℝ)..δ,
          ((Real.exp (-(x * w ^ 2)) : ℝ) : ℂ) *
            ∑ k ∈ Finset.range (N + 1),
              ((lam_a * coeffAhatEven a k : ℝ) : ℂ) * (w : ℂ) ^ (0 + 2 * k)).re
      let C₁ : ℝ :=
        (∑ k ∈ Finset.range N,
          (x ^ (-(((1 + 0 + 2 * k : ℕ) : ℝ) / 2))) •
            ((((1 / 2 : ℝ) * Real.Gamma (((1 + 0 + 2 * k : ℕ) : ℝ) / 2)) : ℝ) •
              ((lam_a * coeffAhatEven a k : ℝ) : ℂ))).re
      have hfac :
          Real.exp (x * saddlePsi a) *
              (2 / Real.pi *
                ((∫ u in (0 : ℝ)..(Real.pi / 2), Complex.exp ((x : ℂ) * batemanPsi a (u : ℂ))) -
                  Complex.radialPrimitive
                    (fun u ↦ Complex.exp ((x : ℂ) * batemanPsi a u)) 0 u₀).re) -
            (∑ k ∈ Finset.range N,
              (x ^ (-(((1 + 0 + 2 * k : ℕ) : ℝ) / 2))) •
                ((((1 / 2 : ℝ) * Real.Gamma (((1 + 0 + 2 * k : ℕ) : ℝ) / 2)) : ℝ) •
                  ((lam_a * coeffAhatEven a k : ℝ) : ℂ))).re * (2 / Real.pi) =
          (2 / Real.pi) * ((A₁ - B₁) + (B₁ - C₁)) := by
        dsimp only [A₁, B₁, C₁]; ring
      rw [hfac, abs_mul, abs_of_pos h2pi_pos]
      calc (2 / Real.pi) * |(A₁ - B₁) + (B₁ - C₁)|
          ≤ (2 / Real.pi) * (|A₁ - B₁| + |B₁ - C₁|) :=
            mul_le_mul_of_nonneg_left (abs_add_le _ _) h2pi_pos.le
        _ ≤ (2 / Real.pi) * (K₁ * ‖x ^ (-γ₁)‖ + K₂ * ‖x ^ (-γ₁)‖) :=
            mul_le_mul_of_nonneg_left (add_le_add hre1 hre2) h2pi_pos.le
        _ = 2 / Real.pi * (K₁ + K₂) * ‖x ^ (-(((2 * N + 1 : ℕ) : ℝ) / 2))‖ := by
            dsimp [γ₁]; ring
    · rw [Asymptotics.hasPoincareExpansion_iff]
      let γ₂ : ℝ := ((N + 1 : ℕ) : ℝ)
      have hγ₂ : γ₂ ≤ (((M + 3 : ℕ) : ℝ) + 1) / (2 : ℝ) - 1 := by
        dsimp [γ₂, M]; push_cast; linarith
      have hdiff2 := hphase_diff γ₂ hγ₂
      have hgauss2 := intervalIntegral_exp_neg_mul_sq_sum_sub_isBigO 1 N hδ_pos
        (fun k ↦ (((-1 : ℝ) ^ k * coeffAhatOdd a k : ℝ) : ℂ))
      rw [Asymptotics.isBigO_iff] at hdiff2 hgauss2 ⊢
      obtain ⟨K₁, hK₁⟩ := hdiff2
      obtain ⟨K₂, hK₂⟩ := hgauss2
      refine ⟨(2 / Real.pi) * (K₁ + K₂), (hK₁.and hK₂).mono fun x ⟨hx₁, hx₂⟩ ↦ ?_⟩
      have him_int :
          (∫ w in (0 : ℝ)..δ, ((Real.exp (-(x * w ^ 2)) : ℝ) : ℂ) * U' w).im =
            (∫ w in (0 : ℝ)..δ,
              ((Real.exp (-(x * w ^ 2)) : ℝ) : ℂ) *
                ∑ k ∈ Finset.range (N + 1),
                  (((-1 : ℝ) ^ k * coeffAhatOdd a k : ℝ) : ℂ) * (w : ℂ) ^ (1 + 2 * k)).re := by
        rw [hint_split x, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          zero_mul, one_mul,
          him_re 0 (fun k ↦ lam_a * coeffAhatEven a k) x, zero_add, zero_add]
      have him_sum :
          (∑ k ∈ Finset.range N,
            (x ^ (-(((1 + 1 + 2 * k : ℕ) : ℝ) / 2))) •
              ((((1 / 2 : ℝ) * Real.Gamma (((1 + 1 + 2 * k : ℕ) : ℝ) / 2)) : ℝ) •
                (((-1 : ℝ) ^ k * coeffAhatOdd a k : ℝ) : ℂ))).re * (2 / Real.pi) =
            ∑ k ∈ Finset.range N,
              (x ^ (-((k + 1 : ℕ) : ℝ))) •
                ((1 / Real.pi) * (-1 : ℝ) ^ k * (k.factorial : ℝ) * coeffAhatOdd a k) := by
        rw [Complex.re_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hidx1 : ((1 + 1 + 2 * k : ℕ) : ℝ) / 2 = ((k + 1 : ℕ) : ℝ) := by
          push_cast; ring
        have hidx2 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero, smul_eq_mul]
        rw [hidx1, hidx2, Real.Gamma_nat_eq_factorial k, ← hidx2]; ring
      have hidxN : ((1 + 1 + 2 * N : ℕ) : ℝ) / 2 = γ₂ := by dsimp [γ₂]; push_cast; ring
      rw [hidxN] at hx₂
      have him1 := (Complex.abs_im_le_norm _).trans hx₁
      have hre2 := (Complex.abs_re_le_norm _).trans hx₂
      simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero] at him1
      simp only [Complex.sub_re] at hre2
      rw [him_int] at him1
      rw [← him_sum, Real.norm_eq_abs]
      have h2pi_pos : 0 < 2 / Real.pi := div_pos zero_lt_two Real.pi_pos
      let A₂ : ℝ :=
        Real.exp (x * saddlePsi a) *
          ((∫ u in (0 : ℝ)..(Real.pi / 2), Complex.exp ((x : ℂ) * batemanPsi a (u : ℂ))) -
            Complex.radialPrimitive (fun u ↦ Complex.exp ((x : ℂ) * batemanPsi a u)) 0 u₀).im
      let B₂ : ℝ :=
        (∫ w in (0 : ℝ)..δ,
          ((Real.exp (-(x * w ^ 2)) : ℝ) : ℂ) *
            ∑ k ∈ Finset.range (N + 1),
              (((-1 : ℝ) ^ k * coeffAhatOdd a k : ℝ) : ℂ) * (w : ℂ) ^ (1 + 2 * k)).re
      let C₂ : ℝ :=
        (∑ k ∈ Finset.range N,
          (x ^ (-(((1 + 1 + 2 * k : ℕ) : ℝ) / 2))) •
            ((((1 / 2 : ℝ) * Real.Gamma (((1 + 1 + 2 * k : ℕ) : ℝ) / 2)) : ℝ) •
              (((-1 : ℝ) ^ k * coeffAhatOdd a k : ℝ) : ℂ))).re
      have hfac :
          Real.exp (x * saddlePsi a) *
              (2 / Real.pi *
                ((∫ u in (0 : ℝ)..(Real.pi / 2), Complex.exp ((x : ℂ) * batemanPsi a (u : ℂ))) -
                  Complex.radialPrimitive
                    (fun u ↦ Complex.exp ((x : ℂ) * batemanPsi a u)) 0 u₀).im) -
            (∑ k ∈ Finset.range N,
              (x ^ (-(((1 + 1 + 2 * k : ℕ) : ℝ) / 2))) •
                ((((1 / 2 : ℝ) * Real.Gamma (((1 + 1 + 2 * k : ℕ) : ℝ) / 2)) : ℝ) •
                  (((-1 : ℝ) ^ k * coeffAhatOdd a k : ℝ) : ℂ))).re * (2 / Real.pi) =
          (2 / Real.pi) * ((A₂ - B₂) + (B₂ - C₂)) := by
        dsimp only [A₂, B₂, C₂]; ring
      rw [hfac, abs_mul, abs_of_pos h2pi_pos]
      calc (2 / Real.pi) * |(A₂ - B₂) + (B₂ - C₂)|
          ≤ (2 / Real.pi) * (|A₂ - B₂| + |B₂ - C₂|) :=
            mul_le_mul_of_nonneg_left (abs_add_le _ _) h2pi_pos.le
        _ ≤ (2 / Real.pi) * (K₁ * ‖x ^ (-γ₂)‖ + K₂ * ‖x ^ (-γ₂)‖) :=
            mul_le_mul_of_nonneg_left (add_le_add him1 hre2) h2pi_pos.le
        _ = 2 / Real.pi * (K₁ + K₂) * ‖x ^ (-((N + 1 : ℕ) : ℝ))‖ := by
            dsimp [γ₂]; ring
  have hscale1 :
      Asymptotics.IsAsymptoticScale atTop
        (fun k (x : ℝ) ↦ x ^ (-(((2 * k + 1 : ℕ) : ℝ) / 2))) := by
    have h1 := Asymptotics.isAsymptoticScale_rpow_neg_add_mul_atTop (1 / 2 : ℝ) zero_lt_one
    intro k
    refine (h1 k).congr' (Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
    · exact congrArg (x ^ ·) (by push_cast; ring)
    · exact congrArg (x ^ ·) (by push_cast; ring)
  have hscale2 :
      Asymptotics.IsAsymptoticScale atTop
        (fun k (x : ℝ) ↦ x ^ (-((k + 1 : ℕ) : ℝ))) := by
    have h1 := Asymptotics.isAsymptoticScale_rpow_neg_add_mul_atTop (1 : ℝ) zero_lt_one
    intro k
    refine (h1 k).congr' (Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
    · exact congrArg (x ^ ·) (by push_cast; ring)
    · exact congrArg (x ^ ·) (by push_cast; ring)
  constructor
  · rw [Asymptotics.hasAllOrdersPoincareExpansion_iff]
    intro N
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact (hpos_N 1 le_rfl).1.mono hscale1 (Nat.zero_le 1)
    · exact (hpos_N N hN).1
  · rw [Asymptotics.hasAllOrdersPoincareExpansion_iff]
    intro N
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact (hpos_N 1 le_rfl).2.mono hscale2 (Nat.zero_le 1)
    · exact (hpos_N N hN).2

/-! ### 3. Master Real-Saddle + Imaginary-Axis Expansion ($a > 1$, Sections 2.1 and 3.1) -/

/-- Monotonicity of $y \mapsto a y - \tanh y$ on $\mathbb{R}$ for $a \ge 1$. -/
theorem monotone_mul_sub_tanh {a : ℝ} (ha : 1 ≤ a) :
    Monotone (fun y : ℝ ↦ a * y - Real.tanh y) := by
  have h1 : Monotone (fun y : ℝ ↦ (a - 1) * y) :=
    monotone_id.const_mul (sub_nonneg.mpr ha)
  have h2 : Monotone (fun y : ℝ ↦ y - Real.tanh y) := by
    have hderiv : ∀ y : ℝ, HasDerivAt (fun t : ℝ ↦ t - Real.tanh t) (Real.tanh y ^ 2) y := by
      intro y
      have htan : HasDerivAt Real.tanh ((Real.cosh y ^ 2)⁻¹) y := by
        rw [show Real.tanh = fun t : ℝ ↦ Real.sinh t / Real.cosh t by
          ext t; exact Real.tanh_eq_sinh_div_cosh t]
        refine ((Real.hasDerivAt_sinh y).div (Real.hasDerivAt_cosh y)
          (Real.cosh_pos y).ne').congr_deriv ?_
        have hsq := Real.cosh_sq_sub_sinh_sq y
        have hnum : Real.cosh y * Real.cosh y - Real.sinh y * Real.sinh y = 1 := by
          linarith only [hsq, sq (Real.cosh y), sq (Real.sinh y)]
        rw [hnum, one_div]
      refine ((hasDerivAt_id y).sub htan).congr_deriv ?_
      rw [Real.tanh_eq_sinh_div_cosh, div_pow]
      have hne : Real.cosh y ^ 2 ≠ 0 := (sq_pos_of_pos (Real.cosh_pos y)).ne'
      have hsq := Real.cosh_sq_sub_sinh_sq y
      field_simp [hne]
      linarith only [hsq]
    exact monotone_of_deriv_nonneg (fun y ↦ (hderiv y).differentiableAt)
      (fun y ↦ by rw [(hderiv y).deriv]; exact sq_nonneg _)
  simpa [sub_mul, sub_add_sub_cancel] using h1.add h2

/-- **Master Real-Saddle + Imaginary-Axis Expansion ($a > 1$).** For $a > 1$ and every
$N \in \mathbb{N}$,
$\frac{2}{\pi} \int_0^{\pi/2} \mathrm{e}^{x\psi(a, u)}\,\mathrm{d}u -
\left(\frac{2\,\mathrm{e}^{i\Phi(a, x)}}{\sqrt{\pi a \sqrt{a-1}}}
\sum_{m=0}^{2N-1} i^m \left(\frac{1}{2}\right)_m A_{2m}(a) x^{-(2m+1)/2} -
i \frac{2}{\pi} \sum_{k=0}^{N-1} \frac{(2k)!\,C_k(a)}{((a-1)x)^{2k+1}}\right) =
O(x^{-(4N+1)/2})$ as $x \to +\infty$ (Sections 2.1 and 3.1, Eqs. 2.4, 2.5, 3.1). -/
theorem integral_exp_batemanPsi_gt_one_sub_isBigO {a : ℝ} (ha : 1 < a) (N : ℕ) :
    (fun x : ℝ ↦
      ((2 / Real.pi : ℝ) : ℂ) *
        (∫ u in (0 : ℝ)..(Real.pi / 2), Complex.exp ((x : ℂ) * batemanPsi a (u : ℂ))) -
      (((2 / Real.sqrt (Real.pi * a * Real.sqrt (a - 1)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (saddlePhasePhi a x : ℂ)) *
          ∑ m ∈ Finset.range (2 * N),
            Complex.I ^ m *
              ((pochhammerReal (1 / 2) m * coeffA a m *
                x ^ (-(((2 * m + 1 : ℕ) : ℝ) / 2)) : ℝ) : ℂ) -
        Complex.I * ((2 / Real.pi : ℝ) : ℂ) *
          ∑ k ∈ Finset.range N,
            ((((2 * k).factorial : ℝ) * coeffC a k /
              ((a - 1) * x) ^ (2 * k + 1) : ℝ) : ℂ))) =O[atTop]
      (fun x : ℝ ↦ x ^ (-(((4 * N + 1 : ℕ) : ℝ) / 2))) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have ha1 : 0 < a - 1 := sub_pos.mpr ha
  let sa1 : ℝ := Real.sqrt (a - 1)
  have hsa1_pos : 0 < sa1 := Real.sqrt_pos.mpr ha1
  have hsa1_sq : sa1 ^ 2 = a - 1 := Real.sq_sqrt ha1.le
  let r_a : ℝ := Real.sqrt (sa1 / a)
  have hr_a_pos : 0 < r_a := Real.sqrt_pos.mpr (div_pos hsa1_pos ha0)
  have hr_a_sq : r_a ^ 2 = sa1 / a := Real.sq_sqrt (div_nonneg hsa1_pos.le ha0.le)
  let lam_a : ℝ := 1 / Real.sqrt (a * sa1)
  have hlam_a_pos : 0 < lam_a := div_pos one_pos (Real.sqrt_pos.mpr (mul_pos ha0 hsa1_pos))
  have hlam_eq : r_a / sa1 = lam_a := by
    dsimp [r_a, lam_a]
    rw [Real.sqrt_div hsa1_pos.le, div_div,
      show Real.sqrt sa1 / (Real.sqrt a * sa1) = 1 / (Real.sqrt a * Real.sqrt sa1) by
        rw [div_eq_div_iff (mul_ne_zero (Real.sqrt_pos.mpr ha0).ne' hsa1_pos.ne')
          (mul_ne_zero (Real.sqrt_pos.mpr ha0).ne' (Real.sqrt_pos.mpr hsa1_pos).ne')]
        linear_combination Real.sqrt a * Real.sq_sqrt hsa1_pos.le,
      ← Real.sqrt_mul ha0.le]
  let ω : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ) * (1 + Complex.I)
  have hω_sq : ω ^ 2 = Complex.I := by
    dsimp [ω]; rw [mul_pow, ← Complex.ofReal_pow, div_pow, one_pow, Real.sq_sqrt zero_le_two]
    push_cast; linear_combination ((1 / 2 : ℂ)) * Complex.I_sq
  have hω_exp : ω = Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) := by
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hsqrt2 : (1 / Real.sqrt 2 : ℝ) = Real.sqrt 2 / 2 := by
      rw [div_eq_div_iff (Real.sqrt_pos.mpr zero_lt_two).ne' two_ne_zero]
      linear_combination -Real.sq_sqrt zero_le_two
    dsimp [ω]; rw [hsqrt2]; push_cast; ring
  let u₀ : ℂ := (saddleU0 a : ℂ)
  have hu₀_Ioo : saddleU0 a ∈ Ioo (0 : ℝ) (Real.pi / 2) := saddleU0_mem_Ioo ha
  have hu₀_strip : u₀ ∈ stripS := by
    rw [mem_stripS_iff]; simp only [u₀, Complex.ofReal_re]
    exact ⟨by linarith only [hu₀_Ioo.1, Real.pi_pos], hu₀_Ioo.2⟩
  have htan_u₀ : Complex.tan u₀ = (sa1 : ℂ) := by
    dsimp [u₀, sa1]; rw [← Complex.ofReal_tan, tan_saddleU0]
  let α : ℂ := (a : ℂ)
  let σ : ℂ := 1 / (sa1 : ℂ)
  let ζ : ℂ := ω * (r_a : ℂ)
  let ρ : ℝ := a / (2 * (a - 1))
  have hsa1_c_ne : (sa1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsa1_pos.ne'
  have ha_c_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha0.ne'
  have ha1_c_ne : ((a - 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha1.ne'
  have hα_eq : 1 + Complex.tan u₀ ^ 2 = α := by
    rw [htan_u₀, ← Complex.ofReal_pow, hsa1_sq]; dsimp [α]; push_cast; ring
  have hσ_eq : Complex.tan u₀ * σ = 1 := by
    rw [htan_u₀]; dsimp [σ]; exact mul_one_div_cancel hsa1_c_ne
  have hρ_eq : (ρ : ℂ) = (1 / 2 : ℂ) * α * σ ^ 2 := by
    dsimp [ρ, α, σ]; rw [div_pow, one_pow, ← Complex.ofReal_pow, hsa1_sq]
    push_cast; field_simp [ha1_c_ne]
  have hσζ_eq : σ * ζ = (lam_a : ℂ) * ω := by
    dsimp [σ, ζ]; rw [← hlam_eq, Complex.ofReal_div]; ring
  have hquad_coeff : Complex.I * (α * σ * ζ ^ 2) = -1 := by
    dsimp [α, σ, ζ]; rw [mul_pow, hω_sq, ← Complex.ofReal_pow, hr_a_sq, Complex.ofReal_div]
    calc Complex.I * ((a : ℂ) * (1 / (sa1 : ℂ)) * (Complex.I * ((sa1 : ℂ) / (a : ℂ))))
        = (Complex.I ^ 2) * (((a : ℂ) * (sa1 : ℂ)) / ((sa1 : ℂ) * (a : ℂ))) := by ring
      _ = -1 := by
          rw [Complex.I_sq, mul_comm (sa1 : ℂ) (a : ℂ),
            div_self (mul_ne_zero ha_c_ne hsa1_c_ne), mul_one]
  let K : ℕ := 2 * N + 1
  let M : ℕ := 2 * K
  have hM : 1 ≤ M := by omega
  obtain ⟨δ₀, hδ₀_pos, C, hC_nn, hrem⟩ :=
    exists_phase_rem_coeffSaddleNorm (ζ := ζ) hu₀_strip hα_eq hσ_eq hρ_eq hM
  let U : ℝ → ℂ := fun w ↦ u₀ + σ * coeffSaddlePoly ρ M (ζ * (w : ℂ))
  let U' : ℝ → ℂ := fun w ↦ σ * ζ * coeffSaddlePolyDeriv ρ M (ζ * (w : ℂ))
  have hU0 : U 0 = u₀ := by simp [U]
  have hU_cont : Continuous U :=
    continuous_const.add (continuous_const.mul
      ((continuous_coeffSaddlePoly ρ M).comp (continuous_const.mul Complex.continuous_ofReal)))
  have hU'_cont : Continuous U' :=
    continuous_const.mul
      ((continuous_coeffSaddlePolyDeriv ρ M).comp
        (continuous_const.mul Complex.continuous_ofReal))
  have hU_deriv : ∀ w : ℝ, HasDerivAt U (U' w) w := fun w ↦
    (((hasDerivAt_coeffSaddlePoly_comp_mul ρ M ζ w).const_mul σ).const_add u₀).congr_deriv
      (by dsimp [U']; ring)
  have hU'0 : U' 0 = (lam_a : ℂ) * ω := by
    dsimp [U']; rw [mul_zero, coeffSaddlePolyDeriv_zero, mul_one, hσζ_eq]
  have him_U'0 : 0 < (U' 0).im := by
    rw [hU'0]; dsimp [ω]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.add_im, Complex.one_im, Complex.I_im, Complex.add_re, Complex.one_re, Complex.I_re]
    positivity
  have him_pos_deriv : HasDerivAt (fun w : ℝ ↦ (U w).im) (U' 0).im 0 :=
    hasDerivAt_im (hU_deriv 0)
  have him_neg_deriv : HasDerivAt (fun w : ℝ ↦ -(U (-w)).im) (U' 0).im 0 :=
    hasDerivAt_neg_comp_im (hU_deriv 0)
  have hU0_im : (U 0).im = 0 := by simp [hU0, u₀]
  obtain ⟨δ₁, hδ₁_pos, him_pos⟩ :=
    exists_pos_of_hasDerivAt_zero_pos hU0_im him_pos_deriv him_U'0
  obtain ⟨δ₂, hδ₂_pos, him_neg⟩ :=
    exists_pos_of_hasDerivAt_zero_pos (by simp [hU0_im]) him_neg_deriv him_U'0
  have hre_nhds : (fun w : ℝ ↦ (U w).re) ⁻¹' Ioo (0 : ℝ) (Real.pi / 2) ∈ 𝓝 (0 : ℝ) := by
    refine (Complex.continuous_re.comp hU_cont).continuousAt.preimage_mem_nhds ?_
    dsimp only [Function.comp_def]; rw [hU0]
    simpa [u₀] using Ioo_mem_nhds hu₀_Ioo.1 hu₀_Ioo.2
  obtain ⟨δ₃, hδ₃_pos, hδ₃_sub⟩ := Metric.mem_nhds_iff.mp hre_nhds
  let δ : ℝ :=
    min (min δ₀ (min (δ₁ / 2) (δ₂ / 2))) (min (δ₃ / 2) (min 1 (1 / (2 * (|C| + 1)))))
  have hδ_pos : 0 < δ :=
    lt_min (lt_min hδ₀_pos (lt_min (half_pos hδ₁_pos) (half_pos hδ₂_pos)))
      (lt_min (half_pos hδ₃_pos) (lt_min zero_lt_one (div_pos one_pos (by positivity))))
  have hδ_le_δ₀ : δ ≤ δ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_le_δ₁ : δ ≤ δ₁ :=
    (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)).trans
      (half_lt_self hδ₁_pos).le
  have hδ_le_δ₂ : δ ≤ δ₂ :=
    (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
      (half_lt_self hδ₂_pos).le
  have hδ_lt_δ₃ : δ < δ₃ :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ₃_pos)
  have hδ_le_one : δ ≤ 1 :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hδ_le_C : δ ≤ 1 / (2 * (|C| + 1)) :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hUδ_re_Ioo : (U δ).re ∈ Ioo (0 : ℝ) (Real.pi / 2) := by
    apply hδ₃_sub; rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ_pos]; exact hδ_lt_δ₃
  have hU_negδ_re_Ioo : (U (-δ)).re ∈ Ioo (0 : ℝ) (Real.pi / 2) := by
    apply hδ₃_sub
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hδ_pos]; exact hδ_lt_δ₃
  have hUδ_im_pos : 0 < (U δ).im := him_pos δ ⟨hδ_pos, hδ_le_δ₁⟩
  have hU_negδ_im_neg : (U (-δ)).im < 0 := neg_pos.mp (him_neg δ ⟨hδ_pos, hδ_le_δ₂⟩)
  let Ψ : ℝ → ℂ := fun w ↦ batemanPsi a (U w) - Complex.I * (saddlePhi0 a : ℂ)
  have hΨ_cont : ContinuousOn Ψ (Icc (-δ) δ) := by
    have htan : ContinuousOn (fun w : ℝ ↦ Complex.tan (U w)) (Icc (-δ) δ) :=
      differentiableOn_tan_stripS.continuousOn.comp hU_cont.continuousOn
        fun w hw ↦ (hrem w ⟨(neg_le_neg hδ_le_δ₀).trans hw.1, hw.2.trans hδ_le_δ₀⟩).1
    have hfun : Ψ = fun w : ℝ ↦
        Complex.I * (Complex.tan (U w) - (a : ℂ) * U w) - Complex.I * (saddlePhi0 a : ℂ) := by
      ext w; dsimp [Ψ]; rw [batemanPsi_def]
    rw [hfun]
    exact (continuousOn_const.mul
      (htan.sub (continuousOn_const.mul hU_cont.continuousOn))).sub continuousOn_const
  have hΨ_eq : ∀ w : ℝ,
      Ψ w + ((w : ℂ) ^ 2) =
        Complex.I *
          (Complex.tan (U w) - Complex.tan u₀ - α * (U w - u₀) -
            α * σ * (ζ * (w : ℂ)) ^ 2) := by
    intro w
    have hphi0 : (saddlePhi0 a : ℂ) = Complex.tan u₀ - (a : ℂ) * u₀ := by
      rw [htan_u₀]; dsimp [u₀, sa1]; rw [saddlePhi0_def, saddleU0_def]; push_cast; ring
    dsimp [Ψ, α]
    rw [batemanPsi_def, hphi0, mul_pow ζ (w : ℂ) 2]
    calc Complex.I * (Complex.tan (U w) - (a : ℂ) * U w) -
            Complex.I * (Complex.tan u₀ - (a : ℂ) * u₀) + (w : ℂ) ^ 2
        = Complex.I * (Complex.tan (U w) - Complex.tan u₀ - (a : ℂ) * (U w - u₀)) -
            (Complex.I * ((a : ℂ) * σ * ζ ^ 2)) * (w : ℂ) ^ 2 := by
          rw [hquad_coeff]; ring
      _ = Complex.I *
            (Complex.tan (U w) - Complex.tan u₀ - (a : ℂ) * (U w - u₀) -
              (a : ℂ) * σ * (ζ ^ 2 * (w : ℂ) ^ 2)) := by ring
  have hΨ_rem_abs : ∀ w ∈ Icc (-δ) δ, ‖Ψ w + ((w : ℂ) ^ 2)‖ ≤ C * |w| ^ (M + 3) := by
    intro w hw
    have h1 := (hrem w ⟨(neg_le_neg hδ_le_δ₀).trans hw.1, hw.2.trans hδ_le_δ₀⟩).2
    rw [hΨ_eq w, norm_mul, Complex.norm_I, one_mul]; exact h1
  let B : ℝ := (1 / 2 : ℝ) * δ ^ 2
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hΨ_re_le : ∀ w ∈ Icc (-δ) δ, (batemanPsi a (U w)).re ≤ -(1 / 2 : ℝ) * w ^ 2 := by
    intro w hw
    have hw_abs : |w| ≤ δ := abs_le.mpr hw
    have h1 := (hΨ_rem_abs w hw).trans
      (mul_pow_le_half_pow (p := 2) (M := M + 3) (by omega) hδ_le_one hδ_le_C
        (abs_nonneg w) hw_abs)
    rw [sq_abs] at h1
    have h2 := (Complex.re_le_norm (Ψ w + ((w ^ 2 : ℝ) : ℂ))).trans (by
      simpa only [Complex.ofReal_pow] using h1)
    simp only [Ψ, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul] at h2
    linarith only [h2]
  have hz₁_re : (batemanPsi a (U δ)).re ≤ -B := by
    simpa [B] using hΨ_re_le δ ⟨by linarith only [hδ_pos], le_rfl⟩
  have hz_neg₁_re : (batemanPsi a (U (-δ))).re ≤ -B := by
    simpa [B] using hΨ_re_le (-δ) ⟨le_rfl, by linarith only [hδ_pos]⟩
  let γN : ℝ := ((4 * N + 1 : ℕ) : ℝ) / 2
  have hpiece3 :
      (fun x : ℝ ↦
        (∫ u in (0 : ℝ)..(Real.pi / 2), Complex.exp ((x : ℂ) * batemanPsi a (u : ℂ))) -
          Complex.radialPrimitive
            (fun u ↦ Complex.exp ((x : ℂ) * batemanPsi a u)) 0 (U δ)) =O[atTop]
        (fun x : ℝ ↦ x ^ (-γN)) := by
    have heta : ((U δ).re : ℂ) + ((U δ).im : ℂ) * Complex.I = U δ := Complex.re_add_im (U δ)
    have h1 := norm_integral_Icc_sub_radialPrimitive_isBigO_of_nonneg
      ha0.le hUδ_re_Ioo.1.le hUδ_re_Ioo.2 hUδ_im_pos (by rw [heta]; exact hz₁_re)
    rw [heta] at h1
    exact h1.trans (isBigO_exp_neg_mul_rpow_neg hB_pos γN)
  let y₀ : ℝ := -(U (-δ)).im
  have hy₀_pos : 0 < y₀ := neg_pos.mpr hU_negδ_im_neg
  have hpiece1_hop :
      (fun x : ℝ ↦
        Complex.radialPrimitive
          (fun u ↦ Complex.exp ((x : ℂ) * batemanPsi a u)) 0 (U (-δ)) -
        Complex.radialPrimitive
          (fun u ↦ Complex.exp ((x : ℂ) * batemanPsi a u)) 0
          (((-y₀ : ℝ) : ℂ) * Complex.I)) =O[atTop]
        (fun x : ℝ ↦ x ^ (-γN)) := by
    have h1 :
        (fun x : ℝ ↦
          Complex.radialPrimitive
            (fun u ↦ Complex.exp ((x : ℂ) * batemanPsi a u)) 0 (U (-δ)) -
          Complex.radialPrimitive
            (fun u ↦ Complex.exp ((x : ℂ) * batemanPsi a u)) 0
            (((-y₀ : ℝ) : ℂ) * Complex.I)) =O[atTop]
          (fun x : ℝ ↦ Real.exp (-B * x)) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨‖U (-δ) - ((-y₀ : ℝ) : ℂ) * Complex.I‖,
        (eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_⟩
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm ‖U (-δ) - _‖]
      have hz0_strip : ((-y₀ : ℝ) : ℂ) * Complex.I ∈ stripS := by
        rw [mem_stripS_iff]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
          Complex.I_im, mul_zero]
        exact ⟨by linarith only [Real.pi_pos], by linarith only [Real.pi_pos]⟩
      have hU_negδ_strip : U (-δ) ∈ stripS :=
        (hrem (-δ) ⟨neg_le_neg hδ_le_δ₀, by linarith only [hδ_pos, hδ₀_pos]⟩).1
      refine norm_radialPrimitive_sub_le (differentiableOn_exp_mul_batemanPsi a x)
        hz0_strip hU_negδ_strip fun t ht ↦ ?_
      have hpt :
          ((-y₀ : ℝ) : ℂ) * Complex.I + (t : ℂ) * (U (-δ) - ((-y₀ : ℝ) : ℂ) * Complex.I) =
            ((t * (U (-δ)).re : ℝ) : ℂ) + (((U (-δ)).im : ℝ) : ℂ) * Complex.I := by
        have hU_eq : U (-δ) = ((U (-δ)).re : ℂ) + ((U (-δ)).im : ℂ) * Complex.I :=
          (Complex.re_add_im (U (-δ))).symm
        dsimp [y₀]
        conv_lhs => enter [2, 2, 1]; rw [hU_eq]
        push_cast; ring
      rw [hpt, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, Real.exp_le_exp]
      have ht_re_nn : 0 ≤ t * (U (-δ)).re := mul_nonneg ht.1 hU_negδ_re_Ioo.1.le
      have ht_re_le : t * (U (-δ)).re ≤ (U (-δ)).re := by
        calc t * (U (-δ)).re ≤ 1 * (U (-δ)).re :=
              mul_le_mul_of_nonneg_right ht.2 hU_negδ_re_Ioo.1.le
          _ = (U (-δ)).re := one_mul _
      have hre_mono := batemanPsi_re_le_of_le_of_neg a ht_re_nn ht_re_le
        hU_negδ_re_Ioo.2.le hU_negδ_im_neg
      rw [Complex.re_add_im (U (-δ))] at hre_mono
      simpa only [mul_comm x] using
        mul_le_mul_of_nonneg_left (hre_mono.trans hz_neg₁_re) hx.le
    exact h1.trans (isBigO_exp_neg_mul_rpow_neg hB_pos γN)
  have hpiece1_im :
      (fun x : ℝ ↦
        Complex.radialPrimitive
          (fun u ↦ Complex.exp ((x : ℂ) * batemanPsi a u)) 0
          (((-y₀ : ℝ) : ℂ) * Complex.I) -
        (-Complex.I *
          ∑ k ∈ Finset.range N,
            ((((2 * k).factorial : ℝ) * coeffC a k /
              ((a - 1) * x) ^ (2 * k + 1) : ℝ) : ℂ))) =O[atTop]
        (fun x : ℝ ↦ x ^ (-γN)) := by
    have hmono : MonotoneOn (fun y : ℝ ↦ (-1 : ℝ) * (Real.tanh y - a * y)) (Icc 0 y₀) := by
      have hfun : (fun y : ℝ ↦ (-1 : ℝ) * (Real.tanh y - a * y)) =
          fun y : ℝ ↦ a * y - Real.tanh y := by ext y; ring
      rw [hfun]; exact (monotone_mul_sub_tanh ha.le).monotoneOn (Icc 0 y₀)
    have h1 := integral_exp_tanh_sub_isBigO (a := a) (s := -1) (y₀ := y₀)
      (by linarith only [ha1] : 0 < (-1 : ℝ) * (1 - a)) hy₀_pos hmono N
    have hscale_le :
        (fun x : ℝ ↦ x ^ (-((2 * N + 1 : ℕ) : ℝ))) =O[atTop]
          (fun x : ℝ ↦ x ^ (-γN)) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨1, (eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ ?_⟩
      have hx_pos : 0 < x := zero_lt_one.trans_le hx
      rw [one_mul, Real.norm_of_nonneg (Real.rpow_pos_of_pos hx_pos _).le,
        Real.norm_of_nonneg (Real.rpow_pos_of_pos hx_pos _).le]
      refine Real.rpow_le_rpow_of_exponent_le hx ?_
      dsimp [γN]; push_cast; linarith
    have h2 := h1.trans hscale_le
    rw [Asymptotics.isBigO_iff] at h2 ⊢
    obtain ⟨K₀, hK₀⟩ := h2
    refine ⟨K₀, hK₀.mono fun x hx ↦ ?_⟩
    have hint_neg :
        (∫ η in (0 : ℝ)..(-y₀), Real.exp (x * (a * η - Real.tanh η))) =
          -(∫ η in (0 : ℝ)..y₀, Real.exp (-(x * ((-1 : ℝ) * (Real.tanh η - a * η))))) := by
      have hcomp := intervalIntegral.integral_comp_neg
        (fun η : ℝ ↦ Real.exp (x * (a * η - Real.tanh η))) (a := 0) (b := y₀)
      rw [neg_zero] at hcomp
      rw [intervalIntegral.integral_symm (-y₀) 0, ← hcomp]
      congr 1
      refine intervalIntegral.integral_congr fun η _ ↦ ?_
      rw [Real.tanh_neg]; congr 1; ring
    have hrad :
        Complex.radialPrimitive
          (fun u ↦ Complex.exp ((x : ℂ) * batemanPsi a u)) 0
          (((-y₀ : ℝ) : ℂ) * Complex.I) -
        (-Complex.I *
          ∑ k ∈ Finset.range N,
            ((((2 * k).factorial : ℝ) * coeffC a k /
              ((a - 1) * x) ^ (2 * k + 1) : ℝ) : ℂ)) =
        -Complex.I *
          (((∫ η in (0 : ℝ)..y₀, Real.exp (-(x * ((-1 : ℝ) * (Real.tanh η - a * η))))) -
            ∑ k ∈ Finset.range N,
              ((2 * k).factorial : ℝ) * coeffC a k /
                ((-1 : ℝ) * (1 - a) * x) ^ (2 * k + 1) : ℝ) : ℂ) := by
      rw [radialPrimitive_exp_mul_batemanPsi_mul_I, hint_neg]
      have hsum_eq :
          (∑ k ∈ Finset.range N,
            ((((2 * k).factorial : ℝ) * coeffC a k /
              ((a - 1) * x) ^ (2 * k + 1) : ℝ) : ℂ)) =
          ((∑ k ∈ Finset.range N,
            ((2 * k).factorial : ℝ) * coeffC a k /
              ((-1 : ℝ) * (1 - a) * x) ^ (2 * k + 1) : ℝ) : ℂ) := by
        push_cast
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [show (-1 : ℂ) * (1 - (a : ℂ)) * (x : ℂ) = ((a : ℂ) - 1) * (x : ℂ) by ring]
      rw [hsum_eq]; push_cast; ring
    rw [hrad, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real]
    exact hx
  have hpiece2 :
      (fun x : ℝ ↦
        (Complex.radialPrimitive
          (fun u ↦ Complex.exp ((x : ℂ) * batemanPsi a u)) 0 (U δ) -
        Complex.radialPrimitive
          (fun u ↦ Complex.exp ((x : ℂ) * batemanPsi a u)) 0 (U (-δ))) -
        ((Real.sqrt (Real.pi / (a * Real.sqrt (a - 1))) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (saddlePhasePhi a x : ℂ)) *
          ∑ m ∈ Finset.range (2 * N),
            Complex.I ^ m *
              ((pochhammerReal (1 / 2) m * coeffA a m *
                x ^ (-(((2 * m + 1 : ℕ) : ℝ) / 2)) : ℝ) : ℂ)) =O[atTop]
        (fun x : ℝ ↦ x ^ (-γN)) := by
    let Ψ_pos : ℝ → ℂ := fun w ↦ Ψ w
    let Ψ_neg : ℝ → ℂ := fun w ↦ Ψ (-w)
    let U'_neg : ℝ → ℂ := fun w ↦ U' (-w)
    have hΨ_pos_cont : ContinuousOn Ψ_pos (Icc 0 δ) :=
      hΨ_cont.mono (Icc_subset_Icc (by linarith only [hδ_pos]) le_rfl)
    have hΨ_neg_cont : ContinuousOn Ψ_neg (Icc 0 δ) :=
      hΨ_cont.comp continuousOn_neg fun w hw ↦
        ⟨neg_le_neg hw.2, (neg_nonpos.mpr hw.1).trans hδ_pos.le⟩
    have hU'_neg_cont : Continuous U'_neg := hU'_cont.comp continuous_neg
    have hΨ_pos_rem : ∀ w ∈ Icc 0 δ, ‖Ψ_pos w + (w ^ 2 : ℂ)‖ ≤ C * w ^ (M + 3) := by
      intro w hw
      have h1 := hΨ_rem_abs w ⟨by linarith only [hw.1, hδ_pos], hw.2⟩
      rwa [abs_of_nonneg hw.1] at h1
    have hΨ_neg_rem : ∀ w ∈ Icc 0 δ, ‖Ψ_neg w + (w ^ 2 : ℂ)‖ ≤ C * w ^ (M + 3) := by
      intro w hw
      have h1 := hΨ_rem_abs (-w) ⟨neg_le_neg hw.2, (neg_nonpos.mpr hw.1).trans hδ_pos.le⟩
      rwa [abs_neg, abs_of_nonneg hw.1, Complex.ofReal_neg, neg_sq] at h1
    have hΨ_half : ∀ w ∈ Icc 0 δ, C * w ^ (M + 3) ≤ (1 / 2 : ℝ) * w ^ 2 :=
      fun w hw ↦ mul_pow_le_half_pow (p := 2) (M := M + 3) (by omega) hδ_le_one hδ_le_C hw.1 hw.2
    have hγN_le : γN ≤ (((M + 3 : ℕ) : ℝ) + 1) / (2 : ℝ) - 1 := by
      dsimp [γN, M, K]; push_cast; linarith
    have hrem_pos := intervalIntegral_exp_phase_sub_exp_neg_pow_isBigO (p := 2) (M := M + 3)
      (by norm_num : 0 < 2) hδ_pos hγN_le hΨ_pos_cont hU'_cont.continuousOn
      hΨ_pos_rem hΨ_half
    have hrem_neg := intervalIntegral_exp_phase_sub_exp_neg_pow_isBigO (p := 2) (M := M + 3)
      (by norm_num : 0 < 2) hδ_pos hγN_le hΨ_neg_cont hU'_neg_cont.continuousOn
      hΨ_neg_rem hΨ_half
    let c : ℕ → ℂ := fun m ↦ 2 * (lam_a : ℂ) * ω * Complex.I ^ m * (coeffA a m : ℂ)
    have hU'_even : ∀ w : ℝ,
        U' w + U'_neg w =
          ∑ m ∈ Finset.range (K + 1), c m * (w : ℂ) ^ (0 + 2 * m) := by
      intro w
      dsimp [U', U'_neg]
      rw [hσζ_eq, coeffSaddlePolyDeriv_def, coeffSaddlePolyDeriv_def, ← mul_add]
      let c₀ : ℕ → ℂ := fun j ↦ (lam_a : ℂ) * ω * (coeffSaddleNorm ρ j : ℂ) * ζ ^ j
      have hlhs :
          (lam_a : ℂ) * ω *
              ((∑ j ∈ Finset.range (M + 1), (coeffSaddleNorm ρ j : ℂ) * (ζ * (w : ℂ)) ^ j) +
                ∑ j ∈ Finset.range (M + 1),
                  (coeffSaddleNorm ρ j : ℂ) * (ζ * ((-w : ℝ) : ℂ)) ^ j) =
            (∑ j ∈ Finset.range (2 * K + 1), c₀ j * (w : ℂ) ^ j) +
              ∑ j ∈ Finset.range (2 * K + 1), c₀ j * (-(w : ℂ)) ^ j := by
        rw [mul_add, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp [c₀]; rw [mul_pow]; ring
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp [c₀]; rw [Complex.ofReal_neg, mul_pow]; ring
      rw [hlhs, sum_range_even_add_neg K c₀ w]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp [c₀, c, ζ, ρ]
      rw [zero_add, mul_pow ω (r_a : ℂ) (2 * m), pow_mul ω 2 m, hω_sq,
        pow_mul (r_a : ℂ) 2 m, ← Complex.ofReal_pow, hr_a_sq, coeffA_def]
      dsimp [sa1]; push_cast; ring
    have hgauss := intervalIntegral_exp_neg_mul_sq_sum_sub_isBigO 0 K hδ_pos c
    have hgauss_scale :
        (fun x : ℝ ↦
          (∫ w in (0 : ℝ)..δ,
            ((Real.exp (-(x * w ^ 2)) : ℝ) : ℂ) *
              ∑ m ∈ Finset.range (K + 1), c m * (w : ℂ) ^ (0 + 2 * m)) -
          ∑ m ∈ Finset.range K,
            (x ^ (-(((1 + 0 + 2 * m : ℕ) : ℝ) / 2))) •
              ((((1 / 2 : ℝ) * Real.Gamma (((1 + 0 + 2 * m : ℕ) : ℝ) / 2)) : ℝ) • c m)) =O[atTop]
          (fun x : ℝ ↦ x ^ (-γN)) := by
      refine hgauss.trans ?_
      rw [Asymptotics.isBigO_iff]
      refine ⟨1, (eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ ?_⟩
      have hx_pos : 0 < x := zero_lt_one.trans_le hx
      rw [one_mul, Real.norm_of_nonneg (Real.rpow_pos_of_pos hx_pos _).le,
        Real.norm_of_nonneg (Real.rpow_pos_of_pos hx_pos _).le]
      refine Real.rpow_le_rpow_of_exponent_le hx ?_
      dsimp [γN, K]; push_cast; linarith
    have hcurve_fold : ∀ x : ℝ,
        Complex.radialPrimitive
          (fun u ↦ Complex.exp ((x : ℂ) * batemanPsi a u)) 0 (U δ) -
        Complex.radialPrimitive
          (fun u ↦ Complex.exp ((x : ℂ) * batemanPsi a u)) 0 (U (-δ)) =
        Complex.exp (Complex.I * ((x * saddlePhi0 a : ℝ) : ℂ)) *
          ((∫ w in (0 : ℝ)..δ,
              (Complex.exp ((x : ℂ) * Ψ_pos w) - ((Real.exp (-(x * w ^ 2)) : ℝ) : ℂ)) * U' w) +
            (∫ w in (0 : ℝ)..δ,
              (Complex.exp ((x : ℂ) * Ψ_neg w) - ((Real.exp (-(x * w ^ 2)) : ℝ) : ℂ)) *
                U'_neg w) +
            ∫ w in (0 : ℝ)..δ,
              ((Real.exp (-(x * w ^ 2)) : ℝ) : ℂ) *
                ∑ m ∈ Finset.range (K + 1), c m * (w : ℂ) ^ (0 + 2 * m)) := by
      intro x
      have hcurve := integral_curve_eq_radialPrimitive_sub
        (differentiableOn_exp_mul_batemanPsi a x) (α := -δ) (β := δ)
        (fun w hw ↦ by
          rw [Set.uIcc_of_le (by linarith only [hδ_pos])] at hw
          exact (hrem w ⟨(neg_le_neg hδ_le_δ₀).trans hw.1, hw.2.trans hδ_le_δ₀⟩).1)
        (fun w _ ↦ hU_deriv w) hU'_cont.continuousOn
      rw [← hcurve]
      have hint_full : IntervalIntegrable
          (fun w : ℝ ↦ U' w * Complex.exp ((x : ℂ) * batemanPsi a (U w))) volume (-δ) δ := by
        have hcomp : ContinuousOn (fun w : ℝ ↦ batemanPsi a (U w)) (Set.uIcc (-δ) δ) :=
          (differentiableOn_batemanPsi_stripS a).continuousOn.comp hU_cont.continuousOn
            fun w hw ↦ by
              rw [Set.uIcc_of_le (by linarith only [hδ_pos])] at hw
              exact (hrem w ⟨(neg_le_neg hδ_le_δ₀).trans hw.1, hw.2.trans hδ_le_δ₀⟩).1
        exact (hU'_cont.continuousOn.mul
          (Complex.continuous_exp.comp_continuousOn
            (continuousOn_const.mul hcomp))).intervalIntegrable
      have hint_left : IntervalIntegrable
          (fun w : ℝ ↦ U' w * Complex.exp ((x : ℂ) * batemanPsi a (U w))) volume (-δ) 0 :=
        hint_full.mono_set (Set.uIcc_subset_uIcc_left (by
          rw [Set.uIcc_of_le (by linarith only [hδ_pos])]
          exact ⟨by linarith only [hδ_pos], hδ_pos.le⟩))
      have hint_right : IntervalIntegrable
          (fun w : ℝ ↦ U' w * Complex.exp ((x : ℂ) * batemanPsi a (U w))) volume 0 δ :=
        hint_full.mono_set (Set.uIcc_subset_uIcc_right (by
          rw [Set.uIcc_of_le (by linarith only [hδ_pos])]
          exact ⟨by linarith only [hδ_pos], hδ_pos.le⟩))
      rw [← intervalIntegral.integral_add_adjacent_intervals hint_left hint_right]
      have hneg_part :
          (∫ w in (-δ)..(0 : ℝ), U' w * Complex.exp ((x : ℂ) * batemanPsi a (U w))) =
            ∫ w in (0 : ℝ)..δ, U'_neg w * Complex.exp ((x : ℂ) * batemanPsi a (U (-w))) := by
        have hcomp := intervalIntegral.integral_comp_neg
          (fun w : ℝ ↦ U' w * Complex.exp ((x : ℂ) * batemanPsi a (U w))) (a := 0) (b := δ)
        rw [neg_zero] at hcomp
        exact hcomp.symm
      rw [hneg_part]
      have hint1 : IntervalIntegrable
          (fun w : ℝ ↦
            (Complex.exp ((x : ℂ) * Ψ_pos w) - ((Real.exp (-(x * w ^ 2)) : ℝ) : ℂ)) * U' w)
          volume 0 δ := by
        refine (((Complex.continuous_exp.comp_continuousOn
          (continuousOn_const.mul hΨ_pos_cont)).sub ?_).mul
          hU'_cont.continuousOn).intervalIntegrable_of_Icc hδ_pos.le
        exact (Complex.continuous_ofReal.comp
          (Real.continuous_exp.comp
            (continuous_const.mul (continuous_pow 2)).neg)).continuousOn
      have hint2 : IntervalIntegrable
          (fun w : ℝ ↦
            (Complex.exp ((x : ℂ) * Ψ_neg w) - ((Real.exp (-(x * w ^ 2)) : ℝ) : ℂ)) * U'_neg w)
          volume 0 δ := by
        refine (((Complex.continuous_exp.comp_continuousOn
          (continuousOn_const.mul hΨ_neg_cont)).sub ?_).mul
          hU'_neg_cont.continuousOn).intervalIntegrable_of_Icc hδ_pos.le
        exact (Complex.continuous_ofReal.comp
          (Real.continuous_exp.comp
            (continuous_const.mul (continuous_pow 2)).neg)).continuousOn
      have hint3 : IntervalIntegrable
          (fun w : ℝ ↦
            ((Real.exp (-(x * w ^ 2)) : ℝ) : ℂ) *
              ∑ m ∈ Finset.range (K + 1), c m * (w : ℂ) ^ (0 + 2 * m))
          volume 0 δ :=
        (by fun_prop : Continuous
          (fun w : ℝ ↦
            ((Real.exp (-(x * w ^ 2)) : ℝ) : ℂ) *
              ∑ m ∈ Finset.range (K + 1), c m * (w : ℂ) ^ (0 + 2 * m))).intervalIntegrable 0 δ
      have hint_pos_full : IntervalIntegrable
          (fun w : ℝ ↦ U'_neg w * Complex.exp ((x : ℂ) * batemanPsi a (U (-w)))) volume 0 δ := by
        have hU_neg_cont : Continuous (fun w : ℝ ↦ U (-w)) := hU_cont.comp continuous_neg
        have hcomp_neg : ContinuousOn (fun w : ℝ ↦ batemanPsi a (U (-w))) (Icc 0 δ) :=
          (differentiableOn_batemanPsi_stripS a).continuousOn.comp hU_neg_cont.continuousOn
            fun w hw ↦
              (hrem (-w) ⟨(neg_le_neg hδ_le_δ₀).trans (neg_le_neg hw.2),
                (neg_nonpos.mpr hw.1).trans (hδ_pos.le.trans hδ_le_δ₀)⟩).1
        exact (hU'_neg_cont.continuousOn.mul
          (Complex.continuous_exp.comp_continuousOn
            (continuousOn_const.mul hcomp_neg))).intervalIntegrable_of_Icc hδ_pos.le
      rw [← intervalIntegral.integral_add hint_pos_full hint_right,
        ← intervalIntegral.integral_add hint1 hint2,
        ← intervalIntegral.integral_add (hint1.add hint2) hint3,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun w _ ↦ ?_
      rw [← hU'_even w]
      have hexp_pos :
          Complex.exp ((x : ℂ) * batemanPsi a (U w)) =
            Complex.exp (Complex.I * ((x * saddlePhi0 a : ℝ) : ℂ)) *
              Complex.exp ((x : ℂ) * Ψ_pos w) := by
        dsimp [Ψ_pos, Ψ]; rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hexp_neg :
          Complex.exp ((x : ℂ) * batemanPsi a (U (-w))) =
            Complex.exp (Complex.I * ((x * saddlePhi0 a : ℝ) : ℂ)) *
              Complex.exp ((x : ℂ) * Ψ_neg w) := by
        dsimp [Ψ_neg, Ψ]; rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp_pos, hexp_neg]; ring
    have hterm_convert : ∀ (m : ℕ) (x : ℝ),
        Complex.exp (Complex.I * ((x * saddlePhi0 a : ℝ) : ℂ)) *
          ((x ^ (-(((1 + 0 + 2 * m : ℕ) : ℝ) / 2))) •
            ((((1 / 2 : ℝ) * Real.Gamma (((1 + 0 + 2 * m : ℕ) : ℝ) / 2)) : ℝ) • c m)) =
        ((Real.sqrt (Real.pi / (a * Real.sqrt (a - 1))) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (saddlePhasePhi a x : ℂ)) *
          (Complex.I ^ m *
            ((pochhammerReal (1 / 2) m * coeffA a m *
              x ^ (-(((2 * m + 1 : ℕ) : ℝ) / 2)) : ℝ) : ℂ)) := by
      intro m x
      have hexp_phi :
          Complex.exp (Complex.I * ((x * saddlePhi0 a : ℝ) : ℂ)) * ω =
            Complex.exp (Complex.I * (saddlePhasePhi a x : ℂ)) := by
        rw [hω_exp, ← Complex.exp_add, saddlePhasePhi_apply]; congr 1; push_cast; ring
      have hsqrt_const :
          Real.sqrt Real.pi * lam_a = Real.sqrt (Real.pi / (a * Real.sqrt (a - 1))) := by
        dsimp [lam_a, sa1]; rw [Real.sqrt_div Real.pi_pos.le, mul_one_div]
      have hidx1 : ((1 + 0 + 2 * m : ℕ) : ℝ) / 2 = ((2 * m + 1 : ℕ) : ℝ) / 2 := by
        push_cast; ring
      have hidx2 : ((2 * m + 1 : ℕ) : ℝ) / 2 = (m : ℝ) + 1 / 2 := by push_cast; ring
      dsimp only [c]
      rw [hidx1, hidx2, gamma_add_half_eq_sqrt_pi_mul_pochhammerReal m, ← hidx2,
        Complex.real_smul, Complex.real_smul, ← hsqrt_const, ← hexp_phi]
      push_cast; ring
    have hextra_term :
        (fun x : ℝ ↦
          ((Real.sqrt (Real.pi / (a * Real.sqrt (a - 1))) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (saddlePhasePhi a x : ℂ)) *
            (Complex.I ^ (2 * N) *
              ((pochhammerReal (1 / 2) (2 * N) * coeffA a (2 * N) *
                x ^ (-(((2 * (2 * N) + 1 : ℕ) : ℝ) / 2)) : ℝ) : ℂ))) =O[atTop]
          (fun x : ℝ ↦ x ^ (-γN)) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨Real.sqrt (Real.pi / (a * Real.sqrt (a - 1))) *
          |pochhammerReal (1 / 2) (2 * N) * coeffA a (2 * N)|,
        Eventually.of_forall fun x ↦ ?_⟩
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one,
        norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (x ^ _)]
      have hidxN : ((2 * (2 * N) + 1 : ℕ) : ℝ) / 2 = γN := by dsimp [γN]; push_cast; ring
      rw [hidxN, mul_assoc]
    have hcomb := (hrem_pos.add hrem_neg).add hgauss_scale
    rw [Asymptotics.isBigO_iff] at hcomb hextra_term ⊢
    obtain ⟨K₁, hK₁⟩ := hcomb
    obtain ⟨K₂, hK₂⟩ := hextra_term
    refine ⟨K₁ + K₂, (hK₁.and hK₂).mono fun x ⟨hx₁, hx₂⟩ ↦ ?_⟩
    have hunit : ‖Complex.exp (Complex.I * ((x * saddlePhi0 a : ℝ) : ℂ))‖ = 1 := by
      rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    have hsum_K :
        Complex.exp (Complex.I * ((x * saddlePhi0 a : ℝ) : ℂ)) *
          ∑ m ∈ Finset.range K,
            (x ^ (-(((1 + 0 + 2 * m : ℕ) : ℝ) / 2))) •
              ((((1 / 2 : ℝ) * Real.Gamma (((1 + 0 + 2 * m : ℕ) : ℝ) / 2)) : ℝ) • c m) =
        ((Real.sqrt (Real.pi / (a * Real.sqrt (a - 1))) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (saddlePhasePhi a x : ℂ)) *
          ∑ m ∈ Finset.range (2 * N),
            Complex.I ^ m *
              ((pochhammerReal (1 / 2) m * coeffA a m *
                x ^ (-(((2 * m + 1 : ℕ) : ℝ) / 2)) : ℝ) : ℂ) +
        ((Real.sqrt (Real.pi / (a * Real.sqrt (a - 1))) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (saddlePhasePhi a x : ℂ)) *
          (Complex.I ^ (2 * N) *
            ((pochhammerReal (1 / 2) (2 * N) * coeffA a (2 * N) *
              x ^ (-(((2 * (2 * N) + 1 : ℕ) : ℝ) / 2)) : ℝ) : ℂ)) := by
      dsimp only [K]
      rw [Finset.sum_range_succ _ (2 * N), mul_add, hterm_convert (2 * N) x]
      congr 1
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ hterm_convert m x
    rw [hcurve_fold x]
    let D₁ : ℂ :=
      ((∫ w in (0 : ℝ)..δ,
          (Complex.exp ((x : ℂ) * Ψ_pos w) - ((Real.exp (-(x * w ^ 2)) : ℝ) : ℂ)) * U' w) +
        (∫ w in (0 : ℝ)..δ,
          (Complex.exp ((x : ℂ) * Ψ_neg w) - ((Real.exp (-(x * w ^ 2)) : ℝ) : ℂ)) *
            U'_neg w)) +
        ((∫ w in (0 : ℝ)..δ,
            ((Real.exp (-(x * w ^ 2)) : ℝ) : ℂ) *
              ∑ m ∈ Finset.range (K + 1), c m * (w : ℂ) ^ (0 + 2 * m)) -
          ∑ m ∈ Finset.range K,
            (x ^ (-(((1 + 0 + 2 * m : ℕ) : ℝ) / 2))) •
              ((((1 / 2 : ℝ) * Real.Gamma (((1 + 0 + 2 * m : ℕ) : ℝ) / 2)) : ℝ) • c m))
    let D₂ : ℂ :=
      ((Real.sqrt (Real.pi / (a * Real.sqrt (a - 1))) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (saddlePhasePhi a x : ℂ)) *
        (Complex.I ^ (2 * N) *
          ((pochhammerReal (1 / 2) (2 * N) * coeffA a (2 * N) *
            x ^ (-(((2 * (2 * N) + 1 : ℕ) : ℝ) / 2)) : ℝ) : ℂ))
    have hsplit :
        Complex.exp (Complex.I * ((x * saddlePhi0 a : ℝ) : ℂ)) *
            ((∫ w in (0 : ℝ)..δ,
                (Complex.exp ((x : ℂ) * Ψ_pos w) - ((Real.exp (-(x * w ^ 2)) : ℝ) : ℂ)) *
                  U' w) +
              (∫ w in (0 : ℝ)..δ,
                (Complex.exp ((x : ℂ) * Ψ_neg w) - ((Real.exp (-(x * w ^ 2)) : ℝ) : ℂ)) *
                  U'_neg w) +
              ∫ w in (0 : ℝ)..δ,
                ((Real.exp (-(x * w ^ 2)) : ℝ) : ℂ) *
                  ∑ m ∈ Finset.range (K + 1), c m * (w : ℂ) ^ (0 + 2 * m)) -
          ((Real.sqrt (Real.pi / (a * Real.sqrt (a - 1))) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (saddlePhasePhi a x : ℂ)) *
            ∑ m ∈ Finset.range (2 * N),
              Complex.I ^ m *
                ((pochhammerReal (1 / 2) m * coeffA a m *
                  x ^ (-(((2 * m + 1 : ℕ) : ℝ) / 2)) : ℝ) : ℂ) =
          Complex.exp (Complex.I * ((x * saddlePhi0 a : ℝ) : ℂ)) * D₁ + D₂ := by
      dsimp only [D₁, D₂]
      linear_combination hsum_K
    rw [hsplit]
    calc ‖Complex.exp (Complex.I * ((x * saddlePhi0 a : ℝ) : ℂ)) * D₁ + D₂‖
        ≤ ‖Complex.exp (Complex.I * ((x * saddlePhi0 a : ℝ) : ℂ)) * D₁‖ + ‖D₂‖ :=
          norm_add_le _ _
      _ = ‖D₁‖ + ‖D₂‖ := by rw [norm_mul, hunit, one_mul]
      _ ≤ K₁ * ‖x ^ (-γN)‖ + K₂ * ‖x ^ (-γN)‖ := add_le_add hx₁ hx₂
      _ = (K₁ + K₂) * ‖x ^ (-γN)‖ := by ring
  have hall := ((hpiece1_hop.add hpiece1_im).add hpiece2).add hpiece3
  have hscaled := hall.const_mul_left ((2 / Real.pi : ℝ) : ℂ)
  refine hscaled.congr' (Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsqrt_pi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi_pos).ne'
  have hsqrt_as : Real.sqrt (a * Real.sqrt (a - 1)) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos ha0 hsa1_pos)).ne'
  have hpref :
      (2 / Real.pi) * Real.sqrt (Real.pi / (a * Real.sqrt (a - 1))) =
        2 / Real.sqrt (Real.pi * a * Real.sqrt (a - 1)) := by
    rw [Real.sqrt_div hpi_pos.le, mul_assoc Real.pi a, Real.sqrt_mul hpi_pos.le]
    field_simp [hpi_pos.ne', hsqrt_pi, hsqrt_as]
    rw [Real.sq_sqrt hpi_pos.le]
  have hpref_c :
      ((2 / Real.pi : ℝ) : ℂ) *
        ((Real.sqrt (Real.pi / (a * Real.sqrt (a - 1))) : ℝ) : ℂ) =
      ((2 / Real.sqrt (Real.pi * a * Real.sqrt (a - 1)) : ℝ) : ℂ) := by
    exact_mod_cast hpref
  calc ((2 / Real.pi : ℝ) : ℂ) *
          ((((Complex.radialPrimitive
                (fun u ↦ Complex.exp ((x : ℂ) * batemanPsi a u)) 0 (U (-δ)) -
              Complex.radialPrimitive
                (fun u ↦ Complex.exp ((x : ℂ) * batemanPsi a u)) 0
                (((-y₀ : ℝ) : ℂ) * Complex.I)) +
            (Complex.radialPrimitive
                (fun u ↦ Complex.exp ((x : ℂ) * batemanPsi a u)) 0
                (((-y₀ : ℝ) : ℂ) * Complex.I) -
              -Complex.I *
                ∑ k ∈ Finset.range N,
                  ((((2 * k).factorial : ℝ) * coeffC a k /
                    ((a - 1) * x) ^ (2 * k + 1) : ℝ) : ℂ))) +
            ((Complex.radialPrimitive
                (fun u ↦ Complex.exp ((x : ℂ) * batemanPsi a u)) 0 (U δ) -
              Complex.radialPrimitive
                (fun u ↦ Complex.exp ((x : ℂ) * batemanPsi a u)) 0 (U (-δ))) -
              ((Real.sqrt (Real.pi / (a * Real.sqrt (a - 1))) : ℝ) : ℂ) *
                Complex.exp (Complex.I * (saddlePhasePhi a x : ℂ)) *
                ∑ m ∈ Finset.range (2 * N),
                  Complex.I ^ m *
                    ((pochhammerReal (1 / 2) m * coeffA a m *
                      x ^ (-(((2 * m + 1 : ℕ) : ℝ) / 2)) : ℝ) : ℂ))) +
            ((∫ u in (0 : ℝ)..(Real.pi / 2), Complex.exp ((x : ℂ) * batemanPsi a (u : ℂ))) -
              Complex.radialPrimitive
                (fun u ↦ Complex.exp ((x : ℂ) * batemanPsi a u)) 0 (U δ)))
      = ((2 / Real.pi : ℝ) : ℂ) *
          (∫ u in (0 : ℝ)..(Real.pi / 2), Complex.exp ((x : ℂ) * batemanPsi a (u : ℂ))) -
        ((((2 / Real.pi : ℝ) : ℂ) *
            ((Real.sqrt (Real.pi / (a * Real.sqrt (a - 1))) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (saddlePhasePhi a x : ℂ)) *
          ∑ m ∈ Finset.range (2 * N),
            Complex.I ^ m *
              ((pochhammerReal (1 / 2) m * coeffA a m *
                x ^ (-(((2 * m + 1 : ℕ) : ℝ) / 2)) : ℝ) : ℂ) -
        Complex.I * ((2 / Real.pi : ℝ) : ℂ) *
          ∑ k ∈ Finset.range N,
            ((((2 * k).factorial : ℝ) * coeffC a k /
              ((a - 1) * x) ^ (2 * k + 1) : ℝ) : ℂ)) := by ring
    _ = ((2 / Real.pi : ℝ) : ℂ) *
          (∫ u in (0 : ℝ)..(Real.pi / 2), Complex.exp ((x : ℂ) * batemanPsi a (u : ℂ))) -
        (((2 / Real.sqrt (Real.pi * a * Real.sqrt (a - 1)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (saddlePhasePhi a x : ℂ)) *
          ∑ m ∈ Finset.range (2 * N),
            Complex.I ^ m *
              ((pochhammerReal (1 / 2) m * coeffA a m *
                x ^ (-(((2 * m + 1 : ℕ) : ℝ) / 2)) : ℝ) : ℂ) -
        Complex.I * ((2 / Real.pi : ℝ) : ℂ) *
          ∑ k ∈ Finset.range N,
            ((((2 * k).factorial : ℝ) * coeffC a k /
              ((a - 1) * x) ^ (2 * k + 1) : ℝ) : ℂ)) := by rw [hpref_c]

end Papers.arxiv_2109_00529

end
