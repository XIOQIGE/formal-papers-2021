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

public import Papers.arxiv_2109_00529.ContourLemma

/-!
# Monomial & Polynomial Laplace Integrals, Incomplete Gamma Integrals, and Riccati ODE Residuals

This module provides the asymptotic Laplace and Riccati-ODE inversion infrastructure used across
Sections 2, 3, 4, and Appendix A of R. B. Paris, *The asymptotic expansion of the Bateman and
Havelock functions of large order and argument* (`arXiv:2109.00529v1`):

1. **Monomial Laplace Integrals and Finite-Interval Cutoffs**:
   - Exact evaluation $\int_0^\infty w^m \mathrm{e}^{-r w^p}\,\mathrm{d}w =
     \frac{1}{p} r^{-(m+1)/p} \Gamma(\frac{m+1}{p})$ and finite-interval cutoff bounds on
     $[0, \delta]$ (`intervalIntegral_pow_mul_exp_neg_mul_pow_sub_isBigO`).
2. **Lower Incomplete Gamma Integral Representation**:
   - Exact evaluation $\int_0^{w_0} w^m \mathrm{e}^{-\lambda w}\,\mathrm{d}w =
     \lambda^{-(m+1)} \gamma(m+1, \lambda w_0)$ (Eq. 3.4, ``) and exponential tail
     asymptotics $\gamma(m+1, c x) - m! = O(x^{-\gamma})$
     (`lowerIncompleteGamma_nat_sub_factorial_isBigO`).
3. **First-Order Linear ODE Residual Bound and Polynomial-Phase Laplace Theorem**:
   - Grönwall-type MVT residual bound `isBigO_pow_of_deriv_le_linear` for first-order ODEs
     $\|E'(w)\| \le L \|E(w)\| + C |w|^M$ with $E(0) = 0$.
   - General polynomial-saddle Laplace theorem `hasPoincareExpansion_polynomial_laplace`.
-/

public section

noncomputable section

open Complex Filter Finset MeasureTheory Metric Set
open scoped Topology Real BigOperators Interval

namespace Papers.arxiv_2109_00529

/-! ### 1. Monomial Laplace Integrals and Lower Incomplete Gamma Representation -/

/-- Bochner integrability of $w \mapsto w^m \mathrm{e}^{-r w^p}$ on $(0, \infty)$ for
$m, p \in \mathbb{N}$ ($p > 0$) and $r > 0$. -/
theorem integrableOn_pow_mul_exp_neg_mul_pow_Ioi (m : ℕ) {p : ℕ} (hp : 0 < p)
    {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun w : ℝ ↦ w ^ m * Real.exp (-(r * w ^ p))) (Ioi 0) volume := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hm_gt : (-1 : ℝ) < (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  refine (integrableOn_rpow_mul_exp_neg_mul_rpow hm_gt hp_pos hr).congr_fun
    (fun w (hw : 0 < w) ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [Real.rpow_natCast, Real.rpow_natCast, neg_mul]

/-- Exact Laplace integral of $w^m \mathrm{e}^{-r w^p}$ on $(0, \infty)$:
$\int_0^\infty w^m \mathrm{e}^{-r w^p}\,\mathrm{d}w =
\frac{1}{p} r^{-(m+1)/p} \Gamma\left(\frac{m+1}{p}\right)$. -/
theorem integral_pow_mul_exp_neg_mul_pow_Ioi (m : ℕ) {p : ℕ} (hp : 0 < p)
    {r : ℝ} (hr : 0 < r) :
    (∫ w in Ioi (0 : ℝ), w ^ m * Real.exp (-(r * w ^ p))) =
      (p : ℝ)⁻¹ * r ^ (-(((m : ℝ) + 1) / (p : ℝ))) *
        Real.Gamma (((m : ℝ) + 1) / (p : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  let a : ℝ := ((m : ℝ) + 1) / (p : ℝ)
  have ha_pos : 0 < a := div_pos (by positivity) hp_pos
  have hcomp := integral_comp_rpow_Ioi
    (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-(r * t))) (p := (p : ℝ)) hp_pos.ne'
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi ha_pos hr, one_div, Real.inv_rpow hr.le,
    ← Real.rpow_neg hr.le] at hcomp
  have hcongr :
      (∫ w in Ioi (0 : ℝ),
        (|(p : ℝ)| * w ^ ((p : ℝ) - 1)) •
          ((w ^ (p : ℝ)) ^ (a - 1) * Real.exp (-(r * w ^ (p : ℝ))))) =
        (p : ℝ) * ∫ w in Ioi (0 : ℝ), w ^ m * Real.exp (-(r * w ^ p)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun w (hw : 0 < w) ↦ ?_
    dsimp only [smul_eq_mul]
    rw [abs_of_pos hp_pos, ← Real.rpow_mul hw.le, mul_assoc,
      ← mul_assoc (w ^ ((p : ℝ) - 1)), ← Real.rpow_add hw]
    have hexp : (p : ℝ) - 1 + (p : ℝ) * (a - 1) = (m : ℝ) := by
      dsimp [a]; field_simp [hp_pos.ne']; ring
    rw [hexp, Real.rpow_natCast, Real.rpow_natCast]
  rw [hcongr, ← eq_inv_mul_iff_mul_eq₀ hp_pos.ne', ← mul_assoc] at hcomp
  exact hcomp

/-- Finite-interval cutoff bound for $\int_0^\delta w^m \mathrm{e}^{-x w^p}\,\mathrm{d}w$:
for every $\delta > 0$ and $\gamma \in \mathbb{R}$, the difference from
$\frac{1}{p}\Gamma(\frac{m+1}{p}) x^{-(m+1)/p}$ is $O(x^{-\gamma})$ as $x \to +\infty$. -/
theorem intervalIntegral_pow_mul_exp_neg_mul_pow_sub_isBigO (m : ℕ) {p : ℕ} (hp : 0 < p)
    {δ : ℝ} (hδ : 0 < δ) (γ : ℝ) :
    (fun x : ℝ ↦
      (∫ w in (0 : ℝ)..δ, w ^ m * Real.exp (-(x * w ^ p))) -
        (p : ℝ)⁻¹ * Real.Gamma (((m : ℝ) + 1) / (p : ℝ)) *
          x ^ (-(((m : ℝ) + 1) / (p : ℝ)))) =O[atTop]
      (fun x : ℝ ↦ x ^ (-γ)) := by
  have htail_int : IntegrableOn
      (fun w : ℝ ↦ Real.exp (-(1 : ℝ) * w ^ p) • (w ^ m)) (Ioi δ) volume := by
    have h1 := (integrableOn_pow_mul_exp_neg_mul_pow_Ioi m hp zero_lt_one).mono_set
      (Ioi_subset_Ioi hδ.le)
    refine h1.congr_fun (fun w _ ↦ ?_) measurableSet_Ioi
    simp [smul_eq_mul, mul_comm]
  have hϕ_meas : AEMeasurable (fun w : ℝ ↦ w ^ p) (volume.restrict (Ioi δ)) :=
    (continuous_pow p).measurable.aemeasurable
  have hδp : 0 < δ ^ p := pow_pos hδ p
  have ho := Asymptotics.isLittleO_exp_mul_smul_setIntegral_rpow_neg measurableSet_Ioi
    hϕ_meas hδp (ϕ₀ := 0) (fun w (hw : δ < w) ↦ by
      rw [zero_add]; exact pow_le_pow_left₀ hδ.le hw.le p) htail_int γ
  refine ho.isBigO.neg_left.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
    EventuallyEq.rfl
  dsimp only [Pi.neg_apply]
  rw [mul_zero, Real.exp_zero, one_smul, intervalIntegral.integral_of_le hδ.le]
  have hfull := integral_pow_mul_exp_neg_mul_pow_Ioi m hp hx
  have hint_full := integrableOn_pow_mul_exp_neg_mul_pow_Ioi m hp hx
  have hunion :
      (∫ w in Ioi (0 : ℝ), w ^ m * Real.exp (-(x * w ^ p))) =
        (∫ w in Ioc 0 δ, w ^ m * Real.exp (-(x * w ^ p))) +
          ∫ w in Ioi δ, w ^ m * Real.exp (-(x * w ^ p)) := by
    rw [← Ioc_union_Ioi_eq_Ioi hδ.le,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_full.mono_set Ioc_subset_Ioi_self)
        (hint_full.mono_set (Ioi_subset_Ioi hδ.le))]
  have hcongr_tail :
      (∫ w in Ioi δ, Real.exp (-x * w ^ p) • w ^ m) =
        ∫ w in Ioi δ, w ^ m * Real.exp (-(x * w ^ p)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ ?_
    simp [smul_eq_mul, mul_comm]
  rw [hcongr_tail]
  linarith only [hfull, hunion]

/-- Lower incomplete gamma evaluation of $\int_0^{w_0} w^m \mathrm{e}^{-\lambda w}\,\mathrm{d}w$
(Section 3.2, Eq. 3.4, ``): for $m \in \mathbb{N}$, $\lambda > 0$, and $w_0 \ge 0$,
$\int_0^{w_0} w^m \mathrm{e}^{-\lambda w}\,\mathrm{d}w =
\frac{\gamma(m + 1, \lambda w_0)}{\lambda^{m + 1}}$. -/
theorem intervalIntegral_pow_mul_exp_neg_mul_eq_lowerIncompleteGamma (m : ℕ)
    {lam w₀ : ℝ} (hlam : 0 < lam) (hw₀ : 0 ≤ w₀) :
    (∫ w in (0 : ℝ)..w₀, w ^ m * Real.exp (-(lam * w))) =
      TauCeti.lowerIncompleteGamma ((m : ℝ) + 1) (lam * w₀) / lam ^ (m + 1) := by
  rw [TauCeti.lowerIncompleteGamma_eq_integral (mul_nonneg hlam.le hw₀), add_sub_cancel_right]
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun t : ℝ ↦ t ^ (m : ℝ) * Real.exp (-t)) hlam.ne' (a := 0) (b := w₀)
  rw [mul_zero, smul_eq_mul] at hcomp
  have hint_eq :
      (∫ w in (0 : ℝ)..w₀, w ^ m * Real.exp (-(lam * w))) =
        (lam ^ m)⁻¹ * ∫ w in (0 : ℝ)..w₀, (lam * w) ^ (m : ℝ) * Real.exp (-(lam * w)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun w _ ↦ ?_
    rw [Real.rpow_natCast, mul_pow, ← mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero m hlam.ne')]
  rw [hint_eq, hcomp, div_eq_mul_inv, pow_succ, mul_inv]
  ring

/-- For every $m \in \mathbb{N}$, $c > 0$, and $\gamma \in \mathbb{R}$,
$\gamma(m + 1, c x) - m! = O(x^{-\gamma})$ as $x \to +\infty$. -/
theorem lowerIncompleteGamma_nat_sub_factorial_isBigO (m : ℕ) {c : ℝ} (hc : 0 < c) (γ : ℝ) :
    (fun x : ℝ ↦
      TauCeti.lowerIncompleteGamma ((m : ℝ) + 1) (c * x) - (m.factorial : ℝ)) =O[atTop]
      (fun x : ℝ ↦ x ^ (-γ)) := by
  have h1 := intervalIntegral_pow_mul_exp_neg_mul_pow_sub_isBigO m one_pos hc (γ + ((m : ℝ) + 1))
  have hpow : (fun x : ℝ ↦ x ^ (m + 1)) =O[atTop] (fun x : ℝ ↦ x ^ ((m : ℝ) + 1)) := by
    refine (Asymptotics.isBigO_refl _ _).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦ ?_) EventuallyEq.rfl
    exact_mod_cast (Real.rpow_natCast x (m + 1)).symm
  have hmul := hpow.mul h1
  refine hmul.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
    ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
  · dsimp only
    have hinc := intervalIntegral_pow_mul_exp_neg_mul_eq_lowerIncompleteGamma m hx hc.le
    have hcongr :
        (∫ w in (0 : ℝ)..c, w ^ m * Real.exp (-(x * w ^ 1))) =
          ∫ w in (0 : ℝ)..c, w ^ m * Real.exp (-(x * w)) :=
      intervalIntegral.integral_congr fun w _ ↦ by rw [pow_one]
    have hrpow : x ^ (-((m : ℝ) + 1)) = (x ^ (m + 1))⁻¹ := by
      rw [Real.rpow_neg hx.le, ← Nat.cast_add_one, Real.rpow_natCast]
    have hne : x ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hx.ne'
    rw [hcongr, hinc, Nat.cast_one, inv_one, one_mul, div_one, Real.Gamma_nat_eq_factorial,
      hrpow, mul_comm x c]
    field_simp [hne]
  · dsimp only
    rw [← Real.rpow_add hx]
    congr 1; ring

/-- Complex exponential remainder estimate $\|\mathrm{e}^z - 1\| \le \|z\| \mathrm{e}^{\|z\|}$
for all $z \in \mathbb{C}$. -/
theorem norm_cexp_sub_one_le (z : ℂ) :
    ‖Complex.exp z - 1‖ ≤ ‖z‖ * Real.exp ‖z‖ := by
  have hz_mem : z ∈ Metric.closedBall (0 : ℂ) ‖z‖ := by
    rw [Metric.mem_closedBall, dist_zero_right]
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (s := Metric.closedBall (0 : ℂ) ‖z‖)
    (f := Complex.exp) (C := Real.exp ‖z‖) (fun _ _ ↦ Complex.differentiableAt_exp)
    (fun w hw ↦ by
      rw [congrFun Complex.deriv_exp w, Complex.norm_exp, Real.exp_le_exp]
      rw [Metric.mem_closedBall, dist_zero_right] at hw
      exact (Complex.re_le_norm w).trans hw)
    (convex_closedBall 0 ‖z‖) (Metric.mem_closedBall_self (norm_nonneg z)) hz_mem
  simpa [Complex.exp_zero, mul_comm] using h

/-- Trigonometric identity $(\cos u)^{-2} = 1 + \tan^2 u$ on `stripS`. -/
theorem inv_cos_sq_eq_one_add_tan_sq {u : ℂ} (hu : u ∈ stripS) :
    (Complex.cos u ^ 2)⁻¹ = 1 + Complex.tan u ^ 2 := by
  have hcos := cos_ne_zero_of_mem_stripS hu
  rw [Complex.tan_eq_sin_div_cos, div_pow, one_add_div (pow_ne_zero 2 hcos),
    Complex.cos_sq_add_sin_sq, one_div]

/-! ### 2. First-Order Linear ODE Residual Bound and Polynomial-Saddle Laplace Expansion -/

/-- **First-Order Linear ODE Residual Lemma.** If $E : \mathbb{R} \to F$ ($F$ a normed space over
$\mathbb{R}$) is differentiable near $0$ with $E(0) = 0$ and satisfies
$\|E'(w)\| \le L \|E(w)\| + C |w|^M$ on $[-\delta, \delta]$ ($\delta > 0, L \ge 0, C \ge 0$),
then $\|E(w)\| \le 2 C |w|^{M+1}$ for all $w \in [-\delta_1, \delta_1]$ where
$\delta_1 = \min(\delta, \frac{1}{2(L+1)})$, and in particular $E(w) = O(w^{M+1})$ as $w \to 0$. -/
theorem norm_le_of_deriv_le_linear {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E E' : ℝ → F} {δ L C : ℝ} {M : ℕ} (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hE0 : E 0 = 0)
    (hderiv : ∀ w ∈ Icc (-δ) δ, HasDerivAt E (E' w) w)
    (hbound : ∀ w ∈ Icc (-δ) δ, ‖E' w‖ ≤ L * ‖E w‖ + C * |w| ^ M)
    {w : ℝ} (hw : |w| ≤ min δ (1 / (2 * (L + 1)))) :
    ‖E w‖ ≤ 2 * C * |w| ^ (M + 1) := by
  let δ₁ : ℝ := min δ (1 / (2 * (L + 1)))
  have hδ₁_le_δ : δ₁ ≤ δ := min_le_left _ _
  have hLδ₁ : L * δ₁ ≤ 1 / 2 := by
    have h1 : δ₁ ≤ 1 / (2 * (L + 1)) := min_le_right _ _
    have h2 : δ₁ * (2 * (L + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp h1
    nlinarith
  have hw_sub : Set.uIcc 0 w ⊆ Icc (-δ) δ := by
    intro s hs
    have habs : |s| ≤ |w| := by
      rcases le_total 0 w with h0w | hw0
      · rw [Set.uIcc_of_le h0w] at hs
        rw [abs_of_nonneg hs.1, abs_of_nonneg h0w]; exact hs.2
      · rw [Set.uIcc_of_ge hw0] at hs
        rw [abs_of_nonpos hs.2, abs_of_nonpos hw0]; linarith [hs.1]
    exact abs_le.mp (habs.trans (hw.trans hδ₁_le_δ))
  have hE_cont : ContinuousOn (fun s ↦ ‖E s‖) (Set.uIcc 0 w) :=
    continuous_norm.comp_continuousOn fun s hs ↦
      (hderiv s (hw_sub hs)).continuousAt.continuousWithinAt
  obtain ⟨s₀, hs₀_mem, hs₀_max⟩ := isCompact_uIcc.exists_isMaxOn nonempty_uIcc hE_cont
  have hs₀_sub : Set.uIcc 0 s₀ ⊆ Set.uIcc 0 w :=
    Set.uIcc_subset_uIcc left_mem_uIcc hs₀_mem
  have hs₀_abs : |s₀| ≤ |w| := by
    rcases le_total 0 w with h0w | hw0
    · rw [Set.uIcc_of_le h0w] at hs₀_mem
      rw [abs_of_nonneg hs₀_mem.1, abs_of_nonneg h0w]; exact hs₀_mem.2
    · rw [Set.uIcc_of_ge hw0] at hs₀_mem
      rw [abs_of_nonpos hs₀_mem.2, abs_of_nonpos hw0]; linarith [hs₀_mem.1]
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.uIcc 0 s₀) (f := E)
    (fun s hs ↦ (hderiv s (hw_sub (hs₀_sub hs))).differentiableAt)
    (fun s hs ↦ by
      rw [(hderiv s (hw_sub (hs₀_sub hs))).deriv]
      have hs_abs : |s| ≤ |w| := by
        rcases le_total 0 s₀ with h0s | hs0
        · rw [Set.uIcc_of_le h0s] at hs
          rw [abs_of_nonneg hs.1]; exact hs.2.trans (by rwa [abs_of_nonneg h0s] at hs₀_abs)
        · rw [Set.uIcc_of_ge hs0] at hs
          rw [abs_of_nonpos hs.2]
          have h1 : -s₀ ≤ |w| := by rwa [abs_of_nonpos hs0] at hs₀_abs
          linarith [hs.1, h1]
      calc ‖E' s‖ ≤ L * ‖E s‖ + C * |s| ^ M := hbound s (hw_sub (hs₀_sub hs))
        _ ≤ L * ‖E s₀‖ + C * |w| ^ M :=
          add_le_add (mul_le_mul_of_nonneg_left (hs₀_max (hs₀_sub hs)) hL)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg s) hs_abs M) hC))
    (convex_uIcc 0 s₀) left_mem_uIcc right_mem_uIcc
  rw [hE0, sub_zero, sub_zero, Real.norm_eq_abs] at hmvt
  have hmvt' : ‖E s₀‖ ≤ (1 / 2) * ‖E s₀‖ + C * |w| ^ (M + 1) := by
    calc ‖E s₀‖ ≤ (L * ‖E s₀‖ + C * |w| ^ M) * |s₀| := hmvt
      _ ≤ (L * ‖E s₀‖ + C * |w| ^ M) * |w| :=
          mul_le_mul_of_nonneg_left hs₀_abs (by positivity)
      _ = (L * |w|) * ‖E s₀‖ + C * |w| ^ (M + 1) := by rw [pow_succ]; ring
      _ ≤ (1 / 2) * ‖E s₀‖ + C * |w| ^ (M + 1) := by
          gcongr
          calc L * |w| ≤ L * δ₁ := mul_le_mul_of_nonneg_left hw hL
            _ ≤ 1 / 2 := hLδ₁
  have hw_le_s₀ : ‖E w‖ ≤ ‖E s₀‖ := hs₀_max right_mem_uIcc
  linarith only [hmvt', hw_le_s₀]

/-- Asymptotic `=O[𝓝 0]` form of `norm_le_of_deriv_le_linear`. -/
theorem isBigO_pow_of_deriv_le_linear {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E E' : ℝ → F} {δ L C : ℝ} {M : ℕ} (hδ : 0 < δ) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hE0 : E 0 = 0)
    (hderiv : ∀ w ∈ Icc (-δ) δ, HasDerivAt E (E' w) w)
    (hbound : ∀ w ∈ Icc (-δ) δ, ‖E' w‖ ≤ L * ‖E w‖ + C * |w| ^ M) :
    E =O[𝓝 (0 : ℝ)] (fun w : ℝ ↦ w ^ (M + 1)) := by
  rw [Asymptotics.isBigO_iff]
  let δ₁ : ℝ := min δ (1 / (2 * (L + 1)))
  have hδ₁_pos : 0 < δ₁ := lt_min hδ (div_pos one_pos (by positivity))
  refine ⟨2 * C, Metric.eventually_nhds_iff.mpr ⟨δ₁, hδ₁_pos, fun w hw ↦ ?_⟩⟩
  rw [Real.dist_eq, sub_zero] at hw
  have hle := norm_le_of_deriv_le_linear hL hC hE0 hderiv hbound hw.le
  rw [Real.norm_eq_abs, abs_pow]
  linarith only [hle]

/-- Helper identity converting an antidiagonal sum `∑ ij ∈ antidiagonal k, f ij.1 ij.2` into
a `Fin (k + 1)` sum `∑ m : Fin (k + 1), f m.1 (k - m.1)`. -/
theorem sum_antidiagonal_eq_sum_fin {R : Type*} [AddCommMonoid R] (k : ℕ) (f : ℕ → ℕ → R) :
    (∑ ij ∈ Finset.antidiagonal k, f ij.1 ij.2) =
      ∑ m : Fin (k + 1), f m.1 (k - m.1) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ f i j),
    ← Fin.sum_univ_eq_sum_range]

/-- Finite sum interchange for `intervalIntegral`. -/
theorem intervalIntegral_finset_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) (f : ι → ℝ → E) {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ w in a..b, ∑ i ∈ s, f i w) = ∑ i ∈ s, ∫ w in a..b, f i w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have h_int_j : IntervalIntegrable (f j) volume a b :=
      hf j (Finset.mem_insert_self j s)
    have h_int_s : ∀ i ∈ s, IntervalIntegrable (f i) volume a b :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have h_sum_s : IntervalIntegrable (fun w ↦ ∑ i ∈ s, f i w) volume a b := by
      clear ih hj h_int_j hf
      induction s using Finset.induction_on with
      | empty => exact intervalIntegrable_const
      | insert k t hk iht =>
        have hk_int := h_int_s k (Finset.mem_insert_self k t)
        have ht_int := iht (fun i hi ↦ h_int_s i (Finset.mem_insert_of_mem hi))
        simpa only [Finset.sum_insert hk] using hk_int.add ht_int
    simp_rw [Finset.sum_insert hj]
    rw [intervalIntegral.integral_add h_int_j h_sum_s, ih h_int_s]

/-- **Polynomial-Phase Laplace Expansion Lemma.** Let $p, q \ge 1$ and $r \in \mathbb{N}$, let
$c : \mathbb{N} \to \mathbb{C}$, and let $\Psi : \mathbb{R} \to \mathbb{C}$ be continuous on
$[0, \delta]$ ($\delta > 0$) with
$\|\Psi(w) + w^p\| \le C w^M \le \frac{1}{2} w^p$ for all $w \in [0, \delta]$, where
$M \ge p + r + q N$. Then
$x \mapsto \int_0^\delta \mathrm{e}^{x \Psi(w)}
\left(\sum_{k=0}^N w^{r + q k} \bullet c_k\right)\,\mathrm{d}w$
has the order-$N$ Poincaré expansion along $x^{-(1 + r + q k)/p}$ at `atTop` with coefficients
$k \mapsto \frac{1}{p}\Gamma\left(\frac{1 + r + q k}{p}\right) \bullet c_k$. -/
theorem hasPoincareExpansion_polynomial_laplace {p q : ℕ} (hp : 0 < p) (r N : ℕ)
    {δ C : ℝ} {M : ℕ} (hδ : 0 < δ) (hC : 0 ≤ C) (hM : p + r + q * N ≤ M)
    {Ψ : ℝ → ℂ} (hΨ_cont : ContinuousOn Ψ (Icc 0 δ))
    (hΨ_rem : ∀ w ∈ Icc 0 δ, ‖Ψ w + (w ^ p : ℂ)‖ ≤ C * w ^ M)
    (hΨ_half : ∀ w ∈ Icc 0 δ, C * w ^ M ≤ (1 / 2 : ℝ) * w ^ p)
    (c : ℕ → ℂ) :
    Asymptotics.HasPoincareExpansion atTop
      (fun k (x : ℝ) ↦ x ^ (-(((1 + r + q * k : ℕ) : ℝ) / (p : ℝ))))
      (fun x : ℝ ↦
        ∫ w in (0 : ℝ)..δ,
          Complex.exp ((x : ℂ) * Ψ w) • ∑ k ∈ Finset.range (N + 1), (w ^ (r + q * k)) • c k)
      (fun k : ℕ ↦
        (((p : ℝ)⁻¹ * Real.Gamma (((1 + r + q * k : ℕ) : ℝ) / (p : ℝ))) : ℝ) • c k) N := by
  rw [Asymptotics.hasPoincareExpansion_iff]
  let γN : ℝ := ((1 + r + q * N : ℕ) : ℝ) / (p : ℝ)
  let U : ℝ → ℂ := fun w ↦ ∑ k ∈ Finset.range (N + 1), (w ^ (r + q * k)) • c k
  have hU_cont : Continuous U := by
    dsimp [U]
    fun_prop
  obtain ⟨KU, hKU⟩ := isCompact_Icc.exists_bound_of_continuousOn hU_cont.continuousOn
  have hKU_nn : 0 ≤ KU := (norm_nonneg (U 0)).trans (hKU 0 (left_mem_Icc.mpr hδ.le))
  have hrem_phase :
      (fun x : ℝ ↦
        ∫ w in (0 : ℝ)..δ,
          (Complex.exp ((x : ℂ) * Ψ w) - ((Real.exp (-(x * w ^ p)) : ℝ) : ℂ)) • U w) =O[atTop]
        (fun x : ℝ ↦ x ^ (-γN)) := by
    rw [Asymptotics.isBigO_iff]
    let αM : ℝ := ((M : ℝ) + 1) / (p : ℝ)
    let C_int : ℝ :=
      C * KU * (p : ℝ)⁻¹ * (2 : ℝ) ^ αM * Real.Gamma αM
    refine ⟨C_int, (eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ ?_⟩
    have hx_pos : 0 < x := zero_lt_one.trans_le hx
    have hcont_exp : ContinuousOn
        (fun w : ℝ ↦ Complex.exp ((x : ℂ) * Ψ w) - ((Real.exp (-(x * w ^ p)) : ℝ) : ℂ))
        (Icc 0 δ) := by
      refine (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul hΨ_cont)).sub ?_
      exact (Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp ((continuous_const.mul (continuous_pow p)).neg))).continuousOn
    have hcont_diff : ContinuousOn
        (fun w : ℝ ↦ (Complex.exp ((x : ℂ) * Ψ w) - ((Real.exp (-(x * w ^ p)) : ℝ) : ℂ)) • U w)
        (Icc 0 δ) :=
      hcont_exp.smul hU_cont.continuousOn
    have hint_diff : IntegrableOn
        (fun w : ℝ ↦ ‖(Complex.exp ((x : ℂ) * Ψ w) - ((Real.exp (-(x * w ^ p)) : ℝ) : ℂ)) • U w‖)
        (Ioc 0 δ) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.le).mp
        (hcont_diff.norm.intervalIntegrable_of_Icc hδ.le)
    have hint_maj : IntegrableOn
        (fun w : ℝ ↦ C * KU * x * (w ^ M * Real.exp (-((x / 2) * w ^ p))))
        (Ioi 0) volume :=
      (integrableOn_pow_mul_exp_neg_mul_pow_Ioi M hp (half_pos hx_pos)).const_mul (C * KU * x)
    rw [intervalIntegral.integral_of_le hδ.le,
      Real.norm_of_nonneg (Real.rpow_pos_of_pos hx_pos _).le]
    calc ‖∫ w in Ioc 0 δ,
            (Complex.exp ((x : ℂ) * Ψ w) - ((Real.exp (-(x * w ^ p)) : ℝ) : ℂ)) • U w‖
        ≤ ∫ w in Ioc 0 δ,
            ‖(Complex.exp ((x : ℂ) * Ψ w) - ((Real.exp (-(x * w ^ p)) : ℝ) : ℂ)) • U w‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ w in Ioc 0 δ, C * KU * x * (w ^ M * Real.exp (-((x / 2) * w ^ p))) := by
          refine integral_mono_ae hint_diff (hint_maj.mono_set Ioc_subset_Ioi_self) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
          have hw_Icc : w ∈ Icc 0 δ := Ioc_subset_Icc_self hw
          have hw_nn : 0 ≤ w := hw_Icc.1
          rw [norm_smul]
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
          have hrem_w : ‖Ψ w + (w ^ p : ℂ)‖ ≤ C * w ^ M := hΨ_rem w hw_Icc
          have hhalf_w : x * ‖Ψ w + (w ^ p : ℂ)‖ ≤ (x / 2) * w ^ p := by
            calc x * ‖Ψ w + (w ^ p : ℂ)‖ ≤ x * (C * w ^ M) :=
                  mul_le_mul_of_nonneg_left hrem_w hx_pos.le
              _ ≤ x * ((1 / 2) * w ^ p) :=
                  mul_le_mul_of_nonneg_left (hΨ_half w hw_Icc) hx_pos.le
              _ = (x / 2) * w ^ p := by ring
          have hbound_exp :
              Real.exp (-(x * w ^ p)) * ‖Complex.exp ((x : ℂ) * (Ψ w + (w ^ p : ℂ))) - 1‖ ≤
                C * x * (w ^ M * Real.exp (-((x / 2) * w ^ p))) := by
            calc Real.exp (-(x * w ^ p)) * ‖Complex.exp ((x : ℂ) * (Ψ w + (w ^ p : ℂ))) - 1‖
                ≤ Real.exp (-(x * w ^ p)) *
                    (x * ‖Ψ w + (w ^ p : ℂ)‖ * Real.exp (x * ‖Ψ w + (w ^ p : ℂ)‖)) :=
                  mul_le_mul_of_nonneg_left hcexp (Real.exp_pos _).le
              _ ≤ Real.exp (-(x * w ^ p)) *
                    (x * (C * w ^ M) * Real.exp ((x / 2) * w ^ p)) := by
                  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
                  exact mul_le_mul (mul_le_mul_of_nonneg_left hrem_w hx_pos.le)
                    (Real.exp_le_exp.mpr hhalf_w) (Real.exp_pos _).le (by positivity)
              _ = C * x * (w ^ M * (Real.exp (-(x * w ^ p)) * Real.exp ((x / 2) * w ^ p))) := by
                  ring
              _ = C * x * (w ^ M * Real.exp (-((x / 2) * w ^ p))) := by
                  rw [← Real.exp_add]
                  congr 3; ring
          calc Real.exp (-(x * w ^ p)) * ‖Complex.exp ((x : ℂ) * (Ψ w + (w ^ p : ℂ))) - 1‖ *
                ‖U w‖
              ≤ (C * x * (w ^ M * Real.exp (-((x / 2) * w ^ p)))) * KU :=
                mul_le_mul hbound_exp (hKU w hw_Icc) (norm_nonneg _)
                  (by positivity)
            _ = C * KU * x * (w ^ M * Real.exp (-((x / 2) * w ^ p))) := by ring
      _ ≤ ∫ w in Ioi 0, C * KU * x * (w ^ M * Real.exp (-((x / 2) * w ^ p))) := by
          refine setIntegral_mono_set hint_maj ?_ Ioc_subset_Ioi_self.eventuallySubset
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with w (hw : 0 < w)
          positivity
      _ = C_int * x ^ (1 - αM) := by
          rw [integral_const_mul, integral_pow_mul_exp_neg_mul_pow_Ioi M hp (half_pos hx_pos)]
          have hhalf_rpow : (x / 2) ^ (-αM) = (2 : ℝ) ^ αM * x ^ (-αM) := by
            rw [div_eq_mul_inv, Real.mul_rpow hx_pos.le (by norm_num),
              ← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_mul (by norm_num),
              neg_one_mul, neg_neg, mul_comm]
          have hx_comb : x * x ^ (-αM) = x ^ (1 - αM) := by
            calc x * x ^ (-αM) = x ^ (1 : ℝ) * x ^ (-αM) := by rw [Real.rpow_one]
              _ = x ^ (1 - αM) := by rw [← Real.rpow_add hx_pos]; ring_nf
          dsimp [C_int, αM]
          rw [hhalf_rpow]
          calc C * KU * x * ((p : ℝ)⁻¹ * (2 ^ αM * x ^ (-αM)) * Real.Gamma αM)
              = C * KU * (p : ℝ)⁻¹ * 2 ^ αM * Real.Gamma αM * (x * x ^ (-αM)) := by ring
            _ = C * KU * (p : ℝ)⁻¹ * 2 ^ αM * Real.Gamma αM * x ^ (1 - αM) := by rw [hx_comb]
      _ ≤ C_int * x ^ (-γN) := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx ?_)
            (by dsimp [C_int, αM]; positivity)
          have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
          have hM_cast : (p : ℝ) + (r : ℝ) + (q : ℝ) * (N : ℝ) ≤ (M : ℝ) := by
            exact_mod_cast hM
          dsimp [αM, γN]
          have hle_num : (p : ℝ) - ((M : ℝ) + 1) ≤ -((1 + r + q * N : ℕ) : ℝ) := by
            push_cast
            linarith only [hM_cast]
          calc (1 : ℝ) - ((M : ℝ) + 1) / (p : ℝ)
              = ((p : ℝ) - ((M : ℝ) + 1)) / (p : ℝ) := by field_simp [hp_pos.ne']
            _ ≤ -((1 + r + q * N : ℕ) : ℝ) / (p : ℝ) :=
              div_le_div_of_nonneg_right hle_num hp_pos.le
            _ = -(((1 + r + q * N : ℕ) : ℝ) / (p : ℝ)) := neg_div _ _
  have hmain_sum :
      (fun x : ℝ ↦
        (∫ w in (0 : ℝ)..δ, ((Real.exp (-(x * w ^ p)) : ℝ) : ℂ) • U w) -
          ∑ k ∈ Finset.range N,
            (x ^ (-(((1 + r + q * k : ℕ) : ℝ) / (p : ℝ)))) •
              ((((p : ℝ)⁻¹ *
                Real.Gamma (((1 + r + q * k : ℕ) : ℝ) / (p : ℝ))) : ℝ) • c k)) =O[atTop]
        (fun x : ℝ ↦ x ^ (-γN)) := by
    have hterm_N :
        (fun x : ℝ ↦
          (∫ w in (0 : ℝ)..δ,
            (w ^ (r + q * N) * Real.exp (-(x * w ^ p))) • c N)) =O[atTop]
          (fun x : ℝ ↦ x ^ (-γN)) := by
      have h1 := intervalIntegral_pow_mul_exp_neg_mul_pow_sub_isBigO (r + q * N) hp hδ γN
      have h2 :
          (fun x : ℝ ↦
            (p : ℝ)⁻¹ * Real.Gamma (((r + q * N : ℕ) + 1 : ℝ) / (p : ℝ)) *
              x ^ (-(((r + q * N : ℕ) + 1 : ℝ) / (p : ℝ)))) =O[atTop]
            (fun x : ℝ ↦ x ^ (-γN)) := by
        have heq : (((r + q * N : ℕ) + 1 : ℝ) / (p : ℝ)) = γN := by
          dsimp [γN]; push_cast; ring
        rw [heq]
        exact (Asymptotics.isBigO_refl (fun x : ℝ ↦ x ^ (-γN)) atTop).const_mul_left _
      have h3 := (h1.add h2).congr_left fun x ↦ sub_add_cancel _ _
      exact (h3.smul (Asymptotics.isBigO_const_one ℝ (c N) atTop)).congr'
        (Eventually.of_forall fun x ↦ by
          dsimp only
          rw [intervalIntegral.integral_smul_const])
        (Eventually.of_forall fun x ↦ mul_one _)
    have hterms_lt :
        (fun x : ℝ ↦
          ∑ k ∈ Finset.range N,
            ((∫ w in (0 : ℝ)..δ, (w ^ (r + q * k) * Real.exp (-(x * w ^ p))) • c k) -
              (x ^ (-(((1 + r + q * k : ℕ) : ℝ) / (p : ℝ)))) •
                ((((p : ℝ)⁻¹ *
                  Real.Gamma (((1 + r + q * k : ℕ) : ℝ) / (p : ℝ))) : ℝ) • c k))) =O[atTop]
          (fun x : ℝ ↦ x ^ (-γN)) := by
      refine Asymptotics.IsBigO.fun_sum fun k _ ↦ ?_
      have h1 := intervalIntegral_pow_mul_exp_neg_mul_pow_sub_isBigO (r + q * k) hp hδ γN
      refine (h1.smul (Asymptotics.isBigO_const_one ℝ (c k) atTop)).congr'
        (Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ mul_one _)
      dsimp only
      have hexp_eq : (((r + q * k : ℕ) + 1 : ℝ) / (p : ℝ)) =
          (((1 + r + q * k : ℕ) : ℝ) / (p : ℝ)) := by
        push_cast; ring
      rw [hexp_eq, sub_smul, intervalIntegral.integral_smul_const, smul_smul, mul_comm (x ^ _)]
    refine (hterms_lt.add hterm_N).congr_left fun x ↦ ?_
    dsimp only [U]
    have hU_int :
        (∫ w in (0 : ℝ)..δ,
          ((Real.exp (-(x * w ^ p)) : ℝ) : ℂ) •
            ∑ k ∈ Finset.range (N + 1), (w ^ (r + q * k)) • c k) =
          ∑ k ∈ Finset.range (N + 1),
            ∫ w in (0 : ℝ)..δ, (w ^ (r + q * k) * Real.exp (-(x * w ^ p))) • c k := by
      have hfun :
          (fun w : ℝ ↦
            ((Real.exp (-(x * w ^ p)) : ℝ) : ℂ) •
              ∑ k ∈ Finset.range (N + 1), (w ^ (r + q * k)) • c k) =
            fun w : ℝ ↦
              ∑ k ∈ Finset.range (N + 1),
                (w ^ (r + q * k) * Real.exp (-(x * w ^ p))) • c k := by
        ext w
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [smul_eq_mul, Complex.real_smul, Complex.real_smul]
        push_cast
        ring
      rw [hfun, intervalIntegral_finset_sum]
      intro k _
      exact (((continuous_pow (r + q * k)).mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_pow p)).neg)).smul
        continuous_const).intervalIntegrable 0 δ
    rw [hU_int, Finset.sum_range_succ, Finset.sum_sub_distrib]
    abel
  refine (hrem_phase.add hmain_sum).congr_left fun x ↦ ?_
  dsimp only [U]
  have h1 : IntervalIntegrable
      (fun w : ℝ ↦ Complex.exp ((x : ℂ) * Ψ w) • U w) volume 0 δ :=
    ((Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul hΨ_cont)).smul hU_cont.continuousOn).intervalIntegrable_of_Icc hδ.le
  have h2 : IntervalIntegrable
      (fun w : ℝ ↦ ((Real.exp (-(x * w ^ p)) : ℝ) : ℂ) • U w) volume 0 δ :=
    (((Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul (continuous_pow p)).neg)).smul
      hU_cont)).intervalIntegrable 0 δ
  have hsub :
      (∫ w in (0 : ℝ)..δ,
        (Complex.exp ((x : ℂ) * Ψ w) - ((Real.exp (-(x * w ^ p)) : ℝ) : ℂ)) • U w) =
        (∫ w in (0 : ℝ)..δ, Complex.exp ((x : ℂ) * Ψ w) • U w) -
          ∫ w in (0 : ℝ)..δ, ((Real.exp (-(x * w ^ p)) : ℝ) : ℂ) • U w := by
    simp_rw [sub_smul]
    exact intervalIntegral.integral_sub h1 h2
  rw [hsub]
  abel

end Papers.arxiv_2109_00529

end
