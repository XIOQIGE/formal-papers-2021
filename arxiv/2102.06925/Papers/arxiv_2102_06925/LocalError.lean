module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yogita Mahatekar, Pallavi S. Scindia, "A New family of methods for solving delay differential
equations", arXiv:2102.06925 (2021-02-13), https://arxiv.org/abs/2102.06925. Original paper
copyright (c) 2021 Yogita Mahatekar, Pallavi S. Scindia, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2102_06925.DelayIVP
public import Papers.arxiv_2102_06925.NewIterativeMethod

/-!
# Local Truncation Error and Discrete Grönwall Toolkit for the NIM Theta-Method Family

This module formalizes (under standard Lean axioms) the Peano/Taylor quadrature remainder bounds,
the one-step local truncation error and joint Lipschitz sensitivity of `delayThetaStep`, and the
shared discrete Grönwall and uniform-grid derivative-regularity helpers on arbitrary real normed
spaces `E`, supporting Section 4 and Section 4.1 of Yogita Mahatekar and Pallavi S. Scindia,
*A New family of methods for solving delay differential equations* (`arXiv:2102.06925v1`).

## Main declarations

- **Peano and Taylor quadrature bounds on $[t_0, t_0 + h]$**:
  `Papers.arxiv_2102_06925.norm_le_of_hasDerivWithinAt_le`,
  `Papers.arxiv_2102_06925.norm_sub_le_of_iteratedDerivWithin_one_le`,
  `Papers.arxiv_2102_06925.norm_backwardEuler_quad_remainder_le`,
  `Papers.arxiv_2102_06925.norm_thetaQuadDefect_le_of_real`,
  `Papers.arxiv_2102_06925.norm_thetaQuadDefect_le`,
  `Papers.arxiv_2102_06925.norm_trapezoidalQuadDefect_le`,
  `Papers.arxiv_2102_06925.norm_thetaQuadDefect_sub_leading_le`.
- **One-step local truncation error and Lipschitz sensitivity of `delayThetaStep`**:
  `Papers.arxiv_2102_06925.iteratedDerivWithin_one_eq_delayRHS`,
  `Papers.arxiv_2102_06925.norm_delayThetaStep_local_error_le`,
  `Papers.arxiv_2102_06925.norm_delayThetaStep_half_local_error_le`,
  `Papers.arxiv_2102_06925.norm_delayThetaStep_sub_leading_le`,
  `Papers.arxiv_2102_06925.norm_delayThetaStep_lipschitz_le`.
- **Discrete Grönwall and uniform-grid regularity toolkit**:
  `Papers.arxiv_2102_06925.mul_geom_sum_le_gronwallEnvelope`,
  `Papers.arxiv_2102_06925.delay_geom_sum_induction`,
  `Papers.arxiv_2102_06925.norm_delayApprox_sub_exact_le_of_bound`,
  `Papers.arxiv_2102_06925.gridTime_Icc_subset`,
  `Papers.arxiv_2102_06925.eq_zero_of_mul_le_nonpos`,
  `Papers.arxiv_2102_06925.exists_grid_deriv_bound`,
  `Papers.arxiv_2102_06925.gronwallEnvelope_mono`.

## Source correspondence

- `p5familyddewithjpg.tex` (`arXiv:2102.06925v1`):
  - Section 4 (``, Theorem 4.1, ``, ``, ``, lines
    229–258): `Papers.arxiv_2102_06925.norm_thetaQuadDefect_le`,
    `Papers.arxiv_2102_06925.norm_trapezoidalQuadDefect_le`,
    `Papers.arxiv_2102_06925.norm_thetaQuadDefect_sub_leading_le`,
    `Papers.arxiv_2102_06925.norm_delayThetaStep_local_error_le`,
    `Papers.arxiv_2102_06925.norm_delayThetaStep_half_local_error_le`,
    `Papers.arxiv_2102_06925.norm_delayThetaStep_sub_leading_le`,
    `Papers.arxiv_2102_06925.norm_delayThetaStep_lipschitz_le`.
  - Shared local/Grönwall support for Section 4 and Section 4.1 (``–``,
    lines 259–295): `Papers.arxiv_2102_06925.norm_sub_le_of_iteratedDerivWithin_one_le`,
    `Papers.arxiv_2102_06925.norm_backwardEuler_quad_remainder_le`,
    `Papers.arxiv_2102_06925.iteratedDerivWithin_one_eq_delayRHS`,
    `Papers.arxiv_2102_06925.mul_geom_sum_le_gronwallEnvelope`,
    `Papers.arxiv_2102_06925.delay_geom_sum_induction`,
    `Papers.arxiv_2102_06925.norm_delayApprox_sub_exact_le_of_bound`,
    `Papers.arxiv_2102_06925.gridTime_Icc_subset`,
    `Papers.arxiv_2102_06925.eq_zero_of_mul_le_nonpos`,
    `Papers.arxiv_2102_06925.exists_grid_deriv_bound`,
    `Papers.arxiv_2102_06925.gronwallEnvelope_mono`.

## Formalization Notes

- **Section 4 chain-rule delay factor and stage expansion notes (lines 233–257)**: In the formal
  Taylor expansions of $y(t_{n+1})$ and stages $k_2, k_3$, differentiating
  $y'(t) = f(t, y(t), y(t - \tau))$ omits the delayed-derivative chain-rule factor $y'(t_n - \tau)$
  multiplying $f_\nu$ (writing $\nu_{n+1} = \nu_n + h$ rather than expanding $y(t_n + h - \tau)$),
  alongside minor typographical slips ($h f_{tt}$ for $h^2 f_{tt}$ in `` and an omitted
  sign before $h^2 \theta f_t$ on line 256). Because both the exact $\theta$-quadrature and the
  stages $k_2, k_3$ evaluate $f$ at the same delayed state $y(t_{n+1} - \tau)$, the $f_t$ and
  $f_\nu$ increments cancel directly against the $\theta$-quadrature defect; the local truncation
  bounds hold under piecewise $C^2$ / $C^3$ solution regularity and `IsDelayLipschitzOn`, with
  exact leading local truncation term $(\frac{1}{2} - \theta) h^2 y''(t_n)$.
-/

public section

namespace Papers.arxiv_2102_06925

open scoped Topology

/-! ### 1. Peano and Taylor Quadrature Bounds on $[t_0, t_0 + h]$ -/

section QuadratureBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma norm_add_smul_le (a : E) (c : ℝ) (b : E) : ‖a + c • b‖ ≤ ‖a‖ + |c| * ‖b‖ :=
  (norm_add_le a (c • b)).trans_eq (by rw [norm_smul, Real.norm_eq_abs])

/-- Mean-value norm comparison on $[0, b]$: if $G(0) = 0$, $B(0) = 0$, $G$ has derivative $G'$
within $[0, b]$, $B$ has derivative $B'$ everywhere, and $\|G'(u)\| \le B'(u)$ on $[0, b)$, then
$\|G(b)\| \le B(b)$. -/
lemma norm_le_of_hasDerivWithinAt_le {G G' : ℝ → E} {B B' : ℝ → ℝ} {b : ℝ}
    (hb : 0 ≤ b) (hG0 : G 0 = 0) (hB0 : B 0 = 0)
    (hG : ∀ u ∈ Set.Icc 0 b, HasDerivWithinAt G (G' u) (Set.Icc 0 b) u)
    (hB : ∀ u, HasDerivAt B (B' u) u)
    (hbound : ∀ u ∈ Set.Ico 0 b, ‖G' u‖ ≤ B' u) : ‖G b‖ ≤ B b :=
  image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun u hu ↦ (hG u hu).continuousWithinAt)
    (fun u hu ↦ (hG u (Set.Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hu))
    (by simp [hG0, hB0]) hB hbound ⟨hb, le_rfl⟩

private lemma hasDerivWithinAt_iteratedDerivWithin_Icc {y : ℝ → E} {t₀ h : ℝ} {k r : ℕ}
    (hh : 0 < h) (hk : (k : WithTop ℕ∞) < r) (hy : ContDiffOn ℝ r y (Set.Icc t₀ (t₀ + h)))
    {t : ℝ} (ht : t ∈ Set.Icc t₀ (t₀ + h)) :
    HasDerivWithinAt (iteratedDerivWithin k y (Set.Icc t₀ (t₀ + h)))
      (iteratedDerivWithin (k + 1) y (Set.Icc t₀ (t₀ + h)) t)
      (Set.Icc t₀ (t₀ + h)) t := by
  rw [iteratedDerivWithin_succ]
  exact (hy.differentiableOn_iteratedDerivWithin hk
    (uniqueDiffOn_Icc (lt_add_of_pos_right t₀ hh)) t ht).hasDerivWithinAt

private lemma hasDerivWithinAt_iterated_add {y : ℝ → E} {t₀ h u : ℝ} {k r : ℕ}
    (hh : 0 < h) (hk : (k : WithTop ℕ∞) < r) (hy : ContDiffOn ℝ r y (Set.Icc t₀ (t₀ + h)))
    (hu : u ∈ Set.Icc 0 h) :
    HasDerivWithinAt (fun s ↦ iteratedDerivWithin k y (Set.Icc t₀ (t₀ + h)) (t₀ + s))
      (iteratedDerivWithin (k + 1) y (Set.Icc t₀ (t₀ + h)) (t₀ + u)) (Set.Icc 0 h) u := by
  have hm : Set.MapsTo (fun s : ℝ ↦ t₀ + s) (Set.Icc 0 h) (Set.Icc t₀ (t₀ + h)) :=
    fun _ hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  exact ((hasDerivWithinAt_iteratedDerivWithin_Icc hh hk hy (hm hu)).scomp u
    ((hasDerivWithinAt_id u (Set.Icc 0 h)).const_add t₀) hm).congr_deriv (one_smul ℝ _)

private lemma hasDerivWithinAt_iterated_sub {y : ℝ → E} {t₀ h u : ℝ} {k r : ℕ}
    (hh : 0 < h) (hk : (k : WithTop ℕ∞) < r) (hy : ContDiffOn ℝ r y (Set.Icc t₀ (t₀ + h)))
    (hu : u ∈ Set.Icc 0 h) :
    HasDerivWithinAt (fun s ↦ iteratedDerivWithin k y (Set.Icc t₀ (t₀ + h)) (t₀ + h - s))
      ((-1 : ℝ) • iteratedDerivWithin (k + 1) y (Set.Icc t₀ (t₀ + h)) (t₀ + h - u))
      (Set.Icc 0 h) u := by
  have hm : Set.MapsTo (fun s : ℝ ↦ t₀ + h - s) (Set.Icc 0 h) (Set.Icc t₀ (t₀ + h)) :=
    fun _ hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  exact (hasDerivWithinAt_iteratedDerivWithin_Icc hh hk hy (hm hu)).scomp u
    (by simpa using (hasDerivWithinAt_id u (Set.Icc 0 h)).const_sub (t₀ + h)) hm

/-- Mean-value increment bound on $[t_0, t_0 + h]$: if $y$ is $C^r$ ($r \ge 1$) on
$[t_0, t_0 + h]$ with $\|y'(t)\| \le M_1$, then $\|y(t_0 + h) - y(t_0)\| \le M_1 h$. -/
lemma norm_sub_le_of_iteratedDerivWithin_one_le {y : ℝ → E} {t₀ h M₁ : ℝ} {r : ℕ}
    (hh : 0 < h) (hr : (0 : WithTop ℕ∞) < r) (hy : ContDiffOn ℝ r y (Set.Icc t₀ (t₀ + h)))
    (hM₁ : ∀ t ∈ Set.Icc t₀ (t₀ + h),
      ‖iteratedDerivWithin 1 y (Set.Icc t₀ (t₀ + h)) t‖ ≤ M₁) :
    ‖y (t₀ + h) - y t₀‖ ≤ M₁ * h :=
  let y1 := iteratedDerivWithin 1 y (Set.Icc t₀ (t₀ + h))
  norm_le_of_hasDerivWithinAt_le (G := fun u ↦ y (t₀ + u) - y t₀)
    (G' := fun u ↦ y1 (t₀ + u)) (B := fun u ↦ M₁ * u) (B' := fun _ ↦ M₁) hh.le
    (by simp) (by simp)
    (fun u hu ↦ by
      have h0 : HasDerivWithinAt (fun s ↦ y (t₀ + s)) (y1 (t₀ + u)) (Set.Icc 0 h) u := by
        simpa [y1] using hasDerivWithinAt_iterated_add (k := 0) hh hr hy hu
      exact h0.sub_const (y t₀))
    (fun u ↦ (hasDerivAt_id u).const_mul M₁ |>.congr_deriv (mul_one M₁))
    (fun u hu ↦ hM₁ (t₀ + u) ⟨by linarith [hu.1], by linarith [hu.2.le]⟩)

private lemma norm_forwardEuler_iterated_le {y : ℝ → E} {t₀ h M : ℝ} {k r : ℕ}
    (hh : 0 < h) (hk : (k : WithTop ℕ∞) < r) (hk1 : (k + 1 : ℕ) < (r : WithTop ℕ∞))
    (hy : ContDiffOn ℝ r y (Set.Icc t₀ (t₀ + h)))
    (hM : ∀ t ∈ Set.Icc t₀ (t₀ + h),
      ‖iteratedDerivWithin (k + 2) y (Set.Icc t₀ (t₀ + h)) t‖ ≤ M) :
    ‖iteratedDerivWithin k y (Set.Icc t₀ (t₀ + h)) (t₀ + h) -
        (iteratedDerivWithin k y (Set.Icc t₀ (t₀ + h)) t₀ +
          h • iteratedDerivWithin (k + 1) y (Set.Icc t₀ (t₀ + h)) t₀)‖ ≤
      (1 / 2) * M * h ^ 2 := by
  let yk := iteratedDerivWithin k y (Set.Icc t₀ (t₀ + h))
  let yk1 := iteratedDerivWithin (k + 1) y (Set.Icc t₀ (t₀ + h))
  let yk2 := iteratedDerivWithin (k + 2) y (Set.Icc t₀ (t₀ + h))
  let G : ℝ → E := fun u ↦ yk (t₀ + h) - yk (t₀ + h - u) - u • yk1 (t₀ + h - u)
  have hres := norm_le_of_hasDerivWithinAt_le (G := G) (G' := fun u ↦ u • yk2 (t₀ + h - u))
    (B := fun u ↦ M * u ^ 2 / 2) (B' := fun u ↦ M * u) hh.le (by simp [G]) (by simp)
    (fun u hu ↦ (((hasDerivWithinAt_const u _ (yk (t₀ + h))).sub
        (hasDerivWithinAt_iterated_sub hh hk hy hu)).sub
      ((hasDerivWithinAt_id u _).smul (hasDerivWithinAt_iterated_sub hh hk1 hy hu))).congr_deriv
      (by dsimp only [yk, yk1, yk2, id]; module))
    (fun u ↦ (((hasDerivAt_pow 2 u).const_mul M).div_const 2).congr_deriv (by ring))
    (fun u hu ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hu.1, mul_comm M u]
      exact mul_le_mul_of_nonneg_left
        (hM (t₀ + h - u) ⟨by linarith [hu.2.le], by linarith [hu.1]⟩) hu.1)
  have heq : yk (t₀ + h) - (yk t₀ + h • yk1 t₀) = G h := by
    simp only [G, add_sub_cancel_right]; abel
  exact (heq ▸ hres).trans_eq (by ring)

/-- Backward-Euler quadrature remainder bound on $[t_0, t_0 + h]$: for any $C^2$ curve
$y \colon \mathbb{R} \to E$ on $[t_0, t_0 + h]$ ($h > 0$) with $\|y''(t)\| \le M_2$,
$\|y(t_0 + h) - (y(t_0) + h y'(t_0 + h))\| \le \frac{1}{2} M_2 h^2$. -/
lemma norm_backwardEuler_quad_remainder_le {y : ℝ → E} {t₀ h M₂ : ℝ} (hh : 0 < h)
    (hy : ContDiffOn ℝ 2 y (Set.Icc t₀ (t₀ + h)))
    (hM₂ : ∀ t ∈ Set.Icc t₀ (t₀ + h),
      ‖iteratedDerivWithin 2 y (Set.Icc t₀ (t₀ + h)) t‖ ≤ M₂) :
    ‖y (t₀ + h) - (y t₀ + h • iteratedDerivWithin 1 y (Set.Icc t₀ (t₀ + h)) (t₀ + h))‖ ≤
      (1 / 2) * M₂ * h ^ 2 := by
  let y1 := iteratedDerivWithin 1 y (Set.Icc t₀ (t₀ + h))
  let y2 := iteratedDerivWithin 2 y (Set.Icc t₀ (t₀ + h))
  let G : ℝ → E := fun u ↦ y (t₀ + u) - y t₀ - u • y1 (t₀ + u)
  have hres := norm_le_of_hasDerivWithinAt_le (G := G) (G' := fun u ↦ -(u • y2 (t₀ + u)))
    (B := fun u ↦ M₂ * u ^ 2 / 2) (B' := fun u ↦ M₂ * u) hh.le (by simp [G]) (by simp)
    (fun u hu ↦ by
      have h0 : HasDerivWithinAt (fun s ↦ y (t₀ + s)) (y1 (t₀ + u)) (Set.Icc 0 h) u := by
        simpa [y1] using hasDerivWithinAt_iterated_add (k := 0) hh (by norm_num) hy hu
      exact ((h0.sub_const (y t₀)).sub ((hasDerivWithinAt_id u _).smul
        (hasDerivWithinAt_iterated_add (k := 1) hh (by norm_num) hy hu))).congr_deriv
        (by dsimp only [y1, y2, id]; module))
    (fun u ↦ (((hasDerivAt_pow 2 u).const_mul M₂).div_const 2).congr_deriv (by ring))
    (fun u hu ↦ by
      rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hu.1, mul_comm M₂ u]
      exact mul_le_mul_of_nonneg_left
        (hM₂ (t₀ + u) ⟨by linarith [hu.1], by linarith [hu.2.le]⟩) hu.1)
  have heq : y (t₀ + h) - (y t₀ + h • y1 (t₀ + h)) = G h := by dsimp only [G]; abel
  exact (heq ▸ hres).trans_eq (by ring)

/-- **General-parameter $\theta$-quadrature Peano remainder bound**: for any $C^2$ curve
$y \colon \mathbb{R} \to E$ on $[t_0, t_0 + h]$ ($h > 0$) with $\|y''(t)\| \le M_2$ on
$[t_0, t_0 + h]$ and any $\theta \in \mathbb{R}$,
$\|y(t_0 + h) - (y(t_0) + h(1 - \theta) y'(t_0) + h\theta y'(t_0 + h))\| \le
\frac{|1 - \theta| + |\theta|}{2} M_2 h^2$. -/
theorem norm_thetaQuadDefect_le_of_real {y : ℝ → E} {t₀ h M₂ : ℝ} (θ : ℝ) (hh : 0 < h)
    (hy : ContDiffOn ℝ 2 y (Set.Icc t₀ (t₀ + h)))
    (hM₂ : ∀ t ∈ Set.Icc t₀ (t₀ + h),
      ‖iteratedDerivWithin 2 y (Set.Icc t₀ (t₀ + h)) t‖ ≤ M₂) :
    ‖y (t₀ + h) - (y t₀ +
        (h * (1 - θ)) • iteratedDerivWithin 1 y (Set.Icc t₀ (t₀ + h)) t₀ +
        (h * θ) • iteratedDerivWithin 1 y (Set.Icc t₀ (t₀ + h)) (t₀ + h))‖ ≤
      ((|1 - θ| + |θ|) / 2) * M₂ * h ^ 2 := by
  let y1 := iteratedDerivWithin 1 y (Set.Icc t₀ (t₀ + h))
  have hfwd : ‖y (t₀ + h) - (y t₀ + h • y1 t₀)‖ ≤ (1 / 2) * M₂ * h ^ 2 := by
    simpa [y1, iteratedDerivWithin_zero] using
      norm_forwardEuler_iterated_le (k := 0) (r := 2) hh (by norm_num) (by norm_num) hy hM₂
  have hbwd := norm_backwardEuler_quad_remainder_le hh hy hM₂
  have hsplit : y (t₀ + h) - (y t₀ + (h * (1 - θ)) • y1 t₀ + (h * θ) • y1 (t₀ + h)) =
      (1 - θ) • (y (t₀ + h) - (y t₀ + h • y1 t₀)) +
        θ • (y (t₀ + h) - (y t₀ + h • y1 (t₀ + h))) := by module
  rw [hsplit]; refine (norm_add_le _ _).trans ?_
  simp only [norm_smul, Real.norm_eq_abs]
  exact (add_le_add (mul_le_mul_of_nonneg_left hfwd (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hbwd (abs_nonneg _))).trans_eq (by ring)

/-- **Convex $\theta$-quadrature Peano remainder bound**: for any $C^2$ curve
$y \colon \mathbb{R} \to E$ on $[t_0, t_0 + h]$ ($h > 0$) with $\|y''(t)\| \le M_2$ on
$[t_0, t_0 + h]$ and $\theta \in [0, 1]$,
$\|y(t_0 + h) - (y(t_0) + h(1 - \theta) y'(t_0) + h\theta y'(t_0 + h))\| \le \frac{1}{2} M_2 h^2$.
-/
theorem norm_thetaQuadDefect_le {y : ℝ → E} {t₀ h M₂ θ : ℝ} (hh : 0 < h)
    (hy : ContDiffOn ℝ 2 y (Set.Icc t₀ (t₀ + h)))
    (hM₂ : ∀ t ∈ Set.Icc t₀ (t₀ + h),
      ‖iteratedDerivWithin 2 y (Set.Icc t₀ (t₀ + h)) t‖ ≤ M₂)
    (hθ : θ ∈ Set.Icc 0 1) :
    ‖y (t₀ + h) - (y t₀ +
        (h * (1 - θ)) • iteratedDerivWithin 1 y (Set.Icc t₀ (t₀ + h)) t₀ +
        (h * θ) • iteratedDerivWithin 1 y (Set.Icc t₀ (t₀ + h)) (t₀ + h))‖ ≤
      (1 / 2) * M₂ * h ^ 2 := by
  refine (norm_thetaQuadDefect_le_of_real θ hh hy hM₂).trans_eq ?_
  rw [abs_of_nonneg (sub_nonneg.mpr hθ.2), abs_of_nonneg hθ.1]; ring

/-- **Trapezoidal cubic Peano remainder bound**: for any $C^3$ curve $y \colon \mathbb{R} \to E$
on $[t_0, t_0 + h]$ ($h > 0$) with $\|y'''(t)\| \le M_3$ across $[t_0, t_0 + h]$,
$\|y(t_0 + h) - (y(t_0) + \tfrac{h}{2}(y'(t_0) + y'(t_0 + h)))\| \le \frac{M_3}{12} h^3$. -/
theorem norm_trapezoidalQuadDefect_le {y : ℝ → E} {t₀ h M₃ : ℝ} (hh : 0 < h)
    (hy : ContDiffOn ℝ 3 y (Set.Icc t₀ (t₀ + h)))
    (hM₃ : ∀ t ∈ Set.Icc t₀ (t₀ + h),
      ‖iteratedDerivWithin 3 y (Set.Icc t₀ (t₀ + h)) t‖ ≤ M₃) :
    ‖y (t₀ + h) - (y t₀ +
        (h / 2) • (iteratedDerivWithin 1 y (Set.Icc t₀ (t₀ + h)) t₀ +
          iteratedDerivWithin 1 y (Set.Icc t₀ (t₀ + h)) (t₀ + h)))‖ ≤
      M₃ / 12 * h ^ 3 := by
  let y1 := iteratedDerivWithin 1 y (Set.Icc t₀ (t₀ + h))
  let y2 := iteratedDerivWithin 2 y (Set.Icc t₀ (t₀ + h))
  let y3 := iteratedDerivWithin 3 y (Set.Icc t₀ (t₀ + h))
  let Φ : ℝ → E := fun u ↦
    -y (t₀ + u) + (u - h / 2) • y1 (t₀ + u) + (u * (h - u) / 2) • y2 (t₀ + u) +
      y t₀ + (h / 2) • y1 t₀
  have hres := norm_le_of_hasDerivWithinAt_le (G := Φ)
    (G' := fun u ↦ (u * (h - u) / 2) • y3 (t₀ + u))
    (B := fun u ↦ M₃ * (h * u ^ 2 / 4 - u ^ 3 / 6))
    (B' := fun u ↦ M₃ * (h * u / 2 - u ^ 2 / 2)) hh.le (by simp [Φ]) (by simp)
    (fun u hu ↦ by
      have hy0 : HasDerivWithinAt (fun s ↦ y (t₀ + s)) (y1 (t₀ + u)) (Set.Icc 0 h) u := by
        simpa [y1] using hasDerivWithinAt_iterated_add (k := 0) hh (by norm_num) hy hu
      have hy1 := hasDerivWithinAt_iterated_add (k := 1) hh (by norm_num) hy hu
      have hy2 := hasDerivWithinAt_iterated_add (k := 2) hh (by norm_num) hy hu
      have hc1 : HasDerivWithinAt (fun s : ℝ ↦ s - h / 2) 1 (Set.Icc 0 h) u :=
        (hasDerivWithinAt_id u _).sub_const (h / 2)
      have hc2 : HasDerivWithinAt (fun s : ℝ ↦ s * (h - s) / 2) (h / 2 - u) (Set.Icc 0 h) u :=
        (((hasDerivWithinAt_id u _).fun_mul
          ((hasDerivWithinAt_const u _ h).fun_sub (hasDerivWithinAt_id u _))).div_const
          2).congr_deriv (by dsimp only [id]; ring)
      exact ((((hy0.neg.fun_add (hc1.fun_smul hy1)).fun_add (hc2.fun_smul hy2)).add_const
        (y t₀)).add_const ((h / 2) • y1 t₀)).congr_deriv (by dsimp only [y1, y2, y3]; module))
    (fun u ↦ ((((hasDerivAt_pow 2 u).const_mul h).div_const 4).sub
      ((hasDerivAt_pow 3 u).div_const 6)).const_mul M₃ |>.congr_deriv (by ring))
    (fun u hu ↦ by
      have hquad_nn : 0 ≤ u * (h - u) / 2 :=
        div_nonneg (mul_nonneg hu.1 (sub_nonneg.mpr hu.2.le)) zero_le_two
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hquad_nn]
      exact (mul_le_mul_of_nonneg_left
        (hM₃ (t₀ + u) ⟨by linarith [hu.1], by linarith [hu.2.le]⟩) hquad_nn).trans_eq (by ring))
  have heq : y (t₀ + h) - (y t₀ + (h / 2) • (y1 t₀ + y1 (t₀ + h))) = -Φ h := by
    simp only [Φ, sub_self, mul_zero, zero_div, zero_smul, add_zero]
    rw [show h - h / 2 = h / 2 by ring]; module
  rw [heq, norm_neg]
  exact hres.trans_eq (by ring)

/-- **Exact leading $O(h^2)$ expansion of the $\theta$-quadrature defect**: for any $C^3$ curve
$y \colon \mathbb{R} \to E$ on $[t_0, t_0 + h]$ ($h > 0$) with $\|y'''(t)\| \le M_3$ across
$[t_0, t_0 + h]$ and any $\theta \in \mathbb{R}$, subtracting the principal term
$(\frac{1}{2} - \theta) h^2 y''(t_0)$ leaves an $O(h^3)$ remainder bounded by
$(\frac{1}{12} + \frac{1}{2}|\frac{1}{2} - \theta|) M_3 h^3$. -/
theorem norm_thetaQuadDefect_sub_leading_le {y : ℝ → E} {t₀ h M₃ : ℝ} (θ : ℝ) (hh : 0 < h)
    (hy : ContDiffOn ℝ 3 y (Set.Icc t₀ (t₀ + h)))
    (hM₃ : ∀ t ∈ Set.Icc t₀ (t₀ + h),
      ‖iteratedDerivWithin 3 y (Set.Icc t₀ (t₀ + h)) t‖ ≤ M₃) :
    ‖(y (t₀ + h) - (y t₀ +
          (h * (1 - θ)) • iteratedDerivWithin 1 y (Set.Icc t₀ (t₀ + h)) t₀ +
          (h * θ) • iteratedDerivWithin 1 y (Set.Icc t₀ (t₀ + h)) (t₀ + h))) -
        ((1 / 2 - θ) * h ^ 2) • iteratedDerivWithin 2 y (Set.Icc t₀ (t₀ + h)) t₀‖ ≤
      (1 / 12 + |1 / 2 - θ| / 2) * M₃ * h ^ 3 := by
  let y1 := iteratedDerivWithin 1 y (Set.Icc t₀ (t₀ + h))
  let y2 := iteratedDerivWithin 2 y (Set.Icc t₀ (t₀ + h))
  have htrap := norm_trapezoidalQuadDefect_le hh hy hM₃
  have hy1_euler : ‖y1 (t₀ + h) - (y1 t₀ + h • y2 t₀)‖ ≤ (1 / 2) * M₃ * h ^ 2 :=
    norm_forwardEuler_iterated_le (k := 1) (r := 3) hh (by norm_num) (by norm_num) hy hM₃
  have hsplit :
      (y (t₀ + h) - (y t₀ + (h * (1 - θ)) • y1 t₀ + (h * θ) • y1 (t₀ + h))) -
          ((1 / 2 - θ) * h ^ 2) • y2 t₀ =
        (y (t₀ + h) - (y t₀ + (h / 2) • (y1 t₀ + y1 (t₀ + h)))) +
          ((1 / 2 - θ) * h) • (y1 (t₀ + h) - (y1 t₀ + h • y2 t₀)) := by module
  rw [hsplit]
  refine (norm_add_smul_le _ _ _).trans ?_
  rw [abs_mul, abs_of_pos hh]
  exact (add_le_add htrap
    (mul_le_mul_of_nonneg_left hy1_euler (mul_nonneg (abs_nonneg _) hh.le))).trans_eq (by ring)

end QuadratureBounds

/-! ### 2. One-Step Local Error and Lipschitz Sensitivity of `delayThetaStep` -/

section OneStepError

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On any subinterval $[t_0, t_0 + h] \subseteq [0, T]$ ($h > 0$), the first iterated derivative
of a classical constant-delay DDE solution $y$ agrees with the delay vector field
$f(t, y(t), y(t - \tau))$. -/
lemma iteratedDerivWithin_one_eq_delayRHS {f : ℝ → E → E → E} {φ y : ℝ → E}
    {τ T t₀ h : ℝ} (hh : 0 < h) (hy : IsDelayODESolOn τ f φ T y)
    (ht : Set.Icc t₀ (t₀ + h) ⊆ Set.Icc 0 T) {t : ℝ} (ht_mem : t ∈ Set.Icc t₀ (t₀ + h)) :
    iteratedDerivWithin 1 y (Set.Icc t₀ (t₀ + h)) t = f t (y t) (y (t - τ)) := by
  rw [iteratedDerivWithin_one]
  exact ((hy.hasDerivWithinAt (ht ht_mem)).mono ht).derivWithin
    (uniqueDiffOn_Icc (lt_add_of_pos_right t₀ hh) t ht_mem)

private lemma norm_delayThetaStep_sub_quadDefect_le {f : ℝ → E → E → E} {φ y : ℝ → E}
    {τ T L₁ L₂ t₀ h M₁ M₂ : ℝ} {r : ℕ} (θ : ℝ) (hh : 0 < h) (hr : (2 : WithTop ℕ∞) ≤ r)
    (hy : IsDelayODESolOn τ f φ T y) (hf : IsDelayLipschitzOn f T L₁ L₂)
    (ht : Set.Icc t₀ (t₀ + h) ⊆ Set.Icc 0 T)
    (hy_cd : ContDiffOn ℝ r y (Set.Icc t₀ (t₀ + h)))
    (hM₁ : ∀ t ∈ Set.Icc t₀ (t₀ + h),
      ‖iteratedDerivWithin 1 y (Set.Icc t₀ (t₀ + h)) t‖ ≤ M₁)
    (hM₂ : ∀ t ∈ Set.Icc t₀ (t₀ + h),
      ‖iteratedDerivWithin 2 y (Set.Icc t₀ (t₀ + h)) t‖ ≤ M₂) :
    ‖(y (t₀ + h) - delayThetaStep f h θ t₀ (t₀ + h) (y t₀) (y (t₀ - τ)) (y (t₀ + h - τ))) -
        (y (t₀ + h) - (y t₀ +
          (h * (1 - θ)) • iteratedDerivWithin 1 y (Set.Icc t₀ (t₀ + h)) t₀ +
          (h * θ) • iteratedDerivWithin 1 y (Set.Icc t₀ (t₀ + h)) (t₀ + h)))‖ ≤
      h * |θ| * L₁ *
          ‖y (t₀ + h) - (y t₀ +
            (h * (1 - θ)) • iteratedDerivWithin 1 y (Set.Icc t₀ (t₀ + h)) t₀ +
            (h * θ) • iteratedDerivWithin 1 y (Set.Icc t₀ (t₀ + h)) (t₀ + h))‖ +
        |θ| ^ 3 * L₁ ^ 2 * M₁ * h ^ 3 + (1 / 2) * θ ^ 2 * L₁ ^ 2 * M₂ * h ^ 4 := by
  let y1 := iteratedDerivWithin 1 y (Set.Icc t₀ (t₀ + h))
  let D := y (t₀ + h) - (y t₀ + (h * (1 - θ)) • y1 t₀ + (h * θ) • y1 (t₀ + h))
  have ht₀_mem : t₀ ∈ Set.Icc t₀ (t₀ + h) := ⟨le_rfl, (lt_add_of_pos_right t₀ hh).le⟩
  have ht₁_mem : t₀ + h ∈ Set.Icc t₀ (t₀ + h) := ⟨(lt_add_of_pos_right t₀ hh).le, le_rfl⟩
  have hy1_0 : y1 t₀ = f t₀ (y t₀) (y (t₀ - τ)) :=
    iteratedDerivWithin_one_eq_delayRHS hh hy ht ht₀_mem
  have hy1_h : y1 (t₀ + h) = f (t₀ + h) (y (t₀ + h)) (y (t₀ + h - τ)) :=
    iteratedDerivWithin_one_eq_delayRHS hh hy ht ht₁_mem
  have heuler : ‖y (t₀ + h) - (y t₀ + h • y1 t₀)‖ ≤ (1 / 2) * M₂ * h ^ 2 := by
    simpa [y1, iteratedDerivWithin_zero] using
      norm_forwardEuler_iterated_le (k := 0) (r := 2) hh (by norm_num) (by norm_num)
        (hy_cd.of_le hr) hM₂
  let u₀ := y (t₀ - τ); let u₁ := y (t₀ + h - τ)
  let k₂ := delayThetaK2 f h θ t₀ (t₀ + h) (y t₀) u₀ u₁
  let k₃ := delayThetaK3 f h θ t₀ (t₀ + h) (y t₀) u₀ u₁
  have hstep_diff :
      (y (t₀ + h) - delayThetaStep f h θ t₀ (t₀ + h) (y t₀) u₀ u₁) - D =
        (h * θ) • (f (t₀ + h) (y (t₀ + h)) u₁ - k₃) := by
    rw [delayThetaStep_def, delayThetaK1_def, ← hy1_0, ← hy1_h]
    dsimp only [D, k₃, u₀, u₁]; module
  have hk3_arg :
      y (t₀ + h) - (y t₀ + (h * (1 - θ)) • delayThetaK1 f t₀ (y t₀) u₀ + (h * θ) • k₂) =
        D + (h * θ) • (f (t₀ + h) (y (t₀ + h)) u₁ - k₂) := by
    rw [delayThetaK1_def, ← hy1_0, ← hy1_h]; dsimp only [D, u₁]; module
  have hk2_arg :
      y (t₀ + h) - (y t₀ + (h * (1 - θ)) • delayThetaK1 f t₀ (y t₀) u₀) =
        (y (t₀ + h) - (y t₀ + h • y1 t₀)) + (h * θ) • y1 t₀ := by
    rw [delayThetaK1_def, ← hy1_0]; module
  have hk2_le : ‖f (t₀ + h) (y (t₀ + h)) u₁ - k₂‖ ≤
      L₁ * ((1 / 2) * M₂ * h ^ 2 + |θ| * M₁ * h) := by
    dsimp only [k₂]; rw [delayThetaK2_def]
    refine (hf.norm_sub_left_le (ht ht₁_mem) _ _ _).trans
      (mul_le_mul_of_nonneg_left ?_ hf.nonneg_left)
    rw [hk2_arg]
    refine (norm_add_smul_le _ _ _).trans (add_le_add heuler ?_)
    rw [abs_mul, abs_of_pos hh]
    exact (mul_le_mul_of_nonneg_left (hM₁ t₀ ht₀_mem) (mul_nonneg hh.le (abs_nonneg θ))).trans_eq
      (by ring)
  have hk3_le : ‖f (t₀ + h) (y (t₀ + h)) u₁ - k₃‖ ≤
      L₁ * ‖D‖ + h * |θ| * L₁ ^ 2 * ((1 / 2) * M₂ * h ^ 2 + |θ| * M₁ * h) := by
    dsimp only [k₃]; rw [delayThetaK3_def]
    refine (hf.norm_sub_left_le (ht ht₁_mem) _ _ _).trans ?_
    rw [hk3_arg]
    have h1 : ‖D + (h * θ) • (f (t₀ + h) (y (t₀ + h)) u₁ - k₂)‖ ≤
        ‖D‖ + h * |θ| * (L₁ * ((1 / 2) * M₂ * h ^ 2 + |θ| * M₁ * h)) := by
      refine (norm_add_smul_le _ _ _).trans ?_; rw [abs_mul, abs_of_pos hh]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hk2_le (mul_nonneg hh.le (abs_nonneg θ)))
    exact (mul_le_mul_of_nonneg_left h1 hf.nonneg_left).trans_eq (by ring)
  change ‖(y (t₀ + h) - delayThetaStep f h θ t₀ (t₀ + h) (y t₀) u₀ u₁) - D‖ ≤
    h * |θ| * L₁ * ‖D‖ + |θ| ^ 3 * L₁ ^ 2 * M₁ * h ^ 3 + (1 / 2) * θ ^ 2 * L₁ ^ 2 * M₂ * h ^ 4
  rw [hstep_diff, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hh]
  refine (mul_le_mul_of_nonneg_left hk3_le (mul_nonneg hh.le (abs_nonneg θ))).trans_eq ?_
  rw [← sq_abs θ]; ring

/-- **Second-order ($O(h^2)$) local truncation error of `delayThetaStep` for general $\theta$**:
for any classical DDE solution $y$ on $[0, T]$ that is $C^2$ on $[t_0, t_0 + h] \subseteq [0, T]$
($0 < h \le h_0$) with $\|y'\| \le M_1$ and $\|y''\| \le M_2$, the one-step local truncation error
of `delayThetaStep` with exact delayed states is bounded by $C_1 h^2$. -/
theorem norm_delayThetaStep_local_error_le {f : ℝ → E → E → E} {φ y : ℝ → E}
    {τ T L₁ L₂ t₀ h h₀ M₁ M₂ : ℝ} (θ : ℝ) (hh : 0 < h) (hh₀ : h ≤ h₀)
    (hy : IsDelayODESolOn τ f φ T y) (hf : IsDelayLipschitzOn f T L₁ L₂)
    (ht : Set.Icc t₀ (t₀ + h) ⊆ Set.Icc 0 T)
    (hy_cd : ContDiffOn ℝ 2 y (Set.Icc t₀ (t₀ + h)))
    (hM₁ : ∀ t ∈ Set.Icc t₀ (t₀ + h),
      ‖iteratedDerivWithin 1 y (Set.Icc t₀ (t₀ + h)) t‖ ≤ M₁)
    (hM₂ : ∀ t ∈ Set.Icc t₀ (t₀ + h),
      ‖iteratedDerivWithin 2 y (Set.Icc t₀ (t₀ + h)) t‖ ≤ M₂) :
    ‖y (t₀ + h) - delayThetaStep f h θ t₀ (t₀ + h) (y t₀) (y (t₀ - τ)) (y (t₀ + h - τ))‖ ≤
      ((1 + h₀ * |θ| * L₁) * ((|1 - θ| + |θ|) / 2) * M₂ +
        |θ| ^ 3 * L₁ ^ 2 * M₁ * h₀ +
        (1 / 2) * θ ^ 2 * L₁ ^ 2 * M₂ * h₀ ^ 2) * h ^ 2 := by
  have ht₀_mem : t₀ ∈ Set.Icc t₀ (t₀ + h) := ⟨le_rfl, (lt_add_of_pos_right t₀ hh).le⟩
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ t₀ ht₀_mem)
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ t₀ ht₀_mem)
  have hL₁_nn : 0 ≤ L₁ := hf.nonneg_left
  have hh₀_nn : 0 ≤ h₀ := hh.le.trans hh₀
  let y1 := iteratedDerivWithin 1 y (Set.Icc t₀ (t₀ + h))
  let D := y (t₀ + h) - (y t₀ + (h * (1 - θ)) • y1 t₀ + (h * θ) • y1 (t₀ + h))
  let E_step := y (t₀ + h) - delayThetaStep f h θ t₀ (t₀ + h) (y t₀) (y (t₀ - τ)) (y (t₀ + h - τ))
  have hD : ‖D‖ ≤ ((|1 - θ| + |θ|) / 2) * M₂ * h ^ 2 :=
    norm_thetaQuadDefect_le_of_real θ hh hy_cd hM₂
  have hmaster : ‖E_step - D‖ ≤ h * |θ| * L₁ * ‖D‖ + |θ| ^ 3 * L₁ ^ 2 * M₁ * h ^ 3 +
      (1 / 2) * θ ^ 2 * L₁ ^ 2 * M₂ * h ^ 4 :=
    norm_delayThetaStep_sub_quadDefect_le θ hh le_rfl hy hf ht hy_cd hM₁ hM₂
  have htri : ‖E_step‖ ≤ ‖E_step - D‖ + ‖D‖ := by
    simpa only [sub_add_cancel] using norm_add_le (E_step - D) D
  have hc1 : 1 + h * |θ| * L₁ ≤ 1 + h₀ * |θ| * L₁ := by
    linarith [mul_le_mul_of_nonneg_right hh₀ (mul_nonneg (abs_nonneg θ) hL₁_nn)]
  have hp1 : |θ| ^ 3 * L₁ ^ 2 * M₁ * h ^ 3 ≤ |θ| ^ 3 * L₁ ^ 2 * M₁ * h₀ * h ^ 2 := by
    rw [show h ^ 3 = h * h ^ 2 by ring, mul_assoc (|θ| ^ 3 * L₁ ^ 2 * M₁)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh₀ (sq_nonneg h)) (by positivity)
  have hp2 : (1 / 2) * θ ^ 2 * L₁ ^ 2 * M₂ * h ^ 4 ≤
      (1 / 2) * θ ^ 2 * L₁ ^ 2 * M₂ * h₀ ^ 2 * h ^ 2 := by
    rw [show h ^ 4 = h ^ 2 * h ^ 2 by ring, mul_assoc ((1 / 2) * θ ^ 2 * L₁ ^ 2 * M₂)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh.le hh₀ 2) (sq_nonneg h)) (by positivity)
  have hp0 := mul_le_mul hc1 hD (norm_nonneg D) (by positivity)
  change ‖E_step‖ ≤ _
  linarith [htri, hmaster]

/-- **Third-order ($O(h^3)$) local truncation error of `delayThetaStep` at $\theta = 1/2$**:
for any classical DDE solution $y$ on $[0, T]$ that is $C^3$ on $[t_0, t_0 + h] \subseteq [0, T]$
($0 < h \le h_0$) with $\|y'\| \le M_1$, $\|y''\| \le M_2$, and $\|y'''\| \le M_3$, the improved
trapezoidal step ($\theta = 1/2$) has local truncation error bounded by $C_2 h^3$. -/
theorem norm_delayThetaStep_half_local_error_le {f : ℝ → E → E → E} {φ y : ℝ → E}
    {τ T L₁ L₂ t₀ h h₀ M₁ M₂ M₃ : ℝ} (hh : 0 < h) (hh₀ : h ≤ h₀)
    (hy : IsDelayODESolOn τ f φ T y) (hf : IsDelayLipschitzOn f T L₁ L₂)
    (ht : Set.Icc t₀ (t₀ + h) ⊆ Set.Icc 0 T)
    (hy_cd : ContDiffOn ℝ 3 y (Set.Icc t₀ (t₀ + h)))
    (hM₁ : ∀ t ∈ Set.Icc t₀ (t₀ + h),
      ‖iteratedDerivWithin 1 y (Set.Icc t₀ (t₀ + h)) t‖ ≤ M₁)
    (hM₂ : ∀ t ∈ Set.Icc t₀ (t₀ + h),
      ‖iteratedDerivWithin 2 y (Set.Icc t₀ (t₀ + h)) t‖ ≤ M₂)
    (hM₃ : ∀ t ∈ Set.Icc t₀ (t₀ + h),
      ‖iteratedDerivWithin 3 y (Set.Icc t₀ (t₀ + h)) t‖ ≤ M₃) :
    ‖y (t₀ + h) -
        delayThetaStep f h (1 / 2) t₀ (t₀ + h) (y t₀) (y (t₀ - τ)) (y (t₀ + h - τ))‖ ≤
      ((1 + h₀ * L₁ / 2) * (M₃ / 12) + L₁ ^ 2 * M₁ / 8 + L₁ ^ 2 * M₂ * h₀ / 8) * h ^ 3 := by
  have ht₀_mem : t₀ ∈ Set.Icc t₀ (t₀ + h) := ⟨le_rfl, (lt_add_of_pos_right t₀ hh).le⟩
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ t₀ ht₀_mem)
  have hL₁_nn : 0 ≤ L₁ := hf.nonneg_left; have hh₀_nn : 0 ≤ h₀ := hh.le.trans hh₀
  let y1 := iteratedDerivWithin 1 y (Set.Icc t₀ (t₀ + h))
  let D := y (t₀ + h) - (y t₀ + (h * (1 - 1 / 2)) • y1 t₀ + (h * (1 / 2)) • y1 (t₀ + h))
  let E_step :=
    y (t₀ + h) - delayThetaStep f h (1 / 2) t₀ (t₀ + h) (y t₀) (y (t₀ - τ)) (y (t₀ + h - τ))
  have hD : ‖D‖ ≤ M₃ / 12 * h ^ 3 := by
    have hD_eq : D = y (t₀ + h) - (y t₀ + (h / 2) • (y1 t₀ + y1 (t₀ + h))) := by
      dsimp only [D]; module
    rw [hD_eq]; exact norm_trapezoidalQuadDefect_le hh hy_cd hM₃
  have hmaster : ‖E_step - D‖ ≤
      (h * L₁ / 2) * ‖D‖ + L₁ ^ 2 * M₁ / 8 * h ^ 3 + L₁ ^ 2 * M₂ / 8 * h ^ 4 := by
    refine (norm_delayThetaStep_sub_quadDefect_le (1 / 2) hh (by norm_num) hy hf ht hy_cd
      hM₁ hM₂).trans_eq ?_
    rw [show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]; ring
  have htri : ‖E_step‖ ≤ ‖E_step - D‖ + ‖D‖ := by
    simpa only [sub_add_cancel] using norm_add_le (E_step - D) D
  have hc1 : 1 + h * L₁ / 2 ≤ 1 + h₀ * L₁ / 2 := by
    linarith [mul_le_mul_of_nonneg_right hh₀ hL₁_nn]
  have hp0 := mul_le_mul hc1 hD (norm_nonneg D) (by positivity)
  have hp1 : L₁ ^ 2 * M₂ / 8 * h ^ 4 ≤ L₁ ^ 2 * M₂ * h₀ / 8 * h ^ 3 := by
    rw [show L₁ ^ 2 * M₂ / 8 * h ^ 4 = (L₁ ^ 2 * M₂ / 8) * (h * h ^ 3) by ring,
      show L₁ ^ 2 * M₂ * h₀ / 8 * h ^ 3 = (L₁ ^ 2 * M₂ / 8) * (h₀ * h ^ 3) by ring]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hh₀ (pow_nonneg hh.le 3)) (by positivity)
  change ‖E_step‖ ≤ _
  linarith [htri, hmaster]

/-- **Principal leading-error expansion of `delayThetaStep`**: for any classical DDE solution $y$
on $[0, T]$ that is $C^3$ on $[t_0, t_0 + h] \subseteq [0, T]$ ($0 < h \le h_0$) with bounds
$M_1, M_2, M_3$ on its first three derivatives, the local truncation error of `delayThetaStep`
differs from $(\frac{1}{2} - \theta) h^2 y''(t_0)$ by at most $O(h^3)$. -/
theorem norm_delayThetaStep_sub_leading_le {f : ℝ → E → E → E} {φ y : ℝ → E}
    {τ T L₁ L₂ t₀ h h₀ M₁ M₂ M₃ : ℝ} (θ : ℝ) (hh : 0 < h) (hh₀ : h ≤ h₀)
    (hy : IsDelayODESolOn τ f φ T y) (hf : IsDelayLipschitzOn f T L₁ L₂)
    (ht : Set.Icc t₀ (t₀ + h) ⊆ Set.Icc 0 T)
    (hy_cd : ContDiffOn ℝ 3 y (Set.Icc t₀ (t₀ + h)))
    (hM₁ : ∀ t ∈ Set.Icc t₀ (t₀ + h),
      ‖iteratedDerivWithin 1 y (Set.Icc t₀ (t₀ + h)) t‖ ≤ M₁)
    (hM₂ : ∀ t ∈ Set.Icc t₀ (t₀ + h),
      ‖iteratedDerivWithin 2 y (Set.Icc t₀ (t₀ + h)) t‖ ≤ M₂)
    (hM₃ : ∀ t ∈ Set.Icc t₀ (t₀ + h),
      ‖iteratedDerivWithin 3 y (Set.Icc t₀ (t₀ + h)) t‖ ≤ M₃) :
    ‖(y (t₀ + h) -
          delayThetaStep f h θ t₀ (t₀ + h) (y t₀) (y (t₀ - τ)) (y (t₀ + h - τ))) -
        ((1 / 2 - θ) * h ^ 2) • iteratedDerivWithin 2 y (Set.Icc t₀ (t₀ + h)) t₀‖ ≤
      ((1 / 12 + |1 / 2 - θ| / 2) * M₃ +
        |θ| * ((|1 - θ| + |θ|) / 2) * L₁ * M₂ +
        |θ| ^ 3 * L₁ ^ 2 * M₁ +
        (1 / 2) * θ ^ 2 * L₁ ^ 2 * M₂ * h₀) * h ^ 3 := by
  have ht₀_mem : t₀ ∈ Set.Icc t₀ (t₀ + h) := ⟨le_rfl, (lt_add_of_pos_right t₀ hh).le⟩
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ t₀ ht₀_mem)
  have hL₁_nn : 0 ≤ L₁ := hf.nonneg_left
  let y1 := iteratedDerivWithin 1 y (Set.Icc t₀ (t₀ + h))
  let y2 := iteratedDerivWithin 2 y (Set.Icc t₀ (t₀ + h))
  let D := y (t₀ + h) - (y t₀ + (h * (1 - θ)) • y1 t₀ + (h * θ) • y1 (t₀ + h))
  let E_step := y (t₀ + h) - delayThetaStep f h θ t₀ (t₀ + h) (y t₀) (y (t₀ - τ)) (y (t₀ + h - τ))
  have hD : ‖D‖ ≤ ((|1 - θ| + |θ|) / 2) * M₂ * h ^ 2 :=
    norm_thetaQuadDefect_le_of_real θ hh (hy_cd.of_le (by norm_num)) hM₂
  have hD_lead := norm_thetaQuadDefect_sub_leading_le θ hh hy_cd hM₃
  have hmaster : ‖E_step - D‖ ≤ h * |θ| * L₁ * ‖D‖ + |θ| ^ 3 * L₁ ^ 2 * M₁ * h ^ 3 +
      (1 / 2) * θ ^ 2 * L₁ ^ 2 * M₂ * h ^ 4 :=
    norm_delayThetaStep_sub_quadDefect_le θ hh (by norm_num) hy hf ht hy_cd hM₁ hM₂
  have hsplit : E_step - ((1 / 2 - θ) * h ^ 2) • y2 t₀ =
      (D - ((1 / 2 - θ) * h ^ 2) • y2 t₀) + (E_step - D) := by abel
  have hm_up : ‖E_step - D‖ ≤
      h * |θ| * L₁ * (((|1 - θ| + |θ|) / 2) * M₂ * h ^ 2) +
        |θ| ^ 3 * L₁ ^ 2 * M₁ * h ^ 3 + (1 / 2) * θ ^ 2 * L₁ ^ 2 * M₂ * h₀ * h ^ 3 := by
    refine hmaster.trans (add_le_add (add_le_add ?_ le_rfl) ?_)
    · exact mul_le_mul_of_nonneg_left hD (by positivity)
    · rw [show h ^ 4 = h * h ^ 3 by ring, mul_assoc ((1 / 2) * θ ^ 2 * L₁ ^ 2 * M₂)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hh₀ (pow_nonneg hh.le 3)) (by positivity)
  change ‖E_step - ((1 / 2 - θ) * h ^ 2) • y2 t₀‖ ≤ _
  rw [hsplit]
  exact ((norm_add_le _ _).trans (add_le_add hD_lead hm_up)).trans_eq (by ring)

/-- **Joint state and delayed-state Lipschitz sensitivity of `delayThetaStep`**: when $f$ satisfies
`IsDelayLipschitzOn f T L₁ L₂`, $h \ge 0$, and $t_0, t_1 \in [0, T]$, perturbing $(y_0, u_0, u_1)$
to $(z_0, v_0, v_1)$ shifts `delayThetaStep` by at most explicit polynomial multiples of
$\|y_0 - z_0\|$, $\|u_0 - v_0\|$, and $\|u_1 - v_1\|$. -/
theorem norm_delayThetaStep_lipschitz_le {f : ℝ → E → E → E} {T L₁ L₂ h t₀ t₁ : ℝ} (θ : ℝ)
    (hf : IsDelayLipschitzOn f T L₁ L₂) (hh : 0 ≤ h)
    (ht₀ : t₀ ∈ Set.Icc 0 T) (ht₁ : t₁ ∈ Set.Icc 0 T)
    (y₀ u₀ u₁ z₀ v₀ v₁ : E) :
    ‖delayThetaStep f h θ t₀ t₁ y₀ u₀ u₁ - delayThetaStep f h θ t₀ t₁ z₀ v₀ v₁‖ ≤
      (1 + h * |θ| * L₁ + (h * |θ| * L₁) ^ 2) * (1 + h * |1 - θ| * L₁) * ‖y₀ - z₀‖ +
        h * |1 - θ| * (1 + h * |θ| * L₁ + (h * |θ| * L₁) ^ 2) * L₂ * ‖u₀ - v₀‖ +
        h * |θ| * (1 + h * |θ| * L₁) * L₂ * ‖u₁ - v₁‖ := by
  have hL₁ : 0 ≤ L₁ := hf.nonneg_left
  let k₁ := delayThetaK1 f t₀ y₀ u₀; let k₁' := delayThetaK1 f t₀ z₀ v₀
  let w₂ := y₀ + (h * (1 - θ)) • k₁; let w₂' := z₀ + (h * (1 - θ)) • k₁'
  let k₂ := delayThetaK2 f h θ t₀ t₁ y₀ u₀ u₁; let k₂' := delayThetaK2 f h θ t₀ t₁ z₀ v₀ v₁
  let w₃ := w₂ + (h * θ) • k₂; let w₃' := w₂' + (h * θ) • k₂'
  let k₃ := delayThetaK3 f h θ t₀ t₁ y₀ u₀ u₁; let k₃' := delayThetaK3 f h θ t₀ t₁ z₀ v₀ v₁
  have hk₁ : ‖k₁ - k₁'‖ ≤ L₁ * ‖y₀ - z₀‖ + L₂ * ‖u₀ - v₀‖ := by
    dsimp only [k₁, k₁']; rw [delayThetaK1_def, delayThetaK1_def]
    exact hf.norm_sub_le ht₀ y₀ z₀ u₀ v₀
  have hw₂ : ‖w₂ - w₂'‖ ≤
      (1 + h * |1 - θ| * L₁) * ‖y₀ - z₀‖ + h * |1 - θ| * L₂ * ‖u₀ - v₀‖ := by
    have hsub : w₂ - w₂' = (y₀ - z₀) + (h * (1 - θ)) • (k₁ - k₁') := by dsimp only [w₂, w₂']; module
    rw [hsub]
    refine (norm_add_smul_le _ _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hh]
    exact (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hk₁ (mul_nonneg hh (abs_nonneg _)))).trans_eq (by ring)
  have hk₂ : ‖k₂ - k₂'‖ ≤ L₁ * ‖w₂ - w₂'‖ + L₂ * ‖u₁ - v₁‖ := by
    dsimp only [k₂, k₂']; rw [delayThetaK2_def, delayThetaK2_def]
    exact hf.norm_sub_le ht₁ w₂ w₂' u₁ v₁
  have hw₃ : ‖w₃ - w₃'‖ ≤ (1 + h * |θ| * L₁) * ‖w₂ - w₂'‖ + h * |θ| * L₂ * ‖u₁ - v₁‖ := by
    have hsub : w₃ - w₃' = (w₂ - w₂') + (h * θ) • (k₂ - k₂') := by dsimp only [w₃, w₃']; module
    rw [hsub]
    refine (norm_add_smul_le _ _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hh]
    exact (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hk₂ (mul_nonneg hh (abs_nonneg _)))).trans_eq (by ring)
  have hk₃ : ‖k₃ - k₃'‖ ≤ L₁ * ‖w₃ - w₃'‖ + L₂ * ‖u₁ - v₁‖ := by
    dsimp only [k₃, k₃']; rw [delayThetaK3_def, delayThetaK3_def]
    exact hf.norm_sub_le ht₁ w₃ w₃' u₁ v₁
  have hstep : delayThetaStep f h θ t₀ t₁ y₀ u₀ u₁ - delayThetaStep f h θ t₀ t₁ z₀ v₀ v₁ =
      (w₂ - w₂') + (h * θ) • (k₃ - k₃') := by
    rw [delayThetaStep_def, delayThetaStep_def]; dsimp only [w₂, w₂', k₁, k₁', k₃, k₃']; module
  rw [hstep]
  refine (norm_add_smul_le _ _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hh]
  have h1 := mul_le_mul_of_nonneg_left (hk₃.trans
    (add_le_add (mul_le_mul_of_nonneg_left hw₃ hL₁) le_rfl)) (mul_nonneg hh (abs_nonneg θ))
  have h2 := mul_le_mul_of_nonneg_left hw₂
    (by positivity : 0 ≤ 1 + h * |θ| * L₁ + (h * |θ| * L₁) ^ 2)
  linarith

end OneStepError

/-! ### 3. Discrete Grönwall and Uniform-Grid Regularity Toolkit -/

section DiscreteGronwallToolkit

/-- Upper bound for the scaled geometric sum $h \sum_{j=0}^{n-1} (1 + h \Lambda)^j$ by the
continuous Grönwall envelope $\psi_\Lambda(n h)$ for $h \ge 0$ and $\Lambda \ge 0$. -/
lemma mul_geom_sum_le_gronwallEnvelope {h Λ : ℝ} (hh : 0 ≤ h) (hΛ : 0 ≤ Λ) (n : ℕ) :
    h * (∑ j ∈ Finset.range n, (1 + h * Λ) ^ j) ≤ gronwallEnvelope Λ ((n : ℝ) * h) := by
  rcases hΛ.eq_or_lt with rfl | hΛ_pos
  · simp [mul_comm]
  · rcases hh.eq_or_lt with rfl | hh_pos
    · simp
    · have hhΛ_pos : 0 < h * Λ := mul_pos hh_pos hΛ_pos
      rw [geom_sum_eq (by linarith), gronwallEnvelope_of_ne_zero hΛ_pos.ne']
      have hpow : (1 + h * Λ) ^ n ≤ Real.exp (Λ * ((n : ℝ) * h)) := calc
        (1 + h * Λ) ^ n ≤ (Real.exp (h * Λ)) ^ n :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (h * Λ)]) n
        _ = Real.exp (Λ * ((n : ℝ) * h)) := by rw [← Real.exp_nat_mul]; ring_nf
      have hident : h * (((1 + h * Λ) ^ n - 1) / (1 + h * Λ - 1)) =
          ((1 + h * Λ) ^ n - 1) / Λ := by
        have := hh_pos.ne'; have := hΛ_pos.ne'; field_simp; ring
      rw [hident]; exact div_le_div_of_nonneg_right (by linarith) hΛ_pos.le

/-- Strong-induction discrete Grönwall lemma for delay recurrences: if $e_0 = 0$ and whenever
$e_j \le B$ for all $j \le k < N$ we have $e_{k+1} \le q B + c$ (with $c, q \ge 0$), then
$e_n \le c \sum_{j=0}^{n-1} q^j$ for all $n \le N$. -/
lemma delay_geom_sum_induction {e : ℕ → ℝ} {c q : ℝ} {N : ℕ}
    (hc : 0 ≤ c) (hq : 0 ≤ q) (he0 : e 0 = 0)
    (hstep : ∀ k < N, ∀ B : ℝ, 0 ≤ B → (∀ j ≤ k, e j ≤ B) → e (k + 1) ≤ q * B + c)
    {n : ℕ} (hn : n ≤ N) :
    e n ≤ c * ∑ j ∈ Finset.range n, q ^ j := by
  let B : ℕ → ℝ := fun k ↦ c * ∑ j ∈ Finset.range k, q ^ j
  have hB_nn : ∀ k, 0 ≤ B k := fun k ↦
    mul_nonneg hc (Finset.sum_nonneg fun j _ ↦ pow_nonneg hq j)
  have hB_mono : Monotone B := fun i j hij ↦
    mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij) fun _ _ _ ↦ pow_nonneg hq _) hc
  have hB_succ : ∀ k, q * B k + c = B (k + 1) := fun k ↦ by
    dsimp only [B]; rw [Finset.sum_range_succ']; simp_rw [pow_succ', ← Finset.mul_sum, pow_zero]
    ring
  have hind : ∀ k ≤ N, ∀ j ≤ k, e j ≤ B j := by
    intro k hkN
    induction k with
    | zero =>
      intro j hj; rw [Nat.le_zero.mp hj, he0]
      dsimp only [B]; rw [Finset.range_zero, Finset.sum_empty, mul_zero]
    | succ k ih =>
      have hk_lt : k < N := Nat.lt_of_succ_le hkN
      intro j hj
      rcases Nat.of_le_succ hj with hjk | rfl
      · exact ih hk_lt.le j hjk
      · exact (hstep k hk_lt (B k) (hB_nn k) fun i hi ↦
          (ih hk_lt.le i hi).trans (hB_mono hi)).trans_eq (hB_succ k)
  exact hind n hn n le_rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Delayed-state approximation bound: if $m h = \tau$, $y$ matches $\varphi$ on $[-\tau, 0]$,
and the grid error at $k - m$ is bounded by $B \ge 0$ when $m \le k$, then
$\|\mathrm{delayApprox}\,\varphi\,h\,m\,z\,k - y(t_k - \tau)\| \le B$. -/
lemma norm_delayApprox_sub_exact_le_of_bound {f : ℝ → E → E → E} {φ y : ℝ → E}
    {τ T h B : ℝ} {m k : ℕ} (hh : 0 ≤ h) (hB : 0 ≤ B) (hτ : (m : ℝ) * h = τ)
    (hy : IsDelayODESolOn τ f φ T y) (z : ℕ → E)
    (hprev : m ≤ k → ‖z (k - m) - y (gridTime h (k - m))‖ ≤ B) :
    ‖delayApprox φ h m z k - y (gridTime h k - τ)‖ ≤ B := by
  by_cases hmk : m ≤ k
  · rw [delayApprox_of_ge φ h z hmk, ← hτ, gridTime_sub_delay h hmk]
    exact hprev hmk
  · have hkm : k < m := lt_of_not_ge hmk
    rw [delayApprox_of_lt φ h z hkm, gridTime_def, ← hτ]
    have hmem : (k : ℝ) * h - (m : ℝ) * h ∈ Set.Icc (-τ) 0 := by
      rw [← hτ, ← neg_mul]; exact delayApprox_time_mem_Icc_of_lt hh hkm
    rw [hy.eqOn hmem, sub_self, norm_zero]
    exact hB

/-- Every grid subinterval $[t_k, t_{k+1}]$ ($k < N$) lies inside $[0, T]$ when $h \ge 0$ and
$N h \le T$. -/
lemma gridTime_Icc_subset {h T : ℝ} {N k : ℕ} (hh : 0 ≤ h) (hNT : (N : ℝ) * h ≤ T)
    (hk : k < N) : Set.Icc (gridTime h k) (gridTime h (k + 1)) ⊆ Set.Icc 0 T := fun _ hs ↦
  ⟨(by rw [gridTime_def]; positivity : 0 ≤ gridTime h k).trans hs.1,
    hs.2.trans (by
      rw [gridTime_def]
      have hkle : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.succ_le_of_lt hk)
      exact (mul_le_mul_of_nonneg_right hkle hh).trans hNT)⟩

/-- If $h > 0$, $N h \le T$, and $T \le 0$, then necessarily $N = 0$. -/
lemma eq_zero_of_mul_le_nonpos {h T : ℝ} {N : ℕ} (hh : 0 < h) (hNT : (N : ℝ) * h ≤ T)
    (hT : T ≤ 0) : N = 0 := by
  by_contra hN_ne
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN_ne)
  linarith [mul_pos hN_pos hh]

private lemma iteratedDerivWithin_Icc_subset_eq {y : ℝ → E} {a b c d : ℝ} {r : ℕ}
    (hab : a < b) (hsub : Set.Icc a b ⊆ Set.Icc c d)
    (hy : ContDiffOn ℝ r y (Set.Icc c d)) :
    ∀ k : ℕ, (k : WithTop ℕ∞) ≤ r → ∀ t ∈ Set.Icc a b,
      iteratedDerivWithin k y (Set.Icc a b) t = iteratedDerivWithin k y (Set.Icc c d) t := by
  have hcd : c < d :=
    (hsub ⟨le_rfl, hab.le⟩).1.trans_lt (hab.trans_le (hsub ⟨hab.le, le_rfl⟩).2)
  intro k
  induction k with
  | zero => intro _ _ _; rfl
  | succ k ih =>
    intro hk1 t ht
    have hk_lt : (k : WithTop ℕ∞) < r :=
      (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self k))).trans_le hk1
    have ih_eq : Set.EqOn (iteratedDerivWithin k y (Set.Icc a b))
        (iteratedDerivWithin k y (Set.Icc c d)) (Set.Icc a b) := fun s hs ↦ ih hk_lt.le s hs
    have hd_cd : HasDerivWithinAt (iteratedDerivWithin k y (Set.Icc c d))
        (iteratedDerivWithin (k + 1) y (Set.Icc c d) t) (Set.Icc c d) t := by
      rw [iteratedDerivWithin_succ]
      exact (hy.differentiableOn_iteratedDerivWithin hk_lt
        (uniqueDiffOn_Icc hcd) t (hsub ht)).hasDerivWithinAt
    rw [iteratedDerivWithin_succ]
    exact ((hd_cd.mono hsub).congr ih_eq (ih_eq ht)).derivWithin (uniqueDiffOn_Icc hab t ht)

/-- Uniform derivative bound across all grid subintervals: if $y$ is $C^r$ on $[0, T]$ ($T > 0$)
and $k \le r$, compactness yields a single constant $M \ge 0$ bounding the $k$-th iterated
derivative of $y$ on every grid subinterval $[t_j, t_{j+1}] \subseteq [0, T]$. -/
lemma exists_grid_deriv_bound {y : ℝ → E} {T : ℝ} {r : ℕ} (hT : 0 < T)
    (hy_cd : ContDiffOn ℝ r y (Set.Icc 0 T)) (k : ℕ) (hk : (k : WithTop ℕ∞) ≤ r) :
    ∃ M ≥ 0, ∀ {h : ℝ} {N j : ℕ}, 0 < h → (N : ℝ) * h ≤ T → j < N →
      ∀ t ∈ Set.Icc (gridTime h j) (gridTime h (j + 1)),
        ‖iteratedDerivWithin k y (Set.Icc (gridTime h j) (gridTime h (j + 1))) t‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    (hy_cd.continuousOn_iteratedDerivWithin (m := k) hk (uniqueDiffOn_Icc hT))
  refine ⟨max M 0, le_max_right _ _, fun {h N j} hh hNT hj t ht ↦ ?_⟩
  have hsub := gridTime_Icc_subset hh.le hNT hj
  have hlt : gridTime h j < gridTime h (j + 1) := by
    rw [gridTime_succ]; exact lt_add_of_pos_right _ hh
  rw [iteratedDerivWithin_Icc_subset_eq hlt hsub hy_cd k hk t ht]
  exact (hM t (hsub ht)).trans (le_max_left _ _)

private lemma hasDerivAt_gronwallEnvelope (Λ s : ℝ) :
    HasDerivAt (gronwallEnvelope Λ) (Real.exp (Λ * s)) s := by
  by_cases hΛ : Λ = 0
  · subst hΛ
    have heq : gronwallEnvelope 0 = id := funext gronwallEnvelope_zero_left
    rw [heq, zero_mul, Real.exp_zero]; exact hasDerivAt_id s
  · have heq : gronwallEnvelope Λ = fun u ↦ (Real.exp (Λ * u) - 1) / Λ :=
      funext (gronwallEnvelope_of_ne_zero hΛ)
    rw [heq]
    exact (((((hasDerivAt_id s).const_mul Λ).exp).sub_const 1).div_const Λ).congr_deriv
      (by dsimp only [id]; field_simp)

/-- Joint monotonicity of `gronwallEnvelope`: if $\Lambda_1 \le \Lambda_2$, $\Lambda_2 \ge 0$,
and $0 \le t_1 \le t_2$, then $\psi_{\Lambda_1}(t_1) \le \psi_{\Lambda_2}(t_2)$. -/
lemma gronwallEnvelope_mono {Λ₁ Λ₂ t₁ t₂ : ℝ}
    (hΛ : Λ₁ ≤ Λ₂) (hΛ₂ : 0 ≤ Λ₂) (ht₁ : 0 ≤ t₁) (ht : t₁ ≤ t₂) :
    gronwallEnvelope Λ₁ t₁ ≤ gronwallEnvelope Λ₂ t₂ := by
  have hstep1 : gronwallEnvelope Λ₁ t₁ ≤ gronwallEnvelope Λ₂ t₁ := by
    have h0 := norm_le_of_hasDerivWithinAt_le
      (G := fun _ : ℝ ↦ (0 : ℝ)) (G' := fun _ : ℝ ↦ (0 : ℝ))
      (B := fun u ↦ gronwallEnvelope Λ₂ u - gronwallEnvelope Λ₁ u)
      (B' := fun u ↦ Real.exp (Λ₂ * u) - Real.exp (Λ₁ * u))
      ht₁ rfl (by simp)
      (fun u _ ↦ hasDerivWithinAt_const u _ 0)
      (fun u ↦ (hasDerivAt_gronwallEnvelope Λ₂ u).sub (hasDerivAt_gronwallEnvelope Λ₁ u))
      (fun u hu ↦ by
        rw [norm_zero, sub_nonneg, Real.exp_le_exp]
        exact mul_le_mul_of_nonneg_right hΛ hu.1)
    rwa [norm_zero, sub_nonneg] at h0
  have hstep2 : gronwallEnvelope Λ₂ t₁ ≤ gronwallEnvelope Λ₂ t₂ := by
    rcases hΛ₂.eq_or_lt with rfl | hΛ₂_pos
    · simpa using ht
    · rw [gronwallEnvelope_of_ne_zero hΛ₂_pos.ne', gronwallEnvelope_of_ne_zero hΛ₂_pos.ne']
      exact div_le_div_of_nonneg_right
        (sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hΛ₂)) 1) hΛ₂
  exact hstep1.trans hstep2

end DiscreteGronwallToolkit

end Papers.arxiv_2102_06925
