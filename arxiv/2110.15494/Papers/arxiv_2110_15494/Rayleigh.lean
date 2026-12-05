module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William W Symes, "Error bounds for extended
   source inversion applied to an acoustic transmission inverse problem", arXiv:2110.15494,
   https://arxiv.org/abs/2110.15494, DOI: https://doi.org/10.1088/1361-6420/ac8cac. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Rayleigh Quotient Perturbation and Algebraic Bounds

Self-contained elementary Hilbert-space Rayleigh quotient perturbation bounds, a rational
counterexample refuting the unnormalized $\eta(1+\eta)$ estimate from the source paper,
sharp algebraic peak and inverse-peak bounds for $|y| / (1 + y^2)^2$, and the unconditional
orthogonal noise-signal quadratic inequality.

## Main declarations

- `abs_rayleigh_sub_rayleigh_le_of_add_ne_zero`: sharp $2 M \eta$ perturbation bound for Rayleigh
  quotients of a bounded symmetric linear operator $B$ whenever $d_0 \ne 0$ and $d_0 + n \ne 0$.
- `abs_rayleigh_sub_rayleigh_le`: sharp $2 M (\|n\| / \|d_0\|)$ Rayleigh quotient perturbation
  bound under $\|n\| < \|d_0\|$, valid in any real inner product space without completeness or
  finite-dimensionality assumptions.
- `abs_rayleigh_sub_rayleigh_le_opNorm`: operator-norm specialization of
  `abs_rayleigh_sub_rayleigh_le` with $M = \|B\|$.
- `rayleigh_symes_bound_false`: compiling counterexample in `EuclideanSpace ℝ (Fin 2)` refuting
  the $M \eta (1 + \eta)$ Rayleigh perturbation bound.
- `abs_div_one_add_sq_sq_le`, `abs_div_one_add_sq_sq_optimal`, `one_add_sq_sq_div_le_optimal`,
  `one_add_sq_sq_div_optimal`, `inv_le_div_one_add_sq_sq_of_le`,
  `exists_pos_one_add_sq_sq_div_le`, `two_mul_le_div_two_add_iff`: exact algebraic peak
  ($3\sqrt{3}/16$) and inverse-peak ($16/(3\sqrt{3})$) estimates for $|y| / (1 + y^2)^2$.
- `sq_weighted_sum_le_add_mul_sum_sq`: unconditional orthogonal noise-signal inequality
  $p^2 a^2 + b^2 \le (p + \eta)^2 (a^2 + b^2)$ for $p + \eta \le 1$, $x^2 + b^2 = \eta^2$, and
  $1 - x \le a$.

## Source correspondence

`paper.ltx`:
- `\label{eqn:gradlip}` (ll. 918–922): repaired by `abs_rayleigh_sub_rayleigh_le` and refuted by
  `rayleigh_symes_bound_false`.
- Algebraic peak calculation and `\label{eqn:mnoisebndrev}` (ll. 923–926, 990–1028):
  `abs_div_one_add_sq_sq_le`, `abs_div_one_add_sq_sq_optimal`, `one_add_sq_sq_div_le_optimal`,
  `one_add_sq_sq_div_optimal`, `inv_le_div_one_add_sq_sq_of_le`,
  `exists_pos_one_add_sq_sq_div_le`, and `two_mul_le_div_two_add_iff`.
- `\label{thm:ipnoisesuf}` (ll. 1093–1199): `sq_weighted_sum_le_add_mul_sum_sq`.

## Formalization Notes

In `paper.ltx`, `\label{eqn:gradlip}` (l. 921) writes
$|\langle d + d_*, B(d - d_*) \rangle| \le \max_t |b(t; m, \alpha)| \eta (1 + \eta) \|d_*\|^2$
for the difference of two Rayleigh quotients $\langle d, B d \rangle / \|d\|^2 -
\langle d_*, B d_* \rangle / \|d_*\|^2$, omitting the distinct denominators $\|d\|^2$ and
$\|d_*\|^2$ (and underbounding $\|d + d_*\| = \|2 d_* + n\|$). The normalized bound
$M \eta (1 + \eta)$ is false (`rayleigh_symes_bound_false`: on `EuclideanSpace ℝ (Fin 2)` with the
coordinate swap $B(x_0, x_1) = (x_1, x_0)$, $M = 1$, $d_0 = (1, 0)$, and $n = (0, 1/10)$, the
Rayleigh difference is $20/101 > 11/100 = \eta(1+\eta)$). The sharp general constant is $2 M \eta$
(`abs_rayleigh_sub_rayleigh_le`).
-/

public section

noncomputable section

namespace Papers.arxiv_2110_15494

section Perturbation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma norm_linComb_eq_one {u e : E} (hu : ‖u‖ = 1) (he : ‖e‖ = 1)
    (hue : inner ℝ u e = 0) {x y : ℝ} (hxy : x ^ 2 + y ^ 2 = 1) :
    ‖x • u + y • e‖ = 1 := by
  have hsq : ‖x • u + y • e‖ ^ 2 = 1 ^ 2 := by
    have horth : inner ℝ (x • u) (y • e) = 0 := by
      simp [real_inner_smul_left, real_inner_smul_right, hue]
    rw [norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
      hu, he, one_pow, mul_one, mul_one, hxy]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

private lemma inner_linComb_self (B : E →L[ℝ] E)
    (hBsym : ∀ x y, inner ℝ x (B y) = inner ℝ (B x) y) (u e : E) (x y : ℝ) :
    inner ℝ (x • u + y • e) (B (x • u + y • e)) =
      x ^ 2 * inner ℝ u (B u) + 2 * x * y * inner ℝ u (B e) +
        y ^ 2 * inner ℝ e (B e) := by
  have heu : inner ℝ e (B u) = inner ℝ u (B e) := by
    rw [hBsym, real_inner_comm]
  simp only [map_add, map_smul, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, heu]
  ring

/-- Sharp perturbation bound for Rayleigh quotients of a symmetric bounded linear operator `B` on
any real inner product space, requiring only `d₀ ≠ 0` and `d₀ + n ≠ 0`. -/
theorem abs_rayleigh_sub_rayleigh_le_of_add_ne_zero (B : E →L[ℝ] E)
    (hBsym : ∀ x y, inner ℝ x (B y) = inner ℝ (B x) y)
    {M : ℝ} (hBbound : ∀ x, ‖x‖ = 1 → |inner ℝ x (B x)| ≤ M)
    {d₀ n : E} (hd₀ : d₀ ≠ 0) (hdn : d₀ + n ≠ 0) :
    |inner ℝ (d₀ + n) (B (d₀ + n)) / ‖d₀ + n‖ ^ 2 -
        inner ℝ d₀ (B d₀) / ‖d₀‖ ^ 2| ≤
      2 * M * (‖n‖ / ‖d₀‖) := by
  have hd₀_pos : 0 < ‖d₀‖ := norm_pos_iff.mpr hd₀
  have hdn_pos : 0 < ‖d₀ + n‖ := norm_pos_iff.mpr hdn
  let u : E := ‖d₀‖⁻¹ • d₀
  let v : E := ‖d₀‖⁻¹ • n
  let w : E := u + v
  have hu_norm : ‖u‖ = 1 := by
    simp [u, norm_smul, hd₀_pos.ne']
  have hv_norm : ‖v‖ = ‖n‖ / ‖d₀‖ := by
    simp [v, norm_smul, div_eq_inv_mul]
  have hw_eq : w = ‖d₀‖⁻¹ • (d₀ + n) := by
    simp [w, u, v, smul_add]
  have hw_norm : ‖w‖ = ‖d₀ + n‖ / ‖d₀‖ := by
    rw [hw_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hd₀_pos.le),
      div_eq_inv_mul]
  have hw_pos : 0 < ‖w‖ := by
    rw [hw_norm]
    exact div_pos hdn_pos hd₀_pos
  let u' : E := ‖w‖⁻¹ • w
  have hu'_norm : ‖u'‖ = 1 := by
    simp [u', norm_smul, hw_pos.ne']
  have hR₀ : inner ℝ d₀ (B d₀) / ‖d₀‖ ^ 2 = inner ℝ u (B u) := by
    simp only [u, map_smul, real_inner_smul_left, real_inner_smul_right]
    field_simp [hd₀_pos.ne']
  have hu'_eq : u' = ‖d₀ + n‖⁻¹ • (d₀ + n) := by
    rw [show u' = ‖w‖⁻¹ • w from rfl, hw_norm, hw_eq, smul_smul]
    congr 1
    field_simp [hd₀_pos.ne', hdn_pos.ne']
  have hR₁ : inner ℝ (d₀ + n) (B (d₀ + n)) / ‖d₀ + n‖ ^ 2 = inner ℝ u' (B u') := by
    rw [hu'_eq]
    simp only [map_smul, real_inner_smul_left, real_inner_smul_right]
    field_simp [hdn_pos.ne']
  rw [hR₁, hR₀, ← hv_norm]
  let c₁ : ℝ := inner ℝ u' u
  let r : E := u' - c₁ • u
  have huu : inner ℝ u u = 1 := by
    rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
  have hur : inner ℝ u r = 0 := by
    rw [real_inner_comm]
    simp [r, c₁, inner_sub_left, real_inner_smul_left, hu_norm]
  have hc₁r : c₁ ^ 2 + ‖r‖ ^ 2 = 1 := by
    have hsplit : u' = c₁ • u + r := by simp [r]
    have horth : inner ℝ (c₁ • u) r = 0 := by
      simp [real_inner_smul_left, hur]
    have hnorm_sq : ‖u'‖ ^ 2 = ‖c₁ • u‖ ^ 2 + ‖r‖ ^ 2 := by
      conv_lhs => rw [hsplit]
      rw [norm_add_sq_real, horth, mul_zero, add_zero]
    rw [hu'_norm, one_pow, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      hu_norm, one_pow, mul_one] at hnorm_sq
    exact hnorm_sq.symm
  let vp : E := v - inner ℝ v u • u
  have hc₁_eq : c₁ = ‖w‖⁻¹ * (1 + inner ℝ v u) := by
    rw [show c₁ = inner ℝ (‖w‖⁻¹ • (u + v)) u from rfl, real_inner_smul_left,
      inner_add_left, huu]
  have hr_eq : r = ‖w‖⁻¹ • vp := by
    calc
      r = ‖w‖⁻¹ • (u + v) - (‖w‖⁻¹ * (1 + inner ℝ v u)) • u := by
        simp [r, u', w, hc₁_eq]
      _ = ‖w‖⁻¹ • (u + v) - ‖w‖⁻¹ • ((1 + inner ℝ v u) • u) := by rw [mul_smul]
      _ = ‖w‖⁻¹ • (u + v - (1 + inner ℝ v u) • u) := (smul_sub _ _ _).symm
      _ = ‖w‖⁻¹ • vp := by
        congr 1
        rw [add_smul, one_smul]
        dsimp [vp]
        abel
  have hvp_sq : ‖vp‖ ^ 2 = ‖v‖ ^ 2 - (inner ℝ v u) ^ 2 := by
    dsimp [vp]
    have h1 : ‖inner ℝ v u • u‖ ^ 2 = (inner ℝ v u) ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, hu_norm, mul_one, sq_abs]
    have h2 : inner ℝ v (inner ℝ v u • u) = (inner ℝ v u) ^ 2 := by
      rw [real_inner_smul_right, sq]
    rw [norm_sub_sq_real, h1, h2]
    ring
  have hw_sq : ‖w‖ ^ 2 = 1 + 2 * inner ℝ v u + ‖v‖ ^ 2 := by
    dsimp [w]
    rw [norm_add_sq_real, hu_norm, one_pow, real_inner_comm u v]
  have hvp_le : ‖vp‖ ≤ ‖v‖ * ‖w‖ := by
    refine (sq_le_sq₀ (norm_nonneg vp) (mul_nonneg (norm_nonneg v) hw_pos.le)).mp ?_
    rw [mul_pow, hvp_sq, hw_sq]
    nlinarith [sq_nonneg (inner ℝ v u + ‖v‖ ^ 2)]
  have hr_le : ‖r‖ ≤ ‖v‖ := by
    rw [hr_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hw_pos.le)]
    exact (inv_mul_le_iff₀ hw_pos).mpr (by linarith)
  have hM : 0 ≤ M := (abs_nonneg (inner ℝ u (B u))).trans (hBbound u hu_norm)
  rcases eq_or_lt_of_le (norm_nonneg r) with hr0 | hr_pos
  · have hr_zero : r = 0 := norm_eq_zero.mp hr0.symm
    have hu'_smul : u' = c₁ • u := by
      rw [← sub_eq_zero]
      exact hr_zero
    have hr_sq : ‖r‖ ^ 2 = 0 := by rw [← hr0]; norm_num
    have hc₁_sq : c₁ ^ 2 = 1 := by linarith [hc₁r, hr_sq]
    have hdiff : inner ℝ u' (B u') - inner ℝ u (B u) = 0 := by
      rw [hu'_smul, map_smul, real_inner_smul_left, real_inner_smul_right]
      calc
        c₁ * (c₁ * inner ℝ u (B u)) - inner ℝ u (B u)
            = (c₁ ^ 2 - 1) * inner ℝ u (B u) := by ring
        _ = 0 := by rw [hc₁_sq]; ring
    rw [hdiff, abs_zero]
    exact mul_nonneg (mul_nonneg zero_le_two hM) (norm_nonneg v)
  · let s₁ : ℝ := ‖r‖
    let e : E := s₁⁻¹ • r
    have he_norm : ‖e‖ = 1 := by
      simp [e, s₁, norm_smul, hr_pos.ne']
    have hue : inner ℝ u e = 0 := by
      simp [e, real_inner_smul_right, hur]
    have hu'_decomp : u' = c₁ • u + s₁ • e := by
      simp [e, s₁, smul_smul, hr_pos.ne', r]
    have hs₁_sq_le : s₁ ^ 2 ≤ 1 := by linarith [hc₁r, sq_nonneg c₁]
    have hs₁_le_one : s₁ ≤ 1 :=
      (sq_le_sq₀ hr_pos.le zero_le_one).mp (by linarith)
    let a₁ : ℝ := Real.sqrt ((1 - s₁) / 2)
    let sgn : ℝ := if 0 ≤ c₁ then 1 else -1
    let b₁ : ℝ := sgn * Real.sqrt ((1 + s₁) / 2)
    have ha₁_sq : a₁ ^ 2 = (1 - s₁) / 2 := Real.sq_sqrt (by linarith)
    have hsgn_sq : sgn ^ 2 = 1 := by
      dsimp [sgn]
      split_ifs <;> norm_num
    have hb₁_sq : b₁ ^ 2 = (1 + s₁) / 2 := by
      rw [show b₁ = sgn * Real.sqrt ((1 + s₁) / 2) from rfl, mul_pow, hsgn_sq,
        one_mul, Real.sq_sqrt (by linarith)]
    have ha₁b₁_sq : a₁ ^ 2 + b₁ ^ 2 = 1 := by linarith
    have hab₁_nonneg : 0 ≤ 2 * Real.sqrt ((1 - s₁) / 2) * Real.sqrt ((1 + s₁) / 2) := by
      positivity
    have hab₁_sq :
        (2 * Real.sqrt ((1 - s₁) / 2) * Real.sqrt ((1 + s₁) / 2)) ^ 2 = |c₁| ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith), sq_abs]
      linarith [hc₁r]
    have hab₁_abs : 2 * Real.sqrt ((1 - s₁) / 2) * Real.sqrt ((1 + s₁) / 2) = |c₁| :=
      (sq_eq_sq₀ hab₁_nonneg (abs_nonneg c₁)).mp hab₁_sq
    have hab₁ : 2 * a₁ * b₁ = c₁ := by
      calc
        2 * a₁ * b₁ = sgn * (2 * Real.sqrt ((1 - s₁) / 2) * Real.sqrt ((1 + s₁) / 2)) := by
          dsimp [a₁, b₁]
          ring
        _ = sgn * |c₁| := by rw [hab₁_abs]
        _ = c₁ := by
          dsimp [sgn]
          split_ifs with hc
          · rw [one_mul, abs_of_nonneg hc]
          · rw [neg_one_mul, abs_of_neg (not_le.mp hc), neg_neg]
    let z₁ : E := a₁ • u + b₁ • e
    let z₂ : E := -b₁ • u + a₁ • e
    have hz₁_norm : ‖z₁‖ = 1 := norm_linComb_eq_one hu_norm he_norm hue ha₁b₁_sq
    have hz₂_norm : ‖z₂‖ = 1 :=
      norm_linComb_eq_one hu_norm he_norm hue (by linarith [neg_sq b₁, ha₁b₁_sq])
    have hdiff_id :
        inner ℝ u' (B u') - inner ℝ u (B u) =
          s₁ * (inner ℝ z₁ (B z₁) - inner ℝ z₂ (B z₂)) := by
      rw [hu'_decomp, inner_linComb_self B hBsym u e c₁ s₁,
        inner_linComb_self B hBsym u e a₁ b₁,
        inner_linComb_self B hBsym u e (-b₁) a₁]
      have hc₁_sub : c₁ ^ 2 - 1 = -s₁ ^ 2 := by linarith [hc₁r]
      have hba_sub : b₁ ^ 2 - a₁ ^ 2 = s₁ := by linarith [ha₁_sq, hb₁_sq]
      calc
        c₁ ^ 2 * inner ℝ u (B u) + 2 * c₁ * s₁ * inner ℝ u (B e) +
            s₁ ^ 2 * inner ℝ e (B e) - inner ℝ u (B u)
            = (c₁ ^ 2 - 1) * inner ℝ u (B u) + 2 * c₁ * s₁ * inner ℝ u (B e) +
                s₁ ^ 2 * inner ℝ e (B e) := by ring
        _ = (-s₁ ^ 2) * inner ℝ u (B u) + 2 * c₁ * s₁ * inner ℝ u (B e) +
              s₁ ^ 2 * inner ℝ e (B e) := by rw [hc₁_sub]
        _ = s₁ * (s₁ * (inner ℝ e (B e) - inner ℝ u (B u)) +
              2 * c₁ * inner ℝ u (B e)) := by ring
        _ = s₁ * ((b₁ ^ 2 - a₁ ^ 2) * (inner ℝ e (B e) - inner ℝ u (B u)) +
              2 * (2 * a₁ * b₁) * inner ℝ u (B e)) := by rw [hba_sub, hab₁]
        _ = s₁ * ((a₁ ^ 2 * inner ℝ u (B u) + 2 * a₁ * b₁ * inner ℝ u (B e) +
              b₁ ^ 2 * inner ℝ e (B e)) -
              ((-b₁) ^ 2 * inner ℝ u (B u) + 2 * (-b₁) * a₁ * inner ℝ u (B e) +
              a₁ ^ 2 * inner ℝ e (B e))) := by ring
    have hz₁_bnd : |inner ℝ z₁ (B z₁)| ≤ M := hBbound z₁ hz₁_norm
    have hz₂_bnd : |inner ℝ z₂ (B z₂)| ≤ M := hBbound z₂ hz₂_norm
    calc
      |inner ℝ u' (B u') - inner ℝ u (B u)|
          = s₁ * |inner ℝ z₁ (B z₁) - inner ℝ z₂ (B z₂)| := by
            rw [hdiff_id, abs_mul, abs_of_pos hr_pos]
      _ ≤ s₁ * (|inner ℝ z₁ (B z₁)| + |inner ℝ z₂ (B z₂)|) := by
            gcongr
            exact abs_sub _ _
      _ ≤ s₁ * (M + M) := by
            gcongr
      _ = s₁ * (2 * M) := by ring
      _ ≤ ‖v‖ * (2 * M) := by
            gcongr
      _ = 2 * M * ‖v‖ := by ring

/-- Sharp Rayleigh quotient perturbation bound `2 * M * (‖n‖ / ‖d₀‖)` for a symmetric bounded
linear operator `B` on any real inner product space when `d₀ ≠ 0` and `‖n‖ < ‖d₀‖`. -/
theorem abs_rayleigh_sub_rayleigh_le (B : E →L[ℝ] E)
    (hBsym : ∀ x y, inner ℝ x (B y) = inner ℝ (B x) y)
    {M : ℝ} (hBbound : ∀ x, ‖x‖ = 1 → |inner ℝ x (B x)| ≤ M)
    {d₀ n : E} (hd₀ : d₀ ≠ 0) (hη : ‖n‖ < ‖d₀‖) :
    |inner ℝ (d₀ + n) (B (d₀ + n)) / ‖d₀ + n‖ ^ 2 -
        inner ℝ d₀ (B d₀) / ‖d₀‖ ^ 2| ≤
      2 * M * (‖n‖ / ‖d₀‖) := by
  have hdn : d₀ + n ≠ 0 := by
    intro hzero
    have hle : ‖d₀‖ ≤ ‖n‖ := by
      have hsub : d₀ = -n := eq_neg_of_add_eq_zero_left hzero
      rw [hsub, norm_neg]
    linarith
  exact abs_rayleigh_sub_rayleigh_le_of_add_ne_zero B hBsym hBbound hd₀ hdn

/-- Operator-norm Rayleigh quotient perturbation bound `2 * ‖B‖ * (‖n‖ / ‖d₀‖)` for a symmetric
bounded linear operator `B` on any real inner product space. -/
theorem abs_rayleigh_sub_rayleigh_le_opNorm (B : E →L[ℝ] E)
    (hBsym : ∀ x y, inner ℝ x (B y) = inner ℝ (B x) y)
    {d₀ n : E} (hd₀ : d₀ ≠ 0) (hη : ‖n‖ < ‖d₀‖) :
    |inner ℝ (d₀ + n) (B (d₀ + n)) / ‖d₀ + n‖ ^ 2 -
        inner ℝ d₀ (B d₀) / ‖d₀‖ ^ 2| ≤
      2 * ‖B‖ * (‖n‖ / ‖d₀‖) := by
  refine abs_rayleigh_sub_rayleigh_le B hBsym (fun x hx ↦ ?_) hd₀ hη
  calc
    |inner ℝ x (B x)| ≤ ‖x‖ * ‖B x‖ := abs_real_inner_le_norm x (B x)
    _ ≤ ‖x‖ * (‖B‖ * ‖x‖) := mul_le_mul_of_nonneg_left (B.le_opNorm x) (norm_nonneg x)
    _ = ‖B‖ := by rw [hx, mul_one, one_mul]

end Perturbation

/-- Disproof of the source paper's `M * η * (1 + η)` bound on differences of Rayleigh quotients:
in `EuclideanSpace ℝ (Fin 2)` with the coordinate-swap operator `B (x₀, x₁) = (x₁, x₀)`,
`M = 1`, `d₀ = (1, 0)`, and `n = (0, 1 / 10)`, we have `‖n‖ / ‖d₀‖ = 1 / 10 < 1` and
`η * (1 + η) = 11 / 100`, whereas the Rayleigh quotient difference equals `20 / 101 > 11 / 100`. -/
theorem rayleigh_symes_bound_false :
    ¬ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (B : E →L[ℝ] E) (M : ℝ),
      (∀ x y, inner ℝ x (B y) = inner ℝ (B x) y) →
      (∀ x, ‖x‖ = 1 → |inner ℝ x (B x)| ≤ M) →
      ∀ (d₀ n : E), d₀ ≠ 0 → ‖n‖ < ‖d₀‖ →
        |inner ℝ (d₀ + n) (B (d₀ + n)) / ‖d₀ + n‖ ^ 2 -
            inner ℝ d₀ (B d₀) / ‖d₀‖ ^ 2| ≤
          M * (‖n‖ / ‖d₀‖) * (1 + ‖n‖ / ‖d₀‖) := by
  intro hclaim
  let swapLin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x ↦ WithLp.toLp 2 ![x 1, x 0]
      map_add' := fun x y ↦ by
        ext i
        fin_cases i <;> simp
      map_smul' := fun c x ↦ by
        ext i
        fin_cases i <;> simp }
  have hswap_norm : ∀ x : EuclideanSpace ℝ (Fin 2), ‖swapLin x‖ ≤ 1 * ‖x‖ := by
    intro x
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp [swapLin, add_comm]
  let B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    swapLin.mkContinuous 1 hswap_norm
  have hB_inner : ∀ x y : EuclideanSpace ℝ (Fin 2),
      inner ℝ x (B y) = x 0 * y 1 + x 1 * y 0 := by
    intro x y
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [B, swapLin, mul_comm]
  have hBsym : ∀ x y : EuclideanSpace ℝ (Fin 2), inner ℝ x (B y) = inner ℝ (B x) y := by
    intro x y
    rw [hB_inner, real_inner_comm, hB_inner]
    ring
  have hBbound : ∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ = 1 → |inner ℝ x (B x)| ≤ 1 := by
    intro x hx
    have hsq : x 0 ^ 2 + x 1 ^ 2 = 1 := by
      have hnx := congrArg (fun t : ℝ ↦ t ^ 2) hx
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, one_pow] at hnx
      exact hnx
    rw [hB_inner]
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (x 0 + x 1)], by nlinarith [sq_nonneg (x 0 - x 1)]⟩
  let d₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let n : EuclideanSpace ℝ (Fin 2) := !₂[0, 1 / 10]
  have hd₀_norm : ‖d₀‖ = 1 := by
    have hsq : ‖d₀‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      norm_num [d₀]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hd₀_ne : d₀ ≠ 0 := by
    intro hzero
    rw [hzero, norm_zero] at hd₀_norm
    norm_num at hd₀_norm
  have hn_norm : ‖n‖ = 1 / 10 := by
    have hsq : ‖n‖ ^ 2 = (1 / 10 : ℝ) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      norm_num [n]
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  have hη_lt : ‖n‖ < ‖d₀‖ := by
    rw [hn_norm, hd₀_norm]
    norm_num
  have hdn_sq : ‖d₀ + n‖ ^ 2 = 101 / 100 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    norm_num [d₀, n]
  have hBd₀ : inner ℝ d₀ (B d₀) = 0 := by
    rw [hB_inner]
    norm_num [d₀]
  have hBdn : inner ℝ (d₀ + n) (B (d₀ + n)) = 1 / 5 := by
    rw [hB_inner]
    norm_num [d₀, n]
  have hineq := hclaim (EuclideanSpace ℝ (Fin 2)) B 1 hBsym hBbound d₀ n hd₀_ne hη_lt
  rw [hBdn, hdn_sq, hBd₀, hd₀_norm, hn_norm] at hineq
  norm_num at hineq

/-- Exact algebraic peak bound for `|y| / (1 + y ^ 2) ^ 2` across all `y : ℝ`. -/
theorem abs_div_one_add_sq_sq_le (y : ℝ) :
    |y| / (1 + y ^ 2) ^ 2 ≤ 3 * Real.sqrt 3 / 16 := by
  have hden : 0 < (1 + y ^ 2) ^ 2 := by positivity
  have hpoly : 256 * y ^ 2 ≤ 27 * (1 + y ^ 2) ^ 4 := by
    have hid :
        27 * (1 + y ^ 2) ^ 4 - 256 * y ^ 2 =
          (3 * y ^ 2 - 1) ^ 2 * (3 * y ^ 4 + 14 * y ^ 2 + 27) := by
      ring
    have hnonneg : 0 ≤ (3 * y ^ 2 - 1) ^ 2 * (3 * y ^ 4 + 14 * y ^ 2 + 27) := by positivity
    linarith
  have hsq : (16 * |y|) ^ 2 ≤ (3 * Real.sqrt 3 * (1 + y ^ 2) ^ 2) ^ 2 := by
    calc
      (16 * |y|) ^ 2 = 256 * y ^ 2 := by rw [mul_pow, sq_abs]; ring
      _ ≤ 27 * (1 + y ^ 2) ^ 4 := hpoly
      _ = (3 * Real.sqrt 3 * (1 + y ^ 2) ^ 2) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
        ring
  have hmul : 16 * |y| ≤ 3 * Real.sqrt 3 * (1 + y ^ 2) ^ 2 :=
    (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
  rw [div_le_div_iff₀ hden (by norm_num)]
  linarith

/-- Sharpness of `abs_div_one_add_sq_sq_le` at `y = 1 / Real.sqrt 3`. -/
theorem abs_div_one_add_sq_sq_optimal :
    |1 / Real.sqrt 3| / (1 + (1 / Real.sqrt 3) ^ 2) ^ 2 = 3 * Real.sqrt 3 / 16 := by
  have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by
    rw [one_div, inv_pow, Real.sq_sqrt (by norm_num), one_div]
  rw [abs_of_pos (one_div_pos.mpr hsqrt), hsq]
  field_simp [hsqrt.ne']
  rw [Real.sq_sqrt (by norm_num)]
  norm_num

/-- Sharp inverse-peak lower bound for `(1 + x ^ 2) ^ 2 / x` on `0 < x`. -/
theorem one_add_sq_sq_div_le_optimal {x : ℝ} (hx : 0 < x) :
    16 / (3 * Real.sqrt 3) ≤ (1 + x ^ 2) ^ 2 / x := by
  have hpeak : x / (1 + x ^ 2) ^ 2 ≤ 3 * Real.sqrt 3 / 16 := by
    simpa [abs_of_pos hx] using abs_div_one_add_sq_sq_le x
  have hpos : 0 < x / (1 + x ^ 2) ^ 2 := by positivity
  have hinv := (inv_le_inv₀ (by positivity) hpos).mpr hpeak
  simpa [inv_div] using hinv

/-- Sharpness of `one_add_sq_sq_div_le_optimal` at `x = 1 / Real.sqrt 3`. -/
theorem one_add_sq_sq_div_optimal :
    (1 + (1 / Real.sqrt 3) ^ 2) ^ 2 / (1 / Real.sqrt 3) = 16 / (3 * Real.sqrt 3) := by
  have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hopt := abs_div_one_add_sq_sq_optimal
  rw [abs_of_pos (one_div_pos.mpr hsqrt)] at hopt
  have hinv := congrArg Inv.inv hopt
  simpa [inv_div] using hinv

/-- Reciprocal inversion of `(1 + z ^ 2) ^ 2 / z ≤ κ` for positive `z` and `κ`. -/
theorem inv_le_div_one_add_sq_sq_of_le {z κ : ℝ} (hz : 0 < z) (hκ : 0 < κ)
    (h : (1 + z ^ 2) ^ 2 / z ≤ κ) :
    κ⁻¹ ≤ z / (1 + z ^ 2) ^ 2 := by
  have hpos : 0 < (1 + z ^ 2) ^ 2 / z := by positivity
  have hinv := (inv_le_inv₀ hκ hpos).mpr h
  simpa [inv_div] using hinv

/-- Existence of a positive solution to `(1 + z ^ 2) ^ 2 / z ≤ κ` whenever
`16 / (3 * Real.sqrt 3) ≤ κ`. -/
theorem exists_pos_one_add_sq_sq_div_le {κ : ℝ} (hκ : 16 / (3 * Real.sqrt 3) ≤ κ) :
    ∃ z : ℝ, 0 < z ∧ (1 + z ^ 2) ^ 2 / z ≤ κ := by
  refine ⟨1 / Real.sqrt 3, one_div_pos.mpr (Real.sqrt_pos.mpr (by norm_num)), ?_⟩
  rw [one_add_sq_sq_div_optimal]
  exact hκ

/-- Equivalence rearranging `2 * η ≤ δ / (2 + δ)` into `4 * η / (1 - 2 * η) ≤ δ` for
`2 * η < 1` and `0 ≤ δ`. -/
theorem two_mul_le_div_two_add_iff {η δ : ℝ} (hη : 2 * η < 1) (hδ : 0 ≤ δ) :
    2 * η ≤ δ / (2 + δ) ↔ 4 * η / (1 - 2 * η) ≤ δ := by
  have h1 : 0 < 2 + δ := by linarith
  have h2 : 0 < 1 - 2 * η := by linarith
  rw [le_div_iff₀ h1, div_le_iff₀ h2]
  constructor <;> intro h <;> linarith

/-- Unconditional orthogonal noise-signal inequality: if `0 ≤ p`, `0 ≤ η`, `p + η ≤ 1`,
`x ^ 2 + b ^ 2 = η ^ 2`, and `1 - x ≤ a` with `0 ≤ a`, `0 ≤ b`, `0 ≤ x`, then
`p ^ 2 * a ^ 2 + b ^ 2 ≤ (p + η) ^ 2 * (a ^ 2 + b ^ 2)`. -/
theorem sq_weighted_sum_le_add_mul_sum_sq {p η a b x : ℝ}
    (hp0 : 0 ≤ p) (hη0 : 0 ≤ η) (hpη : p + η ≤ 1) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (hx0 : 0 ≤ x) (hxb : x ^ 2 + b ^ 2 = η ^ 2) (hax : 1 - x ≤ a) :
    p ^ 2 * a ^ 2 + b ^ 2 ≤ (p + η) ^ 2 * (a ^ 2 + b ^ 2) := by
  have hb_eq : b = Real.sqrt (η ^ 2 - x ^ 2) :=
    ((Real.sqrt_eq_iff_eq_sq (x := η ^ 2 - x ^ 2)
      (by linarith [sq_nonneg b]) hb0).mpr (by linarith)).symm
  rw [hb_eq, Real.sq_sqrt (by linarith [sq_nonneg b])]
  rcases eq_or_lt_of_le (show p ≤ 1 by linarith) with hp1 | hp_lt
  · have hη_zero : η = 0 := by linarith
    have hx_zero : x = 0 := by
      have hx_sq : x ^ 2 ≤ 0 := by nlinarith [sq_nonneg b]
      nlinarith
    simp [hp1, hη_zero, hx_zero]
  · have hx_le_η : x ≤ η := (sq_le_sq₀ hx0 hη0).mp (by nlinarith [sq_nonneg b])
    have hx1 : 0 ≤ 1 - x := by linarith
    have ha_sq : (1 - x) ^ 2 ≤ a ^ 2 := (sq_le_sq₀ hx1 ha0).mpr hax
    have hq_sub : 0 ≤ (p + η) ^ 2 - p ^ 2 := by nlinarith
    have hstep1 :
        ((p + η) ^ 2 - p ^ 2) * (1 - x) ^ 2 - (1 - (p + η) ^ 2) * (η ^ 2 - x ^ 2) ≤
          (p + η) ^ 2 * (a ^ 2 + (η ^ 2 - x ^ 2)) - (p ^ 2 * a ^ 2 + (η ^ 2 - x ^ 2)) := by
      have hmul : ((p + η) ^ 2 - p ^ 2) * (1 - x) ^ 2 ≤ ((p + η) ^ 2 - p ^ 2) * a ^ 2 :=
        mul_le_mul_of_nonneg_left ha_sq hq_sub
      linarith
    have h1mp2 : 0 < 1 - p ^ 2 := by nlinarith
    have hid :
        (1 - p ^ 2) *
            (((p + η) ^ 2 - p ^ 2) * (1 - x) ^ 2 - (1 - (p + η) ^ 2) * (η ^ 2 - x ^ 2)) =
          ((1 - p ^ 2) * x - η * (2 * p + η)) ^ 2 +
            p * η * (1 - (p + η) ^ 2) * (2 + p * η) := by
      ring
    have hrem : 0 ≤ p * η * (1 - (p + η) ^ 2) * (2 + p * η) := by
      have hq1 : 0 ≤ 1 - (p + η) ^ 2 := by nlinarith
      positivity
    have hprod_nonneg :
        0 ≤ (1 - p ^ 2) *
          (((p + η) ^ 2 - p ^ 2) * (1 - x) ^ 2 - (1 - (p + η) ^ 2) * (η ^ 2 - x ^ 2)) := by
      rw [hid]
      exact add_nonneg (sq_nonneg _) hrem
    have hpoly_nonneg :
        0 ≤ ((p + η) ^ 2 - p ^ 2) * (1 - x) ^ 2 - (1 - (p + η) ^ 2) * (η ^ 2 - x ^ 2) :=
      nonneg_of_mul_nonneg_right hprod_nonneg h1mp2
    linarith

end Papers.arxiv_2110_15494

end
