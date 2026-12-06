module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Oster, Leon Sallandt, Reinhold
   Schneider, "Approximating Optimal feedback Controllers of Finite Horizon Control Problems
   Using Hierarchical Tensor Formats", arXiv:2104.06108, https://arxiv.org/abs/2104.06108, DOI:
   https://doi.org/10.1137/21m1412190. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_06108.GeneralViscosityHJBExistence

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Calculus.Gradient

/-!
# General Nonlinear HJB Comparison Principle, Uniqueness, and Non-Quadratic Witness (`1 ≤ σ < δ`)

This module formalizes the Bardi–Da Lio / Crandall–Lions comparison principle, polynomial-growth
uniqueness, value-function characterization, and a non-quadratic ($\sigma = 2, \delta = 4$) witness
on `EuclideanSpace ℝ (Fin 2)` for general nonlinear `(F(t, x, u), ℓ(t, x, u))` with arbitrary
growth exponents $1 \le \sigma < \delta$ and comparison growth exponent
$0 < k \le \delta / (2\sigma)$ under standard Lean axioms for Theorem 2 (`main.tex:407–417`) of
Oster, Sallandt, and Schneider (`arXiv:2104.06108`).

## Main declarations

* `Papers.arxiv_2104_06108.genTerminalHJB_comparison`: Bardi–Da Lio / Crandall–Lions comparison
  principle for bounded-below continuous viscosity sub- and supersolutions on `[0, T] × E` where
  the subsolution satisfies $u_1(t, x) \le M_1 (1 + \|x\|^2)^k$ with $0 < k \le \delta / (2\sigma)$.
* `Papers.arxiv_2104_06108.genTerminalHJB_uniqueness`: uniqueness of bounded-below continuous
  terminal-value HJB viscosity solutions of `(1 + ‖x‖^2)^k`-growth.
* `Papers.arxiv_2104_06108.genOptimalValueFun_rpow_growth_on_Icc`: $(1 + \|x\|^2)^k$-growth bound
  for `genOptimalValueFun` under $(1 + \|x\|^2)^k$-growth zero-control stage and terminal costs.
* `Papers.arxiv_2104_06108.eq_genOptimalValueFun_of_isGenTerminalHJBViscositySolution`: full
  existence-and-uniqueness characterization identifying any bounded-below, $(1 + \|x\|^2)^k$-growth
  viscosity solution with `genOptimalValueFun`.
* `Papers.arxiv_2104_06108.exists_nonquadratic_genTerminalHJBViscositySolution_euclidean_fin_two`:
  genuinely nonlinear, non-quadratic (`σ = 2, δ = 4, k = 1`) non-vacuity witness on
  `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

* `main.tex` (`arXiv:2104.06108`):
  - Lines 407–417 (Theorem 2, citing Bardi–Capuzzo-Dolcetta 1997 and Bardi–Da Lio 1997):
    `genTerminalHJB_comparison`, `genTerminalHJB_uniqueness`,
    `genOptimalValueFun_rpow_growth_on_Icc`,
    `eq_genOptimalValueFun_of_isGenTerminalHJBViscositySolution`.
-/

public section

namespace Papers.arxiv_2104_06108

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

/-! ### 1. General Nonlinear Comparison Helpers -/

section GenComparisonHelpers

private theorem gen_sqrt_two_mul_lt {d b M : ℝ} (hd : 0 < d) (hM : 0 < M)
    (hb : b ≤ d ^ 2 / (4 * M)) : Real.sqrt (2 * M * b) < d := by
  rw [Real.sqrt_lt' hd]
  have h1 : 2 * M * b ≤ d ^ 2 / 2 :=
    (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by field_simp [hM.ne']; ring)
  nlinarith [sq_pos_of_pos hd]

private theorem gen_norm_inv_smul_le_sqrt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α M : ℝ} (hα : 0 < α) (hM : 0 ≤ M) {v : E} (hv : ‖v‖ ≤ Real.sqrt (2 * M * α)) :
    ‖α⁻¹ • v‖ ≤ Real.sqrt (2 * M / α) := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hα), inv_mul_eq_div,
    div_le_iff₀ hα]
  refine hv.trans_eq ?_
  rw [show 2 * M * α = 2 * M / α * α ^ 2 by field_simp [hα.ne'],
    Real.sqrt_mul (by positivity), Real.sqrt_sq hα.le]

private theorem gen_comparison_not_terminal {θ δ₀ a₁ a₁T a₂T a₂ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (ha₁T_nn : 0 ≤ a₁T) (hord : a₁T ≤ a₂T)
    (hd₁ : |a₁ - a₁T| < δ₀ / 8) (hd₂ : |a₂T - a₂| < δ₀ / 8) (hle : δ₀ / 2 ≤ θ * a₁ - a₂) :
    False := by
  have hδ₀_pos : 0 < δ₀ := by linarith [(abs_lt.mp hd₁).1, (abs_lt.mp hd₁).2]
  have h1 : a₁ < a₁T + δ₀ / 8 := by linarith [(abs_lt.mp hd₁).2]
  have h2 : a₂T - δ₀ / 8 < a₂ := by linarith [(abs_lt.mp hd₂).2]
  nlinarith [hθ₀, hθ₁, hδ₀_pos]

private theorem gen_contDiff_prod_snd_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : ContDiff ℝ 1 (fun q : ℝ × E ↦ ‖q.2‖ ^ 2) :=
  (contDiff_norm_sq ℝ).comp contDiff_snd

private theorem rpow_le_one_add_rpow {σ δ r : ℝ} (hσ₀ : 0 ≤ σ) (hσδ : σ ≤ δ) (hr : 0 ≤ r) :
    r ^ σ ≤ 1 + r ^ δ := by
  rcases le_total r 1 with hr1 | hr1
  · exact (Real.rpow_le_one hr hr1 hσ₀).trans (by linarith [Real.rpow_nonneg hr δ])
  · exact (Real.rpow_le_rpow_of_exponent_le hr1 hσδ).trans (by linarith)

private theorem one_add_le_two_mul_rpow_half {r : ℝ} (hr : 0 ≤ r) :
    1 + r ≤ 2 * (1 + r ^ 2) ^ ((1 : ℝ) / 2) := by
  rw [← Real.sqrt_eq_rpow]
  have hsq : (1 + r) ^ 2 ≤ 4 * (1 + r ^ 2) := by nlinarith [sq_nonneg (r - 1)]
  calc 1 + r = Real.sqrt ((1 + r) ^ 2) := (Real.sqrt_sq (by linarith)).symm
    _ ≤ Real.sqrt (4 * (1 + r ^ 2)) := Real.sqrt_le_sqrt hsq
    _ = 2 * Real.sqrt (1 + r ^ 2) := by
        rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
          rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num)]; congr 1; norm_num]

private noncomputable def genComparisonBarrier {E : Type*} [NormedAddCommGroup E]
    (γ ε lam T sη α β τ₀ p : ℝ) (z₀ : E) (t : ℝ) (x : E) : ℝ :=
  γ / t + ε * Real.exp (lam * (T - t)) * (1 + ‖x‖ ^ 2) ^ p + sη * (T - t) +
    ‖x - z₀‖ ^ 2 / (2 * α) + (t - τ₀) ^ 2 / (2 * β)

private theorem genComparisonBarrier_contDiffAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {γ ε lam T sη α β τ₀ p t : ℝ} (ht : t ≠ 0) (z₀ x : E) :
    ContDiffAt ℝ 1
      (Function.uncurry (genComparisonBarrier γ ε lam T sη α β τ₀ p z₀)) (t, x) := by
  have hbase : ContDiffAt ℝ 1 (fun q : ℝ × E ↦ 1 + ‖q.2‖ ^ 2) (t, x) :=
    contDiffAt_const.add gen_contDiff_prod_snd_norm_sq.contDiffAt
  have hrpow : ContDiffAt ℝ 1 (fun q : ℝ × E ↦ (1 + ‖q.2‖ ^ 2) ^ p) (t, x) :=
    hbase.rpow_const_of_ne (p := p) (by positivity)
  have hexp : ContDiffAt ℝ 1 (fun q : ℝ × E ↦ ε * Real.exp (lam * (T - q.1))) (t, x) :=
    (contDiffAt_const.mul ((contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_fst)).exp))
  exact (((((contDiffAt_const.div contDiffAt_fst ht).add (hexp.mul hrpow)).add
    (contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_fst))).add
    (((contDiff_norm_sq ℝ).comp (contDiff_snd.sub contDiff_const)).div_const
      (2 * α)).contDiffAt).add
    (((contDiff_fst.sub contDiff_const).pow 2).div_const (2 * β)).contDiffAt)

private theorem genComparisonBarrier_hasDerivAt_time {E : Type*} [NormedAddCommGroup E]
    {γ ε lam T sη α β τ₀ p t : ℝ} (ht : t ≠ 0) (hβ : β ≠ 0) (z₀ x : E) :
    HasDerivAt (fun τ ↦ genComparisonBarrier γ ε lam T sη α β τ₀ p z₀ τ x)
      (-γ / t ^ 2 - lam * (ε * Real.exp (lam * (T - t)) * (1 + ‖x‖ ^ 2) ^ p) - sη +
        (t - τ₀) / β) t := by
  have hd1 : HasDerivAt (fun τ : ℝ ↦ γ / τ) (-γ / t ^ 2) t :=
    ((hasDerivAt_const t γ).fun_div (hasDerivAt_id t) ht).congr_deriv (by rw [id_eq]; ring)
  have hd : HasDerivAt (fun τ : ℝ ↦ lam * (T - τ)) (-lam) t :=
    (((hasDerivAt_const t T).fun_sub (hasDerivAt_id t)).const_mul lam).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun τ : ℝ ↦ ε * Real.exp (lam * (T - τ)) * (1 + ‖x‖ ^ 2) ^ p)
      (-lam * (ε * Real.exp (lam * (T - t)) * (1 + ‖x‖ ^ 2) ^ p)) t :=
    ((hd.exp.const_mul ε).mul_const ((1 + ‖x‖ ^ 2) ^ p)).congr_deriv (by ring)
  have hd3 : HasDerivAt (fun τ : ℝ ↦ sη * (T - τ)) (-sη) t :=
    (((hasDerivAt_const t T).fun_sub (hasDerivAt_id t)).const_mul sη).congr_deriv (by ring)
  have hd4 : HasDerivAt (fun _ : ℝ ↦ ‖x - z₀‖ ^ 2 / (2 * α)) 0 t :=
    hasDerivAt_const t _
  have hd5 : HasDerivAt (fun τ : ℝ ↦ (τ - τ₀) ^ 2 / (2 * β)) ((t - τ₀) / β) t :=
    ((((hasDerivAt_id t).sub_const τ₀).pow 2).div_const (2 * β)).congr_deriv (by
      simp only [Nat.add_one_sub_one, pow_one, mul_one, id_eq, Nat.cast_ofNat]
      field_simp [hβ])
  exact ((((hd1.add hd2).add hd3).add hd4).add hd5).congr_deriv (by ring)

private theorem genComparisonBarrier_gradient_space {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {γ ε lam T sη α β τ₀ k t : ℝ}
    (hα : α ≠ 0) (z₀ x : E) :
    gradient (genComparisonBarrier γ ε lam T sη α β τ₀ (k + 1) z₀ t) x =
      α⁻¹ • (x - z₀) +
        (2 * (k + 1) * ε * Real.exp (lam * (T - t)) * (1 + ‖x‖ ^ 2) ^ k) • x := by
  let p : ℝ := k + 1
  let a : ℝ := ε * Real.exp (lam * (T - t))
  let c₀ : ℝ := γ / t + sη * (T - t) + (t - τ₀) ^ 2 / (2 * β)
  have hq0 : HasGradientAt (fun y : E ↦ 1 + ‖y‖ ^ 2) ((2 : ℝ) • x) x := by
    have h := TauCeti.hasGradientAt_mul_norm_sq_add (E := E) 2 1 x
    have heq : (fun y : E ↦ (2 : ℝ) / 2 * ‖y‖ ^ 2 + 1) = fun y : E ↦ 1 + ‖y‖ ^ 2 := by
      ext y; ring
    rwa [heq] at h
  have hq : HasGradientAt (fun y : E ↦ (1 + ‖y‖ ^ 2) ^ p)
      ((2 * p * (1 + ‖x‖ ^ 2) ^ k) • x) x := by
    have hd := Real.hasDerivAt_rpow_const (p := p)
      (Or.inl (by positivity : (0 : ℝ) < 1 + ‖x‖ ^ 2).ne')
    have hcomp := hd.comp_hasGradientAt (E := E) (g := fun y : E ↦ 1 + ‖y‖ ^ 2) hq0
    change HasGradientAt (fun y : E ↦ (1 + ‖y‖ ^ 2) ^ p)
      ((p * (1 + ‖x‖ ^ 2) ^ (p - 1)) • ((2 : ℝ) • x)) x at hcomp
    rwa [show p - 1 = k by dsimp only [p]; ring, smul_smul,
      show p * (1 + ‖x‖ ^ 2) ^ k * 2 = 2 * p * (1 + ‖x‖ ^ 2) ^ k by ring] at hcomp
  have hfun : genComparisonBarrier γ ε lam T sη α β τ₀ p z₀ t =
      ((a • fun y : E ↦ (1 + ‖y‖ ^ 2) ^ p) + fun _ : E ↦ c₀) +
        (2 * α)⁻¹ • fun y : E ↦ ‖y - z₀‖ ^ 2 := by
    ext y; dsimp only [genComparisonBarrier, p, a, c₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hd1 : DifferentiableAt ℝ (a • fun y : E ↦ (1 + ‖y‖ ^ 2) ^ p) x :=
    hq.differentiableAt.const_smul a
  have hd1c : DifferentiableAt ℝ ((a • fun y : E ↦ (1 + ‖y‖ ^ 2) ^ p) + fun _ : E ↦ c₀) x :=
    hd1.add (differentiableAt_const c₀)
  have hd2 : DifferentiableAt ℝ ((2 * α)⁻¹ • fun y : E ↦ ‖y - z₀‖ ^ 2) x :=
    (TauCeti.hasGradientAt_norm_sq_sub z₀ x).differentiableAt.const_smul (2 * α)⁻¹
  rw [show k + 1 = p from rfl, hfun, TauCeti.gradient_add hd1c hd2,
    TauCeti.gradient_add hd1 (differentiableAt_const c₀), gradient_fun_const, add_zero,
    TauCeti.gradient_const_smul, TauCeti.gradient_const_smul,
    starRingEnd_apply, star_trivial, starRingEnd_apply, star_trivial, hq.gradient,
    TauCeti.gradient_norm_sq_sub, smul_smul, smul_smul,
    show a * (2 * p * (1 + ‖x‖ ^ 2) ^ k) =
      2 * p * ε * Real.exp (lam * (T - t)) * (1 + ‖x‖ ^ 2) ^ k by
      dsimp only [a]; ring,
    show (2 * α)⁻¹ * 2 = α⁻¹ by field_simp [hα], add_comm]

private theorem genComparison_outside_compact_lt {E : Type*} [NormedAddCommGroup E]
    {v₁ v₂ : ℝ → E → ℝ} {T M θ γ ε lam η α β δ₀ k t_min R_ε t s : ℝ} {x y : E}
    (hM_pos : 0 < M) (hθ₁ : θ < 1) (hk_pos : 0 < k)
    (hv₁ : 0 ≤ v₁ t x ∧ v₁ t x ≤ M * (1 + ‖x‖ ^ 2) ^ k) (hv₂ : 0 ≤ v₂ s y)
    (hγ_pos : 0 < γ) (hε_pos : 0 < ε) (hlam_pos : 0 < lam) (hη_pos : 0 < η)
    (hα_pos : 0 < α) (hβ_pos : 0 < β) (hδ₀_pos : 0 < δ₀)
    (htmin_γ : t_min ≤ γ / (2 * M * (1 + R_ε ^ 2) ^ k))
    (hRε_sq : Real.sqrt (2 * M / ε) ≤ R_ε)
    (ht : t ∈ Ioc 0 T) (hs : s ∈ Ioc 0 T)
    (hmem : ¬((t, x) ∈ Icc t_min T ×ˢ Metric.closedBall (0 : E) R_ε ∧
      (s, y) ∈ Icc t_min T ×ˢ Metric.closedBall (0 : E) R_ε)) :
    θ * v₁ t x - v₂ s y - γ / t - γ / s -
        ε * Real.exp (lam * (T - t)) * (1 + ‖x‖ ^ 2) ^ (k + 1) -
        ε * Real.exp (lam * (T - s)) * (1 + ‖y‖ ^ 2) ^ (k + 1) -
        η * (T - t) - ‖x - y‖ ^ 2 / (2 * α) - (t - s) ^ 2 / (2 * β) < δ₀ / 2 := by
  have hRε_nn : 0 ≤ R_ε := (Real.sqrt_nonneg _).trans hRε_sq
  have hRε_sq_ge : 2 * M / ε ≤ R_ε ^ 2 :=
    (Real.sq_sqrt (by positivity)).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg _) hRε_sq 2)
  have hθv₁_le : θ * v₁ t x ≤ M * (1 + ‖x‖ ^ 2) ^ k :=
    (mul_le_of_le_one_left hv₁.1 hθ₁.le).trans hv₁.2
  have hlt_main : θ * v₁ t x < γ / t + γ / s +
      ε * Real.exp (lam * (T - t)) * (1 + ‖x‖ ^ 2) ^ (k + 1) +
      ε * Real.exp (lam * (T - s)) * (1 + ‖y‖ ^ 2) ^ (k + 1) := by
    have hγt_nn : 0 ≤ γ / t := div_nonneg hγ_pos.le ht.1.le
    have hγs_nn : 0 ≤ γ / s := div_nonneg hγ_pos.le hs.1.le
    have hψt_nn : 0 ≤ ε * Real.exp (lam * (T - t)) * (1 + ‖x‖ ^ 2) ^ (k + 1) := by positivity
    have hψs_nn : 0 ≤ ε * Real.exp (lam * (T - s)) * (1 + ‖y‖ ^ 2) ^ (k + 1) := by positivity
    have hrpow_exp : ∀ {τ : ℝ} {z : E}, τ ∈ Ioc 0 T → R_ε < ‖z‖ →
        2 * M * (1 + ‖z‖ ^ 2) ^ k < ε * Real.exp (lam * (T - τ)) * (1 + ‖z‖ ^ 2) ^ (k + 1) :=
      fun {τ z} hτ hz ↦ by
        have h1z : 2 * M / ε < 1 + ‖z‖ ^ 2 :=
          hRε_sq_ge.trans_lt ((lt_one_add _).trans
            (add_lt_add_right (pow_lt_pow_left₀ hz hRε_nn two_ne_zero) 1))
        have hz_pos : 0 < 1 + ‖z‖ ^ 2 := by positivity
        have h2 : 2 * M * (1 + ‖z‖ ^ 2) ^ k < ε * (1 + ‖z‖ ^ 2) ^ (k + 1) := by
          have hmul := mul_lt_mul_of_pos_right ((div_lt_iff₀ hε_pos).mp h1z)
            (Real.rpow_pos_of_pos hz_pos k)
          rw [Real.rpow_add hz_pos, Real.rpow_one]
          linarith
        have hexp : 1 ≤ Real.exp (lam * (T - τ)) :=
          Real.one_le_exp (mul_nonneg hlam_pos.le (sub_nonneg.mpr hτ.2))
        have h3 : ε * (1 + ‖z‖ ^ 2) ^ (k + 1) ≤
            ε * Real.exp (lam * (T - τ)) * (1 + ‖z‖ ^ 2) ^ (k + 1) :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hε_pos.le hexp)
            (Real.rpow_nonneg hz_pos.le _)
        exact h2.trans_le h3
    by_cases hx_gt : R_ε < ‖x‖
    · have h1 := hrpow_exp ht hx_gt
      have h2 : M * (1 + ‖x‖ ^ 2) ^ k < 2 * M * (1 + ‖x‖ ^ 2) ^ k := by
        have : 0 < M * (1 + ‖x‖ ^ 2) ^ k := mul_pos hM_pos (Real.rpow_pos_of_pos (by positivity) k)
        linarith
      linarith
    · have hx_le : ‖x‖ ≤ R_ε := not_lt.mp hx_gt
      have h1x_le : (1 + ‖x‖ ^ 2) ^ k ≤ (1 + R_ε ^ 2) ^ k :=
        Real.rpow_le_rpow (by positivity)
          (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) hx_le 2) 1) hk_pos.le
      have hv₁_R : θ * v₁ t x ≤ M * (1 + R_ε ^ 2) ^ k :=
        hθv₁_le.trans (mul_le_mul_of_nonneg_left h1x_le hM_pos.le)
      by_cases hy_gt : R_ε < ‖y‖
      · have h1 := hrpow_exp hs hy_gt
        have h1y_ge : (1 + R_ε ^ 2) ^ k ≤ (1 + ‖y‖ ^ 2) ^ k :=
          Real.rpow_le_rpow (by positivity)
            (add_le_add_right (pow_le_pow_left₀ hRε_nn hy_gt.le 2) 1) hk_pos.le
        have h2 : M * (1 + R_ε ^ 2) ^ k < 2 * M * (1 + ‖y‖ ^ 2) ^ k := by
          have hpos : 0 < M * (1 + ‖y‖ ^ 2) ^ k :=
            mul_pos hM_pos (Real.rpow_pos_of_pos (by positivity) k)
          linarith [mul_le_mul_of_nonneg_left h1y_ge hM_pos.le]
        linarith
      · have hy_le : ‖y‖ ≤ R_ε := not_lt.mp hy_gt
        have hts : t < t_min ∨ s < t_min := by
          by_contra! hge
          exact hmem ⟨⟨⟨hge.1, ht.2⟩, mem_closedBall_zero_iff.mpr hx_le⟩,
            ⟨⟨hge.2, hs.2⟩, mem_closedBall_zero_iff.mpr hy_le⟩⟩
        have h2M_lt : ∀ {τ : ℝ}, τ ∈ Ioc 0 T → τ < t_min →
            2 * M * (1 + R_ε ^ 2) ^ k < γ / τ :=
          fun {τ} hτ hτ_lt ↦ (lt_div_iff₀ hτ.1).mpr
            (((lt_div_iff₀ (mul_pos (mul_pos zero_lt_two hM_pos)
              (Real.rpow_pos_of_pos (by positivity) k))).mp
              (hτ_lt.trans_le htmin_γ)).trans_eq' (mul_comm _ _))
        have hM_lt_2M : M * (1 + R_ε ^ 2) ^ k < 2 * M * (1 + R_ε ^ 2) ^ k := by
          have : 0 < M * (1 + R_ε ^ 2) ^ k :=
            mul_pos hM_pos (Real.rpow_pos_of_pos (by positivity) k)
          linarith
        rcases hts with ht_lt | hs_lt
        · linarith [h2M_lt ht ht_lt]
        · linarith [h2M_lt hs hs_lt]
  linarith [hv₂, hδ₀_pos, mul_nonneg hη_pos.le (sub_nonneg.mpr ht.2),
    show 0 ≤ ‖x - y‖ ^ 2 / (2 * α) by positivity,
    show 0 ≤ (t - s) ^ 2 / (2 * β) by positivity]

private theorem gen_mul_div_add_one_le {a b d c : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hd : 0 < d)
    (h : c ≤ b / (d * (a + 1))) : a * c ≤ b / d := by
  calc a * c ≤ a * (b / (d * (a + 1))) := mul_le_mul_of_nonneg_left h ha
    _ ≤ b / d := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hd]
        nlinarith

private theorem genComparison_young_coupled_bound
    {σ δ k M C_F C_g ℓ₀ θ ε lam T τ u_norm : ℝ} {E : Type*} {z : E}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hσ : 1 ≤ σ) (hσδ : σ < δ) (hk_pos : 0 < k) (hk_le : k ≤ δ / (2 * σ))
    (hM_pos : 0 < M) (hℓ₀ : 0 < ℓ₀) (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hε_pos : 0 < ε) (hu_nn : 0 ≤ u_norm)
    (hψ_ub : ε * Real.exp (lam * (T - τ)) * (1 + ‖z‖ ^ 2) ^ (k + 1) ≤
      3 ^ k * M * (1 + ‖z‖ ^ 2) ^ k)
    {Fval : E}
    (hdiss : ⟪z, Fval⟫_ℝ ≤ C_F * (1 + ‖z‖ ^ 2) + C_g * (1 + ‖z‖) * u_norm ^ σ) :
    let p : ℝ := k + 1
    let c_z : ℝ := 2 * p * ε * Real.exp (lam * (T - τ)) * (1 + ‖z‖ ^ 2) ^ k
    let ψ_z : ℝ := ε * Real.exp (lam * (T - τ)) * (1 + ‖z‖ ^ 2) ^ p
    let q' : ℝ := δ / (δ - σ)
    let p' : ℝ := δ / σ
    let K_Y : ℝ := (p' * ((1 - θ) * ℓ₀ / 8)) ^ (-q' / p') / q'
    c_z * ⟪z, Fval⟫_ℝ ≤
      (2 * p * max C_F 0 + K_Y * (4 * p * max C_g 0) ^ q' * (3 ^ k * M) ^ (q' - 1)) * ψ_z +
        ((1 - θ) * ℓ₀ / 8) * u_norm ^ δ := by
  intro p c_z ψ_z q' p' K_Y
  have hσ_pos : 0 < σ := by linarith
  have hδ_pos : 0 < δ := by linarith
  have hδσ_pos : 0 < δ - σ := sub_pos.mpr hσδ
  have hp_pos : 0 < p := by dsimp only [p]; linarith
  have hc_nn : 0 ≤ c_z := by dsimp only [c_z]; positivity
  have hz1_pos : 0 < 1 + ‖z‖ ^ 2 := by positivity
  have hψ_eq : c_z * (1 + ‖z‖ ^ 2) = 2 * p * ψ_z := by
    dsimp only [c_z, ψ_z, p]
    calc 2 * (k + 1) * ε * Real.exp (lam * (T - τ)) * (1 + ‖z‖ ^ 2) ^ k * (1 + ‖z‖ ^ 2)
      _ = 2 * (k + 1) * (ε * Real.exp (lam * (T - τ)) *
            ((1 + ‖z‖ ^ 2) ^ k * (1 + ‖z‖ ^ 2) ^ (1 : ℝ))) := by
          rw [Real.rpow_one]; ring
      _ = 2 * (k + 1) * (ε * Real.exp (lam * (T - τ)) * (1 + ‖z‖ ^ 2) ^ (k + 1)) := by
          rw [← Real.rpow_add hz1_pos]
  have hdiss' : ⟪z, Fval⟫_ℝ ≤
      max C_F 0 * (1 + ‖z‖ ^ 2) + max C_g 0 * (1 + ‖z‖) * u_norm ^ σ := by
    have h1 : C_F * (1 + ‖z‖ ^ 2) ≤ max C_F 0 * (1 + ‖z‖ ^ 2) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hz1_pos.le
    have h2 : C_g * (1 + ‖z‖) * u_norm ^ σ ≤ max C_g 0 * (1 + ‖z‖) * u_norm ^ σ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        (Real.rpow_nonneg hu_nn _)
    linarith
  have hterm1 : c_z * (max C_F 0 * (1 + ‖z‖ ^ 2)) = (2 * p * max C_F 0) * ψ_z := by
    calc c_z * (max C_F 0 * (1 + ‖z‖ ^ 2))
      _ = max C_F 0 * (c_z * (1 + ‖z‖ ^ 2)) := by ring
      _ = max C_F 0 * (2 * p * ψ_z) := by rw [hψ_eq]
      _ = (2 * p * max C_F 0) * ψ_z := by ring
  have hpq : p'.HolderConjugate q' := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_div hσ_pos).mpr hσδ, ?_⟩
    dsimp only [p', q']; field_simp [hδ_pos.ne', hδσ_pos.ne']; ring
  have hp'_pos : 0 < p' := div_pos hδ_pos hσ_pos
  have hq'_pos : 0 < q' := div_pos hδ_pos hδσ_pos
  have hq'_gt1 : 1 < q' := hpq.symm.lt
  set w : ℝ := p' * ((1 - θ) * ℓ₀ / 8)
  have hw_pos : 0 < w := mul_pos hp'_pos (div_pos (mul_pos (sub_pos.mpr hθ₁) hℓ₀) (by norm_num))
  set a : ℝ := max C_g 0 * c_z * (1 + ‖z‖)
  have ha_nn : 0 ≤ a := by dsimp only [a]; positivity
  set A : ℝ := w ^ (-(1 : ℝ) / p') * a
  set B : ℝ := w ^ ((1 : ℝ) / p') * u_norm ^ σ
  have hyoung : A * B ≤ A ^ q' / q' + B ^ p' / p' :=
    Real.young_inequality_of_nonneg (by positivity) (by positivity) hpq.symm
  have hAB : A * B = a * u_norm ^ σ := by
    dsimp only [A, B]
    rw [show w ^ (-(1 : ℝ) / p') * a * (w ^ ((1 : ℝ) / p') * u_norm ^ σ) =
      (w ^ (-(1 : ℝ) / p') * w ^ ((1 : ℝ) / p')) * (a * u_norm ^ σ) by ring,
      ← Real.rpow_add hw_pos, show -(1 : ℝ) / p' + 1 / p' = 0 by ring, Real.rpow_zero, one_mul]
  have hApow : A ^ q' / q' = K_Y * a ^ q' := by
    dsimp only [A, K_Y]
    rw [Real.mul_rpow (Real.rpow_nonneg hw_pos.le _) ha_nn,
      ← Real.rpow_mul hw_pos.le, show (-(1 : ℝ) / p') * q' = -q' / p' by ring]
    ring
  have hBpow : B ^ p' / p' = ((1 - θ) * ℓ₀ / 8) * u_norm ^ δ := by
    dsimp only [B, w, p']
    rw [Real.mul_rpow (Real.rpow_nonneg hw_pos.le _) (Real.rpow_nonneg hu_nn _),
      ← Real.rpow_mul hw_pos.le, ← Real.rpow_mul hu_nn,
      show (1 / (δ / σ)) * (δ / σ) = 1 by field_simp [hδ_pos.ne', hσ_pos.ne'], Real.rpow_one,
      show σ * (δ / σ) = δ by field_simp [hσ_pos.ne']]
    dsimp only [w, p']
    field_simp [hδ_pos.ne', hσ_pos.ne']
  have ha_le : a ≤ (4 * p * max C_g 0) *
      (ε * Real.exp (lam * (T - τ)) * (1 + ‖z‖ ^ 2) * (1 + ‖z‖ ^ 2) ^ (k - 1 / 2)) := by
    have hz_half := one_add_le_two_mul_rpow_half (norm_nonneg z)
    have hsplit_rpow : (1 + ‖z‖ ^ 2) ^ k * (1 + ‖z‖ ^ 2) ^ ((1 : ℝ) / 2) =
        (1 + ‖z‖ ^ 2) * (1 + ‖z‖ ^ 2) ^ (k - 1 / 2) := by
      calc (1 + ‖z‖ ^ 2) ^ k * (1 + ‖z‖ ^ 2) ^ ((1 : ℝ) / 2)
        _ = (1 + ‖z‖ ^ 2) ^ (k + 1 / 2) := (Real.rpow_add hz1_pos _ _).symm
        _ = (1 + ‖z‖ ^ 2) ^ (1 + (k - 1 / 2)) := by ring_nf
        _ = (1 + ‖z‖ ^ 2) * (1 + ‖z‖ ^ 2) ^ (k - 1 / 2) := by
            rw [Real.rpow_add hz1_pos, Real.rpow_one]
    calc a = max C_g 0 * (2 * p * ε * Real.exp (lam * (T - τ)) * (1 + ‖z‖ ^ 2) ^ k) *
            (1 + ‖z‖) := rfl
      _ ≤ max C_g 0 * (2 * p * ε * Real.exp (lam * (T - τ)) * (1 + ‖z‖ ^ 2) ^ k) *
            (2 * (1 + ‖z‖ ^ 2) ^ ((1 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hz_half (by positivity)
      _ = (4 * p * max C_g 0) * (ε * Real.exp (lam * (T - τ)) *
            ((1 + ‖z‖ ^ 2) ^ k * (1 + ‖z‖ ^ 2) ^ ((1 : ℝ) / 2))) := by ring
      _ = (4 * p * max C_g 0) *
            (ε * Real.exp (lam * (T - τ)) * (1 + ‖z‖ ^ 2) * (1 + ‖z‖ ^ 2) ^ (k - 1 / 2)) := by
          rw [hsplit_rpow]; ring
  set w_z : ℝ := ε * Real.exp (lam * (T - τ)) * (1 + ‖z‖ ^ 2)
  have hwz_pos : 0 < w_z := by dsimp only [w_z]; positivity
  have hwz_le : w_z ≤ 3 ^ k * M := by
    have hψ_prod : ψ_z = w_z * (1 + ‖z‖ ^ 2) ^ k := by
      dsimp only [ψ_z, w_z, p]
      rw [Real.rpow_add hz1_pos, Real.rpow_one]; ring
    have hpos_k : 0 < (1 + ‖z‖ ^ 2) ^ k := Real.rpow_pos_of_pos hz1_pos k
    have hle : w_z * (1 + ‖z‖ ^ 2) ^ k ≤ (3 ^ k * M) * (1 + ‖z‖ ^ 2) ^ k :=
      hψ_prod ▸ hψ_ub
    exact le_of_mul_le_mul_right hle hpos_k
  have ha_q_le : a ^ q' ≤
      (4 * p * max C_g 0) ^ q' * (3 ^ k * M) ^ (q' - 1) * ψ_z := by
    have ha_q1 : a ^ q' ≤
        (4 * p * max C_g 0) ^ q' * (w_z * (1 + ‖z‖ ^ 2) ^ (k - 1 / 2)) ^ q' := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow ha_nn ha_le hq'_pos.le
    have hexp_le : 1 + q' * (k - 1 / 2) ≤ p := by
      dsimp only [p, q']
      have h1 : k * (2 * σ) ≤ δ := (le_div_iff₀ (by positivity : 0 < 2 * σ)).mp hk_le
      have h2 : 1 + (δ / (δ - σ)) * (k - 1 / 2) ≤ k + 1 ↔
          δ * (k - 1 / 2) ≤ k * (δ - σ) := by
        have hd0 : δ - σ ≠ 0 := hδσ_pos.ne'
        constructor <;> intro h
        · have hm := mul_le_mul_of_nonneg_right h hδσ_pos.le
          field_simp at hm; linarith
        · rw [add_comm 1 _, add_le_add_iff_right, div_mul_eq_mul_div, div_le_iff₀ hδσ_pos]
          linarith
      rw [h2]; nlinarith
    have hwz_pow : (w_z * (1 + ‖z‖ ^ 2) ^ (k - 1 / 2)) ^ q' ≤
        (3 ^ k * M) ^ (q' - 1) * ψ_z := by
      have hrpow_wz : w_z ^ q' = w_z ^ (q' - 1) * w_z := by
        nth_rw 3 [← Real.rpow_one w_z]
        rw [← Real.rpow_add hwz_pos]; ring_nf
      have hrpow_x1 : ((1 + ‖z‖ ^ 2) ^ (k - 1 / 2)) ^ q' =
          (1 + ‖z‖ ^ 2) ^ (q' * (k - 1 / 2)) := by
        rw [← Real.rpow_mul hz1_pos.le, mul_comm]
      have hwz_split : w_z * (1 + ‖z‖ ^ 2) ^ (q' * (k - 1 / 2)) ≤ ψ_z := by
        dsimp only [w_z, ψ_z]
        calc ε * Real.exp (lam * (T - τ)) * (1 + ‖z‖ ^ 2) *
              (1 + ‖z‖ ^ 2) ^ (q' * (k - 1 / 2))
          _ = ε * Real.exp (lam * (T - τ)) *
                ((1 + ‖z‖ ^ 2) ^ (1 : ℝ) * (1 + ‖z‖ ^ 2) ^ (q' * (k - 1 / 2))) := by
              rw [Real.rpow_one]; ring
          _ = ε * Real.exp (lam * (T - τ)) * (1 + ‖z‖ ^ 2) ^ (1 + q' * (k - 1 / 2)) := by
              rw [← Real.rpow_add hz1_pos]
          _ ≤ ε * Real.exp (lam * (T - τ)) * (1 + ‖z‖ ^ 2) ^ p :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖z‖]) hexp_le)
                (by positivity)
      have hM_q : w_z ^ (q' - 1) ≤ (3 ^ k * M) ^ (q' - 1) :=
        Real.rpow_le_rpow hwz_pos.le hwz_le (by linarith [hq'_gt1])
      calc (w_z * (1 + ‖z‖ ^ 2) ^ (k - 1 / 2)) ^ q'
        _ = w_z ^ q' * ((1 + ‖z‖ ^ 2) ^ (k - 1 / 2)) ^ q' :=
            Real.mul_rpow hwz_pos.le (Real.rpow_nonneg hz1_pos.le _)
        _ = w_z ^ (q' - 1) * (w_z * (1 + ‖z‖ ^ 2) ^ (q' * (k - 1 / 2))) := by
            rw [hrpow_wz, hrpow_x1]; ring
        _ ≤ (3 ^ k * M) ^ (q' - 1) * ψ_z :=
            mul_le_mul hM_q hwz_split (by positivity) (by positivity)
    exact ha_q1.trans ((mul_le_mul_of_nonneg_left hwz_pow (by positivity)).trans_eq (by ring))
  have hterm2 : c_z * (max C_g 0 * (1 + ‖z‖) * u_norm ^ σ) ≤
      K_Y * (4 * p * max C_g 0) ^ q' * (3 ^ k * M) ^ (q' - 1) * ψ_z +
        ((1 - θ) * ℓ₀ / 8) * u_norm ^ δ := by
    have hK_nn : 0 ≤ K_Y := div_nonneg (Real.rpow_nonneg hw_pos.le _) hq'_pos.le
    have hmul := mul_le_mul_of_nonneg_left ha_q_le hK_nn
    rw [hAB, hApow, hBpow] at hyoung
    calc c_z * (max C_g 0 * (1 + ‖z‖) * u_norm ^ σ) = a * u_norm ^ σ := by
          dsimp only [a]; ring
      _ ≤ K_Y * a ^ q' + ((1 - θ) * ℓ₀ / 8) * u_norm ^ δ := hyoung
      _ ≤ K_Y * ((4 * p * max C_g 0) ^ q' * (3 ^ k * M) ^ (q' - 1) * ψ_z) +
            ((1 - θ) * ℓ₀ / 8) * u_norm ^ δ := add_le_add hmul le_rfl
      _ = K_Y * (4 * p * max C_g 0) ^ q' * (3 ^ k * M) ^ (q' - 1) * ψ_z +
            ((1 - θ) * ℓ₀ / 8) * u_norm ^ δ := by ring
  calc c_z * ⟪z, Fval⟫_ℝ
    _ ≤ c_z * (max C_F 0 * (1 + ‖z‖ ^ 2) + max C_g 0 * (1 + ‖z‖) * u_norm ^ σ) :=
        mul_le_mul_of_nonneg_left hdiss' hc_nn
    _ = c_z * (max C_F 0 * (1 + ‖z‖ ^ 2)) +
          c_z * (max C_g 0 * (1 + ‖z‖) * u_norm ^ σ) := by ring
    _ ≤ (2 * p * max C_F 0) * ψ_z +
          (K_Y * (4 * p * max C_g 0) ^ q' * (3 ^ k * M) ^ (q' - 1) * ψ_z +
            ((1 - θ) * ℓ₀ / 8) * u_norm ^ δ) := add_le_add hterm1.le hterm2
    _ = _ := by ring

private theorem genComparison_sub_sup_step {E U : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup U]
    {F : ℝ → E → U → E} {ℓ : ℝ → E → U → ℝ}
    {T σ δ k C_F C_g ℓ₀ M Mε θ γ ε lam η α β L_F L_ℓ ε_Ft ε_ℓt t₁ t₂ : ℝ} {x₁ x₂ : E}
    (hσ : 1 ≤ σ) (hσδ : σ < δ) (hk_pos : 0 < k) (hk_le : k ≤ δ / (2 * σ))
    (hM_pos : 0 < M) (hMε_pos : 0 < Mε) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hγ_pos : 0 < γ)
    (hε_pos : 0 < ε)
    (hlam_eq : lam =
      2 * (k + 1) * max C_F 0 +
        ((δ / σ * ((1 - θ) * ℓ₀ / 8)) ^ (-(δ / (δ - σ)) / (δ / σ)) / (δ / (δ - σ))) *
          (4 * (k + 1) * max C_g 0) ^ (δ / (δ - σ)) *
          (3 ^ k * M) ^ (δ / (δ - σ) - 1) + 1)
    (hη_pos : 0 < η) (hα_pos : 0 < α) (hβ_pos : 0 < β) (hℓ₀ : 0 < ℓ₀)
    (hLF_nn : 0 ≤ L_F) (hεFt_nn : 0 ≤ ε_Ft)
    (ht₁_Ioo : t₁ ∈ Ioo 0 T) (ht₂_Ioo : t₂ ∈ Ioo 0 T)
    (hsub_ineq : -deriv (fun τ ↦ θ⁻¹ * genComparisonBarrier γ ε lam T η α β t₂ (k + 1) x₂ τ x₁)
        t₁ +
        genHJBHamiltonian F ℓ t₁ x₁
          (gradient (fun z ↦ θ⁻¹ * genComparisonBarrier γ ε lam T η α β t₂ (k + 1) x₂ t₁ z)
            x₁) ≤ 0)
    (hsup_ineq : 0 ≤ -deriv (fun τ ↦ -genComparisonBarrier γ ε lam T 0 α β t₁ (k + 1) x₁ τ x₂)
        t₂ +
        genHJBHamiltonian F ℓ t₂ x₂
          (gradient (fun z ↦ -genComparisonBarrier γ ε lam T 0 α β t₁ (k + 1) x₁ t₂ z) x₂))
    (hdiss₁ : ∀ u : U, ⟪x₁, F t₁ x₁ u⟫_ℝ ≤ C_F * (1 + ‖x₁‖ ^ 2) + C_g * (1 + ‖x₁‖) * ‖u‖ ^ σ)
    (hdiss₂ : ∀ u : U, ⟪x₂, F t₂ x₂ u⟫_ℝ ≤ C_F * (1 + ‖x₂‖ ^ 2) + C_g * (1 + ‖x₂‖) * ‖u‖ ^ σ)
    (hF_lip : ∀ u : U, ‖F t₁ x₁ u - F t₁ x₂ u‖ ≤ L_F * (1 + ‖u‖ ^ σ) * ‖x₁ - x₂‖)
    (hF_t : ∀ u : U, ‖F t₁ x₂ u - F t₂ x₂ u‖ ≤ ε_Ft * (1 + ‖u‖ ^ σ))
    (hℓ_lip : ∀ u : U, |ℓ t₁ x₁ u - ℓ t₁ x₂ u| ≤ L_ℓ * (1 + ‖u‖ ^ δ) * ‖x₁ - x₂‖)
    (hℓ_t : ∀ u : U, |ℓ t₁ x₂ u - ℓ t₂ x₂ u| ≤ ε_ℓt * (1 + ‖u‖ ^ δ))
    (hℓ_coerc₂ : ∀ u : U, ℓ₀ * ‖u‖ ^ δ ≤ ℓ t₂ x₂ u)
    (hψ₁_ub : ε * Real.exp (lam * (T - t₁)) * (1 + ‖x₁‖ ^ 2) ^ (k + 1) ≤ M * (1 + ‖x₁‖ ^ 2) ^ k)
    (hψ₂_ub : ε * Real.exp (lam * (T - t₂)) * (1 + ‖x₂‖ ^ 2) ^ (k + 1) ≤
      3 ^ k * M * (1 + ‖x₂‖ ^ 2) ^ k)
    (hdx_le : ‖x₁ - x₂‖ ≤ Real.sqrt (2 * Mε * α))
    (hdx_sp_η : L_F * (‖x₁ - x₂‖ ^ 2 / α) ≤ η / 32)
    (hdx_sp_δ : L_F * (‖x₁ - x₂‖ ^ 2 / α) ≤ (1 - θ) * ℓ₀ / 16)
    (hεFt_η : Real.sqrt (2 * Mε / α) * ε_Ft ≤ η / 32)
    (hεFt_δ : Real.sqrt (2 * Mε / α) * ε_Ft ≤ (1 - θ) * ℓ₀ / 16)
    (hLℓ_η : L_ℓ * ‖x₁ - x₂‖ ≤ η / 32)
    (hLℓ_δ : L_ℓ * ‖x₁ - x₂‖ ≤ (1 - θ) * ℓ₀ / 8)
    (hεℓt_η : ε_ℓt ≤ η / 32)
    (hεℓt_δ : ε_ℓt ≤ (1 - θ) * ℓ₀ / 8)
    (hfK₁ : ∃ f_K ≥ 0, ∀ u : U, ‖F t₁ x₁ u‖ ≤ f_K * (1 + ‖x₁‖ ^ σ + ‖u‖ ^ σ))
    (hℓ_coerc₁ : ∀ u : U, ℓ₀ * ‖u‖ ^ δ ≤ ℓ t₁ x₁ u) :
    False := by
  let p : ℝ := k + 1
  let ψ_exp : ℝ → E → ℝ := fun τ z ↦ ε * Real.exp (lam * (T - τ)) * (1 + ‖z‖ ^ 2) ^ p
  let c₁ : ℝ := 2 * p * ε * Real.exp (lam * (T - t₁)) * (1 + ‖x₁‖ ^ 2) ^ k
  let c₂ : ℝ := 2 * p * ε * Real.exp (lam * (T - t₂)) * (1 + ‖x₂‖ ^ 2) ^ k
  let p_α : E := α⁻¹ • (x₁ - x₂)
  let q₁ : E := p_α + c₁ • x₁
  let q₂ : E := p_α - c₂ • x₂
  have hgrad_φ₁ :
      gradient (fun z ↦ θ⁻¹ * genComparisonBarrier γ ε lam T η α β t₂ p x₂ t₁ z) x₁ =
        θ⁻¹ • q₁ := by
    change gradient (θ⁻¹ • genComparisonBarrier γ ε lam T η α β t₂ (k + 1) x₂ t₁) x₁ =
      θ⁻¹ • q₁
    rw [TauCeti.gradient_const_smul, starRingEnd_apply, star_trivial,
      genComparisonBarrier_gradient_space hα_pos.ne' x₂ x₁]
  have hgrad_φ₂ :
      gradient (fun z ↦ -genComparisonBarrier γ ε lam T 0 α β t₁ p x₁ t₂ z) x₂ = q₂ := by
    change gradient (-genComparisonBarrier γ ε lam T 0 α β t₁ (k + 1) x₁ t₂) x₂ = q₂
    rw [TauCeti.gradient_neg, genComparisonBarrier_gradient_space hα_pos.ne' x₁ x₂]
    dsimp only [q₂, p_α, c₂, p]
    rw [show x₂ - x₁ = -(x₁ - x₂) by abel, smul_neg, neg_add_rev]; abel
  have hdt_φ₁ : deriv (fun τ ↦ θ⁻¹ * genComparisonBarrier γ ε lam T η α β t₂ p x₂ τ x₁) t₁ =
      θ⁻¹ * (-γ / t₁ ^ 2 - lam * ψ_exp t₁ x₁ - η + (t₁ - t₂) / β) :=
    ((genComparisonBarrier_hasDerivAt_time ht₁_Ioo.1.ne' hβ_pos.ne' x₂ x₁).const_mul θ⁻¹).deriv
  have hdt_φ₂ : deriv (fun τ ↦ -genComparisonBarrier γ ε lam T 0 α β t₁ p x₁ τ x₂) t₂ =
      -(-γ / t₂ ^ 2 - lam * ψ_exp t₂ x₂ - (t₁ - t₂) / β) := by
    rw [show (fun τ ↦ -genComparisonBarrier γ ε lam T 0 α β t₁ p x₁ τ x₂) =
        -(fun τ ↦ genComparisonBarrier γ ε lam T 0 α β t₁ p x₁ τ x₂) from rfl,
      (genComparisonBarrier_hasDerivAt_time ht₂_Ioo.1.ne' hβ_pos.ne' x₁ x₂).neg.deriv]
    dsimp only [ψ_exp, p]; ring
  rw [hdt_φ₁, hgrad_φ₁] at hsub_ineq
  rw [hdt_φ₂, hgrad_φ₂] at hsup_ineq
  have hsub_θ : γ / t₁ ^ 2 + lam * ψ_exp t₁ x₁ + η - (t₁ - t₂) / β +
      θ * genHJBHamiltonian F ℓ t₁ x₁ (θ⁻¹ • q₁) ≤ 0 := by
    have hm := (mul_le_mul_of_nonneg_left hsub_ineq hθ₀.le).trans_eq (mul_zero _)
    have h1 : θ * (-(θ⁻¹ * (-γ / t₁ ^ 2 - lam * ψ_exp t₁ x₁ - η + (t₁ - t₂) / β))) =
        γ / t₁ ^ 2 + lam * ψ_exp t₁ x₁ + η - (t₁ - t₂) / β := by
      field_simp [hθ₀.ne']; ring
    linarith [hm, h1]
  have hcomb : γ / t₁ ^ 2 + γ / t₂ ^ 2 + lam * (ψ_exp t₁ x₁ + ψ_exp t₂ x₂) + η +
      (θ * genHJBHamiltonian F ℓ t₁ x₁ (θ⁻¹ • q₁) - genHJBHamiltonian F ℓ t₂ x₂ q₂) ≤ 0 := by
    rw [neg_neg] at hsup_ineq
    exact le_of_eq_of_le (by ring) (sub_nonpos.mpr (hsub_θ.trans hsup_ineq))
  obtain ⟨u₂, hu₂⟩ := exists_near_maximizer_genHJBHamiltonian (F := F) (ℓ := ℓ)
    (t := t₂) (x := x₂) (p := q₂) (ε := η / 16) (by positivity)
  obtain ⟨f_K₁, hfK₁_nn, hF₁_b⟩ := hfK₁
  have hH₁_lb := le_genHJBHamiltonian (p := θ⁻¹ • q₁) hσ hσδ hℓ₀ hfK₁_nn hF₁_b hℓ_coerc₁ u₂
  have hθH₁_lb : -⟪q₁, F t₁ x₁ u₂⟫_ℝ - θ * ℓ t₁ x₁ u₂ ≤
      θ * genHJBHamiltonian F ℓ t₁ x₁ (θ⁻¹ • q₁) := by
    have hm := mul_le_mul_of_nonneg_left hH₁_lb hθ₀.le
    have hid : θ * (-⟪θ⁻¹ • q₁, F t₁ x₁ u₂⟫_ℝ - ℓ t₁ x₁ u₂) =
        -⟪q₁, F t₁ x₁ u₂⟫_ℝ - θ * ℓ t₁ x₁ u₂ := by
      rw [mul_sub, real_inner_smul_left, mul_neg, ← mul_assoc, mul_inv_cancel₀ hθ₀.ne', one_mul]
    linarith [hm, hid]
  have hH_diff_lb :
      (-⟪q₁, F t₁ x₁ u₂⟫_ℝ + ⟪q₂, F t₂ x₂ u₂⟫_ℝ) + (ℓ t₂ x₂ u₂ - θ * ℓ t₁ x₁ u₂) - η / 16 <
        θ * genHJBHamiltonian F ℓ t₁ x₁ (θ⁻¹ • q₁) - genHJBHamiltonian F ℓ t₂ x₂ q₂ := by
    linarith [hu₂, hθH₁_lb]
  have hsplit_inner : -⟪q₁, F t₁ x₁ u₂⟫_ℝ + ⟪q₂, F t₂ x₂ u₂⟫_ℝ =
      -⟪p_α, F t₁ x₁ u₂ - F t₂ x₂ u₂⟫_ℝ -
        c₁ * ⟪x₁, F t₁ x₁ u₂⟫_ℝ - c₂ * ⟪x₂, F t₂ x₂ u₂⟫_ℝ := by
    dsimp only [q₁, q₂]
    simp only [inner_add_left, inner_sub_left, inner_sub_right, real_inner_smul_left]
    ring
  have hpα_norm : ‖p_α‖ = ‖x₁ - x₂‖ / α := by
    dsimp only [p_α]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hα_pos), inv_mul_eq_div]
  have hpα_le : ‖p_α‖ ≤ Real.sqrt (2 * Mε / α) :=
    gen_norm_inv_smul_le_sqrt hα_pos hMε_pos.le hdx_le
  have h1_uσ : 1 + ‖u₂‖ ^ σ ≤ 2 + ‖u₂‖ ^ δ := by
    linarith [rpow_le_one_add_rpow (by linarith : 0 ≤ σ) hσδ.le (norm_nonneg u₂)]
  have hpα_diff : |-⟪p_α, F t₁ x₁ u₂ - F t₂ x₂ u₂⟫_ℝ| ≤
      2 * (η / 16) + ((1 - θ) * ℓ₀ / 8) * ‖u₂‖ ^ δ := by
    have htri : ‖F t₁ x₁ u₂ - F t₂ x₂ u₂‖ ≤
        ‖F t₁ x₁ u₂ - F t₁ x₂ u₂‖ + ‖F t₁ x₂ u₂ - F t₂ x₂ u₂‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    have h_inner : |-⟪p_α, F t₁ x₁ u₂ - F t₂ x₂ u₂⟫_ℝ| ≤
        ‖p_α‖ * ‖F t₁ x₁ u₂ - F t₁ x₂ u₂‖ + ‖p_α‖ * ‖F t₁ x₂ u₂ - F t₂ x₂ u₂‖ := by
      rw [abs_neg]
      calc |⟪p_α, F t₁ x₁ u₂ - F t₂ x₂ u₂⟫_ℝ|
        _ ≤ ‖p_α‖ * ‖F t₁ x₁ u₂ - F t₂ x₂ u₂‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖p_α‖ * (‖F t₁ x₁ u₂ - F t₁ x₂ u₂‖ + ‖F t₁ x₂ u₂ - F t₂ x₂ u₂‖) :=
            mul_le_mul_of_nonneg_left htri (norm_nonneg _)
        _ = _ := mul_add _ _ _
    have ha1 : ‖p_α‖ * ‖F t₁ x₁ u₂ - F t₁ x₂ u₂‖ ≤
        (L_F * (‖x₁ - x₂‖ ^ 2 / α)) * (1 + ‖u₂‖ ^ σ) := by
      calc ‖p_α‖ * ‖F t₁ x₁ u₂ - F t₁ x₂ u₂‖
        _ ≤ (‖x₁ - x₂‖ / α) * (L_F * (1 + ‖u₂‖ ^ σ) * ‖x₁ - x₂‖) := by
            rw [hpα_norm]
            exact mul_le_mul_of_nonneg_left (hF_lip u₂) (div_nonneg (norm_nonneg _) hα_pos.le)
        _ = (L_F * (‖x₁ - x₂‖ ^ 2 / α)) * (1 + ‖u₂‖ ^ σ) := by ring
    have ha2 : ‖p_α‖ * ‖F t₁ x₂ u₂ - F t₂ x₂ u₂‖ ≤
        (Real.sqrt (2 * Mε / α) * ε_Ft) * (1 + ‖u₂‖ ^ σ) := by
      calc ‖p_α‖ * ‖F t₁ x₂ u₂ - F t₂ x₂ u₂‖
        _ ≤ Real.sqrt (2 * Mε / α) * (ε_Ft * (1 + ‖u₂‖ ^ σ)) :=
            mul_le_mul hpα_le (hF_t u₂) (norm_nonneg _) (Real.sqrt_nonneg _)
        _ = (Real.sqrt (2 * Mε / α) * ε_Ft) * (1 + ‖u₂‖ ^ σ) := by ring
    have huδ_nn : 0 ≤ ‖u₂‖ ^ δ := Real.rpow_nonneg (norm_nonneg _) _
    have hsp1 : (L_F * (‖x₁ - x₂‖ ^ 2 / α)) * (1 + ‖u₂‖ ^ σ) ≤
        η / 16 + ((1 - θ) * ℓ₀ / 16) * ‖u₂‖ ^ δ := by
      have hd_nn : 0 ≤ L_F * (‖x₁ - x₂‖ ^ 2 / α) :=
        mul_nonneg hLF_nn (div_nonneg (sq_nonneg _) hα_pos.le)
      calc (L_F * (‖x₁ - x₂‖ ^ 2 / α)) * (1 + ‖u₂‖ ^ σ)
        _ ≤ (L_F * (‖x₁ - x₂‖ ^ 2 / α)) * (2 + ‖u₂‖ ^ δ) :=
            mul_le_mul_of_nonneg_left h1_uσ hd_nn
        _ = 2 * (L_F * (‖x₁ - x₂‖ ^ 2 / α)) + (L_F * (‖x₁ - x₂‖ ^ 2 / α)) * ‖u₂‖ ^ δ := by ring
        _ ≤ 2 * (η / 32) + ((1 - θ) * ℓ₀ / 16) * ‖u₂‖ ^ δ :=
            add_le_add (mul_le_mul_of_nonneg_left hdx_sp_η zero_le_two)
              (mul_le_mul_of_nonneg_right hdx_sp_δ huδ_nn)
        _ = η / 16 + ((1 - θ) * ℓ₀ / 16) * ‖u₂‖ ^ δ := by ring
    have hsp2 : (Real.sqrt (2 * Mε / α) * ε_Ft) * (1 + ‖u₂‖ ^ σ) ≤
        η / 16 + ((1 - θ) * ℓ₀ / 16) * ‖u₂‖ ^ δ := by
      have hd_nn : 0 ≤ Real.sqrt (2 * Mε / α) * ε_Ft :=
        mul_nonneg (Real.sqrt_nonneg _) hεFt_nn
      calc (Real.sqrt (2 * Mε / α) * ε_Ft) * (1 + ‖u₂‖ ^ σ)
        _ ≤ (Real.sqrt (2 * Mε / α) * ε_Ft) * (2 + ‖u₂‖ ^ δ) :=
            mul_le_mul_of_nonneg_left h1_uσ hd_nn
        _ = 2 * (Real.sqrt (2 * Mε / α) * ε_Ft) +
              (Real.sqrt (2 * Mε / α) * ε_Ft) * ‖u₂‖ ^ δ := by ring
        _ ≤ 2 * (η / 32) + ((1 - θ) * ℓ₀ / 16) * ‖u₂‖ ^ δ :=
            add_le_add (mul_le_mul_of_nonneg_left hεFt_η zero_le_two)
              (mul_le_mul_of_nonneg_right hεFt_δ huδ_nn)
        _ = η / 16 + ((1 - θ) * ℓ₀ / 16) * ‖u₂‖ ^ δ := by ring
    linarith [h_inner, ha1, ha2, hsp1, hsp2]
  have h3_k_ge1 : (1 : ℝ) ≤ 3 ^ k :=
    Real.one_le_rpow (by norm_num) hk_pos.le
  have hψ₁_ub' : ε * Real.exp (lam * (T - t₁)) * (1 + ‖x₁‖ ^ 2) ^ (k + 1) ≤
      3 ^ k * M * (1 + ‖x₁‖ ^ 2) ^ k :=
    hψ₁_ub.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left hM_pos.le h3_k_ge1) (Real.rpow_nonneg (by positivity) _))
  have hc₁_b := genComparison_young_coupled_bound hσ hσδ hk_pos hk_le hM_pos hℓ₀ hθ₀ hθ₁
    hε_pos (norm_nonneg u₂) hψ₁_ub' (hdiss₁ u₂)
  have hc₂_b := genComparison_young_coupled_bound hσ hσδ hk_pos hk_le hM_pos hℓ₀ hθ₀ hθ₁
    hε_pos (norm_nonneg u₂) hψ₂_ub (hdiss₂ u₂)
  have hℓ_diff : (1 - θ) * ℓ₀ * ‖u₂‖ ^ δ - (2 * (η / 32) + ((1 - θ) * ℓ₀ / 4) * ‖u₂‖ ^ δ) ≤
      ℓ t₂ x₂ u₂ - θ * ℓ t₁ x₁ u₂ := by
    have h1 : ℓ t₂ x₂ u₂ - θ * ℓ t₁ x₁ u₂ =
        (1 - θ) * ℓ t₂ x₂ u₂ + θ * (ℓ t₂ x₂ u₂ - ℓ t₁ x₁ u₂) := by ring
    have h2 : (1 - θ) * ℓ₀ * ‖u₂‖ ^ δ ≤ (1 - θ) * ℓ t₂ x₂ u₂ := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hℓ_coerc₂ u₂) (sub_pos.mpr hθ₁).le
    have h3 : |ℓ t₂ x₂ u₂ - ℓ t₁ x₁ u₂| ≤ (L_ℓ * ‖x₁ - x₂‖ + ε_ℓt) * (1 + ‖u₂‖ ^ δ) := by
      have htri : |ℓ t₂ x₂ u₂ - ℓ t₁ x₁ u₂| ≤
          |ℓ t₁ x₁ u₂ - ℓ t₁ x₂ u₂| + |ℓ t₁ x₂ u₂ - ℓ t₂ x₂ u₂| := by
        rw [abs_sub_comm (ℓ t₂ x₂ u₂) (ℓ t₁ x₁ u₂)]
        exact abs_sub_le _ _ _
      calc |ℓ t₂ x₂ u₂ - ℓ t₁ x₁ u₂|
        _ ≤ L_ℓ * (1 + ‖u₂‖ ^ δ) * ‖x₁ - x₂‖ + ε_ℓt * (1 + ‖u₂‖ ^ δ) :=
            htri.trans (add_le_add (hℓ_lip u₂) (hℓ_t u₂))
        _ = (L_ℓ * ‖x₁ - x₂‖ + ε_ℓt) * (1 + ‖u₂‖ ^ δ) := by ring
    have h4 : |θ * (ℓ t₂ x₂ u₂ - ℓ t₁ x₁ u₂)| ≤ (η / 16) + ((1 - θ) * ℓ₀ / 4) * ‖u₂‖ ^ δ := by
      rw [abs_mul, abs_of_pos hθ₀]
      have h5 : θ * |ℓ t₂ x₂ u₂ - ℓ t₁ x₁ u₂| ≤ 1 * ((L_ℓ * ‖x₁ - x₂‖ + ε_ℓt) * (1 + ‖u₂‖ ^ δ)) :=
        mul_le_mul hθ₁.le h3 (abs_nonneg _) zero_le_one
      have huδ_nn : 0 ≤ ‖u₂‖ ^ δ := Real.rpow_nonneg (norm_nonneg _) _
      have h6 : (L_ℓ * ‖x₁ - x₂‖ + ε_ℓt) * (1 + ‖u₂‖ ^ δ) ≤
          (η / 16) + ((1 - θ) * ℓ₀ / 4) * ‖u₂‖ ^ δ := by
        calc (L_ℓ * ‖x₁ - x₂‖ + ε_ℓt) * (1 + ‖u₂‖ ^ δ)
          _ = (L_ℓ * ‖x₁ - x₂‖ + ε_ℓt) + (L_ℓ * ‖x₁ - x₂‖ + ε_ℓt) * ‖u₂‖ ^ δ := by ring
          _ ≤ (η / 32 + η / 32) + ((1 - θ) * ℓ₀ / 8 + (1 - θ) * ℓ₀ / 8) * ‖u₂‖ ^ δ :=
              add_le_add (add_le_add hLℓ_η hεℓt_η)
                (mul_le_mul_of_nonneg_right (add_le_add hLℓ_δ hεℓt_δ) huδ_nn)
          _ = (η / 16) + ((1 - θ) * ℓ₀ / 4) * ‖u₂‖ ^ δ := by ring
      linarith
    linarith [h1, h2, (abs_le.mp h4).1]
  let K_Y : ℝ := ((δ / σ * ((1 - θ) * ℓ₀ / 8)) ^ (-(δ / (δ - σ)) / (δ / σ)) / (δ / (δ - σ)))
  let C_lam : ℝ := 2 * p * max C_F 0 +
    K_Y * (4 * p * max C_g 0) ^ (δ / (δ - σ)) * (3 ^ k * M) ^ (δ / (δ - σ) - 1)
  have hlam_split : lam * (ψ_exp t₁ x₁ + ψ_exp t₂ x₂) =
      C_lam * (ψ_exp t₁ x₁ + ψ_exp t₂ x₂) + (ψ_exp t₁ x₁ + ψ_exp t₂ x₂) := by
    rw [hlam_eq]; dsimp only [C_lam, K_Y, p]; ring
  have hc₁_b' : c₁ * ⟪x₁, F t₁ x₁ u₂⟫_ℝ ≤
      C_lam * ψ_exp t₁ x₁ + ((1 - θ) * ℓ₀ / 8) * ‖u₂‖ ^ δ := hc₁_b
  have hc₂_b' : c₂ * ⟪x₂, F t₂ x₂ u₂⟫_ℝ ≤
      C_lam * ψ_exp t₂ x₂ + ((1 - θ) * ℓ₀ / 8) * ‖u₂‖ ^ δ := hc₂_b
  have hpα_lo : -(2 * (η / 16) + ((1 - θ) * ℓ₀ / 8) * ‖u₂‖ ^ δ) ≤
      -⟪p_α, F t₁ x₁ u₂ - F t₂ x₂ u₂⟫_ℝ := (abs_le.mp hpα_diff).1
  have huδ_nn : 0 ≤ ‖u₂‖ ^ δ := Real.rpow_nonneg (norm_nonneg _) _
  have hu_net : 0 ≤ (3 / 8 : ℝ) * (1 - θ) * ℓ₀ * ‖u₂‖ ^ δ :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_pos.mpr hθ₁).le) hℓ₀.le) huδ_nn
  have hψ_nn : 0 ≤ ψ_exp t₁ x₁ + ψ_exp t₂ x₂ := by dsimp only [ψ_exp]; positivity
  have hγ_nn : 0 ≤ γ / t₁ ^ 2 + γ / t₂ ^ 2 := by positivity
  linarith [hcomb, hH_diff_lb, hsplit_inner, hpα_lo, hc₁_b', hc₂_b', hℓ_diff, hlam_split, hη_pos,
    hu_net, hψ_nn, hγ_nn]

end GenComparisonHelpers

private theorem gen_isCompact_uniformContinuousOn_eps {X F : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace F] {K : Set X} (hK : IsCompact K) {φ : X → F} (hφ : ContinuousOn φ K)
    {r : ℝ} (hr : 0 < r) :
    ∃ δ > 0, ∀ a ∈ K, ∀ b ∈ K, dist a b < δ → dist (φ a) (φ b) < r :=
  Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous hφ) r hr

/-! ### 2. General Nonlinear Bardi–Da Lio Comparison Principle and Uniqueness -/

section GenComparisonTheorem

variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [ProperSpace E] [NormedAddCommGroup U]

private theorem genTerminalHJB_comparison_core
    {F : ℝ → E → U → E} {ℓ : ℝ → E → U → ℝ}
    {T σ δ k C_F C_g ℓ₀ M t₀ : ℝ} {x₀ : E} {v₁ v₂ : ℝ → E → ℝ}
    (hT_pos : 0 < T) (hσ : 1 ≤ σ) (hσδ : σ < δ) (hk_pos : 0 < k) (hk_le : k ≤ δ / (2 * σ))
    (hM_pos : 0 < M) (hℓ₀ : 0 < ℓ₀) (ht₀ : t₀ ∈ Ioo 0 T)
    (hF_growth : ∀ R₀ : ℝ, ∃ f_K : ℝ, 0 ≤ f_K ∧ ∀ t ∈ Icc 0 T,
      ∀ z ∈ Metric.closedBall (0 : E) R₀, ∀ u : U,
        ‖F t z u‖ ≤ f_K * (1 + ‖z‖ ^ σ + ‖u‖ ^ σ))
    (hlip_F : ∀ R₀ : ℝ, ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc 0 T,
      ∀ z₁ ∈ Metric.closedBall (0 : E) R₀, ∀ z₂ ∈ Metric.closedBall (0 : E) R₀, ∀ u : U,
        ‖F t z₁ u - F t z₂ u‖ ≤ L * (1 + ‖u‖ ^ σ) * ‖z₁ - z₂‖)
    (hdiss_F : ∀ t ∈ Icc 0 T, ∀ z : E, ∀ u : U,
      ⟪z, F t z u⟫_ℝ ≤ C_F * (1 + ‖z‖ ^ 2) + C_g * (1 + ‖z‖) * ‖u‖ ^ σ)
    (ht_uc_F : ∀ R₀ : ℝ, ∀ ε > 0, ∃ δ' > 0, ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
      ∀ z ∈ Metric.closedBall (0 : E) R₀, |t₁ - t₂| < δ' → ∀ u : U,
        ‖F t₁ z u - F t₂ z u‖ ≤ ε * (1 + ‖u‖ ^ σ))
    (hlip_ℓ : ∀ R₀ : ℝ, ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc 0 T,
      ∀ z₁ ∈ Metric.closedBall (0 : E) R₀, ∀ z₂ ∈ Metric.closedBall (0 : E) R₀, ∀ u : U,
        |ℓ t z₁ u - ℓ t z₂ u| ≤ L * (1 + ‖u‖ ^ δ) * ‖z₁ - z₂‖)
    (ht_uc_ℓ : ∀ R₀ : ℝ, ∀ ε > 0, ∃ δ' > 0, ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
      ∀ z ∈ Metric.closedBall (0 : E) R₀, |t₁ - t₂| < δ' → ∀ u : U,
        |ℓ t₁ z u - ℓ t₂ z u| ≤ ε * (1 + ‖u‖ ^ δ))
    (hℓ_coerc : ∀ t ∈ Icc 0 T, ∀ z : E, ∀ u : U, ℓ₀ * ‖u‖ ^ δ ≤ ℓ t z u)
    (hv₁_cont : ContinuousOn (Function.uncurry v₁) (Icc 0 T ×ˢ Set.univ))
    (hv₁_sub : IsHJBSubsolutionOn (genHJBHamiltonian F ℓ) (Ioo 0 T) Set.univ v₁)
    (hv₁_bdd : ∀ t ∈ Icc 0 T, ∀ x : E, 0 ≤ v₁ t x ∧ v₁ t x ≤ M * (1 + ‖x‖ ^ 2) ^ k)
    (hv₂_cont : ContinuousOn (Function.uncurry v₂) (Icc 0 T ×ˢ Set.univ))
    (hv₂_sup : IsHJBSupersolutionOn (genHJBHamiltonian F ℓ) (Ioo 0 T) Set.univ v₂)
    (hv₂_nn : ∀ t ∈ Icc 0 T, ∀ x : E, 0 ≤ v₂ t x)
    (hterm_v : ∀ x : E, v₁ T x ≤ v₂ T x) (hv_lt₀ : v₂ t₀ x₀ < v₁ t₀ x₀) : False := by
  have hT : 0 ≤ T := hT_pos.le
  have hσ_pos : 0 < σ := by linarith
  have hδ_pos : 0 < δ := by linarith
  have hδσ_pos : 0 < δ - σ := sub_pos.mpr hσδ
  have hv₁_0_pos : 0 < v₁ t₀ x₀ :=
    lt_of_le_of_lt (hv₂_nn t₀ (Ioo_subset_Icc_self ht₀) x₀) hv_lt₀
  let gap : ℝ := v₁ t₀ x₀ - v₂ t₀ x₀
  have hgap_pos : 0 < gap := sub_pos.mpr hv_lt₀
  have hgap_le : gap ≤ v₁ t₀ x₀ := sub_le_self _ (hv₂_nn t₀ (Ioo_subset_Icc_self ht₀) x₀)
  let θ : ℝ := 1 - gap / (2 * v₁ t₀ x₀)
  have hθ_pos : 0 < θ := by
    have : gap / (2 * v₁ t₀ x₀) ≤ 1 / 2 := (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      ((mul_le_mul_of_nonneg_right hgap_le zero_le_two).trans_eq (by ring))
    dsimp only [θ]; linarith
  have hθ_lt_one : θ < 1 := by
    have : 0 < gap / (2 * v₁ t₀ x₀) := by positivity
    dsimp only [θ]; linarith
  let δ₀ : ℝ := θ * v₁ t₀ x₀ - v₂ t₀ x₀
  have hδ₀_pos : 0 < δ₀ := by
    rw [show δ₀ = gap / 2 by dsimp only [δ₀, θ, gap]; field_simp [hv₁_0_pos.ne']; ring]
    positivity
  let p : ℝ := k + 1
  let lam : ℝ :=
    2 * p * max C_F 0 +
      ((δ / σ * ((1 - θ) * ℓ₀ / 8)) ^ (-(δ / (δ - σ)) / (δ / σ)) / (δ / (δ - σ))) *
        (4 * p * max C_g 0) ^ (δ / (δ - σ)) * (3 ^ k * M) ^ (δ / (δ - σ) - 1) + 1
  have hlam_pos : 0 < lam := by
    have hq'_ge1 : 0 ≤ δ / (δ - σ) - 1 := by
      rw [sub_nonneg, le_div_iff₀ hδσ_pos]; linarith
    have h1 : 0 ≤ (δ / σ * ((1 - θ) * ℓ₀ / 8)) ^ (-(δ / (δ - σ)) / (δ / σ)) / (δ / (δ - σ)) :=
      by positivity
    have h2 : 0 ≤ (4 * p * max C_g 0) ^ (δ / (δ - σ)) := by
      apply Real.rpow_nonneg; dsimp only [p]; positivity
    have h3 : 0 ≤ (3 ^ k * M) ^ (δ / (δ - σ) - 1) := by
      apply Real.rpow_nonneg; positivity
    dsimp only [lam, p]; positivity
  let γ : ℝ := δ₀ * t₀ / 16
  have hγ_pos : 0 < γ := div_pos (mul_pos hδ₀_pos ht₀.1) (by norm_num)
  let η : ℝ := δ₀ / (8 * T)
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  let ε : ℝ := δ₀ / (8 * Real.exp (lam * T) * (1 + ‖x₀‖ ^ 2) ^ p)
  have hε_pos : 0 < ε := by
    have : 0 < (1 + ‖x₀‖ ^ 2) ^ p := Real.rpow_pos_of_pos (by positivity) p
    dsimp only [ε]; positivity
  let R_ε : ℝ := max ‖x₀‖ (Real.sqrt (2 * M / ε))
  let M_ε : ℝ := M * (1 + R_ε ^ 2) ^ k
  have hMε_pos : 0 < M_ε := by
    have : 0 < (1 + R_ε ^ 2) ^ k := Real.rpow_pos_of_pos (by positivity) k
    dsimp only [M_ε]; positivity
  let t_min : ℝ := min (t₀ / 2) (γ / (2 * M * (1 + R_ε ^ 2) ^ k))
  have htmin_pos : 0 < t_min := by
    have : 0 < (1 + R_ε ^ 2) ^ k := Real.rpow_pos_of_pos (by positivity) k
    exact lt_min (half_pos ht₀.1) (by positivity)
  have htmin_le_t₀ : t_min ≤ t₀ := (min_le_left _ _).trans (half_lt_self ht₀.1).le
  have htmin_le_T : t_min ≤ T := htmin_le_t₀.trans ht₀.2.le
  let K_ε : Set (ℝ × E) := Icc t_min T ×ˢ Metric.closedBall (0 : E) R_ε
  have hK_sub : K_ε ⊆ Icc 0 T ×ˢ Set.univ := fun _ hp ↦
    ⟨⟨htmin_pos.le.trans hp.1.1, hp.1.2⟩, mem_univ _⟩
  have hK_comp : IsCompact K_ε := isCompact_Icc.prod (isCompact_closedBall 0 R_ε)
  have ht₀x₀_K : (t₀, x₀) ∈ K_ε :=
    ⟨⟨htmin_le_t₀, ht₀.2.le⟩, mem_closedBall_zero_iff.mpr (le_max_left _ _)⟩
  obtain ⟨f_K, hfK_nn, hfK_ball⟩ := hF_growth R_ε
  obtain ⟨L_F, hLF_nn, hLF_ball⟩ := hlip_F R_ε
  obtain ⟨L_ℓ, hLℓ_nn, hLℓ_ball⟩ := hlip_ℓ R_ε
  let ψ_exp : ℝ × E → ℝ := fun q ↦ ε * Real.exp (lam * (T - q.1)) * (1 + ‖q.2‖ ^ 2) ^ p
  have hψ_cont : Continuous ψ_exp :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_fst)))).mul
      ((continuous_const.add ((continuous_norm.comp continuous_snd).pow 2)).rpow continuous_const
        fun q ↦ Or.inl (by positivity : (0 : ℝ) < 1 + ‖q.2‖ ^ 2).ne')
  have hinv_cont : ContinuousOn (fun q : ℝ × E ↦ γ / q.1) K_ε :=
    continuousOn_const.div continuousOn_fst fun _ hq ↦ (htmin_pos.trans_le hq.1.1).ne'
  let μ_x_target : ℝ := min (min (η / (32 * (L_F + 1))) ((1 - θ) * ℓ₀ / (16 * (L_F + 1)))) 1
  have hμx_pos : 0 < μ_x_target :=
    lt_min (lt_min (by positivity) (div_pos (mul_pos (sub_pos.mpr hθ_lt_one) hℓ₀)
      (by positivity))) zero_lt_one
  let μ_dx_ell : ℝ := min (η / (32 * (L_ℓ + 1))) ((1 - θ) * ℓ₀ / (8 * (L_ℓ + 1)))
  have hμdx_ell_pos : 0 < μ_dx_ell :=
    lt_min (by positivity) (div_pos (mul_pos (sub_pos.mpr hθ_lt_one) hℓ₀) (by positivity))
  obtain ⟨δ_u1, hδu1_pos, hδu1⟩ := gen_isCompact_uniformContinuousOn_eps hK_comp
    (hv₁_cont.mono hK_sub) (by positivity : 0 < δ₀ / 8)
  obtain ⟨δ_u2, hδu2_pos, hδu2⟩ := gen_isCompact_uniformContinuousOn_eps hK_comp
    (hv₂_cont.mono hK_sub)
    (lt_min (by positivity) (by positivity) : 0 < min (δ₀ / 8) (μ_x_target / 6))
  obtain ⟨δ_inv, hδinv_pos, hδinv⟩ :=
    gen_isCompact_uniformContinuousOn_eps hK_comp hinv_cont (by positivity : 0 < μ_x_target / 6)
  obtain ⟨δ_ψ, hδψ_pos, hδψ⟩ :=
    gen_isCompact_uniformContinuousOn_eps hK_comp hψ_cont.continuousOn
      (by positivity : 0 < μ_x_target / 6)
  let δ_α : ℝ := min δ_u1 (min δ_u2 (min δ_inv (min δ_ψ μ_dx_ell)))
  have hδα_pos : 0 < δ_α :=
    lt_min hδu1_pos (lt_min hδu2_pos (lt_min hδinv_pos (lt_min hδψ_pos hμdx_ell_pos)))
  let α : ℝ := min (1 / (4 * M_ε)) (δ_α ^ 2 / (4 * M_ε))
  have hα_pos : 0 < α := lt_min (by positivity) (by positivity)
  have hsqrt_2Mεα_lt : Real.sqrt (2 * M_ε * α) < δ_α :=
    gen_sqrt_two_mul_lt hδα_pos hMε_pos (min_le_right _ _)
  let B_p : ℝ := Real.sqrt (2 * M_ε / α)
  have hBp_pos : 0 < B_p := Real.sqrt_pos.mpr (by positivity)
  let ε_Ft : ℝ := min (η / (32 * (B_p + 1))) ((1 - θ) * ℓ₀ / (16 * (B_p + 1)))
  have hεFt_pos : 0 < ε_Ft :=
    lt_min (by positivity) (div_pos (mul_pos (sub_pos.mpr hθ_lt_one) hℓ₀) (by positivity))
  let ε_ℓt : ℝ := min (η / 32) ((1 - θ) * ℓ₀ / 8)
  have hεℓt_pos : 0 < ε_ℓt :=
    lt_min (by positivity) (div_pos (mul_pos (sub_pos.mpr hθ_lt_one) hℓ₀) (by positivity))
  obtain ⟨δ_Ft, hδFt_pos, hδFt⟩ := ht_uc_F R_ε ε_Ft hεFt_pos
  obtain ⟨δ_ℓt, hδℓt_pos, hδℓt⟩ := ht_uc_ℓ R_ε ε_ℓt hεℓt_pos
  let δ_β : ℝ := min δ_Ft δ_ℓt
  have hδβ_pos : 0 < δ_β := lt_min hδFt_pos hδℓt_pos
  let β : ℝ := min α (δ_β ^ 2 / (4 * M_ε))
  have hβ_pos : 0 < β := lt_min hα_pos (by positivity)
  have hsqrt_2Mεβ_lt : Real.sqrt (2 * M_ε * β) < δ_β :=
    gen_sqrt_two_mul_lt hδβ_pos hMε_pos (min_le_right _ _)
  let Φ : (ℝ × E) × (ℝ × E) → ℝ := fun q ↦
    θ * v₁ q.1.1 q.1.2 - v₂ q.2.1 q.2.2 - γ / q.1.1 - γ / q.2.1 -
      ψ_exp q.1 - ψ_exp q.2 - η * (T - q.1.1) -
      ‖q.1.2 - q.2.2‖ ^ 2 / (2 * α) - (q.1.1 - q.2.1) ^ 2 / (2 * β)
  have hΦ_t₀ : δ₀ / 2 ≤ Φ ((t₀, x₀), (t₀, x₀)) := by
    have hexp_le : Real.exp (lam * (T - t₀)) ≤ Real.exp (lam * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_self T ht₀.1.le) hlam_pos.le)
    have hψ₀ : ψ_exp (t₀, x₀) ≤ δ₀ / 8 := by
      have hrp_pos : 0 < (1 + ‖x₀‖ ^ 2) ^ p := Real.rpow_pos_of_pos (by positivity) p
      have h1 : ψ_exp (t₀, x₀) ≤ ε * Real.exp (lam * T) * (1 + ‖x₀‖ ^ 2) ^ p := by
        dsimp only [ψ_exp]; gcongr
      exact h1.trans_eq (by
        dsimp only [ε]
        field_simp [(Real.exp_pos _).ne', hrp_pos.ne'])
    have hγ₀ : γ / t₀ = δ₀ / 16 := by dsimp only [γ]; field_simp [ht₀.1.ne']
    have hη₀ : η * (T - t₀) ≤ δ₀ / 8 :=
      (mul_le_mul_of_nonneg_left (sub_le_self T ht₀.1.le) hη_pos.le).trans_eq
        (by dsimp only [η]; field_simp [hT_pos.ne'])
    dsimp only [Φ]
    rw [sub_self, norm_zero, sq, zero_mul, zero_div, sub_self, sq, zero_mul, zero_div, sub_zero,
      sub_zero, show θ * v₁ t₀ x₀ - v₂ t₀ x₀ = δ₀ from rfl, hγ₀]
    linarith only [hψ₀, hη₀]
  have hΦ_cont : ContinuousOn Φ (K_ε ×ˢ K_ε) := by
    have hu1' : ContinuousOn (fun q : (ℝ × E) × (ℝ × E) ↦ θ * v₁ q.1.1 q.1.2) (K_ε ×ˢ K_ε) :=
      continuousOn_const.mul ((hv₁_cont.mono hK_sub).comp continuousOn_fst fun _ hq ↦ hq.1)
    have hu2' : ContinuousOn (fun q : (ℝ × E) × (ℝ × E) ↦ v₂ q.2.1 q.2.2) (K_ε ×ˢ K_ε) :=
      (hv₂_cont.mono hK_sub).comp continuousOn_snd fun _ hq ↦ hq.2
    have hrest : Continuous (fun q : (ℝ × E) × (ℝ × E) ↦
        ψ_exp q.1 + ψ_exp q.2 + η * (T - q.1.1) +
          ‖q.1.2 - q.2.2‖ ^ 2 / (2 * α) + (q.1.1 - q.2.1) ^ 2 / (2 * β)) :=
      ((((hψ_cont.comp continuous_fst).add (hψ_cont.comp continuous_snd)).add
        (continuous_const.mul (continuous_const.sub (continuous_fst.comp continuous_fst)))).add
        ((((continuous_snd.comp continuous_fst).sub (continuous_snd.comp continuous_snd)).norm.pow
          2).div_const _)).add
        ((((continuous_fst.comp continuous_fst).sub (continuous_fst.comp continuous_snd)).pow
          2).div_const _)
    exact ((((hu1'.sub hu2').sub (hinv_cont.comp continuousOn_fst fun _ hq ↦ hq.1)).sub
      (hinv_cont.comp continuousOn_snd fun _ hq ↦ hq.2)).sub hrest.continuousOn).congr
      fun _ _ ↦ by dsimp only [Φ, Pi.sub_apply, Function.comp_apply]; ring
  obtain ⟨⟨⟨t₁, x₁⟩, ⟨t₂, x₂⟩⟩, hmax_mem, hmax_on⟩ :=
    (hK_comp.prod hK_comp).exists_isMaxOn ⟨((t₀, x₀), (t₀, x₀)), ⟨ht₀x₀_K, ht₀x₀_K⟩⟩ hΦ_cont
  have hΦ_max_ge : δ₀ / 2 ≤ Φ ((t₁, x₁), (t₂, x₂)) := hΦ_t₀.trans (hmax_on ⟨ht₀x₀_K, ht₀x₀_K⟩)
  have ht₁_Icc : t₁ ∈ Icc 0 T := ⟨htmin_pos.le.trans hmax_mem.1.1.1, hmax_mem.1.1.2⟩
  have ht₂_Icc : t₂ ∈ Icc 0 T := ⟨htmin_pos.le.trans hmax_mem.2.1.1, hmax_mem.2.1.2⟩
  have hΦ_global : ∀ (t s : ℝ) (x y : E), t ∈ Ioc 0 T → s ∈ Ioc 0 T →
      Φ ((t, x), (s, y)) ≤ Φ ((t₁, x₁), (t₂, x₂)) := fun t s x y ht hs ↦ by
    by_cases hmem : ((t, x), (s, y)) ∈ K_ε ×ˢ K_ε
    · exact hmax_on hmem
    · exact (genComparison_outside_compact_lt hM_pos hθ_lt_one hk_pos
        (hv₁_bdd t ⟨ht.1.le, ht.2⟩ x) (hv₂_nn s ⟨hs.1.le, hs.2⟩ y) hγ_pos hε_pos hlam_pos
        hη_pos hα_pos hβ_pos hδ₀_pos (min_le_right _ _) (le_max_right _ _) ht hs hmem).le.trans
        hΦ_max_ge
  have hmax_vv : θ * v₁ t₁ x₁ - v₂ t₂ x₂ ≤ M * (1 + ‖x₁‖ ^ 2) ^ k := by
    have := mul_le_of_le_one_left (hv₁_bdd t₁ ht₁_Icc x₁).1 hθ_lt_one.le
    linarith only [this, (hv₁_bdd t₁ ht₁_Icc x₁).2, hv₂_nn t₂ ht₂_Icc x₂]
  have hx₁_le_Rε : ‖x₁‖ ≤ R_ε := mem_closedBall_zero_iff.mp hmax_mem.1.2
  have hM_x₁_le : M * (1 + ‖x₁‖ ^ 2) ^ k ≤ M_ε := by
    have h1 : (1 + ‖x₁‖ ^ 2) ^ k ≤ (1 + R_ε ^ 2) ^ k :=
      Real.rpow_le_rpow (by positivity)
        (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) hx₁_le_Rε 2) 1) hk_pos.le
    exact mul_le_mul_of_nonneg_left h1 hM_pos.le
  have ht₁_pos : 0 < t₁ := htmin_pos.trans_le hmax_mem.1.1.1
  have ht₂_pos : 0 < t₂ := htmin_pos.trans_le hmax_mem.2.1.1
  have hψ1_nn : 0 ≤ ψ_exp (t₁, x₁) := by dsimp only [ψ_exp]; positivity
  have hψ2_nn : 0 ≤ ψ_exp (t₂, x₂) := by dsimp only [ψ_exp]; positivity
  have hη1_nn : 0 ≤ η * (T - t₁) := mul_nonneg hη_pos.le (sub_nonneg.mpr hmax_mem.1.1.2)
  have hγ1_nn : 0 ≤ γ / t₁ := div_nonneg hγ_pos.le ht₁_pos.le
  have hγ2_nn : 0 ≤ γ / t₂ := div_nonneg hγ_pos.le ht₂_pos.le
  have hdx_nn : 0 ≤ ‖x₁ - x₂‖ ^ 2 / (2 * α) := by positivity
  have hdt_nn : 0 ≤ (t₁ - t₂) ^ 2 / (2 * β) := by positivity
  have hsum_ub_x₁ : γ / t₁ + γ / t₂ + ψ_exp (t₁, x₁) + ψ_exp (t₂, x₂) + η * (T - t₁) +
      ‖x₁ - x₂‖ ^ 2 / (2 * α) + (t₁ - t₂) ^ 2 / (2 * β) ≤ M * (1 + ‖x₁‖ ^ 2) ^ k := by
    dsimp only [Φ] at hΦ_max_ge; linarith only [hΦ_max_ge, hδ₀_pos, hmax_vv]
  have hsum_ub : γ / t₁ + γ / t₂ + ψ_exp (t₁, x₁) + ψ_exp (t₂, x₂) + η * (T - t₁) +
      ‖x₁ - x₂‖ ^ 2 / (2 * α) + (t₁ - t₂) ^ 2 / (2 * β) ≤ M_ε := hsum_ub_x₁.trans hM_x₁_le
  have hψ1_ub : ψ_exp (t₁, x₁) ≤ M * (1 + ‖x₁‖ ^ 2) ^ k := by
    linarith only [hsum_ub_x₁, hγ1_nn, hγ2_nn, hψ2_nn, hη1_nn, hdx_nn, hdt_nn]
  have hψ2_x1 : ψ_exp (t₂, x₂) ≤ M * (1 + ‖x₁‖ ^ 2) ^ k := by
    linarith only [hsum_ub_x₁, hγ1_nn, hγ2_nn, hψ1_nn, hη1_nn, hdx_nn, hdt_nn]
  have hdx_le : ‖x₁ - x₂‖ ≤ Real.sqrt (2 * M_ε * α) := by
    have h1 : ‖x₁ - x₂‖ ^ 2 / (2 * α) ≤ M_ε := by
      linarith only [hsum_ub, hγ1_nn, hγ2_nn, hψ1_nn, hψ2_nn, hη1_nn, hdt_nn]
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt (by linarith only [(div_le_iff₀ (by positivity : 0 < 2 * α)).mp h1])
  have hdx_le_one : ‖x₁ - x₂‖ ≤ 1 := by
    have h1 : 2 * M_ε * α ≤ 1 := (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans
      (by field_simp [hMε_pos.ne']; norm_num)
    exact hdx_le.trans ((Real.sqrt_le_sqrt h1).trans_eq Real.sqrt_one)
  have hψ2_ub : ψ_exp (t₂, x₂) ≤ 3 ^ k * M * (1 + ‖x₂‖ ^ 2) ^ k := by
    have hn : ‖x₁‖ ≤ 1 + ‖x₂‖ := by
      calc ‖x₁‖ = ‖(x₁ - x₂) + x₂‖ := by rw [sub_add_cancel]
        _ ≤ ‖x₁ - x₂‖ + ‖x₂‖ := norm_add_le _ _
        _ ≤ 1 + ‖x₂‖ := add_le_add_left hdx_le_one _
    have hsq : ‖x₁‖ ^ 2 ≤ (1 + ‖x₂‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
    have h1x₁_3x₂ : 1 + ‖x₁‖ ^ 2 ≤ 3 * (1 + ‖x₂‖ ^ 2) :=
      calc 1 + ‖x₁‖ ^ 2 ≤ 1 + (1 + ‖x₂‖) ^ 2 := add_le_add_right hsq 1
        _ ≤ 3 * (1 + ‖x₂‖ ^ 2) := by nlinarith only [sq_nonneg (‖x₂‖ - 1)]
    have hpow : (1 + ‖x₁‖ ^ 2) ^ k ≤ 3 ^ k * (1 + ‖x₂‖ ^ 2) ^ k := by
      rw [← Real.mul_rpow (by norm_num) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) h1x₁_3x₂ hk_pos.le
    exact hψ2_x1.trans ((mul_le_mul_of_nonneg_left hpow hM_pos.le).trans_eq (by ring))
  have hdt_le : |t₁ - t₂| ≤ Real.sqrt (2 * M_ε * β) := by
    have h1 : (t₁ - t₂) ^ 2 / (2 * β) ≤ M_ε := by
      linarith only [hsum_ub, hγ1_nn, hγ2_nn, hψ1_nn, hψ2_nn, hη1_nn, hdx_nn]
    rw [← Real.sqrt_sq (abs_nonneg _)]
    exact Real.sqrt_le_sqrt (by
      rw [sq_abs]; linarith only [(div_le_iff₀ (by positivity : 0 < 2 * β)).mp h1])
  have hdist_12_α : dist (t₁, x₁) (t₂, x₂) < δ_α := by
    have hdt_α := hdt_le.trans
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (min_le_left _ _ : β ≤ α) (by positivity)))
    rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm]
    exact (max_le hdt_α hdx_le).trans_lt hsqrt_2Mεα_lt
  have hΦ_le_diff : δ₀ / 2 ≤ θ * v₁ t₁ x₁ - v₂ t₂ x₂ := by
    dsimp only [Φ] at hΦ_max_ge
    linarith only [hΦ_max_ge, hγ1_nn, hγ2_nn, hψ1_nn, hψ2_nn, hη1_nn, hdx_nn, hdt_nn]
  have hnot_T : ∀ z : E, (T, z) ∈ K_ε → dist (t₁, x₁) (T, z) ≤ dist (t₁, x₁) (t₂, x₂) →
      dist (T, z) (t₂, x₂) ≤ dist (t₁, x₁) (t₂, x₂) → False := fun z hz hd1 hd2 ↦ by
    have hdu1 := hδu1 (t₁, x₁) hmax_mem.1 (T, z) hz
      (hd1.trans_lt (hdist_12_α.trans_le (min_le_left _ _)))
    have hdu2 := hδu2 (T, z) hz (t₂, x₂) hmax_mem.2
      (hd2.trans_lt (hdist_12_α.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
    dsimp only [Function.uncurry] at hdu1 hdu2; rw [Real.dist_eq] at hdu1 hdu2
    exact gen_comparison_not_terminal hθ_pos hθ_lt_one (hv₁_bdd T (right_mem_Icc.mpr hT) z).1
      (hterm_v z) hdu1 (hdu2.trans_le (min_le_left _ _)) hΦ_le_diff
  have ht₁_lt_T : t₁ < T := lt_of_le_of_ne hmax_mem.1.1.2 fun h ↦ hnot_T x₂
    ⟨⟨htmin_le_T, le_rfl⟩, hmax_mem.2.2⟩
    (by simp [Prod.dist_eq, h]) (by simp [Prod.dist_eq, h])
  have ht₂_lt_T : t₂ < T := lt_of_le_of_ne hmax_mem.2.1.2 fun h ↦ hnot_T x₁
    ⟨⟨htmin_le_T, le_rfl⟩, hmax_mem.1.2⟩
    (by simp [Prod.dist_eq, h]) (by simp [Prod.dist_eq, h])
  have ht₁_Ioo : t₁ ∈ Ioo 0 T := ⟨ht₁_pos, ht₁_lt_T⟩
  have ht₂_Ioo : t₂ ∈ Ioo 0 T := ⟨ht₂_pos, ht₂_lt_T⟩
  have hdx_alpha : ‖x₁ - x₂‖ ^ 2 / α < μ_x_target := by
    have hcmp := hΦ_global t₁ t₁ x₁ x₁ ⟨ht₁_pos, ht₁_lt_T.le⟩ ⟨ht₁_pos, ht₁_lt_T.le⟩
    have h2 : ‖x₁ - x₂‖ ^ 2 / (2 * α) ≤
        (v₂ t₁ x₁ - v₂ t₂ x₂) + (γ / t₁ - γ / t₂) + (ψ_exp (t₁, x₁) - ψ_exp (t₂, x₂)) := by
      dsimp only [Φ] at hcmp
      rw [sub_self, norm_zero, sq, zero_mul, zero_div, sub_self, sq, zero_mul, zero_div, sub_zero,
        sub_zero] at hcmp
      linarith only [hcmp, hdt_nn]
    have hd_u2 := hδu2 (t₁, x₁) hmax_mem.1 (t₂, x₂) hmax_mem.2
      (hdist_12_α.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have hd_inv := hδinv (t₁, x₁) hmax_mem.1 (t₂, x₂) hmax_mem.2
      (hdist_12_α.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _))))
    have hd_ψ := hδψ (t₁, x₁) hmax_mem.1 (t₂, x₂) hmax_mem.2
      (hdist_12_α.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))))
    dsimp only [Function.uncurry] at hd_u2; rw [Real.dist_eq] at hd_u2 hd_inv hd_ψ
    have h1 : v₂ t₁ x₁ - v₂ t₂ x₂ < μ_x_target / 6 :=
      (abs_lt.mp (hd_u2.trans_le (min_le_right _ _))).2
    have h2' : γ / t₁ - γ / t₂ < μ_x_target / 6 := (abs_lt.mp hd_inv).2
    have h3' : ψ_exp (t₁, x₁) - ψ_exp (t₂, x₂) < μ_x_target / 6 := (abs_lt.mp hd_ψ).2
    calc ‖x₁ - x₂‖ ^ 2 / α = 2 * (‖x₁ - x₂‖ ^ 2 / (2 * α)) := by ring
      _ ≤ 2 * ((v₂ t₁ x₁ - v₂ t₂ x₂) + (γ / t₁ - γ / t₂) +
            (ψ_exp (t₁, x₁) - ψ_exp (t₂, x₂))) := mul_le_mul_of_nonneg_left h2 zero_le_two
      _ < 2 * (μ_x_target / 6 + μ_x_target / 6 + μ_x_target / 6) := by gcongr
      _ = μ_x_target := by ring
  let φ₁ : ℝ → E → ℝ := fun t x ↦ θ⁻¹ * genComparisonBarrier γ ε lam T η α β t₂ p x₂ t x
  let φ₂ : ℝ → E → ℝ := fun s y ↦ -genComparisonBarrier γ ε lam T 0 α β t₁ p x₁ s y
  have hφ₁_cd : ContDiffAt ℝ 1 (Function.uncurry φ₁) (t₁, x₁) :=
    contDiffAt_const.mul (genComparisonBarrier_contDiffAt ht₁_pos.ne' x₂ x₁)
  have hφ₂_cd : ContDiffAt ℝ 1 (Function.uncurry φ₂) (t₂, x₂) :=
    (genComparisonBarrier_contDiffAt ht₂_pos.ne' x₁ x₂).neg
  have hφ₁_max : IsLocalMax (fun q : ℝ × E ↦ v₁ q.1 q.2 - φ₁ q.1 q.2) (t₁, x₁) := by
    filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht₁_Ioo, mem_univ x₁⟩] with q hq
    have hle := hΦ_global q.1 t₂ q.2 x₂ ⟨hq.1.1, hq.1.2.le⟩ ⟨ht₂_pos, ht₂_lt_T.le⟩
    have hid : ∀ t x, Φ ((t, x), (t₂, x₂)) =
        θ * (v₁ t x - φ₁ t x) - v₂ t₂ x₂ - γ / t₂ - ψ_exp (t₂, x₂) := fun t x ↦ by
      dsimp only [Φ, φ₁, genComparisonBarrier, ψ_exp]
      rw [mul_sub θ, ← mul_assoc θ θ⁻¹, mul_inv_cancel₀ hθ_pos.ne', one_mul]; ring
    rw [hid q.1 q.2, hid t₁ x₁] at hle
    exact (mul_le_mul_iff_right₀ hθ_pos).mp (by linarith only [hle])
  have hφ₂_min : IsLocalMin (fun q : ℝ × E ↦ v₂ q.1 q.2 - φ₂ q.1 q.2) (t₂, x₂) := by
    filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht₂_Ioo, mem_univ x₂⟩] with q hq
    have hle := hΦ_global t₁ q.1 x₁ q.2 ⟨ht₁_pos, ht₁_lt_T.le⟩ ⟨hq.1.1, hq.1.2.le⟩
    have hid : ∀ s y, Φ ((t₁, x₁), (s, y)) =
        θ * v₁ t₁ x₁ - γ / t₁ - ψ_exp (t₁, x₁) - η * (T - t₁) - (v₂ s y - φ₂ s y) :=
      fun s y ↦ by dsimp only [Φ, φ₂, genComparisonBarrier, ψ_exp]; rw [norm_sub_rev x₁ y]; ring
    rw [hid q.1 q.2, hid t₂ x₂] at hle
    linarith only [hle]
  have hdt_lt_δβ : |t₁ - t₂| < δ_β := hdt_le.trans_lt hsqrt_2Mεβ_lt
  have hdx_lt_ell : ‖x₁ - x₂‖ < μ_dx_ell := by
    have h1 := hdist_12_α.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
    rw [Prod.dist_eq, max_lt_iff] at h1
    exact (dist_eq_norm x₁ x₂) ▸ h1.2
  have hθℓ_pos : 0 < (1 - θ) * ℓ₀ := mul_pos (sub_pos.mpr hθ_lt_one) hℓ₀
  have hdx_sp_η : L_F * (‖x₁ - x₂‖ ^ 2 / α) ≤ η / 32 :=
    gen_mul_div_add_one_le hLF_nn hη_pos (by norm_num)
      (hdx_alpha.le.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hdx_sp_δ : L_F * (‖x₁ - x₂‖ ^ 2 / α) ≤ (1 - θ) * ℓ₀ / 16 :=
    gen_mul_div_add_one_le hLF_nn hθℓ_pos (by norm_num)
      (hdx_alpha.le.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hεFt_η : B_p * ε_Ft ≤ η / 32 :=
    gen_mul_div_add_one_le hBp_pos.le hη_pos (by norm_num) (min_le_left _ _)
  have hεFt_δ : B_p * ε_Ft ≤ (1 - θ) * ℓ₀ / 16 :=
    gen_mul_div_add_one_le hBp_pos.le hθℓ_pos (by norm_num) (min_le_right _ _)
  have hLℓ_η : L_ℓ * ‖x₁ - x₂‖ ≤ η / 32 :=
    gen_mul_div_add_one_le hLℓ_nn hη_pos (by norm_num) (hdx_lt_ell.le.trans (min_le_left _ _))
  have hLℓ_δ : L_ℓ * ‖x₁ - x₂‖ ≤ (1 - θ) * ℓ₀ / 8 :=
    gen_mul_div_add_one_le hLℓ_nn hθℓ_pos (by norm_num) (hdx_lt_ell.le.trans (min_le_right _ _))
  exact genComparison_sub_sup_step hσ hσδ hk_pos hk_le hM_pos hMε_pos hθ_pos hθ_lt_one
    hγ_pos hε_pos rfl hη_pos hα_pos hβ_pos hℓ₀ hLF_nn hεFt_pos.le
    ht₁_Ioo ht₂_Ioo
    (isHJBSubsolutionOn_iff.mp hv₁_sub t₁ ht₁_Ioo x₁ (mem_univ x₁) φ₁ hφ₁_cd hφ₁_max)
    (isHJBSupersolutionOn_iff.mp hv₂_sup t₂ ht₂_Ioo x₂ (mem_univ x₂) φ₂ hφ₂_cd hφ₂_min)
    (hdiss_F t₁ ht₁_Icc x₁) (hdiss_F t₂ ht₂_Icc x₂)
    (hLF_ball t₁ ht₁_Icc x₁ hmax_mem.1.2 x₂ hmax_mem.2.2)
    (hδFt t₁ ht₁_Icc t₂ ht₂_Icc x₂ hmax_mem.2.2 (hdt_lt_δβ.trans_le (min_le_left _ _)))
    (hLℓ_ball t₁ ht₁_Icc x₁ hmax_mem.1.2 x₂ hmax_mem.2.2)
    (hδℓt t₁ ht₁_Icc t₂ ht₂_Icc x₂ hmax_mem.2.2 (hdt_lt_δβ.trans_le (min_le_right _ _)))
    (hℓ_coerc t₂ ht₂_Icc x₂) hψ1_ub hψ2_ub hdx_le
    hdx_sp_η hdx_sp_δ hεFt_η hεFt_δ hLℓ_η hLℓ_δ (min_le_left _ _) (min_le_right _ _)
    ⟨f_K, hfK_nn, hfK_ball t₁ ht₁_Icc x₁ hmax_mem.1.2⟩ (hℓ_coerc t₁ ht₁_Icc x₁)

/-- **General Nonlinear Bardi–Da Lio / Crandall–Lions Comparison Principle.**
For general nonlinear dynamics $F(t, x, u)$ and running cost $\ell(t, x, u)$ with
$1 \le \sigma < \delta$ and comparison growth exponent $0 < k \le \delta / (2\sigma)$, if `u₁` and
`u₂` are bounded-below continuous viscosity sub- and supersolutions of
$-\partial_t v + H(t, x, \nabla_x v) = 0$ on $[0, T] \times E$ with
$u_1(t, x) \le M_1 (1 + \|x\|^2)^k$ and $u_1(T, \cdot) \le u_2(T, \cdot)$, then
$u_1(t, x) \le u_2(t, x)$ everywhere on $[0, T] \times E$. -/
theorem genTerminalHJB_comparison
    {F : ℝ → E → U → E} {ℓ : ℝ → E → U → ℝ}
    {T σ δ k C_F C_g ℓ₀ : ℝ} {u₁ u₂ : ℝ → E → ℝ}
    (hT : 0 ≤ T) (hσ : 1 ≤ σ) (hσδ : σ < δ) (hk_pos : 0 < k) (hk_le : k ≤ δ / (2 * σ))
    (hℓ₀ : 0 < ℓ₀)
    (hF_growth : ∀ R₀ : ℝ, ∃ f_K : ℝ, 0 ≤ f_K ∧ ∀ t ∈ Icc 0 T,
      ∀ z ∈ Metric.closedBall (0 : E) R₀, ∀ u : U,
        ‖F t z u‖ ≤ f_K * (1 + ‖z‖ ^ σ + ‖u‖ ^ σ))
    (hlip_F : ∀ R₀ : ℝ, ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc 0 T,
      ∀ z₁ ∈ Metric.closedBall (0 : E) R₀, ∀ z₂ ∈ Metric.closedBall (0 : E) R₀, ∀ u : U,
        ‖F t z₁ u - F t z₂ u‖ ≤ L * (1 + ‖u‖ ^ σ) * ‖z₁ - z₂‖)
    (hdiss_F : ∀ t ∈ Icc 0 T, ∀ z : E, ∀ u : U,
      ⟪z, F t z u⟫_ℝ ≤ C_F * (1 + ‖z‖ ^ 2) + C_g * (1 + ‖z‖) * ‖u‖ ^ σ)
    (ht_uc_F : ∀ R₀ : ℝ, ∀ ε > 0, ∃ δ' > 0, ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
      ∀ z ∈ Metric.closedBall (0 : E) R₀, |t₁ - t₂| < δ' → ∀ u : U,
        ‖F t₁ z u - F t₂ z u‖ ≤ ε * (1 + ‖u‖ ^ σ))
    (hlip_ℓ : ∀ R₀ : ℝ, ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc 0 T,
      ∀ z₁ ∈ Metric.closedBall (0 : E) R₀, ∀ z₂ ∈ Metric.closedBall (0 : E) R₀, ∀ u : U,
        |ℓ t z₁ u - ℓ t z₂ u| ≤ L * (1 + ‖u‖ ^ δ) * ‖z₁ - z₂‖)
    (ht_uc_ℓ : ∀ R₀ : ℝ, ∀ ε > 0, ∃ δ' > 0, ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
      ∀ z ∈ Metric.closedBall (0 : E) R₀, |t₁ - t₂| < δ' → ∀ u : U,
        |ℓ t₁ z u - ℓ t₂ z u| ≤ ε * (1 + ‖u‖ ^ δ))
    (hℓ_coerc : ∀ t ∈ Icc 0 T, ∀ z : E, ∀ u : U, ℓ₀ * ‖u‖ ^ δ ≤ ℓ t z u)
    (hu₁_cont : ContinuousOn (Function.uncurry u₁) (Icc 0 T ×ˢ Set.univ))
    (hu₁_sub : IsHJBSubsolutionOn (genHJBHamiltonian F ℓ) (Ioo 0 T) Set.univ u₁)
    (hu₁_lb : ∃ m₁ : ℝ, ∀ t ∈ Icc 0 T, ∀ x : E, m₁ ≤ u₁ t x)
    (hu₁_ub : ∃ M₁ : ℝ, ∀ t ∈ Icc 0 T, ∀ x : E, u₁ t x ≤ M₁ * (1 + ‖x‖ ^ 2) ^ k)
    (hu₂_cont : ContinuousOn (Function.uncurry u₂) (Icc 0 T ×ˢ Set.univ))
    (hu₂_sup : IsHJBSupersolutionOn (genHJBHamiltonian F ℓ) (Ioo 0 T) Set.univ u₂)
    (hu₂_lb : ∃ m₂ : ℝ, ∀ t ∈ Icc 0 T, ∀ x : E, m₂ ≤ u₂ t x)
    (hterm : ∀ x : E, u₁ T x ≤ u₂ T x) :
    ∀ t ∈ Icc 0 T, ∀ x : E, u₁ t x ≤ u₂ t x := by
  by_cases hT0 : T = 0
  · subst hT0; intro t ht x; rw [le_antisymm ht.2 ht.1]; exact hterm x
  have hT_pos : 0 < T := lt_of_le_of_ne hT (Ne.symm hT0)
  obtain ⟨m₁, hm₁⟩ := hu₁_lb; obtain ⟨M₁, hM₁⟩ := hu₁_ub; obtain ⟨m₂, hm₂⟩ := hu₂_lb
  let mShift : ℝ := max (max (-m₁) (-m₂)) 0 + 1
  have hmShift_pos : 0 < mShift := by dsimp only [mShift]; positivity
  let M : ℝ := max M₁ 0 + mShift
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  let v₁ : ℝ → E → ℝ := fun t x ↦ u₁ t x + mShift
  let v₂ : ℝ → E → ℝ := fun t x ↦ u₂ t x + mShift
  have hv₁_bdd : ∀ t ∈ Icc 0 T, ∀ x : E, 0 ≤ v₁ t x ∧ v₁ t x ≤ M * (1 + ‖x‖ ^ 2) ^ k :=
    fun t ht x ↦ by
      have hlo : 0 ≤ u₁ t x + mShift := by
        have := hm₁ t ht x
        have : -m₁ ≤ max (max (-m₁) (-m₂)) 0 := (le_max_left _ _).trans (le_max_left _ _)
        linarith
      have hhi : u₁ t x + mShift ≤ M * (1 + ‖x‖ ^ 2) ^ k := by
        have hpos_k : 0 ≤ (1 + ‖x‖ ^ 2) ^ k := Real.rpow_nonneg (by positivity) k
        have h1 : u₁ t x ≤ max M₁ 0 * (1 + ‖x‖ ^ 2) ^ k :=
          (hM₁ t ht x).trans (mul_le_mul_of_nonneg_right (le_max_left M₁ 0) hpos_k)
        have hge1 : 1 ≤ (1 + ‖x‖ ^ 2) ^ k :=
          Real.one_le_rpow (by linarith [sq_nonneg ‖x‖]) hk_pos.le
        have h2 : mShift ≤ mShift * (1 + ‖x‖ ^ 2) ^ k :=
          le_mul_of_one_le_right hmShift_pos.le hge1
        dsimp only [M]; linarith
      exact ⟨hlo, hhi⟩
  have hv₂_nn : ∀ t ∈ Icc 0 T, ∀ x : E, 0 ≤ v₂ t x := fun t ht x ↦ by
    have := hm₂ t ht x
    have : -m₂ ≤ max (max (-m₁) (-m₂)) 0 := (le_max_right _ _).trans (le_max_left _ _)
    dsimp only [v₂]; linarith
  have hv₁_cont : ContinuousOn (Function.uncurry v₁) (Icc 0 T ×ˢ Set.univ) :=
    hu₁_cont.add continuousOn_const
  have hv₂_cont : ContinuousOn (Function.uncurry v₂) (Icc 0 T ×ˢ Set.univ) :=
    hu₂_cont.add continuousOn_const
  by_contra! hnot
  obtain ⟨t_bad, ht_bad, x₀, hlt_bad⟩ := hnot
  have hv_lt_bad : v₂ t_bad x₀ < v₁ t_bad x₀ := by dsimp only [v₁, v₂]; linarith
  have hterm_v : ∀ x : E, v₁ T x ≤ v₂ T x := fun x ↦ by dsimp only [v₁, v₂]; linarith [hterm x]
  have ht_bad_lt_T : t_bad < T := lt_of_le_of_ne ht_bad.2 fun hteq ↦ by
    rw [hteq] at hv_lt_bad; linarith [hterm_v x₀]
  obtain ⟨t₀, ht₀, hv_lt₀⟩ : ∃ t₀ ∈ Ioo 0 T, v₂ t₀ x₀ < v₁ t₀ x₀ := by
    rcases lt_or_eq_of_le ht_bad.1 with hpos | rfl
    · exact ⟨t_bad, ⟨hpos, ht_bad_lt_T⟩, hv_lt_bad⟩
    · have hpath : ContinuousOn (fun s : ℝ ↦ (s, x₀)) (Icc 0 T) :=
        (continuous_id.prodMk continuous_const).continuousOn
      have hc_diff : ContinuousOn (fun s : ℝ ↦ v₁ s x₀ - v₂ s x₀) (Icc 0 T) :=
        (hv₁_cont.comp hpath fun s hs ↦ ⟨hs, mem_univ x₀⟩).sub
          (hv₂_cont.comp hpath fun s hs ↦ ⟨hs, mem_univ x₀⟩)
      obtain ⟨δ_t, hδt_pos, hδt⟩ := Metric.mem_nhdsWithin_iff.mp
        ((hc_diff 0 ⟨le_rfl, hT⟩).eventually (lt_mem_nhds (sub_pos.mpr hv_lt_bad)))
      let t₀ := min (T / 2) (δ_t / 2)
      have ht₀_pos : 0 < t₀ := lt_min (half_pos hT_pos) (half_pos hδt_pos)
      have hpos : 0 < v₁ t₀ x₀ - v₂ t₀ x₀ := hδt ⟨by
          rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos ht₀_pos]
          exact (min_le_right _ _).trans_lt (half_lt_self hδt_pos),
        ht₀_pos.le, (min_le_left _ _).trans (half_lt_self hT_pos).le⟩
      exact ⟨t₀, ⟨ht₀_pos, (min_le_left _ _).trans_lt (half_lt_self hT_pos)⟩, by linarith⟩
  exact genTerminalHJB_comparison_core hT_pos hσ hσδ hk_pos hk_le hM_pos hℓ₀ ht₀ hF_growth hlip_F
    hdiss_F ht_uc_F hlip_ℓ ht_uc_ℓ hℓ_coerc hv₁_cont (hu₁_sub.add_const mShift) hv₁_bdd
    hv₂_cont (hu₂_sup.add_const mShift) hv₂_nn hterm_v hv_lt₀

/-- **General Nonlinear Viscosity Uniqueness.**
Any two bounded-below, $(1 + \|x\|^2)^k$-growth continuous terminal-value viscosity solutions
`v₁, v₂` of $-\partial_t v + H(t, x, \nabla_x v) = 0$ with $v_1(T, \cdot) = c_T = v_2(T, \cdot)$
and $0 < k \le \delta / (2\sigma)$ agree everywhere on $[0, T] \times E$. -/
theorem genTerminalHJB_uniqueness
    {F : ℝ → E → U → E} {ℓ : ℝ → E → U → ℝ} {c_T : E → ℝ}
    {T σ δ k C_F C_g ℓ₀ : ℝ} {v₁ v₂ : ℝ → E → ℝ}
    (hT : 0 ≤ T) (hσ : 1 ≤ σ) (hσδ : σ < δ) (hk_pos : 0 < k) (hk_le : k ≤ δ / (2 * σ))
    (hℓ₀ : 0 < ℓ₀)
    (hF_growth : ∀ R₀ : ℝ, ∃ f_K : ℝ, 0 ≤ f_K ∧ ∀ t ∈ Icc 0 T,
      ∀ z ∈ Metric.closedBall (0 : E) R₀, ∀ u : U,
        ‖F t z u‖ ≤ f_K * (1 + ‖z‖ ^ σ + ‖u‖ ^ σ))
    (hlip_F : ∀ R₀ : ℝ, ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc 0 T,
      ∀ z₁ ∈ Metric.closedBall (0 : E) R₀, ∀ z₂ ∈ Metric.closedBall (0 : E) R₀, ∀ u : U,
        ‖F t z₁ u - F t z₂ u‖ ≤ L * (1 + ‖u‖ ^ σ) * ‖z₁ - z₂‖)
    (hdiss_F : ∀ t ∈ Icc 0 T, ∀ z : E, ∀ u : U,
      ⟪z, F t z u⟫_ℝ ≤ C_F * (1 + ‖z‖ ^ 2) + C_g * (1 + ‖z‖) * ‖u‖ ^ σ)
    (ht_uc_F : ∀ R₀ : ℝ, ∀ ε > 0, ∃ δ' > 0, ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
      ∀ z ∈ Metric.closedBall (0 : E) R₀, |t₁ - t₂| < δ' → ∀ u : U,
        ‖F t₁ z u - F t₂ z u‖ ≤ ε * (1 + ‖u‖ ^ σ))
    (hlip_ℓ : ∀ R₀ : ℝ, ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc 0 T,
      ∀ z₁ ∈ Metric.closedBall (0 : E) R₀, ∀ z₂ ∈ Metric.closedBall (0 : E) R₀, ∀ u : U,
        |ℓ t z₁ u - ℓ t z₂ u| ≤ L * (1 + ‖u‖ ^ δ) * ‖z₁ - z₂‖)
    (ht_uc_ℓ : ∀ R₀ : ℝ, ∀ ε > 0, ∃ δ' > 0, ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
      ∀ z ∈ Metric.closedBall (0 : E) R₀, |t₁ - t₂| < δ' → ∀ u : U,
        |ℓ t₁ z u - ℓ t₂ z u| ≤ ε * (1 + ‖u‖ ^ δ))
    (hℓ_coerc : ∀ t ∈ Icc 0 T, ∀ z : E, ∀ u : U, ℓ₀ * ‖u‖ ^ δ ≤ ℓ t z u)
    (hv₁ : IsGenTerminalHJBViscositySolution F ℓ c_T T v₁)
    (hv₁_lb : ∃ m₁ : ℝ, ∀ t ∈ Icc 0 T, ∀ x : E, m₁ ≤ v₁ t x)
    (hv₁_ub : ∃ M₁ : ℝ, ∀ t ∈ Icc 0 T, ∀ x : E, v₁ t x ≤ M₁ * (1 + ‖x‖ ^ 2) ^ k)
    (hv₂ : IsGenTerminalHJBViscositySolution F ℓ c_T T v₂)
    (hv₂_lb : ∃ m₂ : ℝ, ∀ t ∈ Icc 0 T, ∀ x : E, m₂ ≤ v₂ t x)
    (hv₂_ub : ∃ M₂ : ℝ, ∀ t ∈ Icc 0 T, ∀ x : E, v₂ t x ≤ M₂ * (1 + ‖x‖ ^ 2) ^ k) :
    ∀ t ∈ Icc 0 T, ∀ x : E, v₁ t x = v₂ t x := by
  have hv₁' := isGenTerminalHJBViscositySolution_iff.mp hv₁
  have hv₂' := isGenTerminalHJBViscositySolution_iff.mp hv₂
  exact fun t ht x ↦ le_antisymm
    (genTerminalHJB_comparison hT hσ hσδ hk_pos hk_le hℓ₀ hF_growth hlip_F hdiss_F ht_uc_F
      hlip_ℓ ht_uc_ℓ hℓ_coerc hv₁'.1 hv₁'.2.2.1 hv₁_lb hv₁_ub hv₂'.1 hv₂'.2.2.2 hv₂_lb
      (fun z ↦ by rw [hv₁'.2.1 z, hv₂'.2.1 z]) t ht x)
    (genTerminalHJB_comparison hT hσ hσδ hk_pos hk_le hℓ₀ hF_growth hlip_F hdiss_F ht_uc_F
      hlip_ℓ ht_uc_ℓ hℓ_coerc hv₂'.1 hv₂'.2.2.1 hv₂_lb hv₂_ub hv₁'.1 hv₁'.2.2.2 hv₁_lb
      (fun z ↦ by rw [hv₂'.2.1 z, hv₁'.2.1 z]) t ht x)

omit [ProperSpace E] in
/-- Polynomial-growth bound $0 \le v^*(t, x) \le M_v (1 + \|x\|^2)^k$ on $[0, T] \times E$
under $(1 + \|x\|^2)^k$-growth zero-control running and terminal costs. -/
theorem genOptimalValueFun_rpow_growth_on_Icc
    {F : ℝ → E → U → E} {ℓ : ℝ → E → U → ℝ} {c_T : E → ℝ}
    {T σ δ k C_F C_g ℓ₀ M_ℓ M_cT : ℝ}
    (hσ : 1 ≤ σ) (hσδ : σ < δ) (hk_pos : 0 < k) (hℓ₀ : 0 < ℓ₀)
    (hF_cont : Continuous (fun q : ℝ × E × U ↦ F q.1 q.2.1 q.2.2))
    (hℓ_cont : Continuous (fun q : ℝ × E × U ↦ ℓ q.1 q.2.1 q.2.2))
    (hF_growth : ∀ R₀ : ℝ, ∃ f_K : ℝ, 0 ≤ f_K ∧ ∀ t ∈ Icc 0 T,
      ∀ z ∈ Metric.closedBall (0 : E) R₀, ∀ u : U,
        ‖F t z u‖ ≤ f_K * (1 + ‖z‖ ^ σ + ‖u‖ ^ σ))
    (hlip_F : ∀ R₀ : ℝ, ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc 0 T,
      ∀ z₁ ∈ Metric.closedBall (0 : E) R₀, ∀ z₂ ∈ Metric.closedBall (0 : E) R₀, ∀ u : U,
        ‖F t z₁ u - F t z₂ u‖ ≤ L * (1 + ‖u‖ ^ σ) * ‖z₁ - z₂‖)
    (hdiss_F : ∀ t ∈ Icc 0 T, ∀ z : E, ∀ u : U,
      ⟪z, F t z u⟫_ℝ ≤ C_F * (1 + ‖z‖ ^ 2) + C_g * (1 + ‖z‖) * ‖u‖ ^ σ)
    (hℓ_coerc : ∀ t ∈ Icc 0 T, ∀ z : E, ∀ u : U, ℓ₀ * ‖u‖ ^ δ ≤ ℓ t z u)
    (hcT_nn : ∀ z : E, 0 ≤ c_T z)
    (hℓ0_growth : ∀ t ∈ Icc 0 T, ∀ z : E, ℓ t z 0 ≤ M_ℓ * (1 + ‖z‖ ^ 2) ^ k)
    (hcT_growth : ∀ z : E, c_T z ≤ M_cT * (1 + ‖z‖ ^ 2) ^ k) :
    ∃ M_v : ℝ, 0 ≤ M_v ∧ ∀ t ∈ Icc 0 T, ∀ x : E,
      0 ≤ genOptimalValueFun F ℓ δ c_T T t x ∧
        genOptimalValueFun F ℓ δ c_T T t x ≤ M_v * (1 + ‖x‖ ^ 2) ^ k := by
  let Cf' : ℝ := max C_F 0
  let Cg' : ℝ := max C_g 0
  let Mℓ' : ℝ := max M_ℓ 0
  let McT' : ℝ := max M_cT 0
  let E_T : ℝ := (Real.exp (2 * Cf' * max T 0)) ^ k
  let M_v : ℝ := (max T 0 * Mℓ' + McT') * E_T
  refine ⟨M_v, by dsimp only [M_v, E_T, Mℓ', McT']; positivity, fun t ht x ↦ ?_⟩
  have hT_nn : 0 ≤ T := ht.1.trans ht.2
  have hmaxT : max T 0 = T := max_eq_left hT_nn
  obtain ⟨y₀, hy₀⟩ := exists_genAdmissibleControlTrajOn_univ_of_dissipative ht.2 x hσ hσδ hF_cont
    (fun R₀ ↦ let ⟨fK, hfK, hF⟩ := hF_growth R₀
      ⟨fK, hfK, fun s hs ↦ hF s ⟨ht.1.trans hs.1, hs.2⟩⟩)
    (fun R₀ ↦ let ⟨L, hL, hF⟩ := hlip_F R₀
      ⟨L, hL, fun s hs ↦ hF s ⟨ht.1.trans hs.1, hs.2⟩⟩)
    (fun s hs ↦ hdiss_F s ⟨ht.1.trans hs.1, hs.2⟩)
    (memLp_const (0 : U)) fun y hy_cont ↦
      (hℓ_cont.comp_continuousOn
        (continuousOn_id.prodMk (hy_cont.prodMk continuousOn_const))).integrableOn_Icc
  have hℓ_nn : ∀ s ∈ Icc t T, ∀ z : E, ∀ u : U, 0 ≤ ℓ s z u := fun s hs z u ↦
    (mul_nonneg hℓ₀.le (Real.rpow_nonneg (norm_nonneg u) δ)).trans
      (hℓ_coerc s ⟨ht.1.trans hs.1, hs.2⟩ z u)
  have hbdd : BddBelow (genAdmissibleCostSet F ℓ δ c_T t T x) :=
    bddBelow_genAdmissibleCostSet x hℓ_nn ⟨0, by rintro _ ⟨z, rfl⟩; exact hcT_nn z⟩
  refine ⟨genOptimalValueFun_nonneg ⟨_, genBolzaStageCost_mem_genAdmissibleCostSet hy₀⟩
    hℓ_nn hcT_nn, ?_⟩
  have henergy := hy₀.one_add_norm_sq_le_of_dissipative hσ hσδ (le_max_right C_F 0)
    (le_max_right C_g 0) fun s hs ↦
      (hdiss_F s ⟨ht.1.trans hs.1, hs.2⟩ (y₀ s) 0).trans (by
        have h1 : C_F * (1 + ‖y₀ s‖ ^ 2) ≤ Cf' * (1 + ‖y₀ s‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        have h2 : C_g * (1 + ‖y₀ s‖) * ‖(0 : U)‖ ^ σ = 0 := by
          simp [Real.zero_rpow (show σ ≠ 0 by linarith)]
        have h3 : Cg' * (1 + ‖y₀ s‖) * ‖(0 : U)‖ ^ σ = 0 := by
          simp [Real.zero_rpow (show σ ≠ 0 by linarith)]
        linarith)
  have hy₀_k : ∀ s ∈ Icc t T, (1 + ‖y₀ s‖ ^ 2) ^ k ≤ (1 + ‖x‖ ^ 2) ^ k * E_T := fun s hs ↦ by
    have h1 := henergy s hs
    have hint : (∫ _ in t..s, (2 * Cf' + 4 * Cg' * ‖(0 : U)‖ ^ σ)) =
        (s - t) * (2 * Cf') := by
      simp [Real.zero_rpow (show σ ≠ 0 by linarith)]; ring
    rw [hint] at h1
    have hexp_le : Real.exp ((s - t) * (2 * Cf')) ≤ Real.exp (2 * Cf' * max T 0) :=
      Real.exp_le_exp.mpr (by
        rw [hmaxT]
        nlinarith only [ht.1, hs.1, hs.2, show 0 ≤ Cf' from le_max_right C_F 0])
    have h2 : 1 + ‖y₀ s‖ ^ 2 ≤ (1 + ‖x‖ ^ 2) * Real.exp (2 * Cf' * max T 0) :=
      h1.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
    calc (1 + ‖y₀ s‖ ^ 2) ^ k
      _ ≤ ((1 + ‖x‖ ^ 2) * Real.exp (2 * Cf' * max T 0)) ^ k :=
          Real.rpow_le_rpow (by positivity) h2 hk_pos.le
      _ = (1 + ‖x‖ ^ 2) ^ k * E_T :=
          Real.mul_rpow (by positivity) (Real.exp_nonneg _)
  have hv_le := genLocalBellmanValue_le_of_admissible hbdd hy₀
  rw [← genOptimalValueFun_def, genBolzaStageCost_apply] at hv_le
  have hc_int : (∫ s in t..T, ℓ s (y₀ s) 0) ≤ T * (Mℓ' * ((1 + ‖x‖ ^ 2) ^ k * E_T)) := by
    have hle := intervalIntegral.integral_mono_on ht.2 hy₀.intervalIntegrable_cost
      intervalIntegrable_const
      (g := fun _ ↦ Mℓ' * ((1 + ‖x‖ ^ 2) ^ k * E_T)) fun s hs ↦
        (hℓ0_growth s ⟨ht.1.trans hs.1, hs.2⟩ (y₀ s)).trans
          ((mul_le_mul_of_nonneg_right (le_max_left M_ℓ 0)
            (Real.rpow_nonneg (by positivity) k)).trans
            (mul_le_mul_of_nonneg_left (hy₀_k s hs) (le_max_right M_ℓ 0)))
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right (by linarith [ht.1])
      (mul_nonneg (le_max_right M_ℓ 0) (mul_nonneg (Real.rpow_nonneg (by positivity) k)
        (Real.rpow_nonneg (Real.exp_nonneg _) k))))
  have hcT_le : c_T (y₀ T) ≤ McT' * ((1 + ‖x‖ ^ 2) ^ k * E_T) :=
    (hcT_growth (y₀ T)).trans
      ((mul_le_mul_of_nonneg_right (le_max_left M_cT 0) (Real.rpow_nonneg (by positivity) k)).trans
        (mul_le_mul_of_nonneg_left (hy₀_k T (right_mem_Icc.mpr ht.2)) (le_max_right M_cT 0)))
  have hMv_eq : T * (Mℓ' * ((1 + ‖x‖ ^ 2) ^ k * E_T)) + McT' * ((1 + ‖x‖ ^ 2) ^ k * E_T) =
      M_v * (1 + ‖x‖ ^ 2) ^ k := by
    dsimp only [M_v]; rw [hmaxT]; ring
  linarith

/-- **Full Existence-and-Uniqueness Characterization of `genOptimalValueFun` (Theorem 2,
`main.tex:407–417`).**
For general nonlinear `(F, ℓ)` with $1 \le \sigma < \delta$ and $0 < k \le \delta / (2\sigma)$,
any bounded-below $(1 + \|x\|^2)^k$-growth `IsGenTerminalHJBViscositySolution` coincides with
`genOptimalValueFun` on $[0, T] \times E$. -/
theorem eq_genOptimalValueFun_of_isGenTerminalHJBViscositySolution
    {F : ℝ → E → U → E} {ℓ : ℝ → E → U → ℝ} {c_T : E → ℝ}
    {T σ δ k C_F C_g ℓ₀ : ℝ} {v : ℝ → E → ℝ}
    (hT : 0 ≤ T) (hσ : 1 ≤ σ) (hσδ : σ < δ) (hk_pos : 0 < k) (hk_le : k ≤ δ / (2 * σ))
    (hℓ₀ : 0 < ℓ₀)
    (hF_cont : Continuous (fun q : ℝ × E × U ↦ F q.1 q.2.1 q.2.2))
    (hℓ_cont : Continuous (fun q : ℝ × E × U ↦ ℓ q.1 q.2.1 q.2.2))
    (hF_growth : ∀ R₀ : ℝ, ∃ f_K : ℝ, 0 ≤ f_K ∧ ∀ t ∈ Icc 0 T,
      ∀ z ∈ Metric.closedBall (0 : E) R₀, ∀ u : U,
        ‖F t z u‖ ≤ f_K * (1 + ‖z‖ ^ σ + ‖u‖ ^ σ))
    (hlip_F : ∀ R₀ : ℝ, ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc 0 T,
      ∀ z₁ ∈ Metric.closedBall (0 : E) R₀, ∀ z₂ ∈ Metric.closedBall (0 : E) R₀, ∀ u : U,
        ‖F t z₁ u - F t z₂ u‖ ≤ L * (1 + ‖u‖ ^ σ) * ‖z₁ - z₂‖)
    (hdiss_F : ∀ t ∈ Icc 0 T, ∀ z : E, ∀ u : U,
      ⟪z, F t z u⟫_ℝ ≤ C_F * (1 + ‖z‖ ^ 2) + C_g * (1 + ‖z‖) * ‖u‖ ^ σ)
    (ht_uc_F : ∀ R₀ : ℝ, ∀ ε > 0, ∃ δ' > 0, ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
      ∀ z ∈ Metric.closedBall (0 : E) R₀, |t₁ - t₂| < δ' → ∀ u : U,
        ‖F t₁ z u - F t₂ z u‖ ≤ ε * (1 + ‖u‖ ^ σ))
    (hlip_ℓ : ∀ R₀ : ℝ, ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc 0 T,
      ∀ z₁ ∈ Metric.closedBall (0 : E) R₀, ∀ z₂ ∈ Metric.closedBall (0 : E) R₀, ∀ u : U,
        |ℓ t z₁ u - ℓ t z₂ u| ≤ L * (1 + ‖u‖ ^ δ) * ‖z₁ - z₂‖)
    (ht_uc_ℓ : ∀ R₀ : ℝ, ∀ ε > 0, ∃ δ' > 0, ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
      ∀ z ∈ Metric.closedBall (0 : E) R₀, |t₁ - t₂| < δ' → ∀ u : U,
        |ℓ t₁ z u - ℓ t₂ z u| ≤ ε * (1 + ‖u‖ ^ δ))
    (hℓ_coerc : ∀ t ∈ Icc 0 T, ∀ z : E, ∀ u : U, ℓ₀ * ‖u‖ ^ δ ≤ ℓ t z u)
    (hlip_cT : ∀ R₀ : ℝ, ∃ L : ℝ, 0 ≤ L ∧
      ∀ z₁ ∈ Metric.closedBall (0 : E) R₀, ∀ z₂ ∈ Metric.closedBall (0 : E) R₀,
        |c_T z₁ - c_T z₂| ≤ L * ‖z₁ - z₂‖)
    (hcT_nn : ∀ z : E, 0 ≤ c_T z)
    (hℓ0_growth : ∃ M_ℓ : ℝ, ∀ t ∈ Icc 0 T, ∀ z : E, ℓ t z 0 ≤ M_ℓ * (1 + ‖z‖ ^ 2) ^ k)
    (hcT_growth : ∃ M_cT : ℝ, ∀ z : E, c_T z ≤ M_cT * (1 + ‖z‖ ^ 2) ^ k)
    (hv : IsGenTerminalHJBViscositySolution F ℓ c_T T v)
    (hv_lb : ∃ m_v : ℝ, ∀ t ∈ Icc 0 T, ∀ x : E, m_v ≤ v t x)
    (hv_ub : ∃ M_v : ℝ, ∀ t ∈ Icc 0 T, ∀ x : E, v t x ≤ M_v * (1 + ‖x‖ ^ 2) ^ k) :
    ∀ t ∈ Icc 0 T, ∀ x : E, v t x = genOptimalValueFun F ℓ δ c_T T t x := by
  have hvStar_sol := isGenTerminalHJBViscositySolution_genOptimalValueFun hσ hσδ hℓ₀ hF_cont
    hℓ_cont hF_growth hlip_F hdiss_F ht_uc_F hlip_ℓ ht_uc_ℓ hℓ_coerc hlip_cT hcT_nn
  obtain ⟨M_ℓ, hℓ0_growth'⟩ := hℓ0_growth
  obtain ⟨M_cT, hcT_growth'⟩ := hcT_growth
  obtain ⟨M_s, _, hM_s⟩ := genOptimalValueFun_rpow_growth_on_Icc hσ hσδ hk_pos hℓ₀ hF_cont hℓ_cont
    hF_growth hlip_F hdiss_F hℓ_coerc hcT_nn hℓ0_growth' hcT_growth'
  exact genTerminalHJB_uniqueness hT hσ hσδ hk_pos hk_le hℓ₀ hF_growth hlip_F hdiss_F ht_uc_F
    hlip_ℓ ht_uc_ℓ hℓ_coerc hv hv_lb hv_ub hvStar_sol ⟨0, fun t ht x ↦ (hM_s t ht x).1⟩
    ⟨M_s, fun t ht x ↦ (hM_s t ht x).2⟩

/-- **Non-quadratic genuinely nonlinear non-vacuity witness** on `EuclideanSpace ℝ (Fin 2)` with
$T = 1$, $\sigma = 2$, $\delta = 4$, $k = 1$, $F(t, x, u) = -x + \|u\| u$,
$\ell(t, x, u) = \|x\|^2 + \|u\|^4$, and $c_T(x) = 2 \|x\|^2$: `genOptimalValueFun` is the unique
bounded-below, quadratic-growth continuous terminal-value viscosity solution. -/
theorem exists_nonquadratic_genTerminalHJBViscositySolution_euclidean_fin_two :
    let E2 := EuclideanSpace ℝ (Fin 2)
    let F : ℝ → E2 → E2 → E2 := fun _ x u ↦ -x + ‖u‖ • u
    let ℓ : ℝ → E2 → E2 → ℝ := fun _ x u ↦ ‖x‖ ^ 2 + ‖u‖ ^ 4
    let c_T : E2 → ℝ := fun x ↦ 2 * ‖x‖ ^ 2
    let vStar := genOptimalValueFun F ℓ 4 c_T 1
    IsGenTerminalHJBViscositySolution F ℓ c_T 1 vStar ∧
      (∃ M_v : ℝ, 0 ≤ M_v ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : E2, 0 ≤ vStar t x ∧ vStar t x ≤ M_v * (1 + ‖x‖ ^ 2) ^ (1 : ℝ)) ∧
      (∀ v : ℝ → E2 → ℝ, IsGenTerminalHJBViscositySolution F ℓ c_T 1 v →
        (∃ m_v : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : E2, m_v ≤ v t x) →
        (∃ M_v : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : E2, v t x ≤ M_v * (1 + ‖x‖ ^ 2) ^ (1 : ℝ)) →
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : E2, v t x = vStar t x) := by
  intro E2 F ℓ c_T vStar
  have hσ : (1 : ℝ) ≤ 2 := by norm_num
  have hσδ : (2 : ℝ) < 4 := by norm_num
  have hk_pos : (0 : ℝ) < 1 := zero_lt_one
  have hk_le : (1 : ℝ) ≤ 4 / (2 * 2) := by norm_num
  have hF_cont : Continuous (fun q : ℝ × E2 × E2 ↦ F q.1 q.2.1 q.2.2) :=
    (continuous_fst.comp continuous_snd).neg.add
      ((continuous_snd.comp continuous_snd).norm.smul (continuous_snd.comp continuous_snd))
  have hℓ_cont : Continuous (fun q : ℝ × E2 × E2 ↦ ℓ q.1 q.2.1 q.2.2) :=
    ((continuous_fst.comp continuous_snd).norm.pow 2).add
      ((continuous_snd.comp continuous_snd).norm.pow 4)
  have hF_growth : ∀ R₀ : ℝ, ∃ f_K : ℝ, 0 ≤ f_K ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ z ∈ Metric.closedBall (0 : E2) R₀, ∀ u : E2,
        ‖F t z u‖ ≤ f_K * (1 + ‖z‖ ^ (2 : ℝ) + ‖u‖ ^ (2 : ℝ)) := fun _ ↦
    ⟨1, zero_le_one, fun _ _ z _ u ↦ by
      have htri : ‖-z + ‖u‖ • u‖ ≤ ‖z‖ + ‖u‖ ^ 2 :=
        (norm_add_le _ _).trans_eq (by
          rw [norm_neg, norm_smul, Real.norm_of_nonneg (norm_nonneg u), sq])
      simp only [one_mul, Real.rpow_two]; nlinarith [sq_nonneg (‖z‖ - 1 / 2)]⟩
  have hlip_F : ∀ R₀ : ℝ, ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ z₁ ∈ Metric.closedBall (0 : E2) R₀, ∀ z₂ ∈ Metric.closedBall (0 : E2) R₀, ∀ u : E2,
        ‖F t z₁ u - F t z₂ u‖ ≤ L * (1 + ‖u‖ ^ (2 : ℝ)) * ‖z₁ - z₂‖ := fun _ ↦
    ⟨1, zero_le_one, fun _ _ z₁ _ z₂ _ u ↦ by
      dsimp only [F]
      rw [show (-z₁ + ‖u‖ • u) - (-z₂ + ‖u‖ • u) = -(z₁ - z₂) by abel, norm_neg, one_mul]
      exact le_mul_of_one_le_left (norm_nonneg _)
        (by linarith [Real.rpow_nonneg (norm_nonneg u) (2 : ℝ)])⟩
  have hdiss_F : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : E2, ∀ u : E2,
      ⟪z, F t z u⟫_ℝ ≤ (0 : ℝ) * (1 + ‖z‖ ^ 2) + (1 : ℝ) * (1 + ‖z‖) * ‖u‖ ^ (2 : ℝ) :=
    fun _ _ z u ↦ by
      dsimp only [F]
      rw [inner_add_right, inner_neg_right, real_inner_self_eq_norm_sq, zero_mul, zero_add, one_mul]
      have h1 : ⟪z, ‖u‖ • u⟫_ℝ ≤ ‖z‖ * ‖u‖ ^ (2 : ℝ) :=
        (real_inner_le_norm _ _).trans_eq (by
          rw [norm_smul, Real.norm_of_nonneg (norm_nonneg u), ← sq, Real.rpow_two])
      have h2 : ‖z‖ * ‖u‖ ^ (2 : ℝ) ≤ (1 + ‖z‖) * ‖u‖ ^ (2 : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg u) _)
      linarith [sq_nonneg ‖z‖]
  have ht_uc_F : ∀ R₀ : ℝ, ∀ ε > 0, ∃ δ' > 0, ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1,
      ∀ z ∈ Metric.closedBall (0 : E2) R₀, |t₁ - t₂| < δ' → ∀ u : E2,
        ‖F t₁ z u - F t₂ z u‖ ≤ ε * (1 + ‖u‖ ^ (2 : ℝ)) := fun _ _ _ ↦
    ⟨1, zero_lt_one, fun _ _ _ _ _ _ _ u ↦ by dsimp only [F]; rw [sub_self, norm_zero]; positivity⟩
  have hnorm_sq_lip : ∀ R₀ : ℝ, ∀ z₁ ∈ Metric.closedBall (0 : E2) R₀,
      ∀ z₂ ∈ Metric.closedBall (0 : E2) R₀,
        |‖z₁‖ ^ 2 - ‖z₂‖ ^ 2| ≤ (2 * max R₀ 0) * ‖z₁ - z₂‖ := fun R₀ z₁ hz₁ z₂ hz₂ ↦ by
    have hz1 : ‖z₁‖ ≤ max R₀ 0 := (mem_closedBall_zero_iff.mp hz₁).trans (le_max_left R₀ 0)
    have hz2 : ‖z₂‖ ≤ max R₀ 0 := (mem_closedBall_zero_iff.mp hz₂).trans (le_max_left R₀ 0)
    have hsum : ‖z₁‖ + ‖z₂‖ ≤ 2 * max R₀ 0 := by linarith
    rw [show ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 = (‖z₁‖ - ‖z₂‖) * (‖z₁‖ + ‖z₂‖) by ring,
      abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact (mul_le_mul (abs_norm_sub_norm_le z₁ z₂) hsum (by positivity)
      (by positivity)).trans_eq (by ring)
  have hlip_ℓ : ∀ R₀ : ℝ, ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ z₁ ∈ Metric.closedBall (0 : E2) R₀, ∀ z₂ ∈ Metric.closedBall (0 : E2) R₀, ∀ u : E2,
        |ℓ t z₁ u - ℓ t z₂ u| ≤ L * (1 + ‖u‖ ^ (4 : ℝ)) * ‖z₁ - z₂‖ := fun R₀ ↦
    ⟨2 * max R₀ 0, by positivity, fun _ _ z₁ hz₁ z₂ hz₂ u ↦ by
      dsimp only [ℓ]
      rw [show (‖z₁‖ ^ 2 + ‖u‖ ^ 4) - (‖z₂‖ ^ 2 + ‖u‖ ^ 4) = ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 by ring]
      exact (hnorm_sq_lip R₀ z₁ hz₁ z₂ hz₂).trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (by positivity)
          (by linarith [Real.rpow_nonneg (norm_nonneg u) (4 : ℝ)])) (norm_nonneg _))⟩
  have ht_uc_ℓ : ∀ R₀ : ℝ, ∀ ε > 0, ∃ δ' > 0, ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1,
      ∀ z ∈ Metric.closedBall (0 : E2) R₀, |t₁ - t₂| < δ' → ∀ u : E2,
        |ℓ t₁ z u - ℓ t₂ z u| ≤ ε * (1 + ‖u‖ ^ (4 : ℝ)) := fun _ _ _ ↦
    ⟨1, zero_lt_one, fun _ _ _ _ _ _ _ u ↦ by dsimp only [ℓ]; rw [sub_self, abs_zero]; positivity⟩
  have hℓ_coerc : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : E2, ∀ u : E2, (1 : ℝ) * ‖u‖ ^ (4 : ℝ) ≤ ℓ t z u :=
    fun _ _ z u ↦ by
      dsimp only [ℓ]; rw [one_mul, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      linarith [sq_nonneg ‖z‖]
  have hlip_cT : ∀ R₀ : ℝ, ∃ L : ℝ, 0 ≤ L ∧
      ∀ z₁ ∈ Metric.closedBall (0 : E2) R₀, ∀ z₂ ∈ Metric.closedBall (0 : E2) R₀,
        |c_T z₁ - c_T z₂| ≤ L * ‖z₁ - z₂‖ := fun R₀ ↦
    ⟨4 * max R₀ 0, by positivity, fun z₁ hz₁ z₂ hz₂ ↦ by
      dsimp only [c_T]
      rw [show 2 * ‖z₁‖ ^ 2 - 2 * ‖z₂‖ ^ 2 = 2 * (‖z₁‖ ^ 2 - ‖z₂‖ ^ 2) by ring,
        abs_mul, abs_of_pos zero_lt_two]
      exact (mul_le_mul_of_nonneg_left (hnorm_sq_lip R₀ z₁ hz₁ z₂ hz₂) zero_le_two).trans_eq
        (by ring)⟩
  have hcT_nn : ∀ z : E2, 0 ≤ c_T z := fun z ↦ by dsimp only [c_T]; positivity
  have hℓ0_growth : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : E2,
      ℓ t z 0 ≤ (1 : ℝ) * (1 + ‖z‖ ^ 2) ^ (1 : ℝ) := fun _ _ z ↦ by
    dsimp only [ℓ]; rw [norm_zero, zero_pow (by norm_num), add_zero, one_mul, Real.rpow_one]
    linarith
  have hcT_growth : ∀ z : E2, c_T z ≤ (2 : ℝ) * (1 + ‖z‖ ^ 2) ^ (1 : ℝ) := fun z ↦ by
    dsimp only [c_T]; rw [Real.rpow_one]; linarith
  refine ⟨isGenTerminalHJBViscositySolution_genOptimalValueFun hσ hσδ zero_lt_one hF_cont hℓ_cont
    hF_growth hlip_F hdiss_F ht_uc_F hlip_ℓ ht_uc_ℓ hℓ_coerc hlip_cT hcT_nn, ?_, ?_⟩
  · exact genOptimalValueFun_rpow_growth_on_Icc hσ hσδ hk_pos zero_lt_one hF_cont hℓ_cont hF_growth
      hlip_F hdiss_F hℓ_coerc hcT_nn hℓ0_growth hcT_growth
  · intro v hv hv_lb hv_ub
    exact eq_genOptimalValueFun_of_isGenTerminalHJBViscositySolution zero_le_one hσ hσδ hk_pos hk_le
      zero_lt_one hF_cont hℓ_cont hF_growth hlip_F hdiss_F ht_uc_F hlip_ℓ ht_uc_ℓ hℓ_coerc hlip_cT
      hcT_nn ⟨1, hℓ0_growth⟩ ⟨2, hcT_growth⟩ hv hv_lb hv_ub

end GenComparisonTheorem

end Papers.arxiv_2104_06108
