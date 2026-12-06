/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Pethő, "Common values of a class of
   linear recurrence", arXiv:2111.11081, https://arxiv.org/abs/2111.11081. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2111_11081/README.md.
-/

public import Papers.arxiv_2111_11081.Asymptotics

import PaperLib.NumberTheory.DiophantineApproximation.BakerWustholz
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.NumberTheory.Height.FiniteOrder

/-!
# Quadratic Root Approximation and Uniform Baker–Wüstholz Bounds

This module proves the two key Diophantine approximation ingredients used in the second half of
Section 3 of Attila Pethő, *"Common values of a class of linear recurrences"*, `arXiv:2111.11081`:

1. **Quadratic root approximation
   (`exists_quadratic_root_approx`, `\eqref{e:fkorlat}`–`\eqref{e:felső}`)**:
   Writing $\beta = r z$ with $r = \|\beta\| > 1$ and $\|z\| = 1$, a small value of
   $\|A_1 \alpha^n - (B_1 \beta^m + \bar{B}_1 \bar{\beta}^m)\|$ forces $z^m$ to lie exponentially
   close to one of the roots $\lambda_1$ of $X^2 - \frac{A_1 \alpha^n}{B_1 r^m} X +
   \frac{\bar{B}_1}{B_1} = 0$, with $1/2 \le \|\lambda_1\| \le 2$ and $z^m / \lambda_1 \neq 1$.
2. **Uniform Baker–Wüstholz lower bound (`exists_baker_uniform_lower_bound`)**:
   Because $z$ and $\lambda_1$ lie in a number field $K / \mathbb{Q}$ of degree at most
   $2 [\mathbb{Q}(A_1, \alpha, \beta, \bar{\beta}, B_1, \bar{B}_1, z) : \mathbb{Q}]$ and
   $h(\lambda_1) \ll \log m$ whenever $\delta = \log \|\beta\| / \log |\alpha| \in \mathbb{Q}$,
   the Baker–Wüstholz theorem yields $\log \|z^m / \lambda_1 - 1\| \ge -c_{15} \log^2 m$.

## Formalization Notes

See `README.md#formalization-notes`.
-/

@[expose] public section

open Filter Polynomial Topology NumberField IntermediateField Height

namespace Papers.arxiv_2111_11081

/-! ### 1. Algebraic Helper Lemmas -/

lemma isAlgebraic_starRingEnd {z : ℂ} (hz : IsAlgebraic ℚ z) :
    IsAlgebraic ℚ (starRingEnd ℂ z) := by
  obtain ⟨p, hp0, hpz⟩ := hz
  refine ⟨p, hp0, ?_⟩
  have hconj_hom : (starRingEnd ℂ).comp (algebraMap ℚ ℂ) = algebraMap ℚ ℂ :=
    RingHom.ext_rat _ _
  rw [Polynomial.aeval_def, ← hconj_hom, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, hpz,
    map_zero]

lemma isAlgebraic_of_mem_adjoin_pair {β B₁ : ℂ} (hβ : IsAlgebraic ℚ β)
    (hmem : B₁ ∈ IntermediateField.adjoin ℚ ({β, starRingEnd ℂ β} : Set ℂ)) :
    IsAlgebraic ℚ B₁ := by
  have halg_adjoin :
      Algebra.IsAlgebraic ℚ (IntermediateField.adjoin ℚ ({β, starRingEnd ℂ β} : Set ℂ)) := by
    refine IntermediateField.isAlgebraic_adjoin fun z hz ↦ ?_
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact hβ.isIntegral
    · exact (isAlgebraic_starRingEnd hβ).isIntegral
  have h1 :
      IsAlgebraic ℚ (⟨B₁, hmem⟩ : IntermediateField.adjoin ℚ ({β, starRingEnd ℂ β} : Set ℂ)) :=
    Algebra.IsAlgebraic.isAlgebraic _
  exact h1.algebraMap

private lemma isAlgebraic_natCast_complex (n : ℕ) : IsAlgebraic ℚ (n : ℂ) :=
  ⟨Polynomial.X - Polynomial.C (n : ℚ), Polynomial.X_sub_C_ne_zero _, by simp⟩

private lemma isAlgebraic_div_complex {a b : ℂ} (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b) :
    IsAlgebraic ℚ (a / b) := by
  rw [div_eq_mul_inv]
  exact ha.mul hb.inv

private lemma absLogHeight₁_nonneg_local {K : Type*} [Field K] [CharZero K] (x : K) :
    0 ≤ NumberField.absLogHeight₁ x :=
  Real.log_nonneg (NumberField.one_le_absMulHeight₁ x)

private lemma bakerWustholzMultConst_nonneg_local {K : Type*} [Field K] [NumberField K]
    (σ : K →+* ℂ) {n : ℕ} (α : Fin n → K) :
    0 ≤ NumberField.bakerWustholzMultConst σ α := by
  rw [NumberField.bakerWustholzMultConst_def]
  have h1 : 0 ≤ NumberField.bakerWustholzConst (n + 1) (Module.finrank ℚ K) :=
    (NumberField.bakerWustholzConst_pos (by omega : 0 < n + 1) Module.finrank_pos).le
  have h2 := NumberField.bakerModifiedHeight_nonneg σ (-1)
  have h3 : 0 ≤ ∏ i, NumberField.bakerModifiedHeight σ (α i) :=
    Finset.prod_nonneg fun i _ ↦ NumberField.bakerModifiedHeight_nonneg σ (α i)
  have h4 : 0 ≤ Real.log ((n : ℝ) + 1) + 1 := by
    linarith [Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) ≤ (n : ℝ) + 1)]
  positivity

private lemma isAlgebraic_norm_complex {β : ℂ} (hβ : IsAlgebraic ℚ β) :
    IsAlgebraic ℚ ((‖β‖ : ℝ) : ℂ) := by
  have hprod : IsAlgebraic ℚ (β * starRingEnd ℂ β) := hβ.mul (isAlgebraic_starRingEnd hβ)
  have hsq : ((‖β‖ : ℝ) : ℂ) ^ 2 = β * starRingEnd ℂ β := by
    have h1 : (β * starRingEnd ℂ β : ℂ) = ((Complex.normSq β : ℝ) : ℂ) := Complex.mul_conj β
    rw [h1, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  obtain ⟨p, hp0, hp⟩ := hprod
  refine ⟨p.comp (X ^ 2), ?_, ?_⟩
  · intro h0
    have hdeg := congrArg Polynomial.natDegree h0
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow, Polynomial.natDegree_zero] at hdeg
    have hp_deg : p.natDegree = 0 := by omega
    have hp_eq : p = C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hp_deg
    have hc0 : p.coeff 0 = 0 := by
      rw [hp_eq, Polynomial.aeval_C] at hp
      exact (algebraMap ℚ ℂ).injective (hp.trans (map_zero _).symm)
    exact hp0 (hp_eq.trans (by rw [hc0, map_zero]))
  · rw [Polynomial.aeval_comp, Polynomial.aeval_X_pow, hsq]
    exact hp

private lemma norm_complex_log_le_of_bounds {w : ℂ} (hw_lo : (1 / 2 : ℝ) ≤ ‖w‖) (hw_hi : ‖w‖ ≤ 2) :
    ‖Complex.log w‖ ≤ Real.log 2 + Real.pi := by
  have hw_pos : 0 < ‖w‖ := by linarith
  have habs_log : |Real.log ‖w‖| ≤ Real.log 2 := by
    rw [abs_le]
    refine ⟨?_, Real.log_le_log hw_pos hw_hi⟩
    have h1 : Real.log (1 / 2 : ℝ) ≤ Real.log ‖w‖ := Real.log_le_log (by norm_num) hw_lo
    rw [one_div, Real.log_inv] at h1
    linarith
  calc ‖Complex.log w‖
      ≤ |(Complex.log w).re| + |(Complex.log w).im| := Complex.norm_le_abs_re_add_abs_im _
    _ = |Real.log ‖w‖| + |Complex.arg w| := by rw [Complex.log_re, Complex.log_im]
    _ ≤ Real.log 2 + Real.pi := add_le_add habs_log (Complex.abs_arg_le_pi w)

/-! ### 2. Quadratic Root Approximation (`\eqref{e:fkorlat}`–`\eqref{e:felső}`) -/

/-- **Quadratic root approximation (`\eqref{e:fkorlat}`–`\eqref{e:felső}`)**:
With $r = \|\beta\| > 1$ and $z = \beta / r$, whenever $n - \delta m < c_8$ and
$\|A_1 \alpha^n - (B_1 \beta^m + \bar{B}_1 \bar{\beta}^m)\| \le 2 C_{\mathrm{pow}}
|\alpha|^{n - c_0 \log^2 n}$, one of the roots $\lambda_1$ of
$X^2 - \frac{A_1 \alpha^n}{B_1 r^m} X + \frac{\bar{B}_1}{B_1} = 0$ satisfies
$1/2 \le \|\lambda_1\| \le 2$, $z^m / \lambda_1 \neq 1$, and
$\|z^m / \lambda_1 - 1\| \le 2 \sqrt{c_{12}} |\alpha|^{-c_0 (\log^2 n) / 2}$. -/
theorem exists_quadratic_root_approx {A₁ α δ C_pow c₀ c₈ : ℝ} {B₁ β : ℂ}
    (hA₁_ne : A₁ ≠ 0) (hB₁_ne : B₁ ≠ 0) (hα_gt : 1 < |α|) (hβ_gt : 1 < ‖β‖)
    (hnot_conj : ¬ IsOfFinOrder (starRingEnd ℂ β / β))
    (hδ_eq : Real.log ‖β‖ / Real.log |α| = δ)
    (hC_pow_pos : 0 < C_pow) (hc₀_pos : 0 < c₀) :
    let r : ℝ := ‖β‖
    let z : ℂ := β / (r : ℂ)
    let c₁₂ : ℝ := (2 * C_pow / ‖B₁‖) * |α| ^ c₈
    0 < c₁₂ ∧
      ∃ N_q : ℕ, 3 ≤ N_q ∧
        ∀ n ≥ N_q, ∀ m : ℕ,
          (n : ℝ) - δ * (m : ℝ) < c₈ →
          ‖(A₁ : ℂ) * (α : ℂ) ^ n -
            (B₁ * β ^ m + starRingEnd ℂ B₁ * (starRingEnd ℂ β) ^ m)‖ ≤
              2 * C_pow * |α| ^ ((n : ℝ) - c₀ * (Real.log n) ^ 2) →
          ∃ lam₁ : ℂ,
            lam₁ ^ 2 - (((A₁ : ℂ) * (α : ℂ) ^ n) / (B₁ * (r : ℂ) ^ m)) * lam₁ +
              (starRingEnd ℂ B₁ / B₁) = 0 ∧
            (1 / 2 : ℝ) ≤ ‖lam₁‖ ∧ ‖lam₁‖ ≤ 2 ∧
            z ^ m / lam₁ ≠ 1 ∧
            ‖z ^ m / lam₁ - 1‖ ≤ 2 * Real.sqrt c₁₂ * |α| ^ (-c₀ * (Real.log n) ^ 2 / 2) := by
  intro r z c₁₂
  have hα_pos : 0 < |α| := zero_lt_one.trans hα_gt
  have hr_pos : 0 < r := zero_lt_one.trans hβ_gt
  have hlogα_pos : 0 < Real.log |α| := Real.log_pos hα_gt
  have hc₁₂_pos : 0 < c₁₂ := by
    dsimp only [c₁₂]
    have hB₁_pos : 0 < ‖B₁‖ := norm_pos_iff.mpr hB₁_ne
    positivity
  have hz_norm : ‖z‖ = 1 := by
    dsimp only [z, r]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg β),
      div_self hr_pos.ne']
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz_norm]; exact one_ne_zero)
  have hβ_eq : β = (r : ℂ) * z := by
    dsimp only [z]
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr_pos.ne')]
  have hβc_eq : starRingEnd ℂ β = (r : ℂ) * z⁻¹ := by
    have h1 : z * starRingEnd ℂ z = 1 := by
      have hsq : (‖z‖ : ℂ) ^ 2 = z * starRingEnd ℂ z := by
        have hmc := Complex.mul_conj z
        rw [Complex.normSq_eq_norm_sq] at hmc
        push_cast at hmc
        exact hmc.symm
      rw [hz_norm, Complex.ofReal_one, one_pow] at hsq
      exact hsq.symm
    have hzc : starRingEnd ℂ z = z⁻¹ := eq_inv_of_mul_eq_one_right h1
    calc starRingEnd ℂ β = starRingEnd ℂ ((r : ℂ) * z) := by rw [← hβ_eq]
      _ = (r : ℂ) * starRingEnd ℂ z := by simp
      _ = (r : ℂ) * z⁻¹ := by rw [hzc]
  have hr_rpow : ∀ m : ℕ, r ^ m = |α| ^ (δ * (m : ℝ)) := by
    intro m
    have hr1 : r = |α| ^ δ := by
      rw [Real.rpow_def_of_pos hα_pos, ← hδ_eq,
        mul_div_cancel₀ _ hlogα_pos.ne', Real.exp_log hr_pos]
    calc r ^ m = (|α| ^ δ) ^ m := by rw [hr1]
      _ = |α| ^ (δ * (m : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hα_pos.le]
  obtain ⟨N_ne0, hne0⟩ := exists_dominant_three_term_ne_zero hA₁_ne hB₁_ne hα_gt hβ_gt hnot_conj
  have hlim_sqrt : Tendsto
      (fun n : ℕ ↦ Real.sqrt c₁₂ * |α| ^ (-c₀ * (Real.log n) ^ 2 / 2)) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hbase_pos : 0 < |α| ^ (-c₀ / 2) := Real.rpow_pos_of_pos hα_pos _
    have hbase_lt1 : |α| ^ (-c₀ / 2) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hα_gt (by linarith)
    have hlim_k : Tendsto (fun k : ℕ ↦ (Real.sqrt c₁₂ + 1) * (|α| ^ (-c₀ / 2)) ^ k)
        atTop (nhds 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hbase_pos.le hbase_lt1).const_mul (Real.sqrt c₁₂ + 1)
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hlim_k.eventually (gt_mem_nhds hε))
    have h1 : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hlim_log2 : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 2) atTop atTop :=
      (h1.atTop_mul_atTop₀ h1).congr fun n ↦ (sq _).symm
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim_log2.eventually (eventually_ge_atTop (K : ℝ)))
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    have hpow_le : |α| ^ (-c₀ * (Real.log n) ^ 2 / 2) ≤ (|α| ^ (-c₀ / 2)) ^ K := by
      rw [← Real.rpow_natCast (|α| ^ (-c₀ / 2)) K, ← Real.rpow_mul hα_pos.le]
      refine Real.rpow_le_rpow_of_exponent_le hα_gt.le ?_
      have hKn := hN n hn
      nlinarith
    calc Real.sqrt c₁₂ * |α| ^ (-c₀ * (Real.log n) ^ 2 / 2)
        ≤ (Real.sqrt c₁₂ + 1) * (|α| ^ (-c₀ / 2)) ^ K :=
          mul_le_mul (by linarith) hpow_le (by positivity) (by positivity)
      _ < ε := hK K le_rfl
  obtain ⟨N_half, hN_half⟩ := eventually_atTop.mp
    (hlim_sqrt.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  refine ⟨hc₁₂_pos, max N_ne0 (max N_half 3), by omega, fun n hn m hndelta hAnm ↦ ?_⟩
  have hn_ne0 : N_ne0 ≤ n := le_of_max_le_left hn
  have hn_half : N_half ≤ n := le_of_max_le_left (le_of_max_le_right hn)
  set u : ℂ := ((A₁ : ℂ) * (α : ℂ) ^ n) / (B₁ * (r : ℂ) ^ m)
  set w : ℂ := starRingEnd ℂ B₁ / B₁
  obtain ⟨Δ, hΔ_sq'⟩ := IsAlgClosed.isSquare (u ^ 2 - 4 * w)
  have hΔ_sq : Δ ^ 2 = u ^ 2 - 4 * w := by linear_combination -hΔ_sq'
  set μ₁ : ℂ := (u + Δ) / 2
  set μ₂ : ℂ := (u - Δ) / 2
  have hμ_prod : μ₁ * μ₂ = w := by
    dsimp only [μ₁, μ₂]
    calc ((u + Δ) / 2) * ((u - Δ) / 2) = (u ^ 2 - Δ ^ 2) / 4 := by ring
      _ = (u ^ 2 - (u ^ 2 - 4 * w)) / 4 := by rw [hΔ_sq]
      _ = w := by ring
  have hμ_sum : μ₁ + μ₂ = u := by dsimp only [μ₁, μ₂]; ring
  have hfac : ∀ x : ℂ, (x - μ₁) * (x - μ₂) = x ^ 2 - u * x + w := by
    intro x
    calc (x - μ₁) * (x - μ₂) = x ^ 2 - (μ₁ + μ₂) * x + μ₁ * μ₂ := by ring
      _ = x ^ 2 - u * x + w := by rw [hμ_sum, hμ_prod]
  have hquad_id :
      B₁ * (r : ℂ) ^ m * ((z ^ m - μ₁) * (z ^ m - μ₂)) =
        z ^ m * ((B₁ * β ^ m + starRingEnd ℂ B₁ * (starRingEnd ℂ β) ^ m) -
          (A₁ : ℂ) * (α : ℂ) ^ n) := by
    rw [hfac, hβc_eq, hβ_eq, mul_pow, mul_pow, inv_pow]
    dsimp only [u, w]
    have hB₁_ne' : B₁ ≠ 0 := hB₁_ne
    have hrℂ_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    have hzm_ne : z ^ m ≠ 0 := pow_ne_zero m hz_ne
    field_simp [hB₁_ne', hrℂ_ne, hzm_ne]
    ring
  have hprod_le : ‖z ^ m - μ₁‖ * ‖z ^ m - μ₂‖ ≤ c₁₂ * |α| ^ (-c₀ * (Real.log n) ^ 2) := by
    have hnorm_eq := congrArg norm hquad_id
    simp only [norm_mul, norm_pow, hz_norm, one_pow, Complex.norm_real,
      Real.norm_of_nonneg hr_pos.le, one_mul] at hnorm_eq
    rw [norm_sub_rev (B₁ * β ^ m + starRingEnd ℂ B₁ * (starRingEnd ℂ β) ^ m)] at hnorm_eq
    have hden_pos : 0 < ‖B₁‖ * r ^ m := mul_pos (norm_pos_iff.mpr hB₁_ne) (pow_pos hr_pos m)
    have h1 : ‖z ^ m - μ₁‖ * ‖z ^ m - μ₂‖ ≤
        (2 * C_pow * |α| ^ ((n : ℝ) - c₀ * (Real.log n) ^ 2)) / (‖B₁‖ * r ^ m) := by
      rw [le_div_iff₀ hden_pos, mul_comm (‖z ^ m - μ₁‖ * ‖z ^ m - μ₂‖), hnorm_eq]
      exact hAnm
    have h2 : (2 * C_pow * |α| ^ ((n : ℝ) - c₀ * (Real.log n) ^ 2)) / (‖B₁‖ * r ^ m) ≤
        c₁₂ * |α| ^ (-c₀ * (Real.log n) ^ 2) := by
      rw [hr_rpow m]
      have hsplit : |α| ^ ((n : ℝ) - c₀ * (Real.log n) ^ 2) =
          |α| ^ (δ * (m : ℝ)) * |α| ^ ((n : ℝ) - δ * (m : ℝ)) *
            |α| ^ (-c₀ * (Real.log n) ^ 2) := by
        rw [← Real.rpow_add hα_pos, ← Real.rpow_add hα_pos]
        congr 1
        ring
      rw [hsplit]
      have hexp_le : |α| ^ ((n : ℝ) - δ * (m : ℝ)) ≤ |α| ^ c₈ :=
        Real.rpow_le_rpow_of_exponent_le hα_gt.le hndelta.le
      have hrm_ne : |α| ^ (δ * (m : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hα_pos _).ne'
      have hB₁_ne_norm : ‖B₁‖ ≠ 0 := (norm_pos_iff.mpr hB₁_ne).ne'
      calc (2 * C_pow * (|α| ^ (δ * (m : ℝ)) * |α| ^ ((n : ℝ) - δ * (m : ℝ)) *
              |α| ^ (-c₀ * (Real.log n) ^ 2))) / (‖B₁‖ * |α| ^ (δ * (m : ℝ)))
          = (2 * C_pow / ‖B₁‖) * |α| ^ ((n : ℝ) - δ * (m : ℝ)) *
              |α| ^ (-c₀ * (Real.log n) ^ 2) := by
            field_simp [hrm_ne, hB₁_ne_norm]
        _ ≤ c₁₂ * |α| ^ (-c₀ * (Real.log n) ^ 2) := by
            dsimp only [c₁₂]
            gcongr
    exact h1.trans h2
  let lam₁ : ℂ := if ‖z ^ m - μ₁‖ ≤ ‖z ^ m - μ₂‖ then μ₁ else μ₂
  have hlam₁_root : lam₁ ^ 2 - u * lam₁ + w = 0 := by
    rw [← hfac lam₁]
    dsimp only [lam₁]
    split_ifs <;> simp
  have hzm_sub_sq : ‖z ^ m - lam₁‖ ^ 2 ≤ c₁₂ * |α| ^ (-c₀ * (Real.log n) ^ 2) := by
    have hle : ‖z ^ m - lam₁‖ ^ 2 ≤ ‖z ^ m - μ₁‖ * ‖z ^ m - μ₂‖ := by
      dsimp only [lam₁]
      split_ifs with h12
      · rw [sq]
        exact mul_le_mul_of_nonneg_left h12 (norm_nonneg _)
      · push Not at h12
        rw [sq]
        exact mul_le_mul_of_nonneg_right h12.le (norm_nonneg _)
    exact hle.trans hprod_le
  have hzm_sub : ‖z ^ m - lam₁‖ ≤ Real.sqrt c₁₂ * |α| ^ (-c₀ * (Real.log n) ^ 2 / 2) := by
    have hrhs_nonneg : 0 ≤ Real.sqrt c₁₂ * |α| ^ (-c₀ * (Real.log n) ^ 2 / 2) := by positivity
    have hsq_eq : (Real.sqrt c₁₂ * |α| ^ (-c₀ * (Real.log n) ^ 2 / 2)) ^ 2 =
        c₁₂ * |α| ^ (-c₀ * (Real.log n) ^ 2) := by
      rw [mul_pow, Real.sq_sqrt hc₁₂_pos.le, ← Real.rpow_natCast, ← Real.rpow_mul hα_pos.le]
      congr 2
      ring
    nlinarith [norm_nonneg (z ^ m - lam₁), hsq_eq]
  have hsmall : ‖z ^ m - lam₁‖ ≤ 1 / 2 := hzm_sub.trans (hN_half n hn_half).le
  have hzm_norm : ‖z ^ m‖ = 1 := by rw [norm_pow, hz_norm, one_pow]
  have hlam₁_lo : (1 / 2 : ℝ) ≤ ‖lam₁‖ := by
    have htri := norm_sub_norm_le (z ^ m) lam₁
    linarith
  have hlam₁_hi : ‖lam₁‖ ≤ 2 := by
    have htri := norm_sub_norm_le lam₁ (z ^ m)
    rw [norm_sub_rev] at htri
    linarith
  have hlam₁_ne : lam₁ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hratio_ne : z ^ m / lam₁ ≠ 1 := by
    intro h1
    have hzm_eq : z ^ m = lam₁ := (div_eq_one_iff_eq hlam₁_ne).mp h1
    have hzero : (z ^ m - μ₁) * (z ^ m - μ₂) = 0 := by
      dsimp only [lam₁] at hzm_eq
      split_ifs at hzm_eq <;> simp [hzm_eq]
    have hquad0 := hquad_id
    rw [hzero, mul_zero] at hquad0
    have hdiff0 : (B₁ * β ^ m + starRingEnd ℂ B₁ * (starRingEnd ℂ β) ^ m) -
        (A₁ : ℂ) * (α : ℂ) ^ n = 0 :=
      (mul_eq_zero.mp hquad0.symm).resolve_left (pow_ne_zero m hz_ne)
    exact hne0 n hn_ne0 m (sub_eq_zero.mp hdiff0).symm
  have hratio_le : ‖z ^ m / lam₁ - 1‖ ≤ 2 * Real.sqrt c₁₂ * |α| ^ (-c₀ * (Real.log n) ^ 2 / 2) := by
    have hdiv_eq : z ^ m / lam₁ - 1 = (z ^ m - lam₁) / lam₁ := by
      field_simp [hlam₁_ne]
    rw [hdiv_eq, norm_div]
    calc ‖z ^ m - lam₁‖ / ‖lam₁‖ ≤ ‖z ^ m - lam₁‖ / (1 / 2 : ℝ) :=
          div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) hlam₁_lo
      _ = 2 * ‖z ^ m - lam₁‖ := by ring
      _ ≤ 2 * (Real.sqrt c₁₂ * |α| ^ (-c₀ * (Real.log n) ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left hzm_sub (by norm_num)
      _ = 2 * Real.sqrt c₁₂ * |α| ^ (-c₀ * (Real.log n) ^ 2 / 2) := by ring
  exact ⟨lam₁, hlam₁_root, hlam₁_lo, hlam₁_hi, hratio_ne, hratio_le⟩

/-! ### 3. Uniform Number Field Degree, Height Bound, and Baker–Wüstholz Lower Bound -/

private lemma exists_quad_root_field_degree_le {u w lam₁ : ℂ}
    (L₀ : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L₀]
    (hu_mem : u ∈ L₀) (hw_mem : w ∈ L₀)
    (hroot : lam₁ ^ 2 - u * lam₁ + w = 0) :
    ∃ (K : IntermediateField L₀ ℂ),
      FiniteDimensional ℚ K ∧
      Module.finrank ℚ K ≤ 2 * Module.finrank ℚ L₀ ∧
      (∀ x ∈ L₀, x ∈ K) ∧
      lam₁ ∈ K := by
  let K : IntermediateField L₀ ℂ := IntermediateField.adjoin L₀ ({lam₁} : Set ℂ)
  let uL : L₀ := ⟨u, hu_mem⟩
  let wL : L₀ := ⟨w, hw_mem⟩
  let P : L₀[X] := Polynomial.X ^ 2 - Polynomial.C uL * Polynomial.X + Polynomial.C wL
  have hP_monic : P.Monic := by
    dsimp only [P]
    monicity!
  have haev : Polynomial.aeval lam₁ P = 0 := by
    simp [P, uL, wL, hroot]
  have hlam₁_int : IsIntegral L₀ lam₁ := ⟨P, hP_monic, haev⟩
  have hfin_L₀K : FiniteDimensional L₀ K := IntermediateField.adjoin.finiteDimensional hlam₁_int
  have hfin_ℚK : FiniteDimensional ℚ K := FiniteDimensional.trans ℚ L₀ K
  have hdeg_le : Module.finrank L₀ K ≤ 2 := by
    rw [IntermediateField.adjoin.finrank hlam₁_int]
    calc (minpoly L₀ lam₁).natDegree
        ≤ P.natDegree := Polynomial.natDegree_le_of_dvd (minpoly.dvd L₀ lam₁ haev) hP_monic.ne_zero
      _ ≤ 2 := by
          dsimp only [P]
          compute_degree!
  have hfinrank_K : Module.finrank ℚ K ≤ 2 * Module.finrank ℚ L₀ := by
    calc Module.finrank ℚ K = Module.finrank ℚ L₀ * Module.finrank L₀ K :=
          (Module.finrank_mul_finrank ℚ L₀ K).symm
      _ ≤ Module.finrank ℚ L₀ * 2 := Nat.mul_le_mul_left _ hdeg_le
      _ = 2 * Module.finrank ℚ L₀ := Nat.mul_comm _ _
  have hsub : ∀ x ∈ L₀, x ∈ K := fun x hx ↦ IntermediateField.algebraMap_mem K ⟨x, hx⟩
  have hlam₁_mem_K : lam₁ ∈ K := IntermediateField.subset_adjoin L₀ _ (by simp)
  exact ⟨K, hfin_ℚK, hfinrank_K, hsub, hlam₁_mem_K⟩

private lemma quad_root_absLogHeight₁_le {A₁ α c₈ c₁₀ : ℝ} {B₁ β lam₁ : ℂ} {δ : ℚ}
    (hα_gt : 1 < |α|) (hβ_gt : 1 < ‖β‖)
    (hα_alg : IsAlgebraic ℚ (α : ℂ)) (hβ_alg : IsAlgebraic ℚ β)
    (hA₁_alg : IsAlgebraic ℚ (A₁ : ℂ)) (hB₁_alg : IsAlgebraic ℚ B₁)
    (hδ_eq : Real.log ‖β‖ / Real.log |α| = (δ : ℝ))
    (hc₈_pos : 0 < c₈) (hc₁₀_pos : 0 < c₁₀)
    {n m : ℕ} (hm : 3 ≤ m)
    (hlow : -c₁₀ * Real.log m ≤ (n : ℝ) - (δ : ℝ) * (m : ℝ))
    (hhigh : (n : ℝ) - (δ : ℝ) * (m : ℝ) ≤ c₈)
    (hroot : lam₁ ^ 2 - (((A₁ : ℂ) * (α : ℂ) ^ n) / (B₁ * (‖β‖ : ℂ) ^ m)) * lam₁ +
      (starRingEnd ℂ B₁ / B₁) = 0) :
    NumberField.absLogHeight₁ lam₁ ≤
      ((c₈ + c₁₀) * (NumberField.absLogHeight₁ ((|α| : ℝ) : ℂ) + 1)) * Real.log m +
        (NumberField.absLogHeight₁ ((A₁ : ℂ) / B₁) +
          NumberField.absLogHeight₁ (starRingEnd ℂ B₁ / B₁) + Real.log 2 + 1) := by
  have hα_pos : 0 < |α| := zero_lt_one.trans hα_gt
  have hr_pos : 0 < ‖β‖ := zero_lt_one.trans hβ_gt
  have hlogα_pos : 0 < Real.log |α| := Real.log_pos hα_gt
  have hr_alg : IsAlgebraic ℚ ((‖β‖ : ℝ) : ℂ) := isAlgebraic_norm_complex hβ_alg
  have hB₁c_alg : IsAlgebraic ℚ (starRingEnd ℂ B₁) := isAlgebraic_starRingEnd hB₁_alg
  have hA₁_div_B₁_alg : IsAlgebraic ℚ ((A₁ : ℂ) / B₁) :=
    isAlgebraic_div_complex hA₁_alg hB₁_alg
  have hw_alg : IsAlgebraic ℚ (starRingEnd ℂ B₁ / B₁) :=
    isAlgebraic_div_complex hB₁c_alg hB₁_alg
  obtain ⟨u, hu_def⟩ : ∃ x : ℂ, x = ((A₁ : ℂ) * (α : ℂ) ^ n) / (B₁ * (‖β‖ : ℂ) ^ m) := ⟨_, rfl⟩
  obtain ⟨w, hw_def⟩ : ∃ x : ℂ, x = starRingEnd ℂ B₁ / B₁ := ⟨_, rfl⟩
  have hpow_alg : IsAlgebraic ℚ (((α : ℂ) ^ n) / ((‖β‖ : ℂ) ^ m)) :=
    isAlgebraic_div_complex (hα_alg.pow n) (hr_alg.pow m)
  have hu_alg : IsAlgebraic ℚ u := by
    rw [hu_def, show ((A₁ : ℂ) * (α : ℂ) ^ n) / (B₁ * (‖β‖ : ℂ) ^ m) =
      ((A₁ : ℂ) / B₁) * (((α : ℂ) ^ n) / ((‖β‖ : ℂ) ^ m)) by ring]
    exact hA₁_div_B₁_alg.mul hpow_alg
  have hw_alg' : IsAlgebraic ℚ w := hw_def ▸ hw_alg
  have hroot' : lam₁ ^ 2 - u * lam₁ + w = 0 := by
    rw [hu_def, hw_def]
    exact hroot
  have hlam₁_alg : IsAlgebraic ℚ lam₁ := by
    let L₁ : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({u, w} : Set ℂ)
    have : FiniteDimensional ℚ L₁ :=
      IntermediateField.finiteDimensional_adjoin fun z hz ↦ by
        rcases hz with rfl | rfl
        · exact hu_alg.isIntegral
        · exact hw_alg'.isIntegral
    obtain ⟨K, hfin_ℚK, _, _, hlam₁_mem⟩ :=
      exists_quad_root_field_degree_le L₁
        (IntermediateField.subset_adjoin ℚ _ (by simp))
        (IntermediateField.subset_adjoin ℚ _ (by simp))
        hroot'
    have h1 : IsAlgebraic ℚ (⟨lam₁, hlam₁_mem⟩ : K) := Algebra.IsAlgebraic.isAlgebraic _
    exact h1.algebraMap
  have hratio_ht :
      NumberField.absLogHeight₁ (((α : ℂ) ^ n) / ((‖β‖ : ℂ) ^ m)) =
        |(n : ℝ) - (δ : ℝ) * (m : ℝ)| * NumberField.absLogHeight₁ ((|α| : ℝ) : ℂ) := by
    let p : ℤ := δ.num
    let q : ℕ := δ.den
    have hq_pos : 0 < q := δ.pos
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
    have hδ_pq : (δ : ℝ) = (p : ℝ) / (q : ℝ) := by
      exact_mod_cast (Rat.num_div_den δ).symm
    have hrq_eq : ‖β‖ ^ q = |α| ^ p := by
      have hlog : (q : ℝ) * Real.log ‖β‖ = (p : ℝ) * Real.log |α| := by
        have h1 : Real.log ‖β‖ / Real.log |α| = (p : ℝ) / (q : ℝ) := hδ_eq.trans hδ_pq
        have h2 := (div_eq_div_iff hlogα_pos.ne' hq_ne).mp h1
        linarith
      rw [← Real.rpow_natCast ‖β‖ q, ← Real.rpow_intCast |α| p,
        Real.rpow_def_of_pos hr_pos, Real.rpow_def_of_pos hα_pos,
        mul_comm (Real.log ‖β‖), mul_comm (Real.log |α|), hlog]
    have hpow_eq :
        (((α : ℂ) ^ n) / ((‖β‖ : ℂ) ^ m)) ^ (2 * q) =
          (((|α| : ℝ) : ℂ)) ^ ((2 : ℤ) * (q : ℤ) * (n : ℤ) - (2 : ℤ) * p * (m : ℤ)) := by
      have hα_sq : (α : ℂ) ^ 2 = ((|α| : ℝ) : ℂ) ^ 2 := by
        norm_cast
        exact (sq_abs α).symm
      have hr_pow : ((‖β‖ : ℂ) ^ m) ^ (2 * q) = (((|α| : ℝ) : ℂ)) ^ ((2 : ℤ) * p * (m : ℤ)) := by
        have h1 : ((‖β‖ : ℂ) ^ q) = (((|α| : ℝ) : ℂ)) ^ p := by norm_cast
        calc ((‖β‖ : ℂ) ^ m) ^ (2 * q) = ((‖β‖ : ℂ) ^ q) ^ (2 * m) := by
              rw [← pow_mul, ← pow_mul]
              congr 1
              ring
          _ = ((((|α| : ℝ) : ℂ)) ^ p) ^ (2 * m) := by rw [h1]
          _ = (((|α| : ℝ) : ℂ)) ^ ((2 : ℤ) * p * (m : ℤ)) := by
              rw [← zpow_natCast, ← zpow_mul]
              congr 1
              push_cast
              ring
      have hα_pow :
          ((α : ℂ) ^ n) ^ (2 * q) = (((|α| : ℝ) : ℂ)) ^ ((2 : ℤ) * (q : ℤ) * (n : ℤ)) := by
        calc ((α : ℂ) ^ n) ^ (2 * q) = ((α : ℂ) ^ 2) ^ (q * n) := by
              rw [← pow_mul, ← pow_mul]
              congr 1
              ring
          _ = ((((|α| : ℝ) : ℂ)) ^ 2) ^ (q * n) := by rw [hα_sq]
          _ = (((|α| : ℝ) : ℂ)) ^ ((2 : ℤ) * (q : ℤ) * (n : ℤ)) := by
              rw [← pow_mul, ← zpow_natCast]
              congr 1
              push_cast
              ring
      rw [div_pow, hα_pow, hr_pow, ← zpow_sub₀ (Complex.ofReal_ne_zero.mpr hα_pos.ne')]
    have hht := congrArg NumberField.absLogHeight₁ hpow_eq
    rw [weilHeight_pow_eq, weilHeight_zpow_eq] at hht
    have h2q_pos : (0 : ℝ) < (2 * q : ℕ) := by positivity
    have habs_eq :
        |(((2 : ℤ) * (q : ℤ) * (n : ℤ) - (2 : ℤ) * p * (m : ℤ) : ℤ) : ℝ)| =
          (2 * q : ℕ) * |(n : ℝ) - (δ : ℝ) * (m : ℝ)| := by
      push_cast
      rw [hδ_pq]
      have hlin : (2 : ℝ) * (q : ℝ) * (n : ℝ) - 2 * (p : ℝ) * (m : ℝ) =
          (2 * (q : ℝ)) * ((n : ℝ) - (p : ℝ) / (q : ℝ) * (m : ℝ)) := by
        field_simp [hq_ne]
      rw [hlin, abs_mul, abs_of_pos (by positivity)]
    rw [habs_eq] at hht
    calc NumberField.absLogHeight₁ (((α : ℂ) ^ n) / ((‖β‖ : ℂ) ^ m))
        = (((2 * q : ℕ) : ℝ) * NumberField.absLogHeight₁ (((α : ℂ) ^ n) / ((‖β‖ : ℂ) ^ m))) /
            ((2 * q : ℕ) : ℝ) := by field_simp [h2q_pos.ne']
      _ = |(n : ℝ) - (δ : ℝ) * (m : ℝ)| * NumberField.absLogHeight₁ ((|α| : ℝ) : ℂ) := by
          rw [hht]
          field_simp [h2q_pos.ne']
  have hu_ht :
      NumberField.absLogHeight₁ u ≤
        NumberField.absLogHeight₁ ((A₁ : ℂ) / B₁) +
          |(n : ℝ) - (δ : ℝ) * (m : ℝ)| * NumberField.absLogHeight₁ ((|α| : ℝ) : ℂ) := by
    rw [hu_def, show ((A₁ : ℂ) * (α : ℂ) ^ n) / (B₁ * (‖β‖ : ℂ) ^ m) =
      ((A₁ : ℂ) / B₁) * (((α : ℂ) ^ n) / ((‖β‖ : ℂ) ^ m)) by ring, ← hratio_ht]
    exact weilHeight_mul_le hA₁_div_B₁_alg hpow_alg
  have hsq_eq : lam₁ ^ 2 = u * lam₁ - w := by linear_combination hroot'
  have hlam₁_le_uw :
      NumberField.absLogHeight₁ lam₁ ≤
        NumberField.absLogHeight₁ u + NumberField.absLogHeight₁ w + Real.log 2 := by
    have h1 := congrArg NumberField.absLogHeight₁ hsq_eq
    rw [weilHeight_pow_eq, Nat.cast_ofNat] at h1
    have h2 : NumberField.absLogHeight₁ (u * lam₁ - w) ≤
        NumberField.absLogHeight₁ u + NumberField.absLogHeight₁ lam₁ +
          NumberField.absLogHeight₁ w + Real.log 2 := by
      linarith [weilHeight_sub_le (hu_alg.mul hlam₁_alg) hw_alg',
        weilHeight_mul_le hu_alg hlam₁_alg]
    linarith
  have hm_ge3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_ge_e : Real.exp 1 ≤ (m : ℝ) := by linarith [Real.exp_one_lt_three]
  have hlogm_ge1 : 1 ≤ Real.log (m : ℝ) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (m : ℝ) := Real.log_le_log (Real.exp_pos 1) hm_ge_e
  have habs_nd : |(n : ℝ) - (δ : ℝ) * (m : ℝ)| ≤ (c₈ + c₁₀) * Real.log m := by
    have hlow' : -((c₈ + c₁₀) * Real.log m) ≤ (n : ℝ) - (δ : ℝ) * (m : ℝ) := by nlinarith
    have hhigh' : (n : ℝ) - (δ : ℝ) * (m : ℝ) ≤ (c₈ + c₁₀) * Real.log m := by nlinarith
    exact abs_le.mpr ⟨hlow', hhigh'⟩
  have hht_nonneg : 0 ≤ NumberField.absLogHeight₁ ((|α| : ℝ) : ℂ) :=
    absLogHeight₁_nonneg_local _
  rw [hw_def] at hlam₁_le_uw
  nlinarith

private lemma bakerWustholzMultConst_two_le {K : Type*} [Field K] [NumberField K]
    (σ : K →+* ℂ) (α₀ α₁ : K) {C_bw_deg C_z C_lam logm : ℝ}
    (hC_bw_deg_pos : 0 < C_bw_deg) (hCz_pos : 0 < C_z) (hClam_pos : 0 < C_lam)
    (hC_le : NumberField.bakerWustholzConst 3 (Module.finrank ℚ K) ≤ C_bw_deg)
    (hmod0 : NumberField.bakerModifiedHeight σ α₀ ≤ C_z)
    (hmod1 : NumberField.bakerModifiedHeight σ α₁ ≤ C_lam * logm) :
    NumberField.bakerWustholzMultConst σ ![α₀, α₁] ≤
      (1 + C_bw_deg * ((Real.log 2 + Real.pi + 1) * (C_z * C_lam)) * (Real.log 3 + 1)) *
        max 1 logm := by
  rw [NumberField.bakerWustholzMultConst_def, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hdK : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.one_le_cast.mpr Module.finrank_pos
  have hmod_neg1 : NumberField.bakerModifiedHeight σ (-1 : K) ≤ Real.log 2 + Real.pi + 1 := by
    rw [NumberField.bakerModifiedHeight_def]
    have hlog_neg1 : ‖Complex.log (σ (-1 : K))‖ ≤ Real.log 2 + Real.pi := by
      rw [map_neg, map_one]
      exact norm_complex_log_le_of_bounds (by norm_num) (by norm_num)
    have hht_neg1 : NumberField.absLogHeight₁ (-1 : K) = 0 := by
      have h1 : (-1 : K) ^ (2 : ℕ) = 1 := by norm_num
      have h2 := congrArg NumberField.absLogHeight₁ h1
      rw [NumberField.absLogHeight₁, NumberField.absLogHeight₁,
        NumberField.absMulHeight₁_pow, Real.log_pow, Nat.cast_ofNat] at h2
      have h1_zero : Real.log (NumberField.absMulHeight₁ (1 : K)) = 0 :=
        NumberField.absLogHeight₁_one
      rw [NumberField.absLogHeight₁]
      linarith
    refine max_le (by linarith [Real.log_nonneg one_le_two, Real.pi_pos]) (max_le ?_ ?_)
    · calc ‖Complex.log (σ (-1 : K))‖ / (Module.finrank ℚ K : ℝ)
          ≤ (Real.log 2 + Real.pi) / 1 := div_le_div₀ (by positivity) hlog_neg1 zero_lt_one hdK
        _ ≤ Real.log 2 + Real.pi + 1 := by linarith
    · calc 1 / (Module.finrank ℚ K : ℝ) ≤ 1 / 1 :=
            div_le_div₀ zero_le_one le_rfl zero_lt_one hdK
        _ ≤ Real.log 2 + Real.pi + 1 := by linarith [Real.log_nonneg one_le_two, Real.pi_pos]
  have hCneg1_pos : 0 < Real.log 2 + Real.pi + 1 := by
    linarith [Real.log_nonneg one_le_two, Real.pi_pos]
  have hmod_neg1_nonneg : 0 ≤ NumberField.bakerModifiedHeight σ (-1 : K) :=
    NumberField.bakerModifiedHeight_nonneg _ _
  have hmod0_nonneg : 0 ≤ NumberField.bakerModifiedHeight σ α₀ :=
    NumberField.bakerModifiedHeight_nonneg _ _
  have hmod1_nonneg : 0 ≤ NumberField.bakerModifiedHeight σ α₁ :=
    NumberField.bakerModifiedHeight_nonneg _ _
  have h1 : NumberField.bakerWustholzConst 3 (Module.finrank ℚ K) *
        (NumberField.bakerModifiedHeight σ (-1 : K) *
          (NumberField.bakerModifiedHeight σ α₀ * NumberField.bakerModifiedHeight σ α₁)) ≤
      C_bw_deg * ((Real.log 2 + Real.pi + 1) * (C_z * (C_lam * logm))) :=
    mul_le_mul hC_le
      (mul_le_mul hmod_neg1 (mul_le_mul hmod0 hmod1 hmod1_nonneg hCz_pos.le)
        (mul_nonneg hmod0_nonneg hmod1_nonneg) hCneg1_pos.le)
      (mul_nonneg hmod_neg1_nonneg (mul_nonneg hmod0_nonneg hmod1_nonneg))
      hC_bw_deg_pos.le
  have hlog3_pos : 0 < Real.log 3 + 1 := by
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 3)]
  have h2 := mul_le_mul_of_nonneg_right h1 hlog3_pos.le
  have hbw_pos :
      0 ≤ C_bw_deg * ((Real.log 2 + Real.pi + 1) * (C_z * C_lam)) * (Real.log 3 + 1) := by
    positivity
  calc 1 + NumberField.bakerWustholzConst (2 + 1) (Module.finrank ℚ K) *
        (NumberField.bakerModifiedHeight σ (-1 : K) *
          (NumberField.bakerModifiedHeight σ α₀ * NumberField.bakerModifiedHeight σ α₁)) *
        (Real.log ((2 : ℕ) + 1) + 1)
      ≤ 1 + C_bw_deg * ((Real.log 2 + Real.pi + 1) * (C_z * (C_lam * logm))) *
          (Real.log 3 + 1) := by
        norm_num at h2 ⊢
        linarith
    _ = 1 + (C_bw_deg * ((Real.log 2 + Real.pi + 1) * (C_z * C_lam)) * (Real.log 3 + 1)) *
          logm := by ring
    _ ≤ max 1 logm +
          (C_bw_deg * ((Real.log 2 + Real.pi + 1) * (C_z * C_lam)) * (Real.log 3 + 1)) *
            max 1 logm := by
        gcongr
        · exact le_max_left 1 logm
        · exact le_max_right 1 logm
    _ = (1 + C_bw_deg * ((Real.log 2 + Real.pi + 1) * (C_z * C_lam)) * (Real.log 3 + 1)) *
          max 1 logm := by ring

/-- **Uniform Baker–Wüstholz lower bound**:
Under the hypotheses of Theorem 1.1 with rational $\delta = \log \|\beta\| / \log |\alpha|$,
whenever $-c_{10} \log m \le n - \delta m \le c_8$ and $\lambda_1$ is a root of the quadratic
$X^2 - \frac{A_1 \alpha^n}{B_1 r^m} X + \frac{\bar{B}_1}{B_1} = 0$ satisfying
$1/2 \le \|\lambda_1\| \le 2$ and $z^m / \lambda_1 \neq 1$, there is a uniform constant
$C_{\mathrm{bw}} > 0$ (independent of $n, m$) such that
$-C_{\mathrm{bw}} \log^2 m \le \log \|z^m / \lambda_1 - 1\|$ for all $m \ge M_{\mathrm{bw}}$. -/
theorem exists_baker_uniform_lower_bound {A₁ α c₈ c₁₀ : ℝ} {B₁ β : ℂ} {δ : ℚ}
    (hB₁_ne : B₁ ≠ 0) (hα_gt : 1 < |α|) (hβ_gt : 1 < ‖β‖)
    (hα_alg : IsAlgebraic ℚ (α : ℂ)) (hβ_alg : IsAlgebraic ℚ β)
    (hA₁_alg : IsAlgebraic ℚ (A₁ : ℂ)) (hB₁_alg : IsAlgebraic ℚ B₁)
    (hδ_eq : Real.log ‖β‖ / Real.log |α| = (δ : ℝ))
    (hc₈_pos : 0 < c₈) (hc₁₀_pos : 0 < c₁₀) :
    ∃ (C_bw : ℝ) (M_bw : ℕ),
      0 < C_bw ∧ 3 ≤ M_bw ∧
      ∀ (n m : ℕ), M_bw ≤ m →
        -c₁₀ * Real.log m ≤ (n : ℝ) - (δ : ℝ) * (m : ℝ) →
        (n : ℝ) - (δ : ℝ) * (m : ℝ) ≤ c₈ →
        ∀ lam₁ : ℂ,
          lam₁ ^ 2 - (((A₁ : ℂ) * (α : ℂ) ^ n) / (B₁ * (‖β‖ : ℂ) ^ m)) * lam₁ +
            (starRingEnd ℂ B₁ / B₁) = 0 →
          (1 / 2 : ℝ) ≤ ‖lam₁‖ → ‖lam₁‖ ≤ 2 →
          (β / (‖β‖ : ℂ)) ^ m / lam₁ ≠ 1 →
          -C_bw * (Real.log m) ^ 2 ≤ Real.log ‖(β / (‖β‖ : ℂ)) ^ m / lam₁ - 1‖ := by
  classical
  set r : ℝ := ‖β‖
  set z : ℂ := β / (r : ℂ)
  have hr_pos : 0 < r := zero_lt_one.trans hβ_gt
  have hz_norm : ‖z‖ = 1 := by
    dsimp only [z, r]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg β),
      div_self hr_pos.ne']
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz_norm]; exact one_ne_zero)
  have hr_alg : IsAlgebraic ℚ (r : ℂ) := isAlgebraic_norm_complex hβ_alg
  have hz_alg : IsAlgebraic ℚ z := isAlgebraic_div_complex hβ_alg hr_alg
  have hB₁c_alg : IsAlgebraic ℚ (starRingEnd ℂ B₁) := isAlgebraic_starRingEnd hB₁_alg
  have hβc_alg : IsAlgebraic ℚ (starRingEnd ℂ β) := isAlgebraic_starRingEnd hβ_alg
  let L₀ : IntermediateField ℚ ℂ :=
    IntermediateField.adjoin ℚ
      ({(A₁ : ℂ), (α : ℂ), β, starRingEnd ℂ β, B₁, starRingEnd ℂ B₁, z} : Set ℂ)
  have hfin_L₀ : FiniteDimensional ℚ L₀ := by
    refine IntermediateField.finiteDimensional_adjoin fun x hx ↦ ?_
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hA₁_alg.isIntegral
    · exact hα_alg.isIntegral
    · exact hβ_alg.isIntegral
    · exact hβc_alg.isIntegral
    · exact hB₁_alg.isIntegral
    · exact hB₁c_alg.isIntegral
    · exact hz_alg.isIntegral
  set d₀ : ℕ := Module.finrank ℚ L₀
  have hd₀_pos : 1 ≤ d₀ := Module.finrank_pos
  have hA₁_mem : (A₁ : ℂ) ∈ L₀ := IntermediateField.subset_adjoin ℚ _ (by simp)
  have hα_mem : (α : ℂ) ∈ L₀ := IntermediateField.subset_adjoin ℚ _ (by simp)
  have hβ_mem : β ∈ L₀ := IntermediateField.subset_adjoin ℚ _ (by simp)
  have hB₁_mem : B₁ ∈ L₀ := IntermediateField.subset_adjoin ℚ _ (by simp)
  have hB₁c_mem : starRingEnd ℂ B₁ ∈ L₀ := IntermediateField.subset_adjoin ℚ _ (by simp)
  have hz_mem : z ∈ L₀ := IntermediateField.subset_adjoin ℚ _ (by simp)
  have hr_mem : (r : ℂ) ∈ L₀ := by
    have heq : (r : ℂ) = β / z := by
      dsimp only [z]
      have hβ0 : β ≠ 0 := fun h0 ↦ by dsimp only [r] at hβ_gt; rw [h0, norm_zero] at hβ_gt; linarith
      have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      field_simp [hβ0, hr0]
    rw [heq]
    exact L₀.div_mem hβ_mem hz_mem
  let c₁₃ : ℝ :=
    NumberField.absLogHeight₁ ((A₁ : ℂ) / B₁) +
      NumberField.absLogHeight₁ (starRingEnd ℂ B₁ / B₁) + Real.log 2 + 1
  let c₁₄ : ℝ := (c₈ + c₁₀) * (NumberField.absLogHeight₁ ((|α| : ℝ) : ℂ) + 1)
  have hc₁₃_pos : 0 < c₁₃ := by
    dsimp only [c₁₃]
    have h1 : 0 ≤ NumberField.absLogHeight₁ ((A₁ : ℂ) / B₁) := absLogHeight₁_nonneg_local _
    have h2 : 0 ≤ NumberField.absLogHeight₁ (starRingEnd ℂ B₁ / B₁) :=
      absLogHeight₁_nonneg_local _
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    linarith
  have hc₁₄_pos : 0 < c₁₄ := by
    dsimp only [c₁₄]
    have h1 : 0 ≤ NumberField.absLogHeight₁ ((|α| : ℝ) : ℂ) := absLogHeight₁_nonneg_local _
    positivity
  let C_bw_deg : ℝ :=
    (Finset.Icc 1 (2 * d₀)).sup' (Finset.nonempty_Icc.mpr (by omega))
      (fun d ↦ NumberField.bakerWustholzConst 3 d)
  have hC_bw_deg_pos : 0 < C_bw_deg := by
    have hle : NumberField.bakerWustholzConst 3 1 ≤ C_bw_deg :=
      Finset.le_sup' (fun d ↦ NumberField.bakerWustholzConst 3 d)
        (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    exact (NumberField.bakerWustholzConst_pos (by norm_num) (by norm_num)).trans_le hle
  let C_z : ℝ := NumberField.absLogHeight₁ z + (Real.log 2 + Real.pi) + 1
  let C_lam : ℝ := c₁₄ + c₁₃ + (Real.log 2 + Real.pi) + 1
  let C_total : ℝ :=
    2 * (1 + C_bw_deg * ((Real.log 2 + Real.pi + 1) * (C_z * C_lam)) * (Real.log 3 + 1))
  have hCz_pos : 0 < C_z := by
    dsimp only [C_z]
    linarith [absLogHeight₁_nonneg_local z, Real.log_nonneg one_le_two, Real.pi_pos]
  have hClam_pos : 0 < C_lam := by
    dsimp only [C_lam]
    linarith [Real.log_nonneg one_le_two, Real.pi_pos]
  obtain ⟨M_e, hM_e⟩ := exists_nat_gt (Real.exp 1)
  refine ⟨C_total, max M_e 3, by dsimp only [C_total]; positivity, le_max_right _ _,
    fun n m hm hlow hhigh lam₁ hroot hlam₁_lo hlam₁_hi hratio_ne ↦ ?_⟩
  have hm_ge_e : Real.exp 1 ≤ (m : ℝ) :=
    hM_e.le.trans (Nat.cast_le.mpr (le_of_max_le_left hm))
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (Real.exp_pos 1) hm_ge_e
  have hlogm_ge1 : 1 ≤ Real.log (m : ℝ) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (m : ℝ) := Real.log_le_log (Real.exp_pos 1) hm_ge_e
  have hu_mem : ((A₁ : ℂ) * (α : ℂ) ^ n) / (B₁ * (r : ℂ) ^ m) ∈ L₀ :=
    L₀.div_mem (L₀.mul_mem hA₁_mem (L₀.pow_mem hα_mem n))
      (L₀.mul_mem hB₁_mem (L₀.pow_mem hr_mem m))
  have hw_mem : starRingEnd ℂ B₁ / B₁ ∈ L₀ := L₀.div_mem hB₁c_mem hB₁_mem
  obtain ⟨K, hfin_ℚK, hfinrank_K, hsub_L₀K, hlam₁_mem_K⟩ :=
    exists_quad_root_field_degree_le L₀ hu_mem hw_mem hroot
  let : NumberField K := {}
  let σ : K →+* ℂ := K.val
  let zK : K := ⟨z, hsub_L₀K z hz_mem⟩
  let lam₁K : K := ⟨lam₁, hlam₁_mem_K⟩
  have hzK_ne : zK ≠ 0 := fun h0 ↦ hz_ne (congrArg Subtype.val h0)
  have hlam₁K_ne : lam₁K ≠ 0 :=
    fun h0 ↦ (norm_ne_zero_iff.mp (by linarith)) (congrArg Subtype.val h0)
  let α_vec : Fin 2 → K := ![zK, lam₁K]
  let b_vec : Fin 2 → ℤ := ![(m : ℤ), -1]
  have hα_vec_ne : ∀ i : Fin 2, α_vec i ≠ 0 := by
    intro i
    fin_cases i
    · exact hzK_ne
    · exact hlam₁K_ne
  have hprod_eq : (∏ i : Fin 2, σ (α_vec i) ^ b_vec i) = z ^ m / lam₁ := by
    rw [Fin.prod_univ_two]
    simp [α_vec, b_vec, σ, zK, lam₁K, div_eq_mul_inv]
  have hprod_ne1 : (∏ i : Fin 2, σ (α_vec i) ^ b_vec i) ≠ 1 := by rwa [hprod_eq]
  have hBW := NumberField.bakerWustholz_norm_prod_zpow_sub_one σ α_vec hα_vec_ne b_vec hprod_ne1
  rw [hprod_eq] at hBW
  have hsup_eq : max (1 : ℝ) ((Finset.univ.sup fun i : Fin 2 ↦ (b_vec i).natAbs : ℕ) : ℝ) =
      (m : ℝ) := by
    have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    have hsup : Finset.univ.sup (fun i : Fin 2 ↦ (b_vec i).natAbs) = m := by
      rw [huniv, Finset.sup_insert, Finset.sup_singleton]
      simp only [b_vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Int.natAbs_natCast, Int.reduceNeg]
      omega
    rw [hsup]
    exact max_eq_right (by exact_mod_cast (by omega : 1 ≤ m))
  rw [hsup_eq] at hBW
  have hlog_BW :
      -NumberField.bakerWustholzMultConst σ α_vec * Real.log (Real.exp 1 * (m : ℝ)) ≤
        Real.log ‖z ^ m / lam₁ - 1‖ := by
    have hpos_lhs : 0 < (Real.exp 1 * (m : ℝ)) ^ (-NumberField.bakerWustholzMultConst σ α_vec) :=
      Real.rpow_pos_of_pos (mul_pos (Real.exp_pos 1) hm_pos) _
    have hlog := Real.log_le_log hpos_lhs hBW
    rw [Real.log_rpow (mul_pos (Real.exp_pos 1) hm_pos)] at hlog
    linarith
  have hlam₁_ht : NumberField.absLogHeight₁ lam₁ ≤ c₁₄ * Real.log m + c₁₃ :=
    quad_root_absLogHeight₁_le hα_gt hβ_gt hα_alg hβ_alg hA₁_alg hB₁_alg hδ_eq hc₈_pos hc₁₀_pos
      (le_of_max_le_right hm) hlow hhigh hroot
  have hdK : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.one_le_cast.mpr Module.finrank_pos
  have hmod0 : NumberField.bakerModifiedHeight σ (α_vec 0) ≤ C_z := by
    rw [NumberField.bakerModifiedHeight_def]
    have hlogz : ‖Complex.log (σ (α_vec 0))‖ ≤ Real.log 2 + Real.pi := by
      have h1 : σ (α_vec 0) = z := rfl
      rw [h1]
      exact norm_complex_log_le_of_bounds (by linarith [hz_norm]) (by linarith [hz_norm])
    have hht0 : NumberField.absLogHeight₁ (α_vec 0) = NumberField.absLogHeight₁ z :=
      (NumberField.absLogHeight₁_map σ (α_vec 0)).symm
    rw [hht0]
    dsimp only [C_z]
    refine max_le (by linarith [Real.log_nonneg one_le_two, Real.pi_pos]) (max_le ?_ ?_)
    · calc ‖Complex.log (σ (α_vec 0))‖ / (Module.finrank ℚ K : ℝ)
          ≤ (Real.log 2 + Real.pi) / 1 := div_le_div₀ (by positivity) hlogz zero_lt_one hdK
        _ ≤ NumberField.absLogHeight₁ z + (Real.log 2 + Real.pi) + 1 := by
            linarith [absLogHeight₁_nonneg_local z]
    · calc 1 / (Module.finrank ℚ K : ℝ) ≤ 1 / 1 :=
            div_le_div₀ zero_le_one le_rfl zero_lt_one hdK
        _ ≤ NumberField.absLogHeight₁ z + (Real.log 2 + Real.pi) + 1 := by
            linarith [absLogHeight₁_nonneg_local z, Real.log_nonneg one_le_two, Real.pi_pos]
  have hmod1 : NumberField.bakerModifiedHeight σ (α_vec 1) ≤ C_lam * Real.log m := by
    rw [NumberField.bakerModifiedHeight_def]
    have hloglam : ‖Complex.log (σ (α_vec 1))‖ ≤ Real.log 2 + Real.pi := by
      have h1 : σ (α_vec 1) = lam₁ := rfl
      rw [h1]
      exact norm_complex_log_le_of_bounds hlam₁_lo hlam₁_hi
    have hht1 : NumberField.absLogHeight₁ (α_vec 1) = NumberField.absLogHeight₁ lam₁ :=
      (NumberField.absLogHeight₁_map σ (α_vec 1)).symm
    rw [hht1]
    dsimp only [C_lam]
    have h1_le_logm : (1 : ℝ) ≤ Real.log m := hlogm_ge1
    refine max_le ?_ (max_le ?_ ?_)
    · calc NumberField.absLogHeight₁ lam₁
          ≤ c₁₄ * Real.log m + c₁₃ * 1 := by linarith
        _ ≤ c₁₄ * Real.log m + c₁₃ * Real.log m := by gcongr
        _ ≤ (c₁₄ + c₁₃ + (Real.log 2 + Real.pi) + 1) * Real.log m := by
            have : 0 ≤ (Real.log 2 + Real.pi + 1) * Real.log m := by positivity
            linarith
    · calc ‖Complex.log (σ (α_vec 1))‖ / (Module.finrank ℚ K : ℝ)
          ≤ (Real.log 2 + Real.pi) / 1 := div_le_div₀ (by positivity) hloglam zero_lt_one hdK
        _ = (Real.log 2 + Real.pi) * 1 := by ring
        _ ≤ (Real.log 2 + Real.pi) * Real.log m := by gcongr
        _ ≤ (c₁₄ + c₁₃ + (Real.log 2 + Real.pi) + 1) * Real.log m := by
            have : 0 ≤ (c₁₄ + c₁₃ + 1) * Real.log m := by positivity
            linarith
    · calc 1 / (Module.finrank ℚ K : ℝ) ≤ 1 / 1 :=
            div_le_div₀ zero_le_one le_rfl zero_lt_one hdK
        _ = 1 * 1 := by ring
        _ ≤ 1 * Real.log m := by gcongr
        _ ≤ (c₁₄ + c₁₃ + (Real.log 2 + Real.pi) + 1) * Real.log m := by
            have : 0 ≤ (c₁₄ + c₁₃ + (Real.log 2 + Real.pi)) * Real.log m := by positivity
            linarith
  have hC_le : NumberField.bakerWustholzConst 3 (Module.finrank ℚ K) ≤ C_bw_deg :=
    Finset.le_sup' (fun d ↦ NumberField.bakerWustholzConst 3 d)
      (Finset.mem_Icc.mpr ⟨Module.finrank_pos, hfinrank_K⟩)
  have hmult_le :
      NumberField.bakerWustholzMultConst σ α_vec ≤
        (1 + C_bw_deg * ((Real.log 2 + Real.pi + 1) * (C_z * C_lam)) * (Real.log 3 + 1)) *
          Real.log m := by
    have h := bakerWustholzMultConst_two_le σ (α_vec 0) (α_vec 1)
      hC_bw_deg_pos hCz_pos hClam_pos hC_le hmod0 hmod1
    rwa [max_eq_right hlogm_ge1] at h
  have hlog_em : Real.log (Real.exp 1 * (m : ℝ)) ≤ 2 * Real.log m := by
    have hem : Real.exp 1 * (m : ℝ) ≤ (m : ℝ) ^ 2 := by
      calc Real.exp 1 * (m : ℝ) ≤ (m : ℝ) * (m : ℝ) :=
            mul_le_mul_of_nonneg_right hm_ge_e hm_pos.le
        _ = (m : ℝ) ^ 2 := (sq _).symm
    calc Real.log (Real.exp 1 * (m : ℝ))
        ≤ Real.log ((m : ℝ) ^ 2) := Real.log_le_log (mul_pos (Real.exp_pos 1) hm_pos) hem
      _ = 2 * Real.log m := by rw [Real.log_pow]; ring
  have hmult_nonneg : 0 ≤ NumberField.bakerWustholzMultConst σ α_vec :=
    bakerWustholzMultConst_nonneg_local _ _
  have hlog_em_nonneg : 0 ≤ Real.log (Real.exp 1 * (m : ℝ)) := by
    refine Real.log_nonneg ?_
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ Real.exp 1 * (m : ℝ) :=
          mul_le_mul (Real.one_le_exp zero_le_one) (by linarith [Real.one_le_exp zero_le_one])
            zero_le_one (Real.exp_pos 1).le
  have hfinal :
      -C_total * (Real.log m) ^ 2 ≤
        -NumberField.bakerWustholzMultConst σ α_vec * Real.log (Real.exp 1 * (m : ℝ)) := by
    have h1 : NumberField.bakerWustholzMultConst σ α_vec * Real.log (Real.exp 1 * (m : ℝ)) ≤
        ((1 + C_bw_deg * ((Real.log 2 + Real.pi + 1) * (C_z * C_lam)) * (Real.log 3 + 1)) *
          Real.log m) * (2 * Real.log m) :=
      mul_le_mul hmult_le hlog_em hlog_em_nonneg (by positivity)
    dsimp only [C_total]
    linarith
  exact hfinal.trans hlog_BW

end Papers.arxiv_2111_11081
