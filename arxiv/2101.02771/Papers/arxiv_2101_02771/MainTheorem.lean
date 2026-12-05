/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Farmer, "Strong multiplicity one
   for the Selberg class", arXiv:2101.02771, https://arxiv.org/abs/2101.02771, DOI:
   https://doi.org/10.1112/mtk.12093. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_02771.DegreeEquality

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.NumberTheory.LSeries.Injectivity

/-!
# Strong Multiplicity One for the Selberg Class

Main theorem of Michael Farmer, *"Strong multiplicity one for the Selberg class"*
(`arXiv:2101.02771`, Theorem 1.1 and Section 3, eq. (13)–(17)), proved under standard Lean
axioms:

1. **Vanishing of generalized von Mangoldt differences** (`vonMangoldtDiff_eq_zero`):
   under thin-prime agreement ($a_F(p) = a_G(p)$ for $p \notin E$ with
   $\#\{p \in E : p \le x\} \ll x^{1/2 - \delta}$) and either hypothesis (i)
   (`HasZeroCoincidenceBound`) or hypothesis (ii) (`HasPrimeSquareMeanBound`),
   $\Lambda_F(m) = \Lambda_G(m)$ for all $m \in \mathbb{N}$ via the variable-smoothness
   explicit-formula contradiction with $W \ge 4$, $\varepsilon = 1/(2W^2)$,
   $\mu = \lfloor (W/2)\log\rho(T) \rfloor$, and $L = 2W\mu\rho(T)$.
2. **Strong multiplicity one** (`strong_multiplicity_one`,
   `coeff_prime_eq_iff_logDerivCoeff_eq`, `funVal_eq_of_continuousAt_of_thin_prime_agree`,
   `strong_multiplicity_one_hypotheses_nonvacuous`): $F$ and $G$ have identical Euler-product
   coefficients $b_F = b_G$, identical Dirichlet coefficients $a_F(n) = a_G(n)$ ($n \ge 1$), equal
   pole orders $m_F = m_G$, equal degrees $d_F = d_G$, identical half-plane values $F(s) = G(s)$
   for $\mathrm{Re}(s) > 1$, identical entire desingularized continuations
   $(s - 1)^{m_F} F(s) = (s - 1)^{m_G} G(s)$ on $\mathbb{C}$, and identical values at all common
   continuity points.

## Main declarations

- `Papers.«arxiv-2101.02771».vonMangoldtDiff_eq_zero`
- `Papers.«arxiv-2101.02771».coeff_prime_eq_iff_logDerivCoeff_eq`
- `Papers.«arxiv-2101.02771».strong_multiplicity_one`
- `Papers.«arxiv-2101.02771».funVal_eq_of_continuousAt_of_thin_prime_agree`
- `Papers.«arxiv-2101.02771».strong_multiplicity_one_hypotheses_nonvacuous`

## Source correspondence

- `main.tex` (`arXiv:2101.02771`):
  - Section 1.3 (Theorem 1.1, eq. (1), (i), (ii)): `coeff_prime_eq_iff_logDerivCoeff_eq`,
    `strong_multiplicity_one`, `funVal_eq_of_continuousAt_of_thin_prime_agree`.
  - Section 3 (eq. (13)–(17)): `vonMangoldtDiff_eq_zero`.
-/

public section

namespace Papers.arxiv_2101_02771

open Complex Filter MeasureTheory Set Topology SelbergClass

noncomputable section

/-! ### 1. Elementary Growth and Decomposition Estimates -/

private lemma log_le_inv_mul_rpow_pos {x α : ℝ} (hx : 0 < x) (hα : 0 < α) :
    Real.log x ≤ (1 / α) * x ^ α := by
  have h1 : α * Real.log x ≤ x ^ α := by
    rw [← Real.log_rpow hx]
    exact (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx α)).trans (by linarith)
  calc Real.log x = (1 / α) * (α * Real.log x) := by field_simp [hα.ne']
    _ ≤ (1 / α) * x ^ α := mul_le_mul_of_nonneg_left h1 (by positivity)

private lemma mul_rpow_neg_quarter_le {A u B : ℝ} (hA : 0 ≤ A) (hu : 0 < u) (hB : 0 < B)
    (hle : (A / B) ^ 4 ≤ u) :
    A * u ^ (-(1 / 4 : ℝ)) ≤ B := by
  have h1 : A / B ≤ u ^ (1 / 4 : ℝ) := by
    calc A / B = ((A / B) ^ 4) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ u ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hle (by positivity)
  have h2 : A ≤ B * u ^ (1 / 4 : ℝ) := (div_le_iff₀' hB).mp h1
  calc A * u ^ (-(1 / 4 : ℝ)) ≤ (B * u ^ (1 / 4 : ℝ)) * u ^ (-(1 / 4 : ℝ)) := by
        gcongr
    _ = B * (u ^ (1 / 4 : ℝ) * u ^ (-(1 / 4 : ℝ))) := by ring
    _ = B := by rw [← Real.rpow_add hu, add_neg_cancel, Real.rpow_zero, mul_one]

private lemma div_sqrt_le {A u B : ℝ} (hA : 0 ≤ A) (hu : 0 < u) (hB : 0 < B)
    (hle : (A / B) ^ 2 ≤ u) :
    A / Real.sqrt u ≤ B := by
  have h1 : A / B ≤ Real.sqrt u := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ A / B)]
    exact Real.sqrt_le_sqrt hle
  have hsq : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  rw [div_le_iff₀ hsq]
  rw [div_le_iff₀' hB] at h1
  linarith only [h1]

private lemma mul_sqrt_le_mul {A T B : ℝ} (hA : 0 ≤ A) (hT : 0 < T) (hB : 0 < B)
    (hle : (A / B) ^ 2 ≤ T) :
    A * Real.sqrt T ≤ B * T := by
  have h1 : A / B ≤ Real.sqrt T := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ A / B)]
    exact Real.sqrt_le_sqrt hle
  have h2 : A ≤ B * Real.sqrt T := (div_le_iff₀' hB).mp h1
  calc A * Real.sqrt T ≤ (B * Real.sqrt T) * Real.sqrt T := by gcongr
    _ = B * (Real.sqrt T * Real.sqrt T) := by ring
    _ = B * T := by rw [Real.mul_self_sqrt hT.le]

private lemma rhoBound_bounds (isCase1 : Bool) {T : ℝ} (hlogT : 4 ≤ Real.log T) :
    (1 / 2) * Real.sqrt (Real.log T) ≤ rhoBound isCase1 T ∧ rhoBound isCase1 T ≤ Real.log T := by
  let u : ℝ := Real.log T
  have hu_pos : 0 < u := by linarith only [hlogT]
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hlog4 : (1.38 : ℝ) < Real.log 4 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast; linarith only [hlog2]
  have hlog_u_ge1 : 1 ≤ Real.log u :=
    (by linarith only [hlog4] : (1 : ℝ) ≤ Real.log 4).trans (Real.log_le_log (by norm_num) hlogT)
  have hlog_u_le : Real.log u ≤ 2 * Real.sqrt u := by
    have h := log_le_inv_mul_rpow_pos hu_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [Real.sqrt_eq_rpow]; norm_num at h ⊢; exact h
  cases isCase1
  · rw [rhoBound_def]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hsq_le : Real.sqrt u ≤ u := by
      have hsq_le_sq : Real.sqrt u ^ 2 ≤ u ^ 2 := by
        rw [Real.sq_sqrt hu_pos.le]
        calc u = 1 * u := (one_mul _).symm
          _ ≤ u * u := mul_le_mul_of_nonneg_right (by linarith only [hlogT]) hu_pos.le
          _ = u ^ 2 := (sq u).symm
      nlinarith only [hsq_le_sq, Real.sqrt_nonneg u, hu_pos]
    have hhalf : (1 / 2) * Real.sqrt u ≤ u := by
      linarith only [hsq_le, Real.sqrt_nonneg u]
    exact ⟨hhalf, le_rfl⟩
  · rw [rhoBound_def]; simp only [↓reduceIte]
    refine ⟨?_, div_le_self hu_pos.le hlog_u_ge1⟩
    rw [le_div_iff₀ (by linarith only [hlog_u_ge1])]
    calc (1 / 2) * Real.sqrt u * Real.log u
        ≤ (1 / 2) * Real.sqrt u * (2 * Real.sqrt u) :=
          mul_le_mul_of_nonneg_left hlog_u_le (by positivity)
      _ = Real.sqrt u * Real.sqrt u := by ring
      _ = u := Real.mul_self_sqrt hu_pos.le

private lemma auxGrowth_le_sqrt (isCase1 : Bool) {W T : ℝ} (hW : 4 ≤ W) (hT : 16 ≤ T)
    (hlogT : 16 ≤ Real.log T) {μ : ℕ} (hμ : 3 ≤ μ)
    (hμ_le : (μ : ℝ) ≤ (W / 2) * Real.log (rhoBound isCase1 T)) :
    auxGrowth isCase1 (1 / (2 * W ^ 2)) (2 * W * (μ : ℝ) * rhoBound isCase1 T) ≤
      Real.sqrt T := by
  have hT_pos : 0 < T := by linarith only [hT]
  have hW_pos : 0 < W := by linarith only [hW]
  obtain ⟨hrho_lb, _⟩ := rhoBound_bounds isCase1 (by linarith only [hlogT])
  have hsq16 : (4 : ℝ) ≤ Real.sqrt (Real.log T) := by
    calc (4 : ℝ) = Real.sqrt (4 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ = Real.sqrt 16 := by norm_num
      _ ≤ Real.sqrt (Real.log T) := Real.sqrt_le_sqrt hlogT
  have hrho_ge2 : 2 ≤ rhoBound isCase1 T := by linarith only [hrho_lb, hsq16]
  have hrho_pos : 0 < rhoBound isCase1 T := by linarith only [hrho_ge2]
  let ε : ℝ := 1 / (2 * W ^ 2)
  let L : ℝ := 2 * W * (μ : ℝ) * rhoBound isCase1 T
  have hεL_le : ε * L ≤ (1 / 2) * Real.log (rhoBound isCase1 T) * rhoBound isCase1 T := by
    have heq : ε * L = ((μ : ℝ) / W) * rhoBound isCase1 T := by
      dsimp only [ε, L]; field_simp [hW_pos.ne']
    rw [heq]
    have hdiv : (μ : ℝ) / W ≤ (1 / 2) * Real.log (rhoBound isCase1 T) := by
      rw [div_le_iff₀ hW_pos]; linarith only [hμ_le]
    exact mul_le_mul_of_nonneg_right hdiv hrho_pos.le
  have hexp_sqrt : Real.exp ((1 / 2) * Real.log T) = Real.sqrt T := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hT_pos, mul_comm]
  rw [← hexp_sqrt, auxGrowth_def]
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hlog16 : (2.76 : ℝ) < Real.log 16 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
    push_cast; linarith only [hlog2]
  have hlog_u_gt1 : 1 < Real.log (Real.log T) :=
    (by linarith only [hlog16] : (1 : ℝ) < Real.log 16).trans_le
      (Real.log_le_log (by norm_num) hlogT)
  cases isCase1
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine Real.exp_le_exp.mpr ?_
    have hrho_eq : rhoBound false T = Real.log T := by
      rw [rhoBound_def]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hrho_eq] at hεL_le ⊢
    have hL_ge : Real.log T ≤ L := by
      dsimp only [L]; rw [hrho_eq]
      have hμ_ge : (3 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ
      have h2Wμ : 1 ≤ 2 * W * (μ : ℝ) := by nlinarith only [hW, hμ_ge]
      calc Real.log T = 1 * Real.log T := (one_mul _).symm
        _ ≤ (2 * W * (μ : ℝ)) * Real.log T :=
            mul_le_mul_of_nonneg_right h2Wμ (by linarith only [hlogT])
    have hlogL : Real.log (Real.log T) ≤ Real.log L :=
      Real.log_le_log (by linarith only [hlogT]) hL_ge
    calc ε * L / Real.log L
        ≤ ε * L / Real.log (Real.log T) :=
          div_le_div_of_nonneg_left (by dsimp only [ε, L]; positivity)
            (by linarith only [hlog_u_gt1]) hlogL
      _ ≤ ((1 / 2) * Real.log (Real.log T) * Real.log T) / Real.log (Real.log T) :=
          div_le_div_of_nonneg_right hεL_le (by linarith only [hlog_u_gt1])
      _ = (1 / 2) * Real.log T := by
          field_simp [(by linarith only [hlog_u_gt1] : Real.log (Real.log T) ≠ 0)]
  · simp only [↓reduceIte]
    refine Real.exp_le_exp.mpr ?_
    have hrho_eq : rhoBound true T = Real.log T / Real.log (Real.log T) := by
      rw [rhoBound_def]; simp only [↓reduceIte]
    have hlog_log_u_pos : 0 < Real.log (Real.log (Real.log T)) := Real.log_pos hlog_u_gt1
    have hlog_rho : Real.log (rhoBound true T) ≤ Real.log (Real.log T) := by
      rw [hrho_eq, Real.log_div (by linarith only [hlogT]) (by linarith only [hlog_u_gt1])]
      linarith only [hlog_log_u_pos]
    calc ε * L
        ≤ (1 / 2) * Real.log (rhoBound true T) * rhoBound true T := hεL_le
      _ ≤ (1 / 2) * Real.log (Real.log T) * (Real.log T / Real.log (Real.log T)) := by
          rw [← hrho_eq]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlog_rho (by norm_num)) hrho_pos.le
      _ = (1 / 2) * Real.log T := by
          field_simp [(by linarith only [hlog_u_gt1] : Real.log (Real.log T) ≠ 0)]

private lemma mu_rpow_mu_le_sqrt {W T : ℝ} (hW : 4 ≤ W) (hT : 16 ≤ T)
    (hlogT : 16 ≤ Real.log T) (hu_ge : (4 * W * (2 + Real.log W)) ^ 2 ≤ Real.log T)
    {μ : ℕ} (hμ : 3 ≤ μ) (hμ_le : (μ : ℝ) ≤ (W / 2) * Real.log (Real.log T)) :
    (μ : ℝ) ^ (μ : ℝ) ≤ Real.sqrt T := by
  have hT_pos : 0 < T := by linarith only [hT]
  let u : ℝ := Real.log T
  have hu_pos : 0 < u := by linarith only [hlogT]
  have hμ_pos : (0 : ℝ) < (μ : ℝ) := by exact_mod_cast (by omega : 0 < μ)
  have hμ_ge1 : (1 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast (by omega : 1 ≤ μ)
  have hlog_u_le : Real.log u ≤ 4 * u ^ (1 / 4 : ℝ) :=
    log_le_inv_mul_rpow_pos hu_pos (by norm_num : (0 : ℝ) < 1 / 4) |>.trans_eq (by ring)
  have hμ_u14 : (μ : ℝ) ≤ 2 * W * u ^ (1 / 4 : ℝ) := by
    calc (μ : ℝ) ≤ (W / 2) * Real.log u := hμ_le
      _ ≤ (W / 2) * (4 * u ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_u_le (by linarith only [hW])
      _ = 2 * W * u ^ (1 / 4 : ℝ) := by ring
  have hu14_ge1 : 1 ≤ u ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith only [hlogT]) (by norm_num)
  have hlog_μ_le : Real.log (μ : ℝ) ≤ 1 + Real.log W + u ^ (1 / 4 : ℝ) := by
    have hW_pos : 0 < W := by linarith only [hW]
    have hlog2 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
    calc Real.log (μ : ℝ)
        ≤ Real.log (2 * W * u ^ (1 / 4 : ℝ)) := Real.log_le_log hμ_pos hμ_u14
      _ = Real.log 2 + Real.log W + Real.log (u ^ (1 / 4 : ℝ)) := by
          rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hu_pos _).ne',
            Real.log_mul two_ne_zero hW_pos.ne']
      _ ≤ 1 + Real.log W + u ^ (1 / 4 : ℝ) := by
          have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu_pos (1 / 4 : ℝ))
          linarith only [hlog2, this]
  have hu14_sq : u ^ (1 / 4 : ℝ) * u ^ (1 / 4 : ℝ) = u ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hu_pos]; congr 1; norm_num
  have hu12_le : Real.sqrt u ≤ u ^ (1 / 2 : ℝ) := (Real.sqrt_eq_rpow u).le
  have h2W_le : 4 * W * (2 + Real.log W) ≤ u ^ (1 / 2 : ℝ) := by
    have hlogW_nn : 0 ≤ Real.log W := Real.log_nonneg (by linarith only [hW])
    have hsqrt_le : 4 * W * (2 + Real.log W) ≤ Real.sqrt u := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * W * (2 + Real.log W))]
      exact Real.sqrt_le_sqrt hu_ge
    exact hsqrt_le.trans hu12_le
  have hμ_logμ : Real.log (μ : ℝ) * (μ : ℝ) ≤ (1 / 2) * u := by
    have hlogμ_nn : 0 ≤ Real.log (μ : ℝ) := Real.log_nonneg hμ_ge1
    have hlogW_nn : 0 ≤ Real.log W := Real.log_nonneg (by linarith only [hW])
    have hu_eq : u = u ^ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hu_pos]; norm_num
    have hu14_le12 : u ^ (1 / 4 : ℝ) ≤ u ^ (1 / 2 : ℝ) := by
      calc u ^ (1 / 4 : ℝ) = 1 * u ^ (1 / 4 : ℝ) := (one_mul _).symm
        _ ≤ u ^ (1 / 4 : ℝ) * u ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_right hu14_ge1 (Real.rpow_nonneg hu_pos.le _)
        _ = u ^ (1 / 2 : ℝ) := hu14_sq
    calc Real.log (μ : ℝ) * (μ : ℝ)
        = (μ : ℝ) * Real.log (μ : ℝ) := mul_comm _ _
      _ ≤ (2 * W * u ^ (1 / 4 : ℝ)) * (1 + Real.log W + u ^ (1 / 4 : ℝ)) :=
          mul_le_mul hμ_u14 hlog_μ_le hlogμ_nn (by positivity)
      _ = 2 * W * ((1 + Real.log W) * u ^ (1 / 4 : ℝ) + u ^ (1 / 2 : ℝ)) := by
          rw [← hu14_sq]; ring
      _ ≤ 2 * W * ((1 + Real.log W) * u ^ (1 / 2 : ℝ) + u ^ (1 / 2 : ℝ)) := by
          gcongr
      _ = (1 / 2) * (4 * W * (2 + Real.log W)) * u ^ (1 / 2 : ℝ) := by ring
      _ ≤ (1 / 2) * u ^ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ) := by gcongr
      _ = (1 / 2) * u := by rw [mul_assoc, ← hu_eq]
  rw [Real.rpow_def_of_pos hμ_pos, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hT_pos, mul_comm u]
  exact Real.exp_le_exp.mpr hμ_logμ

private lemma vonMangoldtDiff_main_ineq {F G : SelbergLFunction}
    (hF : F.IsSelbergClass) (hG : G.IsSelbergClass) {E : Set ℕ} {δ : ℝ}
    (hE : IsThinPrimeSet E δ) (hagree : ∀ p : ℕ, p.Prime → p ∉ E → F.coeff p = G.coeff p)
    (isCase1 : Bool) {T L W : ℝ} {μ m : ℕ} (hT : 16 ≤ T) (hL : 4 ≤ L) (hμ : 3 ≤ μ)
    (hm : 2 ≤ m) :
    let badSet := badZeroSet F G T W (rhoBound isCase1 T)
    let goodSet := Set.Icc T (2 * T) \ badSet
    T * (‖vonMangoldtDiff F G m‖ / Real.sqrt (m : ℝ)) *
        farmerKernel (μ : ℝ) (Real.log (m : ℝ) / L) ≤
      ‖(∫ t in T..(2 * T), (L : ℂ) * (m : ℂ) ^ (Complex.I * (t : ℂ)) *
          (dirichletTerm F t L (μ : ℝ) - dirichletTerm G t L (μ : ℝ))) -
        (T : ℂ) * (vonMangoldtDiff F G m / ((m : ℂ) ^ ((1 / 2 : ℂ)))) *
          (farmerKernel (μ : ℝ) (Real.log (m : ℝ) / L) : ℂ)‖ +
      (∫ t in badSet,
        ‖(L : ℂ) * (dirichletTerm F t L (μ : ℝ) - dirichletTerm G t L (μ : ℝ))‖) +
      ‖∫ t in T..(2 * T), (L : ℂ) * (m : ℂ) ^ (Complex.I * (t : ℂ)) *
          (archimedeanTerm F t L (μ : ℝ) - archimedeanTerm G t L (μ : ℝ))‖ +
      (∫ t in badSet,
        ‖(L : ℂ) * (archimedeanTerm F t L (μ : ℝ) - archimedeanTerm G t L (μ : ℝ))‖) +
      (L * ∫ t in goodSet, ‖zeroSumTerm F t L (μ : ℝ) - zeroSumTerm G t L (μ : ℝ)‖) := by
  intro badSet goodSet
  have hT_pos : 0 < T := by linarith only [hT]
  have hL_pos : 0 < L := by linarith only [hL]
  have hμ_real : (3 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbad_sub : badSet ⊆ Set.Icc T (2 * T) := badZeroSet_subset_Icc F G T W (rhoBound isCase1 T)
  have hbad_meas : MeasurableSet badSet := measurableSet_badZeroSet hF hG T W (rhoBound isCase1 T)
  have hgood_meas : MeasurableSet goodSet := measurableSet_Icc.diff hbad_meas
  have hdisj : Disjoint goodSet badSet := disjoint_sdiff_self_left
  have hunion : goodSet ∪ badSet = Set.Icc T (2 * T) := Set.sdiff_union_of_subset hbad_sub
  have hm_unit : ∀ t : ℝ, ‖(m : ℂ) ^ (Complex.I * (t : ℂ))‖ = 1 := fun t ↦ by
    rw [Complex.cpow_def_of_ne_zero hm0, ← Complex.ofReal_natCast,
      ← Complex.ofReal_log (Nat.cast_nonneg m),
      show ((Real.log (m : ℝ) : ℝ) : ℂ) * (Complex.I * (t : ℂ)) =
        Complex.I * ((Real.log (m : ℝ) * t : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_I_mul_ofReal]
  have hm_half : ‖(m : ℂ) ^ (1 / 2 : ℂ)‖ = Real.sqrt (m : ℝ) := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hm_pos, Real.sqrt_eq_rpow]
    norm_num
  let f_osc : ℝ → ℂ := fun t ↦ (L : ℂ) * (m : ℂ) ^ (Complex.I * (t : ℂ))
  let f_D : ℝ → ℂ := fun t ↦ f_osc t * (dirichletTerm F t L (μ : ℝ) - dirichletTerm G t L (μ : ℝ))
  let f_H : ℝ → ℂ :=
    fun t ↦ f_osc t * (archimedeanTerm F t L (μ : ℝ) - archimedeanTerm G t L (μ : ℝ))
  let f_Z : ℝ → ℂ := fun t ↦ f_osc t * (zeroSumTerm F t L (μ : ℝ) - zeroSumTerm G t L (μ : ℝ))
  have hcont_osc : Continuous f_osc := by
    refine continuous_const.mul ?_
    have hcp : (fun t : ℝ ↦ (m : ℂ) ^ (Complex.I * (t : ℂ))) =
        fun t : ℝ ↦ Complex.exp (Complex.log (m : ℂ) * (Complex.I * (t : ℂ))) :=
      funext fun t ↦ Complex.cpow_def_of_ne_zero hm0 _
    rw [hcp]; fun_prop
  have hcont_D : Continuous f_D :=
    hcont_osc.mul
      ((continuous_dirichletTerm F hL (μ : ℝ)).sub (continuous_dirichletTerm G hL (μ : ℝ)))
  have hcont_H : ContinuousOn f_H (Set.Icc T (2 * T)) :=
    hcont_osc.continuousOn.mul
      ((continuousOn_archimedeanTerm hF hT_pos.le hL_pos hμ).sub
        (continuousOn_archimedeanTerm hG hT_pos.le hL_pos hμ))
  have hcont_Z : ContinuousOn f_Z (Set.Icc T (2 * T)) :=
    hcont_osc.continuousOn.mul (continuousOn_zeroSumTerm_sub hF hG hE hagree hT_pos.le hL hμ)
  have hD_int_good : IntegrableOn f_D goodSet :=
    hcont_D.continuousOn.integrableOn_Icc.mono_set Set.sdiff_subset
  have hD_int_bad : IntegrableOn f_D badSet :=
    hcont_D.continuousOn.integrableOn_Icc.mono_set hbad_sub
  have hH_int_good : IntegrableOn f_H goodSet := hcont_H.integrableOn_Icc.mono_set Set.sdiff_subset
  have hH_int_bad : IntegrableOn f_H badSet := hcont_H.integrableOn_Icc.mono_set hbad_sub
  have hZ_int_good : IntegrableOn f_Z goodSet := hcont_Z.integrableOn_Icc.mono_set Set.sdiff_subset
  have hsplit_D : ∫ t in T..(2 * T), f_D t = (∫ t in goodSet, f_D t) + ∫ t in badSet, f_D t := by
    rw [intervalIntegral.integral_of_le (by linarith only [hT_pos]), ← integral_Icc_eq_integral_Ioc,
      ← hunion, setIntegral_union hdisj hbad_meas hD_int_good hD_int_bad]
  have hsplit_H : ∫ t in T..(2 * T), f_H t = (∫ t in goodSet, f_H t) + ∫ t in badSet, f_H t := by
    rw [intervalIntegral.integral_of_le (by linarith only [hT_pos]), ← integral_Icc_eq_integral_Ioc,
      ← hunion, setIntegral_union hdisj hbad_meas hH_int_good hH_int_bad]
  have hgood_rel : ∫ t in goodSet, f_D t = (∫ t in goodSet, f_H t) - ∫ t in goodSet, f_Z t := by
    rw [← integral_sub hH_int_good hZ_int_good]
    refine setIntegral_congr_fun hgood_meas fun t _ ↦ ?_
    dsimp only [f_D, f_H, f_Z]
    have hrel := zeroSumTerm_sub_eq hF hG hE hagree t hL_pos hμ_real
    linear_combination f_osc t * hrel
  let target : ℂ := (T : ℂ) * (vonMangoldtDiff F G m / ((m : ℂ) ^ ((1 / 2 : ℂ)))) *
    (farmerKernel (μ : ℝ) (Real.log (m : ℝ) / L) : ℂ)
  have htarget_eq : target = -((∫ t in T..(2 * T), f_D t) - target) +
      ((∫ t in badSet, f_D t) + ((∫ t in T..(2 * T), f_H t) - ∫ t in badSet, f_H t) -
        ∫ t in goodSet, f_Z t) := by
    have hgood_H : ∫ t in goodSet, f_H t = (∫ t in T..(2 * T), f_H t) - ∫ t in badSet, f_H t := by
      linear_combination -hsplit_H
    rw [hsplit_D, hgood_rel, hgood_H]; ring
  have hnorm_target : ‖target‖ = T * (‖vonMangoldtDiff F G m‖ / Real.sqrt (m : ℝ)) *
      farmerKernel (μ : ℝ) (Real.log (m : ℝ) / L) := by
    dsimp only [target]
    rw [norm_mul, norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hT_pos.le, hm_half, Real.norm_of_nonneg (farmerKernel_nonneg hμ_real _)]
  have hnorm_fD : ∫ t in badSet, ‖f_D t‖ =
      ∫ t in badSet, ‖(L : ℂ) * (dirichletTerm F t L (μ : ℝ) - dirichletTerm G t L (μ : ℝ))‖ := by
    refine setIntegral_congr_fun hbad_meas fun t _ ↦ ?_
    dsimp only [f_D, f_osc]; rw [mul_assoc, norm_mul, norm_mul, hm_unit, one_mul, ← norm_mul]
  have hnorm_fH : ∫ t in badSet, ‖f_H t‖ =
      ∫ t in badSet,
        ‖(L : ℂ) * (archimedeanTerm F t L (μ : ℝ) - archimedeanTerm G t L (μ : ℝ))‖ := by
    refine setIntegral_congr_fun hbad_meas fun t _ ↦ ?_
    dsimp only [f_H, f_osc]; rw [mul_assoc, norm_mul, norm_mul, hm_unit, one_mul, ← norm_mul]
  have hnorm_fZ : ∫ t in goodSet, ‖f_Z t‖ =
      L * ∫ t in goodSet, ‖zeroSumTerm F t L (μ : ℝ) - zeroSumTerm G t L (μ : ℝ)‖ := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hgood_meas fun t _ ↦ ?_
    dsimp only [f_Z, f_osc]
    rw [mul_assoc, norm_mul, norm_mul, hm_unit, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hL_pos.le]
  have hnorm_tri :
      ‖-((∫ t in T..(2 * T), f_D t) - target) +
          ((∫ t in badSet, f_D t) + ((∫ t in T..(2 * T), f_H t) - ∫ t in badSet, f_H t) -
            ∫ t in goodSet, f_Z t)‖ ≤
        ‖(∫ t in T..(2 * T), f_D t) - target‖ +
          (‖∫ t in badSet, f_D t‖ + ‖∫ t in T..(2 * T), f_H t‖ +
            ‖∫ t in badSet, f_H t‖ + ‖∫ t in goodSet, f_Z t‖) := by
    have h1 := norm_add_le (-((∫ t in T..(2 * T), f_D t) - target))
      ((∫ t in badSet, f_D t) + ((∫ t in T..(2 * T), f_H t) - ∫ t in badSet, f_H t) -
        ∫ t in goodSet, f_Z t)
    rw [norm_neg] at h1
    have h2 := norm_sub_le ((∫ t in badSet, f_D t) +
      ((∫ t in T..(2 * T), f_H t) - ∫ t in badSet, f_H t)) (∫ t in goodSet, f_Z t)
    have h3 := norm_add_le (∫ t in badSet, f_D t)
      ((∫ t in T..(2 * T), f_H t) - ∫ t in badSet, f_H t)
    have h4 := norm_sub_le (∫ t in T..(2 * T), f_H t) (∫ t in badSet, f_H t)
    linarith only [h1, h2, h3, h4]
  have hi1 : ‖∫ t in badSet, f_D t‖ ≤
      ∫ t in badSet, ‖(L : ℂ) * (dirichletTerm F t L (μ : ℝ) - dirichletTerm G t L (μ : ℝ))‖ :=
    (norm_integral_le_integral_norm _).trans_eq hnorm_fD
  have hi2 : ‖∫ t in badSet, f_H t‖ ≤
      ∫ t in badSet, ‖(L : ℂ) * (archimedeanTerm F t L (μ : ℝ) - archimedeanTerm G t L (μ : ℝ))‖ :=
    (norm_integral_le_integral_norm _).trans_eq hnorm_fH
  have hi3 : ‖∫ t in goodSet, f_Z t‖ ≤
      L * ∫ t in goodSet, ‖zeroSumTerm F t L (μ : ℝ) - zeroSumTerm G t L (μ : ℝ)‖ :=
    (norm_integral_le_integral_norm _).trans_eq hnorm_fZ
  rw [← hnorm_target, htarget_eq]
  dsimp only [target, f_D, f_H, f_osc] at hnorm_tri
  linarith only [hnorm_tri, hi1, hi2, hi3]

/-! ### 2. Tail Bounds for the Variable-Smoothness Contradiction -/

private lemma badSet_dirichlet_integral_le {F G : SelbergLFunction}
    (hF : F.IsSelbergClass) (hG : G.IsSelbergClass)
    {C_bad C₁ C₂ T L W : ℝ} {μ : ℕ} (isCase1 : Bool) (hCbad : 0 < C_bad) (hC₁ : 0 < C₁)
    (hW : 1 ≤ W) (hT : 16 ≤ T) (hL : 4 ≤ L)
    (hbad_vol : volume.real (badZeroSet F G T W (rhoBound isCase1 T)) ≤ C_bad * T / W)
    (hsq_bound : ∫ t in T..(2 * T),
        ‖(L : ℂ) * (dirichletTerm F t L (μ : ℝ) - dirichletTerm G t L (μ : ℝ))‖ ^ 2 ≤
      C₁ * T + C₂ * auxGrowth isCase1 (1 / (2 * W ^ 2)) L)
    (hC₂_le : C₂ * auxGrowth isCase1 (1 / (2 * W ^ 2)) L ≤ T) :
    ∫ t in badZeroSet F G T W (rhoBound isCase1 T),
        ‖(L : ℂ) * (dirichletTerm F t L (μ : ℝ) - dirichletTerm G t L (μ : ℝ))‖ ≤
      Real.sqrt (C_bad * (C₁ + 1)) * T / Real.sqrt W := by
  let badSet := badZeroSet F G T W (rhoBound isCase1 T)
  have hbad_sub : badSet ⊆ Set.Icc T (2 * T) := badZeroSet_subset_Icc F G T W (rhoBound isCase1 T)
  have hbad_meas : MeasurableSet badSet := measurableSet_badZeroSet hF hG T W (rhoBound isCase1 T)
  have hT_pos : 0 < T := by linarith only [hT]
  have hW_pos : 0 < W := by linarith only [hW]
  let S : ℝ := Real.sqrt ((C₁ + 1) * W / C_bad)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hS_sq : S ^ 2 = (C₁ + 1) * W / C_bad := Real.sq_sqrt (by positivity)
  let f : ℝ → ℝ := fun t ↦
    ‖(L : ℂ) * (dirichletTerm F t L (μ : ℝ) - dirichletTerm G t L (μ : ℝ))‖
  have hcont : Continuous f :=
    (continuous_const.mul
      ((continuous_dirichletTerm F hL (μ : ℝ)).sub (continuous_dirichletTerm G hL (μ : ℝ)))).norm
  have hf_bad : IntegrableOn f badSet := hcont.continuousOn.integrableOn_Icc.mono_set hbad_sub
  have hsq_icc : IntegrableOn (fun t ↦ f t ^ 2) (Set.Icc T (2 * T)) :=
    (hcont.pow 2).continuousOn.integrableOn_Icc
  have hsq_bad : IntegrableOn (fun t ↦ f t ^ 2) badSet := hsq_icc.mono_set hbad_sub
  have hbad_ne_top : volume badSet ≠ ⊤ :=
    ((measure_mono hbad_sub).trans_lt
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne
  have hmono : ∫ t in badSet, 2 * S * f t ≤ ∫ t in badSet, S ^ 2 + f t ^ 2 :=
    setIntegral_mono_on (hf_bad.const_mul (2 * S)) ((integrableOn_const hbad_ne_top).add hsq_bad)
      hbad_meas fun t _ ↦ by nlinarith only [sq_nonneg (S - f t)]
  have hvol_S2 : volume.real badSet * S ^ 2 ≤ (C₁ + 1) * T := by
    calc volume.real badSet * S ^ 2 ≤ (C_bad * T / W) * ((C₁ + 1) * W / C_bad) := by
          rw [hS_sq]; exact mul_le_mul_of_nonneg_right hbad_vol (by positivity)
      _ = (C₁ + 1) * T := by field_simp [hW_pos.ne', hCbad.ne']
  have hsq_bad_le : ∫ t in badSet, f t ^ 2 ≤ (C₁ + 1) * T := by
    calc ∫ t in badSet, f t ^ 2
        ≤ ∫ t in Set.Icc T (2 * T), f t ^ 2 :=
          setIntegral_mono_set hsq_icc (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
            hbad_sub.eventuallySubset
      _ = ∫ t in Set.Ioc T (2 * T), f t ^ 2 := integral_Icc_eq_integral_Ioc
      _ = ∫ t in T..(2 * T), f t ^ 2 :=
          (intervalIntegral.integral_of_le (by linarith only [hT])).symm
      _ ≤ C₁ * T + C₂ * auxGrowth isCase1 (1 / (2 * W ^ 2)) L := hsq_bound
      _ ≤ (C₁ + 1) * T := by linarith only [hC₂_le]
  rw [integral_const_mul, integral_add (integrableOn_const hbad_ne_top) hsq_bad,
    setIntegral_const, smul_eq_mul] at hmono
  have hmul_le : 2 * S * ∫ t in badSet, f t ≤ 2 * ((C₁ + 1) * T) :=
    hmono.trans (by linarith only [hvol_S2, hsq_bad_le])
  have hdiv : ∫ t in badSet, f t ≤ (C₁ + 1) * T / S := by
    rw [le_div_iff₀ hS_pos]; linarith only [hmul_le]
  have heq : (C₁ + 1) * T / S = Real.sqrt (C_bad * (C₁ + 1)) * T / Real.sqrt W := by
    refine div_eq_of_eq_mul hS_pos.ne' (Eq.symm ?_)
    dsimp only [S]
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul hCbad.le (C₁ + 1),
      Real.sqrt_mul (by linarith only [hC₁]) W]
    have hsq_C1 : Real.sqrt (C₁ + 1) * Real.sqrt (C₁ + 1) = C₁ + 1 :=
      Real.mul_self_sqrt (by linarith only [hC₁])
    have h2 : Real.sqrt W ≠ 0 := (Real.sqrt_pos.mpr hW_pos).ne'
    have h3 : Real.sqrt C_bad ≠ 0 := (Real.sqrt_pos.mpr hCbad).ne'
    calc (Real.sqrt C_bad * Real.sqrt (C₁ + 1) * T / Real.sqrt W) *
          (Real.sqrt (C₁ + 1) * Real.sqrt W / Real.sqrt C_bad)
        = (Real.sqrt C_bad / Real.sqrt C_bad) * (Real.sqrt W / Real.sqrt W) *
            (Real.sqrt (C₁ + 1) * Real.sqrt (C₁ + 1)) * T := by ring
      _ = (C₁ + 1) * T := by rw [div_self h3, div_self h2, hsq_C1]; ring
  exact hdiv.trans_eq heq

private lemma badSet_archimedean_integral_le {F G : SelbergLFunction}
    (hF : F.IsSelbergClass) (hG : G.IsSelbergClass) (hd : F.degree = G.degree)
    {C_bad C_HF C_HG T L W : ℝ} {μ : ℕ} (isCase1 : Bool) (hCbad : 0 < C_bad)
    (hCHF : 0 < C_HF) (hCHG : 0 < C_HG) (hW : 1 ≤ W) (hT : 16 ≤ T) (hL : 4 ≤ L) (hμ : 3 ≤ μ)
    (h2μ_LT : 2 * (μ : ℝ) ≤ L * T) (hμ14_LT : (μ : ℝ) ^ (1 / 4 : ℝ) ≤ L * T / 2)
    (hHF : ∀ {T' t L' : ℝ} {μ' : ℕ}, 4 ≤ T' → t ∈ Set.Icc T' (2 * T') → 3 ≤ μ' → 4 ≤ L' →
      2 * (μ' : ℝ) ≤ L' * T' → (μ' : ℝ) ^ (1 / 4 : ℝ) ≤ L' * T' / 2 →
      ‖archimedeanTerm F t L' (μ' : ℝ) -
          (farmerKernel (μ' : ℝ) 0 : ℂ) * ((F.degree * Real.log T' / L' : ℝ) : ℂ)‖ ≤
        C_HF * farmerErrorE (μ' : ℝ) T' / L')
    (hHG : ∀ {T' t L' : ℝ} {μ' : ℕ}, 4 ≤ T' → t ∈ Set.Icc T' (2 * T') → 3 ≤ μ' → 4 ≤ L' →
      2 * (μ' : ℝ) ≤ L' * T' → (μ' : ℝ) ^ (1 / 4 : ℝ) ≤ L' * T' / 2 →
      ‖archimedeanTerm G t L' (μ' : ℝ) -
          (farmerKernel (μ' : ℝ) 0 : ℂ) * ((G.degree * Real.log T' / L' : ℝ) : ℂ)‖ ≤
        C_HG * farmerErrorE (μ' : ℝ) T' / L')
    (hbad_vol : volume.real (badZeroSet F G T W (rhoBound isCase1 T)) ≤ C_bad * T / W)
    (hE_le : farmerErrorE (μ : ℝ) T ≤ 2) :
    ∫ t in badZeroSet F G T W (rhoBound isCase1 T),
        ‖(L : ℂ) * (archimedeanTerm F t L (μ : ℝ) - archimedeanTerm G t L (μ : ℝ))‖ ≤
      2 * C_bad * (C_HF + C_HG) * T / Real.sqrt W := by
  let badSet := badZeroSet F G T W (rhoBound isCase1 T)
  have hbad_sub : badSet ⊆ Set.Icc T (2 * T) := badZeroSet_subset_Icc F G T W (rhoBound isCase1 T)
  have hbad_meas : MeasurableSet badSet := measurableSet_badZeroSet hF hG T W (rhoBound isCase1 T)
  have hT_pos : 0 < T := by linarith only [hT]
  have hL_pos : 0 < L := by linarith only [hL]
  have hW_pos : 0 < W := by linarith only [hW]
  have hbad_ne_top : volume badSet ≠ ⊤ :=
    ((measure_mono hbad_sub).trans_lt
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne
  have hcont : ContinuousOn
      (fun t : ℝ ↦ ‖(L : ℂ) * (archimedeanTerm F t L (μ : ℝ) - archimedeanTerm G t L (μ : ℝ))‖)
      (Set.Icc T (2 * T)) :=
    (continuousOn_const.mul
      ((continuousOn_archimedeanTerm hF hT_pos.le hL_pos hμ).sub
        (continuousOn_archimedeanTerm hG hT_pos.le hL_pos hμ))).norm
  have hpt : ∀ t ∈ badSet,
      ‖(L : ℂ) * (archimedeanTerm F t L (μ : ℝ) - archimedeanTerm G t L (μ : ℝ))‖ ≤
        2 * (C_HF + C_HG) := fun t ht ↦ by
    have ht_icc := hbad_sub ht
    have hF_t := hHF (by linarith only [hT]) ht_icc hμ hL h2μ_LT hμ14_LT
    have hG_t := hHG (by linarith only [hT]) ht_icc hμ hL h2μ_LT hμ14_LT
    have hsub : archimedeanTerm F t L (μ : ℝ) - archimedeanTerm G t L (μ : ℝ) =
        (archimedeanTerm F t L (μ : ℝ) -
          (farmerKernel (μ : ℝ) 0 : ℂ) * ((F.degree * Real.log T / L : ℝ) : ℂ)) -
        (archimedeanTerm G t L (μ : ℝ) -
          (farmerKernel (μ : ℝ) 0 : ℂ) * ((G.degree * Real.log T / L : ℝ) : ℂ)) := by
      rw [hd]; ring
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL_pos, hsub]
    have htri : ‖(archimedeanTerm F t L (μ : ℝ) -
            (farmerKernel (μ : ℝ) 0 : ℂ) * ((F.degree * Real.log T / L : ℝ) : ℂ)) -
          (archimedeanTerm G t L (μ : ℝ) -
            (farmerKernel (μ : ℝ) 0 : ℂ) * ((G.degree * Real.log T / L : ℝ) : ℂ))‖ ≤
        (C_HF + C_HG) * farmerErrorE (μ : ℝ) T / L := by
      refine (norm_sub_le _ _).trans ((add_le_add hF_t hG_t).trans_eq ?_)
      ring
    calc L * ‖(archimedeanTerm F t L (μ : ℝ) -
              (farmerKernel (μ : ℝ) 0 : ℂ) * ((F.degree * Real.log T / L : ℝ) : ℂ)) -
            (archimedeanTerm G t L (μ : ℝ) -
              (farmerKernel (μ : ℝ) 0 : ℂ) * ((G.degree * Real.log T / L : ℝ) : ℂ))‖
        ≤ L * ((C_HF + C_HG) * farmerErrorE (μ : ℝ) T / L) :=
          mul_le_mul_of_nonneg_left htri hL_pos.le
      _ = (C_HF + C_HG) * farmerErrorE (μ : ℝ) T := by field_simp [hL_pos.ne']
      _ ≤ (C_HF + C_HG) * 2 := mul_le_mul_of_nonneg_left hE_le (by linarith only [hCHF, hCHG])
      _ = 2 * (C_HF + C_HG) := by ring
  have hint_le : ∫ t in badSet,
        ‖(L : ℂ) * (archimedeanTerm F t L (μ : ℝ) - archimedeanTerm G t L (μ : ℝ))‖ ≤
      volume.real badSet * (2 * (C_HF + C_HG)) := by
    have hmono := setIntegral_mono_on (hcont.integrableOn_Icc.mono_set hbad_sub)
      (integrableOn_const hbad_ne_top) hbad_meas hpt
    rwa [setIntegral_const, smul_eq_mul] at hmono
  have hsqrt_le_W : Real.sqrt W ≤ W := by
    rw [Real.sqrt_le_left hW_pos.le]; nlinarith only [hW]
  have hdiv_sqrt : C_bad * T / W ≤ C_bad * T / Real.sqrt W :=
    div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hW_pos) hsqrt_le_W
  calc ∫ t in badSet,
        ‖(L : ℂ) * (archimedeanTerm F t L (μ : ℝ) - archimedeanTerm G t L (μ : ℝ))‖
      ≤ volume.real badSet * (2 * (C_HF + C_HG)) := hint_le
    _ ≤ (C_bad * T / W) * (2 * (C_HF + C_HG)) :=
        mul_le_mul_of_nonneg_right hbad_vol (by positivity)
    _ ≤ (C_bad * T / Real.sqrt W) * (2 * (C_HF + C_HG)) :=
        mul_le_mul_of_nonneg_right hdiv_sqrt (by positivity)
    _ = 2 * C_bad * (C_HF + C_HG) * T / Real.sqrt W := by ring

private lemma goodSet_zeroSum_tail_le {F G : SelbergLFunction}
    {C_out C_in C_st T W : ℝ} {μ : ℕ} (isCase1 : Bool)
    (hCout : 0 < C_out) (hCin : 0 < C_in) (hCst : 0 < C_st)
    (hW : 4 ≤ W) (hT : 16 ≤ T) (hlogT : 16 ≤ Real.log T) (hμ : 4 ≤ μ)
    (hμ_lb : (W / 2) * Real.log (rhoBound isCase1 T) - 1 < (μ : ℝ))
    (hμ_ub : (μ : ℝ) ≤ (W / 2) * Real.log (rhoBound isCase1 T))
    (hC_st : ∀ x : ℝ, 3 ≤ x → farmerConstC x ≤ C_st * (2 / Real.exp 1) ^ x * x ^ x)
    (hz : (2 * W * (μ : ℝ) * rhoBound isCase1 T) *
        ∫ t in Set.Icc T (2 * T) \ badZeroSet F G T W (rhoBound isCase1 T),
          ‖zeroSumTerm F t (2 * W * (μ : ℝ) * rhoBound isCase1 T) (μ : ℝ) -
            zeroSumTerm G t (2 * W * (μ : ℝ) * rhoBound isCase1 T) (μ : ℝ)‖ ≤
      C_out * farmerConstC (μ : ℝ) * T *
          (2 * W * (μ : ℝ) * rhoBound isCase1 T) ^ (1 - (μ : ℝ)) * Real.log T +
        C_in * T * rhoBound isCase1 T *
          ∫ y in {y : ℝ |
              (2 * W * (μ : ℝ) * rhoBound isCase1 T) / (W * rhoBound isCase1 T) ≤ |y|},
            |farmerFourier (μ : ℝ) y|) :
    (2 * W * (μ : ℝ) * rhoBound isCase1 T) *
        ∫ t in Set.Icc T (2 * T) \ badZeroSet F G T W (rhoBound isCase1 T),
          ‖zeroSumTerm F t (2 * W * (μ : ℝ) * rhoBound isCase1 T) (μ : ℝ) -
            zeroSumTerm G t (2 * W * (μ : ℝ) * rhoBound isCase1 T) (μ : ℝ)‖ ≤
      (32 * C_out * C_st * W ^ 2 * (Real.log T) ^ (-(1 / 4 : ℝ)) +
        12 * C_in * C_st * Real.exp 1 / Real.sqrt (Real.log T)) * T := by
  have hT_pos : 0 < T := by linarith only [hT]
  obtain ⟨hrho_lb, hrho_ub⟩ := rhoBound_bounds isCase1 (by linarith only [hlogT])
  have hsq16 : (4 : ℝ) ≤ Real.sqrt (Real.log T) := by
    calc (4 : ℝ) = Real.sqrt (4 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ = Real.sqrt 16 := by norm_num
      _ ≤ Real.sqrt (Real.log T) := Real.sqrt_le_sqrt hlogT
  have hrho_ge2 : 2 ≤ rhoBound isCase1 T := by linarith only [hrho_lb, hsq16]
  have hrho_pos : 0 < rhoBound isCase1 T := by linarith only [hrho_ge2]
  have hW_pos : 0 < W := by linarith only [hW]
  have hμ3 : 3 ≤ μ := by omega
  have hμ_real : (4 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ
  have hμ_pos : (0 : ℝ) < (μ : ℝ) := by linarith only [hμ_real]
  let ρ : ℝ := rhoBound isCase1 T
  let L : ℝ := 2 * W * (μ : ℝ) * ρ
  have hL_pos : 0 < L := by positivity
  have hC_μ : farmerConstC (μ : ℝ) ≤ C_st * (2 / Real.exp 1) ^ (μ : ℝ) * (μ : ℝ) ^ (μ : ℝ) :=
    hC_st (μ : ℝ) (by exact_mod_cast hμ3)
  have houter : C_out * farmerConstC (μ : ℝ) * T * L ^ (1 - (μ : ℝ)) * Real.log T ≤
      32 * C_out * C_st * W ^ 2 * (Real.log T) ^ (-(1 / 4 : ℝ)) * T := by
    have hL_split : L ^ (1 - (μ : ℝ)) = L * L ^ (-(μ : ℝ)) := by
      rw [sub_eq_add_neg, Real.rpow_add hL_pos, Real.rpow_one]
    have hL_neg : L ^ (-(μ : ℝ)) ≤ (2 * (μ : ℝ)) ^ (-(μ : ℝ)) * ρ ^ (-(μ : ℝ)) := by
      have h2μW : (2 * (μ : ℝ)) * ρ ≤ L := by
        dsimp only [L]
        calc (2 * (μ : ℝ)) * ρ = 1 * (2 * (μ : ℝ) * ρ) := by ring
          _ ≤ W * (2 * (μ : ℝ) * ρ) :=
              mul_le_mul_of_nonneg_right (by linarith only [hW]) (by positivity)
          _ = 2 * W * (μ : ℝ) * ρ := by ring
      calc L ^ (-(μ : ℝ)) ≤ ((2 * (μ : ℝ)) * ρ) ^ (-(μ : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) h2μW (by linarith only [hμ_pos])
        _ = (2 * (μ : ℝ)) ^ (-(μ : ℝ)) * ρ ^ (-(μ : ℝ)) :=
            Real.mul_rpow (by positivity) hrho_pos.le
    have he1 : (2 / Real.exp 1) ^ (μ : ℝ) * (μ : ℝ) ^ (μ : ℝ) ≤ (2 * (μ : ℝ)) ^ (μ : ℝ) := by
      have hexp1 : 1 ≤ Real.exp 1 := (Real.add_one_le_exp 1).trans' (by norm_num)
      have hdiv1 : (1 / Real.exp 1) ^ (μ : ℝ) ≤ 1 :=
        Real.rpow_le_one (by positivity) ((div_le_one (Real.exp_pos 1)).mpr hexp1) hμ_pos.le
      calc (2 / Real.exp 1) ^ (μ : ℝ) * (μ : ℝ) ^ (μ : ℝ)
          = ((2 : ℝ) * (1 / Real.exp 1)) ^ (μ : ℝ) * (μ : ℝ) ^ (μ : ℝ) := by ring_nf
        _ = (2 : ℝ) ^ (μ : ℝ) * (1 / Real.exp 1) ^ (μ : ℝ) * (μ : ℝ) ^ (μ : ℝ) := by
            rw [Real.mul_rpow (by norm_num) (by positivity)]
        _ ≤ (2 : ℝ) ^ (μ : ℝ) * 1 * (μ : ℝ) ^ (μ : ℝ) := by gcongr
        _ = (2 * (μ : ℝ)) ^ (μ : ℝ) := by
            rw [mul_one, ← Real.mul_rpow (by norm_num) hμ_pos.le]
    have hcancel : (2 * (μ : ℝ)) ^ (μ : ℝ) * (2 * (μ : ℝ)) ^ (-(μ : ℝ)) = 1 := by
      rw [← Real.rpow_add (by positivity : 0 < 2 * (μ : ℝ)), add_neg_cancel, Real.rpow_zero]
    have hρ_pow : ρ * ρ ^ (-(μ : ℝ)) ≤ ρ ^ (-(3 : ℝ)) := by
      nth_rw 1 [← Real.rpow_one ρ]
      rw [← Real.rpow_add hrho_pos]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hrho_ge2])
        (by linarith only [hμ_real])
    have hρ3_le : ρ ^ (-(3 : ℝ)) ≤ 8 * (Real.log T) ^ (-(3 / 2 : ℝ)) := by
      have hlogT_pos : 0 < Real.log T := by linarith only [hlogT]
      have h1 : ρ ^ (-(3 : ℝ)) ≤ ((1 / 2) * Real.sqrt (Real.log T)) ^ (-(3 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hrho_lb (by norm_num)
      have h2 : ((1 / 2) * Real.sqrt (Real.log T)) ^ (-(3 : ℝ)) =
          8 * (Real.log T) ^ (-(3 / 2 : ℝ)) := by
        rw [Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
          ← Real.rpow_mul hlogT_pos.le]
        norm_num
      exact h1.trans_eq h2
    have hμ_bound : (μ : ℝ) ≤ 2 * W * (Real.log T) ^ (1 / 4 : ℝ) := by
      have hlogT_pos : 0 < Real.log T := by linarith only [hlogT]
      have hlogρ : Real.log ρ ≤ Real.log (Real.log T) := Real.log_le_log hrho_pos hrho_ub
      have hlog2_u : Real.log (Real.log T) ≤ 4 * (Real.log T) ^ (1 / 4 : ℝ) :=
        log_le_inv_mul_rpow_pos hlogT_pos (by norm_num : (0 : ℝ) < 1 / 4) |>.trans_eq (by ring)
      calc (μ : ℝ) ≤ (W / 2) * Real.log ρ := hμ_ub
        _ ≤ (W / 2) * (4 * (Real.log T) ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left (hlogρ.trans hlog2_u) (by linarith only [hW])
        _ = 2 * W * (Real.log T) ^ (1 / 4 : ℝ) := by ring
    have hlogT_comb : (Real.log T) ^ (1 / 4 : ℝ) * Real.log T * (Real.log T) ^ (-(3 / 2 : ℝ)) =
        (Real.log T) ^ (-(1 / 4 : ℝ)) := by
      have hlogT_pos : 0 < Real.log T := by linarith only [hlogT]
      nth_rw 2 [← Real.rpow_one (Real.log T)]
      rw [← Real.rpow_add hlogT_pos, ← Real.rpow_add hlogT_pos]
      congr 1; norm_num
    calc C_out * farmerConstC (μ : ℝ) * T * L ^ (1 - (μ : ℝ)) * Real.log T
        ≤ C_out * (C_st * (2 / Real.exp 1) ^ (μ : ℝ) * (μ : ℝ) ^ (μ : ℝ)) * T *
            (L * ((2 * (μ : ℝ)) ^ (-(μ : ℝ)) * ρ ^ (-(μ : ℝ)))) * Real.log T := by
          rw [hL_split]; gcongr
      _ = C_out * C_st * T * (((2 / Real.exp 1) ^ (μ : ℝ) * (μ : ℝ) ^ (μ : ℝ)) *
            (2 * (μ : ℝ)) ^ (-(μ : ℝ))) * (2 * W * (μ : ℝ) * (ρ * ρ ^ (-(μ : ℝ)))) *
            Real.log T := by
          dsimp only [L]; ring
      _ ≤ C_out * C_st * T * ((2 * (μ : ℝ)) ^ (μ : ℝ) * (2 * (μ : ℝ)) ^ (-(μ : ℝ))) *
            (2 * W * (μ : ℝ) * ρ ^ (-(3 : ℝ))) * Real.log T := by
          gcongr
      _ = 2 * C_out * C_st * W * T * ((μ : ℝ) * Real.log T * ρ ^ (-(3 : ℝ))) := by
          rw [hcancel, mul_one]; ring
      _ ≤ 2 * C_out * C_st * W * T *
            ((2 * W * (Real.log T) ^ (1 / 4 : ℝ)) * Real.log T *
              (8 * (Real.log T) ^ (-(3 / 2 : ℝ)))) := by
          gcongr
      _ = 32 * C_out * C_st * W ^ 2 *
            ((Real.log T) ^ (1 / 4 : ℝ) * Real.log T * (Real.log T) ^ (-(3 / 2 : ℝ))) * T := by
          ring
      _ = 32 * C_out * C_st * W ^ 2 * (Real.log T) ^ (-(1 / 4 : ℝ)) * T := by
          rw [hlogT_comb]
  have hinner : C_in * T * ρ *
        ∫ y in {y : ℝ | L / (W * ρ) ≤ |y|}, |farmerFourier (μ : ℝ) y| ≤
      (12 * C_in * C_st * Real.exp 1 / Real.sqrt (Real.log T)) * T := by
    have hA_eq : L / (W * ρ) = 2 * (μ : ℝ) := by
      calc L / (W * ρ) = (2 * (μ : ℝ)) * ((W * ρ) / (W * ρ)) := by dsimp only [L]; ring
        _ = 2 * (μ : ℝ) := by rw [div_self (mul_pos hW_pos hrho_pos).ne', mul_one]
    have htail := setIntegral_abs_farmerFourier_le hμ3 (by positivity : (0 : ℝ) < 2 * (μ : ℝ))
    have hexp_tail : 2 * farmerConstC (μ : ℝ) /
          (((μ : ℝ) - 1) * (2 * (μ : ℝ)) ^ ((μ : ℝ) - 1)) ≤
        6 * C_st * Real.exp (-(μ : ℝ)) := by
      have hnum : farmerConstC (μ : ℝ) ≤
          C_st * Real.exp (-(μ : ℝ)) * (2 * (μ : ℝ)) ^ (μ : ℝ) := by
        calc farmerConstC (μ : ℝ)
            ≤ C_st * (2 / Real.exp 1) ^ (μ : ℝ) * (μ : ℝ) ^ (μ : ℝ) := hC_μ
          _ = C_st * ((2 : ℝ) ^ (μ : ℝ) * ((Real.exp 1) ^ (μ : ℝ))⁻¹) * (μ : ℝ) ^ (μ : ℝ) := by
              rw [Real.div_rpow zero_le_two (Real.exp_pos 1).le, div_eq_mul_inv]
          _ = C_st * Real.exp (-(μ : ℝ)) * (2 * (μ : ℝ)) ^ (μ : ℝ) := by
              rw [← Real.exp_mul 1 (μ : ℝ), one_mul, ← Real.exp_neg,
                Real.mul_rpow zero_le_two hμ_pos.le]
              ring
      have hpow_div : (2 * (μ : ℝ)) ^ (μ : ℝ) / (2 * (μ : ℝ)) ^ ((μ : ℝ) - 1) = 2 * (μ : ℝ) := by
        have hpos2μ : 0 < 2 * (μ : ℝ) := by linarith only [hμ_pos]
        rw [← Real.rpow_sub hpos2μ]
        ring_nf
        exact Real.rpow_one _
      have hratio : 2 * (2 * (μ : ℝ)) / ((μ : ℝ) - 1) ≤ 6 := by
        rw [div_le_iff₀ (by linarith only [hμ_real])]
        linarith only [hμ_real]
      have hden_pos : 0 < ((μ : ℝ) - 1) * (2 * (μ : ℝ)) ^ ((μ : ℝ) - 1) :=
        mul_pos (by linarith only [hμ_real]) (Real.rpow_pos_of_pos (by linarith only [hμ_pos]) _)
      have hμ1_ne : (μ : ℝ) - 1 ≠ 0 := by linarith only [hμ_real]
      have hpow_ne : (2 * (μ : ℝ)) ^ ((μ : ℝ) - 1) ≠ 0 :=
        (Real.rpow_pos_of_pos (by linarith only [hμ_pos]) _).ne'
      calc 2 * farmerConstC (μ : ℝ) / (((μ : ℝ) - 1) * (2 * (μ : ℝ)) ^ ((μ : ℝ) - 1))
          ≤ 2 * (C_st * Real.exp (-(μ : ℝ)) * (2 * (μ : ℝ)) ^ (μ : ℝ)) /
              (((μ : ℝ) - 1) * (2 * (μ : ℝ)) ^ ((μ : ℝ) - 1)) := by gcongr
        _ = C_st * Real.exp (-(μ : ℝ)) * (2 * ((2 * (μ : ℝ)) ^ (μ : ℝ) /
              (2 * (μ : ℝ)) ^ ((μ : ℝ) - 1)) / ((μ : ℝ) - 1)) := by
            field_simp [hμ1_ne, hpow_ne]
        _ = C_st * Real.exp (-(μ : ℝ)) * (2 * (2 * (μ : ℝ)) / ((μ : ℝ) - 1)) := by
            rw [hpow_div]
        _ ≤ C_st * Real.exp (-(μ : ℝ)) * 6 := by gcongr
        _ = 6 * C_st * Real.exp (-(μ : ℝ)) := by ring
    have hexp_neg_μ : ρ * Real.exp (-(μ : ℝ)) ≤ Real.exp 1 * ρ ^ (-1 : ℝ) := by
      have hexp1 : Real.exp (-(μ : ℝ)) ≤ Real.exp 1 * ρ ^ (-(W / 2)) := by
        calc Real.exp (-(μ : ℝ)) ≤ Real.exp (1 - (W / 2) * Real.log ρ) :=
              Real.exp_le_exp.mpr (by linarith only [hμ_lb])
          _ = Real.exp 1 * Real.exp (Real.log ρ * -(W / 2)) := by
              rw [← Real.exp_add]; congr 1; ring
          _ = Real.exp 1 * ρ ^ (-(W / 2)) := by rw [Real.rpow_def_of_pos hrho_pos]
      calc ρ * Real.exp (-(μ : ℝ)) ≤ ρ * (Real.exp 1 * ρ ^ (-(W / 2))) :=
            mul_le_mul_of_nonneg_left hexp1 hrho_pos.le
        _ = Real.exp 1 * (ρ ^ (1 : ℝ) * ρ ^ (-(W / 2))) := by rw [Real.rpow_one]; ring
        _ = Real.exp 1 * ρ ^ (1 - W / 2) := by
            rw [← Real.rpow_add hrho_pos, sub_eq_add_neg]
        _ ≤ Real.exp 1 * ρ ^ (-1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
              (by linarith only [hrho_ge2]) (by linarith only [hW])) (Real.exp_pos 1).le
    have hρ_inv : ρ ^ (-1 : ℝ) ≤ 2 / Real.sqrt (Real.log T) := by
      rw [Real.rpow_neg_one, div_eq_mul_one_div]
      calc ρ⁻¹ ≤ ((1 / 2) * Real.sqrt (Real.log T))⁻¹ :=
            inv_anti₀ (by positivity) hrho_lb
        _ = 2 * (1 / Real.sqrt (Real.log T)) := by ring
    calc C_in * T * ρ * ∫ y in {y : ℝ | L / (W * ρ) ≤ |y|}, |farmerFourier (μ : ℝ) y|
        ≤ C_in * T * ρ * (6 * C_st * Real.exp (-(μ : ℝ))) := by
          rw [hA_eq]; gcongr; exact htail.trans hexp_tail
      _ = 6 * C_in * C_st * T * (ρ * Real.exp (-(μ : ℝ))) := by ring
      _ ≤ 6 * C_in * C_st * T * (Real.exp 1 * (2 / Real.sqrt (Real.log T))) :=
          mul_le_mul_of_nonneg_left
            (hexp_neg_μ.trans (mul_le_mul_of_nonneg_left hρ_inv (Real.exp_pos 1).le))
            (by positivity)
      _ = 12 * C_in * C_st * Real.exp 1 / Real.sqrt (Real.log T) * T := by ring
  exact hz.trans ((add_le_add houter hinner).trans_eq (by ring))

/-! ### 3. Vanishing of Generalized von Mangoldt Differences (Section 3, eq. (13)–(17)) -/

private lemma vonMangoldtDiff_eq_zero_of_case {F G : SelbergLFunction}
    (hF : F.IsSelbergClass) (hG : G.IsSelbergClass) {E : Set ℕ} {δ : ℝ}
    (hE : IsThinPrimeSet E δ) (hagree : ∀ p : ℕ, p.Prime → p ∉ E → F.coeff p = G.coeff p)
    (isCase1 : Bool) (hReg1 : isCase1 = true → HasZeroCoincidenceBound F G)
    (hReg2 : isCase1 = false → HasPrimeSquareMeanBound F G)
    {m : ℕ} (hm : 2 ≤ m) :
    vonMangoldtDiff F G m = 0 := by
  by_contra hc0
  have hd : F.degree = G.degree := degree_eq_of_thin_prime_agree hF hG hE hagree
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  let c_main : ℝ := ‖vonMangoldtDiff F G m‖ / Real.sqrt (m : ℝ)
  have hc_main_pos : 0 < c_main := div_pos (norm_pos_iff.mpr hc0) (Real.sqrt_pos.mpr hm_pos)
  obtain ⟨c₁, _, hc₁_pos, _, hg_bounds⟩ := exists_bounds_farmerKernelNorm
  let c_goal : ℝ := c_main * c₁ * Real.exp (-2)
  have hc_goal_pos : 0 < c_goal := by positivity
  obtain ⟨C_st, hCst, hC_st⟩ := exists_bound_farmerConstC
  obtain ⟨C_HF, hCHF, hHF⟩ := norm_archimedeanTerm_sub_le hF
  obtain ⟨C_HG, hCHG, hHG⟩ := norm_archimedeanTerm_sub_le hG
  obtain ⟨C_Hint, hCHint, hHint⟩ := norm_intervalIntegral_archimedeanTerm_sub_le hF hG hd hm
  obtain ⟨C_bad, hCbad, T_b, _, hbad⟩ := volume_real_badZeroSet_le hF hG isCase1 hReg1
  obtain ⟨C_out, C_in, hCout, hCin, T_z, _, hgood_Z⟩ :=
    exists_integral_goodSet_zeroSumTerm_sub_le hF hG hE hagree isCase1 hReg1
  obtain ⟨C₁, hC₁, hD_all⟩ :=
    intervalIntegral_norm_mul_dirichletTerm_sub_sq_le hF hG hE hagree isCase1 hReg2
  let K_W : ℝ := Real.sqrt (C_bad * (C₁ + 1)) + 2 * C_bad * (C_HF + C_HG)
  have hKW_pos : 0 < K_W := by positivity
  let W : ℝ := max 4 ((8 * K_W / c_goal) ^ 2)
  have hW4 : 4 ≤ W := le_max_left _ _
  have hW1 : 1 ≤ W := by linarith only [hW4]
  have hW_pos : 0 < W := by linarith only [hW4]
  let ε : ℝ := 1 / (2 * W ^ 2)
  have hε_pos : 0 < ε := by positivity
  obtain ⟨C₂, hC₂_pos, hD_sq⟩ := hD_all hε_pos
  obtain ⟨C_Dm, hCDm_pos, hDm⟩ :=
    norm_intervalIntegral_mul_dirichletTerm_sub_le hF hG hE hagree isCase1 hReg2 hε_pos hm
  let M_μ : ℝ := max 4 ((8 * C_Hint / c_goal) ^ 4)
  let u₁ : ℝ := max 16 ((4 * W * (2 + Real.log W)) ^ 2)
  let u₂ : ℝ := max ((256 * C_out * C_st * W ^ 2 / c_goal) ^ 4)
    ((96 * C_in * C_st * Real.exp 1 / c_goal) ^ 2)
  let u₃ : ℝ := max ((2 * Real.log (m : ℝ)) ^ 2) ((2 * Real.exp M_μ) ^ 2)
  let u₀ : ℝ := max u₁ (max u₂ u₃)
  let T_base : ℝ := max (max 16 (max T_b T_z)) (Real.exp u₀)
  let T_alg : ℝ := max (C₂ ^ 2) (max (C_st ^ 2)
    (max ((8 * C_Dm / c_goal) ^ 2) ((8 * C_Hint * (3 * C_st + 2) / c_goal) ^ 2)))
  let T : ℝ := max T_base T_alg
  have hT_base : T_base ≤ T := le_max_left _ _
  have hT_alg : T_alg ≤ T := le_max_right _ _
  have hT16 : 16 ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans hT_base
  have hTb : T_b ≤ T :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hT_base
  have hTz : T_z ≤ T :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hT_base
  have hT_pos : 0 < T := by linarith only [hT16]
  have hu₀ : u₀ ≤ Real.log T :=
    (Real.le_log_iff_exp_le hT_pos).mpr ((le_max_right _ _).trans hT_base)
  have hu₁ : u₁ ≤ Real.log T := (le_max_left _ _).trans hu₀
  have hlogT16 : 16 ≤ Real.log T := (le_max_left _ _).trans hu₁
  have hlogT_mu : (4 * W * (2 + Real.log W)) ^ 2 ≤ Real.log T := (le_max_right _ _).trans hu₁
  have hu₂ : u₂ ≤ Real.log T := ((le_max_left _ _).trans (le_max_right _ _)).trans hu₀
  have hlogT_out : (256 * C_out * C_st * W ^ 2 / c_goal) ^ 4 ≤ Real.log T :=
    (le_max_left _ _).trans hu₂
  have hlogT_in : (96 * C_in * C_st * Real.exp 1 / c_goal) ^ 2 ≤ Real.log T :=
    (le_max_right _ _).trans hu₂
  have hu₃ : u₃ ≤ Real.log T := ((le_max_right _ _).trans (le_max_right _ _)).trans hu₀
  have hlogT_m : (2 * Real.log (m : ℝ)) ^ 2 ≤ Real.log T := (le_max_left _ _).trans hu₃
  have hlogT_expM : (2 * Real.exp M_μ) ^ 2 ≤ Real.log T := (le_max_right _ _).trans hu₃
  obtain ⟨hrho_lb, hrho_ub⟩ := rhoBound_bounds isCase1 (by linarith only [hlogT16])
  let ρ : ℝ := rhoBound isCase1 T
  have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
  have hlogm_le_ρ : Real.log (m : ℝ) ≤ ρ := by
    have h1 : 2 * Real.log (m : ℝ) ≤ Real.sqrt (Real.log T) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.log (m : ℝ))]
      exact Real.sqrt_le_sqrt hlogT_m
    exact (by linarith only [h1] : Real.log (m : ℝ) ≤ (1 / 2) * Real.sqrt (Real.log T)).trans
      hrho_lb
  have hMμ_le_logρ : M_μ ≤ Real.log ρ := by
    have h1 : 2 * Real.exp M_μ ≤ Real.sqrt (Real.log T) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.exp M_μ)]
      exact Real.sqrt_le_sqrt hlogT_expM
    have h2 : Real.exp M_μ ≤ ρ :=
      (by linarith only [h1] : Real.exp M_μ ≤ (1 / 2) * Real.sqrt (Real.log T)).trans hrho_lb
    exact (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos M_μ) h2)).mpr h2
  have hrho_ge2 : 2 ≤ ρ := by
    have hsq16 : (4 : ℝ) ≤ Real.sqrt (Real.log T) := by
      calc (4 : ℝ) = Real.sqrt (4 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ = Real.sqrt 16 := by norm_num
        _ ≤ Real.sqrt (Real.log T) := Real.sqrt_le_sqrt hlogT16
    linarith only [hrho_lb, hsq16]
  have hrho_pos : 0 < ρ := by linarith only [hrho_ge2]
  let μ : ℕ := ⌊(W / 2) * Real.log ρ⌋₊
  have hlogρ_ge4 : 4 ≤ Real.log ρ := (le_max_left _ _).trans hMμ_le_logρ
  have hμ_arg_nn : 0 ≤ (W / 2) * Real.log ρ := by positivity
  have hμ_ub : (μ : ℝ) ≤ (W / 2) * Real.log ρ := Nat.floor_le hμ_arg_nn
  have hμ_lb : (W / 2) * Real.log ρ - 1 < (μ : ℝ) := by
    linarith only [Nat.lt_floor_add_one ((W / 2) * Real.log ρ)]
  have hMμ_lt_μ : M_μ < (μ : ℝ) := by
    have h2logρ : 2 * Real.log ρ ≤ (W / 2) * Real.log ρ := by
      nlinarith only [hW4, hlogρ_ge4]
    linarith only [hMμ_le_logρ, hlogρ_ge4, h2logρ, hμ_lb]
  have hμ4 : 4 ≤ μ := by
    have h4lt : (4 : ℝ) < (μ : ℝ) := (le_max_left _ _).trans_lt hMμ_lt_μ
    exact_mod_cast h4lt.le
  have hμ3 : 3 ≤ μ := by omega
  have hμ_real : (4 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ4
  have hμ_pos : (0 : ℝ) < (μ : ℝ) := by linarith only [hμ_real]
  let L : ℝ := 2 * W * (μ : ℝ) * ρ
  have hL64 : 64 ≤ L := by
    dsimp only [L]
    have hWμ : 16 ≤ W * (μ : ℝ) := by nlinarith only [hW4, hμ_real]
    nlinarith only [hWμ, hrho_ge2]
  have hL4 : 4 ≤ L := by linarith only [hL64]
  have hL_pos : 0 < L := by linarith only [hL4]
  have haux_le : auxGrowth isCase1 ε L ≤ Real.sqrt T :=
    auxGrowth_le_sqrt isCase1 hW4 hT16 hlogT16 hμ3 hμ_ub
  have hμ_pow_le : (μ : ℝ) ^ (μ : ℝ) ≤ Real.sqrt T := by
    have hlogρ_le : Real.log ρ ≤ Real.log (Real.log T) := Real.log_le_log hrho_pos hrho_ub
    exact mu_rpow_mu_le_sqrt hW4 hT16 hlogT16 hlogT_mu hμ3
      (hμ_ub.trans (mul_le_mul_of_nonneg_left hlogρ_le (by linarith only [hW4])))
  have hCμ_le : farmerConstC (μ : ℝ) ≤ C_st * Real.sqrt T := by
    have hexp1_ge2 : 2 ≤ Real.exp 1 := (Real.add_one_le_exp 1).trans' (by norm_num)
    have h2div_le1 : (2 / Real.exp 1) ^ (μ : ℝ) ≤ 1 :=
      Real.rpow_le_one (by positivity) ((div_le_one (Real.exp_pos 1)).mpr hexp1_ge2) hμ_pos.le
    calc farmerConstC (μ : ℝ)
        ≤ C_st * (2 / Real.exp 1) ^ (μ : ℝ) * (μ : ℝ) ^ (μ : ℝ) :=
          hC_st (μ : ℝ) (by exact_mod_cast hμ3)
      _ ≤ C_st * 1 * Real.sqrt T := by gcongr
      _ = C_st * Real.sqrt T := by ring
  have hC₂_sq_T : C₂ ^ 2 ≤ T := (le_max_left _ _).trans hT_alg
  have hCst_sq_T : C_st ^ 2 ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT_alg
  have hCDm_sq_T : (8 * C_Dm / c_goal) ^ 2 ≤ T :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hT_alg
  have hCHint_sq_T : (8 * C_Hint * (3 * C_st + 2) / c_goal) ^ 2 ≤ T :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hT_alg
  have hE_le : farmerErrorE (μ : ℝ) T ≤ 2 := by
    rw [farmerErrorE_def]
    have hCst_le : C_st ≤ Real.sqrt T := by
      rw [← Real.sqrt_sq hCst.le]; exact Real.sqrt_le_sqrt hCst_sq_T
    have hCμ_T : farmerConstC (μ : ℝ) ≤ T := by
      calc farmerConstC (μ : ℝ) ≤ C_st * Real.sqrt T := hCμ_le
        _ ≤ Real.sqrt T * Real.sqrt T := mul_le_mul_of_nonneg_right hCst_le (Real.sqrt_nonneg _)
        _ = T := Real.mul_self_sqrt hT_pos.le
    have hdiv1 : farmerConstC (μ : ℝ) / T ≤ 1 := (div_le_one hT_pos).mpr hCμ_T
    linarith only [hdiv1]
  have h2μ_LT : 2 * (μ : ℝ) ≤ L * T := by
    have hWρ : 8 ≤ W * ρ := by nlinarith only [hW4, hrho_ge2]
    have h1 : 2 * (μ : ℝ) ≤ L := by
      dsimp only [L]
      calc 2 * (μ : ℝ) = 1 * (2 * (μ : ℝ)) := (one_mul _).symm
        _ ≤ (W * ρ) * (2 * (μ : ℝ)) :=
            mul_le_mul_of_nonneg_right (by linarith only [hWρ]) (by linarith only [hμ_pos])
        _ = 2 * W * (μ : ℝ) * ρ := by ring
    calc 2 * (μ : ℝ) ≤ L := h1
      _ = L * 1 := (mul_one _).symm
      _ ≤ L * T := mul_le_mul_of_nonneg_left (by linarith only [hT16]) hL_pos.le
  have hμ14_LT : (μ : ℝ) ^ (1 / 4 : ℝ) ≤ L * T / 2 := by
    have h1 : (μ : ℝ) ^ (1 / 4 : ℝ) ≤ (μ : ℝ) := by
      nth_rw 2 [← Real.rpow_one (μ : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hμ_real]) (by norm_num)
    have hWρ : 8 ≤ W * ρ := by nlinarith only [hW4, hrho_ge2]
    have h2 : (μ : ℝ) ≤ L := by
      dsimp only [L]
      calc (μ : ℝ) = 1 * (μ : ℝ) := (one_mul _).symm
        _ ≤ (2 * W * ρ) * (μ : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith only [hWρ]) hμ_pos.le
        _ = 2 * W * (μ : ℝ) * ρ := by ring
    have h3 : L ≤ L * T / 2 := by nlinarith only [hL_pos, hT16]
    linarith only [h1, h2, h3]
  have hkern_lb : c_goal ≤ c_main * farmerKernel (μ : ℝ) (Real.log (m : ℝ) / L) := by
    have hx_nn : 0 ≤ Real.log (m : ℝ) / L := div_nonneg hlogm_nn hL_pos.le
    have hx_lt : |Real.log (m : ℝ) / L| < 1 / 2 := by
      rw [abs_of_nonneg hx_nn, div_lt_iff₀ hL_pos]
      have hWμ : 16 ≤ W * (μ : ℝ) := by nlinarith only [hW4, hμ_real]
      calc Real.log (m : ℝ) ≤ ρ := hlogm_le_ρ
        _ < 16 * ρ := by linarith only [hrho_pos]
        _ ≤ (W * (μ : ℝ)) * ρ := mul_le_mul_of_nonneg_right hWμ hrho_pos.le
        _ = 1 / 2 * L := by dsimp only [L]; ring
    have hsq_le : (Real.log (m : ℝ) / L) ^ 2 ≤ 1 / (64 * (μ : ℝ) ^ 2) := by
      have h1 : Real.log (m : ℝ) / L ≤ 1 / (8 * (μ : ℝ)) := by
        rw [div_le_div_iff₀ hL_pos (by positivity)]
        have h2W : 8 ≤ 2 * W := by linarith only [hW4]
        calc Real.log (m : ℝ) * (8 * (μ : ℝ)) ≤ ρ * (8 * (μ : ℝ)) :=
              mul_le_mul_of_nonneg_right hlogm_le_ρ (by positivity)
          _ ≤ ρ * (2 * W * (μ : ℝ)) :=
              mul_le_mul_of_nonneg_left (by nlinarith only [h2W, hμ_pos]) hrho_pos.le
          _ = 1 * L := by dsimp only [L]; ring
      calc (Real.log (m : ℝ) / L) ^ 2 ≤ (1 / (8 * (μ : ℝ))) ^ 2 :=
            pow_le_pow_left₀ hx_nn h1 2
        _ = 1 / (64 * (μ : ℝ) ^ 2) := by ring
    have hexp_arg : -2 ≤ -2 * ((μ : ℝ) - 1 / 2) * (Real.log (m : ℝ) / L) ^ 2 := by
      have h1 : 2 * ((μ : ℝ) - 1 / 2) * (Real.log (m : ℝ) / L) ^ 2 ≤
          2 * (μ : ℝ) * (1 / (64 * (μ : ℝ) ^ 2)) :=
        mul_le_mul (by linarith only [hμ_real]) hsq_le (sq_nonneg _) (by positivity)
      have h2 : 2 * (μ : ℝ) * (1 / (64 * (μ : ℝ) ^ 2)) ≤ 2 := by
        rw [show 2 * (μ : ℝ) * (1 / (64 * (μ : ℝ) ^ 2)) = 1 / (32 * (μ : ℝ)) by
          field_simp [hμ_pos.ne']; norm_num]
        rw [div_le_iff₀ (by positivity)]; nlinarith only [hμ_real]
      linarith only [h1, h2]
    have hgk :=
      farmerKernelNorm_mul_exp_le_farmerKernel (μ := (μ : ℝ)) (by exact_mod_cast hμ3) hx_lt
    have hg₀ := (hg_bounds (μ : ℝ) (by exact_mod_cast hμ3)).1
    have hcomb : c₁ * Real.exp (-2) ≤ farmerKernel (μ : ℝ) (Real.log (m : ℝ) / L) := by
      calc c₁ * Real.exp (-2) ≤ farmerKernelNorm (μ : ℝ) *
              Real.exp (-2 * ((μ : ℝ) - 1 / 2) * (Real.log (m : ℝ) / L) ^ 2) :=
            mul_le_mul hg₀ (Real.exp_le_exp.mpr hexp_arg) (Real.exp_pos _).le
              (farmerKernelNorm_nonneg (by positivity))
        _ ≤ farmerKernel (μ : ℝ) (Real.log (m : ℝ) / L) := hgk
    dsimp only [c_goal]; rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hcomb hc_main_pos.le
  have hmain := vonMangoldtDiff_main_ineq hF hG hE hagree isCase1 (W := W) hT16 hL4 hμ3 hm
  dsimp only at hmain
  have hm_expL : (m : ℝ) ≤ Real.exp L := by
    have hlogm_L : Real.log (m : ℝ) ≤ L := by
      have h2Wμ : 1 ≤ 2 * W * (μ : ℝ) := by nlinarith only [hW4, hμ_real]
      calc Real.log (m : ℝ) ≤ ρ := hlogm_le_ρ
        _ = 1 * ρ := (one_mul _).symm
        _ ≤ (2 * W * (μ : ℝ)) * ρ := mul_le_mul_of_nonneg_right h2Wμ hrho_pos.le
        _ = L := rfl
    calc (m : ℝ) = Real.exp (Real.log (m : ℝ)) := (Real.exp_log hm_pos).symm
      _ ≤ Real.exp L := Real.exp_le_exp.mpr hlogm_L
  have hterm1 :
      ‖(∫ t in T..(2 * T), (L : ℂ) * (m : ℂ) ^ (Complex.I * (t : ℂ)) *
          (dirichletTerm F t L (μ : ℝ) - dirichletTerm G t L (μ : ℝ))) -
        (T : ℂ) * (vonMangoldtDiff F G m / ((m : ℂ) ^ ((1 / 2 : ℂ)))) *
          (farmerKernel (μ : ℝ) (Real.log (m : ℝ) / L) : ℂ)‖ ≤
      (1 / 8) * (c_goal * T) := by
    have h1 := hDm T L (μ : ℝ) (by linarith only [hT16]) hL4 (by exact_mod_cast hμ3) hm_expL
    have h2 : C_Dm * auxGrowth isCase1 ε L ≤ C_Dm * Real.sqrt T :=
      mul_le_mul_of_nonneg_left haux_le hCDm_pos.le
    have h3 : C_Dm * Real.sqrt T ≤ (c_goal / 8) * T :=
      mul_sqrt_le_mul hCDm_pos.le hT_pos (by positivity)
        (by convert hCDm_sq_T using 2; ring)
    linarith only [h1, h2, h3]
  have hbad_vol : volume.real (badZeroSet F G T W ρ) ≤ C_bad * T / W := hbad hTb hW1
  have hterm2 :
      ∫ t in badZeroSet F G T W ρ,
          ‖(L : ℂ) * (dirichletTerm F t L (μ : ℝ) - dirichletTerm G t L (μ : ℝ))‖ ≤
        Real.sqrt (C_bad * (C₁ + 1)) * T / Real.sqrt W := by
    refine badSet_dirichlet_integral_le hF hG isCase1 hCbad hC₁ hW1 hT16 hL4 hbad_vol
      (hD_sq T L (μ : ℝ) (by linarith only [hT16]) hL4 (by exact_mod_cast hμ3)) ?_
    have hC₂_sqrt : C₂ ≤ Real.sqrt T := by
      rw [← Real.sqrt_sq hC₂_pos.le]; exact Real.sqrt_le_sqrt hC₂_sq_T
    calc C₂ * auxGrowth isCase1 ε L ≤ C₂ * Real.sqrt T :=
          mul_le_mul_of_nonneg_left haux_le hC₂_pos.le
      _ ≤ Real.sqrt T * Real.sqrt T := mul_le_mul_of_nonneg_right hC₂_sqrt (Real.sqrt_nonneg _)
      _ = T := Real.mul_self_sqrt hT_pos.le
  have hterm4 :
      ∫ t in badZeroSet F G T W ρ,
          ‖(L : ℂ) * (archimedeanTerm F t L (μ : ℝ) - archimedeanTerm G t L (μ : ℝ))‖ ≤
        2 * C_bad * (C_HF + C_HG) * T / Real.sqrt W :=
    badSet_archimedean_integral_le hF hG hd isCase1 hCbad hCHF hCHG hW1 hT16 hL4 hμ3 h2μ_LT
      hμ14_LT hHF hHG hbad_vol hE_le
  have hterm24 :
      (∫ t in badZeroSet F G T W ρ,
          ‖(L : ℂ) * (dirichletTerm F t L (μ : ℝ) - dirichletTerm G t L (μ : ℝ))‖) +
        (∫ t in badZeroSet F G T W ρ,
          ‖(L : ℂ) * (archimedeanTerm F t L (μ : ℝ) - archimedeanTerm G t L (μ : ℝ))‖) ≤
      (1 / 8) * (c_goal * T) := by
    have hW_lb : 8 * K_W / c_goal ≤ Real.sqrt W := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 8 * K_W / c_goal)]
      exact Real.sqrt_le_sqrt (le_max_right _ _)
    have hKW_div : K_W / Real.sqrt W ≤ c_goal / 8 := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hW_pos)]
      rw [div_le_iff₀' hc_goal_pos] at hW_lb
      linarith only [hW_lb]
    calc (∫ t in badZeroSet F G T W ρ,
            ‖(L : ℂ) * (dirichletTerm F t L (μ : ℝ) - dirichletTerm G t L (μ : ℝ))‖) +
          (∫ t in badZeroSet F G T W ρ,
            ‖(L : ℂ) * (archimedeanTerm F t L (μ : ℝ) - archimedeanTerm G t L (μ : ℝ))‖)
        ≤ Real.sqrt (C_bad * (C₁ + 1)) * T / Real.sqrt W +
            2 * C_bad * (C_HF + C_HG) * T / Real.sqrt W := add_le_add hterm2 hterm4
      _ = (K_W / Real.sqrt W) * T := by dsimp only [K_W]; ring
      _ ≤ (c_goal / 8) * T := mul_le_mul_of_nonneg_right hKW_div hT_pos.le
      _ = (1 / 8) * (c_goal * T) := by ring
  have hterm3 :
      ‖∫ t in T..(2 * T), (L : ℂ) * (m : ℂ) ^ (Complex.I * (t : ℂ)) *
          (archimedeanTerm F t L (μ : ℝ) - archimedeanTerm G t L (μ : ℝ))‖ ≤
      (2 / 8) * (c_goal * T) := by
    have h1 := hHint (by linarith only [hT16]) hμ3 hL4 h2μ_LT hμ14_LT
    have hE2T : farmerErrorE (μ : ℝ) (2 * T) ≤ farmerErrorE (μ : ℝ) T := by
      rw [farmerErrorE_def, farmerErrorE_def]
      gcongr
      · exact (farmerConstC_pos hμ_pos).le
      · linarith only [hT_pos]
    have hE_sum : T * (farmerConstC (μ : ℝ) / T) +
        farmerErrorE (μ : ℝ) (2 * T) + farmerErrorE (μ : ℝ) T ≤ (3 * C_st + 2) * Real.sqrt T := by
      have hTf : T * (farmerConstC (μ : ℝ) / T) = farmerConstC (μ : ℝ) := by
        field_simp [hT_pos.ne']
      have h1_sqrt : 1 ≤ Real.sqrt T := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith only [hT16])
      have hCμ_div_le : farmerConstC (μ : ℝ) / T ≤ C_st * Real.sqrt T := by
        calc farmerConstC (μ : ℝ) / T ≤ farmerConstC (μ : ℝ) / 1 :=
              div_le_div_of_nonneg_left (farmerConstC_pos hμ_pos).le zero_lt_one
                (by linarith only [hT16])
          _ = farmerConstC (μ : ℝ) := div_one _
          _ ≤ C_st * Real.sqrt T := hCμ_le
      have hET : farmerErrorE (μ : ℝ) T ≤ C_st * Real.sqrt T + Real.sqrt T := by
        rw [farmerErrorE_def]; linarith only [hCμ_div_le, h1_sqrt]
      linarith only [hTf, hCμ_le, hE2T, hET]
    have hμ_part : C_Hint * (μ : ℝ) ^ (-(1 / 4 : ℝ)) ≤ c_goal / 8 :=
      mul_rpow_neg_quarter_le hCHint.le hμ_pos (by positivity)
        (by have h4 : (8 * C_Hint / c_goal) ^ 4 ≤ M_μ := le_max_right _ _
            have hle := h4.trans hMμ_lt_μ.le
            convert hle using 2; ring)
    have hCst_part : C_Hint * (3 * C_st + 2) * Real.sqrt T ≤ (c_goal / 8) * T :=
      mul_sqrt_le_mul (by positivity) hT_pos (by positivity)
        (by convert hCHint_sq_T using 2; ring)
    calc ‖∫ t in T..(2 * T), (L : ℂ) * (m : ℂ) ^ (Complex.I * (t : ℂ)) *
            (archimedeanTerm F t L (μ : ℝ) - archimedeanTerm G t L (μ : ℝ))‖
        ≤ C_Hint * (T * ((μ : ℝ) ^ (-(1 / 4 : ℝ)) + farmerConstC (μ : ℝ) / T) +
            farmerErrorE (μ : ℝ) (2 * T) + farmerErrorE (μ : ℝ) T) := h1
      _ = (C_Hint * (μ : ℝ) ^ (-(1 / 4 : ℝ))) * T +
            C_Hint * (T * (farmerConstC (μ : ℝ) / T) +
              farmerErrorE (μ : ℝ) (2 * T) + farmerErrorE (μ : ℝ) T) := by ring
      _ ≤ (c_goal / 8) * T + C_Hint * ((3 * C_st + 2) * Real.sqrt T) :=
          add_le_add (mul_le_mul_of_nonneg_right hμ_part hT_pos.le)
            (mul_le_mul_of_nonneg_left hE_sum hCHint.le)
      _ = (c_goal / 8) * T + C_Hint * (3 * C_st + 2) * Real.sqrt T := by ring
      _ ≤ (c_goal / 8) * T + (c_goal / 8) * T := add_le_add le_rfl hCst_part
      _ = (2 / 8) * (c_goal * T) := by ring
  have hterm5 :
      L * ∫ t in Set.Icc T (2 * T) \ badZeroSet F G T W ρ,
          ‖zeroSumTerm F t L (μ : ℝ) - zeroSumTerm G t L (μ : ℝ)‖ ≤
        (2 / 8) * (c_goal * T) := by
    have hgz := goodSet_zeroSum_tail_le (F := F) (G := G) isCase1 hCout hCin hCst hW4 hT16
      hlogT16 hμ4 hμ_lb hμ_ub hC_st (hgood_Z hTz hL4 hW1 hμ3)
    have hlogT_pos : 0 < Real.log T := by linarith only [hlogT16]
    have h5a : 32 * C_out * C_st * W ^ 2 * (Real.log T) ^ (-(1 / 4 : ℝ)) ≤ c_goal / 8 :=
      mul_rpow_neg_quarter_le (by positivity) hlogT_pos (by positivity)
        (by convert hlogT_out using 2; ring)
    have h5b : 12 * C_in * C_st * Real.exp 1 / Real.sqrt (Real.log T) ≤ c_goal / 8 :=
      div_sqrt_le (by positivity) hlogT_pos (by positivity)
        (by convert hlogT_in using 2; ring)
    have h5ab : 32 * C_out * C_st * W ^ 2 * (Real.log T) ^ (-(1 / 4 : ℝ)) +
        12 * C_in * C_st * Real.exp 1 / Real.sqrt (Real.log T) ≤ (2 / 8) * c_goal := by
      linarith only [h5a, h5b]
    calc L * ∫ t in Set.Icc T (2 * T) \ badZeroSet F G T W ρ,
            ‖zeroSumTerm F t L (μ : ℝ) - zeroSumTerm G t L (μ : ℝ)‖
        ≤ (32 * C_out * C_st * W ^ 2 * (Real.log T) ^ (-(1 / 4 : ℝ)) +
            12 * C_in * C_st * Real.exp 1 / Real.sqrt (Real.log T)) * T := hgz
      _ ≤ ((2 / 8) * c_goal) * T := mul_le_mul_of_nonneg_right h5ab hT_pos.le
      _ = (2 / 8) * (c_goal * T) := by ring
  have hlhs_lb : c_goal * T ≤ T * c_main * farmerKernel (μ : ℝ) (Real.log (m : ℝ) / L) := by
    calc c_goal * T = T * c_goal := mul_comm _ _
      _ ≤ T * (c_main * farmerKernel (μ : ℝ) (Real.log (m : ℝ) / L)) :=
          mul_le_mul_of_nonneg_left hkern_lb hT_pos.le
      _ = T * c_main * farmerKernel (μ : ℝ) (Real.log (m : ℝ) / L) := by ring
  have hcontra : c_goal * T ≤ (6 / 8) * (c_goal * T) := by
    linarith only [hlhs_lb, hmain, hterm1, hterm24, hterm3, hterm5]
  have hcgT_pos : 0 < c_goal * T := mul_pos hc_goal_pos hT_pos
  linarith only [hcontra, hcgT_pos]

/-- Under thin-prime agreement ($a_F(p) = a_G(p)$ outside a thin prime set $E$) and either
hypothesis (i) (`HasZeroCoincidenceBound`) or hypothesis (ii) (`HasPrimeSquareMeanBound`),
$\Lambda_F(m) = \Lambda_G(m)$ for every $m \in \mathbb{N}$ (Section 3, eq. (13)–(17)). -/
theorem vonMangoldtDiff_eq_zero {F G : SelbergLFunction}
    (hF : F.IsSelbergClass) (hG : G.IsSelbergClass) {E : Set ℕ} {δ : ℝ}
    (hE : IsThinPrimeSet E δ) (hagree : ∀ p : ℕ, p.Prime → p ∉ E → F.coeff p = G.coeff p)
    (hreg : HasZeroCoincidenceBound F G ∨ HasPrimeSquareMeanBound F G) (m : ℕ) :
    vonMangoldtDiff F G m = 0 := by
  rcases Nat.lt_or_ge m 2 with hm | hm
  · interval_cases m <;> simp [vonMangoldtDiff_def]
  · rcases hreg with h1 | h2
    · exact vonMangoldtDiff_eq_zero_of_case hF hG hE hagree true
        (fun _ ↦ h1) (fun h ↦ Bool.noConfusion h) hm
    · exact vonMangoldtDiff_eq_zero_of_case hF hG hE hagree false
        (fun h ↦ Bool.noConfusion h) (fun _ ↦ h2) hm

/-! ### 4. Strong Multiplicity One (Theorem 1.1) -/

/-- Equivalence between agreement of Dirichlet coefficients $a_F(p) = a_G(p)$ and
Euler-product logarithm coefficients $b_F(p) = b_G(p)$ at any prime $p$ (Theorem 1.1). -/
theorem coeff_prime_eq_iff_logDerivCoeff_eq {F G : SelbergLFunction}
    (hF : F.IsSelbergClass) (hG : G.IsSelbergClass) {p : ℕ} (hp : p.Prime) :
    F.coeff p = G.coeff p ↔ F.logDerivCoeff p = G.logDerivCoeff p := by
  rw [logDerivCoeff_prime_eq_coeff hF hp, logDerivCoeff_prime_eq_coeff hG hp]

/-- **Strong Multiplicity One for the Selberg Class** (Theorem 1.1, eq. (1), (i), (ii)):
if $F, G \in \mathcal{S}$ satisfy $a_F(p) = a_G(p)$ outside a thin prime set $E$ and either
(i) $|Z_F(T) \triangle Z_G(T)| = O(T \log T / \log \log T)$ or
(ii) $\sum_{p \le e^x} |a_F(p^2) - a_G(p^2)|^2 p^{-1} \log p \ll_\varepsilon
\exp(\varepsilon x / \log x)$
for every $\varepsilon > 0$, then $F$ and $G$ agree completely: all Dirichlet coefficients $a_F(n) =
a_G(n)$ ($n \ge 1$), Euler-product coefficients $b_F = b_G$, pole orders $m_F = m_G$, degrees
$d_F = d_G$, values $F(s) = G(s)$ on $\mathrm{Re}(s) > 1$, and global desingularized entire
continuations $(s - 1)^{m_F} F(s) = (s - 1)^{m_G} G(s)$ on $\mathbb{C}$. -/
theorem strong_multiplicity_one {F G : SelbergLFunction}
    (hF : F.IsSelbergClass) (hG : G.IsSelbergClass) {E : Set ℕ} {δ : ℝ}
    (hE : IsThinPrimeSet E δ) (hagree : ∀ p : ℕ, p.Prime → p ∉ E → F.coeff p = G.coeff p)
    (hreg : HasZeroCoincidenceBound F G ∨ HasPrimeSquareMeanBound F G) :
    (∀ n ≥ 1, F.coeff n = G.coeff n) ∧
      F.logDerivCoeff = G.logDerivCoeff ∧
      F.poleOrder = G.poleOrder ∧
      F.degree = G.degree ∧
      (∀ s : ℂ, 1 < s.re → F.funVal s = G.funVal s) ∧
      (∀ s : ℂ,
        desingularizedEval (fun z ↦ (z - 1) ^ F.poleOrder * F.funVal z) s =
          desingularizedEval (fun z ↦ (z - 1) ^ G.poleOrder * G.funVal z) s) := by
  have hb_eq : F.logDerivCoeff = G.logDerivCoeff := by
    ext n
    rcases Nat.lt_or_ge n 2 with hn | hn
    · have hnot : ¬ IsPrimePow n := by
        interval_cases n
        · exact not_isPrimePow_zero
        · exact not_isPrimePow_one
      have hF0 : F.logDerivCoeff n = 0 :=
        by_contra fun h ↦ hnot (hF.eulerProduct_support n h)
      have hG0 : G.logDerivCoeff n = 0 :=
        by_contra fun h ↦ hnot (hG.eulerProduct_support n h)
      exact hF0.trans hG0.symm
    · have hvm := vonMangoldtDiff_eq_zero hF hG hE hagree hreg n
      rw [vonMangoldtDiff_def, F.genVonMangoldt_def, G.genVonMangoldt_def, sub_eq_zero] at hvm
      have hlog_ne : (Real.log (n : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
      exact mul_right_cancel₀ hlog_ne hvm
  have hfun_gt1 : ∀ s : ℂ, 1 < s.re → F.funVal s = G.funVal s := fun s hs ↦ by
    rw [← hF.eulerProduct_eq s hs, ← hG.eulerProduct_eq s hs, hb_eq]
  have ha_eq : ∀ n ≥ 1, F.coeff n = G.coeff n := fun n hn ↦ by
    have hF_abs : LSeries.abscissaOfAbsConv F.coeff < ⊤ :=
      (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun x hx ↦
        hF.dirichlet_summable x (by simpa using hx)).trans_lt (EReal.coe_lt_top 1)
    have hG_abs : LSeries.abscissaOfAbsConv G.coeff < ⊤ :=
      (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun x hx ↦
        hG.dirichlet_summable x (by simpa using hx)).trans_lt (EReal.coe_lt_top 1)
    have hev : (fun x : ℝ ↦ LSeries F.coeff (x : ℂ)) =ᶠ[atTop]
        fun x : ℝ ↦ LSeries G.coeff (x : ℂ) := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      have hx_re : 1 < (x : ℂ).re := by simpa using hx
      rw [hF.dirichlet_eq (x : ℂ) hx_re, hG.dirichlet_eq (x : ℂ) hx_re, hfun_gt1 (x : ℂ) hx_re]
    exact LSeries.eq_of_LSeries_eventually_eq hF_abs hG_abs hev (by omega)
  have hpole : F.poleOrder = G.poleOrder := poleOrder_eq_of_thin_prime_agree hF hG hE hagree
  have hdeg : F.degree = G.degree := degree_eq_of_thin_prime_agree hF hG hE hagree
  have hdesing : ∀ s : ℂ,
      desingularizedEval (fun z ↦ (z - 1) ^ F.poleOrder * F.funVal z) s =
        desingularizedEval (fun z ↦ (z - 1) ^ G.poleOrder * G.funVal z) s := by
    let ψF : ℂ → ℂ := fun s ↦ desingularizedEval (fun z ↦ (z - 1) ^ F.poleOrder * F.funVal z) s
    let ψG : ℂ → ℂ := fun s ↦ desingularizedEval (fun z ↦ (z - 1) ^ G.poleOrder * G.funVal z) s
    have hψ_anF : AnalyticOnNhd ℂ ψF Set.univ := fun s _ ↦ hF.analyticContinuation.analyticAt s
    have hψ_anG : AnalyticOnNhd ℂ ψG Set.univ := fun s _ ↦ hG.analyticContinuation.analyticAt s
    have hfreq : ∃ᶠ z in 𝓝[≠] (2 : ℂ), ψF z = ψG z := by
      have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
      refine ((Filter.eventually_of_mem (hopen.mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re))
        fun z hz ↦ ?_).filter_mono nhdsWithin_le_nhds).frequently
      have hcF : ContinuousAt (fun w : ℂ ↦ (w - 1) ^ F.poleOrder * F.funVal w) z :=
        ((continuousAt_id.sub continuousAt_const).pow F.poleOrder).mul
          (hF.continuousAt_funVal_of_one_lt_re hz)
      have hcG : ContinuousAt (fun w : ℂ ↦ (w - 1) ^ G.poleOrder * G.funVal w) z :=
        ((continuousAt_id.sub continuousAt_const).pow G.poleOrder).mul
          (hG.continuousAt_funVal_of_one_lt_re hz)
      dsimp only [ψF, ψG]
      rw [desingularizedEval_eq_of_continuousAt hcF, desingularizedEval_eq_of_continuousAt hcG,
        hpole, hfun_gt1 z hz]
    exact fun s ↦ hψ_anF.eqOn_of_preconnected_of_frequently_eq hψ_anG isPreconnected_univ
      (Set.mem_univ (2 : ℂ)) hfreq (Set.mem_univ s)
  exact ⟨ha_eq, hb_eq, hpole, hdeg, hfun_gt1, hdesing⟩

/-- Pointwise equality $F(s) = G(s)$ at every common continuity point $s \in \mathbb{C}$ under
the hypotheses of `strong_multiplicity_one` (covering all $s \ne 1$ away from poles as well as
$s = 1$ whenever $m_F = m_G = 0$). -/
theorem funVal_eq_of_continuousAt_of_thin_prime_agree {F G : SelbergLFunction}
    (hF : F.IsSelbergClass) (hG : G.IsSelbergClass) {E : Set ℕ} {δ : ℝ}
    (hE : IsThinPrimeSet E δ) (hagree : ∀ p : ℕ, p.Prime → p ∉ E → F.coeff p = G.coeff p)
    (hreg : HasZeroCoincidenceBound F G ∨ HasPrimeSquareMeanBound F G)
    {s : ℂ} (hFs : ContinuousAt F.funVal s) (hGs : ContinuousAt G.funVal s) :
    F.funVal s = G.funVal s := by
  obtain ⟨_, _, hpole, _, _, hdesing⟩ := strong_multiplicity_one hF hG hE hagree hreg
  have hcF : ContinuousAt (fun z : ℂ ↦ (z - 1) ^ F.poleOrder * F.funVal z) s :=
    ((continuousAt_id.sub continuousAt_const).pow F.poleOrder).mul hFs
  have hcG : ContinuousAt (fun z : ℂ ↦ (z - 1) ^ G.poleOrder * G.funVal z) s :=
    ((continuousAt_id.sub continuousAt_const).pow G.poleOrder).mul hGs
  have hval := hdesing s
  rw [desingularizedEval_eq_of_continuousAt hcF, desingularizedEval_eq_of_continuousAt hcG,
    hpole] at hval
  by_cases hs1 : s = 1
  · subst hs1
    have hmG : G.poleOrder = 0 := by
      by_contra hne
      have hc0 : ContinuousAt (fun z : ℂ ↦ (z - 1) ^ 0 * G.funVal z) 1 := by
        simpa only [pow_zero, one_mul] using hGs
      exact hG.not_continuousAt_of_lt_poleOrder (Nat.pos_of_ne_zero hne) hc0
    simpa [hmG] using hval
  · exact mul_left_cancel₀ (pow_ne_zero G.poleOrder (sub_ne_zero.mpr hs1)) hval

/-- Joint non-vacuity witness showing all hypotheses of `strong_multiplicity_one` and
`vonMangoldtDiff_eq_zero` hold simultaneously on the canonical Riemann zeta function
`SelbergLFunction.riemannZeta` with non-empty thin prime set `{2}`. -/
theorem strong_multiplicity_one_hypotheses_nonvacuous :
    let F := SelbergLFunction.riemannZeta
    let G := SelbergLFunction.riemannZeta
    let E : Set ℕ := {2}
    let δ : ℝ := 1 / 4
    F.IsSelbergClass ∧ G.IsSelbergClass ∧ IsThinPrimeSet E δ ∧
      (∀ p : ℕ, p.Prime → p ∉ E → F.coeff p = G.coeff p) ∧
      HasZeroCoincidenceBound F G ∧ HasPrimeSquareMeanBound F G := by
  refine ⟨SelbergLFunction.isSelbergClass_riemannZeta,
    SelbergLFunction.isSelbergClass_riemannZeta,
    isThinPrimeSet_of_finite (Set.finite_singleton 2), fun _ _ _ ↦ rfl, ?_, ?_⟩
  · refine ⟨0, 4, le_rfl, fun T _ ↦ ?_⟩
    simp only [multisetSymmDiff_self, Multiset.card_zero, Nat.cast_zero, zero_mul]
    exact le_rfl
  · refine fun ε _ ↦ ⟨0, 2, le_rfl, fun x _ ↦ ?_⟩
    simp only [primeSquareMeanSum_self, zero_mul, le_rfl]

end

end Papers.arxiv_2101_02771
