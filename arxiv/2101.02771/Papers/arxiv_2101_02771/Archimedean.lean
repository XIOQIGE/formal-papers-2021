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

public import Papers.arxiv_2101_02771.DigammaBounds

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Archimedean Explicit-Formula Estimates for the Selberg Class

Single-point and integrated archimedean explicit-formula estimates in Michael Farmer,
*"Strong multiplicity one for the Selberg class"* (`arXiv:2101.02771`, Sections 2–4):

1. **Single-point archimedean term estimate (Lemma 2.1)** (`norm_archimedeanTerm_sub_le`):
   for $F \in \mathcal{S}$, $T \ge 4$, $t \in [T, 2T]$, $\mu \in \mathbb{N}_{\ge 3}$, and $L \ge 4$
   satisfying $2\mu \le LT$ and $\mu^{1/4} \le LT/2$,
   $\|H_F(t, L, \mu) - g_\mu(0) d_F \log T / L\| \ll_F E_\mu(T) / L$.
2. **Integrated archimedean difference estimate (Lemma 3.1)**
   (`norm_intervalIntegral_archimedeanTerm_sub_le`): for $F, G \in \mathcal{S}$ with
   $d_F = d_G$ and $m \ge 2$,
   $\|\int_T^{2T} L m^{it} (H_F(t, L, \mu) - H_G(t, L, \mu))\,dt\| \ll_{F,G}
   T(\mu^{-1/4} + C_\mu / T) + E_\mu(2T) + E_\mu(T)$.

## Main declarations

- `Papers.«arxiv-2101.02771».norm_archimedeanTerm_sub_le`
- `Papers.«arxiv-2101.02771».norm_intervalIntegral_archimedeanTerm_sub_le`

## Source correspondence

- `main.tex` (`arXiv:2101.02771`):
  - Section 2 (Lemma 2.1, eq. (9)): `norm_archimedeanTerm_sub_le`.
  - Section 3 (Lemma 3.1): `norm_intervalIntegral_archimedeanTerm_sub_le`.
  - Section 4 (Proof of Lemma 2.1, eq. (18)–(22), and Proof of Lemma 3.1):
    `norm_archimedeanTerm_sub_le`, `norm_intervalIntegral_archimedeanTerm_sub_le`.
-/

public section

namespace Papers.arxiv_2101_02771

open Complex Filter MeasureTheory Set Topology SelbergClass

noncomputable section

/-! ### 1. Single-Point Archimedean Estimate (Lemma 2.1) -/

private def archimedeanLogSumDiff (F : SelbergLFunction) (T L t u : ℝ) : ℝ :=
  ∑ j : Fin F.numGamma, 2 * F.gammaScale j *
    (Real.log ‖gammaArg (F.gammaScale j) (F.gammaShift j) (u / L + t)‖ - Real.log T)

private lemma setIntegral_abs_farmerFourier_tail_le {μ : ℕ} (hμ : 3 ≤ μ) {R T : ℝ}
    (hT : 0 < T) (hR_one : 1 ≤ R) (hR_sq : T ≤ R ^ 2) :
    ∫ u in {u : ℝ | R ≤ |u|}, |farmerFourier (μ : ℝ) u| ≤ farmerConstC (μ : ℝ) / T := by
  have hμ_real : (3 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ
  have hR_pos : 0 < R := by linarith
  calc ∫ u in {u : ℝ | R ≤ |u|}, |farmerFourier (μ : ℝ) u|
      ≤ 2 * farmerConstC (μ : ℝ) / (((μ : ℝ) - 1) * R ^ ((μ : ℝ) - 1)) :=
        setIntegral_abs_farmerFourier_le hμ hR_pos
    _ ≤ farmerConstC (μ : ℝ) / T := by
        have hpow := sq_le_rpow_sub_one hR_one hμ_real
        have hden : 2 * T ≤ ((μ : ℝ) - 1) * R ^ ((μ : ℝ) - 1) := by nlinarith
        rw [div_le_div_iff₀
          (mul_pos (by linarith : (0 : ℝ) < (μ : ℝ) - 1) (Real.rpow_pos_of_pos hR_pos _)) hT]
        nlinarith [farmerConstC_pos (by linarith : (0 : ℝ) < (μ : ℝ))]

private lemma setIntegral_abs_farmerFourier_mul_abs_tail_le {μ : ℕ} (hμ : 3 ≤ μ) {T L : ℝ}
    (hT : 4 ≤ T) (hL : 4 ≤ L) :
    ∫ u in {u : ℝ | L * Real.sqrt T ≤ |u|}, |farmerFourier (μ : ℝ) u| * |u| ≤
      12 * farmerErrorE (μ : ℝ) T := by
  have hμ_real : (3 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ
  have hμ_pos : (0 : ℝ) < (μ : ℝ) := by linarith
  have hT_pos : 0 < T := by linarith
  have hsqT_ge : 2 ≤ Real.sqrt T := two_le_sqrt hT
  set A₁ : ℝ := L * Real.sqrt T
  have hA₁_ge : 8 ≤ A₁ := by dsimp [A₁]; nlinarith
  have hA₁_pos : 0 < A₁ := by linarith
  calc ∫ u in {u : ℝ | A₁ ≤ |u|}, |farmerFourier (μ : ℝ) u| * |u|
      ≤ 2 * farmerConstC (μ : ℝ) / (((μ : ℝ) - 2) * A₁ ^ ((μ : ℝ) - 2)) :=
        setIntegral_abs_farmerFourier_mul_abs_le hμ hA₁_pos
    _ ≤ 12 * farmerErrorE (μ : ℝ) T := by
        rcases eq_or_lt_of_le hμ with rfl | hμ4
        · have hC3 : farmerConstC ((3 : ℕ) : ℝ) ≤ 48 := by
            rw [farmerConstC_def, show ((3 : ℕ) : ℝ) + 1 = 4 by norm_num,
              show (4 : ℝ) = (3 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
            have hsq3 : 1 ≤ Real.sqrt ((3 : ℕ) : ℝ) := by
              rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]; exact Real.sqrt_le_sqrt (by norm_num)
            rw [div_le_iff₀ (by linarith)]; norm_num [Nat.factorial]
          have hden : 8 ≤ (((3 : ℕ) : ℝ) - 2) * A₁ ^ (((3 : ℕ) : ℝ) - 2) := by
            have hexp : ((3 : ℕ) : ℝ) - 2 = 1 := by norm_num
            rw [hexp, Real.rpow_one]; linarith
          calc 2 * farmerConstC ((3 : ℕ) : ℝ) /
                ((((3 : ℕ) : ℝ) - 2) * A₁ ^ (((3 : ℕ) : ℝ) - 2))
              ≤ (2 * 48) / 8 := div_le_div₀ (by positivity) (by linarith) (by norm_num) hden
            _ = 12 * 1 := by norm_num
            _ ≤ 12 * farmerErrorE ((3 : ℕ) : ℝ) T := by
                gcongr; exact one_le_farmerErrorE hμ_pos hT_pos
        · have hμ4' : (4 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ4
          have hpow : A₁ ^ (2 : ℝ) ≤ A₁ ^ ((μ : ℝ) - 2) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          rw [Real.rpow_two] at hpow
          have hL2 : 1 ≤ L ^ 2 := by nlinarith [hL]
          have hA1_sq : T ≤ A₁ ^ 2 := by
            dsimp [A₁]; rw [mul_pow, Real.sq_sqrt hT_pos.le]; nlinarith [hL2, hT_pos]
          have hden : 2 * T ≤ ((μ : ℝ) - 2) * A₁ ^ ((μ : ℝ) - 2) := by nlinarith
          have hle_CT : 2 * farmerConstC (μ : ℝ) / (((μ : ℝ) - 2) * A₁ ^ ((μ : ℝ) - 2)) ≤
              farmerConstC (μ : ℝ) / T := by
            rw [div_le_div_iff₀
              (mul_pos (by linarith : (0 : ℝ) < (μ : ℝ) - 2) (Real.rpow_pos_of_pos hA₁_pos _))
              hT_pos]
            nlinarith [farmerConstC_pos hμ_pos]
          calc 2 * farmerConstC (μ : ℝ) / (((μ : ℝ) - 2) * A₁ ^ ((μ : ℝ) - 2))
              ≤ farmerConstC (μ : ℝ) / T := hle_CT
            _ ≤ farmerErrorE (μ : ℝ) T := by rw [farmerErrorE_def]; linarith
            _ ≤ 12 * farmerErrorE (μ : ℝ) T := by linarith [farmerErrorE_pos hμ_pos hT_pos]

private lemma abs_integral_farmerFourier_mul_log_sub_le {F : SelbergLFunction}
    (hF : F.IsSelbergClass) {c₂ : ℝ} (hc₂ : farmerKernelNorm (3 : ℝ) ≤ c₂)
    {M₁ M₂ : Fin F.numGamma → ℝ} (hM₁ : ∀ j, 0 < M₁ j) (hM₂ : ∀ j, 0 < M₂ j)
    (hlog_t : ∀ j {T t : ℝ}, 4 ≤ T → t ∈ Set.Icc T (2 * T) →
      |Real.log (F.gammaScale j * t) - Real.log T| ≤ M₁ j)
    (hlog_small : ∀ j {T t u L : ℝ}, 4 ≤ T → t ∈ Set.Icc T (2 * T) → 4 ≤ L →
      |u| ≤ L * Real.sqrt T →
      |Real.log ‖gammaArg (F.gammaScale j) (F.gammaShift j) (u / L + t)‖ -
        Real.log (F.gammaScale j * t)| ≤ M₂ j / Real.sqrt T)
    (hlog_large : ∀ j {T t u L : ℝ}, 4 ≤ T → t ∈ Set.Icc T (2 * T) → 4 ≤ L →
      L * Real.sqrt T ≤ |u| →
      |Real.log ‖gammaArg (F.gammaScale j) (F.gammaShift j) (u / L + t)‖ - Real.log T| ≤
        M₂ j * (1 + |u|))
    {T t L : ℝ} {μ : ℕ} (hT : 4 ≤ T) (ht : t ∈ Set.Icc T (2 * T)) (hμ : 3 ≤ μ) (hL : 4 ≤ L)
    (hker_le : farmerKernelNorm (μ : ℝ) ≤ c₂)
    (hint_ψ : Integrable fun u : ℝ ↦ farmerFourier (μ : ℝ) u * archimedeanLogSumDiff F T L t u) :
    |∫ u : ℝ, farmerFourier (μ : ℝ) u * archimedeanLogSumDiff F T L t u| ≤
      ((2 * Real.pi * c₂ + 1) * (∑ j : Fin F.numGamma, 2 * F.gammaScale j * M₁ j) +
        16 * (∑ j : Fin F.numGamma, 2 * F.gammaScale j * M₂ j)) * farmerErrorE (μ : ℝ) T := by
  have hc₂_nn : 0 ≤ c₂ := (farmerKernelNorm_nonneg (by norm_num)).trans hc₂
  have hμ_real : (3 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ
  have hμ_pos : (0 : ℝ) < (μ : ℝ) := by linarith
  have hT_pos : 0 < T := by linarith
  have hL_pos : 0 < L := by linarith
  have hC_pos : 0 < farmerConstC (μ : ℝ) := farmerConstC_pos hμ_pos
  have hE_ge : 1 ≤ farmerErrorE (μ : ℝ) T := one_le_farmerErrorE hμ_pos hT_pos
  have hsqT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
  have hsqT_ge : 2 ≤ Real.sqrt T := two_le_sqrt hT
  set C_small : ℝ := ∑ j : Fin F.numGamma, 2 * F.gammaScale j * M₁ j
  set C_sq : ℝ := ∑ j : Fin F.numGamma, 2 * F.gammaScale j * M₂ j
  have hC_small_nn : 0 ≤ C_small := Finset.sum_nonneg fun j _ ↦ by
    have := (hF.gammaScale_pos j).le; have := (hM₁ j).le; positivity
  have hC_sq_nn : 0 ≤ C_sq := Finset.sum_nonneg fun j _ ↦ by
    have := (hF.gammaScale_pos j).le; have := (hM₂ j).le; positivity
  set A₁ : ℝ := L * Real.sqrt T
  have hA₁_pos : 0 < A₁ := mul_pos hL_pos hsqT_pos
  have hL2 : 1 ≤ L ^ 2 := by nlinarith [hL]
  have htail_A₁ : ∫ u in {u : ℝ | A₁ ≤ |u|}, |farmerFourier (μ : ℝ) u| ≤
      farmerConstC (μ : ℝ) / T :=
    setIntegral_abs_farmerFourier_tail_le hμ hT_pos (by dsimp [A₁]; nlinarith [hL])
      (by dsimp [A₁]; rw [mul_pow, Real.sq_sqrt hT_pos.le]; nlinarith [hL2, hT_pos])
  have htail_A₁_mul : ∫ u in {u : ℝ | A₁ ≤ |u|}, |farmerFourier (μ : ℝ) u| * |u| ≤
      12 * farmerErrorE (μ : ℝ) T :=
    setIntegral_abs_farmerFourier_mul_abs_tail_le hμ hT hL
  have hdisj_A₁ : Disjoint (Set.Icc (-A₁) A₁) (Set.Icc (-A₁) A₁)ᶜ := disjoint_compl_right
  rw [← setIntegral_univ, ← Set.union_compl_self (Set.Icc (-A₁) A₁),
    setIntegral_union hdisj_A₁ measurableSet_Icc.compl hint_ψ.integrableOn hint_ψ.integrableOn]
  let ψ_const : ℝ :=
    ∑ j : Fin F.numGamma, 2 * F.gammaScale j * (Real.log (F.gammaScale j * t) - Real.log T)
  let ψ_rem : ℝ → ℝ := fun u ↦
    ∑ j : Fin F.numGamma, 2 * F.gammaScale j *
      (Real.log ‖gammaArg (F.gammaScale j) (F.gammaShift j) (u / L + t)‖ -
        Real.log (F.gammaScale j * t))
  have hψ_split : ∀ u : ℝ, archimedeanLogSumDiff F T L t u = ψ_const + ψ_rem u := fun u ↦ by
    dsimp [archimedeanLogSumDiff, ψ_const, ψ_rem]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hψ_const_le : |ψ_const| ≤ C_small := by
    dsimp [ψ_const, C_small]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos (hF.gammaScale_pos j)]
    have := hlog_t j hT ht; nlinarith [hF.gammaScale_pos j]
  have hcompl_sub : (Set.Icc (-A₁) A₁)ᶜ ⊆ {u : ℝ | A₁ ≤ |u|} := fun u hu ↦ by
    simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, Set.mem_ofPred_eq] at hu ⊢
    rcases hu with h1 | h2
    · exact (by linarith : A₁ ≤ -u).trans (neg_le_abs u)
    · exact h2.le.trans (le_abs_self u)
  have hIcc_int_fourier : |∫ u in Set.Icc (-A₁) A₁, farmerFourier (μ : ℝ) u| ≤
      (2 * Real.pi * c₂ + 1) * farmerErrorE (μ : ℝ) T := by
    have htot : (∫ u in Set.Icc (-A₁) A₁, farmerFourier (μ : ℝ) u) +
        ∫ u in (Set.Icc (-A₁) A₁)ᶜ, farmerFourier (μ : ℝ) u =
        ∫ u : ℝ, farmerFourier (μ : ℝ) u := by
      rw [← setIntegral_union hdisj_A₁ measurableSet_Icc.compl
        (integrable_farmerFourier hμ_real).integrableOn
        (integrable_farmerFourier hμ_real).integrableOn, Set.union_compl_self, setIntegral_univ]
    have hcompl_le : |∫ u in (Set.Icc (-A₁) A₁)ᶜ, farmerFourier (μ : ℝ) u| ≤
        farmerConstC (μ : ℝ) / T :=
      (abs_integral_le_integral_abs).trans
        ((setIntegral_mono_set (integrable_farmerFourier hμ_real).abs.integrableOn
          (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hcompl_sub.eventuallySubset).trans
          htail_A₁)
    have htot_le : |∫ u : ℝ, farmerFourier (μ : ℝ) u| ≤ 2 * Real.pi * c₂ := by
      rw [integral_farmerFourier hμ_real, farmerKernel_zero, abs_mul,
        abs_of_pos (mul_pos two_pos Real.pi_pos),
        abs_of_nonneg (farmerKernelNorm_nonneg hμ_pos.le)]
      exact mul_le_mul_of_nonneg_left hker_le (by positivity)
    have heq_sub : ∫ u in Set.Icc (-A₁) A₁, farmerFourier (μ : ℝ) u =
        (∫ u : ℝ, farmerFourier (μ : ℝ) u) -
          ∫ u in (Set.Icc (-A₁) A₁)ᶜ, farmerFourier (μ : ℝ) u := by linarith
    calc |∫ u in Set.Icc (-A₁) A₁, farmerFourier (μ : ℝ) u|
        ≤ |∫ u : ℝ, farmerFourier (μ : ℝ) u| +
            |∫ u in (Set.Icc (-A₁) A₁)ᶜ, farmerFourier (μ : ℝ) u| := by
          rw [heq_sub]; exact abs_sub _ _
      _ ≤ 2 * Real.pi * c₂ + farmerConstC (μ : ℝ) / T := by linarith
      _ ≤ (2 * Real.pi * c₂ + 1) * farmerErrorE (μ : ℝ) T := by
          have : farmerConstC (μ : ℝ) / T ≤ farmerErrorE (μ : ℝ) T := by
            rw [farmerErrorE_def]; linarith
          have h2pic : 0 ≤ 2 * Real.pi * c₂ := by positivity
          nlinarith
  have hcentral : |∫ u in Set.Icc (-A₁) A₁,
      farmerFourier (μ : ℝ) u * archimedeanLogSumDiff F T L t u| ≤
      ((2 * Real.pi * c₂ + 1) * C_small + 3 * C_sq) * farmerErrorE (μ : ℝ) T := by
    have hint_c1 : IntegrableOn (fun u : ℝ ↦ farmerFourier (μ : ℝ) u * ψ_const)
        (Set.Icc (-A₁) A₁) :=
      ((integrable_farmerFourier hμ_real).mul_const ψ_const).integrableOn
    have hint_c2 : IntegrableOn (fun u : ℝ ↦ farmerFourier (μ : ℝ) u * ψ_rem u)
        (Set.Icc (-A₁) A₁) := by
      have heq : (fun u : ℝ ↦ farmerFourier (μ : ℝ) u * ψ_rem u) =
          fun u : ℝ ↦ farmerFourier (μ : ℝ) u * archimedeanLogSumDiff F T L t u -
            farmerFourier (μ : ℝ) u * ψ_const := by ext u; rw [hψ_split u]; ring
      rw [heq]; exact hint_ψ.integrableOn.sub hint_c1
    have hlin : ∫ u in Set.Icc (-A₁) A₁,
        farmerFourier (μ : ℝ) u * archimedeanLogSumDiff F T L t u =
        (∫ u in Set.Icc (-A₁) A₁, farmerFourier (μ : ℝ) u) * ψ_const +
          ∫ u in Set.Icc (-A₁) A₁, farmerFourier (μ : ℝ) u * ψ_rem u := by
      have heq : (fun u : ℝ ↦ farmerFourier (μ : ℝ) u * archimedeanLogSumDiff F T L t u) =
          fun u : ℝ ↦ farmerFourier (μ : ℝ) u * ψ_const + farmerFourier (μ : ℝ) u * ψ_rem u := by
        ext u; rw [hψ_split u]; ring
      rw [heq, integral_add hint_c1 hint_c2, integral_mul_const]
    have hrem_bound : |∫ u in Set.Icc (-A₁) A₁, farmerFourier (μ : ℝ) u * ψ_rem u| ≤
        3 * C_sq * farmerErrorE (μ : ℝ) T := by
      have hψ_rem_le : ∀ u ∈ Set.Icc (-A₁) A₁, |ψ_rem u| ≤ C_sq / Real.sqrt T := by
        intro u hu
        have hu_abs : |u| ≤ A₁ := abs_le.mpr hu
        dsimp [ψ_rem, C_sq]; rw [Finset.sum_div]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos (hF.gammaScale_pos j)]
        exact (mul_le_mul_of_nonneg_left (hlog_small j hT ht hL hu_abs)
          (mul_nonneg two_pos.le (hF.gammaScale_pos j).le)).trans_eq (by ring)
      have hsub_sqT : Set.Icc (-Real.sqrt T) (Real.sqrt T) ⊆ Set.Icc (-A₁) A₁ :=
        Set.Icc_subset_Icc (by dsimp [A₁]; nlinarith) (by dsimp [A₁]; nlinarith)
      have hdiff_sub : Set.Icc (-A₁) A₁ \ Set.Icc (-Real.sqrt T) (Real.sqrt T) ⊆
          {u : ℝ | Real.sqrt T ≤ |u|} := by
        intro u hu
        simp only [Set.mem_sdiff, Set.mem_Icc, not_and_or, not_le, Set.mem_ofPred_eq] at hu ⊢
        rcases hu.2 with h1 | h2
        · exact (by linarith : Real.sqrt T ≤ -u).trans (neg_le_abs u)
        · exact h2.le.trans (le_abs_self u)
      have htail_sqT : ∫ u in {u : ℝ | Real.sqrt T ≤ |u|}, |farmerFourier (μ : ℝ) u| ≤
          farmerConstC (μ : ℝ) / T :=
        setIntegral_abs_farmerFourier_tail_le hμ hT_pos (by linarith) (Real.sq_sqrt hT_pos.le).ge
      have hIcc_abs_le : ∫ u in Set.Icc (-A₁) A₁, |farmerFourier (μ : ℝ) u| ≤
          2 * Real.sqrt T + farmerConstC (μ : ℝ) / T := by
        rw [← Set.union_sdiff_cancel hsub_sqT,
          setIntegral_union disjoint_sdiff_self_right (measurableSet_Icc.diff measurableSet_Icc)
            (integrable_farmerFourier hμ_real).abs.integrableOn
            (integrable_farmerFourier hμ_real).abs.integrableOn]
        have h1_le : ∫ u in Set.Icc (-Real.sqrt T) (Real.sqrt T), |farmerFourier (μ : ℝ) u| ≤
            2 * Real.sqrt T := by
          have hconst : ∫ u in Set.Icc (-Real.sqrt T) (Real.sqrt T), |farmerFourier (μ : ℝ) u| ≤
              ∫ _ in Set.Icc (-Real.sqrt T) (Real.sqrt T), (1 : ℝ) := by
            refine setIntegral_mono_on (integrable_farmerFourier hμ_real).abs.integrableOn
              (integrableOn_const (by simp)) measurableSet_Icc fun u _ ↦ ?_
            exact (abs_farmerFourier_le hμ_real u).trans
              ((div_le_one (Real.sqrt_pos.mpr hμ_pos)).mpr
                ((by norm_num : (1 : ℝ) = Real.sqrt 1) ▸ Real.sqrt_le_sqrt (by linarith)))
          rw [setIntegral_const, Measure.real, Real.volume_Icc,
            ENNReal.toReal_ofReal (by linarith), smul_eq_mul, mul_one] at hconst; linarith
        have h2_le := setIntegral_mono_set (integrable_farmerFourier hμ_real).abs.integrableOn
          (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hdiff_sub.eventuallySubset
        linarith
      calc |∫ u in Set.Icc (-A₁) A₁, farmerFourier (μ : ℝ) u * ψ_rem u|
          ≤ ∫ u in Set.Icc (-A₁) A₁, |farmerFourier (μ : ℝ) u| * (C_sq / Real.sqrt T) := by
            refine (abs_integral_le_integral_abs).trans ?_
            refine setIntegral_mono_on hint_c2.abs
              ((integrable_farmerFourier hμ_real).abs.mul_const _).integrableOn measurableSet_Icc
              fun u hu ↦ ?_
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hψ_rem_le u hu) (abs_nonneg _)
        _ = (∫ u in Set.Icc (-A₁) A₁, |farmerFourier (μ : ℝ) u|) * (C_sq / Real.sqrt T) :=
            integral_mul_const _ _
        _ ≤ (2 * Real.sqrt T + farmerConstC (μ : ℝ) / T) * (C_sq / Real.sqrt T) := by gcongr
        _ = C_sq * (2 * (Real.sqrt T / Real.sqrt T) +
              (farmerConstC (μ : ℝ) / T) / Real.sqrt T) := by ring
        _ ≤ C_sq * (2 * 1 + farmerConstC (μ : ℝ) / T) := by
            rw [div_self hsqT_pos.ne']
            have hdiv : (farmerConstC (μ : ℝ) / T) / Real.sqrt T ≤ farmerConstC (μ : ℝ) / T :=
              div_le_self (div_nonneg hC_pos.le hT_pos.le) (by linarith)
            gcongr
        _ ≤ 3 * C_sq * farmerErrorE (μ : ℝ) T := by
            have : farmerConstC (μ : ℝ) / T ≤ farmerErrorE (μ : ℝ) T := by
              rw [farmerErrorE_def]; linarith
            nlinarith
    calc |∫ u in Set.Icc (-A₁) A₁, farmerFourier (μ : ℝ) u * archimedeanLogSumDiff F T L t u|
        ≤ |(∫ u in Set.Icc (-A₁) A₁, farmerFourier (μ : ℝ) u) * ψ_const| +
            |∫ u in Set.Icc (-A₁) A₁, farmerFourier (μ : ℝ) u * ψ_rem u| := by
          rw [hlin]; exact abs_add_le _ _
      _ = |∫ u in Set.Icc (-A₁) A₁, farmerFourier (μ : ℝ) u| * |ψ_const| +
            |∫ u in Set.Icc (-A₁) A₁, farmerFourier (μ : ℝ) u * ψ_rem u| := by rw [abs_mul]
      _ ≤ ((2 * Real.pi * c₂ + 1) * farmerErrorE (μ : ℝ) T) * C_small +
            3 * C_sq * farmerErrorE (μ : ℝ) T :=
          add_le_add (mul_le_mul hIcc_int_fourier hψ_const_le (abs_nonneg _)
            (mul_nonneg (by positivity) (farmerErrorE_pos hμ_pos hT_pos).le)) hrem_bound
      _ = ((2 * Real.pi * c₂ + 1) * C_small + 3 * C_sq) * farmerErrorE (μ : ℝ) T := by ring
  have htail_part : |∫ u in (Set.Icc (-A₁) A₁)ᶜ,
      farmerFourier (μ : ℝ) u * archimedeanLogSumDiff F T L t u| ≤
      13 * C_sq * farmerErrorE (μ : ℝ) T := by
    have hψ_large_le : ∀ u ∈ {u : ℝ | A₁ ≤ |u|},
        |archimedeanLogSumDiff F T L t u| ≤ C_sq * (1 + |u|) := by
      intro u hu; simp only [Set.mem_ofPred_eq] at hu
      dsimp [archimedeanLogSumDiff, C_sq]; rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos (hF.gammaScale_pos j)]
      exact (mul_le_mul_of_nonneg_left (hlog_large j hT ht hL hu)
        (mul_nonneg two_pos.le (hF.gammaScale_pos j).le)).trans_eq (by ring)
    have hint_tail_dom : IntegrableOn
        (fun u : ℝ ↦ C_sq * (|farmerFourier (μ : ℝ) u| + |farmerFourier (μ : ℝ) u| * |u|))
        {u : ℝ | A₁ ≤ |u|} := by
      have hbase := integrable_abs_farmerFourier_mul_one_add hμ one_pos
      have heq : (fun u : ℝ ↦
          C_sq * (|farmerFourier (μ : ℝ) u| + |farmerFourier (μ : ℝ) u| * |u|)) =
          fun u : ℝ ↦ C_sq * (|farmerFourier (μ : ℝ) (1 * u)| * (1 + |u|)) := by
        ext u; simp only [one_mul]; ring
      rw [heq]; exact (hbase.const_mul C_sq).integrableOn
    calc |∫ u in (Set.Icc (-A₁) A₁)ᶜ,
            farmerFourier (μ : ℝ) u * archimedeanLogSumDiff F T L t u|
        ≤ ∫ u in (Set.Icc (-A₁) A₁)ᶜ,
            |farmerFourier (μ : ℝ) u * archimedeanLogSumDiff F T L t u| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ u in {u : ℝ | A₁ ≤ |u|},
            |farmerFourier (μ : ℝ) u * archimedeanLogSumDiff F T L t u| :=
          setIntegral_mono_set hint_ψ.abs.integrableOn
            (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hcompl_sub.eventuallySubset
      _ ≤ ∫ u in {u : ℝ | A₁ ≤ |u|},
            C_sq * (|farmerFourier (μ : ℝ) u| + |farmerFourier (μ : ℝ) u| * |u|) := by
          refine setIntegral_mono_on hint_ψ.abs.integrableOn hint_tail_dom
            (measurableSet_Ici.preimage measurable_norm) fun u hu ↦ ?_
          rw [abs_mul]
          have h1 := mul_le_mul_of_nonneg_left (hψ_large_le u hu)
            (abs_nonneg (farmerFourier (μ : ℝ) u))
          linarith [show |farmerFourier (μ : ℝ) u| * (C_sq * (1 + |u|)) =
            C_sq * (|farmerFourier (μ : ℝ) u| + |farmerFourier (μ : ℝ) u| * |u|) by ring]
      _ = C_sq * ((∫ u in {u : ℝ | A₁ ≤ |u|}, |farmerFourier (μ : ℝ) u|) +
            ∫ u in {u : ℝ | A₁ ≤ |u|}, |farmerFourier (μ : ℝ) u| * |u|) := by
          rw [integral_const_mul, integral_add]
          · exact (integrable_farmerFourier hμ_real).abs.integrableOn
          · have hbase := integrable_abs_farmerFourier_mul_one_add hμ one_pos
            have hle : Integrable fun u : ℝ ↦ |farmerFourier (μ : ℝ) u| * |u| :=
              hbase.mono'
                ((continuous_farmerFourier hμ_real).abs.mul continuous_abs).aestronglyMeasurable
                (Filter.Eventually.of_forall fun u ↦ by
                  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
                  simp only [one_mul]; nlinarith [abs_nonneg (farmerFourier (μ : ℝ) u)])
            exact hle.integrableOn
      _ ≤ C_sq * (farmerConstC (μ : ℝ) / T + 12 * farmerErrorE (μ : ℝ) T) := by gcongr
      _ ≤ 13 * C_sq * farmerErrorE (μ : ℝ) T := by
          have : farmerConstC (μ : ℝ) / T ≤ farmerErrorE (μ : ℝ) T := by
            rw [farmerErrorE_def]; linarith
          nlinarith
  exact ((abs_add_le _ _).trans (add_le_add hcentral htail_part)).trans_eq (by ring)

/-- Single-point archimedean explicit-formula bound (Lemma 2.1, eq. (9)):
for $F \in \mathcal{S}$, there exists $C_F > 0$ such that for all $T \ge 4$, $t \in [T, 2T]$,
$\mu \in \mathbb{N}_{\ge 3}$, and $L \ge 4$ with $2\mu \le LT$ and $\mu^{1/4} \le LT / 2$,
$\left\| H_F(t, L, \mu) - g_\mu(0) \frac{d_F \log T}{L} \right\| \le C_F \frac{E_\mu(T)}{L}$. -/
theorem norm_archimedeanTerm_sub_le {F : SelbergLFunction} (hF : F.IsSelbergClass) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T t L : ℝ} {μ : ℕ},
      4 ≤ T → t ∈ Set.Icc T (2 * T) → 3 ≤ μ → 4 ≤ L →
      2 * (μ : ℝ) ≤ L * T → (μ : ℝ) ^ (1 / 4 : ℝ) ≤ L * T / 2 →
      ‖archimedeanTerm F t L (μ : ℝ) -
          (farmerKernel (μ : ℝ) 0 : ℂ) * ((F.degree * Real.log T / L : ℝ) : ℂ)‖ ≤
        C * farmerErrorE (μ : ℝ) T / L := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hnorm_bounds⟩ := exists_bounds_farmerKernelNorm
  choose C_dig hC_dig_pos hC_dig using fun j : Fin F.numGamma ↦
    exists_norm_digamma_sub_log_le (hF.gammaScale_pos j) (hF.gammaShift_re_nonneg j)
  choose c_g hc_g_pos hc_g using fun j : Fin F.numGamma ↦
    exists_norm_gammaArg_ge_one_add (hF.gammaScale_pos j) (hF.gammaShift_re_nonneg j)
  choose M₁ M₂ hM₁ hM₂ hlog_t hlog_small hlog_large using fun j : Fin F.numGamma ↦
    exists_log_gammaArg_bounds (hF.gammaScale_pos j) (hF.gammaShift_re_nonneg j)
  let C_dig_tot : ℝ := ∑ j : Fin F.numGamma, 2 * F.gammaScale j * (C_dig j / c_g j)
  let C_small : ℝ := ∑ j : Fin F.numGamma, 2 * F.gammaScale j * M₁ j
  let C_sq : ℝ := ∑ j : Fin F.numGamma, 2 * F.gammaScale j * M₂ j
  let C_tot : ℝ := 2 * c₂ * |Real.log F.conductor| +
    (1 / (2 * Real.pi)) * (9 * C_dig_tot + (2 * Real.pi * c₂ + 1) * C_small + 16 * C_sq) + 1
  have hC_dig_nn : 0 ≤ C_dig_tot := Finset.sum_nonneg fun j _ ↦ by
    have := (hF.gammaScale_pos j).le; have := (hC_dig_pos j).le; have := (hc_g_pos j).le; positivity
  have hC_small_nn : 0 ≤ C_small := Finset.sum_nonneg fun j _ ↦ by
    have := (hF.gammaScale_pos j).le; have := (hM₁ j).le; positivity
  have hC_sq_nn : 0 ≤ C_sq := Finset.sum_nonneg fun j _ ↦ by
    have := (hF.gammaScale_pos j).le; have := (hM₂ j).le; positivity
  have hC_tot : 0 < C_tot := by have := Real.pi_pos; dsimp [C_tot]; positivity
  refine ⟨C_tot, hC_tot, fun {T t L μ} hT ht hμ hL _ hA ↦ ?_⟩
  have hμ_real : (3 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ
  have hμ_pos : (0 : ℝ) < (μ : ℝ) := by linarith
  have hT_pos : 0 < T := by linarith
  have hL_pos : 0 < L := by linarith
  have hC_pos : 0 < farmerConstC (μ : ℝ) := farmerConstC_pos hμ_pos
  have hE_ge : 1 ≤ farmerErrorE (μ : ℝ) T := one_le_farmerErrorE hμ_pos hT_pos
  have hker_bounds := hnorm_bounds (μ : ℝ) hμ_real
  have hpi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hconst_int : ∀ c : ℂ,
      (1 / (2 * (Real.pi : ℂ))) * ∫ r : ℝ, (farmerFourier (μ : ℝ) (L * (r - t)) : ℂ) * c =
        (farmerKernel (μ : ℝ) 0 : ℂ) * (((1 / L : ℝ) : ℂ) * c) := fun c ↦ by
    have hint_c : (∫ r : ℝ, (farmerFourier (μ : ℝ) (L * (r - t)) : ℂ)) =
        ((∫ r : ℝ, farmerFourier (μ : ℝ) (L * (r - t)) : ℝ) : ℂ) := integral_ofReal
    rw [integral_mul_const, hint_c, integral_farmerFourier_comp_mul_sub hμ_real hL_pos t]
    push_cast; field_simp [hpi_ne, hL_pos.ne']
  have hcond_term : (1 / (2 * (Real.pi : ℂ))) *
      ∫ r : ℝ, (farmerFourier (μ : ℝ) (L * (r - t)) : ℂ) * (2 * (Real.log F.conductor : ℂ)) =
      (farmerKernel (μ : ℝ) 0 : ℂ) * ((2 * Real.log F.conductor / L : ℝ) : ℂ) := by
    rw [hconst_int]; push_cast; ring
  have hmain_term : (farmerKernel (μ : ℝ) 0 : ℂ) * ((F.degree * Real.log T / L : ℝ) : ℂ) =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ r : ℝ, (farmerFourier (μ : ℝ) (L * (r - t)) : ℂ) * ((F.degree * Real.log T : ℝ) : ℂ) := by
    rw [hconst_int]; push_cast; ring
  let Φ : ℝ → ℂ := fun r ↦
    (∑ j : Fin F.numGamma, gammaDigammaTerm F j r) - ((F.degree * Real.log T : ℝ) : ℂ)
  have hint_arch_r : Integrable fun r : ℝ ↦
      (farmerFourier (μ : ℝ) (L * (r - t)) : ℂ) * archimedeanLogDerivSum F r := by
    simpa [sub_add_cancel] using
      (integrable_archimedeanLogDerivSum_mul hF hL_pos hμ t).comp_sub_right t
  have hint_Φ_r : Integrable fun r : ℝ ↦ (farmerFourier (μ : ℝ) (L * (r - t)) : ℂ) * Φ r := by
    have heq_sub : (fun r : ℝ ↦ (farmerFourier (μ : ℝ) (L * (r - t)) : ℂ) * Φ r) =
        fun r : ℝ ↦ (farmerFourier (μ : ℝ) (L * (r - t)) : ℂ) * archimedeanLogDerivSum F r -
          (farmerFourier (μ : ℝ) (L * (r - t)) : ℂ) *
            (2 * (Real.log F.conductor : ℂ) + ((F.degree * Real.log T : ℝ) : ℂ)) := by
      ext r; dsimp [Φ]
      rw [archimedeanLogDerivSum_def]; simp_rw [gammaDigammaTerm_def, gammaArg_def]; ring
    rw [heq_sub]
    exact hint_arch_r.sub
      ((integrable_farmerFourier_comp_mul_sub hμ_real hL_pos.ne' t).mul_const _)
  have hsplit_arch : archimedeanTerm F t L (μ : ℝ) -
      (farmerKernel (μ : ℝ) 0 : ℂ) * ((F.degree * Real.log T / L : ℝ) : ℂ) =
      (farmerKernel (μ : ℝ) 0 : ℂ) * ((2 * Real.log F.conductor / L : ℝ) : ℂ) +
        (1 / (2 * (Real.pi : ℂ))) * ∫ r : ℝ, (farmerFourier (μ : ℝ) (L * (r - t)) : ℂ) * Φ r := by
    have hlin : (∫ r : ℝ,
        ((farmerFourier (μ : ℝ) (L * (r - t)) : ℂ) * (2 * (Real.log F.conductor : ℂ)) +
          (farmerFourier (μ : ℝ) (L * (r - t)) : ℂ) * Φ r)) =
        ∫ r : ℝ, ((farmerFourier (μ : ℝ) (L * (r - t)) : ℂ) * archimedeanLogDerivSum F r -
          (farmerFourier (μ : ℝ) (L * (r - t)) : ℂ) * ((F.degree * Real.log T : ℝ) : ℂ)) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
      dsimp [Φ]
      rw [archimedeanLogDerivSum_def]; simp_rw [gammaDigammaTerm_def, gammaArg_def]; ring
    rw [archimedeanTerm_def, hmain_term, ← hcond_term, ← mul_add,
      ← integral_add ((integrable_farmerFourier_comp_mul_sub hμ_real hL_pos.ne' t).mul_const _)
        hint_Φ_r,
      hlin, integral_sub hint_arch_r
        ((integrable_farmerFourier_comp_mul_sub hμ_real hL_pos.ne' t).mul_const _)]
    ring
  let D_term : ℝ → ℂ := fun u ↦
    ∑ j : Fin F.numGamma, (F.gammaScale j : ℂ) *
      ((Complex.digamma (gammaArg (F.gammaScale j) (F.gammaShift j) (u / L + t)) -
          Complex.log (gammaArg (F.gammaScale j) (F.gammaShift j) (u / L + t))) +
        starRingEnd ℂ
          (Complex.digamma (gammaArg (F.gammaScale j) (F.gammaShift j) (u / L + t)) -
            Complex.log (gammaArg (F.gammaScale j) (F.gammaShift j) (u / L + t))))
  have hΦ_eq : ∀ u : ℝ,
      Φ (u / L + t) = D_term u + ((archimedeanLogSumDiff F T L t u : ℝ) : ℂ) := by
    intro u; dsimp [Φ, D_term, archimedeanLogSumDiff]; simp_rw [gammaDigammaTerm_def]
    rw [F.degree_def]; push_cast
    rw [mul_assoc, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    set z := gammaArg (F.gammaScale j) (F.gammaShift j) (u / L + t)
    have hlog_conj : Complex.log z + starRingEnd ℂ (Complex.log z) =
        2 * ((Real.log ‖z‖ : ℝ) : ℂ) := by
      rw [Complex.add_conj, Complex.log_re]; push_cast; ring
    have hsub_conj : starRingEnd ℂ (Complex.digamma z - Complex.log z) =
        starRingEnd ℂ (Complex.digamma z) - starRingEnd ℂ (Complex.log z) := map_sub _ _ _
    rw [hsub_conj]; linear_combination (F.gammaScale j : ℂ) * hlog_conj
  have hD_norm : ∀ u : ℝ, ‖D_term u‖ ≤ C_dig_tot / (1 + |u / L + t|) := by
    intro u; dsimp [D_term, C_dig_tot]; rw [Finset.sum_div]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hF.gammaScale_pos j)]
    set z := gammaArg (F.gammaScale j) (F.gammaShift j) (u / L + t)
    have h1 : ‖(Complex.digamma z - Complex.log z) +
          starRingEnd ℂ (Complex.digamma z - Complex.log z)‖ ≤
        2 * (C_dig j / (c_g j * (1 + |u / L + t|))) := by
      calc ‖(Complex.digamma z - Complex.log z) +
              starRingEnd ℂ (Complex.digamma z - Complex.log z)‖
          ≤ 2 * ‖Complex.digamma z - Complex.log z‖ := norm_add_conj_le _
        _ ≤ 2 * (C_dig j / ‖z‖) := by gcongr; exact hC_dig j _
        _ ≤ 2 * (C_dig j / (c_g j * (1 + |u / L + t|))) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (hC_dig_pos j).le
                (mul_pos (hc_g_pos j) (by linarith [abs_nonneg (u / L + t)])) (hc_g j _)) two_pos.le
    calc F.gammaScale j * ‖(Complex.digamma z - Complex.log z) +
          starRingEnd ℂ (Complex.digamma z - Complex.log z)‖
        ≤ F.gammaScale j * (2 * (C_dig j / (c_g j * (1 + |u / L + t|)))) :=
          mul_le_mul_of_nonneg_left h1 (hF.gammaScale_pos j).le
      _ = 2 * F.gammaScale j * (C_dig j / c_g j) / (1 + |u / L + t|) := by
          field_simp [(hc_g_pos j).ne',
            (by linarith [abs_nonneg (u / L + t)] : 1 + |u / L + t| ≠ 0)]
  have hint_u : Integrable fun u : ℝ ↦ (farmerFourier (μ : ℝ) u : ℂ) * Φ (u / L + t) := by
    have hsc := (integrable_archimedeanLogDerivSum_mul hF hL_pos hμ t).comp_div hL_pos.ne'
    have hcongr : (fun u : ℝ ↦ (farmerFourier (μ : ℝ) u : ℂ) * Φ (u / L + t)) =
        fun u : ℝ ↦
          (farmerFourier (μ : ℝ) (L * (u / L)) : ℂ) * archimedeanLogDerivSum F (u / L + t) -
          (farmerFourier (μ : ℝ) u : ℂ) *
            (2 * (Real.log F.conductor : ℂ) + ((F.degree * Real.log T : ℝ) : ℂ)) := by
      ext u; dsimp [Φ]
      rw [archimedeanLogDerivSum_def, mul_div_cancel₀ u hL_pos.ne']
      simp_rw [gammaDigammaTerm_def, gammaArg_def]; ring
    rw [hcongr]; exact hsc.sub ((integrable_farmerFourier hμ_real).ofReal.mul_const _)
  have hint_D : Integrable fun u : ℝ ↦ (farmerFourier (μ : ℝ) u : ℂ) * D_term u := by
    refine ((integrable_farmerFourier hμ_real).abs.const_mul C_dig_tot).mono' ?_ ?_
    · refine ((Complex.continuous_ofReal.comp
        (continuous_farmerFourier hμ_real)).mul ?_).aestronglyMeasurable
      refine continuous_sum_fin _ _ fun j _ ↦ continuous_const.mul ?_
      have hz_c : Continuous fun u : ℝ ↦
          gammaArg (F.gammaScale j) (F.gammaShift j) (u / L + t) := by
        rw [funext (gammaArg_def _ _)]; fun_prop
      have hd_c := continuous_digamma_gammaArg (hF.gammaScale_pos j) (hF.gammaShift_re_nonneg j)
        (fun u : ℝ ↦ u / L + t) (continuous_id.div_const L |>.add continuous_const)
      have hlog_c : Continuous fun u : ℝ ↦
          Complex.log (gammaArg (F.gammaScale j) (F.gammaShift j) (u / L + t)) := by
        rw [continuous_iff_continuousAt]; intro u
        refine (differentiableAt_id.clog ?_).continuousAt.comp (hz_c.continuousAt (x := u))
        exact Complex.mem_slitPlane_iff.mpr
          (Or.inl (gammaArg_re_pos (hF.gammaScale_pos j) (hF.gammaShift_re_nonneg j) (u / L + t)))
      exact (hd_c.sub hlog_c).add (Complex.continuous_conj.comp (hd_c.sub hlog_c))
    · filter_upwards with u
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |farmerFourier (μ : ℝ) u| * ‖D_term u‖
          ≤ |farmerFourier (μ : ℝ) u| * (C_dig_tot / (1 + |u / L + t|)) := by
            gcongr; exact hD_norm u
        _ ≤ |farmerFourier (μ : ℝ) u| * C_dig_tot := by
            gcongr; exact div_le_self hC_dig_nn (by linarith [abs_nonneg (u / L + t)])
        _ = C_dig_tot * |farmerFourier (μ : ℝ) u| := by ring
  have hint_ψ_c : Integrable fun u : ℝ ↦
      (farmerFourier (μ : ℝ) u : ℂ) * ((archimedeanLogSumDiff F T L t u : ℝ) : ℂ) := by
    have heq : (fun u : ℝ ↦
        (farmerFourier (μ : ℝ) u : ℂ) * ((archimedeanLogSumDiff F T L t u : ℝ) : ℂ)) =
        fun u : ℝ ↦ (farmerFourier (μ : ℝ) u : ℂ) * Φ (u / L + t) -
          (farmerFourier (μ : ℝ) u : ℂ) * D_term u := by ext u; rw [hΦ_eq u]; ring
    rw [heq]; exact hint_u.sub hint_D
  have hint_ψ : Integrable fun u : ℝ ↦
      farmerFourier (μ : ℝ) u * archimedeanLogSumDiff F T L t u := by
    have hcast : (fun u : ℝ ↦
        (farmerFourier (μ : ℝ) u : ℂ) * ((archimedeanLogSumDiff F T L t u : ℝ) : ℂ)) =
        fun u : ℝ ↦ ((farmerFourier (μ : ℝ) u * archimedeanLogSumDiff F T L t u : ℝ) : ℂ) := by
      ext u; push_cast; ring
    rw [hcast] at hint_ψ_c; simpa using Complex.reCLM.integrable_comp hint_ψ_c
  have hD_int_bound : ‖∫ u : ℝ, (farmerFourier (μ : ℝ) u : ℂ) * D_term u‖ ≤
      9 * C_dig_tot * farmerErrorE (μ : ℝ) T := by
    have hint_dom : Integrable fun u : ℝ ↦
        C_dig_tot * (|farmerFourier (μ : ℝ) u| / (1 + |u / L + t|)) :=
      (integrable_farmerFourier_div_one_add hμ_real L t).const_mul C_dig_tot
    calc ‖∫ u : ℝ, (farmerFourier (μ : ℝ) u : ℂ) * D_term u‖
        ≤ ∫ u : ℝ, ‖(farmerFourier (μ : ℝ) u : ℂ) * D_term u‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ u : ℝ, C_dig_tot * (|farmerFourier (μ : ℝ) u| / (1 + |u / L + t|)) := by
          refine integral_mono hint_D.norm hint_dom fun u ↦ ?_
          dsimp only; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          calc |farmerFourier (μ : ℝ) u| * ‖D_term u‖
              ≤ |farmerFourier (μ : ℝ) u| * (C_dig_tot / (1 + |u / L + t|)) := by
                gcongr; exact hD_norm u
            _ = C_dig_tot * (|farmerFourier (μ : ℝ) u| / (1 + |u / L + t|)) := by ring
      _ = C_dig_tot * ∫ u : ℝ, |farmerFourier (μ : ℝ) u| / (1 + |u / L + t|) :=
          integral_const_mul _ _
      _ ≤ C_dig_tot * (9 * ((μ : ℝ) ^ (-(1 / 4 : ℝ)) + farmerConstC (μ : ℝ) / T)) := by
          gcongr; exact integral_abs_farmerFourier_div_one_add_le hT ht hμ hL hA
      _ ≤ 9 * C_dig_tot * farmerErrorE (μ : ℝ) T := by
          have hmu_le_one : (μ : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
          have hE_ge' : (μ : ℝ) ^ (-(1 / 4 : ℝ)) + farmerConstC (μ : ℝ) / T ≤
              farmerErrorE (μ : ℝ) T := by rw [farmerErrorE_def]; linarith
          nlinarith
  have hlog_int_bound : ‖∫ u : ℝ,
      (farmerFourier (μ : ℝ) u : ℂ) * ((archimedeanLogSumDiff F T L t u : ℝ) : ℂ)‖ ≤
      ((2 * Real.pi * c₂ + 1) * C_small + 16 * C_sq) * farmerErrorE (μ : ℝ) T := by
    have hcast : (fun u : ℝ ↦
        (farmerFourier (μ : ℝ) u : ℂ) * ((archimedeanLogSumDiff F T L t u : ℝ) : ℂ)) =
        fun u : ℝ ↦ ((farmerFourier (μ : ℝ) u * archimedeanLogSumDiff F T L t u : ℝ) : ℂ) := by
      ext u; push_cast; ring
    have hint_c :
        (∫ u : ℝ, ((farmerFourier (μ : ℝ) u * archimedeanLogSumDiff F T L t u : ℝ) : ℂ)) =
        ((∫ u : ℝ, farmerFourier (μ : ℝ) u * archimedeanLogSumDiff F T L t u : ℝ) : ℂ) :=
      integral_ofReal
    rw [hcast, hint_c, Complex.norm_real, Real.norm_eq_abs]
    exact abs_integral_farmerFourier_mul_log_sub_le hF (hnorm_bounds 3 le_rfl).2 hM₁ hM₂
      hlog_t hlog_small hlog_large hT ht hμ hL hker_bounds.2 hint_ψ
  have hint_u_total : ‖∫ u : ℝ, (farmerFourier (μ : ℝ) u : ℂ) * Φ (u / L + t)‖ ≤
      (9 * C_dig_tot + (2 * Real.pi * c₂ + 1) * C_small + 16 * C_sq) * farmerErrorE (μ : ℝ) T := by
    have heq : (∫ u : ℝ, (farmerFourier (μ : ℝ) u : ℂ) * Φ (u / L + t)) =
        (∫ u : ℝ, (farmerFourier (μ : ℝ) u : ℂ) * D_term u) +
          ∫ u : ℝ,
            (farmerFourier (μ : ℝ) u : ℂ) * ((archimedeanLogSumDiff F T L t u : ℝ) : ℂ) := by
      rw [← integral_add hint_D hint_ψ_c]
      exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by
        dsimp only; rw [hΦ_eq u]; ring)
    rw [heq]; exact (norm_add_le _ _).trans (by linarith [add_le_add hD_int_bound hlog_int_bound])
  rw [hsplit_arch, integral_fourier_shift_scale hL_pos]
  have hcond_norm : ‖(farmerKernel (μ : ℝ) 0 : ℂ) * ((2 * Real.log F.conductor / L : ℝ) : ℂ)‖ ≤
      2 * c₂ * |Real.log F.conductor| * farmerErrorE (μ : ℝ) T / L := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs,
      farmerKernel_zero, abs_of_nonneg (farmerKernelNorm_nonneg (by linarith)),
      abs_div, abs_mul, abs_of_pos two_pos, abs_of_pos hL_pos]
    calc farmerKernelNorm (μ : ℝ) * (2 * |Real.log F.conductor| / L)
        ≤ c₂ * (2 * |Real.log F.conductor| / L) := by gcongr; exact hker_bounds.2
      _ ≤ 2 * c₂ * |Real.log F.conductor| * farmerErrorE (μ : ℝ) T / L := by
          have : 0 ≤ 2 * c₂ * |Real.log F.conductor| := by positivity
          calc c₂ * (2 * |Real.log F.conductor| / L)
              = (2 * c₂ * |Real.log F.conductor| * 1) / L := by ring
            _ ≤ (2 * c₂ * |Real.log F.conductor| * farmerErrorE (μ : ℝ) T) / L := by gcongr
  have hrem_norm : ‖(1 / (2 * (Real.pi : ℂ))) *
      (((1 / L : ℝ) : ℂ) * ∫ u : ℝ, (farmerFourier (μ : ℝ) u : ℂ) * Φ (u / L + t))‖ ≤
      (1 / (2 * Real.pi)) * (9 * C_dig_tot + (2 * Real.pi * c₂ + 1) * C_small + 16 * C_sq) *
        farmerErrorE (μ : ℝ) T / L := by
    rw [norm_mul, norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
      Complex.norm_real, Real.norm_eq_abs, abs_div, abs_one, abs_of_pos hL_pos]
    calc 1 / (2 * Real.pi) * (1 / L * ‖∫ u : ℝ, (farmerFourier (μ : ℝ) u : ℂ) * Φ (u / L + t)‖)
        ≤ 1 / (2 * Real.pi) *
            (1 / L * ((9 * C_dig_tot + (2 * Real.pi * c₂ + 1) * C_small + 16 * C_sq) *
              farmerErrorE (μ : ℝ) T)) := by gcongr
      _ = (1 / (2 * Real.pi)) * (9 * C_dig_tot + (2 * Real.pi * c₂ + 1) * C_small + 16 * C_sq) *
            farmerErrorE (μ : ℝ) T / L := by ring
  calc ‖(farmerKernel (μ : ℝ) 0 : ℂ) * ((2 * Real.log F.conductor / L : ℝ) : ℂ) +
        (1 / (2 * (Real.pi : ℂ))) *
          (((1 / L : ℝ) : ℂ) * ∫ u : ℝ, (farmerFourier (μ : ℝ) u : ℂ) * Φ (u / L + t))‖
      ≤ ‖(farmerKernel (μ : ℝ) 0 : ℂ) * ((2 * Real.log F.conductor / L : ℝ) : ℂ)‖ +
          ‖(1 / (2 * (Real.pi : ℂ))) *
            (((1 / L : ℝ) : ℂ) * ∫ u : ℝ, (farmerFourier (μ : ℝ) u : ℂ) * Φ (u / L + t))‖ :=
        norm_add_le _ _
    _ ≤ C_tot * farmerErrorE (μ : ℝ) T / L := by
        have hC_le : 2 * c₂ * |Real.log F.conductor| +
            (1 / (2 * Real.pi)) * (9 * C_dig_tot + (2 * Real.pi * c₂ + 1) * C_small + 16 * C_sq) ≤
            C_tot := by dsimp [C_tot]; linarith
        have hsum_le := add_le_add hcond_norm hrem_norm
        have hmul := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC_le (farmerErrorE_pos hμ_pos hT_pos).le) hL_pos.le
        linarith [show 2 * c₂ * |Real.log F.conductor| * farmerErrorE (μ : ℝ) T / L +
          (1 / (2 * Real.pi)) * (9 * C_dig_tot + (2 * Real.pi * c₂ + 1) * C_small + 16 * C_sq) *
            farmerErrorE (μ : ℝ) T / L =
          (2 * c₂ * |Real.log F.conductor| +
            (1 / (2 * Real.pi)) * (9 * C_dig_tot + (2 * Real.pi * c₂ + 1) * C_small + 16 * C_sq)) *
            farmerErrorE (μ : ℝ) T / L by ring]

/-! ### 2. Integrated Archimedean Difference Estimate (Lemma 3.1) -/

private def gammaPolygammaTerm (F : SelbergLFunction) (j : Fin F.numGamma) (r : ℝ) : ℂ :=
  (F.gammaScale j : ℂ) *
    ((F.gammaScale j : ℂ) * Complex.I *
        Complex.polygamma 1 (gammaArg (F.gammaScale j) (F.gammaShift j) r) +
      starRingEnd ℂ
        ((F.gammaScale j : ℂ) * Complex.I *
          Complex.polygamma 1 (gammaArg (F.gammaScale j) (F.gammaShift j) r)))

private def archimedeanLogDerivSumDeriv (F : SelbergLFunction) (r : ℝ) : ℂ :=
  ∑ j : Fin F.numGamma, gammaPolygammaTerm F j r

private lemma continuous_archimedeanLogDerivSumDeriv_shift {F : SelbergLFunction}
    (hF : F.IsSelbergClass) (s : ℝ) :
    Continuous fun u : ℝ ↦ archimedeanLogDerivSumDeriv F (u + s) := by
  dsimp [archimedeanLogDerivSumDeriv, gammaPolygammaTerm]
  refine continuous_sum_fin _ _ fun j _ ↦ continuous_const.mul ?_
  have hp_c := continuous_polygamma_one_gammaArg (hF.gammaScale_pos j) (hF.gammaShift_re_nonneg j)
    (fun u : ℝ ↦ u + s) (continuous_id.add continuous_const)
  have hw_c : Continuous fun u : ℝ ↦ ((F.gammaScale j : ℂ) * Complex.I) *
      Complex.polygamma 1 (gammaArg (F.gammaScale j) (F.gammaShift j) (u + s)) :=
    continuous_const.mul hp_c
  exact hw_c.add (Complex.continuous_conj.comp hw_c)

private lemma hasDerivAt_archimedeanLogDerivSum {F : SelbergLFunction} (hF : F.IsSelbergClass)
    (r : ℝ) :
    HasDerivAt (archimedeanLogDerivSum F) (archimedeanLogDerivSumDeriv F r) r := by
  have heq : archimedeanLogDerivSum F = fun x : ℝ ↦
      2 * (Real.log F.conductor : ℂ) +
        ∑ j : Fin F.numGamma, (F.gammaScale j : ℂ) *
          (Complex.digamma (gammaArg (F.gammaScale j) (F.gammaShift j) x) +
            starRingEnd ℂ (Complex.digamma (gammaArg (F.gammaScale j) (F.gammaShift j) x))) :=
    funext (archimedeanLogDerivSum_def F)
  rw [heq]
  dsimp [archimedeanLogDerivSumDeriv, gammaPolygammaTerm]
  have hsum : HasDerivAt
      (fun x : ℝ ↦ ∑ j : Fin F.numGamma, (F.gammaScale j : ℂ) *
        (Complex.digamma (gammaArg (F.gammaScale j) (F.gammaShift j) x) +
          starRingEnd ℂ (Complex.digamma (gammaArg (F.gammaScale j) (F.gammaShift j) x))))
      (∑ j : Fin F.numGamma, (F.gammaScale j : ℂ) *
        ((F.gammaScale j : ℂ) * Complex.I *
            Complex.polygamma 1 (gammaArg (F.gammaScale j) (F.gammaShift j) r) +
          starRingEnd ℂ ((F.gammaScale j : ℂ) * Complex.I *
            Complex.polygamma 1 (gammaArg (F.gammaScale j) (F.gammaShift j) r)))) r := by
    refine hasDerivAt_sum_fin Finset.univ
      (fun j x ↦ (F.gammaScale j : ℂ) *
        (Complex.digamma (gammaArg (F.gammaScale j) (F.gammaShift j) x) +
          starRingEnd ℂ (Complex.digamma (gammaArg (F.gammaScale j) (F.gammaShift j) x))))
      (fun j x ↦ (F.gammaScale j : ℂ) *
        ((F.gammaScale j : ℂ) * Complex.I *
            Complex.polygamma 1 (gammaArg (F.gammaScale j) (F.gammaShift j) x) +
          starRingEnd ℂ ((F.gammaScale j : ℂ) * Complex.I *
            Complex.polygamma 1 (gammaArg (F.gammaScale j) (F.gammaShift j) x)))) r fun j _ ↦ ?_
    have hz : HasDerivAt (fun x : ℝ ↦ gammaArg (F.gammaScale j) (F.gammaShift j) x)
        ((F.gammaScale j : ℂ) * Complex.I) r := by
      rw [funext (gammaArg_def _ _)]
      refine ((((Complex.ofRealCLM.hasDerivAt (x := r)).const_mul Complex.I).const_add
        (1 / 2)).const_mul (F.gammaScale j : ℂ) |>.add_const (F.gammaShift j)).congr_deriv ?_
      simp [Complex.ofRealCLM_apply]
    have hdig0 : HasDerivAt (Complex.polygamma 0)
        (Complex.polygamma 1 (gammaArg (F.gammaScale j) (F.gammaShift j) r))
        (gammaArg (F.gammaScale j) (F.gammaShift j) r) := by
      rw [show (1 : ℕ) = 0 + 1 from rfl, Complex.polygamma_succ]
      exact (Complex.differentiableAt_polygamma 0
        (gammaArg_add_natCast_ne_zero (hF.gammaScale_pos j)
          (hF.gammaShift_re_nonneg j) r)).hasDerivAt
    have hdig : HasDerivAt Complex.digamma
        (Complex.polygamma 1 (gammaArg (F.gammaScale j) (F.gammaShift j) r))
        (gammaArg (F.gammaScale j) (F.gammaShift j) r) := by
      rw [show Complex.polygamma 0 = Complex.digamma from funext Complex.polygamma_zero] at hdig0
      exact hdig0
    have hcomp : HasDerivAt
        (fun x : ℝ ↦ Complex.digamma (gammaArg (F.gammaScale j) (F.gammaShift j) x))
        ((F.gammaScale j : ℂ) * Complex.I *
          Complex.polygamma 1 (gammaArg (F.gammaScale j) (F.gammaShift j) r)) r :=
      (hdig.comp r hz).congr_deriv (by ring)
    exact (hcomp.add hcomp.star).const_mul (F.gammaScale j : ℂ)
  exact hsum.const_add (2 * (Real.log F.conductor : ℂ))

private lemma exists_norm_archimedeanLogDerivSumDeriv_le {F : SelbergLFunction}
    (hF : F.IsSelbergClass) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, ‖archimedeanLogDerivSumDeriv F r‖ ≤ C / (1 + |r|) := by
  choose C_tri hC_tri_pos hC_tri using fun j : Fin F.numGamma ↦
    exists_norm_polygamma_one_le (hF.gammaScale_pos j) (hF.gammaShift_re_nonneg j)
  choose c_g hc_g_pos hc_g using fun j : Fin F.numGamma ↦
    exists_norm_gammaArg_ge_one_add (hF.gammaScale_pos j) (hF.gammaShift_re_nonneg j)
  let C : ℝ := (∑ j : Fin F.numGamma, 2 * (F.gammaScale j) ^ 2 * (C_tri j / c_g j)) + 1
  have hC : 0 < C := by
    have : 0 ≤ ∑ j : Fin F.numGamma, 2 * (F.gammaScale j) ^ 2 * (C_tri j / c_g j) :=
      Finset.sum_nonneg fun j _ ↦ by
        have := (hF.gammaScale_pos j).le; have := (hC_tri_pos j).le; have := (hc_g_pos j).le
        positivity
    dsimp [C]; linarith
  refine ⟨C, hC, fun r ↦ ?_⟩
  dsimp [archimedeanLogDerivSumDeriv]
  calc ‖∑ j : Fin F.numGamma, gammaPolygammaTerm F j r‖
      ≤ ∑ j : Fin F.numGamma, ‖gammaPolygammaTerm F j r‖ := norm_sum_le _ _
    _ ≤ (∑ j : Fin F.numGamma, 2 * (F.gammaScale j) ^ 2 * (C_tri j / c_g j)) / (1 + |r|) := by
        rw [Finset.sum_div]; refine Finset.sum_le_sum fun j _ ↦ ?_
        dsimp [gammaPolygammaTerm]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hF.gammaScale_pos j)]
        set w := (F.gammaScale j : ℂ) * Complex.I *
          Complex.polygamma 1 (gammaArg (F.gammaScale j) (F.gammaShift j) r)
        have hw : ‖w‖ ≤ F.gammaScale j * (C_tri j / (c_g j * (1 + |r|))) := by
          dsimp [w]; rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (hF.gammaScale_pos j), Complex.norm_I, mul_one]
          refine mul_le_mul_of_nonneg_left ((hC_tri j r).trans ?_) (hF.gammaScale_pos j).le
          exact div_le_div_of_nonneg_left (hC_tri_pos j).le
            (mul_pos (hc_g_pos j) (by linarith [abs_nonneg r])) (hc_g j r)
        calc F.gammaScale j * ‖w + starRingEnd ℂ w‖
            ≤ F.gammaScale j * (2 * (F.gammaScale j * (C_tri j / (c_g j * (1 + |r|))))) :=
              mul_le_mul_of_nonneg_left ((norm_add_conj_le w).trans (by linarith))
                (hF.gammaScale_pos j).le
          _ = 2 * (F.gammaScale j) ^ 2 * (C_tri j / c_g j) / (1 + |r|) := by
              field_simp [(hc_g_pos j).ne', (by linarith [abs_nonneg r] : 1 + |r| ≠ 0)]
    _ ≤ C / (1 + |r|) := by dsimp [C]; gcongr; linarith

private def archimedeanTermDeriv (F : SelbergLFunction) (t L μ : ℝ) : ℂ :=
  (1 / (2 * (Real.pi : ℂ))) *
    ∫ r : ℝ, (farmerFourier μ (L * (r - t)) : ℂ) * archimedeanLogDerivSumDeriv F r

private lemma hasDerivAt_archimedeanTerm {F : SelbergLFunction} (hF : F.IsSelbergClass)
    {L : ℝ} (hL : 0 < L) {μ : ℕ} (hμ : 3 ≤ μ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ archimedeanTerm F s L (μ : ℝ))
      (archimedeanTermDeriv F t L (μ : ℝ)) t := by
  have hμ_real : (3 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ
  obtain ⟨C_d, hC_d_pos, hC_d⟩ := exists_norm_archimedeanLogDerivSumDeriv_le hF
  have hshift : (fun s : ℝ ↦ archimedeanTerm F s L (μ : ℝ)) =
      fun s : ℝ ↦ (1 / (2 * (Real.pi : ℂ))) *
        ∫ u : ℝ, (farmerFourier (μ : ℝ) (L * u) : ℂ) * archimedeanLogDerivSum F (u + s) := by
    ext s; rw [archimedeanTerm_def]; congr 1
    simpa [sub_add_cancel] using integral_sub_right_eq_self (μ := volume)
      (fun u : ℝ ↦ (farmerFourier (μ : ℝ) (L * u) : ℂ) * archimedeanLogDerivSum F (u + s)) s
  rw [hshift]
  have hparam := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (s := Set.univ)
    (x₀ := t)
    (F := fun s u : ℝ ↦ (farmerFourier (μ : ℝ) (L * u) : ℂ) * archimedeanLogDerivSum F (u + s))
    (F' := fun s u : ℝ ↦
      (farmerFourier (μ : ℝ) (L * u) : ℂ) * archimedeanLogDerivSumDeriv F (u + s))
    (bound := fun u : ℝ ↦ C_d * |farmerFourier (μ : ℝ) (L * u)|)
    univ_mem ?_ ?_ ?_ ?_ ?_ ?_
  · have hshift_d : (∫ u : ℝ,
        (farmerFourier (μ : ℝ) (L * u) : ℂ) * archimedeanLogDerivSumDeriv F (u + t)) =
        ∫ r : ℝ, (farmerFourier (μ : ℝ) (L * (r - t)) : ℂ) * archimedeanLogDerivSumDeriv F r := by
      simpa [sub_add_cancel] using (integral_sub_right_eq_self (μ := volume)
        (fun u : ℝ ↦
          (farmerFourier (μ : ℝ) (L * u) : ℂ) * archimedeanLogDerivSumDeriv F (u + t)) t).symm
    dsimp [archimedeanTermDeriv]; rw [← hshift_d]
    exact hparam.2.const_mul (1 / (2 * (Real.pi : ℂ)))
  · refine Filter.Eventually.of_forall fun s ↦ ?_
    exact ((Complex.continuous_ofReal.comp
      ((continuous_farmerFourier hμ_real).comp (continuous_const.mul continuous_id))).mul
      ((continuous_archimedeanLogDerivSum hF).comp
        (continuous_id.add continuous_const))).aestronglyMeasurable
  · exact integrable_archimedeanLogDerivSum_mul hF hL hμ t
  · exact ((Complex.continuous_ofReal.comp
      ((continuous_farmerFourier hμ_real).comp (continuous_const.mul continuous_id))).mul
      (continuous_archimedeanLogDerivSumDeriv_shift hF t)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun u s _ ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |farmerFourier (μ : ℝ) (L * u)| * ‖archimedeanLogDerivSumDeriv F (u + s)‖
        ≤ |farmerFourier (μ : ℝ) (L * u)| * (C_d / (1 + |u + s|)) := by gcongr; exact hC_d (u + s)
      _ ≤ C_d * |farmerFourier (μ : ℝ) (L * u)| :=
          (mul_le_mul_of_nonneg_left
            (div_le_self hC_d_pos.le (by linarith [abs_nonneg (u + s)]))
            (abs_nonneg _)).trans_eq (by ring)
  · exact ((integrable_farmerFourier hμ_real).comp_mul_left' hL.ne').norm.const_mul C_d
  · refine Filter.Eventually.of_forall fun u s _ ↦ ?_
    have hadd : HasDerivAt (fun x : ℝ ↦ u + x) 1 s := (hasDerivAt_id s).const_add u
    have hd1 : HasDerivAt (fun x : ℝ ↦ archimedeanLogDerivSum F (u + x))
        ((1 : ℝ) • archimedeanLogDerivSumDeriv F (u + s)) s :=
      HasDerivAt.scomp s (hasDerivAt_archimedeanLogDerivSum hF (u + s)) hadd
    exact (hd1.congr_deriv (one_smul ℝ _)).const_mul (farmerFourier (μ : ℝ) (L * u) : ℂ)

private lemma continuous_archimedeanTermDeriv {F : SelbergLFunction} (hF : F.IsSelbergClass)
    {L : ℝ} (hL : 0 < L) {μ : ℕ} (hμ : 3 ≤ μ) :
    Continuous fun t : ℝ ↦ archimedeanTermDeriv F t L (μ : ℝ) := by
  have hμ_real : (3 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ
  obtain ⟨C_d, hC_d_pos, hC_d⟩ := exists_norm_archimedeanLogDerivSumDeriv_le hF
  have hshift : (fun t : ℝ ↦ archimedeanTermDeriv F t L (μ : ℝ)) =
      fun t : ℝ ↦ (1 / (2 * (Real.pi : ℂ))) *
        ∫ u : ℝ, (farmerFourier (μ : ℝ) (L * u) : ℂ) * archimedeanLogDerivSumDeriv F (u + t) := by
    ext t; dsimp [archimedeanTermDeriv]; congr 1
    simpa [sub_add_cancel] using integral_sub_right_eq_self (μ := volume)
      (fun u : ℝ ↦
        (farmerFourier (μ : ℝ) (L * u) : ℂ) * archimedeanLogDerivSumDeriv F (u + t)) t
  rw [hshift]
  refine continuous_const.mul (continuous_of_dominated
    (bound := fun u : ℝ ↦ C_d * |farmerFourier (μ : ℝ) (L * u)|) ?_ ?_ ?_ ?_)
  · intro t
    exact ((Complex.continuous_ofReal.comp
      ((continuous_farmerFourier hμ_real).comp (continuous_const.mul continuous_id))).mul
      (continuous_archimedeanLogDerivSumDeriv_shift hF t)).aestronglyMeasurable
  · intro t; refine Filter.Eventually.of_forall fun u ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |farmerFourier (μ : ℝ) (L * u)| * ‖archimedeanLogDerivSumDeriv F (u + t)‖
        ≤ |farmerFourier (μ : ℝ) (L * u)| * (C_d / (1 + |u + t|)) := by gcongr; exact hC_d _
      _ ≤ C_d * |farmerFourier (μ : ℝ) (L * u)| :=
          (mul_le_mul_of_nonneg_left
            (div_le_self hC_d_pos.le (by linarith [abs_nonneg (u + t)]))
            (abs_nonneg _)).trans_eq (by ring)
  · exact ((integrable_farmerFourier hμ_real).comp_mul_left' hL.ne').norm.const_mul C_d
  · refine Filter.Eventually.of_forall fun u ↦ continuous_const.mul ?_
    have hcomm : (fun t : ℝ ↦ archimedeanLogDerivSumDeriv F (u + t)) =
        fun t : ℝ ↦ archimedeanLogDerivSumDeriv F (t + u) := by ext t; ring_nf
    rw [hcomm]; exact continuous_archimedeanLogDerivSumDeriv_shift hF u

private lemma norm_mul_archimedeanTermDeriv_le {F : SelbergLFunction} (hF : F.IsSelbergClass) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T t L : ℝ} {μ : ℕ},
      4 ≤ T → t ∈ Set.Icc T (2 * T) → 3 ≤ μ → 4 ≤ L →
      (μ : ℝ) ^ (1 / 4 : ℝ) ≤ L * T / 2 →
      L * ‖archimedeanTermDeriv F t L (μ : ℝ)‖ ≤
        C * ((μ : ℝ) ^ (-(1 / 4 : ℝ)) + farmerConstC (μ : ℝ) / T) := by
  obtain ⟨C_d, hC_d_pos, hC_d⟩ := exists_norm_archimedeanLogDerivSumDeriv_le hF
  refine ⟨9 * C_d / (2 * Real.pi), by positivity, fun {T t L μ} hT ht hμ hL hA ↦ ?_⟩
  have hμ_real : (3 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ
  have hL_pos : 0 < L := by linarith
  have hint_dom : Integrable fun u : ℝ ↦ C_d * (|farmerFourier (μ : ℝ) u| / (1 + |u / L + t|)) :=
    (integrable_farmerFourier_div_one_add hμ_real L t).const_mul C_d
  have hint_norm :
      ‖∫ u : ℝ, (farmerFourier (μ : ℝ) u : ℂ) * archimedeanLogDerivSumDeriv F (u / L + t)‖ ≤
        9 * C_d * ((μ : ℝ) ^ (-(1 / 4 : ℝ)) + farmerConstC (μ : ℝ) / T) := by
    calc ‖∫ u : ℝ, (farmerFourier (μ : ℝ) u : ℂ) * archimedeanLogDerivSumDeriv F (u / L + t)‖
        ≤ ∫ u : ℝ, ‖(farmerFourier (μ : ℝ) u : ℂ) * archimedeanLogDerivSumDeriv F (u / L + t)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ u : ℝ, C_d * (|farmerFourier (μ : ℝ) u| / (1 + |u / L + t|)) := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            hint_dom (Filter.Eventually.of_forall fun u ↦ ?_)
          dsimp only; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact (mul_le_mul_of_nonneg_left (hC_d _) (abs_nonneg _)).trans_eq (by ring)
      _ = C_d * ∫ u : ℝ, |farmerFourier (μ : ℝ) u| / (1 + |u / L + t|) := integral_const_mul _ _
      _ ≤ 9 * C_d * ((μ : ℝ) ^ (-(1 / 4 : ℝ)) + farmerConstC (μ : ℝ) / T) :=
          (mul_le_mul_of_nonneg_left
            (integral_abs_farmerFourier_div_one_add_le hT ht hμ hL hA) hC_d_pos.le).trans_eq
            (by ring)
  dsimp [archimedeanTermDeriv]
  rw [integral_fourier_shift_scale hL_pos, norm_mul, norm_mul, norm_div, norm_one, norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
    Complex.norm_real, Real.norm_eq_abs, abs_div, abs_one, abs_of_pos hL_pos]
  calc L * (1 / (2 * Real.pi) *
          (1 / L * ‖∫ u : ℝ, (farmerFourier (μ : ℝ) u : ℂ) *
            archimedeanLogDerivSumDeriv F (u / L + t)‖))
      = (1 / (2 * Real.pi)) * ‖∫ u : ℝ, (farmerFourier (μ : ℝ) u : ℂ) *
          archimedeanLogDerivSumDeriv F (u / L + t)‖ := by field_simp [hL_pos.ne']
    _ ≤ 9 * C_d / (2 * Real.pi) *
          ((μ : ℝ) ^ (-(1 / 4 : ℝ)) + farmerConstC (μ : ℝ) / T) :=
        (mul_le_mul_of_nonneg_left hint_norm (by positivity)).trans_eq (by ring)

/-- Integrated archimedean difference bound (Lemma 3.1):
for $F, G \in \mathcal{S}$ with $d_F = d_G$ and an integer $m \ge 2$, there exists
$C_{F,G} > 0$ such that for all $T \ge 4$, $\mu \in \mathbb{N}_{\ge 3}$, and $L \ge 4$
satisfying $2\mu \le LT$ and $\mu^{1/4} \le LT / 2$,
$\left\| \int_T^{2T} L m^{it} (H_F(t, L, \mu) - H_G(t, L, \mu))\,dt \right\| \le
C_{F,G} \left( T(\mu^{-1/4} + C_\mu / T) + E_\mu(2T) + E_\mu(T) \right)$. -/
theorem norm_intervalIntegral_archimedeanTerm_sub_le
    {F G : SelbergLFunction} (hF : F.IsSelbergClass) (hG : G.IsSelbergClass)
    (hd : F.degree = G.degree) {m : ℕ} (hm : 2 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T L : ℝ} {μ : ℕ},
      4 ≤ T → 3 ≤ μ → 4 ≤ L →
      2 * (μ : ℝ) ≤ L * T → (μ : ℝ) ^ (1 / 4 : ℝ) ≤ L * T / 2 →
      ‖∫ t in T..(2 * T),
          (L : ℂ) * (m : ℂ) ^ (Complex.I * (t : ℂ)) *
            (archimedeanTerm F t L (μ : ℝ) - archimedeanTerm G t L (μ : ℝ))‖ ≤
        C * (T * ((μ : ℝ) ^ (-(1 / 4 : ℝ)) + farmerConstC (μ : ℝ) / T) +
          farmerErrorE (μ : ℝ) (2 * T) + farmerErrorE (μ : ℝ) T) := by
  obtain ⟨C_F, hC_F_pos, hC_F⟩ := norm_archimedeanTerm_sub_le hF
  obtain ⟨C_G, hC_G_pos, hC_G⟩ := norm_archimedeanTerm_sub_le hG
  obtain ⟨C_Fd, hC_Fd_pos, hC_Fd⟩ := norm_mul_archimedeanTermDeriv_le hF
  obtain ⟨C_Gd, hC_Gd_pos, hC_Gd⟩ := norm_mul_archimedeanTermDeriv_le hG
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast hm)
  have hlog2_le : Real.log 2 ≤ Real.log (m : ℝ) := Real.log_le_log two_pos (by exact_mod_cast hm)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C : ℝ := max ((C_F + C_G) / Real.log 2) ((C_Fd + C_Gd) / Real.log 2)
  have hC_pos : 0 < C := lt_max_of_lt_left (div_pos (add_pos hC_F_pos hC_G_pos) hlog2_pos)
  refine ⟨C, hC_pos, fun {T L μ} hT hμ hL hμLT hA ↦ ?_⟩
  have hT_pos : 0 < T := by linarith
  have hL_pos : 0 < L := by linarith
  have hμ_pos : (0 : ℝ) < (μ : ℝ) := by exact_mod_cast (by omega : 0 < μ)
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let w : ℂ := Complex.I * (Real.log (m : ℝ) : ℂ)
  have hw_ne : w ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hlogm_pos.ne')
  have hw_norm : ‖w‖ = Real.log (m : ℝ) := by
    dsimp [w]; rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hlogm_pos]
  have hcpow : (fun s : ℝ ↦ (m : ℂ) ^ (Complex.I * (s : ℂ))) =
      fun s : ℝ ↦ Complex.exp (w * (s : ℂ)) := by
    ext s; rw [Complex.cpow_def_of_ne_zero hm_ne, ← Complex.ofReal_natCast,
      ← Complex.ofReal_log (Nat.cast_nonneg m)]
    dsimp [w]; congr 1; ring
  let u_fn : ℝ → ℂ := fun t ↦
    (L : ℂ) * (archimedeanTerm F t L (μ : ℝ) - archimedeanTerm G t L (μ : ℝ))
  let u'_fn : ℝ → ℂ := fun t ↦
    (L : ℂ) * (archimedeanTermDeriv F t L (μ : ℝ) - archimedeanTermDeriv G t L (μ : ℝ))
  let v_fn : ℝ → ℂ := fun t ↦ (m : ℂ) ^ (Complex.I * (t : ℂ)) / w
  have hu_deriv : ∀ t ∈ Set.uIcc T (2 * T), HasDerivAt u_fn (u'_fn t) t := fun t _ ↦
    ((hasDerivAt_archimedeanTerm hF hL_pos hμ t).sub
      (hasDerivAt_archimedeanTerm hG hL_pos hμ t)).const_mul (L : ℂ)
  have hv_deriv : ∀ t ∈ Set.uIcc T (2 * T),
      HasDerivAt v_fn ((m : ℂ) ^ (Complex.I * (t : ℂ))) t := by
    intro t _
    have hv_fn_eq : v_fn = fun s : ℝ ↦ Complex.exp (w * (s : ℂ)) / w := by
      ext s; dsimp [v_fn]; rw [congr_fun hcpow s]
    rw [hv_fn_eq]
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ ↦ w * (s : ℂ)) w t := by simpa using h1.const_mul w
    have hwt : Complex.exp (w * (t : ℂ)) = (m : ℂ) ^ ((t : ℂ) * Complex.I) := by
      rw [mul_comm (t : ℂ) Complex.I]; exact (congr_fun hcpow t).symm
    refine (((Complex.hasDerivAt_exp (w * (t : ℂ))).comp t h2).div_const w).congr_deriv ?_
    rw [hwt]; field_simp [hw_ne]
  have hu'_cont : Continuous u'_fn := continuous_const.mul
    ((continuous_archimedeanTermDeriv hF hL_pos hμ).sub
      (continuous_archimedeanTermDeriv hG hL_pos hμ))
  have hv'_cont : Continuous fun t : ℝ ↦ (m : ℂ) ^ (Complex.I * (t : ℂ)) := by
    rw [hcpow]; exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hv_deriv
    (hu'_cont.intervalIntegrable T (2 * T)) (hv'_cont.intervalIntegrable T (2 * T))
  have hcongr_lhs : (∫ t in T..(2 * T),
      (L : ℂ) * (m : ℂ) ^ (Complex.I * (t : ℂ)) *
        (archimedeanTerm F t L (μ : ℝ) - archimedeanTerm G t L (μ : ℝ))) =
      ∫ t in T..(2 * T), u_fn t * (m : ℂ) ^ (Complex.I * (t : ℂ)) :=
    intervalIntegral.integral_congr fun t _ ↦ by dsimp [u_fn]; ring
  rw [hcongr_lhs, hibp]
  have hv_norm : ∀ t : ℝ, ‖v_fn t‖ ≤ 1 / Real.log 2 := by
    intro t; dsimp [v_fn]; rw [norm_div, hw_norm]
    have hpow_norm : ‖(m : ℂ) ^ (Complex.I * (t : ℂ))‖ = 1 := by
      rw [Complex.cpow_def_of_ne_zero hm_ne, ← Complex.ofReal_natCast,
        ← Complex.ofReal_log (Nat.cast_nonneg m),
        show ((Real.log (m : ℝ) : ℝ) : ℂ) * (Complex.I * (t : ℂ)) =
          Complex.I * ((Real.log (m : ℝ) * t : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp_I_mul_ofReal]
    rw [hpow_norm]; exact one_div_le_one_div_of_le hlog2_pos hlog2_le
  have hb_pt : ∀ {T' : ℝ}, 4 ≤ T' →
      2 * (μ : ℝ) ≤ L * T' → (μ : ℝ) ^ (1 / 4 : ℝ) ≤ L * T' / 2 →
      ‖u_fn T' * v_fn T'‖ ≤ C * farmerErrorE (μ : ℝ) T' := by
    intro T' hT' hμLT' hA'
    rw [norm_mul]
    have hu_pt : ‖u_fn T'‖ ≤ (C_F + C_G) * farmerErrorE (μ : ℝ) T' := by
      dsimp [u_fn]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL_pos]
      have hdiff_eq : archimedeanTerm F T' L (μ : ℝ) - archimedeanTerm G T' L (μ : ℝ) =
          (archimedeanTerm F T' L (μ : ℝ) -
              (farmerKernel (μ : ℝ) 0 : ℂ) * ((F.degree * Real.log T' / L : ℝ) : ℂ)) -
            (archimedeanTerm G T' L (μ : ℝ) -
              (farmerKernel (μ : ℝ) 0 : ℂ) * ((G.degree * Real.log T' / L : ℝ) : ℂ)) := by
        rw [hd]; ring
      have ht' : T' ∈ Set.Icc T' (2 * T') := ⟨le_rfl, by linarith⟩
      have hnorm_sub : ‖archimedeanTerm F T' L (μ : ℝ) - archimedeanTerm G T' L (μ : ℝ)‖ ≤
          (C_F + C_G) * farmerErrorE (μ : ℝ) T' / L := by
        rw [hdiff_eq]
        exact (norm_sub_le _ _).trans ((add_le_add (hC_F hT' ht' hμ hL hμLT' hA')
          (hC_G hT' ht' hμ hL hμLT' hA')).trans_eq (by ring))
      exact (mul_le_mul_of_nonneg_left hnorm_sub hL_pos.le).trans_eq (by field_simp [hL_pos.ne'])
    have hE_pos := farmerErrorE_pos hμ_pos (by linarith : 0 < T')
    calc ‖u_fn T'‖ * ‖v_fn T'‖
        ≤ ((C_F + C_G) * farmerErrorE (μ : ℝ) T') * (1 / Real.log 2) :=
          mul_le_mul hu_pt (hv_norm _) (norm_nonneg _)
            (mul_nonneg (add_nonneg hC_F_pos.le hC_G_pos.le) hE_pos.le)
      _ = ((C_F + C_G) / Real.log 2) * farmerErrorE (μ : ℝ) T' := by ring
      _ ≤ C * farmerErrorE (μ : ℝ) T' :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hE_pos.le
  have hb_2T : ‖u_fn (2 * T) * v_fn (2 * T)‖ ≤ C * farmerErrorE (μ : ℝ) (2 * T) :=
    hb_pt (by linarith) (by nlinarith) (by nlinarith)
  have hb_T : ‖u_fn T * v_fn T‖ ≤ C * farmerErrorE (μ : ℝ) T := hb_pt hT hμLT hA
  have hint_deriv_bound : ‖∫ t in T..(2 * T), u'_fn t * v_fn t‖ ≤
      C * (T * ((μ : ℝ) ^ (-(1 / 4 : ℝ)) + farmerConstC (μ : ℝ) / T)) := by
    have hpt : ∀ t ∈ Set.uIoc T (2 * T), ‖u'_fn t * v_fn t‖ ≤
        ((C_Fd + C_Gd) / Real.log 2) * ((μ : ℝ) ^ (-(1 / 4 : ℝ)) + farmerConstC (μ : ℝ) / T) := by
      intro t ht; rw [Set.uIoc_of_le (by linarith : T ≤ 2 * T)] at ht
      have ht_icc : t ∈ Set.Icc T (2 * T) := ⟨ht.1.le, ht.2⟩
      rw [norm_mul]
      have hu' : ‖u'_fn t‖ ≤
          (C_Fd + C_Gd) * ((μ : ℝ) ^ (-(1 / 4 : ℝ)) + farmerConstC (μ : ℝ) / T) := by
        dsimp [u'_fn]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL_pos]
        have h1 := hC_Fd hT ht_icc hμ hL hA; have h2 := hC_Gd hT ht_icc hμ hL hA
        calc L * ‖archimedeanTermDeriv F t L (μ : ℝ) - archimedeanTermDeriv G t L (μ : ℝ)‖
            ≤ L * ‖archimedeanTermDeriv F t L (μ : ℝ)‖ +
                L * ‖archimedeanTermDeriv G t L (μ : ℝ)‖ :=
              (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hL_pos.le).trans_eq (by ring)
          _ ≤ (C_Fd + C_Gd) * ((μ : ℝ) ^ (-(1 / 4 : ℝ)) + farmerConstC (μ : ℝ) / T) := by linarith
      have hpos_r : 0 ≤ (μ : ℝ) ^ (-(1 / 4 : ℝ)) + farmerConstC (μ : ℝ) / T := by
        have := (farmerConstC_pos hμ_pos).le; positivity
      exact (mul_le_mul hu' (hv_norm t) (norm_nonneg _)
        (mul_nonneg (by positivity) hpos_r)).trans_eq (by ring)
    have hstep1 := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [show 2 * T - T = T by ring, abs_of_pos hT_pos] at hstep1
    have hnonneg : 0 ≤ T * ((μ : ℝ) ^ (-(1 / 4 : ℝ)) + farmerConstC (μ : ℝ) / T) := by
      have := (farmerConstC_pos hμ_pos).le; positivity
    exact hstep1.trans ((le_of_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hnonneg))
  calc ‖u_fn (2 * T) * v_fn (2 * T) - u_fn T * v_fn T - ∫ t in T..(2 * T), u'_fn t * v_fn t‖
      ≤ (‖u_fn (2 * T) * v_fn (2 * T)‖ + ‖u_fn T * v_fn T‖) +
          ‖∫ t in T..(2 * T), u'_fn t * v_fn t‖ := by
        refine (norm_sub_le _ _).trans ?_; gcongr; exact norm_sub_le _ _
    _ ≤ C * (T * ((μ : ℝ) ^ (-(1 / 4 : ℝ)) + farmerConstC (μ : ℝ) / T) +
          farmerErrorE (μ : ℝ) (2 * T) + farmerErrorE (μ : ℝ) T) := by linarith

end

end Papers.arxiv_2101_02771
