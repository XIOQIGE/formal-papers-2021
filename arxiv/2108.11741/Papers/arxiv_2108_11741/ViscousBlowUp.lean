module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Zhang, Fei Xu, Fengquan Li, "The
   singularities for a periodic transport equation", arXiv:2108.11741,
   https://arxiv.org/abs/2108.11741. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_11741.InviscidBlowUp
public import Papers.arxiv_2108_11741.AsymmetricComparison
public import Papers.arxiv_2108_11741.LocalOddExistence

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fractional-Dissipation Singularity Formation and Instantaneous Nonexistence (`κ > 0, 0 < α ≤ 1`)

This module formalizes Sections 4.2–4.3 (`\eqref{e45}`–`\eqref{e411}`), Theorems 2.3 and 2.4,
and Remark 2.5 (line 199) of Zhang, Xu, and Li for the periodic
nonlocal transport equation with critical (`α = 1`) and supercritical (`0 < α < 1`) fractional
dissipation `u_t - (H u)_x u_x + κ Λ^α u = 0` on `AddCircle (2 * π)`:

1. **Inductive mode & Parseval lower bounds (`\eqref{e46}`, `\eqref{e48}`, `\eqref{e49}`–
   `\eqref{e411}`)**: `modeAmp_lower_bound_kappa_pos_rpow`,
   `modeAmp_lower_bound_kappa_pos_alpha_lt_one`, `modeAmp_lower_bound_kappa_pos_alpha_one`,
   `intervalIntegral_norm_sq_lower_bound_kappa_pos`, and `lower_bound_series_diverges_lt_inv_kappa`.
2. **Instantaneous `H³` nonexistence under `A_n ≥ 2 δ / n^r`**: iterating the `l = 1` Duhamel
   coupling (`modeAmp_iterated_duhamel_lower_bound`) refutes `IsLocalH3Solution` whenever
   `0 ≤ κ < δ` and `0 < α ≤ 1` (`no_isLocalH3Solution_of_kappa_lt_delta`, hence throughout
   `0 < κ < 2 δ / (2 e - 1)` in `no_isLocalH3Solution_kappa_pos_of_lower_bound` and
   `no_isLocalH3Solution_kappa_pos_of_pow_five_lower_bound`) and for every `κ ≥ 0` when `0 < α < 1`
   (`no_isLocalH3Solution_of_alpha_lt_one`, `no_isLocalH3Solution_kappa_pos_of_alpha_lt_one`),
   instantiated on `exampleOddSineData` and `exampleOddSineDataR`.
3. **Non-vacuous viscous (`κ > 0, 0 < α ≤ 1`) local `H³` existence & finite-time `L²` blow-up**:
   on `A • sinOneInitialData` (`φ(x) = 2 A sin x`, `A > 0`), a unique non-trivial
   `IsLocalH3Solution` exists on `[0, 1 / (16 A))` (`exists_isLocalH3Solution_smul_sinOne`,
   `exists_unique_isLocalH3Solution_smul_sinOne`), satisfies
   `n w_n(t) ≥ catalan (n - 1) A^n t^{n - 1} e^{-n κ t}`
   (`catalan_mul_pow_exp_le_modeAmp_smul_sinOne`), and blows up in `L²(-π, π]` at `T ≤ t₀ < 1 / κ`
   whenever `0 < κ < 4 A / e` (`blowup_kappa_pos_smul_sinOne`,
   `blowup_kappa_pos_alpha_one_smul_sinOne`, `blowup_kappa_pos_alpha_lt_one_smul_sinOne`).

## Main declarations

* `Papers.arxiv_2108_11741.modeAmp_lower_bound_kappa_pos_rpow`,
  `Papers.arxiv_2108_11741.modeAmp_lower_bound_kappa_pos_alpha_lt_one`,
  `Papers.arxiv_2108_11741.modeAmp_lower_bound_kappa_pos_alpha_one`,
  `Papers.arxiv_2108_11741.intervalIntegral_norm_sq_lower_bound_kappa_pos`,
  `Papers.arxiv_2108_11741.lower_bound_series_diverges_lt_inv_kappa`.
* `Papers.arxiv_2108_11741.modeAmp_iterated_duhamel_lower_bound`,
  `Papers.arxiv_2108_11741.no_isLocalH3Solution_of_kappa_lt_delta`,
  `Papers.arxiv_2108_11741.no_isLocalH3Solution_kappa_pos_of_lower_bound`,
  `Papers.arxiv_2108_11741.no_isLocalH3Solution_kappa_pos_of_pow_five_lower_bound`,
  `Papers.arxiv_2108_11741.no_isLocalH3Solution_of_alpha_lt_one`,
  `Papers.arxiv_2108_11741.no_isLocalH3Solution_kappa_pos_of_alpha_lt_one`,
  `Papers.arxiv_2108_11741.no_isLocalH3Solution_exampleOddSineData`,
  `Papers.arxiv_2108_11741.no_isLocalH3Solution_exampleOddSineDataR`.
* `Papers.arxiv_2108_11741.exists_isLocalH3Solution_smul_sinOne`,
  `Papers.arxiv_2108_11741.exists_unique_isLocalH3Solution_smul_sinOne`,
  `Papers.arxiv_2108_11741.catalan_mul_pow_exp_le_modeAmp_smul_sinOne`,
  `Papers.arxiv_2108_11741.intervalIntegral_norm_sq_lower_bound_smul_sinOne`,
  `Papers.arxiv_2108_11741.blowup_kappa_pos_smul_sinOne`,
  `Papers.arxiv_2108_11741.blowup_kappa_pos_alpha_one_smul_sinOne`,
  `Papers.arxiv_2108_11741.blowup_kappa_pos_alpha_lt_one_smul_sinOne`.

## Source correspondence

* `main.tex`:
  - Theorem 2.3 (`\label{th23}`, lines 184–189) & Section 4.2 (`\eqref{e45}`–`\eqref{e48}`,
    lines 354–392): `Papers.arxiv_2108_11741.modeAmp_lower_bound_kappa_pos_alpha_one`,
    `Papers.arxiv_2108_11741.intervalIntegral_norm_sq_lower_bound_kappa_pos`,
    `Papers.arxiv_2108_11741.lower_bound_series_diverges_lt_inv_kappa`,
    `Papers.arxiv_2108_11741.no_isLocalH3Solution_kappa_pos_of_pow_five_lower_bound`,
    `Papers.arxiv_2108_11741.blowup_kappa_pos_alpha_one_smul_sinOne`.
  - Theorem 2.4 (`\label{th24}`, lines 191–196) & Section 4.3 (`\eqref{e49}`–`\eqref{e411}`,
    lines 394–429): `Papers.arxiv_2108_11741.modeAmp_lower_bound_kappa_pos_alpha_lt_one`,
    `Papers.arxiv_2108_11741.no_isLocalH3Solution_kappa_pos_of_alpha_lt_one`,
    `Papers.arxiv_2108_11741.blowup_kappa_pos_alpha_lt_one_smul_sinOne`.
  - Remark 2.5 (line 199): `Papers.arxiv_2108_11741.modeAmp_lower_bound_kappa_pos_rpow`,
    `Papers.arxiv_2108_11741.no_isLocalH3Solution_kappa_pos_of_lower_bound`,
    `Papers.arxiv_2108_11741.no_isLocalH3Solution_exampleOddSineData`,
    `Papers.arxiv_2108_11741.no_isLocalH3Solution_exampleOddSineDataR`.

## Formalization Notes

* Under `A_n ≥ 2 δ / n^r` (`r ≥ 5`), iterating the `l = 1` Duhamel coupling refutes
  `IsLocalH3Solution` on any `[0, T)` (`T > 0`) for `0 < κ < 2 δ / (2 e - 1)` (`0 < α ≤ 1`) and
  for all `κ > 0` when `0 < α < 1` (`no_isLocalH3Solution_kappa_pos_of_lower_bound`,
  `no_isLocalH3Solution_kappa_pos_of_alpha_lt_one`), whereas `A • sinOneInitialData` admits a
  unique local `H³` solution on `[0, 1 / (16 A))` blowing up at `T ≤ t₀ < 1 / κ` when
  `0 < κ < 4 A / e` (`blowup_kappa_pos_smul_sinOne`).
* In Theorems 2.3 and 2.4, strict positivity of `(1 / 2 + δ / κ) e^{-1} - 1` (and
  `(4 A / κ) e^{-1} - 1`) yields `L²` blow-up strictly before `T₂ = 1 / κ`, and Parseval's identity
  in `\eqref{e48}` carries factor `4 π` rather than `8 π`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Topology Real
open TauCeti TauCeti.CircleSobolev
open scoped TauCeti.CircleSobolev

namespace Papers.arxiv_2108_11741

open scoped Papers.arxiv_2108_11741

private lemma continuousOn_finset_sum {S : Finset ℕ} {f : ℕ → ℝ → ℝ} {t : ℝ}
    (hf : ∀ l ∈ S, ContinuousOn (f l) (Set.Icc 0 t)) :
    ContinuousOn (fun s ↦ ∑ l ∈ S, f l s) (Set.Icc 0 t) := by
  induction S using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a S ha ihS =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a S)).add
      (ihS fun l hl ↦ hf l (Finset.mem_insert_of_mem hl))

private lemma integral_pow_nat_eq (t : ℝ) (k : ℕ) :
    ∫ s in (0 : ℝ)..t, s ^ k = t ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
  let F : ℝ → ℝ := fun r ↦ r ^ (k + 1) / ((k + 1 : ℕ) : ℝ)
  have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) t, HasDerivAt F (r ^ k) r := by
    intro r _
    have hpow := ((hasDerivAt_id r).pow (k + 1)).div_const ((k + 1 : ℕ) : ℝ)
    simp only [id_eq, Nat.add_sub_cancel] at hpow
    exact hpow.congr_deriv (by field_simp [hk1.ne'])
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 t)
  have hF0 : F 0 = 0 := by simp [F]
  rw [hftc, hF0, sub_zero]

/-- Inductive mode lower bound for general decay exponents `r ≥ 5` and `κ ≥ 0, 0 < α ≤ 1`:
`n w_n(t) ≥ (δ / n^{r - 1}) (1/2 + δ t)^{n - 1} e^{-n κ t}` for all `n ≥ 1` and `t ∈ [0, T)`. -/
theorem modeAmp_lower_bound_kappa_pos_rpow {κ α δ r : ℝ} (hκ : 0 ≤ κ) (hδ : 0 < δ) (hr : 5 ≤ r)
    {hα : 0 < α} {hα1 : α ≤ 1}
    {A : ℕ → ℝ} {φ : CircleSobolev 3 ℂ} {T : ℝ} {u : ℝ → CircleSobolev 3 ℂ}
    (hu : IsLocalH3Solution κ α hα hα1 φ T u)
    (hφ : IsOddSineData A φ) (hA : ∀ n : ℕ, 1 ≤ n → 2 * δ / ((n : ℝ) ^ r) ≤ A n) :
    ∀ n : ℕ, 1 ≤ n → ∀ t ∈ Set.Ico 0 T,
      (δ / ((n : ℝ) ^ (r - 1))) * (1 / 2 + δ * t) ^ (n - 1) * Real.exp (-(n : ℝ) * κ * t) ≤
        (n : ℝ) * modeAmp u n t := by
  have hr1 : 0 ≤ r - 1 := by linarith
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn t ht
    have hduh := modeAmp_duhamel hu hφ hn ht
    rcases eq_or_lt_of_le hn with rfl | hn2
    · have hA1 := hA 1 le_rfl
      simp only [Nat.cast_one, Real.one_rpow, div_one, Nat.sub_self, pow_zero, mul_one,
        one_mul, neg_one_mul, Finset.Ico_self, Finset.sum_empty, mul_zero,
        intervalIntegral.integral_zero, add_zero] at hduh hA1 ⊢
      have h1 : δ * Real.exp (-κ * t) ≤ (A 1 / 2) * Real.exp (-κ * t) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      linarith
    · have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have hnr1_pos : (0 : ℝ) < ((n : ℝ) ^ (r - 1)) := Real.rpow_pos_of_pos hn0 (r - 1)
      have hn_rpow_le : (n : ℝ) ^ α ≤ (n : ℝ) := by
        calc (n : ℝ) ^ α ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 hα1
          _ = (n : ℝ) := Real.rpow_one _
      have hexp_init : Real.exp (-(n : ℝ) * κ * t) ≤ Real.exp (-((n : ℝ) ^ α) * κ * t) := by
        refine Real.exp_le_exp.2 ?_
        have hmul := mul_le_mul_of_nonneg_right hn_rpow_le (mul_nonneg hκ ht.1)
        linarith
      have hinit_ge : δ / ((n : ℝ) ^ (r - 1)) * Real.exp (-(n : ℝ) * κ * t) ≤
          (n : ℝ) * (A n / 2) * Real.exp (-((n : ℝ) ^ α) * κ * t) := by
        have h1 : (n : ℝ) * (2 * δ / ((n : ℝ) ^ r)) ≤ (n : ℝ) * A n :=
          mul_le_mul_of_nonneg_left (hA n hn) hn0.le
        have hsplit : (n : ℝ) ^ r = ((n : ℝ) ^ (r - 1)) * (n : ℝ) := by
          conv_lhs => rw [show r = (r - 1) + 1 by ring, Real.rpow_add_one hn0.ne']
        have heq : (n : ℝ) * (2 * δ / ((n : ℝ) ^ r)) = 2 * (δ / ((n : ℝ) ^ (r - 1))) := by
          rw [hsplit]; field_simp [hn0.ne', hnr1_pos.ne']
        have h2 : δ / ((n : ℝ) ^ (r - 1)) ≤ (n : ℝ) * (A n / 2) := by linarith
        exact mul_le_mul h2 hexp_init (Real.exp_pos _).le ((div_nonneg hδ.le hnr1_pos.le).trans h2)
      have hsub : Set.Icc (0 : ℝ) t ⊆ Set.Ico 0 T := fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
      have hpt : ∀ s ∈ Set.Icc (0 : ℝ) t,
          δ ^ 2 * (∑ l ∈ Finset.Ico 1 n,
            (1 / ((l : ℝ) ^ (r - 1))) * (1 / (((n - l : ℕ) : ℝ) ^ (r - 1)))) *
            Real.exp ((((n : ℝ) ^ α) - (n : ℝ)) * κ * s) * (1 / 2 + δ * s) ^ (n - 2) ≤
          Real.exp (((n : ℝ) ^ α) * κ * s) *
            ∑ l ∈ Finset.Ico 1 n,
              (l : ℝ) * modeAmp u l s * ((n - l : ℕ) : ℝ) * modeAmp u (n - l) s := by
        intro s hs
        have hsT : s ∈ Set.Ico 0 T := hsub hs
        have hbase_s : 0 ≤ 1 / 2 + δ * s := by nlinarith [hs.1]
        have hsum_ge :
            δ ^ 2 * (∑ l ∈ Finset.Ico 1 n,
              (1 / ((l : ℝ) ^ (r - 1))) * (1 / (((n - l : ℕ) : ℝ) ^ (r - 1)))) *
              (1 / 2 + δ * s) ^ (n - 2) * Real.exp (-(n : ℝ) * κ * s) ≤
            ∑ l ∈ Finset.Ico 1 n,
              (l : ℝ) * modeAmp u l s * ((n - l : ℕ) : ℝ) * modeAmp u (n - l) s := by
          calc δ ^ 2 * (∑ l ∈ Finset.Ico 1 n,
                (1 / ((l : ℝ) ^ (r - 1))) * (1 / (((n - l : ℕ) : ℝ) ^ (r - 1)))) *
                (1 / 2 + δ * s) ^ (n - 2) * Real.exp (-(n : ℝ) * κ * s)
              = ∑ l ∈ Finset.Ico 1 n,
                  ((δ / ((l : ℝ) ^ (r - 1))) * (1 / 2 + δ * s) ^ (l - 1) *
                    Real.exp (-(l : ℝ) * κ * s)) *
                  ((δ / (((n - l : ℕ) : ℝ) ^ (r - 1))) * (1 / 2 + δ * s) ^ (n - l - 1) *
                    Real.exp (-(((n - l : ℕ) : ℝ)) * κ * s)) := by
                rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
                refine Finset.sum_congr rfl fun l hl ↦ ?_
                have hl_ge : 1 ≤ l := (Finset.mem_Ico.1 hl).1
                have hl_lt : l < n := (Finset.mem_Ico.1 hl).2
                have hpows : (1 / 2 + δ * s) ^ (n - 2) =
                    (1 / 2 + δ * s) ^ (l - 1) * (1 / 2 + δ * s) ^ (n - l - 1) := by
                  rw [← pow_add]; congr 1; omega
                have hexp2 : Real.exp (-(l : ℝ) * κ * s) *
                    Real.exp (-(((n - l : ℕ) : ℝ)) * κ * s) = Real.exp (-(n : ℝ) * κ * s) := by
                  rw [← Real.exp_add, Nat.cast_sub hl_lt.le]; congr 1; ring
                rw [hpows, ← hexp2]
                ring
            _ ≤ ∑ l ∈ Finset.Ico 1 n,
                  (l : ℝ) * modeAmp u l s * ((n - l : ℕ) : ℝ) * modeAmp u (n - l) s := by
                refine Finset.sum_le_sum fun l hl ↦ ?_
                have hl_ge : 1 ≤ l := (Finset.mem_Ico.1 hl).1
                have hl_lt : l < n := (Finset.mem_Ico.1 hl).2
                have h1 := ih l hl_lt hl_ge s hsT
                have h2 := ih (n - l) (by omega) (by omega) s hsT
                have hprod := mul_le_mul h1 h2 (by positivity)
                  ((by positivity : 0 ≤ (δ / ((l : ℝ) ^ (r - 1))) * (1 / 2 + δ * s) ^ (l - 1) *
                    Real.exp (-(l : ℝ) * κ * s)).trans h1)
                linarith
        have hmul := mul_le_mul_of_nonneg_left hsum_ge (Real.exp_pos (((n : ℝ) ^ α) * κ * s)).le
        have hcancel : Real.exp (((n : ℝ) ^ α) * κ * s) * Real.exp (-(n : ℝ) * κ * s) =
            Real.exp ((((n : ℝ) ^ α) - (n : ℝ)) * κ * s) := by
          rw [← Real.exp_add]; congr 1; ring
        calc δ ^ 2 * (∑ l ∈ Finset.Ico 1 n,
              (1 / ((l : ℝ) ^ (r - 1))) * (1 / (((n - l : ℕ) : ℝ) ^ (r - 1)))) *
              Real.exp ((((n : ℝ) ^ α) - (n : ℝ)) * κ * s) * (1 / 2 + δ * s) ^ (n - 2)
            = Real.exp (((n : ℝ) ^ α) * κ * s) *
                (δ ^ 2 * (∑ l ∈ Finset.Ico 1 n,
                  (1 / ((l : ℝ) ^ (r - 1))) * (1 / (((n - l : ℕ) : ℝ) ^ (r - 1)))) *
                  (1 / 2 + δ * s) ^ (n - 2) * Real.exp (-(n : ℝ) * κ * s)) := by
              rw [← hcancel]; ring
          _ ≤ _ := hmul
      have hrhs_cont : ContinuousOn (fun s ↦ Real.exp (((n : ℝ) ^ α) * κ * s) *
          ∑ l ∈ Finset.Ico 1 n,
            (l : ℝ) * modeAmp u l s * ((n - l : ℕ) : ℝ) * modeAmp u (n - l) s) (Set.Icc 0 t) := by
        refine ContinuousOn.mul (by fun_prop) (continuousOn_finset_sum fun l _ ↦ ?_)
        exact ((continuousOn_const.mul ((continuousOn_modeAmp hu l).mono hsub)).mul
          continuousOn_const).mul ((continuousOn_modeAmp hu (n - l)).mono hsub)
      have hrhs_cont_uIcc : ContinuousOn (fun s ↦ Real.exp (((n : ℝ) ^ α) * κ * s) *
          ∑ l ∈ Finset.Ico 1 n,
            (l : ℝ) * modeAmp u l s * ((n - l : ℕ) : ℝ) * modeAmp u (n - l) s)
          (Set.uIcc 0 t) := by rwa [Set.uIcc_of_le ht.1]
      have hint_ge_raw := intervalIntegral.integral_mono_on ht.1
        (Continuous.intervalIntegrable (by fun_prop) 0 t)
        (hrhs_cont_uIcc.intervalIntegrable (μ := MeasureTheory.volume)) hpt
      have hint_ge : (δ ^ 2 * (∑ l ∈ Finset.Ico 1 n,
          (1 / ((l : ℝ) ^ (r - 1))) * (1 / (((n - l : ℕ) : ℝ) ^ (r - 1))))) *
          ∫ s in (0 : ℝ)..t,
            Real.exp ((((n : ℝ) ^ α) - (n : ℝ)) * κ * s) * (1 / 2 + δ * s) ^ (n - 2) ≤
          ∫ s in (0 : ℝ)..t, Real.exp (((n : ℝ) ^ α) * κ * s) *
            ∑ l ∈ Finset.Ico 1 n,
              (l : ℝ) * modeAmp u l s * ((n - l : ℕ) : ℝ) * modeAmp u (n - l) s := by
        rw [← intervalIntegral.integral_const_mul]
        exact (le_of_eq (intervalIntegral.integral_congr fun _ _ ↦ by ring)).trans hint_ge_raw
      have hmono_int : ∫ s in (0 : ℝ)..t, (1 / 2 + δ * s) ^ (n - 2) ≤
          Real.exp (((n : ℝ) - ((n : ℝ) ^ α)) * κ * t) *
            ∫ s in (0 : ℝ)..t,
              Real.exp ((((n : ℝ) ^ α) - (n : ℝ)) * κ * s) * (1 / 2 + δ * s) ^ (n - 2) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on ht.1
          (Continuous.intervalIntegrable (by fun_prop) 0 t)
          (Continuous.intervalIntegrable (by fun_prop) 0 t) fun s hs ↦ ?_
        have hbase_s : 0 ≤ (1 / 2 + δ * s) ^ (n - 2) := pow_nonneg (by nlinarith [hs.1]) _
        have hexp1 : 1 ≤ Real.exp (((n : ℝ) - ((n : ℝ) ^ α)) * κ * t) *
            Real.exp ((((n : ℝ) ^ α) - (n : ℝ)) * κ * s) := by
          rw [← Real.exp_add]
          have heq : ((n : ℝ) - ((n : ℝ) ^ α)) * κ * t + (((n : ℝ) ^ α) - (n : ℝ)) * κ * s =
              ((n : ℝ) - ((n : ℝ) ^ α)) * κ * (t - s) := by ring
          rw [heq]
          exact Real.one_le_exp
            (mul_nonneg (mul_nonneg (sub_nonneg.2 hn_rpow_le) hκ) (sub_nonneg.2 hs.2))
        nlinarith
      have hconv := nat_mul_sum_inv_rpow_ge hr1 hn2
      have hint_nonneg : 0 ≤ ∫ s in (0 : ℝ)..t, (1 / 2 + δ * s) ^ (n - 2) :=
        intervalIntegral.integral_nonneg ht.1 fun s hs ↦ pow_nonneg (by nlinarith [hs.1]) _
      have hint_exp_nonneg : 0 ≤ ∫ s in (0 : ℝ)..t,
          Real.exp ((((n : ℝ) ^ α) - (n : ℝ)) * κ * s) * (1 / 2 + δ * s) ^ (n - 2) :=
        intervalIntegral.integral_nonneg ht.1 fun s hs ↦
          mul_nonneg (Real.exp_pos _).le (pow_nonneg (by nlinarith [hs.1]) _)
      have hcalc := one_add_integral_pow_ge (δ := δ) (t := t) hn2
      have hexp_bridge : Real.exp (-(n : ℝ) * κ * t) *
          Real.exp (((n : ℝ) - ((n : ℝ) ^ α)) * κ * t) = Real.exp (-((n : ℝ) ^ α) * κ * t) := by
        rw [← Real.exp_add]; congr 1; ring
      calc (δ / ((n : ℝ) ^ (r - 1))) * (1 / 2 + δ * t) ^ (n - 1) * Real.exp (-(n : ℝ) * κ * t)
          ≤ ((δ / ((n : ℝ) ^ (r - 1))) * (1 + δ * ((n - 1 : ℕ) : ℝ) *
              ∫ s in (0 : ℝ)..t, (1 / 2 + δ * s) ^ (n - 2))) * Real.exp (-(n : ℝ) * κ * t) := by
            gcongr
        _ = (δ / ((n : ℝ) ^ (r - 1))) * Real.exp (-(n : ℝ) * κ * t) +
              Real.exp (-(n : ℝ) * κ * t) * δ ^ 2 * (((n - 1 : ℕ) : ℝ) / ((n : ℝ) ^ (r - 1))) *
                ∫ s in (0 : ℝ)..t, (1 / 2 + δ * s) ^ (n - 2) := by ring
        _ ≤ (n : ℝ) * (A n / 2) * Real.exp (-((n : ℝ) ^ α) * κ * t) +
              Real.exp (-(n : ℝ) * κ * t) * δ ^ 2 * (((n - 1 : ℕ) : ℝ) / ((n : ℝ) ^ (r - 1))) *
                (Real.exp (((n : ℝ) - ((n : ℝ) ^ α)) * κ * t) *
                  ∫ s in (0 : ℝ)..t,
                    Real.exp ((((n : ℝ) ^ α) - (n : ℝ)) * κ * s) *
                      (1 / 2 + δ * s) ^ (n - 2)) := by gcongr
        _ = (n : ℝ) * (A n / 2) * Real.exp (-((n : ℝ) ^ α) * κ * t) +
              Real.exp (-((n : ℝ) ^ α) * κ * t) * δ ^ 2 *
                (((n - 1 : ℕ) : ℝ) / ((n : ℝ) ^ (r - 1))) *
                ∫ s in (0 : ℝ)..t,
                  Real.exp ((((n : ℝ) ^ α) - (n : ℝ)) * κ * s) * (1 / 2 + δ * s) ^ (n - 2) := by
            rw [← hexp_bridge]; ring
        _ ≤ (n : ℝ) * (A n / 2) * Real.exp (-((n : ℝ) ^ α) * κ * t) +
              Real.exp (-((n : ℝ) ^ α) * κ * t) * δ ^ 2 *
                ((n : ℝ) * ∑ l ∈ Finset.Ico 1 n,
                  (1 / ((l : ℝ) ^ (r - 1))) * (1 / (((n - l : ℕ) : ℝ) ^ (r - 1)))) *
                ∫ s in (0 : ℝ)..t,
                  Real.exp ((((n : ℝ) ^ α) - (n : ℝ)) * κ * s) * (1 / 2 + δ * s) ^ (n - 2) := by
            gcongr
        _ = (n : ℝ) * (A n / 2) * Real.exp (-((n : ℝ) ^ α) * κ * t) +
              (n : ℝ) * Real.exp (-((n : ℝ) ^ α) * κ * t) *
                (δ ^ 2 * (∑ l ∈ Finset.Ico 1 n,
                  (1 / ((l : ℝ) ^ (r - 1))) * (1 / (((n - l : ℕ) : ℝ) ^ (r - 1)))) *
                  ∫ s in (0 : ℝ)..t,
                    Real.exp ((((n : ℝ) ^ α) - (n : ℝ)) * κ * s) *
                      (1 / 2 + δ * s) ^ (n - 2)) := by ring
        _ ≤ (n : ℝ) * (A n / 2) * Real.exp (-((n : ℝ) ^ α) * κ * t) +
              (n : ℝ) * Real.exp (-((n : ℝ) ^ α) * κ * t) *
                ∫ s in (0 : ℝ)..t, Real.exp (((n : ℝ) ^ α) * κ * s) *
                  ∑ l ∈ Finset.Ico 1 n,
                    (l : ℝ) * modeAmp u l s * ((n - l : ℕ) : ℝ) * modeAmp u (n - l) s := by
            gcongr
        _ = (n : ℝ) * modeAmp u n t := by rw [hduh]; ring

/-- Inductive mode lower bound for `κ ≥ 0, 0 < α ≤ 1` under `A_n ≥ 2 δ / n^5`:
`n w_n(t) ≥ (δ / n^4) (1/2 + δ t)^{n - 1} e^{-n κ t}` for all `n ≥ 1` and `t ∈ [0, T)`. -/
theorem modeAmp_lower_bound_kappa_pos_alpha_lt_one {κ α δ : ℝ} (hκ : 0 ≤ κ) (hδ : 0 < δ)
    {hα : 0 < α} {hα1 : α ≤ 1}
    {A : ℕ → ℝ} {φ : CircleSobolev 3 ℂ} {T : ℝ} {u : ℝ → CircleSobolev 3 ℂ}
    (hu : IsLocalH3Solution κ α hα hα1 φ T u)
    (hφ : IsOddSineData A φ) (hA : ∀ n : ℕ, 1 ≤ n → 2 * δ / ((n : ℝ) ^ 5) ≤ A n) :
    ∀ n : ℕ, 1 ≤ n → ∀ t ∈ Set.Ico 0 T,
      (δ / ((n : ℝ) ^ 4)) * (1 / 2 + δ * t) ^ (n - 1) * Real.exp (-(n : ℝ) * κ * t) ≤
        (n : ℝ) * modeAmp u n t := by
  have h := modeAmp_lower_bound_kappa_pos_rpow (r := (5 : ℝ)) hκ hδ (by norm_num) hu hφ
    (fun n hn ↦ by
      have hA' := hA n hn
      rwa [show (5 : ℝ) = ((5 : ℕ) : ℝ) from rfl, Real.rpow_natCast])
  intro n hn t ht
  have h1 := h n hn t ht
  have hr_eq : (5 : ℝ) - 1 = ((4 : ℕ) : ℝ) := by norm_num
  rwa [hr_eq, Real.rpow_natCast] at h1

/-- Inductive mode lower bound for `κ > 0, α = 1` under `A_n ≥ 2 δ / n^5`:
`n w_n(t) ≥ (δ / n^4) (1/2 + δ t)^{n - 1} e^{-n κ t}` for all `n ≥ 1` and `t ∈ [0, T)`. -/
theorem modeAmp_lower_bound_kappa_pos_alpha_one {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ)
    {A : ℕ → ℝ} {φ : CircleSobolev 3 ℂ} {T : ℝ} {u : ℝ → CircleSobolev 3 ℂ}
    (hu : IsLocalH3Solution κ 1 zero_lt_one le_rfl φ T u)
    (hφ : IsOddSineData A φ) (hA : ∀ n : ℕ, 1 ≤ n → 2 * δ / ((n : ℝ) ^ 5) ≤ A n) :
    ∀ n : ℕ, 1 ≤ n → ∀ t ∈ Set.Ico 0 T,
      (δ / ((n : ℝ) ^ 4)) * (1 / 2 + δ * t) ^ (n - 1) * Real.exp (-(n : ℝ) * κ * t) ≤
        (n : ℝ) * modeAmp u n t :=
  modeAmp_lower_bound_kappa_pos_alpha_lt_one hκ.le hδ hu hφ hA

/-- Unnormalized `L²(-π, π]` Parseval lower bound for `κ ≥ 0, 0 < α ≤ 1` under
`A_n ≥ 2 δ / n^5`. -/
theorem intervalIntegral_norm_sq_lower_bound_kappa_pos {κ α δ : ℝ} (hκ : 0 ≤ κ) (hδ : 0 < δ)
    {hα : 0 < α} {hα1 : α ≤ 1}
    {A : ℕ → ℝ} {φ : CircleSobolev 3 ℂ} {T : ℝ} {u : ℝ → CircleSobolev 3 ℂ}
    (hu : IsLocalH3Solution κ α hα hα1 φ T u)
    (hφ : IsOddSineData A φ) (hA : ∀ n : ℕ, 1 ≤ n → 2 * δ / ((n : ℝ) ^ 5) ≤ A n)
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) (N : ℕ) :
    4 * Real.pi * δ ^ 2 * Real.exp (-2 * κ * t) *
        ∑ m ∈ Finset.range N,
          ((((1 / 2 + δ * t) * Real.exp (-κ * t)) ^ 2) ^ m) / (((m + 1 : ℕ) : ℝ) ^ 10) ≤
      ∫ x in -Real.pi..Real.pi,
        ‖toContinuousMap (2 * Real.pi) (by norm_num : (1 / 2 : ℝ) < 3) (u t) x‖ ^ 2 := by
  have hu_real := isRealProfile_of_isLocalH3Solution hu hφ
  have hu_odd := isOddProfile_of_isLocalH3Solution hu hφ
  rw [intervalIntegral_norm_sq_toContinuousMap_two_pi_of_isReal_of_isOdd
    (by norm_num : (1 / 2 : ℝ) < 3) (hu_real t ht) (hu_odd t ht)]
  have hsumm := summable_modeAmp_sq_of_isReal_of_isOdd (hu_real t ht) (hu_odd t ht)
  have hpartial := hsumm.sum_le_tsum (Finset.range N) fun _ _ ↦ sq_nonneg _
  have hterm : ∀ m : ℕ,
      δ ^ 2 * Real.exp (-2 * κ * t) *
          ((((1 / 2 + δ * t) * Real.exp (-κ * t)) ^ 2) ^ m) / (((m + 1 : ℕ) : ℝ) ^ 10) ≤
        ((Complex.I * (u t).coeff (m + 1)).re) ^ 2 := by
    intro m
    let n : ℕ := m + 1
    have hn : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le m)
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hlb := modeAmp_lower_bound_kappa_pos_alpha_lt_one hκ hδ hu hφ hA n hn t ht
    have hbase : 0 ≤ 1 / 2 + δ * t := by nlinarith [ht.1]
    have hsq : ((δ / ((n : ℝ) ^ 4)) * (1 / 2 + δ * t) ^ m *
          Real.exp (-(n : ℝ) * κ * t)) ^ 2 ≤ ((n : ℝ) * modeAmp u n t) ^ 2 := by
      simpa [n] using (show ((δ / ((n : ℝ) ^ 4)) * (1 / 2 + δ * t) ^ (n - 1) *
        Real.exp (-(n : ℝ) * κ * t)) ^ 2 ≤ ((n : ℝ) * modeAmp u n t) ^ 2 by gcongr)
    have hdiv : (((δ / ((n : ℝ) ^ 4)) * (1 / 2 + δ * t) ^ m *
          Real.exp (-(n : ℝ) * κ * t)) ^ 2) / ((n : ℝ) ^ 2) ≤ modeAmp u n t ^ 2 := by
      rw [div_le_iff₀ (pow_pos hn0 2)]
      linarith [show ((n : ℝ) * modeAmp u n t) ^ 2 = modeAmp u n t ^ 2 * ((n : ℝ) ^ 2) by ring]
    have hexp_sq : Real.exp (-(n : ℝ) * κ * t) ^ 2 =
        Real.exp (-2 * κ * t) * ((Real.exp (-κ * t)) ^ 2) ^ m := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; dsimp [n]; push_cast; ring
    have heq : (((δ / ((n : ℝ) ^ 4)) * (1 / 2 + δ * t) ^ m *
          Real.exp (-(n : ℝ) * κ * t)) ^ 2) / ((n : ℝ) ^ 2) =
        δ ^ 2 * Real.exp (-2 * κ * t) *
          ((((1 / 2 + δ * t) * Real.exp (-κ * t)) ^ 2) ^ m) / ((n : ℝ) ^ 10) := by
      rw [mul_pow, mul_pow, div_pow, hexp_sq, mul_pow, pow_right_comm _ m 2, mul_pow]
      field_simp [hn0.ne']
    rwa [heq] at hdiv
  calc 4 * Real.pi * δ ^ 2 * Real.exp (-2 * κ * t) *
        ∑ m ∈ Finset.range N,
          ((((1 / 2 + δ * t) * Real.exp (-κ * t)) ^ 2) ^ m) / (((m + 1 : ℕ) : ℝ) ^ 10)
      = 4 * Real.pi * ∑ m ∈ Finset.range N,
          δ ^ 2 * Real.exp (-2 * κ * t) *
            ((((1 / 2 + δ * t) * Real.exp (-κ * t)) ^ 2) ^ m) / (((m + 1 : ℕ) : ℝ) ^ 10) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ 4 * Real.pi * ∑ m ∈ Finset.range N, ((Complex.I * (u t).coeff (m + 1)).re) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ hterm m) (by positivity)
    _ ≤ 4 * Real.pi * ∑' m : ℕ, ((Complex.I * (u t).coeff (m + 1)).re) ^ 2 :=
        mul_le_mul_of_nonneg_left hpartial (by positivity)

/-- Pre-`1 / κ` divergence of the `L²(-π, π]` lower-bound series when `0 < δ` and
`0 < κ < 2 * δ / (2 * Real.exp 1 - 1)`: there exists `t₀ ∈ (0, 1 / κ)` at which the partial sums
`4 π δ^2 e^{-2 κ t₀} ∑_{m < N} (((1 / 2 + δ t₀) e^{-κ t₀})^2)^m / (m + 1)^{10}` are unbounded. -/
theorem lower_bound_series_diverges_lt_inv_kappa {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ)
    (hκ_lt : κ < 2 * δ / (2 * Real.exp 1 - 1)) :
    ∃ t₀ ∈ Set.Ioo (0 : ℝ) (1 / κ), ∀ B : ℝ, ∃ N : ℕ,
      B < 4 * Real.pi * δ ^ 2 * Real.exp (-2 * κ * t₀) *
        ∑ m ∈ Finset.range N,
          ((((1 / 2 + δ * t₀) * Real.exp (-κ * t₀)) ^ 2) ^ m) / (((m + 1 : ℕ) : ℝ) ^ 10) := by
  obtain ⟨_, t₀, ht₀_mem, ht₀_gt⟩ := exists_growth_factor_gt_one_lt_inv_kappa hκ hκ_lt
  refine ⟨t₀, ht₀_mem, fun B ↦ ?_⟩
  have hr : 1 < ((1 / 2 + δ * t₀) * Real.exp (-κ * t₀)) ^ 2 := by nlinarith
  have hc : 0 < 4 * Real.pi * δ ^ 2 * Real.exp (-2 * κ * t₀) := by positivity
  obtain ⟨N, hN⟩ := exists_sum_rpow_div_pow_ten_gt hr
    (B / (4 * Real.pi * δ ^ 2 * Real.exp (-2 * κ * t₀)))
  exact ⟨N, by rwa [div_lt_iff₀ hc, mul_comm] at hN⟩

/-! ### Instantaneous `H³` Nonexistence under Algebraic Mode Decay `A_n ≥ 2 δ / n^r` -/

private lemma modeAmp_nonneg_of_init_nonneg {κ α : ℝ} {hα : 0 < α} {hα1 : α ≤ 1}
    {A : ℕ → ℝ} {φ : CircleSobolev 3 ℂ} {T : ℝ} {u : ℝ → CircleSobolev 3 ℂ}
    (hu : IsLocalH3Solution κ α hα hα1 φ T u) (hφ : IsOddSineData A φ)
    (hA0 : ∀ n : ℕ, 1 ≤ n → 0 ≤ A n) :
    ∀ n : ℕ, 1 ≤ n → ∀ t ∈ Set.Ico 0 T, 0 ≤ modeAmp u n t := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn t ht
    rw [modeAmp_duhamel hu hφ hn ht]
    have hinit : 0 ≤ (A n / 2) * Real.exp (-((n : ℝ) ^ α) * κ * t) :=
      mul_nonneg (div_nonneg (hA0 n hn) (by norm_num)) (Real.exp_pos _).le
    have hint : 0 ≤ ∫ s in (0 : ℝ)..t,
        Real.exp (((n : ℝ) ^ α) * κ * s) *
          ∑ l ∈ Finset.Ico 1 n,
            (l : ℝ) * modeAmp u l s * ((n - l : ℕ) : ℝ) * modeAmp u (n - l) s := by
      refine intervalIntegral.integral_nonneg ht.1 fun s hs ↦
        mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun l hl ↦ ?_)
      have hl_ge : 1 ≤ l := (Finset.mem_Ico.1 hl).1
      have hl_lt : l < n := (Finset.mem_Ico.1 hl).2
      have hsT : s ∈ Set.Ico 0 T := ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
      have h1 := ih l hl_lt hl_ge s hsT
      have h2 := ih (n - l) (by omega) (by omega) s hsT
      positivity
    exact add_nonneg hinit (mul_nonneg (Real.exp_pos _).le hint)

/-- Iterated `l = 1` Duhamel lower bound for `κ ≥ 0, 0 < α ≤ 1`: under `IsOddSineData A φ` and
`A_n ≥ 2 δ / n^r` (`δ > 0`), every local-in-time `H³` solution satisfies
`w_{m + k}(t) ≥ (δ / m^r) * ((δ e^{-κ t} m t)^k / k!) * e^{-(m + k)^α κ t}`
for all `k : ℕ`, `m ≥ 1`, and `t ∈ [0, T)`. -/
theorem modeAmp_iterated_duhamel_lower_bound {κ α δ r : ℝ} (hκ : 0 ≤ κ) (hδ : 0 < δ)
    {hα : 0 < α} {hα1 : α ≤ 1}
    {A : ℕ → ℝ} {φ : CircleSobolev 3 ℂ} {T : ℝ} {u : ℝ → CircleSobolev 3 ℂ}
    (hu : IsLocalH3Solution κ α hα hα1 φ T u)
    (hφ : IsOddSineData A φ) (hA : ∀ n : ℕ, 1 ≤ n → 2 * δ / ((n : ℝ) ^ r) ≤ A n)
    (k : ℕ) {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    (δ / ((m : ℝ) ^ r)) *
        (((δ * Real.exp (-κ * t) * (m : ℝ) * t) ^ k) / ((Nat.factorial k : ℕ) : ℝ)) *
        Real.exp (-(((m + k : ℕ) : ℝ) ^ α) * κ * t) ≤
      modeAmp u (m + k) t := by
  have hA0 : ∀ n : ℕ, 1 ≤ n → 0 ≤ A n := fun n hn ↦
    (div_nonneg (by positivity)
      (Real.rpow_pos_of_pos (by exact_mod_cast hn : (0 : ℝ) < (n : ℝ)) r).le).trans (hA n hn)
  have hw_nonneg := modeAmp_nonneg_of_init_nonneg hu hφ hA0
  have hw1_ge : ∀ s ∈ Set.Ico 0 T, δ * Real.exp (-κ * s) ≤ modeAmp u 1 s := by
    intro s hs
    have hduh1 := modeAmp_duhamel hu hφ le_rfl hs
    have hA1 := hA 1 le_rfl
    simp only [Nat.cast_one, Real.one_rpow, div_one, neg_one_mul, one_mul, Finset.Ico_self,
      Finset.sum_empty, mul_zero, intervalIntegral.integral_zero, add_zero] at hduh1 hA1
    rw [hduh1]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hmr_pos : (0 : ℝ) < ((m : ℝ) ^ r) := Real.rpow_pos_of_pos hm0 r
  induction k generalizing t with
  | zero =>
    simp only [Nat.add_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
    rw [modeAmp_duhamel hu hφ hm ht]
    have hdiv : δ / ((m : ℝ) ^ r) ≤ A m / 2 := by
      have := hA m hm
      linarith [show 2 * (δ / ((m : ℝ) ^ r)) = 2 * δ / ((m : ℝ) ^ r) by ring]
    have hint_nonneg : 0 ≤ ∫ s in (0 : ℝ)..t,
        Real.exp (((m : ℝ) ^ α) * κ * s) *
          ∑ l ∈ Finset.Ico 1 m,
            (l : ℝ) * modeAmp u l s * ((m - l : ℕ) : ℝ) * modeAmp u (m - l) s := by
      refine intervalIntegral.integral_nonneg ht.1 fun s hs ↦
        mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun l hl ↦ ?_)
      have hl_ge : 1 ≤ l := (Finset.mem_Ico.1 hl).1
      have hl_lt : l < m := (Finset.mem_Ico.1 hl).2
      have hsT : s ∈ Set.Ico 0 T := ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
      have h1 := hw_nonneg l hl_ge s hsT
      have h2 := hw_nonneg (m - l) (by omega) s hsT
      positivity
    exact (mul_le_mul_of_nonneg_right hdiv (Real.exp_pos _).le).trans
      (le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le hint_nonneg))
  | succ k ih =>
    let n : ℕ := m + k
    rw [show m + (k + 1) = n + 1 by omega]
    have hduh := modeAmp_duhamel hu hφ (by omega : 1 ≤ n + 1) ht
    have hinit_nonneg :
        0 ≤ (A (n + 1) / 2) * Real.exp (-(((n + 1 : ℕ) : ℝ) ^ α) * κ * t) :=
      mul_nonneg (div_nonneg (hA0 (n + 1) (by omega)) (by norm_num)) (Real.exp_pos _).le
    have hsub : Set.Icc (0 : ℝ) t ⊆ Set.Ico 0 T := fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
    let Ck : ℝ := (δ / ((m : ℝ) ^ r)) *
      (((δ * Real.exp (-κ * t) * (m : ℝ)) ^ (k + 1)) / ((Nat.factorial k : ℕ) : ℝ))
    have hpt : ∀ s ∈ Set.Icc (0 : ℝ) t,
        Ck * s ^ k ≤
          Real.exp ((((n + 1 : ℕ) : ℝ) ^ α) * κ * s) *
            ∑ l ∈ Finset.Ico 1 (n + 1),
              (l : ℝ) * modeAmp u l s * ((n + 1 - l : ℕ) : ℝ) * modeAmp u (n + 1 - l) s := by
      intro s hs
      have hsT : s ∈ Set.Ico 0 T := hsub hs
      have hsingle := Finset.single_le_sum
        (f := fun l : ℕ ↦
          (l : ℝ) * modeAmp u l s * ((n + 1 - l : ℕ) : ℝ) * modeAmp u (n + 1 - l) s)
        (fun l hl ↦ by
          have hl_ge : 1 ≤ l := (Finset.mem_Ico.1 hl).1
          have hl_lt : l < n + 1 := (Finset.mem_Ico.1 hl).2
          have h1 := hw_nonneg l hl_ge s hsT
          have h2 := hw_nonneg (n + 1 - l) (by omega) s hsT
          positivity)
        (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
      rw [Nat.add_sub_cancel n 1, Nat.cast_one, one_mul] at hsingle
      have hexp_st : Real.exp (-κ * t) ≤ Real.exp (-κ * s) :=
        Real.exp_le_exp.2 (by nlinarith [hs.2])
      have hw1_t : δ * Real.exp (-κ * t) ≤ modeAmp u 1 s :=
        (mul_le_mul_of_nonneg_left hexp_st hδ.le).trans (hw1_ge s hsT)
      have hih_s := ih hsT
      change _ ≤ modeAmp u n s at hih_s
      have hbase_le : δ * Real.exp (-κ * t) * (m : ℝ) * s ≤
          δ * Real.exp (-κ * s) * (m : ℝ) * s :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_st hδ.le) hm0.le) hs.1
      have hbase_nonneg : 0 ≤ δ * Real.exp (-κ * t) * (m : ℝ) * s :=
        mul_nonneg (by positivity) hs.1
      have hwn_ge : (δ / ((m : ℝ) ^ r)) *
          (((δ * Real.exp (-κ * t) * (m : ℝ) * s) ^ k) / ((Nat.factorial k : ℕ) : ℝ)) *
          Real.exp (-((n : ℝ) ^ α) * κ * s) ≤ modeAmp u n s := by
        refine le_trans ?_ hih_s
        have hpow_le := pow_le_pow_left₀ hbase_nonneg hbase_le k
        gcongr
      have hm_le_n : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : m ≤ n)
      have hrpow_le : ((n : ℝ) ^ α) ≤ (((n + 1 : ℕ) : ℝ) ^ α) :=
        Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast Nat.le_succ n) hα.le
      have hexp_ge_one : 1 ≤ Real.exp ((((n + 1 : ℕ) : ℝ) ^ α) * κ * s) *
          Real.exp (-((n : ℝ) ^ α) * κ * s) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp
          (by nlinarith [mul_le_mul_of_nonneg_right hrpow_le (mul_nonneg hκ hs.1)])
      have h12 : (δ * Real.exp (-κ * t)) * (m : ℝ) ≤ modeAmp u 1 s * (n : ℝ) :=
        mul_le_mul hw1_t hm_le_n hm0.le ((by positivity : 0 ≤ δ * Real.exp (-κ * t)).trans hw1_t)
      have hCk_eq : Ck * s ^ k =
          (((δ * Real.exp (-κ * t)) * (m : ℝ)) *
            ((δ / ((m : ℝ) ^ r)) *
              (((δ * Real.exp (-κ * t) * (m : ℝ) * s) ^ k) /
                ((Nat.factorial k : ℕ) : ℝ)))) * 1 := by
        dsimp [Ck]; rw [mul_pow (δ * Real.exp (-κ * t) * (m : ℝ)) s k, pow_succ]; ring
      rw [hCk_eq]
      calc (((δ * Real.exp (-κ * t)) * (m : ℝ)) *
              ((δ / ((m : ℝ) ^ r)) *
                (((δ * Real.exp (-κ * t) * (m : ℝ) * s) ^ k) / ((Nat.factorial k : ℕ) : ℝ)))) * 1
          ≤ (((δ * Real.exp (-κ * t)) * (m : ℝ)) *
              ((δ / ((m : ℝ) ^ r)) *
                (((δ * Real.exp (-κ * t) * (m : ℝ) * s) ^ k) / ((Nat.factorial k : ℕ) : ℝ)))) *
            (Real.exp ((((n + 1 : ℕ) : ℝ) ^ α) * κ * s) *
              Real.exp (-((n : ℝ) ^ α) * κ * s)) := by
            refine mul_le_mul_of_nonneg_left hexp_ge_one ?_
            exact mul_nonneg (by positivity) (mul_nonneg (div_nonneg hδ.le hmr_pos.le)
              (div_nonneg (pow_nonneg hbase_nonneg k) (Nat.cast_nonneg _)))
        _ = Real.exp ((((n + 1 : ℕ) : ℝ) ^ α) * κ * s) *
              (((δ * Real.exp (-κ * t)) * (m : ℝ)) *
                ((δ / ((m : ℝ) ^ r)) *
                  (((δ * Real.exp (-κ * t) * (m : ℝ) * s) ^ k) / ((Nat.factorial k : ℕ) : ℝ)) *
                  Real.exp (-((n : ℝ) ^ α) * κ * s))) := by ring
        _ ≤ Real.exp ((((n + 1 : ℕ) : ℝ) ^ α) * κ * s) *
              ((modeAmp u 1 s * (n : ℝ)) * modeAmp u n s) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul h12 hwn_ge ?_ ?_) (Real.exp_pos _).le
            · exact mul_nonneg (mul_nonneg (div_nonneg hδ.le hmr_pos.le)
                (div_nonneg (pow_nonneg hbase_nonneg k) (Nat.cast_nonneg _))) (Real.exp_pos _).le
            · exact (by positivity : 0 ≤ (δ * Real.exp (-κ * t)) * (m : ℝ)).trans h12
        _ = Real.exp ((((n + 1 : ℕ) : ℝ) ^ α) * κ * s) *
              (modeAmp u 1 s * (n : ℝ) * modeAmp u n s) := by ring
        _ ≤ Real.exp ((((n + 1 : ℕ) : ℝ) ^ α) * κ * s) *
              ∑ l ∈ Finset.Ico 1 (n + 1),
                (l : ℝ) * modeAmp u l s * ((n + 1 - l : ℕ) : ℝ) * modeAmp u (n + 1 - l) s :=
            mul_le_mul_of_nonneg_left hsingle (Real.exp_pos _).le
    have hrhs_cont : ContinuousOn (fun s ↦ Real.exp ((((n + 1 : ℕ) : ℝ) ^ α) * κ * s) *
        ∑ l ∈ Finset.Ico 1 (n + 1),
          (l : ℝ) * modeAmp u l s * ((n + 1 - l : ℕ) : ℝ) * modeAmp u (n + 1 - l) s)
        (Set.Icc 0 t) := by
      refine ContinuousOn.mul (by fun_prop) (continuousOn_finset_sum fun l _ ↦ ?_)
      exact ((continuousOn_const.mul ((continuousOn_modeAmp hu l).mono hsub)).mul
        continuousOn_const).mul ((continuousOn_modeAmp hu (n + 1 - l)).mono hsub)
    have hrhs_cont_uIcc : ContinuousOn (fun s ↦ Real.exp ((((n + 1 : ℕ) : ℝ) ^ α) * κ * s) *
        ∑ l ∈ Finset.Ico 1 (n + 1),
          (l : ℝ) * modeAmp u l s * ((n + 1 - l : ℕ) : ℝ) * modeAmp u (n + 1 - l) s)
        (Set.uIcc 0 t) := by rwa [Set.uIcc_of_le ht.1]
    have hint_ge := intervalIntegral.integral_mono_on ht.1
      (Continuous.intervalIntegrable (by fun_prop) 0 t)
      (hrhs_cont_uIcc.intervalIntegrable (μ := MeasureTheory.volume)) hpt
    rw [intervalIntegral.integral_const_mul, integral_pow_nat_eq t k] at hint_ge
    have hmul_exp := mul_le_mul_of_nonneg_left hint_ge
      (Real.exp_pos (-(((n + 1 : ℕ) : ℝ) ^ α) * κ * t)).le
    have hcoeff_id :
        Real.exp (-(((n + 1 : ℕ) : ℝ) ^ α) * κ * t) *
            (Ck * (t ^ (k + 1) / ((k + 1 : ℕ) : ℝ))) =
          (δ / ((m : ℝ) ^ r)) *
            (((δ * Real.exp (-κ * t) * (m : ℝ) * t) ^ (k + 1)) /
              ((Nat.factorial (k + 1) : ℕ) : ℝ)) *
            Real.exp (-(((n + 1 : ℕ) : ℝ) ^ α) * κ * t) := by
      dsimp [Ck]
      rw [Nat.factorial_succ, mul_pow (δ * Real.exp (-κ * t) * (m : ℝ)) t (k + 1)]
      have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hkf_ne : ((Nat.factorial k : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
      push_cast
      field_simp [hk1_ne, hkf_ne]
    rw [hduh, ← hcoeff_id]
    linarith

private lemma factorial_mul_exp_le :
    ∀ k : ℕ, 1 ≤ k →
      ((Nat.factorial k : ℕ) : ℝ) * Real.exp (((k - 1 : ℕ) : ℝ)) ≤ (k : ℝ) ^ (k + 1) := by
  intro k hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  clear hk
  induction j with
  | zero => simp
  | succ j ih =>
    have hj2_pos : (0 : ℝ) < ((j + 2 : ℕ) : ℝ) := by positivity
    have hstep_base : ((j + 1 : ℕ) : ℝ) / ((j + 2 : ℕ) : ℝ) ≤
        Real.exp (-1 / ((j + 2 : ℕ) : ℝ)) := by
      have heq : ((j + 1 : ℕ) : ℝ) / ((j + 2 : ℕ) : ℝ) =
          -1 / ((j + 2 : ℕ) : ℝ) + 1 := by push_cast; field_simp [hj2_pos.ne']; ring
      rw [heq]
      exact Real.add_one_le_exp _
    have hpow_le : (((j + 1 : ℕ) : ℝ) / ((j + 2 : ℕ) : ℝ)) ^ (j + 2) ≤ Real.exp (-1) := by
      calc (((j + 1 : ℕ) : ℝ) / ((j + 2 : ℕ) : ℝ)) ^ (j + 2)
          ≤ (Real.exp (-1 / ((j + 2 : ℕ) : ℝ))) ^ (j + 2) :=
            pow_le_pow_left₀ (by positivity) hstep_base (j + 2)
        _ = Real.exp (((j + 2 : ℕ) : ℝ) * (-1 / ((j + 2 : ℕ) : ℝ))) :=
            (Real.exp_nat_mul _ (j + 2)).symm
        _ = Real.exp (-1) := by congr 1; field_simp [hj2_pos.ne']
    have hpow_mul : (((j + 1 : ℕ) : ℝ) ^ (j + 2)) * Real.exp 1 ≤
        ((j + 2 : ℕ) : ℝ) ^ (j + 2) := by
      rw [div_pow, div_le_iff₀ (pow_pos hj2_pos (j + 2))] at hpow_le
      have hmul := mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos 1).le
      have hexp_cancel : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; norm_num
      calc (((j + 1 : ℕ) : ℝ) ^ (j + 2)) * Real.exp 1
          ≤ (Real.exp (-1) * (((j + 2 : ℕ) : ℝ) ^ (j + 2))) * Real.exp 1 := hmul
        _ = (Real.exp (-1) * Real.exp 1) * (((j + 2 : ℕ) : ℝ) ^ (j + 2)) := by ring
        _ = ((j + 2 : ℕ) : ℝ) ^ (j + 2) := by rw [hexp_cancel, one_mul]
    simp only [Nat.add_sub_cancel] at ih ⊢
    have hfact : ((Nat.factorial (j + 2) : ℕ) : ℝ) =
        ((j + 2 : ℕ) : ℝ) * ((Nat.factorial (j + 1) : ℕ) : ℝ) := by
      rw [show j + 2 = (j + 1) + 1 from rfl, Nat.factorial_succ]; push_cast; rfl
    have hexp_succ : Real.exp (((j + 1 : ℕ) : ℝ)) = Real.exp (j : ℝ) * Real.exp 1 := by
      rw [← Real.exp_add]; push_cast; rfl
    calc ((Nat.factorial (j + 2) : ℕ) : ℝ) * Real.exp (((j + 1 : ℕ) : ℝ))
        = ((j + 2 : ℕ) : ℝ) * (((Nat.factorial (j + 1) : ℕ) : ℝ) * Real.exp (j : ℝ)) *
            Real.exp 1 := by rw [hfact, hexp_succ]; ring
      _ ≤ ((j + 2 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) ^ (j + 2)) * Real.exp 1 := by gcongr
      _ = ((j + 2 : ℕ) : ℝ) * ((((j + 1 : ℕ) : ℝ) ^ (j + 2)) * Real.exp 1) := by ring
      _ ≤ ((j + 2 : ℕ) : ℝ) * (((j + 2 : ℕ) : ℝ) ^ (j + 2)) := by gcongr
      _ = ((j + 2 : ℕ) : ℝ) ^ (j + 2 + 1) := (pow_succ' _ _).symm

private lemma pow_div_factorial_le_exp {x : ℝ} (hx : 0 ≤ x) :
    ∀ n : ℕ, x ^ n / ((Nat.factorial n : ℕ) : ℝ) ≤ Real.exp x := by
  intro n
  induction n generalizing x with
  | zero => simp [Real.one_le_exp hx]
  | succ n ih =>
    have hpt : ∀ s ∈ Set.Icc (0 : ℝ) x,
        s ^ n / ((Nat.factorial n : ℕ) : ℝ) ≤ Real.exp s := fun s hs ↦ ih hs.1
    have hint := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hx
      (Continuous.intervalIntegrable (by fun_prop) 0 x)
      (Continuous.intervalIntegrable (by fun_prop) 0 x) hpt
    rw [intervalIntegral.integral_div, integral_pow_nat_eq x n] at hint
    have hexp_int : ∫ s in (0 : ℝ)..x, Real.exp s = Real.exp x - 1 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Real.exp) (f' := Real.exp)
        (fun s _ ↦ Real.hasDerivAt_exp s) (Continuous.intervalIntegrable (by fun_prop) 0 x),
        Real.exp_zero]
    rw [hexp_int] at hint
    have hdiv_eq : (x ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) / ((Nat.factorial n : ℕ) : ℝ) =
        x ^ (n + 1) / ((Nat.factorial (n + 1) : ℕ) : ℝ) := by
      rw [div_div, Nat.factorial_succ]; push_cast; ring
    rw [hdiv_eq] at hint
    linarith

private lemma false_of_exp_div_pow_le_modeAmp {κ α C₀ η t T : ℝ} {hα : 0 < α} {hα1 : α ≤ 1}
    {A : ℕ → ℝ} {φ : CircleSobolev 3 ℂ} {u : ℝ → CircleSobolev 3 ℂ}
    (hu : IsLocalH3Solution κ α hα hα1 φ T u) (hφ : IsOddSineData A φ)
    (ht : t ∈ Set.Ico 0 T) (hC₀ : 0 < C₀) (hη : 0 < η)
    (R K₀ : ℕ) (idx : ℕ → ℕ)
    (hidx_pos : ∀ k : ℕ, K₀ ≤ k → 1 ≤ idx k)
    (hlb : ∀ k : ℕ, K₀ ≤ k →
      C₀ * (Real.exp (η * (k : ℝ)) / ((k : ℝ) ^ R)) ≤ modeAmp u (idx k) t) :
    False := by
  have hu_real := isRealProfile_of_isLocalH3Solution hu hφ
  have hu_odd := isOddProfile_of_isLocalH3Solution hu hφ
  have hsumm := summable_modeAmp_sq_of_isReal_of_isOdd (hu_real t ht) (hu_odd t ht)
  let S : ℝ := ∑' j : ℕ, ((Complex.I * (u t).coeff (j + 1)).re) ^ 2
  let c : ℝ := C₀ * (η ^ (R + 1) / ((Nat.factorial (R + 1) : ℕ) : ℝ))
  have hc : 0 < c :=
    mul_pos hC₀ (div_pos (pow_pos hη (R + 1)) (Nat.cast_pos.2 (Nat.factorial_pos (R + 1))))
  obtain ⟨K₁, hK₁⟩ := exists_nat_gt (Real.sqrt (max S 0) / c + 1)
  let k : ℕ := max (max 1 K₀) K₁
  have hk1 : 1 ≤ k := (le_max_left 1 K₀).trans (le_max_left _ K₁)
  have hkK₀ : K₀ ≤ k := (le_max_right 1 K₀).trans (le_max_left _ K₁)
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hlin_le : c * (k : ℝ) ≤ modeAmp u (idx k) t := by
    have hexp_ge := pow_div_factorial_le_exp (mul_nonneg hη.le hk0.le) (R + 1)
    have hdiv_ge : (η ^ (R + 1) / ((Nat.factorial (R + 1) : ℕ) : ℝ)) * (k : ℝ) ≤
        Real.exp (η * (k : ℝ)) / ((k : ℝ) ^ R) := by
      rw [le_div_iff₀ (pow_pos hk0 R)]
      calc (η ^ (R + 1) / ((Nat.factorial (R + 1) : ℕ) : ℝ)) * (k : ℝ) * ((k : ℝ) ^ R)
          = (η * (k : ℝ)) ^ (R + 1) / ((Nat.factorial (R + 1) : ℕ) : ℝ) := by
            rw [mul_pow, pow_succ]; ring
        _ ≤ Real.exp (η * (k : ℝ)) := hexp_ge
    calc c * (k : ℝ)
        = C₀ * ((η ^ (R + 1) / ((Nat.factorial (R + 1) : ℕ) : ℝ)) * (k : ℝ)) := by
          dsimp [c]; ring
      _ ≤ C₀ * (Real.exp (η * (k : ℝ)) / ((k : ℝ) ^ R)) :=
          mul_le_mul_of_nonneg_left hdiv_ge hC₀.le
      _ ≤ modeAmp u (idx k) t := hlb k hkK₀
  have hck_gt : Real.sqrt (max S 0) < c * (k : ℝ) := by
    have hK₁k : (K₁ : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right (max 1 K₀) K₁
    have h1 : Real.sqrt (max S 0) / c < (k : ℝ) := by linarith
    rwa [div_lt_iff₀ hc, mul_comm] at h1
  have hsq_gt : S < (modeAmp u (idx k) t) ^ 2 := by
    have hsq1 : max S 0 < (c * (k : ℝ)) ^ 2 := by
      calc max S 0 = Real.sqrt (max S 0) ^ 2 := (Real.sq_sqrt (le_max_right S 0)).symm
        _ < (c * (k : ℝ)) ^ 2 := by gcongr
    have hsq2 : (c * (k : ℝ)) ^ 2 ≤ (modeAmp u (idx k) t) ^ 2 := by gcongr
    exact lt_of_le_of_lt (le_max_left S 0) (lt_of_lt_of_le hsq1 hsq2)
  have hidx1 : 1 ≤ idx k := hidx_pos k hkK₀
  have hterm_le : ((Complex.I * (u t).coeff (((idx k - 1) + 1 : ℕ) : ℤ)).re) ^ 2 ≤ S :=
    hsumm.le_tsum (idx k - 1) fun _ _ ↦ sq_nonneg _
  rw [show (idx k - 1) + 1 = idx k by omega] at hterm_le
  change (modeAmp u (idx k) t) ^ 2 ≤ S at hterm_le
  linarith

/-- Shared ceiling-index evaluation of `modeAmp_iterated_duhamel_lower_bound` at
`m = max 1 ⌈k / B⌉` where `B = δ e^{-κ t} t`. -/
private lemma modeAmp_ceil_step_lower_bound {κ α δ r t T : ℝ} (hκ : 0 ≤ κ) (hδ : 0 < δ)
    {hα : 0 < α} {hα1 : α ≤ 1}
    {A : ℕ → ℝ} {φ : CircleSobolev 3 ℂ} {u : ℝ → CircleSobolev 3 ℂ}
    (hu : IsLocalH3Solution κ α hα hα1 φ T u)
    (hφ : IsOddSineData A φ) (hA : ∀ n : ℕ, 1 ≤ n → 2 * δ / ((n : ℝ) ^ r) ≤ A n)
    (ht_pos : 0 < t) (ht_mem : t ∈ Set.Ico 0 T) {k : ℕ} (hk : 1 ≤ k) :
    let B : ℝ := δ * Real.exp (-κ * t) * t
    let R : ℕ := Nat.ceil (max r 0)
    let m : ℕ := max 1 (Nat.ceil ((k : ℝ) / B))
    (m : ℝ) ≤ (k : ℝ) / B + 1 ∧
      (δ * Real.exp (-1) / ((1 / B + 1) ^ R)) * (Real.exp (k : ℝ) / ((k : ℝ) ^ (R + 1))) *
          Real.exp (-(((m + k : ℕ) : ℝ) ^ α) * κ * t) ≤
        modeAmp u (m + k) t := by
  intro B R m
  have hB : 0 < B := by dsimp [B]; positivity
  have hr_le_R : r ≤ (R : ℝ) := (le_max_left r 0).trans (Nat.le_ceil _)
  have hm1 : 1 ≤ m := le_max_left 1 _
  have hm_real_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hBm_ge : (k : ℝ) ≤ B * (m : ℝ) := by
    have hceil : (k : ℝ) / B ≤ (Nat.ceil ((k : ℝ) / B) : ℝ) := Nat.le_ceil _
    have hmax : (Nat.ceil ((k : ℝ) / B) : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right 1 _
    have hdiv : (k : ℝ) / B ≤ (m : ℝ) := hceil.trans hmax
    rwa [div_le_iff₀ hB, mul_comm] at hdiv
  have hm_le_lin : (m : ℝ) ≤ (k : ℝ) / B + 1 := by
    have hcast : (m : ℝ) = max (1 : ℝ) (Nat.ceil ((k : ℝ) / B) : ℝ) := by
      dsimp [m]; exact_mod_cast (rfl : max 1 (Nat.ceil ((k : ℝ) / B)) = _)
    rw [hcast]
    refine max_le ?_ (Nat.ceil_lt_add_one (div_nonneg hk0.le hB.le)).le
    linarith [div_nonneg hk0.le hB.le]
  refine ⟨hm_le_lin, ?_⟩
  have hm_le_mul : (m : ℝ) ≤ (1 / B + 1) * (k : ℝ) := by
    calc (m : ℝ) ≤ (k : ℝ) / B + 1 := hm_le_lin
      _ ≤ (k : ℝ) / B + (k : ℝ) := by linarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk]
      _ = (1 / B + 1) * (k : ℝ) := by ring
  have hmr_le : (m : ℝ) ^ r ≤ ((1 / B + 1) ^ R) * ((k : ℝ) ^ R) := by
    calc (m : ℝ) ^ r ≤ (m : ℝ) ^ (R : ℝ) := Real.rpow_le_rpow_of_exponent_le hm_real_ge hr_le_R
      _ = (m : ℝ) ^ R := Real.rpow_natCast _ R
      _ ≤ ((1 / B + 1) * (k : ℝ)) ^ R := pow_le_pow_left₀ (by positivity) hm_le_mul R
      _ = ((1 / B + 1) ^ R) * ((k : ℝ) ^ R) := mul_pow _ _ R
  have hfact_lb : Real.exp (-1) * Real.exp (k : ℝ) / (k : ℝ) ≤
      ((B * (m : ℝ)) ^ k) / ((Nat.factorial k : ℕ) : ℝ) := by
    have hkf := factorial_mul_exp_le k hk
    have hkf_pos : (0 : ℝ) < ((Nat.factorial k : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos k)
    have hexp_km1 : Real.exp (-1) * Real.exp (k : ℝ) = Real.exp (((k - 1 : ℕ) : ℝ)) := by
      rw [← Real.exp_add]
      congr 1
      have hcast : (((k - 1 : ℕ) : ℝ)) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
      linarith
    rw [hexp_km1, div_le_div_iff₀ hk0 hkf_pos]
    calc Real.exp (((k - 1 : ℕ) : ℝ)) * ((Nat.factorial k : ℕ) : ℝ)
        = ((Nat.factorial k : ℕ) : ℝ) * Real.exp (((k - 1 : ℕ) : ℝ)) := mul_comm _ _
      _ ≤ (k : ℝ) ^ (k + 1) := hkf
      _ = ((k : ℝ) ^ k) * (k : ℝ) := pow_succ _ _
      _ ≤ ((B * (m : ℝ)) ^ k) * (k : ℝ) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hk0.le hBm_ge k) hk0.le
  have hiter := modeAmp_iterated_duhamel_lower_bound hκ hδ hu hφ hA k hm1 ht_mem
  have hBm_eq : δ * Real.exp (-κ * t) * (m : ℝ) * t = B * (m : ℝ) := by dsimp [B]; ring
  rw [hBm_eq] at hiter
  have hmr_pos : (0 : ℝ) < ((m : ℝ) ^ r) := Real.rpow_pos_of_pos (by positivity) r
  have hdiv_m : δ / (((1 / B + 1) ^ R) * ((k : ℝ) ^ R)) ≤ δ / ((m : ℝ) ^ r) :=
    div_le_div_of_nonneg_left hδ.le hmr_pos hmr_le
  have halg : (δ * Real.exp (-1) / ((1 / B + 1) ^ R)) * (Real.exp (k : ℝ) / ((k : ℝ) ^ (R + 1))) =
      (δ / (((1 / B + 1) ^ R) * ((k : ℝ) ^ R))) *
        (Real.exp (-1) * Real.exp (k : ℝ) / (k : ℝ)) := by
    rw [pow_succ]; field_simp [hk0.ne']
  rw [halg]
  refine le_trans ?_ hiter
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hdiv_m hfact_lb (by positivity) (div_nonneg hδ.le hmr_pos.le))
    (Real.exp_pos _).le

/-- Instantaneous `H³` nonexistence whenever `0 ≤ κ < δ`, `0 < α ≤ 1`, `IsOddSineData A φ`, and
`A_n ≥ 2 δ / n^r` (`δ > 0`): iterating the `l = 1` Duhamel coupling yields exponential growth of
`w_{m + k}(t)` at small `t > 0`, refuting `IsLocalH3Solution κ α hα hα1 φ T u`. -/
theorem no_isLocalH3Solution_of_kappa_lt_delta {κ α δ r : ℝ} (hκ : 0 ≤ κ) (hδ : 0 < δ)
    (hκ_lt_δ : κ < δ) {hα : 0 < α} {hα1 : α ≤ 1}
    {A : ℕ → ℝ} {φ : CircleSobolev 3 ℂ}
    (hφ : IsOddSineData A φ) (hA : ∀ n : ℕ, 1 ≤ n → 2 * δ / ((n : ℝ) ^ r) ≤ A n)
    {T : ℝ} {u : ℝ → CircleSobolev 3 ℂ} :
    ¬ IsLocalH3Solution κ α hα hα1 φ T u := by
  intro hu
  let f : ℝ → ℝ := fun s ↦ 1 - κ * s - (κ / δ) * Real.exp (κ * s)
  have hf_cont : Continuous f := by fun_prop
  have hf0 : 0 < f 0 := by
    simp only [f, mul_zero, sub_zero, Real.exp_zero, mul_one]
    linarith [(div_lt_one hδ).2 hκ_lt_δ]
  obtain ⟨ε, hε_pos, hball⟩ :=
    Metric.eventually_nhds_iff.1 (hf_cont.continuousAt.eventually (lt_mem_nhds hf0))
  let t : ℝ := min (T / 2) (ε / 2)
  have ht_pos : 0 < t := lt_min (half_pos hu.1) (half_pos hε_pos)
  have ht_mem : t ∈ Set.Ico 0 T := ⟨ht_pos.le, (min_le_left _ _).trans_lt (half_lt_self hu.1)⟩
  have hη : 0 < f t := by
    apply hball
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hε_pos)
  let η : ℝ := f t
  let B : ℝ := δ * Real.exp (-κ * t) * t
  have hB : 0 < B := by positivity
  let R : ℕ := Nat.ceil (max r 0)
  let mOf : ℕ → ℕ := fun k ↦ max 1 (Nat.ceil ((k : ℝ) / B))
  let C₀ : ℝ := δ * Real.exp (-1) * Real.exp (-κ * t) / ((1 / B + 1) ^ R)
  have hC₀ : 0 < C₀ := by positivity
  refine false_of_exp_div_pow_le_modeAmp hu hφ ht_mem hC₀ hη (R + 1) 1
    (fun k ↦ mOf k + k) (fun k _ ↦ by omega) fun k hk ↦ ?_
  obtain ⟨hm_le_lin, hstep⟩ := modeAmp_ceil_step_lower_bound hκ hδ hu hφ hA ht_pos ht_mem hk
  let m : ℕ := mOf k
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hdiss_lb : Real.exp (-κ * t) * Real.exp (-(1 - η) * (k : ℝ)) ≤
      Real.exp (-(((m + k : ℕ) : ℝ) ^ α) * κ * t) := by
    have hmk1 : (1 : ℝ) ≤ ((m + k : ℕ) : ℝ) := by
      exact_mod_cast (by dsimp [m, mOf]; omega : 1 ≤ m + k)
    have hrpow_le : (((m + k : ℕ) : ℝ) ^ α) ≤ ((m + k : ℕ) : ℝ) := by
      calc (((m + k : ℕ) ^ α : ℝ)) ≤ (((m + k : ℕ) : ℝ) ^ (1 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hmk1 hα1
        _ = ((m + k : ℕ) : ℝ) := Real.rpow_one _
    have hsum_le : ((m + k : ℕ) : ℝ) ≤ (k : ℝ) / B + 1 + (k : ℝ) := by
      change ((mOf k + k : ℕ) : ℝ) ≤ _; push_cast; linarith
    have hkt_div : (κ * t) / B = (κ / δ) * Real.exp (κ * t) := by
      rw [div_eq_iff hB.ne']
      symm
      dsimp [B]
      have hexp_cancel : Real.exp (-κ * t) * Real.exp (κ * t) = 1 := by
        rw [← Real.exp_add, show -κ * t + κ * t = 0 by ring, Real.exp_zero]
      calc (κ / δ) * Real.exp (κ * t) * (δ * Real.exp (-κ * t) * t)
          = (κ / δ * δ) * t * (Real.exp (-κ * t) * Real.exp (κ * t)) := by ring
        _ = κ * t := by rw [hexp_cancel, div_mul_cancel₀ κ hδ.ne']; ring
    have hexp_bound : (((m + k : ℕ) : ℝ) ^ α) * κ * t ≤ κ * t + (1 - η) * (k : ℝ) := by
      calc (((m + k : ℕ) : ℝ) ^ α) * κ * t
          ≤ ((m + k : ℕ) : ℝ) * (κ * t) := by
            nlinarith [mul_le_mul_of_nonneg_right hrpow_le (mul_nonneg hκ ht_pos.le)]
        _ ≤ ((k : ℝ) / B + 1 + (k : ℝ)) * (κ * t) :=
            mul_le_mul_of_nonneg_right hsum_le (mul_nonneg hκ ht_pos.le)
        _ = κ * t + (κ * t + (κ * t) / B) * (k : ℝ) := by ring
        _ = κ * t + (1 - η) * (k : ℝ) := by rw [hkt_div]; dsimp [η, f]; ring
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have halg : C₀ * (Real.exp (η * (k : ℝ)) / ((k : ℝ) ^ (R + 1))) =
      (δ * Real.exp (-1) / ((1 / B + 1) ^ R)) * (Real.exp (k : ℝ) / ((k : ℝ) ^ (R + 1))) *
        (Real.exp (-κ * t) * Real.exp (-(1 - η) * (k : ℝ))) := by
    have hexp_eta : Real.exp (η * (k : ℝ)) =
        Real.exp (k : ℝ) * Real.exp (-(1 - η) * (k : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    dsimp [C₀]; rw [hexp_eta]; field_simp [hk0.ne']
  rw [halg]
  exact (mul_le_mul_of_nonneg_left hdiss_lb (by positivity)).trans hstep

/-- Instantaneous `H³` nonexistence for `0 < κ < 2 * δ / (2 * Real.exp 1 - 1)` and `0 < α ≤ 1`
under `IsOddSineData A φ` and `A_n ≥ 2 δ / n^r` (`5 ≤ r`, `0 < δ`). -/
theorem no_isLocalH3Solution_kappa_pos_of_lower_bound {κ α δ r : ℝ}
    (hκ : 0 < κ) (hδ : 0 < δ) (hκ_lt : κ < 2 * δ / (2 * Real.exp 1 - 1))
    (_hr : 5 ≤ r) {hα : 0 < α} {hα1 : α ≤ 1}
    {A : ℕ → ℝ} {φ : CircleSobolev 3 ℂ}
    (hφ : IsOddSineData A φ) (hA : ∀ n : ℕ, 1 ≤ n → 2 * δ / ((n : ℝ) ^ r) ≤ A n)
    {T : ℝ} {u : ℝ → CircleSobolev 3 ℂ} :
    ¬ IsLocalH3Solution κ α hα hα1 φ T u := by
  have he_gt : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hκ_lt_δ : κ < δ := hκ_lt.trans ((div_lt_iff₀ (by linarith)).2 (by nlinarith))
  exact no_isLocalH3Solution_of_kappa_lt_delta hκ.le hδ hκ_lt_δ hφ hA

/-- Specialization of `no_isLocalH3Solution_kappa_pos_of_lower_bound` to `A_n ≥ 2 δ / n^5`
(`0 < κ < 2 * δ / (2 * Real.exp 1 - 1)`, `0 < α ≤ 1`). -/
theorem no_isLocalH3Solution_kappa_pos_of_pow_five_lower_bound {κ α δ : ℝ}
    (hκ : 0 < κ) (hδ : 0 < δ) (hκ_lt : κ < 2 * δ / (2 * Real.exp 1 - 1))
    {hα : 0 < α} {hα1 : α ≤ 1}
    {A : ℕ → ℝ} {φ : CircleSobolev 3 ℂ}
    (hφ : IsOddSineData A φ) (hA : ∀ n : ℕ, 1 ≤ n → 2 * δ / ((n : ℝ) ^ 5) ≤ A n)
    {T : ℝ} {u : ℝ → CircleSobolev 3 ℂ} :
    ¬ IsLocalH3Solution κ α hα hα1 φ T u :=
  no_isLocalH3Solution_kappa_pos_of_lower_bound (r := 5) hκ hδ hκ_lt le_rfl hφ fun n hn ↦ by
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) from rfl, Real.rpow_natCast]; exact hA n hn

/-- Instantaneous `H³` nonexistence in the supercritical regime `0 < α < 1` for **every** `κ ≥ 0`
under `IsOddSineData A φ` and `A_n ≥ 2 δ / n^r` (`δ > 0`). -/
theorem no_isLocalH3Solution_of_alpha_lt_one {κ α δ r : ℝ} (hκ : 0 ≤ κ) (hδ : 0 < δ)
    {hα : 0 < α} (hα1 : α < 1)
    {A : ℕ → ℝ} {φ : CircleSobolev 3 ℂ}
    (hφ : IsOddSineData A φ) (hA : ∀ n : ℕ, 1 ≤ n → 2 * δ / ((n : ℝ) ^ r) ≤ A n)
    {T : ℝ} {u : ℝ → CircleSobolev 3 ℂ} :
    ¬ IsLocalH3Solution κ α hα hα1.le φ T u := by
  intro hu
  let t : ℝ := T / 2
  have ht_pos : 0 < t := half_pos hu.1
  have ht_mem : t ∈ Set.Ico 0 T := ⟨ht_pos.le, half_lt_self hu.1⟩
  let B : ℝ := δ * Real.exp (-κ * t) * t
  have hB : 0 < B := by positivity
  let R : ℕ := Nat.ceil (max r 0)
  let C₁ : ℝ := κ * t * ((1 / B + 2) ^ α)
  have h1mα : 0 < 1 - α := sub_pos.2 hα1
  let q : ℕ := Nat.ceil (1 / (1 - α))
  have hq_ge : 1 ≤ (q : ℝ) * (1 - α) := by
    have hceil : 1 / (1 - α) ≤ (q : ℝ) := Nat.le_ceil _
    rwa [div_le_iff₀ h1mα] at hceil
  let M₁ : ℕ := max 1 (Nat.ceil (2 * C₁))
  let K₀ : ℕ := max 1 (M₁ ^ q)
  let mOf : ℕ → ℕ := fun k ↦ max 1 (Nat.ceil ((k : ℝ) / B))
  let C₀ : ℝ := δ * Real.exp (-1) / ((1 / B + 1) ^ R)
  have hC₀ : 0 < C₀ := by positivity
  refine false_of_exp_div_pow_le_modeAmp hu hφ ht_mem hC₀ (by norm_num : (0 : ℝ) < 1 / 2)
    (R + 1) K₀ (fun k ↦ mOf k + k) (fun k _ ↦ by omega) fun k hkK₀ ↦ ?_
  have hk1 : 1 ≤ k := (le_max_left 1 _).trans hkK₀
  have hkM : M₁ ^ q ≤ k := (le_max_right 1 _).trans hkK₀
  obtain ⟨hm_le_lin, hstep⟩ := modeAmp_ceil_step_lower_bound hκ hδ hu hφ hA ht_pos ht_mem hk1
  let m : ℕ := mOf k
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hdiss_lb : Real.exp (-(1 / 2 : ℝ) * (k : ℝ)) ≤
      Real.exp (-(((m + k : ℕ) : ℝ) ^ α) * κ * t) := by
    have hsum_le : ((m + k : ℕ) : ℝ) ≤ (1 / B + 2) * (k : ℝ) := by
      have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      calc ((m + k : ℕ) : ℝ) = (m : ℝ) + (k : ℝ) := by push_cast; rfl
        _ ≤ ((k : ℝ) / B + 1) + (k : ℝ) := by linarith
        _ ≤ ((k : ℝ) / B + (k : ℝ)) + (k : ℝ) := by linarith
        _ = (1 / B + 2) * (k : ℝ) := by ring
    have hrpow_sum : (((m + k : ℕ) : ℝ) ^ α) ≤ ((1 / B + 2) ^ α) * ((k : ℝ) ^ α) := by
      calc (((m + k : ℕ) : ℝ) ^ α) ≤ ((1 / B + 2) * (k : ℝ)) ^ α :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hsum_le hα.le
        _ = ((1 / B + 2) ^ α) * ((k : ℝ) ^ α) := Real.mul_rpow (by positivity) hk0.le
    have hM₁_ge1 : (1 : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast le_max_left 1 _
    have h2C₁_le_M₁ : 2 * C₁ ≤ (M₁ : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    have h2C₁_le_rpow : 2 * C₁ ≤ (k : ℝ) ^ (1 - α) := by
      have hkM_real : ((M₁ : ℝ) ^ q) ≤ (k : ℝ) := by exact_mod_cast hkM
      calc 2 * C₁ ≤ (M₁ : ℝ) := h2C₁_le_M₁
        _ = (M₁ : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (M₁ : ℝ) ^ ((q : ℝ) * (1 - α)) :=
            Real.rpow_le_rpow_of_exponent_le hM₁_ge1 hq_ge
        _ = ((M₁ : ℝ) ^ (q : ℝ)) ^ (1 - α) := Real.rpow_mul (by positivity) (q : ℝ) (1 - α)
        _ = ((M₁ : ℝ) ^ q) ^ (1 - α) := by rw [Real.rpow_natCast]
        _ ≤ (k : ℝ) ^ (1 - α) := Real.rpow_le_rpow (by positivity) hkM_real h1mα.le
    have hC₁_k : C₁ * ((k : ℝ) ^ α) ≤ (1 / 2 : ℝ) * (k : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right h2C₁_le_rpow (Real.rpow_pos_of_pos hk0 α).le
      have hrpow_add : ((k : ℝ) ^ (1 - α)) * ((k : ℝ) ^ α) = (k : ℝ) := by
        rw [← Real.rpow_add hk0, show 1 - α + α = 1 by ring, Real.rpow_one]
      rw [hrpow_add] at hmul
      linarith
    have hexp_bound : (((m + k : ℕ) : ℝ) ^ α) * κ * t ≤ (1 / 2 : ℝ) * (k : ℝ) := by
      calc (((m + k : ℕ) : ℝ) ^ α) * κ * t
          ≤ (((1 / B + 2) ^ α) * ((k : ℝ) ^ α)) * (κ * t) := by
            nlinarith [mul_le_mul_of_nonneg_right hrpow_sum (mul_nonneg hκ ht_pos.le)]
        _ = C₁ * ((k : ℝ) ^ α) := by dsimp [C₁]; ring
        _ ≤ (1 / 2 : ℝ) * (k : ℝ) := hC₁_k
    exact Real.exp_le_exp.2 (by linarith)
  have halg : C₀ * (Real.exp ((1 / 2 : ℝ) * (k : ℝ)) / ((k : ℝ) ^ (R + 1))) =
      (δ * Real.exp (-1) / ((1 / B + 1) ^ R)) * (Real.exp (k : ℝ) / ((k : ℝ) ^ (R + 1))) *
        Real.exp (-(1 / 2 : ℝ) * (k : ℝ)) := by
    have hexp_half : Real.exp ((1 / 2 : ℝ) * (k : ℝ)) =
        Real.exp (k : ℝ) * Real.exp (-(1 / 2 : ℝ) * (k : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    dsimp [C₀]; rw [hexp_half]; field_simp [hk0.ne']
  rw [halg]
  exact (mul_le_mul_of_nonneg_left hdiss_lb (by positivity)).trans hstep

/-- Instantaneous `H³` nonexistence for all `κ > 0` and `0 < α < 1` under `IsOddSineData A φ` and
`A_n ≥ 2 δ / n^r` (`5 ≤ r`, `0 < δ`). -/
theorem no_isLocalH3Solution_kappa_pos_of_alpha_lt_one {κ α δ r : ℝ}
    (hκ : 0 < κ) (hδ : 0 < δ) (_hr : 5 ≤ r) {hα : 0 < α} (hα1 : α < 1)
    {A : ℕ → ℝ} {φ : CircleSobolev 3 ℂ}
    (hφ : IsOddSineData A φ) (hA : ∀ n : ℕ, 1 ≤ n → 2 * δ / ((n : ℝ) ^ r) ≤ A n)
    {T : ℝ} {u : ℝ → CircleSobolev 3 ℂ} :
    ¬ IsLocalH3Solution κ α hα hα1.le φ T u :=
  no_isLocalH3Solution_of_alpha_lt_one hκ.le hδ hα1 hφ hA

/-- Instantaneous `H³` nonexistence on `exampleOddSineDataR hr δ` (`5 ≤ r`, `0 < δ`) at `κ = 0`
(`0 < α ≤ 1`), for `0 < κ < 2 * δ / (2 * Real.exp 1 - 1)` (`0 < α ≤ 1`), and for all `0 < κ` when
`0 < α < 1`. -/
theorem no_isLocalH3Solution_exampleOddSineDataR {r : ℝ} (hr : 5 ≤ r) {δ : ℝ} (hδ : 0 < δ) :
    (∀ {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) {T : ℝ} {u : ℝ → CircleSobolev 3 ℂ},
      ¬ IsLocalH3Solution 0 α hα hα1 (exampleOddSineDataR hr δ) T u) ∧
    (∀ {κ α : ℝ}, 0 < κ → κ < 2 * δ / (2 * Real.exp 1 - 1) →
      ∀ (hα : 0 < α) (hα1 : α ≤ 1) {T : ℝ} {u : ℝ → CircleSobolev 3 ℂ},
        ¬ IsLocalH3Solution κ α hα hα1 (exampleOddSineDataR hr δ) T u) ∧
    (∀ {κ α : ℝ}, 0 < κ → ∀ (hα : 0 < α) (hα1 : α < 1) {T : ℝ} {u : ℝ → CircleSobolev 3 ℂ},
      ¬ IsLocalH3Solution κ α hα hα1.le (exampleOddSineDataR hr δ) T u) := by
  obtain ⟨hφ, hA⟩ := isOddSineData_exampleOddSineDataR hr δ
  exact ⟨fun _ _ ↦ no_isLocalH3Solution_of_kappa_lt_delta le_rfl hδ hδ hφ hA,
    fun hκ hκ_lt _ _ ↦ no_isLocalH3Solution_kappa_pos_of_lower_bound hκ hδ hκ_lt hr hφ hA,
    fun hκ _ hα1 ↦ no_isLocalH3Solution_kappa_pos_of_alpha_lt_one hκ hδ hr hα1 hφ hA⟩

/-- Instantaneous `H³` nonexistence on `exampleOddSineData δ` (`r = 5`, `0 < δ`) at `κ = 0`
(`0 < α ≤ 1`), for `0 < κ < 2 * δ / (2 * Real.exp 1 - 1)` (`0 < α ≤ 1`), and for all `0 < κ` when
`0 < α < 1`. -/
theorem no_isLocalH3Solution_exampleOddSineData {δ : ℝ} (hδ : 0 < δ) :
    (∀ {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) {T : ℝ} {u : ℝ → CircleSobolev 3 ℂ},
      ¬ IsLocalH3Solution 0 α hα hα1 (exampleOddSineData δ) T u) ∧
    (∀ {κ α : ℝ}, 0 < κ → κ < 2 * δ / (2 * Real.exp 1 - 1) →
      ∀ (hα : 0 < α) (hα1 : α ≤ 1) {T : ℝ} {u : ℝ → CircleSobolev 3 ℂ},
        ¬ IsLocalH3Solution κ α hα hα1 (exampleOddSineData δ) T u) ∧
    (∀ {κ α : ℝ}, 0 < κ → ∀ (hα : 0 < α) (hα1 : α < 1) {T : ℝ} {u : ℝ → CircleSobolev 3 ℂ},
      ¬ IsLocalH3Solution κ α hα hα1.le (exampleOddSineData δ) T u) := by
  obtain ⟨hφ, hA⟩ := isOddSineData_exampleOddSineData δ
  have hAr : ∀ n : ℕ, 1 ≤ n → 2 * δ / ((n : ℝ) ^ (5 : ℝ)) ≤ (2 * δ + 1) / ((n : ℝ) ^ 5) := by
    intro n hn
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) from rfl, Real.rpow_natCast]
    exact hA n hn
  exact ⟨fun _ _ ↦ no_isLocalH3Solution_kappa_zero_of_lower_bound hδ hφ hA,
    fun hκ hκ_lt _ _ ↦
      no_isLocalH3Solution_kappa_pos_of_pow_five_lower_bound hκ hδ hκ_lt hφ hA,
    fun hκ _ hα1 ↦
      no_isLocalH3Solution_kappa_pos_of_alpha_lt_one (r := 5) hκ hδ le_rfl hα1 hφ hAr⟩

/-! ### Non-Vacuous Viscous Local `H³` Existence & Blow-Up on `A • sinOneInitialData` -/

/-- `A • sinOneInitialData` (`φ(x) = 2 A sin x`) satisfies
`IsOddSineData (fun n ↦ A * sinOneSeq n)`. -/
theorem isOddSineData_smul_sinOneInitialData (A : ℝ) :
    IsOddSineData (fun n ↦ A * sinOneSeq n) (A • sinOneInitialData) :=
  isOddSineData_sinOneInitialData.real_smul A

/-- `A • sinOneInitialData` is nonzero whenever `A ≠ 0`. -/
theorem smul_sinOneInitialData_ne_zero {A : ℝ} (hA : A ≠ 0) :
    A • sinOneInitialData ≠ 0 :=
  smul_ne_zero hA sinOneInitialData_ne_zero

private lemma sinOneSeq_one_eq_two : sinOneSeq 1 = 2 := by
  have h := wSinOne_at_zero 0 1 le_rfl
  rw [wSinOne_one] at h
  simp only [neg_zero, zero_mul, Real.exp_zero] at h
  linarith

private lemma sinOneSeq_add_two_eq_zero (m : ℕ) : sinOneSeq (m + 2) = 0 := by
  have h := wSinOne_at_zero 0 1 (by omega : 1 ≤ m + 2)
  rw [wSinOne_add_two, intervalIntegral.integral_same, mul_zero] at h
  linarith

/-- Explicit local-in-time `H³` solution existence for scaled odd sine data `A • sinOneInitialData`
(`φ(x) = 2 A sin x`, `A > 0`) on `[0, 1 / (16 * A))` for every `κ ≥ 0` and `0 < α ≤ 1`. -/
theorem exists_isLocalH3Solution_smul_sinOne {A : ℝ} (hA : 0 < A) (κ α : ℝ)
    (hκ : 0 ≤ κ) (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ u : ℝ → CircleSobolev 3 ℂ,
      IsLocalH3Solution κ α hα hα1 (A • sinOneInitialData) (1 / (16 * A)) u ∧ u 0 ≠ 0 := by
  obtain ⟨u₁, hu₁, _⟩ := exists_isLocalH3Solution_sinOne (κ / A) α (div_nonneg hκ hA.le) hα hα1
  let u : ℝ → CircleSobolev 3 ℂ := fun t ↦ A • u₁ (A * t)
  have hmaps : Set.MapsTo (fun t : ℝ ↦ A * t) (Set.Ico 0 (1 / (16 * A))) (Set.Ico 0 (1 / 16)) := by
    intro t ht
    refine ⟨mul_nonneg hA.le ht.1, ?_⟩
    have hlt := mul_lt_mul_of_pos_left ht.2 hA
    have heq : A * (1 / (16 * A)) = 1 / 16 := by field_simp [hA.ne']
    rwa [heq] at hlt
  have hu0 : u 0 = A • sinOneInitialData := by dsimp [u]; rw [mul_zero, hu₁.2.1]
  refine ⟨u, ⟨by positivity, hu0, ?_, ?_⟩, ?_⟩
  · exact continuous_id.const_smul A |>.comp_continuousOn
      (hu₁.2.2.1.comp (continuous_const.mul continuous_id).continuousOn hmaps)
  · intro t ht
    have hincl_smul : ∀ v : CircleSobolev 3 ℂ,
        inclusion (by norm_num : (2 : ℝ) ≤ 3) (A • v) =
          A • inclusion (by norm_num : (2 : ℝ) ≤ 3) v := by
      intro v; ext k; simp [coeff_inclusion, coeff_real_smul, Complex.real_smul]
    have hlin : HasDerivWithinAt (fun s : ℝ ↦ A * s) A (Set.Ico 0 (1 / (16 * A))) t := by
      simpa using ((hasDerivAt_id t).const_mul A).hasDerivWithinAt
    have hsmul := ((hu₁.2.2.2 (A * t) (hmaps ht)).scomp t hlin hmaps).const_smul A
    refine (hsmul.congr (fun s _ ↦ hincl_smul (u₁ (A * s)))
      (hincl_smul (u₁ (A * t)))).congr_deriv ?_
    rw [smul_smul, ← sq, ← nonlocalTransportRHS_real_smul hA.ne' hα hα1 (u₁ (A * t))]
  · rw [hu0]; exact smul_sinOneInitialData_ne_zero hA.ne'

/-- Local existence on `[0, 1 / (16 * A))` and uniqueness of `IsLocalH3Solution` starting from
`A • sinOneInitialData` (`A > 0`, `κ ≥ 0`, `0 < α ≤ 1`). -/
theorem exists_unique_isLocalH3Solution_smul_sinOne {A : ℝ} (hA : 0 < A) (κ α : ℝ)
    (hκ : 0 ≤ κ) (hα : 0 < α) (hα1 : α ≤ 1) :
    (∃ u : ℝ → CircleSobolev 3 ℂ,
      IsLocalH3Solution κ α hα hα1 (A • sinOneInitialData) (1 / (16 * A)) u ∧ u 0 ≠ 0) ∧
    (∀ {T₁ T₂ : ℝ} {u v : ℝ → CircleSobolev 3 ℂ},
      IsLocalH3Solution κ α hα hα1 (A • sinOneInitialData) T₁ u →
      IsLocalH3Solution κ α hα hα1 (A • sinOneInitialData) T₂ v →
      ∀ t ∈ Set.Ico 0 (min T₁ T₂), u t = v t) :=
  ⟨exists_isLocalH3Solution_smul_sinOne hA κ α hκ hα hα1,
    fun hu hv ↦ odd_local_h3_solution_unique hu hv (isOddSineData_smul_sinOneInitialData A)⟩

/-- Viscous Catalan mode lower bound on `A • sinOneInitialData` (`0 ≤ κ`, `0 ≤ A`, `0 < α ≤ 1`):
every local-in-time `H³` solution satisfies
`catalan (n - 1) * A^n * t^{n - 1} * e^{-n κ t} ≤ n * modeAmp u n t` for all `n ≥ 1` and
`t ∈ [0, T)`. -/
theorem catalan_mul_pow_exp_le_modeAmp_smul_sinOne {κ α A : ℝ} (hκ : 0 ≤ κ) (hA : 0 ≤ A)
    {hα : 0 < α} {hα1 : α ≤ 1} {T : ℝ} {u : ℝ → CircleSobolev 3 ℂ}
    (hu : IsLocalH3Solution κ α hα hα1 (A • sinOneInitialData) T u) :
    ∀ n : ℕ, 1 ≤ n → ∀ t ∈ Set.Ico 0 T,
      (catalan (n - 1) : ℝ) * A ^ n * t ^ (n - 1) * Real.exp (-(n : ℝ) * κ * t) ≤
        (n : ℝ) * modeAmp u n t := by
  have hφ := isOddSineData_smul_sinOneInitialData A
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn t ht
    have hduh := modeAmp_duhamel hu hφ hn ht
    rcases eq_or_lt_of_le hn with rfl | hn2
    · simp only [Nat.cast_one, Real.one_rpow, Nat.sub_self, catalan_zero, pow_one, pow_zero,
        one_mul, mul_one, neg_one_mul, Finset.Ico_self, Finset.sum_empty, mul_zero,
        intervalIntegral.integral_zero, add_zero] at hduh ⊢
      rw [hduh, sinOneSeq_one_eq_two]
      linarith
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      let N : ℕ := m + 2
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
      have hN_rpow_le : (N : ℝ) ^ α ≤ (N : ℝ) := by
        calc (N : ℝ) ^ α ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 hα1
          _ = (N : ℝ) := Real.rpow_one _
      change _ ≤ (N : ℝ) * modeAmp u N t
      rw [sinOneSeq_add_two_eq_zero m, mul_zero, zero_div, zero_mul, zero_add] at hduh
      change modeAmp u N t = _ at hduh
      have hcat_sum : (∑ l ∈ Finset.Ico (1 : ℕ) N,
          (catalan (l - 1) : ℝ) * (catalan (N - l - 1) : ℝ)) = (catalan (N - 1) : ℝ) := by
        have hnat : ∑ l ∈ Finset.Ico (1 : ℕ) N, catalan (l - 1) * catalan (N - l - 1) =
            catalan (N - 1) := by
          rw [show N - 1 = m + 1 by omega, catalan_succ]
          exact Finset.sum_bij
            (fun l hl ↦ ⟨l - 1, by rw [Finset.mem_Ico] at hl; dsimp [N] at hl; omega⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ hl₁ _ hl₂ h ↦ by
              rw [Finset.mem_Ico] at hl₁ hl₂; have hv := congrArg Fin.val h; dsimp at hv; omega)
            (fun j _ ↦ ⟨j.1 + 1, Finset.mem_Ico.2 ⟨by omega, by dsimp [N]; omega⟩,
              Fin.ext (by simp)⟩)
            (fun l hl ↦ by rw [Finset.mem_Ico] at hl; congr 2; dsimp [N]; omega)
        exact_mod_cast hnat
      have hsub : Set.Icc (0 : ℝ) t ⊆ Set.Ico 0 T := fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
      have hpt : ∀ s ∈ Set.Icc (0 : ℝ) t,
          ((catalan (N - 1) : ℝ) * A ^ N *
              Real.exp ((((N : ℝ) ^ α) - (N : ℝ)) * κ * t)) * s ^ (N - 2) ≤
            Real.exp (((N : ℝ) ^ α) * κ * s) *
              ∑ l ∈ Finset.Ico 1 N,
                (l : ℝ) * modeAmp u l s * ((N - l : ℕ) : ℝ) * modeAmp u (N - l) s := by
        intro s hs
        have hsT : s ∈ Set.Ico 0 T := hsub hs
        have hs0 := hs.1
        have hsum_ge :
            (catalan (N - 1) : ℝ) * A ^ N * s ^ (N - 2) * Real.exp (-(N : ℝ) * κ * s) ≤
              ∑ l ∈ Finset.Ico 1 N,
                (l : ℝ) * modeAmp u l s * ((N - l : ℕ) : ℝ) * modeAmp u (N - l) s := by
          calc (catalan (N - 1) : ℝ) * A ^ N * s ^ (N - 2) * Real.exp (-(N : ℝ) * κ * s)
              = ∑ l ∈ Finset.Ico 1 N,
                  ((catalan (l - 1) : ℝ) * A ^ l * s ^ (l - 1) * Real.exp (-(l : ℝ) * κ * s)) *
                  ((catalan (N - l - 1) : ℝ) * A ^ (N - l) * s ^ (N - l - 1) *
                    Real.exp (-(((N - l : ℕ) : ℝ)) * κ * s)) := by
                rw [← hcat_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
                refine Finset.sum_congr rfl fun l hl ↦ ?_
                have hl_ge : 1 ≤ l := (Finset.mem_Ico.1 hl).1
                have hl_lt : l < N := (Finset.mem_Ico.1 hl).2
                have hpowA : A ^ N = A ^ l * A ^ (N - l) := by rw [← pow_add]; congr 1; omega
                have hpows : s ^ (N - 2) = s ^ (l - 1) * s ^ (N - l - 1) := by
                  rw [← pow_add]; congr 1; omega
                have hexpE : Real.exp (-(l : ℝ) * κ * s) *
                    Real.exp (-(((N - l : ℕ) : ℝ)) * κ * s) = Real.exp (-(N : ℝ) * κ * s) := by
                  rw [← Real.exp_add, Nat.cast_sub hl_lt.le]; congr 1; ring
                rw [hpowA, hpows, ← hexpE]
                ring
            _ ≤ ∑ l ∈ Finset.Ico 1 N,
                  (l : ℝ) * modeAmp u l s * ((N - l : ℕ) : ℝ) * modeAmp u (N - l) s := by
                refine Finset.sum_le_sum fun l hl ↦ ?_
                have hl_ge : 1 ≤ l := (Finset.mem_Ico.1 hl).1
                have hl_lt : l < N := (Finset.mem_Ico.1 hl).2
                have h1 := ih l hl_lt hl_ge s hsT
                have h2 := ih (N - l) (by omega) (by omega) s hsT
                have hprod := mul_le_mul h1 h2 (by positivity)
                  ((by positivity : 0 ≤ (catalan (l - 1) : ℝ) * A ^ l * s ^ (l - 1) *
                    Real.exp (-(l : ℝ) * κ * s)).trans h1)
                linarith
        have hexp_mono : Real.exp ((((N : ℝ) ^ α) - (N : ℝ)) * κ * t) ≤
            Real.exp (((N : ℝ) ^ α) * κ * s) * Real.exp (-(N : ℝ) * κ * s) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.2 (by
            nlinarith [mul_le_mul_of_nonneg_left hs.2 (mul_nonneg (sub_nonneg.2 hN_rpow_le) hκ)])
        calc ((catalan (N - 1) : ℝ) * A ^ N *
                Real.exp ((((N : ℝ) ^ α) - (N : ℝ)) * κ * t)) * s ^ (N - 2)
            = ((catalan (N - 1) : ℝ) * A ^ N * s ^ (N - 2)) *
                Real.exp ((((N : ℝ) ^ α) - (N : ℝ)) * κ * t) := by ring
          _ ≤ ((catalan (N - 1) : ℝ) * A ^ N * s ^ (N - 2)) *
                (Real.exp (((N : ℝ) ^ α) * κ * s) * Real.exp (-(N : ℝ) * κ * s)) :=
              mul_le_mul_of_nonneg_left hexp_mono (by positivity)
          _ = Real.exp (((N : ℝ) ^ α) * κ * s) *
                ((catalan (N - 1) : ℝ) * A ^ N * s ^ (N - 2) *
                  Real.exp (-(N : ℝ) * κ * s)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hsum_ge (Real.exp_pos _).le
      have hrhs_cont : ContinuousOn (fun s ↦ Real.exp (((N : ℝ) ^ α) * κ * s) *
          ∑ l ∈ Finset.Ico 1 N,
            (l : ℝ) * modeAmp u l s * ((N - l : ℕ) : ℝ) * modeAmp u (N - l) s)
          (Set.Icc 0 t) := by
        refine ContinuousOn.mul (by fun_prop) (continuousOn_finset_sum fun l _ ↦ ?_)
        exact ((continuousOn_const.mul ((continuousOn_modeAmp hu l).mono hsub)).mul
          continuousOn_const).mul ((continuousOn_modeAmp hu (N - l)).mono hsub)
      have hrhs_cont_uIcc : ContinuousOn (fun s ↦ Real.exp (((N : ℝ) ^ α) * κ * s) *
          ∑ l ∈ Finset.Ico 1 N,
            (l : ℝ) * modeAmp u l s * ((N - l : ℕ) : ℝ) * modeAmp u (N - l) s)
          (Set.uIcc 0 t) := by rwa [Set.uIcc_of_le ht.1]
      have hint_ge := intervalIntegral.integral_mono_on ht.1
        (Continuous.intervalIntegrable (by fun_prop) 0 t)
        (hrhs_cont_uIcc.intervalIntegrable (μ := MeasureTheory.volume)) hpt
      rw [intervalIntegral.integral_const_mul, integral_pow_nat_eq t (N - 2),
        show N - 2 + 1 = N - 1 by omega] at hint_ge
      have hNm1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 1)
      have hNm1_le : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
      have hexp_bridge : Real.exp (-((N : ℝ) ^ α) * κ * t) *
          Real.exp ((((N : ℝ) ^ α) - (N : ℝ)) * κ * t) = Real.exp (-(N : ℝ) * κ * t) := by
        rw [← Real.exp_add]; congr 1; ring
      have ht0 := ht.1
      have hid : (catalan (N - 1) : ℝ) * A ^ N * t ^ (N - 1) * Real.exp (-(N : ℝ) * κ * t) =
          ((N - 1 : ℕ) : ℝ) * Real.exp (-((N : ℝ) ^ α) * κ * t) *
            (((catalan (N - 1) : ℝ) * A ^ N *
              Real.exp ((((N : ℝ) ^ α) - (N : ℝ)) * κ * t)) *
              (t ^ (N - 1) / ((N - 1 : ℕ) : ℝ))) := by
        rw [← hexp_bridge]; field_simp [hNm1_pos.ne']
      rw [hduh, hid]
      calc ((N - 1 : ℕ) : ℝ) * Real.exp (-((N : ℝ) ^ α) * κ * t) *
            (((catalan (N - 1) : ℝ) * A ^ N *
              Real.exp ((((N : ℝ) ^ α) - (N : ℝ)) * κ * t)) *
              (t ^ (N - 1) / ((N - 1 : ℕ) : ℝ)))
          ≤ (N : ℝ) * Real.exp (-((N : ℝ) ^ α) * κ * t) *
              (((catalan (N - 1) : ℝ) * A ^ N *
                Real.exp ((((N : ℝ) ^ α) - (N : ℝ)) * κ * t)) *
                (t ^ (N - 1) / ((N - 1 : ℕ) : ℝ))) := by gcongr
        _ ≤ (N : ℝ) * Real.exp (-((N : ℝ) ^ α) * κ * t) *
              ∫ s in (0 : ℝ)..t,
                Real.exp (((N : ℝ) ^ α) * κ * s) *
                  ∑ l ∈ Finset.Ico 1 N,
                    (l : ℝ) * modeAmp u l s * ((N - l : ℕ) : ℝ) * modeAmp u (N - l) s :=
            mul_le_mul_of_nonneg_left hint_ge (by positivity)
        _ = _ := by ring

/-- Unnormalized `L²(-π, π]` Parseval lower bound for any local-in-time `H³` solution starting
from `A • sinOneInitialData` (`0 ≤ κ`, `0 ≤ A`, `0 < α ≤ 1`). -/
theorem intervalIntegral_norm_sq_lower_bound_smul_sinOne {κ α A : ℝ} (hκ : 0 ≤ κ) (hA : 0 ≤ A)
    {hα : 0 < α} {hα1 : α ≤ 1} {T : ℝ} {u : ℝ → CircleSobolev 3 ℂ}
    (hu : IsLocalH3Solution κ α hα hα1 (A • sinOneInitialData) T u)
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) (N : ℕ) :
    Real.pi * A ^ 2 * Real.exp (-2 * κ * t) *
        ∑ m ∈ Finset.range N,
          (((4 * A * t * Real.exp (-κ * t)) ^ 2) ^ m) / (((m + 1 : ℕ) : ℝ) ^ 6) ≤
      ∫ x in -Real.pi..Real.pi,
        ‖toContinuousMap (2 * Real.pi) (by norm_num : (1 / 2 : ℝ) < 3) (u t) x‖ ^ 2 := by
  have hφ := isOddSineData_smul_sinOneInitialData A
  have hu_real := isRealProfile_of_isLocalH3Solution hu hφ
  have hu_odd := isOddProfile_of_isLocalH3Solution hu hφ
  rw [intervalIntegral_norm_sq_toContinuousMap_two_pi_of_isReal_of_isOdd
    (by norm_num : (1 / 2 : ℝ) < 3) (hu_real t ht) (hu_odd t ht)]
  have hsumm := summable_modeAmp_sq_of_isReal_of_isOdd (hu_real t ht) (hu_odd t ht)
  have hpartial := hsumm.sum_le_tsum (Finset.range N) fun _ _ ↦ sq_nonneg _
  have hterm : ∀ m : ℕ,
      (A ^ 2 * Real.exp (-2 * κ * t) / 4) *
          ((((4 * A * t * Real.exp (-κ * t)) ^ 2) ^ m) / (((m + 1 : ℕ) : ℝ) ^ 6)) ≤
        ((Complex.I * (u t).coeff (m + 1)).re) ^ 2 := by
    intro m
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    have hcat_lb := catalan_mul_pow_exp_le_modeAmp_smul_sinOne hκ hA hu (m + 1) (by omega) t ht
    rw [Nat.add_sub_cancel] at hcat_lb
    have h4_lb := four_pow_le_catalan_mul m
    have hden_le : (((2 * m + 1) * (m + 1) : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ≤
        2 * (((m + 1 : ℕ) : ℝ) ^ 3) := by
      have hnat : (2 * m + 1) * (m + 1) * (m + 1) ≤ 2 * (m + 1) ^ 3 := by
        have h2m : 2 * m + 1 ≤ 2 * (m + 1) := by omega
        calc (2 * m + 1) * (m + 1) * (m + 1)
            ≤ (2 * (m + 1)) * (m + 1) * (m + 1) := by gcongr
          _ = 2 * (m + 1) ^ 3 := by ring
      exact_mod_cast hnat
    have ht0 := ht.1
    have hlin_lb : A * Real.exp (-κ * t) * ((4 * A * t * Real.exp (-κ * t)) ^ m) ≤
        (2 * (((m + 1 : ℕ) : ℝ) ^ 3)) * modeAmp u (m + 1) t := by
      have hexp_split : Real.exp (-((m + 1 : ℕ) : ℝ) * κ * t) =
          Real.exp (-κ * t) * (Real.exp (-κ * t)) ^ m := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
      have hpow_id : A * Real.exp (-κ * t) * ((4 * A * t * Real.exp (-κ * t)) ^ m) =
          (4 : ℝ) ^ m * (A ^ (m + 1) * t ^ m * Real.exp (-((m + 1 : ℕ) : ℝ) * κ * t)) := by
        rw [hexp_split, pow_succ]; ring
      have hw_nonneg : 0 ≤ modeAmp u (m + 1) t :=
        nonneg_of_mul_nonneg_right
          ((by positivity : 0 ≤ (catalan m : ℝ) * A ^ (m + 1) * t ^ m *
            Real.exp (-((m + 1 : ℕ) : ℝ) * κ * t)).trans hcat_lb) hm1_pos
      rw [hpow_id]
      calc (4 : ℝ) ^ m * (A ^ (m + 1) * t ^ m * Real.exp (-((m + 1 : ℕ) : ℝ) * κ * t))
          ≤ ((catalan m : ℝ) * (((2 * m + 1) * (m + 1) : ℕ) : ℝ)) *
              (A ^ (m + 1) * t ^ m * Real.exp (-((m + 1 : ℕ) : ℝ) * κ * t)) := by gcongr
        _ = (((2 * m + 1) * (m + 1) : ℕ) : ℝ) *
              ((catalan m : ℝ) * A ^ (m + 1) * t ^ m *
                Real.exp (-((m + 1 : ℕ) : ℝ) * κ * t)) := by ring
        _ ≤ (((2 * m + 1) * (m + 1) : ℕ) : ℝ) *
              (((m + 1 : ℕ) : ℝ) * modeAmp u (m + 1) t) := by gcongr
        _ = ((((2 * m + 1) * (m + 1) : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) *
              modeAmp u (m + 1) t := by ring
        _ ≤ (2 * (((m + 1 : ℕ) : ℝ) ^ 3)) * modeAmp u (m + 1) t :=
            mul_le_mul_of_nonneg_right hden_le hw_nonneg
    have hsq : (A * Real.exp (-κ * t) * ((4 * A * t * Real.exp (-κ * t)) ^ m)) ^ 2 ≤
        ((2 * (((m + 1 : ℕ) : ℝ) ^ 3)) * modeAmp u (m + 1) t) ^ 2 := by gcongr
    have hdiv : ((A * Real.exp (-κ * t) * ((4 * A * t * Real.exp (-κ * t)) ^ m)) ^ 2) /
        (4 * (((m + 1 : ℕ) : ℝ) ^ 6)) ≤ modeAmp u (m + 1) t ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [show ((2 * (((m + 1 : ℕ) : ℝ) ^ 3)) * modeAmp u (m + 1) t) ^ 2 =
        modeAmp u (m + 1) t ^ 2 * (4 * (((m + 1 : ℕ) : ℝ) ^ 6)) by ring]
    have heq : ((A * Real.exp (-κ * t) * ((4 * A * t * Real.exp (-κ * t)) ^ m)) ^ 2) /
        (4 * (((m + 1 : ℕ) : ℝ) ^ 6)) =
        (A ^ 2 * Real.exp (-2 * κ * t) / 4) *
          ((((4 * A * t * Real.exp (-κ * t)) ^ 2) ^ m) / (((m + 1 : ℕ) : ℝ) ^ 6)) := by
      have hexp2 : Real.exp (-κ * t) ^ 2 = Real.exp (-2 * κ * t) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [mul_pow, mul_pow, hexp2, pow_right_comm _ m 2]
      field_simp [hm1_pos.ne']
    rwa [heq] at hdiv
  calc Real.pi * A ^ 2 * Real.exp (-2 * κ * t) *
        ∑ m ∈ Finset.range N,
          (((4 * A * t * Real.exp (-κ * t)) ^ 2) ^ m) / (((m + 1 : ℕ) : ℝ) ^ 6)
      = 4 * Real.pi * ∑ m ∈ Finset.range N,
          (A ^ 2 * Real.exp (-2 * κ * t) / 4) *
            ((((4 * A * t * Real.exp (-κ * t)) ^ 2) ^ m) / (((m + 1 : ℕ) : ℝ) ^ 6)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ 4 * Real.pi * ∑ m ∈ Finset.range N, ((Complex.I * (u t).coeff (m + 1)).re) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ hterm m) (by positivity)
    _ ≤ 4 * Real.pi * ∑' m : ℕ, ((Complex.I * (u t).coeff (m + 1)).re) ^ 2 :=
        mul_le_mul_of_nonneg_left hpartial (by positivity)

/-- Pre-`1 / κ` Catalan growth-factor witness: whenever `0 < κ < 4 * A / Real.exp 1`, we have
`4 * A * (1 / κ) * e^{-1} > 1`, and by continuity there exists `t₀ ∈ (0, 1 / κ)` such that
`4 * A * t₀ * e^{-κ t₀} > 1`. -/
theorem exists_catalan_growth_gt_one_lt_inv_kappa {A κ : ℝ} (hκ : 0 < κ)
    (hκ_lt : κ < 4 * A / Real.exp 1) :
    1 < 4 * A * (1 / κ) * Real.exp (-κ * (1 / κ)) ∧
      ∃ t₀ ∈ Set.Ioo (0 : ℝ) (1 / κ), 1 < 4 * A * t₀ * Real.exp (-κ * t₀) := by
  have hat_end : 1 < 4 * A * (1 / κ) * Real.exp (-κ * (1 / κ)) := by
    rw [show -κ * (1 / κ) = -1 by field_simp [hκ.ne'], Real.exp_neg, ← div_eq_mul_inv,
      one_lt_div (Real.exp_pos 1), show 4 * A * (1 / κ) = 4 * A / κ by ring, lt_div_iff₀ hκ]
    rw [lt_div_iff₀ (Real.exp_pos 1)] at hκ_lt
    linarith
  refine ⟨hat_end, ?_⟩
  let g : ℝ → ℝ := fun t ↦ 4 * A * t * Real.exp (-κ * t)
  have hg_cont : Continuous g := by fun_prop
  have hnhds : ∀ᶠ t in 𝓝 (1 / κ), 1 < g t := hg_cont.continuousAt.eventually (lt_mem_nhds hat_end)
  have hioo : Set.Ioo (0 : ℝ) (1 / κ) ∈ 𝓝[<] (1 / κ) := Ioo_mem_nhdsLT (div_pos one_pos hκ)
  obtain ⟨t₀, ht₀_gt, ht₀_mem⟩ := (Filter.Eventually.and (nhdsWithin_le_nhds hnhds) hioo).exists
  exact ⟨t₀, ht₀_mem, ht₀_gt⟩

/-- Non-vacuous fractional-dissipation (`κ > 0, 0 < α ≤ 1`) local `H³` existence and finite-time
pre-`1 / κ` `L²(-π, π]` blow-up on scaled analytic odd sine data `A • sinOneInitialData`
(`φ(x) = 2 A sin x`, `A > 0`, `0 < κ < 4 * A / Real.exp 1`). -/
theorem blowup_kappa_pos_smul_sinOne {κ α A : ℝ} (hA : 0 < A) (hκ : 0 < κ)
    (hκ_lt : κ < 4 * A / Real.exp 1) {hα : 0 < α} {hα1 : α ≤ 1} :
    (∃ u : ℝ → CircleSobolev 3 ℂ,
      IsLocalH3Solution κ α hα hα1 (A • sinOneInitialData) (1 / (16 * A)) u ∧ u 0 ≠ 0) ∧
    ∃ t₀ ∈ Set.Ioo (0 : ℝ) (1 / κ),
      1 / (16 * A) ≤ t₀ ∧
      (∀ B : ℝ, ∃ N : ℕ,
        B < Real.pi * A ^ 2 * Real.exp (-2 * κ * t₀) *
          ∑ m ∈ Finset.range N,
            (((4 * A * t₀ * Real.exp (-κ * t₀)) ^ 2) ^ m) / (((m + 1 : ℕ) : ℝ) ^ 6)) ∧
      (∀ {T : ℝ} {v : ℝ → CircleSobolev 3 ℂ},
        IsLocalH3Solution κ α hα hα1 (A • sinOneInitialData) T v →
        T ≤ t₀ ∧
          ∀ t ∈ Set.Ico 0 T, ∀ N : ℕ,
            Real.pi * A ^ 2 * Real.exp (-2 * κ * t) *
                ∑ m ∈ Finset.range N,
                  (((4 * A * t * Real.exp (-κ * t)) ^ 2) ^ m) / (((m + 1 : ℕ) : ℝ) ^ 6) ≤
              ∫ x in -Real.pi..Real.pi,
                ‖toContinuousMap (2 * Real.pi) (by norm_num : (1 / 2 : ℝ) < 3) (v t) x‖ ^ 2) := by
  obtain ⟨u₀, hu₀, hu₀_ne⟩ := exists_isLocalH3Solution_smul_sinOne hA κ α hκ.le hα hα1
  obtain ⟨_, t₀, ht₀_mem, ht₀_gt⟩ := exists_catalan_growth_gt_one_lt_inv_kappa hκ hκ_lt
  have hdiv : ∀ B : ℝ, ∃ N : ℕ,
      B < Real.pi * A ^ 2 * Real.exp (-2 * κ * t₀) *
        ∑ m ∈ Finset.range N,
          (((4 * A * t₀ * Real.exp (-κ * t₀)) ^ 2) ^ m) / (((m + 1 : ℕ) : ℝ) ^ 6) := by
    intro B
    have hr : 1 < (4 * A * t₀ * Real.exp (-κ * t₀)) ^ 2 := by nlinarith
    have hc : 0 < Real.pi * A ^ 2 * Real.exp (-2 * κ * t₀) := by positivity
    obtain ⟨N, hN⟩ := exists_sum_rpow_div_rpow_gt (p := (6 : ℝ)) hr (by norm_num)
      (B / (Real.pi * A ^ 2 * Real.exp (-2 * κ * t₀)))
    refine ⟨N, ?_⟩
    rw [div_lt_iff₀ hc, mul_comm] at hN
    simpa only [show (6 : ℝ) = ((6 : ℕ) : ℝ) from rfl, Real.rpow_natCast] using hN
  have hT_le : ∀ {T : ℝ} {v : ℝ → CircleSobolev 3 ℂ},
      IsLocalH3Solution κ α hα hα1 (A • sinOneInitialData) T v → T ≤ t₀ := by
    intro T v hv
    by_contra hnot
    push Not at hnot
    have ht₀_Ico : t₀ ∈ Set.Ico 0 T := ⟨ht₀_mem.1.le, hnot⟩
    let I : ℝ := ∫ x in -Real.pi..Real.pi,
      ‖toContinuousMap (2 * Real.pi) (by norm_num : (1 / 2 : ℝ) < 3) (v t₀) x‖ ^ 2
    obtain ⟨N, hN⟩ := hdiv I
    have hle := intervalIntegral_norm_sq_lower_bound_smul_sinOne hκ.le hA.le hv ht₀_Ico N
    linarith
  exact ⟨⟨u₀, hu₀, hu₀_ne⟩, t₀, ht₀_mem, hT_le hu₀, hdiv, fun hv ↦
    ⟨hT_le hv, fun t ht N ↦
      intervalIntegral_norm_sq_lower_bound_smul_sinOne hκ.le hA.le hv ht N⟩⟩

/-- Non-vacuous critical-dissipation (`α = 1`) local `H³` existence and pre-`1 / κ` finite-time
`L²(-π, π]` blow-up on `A • sinOneInitialData` (`0 < A`, `0 < κ < 4 * A / Real.exp 1`). -/
theorem blowup_kappa_pos_alpha_one_smul_sinOne {κ A : ℝ} (hA : 0 < A) (hκ : 0 < κ)
    (hκ_lt : κ < 4 * A / Real.exp 1) :
    (∃ u : ℝ → CircleSobolev 3 ℂ,
      IsLocalH3Solution κ 1 zero_lt_one le_rfl (A • sinOneInitialData) (1 / (16 * A)) u ∧
        u 0 ≠ 0) ∧
    ∃ t₀ ∈ Set.Ioo (0 : ℝ) (1 / κ),
      1 / (16 * A) ≤ t₀ ∧
      ∀ {T : ℝ} {v : ℝ → CircleSobolev 3 ℂ},
        IsLocalH3Solution κ 1 zero_lt_one le_rfl (A • sinOneInitialData) T v →
        T ≤ t₀ := by
  obtain ⟨hex, t₀, ht₀_mem, h16, _, hsol⟩ :=
    blowup_kappa_pos_smul_sinOne (hα := zero_lt_one) (hα1 := le_rfl) hA hκ hκ_lt
  exact ⟨hex, t₀, ht₀_mem, h16, fun hv ↦ (hsol hv).1⟩

/-- Non-vacuous supercritical-dissipation (`0 < α < 1`) local `H³` existence and pre-`1 / κ`
finite-time `L²(-π, π]` blow-up on `A • sinOneInitialData` (`0 < A`,
`0 < κ < 4 * A / Real.exp 1`). -/
theorem blowup_kappa_pos_alpha_lt_one_smul_sinOne {κ α A : ℝ} (hA : 0 < A) (hκ : 0 < κ)
    (hκ_lt : κ < 4 * A / Real.exp 1) {hα : 0 < α} (hα1 : α < 1) :
    (∃ u : ℝ → CircleSobolev 3 ℂ,
      IsLocalH3Solution κ α hα hα1.le (A • sinOneInitialData) (1 / (16 * A)) u ∧
        u 0 ≠ 0) ∧
    ∃ t₀ ∈ Set.Ioo (0 : ℝ) (1 / κ),
      1 / (16 * A) ≤ t₀ ∧
      ∀ {T : ℝ} {v : ℝ → CircleSobolev 3 ℂ},
        IsLocalH3Solution κ α hα hα1.le (A • sinOneInitialData) T v →
        T ≤ t₀ := by
  obtain ⟨hex, t₀, ht₀_mem, h16, _, hsol⟩ :=
    blowup_kappa_pos_smul_sinOne (hα := hα) (hα1 := hα1.le) hA hκ hκ_lt
  exact ⟨hex, t₀, ht₀_mem, h16, fun hv ↦ (hsol hv).1⟩

end Papers.arxiv_2108_11741
