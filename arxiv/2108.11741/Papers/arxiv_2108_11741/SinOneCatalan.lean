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

public import Papers.arxiv_2108_11741.SpectralODE
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Nat.Choose.Central
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Triangular Duhamel Hierarchy and Catalan Bounds for `φ(x) = 2 sin x`

This module defines the nonzero odd `H³` initial datum `sinOneInitialData` (`φ(x) = 2 sin x`),
constructs its recursive Duhamel mode sequence `wSinOne κ α n t` solving `\eqref{e316}`–
`\eqref{e317}` inductively, and proves upper Catalan / `C²` Taylor remainder bounds on `[0, 1/16]`
as well as exact inviscid (`κ = 0`) Catalan lower bounds.

## Main declarations

* `Papers.arxiv_2108_11741.sinOneSeq`, `Papers.arxiv_2108_11741.sinOneInitialData`:
  nonzero odd `H³` initial datum `φ(x) = 2 sin x` (`A_1 = 2`, `A_n = 0` for `n ≥ 2`).
* `Papers.arxiv_2108_11741.isOddSineData_sinOneInitialData`,
  `Papers.arxiv_2108_11741.sinOneInitialData_ne_zero`: verification that `sinOneInitialData`
  satisfies `IsOddSineData` and is nonzero.
* `Papers.arxiv_2108_11741.wSinOne`, `Papers.arxiv_2108_11741.wSinOneDeriv`: recursive Duhamel
  amplitudes and time derivatives for `sinOneInitialData`.
* `Papers.arxiv_2108_11741.wSinOne_le_half_pow`,
  `Papers.arxiv_2108_11741.abs_wSinOne_sub_le`,
  `Papers.arxiv_2108_11741.abs_wSinOne_taylor_rem_le`: uniform geometric decay, Lipschitz, and
  quadratic Taylor remainder bounds on `[0, 1 / 16]`.
* `Papers.arxiv_2108_11741.catalan_mul_pow_le_wSinOne_zero_kappa`,
  `Papers.arxiv_2108_11741.four_pow_le_catalan_mul`: inviscid (`κ = 0`) Catalan lower bounds.

## Source correspondence

* `main.tex`:
  - Section 3 Duhamel system (`\eqref{e316}`–`\eqref{e317}`, lines 297–306) specialized to
    `φ(x) = 2 sin x`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Topology Real
open TauCeti TauCeti.CircleSobolev
open scoped TauCeti.CircleSobolev

namespace Papers.arxiv_2108_11741

open scoped Papers.arxiv_2108_11741

/-- Coefficient sequence `A_1 = 2`, `A_n = 0` (`n ≠ 1`) representing `φ(x) = 2 sin x`. -/
def sinOneSeq (n : ℕ) : ℝ :=
  if n = 1 then 2 else 0

private lemma summable_sinOneSeq :
    Summable fun n : ℕ ↦ ((1 + (n : ℝ)) ^ 3 * |sinOneSeq n|) ^ 2 := by
  refine summable_of_ne_finset_zero (s := {1}) fun n hn ↦ ?_
  have hn1 : n ≠ 1 := by simpa using hn
  simp [sinOneSeq, hn1]

/-- Nonzero odd `H³` initial datum `φ(x) = 2 sin x` on `AddCircle (2 * π)`. -/
def sinOneInitialData : CircleSobolev 3 ℂ :=
  oddSineProfile sinOneSeq summable_sinOneSeq

/-- `sinOneInitialData` satisfies `IsOddSineData sinOneSeq`. -/
theorem isOddSineData_sinOneInitialData :
    IsOddSineData sinOneSeq sinOneInitialData :=
  isOddSineData_oddSineProfile sinOneSeq summable_sinOneSeq

/-- `sinOneInitialData` is non-degenerate (`sinOneInitialData ≠ 0`). -/
theorem sinOneInitialData_ne_zero : sinOneInitialData ≠ 0 := by
  intro h
  have h1 : sinOneInitialData.coeff (1 : ℤ) = 0 := by
    rw [h, coeff_zero, Pi.zero_apply]
  have hpos := ((isOddSineData_iff sinOneSeq sinOneInitialData).1
    isOddSineData_sinOneInitialData).2.2 1 le_rfl
  rw [Nat.cast_one] at hpos
  rw [hpos] at h1
  simp [sinOneSeq] at h1

private def wSinOneAux (κ α : ℝ) : (n : ℕ) → (∀ m < n, ℝ → ℝ) → ℝ → ℝ
  | 0, _, _ => 0
  | 1, _, t => Real.exp (-κ * t)
  | n + 2, ih, t =>
    Real.exp (-(((n + 2 : ℕ) : ℝ) ^ α) * κ * t) *
      ∫ s in (0 : ℝ)..t,
        Real.exp ((((n + 2 : ℕ) : ℝ) ^ α) * κ * s) *
          ∑ l ∈ Finset.Ico (1 : ℕ) (n + 2),
            if hl : 1 ≤ l ∧ l < n + 2 then
              (l : ℝ) * ih l hl.2 s * ((n + 2 - l : ℕ) : ℝ) * ih (n + 2 - l) (by omega) s
            else 0

/-- Recursive Duhamel mode amplitude `w_n(t)` for `φ(x) = 2 sin x`. -/
def wSinOne (κ α : ℝ) (n : ℕ) : ℝ → ℝ :=
  Nat.strongRec (wSinOneAux κ α) n

theorem wSinOne_zero (κ α t : ℝ) : wSinOne κ α 0 t = 0 := by
  rw [wSinOne, Nat.strongRec_eq]
  rfl

theorem wSinOne_one (κ α t : ℝ) : wSinOne κ α 1 t = Real.exp (-κ * t) := by
  rw [wSinOne, Nat.strongRec_eq]
  rfl

theorem wSinOne_add_two (κ α : ℝ) (n : ℕ) (t : ℝ) :
    wSinOne κ α (n + 2) t =
      Real.exp (-(((n + 2 : ℕ) : ℝ) ^ α) * κ * t) *
        ∫ s in (0 : ℝ)..t,
          Real.exp ((((n + 2 : ℕ) : ℝ) ^ α) * κ * s) *
            ∑ l ∈ Finset.Ico (1 : ℕ) (n + 2),
              (l : ℝ) * wSinOne κ α l s * ((n + 2 - l : ℕ) : ℝ) * wSinOne κ α (n + 2 - l) s := by
  rw [wSinOne, Nat.strongRec_eq]
  dsimp [wSinOneAux]
  congr 1
  refine intervalIntegral.integral_congr (E := ℝ) fun s _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  simp [Finset.mem_Ico.1 hl]
  rfl

theorem wSinOne_at_zero (κ α : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    wSinOne κ α n 0 = sinOneSeq n / 2 := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp [wSinOne_one, sinOneSeq]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    simp [wSinOne_add_two, sinOneSeq]

private lemma catalan_le_four_pow_nat (m : ℕ) : catalan m ≤ 4 ^ m := by
  rw [catalan_eq_centralBinom_div]
  exact (Nat.div_le_self _ _).trans (Nat.centralBinom_le_four_pow m)

private lemma continuous_sum_finset {S : Finset ℕ} {f : ℕ → ℝ → ℝ}
    (hf : ∀ l ∈ S, Continuous (f l)) : Continuous (fun s ↦ ∑ l ∈ S, f l s) := by
  induction S using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a S ha ihS =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a S)).add
      (ihS fun l hl ↦ hf l (Finset.mem_insert_of_mem hl))

theorem wSinOne_continuous_and_catalan_bound {κ α : ℝ} (hκ : 0 ≤ κ) :
    ∀ n : ℕ, 1 ≤ n →
      Continuous (wSinOne κ α n) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) (1 / 16),
          0 ≤ wSinOne κ α n t ∧
            (n : ℝ) * wSinOne κ α n t ≤ (catalan (n - 1) : ℝ) * (2 * t) ^ (n - 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    rcases eq_or_lt_of_le hn with rfl | hn2
    · refine ⟨?_, ?_⟩
      · have heq : wSinOne κ α 1 = fun t ↦ Real.exp (-κ * t) := funext (wSinOne_one κ α)
        rw [heq]
        fun_prop
      · intro t ht
        rw [wSinOne_one, Nat.sub_self, catalan_zero]
        simp only [Nat.cast_one, one_mul, pow_zero]
        exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by nlinarith [ht.1])⟩
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      let N : ℕ := m + 2
      have hN2 : 2 ≤ N := by omega
      let integrand : ℝ → ℝ := fun s ↦
        Real.exp (((N : ℝ) ^ α) * κ * s) *
          ∑ l ∈ Finset.Ico (1 : ℕ) N,
            (l : ℝ) * wSinOne κ α l s * ((N - l : ℕ) : ℝ) * wSinOne κ α (N - l) s
      have hint_cont : Continuous integrand := by
        refine Continuous.mul (by fun_prop) (continuous_sum_finset fun l hl ↦ ?_)
        have hl_lt : l < N := (Finset.mem_Ico.1 hl).2
        have hl_ge : 1 ≤ l := (Finset.mem_Ico.1 hl).1
        have hm_lt : N - l < N := by omega
        have hm_ge : 1 ≤ N - l := by omega
        exact (((continuous_const.mul (ih l hl_lt hl_ge).1).mul continuous_const).mul
          (ih (N - l) hm_lt hm_ge).1)
      have heq : wSinOne κ α N = fun t ↦
          Real.exp (-((N : ℝ) ^ α) * κ * t) * ∫ s in (0 : ℝ)..t, integrand s :=
        funext (wSinOne_add_two κ α m)
      refine ⟨?_, ?_⟩
      · rw [heq]
        exact (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-((N : ℝ) ^ α) * κ * t)).mul
          (intervalIntegral.continuous_primitive (fun a b ↦ hint_cont.intervalIntegrable a b) 0)
      · intro t ht
        rw [wSinOne_add_two]
        have hsub : Set.Icc (0 : ℝ) t ⊆ Set.Icc 0 (1 / 16) := Set.Icc_subset_Icc_right ht.2
        have hpt : ∀ s ∈ Set.Icc (0 : ℝ) t,
            0 ≤ Real.exp (((N : ℝ) ^ α) * κ * s) *
              ∑ l ∈ Finset.Ico (1 : ℕ) N,
                (l : ℝ) * wSinOne κ α l s * ((N - l : ℕ) : ℝ) * wSinOne κ α (N - l) s ∧
            Real.exp (((N : ℝ) ^ α) * κ * s) *
              ∑ l ∈ Finset.Ico (1 : ℕ) N,
                (l : ℝ) * wSinOne κ α l s * ((N - l : ℕ) : ℝ) * wSinOne κ α (N - l) s ≤
              Real.exp (((N : ℝ) ^ α) * κ * t) *
                ((catalan (N - 1) : ℝ) * (2 * s) ^ (N - 2)) := by
          intro s hs
          have hs16 : s ∈ Set.Icc (0 : ℝ) (1 / 16) := hsub hs
          have hs_nonneg : 0 ≤ 2 * s := by linarith [hs.1]
          have hcat_sum : (∑ l ∈ Finset.Ico (1 : ℕ) N,
              (catalan (l - 1) : ℝ) * (catalan (N - l - 1) : ℝ)) =
              (catalan (N - 1) : ℝ) := by
            have hnat : ∑ l ∈ Finset.Ico (1 : ℕ) N, catalan (l - 1) * catalan (N - l - 1) =
                catalan (N - 1) := by
              have hsubN : N - 1 = m + 1 := by omega
              rw [hsubN, catalan_succ]
              refine Finset.sum_bij
                (fun l hl ↦ (⟨l - 1, by rw [Finset.mem_Ico] at hl; dsimp [N] at hl; omega⟩ :
                  Fin m.succ))
                (fun _ _ ↦ Finset.mem_univ _)
                (fun l₁ hl₁ l₂ hl₂ h ↦ by
                  rw [Finset.mem_Ico] at hl₁ hl₂
                  have hv := congrArg Fin.val h
                  dsimp at hv
                  omega)
                (fun j _ ↦ ⟨j.1 + 1, Finset.mem_Ico.2 ⟨by omega, by dsimp [N]; omega⟩,
                  Fin.ext (by simp)⟩)
                (fun l hl ↦ by
                  rw [Finset.mem_Ico] at hl
                  congr 2
                  dsimp [N]
                  omega)
            exact_mod_cast hnat
          have hsum_bounds :
              0 ≤ ∑ l ∈ Finset.Ico 1 N,
                (l : ℝ) * wSinOne κ α l s * ((N - l : ℕ) : ℝ) * wSinOne κ α (N - l) s ∧
              ∑ l ∈ Finset.Ico 1 N,
                (l : ℝ) * wSinOne κ α l s * ((N - l : ℕ) : ℝ) * wSinOne κ α (N - l) s ≤
                (catalan (N - 1) : ℝ) * (2 * s) ^ (N - 2) := by
            refine ⟨Finset.sum_nonneg fun l hl ↦ ?_, ?_⟩
            · have hl_lt : l < N := (Finset.mem_Ico.1 hl).2
              have hl_ge : 1 ≤ l := (Finset.mem_Ico.1 hl).1
              have hm_lt : N - l < N := by omega
              have hm_ge : 1 ≤ N - l := by omega
              have h1 := ((ih l hl_lt hl_ge).2 s hs16).1
              have h2 := ((ih (N - l) hm_lt hm_ge).2 s hs16).1
              positivity
            · calc ∑ l ∈ Finset.Ico 1 N,
                    (l : ℝ) * wSinOne κ α l s * ((N - l : ℕ) : ℝ) * wSinOne κ α (N - l) s
                  ≤ ∑ l ∈ Finset.Ico 1 N,
                      ((catalan (l - 1) : ℝ) * (2 * s) ^ (l - 1)) *
                        ((catalan (N - l - 1) : ℝ) * (2 * s) ^ (N - l - 1)) := by
                    refine Finset.sum_le_sum fun l hl ↦ ?_
                    have hl_lt : l < N := (Finset.mem_Ico.1 hl).2
                    have hl_ge : 1 ≤ l := (Finset.mem_Ico.1 hl).1
                    have hm_lt : N - l < N := by omega
                    have hm_ge : 1 ≤ N - l := by omega
                    obtain ⟨h1_0, h1_le⟩ := (ih l hl_lt hl_ge).2 s hs16
                    obtain ⟨h2_0, h2_le⟩ := (ih (N - l) hm_lt hm_ge).2 s hs16
                    calc (l : ℝ) * wSinOne κ α l s * ((N - l : ℕ) : ℝ) * wSinOne κ α (N - l) s
                        = ((l : ℝ) * wSinOne κ α l s) *
                            (((N - l : ℕ) : ℝ) * wSinOne κ α (N - l) s) := by ring
                      _ ≤ ((catalan (l - 1) : ℝ) * (2 * s) ^ (l - 1)) *
                            ((catalan (N - l - 1) : ℝ) * (2 * s) ^ (N - l - 1)) :=
                          mul_le_mul h1_le h2_le (by positivity) (by positivity)
                _ = (∑ l ∈ Finset.Ico 1 N,
                      (catalan (l - 1) : ℝ) * (catalan (N - l - 1) : ℝ)) *
                      (2 * s) ^ (N - 2) := by
                    rw [Finset.sum_mul]
                    refine Finset.sum_congr rfl fun l hl ↦ ?_
                    have hl_lt : l < N := (Finset.mem_Ico.1 hl).2
                    have hl_ge : 1 ≤ l := (Finset.mem_Ico.1 hl).1
                    have hexp : (l - 1) + (N - l - 1) = N - 2 := by omega
                    rw [← hexp, pow_add]
                    ring
                _ = (catalan (N - 1) : ℝ) * (2 * s) ^ (N - 2) := by rw [hcat_sum]
          refine ⟨mul_nonneg (Real.exp_pos _).le hsum_bounds.1, ?_⟩
          have hexp_le : Real.exp (((N : ℝ) ^ α) * κ * s) ≤ Real.exp (((N : ℝ) ^ α) * κ * t) := by
            apply Real.exp_le_exp.2
            have hN_nonneg : 0 ≤ ((N : ℝ) ^ α) := Real.rpow_nonneg (Nat.cast_nonneg N) α
            exact mul_le_mul_of_nonneg_left hs.2 (mul_nonneg hN_nonneg hκ)
          exact mul_le_mul hexp_le hsum_bounds.2 hsum_bounds.1 (Real.exp_pos _).le
        have hint_cont_uIcc : ContinuousOn integrand (Set.uIcc 0 t) :=
          hint_cont.continuousOn
        have hint_nonneg : 0 ≤ ∫ s in (0 : ℝ)..t, integrand s :=
          intervalIntegral.integral_nonneg ht.1 fun s hs ↦ (hpt s hs).1
        refine ⟨mul_nonneg (Real.exp_pos _).le hint_nonneg, ?_⟩
        have hint_ub : ∫ s in (0 : ℝ)..t, integrand s ≤
            ∫ s in (0 : ℝ)..t,
              Real.exp (((N : ℝ) ^ α) * κ * t) *
                ((catalan (N - 1) : ℝ) * (2 * s) ^ (N - 2)) :=
          intervalIntegral.integral_mono_on ht.1
            (hint_cont_uIcc.intervalIntegrable (μ := MeasureTheory.volume))
            (Continuous.intervalIntegrable (by fun_prop) 0 t) fun s hs ↦ (hpt s hs).2
        have hint_eval : ∫ s in (0 : ℝ)..t, (2 * s) ^ (N - 2) =
            ((2 * t) ^ (N - 1)) / (2 * ((N - 1 : ℕ) : ℝ)) := by
          let F : ℝ → ℝ := fun r ↦ ((2 * r) ^ (N - 1)) / (2 * ((N - 1 : ℕ) : ℝ))
          have hNm1 : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 1)
          have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) t, HasDerivAt F ((2 * r) ^ (N - 2)) r := by
            intro r _
            have hlin : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 r := by
              simpa using (hasDerivAt_id r).const_mul (2 : ℝ)
            have hpow := (hlin.pow (N - 1)).div_const (2 * ((N - 1 : ℕ) : ℝ))
            have hsub : N - 1 - 1 = N - 2 := by omega
            rw [hsub] at hpow
            convert hpow using 1
            field_simp [hNm1.ne']
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
            (Continuous.intervalIntegrable (by fun_prop) 0 t)
          have hF0 : F 0 = 0 := by
            dsimp [F]
            have hne : N - 1 ≠ 0 := by omega
            simp [hne]
          rw [hftc, hF0, sub_zero]
        have hint_ub2 : ∫ s in (0 : ℝ)..t, integrand s ≤
            Real.exp (((N : ℝ) ^ α) * κ * t) * (catalan (N - 1) : ℝ) *
              (((2 * t) ^ (N - 1)) / (2 * ((N - 1 : ℕ) : ℝ))) := by
          calc ∫ s in (0 : ℝ)..t, integrand s
              ≤ ∫ s in (0 : ℝ)..t,
                  (Real.exp (((N : ℝ) ^ α) * κ * t) * (catalan (N - 1) : ℝ)) *
                    (2 * s) ^ (N - 2) := by
                refine le_trans hint_ub (le_of_eq ?_)
                refine intervalIntegral.integral_congr fun s _ ↦ ?_
                ring
            _ = (Real.exp (((N : ℝ) ^ α) * κ * t) * (catalan (N - 1) : ℝ)) *
                  ∫ s in (0 : ℝ)..t, (2 * s) ^ (N - 2) :=
                intervalIntegral.integral_const_mul _ _
            _ = Real.exp (((N : ℝ) ^ α) * κ * t) * (catalan (N - 1) : ℝ) *
                  (((2 * t) ^ (N - 1)) / (2 * ((N - 1 : ℕ) : ℝ))) := by
                rw [hint_eval]
        have hexp_cancel : Real.exp (-((N : ℝ) ^ α) * κ * t) *
            Real.exp (((N : ℝ) ^ α) * κ * t) = 1 := by
          rw [← Real.exp_add]
          have : -((N : ℝ) ^ α) * κ * t + ((N : ℝ) ^ α) * κ * t = 0 := by ring
          rw [this, Real.exp_zero]
        have hNm1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 1)
        have hN_le : (N : ℝ) ≤ 2 * ((N - 1 : ℕ) : ℝ) := by
          have : N ≤ 2 * (N - 1) := by omega
          exact_mod_cast this
        have hcat_nonneg : 0 ≤ (catalan (N - 1) : ℝ) * ((2 * t) ^ (N - 1)) := by
          have ht0 : 0 ≤ 2 * t := by linarith [ht.1]
          positivity
        calc (N : ℝ) * (Real.exp (-((N : ℝ) ^ α) * κ * t) * ∫ s in (0 : ℝ)..t, integrand s)
            ≤ (N : ℝ) * (Real.exp (-((N : ℝ) ^ α) * κ * t) *
                (Real.exp (((N : ℝ) ^ α) * κ * t) * (catalan (N - 1) : ℝ) *
                  (((2 * t) ^ (N - 1)) / (2 * ((N - 1 : ℕ) : ℝ))))) := by
              gcongr
          _ = (catalan (N - 1) : ℝ) * ((2 * t) ^ (N - 1)) *
                ((N : ℝ) / (2 * ((N - 1 : ℕ) : ℝ))) := by
              calc (N : ℝ) * (Real.exp (-((N : ℝ) ^ α) * κ * t) *
                    (Real.exp (((N : ℝ) ^ α) * κ * t) * (catalan (N - 1) : ℝ) *
                      (((2 * t) ^ (N - 1)) / (2 * ((N - 1 : ℕ) : ℝ)))))
                  = (Real.exp (-((N : ℝ) ^ α) * κ * t) * Real.exp (((N : ℝ) ^ α) * κ * t)) *
                      (catalan (N - 1) : ℝ) * ((2 * t) ^ (N - 1)) *
                      ((N : ℝ) / (2 * ((N - 1 : ℕ) : ℝ))) := by ring
                _ = (catalan (N - 1) : ℝ) * ((2 * t) ^ (N - 1)) *
                      ((N : ℝ) / (2 * ((N - 1 : ℕ) : ℝ))) := by rw [hexp_cancel]; ring
          _ ≤ (catalan (N - 1) : ℝ) * ((2 * t) ^ (N - 1)) * 1 := by
              have hratio_le : (N : ℝ) / (2 * ((N - 1 : ℕ) : ℝ)) ≤ 1 :=
                (div_le_one (by positivity)).2 hN_le
              exact mul_le_mul_of_nonneg_left hratio_le hcat_nonneg
          _ = (catalan (N - 1) : ℝ) * (2 * t) ^ (N - 1) := mul_one _

theorem wSinOne_le_half_pow {κ α : ℝ} (hκ : 0 ≤ κ) {n : ℕ} (hn : 1 ≤ n)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 / 16)) :
    0 ≤ wSinOne κ α n t ∧ wSinOne κ α n t ≤ ((1 / 2 : ℝ) ^ (n - 1)) := by
  obtain ⟨h0, hcat⟩ := (wSinOne_continuous_and_catalan_bound (α := α) hκ n hn).2 t ht
  refine ⟨h0, ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hcat_le : (catalan (n - 1) : ℝ) ≤ (4 : ℝ) ^ (n - 1) := by
    exact_mod_cast catalan_le_four_pow_nat (n - 1)
  have h2t_le : 2 * t ≤ 1 / 8 := by linarith [ht.2]
  have h2t_nonneg : 0 ≤ 2 * t := by linarith [ht.1]
  calc wSinOne κ α n t
      ≤ (n : ℝ) * wSinOne κ α n t := le_mul_of_one_le_left h0 hn1
    _ ≤ (catalan (n - 1) : ℝ) * (2 * t) ^ (n - 1) := hcat
    _ ≤ (4 : ℝ) ^ (n - 1) * (1 / 8 : ℝ) ^ (n - 1) := by gcongr
    _ = (4 * (1 / 8 : ℝ)) ^ (n - 1) := by rw [mul_pow]
    _ = (1 / 2 : ℝ) ^ (n - 1) := by norm_num

/-- Time derivative expression for `wSinOne κ α n t`. -/
@[expose] def wSinOneDeriv (κ α : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ l ∈ Finset.Ico (1 : ℕ) n,
      (l : ℝ) * wSinOne κ α l t * ((n - l : ℕ) : ℝ) * wSinOne κ α (n - l) t -
    κ * ((n : ℝ) ^ α) * wSinOne κ α n t

theorem wSinOneDeriv_def (κ α : ℝ) (n : ℕ) (t : ℝ) :
    wSinOneDeriv κ α n t =
      ∑ l ∈ Finset.Ico (1 : ℕ) n,
          (l : ℝ) * wSinOne κ α l t * ((n - l : ℕ) : ℝ) * wSinOne κ α (n - l) t -
        κ * ((n : ℝ) ^ α) * wSinOne κ α n t := rfl

theorem wSinOne_hasDerivAt {κ α : ℝ} (hκ : 0 ≤ κ) {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    HasDerivAt (wSinOne κ α n) (wSinOneDeriv κ α n t) t := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have heq : wSinOne κ α 1 = fun s ↦ Real.exp (-κ * s) := funext (wSinOne_one κ α)
    rw [heq]
    have hlin : HasDerivAt (fun s : ℝ ↦ -κ * s) (-κ) t := by
      simpa using (hasDerivAt_id t).const_mul (-κ)
    convert hlin.exp using 1
    simp [wSinOneDeriv, wSinOne_one, mul_comm]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    let N : ℕ := m + 2
    let lam : ℝ := ((N : ℝ) ^ α) * κ
    let sumTerm : ℝ → ℝ := fun s ↦
      ∑ l ∈ Finset.Ico (1 : ℕ) N,
        (l : ℝ) * wSinOne κ α l s * ((N - l : ℕ) : ℝ) * wSinOne κ α (N - l) s
    let integrand : ℝ → ℝ := fun s ↦ Real.exp (lam * s) * sumTerm s
    have hint_cont : Continuous integrand := by
      refine Continuous.mul (by fun_prop) (continuous_sum_finset fun l hl ↦ ?_)
      have hl_lt : l < N := (Finset.mem_Ico.1 hl).2
      have hl_ge : 1 ≤ l := (Finset.mem_Ico.1 hl).1
      have hm_lt : N - l < N := by omega
      have hm_ge : 1 ≤ N - l := by omega
      exact (((continuous_const.mul (wSinOne_continuous_and_catalan_bound hκ l hl_ge).1).mul
        continuous_const).mul (wSinOne_continuous_and_catalan_bound hκ (N - l) hm_ge).1)
    have h_int_deriv : HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..r, integrand s) (integrand t) t :=
      intervalIntegral.integral_hasDerivAt_right (hint_cont.intervalIntegrable 0 t)
        (hint_cont.stronglyMeasurableAtFilter _ _) hint_cont.continuousAt
    have h_exp_deriv : HasDerivAt (fun r ↦ Real.exp (-lam * r))
        (Real.exp (-lam * t) * (-lam)) t := by
      have hlin : HasDerivAt (fun r : ℝ ↦ -lam * r) (-lam) t := by
        simpa using (hasDerivAt_id t).const_mul (-lam)
      simpa [mul_comm] using hlin.exp
    have heq : wSinOne κ α N = fun r ↦
        Real.exp (-lam * r) * ∫ s in (0 : ℝ)..r, integrand s := by
      ext r
      dsimp [integrand, sumTerm, lam, N]
      rw [wSinOne_add_two]
      congr 2
      ring
    rw [heq]
    have hmul := h_exp_deriv.mul h_int_deriv
    have hderiv_eq : (Real.exp (-lam * t) * (-lam)) * (∫ s in (0 : ℝ)..t, integrand s) +
        Real.exp (-lam * t) * integrand t = wSinOneDeriv κ α N t := by
      dsimp [integrand, sumTerm, lam, wSinOneDeriv, N]
      rw [wSinOne_add_two]
      have hexp_cancel : Real.exp (-((((m + 2 : ℕ) : ℝ) ^ α) * κ) * t) *
          Real.exp ((((m + 2 : ℕ) : ℝ) ^ α) * κ * t) = 1 := by
        rw [← Real.exp_add]
        have : -((((m + 2 : ℕ) : ℝ) ^ α) * κ) * t +
            (((m + 2 : ℕ) : ℝ) ^ α) * κ * t = 0 := by ring
        rw [this, Real.exp_zero]
      calc (Real.exp (-((((m + 2 : ℕ) : ℝ) ^ α) * κ) * t) *
              -((((m + 2 : ℕ) : ℝ) ^ α) * κ)) *
              (∫ s in (0 : ℝ)..t, Real.exp ((((m + 2 : ℕ) : ℝ) ^ α) * κ * s) * sumTerm s) +
            Real.exp (-((((m + 2 : ℕ) : ℝ) ^ α) * κ) * t) *
              (Real.exp ((((m + 2 : ℕ) : ℝ) ^ α) * κ * t) * sumTerm t)
          = (Real.exp (-((((m + 2 : ℕ) : ℝ) ^ α) * κ) * t) *
              Real.exp ((((m + 2 : ℕ) : ℝ) ^ α) * κ * t)) * sumTerm t -
            κ * (((m + 2 : ℕ) : ℝ) ^ α) *
              (Real.exp (-((((m + 2 : ℕ) : ℝ) ^ α) * κ) * t) *
                ∫ s in (0 : ℝ)..t, Real.exp ((((m + 2 : ℕ) : ℝ) ^ α) * κ * s) * sumTerm s) := by
              ring
        _ = sumTerm t - κ * (((m + 2 : ℕ) : ℝ) ^ α) *
              (Real.exp (-(((m + 2 : ℕ) : ℝ) ^ α) * κ * t) *
                ∫ s in (0 : ℝ)..t, Real.exp ((((m + 2 : ℕ) : ℝ) ^ α) * κ * s) * sumTerm s) := by
            rw [hexp_cancel, one_mul]
            congr 4
            ring
    rwa [hderiv_eq] at hmul

theorem abs_wSinOneDeriv_le {κ α : ℝ} (hκ : 0 ≤ κ) (hα1 : α ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 / 16)) :
    |wSinOneDeriv κ α n t| ≤ (2 + κ) * ((n : ℝ) ^ 3) * ((1 / 2 : ℝ) ^ (n - 1)) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_rpow : (n : ℝ) ^ α ≤ (n : ℝ) := by
    calc (n : ℝ) ^ α ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 hα1
      _ = (n : ℝ) := Real.rpow_one _
  obtain ⟨hwn0, hwn_le⟩ := wSinOne_le_half_pow (α := α) hκ hn ht
  have hsum_le : |∑ l ∈ Finset.Ico (1 : ℕ) n,
      (l : ℝ) * wSinOne κ α l t * ((n - l : ℕ) : ℝ) * wSinOne κ α (n - l) t| ≤
      2 * ((n : ℝ) ^ 3) * ((1 / 2 : ℝ) ^ (n - 1)) := by
    calc |∑ l ∈ Finset.Ico (1 : ℕ) n,
          (l : ℝ) * wSinOne κ α l t * ((n - l : ℕ) : ℝ) * wSinOne κ α (n - l) t|
        ≤ ∑ l ∈ Finset.Ico (1 : ℕ) n,
            |(l : ℝ) * wSinOne κ α l t * ((n - l : ℕ) : ℝ) * wSinOne κ α (n - l) t| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l ∈ Finset.Ico (1 : ℕ) n, 2 * ((n : ℝ) ^ 2) * ((1 / 2 : ℝ) ^ (n - 1)) := by
          refine Finset.sum_le_sum fun l hl ↦ ?_
          have hl_lt : l < n := (Finset.mem_Ico.1 hl).2
          have hl_ge : 1 ≤ l := (Finset.mem_Ico.1 hl).1
          have hm_lt : n - l < n := by omega
          have hm_ge : 1 ≤ n - l := by omega
          obtain ⟨h1_0, h1_le⟩ := wSinOne_le_half_pow (α := α) hκ hl_ge ht
          obtain ⟨h2_0, h2_le⟩ := wSinOne_le_half_pow (α := α) hκ hm_ge ht
          have hnonneg :
              0 ≤ (l : ℝ) * wSinOne κ α l t * ((n - l : ℕ) : ℝ) * wSinOne κ α (n - l) t := by
            positivity
          rw [abs_of_nonneg hnonneg]
          have hexp : (l - 1) + (n - l - 1) = n - 2 := by omega
          have hexp2 : (n - 2) + 1 = n - 1 := by omega
          have hl_le : (l : ℝ) ≤ (n : ℝ) := by exact_mod_cast hl_lt.le
          have hml_le : ((n - l : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : n - l ≤ n)
          have hhalf_eq : ((1 / 2 : ℝ) ^ (n - 2)) = 2 * ((1 / 2 : ℝ) ^ (n - 1)) := by
            conv_rhs => rw [← hexp2, pow_succ]
            ring
          calc (l : ℝ) * wSinOne κ α l t * ((n - l : ℕ) : ℝ) * wSinOne κ α (n - l) t
              = ((l : ℝ) * ((n - l : ℕ) : ℝ)) * (wSinOne κ α l t * wSinOne κ α (n - l) t) := by
                ring
            _ ≤ ((n : ℝ) * (n : ℝ)) * (((1 / 2 : ℝ) ^ (l - 1)) * ((1 / 2 : ℝ) ^ (n - l - 1))) :=
                mul_le_mul (mul_le_mul hl_le hml_le (Nat.cast_nonneg _) (Nat.cast_nonneg n))
                  (mul_le_mul h1_le h2_le h2_0 (by positivity)) (by positivity) (by positivity)
            _ = ((n : ℝ) ^ 2) * ((1 / 2 : ℝ) ^ (n - 2)) := by
                rw [← pow_add, hexp, sq]
            _ = 2 * ((n : ℝ) ^ 2) * ((1 / 2 : ℝ) ^ (n - 1)) := by rw [hhalf_eq]; ring
      _ = ((n - 1 : ℕ) : ℝ) * (2 * ((n : ℝ) ^ 2) * ((1 / 2 : ℝ) ^ (n - 1))) := by
          simp [Nat.card_Ico]
      _ ≤ (n : ℝ) * (2 * ((n : ℝ) ^ 2) * ((1 / 2 : ℝ) ^ (n - 1))) := by
          have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : n - 1 ≤ n)
          gcongr
      _ = 2 * ((n : ℝ) ^ 3) * ((1 / 2 : ℝ) ^ (n - 1)) := by ring
  have hdiss_le : |κ * ((n : ℝ) ^ α) * wSinOne κ α n t| ≤
      κ * ((n : ℝ) ^ 3) * ((1 / 2 : ℝ) ^ (n - 1)) := by
    have hnonneg : 0 ≤ κ * ((n : ℝ) ^ α) * wSinOne κ α n t := by positivity
    rw [abs_of_nonneg hnonneg]
    have hn_le3 : (n : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith [sq_nonneg (n : ℝ)]
    have hna_le3 : (n : ℝ) ^ α ≤ (n : ℝ) ^ 3 := hn_rpow.trans hn_le3
    gcongr
  dsimp [wSinOneDeriv]
  calc |∑ l ∈ Finset.Ico 1 n,
          (l : ℝ) * wSinOne κ α l t * ((n - l : ℕ) : ℝ) * wSinOne κ α (n - l) t -
        κ * ((n : ℝ) ^ α) * wSinOne κ α n t|
      ≤ |∑ l ∈ Finset.Ico 1 n,
          (l : ℝ) * wSinOne κ α l t * ((n - l : ℕ) : ℝ) * wSinOne κ α (n - l) t| +
        |κ * ((n : ℝ) ^ α) * wSinOne κ α n t| := abs_sub _ _
    _ ≤ 2 * ((n : ℝ) ^ 3) * ((1 / 2 : ℝ) ^ (n - 1)) +
          κ * ((n : ℝ) ^ 3) * ((1 / 2 : ℝ) ^ (n - 1)) := add_le_add hsum_le hdiss_le
    _ = (2 + κ) * ((n : ℝ) ^ 3) * ((1 / 2 : ℝ) ^ (n - 1)) := by ring

theorem abs_wSinOne_sub_le {κ α : ℝ} (hκ : 0 ≤ κ) (hα1 : α ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) {s t : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) (1 / 16)) (ht : t ∈ Set.Icc (0 : ℝ) (1 / 16)) :
    |wSinOne κ α n s - wSinOne κ α n t| ≤
      ((2 + κ) * ((n : ℝ) ^ 3) * ((1 / 2 : ℝ) ^ (n - 1))) * |s - t| := by
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := wSinOne κ α n) (f' := wSinOneDeriv κ α n) (s := Set.Icc (0 : ℝ) (1 / 16))
    (fun x _ ↦ (wSinOne_hasDerivAt hκ hn x).hasDerivWithinAt)
    (fun x hx ↦ by simpa [Real.norm_eq_abs] using abs_wSinOneDeriv_le hκ hα1 hn hx)
    (convex_Icc 0 (1 / 16)) ht hs
  simpa [Real.norm_eq_abs] using hmvt

private lemma abs_wSinOneDeriv_sub_le {κ α : ℝ} (hκ : 0 ≤ κ) (hα1 : α ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) {s t : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) (1 / 16)) (ht : t ∈ Set.Icc (0 : ℝ) (1 / 16)) :
    |wSinOneDeriv κ α n s - wSinOneDeriv κ α n t| ≤
      (5 * ((2 + κ) ^ 2) * ((n : ℝ) ^ 6) * ((1 / 2 : ℝ) ^ (n - 1))) * |s - t| := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_rpow : (n : ℝ) ^ α ≤ (n : ℝ) := by
    calc (n : ℝ) ^ α ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 hα1
      _ = (n : ℝ) := Real.rpow_one _
  have hsum_diff :
      |∑ l ∈ Finset.Ico 1 n,
          (l : ℝ) * wSinOne κ α l s * ((n - l : ℕ) : ℝ) * wSinOne κ α (n - l) s -
        ∑ l ∈ Finset.Ico 1 n,
          (l : ℝ) * wSinOne κ α l t * ((n - l : ℕ) : ℝ) * wSinOne κ α (n - l) t| ≤
      (4 * (2 + κ) * ((n : ℝ) ^ 6) * ((1 / 2 : ℝ) ^ (n - 1))) * |s - t| := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ l ∈ Finset.Ico 1 n,
          ((l : ℝ) * wSinOne κ α l s * ((n - l : ℕ) : ℝ) * wSinOne κ α (n - l) s -
            (l : ℝ) * wSinOne κ α l t * ((n - l : ℕ) : ℝ) * wSinOne κ α (n - l) t)|
        ≤ ∑ l ∈ Finset.Ico 1 n,
            |(l : ℝ) * wSinOne κ α l s * ((n - l : ℕ) : ℝ) * wSinOne κ α (n - l) s -
              (l : ℝ) * wSinOne κ α l t * ((n - l : ℕ) : ℝ) * wSinOne κ α (n - l) t| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l ∈ Finset.Ico 1 n,
            (4 * (2 + κ) * ((n : ℝ) ^ 5) * ((1 / 2 : ℝ) ^ (n - 1))) * |s - t| := by
          refine Finset.sum_le_sum fun l hl ↦ ?_
          have hl_lt : l < n := (Finset.mem_Ico.1 hl).2
          have hl_ge : 1 ≤ l := (Finset.mem_Ico.1 hl).1
          have hm_lt : n - l < n := by omega
          have hm_ge : 1 ≤ n - l := by omega
          have hd1 := abs_wSinOne_sub_le hκ hα1 hl_ge hs ht
          have hd2 := abs_wSinOne_sub_le hκ hα1 hm_ge hs ht
          have hl_le : (l : ℝ) ≤ (n : ℝ) := by exact_mod_cast hl_lt.le
          have hml_le : ((n - l : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : n - l ≤ n)
          have hexp : (l - 1) + (n - l - 1) = n - 2 := by omega
          have hexp2 : (n - 2) + 1 = n - 1 := by omega
          have hhalf_eq : ((1 / 2 : ℝ) ^ (n - 2)) = 2 * ((1 / 2 : ℝ) ^ (n - 1)) := by
            conv_rhs => rw [← hexp2, pow_succ]
            ring
          have hprod_diff : |wSinOne κ α l s * wSinOne κ α (n - l) s -
              wSinOne κ α l t * wSinOne κ α (n - l) t| ≤
              (4 * (2 + κ) * ((n : ℝ) ^ 3) * ((1 / 2 : ℝ) ^ (n - 1))) * |s - t| := by
            have hid : wSinOne κ α l s * wSinOne κ α (n - l) s -
                wSinOne κ α l t * wSinOne κ α (n - l) t =
                (wSinOne κ α l s - wSinOne κ α l t) * wSinOne κ α (n - l) s +
                  wSinOne κ α l t * (wSinOne κ α (n - l) s - wSinOne κ α (n - l) t) := by ring
            obtain ⟨h2s_0, h2s_le⟩ := wSinOne_le_half_pow (α := α) hκ hm_ge hs
            obtain ⟨h1t_0, h1t_le⟩ := wSinOne_le_half_pow (α := α) hκ hl_ge ht
            have hl3 : (l : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 := by gcongr
            have hml3 : ((n - l : ℕ) : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 := by gcongr
            rw [hid]
            calc |(wSinOne κ α l s - wSinOne κ α l t) * wSinOne κ α (n - l) s +
                  wSinOne κ α l t * (wSinOne κ α (n - l) s - wSinOne κ α (n - l) t)|
                ≤ |(wSinOne κ α l s - wSinOne κ α l t) * wSinOne κ α (n - l) s| +
                  |wSinOne κ α l t * (wSinOne κ α (n - l) s - wSinOne κ α (n - l) t)| :=
                  abs_add_le _ _
              _ = |wSinOne κ α l s - wSinOne κ α l t| * wSinOne κ α (n - l) s +
                  wSinOne κ α l t * |wSinOne κ α (n - l) s - wSinOne κ α (n - l) t| := by
                  rw [abs_mul, abs_mul, abs_of_nonneg h2s_0, abs_of_nonneg h1t_0]
              _ ≤ (((2 + κ) * ((l : ℝ) ^ 3) * ((1 / 2 : ℝ) ^ (l - 1))) * |s - t|) *
                    wSinOne κ α (n - l) s +
                  wSinOne κ α l t *
                    (((2 + κ) * (((n - l : ℕ) : ℝ) ^ 3) *
                      ((1 / 2 : ℝ) ^ (n - l - 1))) * |s - t|) :=
                  add_le_add (mul_le_mul_of_nonneg_right hd1 h2s_0)
                    (mul_le_mul_of_nonneg_left hd2 h1t_0)
              _ ≤ (((2 + κ) * ((l : ℝ) ^ 3) * ((1 / 2 : ℝ) ^ (l - 1))) * |s - t|) *
                    ((1 / 2 : ℝ) ^ (n - l - 1)) +
                  ((1 / 2 : ℝ) ^ (l - 1)) *
                    (((2 + κ) * (((n - l : ℕ) : ℝ) ^ 3) *
                      ((1 / 2 : ℝ) ^ (n - l - 1))) * |s - t|) := by
                  gcongr
              _ ≤ (((2 + κ) * ((n : ℝ) ^ 3) * ((1 / 2 : ℝ) ^ (l - 1))) * |s - t|) *
                    ((1 / 2 : ℝ) ^ (n - l - 1)) +
                  ((1 / 2 : ℝ) ^ (l - 1)) *
                    (((2 + κ) * ((n : ℝ) ^ 3) * ((1 / 2 : ℝ) ^ (n - l - 1))) * |s - t|) := by
                  gcongr
              _ = 2 * (2 + κ) * ((n : ℝ) ^ 3) *
                    (((1 / 2 : ℝ) ^ (l - 1)) * ((1 / 2 : ℝ) ^ (n - l - 1))) * |s - t| := by ring
              _ = 2 * (2 + κ) * ((n : ℝ) ^ 3) * ((1 / 2 : ℝ) ^ (n - 2)) * |s - t| := by
                  rw [← pow_add, hexp]
              _ = (4 * (2 + κ) * ((n : ℝ) ^ 3) * ((1 / 2 : ℝ) ^ (n - 1))) * |s - t| := by
                  rw [hhalf_eq]; ring
          calc |(l : ℝ) * wSinOne κ α l s * ((n - l : ℕ) : ℝ) * wSinOne κ α (n - l) s -
                (l : ℝ) * wSinOne κ α l t * ((n - l : ℕ) : ℝ) * wSinOne κ α (n - l) t|
              = ((l : ℝ) * ((n - l : ℕ) : ℝ)) *
                  |wSinOne κ α l s * wSinOne κ α (n - l) s -
                    wSinOne κ α l t * wSinOne κ α (n - l) t| := by
                have hfac : (l : ℝ) * wSinOne κ α l s * ((n - l : ℕ) : ℝ) * wSinOne κ α (n - l) s -
                    (l : ℝ) * wSinOne κ α l t * ((n - l : ℕ) : ℝ) * wSinOne κ α (n - l) t =
                    ((l : ℝ) * ((n - l : ℕ) : ℝ)) *
                      (wSinOne κ α l s * wSinOne κ α (n - l) s -
                        wSinOne κ α l t * wSinOne κ α (n - l) t) := by ring
                rw [hfac, abs_mul, abs_of_nonneg (by positivity)]
            _ ≤ ((n : ℝ) * (n : ℝ)) *
                  ((4 * (2 + κ) * ((n : ℝ) ^ 3) * ((1 / 2 : ℝ) ^ (n - 1))) * |s - t|) :=
                mul_le_mul (mul_le_mul hl_le hml_le (Nat.cast_nonneg _) (Nat.cast_nonneg n))
                  hprod_diff (abs_nonneg _) (by positivity)
            _ = (4 * (2 + κ) * ((n : ℝ) ^ 5) * ((1 / 2 : ℝ) ^ (n - 1))) * |s - t| := by ring
      _ = ((n - 1 : ℕ) : ℝ) *
            ((4 * (2 + κ) * ((n : ℝ) ^ 5) * ((1 / 2 : ℝ) ^ (n - 1))) * |s - t|) := by
          simp [Nat.card_Ico]
      _ ≤ (n : ℝ) * ((4 * (2 + κ) * ((n : ℝ) ^ 5) * ((1 / 2 : ℝ) ^ (n - 1))) * |s - t|) := by
          have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : n - 1 ≤ n)
          gcongr
      _ = (4 * (2 + κ) * ((n : ℝ) ^ 6) * ((1 / 2 : ℝ) ^ (n - 1))) * |s - t| := by ring
  have hdiss_diff : |κ * ((n : ℝ) ^ α) * wSinOne κ α n s -
      κ * ((n : ℝ) ^ α) * wSinOne κ α n t| ≤
      (((2 + κ) ^ 2) * ((n : ℝ) ^ 6) * ((1 / 2 : ℝ) ^ (n - 1))) * |s - t| := by
    have hfac : κ * ((n : ℝ) ^ α) * wSinOne κ α n s - κ * ((n : ℝ) ^ α) * wSinOne κ α n t =
        (κ * ((n : ℝ) ^ α)) * (wSinOne κ α n s - wSinOne κ α n t) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (by positivity)]
    have hn_le3 : (n : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith [sq_nonneg (n : ℝ)]
    have hd := abs_wSinOne_sub_le hκ hα1 hn hs ht
    calc (κ * ((n : ℝ) ^ α)) * |wSinOne κ α n s - wSinOne κ α n t|
        ≤ ((2 + κ) * ((n : ℝ) ^ 3)) *
            (((2 + κ) * ((n : ℝ) ^ 3) * ((1 / 2 : ℝ) ^ (n - 1))) * |s - t|) := by
          gcongr
          · linarith
          · exact hn_rpow.trans hn_le3
      _ = (((2 + κ) ^ 2) * ((n : ℝ) ^ 6) * ((1 / 2 : ℝ) ^ (n - 1))) * |s - t| := by ring
  dsimp [wSinOneDeriv]
  have hsplit : (∑ l ∈ Finset.Ico (1 : ℕ) n,
        (l : ℝ) * wSinOne κ α l s * ((n - l : ℕ) : ℝ) * wSinOne κ α (n - l) s -
      κ * ((n : ℝ) ^ α) * wSinOne κ α n s) -
      (∑ l ∈ Finset.Ico (1 : ℕ) n,
        (l : ℝ) * wSinOne κ α l t * ((n - l : ℕ) : ℝ) * wSinOne κ α (n - l) t -
      κ * ((n : ℝ) ^ α) * wSinOne κ α n t) =
      (∑ l ∈ Finset.Ico (1 : ℕ) n,
        (l : ℝ) * wSinOne κ α l s * ((n - l : ℕ) : ℝ) * wSinOne κ α (n - l) s -
      ∑ l ∈ Finset.Ico (1 : ℕ) n,
        (l : ℝ) * wSinOne κ α l t * ((n - l : ℕ) : ℝ) * wSinOne κ α (n - l) t) -
      (κ * ((n : ℝ) ^ α) * wSinOne κ α n s - κ * ((n : ℝ) ^ α) * wSinOne κ α n t) := by ring
  rw [hsplit]
  calc |(∑ l ∈ Finset.Ico (1 : ℕ) n,
          (l : ℝ) * wSinOne κ α l s * ((n - l : ℕ) : ℝ) * wSinOne κ α (n - l) s -
        ∑ l ∈ Finset.Ico (1 : ℕ) n,
          (l : ℝ) * wSinOne κ α l t * ((n - l : ℕ) : ℝ) * wSinOne κ α (n - l) t) -
        (κ * ((n : ℝ) ^ α) * wSinOne κ α n s - κ * ((n : ℝ) ^ α) * wSinOne κ α n t)|
      ≤ |∑ l ∈ Finset.Ico (1 : ℕ) n,
          (l : ℝ) * wSinOne κ α l s * ((n - l : ℕ) : ℝ) * wSinOne κ α (n - l) s -
        ∑ l ∈ Finset.Ico (1 : ℕ) n,
          (l : ℝ) * wSinOne κ α l t * ((n - l : ℕ) : ℝ) * wSinOne κ α (n - l) t| +
        |κ * ((n : ℝ) ^ α) * wSinOne κ α n s - κ * ((n : ℝ) ^ α) * wSinOne κ α n t| :=
        abs_sub _ _
    _ ≤ (4 * (2 + κ) * ((n : ℝ) ^ 6) * ((1 / 2 : ℝ) ^ (n - 1))) * |s - t| +
          (((2 + κ) ^ 2) * ((n : ℝ) ^ 6) * ((1 / 2 : ℝ) ^ (n - 1))) * |s - t| :=
        add_le_add hsum_diff hdiss_diff
    _ ≤ (5 * ((2 + κ) ^ 2) * ((n : ℝ) ^ 6) * ((1 / 2 : ℝ) ^ (n - 1))) * |s - t| := by
        have h2k : 2 + κ ≤ (2 + κ) ^ 2 := by nlinarith
        have hnonneg : 0 ≤ ((n : ℝ) ^ 6) * ((1 / 2 : ℝ) ^ (n - 1)) * |s - t| := by positivity
        nlinarith

theorem abs_wSinOne_taylor_rem_le {κ α : ℝ} (hκ : 0 ≤ κ) (hα1 : α ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) {s t : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) (1 / 16)) (ht : t ∈ Set.Icc (0 : ℝ) (1 / 16)) :
    |wSinOne κ α n s - wSinOne κ α n t - (s - t) * wSinOneDeriv κ α n t| ≤
      (5 * ((2 + κ) ^ 2) * ((n : ℝ) ^ 6) * ((1 / 2 : ℝ) ^ (n - 1))) * |s - t| ^ 2 := by
  let K : ℝ := (5 * ((2 + κ) ^ 2) * ((n : ℝ) ^ 6) * ((1 / 2 : ℝ) ^ (n - 1))) * |s - t|
  let g : ℝ → ℝ := fun r ↦ wSinOne κ α n r - r * wSinOneDeriv κ α n t
  have huIcc_sub : Set.uIcc t s ⊆ Set.Icc (0 : ℝ) (1 / 16) :=
    Set.uIcc_subset_Icc ht hs
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (f' := fun r ↦ wSinOneDeriv κ α n r - wSinOneDeriv κ α n t)
    (s := Set.uIcc t s) (C := K)
    (fun r _ ↦ by
      have hd : HasDerivAt g (wSinOneDeriv κ α n r - wSinOneDeriv κ α n t) r :=
        (wSinOne_hasDerivAt (α := α) hκ hn r).sub
          (((hasDerivAt_id r).mul_const (wSinOneDeriv κ α n t)).congr_deriv (one_mul _))
      exact hd.hasDerivWithinAt)
    (fun r hr ↦ by
      rw [Real.norm_eq_abs]
      have hr_abs : |r - t| ≤ |s - t| := by
        rcases le_total t s with hts | hst
        · rw [Set.uIcc_of_le hts] at hr
          rw [abs_of_nonneg (sub_nonneg.2 hr.1), abs_of_nonneg (sub_nonneg.2 hts)]
          linarith [hr.2]
        · rw [Set.uIcc_of_ge hst] at hr
          rw [abs_of_nonpos (sub_nonpos.2 hr.2), abs_of_nonpos (sub_nonpos.2 hst)]
          linarith [hr.1]
      have hsub_le := abs_wSinOneDeriv_sub_le hκ hα1 hn (huIcc_sub hr) ht
      dsimp [K]
      calc |wSinOneDeriv κ α n r - wSinOneDeriv κ α n t|
          ≤ (5 * ((2 + κ) ^ 2) * ((n : ℝ) ^ 6) * ((1 / 2 : ℝ) ^ (n - 1))) * |r - t| := hsub_le
        _ ≤ (5 * ((2 + κ) ^ 2) * ((n : ℝ) ^ 6) * ((1 / 2 : ℝ) ^ (n - 1))) * |s - t| := by gcongr)
    (convex_uIcc t s) (Set.left_mem_uIcc) (Set.right_mem_uIcc)
  have hdiff_eq : g s - g t =
      wSinOne κ α n s - wSinOne κ α n t - (s - t) * wSinOneDeriv κ α n t := by
    dsimp [g]
    ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hdiff_eq] at hmvt
  calc |wSinOne κ α n s - wSinOne κ α n t - (s - t) * wSinOneDeriv κ α n t|
      ≤ K * |s - t| := hmvt
    _ = (5 * ((2 + κ) ^ 2) * ((n : ℝ) ^ 6) * ((1 / 2 : ℝ) ^ (n - 1))) * |s - t| ^ 2 := by
        dsimp [K]
        ring

theorem summable_weight_natCast_pow_mul_quarter_pow (p d : ℕ) :
    Summable fun k : ℤ ↦
      weight (p : ℝ) k * ((k.natAbs : ℝ) ^ d) * ((1 / 4 : ℝ) ^ (k.natAbs - 1)) := by
  have hnat : Summable fun n : ℕ ↦
      weight (p : ℝ) (n : ℤ) * ((n : ℝ) ^ d) * ((1 / 4 : ℝ) ^ (n - 1)) := by
    have hgeom : Summable fun n : ℕ ↦
        (4 : ℝ) * (((n + 1 : ℕ) : ℝ) ^ (p + d)) * ((1 / 4 : ℝ) ^ n) := by
      have h1 : Summable fun m : ℕ ↦ ((m : ℝ) ^ (p + d)) * ((1 / 4 : ℝ) ^ m) :=
        summable_pow_mul_geometric_of_norm_lt_one (p + d) (by norm_num : ‖(1 / 4 : ℝ)‖ < 1)
      have h2 : Summable fun n : ℕ ↦
          (((n + 1 : ℕ) : ℝ) ^ (p + d)) * ((1 / 4 : ℝ) ^ (n + 1)) :=
        (summable_nat_add_iff 1).2 h1
      refine (h2.mul_left 16).congr fun n ↦ ?_
      rw [pow_succ]
      ring
    refine Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (mul_nonneg (weight_nonneg _ _) (by positivity)) (by positivity))
      (fun n ↦ ?_) hgeom
    rw [weight_def, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n), Real.rpow_natCast]
    have h1 : 1 + (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    have h2 : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hpow : (1 + (n : ℝ)) ^ p * ((n : ℝ) ^ d) ≤ ((n + 1 : ℕ) : ℝ) ^ (p + d) := by
      rw [pow_add]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) h1 p)
        (pow_le_pow_left₀ (Nat.cast_nonneg n) h2 d) (by positivity) (by positivity)
    have hq : ((1 / 4 : ℝ) ^ (n - 1)) ≤ 4 * ((1 / 4 : ℝ) ^ n) := by
      rcases eq_or_ne n 0 with rfl | hn0
      · norm_num
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        simp only [Nat.add_sub_cancel, pow_succ]
        linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) m]
    calc (1 + (n : ℝ)) ^ p * ((n : ℝ) ^ d) * ((1 / 4 : ℝ) ^ (n - 1))
        ≤ (((n + 1 : ℕ) : ℝ) ^ (p + d)) * (4 * ((1 / 4 : ℝ) ^ n)) :=
          mul_le_mul hpow hq (by positivity) (by positivity)
      _ = 4 * (((n + 1 : ℕ) : ℝ) ^ (p + d)) * ((1 / 4 : ℝ) ^ n) := by ring
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨?_, ?_⟩
  · simpa using hnat
  · refine hnat.congr fun n ↦ ?_
    simp [weight_def]

/-- For `κ = 0`, `n ≥ 1`, and `t ≥ 0`, the Duhamel hierarchy satisfies
`catalan (n - 1) * t ^ (n - 1) ≤ (n : ℝ) * wSinOne 0 α n t`. -/
theorem catalan_mul_pow_le_wSinOne_zero_kappa (α : ℝ) :
    ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, 0 ≤ t →
      (catalan (n - 1) : ℝ) * t ^ (n - 1) ≤ (n : ℝ) * wSinOne 0 α n t := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn t ht
    rcases eq_or_lt_of_le hn with rfl | hn2
    · simp [wSinOne_one]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      let N : ℕ := m + 2
      have hN2 : 2 ≤ N := by omega
      rw [wSinOne_add_two]
      simp only [mul_zero, zero_mul, Real.exp_zero, one_mul]
      have hcat_sum : (∑ l ∈ Finset.Ico (1 : ℕ) N,
          (catalan (l - 1) : ℝ) * (catalan (N - l - 1) : ℝ)) =
          (catalan (N - 1) : ℝ) := by
        have hnat : ∑ l ∈ Finset.Ico (1 : ℕ) N, catalan (l - 1) * catalan (N - l - 1) =
            catalan (N - 1) := by
          have hsubN : N - 1 = m + 1 := by omega
          rw [hsubN, catalan_succ]
          refine Finset.sum_bij
            (fun l hl ↦ (⟨l - 1, by rw [Finset.mem_Ico] at hl; dsimp [N] at hl; omega⟩ :
              Fin m.succ))
            (fun _ _ ↦ Finset.mem_univ _)
            (fun l₁ hl₁ l₂ hl₂ h ↦ by
              rw [Finset.mem_Ico] at hl₁ hl₂
              have hv := congrArg Fin.val h
              dsimp at hv
              omega)
            (fun j _ ↦ ⟨j.1 + 1, Finset.mem_Ico.2 ⟨by omega, by dsimp [N]; omega⟩,
              Fin.ext (by simp)⟩)
            (fun l hl ↦ by
              rw [Finset.mem_Ico] at hl
              congr 2
              dsimp [N]
              omega)
        exact_mod_cast hnat
      have hpt : ∀ s ∈ Set.Icc (0 : ℝ) t,
          (catalan (N - 1) : ℝ) * s ^ (N - 2) ≤
            ∑ l ∈ Finset.Ico 1 N,
              (l : ℝ) * wSinOne 0 α l s * ((N - l : ℕ) : ℝ) * wSinOne 0 α (N - l) s := by
        intro s hs
        calc (catalan (N - 1) : ℝ) * s ^ (N - 2)
            = ∑ l ∈ Finset.Ico 1 N,
                ((catalan (l - 1) : ℝ) * s ^ (l - 1)) *
                  ((catalan (N - l - 1) : ℝ) * s ^ (N - l - 1)) := by
              rw [← hcat_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun l hl ↦ ?_
              have hl_lt : l < N := (Finset.mem_Ico.1 hl).2
              have hl_ge : 1 ≤ l := (Finset.mem_Ico.1 hl).1
              have hexp : (l - 1) + (N - l - 1) = N - 2 := by omega
              rw [← hexp, pow_add]
              ring
          _ ≤ ∑ l ∈ Finset.Ico 1 N,
                ((l : ℝ) * wSinOne 0 α l s) * (((N - l : ℕ) : ℝ) * wSinOne 0 α (N - l) s) := by
              refine Finset.sum_le_sum fun l hl ↦ ?_
              have hl_lt : l < N := (Finset.mem_Ico.1 hl).2
              have hl_ge : 1 ≤ l := (Finset.mem_Ico.1 hl).1
              have hm_lt : N - l < N := by omega
              have hm_ge : 1 ≤ N - l := by omega
              have h1 := ih l hl_lt hl_ge s hs.1
              have h2 := ih (N - l) hm_lt hm_ge s hs.1
              have hs0 := hs.1
              exact mul_le_mul h1 h2 (by positivity) ((by positivity :
                0 ≤ (catalan (l - 1) : ℝ) * s ^ (l - 1)).trans h1)
          _ = ∑ l ∈ Finset.Ico 1 N,
                (l : ℝ) * wSinOne 0 α l s * ((N - l : ℕ) : ℝ) * wSinOne 0 α (N - l) s := by
              refine Finset.sum_congr rfl fun _ _ ↦ by ring
      have hint_cont : Continuous fun s : ℝ ↦
          ∑ l ∈ Finset.Ico 1 N,
            (l : ℝ) * wSinOne 0 α l s * ((N - l : ℕ) : ℝ) * wSinOne 0 α (N - l) s := by
        refine continuous_sum_finset fun l hl ↦ ?_
        have hl_lt : l < N := (Finset.mem_Ico.1 hl).2
        have hl_ge : 1 ≤ l := (Finset.mem_Ico.1 hl).1
        have hm_ge : 1 ≤ N - l := by omega
        exact (((continuous_const.mul (wSinOne_continuous_and_catalan_bound le_rfl l hl_ge).1).mul
          continuous_const).mul (wSinOne_continuous_and_catalan_bound le_rfl (N - l) hm_ge).1)
      have hint_ge := intervalIntegral.integral_mono_on ht
        (Continuous.intervalIntegrable (by fun_prop) 0 t)
        (hint_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 t) hpt
      rw [intervalIntegral.integral_const_mul] at hint_ge
      have hint_eval : ∫ s in (0 : ℝ)..t, s ^ (N - 2) =
          (t ^ (N - 1)) / ((N - 1 : ℕ) : ℝ) := by
        let F : ℝ → ℝ := fun r ↦ (r ^ (N - 1)) / ((N - 1 : ℕ) : ℝ)
        have hNm1 : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 1)
        have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) t, HasDerivAt F (r ^ (N - 2)) r := by
          intro r _
          dsimp [F]
          refine (((hasDerivAt_id r).pow (N - 1)).div_const ((N - 1 : ℕ) : ℝ)).congr_deriv ?_
          have hsub : N - 1 - 1 = N - 2 := by omega
          rw [hsub]
          simp only [id_eq]
          field_simp [hNm1.ne']
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          (Continuous.intervalIntegrable (by fun_prop) 0 t)
        have hF0 : F 0 = 0 := by
          dsimp [F]
          have hne : N - 1 ≠ 0 := by omega
          simp [hne]
        rw [hftc, hF0, sub_zero]
      rw [hint_eval] at hint_ge
      have hNm1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 1)
      have hNm1_le : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
      have hcat_nonneg : 0 ≤ (catalan (N - 1) : ℝ) * t ^ (N - 1) := by positivity
      calc (catalan (N - 1) : ℝ) * t ^ (N - 1)
          = ((N - 1 : ℕ) : ℝ) * ((catalan (N - 1) : ℝ) * (t ^ (N - 1) / ((N - 1 : ℕ) : ℝ))) := by
              field_simp [hNm1_pos.ne']
        _ ≤ (N : ℝ) * ((catalan (N - 1) : ℝ) * (t ^ (N - 1) / ((N - 1 : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_right hNm1_le (by positivity)
        _ ≤ (N : ℝ) * ∫ s in (0 : ℝ)..t,
              ∑ l ∈ Finset.Ico 1 N,
                (l : ℝ) * wSinOne 0 α l s * ((N - l : ℕ) : ℝ) * wSinOne 0 α (N - l) s := by
              gcongr

/-- Lower bound `(4 : ℝ) ^ m ≤ (catalan m : ℝ) * (((2 * m + 1) * (m + 1) : ℕ) : ℝ)` for Catalan
numbers. -/
theorem four_pow_le_catalan_mul (m : ℕ) :
    (4 : ℝ) ^ m ≤ (catalan m : ℝ) * (((2 * m + 1) * (m + 1) : ℕ) : ℝ) := by
  have hnat : 4 ^ m ≤ catalan m * ((2 * m + 1) * (m + 1)) := by
    have hsum : ∑ k ∈ Finset.range (2 * m + 1), (2 * m).choose k = 2 ^ (2 * m) :=
      Nat.sum_range_choose (2 * m)
    have hle : ∑ k ∈ Finset.range (2 * m + 1), (2 * m).choose k ≤
        ∑ _k ∈ Finset.range (2 * m + 1), Nat.centralBinom m :=
      Finset.sum_le_sum fun k _ ↦ by
        simpa [Nat.centralBinom] using Nat.choose_le_middle k (2 * m)
    rw [hsum, Finset.sum_const, Finset.card_range, smul_eq_mul] at hle
    have h4 : 4 ^ m = 2 ^ (2 * m) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm]
    have hdvd : (m + 1) ∣ Nat.centralBinom m := Nat.succ_dvd_centralBinom m
    have hcat : (m + 1) * catalan m = Nat.centralBinom m := by
      rw [catalan_eq_centralBinom_div]
      exact Nat.mul_div_cancel' hdvd
    calc 4 ^ m = 2 ^ (2 * m) := h4
      _ ≤ (2 * m + 1) * Nat.centralBinom m := hle
      _ = (2 * m + 1) * ((m + 1) * catalan m) := by rw [← hcat]
      _ = catalan m * ((2 * m + 1) * (m + 1)) := by ring
  exact_mod_cast hnat

end Papers.arxiv_2108_11741
