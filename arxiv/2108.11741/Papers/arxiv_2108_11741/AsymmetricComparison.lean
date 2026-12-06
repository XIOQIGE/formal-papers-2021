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

public import Papers.arxiv_2108_11741.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Asymmetric Mode Comparison and Pre-`1/κ` Divergence Witness

This module formalizes Remark 4.1 (Eq. (4.12)–Eq. (4.14)) of Zhang, Xu, and Li, proving
the AM--GM symmetrization inequality for asymmetric quadratic mode interactions, an inductive
comparison principle for triangular ODE systems, and finite-time `ℓ²` blow-up for both the
symmetrized system (Eq. (4.14)) and the asymmetric system (Eq. (4.12)). It also establishes
the strict pre-`1/κ` divergence bound showing that for `0 < κ < 2 δ / (2 e - 1)` there exists
`t₀ ∈ (0, 1 / κ)` at which `(1 / 2 + δ t₀) e^{-κ t₀} > 1`.

## Main declarations

* `Papers.arxiv_2108_11741.sum_nat_mul_ge_sum_sqrt_mul_sqrt`: AM--GM symmetrization bound
  `∑_{l=1}^{n-1} l w_l w_{n-l} ≥ ∑_{l=1}^{n-1} √l w_l √(n - l) w_{n-l}` (Eq. (4.13)).
* `Papers.arxiv_2108_11741.triangular_ode_comparison`: inductive positivity and comparison
  `0 ≤ w̃_n(t) ≤ w_n(t)` between solutions of Eq. (4.14) and Eq. (4.12).
* `Papers.arxiv_2108_11741.symmetrized_mode_lower_bound`,
  `Papers.arxiv_2108_11741.asymmetric_ode_finite_time_blowup`: inductive lower bound and
  finite-time `ℓ²` divergence for Eq. (4.14) and Eq. (4.12).
* `Papers.arxiv_2108_11741.exists_growth_factor_gt_one_lt_inv_kappa`: witness `t₀ ∈ (0, 1 / κ)`
  with `(1 / 2 + δ t₀) e^{-κ t₀} > 1` when `0 < κ < 2 δ / (2 e - 1)`.
* `Papers.arxiv_2108_11741.wAsym`, `Papers.arxiv_2108_11741.wSymm`,
  `Papers.arxiv_2108_11741.exists_isAsymmetricDuhamel`,
  `Papers.arxiv_2108_11741.exists_isSymmetrizedDuhamel`,
  `Papers.arxiv_2108_11741.remark41_blowup_witness`: constructive triangular Duhamel sequences
  and unconditional joint Remark 4.1 witness.

## Source correspondence

* `main.tex`:
  - Remark 4.1 (Eq. (4.12), Eq. (4.13), Eq. (4.14), `main.tex:431–452`):
    `Papers.arxiv_2108_11741.sum_nat_mul_ge_sum_sqrt_mul_sqrt`,
    `Papers.arxiv_2108_11741.triangular_ode_comparison`,
    `Papers.arxiv_2108_11741.symmetrized_mode_lower_bound`,
    `Papers.arxiv_2108_11741.asymmetric_ode_finite_time_blowup`.
  - Theorems 2.3 & 2.4 (`T₂ = 1 / κ`, lines 184–196, 391):
    `Papers.arxiv_2108_11741.exists_growth_factor_gt_one_lt_inv_kappa`.

## Formalization Notes

* Theorems 2.3 and 2.4 state that the solution blows up at `T₂ = 1 / κ` (`‖u(t, ·)‖_{L²} → ∞` as
  `t → 1 / κ`). Because `(1 / 2 + δ / κ) e^{-1} > 1` strictly for `0 < κ < 2 δ / (2 e - 1)`,
  continuity yields `t₀ < 1 / κ` where `(1 / 2 + δ t₀) e^{-κ t₀} > 1` and the `L²` lower-bound
  series already diverges before `1 / κ`; see `exists_growth_factor_gt_one_lt_inv_kappa`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Topology Real

namespace Papers.arxiv_2108_11741

/-- Reflection involution on `Finset.Ico 1 n` sending `l` to `n - l`. -/
private lemma sum_Ico_reflect_sub (n : ℕ) (f : ℕ → ℝ) :
    ∑ l ∈ Finset.Ico 1 n, f (n - l) = ∑ l ∈ Finset.Ico 1 n, f l := by
  refine Finset.sum_bij (fun l _ ↦ n - l) ?_ ?_ ?_ ?_
  · intro l hl
    rw [Finset.mem_Ico] at hl ⊢
    omega
  · intro l₁ hl₁ l₂ hl₂ h
    rw [Finset.mem_Ico] at hl₁ hl₂
    omega
  · intro m hm
    rw [Finset.mem_Ico] at hm
    refine ⟨n - m, Finset.mem_Ico.2 ⟨by omega, by omega⟩, by omega⟩
  · intro _ _
    rfl

/-- AM--GM symmetrization inequality (Eq. (4.13) in Remark 4.1): for `w_1, ..., w_{n-1} ≥ 0`,
`∑_{l=1}^{n-1} l w_l w_{n-l} ≥ ∑_{l=1}^{n-1} √l w_l √(n - l) w_{n-l}`. -/
theorem sum_nat_mul_ge_sum_sqrt_mul_sqrt (n : ℕ) (w : ℕ → ℝ)
    (hw : ∀ l ∈ Finset.Ico 1 n, 0 ≤ w l) :
    ∑ l ∈ Finset.Ico 1 n, Real.sqrt (l : ℝ) * w l * Real.sqrt ((n - l : ℕ) : ℝ) * w (n - l) ≤
      ∑ l ∈ Finset.Ico 1 n, (l : ℝ) * w l * w (n - l) := by
  have href : ∑ l ∈ Finset.Ico 1 n, (l : ℝ) * w l * w (n - l) =
      ∑ l ∈ Finset.Ico 1 n, ((n - l : ℕ) : ℝ) * w (n - l) * w l := by
    rw [← sum_Ico_reflect_sub n (fun l ↦ (l : ℝ) * w l * w (n - l))]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hle : l ≤ n := (Finset.mem_Ico.1 hl).2.le
    rw [Nat.sub_sub_self hle]
  suffices h2 :
      2 * ∑ l ∈ Finset.Ico 1 n,
          Real.sqrt (l : ℝ) * w l * Real.sqrt ((n - l : ℕ) : ℝ) * w (n - l) ≤
        2 * ∑ l ∈ Finset.Ico 1 n, (l : ℝ) * w l * w (n - l) by linarith
  calc 2 * ∑ l ∈ Finset.Ico 1 n,
          Real.sqrt (l : ℝ) * w l * Real.sqrt ((n - l : ℕ) : ℝ) * w (n - l)
      = ∑ l ∈ Finset.Ico 1 n,
          2 * (Real.sqrt (l : ℝ) * w l * Real.sqrt ((n - l : ℕ) : ℝ) * w (n - l)) := by
        rw [Finset.mul_sum]
    _ ≤ ∑ l ∈ Finset.Ico 1 n,
          ((l : ℝ) * w l * w (n - l) + ((n - l : ℕ) : ℝ) * w (n - l) * w l) := by
        refine Finset.sum_le_sum fun l hl ↦ ?_
        have hwl : 0 ≤ w l := hw l hl
        have hwm : 0 ≤ w (n - l) := by
          apply hw
          rw [Finset.mem_Ico] at hl ⊢
          omega
        have hsl : Real.sqrt (l : ℝ) ^ 2 = (l : ℝ) := Real.sq_sqrt (Nat.cast_nonneg l)
        have hsm : Real.sqrt ((n - l : ℕ) : ℝ) ^ 2 = ((n - l : ℕ) : ℝ) :=
          Real.sq_sqrt (Nat.cast_nonneg (n - l))
        have hsq : 0 ≤ (Real.sqrt (l : ℝ) - Real.sqrt ((n - l : ℕ) : ℝ)) ^ 2 := sq_nonneg _
        have hamgm : 2 * (Real.sqrt (l : ℝ) * Real.sqrt ((n - l : ℕ) : ℝ)) ≤
            (l : ℝ) + ((n - l : ℕ) : ℝ) := by
          nlinarith [hsl, hsm, hsq]
        have hprod : 0 ≤ w l * w (n - l) := mul_nonneg hwl hwm
        calc 2 * (Real.sqrt (l : ℝ) * w l * Real.sqrt ((n - l : ℕ) : ℝ) * w (n - l))
            = (2 * (Real.sqrt (l : ℝ) * Real.sqrt ((n - l : ℕ) : ℝ))) *
                (w l * w (n - l)) := by ring
          _ ≤ ((l : ℝ) + ((n - l : ℕ) : ℝ)) * (w l * w (n - l)) :=
              mul_le_mul_of_nonneg_right hamgm hprod
          _ = (l : ℝ) * w l * w (n - l) + ((n - l : ℕ) : ℝ) * w (n - l) * w l := by ring
    _ = ∑ l ∈ Finset.Ico 1 n, (l : ℝ) * w l * w (n - l) +
          ∑ l ∈ Finset.Ico 1 n, ((n - l : ℕ) : ℝ) * w (n - l) * w l := Finset.sum_add_distrib
    _ = 2 * ∑ l ∈ Finset.Ico 1 n, (l : ℝ) * w l * w (n - l) := by
        rw [← href]
        ring

/-- Duhamel solution predicate on `[0, T]` for the asymmetric ODE system (Eq. (4.12)):
`w_n(t) = w_n(0) e^{-n^α κ t} +`
`e^{-n^α κ t} ∫_0^t e^{n^α κ s} ∑_{l=1}^{n-1} l w_l(s) w_{n-l}(s) ds`. -/
def IsAsymmetricDuhamel (κ α : ℝ) (T : ℝ) (w : ℕ → ℝ → ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ContinuousOn (w n) (Set.Icc 0 T) ∧
      ∀ t ∈ Set.Icc 0 T,
        w n t =
          w n 0 * Real.exp (-((n : ℝ) ^ α) * κ * t) +
            Real.exp (-((n : ℝ) ^ α) * κ * t) *
              ∫ s in (0 : ℝ)..t,
                Real.exp (((n : ℝ) ^ α) * κ * s) *
                  ∑ l ∈ Finset.Ico 1 n, (l : ℝ) * w l s * w (n - l) s

/-- Duhamel solution predicate on `[0, T]` for the symmetrized ODE system (Eq. (4.14)):
`w̃_n(t) = w̃_n(0) e^{-n^α κ t} +`
`e^{-n^α κ t} ∫_0^t e^{n^α κ s} ∑_{l=1}^{n-1} √l w̃_l(s) √(n - l) w̃_{n-l}(s) ds`. -/
def IsSymmetrizedDuhamel (κ α : ℝ) (T : ℝ) (w : ℕ → ℝ → ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ContinuousOn (w n) (Set.Icc 0 T) ∧
      ∀ t ∈ Set.Icc 0 T,
        w n t =
          w n 0 * Real.exp (-((n : ℝ) ^ α) * κ * t) +
            Real.exp (-((n : ℝ) ^ α) * κ * t) *
              ∫ s in (0 : ℝ)..t,
                Real.exp (((n : ℝ) ^ α) * κ * s) *
                  ∑ l ∈ Finset.Ico 1 n,
                    Real.sqrt (l : ℝ) * w l s * Real.sqrt ((n - l : ℕ) : ℝ) * w (n - l) s

/-- Comparison principle for Remark 4.1 (Eq. (4.12) vs Eq. (4.14)):
if `0 ≤ w̃_n(0) ≤ w_n(0)` for all `n ≥ 1`, then `0 ≤ w̃_n(t) ≤ w_n(t)` for all `n ≥ 1` and
`t ∈ [0, T]`. -/
theorem triangular_ode_comparison {κ α T : ℝ} {w wSym : ℕ → ℝ → ℝ}
    (hw : IsAsymmetricDuhamel κ α T w) (hwSym : IsSymmetrizedDuhamel κ α T wSym)
    (hinit : ∀ n : ℕ, 1 ≤ n → 0 ≤ wSym n 0 ∧ wSym n 0 ≤ w n 0) :
    ∀ n : ℕ, 1 ≤ n → ∀ t ∈ Set.Icc 0 T, 0 ≤ wSym n t ∧ wSym n t ≤ w n t := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn t ht
    obtain ⟨hcont_w, heq_w⟩ := hw n hn
    obtain ⟨hcont_s, heq_s⟩ := hwSym n hn
    have h0_s : 0 ≤ wSym n 0 := (hinit n hn).1
    have h0_le : wSym n 0 ≤ w n 0 := (hinit n hn).2
    have hquad_nonneg : ∀ s ∈ Set.Icc (0 : ℝ) t,
        0 ≤ Real.exp (((n : ℝ) ^ α) * κ * s) *
          ∑ l ∈ Finset.Ico 1 n,
            Real.sqrt (l : ℝ) * wSym l s * Real.sqrt ((n - l : ℕ) : ℝ) * wSym (n - l) s := by
      intro s hs
      have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      refine mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun l hl ↦ ?_)
      have hl_lt : l < n := (Finset.mem_Ico.1 hl).2
      have hl_ge : 1 ≤ l := (Finset.mem_Ico.1 hl).1
      have hm_lt : n - l < n := by omega
      have hm_ge : 1 ≤ n - l := by omega
      have hwl : 0 ≤ wSym l s := (ih l hl_lt hl_ge s hsT).1
      have hwm : 0 ≤ wSym (n - l) s := (ih (n - l) hm_lt hm_ge s hsT).1
      have h1 : 0 ≤ Real.sqrt (l : ℝ) * wSym l s := mul_nonneg (Real.sqrt_nonneg _) hwl
      have h2 : 0 ≤ Real.sqrt ((n - l : ℕ) : ℝ) * wSym (n - l) s :=
        mul_nonneg (Real.sqrt_nonneg _) hwm
      calc 0 ≤ (Real.sqrt (l : ℝ) * wSym l s) *
              (Real.sqrt ((n - l : ℕ) : ℝ) * wSym (n - l) s) := mul_nonneg h1 h2
        _ = Real.sqrt (l : ℝ) * wSym l s *
              Real.sqrt ((n - l : ℕ) : ℝ) * wSym (n - l) s := by ring
    have hquad_le : ∀ s ∈ Set.Icc (0 : ℝ) t,
        Real.exp (((n : ℝ) ^ α) * κ * s) *
          ∑ l ∈ Finset.Ico 1 n,
            Real.sqrt (l : ℝ) * wSym l s * Real.sqrt ((n - l : ℕ) : ℝ) * wSym (n - l) s ≤
        Real.exp (((n : ℝ) ^ α) * κ * s) *
          ∑ l ∈ Finset.Ico 1 n, (l : ℝ) * w l s * w (n - l) s := by
      intro s hs
      have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      calc ∑ l ∈ Finset.Ico 1 n,
              Real.sqrt (l : ℝ) * wSym l s * Real.sqrt ((n - l : ℕ) : ℝ) * wSym (n - l) s
          ≤ ∑ l ∈ Finset.Ico 1 n, (l : ℝ) * wSym l s * wSym (n - l) s := by
            refine sum_nat_mul_ge_sum_sqrt_mul_sqrt n (fun m ↦ wSym m s) fun l hl ↦ ?_
            exact (ih l (Finset.mem_Ico.1 hl).2 (Finset.mem_Ico.1 hl).1 s hsT).1
        _ ≤ ∑ l ∈ Finset.Ico 1 n, (l : ℝ) * w l s * w (n - l) s := by
            refine Finset.sum_le_sum fun l hl ↦ ?_
            have hl_lt : l < n := (Finset.mem_Ico.1 hl).2
            have hl_ge : 1 ≤ l := (Finset.mem_Ico.1 hl).1
            have hm_lt : n - l < n := by omega
            have hm_ge : 1 ≤ n - l := by omega
            obtain ⟨hwl0, hwl⟩ := ih l hl_lt hl_ge s hsT
            obtain ⟨hwm0, hwm⟩ := ih (n - l) hm_lt hm_ge s hsT
            have hprod : wSym l s * wSym (n - l) s ≤ w l s * w (n - l) s :=
              mul_le_mul hwl hwm hwm0 (hwl0.trans hwl)
            calc (l : ℝ) * wSym l s * wSym (n - l) s
                = (l : ℝ) * (wSym l s * wSym (n - l) s) := by ring
              _ ≤ (l : ℝ) * (w l s * w (n - l) s) :=
                  mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg l)
              _ = (l : ℝ) * w l s * w (n - l) s := by ring
    have hsum_cont : ∀ (S : Finset ℕ) (f : ℕ → ℝ → ℝ),
        (∀ l ∈ S, ContinuousOn (f l) (Set.Icc 0 t)) →
        ContinuousOn (fun s ↦ ∑ l ∈ S, f l s) (Set.Icc 0 t) := by
      intro S f hf
      induction S using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | @insert a S ha ihS =>
        simp only [Finset.sum_insert ha]
        exact (hf a (Finset.mem_insert_self a S)).add
          (ihS fun l hl ↦ hf l (Finset.mem_insert_of_mem hl))
    have hint_s_cont : ContinuousOn (fun s ↦ Real.exp (((n : ℝ) ^ α) * κ * s) *
        ∑ l ∈ Finset.Ico 1 n,
          Real.sqrt (l : ℝ) * wSym l s * Real.sqrt ((n - l : ℕ) : ℝ) * wSym (n - l) s)
        (Set.Icc 0 t) := by
      refine ContinuousOn.mul (by fun_prop) (hsum_cont _ _ fun l hl ↦ ?_)
      have hl_ge : 1 ≤ l := (Finset.mem_Ico.1 hl).1
      have hm_ge : 1 ≤ n - l := by
        have := (Finset.mem_Ico.1 hl).2
        omega
      have hsub : Set.Icc (0 : ℝ) t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
      exact (((continuousOn_const.mul ((hwSym l hl_ge).1.mono hsub)).mul continuousOn_const).mul
        ((hwSym (n - l) hm_ge).1.mono hsub))
    have hint_w_cont : ContinuousOn (fun s ↦ Real.exp (((n : ℝ) ^ α) * κ * s) *
        ∑ l ∈ Finset.Ico 1 n, (l : ℝ) * w l s * w (n - l) s) (Set.Icc 0 t) := by
      refine ContinuousOn.mul (by fun_prop) (hsum_cont _ _ fun l hl ↦ ?_)
      have hl_ge : 1 ≤ l := (Finset.mem_Ico.1 hl).1
      have hm_ge : 1 ≤ n - l := by
        have := (Finset.mem_Ico.1 hl).2
        omega
      have hsub : Set.Icc (0 : ℝ) t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
      exact ((continuousOn_const.mul ((hw l hl_ge).1.mono hsub)).mul
        ((hw (n - l) hm_ge).1.mono hsub))
    have hint_nonneg : 0 ≤ ∫ s in (0 : ℝ)..t, Real.exp (((n : ℝ) ^ α) * κ * s) *
        ∑ l ∈ Finset.Ico 1 n,
          Real.sqrt (l : ℝ) * wSym l s * Real.sqrt ((n - l : ℕ) : ℝ) * wSym (n - l) s :=
      intervalIntegral.integral_nonneg ht.1 hquad_nonneg
    have hint_le :
        (∫ s in (0 : ℝ)..t, Real.exp (((n : ℝ) ^ α) * κ * s) *
          ∑ l ∈ Finset.Ico 1 n,
            Real.sqrt (l : ℝ) * wSym l s * Real.sqrt ((n - l : ℕ) : ℝ) * wSym (n - l) s) ≤
        ∫ s in (0 : ℝ)..t, Real.exp (((n : ℝ) ^ α) * κ * s) *
          ∑ l ∈ Finset.Ico 1 n, (l : ℝ) * w l s * w (n - l) s :=
      intervalIntegral.integral_mono_on ht.1
        ((Set.uIcc_of_le ht.1 ▸ hint_s_cont).intervalIntegrable)
        ((Set.uIcc_of_le ht.1 ▸ hint_w_cont).intervalIntegrable) hquad_le
    refine ⟨?_, ?_⟩
    · rw [heq_s t ht]
      exact add_nonneg (mul_nonneg h0_s (Real.exp_pos _).le)
        (mul_nonneg (Real.exp_pos _).le hint_nonneg)
    · rw [heq_s t ht, heq_w t ht]
      exact add_le_add
        (mul_le_mul_of_nonneg_right h0_le (Real.exp_pos _).le)
        (mul_le_mul_of_nonneg_left hint_le (Real.exp_pos _).le)

/-- Strict pre-`1/κ` divergence witness for Theorems 2.3 and 2.4: for every
`0 < κ < 2 δ / (2 e - 1)`, we have `(1 / 2 + δ / κ) e^{-1} > 1`, and there exists `t₀ ∈ (0, 1 / κ)`
such that `(1 / 2 + δ t₀) e^{-κ t₀} > 1`. -/
theorem exists_growth_factor_gt_one_lt_inv_kappa {δ κ : ℝ} (hκ : 0 < κ)
    (hκ_lt : κ < 2 * δ / (2 * Real.exp 1 - 1)) :
    1 < (1 / 2 + δ * (1 / κ)) * Real.exp (-κ * (1 / κ)) ∧
      ∃ t₀ ∈ Set.Ioo (0 : ℝ) (1 / κ), 1 < (1 / 2 + δ * t₀) * Real.exp (-κ * t₀) := by
  have he_gt : (2 : ℝ) < Real.exp 1 := by
    have h1 := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    linarith
  have hdenom : 0 < 2 * Real.exp 1 - 1 := by linarith
  have hratio : 2 * Real.exp 1 - 1 < 2 * δ / κ := by
    rw [lt_div_iff₀ hκ]
    rw [lt_div_iff₀ hdenom] at hκ_lt
    linarith
  have hat_end : 1 < (1 / 2 + δ * (1 / κ)) * Real.exp (-κ * (1 / κ)) := by
    have hcancel : -κ * (1 / κ) = -1 := by field_simp [hκ.ne']
    rw [hcancel, Real.exp_neg, ← div_eq_mul_inv, one_lt_div (Real.exp_pos 1)]
    have hδκ : δ * (1 / κ) = δ / κ := by ring
    have h2 : 2 * δ / κ = 2 * (δ / κ) := by ring
    rw [hδκ]
    linarith
  refine ⟨hat_end, ?_⟩
  let g : ℝ → ℝ := fun t ↦ (1 / 2 + δ * t) * Real.exp (-κ * t)
  have hg_cont : Continuous g := by fun_prop
  have hnhds : ∀ᶠ t in 𝓝 (1 / κ), 1 < g t := hg_cont.continuousAt.eventually (lt_mem_nhds hat_end)
  have hioo : Set.Ioo (0 : ℝ) (1 / κ) ∈ 𝓝[<] (1 / κ) := Ioo_mem_nhdsLT (div_pos one_pos hκ)
  obtain ⟨t₀, ht₀_gt, ht₀_mem⟩ := (Filter.Eventually.and (nhdsWithin_le_nhds hnhds) hioo).exists
  exact ⟨t₀, ht₀_mem, ht₀_gt⟩

/-- Elementary integral lower bound `(1/2 + δ t)^{n-1} ≤ 1 + δ (n - 1) ∫_0^t (1/2 + δ s)^{n-2} ds`
for `n ≥ 2` and `t ≥ 0`. -/
private lemma one_add_integral_pow_ge_aux {δ t : ℝ} {n : ℕ} (hn : 2 ≤ n) :
    (1 / 2 + δ * t) ^ (n - 1) ≤
      1 + δ * ((n - 1 : ℕ) : ℝ) * ∫ s in (0 : ℝ)..t, (1 / 2 + δ * s) ^ (n - 2) := by
  let f : ℝ → ℝ := fun s ↦ (1 / 2 + δ * s) ^ (n - 1)
  let f' : ℝ → ℝ := fun s ↦ δ * ((n - 1 : ℕ) : ℝ) * (1 / 2 + δ * s) ^ (n - 2)
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt f (f' s) s := by
    intro s _
    have hlin : HasDerivAt (fun r : ℝ ↦ 1 / 2 + δ * r) δ s := by
      simpa using ((hasDerivAt_id s).const_mul δ).const_add (1 / 2 : ℝ)
    have hpow := hlin.pow (n - 1)
    have hsub : n - 1 - 1 = n - 2 := by omega
    rw [hsub] at hpow
    convert hpow using 1
    dsimp [f']
    ring
  have hcont : Continuous f' := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 t)
  have hf0 : f 0 = (1 / 2 : ℝ) ^ (n - 1) := by simp [f]
  have hf0_le : f 0 ≤ 1 := by
    rw [hf0]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hft : f t = f 0 + ∫ s in (0 : ℝ)..t, f' s := by linarith [hftc]
  have hint_eq : ∫ s in (0 : ℝ)..t, f' s =
      δ * ((n - 1 : ℕ) : ℝ) * ∫ s in (0 : ℝ)..t, (1 / 2 + δ * s) ^ (n - 2) := by
    dsimp [f']
    rw [intervalIntegral.integral_const_mul]
  change f t ≤ _
  linarith

/-- Inductive mode lower bound for the symmetrized ODE system Eq. (4.14) (Remark 4.1):
if `0 ≤ κ`, `α ≤ 1`, and `wSym n 0 ≥ 2 δ / n` for all `n ≥ 1`, then
`wSym n t ≥ (δ / n) (1/2 + δ t)^{n - 1} e^{-n κ t}` for all `n ≥ 1` and `t ∈ [0, T]`. -/
theorem symmetrized_mode_lower_bound {κ α δ T : ℝ} (hκ : 0 ≤ κ) (hδ : 0 < δ)
    (hα1 : α ≤ 1) {wSym : ℕ → ℝ → ℝ} (hwSym : IsSymmetrizedDuhamel κ α T wSym)
    (hinit : ∀ n : ℕ, 1 ≤ n → 2 * δ / (n : ℝ) ≤ wSym n 0) :
    ∀ n : ℕ, 1 ≤ n → ∀ t ∈ Set.Icc 0 T,
      (δ / (n : ℝ)) * (1 / 2 + δ * t) ^ (n - 1) * Real.exp (-(n : ℝ) * κ * t) ≤
        wSym n t := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn t ht
    obtain ⟨_, heq⟩ := hwSym n hn
    rw [heq t ht]
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_rpow_le : (n : ℝ) ^ α ≤ (n : ℝ) := by
      calc (n : ℝ) ^ α ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 hα1
        _ = (n : ℝ) := Real.rpow_one _
    have hexp_init : Real.exp (-(n : ℝ) * κ * t) ≤ Real.exp (-((n : ℝ) ^ α) * κ * t) := by
      apply Real.exp_le_exp.2
      have hmul : ((n : ℝ) ^ α) * (κ * t) ≤ (n : ℝ) * (κ * t) :=
        mul_le_mul_of_nonneg_right hn_rpow_le (mul_nonneg hκ ht.1)
      linarith
    have hinit_ge : (δ / (n : ℝ)) * Real.exp (-(n : ℝ) * κ * t) ≤
        wSym n 0 * Real.exp (-((n : ℝ) ^ α) * κ * t) := by
      have h1 : δ / (n : ℝ) ≤ wSym n 0 := by
        have hpos_term : 0 ≤ δ / (n : ℝ) := div_nonneg hδ.le hn0.le
        have h2 : 2 * δ / (n : ℝ) = 2 * (δ / (n : ℝ)) := by ring
        linarith [hinit n hn]
      have hw0_nonneg : 0 ≤ wSym n 0 := (div_nonneg hδ.le hn0.le).trans h1
      calc (δ / (n : ℝ)) * Real.exp (-(n : ℝ) * κ * t)
          ≤ wSym n 0 * Real.exp (-(n : ℝ) * κ * t) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ ≤ wSym n 0 * Real.exp (-((n : ℝ) ^ α) * κ * t) :=
            mul_le_mul_of_nonneg_left hexp_init hw0_nonneg
    rcases eq_or_lt_of_le hn with rfl | hn2
    · simp only [Nat.cast_one, div_one, Nat.sub_self, pow_zero,
        Finset.Ico_self, Finset.sum_empty, mul_zero, intervalIntegral.integral_zero,
        add_zero] at hinit_ge ⊢
      simpa using hinit_ge
    · have hsub : Set.Icc (0 : ℝ) t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
      have hpt : ∀ s ∈ Set.Icc (0 : ℝ) t,
          (δ ^ 2 * (((n - 1 : ℕ) : ℝ) / (n : ℝ))) *
            Real.exp ((((n : ℝ) ^ α) - (n : ℝ)) * κ * s) * (1 / 2 + δ * s) ^ (n - 2) ≤
          Real.exp (((n : ℝ) ^ α) * κ * s) *
            ∑ l ∈ Finset.Ico 1 n,
              Real.sqrt (l : ℝ) * wSym l s * Real.sqrt ((n - l : ℕ) : ℝ) * wSym (n - l) s := by
        intro s hs
        have hsT : s ∈ Set.Icc 0 T := hsub hs
        have hbase_s : 0 ≤ 1 / 2 + δ * s := by nlinarith [hs.1]
        have hexp_s : Real.exp ((((n : ℝ) ^ α) - (n : ℝ)) * κ * s) =
            Real.exp (((n : ℝ) ^ α) * κ * s) * Real.exp (-(n : ℝ) * κ * s) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [hexp_s]
        have hterm_ge : ∀ l ∈ Finset.Ico 1 n,
            (δ ^ 2 / (n : ℝ)) * Real.exp (-(n : ℝ) * κ * s) * (1 / 2 + δ * s) ^ (n - 2) ≤
              Real.sqrt (l : ℝ) * wSym l s *
                Real.sqrt ((n - l : ℕ) : ℝ) * wSym (n - l) s := by
          intro l hl
          have hl_ge : 1 ≤ l := (Finset.mem_Ico.1 hl).1
          have hl_lt : l < n := (Finset.mem_Ico.1 hl).2
          have hm_ge : 1 ≤ n - l := by omega
          have hm_lt : n - l < n := by omega
          have hl0 : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
          have hm0 : (0 : ℝ) < ((n - l : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - l)
          have h1 := ih l hl_lt hl_ge s hsT
          have h2 := ih (n - l) hm_lt hm_ge s hsT
          have h1' : Real.sqrt (l : ℝ) *
              ((δ / (l : ℝ)) * (1 / 2 + δ * s) ^ (l - 1) * Real.exp (-(l : ℝ) * κ * s)) ≤
              Real.sqrt (l : ℝ) * wSym l s :=
            mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
          have h2' : Real.sqrt ((n - l : ℕ) : ℝ) *
              ((δ / ((n - l : ℕ) : ℝ)) * (1 / 2 + δ * s) ^ (n - l - 1) *
                Real.exp (-((n - l : ℕ) : ℝ) * κ * s)) ≤
              Real.sqrt ((n - l : ℕ) : ℝ) * wSym (n - l) s :=
            mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
          have h1_nonneg : 0 ≤ Real.sqrt (l : ℝ) *
              ((δ / (l : ℝ)) * (1 / 2 + δ * s) ^ (l - 1) * Real.exp (-(l : ℝ) * κ * s)) := by
            positivity
          have h2_nonneg : 0 ≤ Real.sqrt ((n - l : ℕ) : ℝ) *
              ((δ / ((n - l : ℕ) : ℝ)) * (1 / 2 + δ * s) ^ (n - l - 1) *
                Real.exp (-((n - l : ℕ) : ℝ) * κ * s)) := by
            positivity
          have hprod12 := mul_le_mul h1' h2' h2_nonneg (h1_nonneg.trans h1')
          have hexp_pow : (l - 1) + (n - l - 1) = n - 2 := by omega
          have hcast_n : ((l : ℝ) + ((n - l : ℕ) : ℝ)) = (n : ℝ) := by
            exact_mod_cast (by omega : l + (n - l) = n)
          have hexp_mul : Real.exp (-(l : ℝ) * κ * s) *
              Real.exp (-((n - l : ℕ) : ℝ) * κ * s) = Real.exp (-(n : ℝ) * κ * s) := by
            rw [← Real.exp_add]
            congr 1
            calc -(l : ℝ) * κ * s + -((n - l : ℕ) : ℝ) * κ * s
                = -(((l : ℝ) + ((n - l : ℕ) : ℝ)) * (κ * s)) := by ring
              _ = -(n : ℝ) * κ * s := by rw [hcast_n]; ring
          have hsq_prod_le : Real.sqrt (l : ℝ) * Real.sqrt ((n - l : ℕ) : ℝ) ≤ (n : ℝ) := by
            have hle1 : Real.sqrt (l : ℝ) ≤ Real.sqrt (n : ℝ) :=
              Real.sqrt_le_sqrt (by exact_mod_cast hl_lt.le)
            have hle2 : Real.sqrt ((n - l : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) :=
              Real.sqrt_le_sqrt (by exact_mod_cast (by omega : n - l ≤ n))
            calc Real.sqrt (l : ℝ) * Real.sqrt ((n - l : ℕ) : ℝ)
                ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
                  mul_le_mul hle1 hle2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
              _ = (n : ℝ) := Real.mul_self_sqrt hn0.le
          have hden_pos : 0 < Real.sqrt (l : ℝ) * Real.sqrt ((n - l : ℕ) : ℝ) :=
            mul_pos (Real.sqrt_pos.2 hl0) (Real.sqrt_pos.2 hm0)
          have hcoeff_eq : (Real.sqrt (l : ℝ) * (δ / (l : ℝ))) *
              (Real.sqrt ((n - l : ℕ) : ℝ) * (δ / ((n - l : ℕ) : ℝ))) =
              δ ^ 2 / (Real.sqrt (l : ℝ) * Real.sqrt ((n - l : ℕ) : ℝ)) := by
            have hsq1 : Real.sqrt (l : ℝ) * Real.sqrt (l : ℝ) = (l : ℝ) :=
              Real.mul_self_sqrt hl0.le
            have hsq2 : Real.sqrt ((n - l : ℕ) : ℝ) * Real.sqrt ((n - l : ℕ) : ℝ) =
                ((n - l : ℕ) : ℝ) := Real.mul_self_sqrt hm0.le
            calc (Real.sqrt (l : ℝ) * (δ / (l : ℝ))) *
                  (Real.sqrt ((n - l : ℕ) : ℝ) * (δ / ((n - l : ℕ) : ℝ)))
                = (Real.sqrt (l : ℝ) * (δ / (Real.sqrt (l : ℝ) * Real.sqrt (l : ℝ)))) *
                    (Real.sqrt ((n - l : ℕ) : ℝ) *
                      (δ / (Real.sqrt ((n - l : ℕ) : ℝ) * Real.sqrt ((n - l : ℕ) : ℝ)))) := by
                  rw [hsq1, hsq2]
              _ = δ ^ 2 / (Real.sqrt (l : ℝ) * Real.sqrt ((n - l : ℕ) : ℝ)) := by
                  field_simp [(Real.sqrt_pos.2 hl0).ne', (Real.sqrt_pos.2 hm0).ne']
          have hcoeff_ge : δ ^ 2 / (n : ℝ) ≤
              δ ^ 2 / (Real.sqrt (l : ℝ) * Real.sqrt ((n - l : ℕ) : ℝ)) := by
            rw [div_le_div_iff₀ hn0 hden_pos]
            exact mul_le_mul_of_nonneg_left hsq_prod_le (sq_nonneg δ)
          calc (δ ^ 2 / (n : ℝ)) * Real.exp (-(n : ℝ) * κ * s) * (1 / 2 + δ * s) ^ (n - 2)
              ≤ (δ ^ 2 / (Real.sqrt (l : ℝ) * Real.sqrt ((n - l : ℕ) : ℝ))) *
                  Real.exp (-(n : ℝ) * κ * s) * (1 / 2 + δ * s) ^ (n - 2) := by gcongr
            _ = (Real.sqrt (l : ℝ) *
                  ((δ / (l : ℝ)) * (1 / 2 + δ * s) ^ (l - 1) * Real.exp (-(l : ℝ) * κ * s))) *
                (Real.sqrt ((n - l : ℕ) : ℝ) *
                  ((δ / ((n - l : ℕ) : ℝ)) * (1 / 2 + δ * s) ^ (n - l - 1) *
                    Real.exp (-((n - l : ℕ) : ℝ) * κ * s))) := by
                rw [← hexp_pow, pow_add, ← hexp_mul, ← hcoeff_eq]
                ring
            _ ≤ (Real.sqrt (l : ℝ) * wSym l s) *
                  (Real.sqrt ((n - l : ℕ) : ℝ) * wSym (n - l) s) := hprod12
            _ = Real.sqrt (l : ℝ) * wSym l s *
                  Real.sqrt ((n - l : ℕ) : ℝ) * wSym (n - l) s := by ring
        calc (δ ^ 2 * (((n - 1 : ℕ) : ℝ) / (n : ℝ))) *
              (Real.exp (((n : ℝ) ^ α) * κ * s) * Real.exp (-(n : ℝ) * κ * s)) *
              (1 / 2 + δ * s) ^ (n - 2)
            = Real.exp (((n : ℝ) ^ α) * κ * s) *
                ∑ _ ∈ Finset.Ico 1 n,
                  (δ ^ 2 / (n : ℝ)) * Real.exp (-(n : ℝ) * κ * s) * (1 / 2 + δ * s) ^ (n - 2) := by
              rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
              ring
          _ ≤ Real.exp (((n : ℝ) ^ α) * κ * s) *
                ∑ l ∈ Finset.Ico 1 n,
                  Real.sqrt (l : ℝ) * wSym l s * Real.sqrt ((n - l : ℕ) : ℝ) * wSym (n - l) s :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_ge) (Real.exp_pos _).le
      have hsum_cont : ∀ (S : Finset ℕ) (f : ℕ → ℝ → ℝ),
          (∀ l ∈ S, ContinuousOn (f l) (Set.Icc 0 t)) →
          ContinuousOn (fun s ↦ ∑ l ∈ S, f l s) (Set.Icc 0 t) := by
        intro S f hf
        induction S using Finset.induction_on with
        | empty => simpa using continuousOn_const
        | @insert a S ha ihS =>
          simp only [Finset.sum_insert ha]
          exact (hf a (Finset.mem_insert_self a S)).add
            (ihS fun l hl ↦ hf l (Finset.mem_insert_of_mem hl))
      have hrhs_cont : ContinuousOn (fun s ↦ Real.exp (((n : ℝ) ^ α) * κ * s) *
          ∑ l ∈ Finset.Ico 1 n,
            Real.sqrt (l : ℝ) * wSym l s * Real.sqrt ((n - l : ℕ) : ℝ) * wSym (n - l) s)
          (Set.Icc 0 t) := by
        refine ContinuousOn.mul (by fun_prop) (hsum_cont _ _ fun l hl ↦ ?_)
        have hl_ge : 1 ≤ l := (Finset.mem_Ico.1 hl).1
        have hm_ge : 1 ≤ n - l := by
          have := (Finset.mem_Ico.1 hl).2
          omega
        exact (((continuousOn_const.mul ((hwSym l hl_ge).1.mono hsub)).mul continuousOn_const).mul
          ((hwSym (n - l) hm_ge).1.mono hsub))
      have hrhs_cont_uIcc : ContinuousOn (fun s ↦ Real.exp (((n : ℝ) ^ α) * κ * s) *
          ∑ l ∈ Finset.Ico 1 n,
            Real.sqrt (l : ℝ) * wSym l s * Real.sqrt ((n - l : ℕ) : ℝ) * wSym (n - l) s)
          (Set.uIcc 0 t) := by
        rwa [Set.uIcc_of_le ht.1]
      have hint_ge_raw := intervalIntegral.integral_mono_on ht.1
        (Continuous.intervalIntegrable (by fun_prop) 0 t)
        (hrhs_cont_uIcc.intervalIntegrable (μ := MeasureTheory.volume)) hpt
      have hint_ge : (δ ^ 2 * (((n - 1 : ℕ) : ℝ) / (n : ℝ))) *
          ∫ s in (0 : ℝ)..t,
            Real.exp ((((n : ℝ) ^ α) - (n : ℝ)) * κ * s) * (1 / 2 + δ * s) ^ (n - 2) ≤
          ∫ s in (0 : ℝ)..t, Real.exp (((n : ℝ) ^ α) * κ * s) *
            ∑ l ∈ Finset.Ico 1 n,
              Real.sqrt (l : ℝ) * wSym l s * Real.sqrt ((n - l : ℕ) : ℝ) * wSym (n - l) s := by
        rw [← intervalIntegral.integral_const_mul]
        refine le_trans (le_of_eq ?_) hint_ge_raw
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        ring
      have hmono_int : ∫ s in (0 : ℝ)..t, (1 / 2 + δ * s) ^ (n - 2) ≤
          Real.exp (((n : ℝ) - ((n : ℝ) ^ α)) * κ * t) *
            ∫ s in (0 : ℝ)..t,
              Real.exp ((((n : ℝ) ^ α) - (n : ℝ)) * κ * s) * (1 / 2 + δ * s) ^ (n - 2) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on ht.1
          (Continuous.intervalIntegrable (by fun_prop) 0 t)
          (Continuous.intervalIntegrable (by fun_prop) 0 t) fun s hs ↦ ?_
        have hbase_s : 0 ≤ (1 / 2 + δ * s) ^ (n - 2) := pow_nonneg (by nlinarith [hs.1]) _
        have hexp1 : 1 ≤ Real.exp (((n : ℝ) - ((n : ℝ) ^ α)) * κ * (t - s)) :=
          Real.one_le_exp (mul_nonneg (mul_nonneg (sub_nonneg.2 hn_rpow_le) hκ) (sub_nonneg.2 hs.2))
        have hexp_prod : Real.exp (((n : ℝ) - ((n : ℝ) ^ α)) * κ * (t - s)) =
            Real.exp (((n : ℝ) - ((n : ℝ) ^ α)) * κ * t) *
              Real.exp ((((n : ℝ) ^ α) - (n : ℝ)) * κ * s) := by
          rw [← Real.exp_add]
          congr 1
          ring
        calc (1 / 2 + δ * s) ^ (n - 2)
            = 1 * (1 / 2 + δ * s) ^ (n - 2) := by ring
          _ ≤ Real.exp (((n : ℝ) - ((n : ℝ) ^ α)) * κ * (t - s)) *
                (1 / 2 + δ * s) ^ (n - 2) :=
              mul_le_mul_of_nonneg_right hexp1 hbase_s
          _ = Real.exp (((n : ℝ) - ((n : ℝ) ^ α)) * κ * t) *
                (Real.exp ((((n : ℝ) ^ α) - (n : ℝ)) * κ * s) *
                  (1 / 2 + δ * s) ^ (n - 2)) := by
              rw [hexp_prod]; ring
      have hint_nonneg : 0 ≤ ∫ s in (0 : ℝ)..t, (1 / 2 + δ * s) ^ (n - 2) :=
        intervalIntegral.integral_nonneg ht.1 fun s hs ↦ pow_nonneg (by nlinarith [hs.1]) _
      have hint_exp_nonneg : 0 ≤ ∫ s in (0 : ℝ)..t,
          Real.exp ((((n : ℝ) ^ α) - (n : ℝ)) * κ * s) * (1 / 2 + δ * s) ^ (n - 2) :=
        intervalIntegral.integral_nonneg ht.1 fun s hs ↦
          mul_nonneg (Real.exp_pos _).le (pow_nonneg (by nlinarith [hs.1]) _)
      have hcalc := one_add_integral_pow_ge_aux (δ := δ) (t := t) hn2
      have hexp_bridge : Real.exp (-(n : ℝ) * κ * t) *
          Real.exp (((n : ℝ) - ((n : ℝ) ^ α)) * κ * t) = Real.exp (-((n : ℝ) ^ α) * κ * t) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc (δ / (n : ℝ)) * (1 / 2 + δ * t) ^ (n - 1) * Real.exp (-(n : ℝ) * κ * t)
          ≤ ((δ / (n : ℝ)) * (1 + δ * ((n - 1 : ℕ) : ℝ) *
              ∫ s in (0 : ℝ)..t, (1 / 2 + δ * s) ^ (n - 2))) *
              Real.exp (-(n : ℝ) * κ * t) := by
            gcongr
        _ = (δ / (n : ℝ)) * Real.exp (-(n : ℝ) * κ * t) +
              Real.exp (-(n : ℝ) * κ * t) *
                ((δ ^ 2 * (((n - 1 : ℕ) : ℝ) / (n : ℝ))) *
                  ∫ s in (0 : ℝ)..t, (1 / 2 + δ * s) ^ (n - 2)) := by ring
        _ ≤ wSym n 0 * Real.exp (-((n : ℝ) ^ α) * κ * t) +
              Real.exp (-(n : ℝ) * κ * t) *
                ((δ ^ 2 * (((n - 1 : ℕ) : ℝ) / (n : ℝ))) *
                  (Real.exp (((n : ℝ) - ((n : ℝ) ^ α)) * κ * t) *
                    ∫ s in (0 : ℝ)..t,
                      Real.exp ((((n : ℝ) ^ α) - (n : ℝ)) * κ * s) *
                        (1 / 2 + δ * s) ^ (n - 2))) := by
            gcongr
        _ = wSym n 0 * Real.exp (-((n : ℝ) ^ α) * κ * t) +
              Real.exp (-((n : ℝ) ^ α) * κ * t) *
                ((δ ^ 2 * (((n - 1 : ℕ) : ℝ) / (n : ℝ))) *
                  ∫ s in (0 : ℝ)..t,
                    Real.exp ((((n : ℝ) ^ α) - (n : ℝ)) * κ * s) *
                      (1 / 2 + δ * s) ^ (n - 2)) := by
            rw [← hexp_bridge]
            ring
        _ ≤ wSym n 0 * Real.exp (-((n : ℝ) ^ α) * κ * t) +
              Real.exp (-((n : ℝ) ^ α) * κ * t) *
                ∫ s in (0 : ℝ)..t, Real.exp (((n : ℝ) ^ α) * κ * s) *
                  ∑ l ∈ Finset.Ico 1 n,
                    Real.sqrt (l : ℝ) * wSym l s *
                      Real.sqrt ((n - l : ℕ) : ℝ) * wSym (n - l) s := by
            gcongr

/-- Finite-time `ℓ²` blow-up for both the symmetrized ODE system Eq. (4.14) and the asymmetric
ODE system Eq. (4.12) (Remark 4.1, `main.tex:431–452`): whenever `(1 / 2 + δ t) e^{-κ t} > 1` at
some `t ∈ [0, T]` and `2 δ / n ≤ wSym n 0 ≤ w n 0`, the partial `ℓ²` sums of both `wSym · t`
and `w · t` grow without bound. -/
theorem asymmetric_ode_finite_time_blowup {κ α δ T t : ℝ} (hκ : 0 ≤ κ) (hδ : 0 < δ)
    (hα1 : α ≤ 1) {w wSym : ℕ → ℝ → ℝ}
    (hw : IsAsymmetricDuhamel κ α T w) (hwSym : IsSymmetrizedDuhamel κ α T wSym)
    (hinit : ∀ n : ℕ, 1 ≤ n → 2 * δ / (n : ℝ) ≤ wSym n 0 ∧ wSym n 0 ≤ w n 0)
    (ht : t ∈ Set.Icc 0 T) (hg : 1 < (1 / 2 + δ * t) * Real.exp (-κ * t)) (B : ℝ) :
    ∃ N : ℕ,
      B < ∑ m ∈ Finset.range N, wSym (m + 1) t ^ 2 ∧
        B < ∑ m ∈ Finset.range N, w (m + 1) t ^ 2 := by
  have hinit_sym : ∀ n : ℕ, 1 ≤ n → 2 * δ / (n : ℝ) ≤ wSym n 0 :=
    fun n hn ↦ (hinit n hn).1
  have hinit_cmp : ∀ n : ℕ, 1 ≤ n → 0 ≤ wSym n 0 ∧ wSym n 0 ≤ w n 0 := by
    intro n hn
    have h0 := hinit n hn
    exact ⟨(by positivity : 0 ≤ 2 * δ / (n : ℝ)).trans h0.1, h0.2⟩
  have hsym_lb := symmetrized_mode_lower_bound hκ hδ hα1 hwSym hinit_sym
  have hcmp := triangular_ode_comparison hw hwSym hinit_cmp
  let q : ℝ := ((1 / 2 + δ * t) * Real.exp (-κ * t)) ^ 2
  have hq_gt : 1 < q := by
    dsimp [q]
    nlinarith
  let hc_pos : ℝ := δ ^ 2 * Real.exp (-2 * κ * t)
  have hc_pos_gt : 0 < hc_pos := by positivity
  let η : ℝ := q - 1
  have hη : 0 < η := sub_pos.2 hq_gt
  obtain ⟨K, hK⟩ := exists_nat_gt
    (8 * ((max B 0) / (hc_pos * η ^ 3 / ((Nat.factorial 3 : ℕ) : ℝ))) + 10)
  let M : ℕ := max 6 K
  have hM3 : 3 ≤ M := by omega
  have hbin : ((Nat.choose M 3 : ℕ) : ℝ) * η ^ 3 ≤ q ^ M := by
    have hdecomp : q = η + 1 := by dsimp [η]; ring
    rw [hdecomp, add_pow]
    have hmem : 3 ∈ Finset.range (M + 1) := Finset.mem_range.2 (by omega)
    have hsingle := Finset.single_le_sum (f := fun i ↦ η ^ i * 1 ^ (M - i) * Nat.choose M i)
      (fun i _ ↦ by positivity) hmem
    simpa [mul_comm, mul_left_comm, mul_assoc] using hsingle
  have hfact : (((M - 2 : ℕ) : ℝ) ^ 3) ≤
      ((Nat.choose M 3 : ℕ) : ℝ) * ((Nat.factorial 3 : ℕ) : ℝ) := by
    have hpow_desc : (M - 2) ^ 3 ≤ M.descFactorial 3 := by
      rw [Nat.descFactorial_eq_prod_range]
      calc (M - 2) ^ 3 = ∏ _ ∈ Finset.range 3, (M - 2) := by simp
        _ ≤ ∏ i ∈ Finset.range 3, (M - i) := by
            refine Finset.prod_le_prod fun i hi ↦ ?_
            rw [Finset.mem_range] at hi
            omega
    have hnat : (M - 2) ^ 3 ≤ Nat.choose M 3 * Nat.factorial 3 := by
      rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact hpow_desc
    exact_mod_cast hnat
  have hM_term : B < hc_pos * (q ^ M / (((M + 1 : ℕ) : ℝ) ^ 2)) := by
    have hfact_pos : (0 : ℝ) < ((Nat.factorial 3 : ℕ) : ℝ) :=
      Nat.cast_pos.2 (Nat.factorial_pos 3)
    have hpos2 : (0 : ℝ) < (((M + 1 : ℕ) : ℝ) ^ 2) :=
      pow_pos (by exact_mod_cast Nat.succ_pos M) 2
    have hle_m : ((M + 1 : ℕ) : ℝ) ≤ 2 * ((M - 2 : ℕ) : ℝ) := by
      have : M + 1 ≤ 2 * (M - 2) := by omega
      exact_mod_cast this
    have hratio : ((M - 2 : ℕ) : ℝ) / (8 : ℝ) ≤
        (((M - 2 : ℕ) : ℝ) ^ 3) / (((M + 1 : ℕ) : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (by norm_num) hpos2]
      calc ((M - 2 : ℕ) : ℝ) * (((M + 1 : ℕ) : ℝ) ^ 2)
          ≤ ((M - 2 : ℕ) : ℝ) * ((2 * ((M - 2 : ℕ) : ℝ)) ^ 2) := by gcongr
        _ ≤ (((M - 2 : ℕ) : ℝ) ^ 3) * 8 := by nlinarith [sq_nonneg ((M - 2 : ℕ) : ℝ)]
    have hq_lb : (((M - 2 : ℕ) : ℝ) ^ 3) * η ^ 3 / ((Nat.factorial 3 : ℕ) : ℝ) ≤ q ^ M := by
      rw [div_le_iff₀ hfact_pos]
      calc (((M - 2 : ℕ) : ℝ) ^ 3) * η ^ 3
          ≤ (((Nat.choose M 3 : ℕ) : ℝ) * ((Nat.factorial 3 : ℕ) : ℝ)) * η ^ 3 := by gcongr
        _ = (((Nat.choose M 3 : ℕ) : ℝ) * η ^ 3) * ((Nat.factorial 3 : ℕ) : ℝ) := by ring
        _ ≤ q ^ M * ((Nat.factorial 3 : ℕ) : ℝ) := by gcongr
    let c₀ : ℝ := hc_pos * η ^ 3 / ((Nat.factorial 3 : ℕ) : ℝ)
    have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
    have hK' : 8 * ((max B 0) / c₀) + 10 < (K : ℝ) := hK
    have hKM : (K : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_right 6 K
    have hsub_cast : ((M - 2 : ℕ) : ℝ) = (M : ℝ) - 2 := Nat.cast_sub (by omega)
    have hM_gt8 : 8 * ((max B 0) / c₀) < ((M - 2 : ℕ) : ℝ) := by linarith
    have hM_gt8' : (max B 0) / (c₀ / 8) < ((M - 2 : ℕ) : ℝ) := by
      have : (max B 0) / (c₀ / 8) = 8 * ((max B 0) / c₀) := by field_simp [hc₀.ne']
      rwa [this]
    have hprod8 : max B 0 < (c₀ / 8) * ((M - 2 : ℕ) : ℝ) := by
      rwa [div_lt_iff₀ (by positivity), mul_comm] at hM_gt8'
    have hstep : (c₀ / 8) * ((M - 2 : ℕ) : ℝ) ≤
        hc_pos * (q ^ M / (((M + 1 : ℕ) : ℝ) ^ 2)) := by
      calc (c₀ / 8) * ((M - 2 : ℕ) : ℝ)
          = (hc_pos * η ^ 3 / ((Nat.factorial 3 : ℕ) : ℝ)) * (((M - 2 : ℕ) : ℝ) / 8) := by
            dsimp [c₀]; ring
        _ ≤ (hc_pos * η ^ 3 / ((Nat.factorial 3 : ℕ) : ℝ)) *
              ((((M - 2 : ℕ) : ℝ) ^ 3) / (((M + 1 : ℕ) : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hratio (by positivity)
        _ = hc_pos *
              (((((M - 2 : ℕ) : ℝ) ^ 3) * η ^ 3 / ((Nat.factorial 3 : ℕ) : ℝ)) /
                (((M + 1 : ℕ) : ℝ) ^ 2)) := by ring
        _ ≤ hc_pos * (q ^ M / (((M + 1 : ℕ) : ℝ) ^ 2)) := by gcongr
    exact lt_of_le_of_lt (le_max_left B 0) (lt_of_lt_of_le hprod8 hstep)
  have hterm_sym : ∀ m : ℕ,
      hc_pos * (q ^ m / (((m + 1 : ℕ) : ℝ) ^ 2)) ≤ wSym (m + 1) t ^ 2 := by
    intro m
    let n : ℕ := m + 1
    have hn : 1 ≤ n := Nat.succ_pos m
    have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
    have hlb := hsym_lb n hn t ht
    have hsub : n - 1 = m := Nat.succ_sub_one m
    rw [hsub] at hlb
    have hbase : 0 ≤ 1 / 2 + δ * t := by nlinarith [ht.1]
    have hsq : ((δ / (n : ℝ)) * (1 / 2 + δ * t) ^ m *
        Real.exp (-(n : ℝ) * κ * t)) ^ 2 ≤ wSym n t ^ 2 := by
      gcongr
    have hexp_sq : Real.exp (-(n : ℝ) * κ * t) ^ 2 =
        Real.exp (-2 * κ * t) * ((Real.exp (-κ * t)) ^ 2) ^ m := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      have hncast : (n : ℝ) = (m : ℝ) + 1 := by dsimp [n]; push_cast; ring
      rw [hncast]
      ring
    have hpow_comm : ((1 / 2 + δ * t) ^ m) ^ 2 = ((1 / 2 + δ * t) ^ 2) ^ m :=
      pow_right_comm _ _ _
    have heq : ((δ / (n : ℝ)) * (1 / 2 + δ * t) ^ m *
        Real.exp (-(n : ℝ) * κ * t)) ^ 2 =
        hc_pos * (q ^ m / (((m + 1 : ℕ) : ℝ) ^ 2)) := by
      dsimp [hc_pos, q, n]
      rw [mul_pow, mul_pow, div_pow, hexp_sq, mul_pow, hpow_comm, mul_pow]
      field_simp [hn0.ne']
    rwa [heq] at hsq
  have hmemM : M ∈ Finset.range (M + 1) := Finset.mem_range.2 (Nat.lt_succ_self M)
  have hsum_sym : B < ∑ m ∈ Finset.range (M + 1), wSym (m + 1) t ^ 2 := by
    have h1 : hc_pos * (q ^ M / (((M + 1 : ℕ) : ℝ) ^ 2)) ≤
        ∑ m ∈ Finset.range (M + 1), hc_pos * (q ^ m / (((m + 1 : ℕ) : ℝ) ^ 2)) :=
      Finset.single_le_sum (f := fun m ↦ hc_pos * (q ^ m / (((m + 1 : ℕ) : ℝ) ^ 2)))
        (fun m _ ↦ by positivity) hmemM
    have h2 : ∑ m ∈ Finset.range (M + 1), hc_pos * (q ^ m / (((m + 1 : ℕ) : ℝ) ^ 2)) ≤
        ∑ m ∈ Finset.range (M + 1), wSym (m + 1) t ^ 2 :=
      Finset.sum_le_sum fun m _ ↦ hterm_sym m
    exact lt_of_lt_of_le hM_term (h1.trans h2)
  refine ⟨M + 1, hsum_sym, lt_of_lt_of_le hsum_sym (Finset.sum_le_sum fun m _ ↦ ?_)⟩
  obtain ⟨h0, hle⟩ := hcmp (m + 1) (Nat.succ_pos m) t ht
  exact sq_le_sq.2 (by rwa [abs_of_nonneg h0, abs_of_nonneg (h0.trans hle)])

private def wAsymAux (a : ℕ → ℝ) (κ α : ℝ) : (n : ℕ) → (∀ m < n, ℝ → ℝ) → ℝ → ℝ
  | 0, _, _ => 0
  | n + 1, ih, t =>
    a (n + 1) * Real.exp (-(((n + 1 : ℕ) : ℝ) ^ α) * κ * t) +
      Real.exp (-(((n + 1 : ℕ) : ℝ) ^ α) * κ * t) *
        ∫ s in (0 : ℝ)..t,
          Real.exp ((((n + 1 : ℕ) : ℝ) ^ α) * κ * s) *
            ∑ l ∈ Finset.Ico (1 : ℕ) (n + 1),
              if hl : 1 ≤ l ∧ l < n + 1 then
                (l : ℝ) * ih l hl.2 s * ih (n + 1 - l) (by omega) s
              else 0

/-- Constructive triangular Duhamel sequence solving Eq. (4.12) (`IsAsymmetricDuhamel`,
`main.tex:433`) from arbitrary initial data `a : ℕ → ℝ`. -/
def wAsym (a : ℕ → ℝ) (κ α : ℝ) (n : ℕ) : ℝ → ℝ :=
  Nat.strongRec (wAsymAux a κ α) n

private lemma wAsym_succ (a : ℕ → ℝ) (κ α : ℝ) (n : ℕ) (t : ℝ) :
    wAsym a κ α (n + 1) t =
      a (n + 1) * Real.exp (-(((n + 1 : ℕ) : ℝ) ^ α) * κ * t) +
        Real.exp (-(((n + 1 : ℕ) : ℝ) ^ α) * κ * t) *
          ∫ s in (0 : ℝ)..t,
            Real.exp ((((n + 1 : ℕ) : ℝ) ^ α) * κ * s) *
              ∑ l ∈ Finset.Ico (1 : ℕ) (n + 1),
                (l : ℝ) * wAsym a κ α l s * wAsym a κ α (n + 1 - l) s := by
  rw [wAsym, Nat.strongRec_eq]
  dsimp [wAsymAux]
  congr 2
  refine intervalIntegral.integral_congr (E := ℝ) fun s _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  simp [Finset.mem_Ico.1 hl]
  rfl

private def wSymmAux (a : ℕ → ℝ) (κ α : ℝ) : (n : ℕ) → (∀ m < n, ℝ → ℝ) → ℝ → ℝ
  | 0, _, _ => 0
  | n + 1, ih, t =>
    a (n + 1) * Real.exp (-(((n + 1 : ℕ) : ℝ) ^ α) * κ * t) +
      Real.exp (-(((n + 1 : ℕ) : ℝ) ^ α) * κ * t) *
        ∫ s in (0 : ℝ)..t,
          Real.exp ((((n + 1 : ℕ) : ℝ) ^ α) * κ * s) *
            ∑ l ∈ Finset.Ico (1 : ℕ) (n + 1),
              if hl : 1 ≤ l ∧ l < n + 1 then
                Real.sqrt (l : ℝ) * ih l hl.2 s *
                  Real.sqrt ((n + 1 - l : ℕ) : ℝ) * ih (n + 1 - l) (by omega) s
              else 0

/-- Constructive triangular Duhamel sequence solving Eq. (4.14) (`IsSymmetrizedDuhamel`,
`main.tex:448`) from arbitrary initial data `a : ℕ → ℝ`. -/
def wSymm (a : ℕ → ℝ) (κ α : ℝ) (n : ℕ) : ℝ → ℝ :=
  Nat.strongRec (wSymmAux a κ α) n

private lemma wSymm_succ (a : ℕ → ℝ) (κ α : ℝ) (n : ℕ) (t : ℝ) :
    wSymm a κ α (n + 1) t =
      a (n + 1) * Real.exp (-(((n + 1 : ℕ) : ℝ) ^ α) * κ * t) +
        Real.exp (-(((n + 1 : ℕ) : ℝ) ^ α) * κ * t) *
          ∫ s in (0 : ℝ)..t,
            Real.exp ((((n + 1 : ℕ) : ℝ) ^ α) * κ * s) *
              ∑ l ∈ Finset.Ico (1 : ℕ) (n + 1),
                Real.sqrt (l : ℝ) * wSymm a κ α l s *
                  Real.sqrt ((n + 1 - l : ℕ) : ℝ) * wSymm a κ α (n + 1 - l) s := by
  rw [wSymm, Nat.strongRec_eq]
  dsimp [wSymmAux]
  congr 2
  refine intervalIntegral.integral_congr (E := ℝ) fun s _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  simp [Finset.mem_Ico.1 hl]
  rfl

private lemma continuous_sum_finset_asym {S : Finset ℕ} {f : ℕ → ℝ → ℝ}
    (hf : ∀ l ∈ S, Continuous (f l)) : Continuous (fun s ↦ ∑ l ∈ S, f l s) := by
  induction S using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a S ha ihS =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a S)).add
      (ihS fun l hl ↦ hf l (Finset.mem_insert_of_mem hl))

private lemma wAsym_continuous (a : ℕ → ℝ) (κ α : ℝ) :
    ∀ n : ℕ, 1 ≤ n → Continuous (wAsym a κ α n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    let N : ℕ := m + 1
    let integrand : ℝ → ℝ := fun s ↦
      Real.exp (((N : ℝ) ^ α) * κ * s) *
        ∑ l ∈ Finset.Ico (1 : ℕ) N, (l : ℝ) * wAsym a κ α l s * wAsym a κ α (N - l) s
    have hint_cont : Continuous integrand := by
      refine Continuous.mul (by fun_prop) (continuous_sum_finset_asym fun l hl ↦ ?_)
      have hl1 : 1 ≤ l := (Finset.mem_Ico.1 hl).1
      have hlN : l < N := (Finset.mem_Ico.1 hl).2
      exact (continuous_const.mul (ih l hlN hl1)).mul (ih (N - l) (by omega) (by omega))
    have heq : wAsym a κ α N = fun t ↦
        a N * Real.exp (-((N : ℝ) ^ α) * κ * t) +
          Real.exp (-((N : ℝ) ^ α) * κ * t) * ∫ s in (0 : ℝ)..t, integrand s :=
      funext (wAsym_succ a κ α m)
    rw [heq]
    exact (continuous_const.mul (by fun_prop)).add
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-((N : ℝ) ^ α) * κ * t)).mul
        (intervalIntegral.continuous_primitive (fun x y ↦ hint_cont.intervalIntegrable x y) 0))

private lemma wSymm_continuous (a : ℕ → ℝ) (κ α : ℝ) :
    ∀ n : ℕ, 1 ≤ n → Continuous (wSymm a κ α n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    let N : ℕ := m + 1
    let integrand : ℝ → ℝ := fun s ↦
      Real.exp (((N : ℝ) ^ α) * κ * s) *
        ∑ l ∈ Finset.Ico (1 : ℕ) N,
          Real.sqrt (l : ℝ) * wSymm a κ α l s *
            Real.sqrt ((N - l : ℕ) : ℝ) * wSymm a κ α (N - l) s
    have hint_cont : Continuous integrand := by
      refine Continuous.mul (by fun_prop) (continuous_sum_finset_asym fun l hl ↦ ?_)
      have hl1 : 1 ≤ l := (Finset.mem_Ico.1 hl).1
      have hlN : l < N := (Finset.mem_Ico.1 hl).2
      exact (((continuous_const.mul (ih l hlN hl1)).mul continuous_const).mul
        (ih (N - l) (by omega) (by omega)))
    have heq : wSymm a κ α N = fun t ↦
        a N * Real.exp (-((N : ℝ) ^ α) * κ * t) +
          Real.exp (-((N : ℝ) ^ α) * κ * t) * ∫ s in (0 : ℝ)..t, integrand s :=
      funext (wSymm_succ a κ α m)
    rw [heq]
    exact (continuous_const.mul (by fun_prop)).add
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-((N : ℝ) ^ α) * κ * t)).mul
        (intervalIntegral.continuous_primitive (fun x y ↦ hint_cont.intervalIntegrable x y) 0))

private lemma wAsym_isAsymmetricDuhamel (κ α T : ℝ) (a : ℕ → ℝ) :
    IsAsymmetricDuhamel κ α T (wAsym a κ α) ∧ ∀ n : ℕ, 1 ≤ n → wAsym a κ α n 0 = a n := by
  refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine ⟨(wAsym_continuous a κ α (m + 1) hn).continuousOn, fun t _ ↦ ?_⟩
    have h0 : wAsym a κ α (m + 1) 0 = a (m + 1) := by simp [wAsym_succ]
    rw [h0]
    exact wAsym_succ a κ α m t
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp [wAsym_succ]

private lemma wSymm_isSymmetrizedDuhamel (κ α T : ℝ) (a : ℕ → ℝ) :
    IsSymmetrizedDuhamel κ α T (wSymm a κ α) ∧ ∀ n : ℕ, 1 ≤ n → wSymm a κ α n 0 = a n := by
  refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine ⟨(wSymm_continuous a κ α (m + 1) hn).continuousOn, fun t _ ↦ ?_⟩
    have h0 : wSymm a κ α (m + 1) 0 = a (m + 1) := by simp [wSymm_succ]
    rw [h0]
    exact wSymm_succ a κ α m t
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp [wSymm_succ]

/-- Constructive existence of a global-in-time Duhamel solution `w` to the asymmetric ODE system
Eq. (4.12) (`IsAsymmetricDuhamel κ α T w`, `main.tex:433`) matching arbitrary initial values `a n`
(`n ≥ 1`). -/
theorem exists_isAsymmetricDuhamel (κ α T : ℝ) (a : ℕ → ℝ) :
    ∃ w : ℕ → ℝ → ℝ, IsAsymmetricDuhamel κ α T w ∧ ∀ n : ℕ, 1 ≤ n → w n 0 = a n :=
  ⟨wAsym a κ α, wAsym_isAsymmetricDuhamel κ α T a⟩

/-- Constructive existence of a global-in-time Duhamel solution `wSym` to the symmetrized ODE
system Eq. (4.14) (`IsSymmetrizedDuhamel κ α T wSym`, `main.tex:448`) matching arbitrary initial
values `a n` (`n ≥ 1`). -/
theorem exists_isSymmetrizedDuhamel (κ α T : ℝ) (a : ℕ → ℝ) :
    ∃ wSym : ℕ → ℝ → ℝ, IsSymmetrizedDuhamel κ α T wSym ∧ ∀ n : ℕ, 1 ≤ n → wSym n 0 = a n :=
  ⟨wSymm a κ α, wSymm_isSymmetrizedDuhamel κ α T a⟩

/-- Unconditional joint Remark 4.1 witness: for any `δ > 0`, `α ≤ 1`, and
`0 < κ < 2 δ / (2 e - 1)`, the explicit triangular sequences `wAsym` and `wSymm` with initial
amplitudes `a n = 2 δ / n` satisfy `IsAsymmetricDuhamel` and `IsSymmetrizedDuhamel` on
`[0, 1 / κ]` and both diverge in `ℓ²` at some `t₀ ∈ (0, 1 / κ)`. -/
theorem remark41_blowup_witness {κ α δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ) (hα1 : α ≤ 1)
    (hκ_lt : κ < 2 * δ / (2 * Real.exp 1 - 1)) :
    let a : ℕ → ℝ := fun n ↦ 2 * δ / (n : ℝ)
    IsAsymmetricDuhamel κ α (1 / κ) (wAsym a κ α) ∧
      IsSymmetrizedDuhamel κ α (1 / κ) (wSymm a κ α) ∧
      ∃ t₀ ∈ Set.Ioo (0 : ℝ) (1 / κ), ∀ B : ℝ, ∃ N : ℕ,
        B < ∑ m ∈ Finset.range N, wSymm a κ α (m + 1) t₀ ^ 2 ∧
          B < ∑ m ∈ Finset.range N, wAsym a κ α (m + 1) t₀ ^ 2 := by
  dsimp only
  obtain ⟨hw, hw0⟩ := wAsym_isAsymmetricDuhamel κ α (1 / κ) (fun n ↦ 2 * δ / (n : ℝ))
  obtain ⟨hwS, hwS0⟩ := wSymm_isSymmetrizedDuhamel κ α (1 / κ) (fun n ↦ 2 * δ / (n : ℝ))
  obtain ⟨_, t₀, ht₀, hgrow⟩ := exists_growth_factor_gt_one_lt_inv_kappa hκ hκ_lt
  refine ⟨hw, hwS, t₀, ht₀, fun B ↦ ?_⟩
  exact asymmetric_ode_finite_time_blowup hκ.le hδ hα1 hw hwS
    (fun n hn ↦ ⟨(hwS0 n hn).ge, by rw [hwS0 n hn, hw0 n hn]⟩)
    ⟨ht₀.1.le, ht₀.2.le⟩ hgrow B

end Papers.arxiv_2108_11741
