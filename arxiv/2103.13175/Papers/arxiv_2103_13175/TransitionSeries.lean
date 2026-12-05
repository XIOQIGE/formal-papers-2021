module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabine Broda, António Machiavelo, Nelma
   Moreira, Rogério Reis, "On the Uniform Distribution of Regular Expressions",
   arXiv:2103.13175v1, https://arxiv.org/abs/2103.13175v1. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_13175.Asymptotics
public import Papers.arxiv_2103_13175.Letters
public import Papers.arxiv_2103_13175.GlushkovCounts

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Compactness.Compact

/-!
# Analytic Generating Functions for Glushkov Transitions (Section 4.2, Part 1)

This module defines the complex analytic generating functions `R_{ε,k}`, `R_{\bar{ε},k}`, `F_k`,
`E_k`, and `T_k = F_k + E_k` of Section 4.2 (`main.tex:971-1180`,
`arXiv:2103.13175`), proves exact non-vanishing of the denominators `denomEps`, `denomF`, and
`denomE` on `closedBall 0 (eta k)`, extends holomorphicity past `η_k` to a Δ-domain by compactness,
and matches Taylor coefficients of `R_{ε,k}` and `R_{\bar{ε},k}`.

## Main definitions

* `R_eps_analytic`, `R_nonEps_analytic`, `F_analytic`, `E_analytic`, `T_analytic` — analytic
  generating functions for nullable expressions, non-nullable expressions, `First`, `Follow`, and
  total Glushkov transitions `T_k = F_k + E_k`.
* `transitionRatioLimit` — the explicit per-alphabet asymptotic slope `λ_k > 0`.

## Main results

* `taylorCoeff_R_eps_analytic`, `taylorCoeff_R_nonEps_analytic` — exact Taylor-coefficient match
  for `R_{ε,k}` and `R_{\bar{ε},k}`.
* `exists_rad_denom_ne_zero`, `differentiableOn_T_analytic_of_rad` — Δ-domain analyticity of
  `T_analytic k` beyond `η_k`.
-/

public section

open Asymptotics Complex Filter Metric Polynomial Set
open scoped Topology Real BigOperators

namespace Papers.arxiv_2103_13175

/-! ### Analytic Generating Functions for Section 4.2 -/

/-- Absorbing-pattern generating term `C_k * z^(2k)`. -/
public noncomputable def Cterm (k : ℕ) (z : ℂ) : ℂ := (C_k k : ℂ) * z ^ (2 * k)

/-- Analytic generating function `R_{P,k}(z) = R_k(z) - C_k z^(2k)`. -/
public noncomputable def RP_analytic (k : ℕ) (z : ℂ) : ℂ := R_analytic k z - Cterm k z

/-- Denominator `1 - 2 z R_k(z)` of `R_{ε,k}(z)`. -/
public noncomputable def denomEps (k : ℕ) (z : ℂ) : ℂ := 1 - 2 * z * R_analytic k z

/-- Analytic generating function `R_{ε,k}(z)` for nullable expressions (`eqn:reps`,
`main.tex:980-983`). -/
public noncomputable def R_eps_analytic (k : ℕ) (z : ℂ) : ℂ :=
  (z + z * R_analytic k z + z * (Cterm k z) ^ 2 - 2 * z * R_analytic k z * Cterm k z) /
    denomEps k z

/-- Analytic generating function `R_{\bar{ε},k}(z) = R_k(z) - R_{ε,k}(z)` (`main.tex:974`). -/
public noncomputable def R_nonEps_analytic (k : ℕ) (z : ℂ) : ℂ :=
  R_analytic k z - R_eps_analytic k z

/-- Denominator `√Δ_k(z) + z R_{\bar{ε},k}(z)` of `F_k(z)`. -/
public noncomputable def denomF (k : ℕ) (z : ℂ) : ℂ :=
  sqrtDelta k z + z * R_nonEps_analytic k z

/-- Analytic generating function `F_k(z)` for `First`-set sizes (`main.tex:998-1004`). -/
public noncomputable def F_analytic (k : ℕ) (z : ℂ) : ℂ :=
  ((k : ℂ) * z - 2 * (k : ℂ) * z * Cterm k z * RP_analytic k z) / denomF k z

/-- Analytic generating function `F_{P,k}(z) = F_k(z) - k C_k z^(2k)` (`main.tex:1002`). -/
public noncomputable def FP_analytic (k : ℕ) (z : ℂ) : ℂ :=
  F_analytic k z - (k : ℂ) * Cterm k z

/-- Right-hand side `b_1(z)` of the `E_k` equation. -/
public noncomputable def b1_analytic (k : ℕ) (z : ℂ) : ℂ :=
  z * (F_analytic k z) ^ 2 - 2 * (k : ℂ) ^ 2 * z * Cterm k z * RP_analytic k z

/-- Right-hand side `b_2(z)` of the `E^\star_k` equation. -/
public noncomputable def b2_analytic (k : ℕ) (z : ℂ) : ℂ :=
  (k : ℂ) * z - 2 * (k : ℂ) ^ 2 * z * Cterm k z * RP_analytic k z +
    2 * z * (FP_analytic k z) ^ 2 + 2 * z * (F_analytic k z) ^ 2

/-- Cofactor `√Δ_k(z) + z + 2 z R_{\bar{ε},k}(z)` of the 2x2 determinant for `(E_k, E^\star_k)`. -/
public noncomputable def denomE (k : ℕ) (z : ℂ) : ℂ :=
  sqrtDelta k z + z + 2 * z * R_nonEps_analytic k z

/-- Analytic generating function `E_k(z)` for `Follow`-set sizes (`main.tex:1073-1093`). -/
public noncomputable def E_analytic (k : ℕ) (z : ℂ) : ℂ :=
  ((sqrtDelta k z + 2 * z * R_nonEps_analytic k z) * b1_analytic k z + z * b2_analytic k z) /
    (sqrtDelta k z * denomE k z)

/-- Analytic generating function `T_k(z) = F_k(z) + E_k(z)` for Glushkov transition counts
(`main.tex:1103`). -/
public noncomputable def T_analytic (k : ℕ) (z : ℂ) : ℂ :=
  F_analytic k z + E_analytic k z

/-! ### Normalized Real Boundary Values at `z = η_k` -/

/-- Real boundary value `C_k * η_k^(2k)`. -/
public noncomputable def cVal (k : ℕ) : ℝ := (C_k k : ℝ) * (eta k) ^ (2 * k)

/-- Real boundary value `η_k * R_k(η_k) = (1 - η_k + 2 C_k η_k^(2k+1)) / 4`. -/
public noncomputable def etaRVal (k : ℕ) : ℝ := (1 - eta k + 2 * eta k * cVal k) / 4

/-- Real boundary value `η_k * R_{P,k}(η_k)`. -/
public noncomputable def etaRPVal (k : ℕ) : ℝ := etaRVal k - eta k * cVal k

/-- Real boundary value `1 - 2 η_k R_k(η_k)`. -/
public noncomputable def denomEpsVal (k : ℕ) : ℝ := 1 - 2 * etaRVal k

/-- Real boundary value `R_{ε,k}(η_k)`. -/
public noncomputable def R_epsVal (k : ℕ) : ℝ :=
  (eta k + etaRVal k + eta k * (cVal k) ^ 2 - 2 * etaRVal k * cVal k) / denomEpsVal k

/-- Real boundary value `η_k * R_{\bar{ε},k}(η_k)`. -/
public noncomputable def etaRNonEpsVal (k : ℕ) : ℝ := etaRVal k - eta k * R_epsVal k

/-- Real boundary value `denomE k (η_k) = η_k + 2 η_k R_{\bar{ε},k}(η_k)`. -/
public noncomputable def denomEVal (k : ℕ) : ℝ := eta k + 2 * etaRNonEpsVal k

/-- Real boundary value `η_k * F_k(η_k)`. -/
public noncomputable def etaFVal (k : ℕ) : ℝ :=
  ((k : ℝ) * (eta k) ^ 2 - 2 * (k : ℝ) * eta k * cVal k * etaRPVal k) / etaRNonEpsVal k

/-- Real boundary value `η_k * F_{P,k}(η_k)`. -/
public noncomputable def etaFPVal (k : ℕ) : ℝ := etaFVal k - (k : ℝ) * eta k * cVal k

/-- Real boundary value `η_k * b_1(η_k)`. -/
public noncomputable def etaB1Val (k : ℕ) : ℝ :=
  (etaFVal k) ^ 2 - 2 * (k : ℝ) ^ 2 * eta k * cVal k * etaRPVal k

/-- Real boundary value `η_k * b_2(η_k)`. -/
public noncomputable def etaB2Val (k : ℕ) : ℝ :=
  (k : ℝ) * (eta k) ^ 2 - 2 * (k : ℝ) ^ 2 * eta k * cVal k * etaRPVal k +
    2 * (etaFPVal k) ^ 2 + 2 * (etaFVal k) ^ 2

/-- Asymptotic slope `λ_k` in Theorem 9 (`thm:Um`, `main.tex:1174-1180`), such that
`transSum k n / rCount k n ~ transitionRatioLimit k * n` as `n → ∞` and
`transitionRatioLimit k → 1` as `k → ∞`. -/
public noncomputable def transitionRatioLimit (k : ℕ) : ℝ :=
  8 * (2 * etaRNonEpsVal k * etaB1Val k + eta k * etaB2Val k) /
    (denomEVal k * psiReal k (eta k))

/-! ### Evaluation Formulas -/

public lemma Cterm_apply (k : ℕ) (z : ℂ) : Cterm k z = (C_k k : ℂ) * z ^ (2 * k) := by rfl
public lemma RP_analytic_apply (k : ℕ) (z : ℂ) :
    RP_analytic k z = R_analytic k z - Cterm k z := by rfl
public lemma R_nonEps_analytic_apply (k : ℕ) (z : ℂ) :
    R_nonEps_analytic k z = R_analytic k z - R_eps_analytic k z := by rfl
public lemma denomF_apply (k : ℕ) (z : ℂ) :
    denomF k z = sqrtDelta k z + z * R_nonEps_analytic k z := by rfl
public lemma F_analytic_apply (k : ℕ) (z : ℂ) :
    F_analytic k z = ((k : ℂ) * z - 2 * (k : ℂ) * z * Cterm k z * RP_analytic k z) /
      denomF k z := by rfl
public lemma FP_analytic_apply (k : ℕ) (z : ℂ) :
    FP_analytic k z = F_analytic k z - (k : ℂ) * Cterm k z := by rfl
public lemma b1_analytic_apply (k : ℕ) (z : ℂ) :
    b1_analytic k z = z * (F_analytic k z) ^ 2 -
      2 * (k : ℂ) ^ 2 * z * Cterm k z * RP_analytic k z := by rfl
public lemma b2_analytic_apply (k : ℕ) (z : ℂ) :
    b2_analytic k z = (k : ℂ) * z - 2 * (k : ℂ) ^ 2 * z * Cterm k z * RP_analytic k z +
      2 * z * (FP_analytic k z) ^ 2 + 2 * z * (F_analytic k z) ^ 2 := by rfl
public lemma denomE_apply (k : ℕ) (z : ℂ) :
    denomE k z = sqrtDelta k z + z + 2 * z * R_nonEps_analytic k z := by rfl
public lemma E_analytic_apply (k : ℕ) (z : ℂ) :
    E_analytic k z = ((sqrtDelta k z + 2 * z * R_nonEps_analytic k z) * b1_analytic k z +
      z * b2_analytic k z) / (sqrtDelta k z * denomE k z) := by rfl
public lemma T_analytic_apply (k : ℕ) (z : ℂ) :
    T_analytic k z = F_analytic k z + E_analytic k z := by rfl

public lemma cVal_eq (k : ℕ) : cVal k = (C_k k : ℝ) * (eta k) ^ (2 * k) := by rfl
public lemma etaRVal_eq (k : ℕ) : etaRVal k = (1 - eta k + 2 * eta k * cVal k) / 4 := by rfl
public lemma etaRPVal_eq (k : ℕ) : etaRPVal k = etaRVal k - eta k * cVal k := by rfl
public lemma denomEpsVal_eq (k : ℕ) : denomEpsVal k = 1 - 2 * etaRVal k := by rfl
public lemma R_epsVal_eq (k : ℕ) :
    R_epsVal k = (eta k + etaRVal k + eta k * (cVal k) ^ 2 - 2 * etaRVal k * cVal k) /
      denomEpsVal k := by rfl
public lemma etaRNonEpsVal_eq (k : ℕ) :
    etaRNonEpsVal k = etaRVal k - eta k * R_epsVal k := by rfl
public lemma denomEVal_eq (k : ℕ) : denomEVal k = eta k + 2 * etaRNonEpsVal k := by rfl
public lemma etaFVal_eq (k : ℕ) :
    etaFVal k = ((k : ℝ) * (eta k) ^ 2 - 2 * (k : ℝ) * eta k * cVal k * etaRPVal k) /
      etaRNonEpsVal k := by rfl
public lemma etaFPVal_eq (k : ℕ) : etaFPVal k = etaFVal k - (k : ℝ) * eta k * cVal k := by rfl
public lemma etaB1Val_eq (k : ℕ) :
    etaB1Val k = (etaFVal k) ^ 2 - 2 * (k : ℝ) ^ 2 * eta k * cVal k * etaRPVal k := by rfl
public lemma etaB2Val_eq (k : ℕ) :
    etaB2Val k = (k : ℝ) * (eta k) ^ 2 - 2 * (k : ℝ) ^ 2 * eta k * cVal k * etaRPVal k +
      2 * (etaFPVal k) ^ 2 + 2 * (etaFVal k) ^ 2 := by rfl
public lemma transitionRatioLimit_eq (k : ℕ) :
    transitionRatioLimit k =
      8 * (2 * etaRNonEpsVal k * etaB1Val k + eta k * etaB2Val k) /
        (denomEVal k * psiReal k (eta k)) := by rfl

/-! ### Elementary Real Bounds on Boundary Values -/

/-- `0 ≤ cVal k` for `k ≥ 1`. -/
public lemma cVal_nonneg (k : ℕ) (hk : 1 ≤ k) : 0 ≤ cVal k := by
  unfold cVal
  have := eta_pos hk
  positivity

/-- Uniform bound `cVal k ≤ 1 / (4 * 2^k * (k + 1))` for `k ≥ 1`. -/
public lemma cVal_le {k : ℕ} (hk : 1 ≤ k) :
    cVal k ≤ 1 / (4 * (2 : ℝ) ^ k * ((k : ℝ) + 1)) := by
  unfold cVal
  have hη_pos := eta_pos hk
  have hpow : (eta k) ^ (2 * k) ≤ (radR k) ^ (2 * k) :=
    pow_le_pow_left₀ (le_of_lt hη_pos) (le_of_lt (eta_mem_Ioo hk).2) _
  have hR2k : (radR k) ^ (2 * k) = ((8 + 8 * (k : ℝ)) ^ k)⁻¹ := by
    rw [pow_mul, radR_sq, inv_pow]
  calc (C_k k : ℝ) * (eta k) ^ (2 * k)
      ≤ (C_k k : ℝ) * (radR k) ^ (2 * k) :=
        mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
    _ = (C_k k : ℝ) / (8 + 8 * (k : ℝ)) ^ k := by rw [hR2k, div_eq_mul_inv]
    _ ≤ 1 / (4 * 2 ^ k * ((k : ℝ) + 1)) := C_k_div_eight_add_pow_le hk

private lemma cVal_le_one_sixteenth {k : ℕ} (hk : 1 ≤ k) : cVal k ≤ 1 / 16 := by
  have h1 := cVal_le hk
  have h2k : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    exact_mod_cast this
  have hk1 : (2 : ℝ) ≤ (k : ℝ) + 1 := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hden : (16 : ℝ) ≤ 4 * (2 : ℝ) ^ k * ((k : ℝ) + 1) := by nlinarith
  exact le_trans h1 (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)

private lemma etaRVal_bounds {k : ℕ} (hk : 1 ≤ k) : 3 / 16 < etaRVal k ∧ etaRVal k < 1 / 4 := by
  unfold etaRVal
  have hη_pos := eta_pos hk
  have hη_q := eta_lt_quarter hk
  have hc0 := cVal_nonneg k hk
  have hc16 := cVal_le_one_sixteenth hk
  constructor <;> nlinarith

/-- `0 < etaRPVal k < 1 / 4` for `k ≥ 1`. -/
public lemma etaRPVal_bounds {k : ℕ} (hk : 1 ≤ k) :
    0 < etaRPVal k ∧ etaRPVal k < 1 / 4 := by
  unfold etaRPVal
  have ⟨hlo, hhi⟩ := etaRVal_bounds hk
  have hη_pos := eta_pos hk
  have hη_q := eta_lt_quarter hk
  have hc0 := cVal_nonneg k hk
  have hc16 := cVal_le_one_sixteenth hk
  constructor <;> nlinarith

private lemma denomEpsVal_gt_half {k : ℕ} (hk : 1 ≤ k) : 1 / 2 < denomEpsVal k := by
  unfold denomEpsVal
  linarith [(etaRVal_bounds hk).2]

private lemma R_epsVal_pos {k : ℕ} (hk : 1 ≤ k) : 0 < R_epsVal k := by
  unfold R_epsVal
  have hη_pos := eta_pos hk
  have hR_pos : 0 < etaRVal k := lt_trans (by norm_num) (etaRVal_bounds hk).1
  have hc16 := cVal_le_one_sixteenth hk
  have hden : 0 < denomEpsVal k := lt_trans (by norm_num) (denomEpsVal_gt_half hk)
  have hnum : 0 < eta k + etaRVal k + eta k * (cVal k) ^ 2 - 2 * etaRVal k * cVal k := by
    nlinarith [sq_nonneg (cVal k)]
  exact div_pos hnum hden

/-! ### Power-Series Helpers and Continuity on `closedBall 0 (eta k)` -/

/-- Shared exponential bound helper for `rCount` and dominated sequences. -/
public lemma norm_natCast_le_M_pow {k : ℕ} {a : ℕ → ℕ}
    (ha : ∀ m : ℕ, a m ≤ (32 * k + 48) ^ m) (m : ℕ) :
    ‖(a m : ℂ)‖ ≤ ((32 * k + 48 : ℝ)) ^ m := by
  rw [Complex.norm_natCast]
  have hcast : (a m : ℝ) ≤ ((32 * k + 48 : ℕ) : ℝ) ^ m := by exact_mod_cast ha m
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hcast

/-- `rCount k m ≤ (32 * k + 48)^m`. -/
public lemma rCount_le_M_pow (k m : ℕ) : rCount k m ≤ (32 * k + 48) ^ m :=
  le_trans (le_trans (rCount_le_bCount k m) (bCount_le_pow k m))
    (Nat.pow_le_pow_left (by omega) m)

/-- Match Taylor coefficients of a function agreeing with a convergent power series near `0`. -/
public lemma taylorCoeff_tsum_eq {f : ℂ → ℂ} {a : ℕ → ℂ} {M : ℝ} (hM : 0 < M)
    (ha : ∀ m : ℕ, ‖a m‖ ≤ M ^ m) (heq : (fun z ↦ ∑' m : ℕ, a m * z ^ m) =ᶠ[𝓝 0] f) (n : ℕ) :
    taylorCoeff f n = a n :=
  taylorCoeff_eq_of_hasFPowerSeriesAt
    ((hasFPowerSeriesOnBall_tsum_of_bound hM ha).hasFPowerSeriesAt.congr heq) n

/-- Multiplication of a convergent power series by `z` shifts coefficients by 1. -/
public lemma z_mul_tsum_eq {a : ℕ → ℂ} {M : ℝ} (hM : 0 < M) (ha : ∀ m : ℕ, ‖a m‖ ≤ M ^ m)
    {z : ℂ} (hz : ‖z‖ < M⁻¹) :
    z * (∑' m : ℕ, a m * z ^ m) =
      ∑' m : ℕ, (Nat.casesOn m (0 : ℂ) fun m ↦ a m) * z ^ m := by
  have hs := (summable_norm_mul_pow_of_bound hM ha hz).of_norm
  have hs' : Summable (fun m : ℕ ↦ (Nat.casesOn m (0 : ℂ) fun m ↦ a m) * z ^ m) := by
    rw [← summable_nat_add_iff 1]
    exact (hs.mul_left z).congr fun m ↦ by ring
  rw [hs'.tsum_eq_zero_add, ← tsum_mul_left]
  change _ = 0 * z ^ 0 + _
  rw [zero_mul, zero_add]
  refine tsum_congr fun m ↦ by ring

/-- Subtracting a single absorbing-pattern monomial `c * z^(2k)` from a convergent power series. -/
public lemma tsum_sub_single_eq {a b : ℕ → ℕ} {c : ℕ} {k : ℕ} {M : ℝ} (hM : 0 < M)
    (ha : ∀ m : ℕ, ‖(a m : ℂ)‖ ≤ M ^ m)
    (hrel : ∀ m : ℕ, b m + (if m = 2 * k then c else 0) = a m)
    {z : ℂ} (hz : ‖z‖ < M⁻¹) :
    (∑' m : ℕ, (a m : ℂ) * z ^ m) - (c : ℂ) * z ^ (2 * k) =
      ∑' m : ℕ, (b m : ℂ) * z ^ m := by
  have hsumA : Summable (fun m : ℕ ↦ (a m : ℂ) * z ^ m) :=
    (summable_norm_mul_pow_of_bound hM ha hz).of_norm
  have hsing : Summable (fun m : ℕ ↦ (if m = 2 * k then (c : ℂ) else 0) * z ^ m) := by
    refine summable_of_ne_finset_zero (s := {2 * k}) fun m hm ↦ ?_
    simp only [Finset.mem_singleton] at hm; simp [hm]
  have htsum_sing : ∑' m : ℕ, (if m = 2 * k then (c : ℂ) else 0) * z ^ m =
      (c : ℂ) * z ^ (2 * k) := by
    rw [tsum_eq_single (2 * k)]
    · simp
    · intro m hm; simp [hm]
  rw [← htsum_sing, ← hsumA.tsum_sub hsing]
  refine tsum_congr fun m ↦ ?_
  have hcast : (b m : ℂ) + (if m = 2 * k then (c : ℂ) else 0) = (a m : ℂ) := by
    split_ifs with hm
    · exact_mod_cast (by simpa [hm] using hrel m)
    · exact_mod_cast (by simpa [hm] using hrel m)
  linear_combination -z ^ m * hcast

/-- Open disk `ball 0 (eta k)` lies inside `deltaDomain (eta k) (radR k / eta k) φ`. -/
public lemma ball_eta_subset_deltaDomain {k : ℕ} (hk : 1 ≤ k) {φ : ℝ}
    (hφ0 : 0 < φ) (hφ : φ < Real.pi / 2) :
    Metric.ball (0 : ℂ) (eta k) ⊆ deltaDomain (eta k : ℂ) (radR k / eta k) φ := by
  have hη_pos := eta_pos hk
  have hη_ne : (eta k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hη_pos)
  have hR_gt : 1 < radR k / eta k := (one_lt_div hη_pos).mpr (eta_mem_Ioo hk).2
  have hsub := ball_subset_deltaDomain hη_ne hR_gt hφ0 hφ
  rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη_pos] at hsub

/-- Full-neighborhood continuity of `sqrtDelta k` at every point of `closedBall 0 (eta k)`. -/
public lemma continuousAt_sqrtDelta_of_mem_closedBall {k : ℕ} (hk : 1 ≤ k) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) (eta k)) : ContinuousAt (sqrtDelta k) z := by
  have hη_pos := eta_pos hk
  have hη_ne : (eta k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hη_pos)
  have hz_rad : z ∈ Metric.ball (0 : ℂ) (radR k) :=
    Metric.closedBall_subset_ball (eta_mem_Ioo hk).2 hz
  have hpsi : ContinuousAt (sqrtPsi k) z :=
    ((differentiableOn_sqrtPsi hk).differentiableAt
      (Metric.isOpen_ball.mem_nhds hz_rad)).continuousAt
  have hfac : ContinuousAt (fun w : ℂ ↦ (1 - w / (eta k : ℂ)) ^ (1 / 2 : ℂ)) z := by
    by_cases hze : z = (eta k : ℂ)
    · subst hze
      have h0 : ContinuousAt (fun u : ℂ ↦ u ^ (1 / 2 : ℂ)) (1 - (eta k : ℂ) / (eta k : ℂ)) := by
        rw [div_self hη_ne, sub_self]
        exact Complex.continuousAt_cpow_const_of_re_pos (Or.inl (le_refl 0)) (by norm_num)
      exact ContinuousAt.comp (g := fun u : ℂ ↦ u ^ (1 / 2 : ℂ))
        (f := fun w : ℂ ↦ 1 - w / (eta k : ℂ)) h0 (by fun_prop)
    · have hslit : 1 - z / (eta k : ℂ) ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff]
        have hz_le : ‖z‖ ≤ eta k := mem_closedBall_zero_iff.mp hz
        have hdiv_le : ‖z / (eta k : ℂ)‖ ≤ 1 := by
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη_pos]
          exact (div_le_one hη_pos).mpr hz_le
        have hre_nonneg : 0 ≤ (1 - z / (eta k : ℂ)).re := by
          simp only [sub_re, one_re]
          linarith [Complex.re_le_norm (z / (eta k : ℂ))]
        rcases eq_or_lt_of_le hre_nonneg with hre0 | hre_pos
        · right
          intro him0
          have h1 : (z / (eta k : ℂ)).re = 1 := by simp only [sub_re, one_re] at hre0; linarith
          have h2 : (z / (eta k : ℂ)).im = 0 := by
            simp only [sub_im, one_im, zero_sub, neg_eq_zero] at him0; exact him0
          exact hze ((div_eq_one_iff_eq hη_ne).mp (Complex.ext h1 h2))
        · exact Or.inl hre_pos
      exact ContinuousAt.comp (g := fun u : ℂ ↦ u ^ (1 / 2 : ℂ))
        (f := fun w : ℂ ↦ 1 - w / (eta k : ℂ)) (continuousAt_cpow_const hslit) (by fun_prop)
  have hfun : sqrtDelta k = fun w ↦ (1 - w / (eta k : ℂ)) ^ (1 / 2 : ℂ) * sqrtPsi k w :=
    funext (sqrtDelta_eq_mul k)
  rw [hfun]
  exact hfac.mul hpsi

/-- Full-neighborhood continuity of `R_analytic k` at every point of `closedBall 0 (eta k)`. -/
public lemma continuousAt_R_analytic_of_mem_closedBall {k : ℕ} (hk : 1 ≤ k) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) (eta k)) : ContinuousAt (R_analytic k) z := by
  by_cases hz0 : z = 0
  · subst hz0
    have hφ0 : (0 : ℝ) < Real.pi / 4 := by positivity
    have hφ : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
    have hR_ball : DifferentiableOn ℂ (R_analytic k) (Metric.ball 0 (eta k)) :=
      (differentiableOn_R_analytic hk hφ0 hφ).mono (ball_eta_subset_deltaDomain hk hφ0 hφ)
    exact (hR_ball.differentiableAt (Metric.ball_mem_nhds 0 (eta_pos hk))).continuousAt
  · have hq : ContinuousAt (fun w : ℂ ↦ ((rPoly k).eval w - sqrtDelta k w) / (4 * w)) z :=
      ((rPoly k).continuous.continuousAt.sub (continuousAt_sqrtDelta_of_mem_closedBall hk hz)).div
        (continuousAt_const.mul continuousAt_id) (mul_ne_zero (by norm_num) hz0)
    refine hq.congr ?_
    filter_upwards [eventually_ne_nhds hz0] with w hw
    exact (R_analytic_of_ne_zero k hw).symm

/-! ### Exact Boundary Identities at `z = η_k` -/

/-- `Cterm k (eta k) = cVal k`. -/
public lemma Cterm_eta (k : ℕ) : Cterm k (eta k : ℂ) = (cVal k : ℂ) := by
  simp [Cterm, cVal]

/-- `(eta k : ℂ) * R_analytic k (eta k : ℂ) = (etaRVal k : ℂ)`. -/
public lemma eta_mul_R_analytic_eta {k : ℕ} (hk : 1 ≤ k) :
    (eta k : ℂ) * R_analytic k (eta k : ℂ) = (etaRVal k : ℂ) := by
  have h := four_mul_z_mul_R_analytic k (eta k : ℂ)
  rw [rPoly_eval, sqrtDelta_eta hk, sub_zero] at h
  have h4 : (4 : ℂ) * ((eta k : ℂ) * R_analytic k (eta k : ℂ)) = (4 : ℂ) * (etaRVal k : ℂ) := by
    rw [← mul_assoc, h]
    unfold etaRVal cVal
    push_cast
    have hp : (eta k : ℂ) * (eta k : ℂ) ^ (2 * k) = (eta k : ℂ) ^ (2 * k + 1) := by
      rw [pow_succ']
    linear_combination -2 * (C_k k : ℂ) * hp
  exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) h4

/-- `(eta k : ℂ) * RP_analytic k (eta k : ℂ) = (etaRPVal k : ℂ)`. -/
public lemma eta_mul_RP_analytic_eta {k : ℕ} (hk : 1 ≤ k) :
    (eta k : ℂ) * RP_analytic k (eta k : ℂ) = (etaRPVal k : ℂ) := by
  rw [RP_analytic, mul_sub, eta_mul_R_analytic_eta hk, Cterm_eta, etaRPVal]
  push_cast; ring

/-- `denomEps k (eta k : ℂ) = (denomEpsVal k : ℂ)`. -/
public lemma denomEps_eta {k : ℕ} (hk : 1 ≤ k) :
    denomEps k (eta k : ℂ) = (denomEpsVal k : ℂ) := by
  rw [denomEps, mul_assoc, eta_mul_R_analytic_eta hk, denomEpsVal]
  push_cast; ring

/-- `R_eps_analytic k (eta k : ℂ) = (R_epsVal k : ℂ)`. -/
public lemma R_eps_analytic_eta {k : ℕ} (hk : 1 ≤ k) :
    R_eps_analytic k (eta k : ℂ) = (R_epsVal k : ℂ) := by
  rw [R_eps_analytic, denomEps_eta hk, Cterm_eta, R_epsVal]
  have hR := eta_mul_R_analytic_eta hk
  push_cast
  congr 1
  linear_combination (1 - 2 * (cVal k : ℂ)) * hR

/-- `(eta k : ℂ) * R_nonEps_analytic k (eta k : ℂ) = (etaRNonEpsVal k : ℂ)`. -/
public lemma eta_mul_R_nonEps_analytic_eta {k : ℕ} (hk : 1 ≤ k) :
    (eta k : ℂ) * R_nonEps_analytic k (eta k : ℂ) = (etaRNonEpsVal k : ℂ) := by
  rw [R_nonEps_analytic, mul_sub, eta_mul_R_analytic_eta hk, R_eps_analytic_eta hk, etaRNonEpsVal]
  push_cast; ring

/-- `denomF k (eta k : ℂ) = (etaRNonEpsVal k : ℂ)`. -/
public lemma denomF_eta {k : ℕ} (hk : 1 ≤ k) :
    denomF k (eta k : ℂ) = (etaRNonEpsVal k : ℂ) := by
  rw [denomF, sqrtDelta_eta hk, zero_add, eta_mul_R_nonEps_analytic_eta hk]

/-- `denomE k (eta k : ℂ) = (denomEVal k : ℂ)`. -/
public lemma denomE_eta {k : ℕ} (hk : 1 ≤ k) :
    denomE k (eta k : ℂ) = (denomEVal k : ℂ) := by
  rw [denomE, sqrtDelta_eta hk, zero_add, mul_assoc, eta_mul_R_nonEps_analytic_eta hk, denomEVal]
  push_cast; ring

/-! ### Non-Vanishing of `denomEps`, Taylor Coefficients of `R_{ε,k}` & `R_{\bar{ε},k}` -/

/-- `denomEps k z ≠ 0` throughout `closedBall 0 (eta k)`. -/
public lemma denomEps_ne_zero_closedBall {k : ℕ} (hk : 1 ≤ k) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) (eta k)) : denomEps k z ≠ 0 := by
  have hφ0 : (0 : ℝ) < Real.pi / 4 := by positivity
  have hφ : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
  have hη_pos := eta_pos hk
  have hR_ball : DifferentiableOn ℂ (R_analytic k) (Metric.ball 0 (eta k)) :=
    (differentiableOn_R_analytic hk hφ0 hφ).mono (ball_eta_subset_deltaDomain hk hφ0 hφ)
  have hf_diff : DifferentiableOn ℂ (fun w : ℂ ↦ 2 * w * R_analytic k w) (Metric.ball 0 (eta k)) :=
    ((differentiableOn_const 2).mul differentiableOn_id).mul hR_ball
  have hf_cont : ContinuousOn (fun w : ℂ ↦ 2 * w * R_analytic k w) (Metric.closedBall 0 (eta k)) :=
    ((continuousOn_const.mul continuousOn_id).mul (continuousOn_R_analytic_closedBall hk))
  set a : ℕ → ℝ := fun m ↦ Nat.casesOn m 0 fun m ↦ 2 * (rCount k m : ℝ)
  have ha_nonneg : ∀ m : ℕ, 0 ≤ a m := fun m ↦ by cases m <;> dsimp [a] <;> positivity
  have ha_coeff : ∀ m : ℕ, taylorCoeff (fun w : ℂ ↦ 2 * w * R_analytic k w) m = (a m : ℂ) := by
    set M : ℝ := (32 * k + 48 : ℝ)
    have hM : 0 < M := by positivity
    have hboundR : ∀ m : ℕ, ‖(rCount k m : ℂ)‖ ≤ M ^ m := norm_natCast_le_M_pow (rCount_le_M_pow k)
    have hboundA : ∀ m : ℕ, ‖(a m : ℂ)‖ ≤ (2 * M) ^ m := fun m ↦ by
      cases m with
      | zero => simp [a]
      | succ m =>
          dsimp only [a]
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          have hR : (rCount k m : ℝ) ≤ M ^ m := by simpa using hboundR m
          have hM1 : 1 ≤ M := by simp only [M]; linarith
          calc 2 * (rCount k m : ℝ) ≤ 2 * M ^ m := by linarith
            _ ≤ 2 * M ^ (m + 1) :=
                mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM1 (Nat.le_succ m)) (by norm_num)
            _ ≤ 2 ^ (m + 1) * M ^ (m + 1) := by
                gcongr
                have : 2 ^ 1 ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
                exact_mod_cast this
            _ = (2 * M) ^ (m + 1) := (mul_pow 2 M (m + 1)).symm
    refine taylorCoeff_tsum_eq (show 0 < 2 * M by positivity) hboundA ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hη_pos,
      Metric.ball_mem_nhds (0 : ℂ) (inv_pos.mpr hM)] with w hwη hwM
    have hsumR := hasSum_taylorCoeff_on_ball hR_ball hwη
    simp_rw [taylorCoeff_R_analytic hk] at hsumR
    rw [← hsumR.tsum_eq, mul_assoc, z_mul_tsum_eq hM hboundR (mem_ball_zero_iff.mp hwM),
      ← tsum_mul_left]
    refine tsum_congr fun m ↦ by
      cases m with
      | zero => simp [a]
      | succ m => simp [a]; ring
  have hnorm := norm_le_re_at_boundary hη_pos hf_diff hf_cont ha_nonneg ha_coeff hz
  have hval : (2 * (eta k : ℂ) * R_analytic k (eta k : ℂ)).re = 2 * etaRVal k := by
    rw [mul_assoc, eta_mul_R_analytic_eta hk,
      show (2 : ℂ) * (etaRVal k : ℂ) = ((2 * etaRVal k : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]
  rw [hval] at hnorm
  intro h0
  have heq : 2 * z * R_analytic k z = 1 := by
    unfold denomEps at h0
    linear_combination -h0
  have h1 : ‖2 * z * R_analytic k z‖ = 1 := by rw [heq, norm_one]
  linarith [(etaRVal_bounds hk).2]

/-- `R_eps_analytic k` is holomorphic on `ball 0 (eta k)`. -/
public lemma differentiableOn_R_eps_ball {k : ℕ} (hk : 1 ≤ k) :
    DifferentiableOn ℂ (R_eps_analytic k) (Metric.ball 0 (eta k)) := by
  have hφ0 : (0 : ℝ) < Real.pi / 4 := by positivity
  have hφ : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
  have hR : DifferentiableOn ℂ (R_analytic k) (Metric.ball 0 (eta k)) :=
    (differentiableOn_R_analytic hk hφ0 hφ).mono (ball_eta_subset_deltaDomain hk hφ0 hφ)
  have hC : DifferentiableOn ℂ (Cterm k) (Metric.ball 0 (eta k)) :=
    (differentiableOn_const _).mul (differentiableOn_id.pow _)
  refine DifferentiableOn.div ?_ ((differentiableOn_const 1).sub
    (((differentiableOn_const 2).mul differentiableOn_id).mul hR)) ?_
  · exact (((differentiableOn_id.add (differentiableOn_id.mul hR)).add
      (differentiableOn_id.mul (hC.pow 2))).sub
      ((((differentiableOn_const 2).mul differentiableOn_id).mul hR).mul hC))
  · exact fun z hz ↦ denomEps_ne_zero_closedBall hk (Metric.ball_subset_closedBall hz)

/-- `R_eps_analytic k` is continuous on `closedBall 0 (eta k)`. -/
public lemma continuousOn_R_eps_closedBall {k : ℕ} (hk : 1 ≤ k) :
    ContinuousOn (R_eps_analytic k) (Metric.closedBall 0 (eta k)) := by
  have hR := continuousOn_R_analytic_closedBall hk
  have hC : ContinuousOn (Cterm k) (Metric.closedBall 0 (eta k)) :=
    continuousOn_const.mul (continuousOn_id.pow _)
  refine ContinuousOn.div ?_ (continuousOn_const.sub
    ((continuousOn_const.mul continuousOn_id).mul hR))
    (fun z hz ↦ denomEps_ne_zero_closedBall hk hz)
  exact ((continuousOn_id.add (continuousOn_id.mul hR)).add
    (continuousOn_id.mul (hC.pow 2))).sub
    (((continuousOn_const.mul continuousOn_id).mul hR).mul hC)

/-- Exact Taylor coefficients of `R_eps_analytic k`: `[z^n] R_{ε,k}(z) = rEpsCount k n`. -/
public theorem taylorCoeff_R_eps_analytic {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    taylorCoeff (R_eps_analytic k) n = (rEpsCount k n : ℂ) := by
  set M : ℝ := (32 * k + 48 : ℝ)
  have hM : 0 < M := by positivity
  have hboundR : ∀ m : ℕ, ‖(rCount k m : ℂ)‖ ≤ M ^ m := norm_natCast_le_M_pow (rCount_le_M_pow k)
  have hboundRP : ∀ m : ℕ, ‖(rPCount k m : ℂ)‖ ≤ M ^ m := norm_natCast_le_M_pow fun m ↦ by
    have := rPCount_add_absorbing hk m; exact le_trans (by omega) (rCount_le_M_pow k m)
  have hboundEps : ∀ m : ℕ, ‖(rEpsCount k m : ℂ)‖ ≤ M ^ m := norm_natCast_le_M_pow fun m ↦ by
    have := rEpsCount_add_rNonEpsCount k m; exact le_trans (by omega) (rCount_le_M_pow k m)
  have hboundPEps : ∀ m : ℕ, ‖(rPEpsCount k m : ℂ)‖ ≤ M ^ m := norm_natCast_le_M_pow fun m ↦ by
    have := rPEpsCount_add_absorbing hk m
    have := rEpsCount_add_rNonEpsCount k m
    exact le_trans (by omega) (rCount_le_M_pow k m)
  have hboundPNonEps : ∀ m : ℕ, ‖(rPNonEpsCount k m : ℂ)‖ ≤ M ^ m :=
    norm_natCast_le_M_pow fun m ↦ by
    have := rPEpsCount_add_rPNonEpsCount k m
    have := rPCount_add_absorbing hk m
    exact le_trans (by omega) (rCount_le_M_pow k m)
  set FR : ℂ → ℂ := fun z ↦ ∑' m : ℕ, (rCount k m : ℂ) * z ^ m
  set FE : ℂ → ℂ := fun z ↦ ∑' m : ℕ, (rEpsCount k m : ℂ) * z ^ m
  have hφ0 : (0 : ℝ) < Real.pi / 4 := by positivity
  have hφ : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
  have hR_ball : DifferentiableOn ℂ (R_analytic k) (Metric.ball 0 (eta k)) :=
    (differentiableOn_R_analytic hk hφ0 hφ).mono (ball_eta_subset_deltaDomain hk hφ0 hφ)
  refine taylorCoeff_tsum_eq hM hboundEps ?_ n
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (inv_pos.mpr (show 0 < 2 * M by positivity)),
    Metric.ball_mem_nhds (0 : ℂ) (eta_pos hk)] with z hz2M hzη
  have hz : ‖z‖ < (2 * M)⁻¹ := mem_ball_zero_iff.mp hz2M
  have hzM : ‖z‖ < M⁻¹ := lt_trans hz (by rw [inv_lt_inv₀ (by positivity) hM]; linarith)
  have hFRz : FR z = R_analytic k z := by
    have hs := hasSum_taylorCoeff_on_ball hR_ball hzη
    simp_rw [taylorCoeff_R_analytic hk] at hs
    exact hs.tsum_eq
  have hsumE : Summable (fun m : ℕ ↦ (rEpsCount k m : ℂ) * z ^ m) :=
    (summable_norm_mul_pow_of_bound hM hboundEps hzM).of_norm
  have hsumR : Summable (fun m : ℕ ↦ (rCount k m : ℂ) * z ^ m) :=
    (summable_norm_mul_pow_of_bound hM hboundR hzM).of_norm
  have hPE_sum : FE z - Cterm k z = ∑' m : ℕ, (rPEpsCount k m : ℂ) * z ^ m :=
    tsum_sub_single_eq hM hboundEps (rPEpsCount_add_absorbing hk) hzM
  have hRP_sum : FR z - Cterm k z = ∑' m : ℕ, (rPCount k m : ℂ) * z ^ m :=
    tsum_sub_single_eq hM hboundR (rPCount_add_absorbing hk) hzM
  have hPNE_sum : (FR z - Cterm k z) - (FE z - Cterm k z) =
      ∑' m : ℕ, (rPNonEpsCount k m : ℂ) * z ^ m := by
    rw [hRP_sum, hPE_sum]
    have h1 := (summable_norm_mul_pow_of_bound hM hboundRP hzM).of_norm
    have h2 := (summable_norm_mul_pow_of_bound hM hboundPEps hzM).of_norm
    rw [← h1.tsum_sub h2]
    refine tsum_congr fun m ↦ ?_
    have hpart : (rPEpsCount k m : ℂ) + (rPNonEpsCount k m : ℂ) = (rPCount k m : ℂ) := by
      exact_mod_cast rPEpsCount_add_rPNonEpsCount k m
    linear_combination -z ^ m * hpart
  have hPE0 : rPEpsCount k 0 = 0 := by
    have := rPEpsCount_add_absorbing hk 0; rw [rEpsCount_zero] at this; omega
  have hRP0 : rPCount k 0 = 0 := by
    have := rPCount_add_absorbing hk 0; rw [rCount_zero] at this; omega
  have hPNE0 : rPNonEpsCount k 0 = 0 := by
    have := rPEpsCount_add_rPNonEpsCount k 0; rw [hRP0] at this; omega
  have hFE_shift : FE z = z + ∑' m : ℕ, (rEpsCount k (m + 2) : ℂ) * z ^ (m + 2) := by
    dsimp only [FE]
    rw [hsumE.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hsumE).tsum_eq_zero_add]
    simp only [rEpsCount_zero, rEpsCount_one, Nat.cast_zero, Nat.cast_one, zero_mul, zero_add,
      one_mul, pow_one]
  have hzR : z * FR z = ∑' m : ℕ, (rCount k (m + 1) : ℂ) * z ^ (m + 2) := by
    dsimp only [FR]
    rw [hsumR.tsum_eq_zero_add]
    simp only [rCount_zero, Nat.cast_zero, zero_mul, zero_add]
    rw [← tsum_mul_left]; refine tsum_congr fun m ↦ by ring
  have hterm1 : z * ((FE z - Cterm k z) * (FR z - Cterm k z)) =
      ∑' m : ℕ, (∑ i ∈ Finset.range m,
        (rPEpsCount k (i + 1) : ℂ) * (rPCount k (m - i) : ℂ)) * z ^ (m + 2) := by
    rw [hPE_sum, hRP_sum]
    exact mul_tsum_mul_tsum_of_bound hM hboundPEps hboundRP (by simp [hPE0]) (by simp [hRP0]) hz
  have hterm2 : z * (((FR z - Cterm k z) - (FE z - Cterm k z)) * (FE z - Cterm k z)) =
      ∑' m : ℕ, (∑ i ∈ Finset.range m,
        (rPNonEpsCount k (i + 1) : ℂ) * (rPEpsCount k (m - i) : ℂ)) * z ^ (m + 2) := by
    rw [hPNE_sum, hPE_sum]
    exact mul_tsum_mul_tsum_of_bound hM hboundPNonEps hboundPEps
      (by simp [hPNE0]) (by simp [hPE0]) hz
  have hterm3 : z * (FE z * FE z) =
      ∑' m : ℕ, (∑ i ∈ Finset.range m,
        (rEpsCount k (i + 1) : ℂ) * (rEpsCount k (m - i) : ℂ)) * z ^ (m + 2) :=
    mul_tsum_mul_tsum_of_bound hM hboundEps hboundEps
      (by simp [rEpsCount_zero]) (by simp [rEpsCount_zero]) hz
  have hs0 : Summable (fun m : ℕ ↦ (rCount k (m + 1) : ℂ) * z ^ (m + 2)) :=
    (((summable_nat_add_iff 1).mpr hsumR).mul_left z).congr fun m ↦ by ring
  have hs1 := summable_cauchy_shift_of_bound hM hboundPEps hboundRP hz
  have hs2 := summable_cauchy_shift_of_bound hM hboundPNonEps hboundPEps hz
  have hs3 := summable_cauchy_shift_of_bound hM hboundEps hboundEps hz
  have heq_FE : FE z = z + z * FR z + z * ((FE z - Cterm k z) * (FR z - Cterm k z)) +
      z * (((FR z - Cterm k z) - (FE z - Cterm k z)) * (FE z - Cterm k z)) +
      z * (FE z * FE z) := by
    calc FE z = z + ∑' m : ℕ, (rEpsCount k (m + 2) : ℂ) * z ^ (m + 2) := hFE_shift
      _ = z + ((∑' m : ℕ, (rCount k (m + 1) : ℂ) * z ^ (m + 2)) +
            ((∑' m : ℕ, (∑ i ∈ Finset.range m,
                (rPEpsCount k (i + 1) : ℂ) * (rPCount k (m - i) : ℂ)) * z ^ (m + 2)) +
              ((∑' m : ℕ, (∑ i ∈ Finset.range m,
                (rPNonEpsCount k (i + 1) : ℂ) * (rPEpsCount k (m - i) : ℂ)) * z ^ (m + 2)) +
              ∑' m : ℕ, (∑ i ∈ Finset.range m,
                (rEpsCount k (i + 1) : ℂ) * (rEpsCount k (m - i) : ℂ)) * z ^ (m + 2)))) := by
          rw [← hs2.tsum_add hs3, ← hs1.tsum_add (hs2.add hs3),
            ← hs0.tsum_add (hs1.add (hs2.add hs3))]
          congr 1; refine tsum_congr fun m ↦ ?_
          have hrec : (rEpsCount k (m + 2) : ℂ) = (rCount k (m + 1) : ℂ) +
              (∑ i ∈ Finset.range m, ((rPEpsCount k (i + 1) : ℂ) * (rPCount k (m - i) : ℂ) +
                (rPNonEpsCount k (i + 1) : ℂ) * (rPEpsCount k (m - i) : ℂ))) +
              (∑ i ∈ Finset.range m, (rEpsCount k (i + 1) : ℂ) * (rEpsCount k (m - i) : ℂ)) := by
            exact_mod_cast rEpsCount_succ_succ k m
          rw [hrec, Finset.sum_add_distrib]; ring
      _ = _ := by rw [← hzR, ← hterm1, ← hterm2, ← hterm3]; ring
  rw [hFRz] at heq_FE
  have hden_ne : denomEps k z ≠ 0 :=
    denomEps_ne_zero_closedBall hk (Metric.ball_subset_closedBall hzη)
  rw [R_eps_analytic, eq_div_iff hden_ne]
  unfold denomEps
  linear_combination heq_FE

/-- Exact Taylor coefficients of `R_nonEps_analytic k`:
`[z^n] R_{\bar{ε},k}(z) = rNonEpsCount k n`. -/
public theorem taylorCoeff_R_nonEps_analytic {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    taylorCoeff (R_nonEps_analytic k) n = (rNonEpsCount k n : ℂ) := by
  set M : ℝ := (32 * k + 48 : ℝ)
  have hM : 0 < M := by positivity
  have hboundR : ∀ m : ℕ, ‖(rCount k m : ℂ)‖ ≤ M ^ m := norm_natCast_le_M_pow (rCount_le_M_pow k)
  have hboundEps : ∀ m : ℕ, ‖(rEpsCount k m : ℂ)‖ ≤ M ^ m := norm_natCast_le_M_pow fun m ↦ by
    have := rEpsCount_add_rNonEpsCount k m; exact le_trans (by omega) (rCount_le_M_pow k m)
  have hboundNE : ∀ m : ℕ, ‖(rNonEpsCount k m : ℂ)‖ ≤ M ^ m := norm_natCast_le_M_pow fun m ↦ by
    have := rEpsCount_add_rNonEpsCount k m; exact le_trans (by omega) (rCount_le_M_pow k m)
  have hφ0 : (0 : ℝ) < Real.pi / 4 := by positivity
  have hφ : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
  have hR_ball : DifferentiableOn ℂ (R_analytic k) (Metric.ball 0 (eta k)) :=
    (differentiableOn_R_analytic hk hφ0 hφ).mono (ball_eta_subset_deltaDomain hk hφ0 hφ)
  refine taylorCoeff_tsum_eq hM hboundNE ?_ n
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (inv_pos.mpr hM),
    Metric.ball_mem_nhds (0 : ℂ) (eta_pos hk)] with z hzM hzη
  have hsumR := hasSum_taylorCoeff_on_ball hR_ball hzη
  have hsumE := hasSum_taylorCoeff_on_ball (differentiableOn_R_eps_ball hk) hzη
  simp_rw [taylorCoeff_R_analytic hk] at hsumR
  simp_rw [taylorCoeff_R_eps_analytic hk] at hsumE
  rw [R_nonEps_analytic, ← hsumR.tsum_eq, ← hsumE.tsum_eq]
  have h1 := (summable_norm_mul_pow_of_bound hM hboundR (mem_ball_zero_iff.mp hzM)).of_norm
  have h2 := (summable_norm_mul_pow_of_bound hM hboundEps (mem_ball_zero_iff.mp hzM)).of_norm
  rw [← h1.tsum_sub h2]
  refine tsum_congr fun m ↦ ?_
  have hpart : (rEpsCount k m : ℂ) + (rNonEpsCount k m : ℂ) = (rCount k m : ℂ) := by
    exact_mod_cast rEpsCount_add_rNonEpsCount k m
  linear_combination z ^ m * hpart

/-! ### Positivity of `etaRNonEpsVal` and Non-Vanishing of `denomF` and `denomE` -/

/-- `k * η_k^2 ≤ etaRNonEpsVal k < 1 / 4` for `k ≥ 1`. -/
public lemma etaRNonEpsVal_bounds {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) * (eta k) ^ 2 ≤ etaRNonEpsVal k ∧ etaRNonEpsVal k < 1 / 4 := by
  have hη_pos := eta_pos hk
  have hupper : etaRNonEpsVal k < 1 / 4 := by
    unfold etaRNonEpsVal
    have hR := (etaRVal_bounds hk).2
    have hE := R_epsVal_pos hk
    nlinarith
  refine ⟨?_, hupper⟩
  have hφ0 : (0 : ℝ) < Real.pi / 4 := by positivity
  have hφ : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
  have hR_ball : DifferentiableOn ℂ (R_analytic k) (Metric.ball 0 (eta k)) :=
    (differentiableOn_R_analytic hk hφ0 hφ).mono (ball_eta_subset_deltaDomain hk hφ0 hφ)
  have hNE_ball : DifferentiableOn ℂ (R_nonEps_analytic k) (Metric.ball 0 (eta k)) :=
    hR_ball.sub (differentiableOn_R_eps_ball hk)
  have hNE_cont : ContinuousOn (R_nonEps_analytic k) (Metric.closedBall 0 (eta k)) :=
    (continuousOn_R_analytic_closedBall hk).sub (continuousOn_R_eps_closedBall hk)
  have hge_inner : ∀ t : ℝ, 0 < t → t < 1 →
      (k : ℝ) * (t * eta k) ≤ (R_nonEps_analytic k ((t * eta k : ℝ) : ℂ)).re := by
    intro t ht0 ht1
    have ht_ball : ((t * eta k : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) (eta k) := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos ht0 hη_pos)]
      nlinarith
    have hsum := hasSum_taylorCoeff_on_ball hNE_ball ht_ball
    simp_rw [taylorCoeff_R_nonEps_analytic hk] at hsum
    have hre : HasSum (fun m : ℕ ↦ (rNonEpsCount k m : ℝ) * (t * eta k) ^ m)
        (R_nonEps_analytic k ((t * eta k : ℝ) : ℂ)).re := by
      refine (Complex.reCLM.hasSum hsum).congr_fun fun m ↦ ?_
      simp only [Complex.reCLM_apply, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    have hle := hre.summable.le_tsum 1 fun m _ ↦ by
      have : 0 ≤ t * eta k := le_of_lt (mul_pos ht0 hη_pos)
      positivity
    rw [hre.tsum_eq, rNonEpsCount_one, pow_one] at hle
    exact hle
  have ht_lhs : Tendsto (fun t : ℝ ↦ (k : ℝ) * (t * eta k)) (𝓝[<] (1 : ℝ))
      (𝓝 ((k : ℝ) * eta k)) := by
    have hc : Continuous (fun t : ℝ ↦ (k : ℝ) * (t * eta k)) := by fun_prop
    simpa using (hc.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have ht_rhs : Tendsto (fun t : ℝ ↦ (R_nonEps_analytic k ((t * eta k : ℝ) : ℂ)).re)
      (𝓝[<] (1 : ℝ)) (𝓝 (R_nonEps_analytic k (eta k : ℂ)).re) := by
    have hη_mem : (eta k : ℂ) ∈ Metric.closedBall (0 : ℂ) (eta k) := by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη_pos]
    have hmap : Tendsto (fun t : ℝ ↦ ((t * eta k : ℝ) : ℂ)) (𝓝[<] (1 : ℝ))
        (𝓝[Metric.closedBall 0 (eta k)] (eta k : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : Continuous (fun t : ℝ ↦ ((t * eta k : ℝ) : ℂ)) := by fun_prop
        simpa using (hc.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
        rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (mul_pos ht.1 hη_pos)]
        nlinarith [ht.1, ht.2]
    exact Complex.continuous_re.continuousAt.tendsto.comp ((hNE_cont _ hη_mem).tendsto.comp hmap)
  have hlim : (k : ℝ) * eta k ≤ (R_nonEps_analytic k (eta k : ℂ)).re :=
    le_of_tendsto_of_tendsto ht_lhs ht_rhs (by
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
      exact hge_inner t ht.1 ht.2)
  have hre_eq : eta k * (R_nonEps_analytic k (eta k : ℂ)).re = etaRNonEpsVal k := by
    have h := congr_arg Complex.re (eta_mul_R_nonEps_analytic_eta hk)
    simpa [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using h
  nlinarith

/-- Non-vanishing of `denomF k` and `denomE k` throughout `closedBall 0 (eta k)`. -/
public lemma denomF_and_denomE_ne_zero_closedBall {k : ℕ} (hk : 1 ≤ k) :
    (∀ z ∈ Metric.closedBall (0 : ℂ) (eta k), denomF k z ≠ 0) ∧
    (∀ z ∈ Metric.closedBall (0 : ℂ) (eta k), denomE k z ≠ 0) := by
  have hφ0 : (0 : ℝ) < Real.pi / 4 := by positivity
  have hφ : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
  have hη_pos := eta_pos hk
  have hR_ball : DifferentiableOn ℂ (R_analytic k) (Metric.ball 0 (eta k)) :=
    (differentiableOn_R_analytic hk hφ0 hφ).mono (ball_eta_subset_deltaDomain hk hφ0 hφ)
  have hRe_ball := differentiableOn_R_eps_ball hk
  have hRP_ball : DifferentiableOn ℂ (RP_analytic k) (Metric.ball 0 (eta k)) :=
    hR_ball.sub ((differentiableOn_const _).mul (differentiableOn_id.pow _))
  have hR_cont := continuousOn_R_analytic_closedBall hk
  have hRe_cont := continuousOn_R_eps_closedBall hk
  have hRP_cont : ContinuousOn (RP_analytic k) (Metric.closedBall 0 (eta k)) :=
    hR_cont.sub (continuousOn_const.mul (continuousOn_id.pow _))
  set gF : ℂ → ℂ := fun z ↦
    z + 2 * z * RP_analytic k z + z * R_analytic k z + z * R_eps_analytic k z
  set gE : ℂ → ℂ := fun z ↦ 2 * z * RP_analytic k z + 2 * z * R_eps_analytic k z
  have hgF_rel : ∀ z : ℂ, denomF k z = 1 - gF z := fun z ↦ by
    have h4 := four_mul_z_mul_R_analytic k z
    rw [rPoly_eval] at h4
    have hp : z * z ^ (2 * k) = z ^ (2 * k + 1) := by rw [pow_succ']
    dsimp only [gF, denomF, R_nonEps_analytic, RP_analytic, Cterm]
    linear_combination h4 - 2 * (C_k k : ℂ) * hp
  have hgE_rel : ∀ z : ℂ, denomE k z = 1 - gE z := fun z ↦ by
    have h4 := four_mul_z_mul_R_analytic k z
    rw [rPoly_eval] at h4
    have hp : z * z ^ (2 * k) = z ^ (2 * k + 1) := by rw [pow_succ']
    dsimp only [gE, denomE, R_nonEps_analytic, RP_analytic, Cterm]
    linear_combination h4 - 2 * (C_k k : ℂ) * hp
  set M : ℝ := (32 * k + 48 : ℝ)
  have hM : 0 < M := by positivity
  have hM1 : 1 ≤ M := by simp only [M]; linarith
  have hboundR : ∀ m : ℕ, ‖(rCount k m : ℂ)‖ ≤ M ^ m := norm_natCast_le_M_pow (rCount_le_M_pow k)
  have hboundRP : ∀ m : ℕ, ‖(rPCount k m : ℂ)‖ ≤ M ^ m := norm_natCast_le_M_pow fun m ↦ by
    have := rPCount_add_absorbing hk m; exact le_trans (by omega) (rCount_le_M_pow k m)
  have hboundEps : ∀ m : ℕ, ‖(rEpsCount k m : ℂ)‖ ≤ M ^ m := norm_natCast_le_M_pow fun m ↦ by
    have := rEpsCount_add_rNonEpsCount k m; exact le_trans (by omega) (rCount_le_M_pow k m)
  set aF : ℕ → ℝ := fun m ↦ match m with
    | 0 => 0
    | 1 => 1
    | m + 2 => 2 * (rPCount k (m + 1) : ℝ) + (rCount k (m + 1) : ℝ) + (rEpsCount k (m + 1) : ℝ)
  set aE : ℕ → ℝ := fun m ↦ Nat.casesOn m 0 fun m ↦
    2 * (rPCount k m : ℝ) + 2 * (rEpsCount k m : ℝ)
  have haF_bound : ∀ m : ℕ, ‖(aF m : ℂ)‖ ≤ (4 * M) ^ m := fun m ↦ by
    match m with
    | 0 => simp [aF]
    | 1 =>
        dsimp only [aF]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), pow_one]
        linarith
    | m + 2 =>
        dsimp only [aF]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have h1 : (rPCount k (m + 1) : ℝ) ≤ M ^ (m + 1) := by simpa using hboundRP (m + 1)
        have h2 : (rCount k (m + 1) : ℝ) ≤ M ^ (m + 1) := by simpa using hboundR (m + 1)
        have h3 : (rEpsCount k (m + 1) : ℝ) ≤ M ^ (m + 1) := by simpa using hboundEps (m + 1)
        have h4pow : (4 : ℝ) ≤ 4 ^ (m + 2) := by
          have : 4 ^ 1 ≤ 4 ^ (m + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
          exact_mod_cast this
        calc 2 * (rPCount k (m + 1) : ℝ) + (rCount k (m + 1) : ℝ) + (rEpsCount k (m + 1) : ℝ)
            ≤ 4 * M ^ (m + 1) := by linarith
          _ ≤ 4 * M ^ (m + 2) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM1 (by omega)) (by norm_num)
          _ ≤ 4 ^ (m + 2) * M ^ (m + 2) := by gcongr
          _ = (4 * M) ^ (m + 2) := (mul_pow 4 M (m + 2)).symm
  have haE_bound : ∀ m : ℕ, ‖(aE m : ℂ)‖ ≤ (4 * M) ^ m := fun m ↦ by
    cases m with
    | zero => simp [aE]
    | succ m =>
        dsimp only [aE]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have h1 : (rPCount k m : ℝ) ≤ M ^ m := by simpa using hboundRP m
        have h3 : (rEpsCount k m : ℝ) ≤ M ^ m := by simpa using hboundEps m
        have h4pow : (4 : ℝ) ≤ 4 ^ (m + 1) := by
          have : 4 ^ 1 ≤ 4 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          exact_mod_cast this
        calc 2 * (rPCount k m : ℝ) + 2 * (rEpsCount k m : ℝ)
            ≤ 4 * M ^ m := by linarith
          _ ≤ 4 * M ^ (m + 1) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM1 (by omega)) (by norm_num)
          _ ≤ 4 ^ (m + 1) * M ^ (m + 1) := by gcongr
          _ = (4 * M) ^ (m + 1) := (mul_pow 4 M (m + 1)).symm
  have haF_coeff : ∀ m : ℕ, taylorCoeff gF m = (aF m : ℂ) := by
    refine taylorCoeff_tsum_eq (show 0 < 4 * M by positivity) haF_bound ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hη_pos,
      Metric.ball_mem_nhds (0 : ℂ) (inv_pos.mpr hM)] with z hzη hzM
    have hzM' : ‖z‖ < M⁻¹ := mem_ball_zero_iff.mp hzM
    have hsumR := hasSum_taylorCoeff_on_ball hR_ball hzη
    have hsumE := hasSum_taylorCoeff_on_ball hRe_ball hzη
    simp_rw [taylorCoeff_R_analytic hk] at hsumR
    simp_rw [taylorCoeff_R_eps_analytic hk] at hsumE
    have hRP_eq : RP_analytic k z = ∑' m : ℕ, (rPCount k m : ℂ) * z ^ m := by
      rw [RP_analytic, ← hsumR.tsum_eq]
      exact tsum_sub_single_eq hM hboundR (rPCount_add_absorbing hk) hzM'
    have hRP0 : rPCount k 0 = 0 := by
      have := rPCount_add_absorbing hk 0; rw [rCount_zero] at this; omega
    have hsRP : Summable
        (fun m : ℕ ↦ (Nat.casesOn m (0 : ℂ) fun m ↦ (rPCount k m : ℂ)) * z ^ m) := by
      rw [← summable_nat_add_iff 1]
      exact (((summable_norm_mul_pow_of_bound hM hboundRP hzM').of_norm).mul_left z).congr
        fun m ↦ by ring
    have hsR : Summable
        (fun m : ℕ ↦ (Nat.casesOn m (0 : ℂ) fun m ↦ (rCount k m : ℂ)) * z ^ m) := by
      rw [← summable_nat_add_iff 1]
      exact (((summable_norm_mul_pow_of_bound hM hboundR hzM').of_norm).mul_left z).congr
        fun m ↦ by ring
    have hsE : Summable
        (fun m : ℕ ↦ (Nat.casesOn m (0 : ℂ) fun m ↦ (rEpsCount k m : ℂ)) * z ^ m) := by
      rw [← summable_nat_add_iff 1]
      exact (((summable_norm_mul_pow_of_bound hM hboundEps hzM').of_norm).mul_left z).congr
        fun m ↦ by ring
    have hsing1 : Summable (fun m : ℕ ↦ (if m = 1 then (1 : ℂ) else 0) * z ^ m) := by
      refine summable_of_ne_finset_zero (s := {1}) fun m hm ↦ ?_
      simp only [Finset.mem_singleton] at hm; simp [hm]
    have hz1 : z = ∑' m : ℕ, (if m = 1 then (1 : ℂ) else 0) * z ^ m := by
      rw [tsum_eq_single 1]
      · simp
      · intro m hm; simp [hm]
    dsimp only [gF]
    rw [hRP_eq, ← hsumR.tsum_eq, ← hsumE.tsum_eq, mul_assoc,
      z_mul_tsum_eq hM hboundRP hzM', z_mul_tsum_eq hM hboundR hzM',
      z_mul_tsum_eq hM hboundEps hzM', ← tsum_mul_left]
    have hsum_all : (∑' m : ℕ, (if m = 1 then (1 : ℂ) else 0) * z ^ m) +
        (∑' m : ℕ, 2 * ((Nat.casesOn m (0 : ℂ) fun m ↦ (rPCount k m : ℂ)) * z ^ m)) +
        (∑' m : ℕ, (Nat.casesOn m (0 : ℂ) fun m ↦ (rCount k m : ℂ)) * z ^ m) +
        (∑' m : ℕ, (Nat.casesOn m (0 : ℂ) fun m ↦ (rEpsCount k m : ℂ)) * z ^ m) =
        ∑' m : ℕ, (aF m : ℂ) * z ^ m := by
      rw [← hsing1.tsum_add (hsRP.mul_left 2), ← ((hsing1.add (hsRP.mul_left 2)).tsum_add hsR),
        ← (((hsing1.add (hsRP.mul_left 2)).add hsR).tsum_add hsE)]
      refine tsum_congr fun m ↦ ?_
      match m with
      | 0 => simp [aF]
      | 1 => simp [aF, hRP0, rCount_zero, rEpsCount_zero]
      | m + 2 => simp only [aF]; push_cast; ring
    rw [← hsum_all, ← hz1]
  have haE_coeff : ∀ m : ℕ, taylorCoeff gE m = (aE m : ℂ) := by
    refine taylorCoeff_tsum_eq (show 0 < 4 * M by positivity) haE_bound ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hη_pos,
      Metric.ball_mem_nhds (0 : ℂ) (inv_pos.mpr hM)] with z hzη hzM
    have hzM' : ‖z‖ < M⁻¹ := mem_ball_zero_iff.mp hzM
    have hsumR := hasSum_taylorCoeff_on_ball hR_ball hzη
    have hsumE := hasSum_taylorCoeff_on_ball hRe_ball hzη
    simp_rw [taylorCoeff_R_analytic hk] at hsumR
    simp_rw [taylorCoeff_R_eps_analytic hk] at hsumE
    have hRP_eq : RP_analytic k z = ∑' m : ℕ, (rPCount k m : ℂ) * z ^ m := by
      rw [RP_analytic, ← hsumR.tsum_eq]
      exact tsum_sub_single_eq hM hboundR (rPCount_add_absorbing hk) hzM'
    have hsRP : Summable
        (fun m : ℕ ↦ (Nat.casesOn m (0 : ℂ) fun m ↦ (rPCount k m : ℂ)) * z ^ m) := by
      rw [← summable_nat_add_iff 1]
      exact (((summable_norm_mul_pow_of_bound hM hboundRP hzM').of_norm).mul_left z).congr
        fun m ↦ by ring
    have hsE : Summable
        (fun m : ℕ ↦ (Nat.casesOn m (0 : ℂ) fun m ↦ (rEpsCount k m : ℂ)) * z ^ m) := by
      rw [← summable_nat_add_iff 1]
      exact (((summable_norm_mul_pow_of_bound hM hboundEps hzM').of_norm).mul_left z).congr
        fun m ↦ by ring
    dsimp only [gE]
    rw [hRP_eq, ← hsumE.tsum_eq, mul_assoc, mul_assoc,
      z_mul_tsum_eq hM hboundRP hzM', z_mul_tsum_eq hM hboundEps hzM',
      ← tsum_mul_left, ← tsum_mul_left, ← (hsRP.mul_left 2).tsum_add (hsE.mul_left 2)]
    refine tsum_congr fun m ↦ ?_
    cases m with
    | zero => simp [aE]
    | succ m => simp only [aE]; push_cast; ring
  have hNE_pos : 0 < etaRNonEpsVal k := by
    have hlo := (etaRNonEpsVal_bounds hk).1
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    nlinarith [sq_pos_of_pos hη_pos]
  constructor
  · intro z hz h0
    have hgF_diff : DifferentiableOn ℂ gF (Metric.ball 0 (eta k)) :=
      ((differentiableOn_id.add
        (((differentiableOn_const 2).mul differentiableOn_id).mul hRP_ball)).add
        (differentiableOn_id.mul hR_ball)).add (differentiableOn_id.mul hRe_ball)
    have hgF_cont : ContinuousOn gF (Metric.closedBall 0 (eta k)) :=
      ((continuousOn_id.add ((continuousOn_const.mul continuousOn_id).mul hRP_cont)).add
        (continuousOn_id.mul hR_cont)).add (continuousOn_id.mul hRe_cont)
    have hnorm := norm_le_re_at_boundary hη_pos hgF_diff hgF_cont
      (fun m ↦ by
        match m with
        | 0 => norm_num [aF]
        | 1 => norm_num [aF]
        | m + 2 => dsimp [aF]; positivity)
      haF_coeff hz
    have hval : (gF (eta k : ℂ)).re = 1 - etaRNonEpsVal k := by
      have h := hgF_rel (eta k : ℂ)
      rw [denomF_eta hk] at h
      have hre := congr_arg Complex.re h
      simp only [Complex.ofReal_re, sub_re, one_re] at hre
      linarith
    rw [hval] at hnorm
    have h1 : gF z = 1 := by
      have h := hgF_rel z; rw [h0] at h; linear_combination h
    have : ‖gF z‖ = 1 := by rw [h1, norm_one]
    linarith
  · intro z hz h0
    have hgE_diff : DifferentiableOn ℂ gE (Metric.ball 0 (eta k)) :=
      (((differentiableOn_const 2).mul differentiableOn_id).mul hRP_ball).add
        (((differentiableOn_const 2).mul differentiableOn_id).mul hRe_ball)
    have hgE_cont : ContinuousOn gE (Metric.closedBall 0 (eta k)) :=
      ((continuousOn_const.mul continuousOn_id).mul hRP_cont).add
        ((continuousOn_const.mul continuousOn_id).mul hRe_cont)
    have hnorm := norm_le_re_at_boundary hη_pos hgE_diff hgE_cont
      (fun m ↦ by cases m <;> dsimp [aE] <;> positivity) haE_coeff hz
    have hval : (gE (eta k : ℂ)).re = 1 - denomEVal k := by
      have h := hgE_rel (eta k : ℂ)
      rw [denomE_eta hk] at h
      have hre := congr_arg Complex.re h
      simp only [Complex.ofReal_re, sub_re, one_re] at hre
      linarith
    rw [hval] at hnorm
    have h1 : gE z = 1 := by
      have h := hgE_rel z; rw [h0] at h; linear_combination h
    have : ‖gE z‖ = 1 := by rw [h1, norm_one]
    have hdE_pos : 0 < denomEVal k := by unfold denomEVal; linarith
    linarith

/-! ### Compactness Extension Beyond `η_k` and Holomorphicity on a Δ-Domain -/

/-- Compactness extension: all three denominators `denomEps`, `denomF`, `denomE` remain nonzero
on an open disk `ball 0 R'` with `eta k < R' ≤ radR k`. -/
public lemma exists_rad_denom_ne_zero {k : ℕ} (hk : 1 ≤ k) :
    ∃ R' : ℝ, eta k < R' ∧ R' ≤ radR k ∧
      ∀ z ∈ Metric.ball (0 : ℂ) R',
        denomEps k z ≠ 0 ∧ denomF k z ≠ 0 ∧ denomE k z ≠ 0 := by
  classical
  have hη_pos := eta_pos hk
  have ⟨hF_cb, hE_cb⟩ := denomF_and_denomE_ne_zero_closedBall hk
  have hcont_all : ∀ z ∈ Metric.closedBall (0 : ℂ) (eta k),
      ContinuousAt (denomEps k) z ∧ ContinuousAt (denomF k) z ∧ ContinuousAt (denomE k) z := by
    intro z hz
    have hD := continuousAt_sqrtDelta_of_mem_closedBall hk hz
    have hR := continuousAt_R_analytic_of_mem_closedBall hk hz
    have hC : ContinuousAt (Cterm k) z := continuousAt_const.mul (continuousAt_id.pow _)
    have hdEps : ContinuousAt (denomEps k) z :=
      continuousAt_const.sub ((continuousAt_const.mul continuousAt_id).mul hR)
    have hRe : ContinuousAt (R_eps_analytic k) z :=
      (((continuousAt_id.add (continuousAt_id.mul hR)).add (continuousAt_id.mul (hC.pow 2))).sub
        (((continuousAt_const.mul continuousAt_id).mul hR).mul hC)).div
        hdEps (denomEps_ne_zero_closedBall hk hz)
    have hRne : ContinuousAt (R_nonEps_analytic k) z := hR.sub hRe
    exact ⟨hdEps, hD.add (continuousAt_id.mul hRne),
      (hD.add continuousAt_id).add ((continuousAt_const.mul continuousAt_id).mul hRne)⟩
  have hrad_local : ∀ z ∈ Metric.closedBall (0 : ℂ) (eta k),
      ∃ r : ℝ, 0 < r ∧ ∀ w ∈ Metric.ball z r,
        denomEps k w ≠ 0 ∧ denomF k w ≠ 0 ∧ denomE k w ≠ 0 := by
    intro z hz
    have ⟨hc1, hc2, hc3⟩ := hcont_all z hz
    have hev : ∀ᶠ w in 𝓝 z, denomEps k w ≠ 0 ∧ denomF k w ≠ 0 ∧ denomE k w ≠ 0 :=
      (hc1.eventually_ne (denomEps_ne_zero_closedBall hk hz)).and
        ((hc2.eventually_ne (hF_cb z hz)).and (hc3.eventually_ne (hE_cb z hz)))
    exact Metric.eventually_nhds_iff_ball.mp hev
  choose r hr_pos hr_good using hrad_local
  let rad : ℂ → ℝ := fun z ↦ if h : z ∈ Metric.closedBall (0 : ℂ) (eta k) then r z h else 1
  have hcover : Metric.closedBall (0 : ℂ) (eta k) ⊆
      ⋃ z ∈ Metric.closedBall (0 : ℂ) (eta k), Metric.ball z (rad z / 2) := by
    intro z hz
    refine Set.mem_biUnion hz ?_
    rw [Metric.mem_ball, dist_self]
    simp only [rad, hz, ↓reduceDIte]
    linarith [hr_pos z hz]
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ :=
    (isCompact_closedBall (0 : ℂ) (eta k)).elim_finite_subcover_image
      (fun z _ ↦ Metric.isOpen_ball) hcover
  let s : Finset ℂ := ht_fin.toFinset
  have hs_ne : s.Nonempty := by
    have h0 : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) (eta k) :=
      Metric.mem_closedBall_self (le_of_lt hη_pos)
    obtain ⟨z, hz, _⟩ := Set.mem_iUnion₂.mp (ht_cov h0)
    exact ⟨z, ht_fin.mem_toFinset.mpr hz⟩
  set δ : ℝ := s.inf' hs_ne (fun z ↦ rad z / 2)
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_inf'_iff]
    intro z hz
    have hzm := ht_sub (ht_fin.mem_toFinset.mp hz)
    simp only [rad, hzm, ↓reduceDIte]
    linarith [hr_pos z hzm]
  set R' : ℝ := min (radR k) (eta k + δ / 2)
  have hR'_gt : eta k < R' := lt_min (eta_mem_Ioo hk).2 (by linarith)
  refine ⟨R', hR'_gt, min_le_left _ _, fun w hw ↦ ?_⟩
  rw [mem_ball_zero_iff] at hw
  by_cases hwle : ‖w‖ ≤ eta k
  · have hwm : w ∈ Metric.closedBall (0 : ℂ) (eta k) := mem_closedBall_zero_iff.mpr hwle
    exact ⟨denomEps_ne_zero_closedBall hk hwm, hF_cb w hwm, hE_cb w hwm⟩
  · push Not at hwle
    have hw_pos : 0 < ‖w‖ := lt_trans hη_pos hwle
    set w₀ : ℂ := ((eta k / ‖w‖ : ℝ) : ℂ) * w
    have hw₀_norm : ‖w₀‖ = eta k := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (div_pos hη_pos hw_pos), div_mul_cancel₀ _ (ne_of_gt hw_pos)]
    have hw₀_mem : w₀ ∈ Metric.closedBall (0 : ℂ) (eta k) :=
      mem_closedBall_zero_iff.mpr (le_of_eq hw₀_norm)
    obtain ⟨z, hzt, hw₀z⟩ := Set.mem_iUnion₂.mp (ht_cov hw₀_mem)
    have hzm : z ∈ Metric.closedBall (0 : ℂ) (eta k) := ht_sub hzt
    have hdist_ww₀ : dist w w₀ < δ / 2 := by
      rw [dist_eq_norm]
      have hsub_eq : w - w₀ = (((1 - eta k / ‖w‖ : ℝ) : ℂ)) * w := by
        dsimp only [w₀]; push_cast; ring
      rw [hsub_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1sub : 0 < 1 - eta k / ‖w‖ := by
        rw [sub_pos, div_lt_one hw_pos]; exact hwle
      rw [abs_of_pos h1sub, sub_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt hw_pos)]
      have hw_lt : ‖w‖ < eta k + δ / 2 := lt_of_lt_of_le hw (min_le_right _ _)
      linarith
    have hδ_le : δ ≤ rad z / 2 :=
      Finset.inf'_le (f := fun x ↦ rad x / 2) (ht_fin.mem_toFinset.mpr hzt)
    have hdist_wz : dist w z < r z hzm := by
      have hrad_eq : rad z = r z hzm := by simp only [rad, hzm, ↓reduceDIte]
      have h1 : dist w₀ z < r z hzm / 2 := by
        rw [Metric.mem_ball, hrad_eq] at hw₀z; exact hw₀z
      rw [hrad_eq] at hδ_le
      calc dist w z ≤ dist w w₀ + dist w₀ z := dist_triangle w w₀ z
        _ < δ / 2 + r z hzm / 2 := add_lt_add hdist_ww₀ h1
        _ ≤ r z hzm / 2 + r z hzm / 2 := by linarith
        _ = r z hzm := by ring
    exact hr_good z hzm w (Metric.mem_ball.mpr hdist_wz)

/-- Holomorphicity of `T_analytic k` on `deltaDomain (eta k) (R' / eta k) (π / 4)`. -/
public lemma differentiableOn_T_analytic_of_rad {k : ℕ} (hk : 1 ≤ k) {R' : ℝ}
    (hR'_le : R' ≤ radR k)
    (hden : ∀ z ∈ Metric.ball (0 : ℂ) R',
      denomEps k z ≠ 0 ∧ denomF k z ≠ 0 ∧ denomE k z ≠ 0) :
    DifferentiableOn ℂ (T_analytic k) (deltaDomain (eta k : ℂ) (R' / eta k) (Real.pi / 4)) := by
  have hη_pos := eta_pos hk
  have hφ0 : (0 : ℝ) < Real.pi / 4 := by positivity
  have hφ : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
  set D : Set ℂ := deltaDomain (eta k : ℂ) (R' / eta k) (Real.pi / 4)
  have hD_ball : D ⊆ Metric.ball 0 R' := by
    intro z hz
    rw [mem_ball_zero_iff]
    have h := (mem_deltaDomain_iff.mp hz).1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη_pos,
      div_mul_cancel₀ _ (ne_of_gt hη_pos)] at h
    exact h
  have hD_big : D ⊆ deltaDomain (eta k : ℂ) (radR k / eta k) (Real.pi / 4) := by
    intro z hz
    rw [mem_deltaDomain_iff] at hz ⊢
    refine ⟨lt_of_lt_of_le hz.1 ?_, hz.2⟩
    have hnorm : ‖(eta k : ℂ)‖ = eta k := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη_pos]
    rw [hnorm, div_mul_cancel₀ _ (ne_of_gt hη_pos), div_mul_cancel₀ _ (ne_of_gt hη_pos)]
    exact hR'_le
  have hD : DifferentiableOn ℂ (sqrtDelta k) D := (differentiableOn_sqrtDelta hk hφ0 hφ).mono hD_big
  have hR : DifferentiableOn ℂ (R_analytic k) D :=
    (differentiableOn_R_analytic hk hφ0 hφ).mono hD_big
  have hC : DifferentiableOn ℂ (Cterm k) D :=
    (differentiableOn_const _).mul (differentiableOn_id.pow _)
  have hRP : DifferentiableOn ℂ (RP_analytic k) D := hR.sub hC
  have hRe : DifferentiableOn ℂ (R_eps_analytic k) D := by
    refine DifferentiableOn.div ?_ ((differentiableOn_const 1).sub
      (((differentiableOn_const 2).mul differentiableOn_id).mul hR))
      (fun z hz ↦ (hden z (hD_ball hz)).1)
    exact ((differentiableOn_id.add (differentiableOn_id.mul hR)).add
      (differentiableOn_id.mul (hC.pow 2))).sub
      ((((differentiableOn_const 2).mul differentiableOn_id).mul hR).mul hC)
  have hRne : DifferentiableOn ℂ (R_nonEps_analytic k) D := hR.sub hRe
  have hF : DifferentiableOn ℂ (F_analytic k) D :=
    (((differentiableOn_const _).mul differentiableOn_id).sub
      (((((differentiableOn_const 2).mul (differentiableOn_const _)).mul differentiableOn_id).mul
        hC).mul hRP)).div
      (hD.add (differentiableOn_id.mul hRne)) (fun z hz ↦ (hden z (hD_ball hz)).2.1)
  have hFP : DifferentiableOn ℂ (FP_analytic k) D := hF.sub ((differentiableOn_const _).mul hC)
  have hb1 : DifferentiableOn ℂ (b1_analytic k) D :=
    (differentiableOn_id.mul (hF.pow 2)).sub
      (((((differentiableOn_const 2).mul ((differentiableOn_const _).pow 2)).mul
        differentiableOn_id).mul hC).mul hRP)
  have hb2 : DifferentiableOn ℂ (b2_analytic k) D :=
    (((((differentiableOn_const _).mul differentiableOn_id).sub
      (((((differentiableOn_const 2).mul ((differentiableOn_const _).pow 2)).mul
        differentiableOn_id).mul hC).mul hRP)).add
      (((differentiableOn_const 2).mul differentiableOn_id).mul (hFP.pow 2))).add
      (((differentiableOn_const 2).mul differentiableOn_id).mul (hF.pow 2)))
  have hE : DifferentiableOn ℂ (E_analytic k) D := by
    refine DifferentiableOn.div
      (((hD.add (((differentiableOn_const 2).mul differentiableOn_id).mul hRne)).mul hb1).add
        (differentiableOn_id.mul hb2))
      (hD.mul ((hD.add differentiableOn_id).add
        (((differentiableOn_const 2).mul differentiableOn_id).mul hRne)))
      (fun z hz ↦ mul_ne_zero (sqrtDelta_ne_zero_of_mem_deltaDomain hk hφ0 hφ (hD_big hz))
        (hden z (hD_ball hz)).2.2)
  exact hF.add hE

/-- `F_analytic k` is holomorphic on `ball 0 (eta k)`. -/
public lemma differentiableOn_F_ball {k : ℕ} (hk : 1 ≤ k) :
    DifferentiableOn ℂ (F_analytic k) (Metric.ball 0 (eta k)) := by
  have hφ0 : (0 : ℝ) < Real.pi / 4 := by positivity
  have hφ : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
  have hD_ball : DifferentiableOn ℂ (sqrtDelta k) (Metric.ball 0 (eta k)) :=
    (differentiableOn_sqrtDelta hk hφ0 hφ).mono (ball_eta_subset_deltaDomain hk hφ0 hφ)
  have hR_ball : DifferentiableOn ℂ (R_analytic k) (Metric.ball 0 (eta k)) :=
    (differentiableOn_R_analytic hk hφ0 hφ).mono (ball_eta_subset_deltaDomain hk hφ0 hφ)
  have hC : DifferentiableOn ℂ (Cterm k) (Metric.ball 0 (eta k)) :=
    (differentiableOn_const _).mul (differentiableOn_id.pow _)
  have hRP : DifferentiableOn ℂ (RP_analytic k) (Metric.ball 0 (eta k)) := hR_ball.sub hC
  have hRne_ball : DifferentiableOn ℂ (R_nonEps_analytic k) (Metric.ball 0 (eta k)) :=
    hR_ball.sub (differentiableOn_R_eps_ball hk)
  exact (((differentiableOn_const _).mul differentiableOn_id).sub
    (((((differentiableOn_const 2).mul (differentiableOn_const _)).mul differentiableOn_id).mul
      hC).mul hRP)).div
    (hD_ball.add (differentiableOn_id.mul hRne_ball))
    (fun z hz ↦ (denomF_and_denomE_ne_zero_closedBall hk).1 z (Metric.ball_subset_closedBall hz))

/-- Full-neighborhood continuity at `eta k` for `F_analytic`, `b1_analytic`, `b2_analytic`,
`R_nonEps_analytic`, and `denomE`. -/
public lemma continuousAt_transition_components_at_eta {k : ℕ} (hk : 1 ≤ k) :
    ContinuousAt (F_analytic k) (eta k : ℂ) ∧
    ContinuousAt (b1_analytic k) (eta k : ℂ) ∧
    ContinuousAt (b2_analytic k) (eta k : ℂ) ∧
    ContinuousAt (R_nonEps_analytic k) (eta k : ℂ) ∧
    ContinuousAt (denomE k) (eta k : ℂ) := by
  have hη_pos := eta_pos hk
  have hη_cb : (eta k : ℂ) ∈ Metric.closedBall (0 : ℂ) (eta k) := by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη_pos]
  have hD_cont := continuousAt_sqrtDelta_of_mem_closedBall hk hη_cb
  have hR_cont := continuousAt_R_analytic_of_mem_closedBall hk hη_cb
  have hC_cont : ContinuousAt (Cterm k) (eta k : ℂ) :=
    continuousAt_const.mul (continuousAt_id.pow _)
  have hRP_cont : ContinuousAt (RP_analytic k) (eta k : ℂ) := hR_cont.sub hC_cont
  have hdEps_cont : ContinuousAt (denomEps k) (eta k : ℂ) :=
    continuousAt_const.sub ((continuousAt_const.mul continuousAt_id).mul hR_cont)
  have hRe_cont : ContinuousAt (R_eps_analytic k) (eta k : ℂ) :=
    (((continuousAt_id.add (continuousAt_id.mul hR_cont)).add
      (continuousAt_id.mul (hC_cont.pow 2))).sub
      (((continuousAt_const.mul continuousAt_id).mul hR_cont).mul hC_cont)).div
      hdEps_cont (denomEps_ne_zero_closedBall hk hη_cb)
  have hRne_cont : ContinuousAt (R_nonEps_analytic k) (eta k : ℂ) := hR_cont.sub hRe_cont
  have hdF_cont : ContinuousAt (denomF k) (eta k : ℂ) :=
    hD_cont.add (continuousAt_id.mul hRne_cont)
  have hdE_cont : ContinuousAt (denomE k) (eta k : ℂ) :=
    (hD_cont.add continuousAt_id).add ((continuousAt_const.mul continuousAt_id).mul hRne_cont)
  have hF_cont : ContinuousAt (F_analytic k) (eta k : ℂ) :=
    (((continuousAt_const.mul continuousAt_id).sub
      (((((continuousAt_const.mul continuousAt_const).mul continuousAt_id).mul hC_cont).mul
        hRP_cont)))).div hdF_cont ((denomF_and_denomE_ne_zero_closedBall hk).1 _ hη_cb)
  have hFP_cont : ContinuousAt (FP_analytic k) (eta k : ℂ) :=
    hF_cont.sub (continuousAt_const.mul hC_cont)
  have hb1_cont : ContinuousAt (b1_analytic k) (eta k : ℂ) :=
    (continuousAt_id.mul (hF_cont.pow 2)).sub
      (((((continuousAt_const.mul (continuousAt_const.pow 2)).mul continuousAt_id).mul
        hC_cont).mul hRP_cont))
  have hb2_cont : ContinuousAt (b2_analytic k) (eta k : ℂ) :=
    ((((continuousAt_const.mul continuousAt_id).sub
      (((((continuousAt_const.mul (continuousAt_const.pow 2)).mul continuousAt_id).mul
        hC_cont).mul hRP_cont))).add
      ((continuousAt_const.mul continuousAt_id).mul (hFP_cont.pow 2))).add
      ((continuousAt_const.mul continuousAt_id).mul (hF_cont.pow 2)))
  exact ⟨hF_cont, hb1_cont, hb2_cont, hRne_cont, hdE_cont⟩

end Papers.arxiv_2103_13175
