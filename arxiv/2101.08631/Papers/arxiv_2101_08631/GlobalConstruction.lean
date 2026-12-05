module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sara Checcoli, Arno Fehm, "Constructing
   totally $p$-adic numbers of small height", arXiv:2101.08631,
   https://arxiv.org/abs/2101.08631. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_08631.GaloisExtension
public import Papers.arxiv_2101_08631.Preliminaries
public import TauCeti.NumberTheory.LocalField.InertiaDegree
public import TauCeti.NumberTheory.LocalField.WorkedExamples.DyadicSqrt.Two

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.NumberTheory.Bertrand
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.IrreducibleRing
import Mathlib.RingTheory.RamificationInertia.Basic
import Papers.arxiv_2101_08631.LocalApproximation
import Papers.arxiv_2101_08631.LocalRepresentatives
import TauCeti.NumberTheory.LocalField.Padic
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Degree Selection and Global Polynomial Construction

This module formalizes under standard Lean axioms the degree selection and global polynomial
construction for producing algebraic numbers of small height with prescribed local splitting
behavior over finite Galois extensions of completions of a number field `K`:

1. **Degree selection** (`Papers.«arxiv-2101.08631».choose_degree_params`):
   given `n ≥ 1`, `1 ≤ d ≤ C ^ n`, residue powers `2 ≤ q_i ^ f_i ≤ C`, a lower bound
   `ρ ≥ 3 * C ^ n`, and `0 < ε < 1`, selects positive integers `r` and `k_0, ..., k_{n-1}` such
   that `r ≤ q_i ^ (f_i * k_i) ≤ (1 + ε_eff) * r` (with `ε_eff = 0` when `n = 1` and
   `ε_eff = ε` when `1 < n`), `ρ ≤ d * r`, `d * r ≤ C * ρ` when `n = 1`, and
   `d * r ≤ ρ ^ ((4 * log C) ^ (n + 1) / (log (1 + ε)) ^ n)` when `1 < n`.
2. **Global polynomial construction** (`Papers.«arxiv-2101.08631».construct_global_polynomial`):
   using Bertrand's postulate to select an auxiliary prime `p₀` (`Pmax < p₀ ≤ 2 * Pmax`) and an
   auxiliary finite place `v₀` above `p₀`, lifting a degree-`D` irreducible polynomial over
   `𝓞 K ⧸ v₀`, and combining local monic polynomials `g_loc i` via the Chinese Remainder Theorem
   and small quotient representatives (`Papers.«arxiv-2101.08631».prop_small_rep`), produces a
   monic irreducible polynomial `g ∈ (𝓞 K)[X]` of degree `D` matching each `g_loc i` modulo
   `v_i ^ m_i` and having all complex conjugates of its coefficients bounded by
   `deltaK K * (N(v₀) * ∏ i, N(v_i) ^ m_i) ^ (1 / [K : ℚ])`.
3. **Global construction with prescribed local splitting**
   (`Papers.«arxiv-2101.08631».construct_global_polynomial_local_splitting` and
   `Papers.«arxiv-2101.08631».dyadicSqrtTwo_global_construction_witness`):
   combines degree selection, Galois-invariant local polynomial approximation, global CRT
   construction, and quantitative Hensel root lifting, together with an explicit witness over `ℚ`
   for `ℚ₂(√2) / ℚ₂`.
-/

public section

open scoped NumberField
open Polynomial

namespace Papers.arxiv_2101_08631

/-! ### Degree Selection -/

section DegreeSelection

private theorem two_le_pow_of_two_le_of_one_le {a b : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) :
    2 ≤ a ^ b := by
  calc 2 = 2 ^ 1 := (pow_one 2).symm
    _ ≤ a ^ 1 := Nat.pow_le_pow_left ha 1
    _ ≤ a ^ b := Nat.pow_le_pow_right (by omega) hb

private theorem three_le_div_of_le_pow {n d C : ℕ} (hd_pos : 0 < d) (hdC : d ≤ C ^ n)
    {ρ : ℝ} (hρ : (3 * C ^ n : ℝ) ≤ ρ) :
    3 ≤ ρ / (d : ℝ) := by
  have h3Cn : (3 : ℝ) * (C : ℝ) ^ n ≤ ρ := by simpa using hρ
  have hd_pos_real : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hdC_real : (d : ℝ) ≤ (C : ℝ) ^ n := by exact_mod_cast hdC
  rw [le_div_iff₀ hd_pos_real]
  linarith

private theorem one_lt_two_mul_log_nat {C : ℕ} (hC : 2 ≤ C) : 1 < 2 * Real.log (C : ℝ) := by
  have h2C : (2 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
  have hlog : Real.log 2 ≤ Real.log (C : ℝ) := Real.log_le_log (by norm_num) h2C
  linarith [Real.log_two_gt_d9]

private theorem log_one_add_lt_one {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Real.log (1 + ε) < 1 := by
  have hlt : 1 + ε < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  calc Real.log (1 + ε)
      < Real.log (Real.exp 1) := Real.log_lt_log (by linarith) hlt
    _ = 1 := Real.log_exp 1

private theorem degree_exponent_bounds (n C : ℕ) (hC2 : 2 ≤ C)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    1 ≤ 2 ^ (2 * n + 1) * (Real.log (C : ℝ)) ^ n / (Real.log (1 + ε)) ^ n ∧
      2 ^ (2 * n + 1) * (Real.log (C : ℝ)) ^ n / (Real.log (1 + ε)) ^ n ≤
        (4 * Real.log (C : ℝ)) ^ (n + 1) / (Real.log (1 + ε)) ^ n := by
  have h2logC : 1 < 2 * Real.log (C : ℝ) := one_lt_two_mul_log_nat hC2
  have hlogC_pos : 0 < Real.log (C : ℝ) := by linarith
  have hlogε_pos : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
  have hlogε_lt : Real.log (1 + ε) < 1 := log_one_add_lt_one hε0 hε1
  have hden_pos : 0 < (Real.log (1 + ε)) ^ n := pow_pos hlogε_pos n
  have hden_le : (Real.log (1 + ε)) ^ n ≤ 1 := pow_le_one₀ hlogε_pos.le hlogε_lt.le
  refine ⟨?_, ?_⟩
  · have hnum_ge : 1 ≤ 2 ^ (2 * n + 1) * (Real.log (C : ℝ)) ^ n := by
      calc (1 : ℝ)
          ≤ (2 : ℝ) ^ (n + 1) * 1 ^ n := by
            simpa using (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n + 1))
        _ ≤ (2 : ℝ) ^ (n + 1) * (2 * Real.log (C : ℝ)) ^ n := by gcongr
        _ = 2 ^ (2 * n + 1) * (Real.log (C : ℝ)) ^ n := by
            rw [mul_pow, ← mul_assoc, ← pow_add, show n + 1 + n = 2 * n + 1 by omega]
    rw [le_div_iff₀ hden_pos, one_mul]
    exact hden_le.trans hnum_ge
  · refine div_le_div_of_nonneg_right ?_ hden_pos.le
    calc 2 ^ (2 * n + 1) * (Real.log (C : ℝ)) ^ n
        = 1 * (2 ^ (2 * n + 1) * (Real.log (C : ℝ)) ^ n) := (one_mul _).symm
      _ ≤ (2 * Real.log (C : ℝ)) * (2 ^ (2 * n + 1) * (Real.log (C : ℝ)) ^ n) := by gcongr
      _ = (2 * 2 ^ (2 * n + 1)) * (Real.log (C : ℝ) * (Real.log (C : ℝ)) ^ n) := by ring
      _ = 2 ^ (2 * n + 2) * (Real.log (C : ℝ)) ^ (n + 1) := by rw [← pow_succ', ← pow_succ']
      _ = (2 ^ 2) ^ (n + 1) * (Real.log (C : ℝ)) ^ (n + 1) := by
          rw [← pow_mul, show 2 * (n + 1) = 2 * n + 2 by omega]
      _ = (4 * Real.log (C : ℝ)) ^ (n + 1) := by
          rw [← mul_pow]
          norm_num

private theorem choose_degree_params_one (d C : ℕ) (hd_pos : 0 < d) (hdC : d ≤ C ^ 1)
    (q f : Fin 1 → ℕ) (hq : ∀ i, 2 ≤ q i) (hf : ∀ i, 1 ≤ f i) (hqfC : ∀ i, q i ^ f i ≤ C)
    (ρ : ℝ) (hρ : (3 * C ^ 1 : ℝ) ≤ ρ) :
    ∃ (r : ℕ) (k : Fin 1 → ℕ),
      0 < r ∧
      (∀ i, 0 < k i) ∧
      (∀ i, r ≤ q i ^ (f i * k i)) ∧
      (∀ i, ((q i ^ (f i * k i) : ℕ) : ℝ) ≤ (1 + (0 : ℝ)) * (r : ℝ)) ∧
      ρ ≤ ((d * r : ℕ) : ℝ) ∧
      ((d * r : ℕ) : ℝ) ≤ (C : ℝ) * ρ := by
  let i₀ : Fin 1 := ⟨0, Nat.one_pos⟩
  let x₁ : ℕ := q i₀ ^ f i₀
  have hx₁_ge : 2 ≤ x₁ := two_le_pow_of_two_le_of_one_le (hq i₀) (hf i₀)
  have hx₁_le : x₁ ≤ C := hqfC i₀
  have hx₁_pos : 0 < x₁ := by omega
  have hx₁_real_gt : (1 : ℝ) < (x₁ : ℝ) := by exact_mod_cast (by omega : 1 < x₁)
  have hlogx₁_pos : 0 < Real.log (x₁ : ℝ) := Real.log_pos hx₁_real_gt
  have hρd : 3 ≤ ρ / (d : ℝ) := three_le_div_of_le_pow hd_pos hdC hρ
  have hd_real_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hρd_pos : 0 < ρ / (d : ℝ) := by linarith
  have hlogρd_pos : 0 < Real.log (ρ / (d : ℝ)) := Real.log_pos (by linarith)
  let ratio : ℝ := Real.log (ρ / (d : ℝ)) / Real.log (x₁ : ℝ)
  have hratio_pos : 0 < ratio := div_pos hlogρd_pos hlogx₁_pos
  let k₀ : ℕ := Nat.ceil ratio
  have hk₀_pos : 0 < k₀ := Nat.ceil_pos.mpr hratio_pos
  let r : ℕ := x₁ ^ k₀
  have hlog_r_eq : Real.log (r : ℝ) = (k₀ : ℝ) * Real.log (x₁ : ℝ) := by
    change Real.log ((x₁ ^ k₀ : ℕ) : ℝ) = (k₀ : ℝ) * Real.log (x₁ : ℝ)
    push_cast
    exact Real.log_pow (x₁ : ℝ) k₀
  refine ⟨r, fun _ ↦ k₀, pow_pos hx₁_pos k₀, fun _ ↦ hk₀_pos, fun i ↦ ?_, fun i ↦ ?_, ?_, ?_⟩
  · rw [Fin.eq_zero i]
    exact le_of_eq (pow_mul (q i₀) (f i₀) k₀).symm
  · rw [Fin.eq_zero i, add_zero, one_mul, pow_mul]
    exact le_rfl
  · have hlog_le : Real.log (ρ / (d : ℝ)) ≤ Real.log (r : ℝ) := by
      calc Real.log (ρ / (d : ℝ))
          = ratio * Real.log (x₁ : ℝ) := (div_mul_cancel₀ _ hlogx₁_pos.ne').symm
        _ ≤ (k₀ : ℝ) * Real.log (x₁ : ℝ) :=
            mul_le_mul_of_nonneg_right (Nat.le_ceil ratio) hlogx₁_pos.le
        _ = Real.log (r : ℝ) := hlog_r_eq.symm
    have hr_real_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast pow_pos hx₁_pos k₀
    have hdiv_le : ρ / (d : ℝ) ≤ (r : ℝ) :=
      (Real.log_le_log_iff hρd_pos hr_real_pos).mp hlog_le
    rw [Nat.cast_mul]
    exact (div_le_iff₀ hd_real_pos).mp hdiv_le |>.trans_eq (mul_comm _ _)
  · have hceil_lt : (k₀ : ℝ) < ratio + 1 := Nat.ceil_lt_add_one hratio_pos.le
    have hlog_lt : Real.log (r : ℝ) < Real.log ((ρ / (d : ℝ)) * (x₁ : ℝ)) := by
      calc Real.log (r : ℝ)
          = (k₀ : ℝ) * Real.log (x₁ : ℝ) := hlog_r_eq
        _ < (ratio + 1) * Real.log (x₁ : ℝ) :=
            mul_lt_mul_of_pos_right hceil_lt hlogx₁_pos
        _ = Real.log (ρ / (d : ℝ)) + Real.log (x₁ : ℝ) := by
            rw [add_mul, one_mul, div_mul_cancel₀ _ hlogx₁_pos.ne']
        _ = Real.log ((ρ / (d : ℝ)) * (x₁ : ℝ)) :=
            (Real.log_mul hρd_pos.ne' (by linarith)).symm
    have hr_real_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast pow_pos hx₁_pos k₀
    have hr_lt : (r : ℝ) < (ρ / (d : ℝ)) * (x₁ : ℝ) :=
      (Real.log_lt_log_iff hr_real_pos (by positivity)).mp hlog_lt
    have hx₁C_real : (x₁ : ℝ) ≤ (C : ℝ) := by exact_mod_cast hx₁_le
    have hρ_nonneg : 0 ≤ ρ := by linarith
    calc ((d * r : ℕ) : ℝ)
        = (d : ℝ) * (r : ℝ) := by push_cast; ring
      _ ≤ (d : ℝ) * ((ρ / (d : ℝ)) * (x₁ : ℝ)) :=
          mul_le_mul_of_nonneg_left hr_lt.le hd_real_pos.le
      _ = (x₁ : ℝ) * ρ := by field_simp [hd_real_pos.ne']
      _ ≤ (C : ℝ) * ρ := mul_le_mul_of_nonneg_right hx₁C_real hρ_nonneg

private theorem choose_degree_params_gt_one {n : ℕ} (hn : 0 < n) (d C : ℕ) (hd_pos : 0 < d)
    (hC2 : 2 ≤ C) (hdC : d ≤ C ^ n) (q f : Fin n → ℕ) (hq : ∀ i, 2 ≤ q i)
    (hf : ∀ i, 1 ≤ f i) (hqfC : ∀ i, q i ^ f i ≤ C) (ρ : ℝ) (hρ : (3 * C ^ n : ℝ) ≤ ρ)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (r : ℕ) (k : Fin n → ℕ),
      0 < r ∧
      (∀ i, 0 < k i) ∧
      (∀ i, r ≤ q i ^ (f i * k i)) ∧
      (∀ i, ((q i ^ (f i * k i) : ℕ) : ℝ) ≤ (1 + ε) * (r : ℝ)) ∧
      ρ ≤ ((d * r : ℕ) : ℝ) ∧
      ((d * r : ℕ) : ℝ) ≤ ρ ^ ((4 * Real.log (C : ℝ)) ^ (n + 1) / (Real.log (1 + ε)) ^ n) := by
  let x : Fin n → ℕ := fun i ↦ q i ^ f i
  have hx : ∀ i, 1 < x i := fun i ↦ by
    have h2 := two_le_pow_of_two_le_of_one_le (hq i) (hf i)
    dsimp [x]
    omega
  have hρd : 3 ≤ ρ / (d : ℝ) := three_le_div_of_le_pow hd_pos hdC hρ
  obtain ⟨r, k, hr_pos, hk_pos, hρd_le_r, hr_le_x, hx_le_r, hk_ub⟩ :=
    prop_dirichlet n x hx (ρ / (d : ℝ)) hρd ε hε0 hε1
  have hd_real_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hr_real_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
  refine ⟨r, k, hr_pos, hk_pos, fun i ↦ ?_, fun i ↦ ?_, ?_, ?_⟩
  · simpa [x, pow_mul] using hr_le_x i
  · simpa [x, pow_mul] using hx_le_r i
  · rw [Nat.cast_mul]
    exact (div_le_iff₀ hd_real_pos).mp hρd_le_r |>.trans_eq (mul_comm _ _)
  · let i₀ : Fin n := ⟨0, hn⟩
    let M : ℕ := Finset.univ.sup' ⟨i₀, Finset.mem_univ i₀⟩ x
    have hM2 : 2 ≤ M :=
      (two_le_pow_of_two_le_of_one_le (hq i₀) (hf i₀)).trans
        (Finset.le_sup' x (Finset.mem_univ i₀))
    have hMC : M ≤ C := Finset.sup'_le _ _ fun j _ ↦ hqfC j
    have hlogM_nonneg : 0 ≤ Real.log (M : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
    have hlogM_le : Real.log (M : ℝ) ≤ Real.log (C : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < M)) (by exact_mod_cast hMC)
    have hlogx0_pos : 0 < Real.log (x i₀ : ℝ) :=
      Real.log_pos (by exact_mod_cast two_le_pow_of_two_le_of_one_le (hq i₀) (hf i₀))
    have hlog_r_le : Real.log (r : ℝ) ≤ (k i₀ : ℝ) * Real.log (x i₀ : ℝ) := by
      calc Real.log (r : ℝ)
          ≤ Real.log ((x i₀ : ℝ) ^ k i₀) :=
            Real.log_le_log hr_real_pos (by exact_mod_cast hr_le_x i₀)
        _ = (k i₀ : ℝ) * Real.log (x i₀ : ℝ) := Real.log_pow _ _
    have hmul_ub : (k i₀ : ℝ) * Real.log (x i₀ : ℝ) ≤
        2 ^ (2 * n + 1) * (Real.log (M : ℝ)) ^ n * Real.log (ρ / (d : ℝ)) /
          (Real.log (1 + ε)) ^ n := by
      have h1 := mul_le_mul_of_nonneg_right (hk_ub i₀) hlogx0_pos.le
      have hEq : (2 ^ (2 * n + 1) * (Real.log (M : ℝ)) ^ n * Real.log (ρ / (d : ℝ)) /
          (Real.log (x i₀ : ℝ) * (Real.log (1 + ε)) ^ n)) * Real.log (x i₀ : ℝ) =
          2 ^ (2 * n + 1) * (Real.log (M : ℝ)) ^ n * Real.log (ρ / (d : ℝ)) /
            (Real.log (1 + ε)) ^ n := by
        field_simp [hlogx0_pos.ne']
      exact h1.trans_eq hEq
    let K₀ : ℝ := 2 ^ (2 * n + 1) * (Real.log (C : ℝ)) ^ n / (Real.log (1 + ε)) ^ n
    let K₁ : ℝ := (4 * Real.log (C : ℝ)) ^ (n + 1) / (Real.log (1 + ε)) ^ n
    have hlog_ρd_nonneg : 0 ≤ Real.log (ρ / (d : ℝ)) := Real.log_nonneg (by linarith)
    have hlogε_pos : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
    have hlog_r_K0 : Real.log (r : ℝ) ≤ K₀ * Real.log (ρ / (d : ℝ)) := by
      calc Real.log (r : ℝ)
          ≤ 2 ^ (2 * n + 1) * (Real.log (M : ℝ)) ^ n * Real.log (ρ / (d : ℝ)) /
              (Real.log (1 + ε)) ^ n := hlog_r_le.trans hmul_ub
        _ ≤ 2 ^ (2 * n + 1) * (Real.log (C : ℝ)) ^ n * Real.log (ρ / (d : ℝ)) /
              (Real.log (1 + ε)) ^ n := by gcongr
        _ = K₀ * Real.log (ρ / (d : ℝ)) := by simp only [K₀]; ring
    have h3d_le_ρ : 3 * (d : ℝ) ≤ ρ := (le_div_iff₀ hd_real_pos).mp hρd
    have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
    have hρ_ge3 : 3 ≤ ρ := by nlinarith
    have hρ_pos : 0 < ρ := by linarith
    have hlog_dr : Real.log ((d * r : ℕ) : ℝ) = Real.log (d : ℝ) + Real.log (r : ℝ) := by
      rw [Nat.cast_mul, Real.log_mul hd_real_pos.ne' hr_real_pos.ne']
    have hlog_div : Real.log (ρ / (d : ℝ)) = Real.log ρ - Real.log (d : ℝ) :=
      Real.log_div hρ_pos.ne' hd_real_pos.ne'
    obtain ⟨h1_le_K0, hK0_le_K1⟩ := degree_exponent_bounds n C hC2 hε0 hε1
    have hlog_d_nonneg : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg hd_ge1
    have hlog_ρ_nonneg : 0 ≤ Real.log ρ := Real.log_nonneg (by linarith)
    have hlog_r_sub : Real.log (r : ℝ) ≤ K₀ * (Real.log ρ - Real.log (d : ℝ)) :=
      hlog_div ▸ hlog_r_K0
    have hlog_dr_le : Real.log ((d * r : ℕ) : ℝ) ≤ K₁ * Real.log ρ := by
      calc Real.log ((d * r : ℕ) : ℝ)
          = Real.log (d : ℝ) + Real.log (r : ℝ) := hlog_dr
        _ ≤ Real.log (d : ℝ) + K₀ * (Real.log ρ - Real.log (d : ℝ)) := by gcongr
        _ = K₀ * Real.log ρ - (K₀ - 1) * Real.log (d : ℝ) := by ring
        _ ≤ K₀ * Real.log ρ := by
            have : 0 ≤ (K₀ - 1) * Real.log (d : ℝ) := mul_nonneg (by linarith) hlog_d_nonneg
            linarith
        _ ≤ K₁ * Real.log ρ := mul_le_mul_of_nonneg_right hK0_le_K1 hlog_ρ_nonneg
    have hdr_pos : (0 : ℝ) < ((d * r : ℕ) : ℝ) := by positivity
    calc ((d * r : ℕ) : ℝ)
        = Real.exp (Real.log ((d * r : ℕ) : ℝ)) := (Real.exp_log hdr_pos).symm
      _ ≤ Real.exp (K₁ * Real.log ρ) := Real.exp_le_exp.mpr hlog_dr_le
      _ = Real.exp (Real.log ρ * K₁) := by rw [mul_comm]
      _ = ρ ^ K₁ := (Real.rpow_def_of_pos hρ_pos K₁).symm

/-- **Degree selection**: given `n ≥ 1`, `1 ≤ d ≤ C ^ n`, residue powers `2 ≤ q_i ^ f_i ≤ C`,
`ρ ≥ 3 * C ^ n`, and `0 < ε < 1`, there exist positive integers `r` and `k_0, ..., k_{n-1}` such
that `r ≤ q_i ^ (f_i * k_i) ≤ (1 + ε_eff) * r` (where `ε_eff = 0` for `n = 1` and `ε_eff = ε`
for `1 < n`), `ρ ≤ d * r`, `d * r ≤ C * ρ` when `n = 1`, and
`d * r ≤ ρ ^ ((4 * log C) ^ (n + 1) / (log (1 + ε)) ^ n)` when `1 < n`. -/
theorem choose_degree_params {n : ℕ} (hn : 0 < n) (d C : ℕ) (hd_pos : 0 < d) (hC2 : 2 ≤ C)
    (hdC : d ≤ C ^ n) (q f : Fin n → ℕ) (hq : ∀ i, 2 ≤ q i) (hf : ∀ i, 1 ≤ f i)
    (hqfC : ∀ i, q i ^ f i ≤ C) (ρ : ℝ) (hρ : (3 * C ^ n : ℝ) ≤ ρ)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    let ε_eff : ℝ := if n = 1 then 0 else ε
    ∃ (r : ℕ) (k : Fin n → ℕ),
      0 < r ∧
      (∀ i, 0 < k i) ∧
      (∀ i, r ≤ q i ^ (f i * k i)) ∧
      (∀ i, ((q i ^ (f i * k i) : ℕ) : ℝ) ≤ (1 + ε_eff) * (r : ℝ)) ∧
      ρ ≤ ((d * r : ℕ) : ℝ) ∧
      (n = 1 → ((d * r : ℕ) : ℝ) ≤ (C : ℝ) * ρ) ∧
      (1 < n →
        ((d * r : ℕ) : ℝ) ≤ ρ ^ ((4 * Real.log (C : ℝ)) ^ (n + 1) / (Real.log (1 + ε)) ^ n)) := by
  intro ε_eff
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hn1
  · obtain ⟨r, k, hr, hk, hle, hup, hρdr, hdrC⟩ :=
      choose_degree_params_one d C hd_pos hdC q f hq hf hqfC ρ hρ
    refine ⟨r, k, hr, hk, hle, ?_, hρdr, fun _ ↦ hdrC, fun h ↦ by omega⟩
    simpa [ε_eff] using hup
  · obtain ⟨r, k, hr, hk, hle, hup, hρdr, hdr_pow⟩ :=
      choose_degree_params_gt_one hn d C hd_pos hC2 hdC q f hq hf hqfC ρ hρ ε hε0 hε1
    refine ⟨r, k, hr, hk, hle, ?_, hρdr, fun h ↦ by omega, fun _ ↦ hdr_pow⟩
    simpa [ε_eff, hn1.ne'] using hup

end DegreeSelection

/-! ### Global Polynomial Construction via Chinese Remainder Theorem -/

section GlobalPoly

private noncomputable def polyOfCoeffs {R : Type*} [CommRing R] (N : ℕ) (c : ℕ → R) : R[X] :=
  ∑ j ∈ Finset.range N, Polynomial.C (c j) * Polynomial.X ^ j + Polynomial.X ^ N

private theorem coeff_polyOfCoeffs {R : Type*} [CommRing R] (N : ℕ) (c : ℕ → R) (j : ℕ) :
    (polyOfCoeffs N c).coeff j = if j < N then c j else if j = N then 1 else 0 := by
  dsimp [polyOfCoeffs]
  have hsum : (∑ i ∈ Finset.range N, Polynomial.C (c i) * Polynomial.X ^ i).coeff j =
      ∑ i ∈ Finset.range N, (Polynomial.C (c i) * Polynomial.X ^ i).coeff j := by
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Polynomial.coeff_add, ih, Finset.sum_range_succ]
  rw [hsum]
  simp only [Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_X_pow, Finset.sum_ite_eq,
    Finset.mem_range]
  by_cases hjN : j < N
  · simp [hjN, hjN.ne]
  · simp [hjN]

private theorem natDegree_polyOfCoeffs {R : Type*} [CommRing R] [Nontrivial R]
    (N : ℕ) (c : ℕ → R) :
    (polyOfCoeffs N c).natDegree = N := by
  refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (by simp [coeff_polyOfCoeffs]))
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [coeff_polyOfCoeffs]
  have h1 : ¬ (j < N) := by omega
  have h2 : j ≠ N := by omega
  simp [h1, h2]

private theorem monic_polyOfCoeffs {R : Type*} [CommRing R] [Nontrivial R]
    (N : ℕ) (c : ℕ → R) :
    (polyOfCoeffs N c).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_polyOfCoeffs, coeff_polyOfCoeffs]
  simp

private theorem coeff_sub_eq_zero_of_monic_of_natDegree_eq {R : Type*} [CommRing R]
    {p q : R[X]} {D : ℕ} (hp_mon : p.Monic) (hq_mon : q.Monic)
    (hp_deg : p.natDegree = D) (hq_deg : q.natDegree = D) {j : ℕ} (hj : D ≤ j) :
    p.coeff j - q.coeff j = 0 := by
  rcases eq_or_lt_of_le hj with rfl | hlt
  · rw [← hp_deg, hp_mon.coeff_natDegree, hp_deg, ← hq_deg, hq_mon.coeff_natDegree, sub_self]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hp_deg ▸ hlt),
      Polynomial.coeff_eq_zero_of_natDegree_lt (hq_deg ▸ hlt), sub_self]

private theorem primeUnder_eq_of_liesOver {K : Type*} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {p : ℕ}
    (h : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})) :
    primeUnder v = p := by
  have h1 : Ideal.span {((primeUnder v : ℕ) : ℤ)} = v.asIdeal.under ℤ :=
    (Ideal.liesOver_iff v.asIdeal _).mp (liesOver_span_primeUnder v)
  have h2 : Ideal.span {(p : ℤ)} = v.asIdeal.under ℤ :=
    (Ideal.liesOver_iff v.asIdeal _).mp h
  simpa [Ideal.absNorm_span_singleton] using congrArg Ideal.absNorm (h1.trans h2.symm)

private theorem exists_prime_and_place_above {K : Type*} [Field K] [NumberField K]
    (Pmax : ℕ) (hPmax : 2 ≤ Pmax) :
    ∃ (p₀ : ℕ) (v₀ : IsDedekindDomain.HeightOneSpectrum (𝓞 K)),
      p₀.Prime ∧ Pmax < p₀ ∧ p₀ ≤ 2 * Pmax ∧
      v₀.asIdeal.LiesOver (Ideal.span {(p₀ : ℤ)}) ∧ primeUnder v₀ = p₀ := by
  obtain ⟨p₀, hp₀, hPmax_lt, hp₀_le⟩ := Nat.exists_prime_lt_and_le_two_mul Pmax (by omega)
  obtain ⟨u₀, hu₀⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq hp₀
  have hint : Algebra.IsIntegral (𝓞 ℚ) (𝓞 K) := Algebra.IsIntegral.tower_top ℤ
  have hinj : Function.Injective (algebraMap (𝓞 ℚ) (𝓞 K)) := by
    intro x y hxy
    ext1
    apply (algebraMap ℚ K).injective
    exact congrArg Subtype.val hxy
  have : FaithfulSMul (𝓞 ℚ) (𝓞 K) := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have : u₀.asIdeal.IsMaximal := u₀.isMaximal
  obtain ⟨P₀, hP₀_max, hP₀_over⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) u₀.asIdeal
  have hP₀_prime : P₀.IsPrime := hP₀_max.isPrime
  have hP₀_ne : P₀ ≠ ⊥ := by
    intro hbot
    apply u₀.ne_bot
    rw [P₀.over_def u₀.asIdeal, hbot, Ideal.under_def, Ideal.comap_bot_of_injective _ hinj]
  let v₀ : IsDedekindDomain.HeightOneSpectrum (𝓞 K) := ⟨P₀, hP₀_prime, hP₀_ne⟩
  have hv₀_over : v₀.asIdeal.LiesOver (Ideal.span {(p₀ : ℤ)}) := by
    have h := Rat.HeightOneSpectrum.liesOver_span_absNorm u₀ P₀
    rwa [hu₀] at h
  exact ⟨p₀, v₀, hp₀, hPmax_lt, hp₀_le, hv₀_over, primeUnder_eq_of_liesOver v₀ hv₀_over⟩

private theorem exists_monic_irreducible_mod {K : Type*} [Field K] [NumberField K]
    (v₀ : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (D : ℕ) (hD : 0 < D) :
    ∃ g₀ : (𝓞 K)[X], g₀.Monic ∧ g₀.natDegree = D ∧
      Irreducible (g₀.map (Ideal.Quotient.mk v₀.asIdeal)) := by
  classical
  let F₀ := 𝓞 K ⧸ v₀.asIdeal
  have : v₀.asIdeal.IsMaximal := v₀.isMaximal
  let _ : Field F₀ := Ideal.Quotient.field v₀.asIdeal
  have : Finite F₀ := Ring.HasFiniteQuotients.finiteQuotient v₀.ne_bot
  obtain ⟨p, _⟩ := CharP.exists F₀
  have : Fact p.Prime := ⟨CharP.char_is_prime F₀ p⟩
  have : NeZero D := ⟨hD.ne'⟩
  let L₀ := FiniteField.Extension F₀ p D
  obtain ⟨α, hα⟩ := Field.exists_primitive_element_of_finite_top F₀ L₀
  have hint : IsIntegral F₀ α := Algebra.IsIntegral.isIntegral α
  let q_bar : F₀[X] := minpoly F₀ α
  have hq_mon : q_bar.Monic := minpoly.monic hint
  have hq_irr : Irreducible q_bar := minpoly.irreducible hint
  have htop : Module.finrank F₀ (⊤ : IntermediateField F₀ L₀) = Module.finrank F₀ L₀ :=
    (IntermediateField.topEquiv (F := F₀) (E := L₀)).toLinearEquiv.finrank_eq
  have hq_deg : q_bar.natDegree = D := by
    rw [← IntermediateField.adjoin.finrank hint, hα, htop, FiniteField.finrank_extension]
  let π₀ := Ideal.Quotient.mk v₀.asIdeal
  choose lift hlift using fun j : ℕ ↦ Ideal.Quotient.mk_surjective (q_bar.coeff j)
  let g₀ : (𝓞 K)[X] := polyOfCoeffs D lift
  have hg₀_mon : g₀.Monic := monic_polyOfCoeffs D lift
  have hg₀_deg : g₀.natDegree = D := natDegree_polyOfCoeffs D lift
  have hg₀_map : g₀.map π₀ = q_bar := by
    ext j
    rw [Polynomial.coeff_map, coeff_polyOfCoeffs]
    rcases lt_trichotomy j D with hj | rfl | hj
    · simp only [hj, ↓reduceIte]
      exact hlift j
    · simp [hq_deg ▸ hq_mon.coeff_natDegree]
    · have h1 : ¬ (j < D) := by omega
      have h2 : j ≠ D := by omega
      simp [h1, h2, Polynomial.coeff_eq_zero_of_natDegree_lt (hq_deg ▸ hj)]
  exact ⟨g₀, hg₀_mon, hg₀_deg, hg₀_map ▸ hq_irr⟩

private theorem exists_crt_poly_lift {K : Type*} [Field K]
    {ι : Type*} [Finite ι]
    (I : ι → Ideal (𝓞 K)) (hI_cop : Pairwise (fun x y ↦ IsCoprime (I x) (I y)))
    (D : ℕ) (f : ι → (𝓞 K)[X]) (hf_mon : ∀ x, (f x).Monic)
    (hf_deg : ∀ x, (f x).natDegree = D) :
    ∃ b : (𝓞 K)[X], b.Monic ∧ b.natDegree = D ∧
      ∀ x : ι, ∀ j : ℕ, b.coeff j - (f x).coeff j ∈ I x := by
  let eCRT := Ideal.quotientInfRingEquivPiQuotient I hI_cop
  have hex : ∀ j : ℕ, ∃ bj : 𝓞 K, ∀ x : ι, bj - (f x).coeff j ∈ I x := by
    intro j
    let target : ∀ x : ι, 𝓞 K ⧸ I x := fun x ↦ Ideal.Quotient.mk (I x) ((f x).coeff j)
    obtain ⟨q, hq⟩ := eCRT.surjective target
    obtain ⟨bj, rfl⟩ := Ideal.Quotient.mk_surjective q
    refine ⟨bj, fun x ↦ ?_⟩
    have hx := congr_fun hq x
    rw [Ideal.quotientInfRingEquivPiQuotient_mk_apply] at hx
    exact Ideal.Quotient.eq.mp hx
  choose bj hbj using hex
  let b : (𝓞 K)[X] := polyOfCoeffs D bj
  have hb_mon : b.Monic := monic_polyOfCoeffs D bj
  have hb_deg : b.natDegree = D := natDegree_polyOfCoeffs D bj
  refine ⟨b, hb_mon, hb_deg, fun x j ↦ ?_⟩
  by_cases hj : j < D
  · simpa [b, coeff_polyOfCoeffs, hj] using hbj j x
  · rw [coeff_sub_eq_zero_of_monic_of_natDegree_eq hb_mon (hf_mon x) hb_deg (hf_deg x) (by omega)]
    exact (I x).zero_mem

private theorem exists_small_poly_mod_ideal {K : Type*} [Field K] [NumberField K]
    (a : Ideal (𝓞 K)) (ha : a ≠ ⊥) (D : ℕ) (b : (𝓞 K)[X])
    (hb_mon : b.Monic) (hb_deg : b.natDegree = D) :
    ∃ g : (𝓞 K)[X], g.Monic ∧ g.natDegree = D ∧
      (∀ j : ℕ, g.coeff j - b.coeff j ∈ a) ∧
      (∀ j < D, ∀ σ : K →+* ℂ,
        ‖σ (g.coeff j : K)‖ ≤
          deltaK K * (Ideal.absNorm a : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)) := by
  obtain ⟨A, hA_bij, hA_bd⟩ := prop_small_rep a ha
  choose cj hcj using fun j : ℕ ↦ hA_bij.surjective (Ideal.Quotient.mk a (b.coeff j))
  let g : (𝓞 K)[X] := polyOfCoeffs D (fun j ↦ (cj j).1)
  have hg_mon : g.Monic := monic_polyOfCoeffs D (fun j ↦ (cj j).1)
  have hg_deg : g.natDegree = D := natDegree_polyOfCoeffs D (fun j ↦ (cj j).1)
  refine ⟨g, hg_mon, hg_deg, fun j ↦ ?_, fun j hj σ ↦ ?_⟩
  · by_cases hjD : j < D
    · simp only [g, coeff_polyOfCoeffs, hjD, ↓reduceIte]
      exact Ideal.Quotient.eq.mp (hcj j)
    · rw [coeff_sub_eq_zero_of_monic_of_natDegree_eq hg_mon hb_mon hg_deg hb_deg (by omega)]
      exact a.zero_mem
  · simp only [g, coeff_polyOfCoeffs, hj, ↓reduceIte]
    exact hA_bd (cj j).1 (cj j).2 σ

/-- **Global polynomial construction**: given `n ≥ 1` distinct finite places `v_0, ..., v_{n-1}`
of a number field `K` with underlying rational primes `≤ Pmax`, exponents `m_i`, and monic local
polynomials `g_loc i ∈ (𝓞 K)[X]` of degree `D > 0`, there exist a prime `p₀`
(`Pmax < p₀ ≤ 2 * Pmax`), a height-one prime `v₀` above `p₀`, and a monic polynomial
`g ∈ (𝓞 K)[X]` of degree `D` that is irreducible over `K`, congruent to `g_loc i` modulo
`v_i ^ m_i` for every `i`, and has all archimedean conjugates of its coefficients bounded by
`deltaK K * (N(v₀) * ∏ i, N(v_i) ^ m_i) ^ (1 / [K : ℚ])`. -/
theorem construct_global_polynomial {K : Type*} [Field K] [NumberField K]
    {n : ℕ} (hn : 0 < n)
    (v : Fin n → IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (hv : Function.Injective v)
    (m : Fin n → ℕ) (D : ℕ) (hD : 0 < D)
    (g_loc : Fin n → (𝓞 K)[X]) (hg_loc_mon : ∀ i, (g_loc i).Monic)
    (hg_loc_deg : ∀ i, (g_loc i).natDegree = D)
    (Pmax : ℕ) (hPmax : ∀ i, primeUnder (v i) ≤ Pmax) :
    ∃ (p₀ : ℕ) (v₀ : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (g : (𝓞 K)[X]),
      p₀.Prime ∧
      Pmax < p₀ ∧
      p₀ ≤ 2 * Pmax ∧
      v₀.asIdeal.LiesOver (Ideal.span {(p₀ : ℤ)}) ∧
      primeUnder v₀ = p₀ ∧
      (∀ i, v₀ ≠ v i) ∧
      g.Monic ∧
      g.natDegree = D ∧
      Irreducible (g.map (algebraMap (𝓞 K) K)) ∧
      (∀ i : Fin n, ∀ j : ℕ, g.coeff j - (g_loc i).coeff j ∈ (v i).asIdeal ^ (m i)) ∧
      (∀ j < D, ∀ σ : K →+* ℂ,
        ‖σ (g.coeff j : K)‖ ≤
          deltaK K * ((Ideal.absNorm v₀.asIdeal : ℝ) *
            ∏ i : Fin n, (Ideal.absNorm (v i).asIdeal : ℝ) ^ (m i)) ^
              ((1 : ℝ) / Module.finrank ℚ K)) := by
  have hPmax2 : 2 ≤ Pmax :=
    (primeUnder_prime (v ⟨0, hn⟩)).two_le.trans (hPmax ⟨0, hn⟩)
  obtain ⟨p₀, v₀, hp₀, hPmax_lt, hp₀_le, hv₀_over, hv₀_prime⟩ :=
    exists_prime_and_place_above (K := K) Pmax hPmax2
  have hv₀_ne : ∀ i : Fin n, v₀ ≠ v i := by
    intro i h
    have hp_eq : primeUnder v₀ = primeUnder (v i) := congrArg primeUnder h
    have hle := hPmax i
    omega
  obtain ⟨g₀, hg₀_mon, hg₀_deg, hg₀_irr⟩ := exists_monic_irreducible_mod v₀ D hD
  let I : Option (Fin n) → Ideal (𝓞 K) := fun x ↦ match x with
    | none => v₀.asIdeal
    | some i => (v i).asIdeal ^ (m i)
  have hI_cop : Pairwise (fun x y ↦ IsCoprime (I x) (I y)) := by
    let w : Option (Fin n) → IsDedekindDomain.HeightOneSpectrum (𝓞 K) := fun x ↦ match x with
      | none => v₀
      | some i => v i
    let exp : Option (Fin n) → ℕ := fun x ↦ match x with
      | none => 1
      | some i => m i
    have hw_inj : Function.Injective w := by
      intro x y hxy
      cases x with
      | none =>
        cases y with
        | none => rfl
        | some j => exact absurd hxy (hv₀_ne j)
      | some i =>
        cases y with
        | none => exact absurd hxy.symm (hv₀_ne i)
        | some j => exact congrArg some (hv hxy)
    have hw_max : ∀ z : Option (Fin n), (w z).asIdeal.IsMaximal :=
      fun z ↦ IsDedekindDomain.HeightOneSpectrum.isMaximal (w z)
    intro x y hxy
    have hw_ne : w x ≠ w y := hw_inj.ne hxy
    have hideal_ne : (w x).asIdeal ≠ (w y).asIdeal :=
      IsDedekindDomain.HeightOneSpectrum.asIdeal_injective.ne hw_ne
    have := hw_max x
    have := hw_max y
    have hcop : IsCoprime (w x).asIdeal (w y).asIdeal := Ideal.isCoprime_of_isMaximal hideal_ne
    have hpow : IsCoprime ((w x).asIdeal ^ exp x) ((w y).asIdeal ^ exp y) :=
      hcop.pow (m := exp x) (n := exp y)
    cases x <;> cases y <;> simpa [I, w, exp] using hpow
  let f_loc : Option (Fin n) → (𝓞 K)[X] := fun x ↦ match x with
    | none => g₀
    | some i => g_loc i
  have hf_mon : ∀ x, (f_loc x).Monic := fun x ↦ match x with
    | none => hg₀_mon
    | some i => hg_loc_mon i
  have hf_deg : ∀ x, (f_loc x).natDegree = D := fun x ↦ match x with
    | none => hg₀_deg
    | some i => hg_loc_deg i
  obtain ⟨b, hb_mon, hb_deg, hb_cong⟩ :=
    exists_crt_poly_lift I hI_cop D f_loc hf_mon hf_deg
  let a : Ideal (𝓞 K) := ∏ x : Option (Fin n), I x
  have ha_ne_bot : a ≠ ⊥ := by
    refine Finset.prod_induction I (· ≠ ⊥) (fun _ _ ha hb ↦ mul_ne_zero ha hb)
      (one_ne_zero : (1 : Ideal (𝓞 K)) ≠ ⊥) fun x _ ↦ ?_
    cases x with
    | none => exact v₀.ne_bot
    | some i => exact pow_ne_zero (m i) (v i).ne_bot
  have ha_eq_iInf : a = ⨅ x : Option (Fin n), I x := by
    have hp : ((Finset.univ : Finset (Option (Fin n))) : Set (Option (Fin n))).Pairwise
        (fun x y ↦ IsCoprime (I x) (I y)) :=
      fun x _ y _ hxy ↦ hI_cop hxy
    simpa [a] using Ideal.prod_eq_iInf_of_pairwise_isCoprime hp
  have ha_norm : Ideal.absNorm a =
      Ideal.absNorm v₀.asIdeal * ∏ i : Fin n, Ideal.absNorm (v i).asIdeal ^ (m i) := by
    dsimp [a]
    rw [map_prod, Fintype.prod_option]
    simp only [I, map_pow]
  obtain ⟨g, hg_mon, hg_deg, hg_cong_a, hg_bound⟩ :=
    exists_small_poly_mod_ideal a ha_ne_bot D b hb_mon hb_deg
  have hg_cong_v₀ : ∀ j : ℕ, g.coeff j - g₀.coeff j ∈ v₀.asIdeal := by
    intro j
    have ha_le : a ≤ I none := ha_eq_iInf ▸ iInf_le I none
    have h1 : g.coeff j - b.coeff j ∈ v₀.asIdeal := ha_le (hg_cong_a j)
    have h2 : b.coeff j - g₀.coeff j ∈ v₀.asIdeal := hb_cong none j
    simpa using v₀.asIdeal.add_mem h1 h2
  have hg_map_v₀ : g.map (Ideal.Quotient.mk v₀.asIdeal) =
      g₀.map (Ideal.Quotient.mk v₀.asIdeal) := by
    ext j
    rw [Polynomial.coeff_map, Polynomial.coeff_map, ← sub_eq_zero, ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem]
    exact hg_cong_v₀ j
  have : (nilradical (𝓞 K)).IsPrime := by
    rw [nilradical_eq_zero]
    exact ⟨top_ne_bot.symm, fun {x y} hxy ↦ mul_eq_zero.mp hxy⟩
  have : IsDomain (𝓞 K ⧸ v₀.asIdeal) := Ideal.Quotient.isDomain v₀.asIdeal
  have hg_irr_OK : Irreducible g :=
    Polynomial.Monic.irreducible_of_irreducible_map_of_isPrime_nilradical
      (Ideal.Quotient.mk v₀.asIdeal) g hg_mon (hg_map_v₀ ▸ hg₀_irr)
  have hg_irr_K : Irreducible (g.map (algebraMap (𝓞 K) K)) :=
    hg_mon.irreducible_iff_irreducible_map_fraction_map.mp hg_irr_OK
  refine ⟨p₀, v₀, g, hp₀, hPmax_lt, hp₀_le, hv₀_over, hv₀_prime, hv₀_ne, hg_mon, hg_deg,
    hg_irr_K, fun i j ↦ ?_, fun j hj σ ↦ ?_⟩
  · have ha_le : a ≤ I (some i) := ha_eq_iInf ▸ iInf_le I (some i)
    have h1 : g.coeff j - b.coeff j ∈ (v i).asIdeal ^ (m i) := ha_le (hg_cong_a j)
    have h2 : b.coeff j - (g_loc i).coeff j ∈ (v i).asIdeal ^ (m i) := hb_cong (some i) j
    simpa using ((v i).asIdeal ^ (m i)).add_mem h1 h2
  · have hnorm_real : (Ideal.absNorm a : ℝ) =
        (Ideal.absNorm v₀.asIdeal : ℝ) *
          ∏ i : Fin n, (Ideal.absNorm (v i).asIdeal : ℝ) ^ (m i) := by
      exact_mod_cast ha_norm
    simpa [hnorm_real] using hg_bound j hj σ

end GlobalPoly

/-! ### Global Polynomials with Prescribed Local Splitting -/

section GlobalSplitting

open IsLocalRing ValuativeRel

private theorem ramificationIdx_mul_inertiaDeg_int_le_finrank
    {K : Type*} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ ≤ Module.finrank ℚ K := by
  classical
  let p : Ideal ℤ := Ideal.span {((primeUnder v : ℕ) : ℤ)}
  have hp_prime : p.IsPrime :=
    (Ideal.span_singleton_prime (mod_cast (primeUnder_prime v).ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp (primeUnder_prime v))
  have hp_ne : p ≠ ⊥ := by simp [p, (primeUnder_prime v).ne_zero]
  have hp_max : p.IsMaximal := hp_prime.isMaximal hp_ne
  let _ : Fintype (p.primesOver (𝓞 K)) :=
    Set.Finite.fintype (IsDedekindDomain.primesOver_finite p (𝓞 K))
  have hover : v.asIdeal.LiesOver p := liesOver_span_primeUnder v
  let q₀ : p.primesOver (𝓞 K) := ⟨v.asIdeal, v.isPrime, hover⟩
  have hle_sum : q₀.1.ramificationIdx ℤ * q₀.1.inertiaDeg ℤ ≤
      ∑ q : p.primesOver (𝓞 K), q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ :=
    Finset.single_le_sum (f := fun q : p.primesOver (𝓞 K) ↦
      q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ q₀)
  have hsum_eq : ∑ q : p.primesOver (𝓞 K), q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ =
      Module.finrank ℤ (𝓞 K) :=
    Ideal.sum_ramification_inertia_eq_finrank p (𝓞 K)
  exact hle_sum.trans (hsum_eq.trans (NumberField.RingOfIntegers.rank K)).le

private theorem ramificationIdx_int_le_finrank {K : Type*} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    v.asIdeal.ramificationIdx ℤ ≤ Module.finrank ℚ K :=
  (Nat.le_mul_of_pos_right _ (Ideal.inertiaDeg_pos (R := ℤ) (S := 𝓞 K) (q := v.asIdeal))).trans
    (ramificationIdx_mul_inertiaDeg_int_le_finrank v)

private theorem inertiaDeg_int_le_finrank {K : Type*} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    v.asIdeal.inertiaDeg ℤ ≤ Module.finrank ℚ K := by
  have hp_ne : (Ideal.span {((primeUnder v : ℕ) : ℤ)} : Ideal ℤ) ≠ ⊥ := by
    simp [(primeUnder_prime v).ne_zero]
  have hover : v.asIdeal.LiesOver (Ideal.span {((primeUnder v : ℕ) : ℤ)}) :=
    liesOver_span_primeUnder v
  have he_pos : 0 < v.asIdeal.ramificationIdx ℤ :=
    Ideal.ramificationIdx_pos_of_isDedekindDomain' v.asIdeal hp_ne
  exact (Nat.le_mul_of_pos_left _ he_pos).trans
    (ramificationIdx_mul_inertiaDeg_int_le_finrank v)

private theorem local_exponent_bound {K : Type*} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra (v.adicCompletion K) E] [ValuativeExtension (v.adicCompletion K) E]
    [Module.Finite (v.adicCompletion K) E] [IsGalois (v.adicCompletion K) E]
    {n d C : ℕ} (hn : 0 < n) (hC2 : 2 ≤ C)
    (hKC : Module.finrank ℚ K ≤ C) (hdC : d ≤ C ^ n)
    (hefC : TauCeti.ramificationIndex (v.adicCompletion K) E *
      TauCeti.inertiaDegree (v.adicCompletion K) E ≤ C) :
    (TauCeti.ramificationIndex (v.adicCompletion K) E : ℝ) *
      ((d : ℝ) + (Nat.card (AlgEquiv (v.adicCompletion K) E E) : ℝ) +
        (v.asIdeal.ramificationIdx ℤ : ℝ) / ((primeUnder v : ℝ) - 1) + 1) ≤
      ((4 * C ^ (n + 1) : ℕ) : ℝ) := by
  let F := v.adicCompletion K
  let e := TauCeti.ramificationIndex F E
  let f := TauCeti.inertiaDegree F E
  have hf_pos : 0 < f := TauCeti.inertiaDegree_pos
  have he_le_C : e ≤ C := (Nat.le_mul_of_pos_right e hf_pos).trans hefC
  have hG_eq : Nat.card (AlgEquiv F E E) = e * f := by
    rw [IsGalois.card_aut_eq_finrank, ← TauCeti.ramificationIndex_mul_inertiaDegree F E]
  have hp_ge2 : 2 ≤ primeUnder v := (primeUnder_prime v).two_le
  have hp_sub : (1 : ℝ) ≤ (primeUnder v : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (primeUnder v : ℝ) := by exact_mod_cast hp_ge2
    linarith
  have hev_le_C : v.asIdeal.ramificationIdx ℤ ≤ C :=
    (ramificationIdx_int_le_finrank v).trans hKC
  have hdiv_le : (v.asIdeal.ramificationIdx ℤ : ℝ) / ((primeUnder v : ℝ) - 1) ≤ (C : ℝ) := by
    calc (v.asIdeal.ramificationIdx ℤ : ℝ) / ((primeUnder v : ℝ) - 1)
        ≤ (v.asIdeal.ramificationIdx ℤ : ℝ) / 1 :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) zero_lt_one hp_sub
      _ = (v.asIdeal.ramificationIdx ℤ : ℝ) := div_one _
      _ ≤ (C : ℝ) := by exact_mod_cast hev_le_C
  have hC_ge1 : 1 ≤ C := by omega
  have hC_le_Cn : C ≤ C ^ n := Nat.le_self_pow hn.ne' C
  have h1_le_Cn : 1 ≤ C ^ n := Nat.one_le_pow n C hC_ge1
  have he_real : (e : ℝ) ≤ (C : ℝ) := by exact_mod_cast he_le_C
  have hd_real : (d : ℝ) ≤ (C : ℝ) ^ n := by exact_mod_cast hdC
  have hG_real : (Nat.card (AlgEquiv F E E) : ℝ) ≤ (C : ℝ) ^ n := by
    rw [hG_eq]
    exact_mod_cast hefC.trans hC_le_Cn
  have hC_real_Cn : (C : ℝ) ≤ (C : ℝ) ^ n := by exact_mod_cast hC_le_Cn
  have h1_real_Cn : (1 : ℝ) ≤ (C : ℝ) ^ n := by exact_mod_cast h1_le_Cn
  have hsum_le : (d : ℝ) + (Nat.card (AlgEquiv F E E) : ℝ) +
      (v.asIdeal.ramificationIdx ℤ : ℝ) / ((primeUnder v : ℝ) - 1) + 1 ≤
      4 * (C : ℝ) ^ n := by
    linarith
  calc (e : ℝ) * ((d : ℝ) + (Nat.card (AlgEquiv F E E) : ℝ) +
        (v.asIdeal.ramificationIdx ℤ : ℝ) / ((primeUnder v : ℝ) - 1) + 1)
      ≤ (C : ℝ) * (4 * (C : ℝ) ^ n) := by
        refine mul_le_mul he_real hsum_le (by positivity) (Nat.cast_nonneg C)
    _ = ((4 * C ^ (n + 1) : ℕ) : ℝ) := by
        push_cast
        ring

/-- **Global polynomial construction with local splitting**: combining degree selection, local
Galois-invariant approximation, global CRT polynomial construction, and quantitative Hensel root
lifting, produces a monic irreducible polynomial `g ∈ (𝓞 K)[X]` of degree `d * r` with controlled
degree, small archimedean conjugates, and `d * r` distinct roots in every `E_i`. -/
theorem construct_global_polynomial_local_splitting {K : Type*} [Field K] [NumberField K]
    {n : ℕ} (hn : 0 < n)
    (v : Fin n → IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (hv : Function.Injective v)
    (E : Fin n → Type*) [∀ i, Field (E i)] [∀ i, ValuativeRel (E i)]
    [∀ i, TopologicalSpace (E i)] [∀ i, IsNonarchimedeanLocalField (E i)]
    [∀ i, Algebra ((v i).adicCompletion K) (E i)]
    [∀ i, ValuativeExtension ((v i).adicCompletion K) (E i)]
    [∀ i, Module.Finite ((v i).adicCompletion K) (E i)]
    [∀ i, IsGalois ((v i).adicCompletion K) (E i)]
    (d : ℕ) (hd_pos : 0 < d)
    (hd_dvd : ∀ i, Nat.card (AlgEquiv ((v i).adicCompletion K) (E i) (E i)) ∣ d)
    (C Pmax : ℕ) (hC2 : 2 ≤ C) (hKC : Module.finrank ℚ K ≤ C) (hdC : d ≤ C ^ n)
    (hefC : ∀ i, TauCeti.ramificationIndex ((v i).adicCompletion K) (E i) *
      TauCeti.inertiaDegree ((v i).adicCompletion K) (E i) ≤ C)
    (hqfC : ∀ i, Ideal.absNorm (v i).asIdeal ^
      TauCeti.inertiaDegree ((v i).adicCompletion K) (E i) ≤ C)
    (hPmax : ∀ i, primeUnder (v i) ≤ Pmax)
    (ρ : ℝ) (hρ : (3 * C ^ n : ℝ) ≤ ρ) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    let ε_eff : ℝ := if n = 1 then 0 else ε
    let c : ℕ := 4 * C ^ (n + 1)
    ∃ (r : ℕ) (k : Fin n → ℕ) (p₀ : ℕ) (v₀ : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
      (g : (𝓞 K)[X]),
      0 < r ∧
      (∀ i, 0 < k i) ∧
      (∀ i, r ≤ Ideal.absNorm (v i).asIdeal ^
        (TauCeti.inertiaDegree ((v i).adicCompletion K) (E i) * k i)) ∧
      (∀ i, ((Ideal.absNorm (v i).asIdeal ^
        (TauCeti.inertiaDegree ((v i).adicCompletion K) (E i) * k i) : ℕ) : ℝ) ≤
        (1 + ε_eff) * (r : ℝ)) ∧
      ρ ≤ ((d * r : ℕ) : ℝ) ∧
      (n = 1 → ((d * r : ℕ) : ℝ) ≤ (C : ℝ) * ρ) ∧
      (1 < n →
        ((d * r : ℕ) : ℝ) ≤ ρ ^ ((4 * Real.log (C : ℝ)) ^ (n + 1) / (Real.log (1 + ε)) ^ n)) ∧
      p₀.Prime ∧ Pmax < p₀ ∧ p₀ ≤ 2 * Pmax ∧
      v₀.asIdeal.LiesOver (Ideal.span {(p₀ : ℤ)}) ∧
      primeUnder v₀ = p₀ ∧
      g.Monic ∧ g.natDegree = d * r ∧
      Irreducible (g.map (algebraMap (𝓞 K) K)) ∧
      (∀ i, ∃ A : Finset (E i), A.card = d * r ∧
        (∀ α ∈ A, (g.map ((algebraMap ((v i).adicCompletion K) (E i)).comp
          (algebraMap (𝓞 K) ((v i).adicCompletion K)))).IsRoot α) ∧
        (g.map ((algebraMap ((v i).adicCompletion K) (E i)).comp
          (algebraMap (𝓞 K) ((v i).adicCompletion K)))).Splits) ∧
      (∀ j < d * r, ∀ σ : K →+* ℂ,
        ‖σ (g.coeff j : K)‖ ≤
          deltaK K * ((Ideal.absNorm v₀.asIdeal : ℝ) *
            ∏ i : Fin n, (Ideal.absNorm (v i).asIdeal : ℝ) ^
              ((d / TauCeti.ramificationIndex ((v i).adicCompletion K) (E i)) *
                (∑ l ∈ Finset.range (k i), Ideal.absNorm (v i).asIdeal ^
                  (TauCeti.inertiaDegree ((v i).adicCompletion K) (E i) * l) +
                  k i + 2 * c))) ^
              ((1 : ℝ) / Module.finrank ℚ K)) := by
  classical
  intro ε_eff c
  let q : Fin n → ℕ := fun i ↦ Ideal.absNorm (v i).asIdeal
  let f : Fin n → ℕ := fun i ↦ TauCeti.inertiaDegree ((v i).adicCompletion K) (E i)
  have hq2 : ∀ i, 2 ≤ q i := fun i ↦ by
    dsimp [q]
    rw [← (v i).natCard_residueField_adicCompletion_eq_absNorm (K := K)]
    exact Finite.one_lt_card
  have hf1 : ∀ i, 1 ≤ f i := fun i ↦ TauCeti.inertiaDegree_pos
  obtain ⟨r, k, hr_pos, hk_pos, hr_le, hqfk_le, hρdr, hdr1, hdr_pow⟩ :=
    choose_degree_params hn d C hd_pos hC2 hdC q f hq2 hf1 hqfC ρ hρ ε hε0 hε1
  have hc_bound : ∀ i, (TauCeti.ramificationIndex ((v i).adicCompletion K) (E i) : ℝ) *
      ((d : ℝ) + (Nat.card (AlgEquiv ((v i).adicCompletion K) (E i) (E i)) : ℝ) +
        ((v i).asIdeal.ramificationIdx ℤ : ℝ) / ((primeUnder (v i) : ℝ) - 1) + 1) ≤
      (c : ℝ) :=
    fun i ↦ local_exponent_bound (v i) (E i) hn hC2 hKC hdC (hefC i)
  have hloc : ∀ i, ∃ (g_i : (𝓞 K)[X]) (A_i : Finset (E i)),
      g_i.Monic ∧ g_i.natDegree = d * r ∧ A_i.card = d * r ∧
      (∀ α ∈ A_i, (g_i.map ((algebraMap ((v i).adicCompletion K) (E i)).comp
        (algebraMap (𝓞 K) ((v i).adicCompletion K)))).IsRoot α) ∧
      (∀ α ∈ A_i, ∀ β ∈ A_i, α ≠ β →
        addVal (E i) (α - β) < ((k i + c : ℤ) : WithTop ℤ)) ∧
      (∀ α ∈ A_i,
        addVal (E i) ((g_i.map ((algebraMap ((v i).adicCompletion K) (E i)).comp
          (algebraMap (𝓞 K) ((v i).adicCompletion K)))).derivative.eval α) ≤
          (((d * (∑ l ∈ Finset.range (k i),
            q i ^ (f i * l) + c) : ℕ) : ℤ) : WithTop ℤ)) := by
    intro i
    obtain ⟨g_i, A_i, h1, h2, h3, _, h5, _, h7, h8, _⟩ :=
      claim_local_polynomial (v i) (E i) d (k i) c r hd_pos (hd_dvd i) (hr_le i) (hc_bound i)
    exact ⟨g_i, A_i, h1, h2, h3, h5, h7, h8⟩
  choose g_loc A_loc hg_loc_mon hg_loc_deg hA_loc_card hA_loc_root hA_loc_sep hA_loc_der using hloc
  let m : Fin n → ℕ := fun i ↦
    (d / TauCeti.ramificationIndex ((v i).adicCompletion K) (E i)) *
      (∑ l ∈ Finset.range (k i), q i ^ (f i * l) + k i + 2 * c)
  have hD : 0 < d * r := Nat.mul_pos hd_pos hr_pos
  obtain ⟨p₀, v₀, g, hp₀, hPmax_lt, hp₀_le, hv₀_over, hv₀_prime, _, hg_mon, hg_deg, hg_irr,
      hg_cong, hg_bound⟩ :=
    construct_global_polynomial hn v hv m (d * r) hD g_loc hg_loc_mon hg_loc_deg Pmax hPmax
  refine ⟨r, k, p₀, v₀, g, hr_pos, hk_pos, hr_le, hqfk_le, hρdr, hdr1, hdr_pow,
    hp₀, hPmax_lt, hp₀_le, hv₀_over, hv₀_prime, hg_mon, hg_deg, hg_irr, fun i ↦ ?_, hg_bound⟩
  have hkc_pos : 0 < k i + c := Nat.add_pos_left (hk_pos i) c
  exact local_roots_of_congruence (v i) (E i) hd_pos hkc_pos (hd_dvd i) (g_loc i) (A_loc i)
    (hg_loc_mon i) (hg_loc_deg i) (hA_loc_card i) (hA_loc_root i) (hA_loc_sep i)
    (hA_loc_der i) g hg_mon hg_deg (hg_cong i)

private theorem vle_iff_vle_of_ringEquiv {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    [ValuativeRel F₁] [ValuativeRel F₂] (e : F₁ ≃+* F₂)
    (he : ∀ x : F₁, e x ∈ 𝒪[F₂] ↔ x ∈ 𝒪[F₁]) (a b : F₁) :
    e a ≤ᵥ e b ↔ a ≤ᵥ b := by
  rw [Valuation.vle_iff_le (ValuativeRel.valuation F₂),
    Valuation.vle_iff_le (ValuativeRel.valuation F₁)]
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · have heb : e b ≠ 0 := mt e.map_eq_zero_iff.mp hb
    have hvb : 0 < ValuativeRel.valuation F₁ b :=
      zero_lt_iff.mpr ((ValuativeRel.valuation F₁).ne_zero_iff.mpr hb)
    have hveb : 0 < ValuativeRel.valuation F₂ (e b) :=
      zero_lt_iff.mpr ((ValuativeRel.valuation F₂).ne_zero_iff.mpr heb)
    have h1 : ValuativeRel.valuation F₁ a ≤ ValuativeRel.valuation F₁ b ↔ a / b ∈ 𝒪[F₁] := by
      rw [Valuation.mem_integer_iff, map_div₀, div_le_one₀ hvb]
    have h2 : ValuativeRel.valuation F₂ (e a) ≤ ValuativeRel.valuation F₂ (e b) ↔
        e (a / b) ∈ 𝒪[F₂] := by
      rw [map_div₀, Valuation.mem_integer_iff, map_div₀, div_le_one₀ hveb]
    rw [h1, h2]
    exact he (a / b)

/-- **Intended-domain non-vacuity witness**: instantiation of the global polynomial construction
over `K = ℚ` for the wildly ramified dyadic extension `ℚ₂(√2) / ℚ₂` (`d = 2`, `e = 2`, `f = 1`,
`C = 4`, `Pmax = 2`), producing for every `ρ ≥ 12` a monic irreducible polynomial `g ∈ (𝓞 ℚ)[X]`
of degree `2 * r` (`ρ ≤ 2 * r ≤ 4 * ρ`), prime `p₀ = 3`, small coefficients, and `2 * r` distinct
roots in `ℚ₂(√2)`, alongside the `ℚ₂(√2) / ℚ₂` Galois-representative constant `c ≤ 12`. -/
theorem dyadicSqrtTwo_global_construction_witness
    (ρ : ℝ) (hρ : 12 ≤ ρ) :
    ∃ (r k p₀ c_rep : ℕ) (v₀ : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) (g : (𝓞 ℚ)[X])
      (A : Finset TauCeti.DyadicSqrtTwo),
      0 < r ∧ 0 < k ∧
      r = 2 ^ k ∧
      ρ ≤ ((2 * r : ℕ) : ℝ) ∧ ((2 * r : ℕ) : ℝ) ≤ 4 * ρ ∧
      p₀ = 3 ∧
      v₀.asIdeal.LiesOver (Ideal.span {(3 : ℤ)}) ∧
      g.Monic ∧ g.natDegree = 2 * r ∧
      Irreducible (g.map (algebraMap (𝓞 ℚ) ℚ)) ∧
      c_rep ≤ 12 ∧
      A.card = 2 * r ∧
      (∀ α ∈ A, (g.map ((algebraMap ℚ_[2] TauCeti.DyadicSqrtTwo).comp
        (algebraMap (𝓞 ℚ) ℚ_[2]))).IsRoot α) ∧
      (g.map ((algebraMap ℚ_[2] TauCeti.DyadicSqrtTwo).comp
        (algebraMap (𝓞 ℚ) ℚ_[2]))).Splits ∧
      (∀ j < 2 * r, ∀ σ : ℚ →+* ℂ,
        ‖σ (g.coeff j : ℚ)‖ ≤
          deltaK ℚ * (3 * (2 : ℝ) ^ (∑ l ∈ Finset.range k, 2 ^ l + k + 128)) ^ (1 : ℝ)) := by
  classical
  obtain ⟨c_rep, _, hc_rep_bd⟩ := dyadicSqrtTwo_galois_representatives
  have hc_rep_nat : c_rep ≤ 12 := by exact_mod_cast hc_rep_bd
  let q₂ : Nat.Primes := ⟨2, Nat.prime_two⟩
  let v₂ : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) :=
    (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm q₂
  have hv₂_norm : Ideal.absNorm v₂.asIdeal = 2 := by
    rw [Rat.HeightOneSpectrum.absNorm_asIdeal]
    exact congrArg Subtype.val
      ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply q₂)
  have hv₂_over : v₂.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) := by
    have : v₂.asIdeal.LiesOver v₂.asIdeal := ⟨rfl⟩
    have h := Rat.HeightOneSpectrum.liesOver_span_absNorm v₂ v₂.asIdeal
    rwa [hv₂_norm] at h
  have hv₂_prime : primeUnder v₂ = 2 := primeUnder_eq_of_liesOver v₂ hv₂_over
  let _ := IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ (S := ℚ) v₂
  let e₂ : v₂.adicCompletion ℚ ≃+* ℚ_[2] :=
    (Padic.adicCompletionEquiv (𝓞 ℚ) q₂).symm.toRingEquiv
  let _ : Algebra (v₂.adicCompletion ℚ) TauCeti.DyadicSqrtTwo :=
    ((algebraMap ℚ_[2] TauCeti.DyadicSqrtTwo).comp e₂.toRingHom).toAlgebra
  have he₂_int : ∀ x : v₂.adicCompletion ℚ, e₂ x ∈ 𝒪[ℚ_[2]] ↔ x ∈ 𝒪[v₂.adicCompletion ℚ] := by
    intro x
    rw [v₂.integer_eq_adicCompletionIntegers, Padic.integerRing_eq_subring,
      ValuationSubring.mem_toSubring, PadicInt.mem_subring_iff]
    have hsymm : Padic.adicCompletionEquiv (𝓞 ℚ) q₂ (e₂ x) = x :=
      (Padic.adicCompletionEquiv (𝓞 ℚ) q₂).apply_symm_apply x
    constructor
    · intro hx
      have hcoe := PadicInt.coe_adicCompletionIntegersEquiv_apply (𝓞 ℚ) q₂ ⟨e₂ x, hx⟩
      have hmem := (PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) q₂ ⟨e₂ x, hx⟩).2
      rw [hcoe] at hmem
      exact hsymm ▸ hmem
    · intro hx
      have hcoe := PadicInt.coe_adicCompletionIntegersEquiv_symm_apply (𝓞 ℚ) q₂ ⟨x, hx⟩
      have hmem := ((PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) q₂).symm ⟨x, hx⟩).2
      rwa [hcoe] at hmem
  have _ : ValuativeExtension (v₂.adicCompletion ℚ) TauCeti.DyadicSqrtTwo := by
    refine ⟨fun {a b} ↦ ?_⟩
    change algebraMap ℚ_[2] TauCeti.DyadicSqrtTwo (e₂ a) ≤ᵥ
      algebraMap ℚ_[2] TauCeti.DyadicSqrtTwo (e₂ b) ↔ a ≤ᵥ b
    rw [ValuativeExtension.vle_iff_vle, vle_iff_vle_of_ringEquiv e₂ he₂_int]
  have hfin_eq : Module.finrank (v₂.adicCompletion ℚ) TauCeti.DyadicSqrtTwo = 2 := by
    rw [Algebra.finrank_eq_of_equiv_equiv e₂ (RingEquiv.refl TauCeti.DyadicSqrtTwo) rfl,
      TauCeti.DyadicSqrtTwo.finrank_eq_two]
  have _ : Algebra.IsQuadraticExtension (v₂.adicCompletion ℚ) TauCeti.DyadicSqrtTwo := ⟨hfin_eq⟩
  have _ : Module.Finite (v₂.adicCompletion ℚ) TauCeti.DyadicSqrtTwo := inferInstance
  have _ : IsGalois (v₂.adicCompletion ℚ) TauCeti.DyadicSqrtTwo :=
    Algebra.IsQuadraticExtension.isGalois (v₂.adicCompletion ℚ) TauCeti.DyadicSqrtTwo
  have hcard : Nat.card
      (AlgEquiv (v₂.adicCompletion ℚ) TauCeti.DyadicSqrtTwo TauCeti.DyadicSqrtTwo) = 2 := by
    rw [IsGalois.card_aut_eq_finrank, hfin_eq]
  have hf_eq : TauCeti.inertiaDegree (v₂.adicCompletion ℚ) TauCeti.DyadicSqrtTwo = 1 := by
    have hres := TauCeti.natCard_residueField (v₂.adicCompletion ℚ) TauCeti.DyadicSqrtTwo
    rw [TauCeti.DyadicSqrtTwo.natCard_residueField,
      v₂.natCard_residueField_adicCompletion_eq_absNorm, hv₂_norm] at hres
    exact (Nat.pow_right_injective (by norm_num : 2 ≤ 2) (by simpa using hres)).symm
  have he_eq : TauCeti.ramificationIndex (v₂.adicCompletion ℚ) TauCeti.DyadicSqrtTwo = 2 := by
    have hmul :=
      TauCeti.ramificationIndex_mul_inertiaDegree (v₂.adicCompletion ℚ) TauCeti.DyadicSqrtTwo
    rw [hf_eq, mul_one, hfin_eq] at hmul
    exact hmul
  have hρ' : (3 * 4 ^ 1 : ℝ) ≤ ρ := by linarith
  obtain ⟨r, kfn, p₀, v₀, g, hr_pos, hk_pos, hr_le, hqfk_le, hρdr, hdr1, _,
      hp₀, hPmax_lt, hp₀_le, hv₀_over, hv₀_prime, hg_mon, hg_deg, hg_irr, hsplit, hg_bound⟩ :=
    construct_global_polynomial_local_splitting (K := ℚ) (n := 1) Nat.one_pos
      (fun _ ↦ v₂) (fun _ _ _ ↦ Subsingleton.elim _ _)
      (fun _ ↦ TauCeti.DyadicSqrtTwo) 2 (by norm_num) (fun _ ↦ dvd_of_eq hcard)
      4 2 (by norm_num) (by simp) (by norm_num)
      (fun _ ↦ by rw [he_eq, hf_eq]; norm_num)
      (fun _ ↦ by rw [hv₂_norm, hf_eq]; norm_num)
      (fun _ ↦ by rw [hv₂_prime]) ρ hρ' (1 / 2) (by norm_num) (by norm_num)
  set k := kfn 0
  have hr_eq : r = 2 ^ k := by
    have h1 : r ≤ 2 ^ (1 * k) := by
      simpa [hv₂_norm, hf_eq] using hr_le 0
    have h2 : ((2 ^ (1 * k) : ℕ) : ℝ) ≤ (1 + (0 : ℝ)) * (r : ℝ) := by
      simpa [hv₂_norm, hf_eq] using hqfk_le 0
    have h2' : 2 ^ (1 * k) ≤ r := by exact_mod_cast (by linarith : ((2 ^ (1 * k) : ℕ) : ℝ) ≤ r)
    rw [one_mul] at h1 h2'
    omega
  have hp₀_eq : p₀ = 3 := by
    rcases eq_or_ne p₀ 4 with rfl | hne
    · exact absurd hp₀ (by decide)
    · omega
  have hv₀_over' : v₀.asIdeal.LiesOver (Ideal.span {(3 : ℤ)}) := by
    simpa [hp₀_eq] using hv₀_over
  obtain ⟨A, hA_card, hA_root, hA_split⟩ := hsplit 0
  have hcomp_eq : ((algebraMap (v₂.adicCompletion ℚ) TauCeti.DyadicSqrtTwo).comp
      (algebraMap (𝓞 ℚ) (v₂.adicCompletion ℚ))) =
      ((algebraMap ℚ_[2] TauCeti.DyadicSqrtTwo).comp (algebraMap (𝓞 ℚ) ℚ_[2])) := by
    ext x
    change algebraMap ℚ_[2] TauCeti.DyadicSqrtTwo (e₂ (algebraMap (𝓞 ℚ) (v₂.adicCompletion ℚ) x)) =
      algebraMap ℚ_[2] TauCeti.DyadicSqrtTwo (algebraMap (𝓞 ℚ) ℚ_[2] x)
    congr 1
    have hx : algebraMap (𝓞 ℚ) (v₂.adicCompletion ℚ) x =
        Padic.adicCompletionEquiv (𝓞 ℚ) q₂ (algebraMap (𝓞 ℚ) ℚ_[2] x) := by
      have hcomm := (Padic.adicCompletionEquiv (𝓞 ℚ) q₂).commutes (x : ℚ)
      rw [NumberField.RingOfIntegers.coe_eq_algebraMap,
        ← IsScalarTower.algebraMap_apply (𝓞 ℚ) ℚ ℚ_[2],
        ← IsScalarTower.algebraMap_apply (𝓞 ℚ) ℚ (v₂.adicCompletion ℚ)] at hcomm
      exact hcomm.symm
    rw [hx]
    exact (Padic.adicCompletionEquiv (𝓞 ℚ) q₂).symm_apply_apply _
  refine ⟨r, k, p₀, c_rep, v₀, g, A, hr_pos, hk_pos 0, hr_eq, hρdr,
    hdr1 rfl, hp₀_eq, hv₀_over', hg_mon, hg_deg, hg_irr, hc_rep_nat, hA_card,
    fun α hα ↦ hcomp_eq ▸ hA_root α hα, hcomp_eq ▸ hA_split, fun j hj σ ↦ ?_⟩
  have hbd := hg_bound j hj σ
  have hv₀_norm : Ideal.absNorm v₀.asIdeal = 3 := by
    rw [absNorm_eq_primeUnder_pow_inertiaDeg, hv₀_prime, hp₀_eq]
    have hinert_pos : 0 < v₀.asIdeal.inertiaDeg ℤ :=
      Ideal.inertiaDeg_pos (R := ℤ) (S := 𝓞 ℚ) (q := v₀.asIdeal)
    have hinert_le : v₀.asIdeal.inertiaDeg ℤ ≤ 1 := by
      simpa using inertiaDeg_int_le_finrank v₀
    have hinert_eq : v₀.asIdeal.inertiaDeg ℤ = 1 := by omega
    rw [hinert_eq, pow_one]
  simpa [hv₀_norm, hv₂_norm, he_eq, hf_eq] using hbd

end GlobalSplitting

end Papers.arxiv_2101_08631
