module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Christandl, Omar Fawzi, Hoang Ta,
   Jeroen Zuiddam, "Larger Corner-Free Sets from Combinatorial Degenerations", arXiv:2111.08262,
   https://arxiv.org/abs/2111.08262, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2022.48. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2111_08262.CornerNOF
public import Papers.arxiv_2111_08262.ExplicitBounds

import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Introductory Bounds over `\mathbb{F}_2^n` and `\mathbb{F}_3^n`

This module formalizes Theorems 3 and 4 from the introduction of Christandl, Fawzi, Ta, and
Zuiddam (`arXiv:2111.08262v1`), together with the intermediate corner-coloring and NOF
communication complexity bounds stated in Section 2.3 (L1278–1279 and L1325). All proofs use
only the standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_08262.rpow_thirtyNine_le_cornerFreeNumber_zmod2`,
  `Papers.arxiv_2111_08262.rpow_thirtyNine_le_cornerFreeNumber_zmod2_of_pos`,
  `Papers.arxiv_2111_08262.cornerColoringNumber_zmod2_le`,
  `Papers.arxiv_2111_08262.evalNOFComplexity_zmod2_le`,
  `Papers.arxiv_2111_08262.thm1_f2_intro`: Theorem 3 (`\label{th:F2-intro}`) and the
  `1.18` / `0.24` numerical bounds over `\mathbb{F}_2^n`.
* `Papers.arxiv_2111_08262.seven_pow_le_cornerFreeNumber_zmod3`,
  `Papers.arxiv_2111_08262.cornerColoringNumber_zmod3_le`,
  `Papers.arxiv_2111_08262.evalNOFComplexity_zmod3_le`,
  `Papers.arxiv_2111_08262.thm2_f3_intro`: Theorem 4 (`\label{th:F3-intro}`) and the
  `9 / 7` / `0.37` numerical bounds over `\mathbb{F}_3^n`.

## Source correspondence

* `larger-corner-free-sets-itcs-arxiv.tex`, Theorem 3 (`\label{th:F2-intro}`, L419–426) and
  L1325: `thm1_f2_intro`.
* `larger-corner-free-sets-itcs-arxiv.tex`, Theorem 4 (`\label{th:F3-intro}`, L428–435) and
  L1278–1279: `thm2_f3_intro`.
-/

public section

namespace Papers.arxiv_2111_08262

/-! ### Internal asymptotic and numerical helpers -/

private lemma indepNum_cornerHypergraph_strongPow_le_add (G : Type*) [AddCommGroup G]
    [Finite G] (a b : ℕ) :
    ((cornerHypergraph G).strongPow a).indepNum ≤
      ((cornerHypergraph G).strongPow (a + b)).indepNum := by
  cases nonempty_fintype G
  have hb : 1 ≤ ((cornerHypergraph G).strongPow b).indepNum := by
    rw [← cornerFreeNumber_pi_eq_indepNum_strongPow]
    exact (one_le_cornerFreeNumber_and_le_card_sq (Fin b → G)).1
  calc
    ((cornerHypergraph G).strongPow a).indepNum
      = ((cornerHypergraph G).strongPow a).indepNum * 1 := (Nat.mul_one _).symm
    _ ≤ ((cornerHypergraph G).strongPow a).indepNum *
          ((cornerHypergraph G).strongPow b).indepNum := Nat.mul_le_mul_left _ hb
    _ ≤ ((cornerHypergraph G).strongPow (a + b)).indepNum :=
        DirectedHypergraph.indepNum_strongPow_mul_le (k := 3) (by decide)
          (cornerHypergraph G) a b

private lemma cornerColoringNumber_le_of_cornerFreeNumber_lower
    (G : Type*) [AddCommGroup G] [Fintype G] (hG : 2 ≤ Fintype.card G)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C) {d : ℕ}
    (hlb : ∀ n : ℕ, 1 ≤ n →
      c ^ n / (C * (n : ℝ) ^ d) ≤ (cornerFreeNumber (Fin n → G) : ℝ)) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ n : ℕ, 1 ≤ n →
      (cornerColoringNumber (Fin n → G) : ℝ) ≤
        C' * (n : ℝ) ^ (d + 1) * ((Fintype.card G : ℝ) ^ 2 / c) ^ n := by
  let M : ℝ := Fintype.card G
  have hM1 : 1 < M := by
    dsimp only [M]
    exact_mod_cast (by omega : 1 < Fintype.card G)
  have hlogM_pos : 0 < Real.log M := Real.log_pos hM1
  let C' : ℝ := 6 * C * Real.log M
  refine ⟨C', by positivity, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hden_pos : 0 < c ^ n / (C * (n : ℝ) ^ d) := by positivity
  have hup := prop12_upper G hn hG
  have hdiv := div_le_div_of_nonneg_left
    (a := 6 * ((n : ℝ) * M ^ (2 * n) * Real.log M))
    (by positivity) hden_pos (hlb n hn)
  refine hup.trans (hdiv.trans_eq ?_)
  rw [div_div_eq_mul_div, div_pow, pow_succ', pow_mul]
  have hc0 : c ^ n ≠ 0 := pow_ne_zero n hc.ne'
  dsimp only [C', M]
  field_simp

private lemma evalNOFComplexity_le_of_cornerColoringNumber_upper
    (G : Type*) [AddCommGroup G] [Finite G]
    {α C' : ℝ} (hα : 0 < α) (hC' : 0 < C') {d : ℕ}
    (hub : ∀ n : ℕ, 1 ≤ n →
      (cornerColoringNumber (Fin n → G) : ℝ) ≤ C' * (n : ℝ) ^ (d + 1) * α ^ n) :
    ∃ C'' : ℝ, ∀ n : ℕ, 2 ≤ n →
      (evalNOFComplexity 3 (Fin n → G) : ℝ) ≤
        Real.logb 2 α * (n : ℝ) + C'' * Real.log (n : ℝ) := by
  cases nonempty_fintype G
  let K : ℝ := Real.logb 2 C' + 3
  let C'' : ℝ := (((d + 1 : ℕ) : ℝ) + max K 0) / Real.log 2
  refine ⟨C'', fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hcc_pos : (0 : ℝ) < (cornerColoringNumber (Fin n → G) : ℝ) := by
    exact_mod_cast (one_le_cornerColoringNumber_and_le_card_sq (Fin n → G)).1
  have hnof := (evalNOFComplexity_le_two_add_clog (Fin n → G)).2
  have hlog_cc :=
    Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hcc_pos (hub n hn1)
  rw [Real.logb_mul (mul_ne_zero hC'.ne' (pow_ne_zero _ hn_pos.ne'))
      (pow_ne_zero _ hα.ne'),
    Real.logb_mul hC'.ne' (pow_ne_zero _ hn_pos.ne'),
    Real.logb_pow, Real.logb_pow] at hlog_cc
  have hlogb_ge : 1 ≤ Real.logb 2 (n : ℝ) :=
    (Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)).symm.trans_le
      (Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn))
  have hK : K ≤ max K 0 * Real.logb 2 (n : ℝ) :=
    (le_max_left K 0).trans (le_mul_of_one_le_right (le_max_right K 0) hlogb_ge)
  have hC'' : C'' * Real.log (n : ℝ) =
      (((d + 1 : ℕ) : ℝ) + max K 0) * Real.logb 2 (n : ℝ) := by
    have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    dsimp only [C'']
    rw [Real.logb]
    field_simp
  linarith

private lemma four_div_rpow_thirtyNine_le :
    (4 : ℝ) / (39 : ℝ) ^ (1 / 3 : ℝ) ≤ (1.18 : ℝ) := by
  have h39_3 : ((39 : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = 39 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hpow : ((4 : ℝ) / (39 : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) ≤ (1.18 : ℝ) ^ (3 : ℕ) := by
    rw [div_pow, h39_3]
    norm_num
  exact le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by norm_num) hpow

private lemma logb_four_div_rpow_thirtyNine_le :
    Real.logb 2 ((4 : ℝ) / (39 : ℝ) ^ (1 / 3 : ℝ)) ≤ (0.24 : ℝ) := by
  have hnat : (2 : ℕ) ^ 132 ≤ 39 ^ 25 := by norm_num
  have hreal : (2 : ℝ) ^ (132 : ℕ) ≤ (39 : ℝ) ^ (25 : ℕ) := by exact_mod_cast hnat
  have h39_75 : ((39 : ℝ) ^ (1 / 3 : ℝ)) ^ (75 : ℕ) = (39 : ℝ) ^ (25 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h2_75 : ((2 : ℝ) ^ (0.24 : ℝ)) ^ (75 : ℕ) = (2 : ℝ) ^ (18 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h4_eq : (4 : ℝ) ^ (75 : ℕ) = (2 : ℝ) ^ (18 : ℕ) * (2 : ℝ) ^ (132 : ℕ) := by
    norm_num
  have hpow : ((4 : ℝ) / (39 : ℝ) ^ (1 / 3 : ℝ)) ^ (75 : ℕ) ≤
      ((2 : ℝ) ^ (0.24 : ℝ)) ^ (75 : ℕ) := by
    rw [div_pow, h39_75, h2_75, div_le_iff₀ (by positivity), h4_eq]
    exact mul_le_mul_of_nonneg_left hreal (by positivity)
  have hle : (4 : ℝ) / (39 : ℝ) ^ (1 / 3 : ℝ) ≤ (2 : ℝ) ^ (0.24 : ℝ) :=
    le_of_pow_le_pow_left₀ (by decide : 75 ≠ 0) (by positivity) hpow
  exact (Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).mpr hle

private lemma logb_nine_div_seven_le : Real.logb 2 ((9 : ℝ) / 7) ≤ (0.37 : ℝ) := by
  have hnat : (9 : ℕ) ^ 11 ≤ 2 ^ 4 * 7 ^ 11 := by norm_num
  have hreal : (9 : ℝ) ^ (11 : ℕ) ≤ (2 : ℝ) ^ (4 : ℕ) * (7 : ℝ) ^ (11 : ℕ) := by
    exact_mod_cast hnat
  have h2_11 : ((2 : ℝ) ^ ((4 : ℝ) / 11)) ^ (11 : ℕ) = (2 : ℝ) ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hpow : ((9 : ℝ) / 7) ^ (11 : ℕ) ≤ ((2 : ℝ) ^ ((4 : ℝ) / 11)) ^ (11 : ℕ) := by
    rw [div_pow, h2_11, div_le_iff₀ (by positivity)]
    exact hreal
  have hle : (9 : ℝ) / 7 ≤ (2 : ℝ) ^ ((4 : ℝ) / 11) :=
    le_of_pow_le_pow_left₀ (by decide : 11 ≠ 0) (by positivity) hpow
  have hlog : Real.logb 2 ((9 : ℝ) / 7) ≤ (4 : ℝ) / 11 :=
    (Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)).mpr hle
  linarith

/-! ### Introductory bounds over `\mathbb{F}_2^n` -/

/-- Lower bound on the corner-free number of `\mathbb{F}_2^n` for `n ≥ 1`, up to a
quadratic polynomial factor. -/
theorem rpow_thirtyNine_le_cornerFreeNumber_zmod2_of_pos :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (39 : ℝ) ^ ((n : ℝ) / 3) / (C * (n : ℝ) ^ 2) ≤
        (cornerFreeNumber (Fin n → ZMod 2) : ℝ) := by
  have hloop : ∀ s ∈ f2n3Subset,
      (fun _ : Fin 3 ↦ s) ∉ (f2CornerHypergraphFin4.strongPow 3).edges := fun s _ ↦
    DirectedHypergraph.isLoopless_iff.mp (isLoopless_f2CornerHypergraphFin4.strongPow 3) s
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_pos_indepNum_strongPow_ge_div_rpow (by decide)
    (f2CornerHypergraphFin4.strongPow 3) hloop isCombDegeneration_f2n3Subset
  rw [card_f2n3Subset] at hC₀
  let C : ℝ := max (39 * C₀) 39
  refine ⟨C, by positivity, fun n hn ↦ ?_⟩
  let q : ℕ := n / 3
  let r : ℕ := n % 3
  have hqr : 3 * q + r = n := by omega
  have hr3 : r < 3 := Nat.mod_lt _ (by decide)
  by_cases hq0 : q = 0
  · have hn2 : n ≤ 2 := by omega
    have hdiv_le : (n : ℝ) / 3 ≤ 1 := by
      have : (n : ℝ) ≤ 2 := by exact_mod_cast hn2
      linarith
    have hnum_le : (39 : ℝ) ^ ((n : ℝ) / 3) ≤ 39 := by
      calc
        (39 : ℝ) ^ ((n : ℝ) / 3) ≤ (39 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hdiv_le
        _ = 39 := Real.rpow_one 39
    have hn_sq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    have hC_ge : 39 ≤ C := le_max_right _ _
    have hden_ge : (39 : ℝ) ≤ C * (n : ℝ) ^ 2 := by nlinarith
    have hle1 : (39 : ℝ) ^ ((n : ℝ) / 3) / (C * (n : ℝ) ^ 2) ≤ 1 :=
      (div_le_one (by positivity)).mpr (hnum_le.trans hden_ge)
    have hcf1 : (1 : ℝ) ≤ (cornerFreeNumber (Fin n → ZMod 2) : ℝ) := by
      exact_mod_cast (one_le_cornerFreeNumber_and_le_card_sq (Fin n → ZMod 2)).1
    exact hle1.trans hcf1
  · have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq0
    have hind_le : ((f2CornerHypergraphFin4.strongPow 3).strongPow q).indepNum ≤
        cornerFreeNumber (Fin n → ZMod 2) := by
      rw [(f2CornerHypergraphFin4.strongPowMulIso (by decide) 3 q).indepNum_eq,
        Nat.mul_comm q 3, ← (cornerHypergraphZModTwoIso.strongPow (3 * q)).indepNum_eq,
        cornerFreeNumber_pi_eq_indepNum_strongPow, ← hqr]
      exact indepNum_cornerHypergraph_strongPow_le_add (ZMod 2) (3 * q) r
    have hdiv_eq : (n : ℝ) / 3 = (q : ℝ) + (r : ℝ) / 3 := by
      have hqr_r : (n : ℝ) = 3 * (q : ℝ) + (r : ℝ) := by exact_mod_cast hqr.symm
      linarith
    have hr_le : (r : ℝ) / 3 ≤ 1 := by
      have hr2 : (r : ℝ) ≤ 2 := by exact_mod_cast (by omega : r ≤ 2)
      linarith
    have hrpow_le : (39 : ℝ) ^ ((n : ℝ) / 3) ≤ 39 * (39 : ℝ) ^ q := by
      rw [hdiv_eq, Real.rpow_add (by norm_num), Real.rpow_natCast]
      have hr39 : (39 : ℝ) ^ ((r : ℝ) / 3) ≤ 39 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hr_le).trans_eq (Real.rpow_one 39)
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 39) q]
    have hqn : (q : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (by omega : q ≤ n)
    have hq_sq : (q : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
      have hq_nonneg : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      nlinarith
    have hC_ge : 39 * C₀ ≤ C := le_max_left _ _
    have hden_ge : 39 * (C₀ * (q : ℝ) ^ 2) ≤ C * (n : ℝ) ^ 2 := by
      have h1 : 39 * (C₀ * (q : ℝ) ^ 2) ≤ (39 * C₀) * (n : ℝ) ^ 2 := by nlinarith
      have h2 : (39 * C₀) * (n : ℝ) ^ 2 ≤ C * (n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hC_ge (sq_nonneg _)
      exact h1.trans h2
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
    have hstep1 : (39 : ℝ) ^ ((n : ℝ) / 3) / (C * (n : ℝ) ^ 2) ≤
        (39 * (39 : ℝ) ^ q) / (39 * (C₀ * (q : ℝ) ^ 2)) :=
      div_le_div₀ (by positivity) hrpow_le (by positivity) hden_ge
    have hstep2 : (39 * (39 : ℝ) ^ q) / (39 * (C₀ * (q : ℝ) ^ 2)) =
        (39 : ℝ) ^ q / (C₀ * (q : ℝ) ^ 2) := by
      field_simp
    exact (hstep1.trans_eq hstep2).trans
      ((hC₀ q hq1).trans (by exact_mod_cast hind_le))

/-- Lower bound on the corner-free number of `\mathbb{F}_2^n` for all `n : ℕ`, up to a
quadratic polynomial factor. -/
theorem rpow_thirtyNine_le_cornerFreeNumber_zmod2 :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (39 : ℝ) ^ ((n : ℝ) / 3) / (C * ((n : ℝ) + 1) ^ 2) ≤
        (cornerFreeNumber (Fin n → ZMod 2) : ℝ) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := rpow_thirtyNine_le_cornerFreeNumber_zmod2_of_pos
  let C : ℝ := max C₀ 1
  refine ⟨C, by positivity, fun n ↦ ?_⟩
  by_cases hn0 : n = 0
  · subst hn0
    have hC1 : 1 ≤ C := le_max_right _ _
    have hcf1 : (1 : ℝ) ≤ (cornerFreeNumber (Fin 0 → ZMod 2) : ℝ) := by
      exact_mod_cast (one_le_cornerFreeNumber_and_le_card_sq (Fin 0 → ZMod 2)).1
    simp only [Nat.cast_zero, zero_div, Real.rpow_zero, zero_add, one_pow, mul_one]
    exact ((div_le_one (by positivity)).mpr hC1).trans hcf1
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hsq : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
    have hC0 : C₀ ≤ C := le_max_left _ _
    have hden : C₀ * (n : ℝ) ^ 2 ≤ C * ((n : ℝ) + 1) ^ 2 := by
      calc
        C₀ * (n : ℝ) ^ 2 ≤ C * (n : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hC0 (sq_nonneg _)
        _ ≤ C * ((n : ℝ) + 1) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hden).trans (hC₀ n hn1)

/-- Polynomial-times-exponential upper bound on the corner-coloring number of
`\mathbb{F}_2^n`. -/
theorem cornerColoringNumber_zmod2_le :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (cornerColoringNumber (Fin n → ZMod 2) : ℝ) ≤
        C * (n : ℝ) ^ 3 * (4 / (39 : ℝ) ^ (1 / 3 : ℝ)) ^ n ∧
      (cornerColoringNumber (Fin n → ZMod 2) : ℝ) ≤ C * (n : ℝ) ^ 3 * (1.18 : ℝ) ^ n := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := rpow_thirtyNine_le_cornerFreeNumber_zmod2_of_pos
  have hlb : ∀ n : ℕ, 1 ≤ n →
      ((39 : ℝ) ^ (1 / 3 : ℝ)) ^ n / (C₀ * (n : ℝ) ^ 2) ≤
        (cornerFreeNumber (Fin n → ZMod 2) : ℝ) := fun n hn ↦ by
    have hpow : ((39 : ℝ) ^ (1 / 3 : ℝ)) ^ n = (39 : ℝ) ^ ((n : ℝ) / 3) := by
      rw [← Real.rpow_natCast ((39 : ℝ) ^ (1 / 3 : ℝ)) n, ← Real.rpow_mul (by norm_num)]
      congr 1
      ring
    exact hpow ▸ hC₀ n hn
  obtain ⟨C, hC_pos, hC⟩ := cornerColoringNumber_le_of_cornerFreeNumber_lower
    (ZMod 2) (by decide) (by positivity) hC₀_pos hlb
  have hbase : (Fintype.card (ZMod 2) : ℝ) ^ 2 / (39 : ℝ) ^ (1 / 3 : ℝ) =
      4 / (39 : ℝ) ^ (1 / 3 : ℝ) := by
    rw [ZMod.card]
    norm_num
  rw [hbase] at hC
  refine ⟨C, hC_pos, fun n hn ↦ ⟨hC n hn, (hC n hn).trans ?_⟩⟩
  have hpow_le : (4 / (39 : ℝ) ^ (1 / 3 : ℝ)) ^ n ≤ (1.18 : ℝ) ^ n :=
    pow_le_pow_left₀ (by positivity) four_div_rpow_thirtyNine_le n
  exact mul_le_mul_of_nonneg_left hpow_le (by positivity)

/-- Linear-plus-logarithmic upper bound on the `3`-player NOF communication complexity of
`\mathrm{Eval}_{\mathbb{F}_2^n}`. -/
theorem evalNOFComplexity_zmod2_le :
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
      (evalNOFComplexity 3 (Fin n → ZMod 2) : ℝ) ≤
        Real.logb 2 (4 / (39 : ℝ) ^ (1 / 3 : ℝ)) * (n : ℝ) + C * Real.log (n : ℝ) ∧
      (evalNOFComplexity 3 (Fin n → ZMod 2) : ℝ) ≤ (0.24 : ℝ) * (n : ℝ) + C * Real.log (n : ℝ) := by
  obtain ⟨C', hC'_pos, hC'⟩ := cornerColoringNumber_zmod2_le
  obtain ⟨C, hC⟩ := evalNOFComplexity_le_of_cornerColoringNumber_upper
    (ZMod 2) (by positivity) hC'_pos (d := 2) (fun n hn ↦ (hC' n hn).1)
  refine ⟨C, fun n hn ↦ ⟨hC n hn, (hC n hn).trans ?_⟩⟩
  exact add_le_add
    (mul_le_mul_of_nonneg_right logb_four_div_rpow_thirtyNine_le (Nat.cast_nonneg n)) le_rfl

/-- Combined introductory bounds for the corner and `Eval` problems over `\mathbb{F}_2^n`. -/
theorem thm1_f2_intro :
    (∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
      (evalNOFComplexity 3 (Fin n → ZMod 2) : ℝ) ≤
        Real.logb 2 (4 / (39 : ℝ) ^ (1 / 3 : ℝ)) * (n : ℝ) + C * Real.log (n : ℝ) ∧
      (evalNOFComplexity 3 (Fin n → ZMod 2) : ℝ) ≤ (0.24 : ℝ) * (n : ℝ) + C * Real.log (n : ℝ)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (39 : ℝ) ^ ((n : ℝ) / 3) / (C * ((n : ℝ) + 1) ^ 2) ≤
        (cornerFreeNumber (Fin n → ZMod 2) : ℝ)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (cornerColoringNumber (Fin n → ZMod 2) : ℝ) ≤
        C * (n : ℝ) ^ 3 * (4 / (39 : ℝ) ^ (1 / 3 : ℝ)) ^ n ∧
      (cornerColoringNumber (Fin n → ZMod 2) : ℝ) ≤ C * (n : ℝ) ^ 3 * (1.18 : ℝ) ^ n) ∧
    (39 : ℝ) ^ (1 / 3 : ℝ) ≤ (cornerHypergraph (ZMod 2)).shannonCapacity :=
  ⟨evalNOFComplexity_zmod2_le, rpow_thirtyNine_le_cornerFreeNumber_zmod2,
    cornerColoringNumber_zmod2_le, rpow_thirtyNine_le_shannonCapacity_cornerHypergraph_zmod2⟩

/-! ### Introductory bounds over `\mathbb{F}_3^n` -/

/-- Lower bound on the corner-free number of `\mathbb{F}_3^n` for all `n : ℕ`, up to a
quadratic polynomial factor. -/
theorem seven_pow_le_cornerFreeNumber_zmod3 :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (7 : ℝ) ^ n / (C * ((n : ℝ) + 1) ^ 2) ≤ (cornerFreeNumber (Fin n → ZMod 3) : ℝ) := by
  have hloop : ∀ s ∈ f3Subset,
      (fun _ : Fin 3 ↦ s) ∉ (cornerHypergraph (ZMod 3)).edges := fun s _ ↦
    DirectedHypergraph.isLoopless_iff.mp (isLoopless_cornerHypergraph (ZMod 3)) s
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_pos_indepNum_strongPow_ge_div_rpow (by decide)
    (cornerHypergraph (ZMod 3)) hloop isCombDegeneration_f3Subset
  rw [card_f3Subset] at hC₀
  let C : ℝ := max C₀ 1
  refine ⟨C, by positivity, fun n ↦ ?_⟩
  by_cases hn0 : n = 0
  · subst hn0
    have hC1 : 1 ≤ C := le_max_right _ _
    have hcf1 : (1 : ℝ) ≤ (cornerFreeNumber (Fin 0 → ZMod 3) : ℝ) := by
      exact_mod_cast (one_le_cornerFreeNumber_and_le_card_sq (Fin 0 → ZMod 3)).1
    simp only [pow_zero, Nat.cast_zero, zero_add, one_pow, mul_one]
    exact ((div_le_one (by positivity)).mpr hC1).trans hcf1
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hsq : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
    have hC0 : C₀ ≤ C := le_max_left _ _
    have hden : C₀ * (n : ℝ) ^ 2 ≤ C * ((n : ℝ) + 1) ^ 2 := by
      calc
        C₀ * (n : ℝ) ^ 2 ≤ C * (n : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hC0 (sq_nonneg _)
        _ ≤ C * ((n : ℝ) + 1) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
    have h7 := hC₀ n hn1
    rw [← cornerFreeNumber_pi_eq_indepNum_strongPow] at h7
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hden).trans h7

/-- Polynomial-times-exponential upper bound on the corner-coloring number of
`\mathbb{F}_3^n`. -/
theorem cornerColoringNumber_zmod3_le :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (cornerColoringNumber (Fin n → ZMod 3) : ℝ) ≤ C * (n : ℝ) ^ 3 * (9 / 7 : ℝ) ^ n := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := seven_pow_le_cornerFreeNumber_zmod3
  have hlb : ∀ n : ℕ, 1 ≤ n →
      (7 : ℝ) ^ n / ((4 * C₀) * (n : ℝ) ^ 2) ≤ (cornerFreeNumber (Fin n → ZMod 3) : ℝ) :=
    fun n hn ↦ by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hsq : ((n : ℝ) + 1) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by nlinarith
      have hden : C₀ * ((n : ℝ) + 1) ^ 2 ≤ (4 * C₀) * (n : ℝ) ^ 2 := by nlinarith
      exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hden).trans (hC₀ n)
  obtain ⟨C, hC_pos, hC⟩ := cornerColoringNumber_le_of_cornerFreeNumber_lower
    (ZMod 3) (by decide) (by norm_num) (by positivity) hlb
  have hbase : (Fintype.card (ZMod 3) : ℝ) ^ 2 / 7 = (9 / 7 : ℝ) := by
    rw [ZMod.card]
    norm_num
  rw [hbase] at hC
  exact ⟨C, hC_pos, hC⟩

/-- Linear-plus-logarithmic upper bound on the `3`-player NOF communication complexity of
`\mathrm{Eval}_{\mathbb{F}_3^n}`. -/
theorem evalNOFComplexity_zmod3_le :
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
      (evalNOFComplexity 3 (Fin n → ZMod 3) : ℝ) ≤
        Real.logb 2 (9 / 7 : ℝ) * (n : ℝ) + C * Real.log (n : ℝ) ∧
      (evalNOFComplexity 3 (Fin n → ZMod 3) : ℝ) ≤ (0.37 : ℝ) * (n : ℝ) + C * Real.log (n : ℝ) := by
  obtain ⟨C', hC'_pos, hC'⟩ := cornerColoringNumber_zmod3_le
  obtain ⟨C, hC⟩ := evalNOFComplexity_le_of_cornerColoringNumber_upper
    (ZMod 3) (by norm_num) hC'_pos (d := 2) hC'
  refine ⟨C, fun n hn ↦ ⟨hC n hn, (hC n hn).trans ?_⟩⟩
  exact add_le_add
    (mul_le_mul_of_nonneg_right logb_nine_div_seven_le (Nat.cast_nonneg n)) le_rfl

/-- Combined introductory bounds for the corner and `Eval` problems over `\mathbb{F}_3^n`. -/
theorem thm2_f3_intro :
    (∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
      (evalNOFComplexity 3 (Fin n → ZMod 3) : ℝ) ≤
        Real.logb 2 (9 / 7 : ℝ) * (n : ℝ) + C * Real.log (n : ℝ) ∧
      (evalNOFComplexity 3 (Fin n → ZMod 3) : ℝ) ≤ (0.37 : ℝ) * (n : ℝ) + C * Real.log (n : ℝ)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (7 : ℝ) ^ n / (C * ((n : ℝ) + 1) ^ 2) ≤ (cornerFreeNumber (Fin n → ZMod 3) : ℝ)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (cornerColoringNumber (Fin n → ZMod 3) : ℝ) ≤ C * (n : ℝ) ^ 3 * (9 / 7 : ℝ) ^ n) ∧
    (7 : ℝ) ≤ (cornerHypergraph (ZMod 3)).shannonCapacity :=
  ⟨evalNOFComplexity_zmod3_le, seven_pow_le_cornerFreeNumber_zmod3,
    cornerColoringNumber_zmod3_le, seven_le_shannonCapacity_cornerHypergraph_zmod3⟩

end Papers.arxiv_2111_08262
