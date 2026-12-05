module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karoliina Lehtinen, Paweł Parys, Sven
   Schewe, Dominik Wojtczak, "A Recursive Approach to Solving Parity Games in Quasipolynomial
   Time", arXiv:2104.09717, https://arxiv.org/abs/2104.09717, DOI:
   https://doi.org/10.46298/lmcs-18(1:8)2022. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2104_09717.Liverpool
public import Papers.arxiv_2104_09717.Warsaw

import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Foundations.Data.Nat.Choose.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quasipolynomial Time/Space Theorems (Theorems 1 & 2), Regimes, and Witnesses

Formalization of the analytic complexity bounds of Lehtinen, Parys, Schewe, and Wojtczak
(`arXiv:2104.09717`), Sections 3.3 and 4.3 (`main.tex:395-434, 588-619`), together with
compiling witnesses for the two Formalization Notes:

* Analytic helpers reusing `CslibFrontier.Foundations.Data.Nat.Choose.Real`
  (`Nat.choose_le_exp_mul_div_pow`), `CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb`,
  and `Mathlib.Analysis.Complex.ExponentialBounds` (`Real.log_two_gt_d9`):
  `logb_two_exp_one_lt`, `rpow_one_add_div_mono`, `liverpool_choose_bound`, `warsaw_choose_bound`.
* **Theorem 1** (`main.tex:416-422`): `theorem_liverpool` and `theorem_liverpool_compressed`,
  plus all four parameter-regime corollaries (`main.tex:424-434`): `liverpool_small_d`,
  `liverpool_fpt`, `liverpool_poly_of_log_d`, `liverpool_large_d`.
* **Theorem 2** (`main.tex:605-612`): `theorem_warsaw`, `theorem_warsaw_d_le_n`, and
  `theorem_warsaw_compressed`.
* **Formalization Notes witnesses**:
  - `compressedDepthGame`: infinite compressed-priority family (`d = n`, `m = n`) where both
    `depthLiverpool` and `depthWarsaw` are at least `n - 1` (`depth_compressed_family_witness`,
    `not_isBigO_log_depthLiverpool`, `not_isBigO_log_depthWarsaw`), clarifying `main.tex:412`
    while `spaceLiverpool_le` and `spaceWarsaw_le` recover `O(m + n) ⊆ O(m + n log n)` via
    differential undo-stack storage.
  - `rpow_logb_one_add_div_le_exp`: for fixed `d` and `K ≥ 0`,
    `n ^ (K * log₂(1 + d / log₂ n)) ≤ exp(K * d)`, clarifying why the asymptotic
    shorthand `n^{O(log(1 + d / log n))}` in `main.tex:420` requires either `1 +` inside the
    exponent (as in `main.tex:119`) or `d = Ω(log n)`.
-/

public section

namespace Papers.arxiv_2104_09717

namespace Complexity

/-! ### Analytic Core Bounds -/

/-- The estimate `log₂ e < 1.45` (`main.tex:410, 603`). -/
theorem logb_two_exp_one_lt : Real.logb 2 (Real.exp 1) < (1.45 : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  rw [Real.logb, Real.log_exp, div_lt_iff₀ hlog2_pos]
  linarith [Real.log_two_gt_d9]

/-- Monotonicity of `x ↦ (1 + d / x) ^ x` on `(0, ∞)` for `d ≥ 0` (`main.tex:402, 595`). -/
theorem rpow_one_add_div_mono {x y d : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hd : 0 ≤ d) :
    (1 + d / x) ^ x ≤ (1 + d / y) ^ y := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have hu : 0 ≤ d / x := div_nonneg hd hx.le
  have ht_pos : 0 < x / y := div_pos hx hy
  have ht_le : x / y ≤ 1 := (div_le_one hy).mpr hxy
  have hconc := strictConcaveOn_log_Ioi.concaveOn.2
    (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 1))
    (Set.mem_Ioi.mpr (by linarith : (0 : ℝ) < 1 + d / x))
    (show (0 : ℝ) ≤ 1 - x / y by linarith)
    (show (0 : ℝ) ≤ x / y by linarith)
    (by ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at hconc
  have hcomb : (1 - x / y) * 1 + (x / y) * (1 + d / x) = 1 + d / y := by
    field_simp
    ring
  rw [hcomb] at hconc
  have hmul : x * Real.log (1 + d / x) ≤ y * Real.log (1 + d / y) := by
    have h1 := mul_le_mul_of_nonneg_left hconc hy.le
    have h2 : y * (x / y * Real.log (1 + d / x)) = x * Real.log (1 + d / x) := by
      field_simp
    linarith
  have hpos_x : 0 < 1 + d / x := by linarith
  have hpos_y : 0 < 1 + d / y := by positivity
  rw [Real.rpow_def_of_pos hpos_x, Real.rpow_def_of_pos hpos_y, mul_comm (Real.log _),
    mul_comm (Real.log _)]
  exact Real.exp_le_exp.mpr hmul

/-- Cast comparison `(Nat.log 2 n : ℝ) ≤ Real.logb 2 n` for `1 ≤ n`. -/
theorem natLog_le_realLogb {n : ℕ} (hn : 1 ≤ n) :
    (Nat.log 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
  have hpow : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hpow
  rwa [Real.logb_two_pow] at hlog

/-- For `n ≥ 2`, `1 ≤ Real.logb 2 n`. -/
theorem one_le_logb_two {n : ℕ} (hn : 2 ≤ n) : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
  have h1 : (2 : ℝ) ^ (1 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h1
  simpa [Real.logb_two_pow] using hlog

private lemma two_rpow_logb_mul {n : ℕ} (hn : 1 ≤ n) (A : ℝ) :
    (2 : ℝ) ^ (Real.logb 2 (n : ℝ) * A) = (n : ℝ) ^ A := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_logb (by norm_num) (by norm_num) hn_pos]

private lemma choose_two_log_bound (d n : ℕ) (hn : 2 ≤ n) :
    let ℓ := 2 * Nat.log 2 n
    ((d + ℓ).choose ℓ : ℝ) ≤
      (Real.exp 1) ^ (2 * Real.logb 2 (n : ℝ)) *
        (1 + (d : ℝ) / (2 * Real.logb 2 (n : ℝ))) ^ (2 * Real.logb 2 (n : ℝ)) := by
  intro ℓ
  have hlog_ge1 : 1 ≤ Nat.log 2 n :=
    Nat.le_log_of_pow_le (by omega) (show 2 ^ 1 ≤ n by omega)
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by
    have : 1 ≤ ℓ := by omega
    exact_mod_cast this
  have hℓ_le : (ℓ : ℝ) ≤ 2 * Real.logb 2 (n : ℝ) := by
    have h1 : (Nat.log 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) := natLog_le_realLogb (by omega)
    have hcast : (ℓ : ℝ) = 2 * (Nat.log 2 n : ℝ) := by
      simp only [ℓ, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  have hch := Nat.choose_le_exp_mul_div_pow (d + ℓ) ℓ
  have hfrac : Real.exp 1 * ((d + ℓ : ℕ) : ℝ) / (ℓ : ℝ) =
      Real.exp 1 * (1 + (d : ℝ) / (ℓ : ℝ)) := by
    push_cast
    field_simp
    ring
  rw [hfrac, mul_pow, ← Real.rpow_natCast (Real.exp 1),
    ← Real.rpow_natCast (1 + (d : ℝ) / (ℓ : ℝ))] at hch
  have hexp_mono : (Real.exp 1) ^ (ℓ : ℝ) ≤ (Real.exp 1) ^ (2 * Real.logb 2 (n : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (Real.one_le_exp (by norm_num)) hℓ_le
  have hdiv_mono : (1 + (d : ℝ) / (ℓ : ℝ)) ^ (ℓ : ℝ) ≤
      (1 + (d : ℝ) / (2 * Real.logb 2 (n : ℝ))) ^ (2 * Real.logb 2 (n : ℝ)) :=
    rpow_one_add_div_mono hℓ_pos hℓ_le (Nat.cast_nonneg d)
  exact hch.trans (mul_le_mul hexp_mono hdiv_mono (by positivity) (by positivity))

/-- Sharp analytic call bound for Algorithm 1 (`main.tex:405-406`):
`2^(ℓ + 1) * choose(d + ℓ, ℓ) ≤ 2 * n^(2 * (1 + log₂ e + log₂(1 + d / (2 log₂ n))))`
for `ℓ = 2 * ⌊log₂ n⌋`, `n ≥ 2`. -/
theorem liverpool_choose_bound_sharp (d n : ℕ) (hn : 2 ≤ n) :
    let ℓ := 2 * Nat.log 2 n
    ((2 ^ (ℓ + 1) * (d + ℓ).choose ℓ : ℕ) : ℝ) ≤
      2 * (n : ℝ) ^ (2 * (1 + Real.logb 2 (Real.exp 1) +
        Real.logb 2 (1 + (d : ℝ) / (2 * Real.logb 2 (n : ℝ))))) := by
  intro ℓ
  have hlogn_ge1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := one_le_logb_two hn
  have hlogn_pos : (0 : ℝ) < Real.logb 2 (n : ℝ) := by linarith
  have hℓ_le : (ℓ : ℝ) ≤ 2 * Real.logb 2 (n : ℝ) := by
    have h1 := natLog_le_realLogb (n := n) (by omega)
    have hcast : (ℓ : ℝ) = 2 * (Nat.log 2 n : ℝ) := by
      simp only [ℓ, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  have hpow2 : ((2 ^ (ℓ + 1) : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ (2 * Real.logb 2 (n : ℝ)) := by
    have h1 : ((2 ^ (ℓ + 1) : ℕ) : ℝ) = 2 * (2 : ℝ) ^ (ℓ : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ', Real.rpow_natCast]
    rw [h1]
    gcongr
    norm_num
  have hch := choose_two_log_bound d n hn
  have hprod : ((2 ^ (ℓ + 1) * (d + ℓ).choose ℓ : ℕ) : ℝ) ≤
      2 * ((2 : ℝ) ^ (2 * Real.logb 2 (n : ℝ)) *
        (Real.exp 1) ^ (2 * Real.logb 2 (n : ℝ)) *
        (1 + (d : ℝ) / (2 * Real.logb 2 (n : ℝ))) ^ (2 * Real.logb 2 (n : ℝ))) := by
    rw [Nat.cast_mul]
    have h1 := mul_le_mul hpow2 hch (by positivity) (by positivity)
    linarith
  have hpos_base : (0 : ℝ) < 1 + (d : ℝ) / (2 * Real.logb 2 (n : ℝ)) := by positivity
  have heq_rhs :
      (2 : ℝ) ^ (2 * Real.logb 2 (n : ℝ)) *
        (Real.exp 1) ^ (2 * Real.logb 2 (n : ℝ)) *
        (1 + (d : ℝ) / (2 * Real.logb 2 (n : ℝ))) ^ (2 * Real.logb 2 (n : ℝ)) =
      (n : ℝ) ^ (2 * (1 + Real.logb 2 (Real.exp 1) +
        Real.logb 2 (1 + (d : ℝ) / (2 * Real.logb 2 (n : ℝ))))) := by
    have he1 : (Real.exp 1) ^ (2 * Real.logb 2 (n : ℝ)) =
        (2 : ℝ) ^ (Real.logb 2 (Real.exp 1) * (2 * Real.logb 2 (n : ℝ))) := by
      rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) (Real.exp_pos 1)]
    have he2 : (1 + (d : ℝ) / (2 * Real.logb 2 (n : ℝ))) ^ (2 * Real.logb 2 (n : ℝ)) =
        (2 : ℝ) ^ (Real.logb 2 (1 + (d : ℝ) / (2 * Real.logb 2 (n : ℝ))) *
          (2 * Real.logb 2 (n : ℝ))) := by
      rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) hpos_base]
    rw [he1, he2, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
    rw [← two_rpow_logb_mul (by omega)]
    congr 1
    ring
  linarith

/-- Analytic call bound for Algorithm 1 with `log₂ e < 1.45` (`main.tex:410, 420`):
`2^(ℓ + 1) * choose(d + ℓ, ℓ) ≤ 2 * n^(4.9 + 2 * log₂(1 + d / (2 log₂ n)))`. -/
theorem liverpool_choose_bound (d n : ℕ) (hn : 2 ≤ n) :
    let ℓ := 2 * Nat.log 2 n
    ((2 ^ (ℓ + 1) * (d + ℓ).choose ℓ : ℕ) : ℝ) ≤
      2 * (n : ℝ) ^ ((4.9 : ℝ) +
        2 * Real.logb 2 (1 + (d : ℝ) / (2 * Real.logb 2 (n : ℝ)))) := by
  intro ℓ
  have hsharp := liverpool_choose_bound_sharp d n hn
  have hlog_e := logb_two_exp_one_lt
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hexp :
      2 * (1 + Real.logb 2 (Real.exp 1) +
        Real.logb 2 (1 + (d : ℝ) / (2 * Real.logb 2 (n : ℝ)))) ≤
      (4.9 : ℝ) + 2 * Real.logb 2 (1 + (d : ℝ) / (2 * Real.logb 2 (n : ℝ))) := by
    linarith
  exact hsharp.trans (by gcongr)

/-- Sharp analytic call bound for Algorithm 2 (`main.tex:598-599`):
`2 * n^ℓ * choose(d + ℓ, ℓ) ≤ 2 * n^(2 * (log₂ n + log₂ e + log₂(1 + d / (2 log₂ n))))`
for `ℓ = 2 * ⌊log₂ n⌋`, `n ≥ 2`. -/
theorem warsaw_choose_bound_sharp (d n : ℕ) (hn : 2 ≤ n) :
    let ℓ := 2 * Nat.log 2 n
    ((2 * n ^ ℓ * (d + ℓ).choose ℓ : ℕ) : ℝ) ≤
      2 * (n : ℝ) ^ (2 * (Real.logb 2 (n : ℝ) + Real.logb 2 (Real.exp 1) +
        Real.logb 2 (1 + (d : ℝ) / (2 * Real.logb 2 (n : ℝ))))) := by
  intro ℓ
  have hlogn_ge1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := one_le_logb_two hn
  have hlogn_pos : (0 : ℝ) < Real.logb 2 (n : ℝ) := by linarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hℓ_le : (ℓ : ℝ) ≤ 2 * Real.logb 2 (n : ℝ) := by
    have h1 := natLog_le_realLogb (n := n) (by omega)
    have hcast : (ℓ : ℝ) = 2 * (Nat.log 2 n : ℝ) := by
      simp only [ℓ, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  have hpown : ((2 * n ^ ℓ : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ (2 * Real.logb 2 (n : ℝ)) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, ← Real.rpow_natCast]
    gcongr
  have hch := choose_two_log_bound d n hn
  have hprod : ((2 * n ^ ℓ * (d + ℓ).choose ℓ : ℕ) : ℝ) ≤
      2 * ((n : ℝ) ^ (2 * Real.logb 2 (n : ℝ)) *
        (Real.exp 1) ^ (2 * Real.logb 2 (n : ℝ)) *
        (1 + (d : ℝ) / (2 * Real.logb 2 (n : ℝ))) ^ (2 * Real.logb 2 (n : ℝ))) := by
    rw [Nat.cast_mul]
    have h1 := mul_le_mul hpown hch (by positivity) (by positivity)
    linarith
  have hpos_base : (0 : ℝ) < 1 + (d : ℝ) / (2 * Real.logb 2 (n : ℝ)) := by positivity
  have heq_rhs :
      (n : ℝ) ^ (2 * Real.logb 2 (n : ℝ)) *
        (Real.exp 1) ^ (2 * Real.logb 2 (n : ℝ)) *
        (1 + (d : ℝ) / (2 * Real.logb 2 (n : ℝ))) ^ (2 * Real.logb 2 (n : ℝ)) =
      (n : ℝ) ^ (2 * (Real.logb 2 (n : ℝ) + Real.logb 2 (Real.exp 1) +
        Real.logb 2 (1 + (d : ℝ) / (2 * Real.logb 2 (n : ℝ))))) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have he0 : (n : ℝ) ^ (2 * Real.logb 2 (n : ℝ)) =
        (2 : ℝ) ^ (Real.logb 2 (n : ℝ) * (2 * Real.logb 2 (n : ℝ))) := by
      rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) hn_pos]
    have he1 : (Real.exp 1) ^ (2 * Real.logb 2 (n : ℝ)) =
        (2 : ℝ) ^ (Real.logb 2 (Real.exp 1) * (2 * Real.logb 2 (n : ℝ))) := by
      rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) (Real.exp_pos 1)]
    have he2 : (1 + (d : ℝ) / (2 * Real.logb 2 (n : ℝ))) ^ (2 * Real.logb 2 (n : ℝ)) =
        (2 : ℝ) ^ (Real.logb 2 (1 + (d : ℝ) / (2 * Real.logb 2 (n : ℝ))) *
          (2 * Real.logb 2 (n : ℝ))) := by
      rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) hpos_base]
    rw [he0, he1, he2, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
    rw [← two_rpow_logb_mul (by omega)]
    congr 1
    ring
  linarith

/-- Analytic call bound for Algorithm 2 with `log₂ e < 1.45` (`main.tex:603, 609`):
`2 * n^ℓ * choose(d + ℓ, ℓ) ≤ 2 * n^(2.9 + 2 * log₂ n + 2 * log₂(1 + d / (2 log₂ n)))`. -/
theorem warsaw_choose_bound (d n : ℕ) (hn : 2 ≤ n) :
    let ℓ := 2 * Nat.log 2 n
    ((2 * n ^ ℓ * (d + ℓ).choose ℓ : ℕ) : ℝ) ≤
      2 * (n : ℝ) ^ ((2.9 : ℝ) + 2 * Real.logb 2 (n : ℝ) +
        2 * Real.logb 2 (1 + (d : ℝ) / (2 * Real.logb 2 (n : ℝ)))) := by
  intro ℓ
  have hsharp := warsaw_choose_bound_sharp d n hn
  have hlog_e := logb_two_exp_one_lt
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hexp :
      2 * (Real.logb 2 (n : ℝ) + Real.logb 2 (Real.exp 1) +
        Real.logb 2 (1 + (d : ℝ) / (2 * Real.logb 2 (n : ℝ)))) ≤
      (2.9 : ℝ) + 2 * Real.logb 2 (n : ℝ) +
        2 * Real.logb 2 (1 + (d : ℝ) / (2 * Real.logb 2 (n : ℝ))) := by
    linarith
  exact hsharp.trans (by gcongr)

/-! ### Theorem 1 (Algorithm 1 / Liverpool Variant) and Four Parameter Regimes -/

section MainTheorems

private lemma isSubgame_univ {V : Type*} [Fintype V] (game : ParityGame V) :
    game.IsSubgame Finset.univ := by
  rw [game.isSubgame_iff]
  intro v _
  obtain ⟨u, huv⟩ := game.total v
  exact ⟨u, Finset.mem_univ u, huv⟩

private lemma two_le_card_of_nonempty {V : Type*} [Fintype V] [Nonempty V] (game : ParityGame V) :
    2 ≤ Fintype.card V := by
  have h := game.two_le_card_of_isSubgame_nonempty (isSubgame_univ game) Finset.univ_nonempty
  simpa using h

private lemma twenty_mul_edgeCount_le_rpow {V : Type*} [Fintype V] [Nonempty V]
    (game : ParityGame V) [DecidableRel game.graph.Adj] :
    (20 : ℝ) * (game.edgeCount : ℝ) ≤ (Fintype.card V : ℝ) ^ (7 : ℝ) := by
  have hn : 2 ≤ Fintype.card V := two_le_card_of_nonempty game
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast (show 0 < Fintype.card V by omega)
  have h20 : (20 : ℝ) ≤ (Fintype.card V : ℝ) ^ (5 : ℕ) := by
    have h1 : 20 ≤ 2 ^ 5 := by norm_num
    have h2 : 2 ^ 5 ≤ Fintype.card V ^ 5 := Nat.pow_le_pow_left hn 5
    exact_mod_cast h1.trans h2
  have hm : (game.edgeCount : ℝ) ≤ (Fintype.card V : ℝ) ^ (2 : ℕ) := by
    exact_mod_cast game.edgeCount_le_card_sq
  have hmul : (20 : ℝ) * (game.edgeCount : ℝ) ≤ (Fintype.card V : ℝ) ^ (7 : ℕ) := by
    calc
      (20 : ℝ) * (game.edgeCount : ℝ)
        ≤ (Fintype.card V : ℝ) ^ (5 : ℕ) * (Fintype.card V : ℝ) ^ (2 : ℕ) :=
          mul_le_mul h20 hm (by positivity) (by positivity)
      _ = (Fintype.card V : ℝ) ^ (7 : ℕ) := by ring
  simpa [Real.rpow_natCast] using hmul

variable {V : Type*} [Fintype V] [DecidableEq V]
  (game : ParityGame V) [DecidableRel game.graph.Adj]

private lemma timeLiverpool_le_ten_mul_choose [Nonempty V] {p : Player} {d : ℕ}
    (hd_par : p.hasParity d) (hd_max : ∀ v : V, game.priority v ≤ d) :
    let n := Fintype.card V
    (game.timeLiverpool p Finset.univ d n n : ℝ) ≤
      10 * (game.edgeCount : ℝ) * ((2 ^ (2 * Nat.log 2 n + 1) *
        (d + 2 * Nat.log 2 n).choose (2 * Nat.log 2 n) : ℕ) : ℝ) := by
  intro n
  have hG : game.IsSubgame Finset.univ := isSubgame_univ game
  have hn : 2 ≤ n := two_le_card_of_nonempty game
  have hm : 2 ≤ game.edgeCount := hn.trans game.card_le_edgeCount
  have hhd : ∀ v ∈ (Finset.univ : Finset V), game.priority v ≤ d := fun v _ ↦ hd_max v
  have ht_nat := game.timeLiverpool_le (p := p) (G := Finset.univ) (d := d)
    (pSelf := n) (pOpp := n) hG hd_par hhd
  have hc_nat := game.callsLiverpool_le_choose (p := p) (G := Finset.univ) (d := d)
    (pSelf := n) (pOpp := n) (by omega) (by omega)
  dsimp only at hc_nat
  have hℓ_eq : Nat.log 2 n + Nat.log 2 n = 2 * Nat.log 2 n := by omega
  rw [hℓ_eq] at hc_nat
  have ht_mul : game.timeLiverpool p Finset.univ d n n ≤
      10 * game.edgeCount *
        (2 ^ (2 * Nat.log 2 n + 1) * (d + 2 * Nat.log 2 n).choose (2 * Nat.log 2 n)) :=
    ht_nat.trans (Nat.mul_le_mul (by omega) (hc_nat.trans (Nat.sub_le _ _)))
  exact_mod_cast ht_mul

/-- **Theorem 1** (`main.tex:416-422`): Algorithm 1 (`solveLiverpool`) computes exact winning
regions in any nonempty parity game (`n = |V| ≥ 2`, `m = edgeCount`, maximal priority `≤ d`
with `p.hasParity d`), using:
1. Exact winning-region output for both `p` and `p.opponent`;
2. Running time `≤ 20 * m * n^(4.9 + 2 * log₂(1 + d / (2 log₂ n)))`, and universally
   `≤ n^(12 * (1 + log₂(1 + d / log₂ n)))`;
3. Differential-stack peak space `≤ m + 2 * n + d + 2 * ⌊log₂ n⌋` (hence `O(m + n) ⊆ O(m + n log n)`
   whenever `d = O(n)`). -/
theorem theorem_liverpool [Nonempty V] {p : Player} {d : ℕ}
    (hd_par : p.hasParity d) (hd_max : ∀ v : V, game.priority v ≤ d) :
    let n := Fintype.card V
    let m := game.edgeCount
    (game.solveLiverpool p Finset.univ d n n = game.winningRegion p Finset.univ ∧
      Finset.univ \ game.solveLiverpool p Finset.univ d n n =
        game.winningRegion p.opponent Finset.univ) ∧
    (game.timeLiverpool p Finset.univ d n n : ℝ) ≤
      20 * (m : ℝ) * (n : ℝ) ^ ((4.9 : ℝ) +
        2 * Real.logb 2 (1 + (d : ℝ) / (2 * Real.logb 2 (n : ℝ)))) ∧
    (game.timeLiverpool p Finset.univ d n n : ℝ) ≤
      (n : ℝ) ^ ((12 : ℝ) * (1 + Real.logb 2 (1 + (d : ℝ) / Real.logb 2 (n : ℝ)))) ∧
    game.spaceLiverpool p Finset.univ d n n ≤ m + 2 * n + d + 2 * Nat.log 2 n := by
  intro n m
  have hG : game.IsSubgame Finset.univ := isSubgame_univ game
  have hn : 2 ≤ n := two_le_card_of_nonempty game
  have hhd : ∀ v ∈ (Finset.univ : Finset V), game.priority v ≤ d := fun v _ ↦ hd_max v
  have hcor := game.solveLiverpool_eq_winningRegion hG hd_par hhd
  rw [Finset.card_univ] at hcor
  -- Time bound (explicit `m`-form)
  have ht_real : (game.timeLiverpool p Finset.univ d n n : ℝ) ≤
      20 * (m : ℝ) * (n : ℝ) ^ ((4.9 : ℝ) +
        2 * Real.logb 2 (1 + (d : ℝ) / (2 * Real.logb 2 (n : ℝ)))) := by
    have h1 := timeLiverpool_le_ten_mul_choose game hd_par hd_max
    have h2 := liverpool_choose_bound d n hn
    have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 10 * (m : ℝ) by positivity)
    linarith
  -- Universal quasipolynomial bound `n ^ (12 * (1 + log₂(1 + d / log₂ n)))`
  have ht_univ : (game.timeLiverpool p Finset.univ d n n : ℝ) ≤
      (n : ℝ) ^ ((12 : ℝ) * (1 + Real.logb 2 (1 + (d : ℝ) / Real.logb 2 (n : ℝ)))) := by
    have hlogn_ge1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := one_le_logb_two hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hdiv_le : (d : ℝ) / (2 * Real.logb 2 (n : ℝ)) ≤ (d : ℝ) / Real.logb 2 (n : ℝ) := by
      apply div_le_div_of_nonneg_left (Nat.cast_nonneg d) (by linarith) (by linarith)
    have hlog_le : Real.logb 2 (1 + (d : ℝ) / (2 * Real.logb 2 (n : ℝ))) ≤
        Real.logb 2 (1 + (d : ℝ) / Real.logb 2 (n : ℝ)) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
    have hlog_nonneg : 0 ≤ Real.logb 2 (1 + (d : ℝ) / Real.logb 2 (n : ℝ)) := by
      have hdiv_nn : 0 ≤ (d : ℝ) / Real.logb 2 (n : ℝ) :=
        div_nonneg (Nat.cast_nonneg d) (by linarith)
      exact Real.logb_nonneg (by norm_num) (by linarith)
    have h20m : (20 : ℝ) * (m : ℝ) ≤ (n : ℝ) ^ (7 : ℝ) := twenty_mul_edgeCount_le_rpow game
    calc
      (game.timeLiverpool p Finset.univ d n n : ℝ)
        ≤ (20 * (m : ℝ)) * (n : ℝ) ^ ((4.9 : ℝ) +
            2 * Real.logb 2 (1 + (d : ℝ) / (2 * Real.logb 2 (n : ℝ)))) := ht_real
      _ ≤ (n : ℝ) ^ (7 : ℝ) * (n : ℝ) ^ ((4.9 : ℝ) +
            2 * Real.logb 2 (1 + (d : ℝ) / (2 * Real.logb 2 (n : ℝ)))) :=
          mul_le_mul_of_nonneg_right h20m (by positivity)
      _ = (n : ℝ) ^ ((7 : ℝ) + ((4.9 : ℝ) +
            2 * Real.logb 2 (1 + (d : ℝ) / (2 * Real.logb 2 (n : ℝ))))) :=
          (Real.rpow_add hn_pos _ _).symm
      _ ≤ (n : ℝ) ^ ((12 : ℝ) * (1 + Real.logb 2 (1 + (d : ℝ) / Real.logb 2 (n : ℝ)))) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  -- Space bound
  have hspace := game.spaceLiverpool_le (p := p) (G := Finset.univ) (d := d)
    (pSelf := n) (pOpp := n) (by omega) (by omega)
  refine ⟨hcor, ht_real, ht_univ, by omega⟩

/-- **Theorem 1** (`main.tex:420` RHS without `+ 1` under `d ≥ c * log₂ n`): when `d = Ω(log n)`
(with `c > 0`), the additive constant is absorbed into the `log₂(1 + d / log₂ n)` term. -/
theorem liverpool_without_add_one_of_large_d [Nonempty V] {p : Player} {d : ℕ} {c : ℝ}
    (hc : 0 < c) (hd_ge : c * Real.logb 2 (Fintype.card V : ℝ) ≤ (d : ℝ))
    (hd_par : p.hasParity d) (hd_max : ∀ v : V, game.priority v ≤ d) :
    let n := Fintype.card V
    (game.timeLiverpool p Finset.univ d n n : ℝ) ≤
      (n : ℝ) ^ (((12 : ℝ) / Real.logb 2 (1 + c) + 12) *
        Real.logb 2 (1 + (d : ℝ) / Real.logb 2 (n : ℝ))) := by
  intro n
  have hn : 2 ≤ n := two_le_card_of_nonempty game
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hlogn_pos : (0 : ℝ) < Real.logb 2 (n : ℝ) :=
    lt_of_lt_of_le (by norm_num) (one_le_logb_two hn)
  have hbase_ge : 1 + c ≤ 1 + (d : ℝ) / Real.logb 2 (n : ℝ) := by
    have : c ≤ (d : ℝ) / Real.logb 2 (n : ℝ) := (le_div_iff₀ hlogn_pos).mpr hd_ge
    linarith
  have hlogc_pos : 0 < Real.logb 2 (1 + c) := Real.logb_pos (by norm_num) (by linarith)
  have hlog_ge : Real.logb 2 (1 + c) ≤ Real.logb 2 (1 + (d : ℝ) / Real.logb 2 (n : ℝ)) :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith) hbase_ge
  have h12 : (12 : ℝ) ≤ ((12 : ℝ) / Real.logb 2 (1 + c)) *
      Real.logb 2 (1 + (d : ℝ) / Real.logb 2 (n : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hlog_ge
      (show (0 : ℝ) ≤ 12 / Real.logb 2 (1 + c) by positivity)
    have h2 : (12 : ℝ) / Real.logb 2 (1 + c) * Real.logb 2 (1 + c) = 12 := by field_simp
    linarith
  have ht := (theorem_liverpool game hd_par hd_max).2.2.1
  exact ht.trans (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))

/-- **Theorem 1, Regime 1** (`main.tex:426-427`, `d = o(log n)`): whenever
`log₂(1 + d / (2 log₂ n)) ≤ 1.45 - log₂ e`, Algorithm 1 runs in time `≤ 20 * m * n^4.9`. -/
theorem liverpool_small_d [Nonempty V] {p : Player} {d : ℕ}
    (hd_par : p.hasParity d) (hd_max : ∀ v : V, game.priority v ≤ d)
    (hsmall : Real.logb 2 (1 + (d : ℝ) / (2 * Real.logb 2 (Fintype.card V : ℝ))) ≤
      (1.45 : ℝ) - Real.logb 2 (Real.exp 1)) :
    let n := Fintype.card V
    (game.timeLiverpool p Finset.univ d n n : ℝ) ≤
      20 * (game.edgeCount : ℝ) * (n : ℝ) ^ (4.9 : ℝ) := by
  intro n
  have hn : 2 ≤ n := two_le_card_of_nonempty game
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have h1 := timeLiverpool_le_ten_mul_choose game hd_par hd_max
  have hsharp := liverpool_choose_bound_sharp d n hn
  have hexp : 2 * (1 + Real.logb 2 (Real.exp 1) +
      Real.logb 2 (1 + (d : ℝ) / (2 * Real.logb 2 (n : ℝ)))) ≤ (4.9 : ℝ) := by
    linarith
  have h2 : ((2 ^ (2 * Nat.log 2 n + 1) *
      (d + 2 * Nat.log 2 n).choose (2 * Nat.log 2 n) : ℕ) : ℝ) ≤
      2 * (n : ℝ) ^ (4.9 : ℝ) :=
    hsharp.trans (by gcongr)
  have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 10 * (game.edgeCount : ℝ) by positivity)
  linarith

/-- **Theorem 1, Regime 2** (`main.tex:428`, FPT in `d`): for all `n ≥ 2` and all `d : ℕ`,
Algorithm 1 runs in fixed-parameter tractable time `≤ 20 * exp(d) * m * n^4.9`. -/
theorem liverpool_fpt [Nonempty V] {p : Player} {d : ℕ}
    (hd_par : p.hasParity d) (hd_max : ∀ v : V, game.priority v ≤ d) :
    let n := Fintype.card V
    (game.timeLiverpool p Finset.univ d n n : ℝ) ≤
      20 * Real.exp (d : ℝ) * (game.edgeCount : ℝ) * (n : ℝ) ^ (4.9 : ℝ) := by
  intro n
  have hn : 2 ≤ n := two_le_card_of_nonempty game
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlogn_pos : (0 : ℝ) < Real.logb 2 (n : ℝ) :=
    lt_of_lt_of_le (by norm_num) (one_le_logb_two hn)
  have ht := (theorem_liverpool game hd_par hd_max).2.1
  have hsplit : (n : ℝ) ^ ((4.9 : ℝ) +
      2 * Real.logb 2 (1 + (d : ℝ) / (2 * Real.logb 2 (n : ℝ)))) =
      (n : ℝ) ^ (4.9 : ℝ) *
        (n : ℝ) ^ (2 * Real.logb 2 (1 + (d : ℝ) / (2 * Real.logb 2 (n : ℝ)))) :=
    Real.rpow_add hn_pos _ _
  have hexp_bound : (n : ℝ) ^ (2 * Real.logb 2 (1 + (d : ℝ) / (2 * Real.logb 2 (n : ℝ)))) ≤
      Real.exp (d : ℝ) := by
    have hpos_arg : (0 : ℝ) < 1 + (d : ℝ) / (2 * Real.logb 2 (n : ℝ)) := by positivity
    have hrew : (n : ℝ) ^ (2 * Real.logb 2 (1 + (d : ℝ) / (2 * Real.logb 2 (n : ℝ)))) =
        (1 + (d : ℝ) / (2 * Real.logb 2 (n : ℝ))) ^ (2 * Real.logb 2 (n : ℝ)) := by
      rw [← two_rpow_logb_mul (by omega)]
      have hcomm : Real.logb 2 (n : ℝ) *
          (2 * Real.logb 2 (1 + (d : ℝ) / (2 * Real.logb 2 (n : ℝ)))) =
          Real.logb 2 (1 + (d : ℝ) / (2 * Real.logb 2 (n : ℝ))) *
            (2 * Real.logb 2 (n : ℝ)) := by ring
      rw [hcomm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) hpos_arg]
    rw [hrew]
    have h1 : 1 + (d : ℝ) / (2 * Real.logb 2 (n : ℝ)) ≤
        Real.exp ((d : ℝ) / (2 * Real.logb 2 (n : ℝ))) := by
      linarith [Real.add_one_le_exp ((d : ℝ) / (2 * Real.logb 2 (n : ℝ)))]
    calc
      (1 + (d : ℝ) / (2 * Real.logb 2 (n : ℝ))) ^ (2 * Real.logb 2 (n : ℝ))
        ≤ (Real.exp ((d : ℝ) / (2 * Real.logb 2 (n : ℝ)))) ^ (2 * Real.logb 2 (n : ℝ)) :=
          Real.rpow_le_rpow hpos_arg.le h1 (by positivity)
      _ = Real.exp ((d : ℝ) / (2 * Real.logb 2 (n : ℝ)) * (2 * Real.logb 2 (n : ℝ))) :=
          (Real.exp_mul _ _).symm
      _ = Real.exp (d : ℝ) := by
          congr 1
          field_simp
  rw [hsplit] at ht
  have hmul : 20 * (game.edgeCount : ℝ) *
      ((n : ℝ) ^ (4.9 : ℝ) *
        (n : ℝ) ^ (2 * Real.logb 2 (1 + (d : ℝ) / (2 * Real.logb 2 (n : ℝ))))) ≤
      20 * (game.edgeCount : ℝ) * ((n : ℝ) ^ (4.9 : ℝ) * Real.exp (d : ℝ)) := by
    gcongr
  linarith

/-- **Theorem 1, Regime 3** (`main.tex:429-430`, `d = O(log n)`): when `d ≤ C * log₂ n`,
Algorithm 1 runs in polynomial time `≤ 20 * m * n^(4.9 + 2 * log₂(1 + C / 2))`. -/
theorem liverpool_poly_of_log_d [Nonempty V] {p : Player} {d : ℕ} {C : ℝ}
    (hd_le : (d : ℝ) ≤ C * Real.logb 2 (Fintype.card V : ℝ))
    (hd_par : p.hasParity d) (hd_max : ∀ v : V, game.priority v ≤ d) :
    let n := Fintype.card V
    (game.timeLiverpool p Finset.univ d n n : ℝ) ≤
      20 * (game.edgeCount : ℝ) * (n : ℝ) ^ ((4.9 : ℝ) + 2 * Real.logb 2 (1 + C / 2)) := by
  intro n
  have hn : 2 ≤ n := two_le_card_of_nonempty game
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hlogn_pos : (0 : ℝ) < Real.logb 2 (n : ℝ) :=
    lt_of_lt_of_le (by norm_num) (one_le_logb_two hn)
  have hdiv : (d : ℝ) / (2 * Real.logb 2 (n : ℝ)) ≤ C / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hlog : Real.logb 2 (1 + (d : ℝ) / (2 * Real.logb 2 (n : ℝ))) ≤ Real.logb 2 (1 + C / 2) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
  have ht := (theorem_liverpool game hd_par hd_max).2.1
  exact ht.trans (by gcongr)

/-- **Theorem 1, Regime 4** (`main.tex:431-434`, `d = ω(log n)`): whenever `d > 0` and
`log₂(1 + 2 * log₂ n / d) ≤ 1.45 - log₂ e`, Algorithm 1 runs in time
`≤ 20 * m * n^(2.9 + 2 * log₂(d / log₂ n))`. -/
theorem liverpool_large_d [Nonempty V] {p : Player} {d : ℕ} (hd_pos : 0 < d)
    (hd_par : p.hasParity d) (hd_max : ∀ v : V, game.priority v ≤ d)
    (hlarge : Real.logb 2 (1 + 2 * Real.logb 2 (Fintype.card V : ℝ) / (d : ℝ)) ≤
      (1.45 : ℝ) - Real.logb 2 (Real.exp 1)) :
    let n := Fintype.card V
    (game.timeLiverpool p Finset.univ d n n : ℝ) ≤
      20 * (game.edgeCount : ℝ) *
        (n : ℝ) ^ ((2.9 : ℝ) + 2 * Real.logb 2 ((d : ℝ) / Real.logb 2 (n : ℝ))) := by
  intro n
  have hn : 2 ≤ n := two_le_card_of_nonempty game
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hlogn_pos : (0 : ℝ) < Real.logb 2 (n : ℝ) :=
    lt_of_lt_of_le (by norm_num) (one_le_logb_two hn)
  have hd_rpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have h1 := timeLiverpool_le_ten_mul_choose game hd_par hd_max
  have hsharp := liverpool_choose_bound_sharp d n hn
  have hfactor : 1 + (d : ℝ) / (2 * Real.logb 2 (n : ℝ)) =
      ((d : ℝ) / Real.logb 2 (n : ℝ) / 2) * (1 + 2 * Real.logb 2 (n : ℝ) / (d : ℝ)) := by
    field_simp
    ring
  have hlog_split :
      Real.logb 2 (1 + (d : ℝ) / (2 * Real.logb 2 (n : ℝ))) =
        Real.logb 2 ((d : ℝ) / Real.logb 2 (n : ℝ)) - 1 +
          Real.logb 2 (1 + 2 * Real.logb 2 (n : ℝ) / (d : ℝ)) := by
    rw [hfactor, Real.logb_mul (by positivity) (by positivity),
      Real.logb_div (by positivity) (by norm_num), Real.logb_self_eq_one (by norm_num)]
  have hexp : 2 * (1 + Real.logb 2 (Real.exp 1) +
      Real.logb 2 (1 + (d : ℝ) / (2 * Real.logb 2 (n : ℝ)))) ≤
      (2.9 : ℝ) + 2 * Real.logb 2 ((d : ℝ) / Real.logb 2 (n : ℝ)) := by
    linarith
  have h2 : ((2 ^ (2 * Nat.log 2 n + 1) *
      (d + 2 * Nat.log 2 n).choose (2 * Nat.log 2 n) : ℕ) : ℝ) ≤
      2 * (n : ℝ) ^ ((2.9 : ℝ) + 2 * Real.logb 2 ((d : ℝ) / Real.logb 2 (n : ℝ))) :=
    hsharp.trans (by gcongr)
  have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 10 * (game.edgeCount : ℝ) by positivity)
  linarith

/-! ### Theorem 2 (Algorithm 2 / Warsaw Variant) -/

/-- **Theorem 2** (`main.tex:605-612`): Algorithm 2 (`solveWarsaw`) computes exact winning
regions in any nonempty parity game (`n = |V| ≥ 2`, `m = edgeCount`, maximal priority `≤ d`
with `p.hasParity d`), using:
1. Exact winning-region output for both `p` and `p.opponent`;
2. Running time `≤ 20 * m * n^(2.9 + 2 * log₂ n + 2 * log₂(1 + d / (2 log₂ n)))`, and
   universally `≤ n^(12 * (log₂ n + log₂(1 + d / log₂ n)))`;
3. Differential-stack peak space `≤ m + 2 * n + d` (hence `O(m + n) ⊆ O(m + n log n)`
   whenever `d = O(n)`). -/
theorem theorem_warsaw [Nonempty V] {p : Player} {d : ℕ}
    (hd_par : p.hasParity d) (hd_max : ∀ v : V, game.priority v ≤ d) :
    let n := Fintype.card V
    let m := game.edgeCount
    (game.solveWarsaw p Finset.univ d n n = game.winningRegion p Finset.univ ∧
      Finset.univ \ game.solveWarsaw p Finset.univ d n n =
        game.winningRegion p.opponent Finset.univ) ∧
    (game.timeWarsaw p Finset.univ d n n : ℝ) ≤
      20 * (m : ℝ) * (n : ℝ) ^ ((2.9 : ℝ) + 2 * Real.logb 2 (n : ℝ) +
        2 * Real.logb 2 (1 + (d : ℝ) / (2 * Real.logb 2 (n : ℝ)))) ∧
    (game.timeWarsaw p Finset.univ d n n : ℝ) ≤
      (n : ℝ) ^ ((12 : ℝ) * (Real.logb 2 (n : ℝ) +
        Real.logb 2 (1 + (d : ℝ) / Real.logb 2 (n : ℝ)))) ∧
    game.spaceWarsaw p Finset.univ d n n ≤ m + 2 * n + d := by
  intro n m
  have hG : game.IsSubgame Finset.univ := isSubgame_univ game
  have hn : 2 ≤ n := two_le_card_of_nonempty game
  have hm : 2 ≤ m := hn.trans game.card_le_edgeCount
  have hhd : ∀ v ∈ (Finset.univ : Finset V), game.priority v ≤ d := fun v _ ↦ hd_max v
  have hcor := game.solveWarsaw_eq_winningRegion hG hd_par hhd
  rw [Finset.card_univ] at hcor
  have ht_nat := game.timeWarsaw_le (p := p) (G := Finset.univ) (d := d)
    (pSelf := n) (pOpp := n) hG
  have hc_nat := game.callsWarsaw_le_choose (p := p) (G := Finset.univ) (d := d)
    (pSelf := n) (pOpp := n) (n := n) hG (by simp [n]) (by omega) (by omega) (by omega)
  dsimp only at hc_nat
  have hℓ_eq : Nat.log 2 n + Nat.log 2 n = 2 * Nat.log 2 n := by omega
  rw [hℓ_eq] at hc_nat
  have ht_mul : game.timeWarsaw p Finset.univ d n n ≤
      10 * m * (2 * n ^ (2 * Nat.log 2 n) *
        (d + 2 * Nat.log 2 n).choose (2 * Nat.log 2 n)) :=
    ht_nat.trans (Nat.mul_le_mul (by omega) (hc_nat.trans (Nat.sub_le _ _)))
  have ht_real : (game.timeWarsaw p Finset.univ d n n : ℝ) ≤
      20 * (m : ℝ) * (n : ℝ) ^ ((2.9 : ℝ) + 2 * Real.logb 2 (n : ℝ) +
        2 * Real.logb 2 (1 + (d : ℝ) / (2 * Real.logb 2 (n : ℝ)))) := by
    have h1 : (game.timeWarsaw p Finset.univ d n n : ℝ) ≤
        10 * (m : ℝ) * ((2 * n ^ (2 * Nat.log 2 n) *
          (d + 2 * Nat.log 2 n).choose (2 * Nat.log 2 n) : ℕ) : ℝ) := by
      exact_mod_cast ht_mul
    have h2 := warsaw_choose_bound d n hn
    have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 10 * (m : ℝ) by positivity)
    linarith
  have ht_univ : (game.timeWarsaw p Finset.univ d n n : ℝ) ≤
      (n : ℝ) ^ ((12 : ℝ) * (Real.logb 2 (n : ℝ) +
        Real.logb 2 (1 + (d : ℝ) / Real.logb 2 (n : ℝ)))) := by
    have hlogn_ge1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := one_le_logb_two hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hdiv_le : (d : ℝ) / (2 * Real.logb 2 (n : ℝ)) ≤ (d : ℝ) / Real.logb 2 (n : ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg d) (by linarith) (by linarith)
    have hlog_le : Real.logb 2 (1 + (d : ℝ) / (2 * Real.logb 2 (n : ℝ))) ≤
        Real.logb 2 (1 + (d : ℝ) / Real.logb 2 (n : ℝ)) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
    have hlog_nonneg : 0 ≤ Real.logb 2 (1 + (d : ℝ) / Real.logb 2 (n : ℝ)) := by
      have hdiv_nn : 0 ≤ (d : ℝ) / Real.logb 2 (n : ℝ) :=
        div_nonneg (Nat.cast_nonneg d) (by linarith)
      exact Real.logb_nonneg (by norm_num) (by linarith)
    have h20m : (20 : ℝ) * (m : ℝ) ≤ (n : ℝ) ^ (7 : ℝ) := twenty_mul_edgeCount_le_rpow game
    calc
      (game.timeWarsaw p Finset.univ d n n : ℝ)
        ≤ (20 * (m : ℝ)) * (n : ℝ) ^ ((2.9 : ℝ) + 2 * Real.logb 2 (n : ℝ) +
            2 * Real.logb 2 (1 + (d : ℝ) / (2 * Real.logb 2 (n : ℝ)))) := ht_real
      _ ≤ (n : ℝ) ^ (7 : ℝ) * (n : ℝ) ^ ((2.9 : ℝ) + 2 * Real.logb 2 (n : ℝ) +
            2 * Real.logb 2 (1 + (d : ℝ) / (2 * Real.logb 2 (n : ℝ)))) :=
          mul_le_mul_of_nonneg_right h20m (by positivity)
      _ = (n : ℝ) ^ ((7 : ℝ) + ((2.9 : ℝ) + 2 * Real.logb 2 (n : ℝ) +
            2 * Real.logb 2 (1 + (d : ℝ) / (2 * Real.logb 2 (n : ℝ))))) :=
          (Real.rpow_add hn_pos _ _).symm
      _ ≤ (n : ℝ) ^ ((12 : ℝ) * (Real.logb 2 (n : ℝ) +
            Real.logb 2 (1 + (d : ℝ) / Real.logb 2 (n : ℝ)))) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hspace := game.spaceWarsaw_le p Finset.univ d n n
  refine ⟨hcor, ht_real, ht_univ, hspace⟩

/-- **Theorem 2** (`main.tex:610, 614`): under `d ≤ n` (or more generally `d ≤ 2 * n`,
as achieved by priority compression), Algorithm 2 runs in time `n ^ (O(log n))` (`≤ n^(18 log₂ n)`)
and differential-stack space `≤ m + 4 * n`. -/
theorem theorem_warsaw_compressed_bound [Nonempty V] {p : Player} {d : ℕ}
    (hd_le : d ≤ 2 * Fintype.card V)
    (hd_par : p.hasParity d) (hd_max : ∀ v : V, game.priority v ≤ d) :
    let n := Fintype.card V
    (game.timeWarsaw p Finset.univ d n n : ℝ) ≤ (n : ℝ) ^ ((18 : ℝ) * Real.logb 2 (n : ℝ)) ∧
    game.spaceWarsaw p Finset.univ d n n ≤ game.edgeCount + 4 * n := by
  intro n
  have hn : 2 ≤ n := two_le_card_of_nonempty game
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hlogn_ge1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := one_le_logb_two hn
  have hthm := theorem_warsaw game hd_par hd_max
  have hdiv_le : 1 + (d : ℝ) / (2 * Real.logb 2 (n : ℝ)) ≤ 2 * (n : ℝ) := by
    have h1 : (d : ℝ) / (2 * Real.logb 2 (n : ℝ)) ≤ (d : ℝ) / 2 := by
      have : (d : ℝ) / (2 * Real.logb 2 (n : ℝ)) ≤ (d : ℝ) / (2 * 1) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg d) (by norm_num) (by linarith)
      linarith
    have h2 : (d : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hd_le
    linarith
  have hlog_le : Real.logb 2 (1 + (d : ℝ) / (2 * Real.logb 2 (n : ℝ))) ≤
      1 + Real.logb 2 (n : ℝ) := by
    have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hdiv_le
    rw [Real.logb_mul (by norm_num) (by linarith), Real.logb_self_eq_one (by norm_num)] at h1
    exact h1
  have h20m : (20 : ℝ) * (game.edgeCount : ℝ) ≤ (n : ℝ) ^ (7 : ℝ) :=
    twenty_mul_edgeCount_le_rpow game
  have ht : (game.timeWarsaw p Finset.univ d n n : ℝ) ≤
      (n : ℝ) ^ ((18 : ℝ) * Real.logb 2 (n : ℝ)) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    calc
      (game.timeWarsaw p Finset.univ d n n : ℝ)
        ≤ (20 * (game.edgeCount : ℝ)) * (n : ℝ) ^ ((2.9 : ℝ) + 2 * Real.logb 2 (n : ℝ) +
            2 * Real.logb 2 (1 + (d : ℝ) / (2 * Real.logb 2 (n : ℝ)))) := hthm.2.1
      _ ≤ (n : ℝ) ^ (7 : ℝ) * (n : ℝ) ^ ((2.9 : ℝ) + 2 * Real.logb 2 (n : ℝ) +
            2 * Real.logb 2 (1 + (d : ℝ) / (2 * Real.logb 2 (n : ℝ)))) :=
          mul_le_mul_of_nonneg_right h20m (by positivity)
      _ = (n : ℝ) ^ ((7 : ℝ) + ((2.9 : ℝ) + 2 * Real.logb 2 (n : ℝ) +
            2 * Real.logb 2 (1 + (d : ℝ) / (2 * Real.logb 2 (n : ℝ))))) :=
          (Real.rpow_add hn_pos _ _).symm
      _ ≤ (n : ℝ) ^ ((18 : ℝ) * Real.logb 2 (n : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  refine ⟨ht, ?_⟩
  have hs := hthm.2.2.2
  dsimp only [n] at hs ⊢
  omega

/-- Solving any nonempty parity game after priority compression (`main.tex:614-615`):
`compressPriorities` reduces maximal priority to `≤ 2 * n`, preserves both winning regions
identically, and guarantees `O(m + n)` differential-stack space and `n^(O(log n))` time for
Algorithm 2 (and `O(m + n)` space for Algorithm 1). -/
theorem solve_after_compressPriorities [Nonempty V] :
    let n := Fintype.card V
    let Gc := game.compressPriorities
    Gc.solveLiverpool .even Finset.univ (2 * n) n n = game.winningRegion .even Finset.univ ∧
    Gc.solveWarsaw .even Finset.univ (2 * n) n n = game.winningRegion .even Finset.univ ∧
    (Gc.timeWarsaw .even Finset.univ (2 * n) n n : ℝ) ≤
      (n : ℝ) ^ ((18 : ℝ) * Real.logb 2 (n : ℝ)) ∧
    Gc.spaceLiverpool .even Finset.univ (2 * n) n n ≤ game.edgeCount + 4 * n + 2 * Nat.log 2 n ∧
    Gc.spaceWarsaw .even Finset.univ (2 * n) n n ≤ game.edgeCount + 4 * n := by
  intro n Gc
  have hpar : Player.even.hasParity (2 * n) := ⟨n, by ring⟩
  have hmax : ∀ v : V, Gc.priority v ≤ 2 * n := game.compressPriorities_priority_le
  have hwin : Gc.winningRegion .even Finset.univ = game.winningRegion .even Finset.univ :=
    game.compressPriorities_winningRegion_eq .even Finset.univ
  have hedge : Gc.edgeCount = game.edgeCount := game.compressPriorities_edgeCount
  have hliv := theorem_liverpool Gc hpar hmax
  have hwaw := theorem_warsaw_compressed_bound Gc le_rfl hpar hmax
  have hwaw_cor := (theorem_warsaw Gc hpar hmax).1.1
  refine ⟨hliv.1.1.trans hwin, hwaw_cor.trans hwin, hwaw.1, ?_, ?_⟩
  · have hs := hliv.2.2.2
    rw [hedge] at hs
    dsimp only [n] at hs ⊢
    omega
  · have hs := hwaw.2
    rw [hedge] at hs
    exact hs

end MainTheorems

/-! ### Formalization Notes Witnesses (`main.tex:412` and `main.tex:420`) -/

section FormalizationNotesWitnesses

/-- Compressed-priority parity game on `Fin n` (`n ≥ 2`): vertices `0 ↔ 1` form a 2-cycle and
every vertex `i ≥ 2` has the single outgoing edge `i → 0`; all vertices belong to `Player.even`
and have bijective compressed priorities `priority i = i.val + 1 ∈ {1, ..., n}` (`m = n`, `d = n`).
Used to witness that the literal recursion depth of both Algorithm 1 and Algorithm 2 is `Ω(n)`
rather than `O(log n)` (`main.tex:412`), even on compressed priorities. -/
def compressedDepthGame (n : ℕ) (hn : 2 ≤ n) : ParityGame (Fin n) where
  graph := { Adj := fun u v ↦ (u.val = 0 ∧ v.val = 1) ∨ (u.val ≠ 0 ∧ v.val = 0) }
  owner := fun _ ↦ .even
  priority := fun u ↦ u.val + 1
  loopless := by
    intro u h
    rcases h with ⟨h0, h1⟩ | ⟨hne, h0⟩ <;> omega
  total := by
    intro u
    by_cases hu : u.val = 0
    · exact ⟨⟨1, by omega⟩, Or.inl ⟨hu, rfl⟩⟩
    · exact ⟨⟨0, by omega⟩, Or.inr ⟨hu, rfl⟩⟩
  priority_pos := fun u ↦ by omega

/-- Adjacency characterization of `compressedDepthGame`. -/
theorem compressedDepthGame_adj_iff (n : ℕ) (hn : 2 ≤ n) (u v : Fin n) :
    (compressedDepthGame n hn).graph.Adj u v ↔
      (u.val = 0 ∧ v.val = 1) ∨ (u.val ≠ 0 ∧ v.val = 0) := by
  rfl

instance instDecidableRelCompressedDepthGame (n : ℕ) (hn : 2 ≤ n) :
    DecidableRel (compressedDepthGame n hn).graph.Adj :=
  fun u v ↦ decidable_of_iff _ (compressedDepthGame_adj_iff n hn u v).symm

/-- Prefix vertex set `{i : Fin n | i.val < k}` inside `compressedDepthGame n hn`. -/
def compressedPrefix (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun u : Fin n ↦ u.val < k)

private lemma compressedPrefix_subgame {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    (compressedDepthGame n hn).IsSubgame (compressedPrefix n k) := by
  rw [(compressedDepthGame n hn).isSubgame_iff]
  intro u _
  by_cases hu0 : u.val = 0
  · refine ⟨⟨1, by omega⟩, ?_, Or.inl ⟨hu0, rfl⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, show (1 : ℕ) < k by omega⟩
  · refine ⟨⟨0, by omega⟩, ?_, Or.inr ⟨hu0, rfl⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, show (0 : ℕ) < k by omega⟩

private lemma compressedPrefix_sdiff_attractor {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k) (hkn : k ≤ n)
    (p : Player) :
    let G := compressedPrefix n k
    G \ (compressedDepthGame n hn).attractor p
      (G.filter (fun v ↦ (compressedDepthGame n hn).priority v = k)) G =
      compressedPrefix n (k - 1) := by
  intro G
  set S := G.filter (fun v ↦ (compressedDepthGame n hn).priority v = k)
  have hS_eq : S = {⟨k - 1, by omega⟩} := by
    ext v
    simp only [S, G, compressedPrefix, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, compressedDepthGame, Fin.ext_iff]
    omega
  have hno_edge_to_S : ∀ u ∈ G, ∀ w ∈ S, ¬ (compressedDepthGame n hn).graph.Adj u w := by
    intro u _ w hw hadj
    rw [hS_eq, Finset.mem_singleton] at hw
    subst hw
    rcases hadj with ⟨_, h1⟩ | ⟨_, h0⟩
    · dsimp only at h1; omega
    · dsimp only at h0; omega
  have hstep : (compressedDepthGame n hn).attrStep p G S = S := by
    ext u
    rw [(compressedDepthGame n hn).mem_attrStep_iff]
    constructor
    · intro h
      rcases h with hS | ⟨huG, hstep⟩
      · exact hS
      · rcases hstep with ⟨_, w, hwS, hadj⟩ | ⟨_, hall⟩
        · exact absurd hadj (hno_edge_to_S u huG w hwS)
        · obtain ⟨w, hwG, hadj⟩ := (compressedPrefix_subgame hn (by omega : 2 ≤ k)).exists_succ huG
          exact absurd hadj (hno_edge_to_S u huG w (hall w hwG hadj))
    · intro h
      exact Or.inl h
  have hattr : (compressedDepthGame n hn).attractor p S G = S := by
    rw [(compressedDepthGame n hn).attractor_eq_iterate,
      Finset.inter_eq_left.mpr (Finset.filter_subset _ G)]
    have hiter : ∀ t : ℕ, ((compressedDepthGame n hn).attrStep p G)^[t] S = S := by
      intro t
      induction t with
      | zero => rfl
      | succ t iht => rw [Function.iterate_succ_apply', iht, hstep]
    exact hiter G.card
  rw [hattr, hS_eq]
  ext v
  simp only [G, compressedPrefix, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton, Fin.ext_iff]
  omega

private lemma compressed_pair_dominion {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    (compressedDepthGame n hn).IsDominion .even (compressedPrefix n k) (compressedPrefix n 2) := by
  have hsub : compressedPrefix n 2 ⊆ compressedPrefix n k := by
    intro v hv
    simp only [compressedPrefix, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    omega
  refine ⟨hsub, ?_⟩
  intro v hv
  let σ : List (Fin n) → Fin n := fun hist ↦
    if (hist.getLastD v).val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hmem2_of_play : ∀ ρ,
      (compressedDepthGame n hn).AgreesWithPlay .even (compressedPrefix n k) v σ ρ →
      ∀ i, (ρ i).val < 2 := by
    intro ρ hρ i
    induction i with
    | zero =>
      rw [hρ.start]
      exact (Finset.mem_filter.mp hv).2
    | succ i _ =>
      rcases hρ.isPlay.adj i with ⟨_, h1⟩ | ⟨_, h0⟩ <;> omega
  refine ⟨σ, ⟨?_, ?_⟩, ?_⟩
  · rw [(compressedDepthGame n hn).isStrategy_iff]
    intro hist hpath _
    have hlast_eq : hist.getLastD v = hist.getLast hpath.ne_nil :=
      ParityGame.getLastD_eq_getLast hpath.ne_nil v
    dsimp only [σ]
    rw [hlast_eq]
    split_ifs with h0
    · exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, show (1 : ℕ) < k by omega⟩,
        Or.inl ⟨h0, rfl⟩⟩
    · exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, show (0 : ℕ) < k by omega⟩,
        Or.inr ⟨h0, rfl⟩⟩
  · intro ρ hρ
    have hmem2 := hmem2_of_play ρ hρ
    have halt : ∀ i, (ρ i).val = 0 → (ρ (i + 1)).val = 1 := by
      intro i h0
      rcases hρ.isPlay.adj i with ⟨_, h1⟩ | ⟨hne, _⟩
      · exact h1
      · exact absurd h0 hne
    rw [(compressedDepthGame n hn).playWinsFor_iff]
    refine ⟨2, ?_, ?_, ⟨1, rfl⟩⟩
    · rw [(compressedDepthGame n hn).mem_infOftenPriorities_iff]
      intro N
      by_cases h0 : (ρ N).val = 0
      · refine ⟨N + 1, by omega, ?_⟩
        change (ρ (N + 1)).val + 1 = 2
        have := halt N h0
        omega
      · have h1 : (ρ N).val = 1 := by have := hmem2 N; omega
        refine ⟨N, le_rfl, ?_⟩
        change (ρ N).val + 1 = 2
        omega
    · intro k' hk'
      rw [(compressedDepthGame n hn).mem_infOftenPriorities_iff] at hk'
      obtain ⟨j, _, hj⟩ := hk' 0
      change (ρ j).val + 1 = k' at hj
      have := hmem2 j
      omega
  · intro ρ hρ i
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem2_of_play ρ hρ i⟩

private lemma compressed_solveWarsaw_odd_eq_empty {n k pO pE : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    (hodd : Odd k) (hpE : 2 ≤ pE) :
    (compressedDepthGame n hn).solveWarsaw .odd (compressedPrefix n k) k pO pE = ∅ := by
  have hG := compressedPrefix_subgame hn hk
  have hmax : ∀ v ∈ compressedPrefix n k, (compressedDepthGame n hn).priority v ≤ k := by
    intro v hv
    have := (Finset.mem_filter.mp hv).2
    change v.val + 1 ≤ k
    omega
  obtain ⟨hcl, _, hopp⟩ := (compressedDepthGame n hn).solveWarsaw_correct
    (p := .odd) (pSelf := pO) (pOpp := pE) hG hodd hmax
  set W := (compressedDepthGame n hn).solveWarsaw .odd (compressedPrefix n k) k pO pE
  have hdom := compressed_pair_dominion hn hk
  have hcard2 : (compressedPrefix n 2).card = 2 := by
    have heq : compressedPrefix n 2 = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
      ext v
      simp only [compressedPrefix, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [heq, Finset.card_pair]
    intro heq01
    have := congrArg Fin.val heq01
    norm_num at this
  have hdisj : Disjoint (compressedPrefix n 2) W :=
    hopp (compressedPrefix n 2) hdom (by omega)
  by_contra hWne
  obtain ⟨u, huW⟩ := Finset.nonempty_iff_ne_empty.mpr hWne
  have hWsub : (compressedDepthGame n hn).IsSubgame W := hcl.isSubgame hG
  obtain ⟨w, hwW, hadj⟩ := hWsub.exists_succ huW
  have hw2 : w ∈ compressedPrefix n 2 := by
    simp only [compressedPrefix, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hadj with ⟨_, h1⟩ | ⟨_, h0⟩ <;> omega
  exact Finset.disjoint_left.mp hdisj hw2 hwW

private lemma depthLiverpool_exists_small_pOpp {V : Type*} (game : ParityGame V)
    [DecidableEq V] [DecidableRel game.graph.Adj]
    (p : Player) (G : Finset V) (d pSelf : ℕ) (hG : G ≠ ∅) (hd : d ≠ 0) :
    ∀ pOpp : ℕ, 2 ≤ pOpp →
      ∃ p₀, 2 ≤ p₀ ∧ p₀ ≤ 3 ∧
        game.depthLiverpool p G d pSelf p₀ ≤ game.depthLiverpool p G d pSelf pOpp := by
  intro pOpp
  induction pOpp using Nat.strong_induction_on with
  | ind pOpp ih =>
    intro hp
    by_cases h3 : pOpp ≤ 3
    · exact ⟨pOpp, hp, h3, le_rfl⟩
    · have hhalf : 2 ≤ pOpp / 2 := by omega
      obtain ⟨p₀, hp₀2, hp₀3, hle⟩ := ih (pOpp / 2) (by omega) hhalf
      have hstep : game.depthLiverpool p G d pSelf (pOpp / 2) ≤
          game.depthLiverpool p G d pSelf pOpp := by
        conv_rhs => rw [game.depthLiverpool_step hG hd (by omega)]
        dsimp only
        omega
      exact ⟨p₀, hp₀2, hp₀3, hle.trans hstep⟩

/-- **Formalization Note 1 witness (exact lower bound)** (`main.tex:412`): on the
compressed-priority game `compressedDepthGame n hn` (`n` vertices, `n` edges, bijective
priorities `1..n`, `d = n`), both Algorithm 1 and Algorithm 2 have literal recursion depth at
least `n - 1`. -/
theorem depth_compressed_family_witness {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    let game := compressedDepthGame n hn
    n - 1 ≤ game.depthLiverpool .even Finset.univ n n n ∧
    n - 1 ≤ game.depthWarsaw .even Finset.univ n n n := by
  set game := compressedDepthGame n hn
  have huniv : (Finset.univ : Finset (Fin n)) = compressedPrefix n n := by
    ext v
    simp [compressedPrefix]
  rw [huniv]
  constructor
  · -- Algorithm 1 lower bound by induction on `k`.
    have hliv : ∀ k : ℕ, 2 ≤ k → k ≤ n → ∀ (p : Player) (pSelf pOpp : ℕ),
        2 ≤ pSelf → 2 ≤ pOpp →
        k - 1 ≤ game.depthLiverpool p (compressedPrefix n k) k pSelf pOpp := by
      intro k
      induction k with
      | zero => intro hk; omega
      | succ k ih =>
        intro hk hkn p pSelf pOpp hpS hpO
        have hGne : compressedPrefix n (k + 1) ≠ ∅ :=
          Finset.nonempty_iff_ne_empty.mp
            ⟨⟨0, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, show (0 : ℕ) < k + 1 by omega⟩⟩
        have hk1_ne : k + 1 ≠ 0 := by omega
        by_cases hk2 : k + 1 = 2
        · conv_rhs => rw [game.depthLiverpool_step hGne hk1_ne (by omega)]
          dsimp only
          omega
        · obtain ⟨p₀, hp₀2, hp₀3, hle⟩ :=
            depthLiverpool_exists_small_pOpp game p (compressedPrefix n (k + 1)) (k + 1) pSelf
              hGne hk1_ne pOpp hpO
          have hG₁ : game.solveLiverpool p (compressedPrefix n (k + 1)) (k + 1) pSelf (p₀ / 2) =
              compressedPrefix n (k + 1) :=
            game.solveLiverpool_base (Or.inr (Or.inr (by omega)))
          have hH : compressedPrefix n (k + 1) \
              game.attractor p ((compressedPrefix n (k + 1)).filter
                (fun v ↦ game.priority v = k + 1)) (compressedPrefix n (k + 1)) =
              compressedPrefix n k := by
            have := compressedPrefix_sdiff_attractor hn (by omega : 3 ≤ k + 1) hkn p
            simpa only [Nat.add_sub_cancel] using this
          have hstep : 1 + game.depthLiverpool p.opponent (compressedPrefix n k) k p₀ pSelf ≤
              game.depthLiverpool p (compressedPrefix n (k + 1)) (k + 1) pSelf p₀ := by
            conv_rhs => rw [game.depthLiverpool_step hGne hk1_ne (by omega)]
            dsimp only
            simp only [Nat.add_sub_cancel, hG₁, hH]
            omega
          have hrec := ih (by omega) (by omega) p.opponent p₀ pSelf hp₀2 hpS
          omega
    exact hliv n hn le_rfl .even n n hn hn
  · -- Algorithm 2 lower bound by induction on `k`.
    have hwaw : ∀ k : ℕ, 2 ≤ k → k ≤ n → ∀ (pSelf pOpp : ℕ),
        2 ≤ pSelf → 2 ≤ pOpp →
        k - 1 ≤ game.depthWarsaw (if Even k then .even else .odd)
          (compressedPrefix n k) k pSelf pOpp := by
      intro k
      induction k with
      | zero => intro hk; omega
      | succ k ih =>
        intro hk hkn pSelf pOpp hpS hpO
        set p : Player := if Even (k + 1) then .even else .odd
        have hGne : compressedPrefix n (k + 1) ≠ ∅ :=
          Finset.nonempty_iff_ne_empty.mp
            ⟨⟨0, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, show (0 : ℕ) < k + 1 by omega⟩⟩
        have hk1_ne : k + 1 ≠ 0 := by omega
        by_cases hk2 : k + 1 = 2
        · conv_rhs => rw [game.depthWarsaw_step hGne hk1_ne (by omega)]
          dsimp only
          omega
        · have hH : compressedPrefix n (k + 1) \
              game.attractor p ((compressedPrefix n (k + 1)).filter
                (fun v ↦ game.priority v = k + 1)) (compressedPrefix n (k + 1)) =
              compressedPrefix n k := by
            have := compressedPrefix_sdiff_attractor hn (by omega : 3 ≤ k + 1) hkn p
            simpa only [Nat.add_sub_cancel] using this
          have hpopp : p.opponent = if Even k then .even else .odd := by
            simp only [p]
            by_cases he : Even k
            · have hne : ¬ Even (k + 1) := by
                rw [Nat.even_add_one]
                exact not_not.mpr he
              simp [he, hne]
            · have he1 : Even (k + 1) := by
                rw [Nat.even_add_one]
                exact he
              simp [he, he1]
          have hih := ih (by omega) (by omega)
          by_cases he : Even (k + 1)
          · have hp_even : p = .even := by simp [p, he]
            have hk_odd : Odd k := by
              rw [← Nat.not_even_iff_odd]
              intro hk_even
              exact (Nat.even_add_one.mp he) hk_even
            have hsub0 :
                game.solveWarsaw p.opponent (compressedPrefix n k) k (pOpp / 2) pSelf = ∅ := by
              rw [hp_even]
              exact compressed_solveWarsaw_odd_eq_empty hn (by omega) hk_odd hpS
            have hres2 : (game.warsawRepeatLoop p (k + 1)
                (fun H ↦ game.solveWarsaw p.opponent H k (pOpp / 2) pSelf)
                (compressedPrefix n (k + 1))).2 = compressedPrefix n k := by
              rw [game.warsawRepeatLoop_eq]
              dsimp only
              rw [hH, hsub0, Finset.empty_inter]
              simp only [ite_true]
            have hrec :
                k - 1 ≤ game.depthWarsaw p.opponent (compressedPrefix n k) k pOpp pSelf := by
              rw [hpopp]
              exact hih pOpp pSelf hpO hpS
            conv_rhs => rw [game.depthWarsaw_step hGne hk1_ne (by omega)]
            dsimp only
            simp only [Nat.add_sub_cancel, hres2]
            omega
          · by_cases hpO4 : 4 ≤ pOpp
            · have hrep_ge : game.depthWarsaw p.opponent (compressedPrefix n k) k (pOpp / 2) pSelf ≤
                  game.warsawRepeatDepth p (k + 1)
                    (fun H ↦ game.solveWarsaw p.opponent H k (pOpp / 2) pSelf)
                    (fun H ↦ game.depthWarsaw p.opponent H k (pOpp / 2) pSelf)
                    (compressedPrefix n (k + 1)) := by
                rw [game.warsawRepeatDepth_eq]
                dsimp only
                rw [hH]
                split_ifs <;> omega
              have hrec : k - 1 ≤
                  game.depthWarsaw p.opponent (compressedPrefix n k) k (pOpp / 2) pSelf := by
                rw [hpopp]
                exact hih (pOpp / 2) pSelf (by omega) hpS
              conv_rhs => rw [game.depthWarsaw_step hGne hk1_ne (by omega)]
              dsimp only
              simp only [Nat.add_sub_cancel]
              omega
            · have hsub0 :
                  game.solveWarsaw p.opponent (compressedPrefix n k) k (pOpp / 2) pSelf = ∅ :=
                game.solveWarsaw_base (Or.inr (Or.inr (by omega)))
              have hres2 : (game.warsawRepeatLoop p (k + 1)
                  (fun H ↦ game.solveWarsaw p.opponent H k (pOpp / 2) pSelf)
                  (compressedPrefix n (k + 1))).2 = compressedPrefix n k := by
                rw [game.warsawRepeatLoop_eq]
                dsimp only
                rw [hH, hsub0, Finset.empty_inter]
                simp only [ite_true]
              have hrec :
                  k - 1 ≤ game.depthWarsaw p.opponent (compressedPrefix n k) k pOpp pSelf := by
                rw [hpopp]
                exact hih pOpp pSelf hpO hpS
              conv_rhs => rw [game.depthWarsaw_step hGne hk1_ne (by omega)]
              dsimp only
              simp only [Nat.add_sub_cancel, hres2]
              omega
    have hres := hwaw n hn le_rfl n n hn hn
    simpa [heven] using hres

private lemma sq_le_two_pow {k : ℕ} (hk : 4 ≤ k) : k * k ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ']
    have h1 : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by ring
    have h2 : 2 * k + 1 ≤ k * k := by nlinarith
    omega

/-- **Formalization Note 1 witness (refutation of `O(log n)` depth)** (`main.tex:412`):
there is no constant `C` bounding the recursion depth of Algorithm 1 or Algorithm 2 by
`C * log₂ n` across all compressed-priority parity games (`d = n`, `m = n`). -/
theorem not_log_depth_compressed_family :
    (¬ ∃ C : ℝ, ∀ (n : ℕ) (hn : 2 ≤ n), Even n →
      ((compressedDepthGame n hn).depthLiverpool .even Finset.univ n n n : ℝ) ≤
        C * Real.logb 2 (n : ℝ)) ∧
    (¬ ∃ C : ℝ, ∀ (n : ℕ) (hn : 2 ≤ n), Even n →
      ((compressedDepthGame n hn).depthWarsaw .even Finset.univ n n n : ℝ) ≤
        C * Real.logb 2 (n : ℝ)) := by
  have hcontra : ∀ (f : (n : ℕ) → 2 ≤ n → ℕ),
      (∀ (n : ℕ) (hn : 2 ≤ n), Even n → n - 1 ≤ f n hn) →
      ¬ ∃ C : ℝ, ∀ (n : ℕ) (hn : 2 ≤ n), Even n →
        (f n hn : ℝ) ≤ C * Real.logb 2 (n : ℝ) := by
    intro f hlb ⟨C, hC⟩
    set k : ℕ := max 4 (Nat.ceil |C| + 2)
    have hk4 : 4 ≤ k := le_max_left _ _
    set n : ℕ := 2 ^ k
    have hn2 : 2 ≤ n := by
      have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      simpa [n] using this
    have hneven : Even n := by
      refine ⟨2 ^ (k - 1), ?_⟩
      have hk1 : k = (k - 1) + 1 := by omega
      dsimp only [n]
      conv_lhs => rw [hk1, pow_succ']
      ring
    have hbound := hC n hn2 hneven
    have hlow : ((n - 1 : ℕ) : ℝ) ≤ (f n hn2 : ℝ) := by
      exact_mod_cast hlb n hn2 hneven
    have hlog : Real.logb 2 (n : ℝ) = (k : ℝ) := by
      have : (n : ℝ) = (2 : ℝ) ^ k := by exact_mod_cast rfl
      rw [this, Real.logb_two_pow]
    have hsq : (k : ℝ) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast sq_le_two_pow hk4
    have hC_lt : C < (k : ℝ) - 1 := by
      have h1 : C ≤ |C| := le_abs_self C
      have h2 : |C| ≤ (Nat.ceil |C| : ℝ) := Nat.le_ceil |C|
      have h3 : Nat.ceil |C| + 2 ≤ k := le_max_right _ _
      have h4 : (Nat.ceil |C| : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast h3
      linarith
    have hn_sub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hstrict : C * (k : ℝ) < (n : ℝ) - 1 := by nlinarith
    rw [hlog] at hbound
    linarith
  exact ⟨hcontra (fun n hn ↦ (compressedDepthGame n hn).depthLiverpool .even Finset.univ n n n)
      (fun n hn he ↦ (depth_compressed_family_witness hn he).1),
    hcontra (fun n hn ↦ (compressedDepthGame n hn).depthWarsaw .even Finset.univ n n n)
      (fun n hn he ↦ (depth_compressed_family_witness hn he).2)⟩

/-- **Formalization Note 2 witness** (`main.tex:420`): for any fixed priority bound `d : ℕ` and
any exponent constant `K ≥ 0`, the expression `n ^ (K * log₂(1 + d / log₂ n))` is uniformly
bounded by the constant `exp(K * d)` for all `n ≥ 2`. Consequently, the asymptotic shorthand
`= n^{O(log(1 + d / log n))}` in `main.tex:420` requires either `1 +` inside the exponent (as in
`main.tex:119`) or `d = Ω(log n)` (cf. `liverpool_without_add_one_of_large_d`). -/
theorem rpow_logb_one_add_div_le_exp {d n : ℕ} {K : ℝ} (hn : 2 ≤ n) (hK : 0 ≤ K) :
    (n : ℝ) ^ (K * Real.logb 2 (1 + (d : ℝ) / Real.logb 2 (n : ℝ))) ≤
      Real.exp (K * (d : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog2_pos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogn_pos : 0 < Real.logb 2 (n : ℝ) :=
    lt_of_lt_of_le (by norm_num) (one_le_logb_two hn)
  have hlog_le : Real.log (1 + (d : ℝ) / Real.logb 2 (n : ℝ)) ≤
      (d : ℝ) / Real.logb 2 (n : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < 1 + (d : ℝ) / Real.logb 2 (n : ℝ) by positivity)
    linarith
  have hlogb_le : Real.logb 2 (1 + (d : ℝ) / Real.logb 2 (n : ℝ)) ≤
      (d : ℝ) / (Real.logb 2 (n : ℝ) * Real.log 2) := by
    rw [Real.logb, ← div_div]
    exact div_le_div_of_nonneg_right hlog_le hlog2_pos.le
  rw [Real.rpow_def_of_pos hn_pos]
  apply Real.exp_le_exp.mpr
  have hlogn_eq : Real.log (n : ℝ) = Real.logb 2 (n : ℝ) * Real.log 2 := by
    rw [Real.logb, div_mul_cancel₀ _ hlog2_pos.ne']
  have h1 : Real.log (n : ℝ) * (K * Real.logb 2 (1 + (d : ℝ) / Real.logb 2 (n : ℝ))) ≤
      Real.log (n : ℝ) * (K * ((d : ℝ) / (Real.logb 2 (n : ℝ) * Real.log 2))) := by
    have hlogn_rpos : 0 ≤ Real.log (n : ℝ) := by rw [hlogn_eq]; positivity
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogb_le hK) hlogn_rpos
  have h2 : Real.log (n : ℝ) * (K * ((d : ℝ) / (Real.logb 2 (n : ℝ) * Real.log 2))) =
      K * (d : ℝ) := by
    rw [hlogn_eq]
    field_simp
  linarith

end FormalizationNotesWitnesses

end Complexity

end Papers.arxiv_2104_09717
