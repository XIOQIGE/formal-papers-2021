module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vojtech Rödl, Marcelo Sales, "A blurred
   view of Van der Waerden type theorems", arXiv:2102.04651, https://arxiv.org/abs/2102.04651,
   DOI: https://doi.org/10.1017/s0963548321000535. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2102_04651.LowerBoundDefs
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inductive Scale Parameters and Binomial-Exponent Lower-Bound Propagation

This module defines the integer scale parameters $(s/2, w, t, k_0, M_0)$ for the inductive step of
the multi-color approximate Van der Waerden lower bound in Rödl and Sales, *A blurred view of Van
der Waerden type theorems* (`arXiv:2102.04651`, `arXiv:2102.04651v2`), under standard Lean axioms.
Given $(r - 1)$-color constants $\varepsilon_{0,\mathrm{prev}}, c_{\mathrm{prev}} > 0$ for
$r \ge 2$, it constructs explicit $r$-color constants $\varepsilon_0, c_r > 0$ and verifies all
numerical side conditions required by the inductive block-partition coloring together with the
propagation of the binomial-exponent lower bound from $\binom{r}{2} - 1$ to $\binom{r + 1}{2} - 1$.

## Main declarations

* `Papers.«arxiv-2102.04651».inductiveSHalf`, `Papers.«arxiv-2102.04651».inductiveW`,
  `Papers.«arxiv-2102.04651».inductiveT`, `Papers.«arxiv-2102.04651».inductiveK0`,
  `Papers.«arxiv-2102.04651».inductiveM0`: explicit integer scale choices for $s/2$, $w$, $t$,
  $k_0 = \lfloor k / (r s) \rfloor$, and $M_0 = \lfloor N_{\mathrm{ind}} / (s (r - 1)!) \rfloor$.
* `Papers.«arxiv-2102.04651».exists_inductive_scales`: existence of $r$-color constants
  $\varepsilon_0, c_r > 0$ satisfying the $(r - 1)$-color length threshold, all block-hierarchy
  inequalities, and the $r$-color lower bound on `totalGridSize`.

## Source correspondence

Corresponds to `FuzzyAP_k.tex` (`arXiv:2102.04651v2`), Section 2.2
(`\label{eq:5}`, lines 478–486, and lines 638–646).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2102_04651

/-- Half-step scale `s_half = ⌊(5 / 9) * log(1 / (5 * ε))⌋₊`, so `s = 2 * s_half` approximates
`log(1 / (5 * ε)) / 0.9`. -/
noncomputable def inductiveSHalf (ε : ℝ) : ℕ :=
  Nat.floor ((5 / 9 : ℝ) * Real.log (1 / (5 * ε)))

/-- Definitional equality for `inductiveSHalf`. -/
theorem inductiveSHalf_def (ε : ℝ) :
    inductiveSHalf ε = Nat.floor ((5 / 9 : ℝ) * Real.log (1 / (5 * ε))) := by rfl

/-- Outer block count `w = ⌊exp(0.9 * (2 * s_half)) / ((2 * s_half) * (r - 1)!)⌋₊`. -/
noncomputable def inductiveW (r s_half : ℕ) : ℕ :=
  Nat.floor (Real.exp ((9 / 10 : ℝ) * ((2 * s_half : ℕ) : ℝ)) /
    (((2 * s_half : ℕ) : ℝ) * (Nat.factorial (r - 1) : ℝ)))

/-- Definitional equality for `inductiveW`. -/
theorem inductiveW_def (r s_half : ℕ) :
    inductiveW r s_half =
      Nat.floor (Real.exp ((9 / 10 : ℝ) * ((2 * s_half : ℕ) : ℝ)) /
        (((2 * s_half : ℕ) : ℝ) * (Nat.factorial (r - 1) : ℝ))) := by rfl

/-- Inner repetition count `t = k / (4 * r * s_half) = k / (2 * r * (2 * s_half))`. -/
def inductiveT (k r s_half : ℕ) : ℕ :=
  k / (4 * r * s_half)

/-- Definitional equality for `inductiveT`. -/
theorem inductiveT_def (k r s_half : ℕ) :
    inductiveT k r s_half = k / (4 * r * s_half) := by rfl

/-- Inductive progression length `k₀ = k / (2 * r * s_half) = k / (r * (2 * s_half))`. -/
def inductiveK0 (k r s_half : ℕ) : ℕ :=
  k / (2 * r * s_half)

/-- Definitional equality for `inductiveK0`. -/
theorem inductiveK0_def (k r s_half : ℕ) :
    inductiveK0 k r s_half = k / (2 * r * s_half) := by rfl

/-- Base scale `M₀ = N_ind / ((2 * s_half) * (r - 1)!)`. -/
def inductiveM0 (N_ind r s_half : ℕ) : ℕ :=
  N_ind / ((2 * s_half) * Nat.factorial (r - 1))

/-- Definitional equality for `inductiveM0`. -/
theorem inductiveM0_def (N_ind r s_half : ℕ) :
    inductiveM0 N_ind r s_half = N_ind / ((2 * s_half) * Nat.factorial (r - 1)) := by rfl

private noncomputable def scaleBL (r : ℕ) : ℝ :=
  max 100
    (max ((9 / 5 : ℝ) * ((max lcmThreshold 7 + 1 : ℕ) : ℝ))
      (100 * Real.exp 2 * (Nat.factorial r : ℝ)))

private noncomputable def scaleEps0 (r : ℕ) (ε₀_prev c_prev : ℝ) : ℝ :=
  min (min ε₀_prev (1 / (4 * (r : ℝ))))
    (min ((1 / 5 : ℝ) * Real.exp (-scaleBL r))
      (c_prev / (10 * (2 : ℝ) ^ ((r - 1) ^ 2) * (Nat.factorial (r - 1) : ℝ))))

private noncomputable def scaleCr (r : ℕ) (c_prev : ℝ) : ℝ :=
  9 * Real.exp (-2) * c_prev /
    (1280 * (Nat.factorial (r - 1) : ℝ) * (2 * (r : ℝ)) ^ (r - 1) * (2 : ℝ) ^ r)

private lemma sub_one_lt_cast_div (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) - 1 < ((a / b : ℕ) : ℝ) := by
  have hdiv : b * (a / b) + a % b = a := Nat.div_add_mod a b
  have hmod : a % b < b := Nat.mod_lt a hb
  have hlt_nat : a < (a / b + 1) * b := by
    calc
      a = b * (a / b) + a % b := hdiv.symm
      _ < b * (a / b) + b := Nat.add_lt_add_left hmod _
      _ = (a / b + 1) * b := by ring
  have hlt_real : (a : ℝ) < (((a / b : ℕ) : ℝ) + 1) * (b : ℝ) := by exact_mod_cast hlt_nat
  have hb_real : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hdiv_lt : (a : ℝ) / (b : ℝ) < ((a / b : ℕ) : ℝ) + 1 := (div_lt_iff₀ hb_real).mpr hlt_real
  linarith

private lemma cast_div_le (a b : ℕ) (hb : (0 : ℝ) < (b : ℝ)) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hle : a / b * b ≤ a := Nat.div_mul_le_self a b
  have hcast : ((a / b : ℕ) : ℝ) * (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hle
  exact (le_div_iff₀ hb).mpr hcast

private lemma log_five_lt_three : Real.log 5 < 3 := by
  have h1 : (5 / 2 : ℝ) ≤ Real.exp (3 / 2) := by linarith [Real.add_one_le_exp (3 / 2 : ℝ)]
  have h2 : (5 : ℝ) < Real.exp 3 := by
    have hsq : (5 / 2 : ℝ) ^ 2 ≤ (Real.exp (3 / 2)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have hexp : (Real.exp (3 / 2)) ^ 2 = Real.exp 3 := by
      rw [sq, ← Real.exp_add]
      norm_num
    linarith
  simpa [Real.log_exp] using Real.log_lt_log (by positivity) h2

private lemma sq_div_four_le_exp {L : ℝ} (hL : 0 ≤ L) : L ^ 2 / 4 ≤ Real.exp L := by
  have h1 : L / 2 ≤ Real.exp (L / 2) := by linarith [Real.add_one_le_exp (L / 2)]
  have hsq : (L / 2) ^ 2 ≤ (Real.exp (L / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  have hexp : (Real.exp (L / 2)) ^ 2 = Real.exp L := by
    rw [sq, ← Real.exp_add]
    ring_nf
  linarith

private lemma choose_two_sub_one_le {r : ℕ} (hr : 2 ≤ r) :
    Nat.choose r 2 - 1 ≤ (r - 1) ^ 2 - 1 := by
  have h2 : 2 * Nat.choose r 2 ≤ 2 * (r - 1) ^ 2 := by
    rw [Nat.choose_two_right]
    have hr' : r ≤ 2 * (r - 1) := by omega
    have hmul : r * (r - 1) ≤ 2 * (r - 1) ^ 2 := by
      calc
        r * (r - 1) ≤ (2 * (r - 1)) * (r - 1) := Nat.mul_le_mul_right _ hr'
        _ = 2 * (r - 1) ^ 2 := by ring
    omega
  omega

private lemma choose_succ_two_sub_one {r : ℕ} (hr : 2 ≤ r) :
    (Nat.choose r 2 - 1) + r = Nat.choose (r + 1) 2 - 1 := by
  have hpos : 1 ≤ Nat.choose r 2 := by
    simpa using Nat.choose_le_choose 2 hr
  have hpas : Nat.choose (r + 1) 2 = Nat.choose r 1 + Nat.choose r 2 := Nat.choose_succ_succ r 1
  rw [Nat.choose_one_right] at hpas
  omega

private lemma sumBlockLen_real_lower {M₀ r s_half N_ind : ℕ}
    (hN : N_ind ≤ 2 * baseSize M₀ r s_half) :
    (3 / 16 : ℝ) * ((2 * s_half : ℕ) : ℝ) * (N_ind : ℝ) ≤
      (sumBlockLen M₀ r s_half s_half : ℝ) := by
  have hfull := two_mul_sumBlockLen_full M₀ r s_half
  have h4 : 4 * sumBlockLen M₀ r s_half s_half = (3 * s_half + 1) * baseSize M₀ r s_half := by
    calc
      4 * sumBlockLen M₀ r s_half s_half
        = 2 * (2 * sumBlockLen M₀ r s_half s_half) := by ring
      _ = 2 * (s_half * (3 * s_half + 1) * Nat.factorial (r - 1) * M₀) := by rw [hfull]
      _ = (3 * s_half + 1) * baseSize M₀ r s_half := by rw [baseSize_def]; ring
  have h16 : 3 * (2 * s_half) * N_ind ≤ 16 * sumBlockLen M₀ r s_half s_half := by
    have hstep : 3 * (2 * s_half) ≤ 2 * (3 * s_half + 1) := by omega
    calc
      3 * (2 * s_half) * N_ind
        ≤ 3 * (2 * s_half) * (2 * baseSize M₀ r s_half) := Nat.mul_le_mul_left _ hN
      _ = 2 * (3 * (2 * s_half) * baseSize M₀ r s_half) := by ring
      _ ≤ 2 * (2 * (3 * s_half + 1) * baseSize M₀ r s_half) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hstep)
      _ = 4 * ((3 * s_half + 1) * baseSize M₀ r s_half) := by ring
      _ = 16 * sumBlockLen M₀ r s_half s_half := by rw [← h4]; ring
  have h16R : (3 : ℝ) * ((2 * s_half : ℕ) : ℝ) * (N_ind : ℝ) ≤
      16 * (sumBlockLen M₀ r s_half s_half : ℝ) := by exact_mod_cast h16
  linarith

private lemma inductiveSHalf_bounds {r : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hε_exp : ε ≤ (1 / 5 : ℝ) * Real.exp (-scaleBL r)) :
    let s_half := inductiveSHalf ε
    let L := Real.log (1 / (5 * ε))
    100 ≤ L ∧
    100 * Real.exp 2 * (Nat.factorial r : ℝ) ≤ L ∧
    lcmThreshold ≤ s_half ∧
    7 ≤ s_half ∧
    L ≤ ((2 * s_half : ℕ) : ℝ) ∧
    ((2 * s_half : ℕ) : ℝ) ≤ (10 / 9 : ℝ) * L ∧
    Real.exp ((9 / 10 : ℝ) * ((2 * s_half : ℕ) : ℝ)) ≤ 1 / (5 * ε) ∧
    Real.exp (-2) * (1 / (5 * ε)) ≤ Real.exp ((9 / 10 : ℝ) * ((2 * s_half : ℕ) : ℝ)) := by
  intro s_half L
  have hB100 : 100 ≤ scaleBL r := le_max_left _ _
  have hB_thr : (9 / 5 : ℝ) * ((max lcmThreshold 7 + 1 : ℕ) : ℝ) ≤ scaleBL r :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hB_fac : 100 * Real.exp 2 * (Nat.factorial r : ℝ) ≤ scaleBL r :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hL_ge : scaleBL r ≤ L := by
    have hexp_le : Real.exp (scaleBL r) ≤ 1 / (5 * ε) := by
      rw [le_div_iff₀ (by positivity)]
      have hmul :
          5 * ε * Real.exp (scaleBL r) ≤ Real.exp (-scaleBL r) * Real.exp (scaleBL r) := by
        have := mul_le_mul_of_nonneg_right hε_exp (Real.exp_pos (scaleBL r)).le
        linarith
      have hcancel : Real.exp (-scaleBL r) * Real.exp (scaleBL r) = 1 := by
        rw [← Real.exp_add]
        simp
      linarith
    have hlog := Real.log_le_log (Real.exp_pos (scaleBL r)) hexp_le
    rwa [Real.log_exp] at hlog
  have hL100 : 100 ≤ L := le_trans hB100 hL_ge
  have hL_fac : 100 * Real.exp 2 * (Nat.factorial r : ℝ) ≤ L := le_trans hB_fac hL_ge
  have hL_nonneg : 0 ≤ (5 / 9 : ℝ) * L := by linarith
  have hthr_le : max lcmThreshold 7 + 1 ≤ s_half := by
    rw [show s_half = Nat.floor ((5 / 9 : ℝ) * L) from rfl]
    refine Nat.le_floor ?_
    have : (9 / 5 : ℝ) * ((max lcmThreshold 7 + 1 : ℕ) : ℝ) ≤ L := le_trans hB_thr hL_ge
    linarith
  have hlcm : lcmThreshold ≤ s_half := by
    have : lcmThreshold ≤ max lcmThreshold 7 := le_max_left _ _
    omega
  have h7 : 7 ≤ s_half := by
    have : 7 ≤ max lcmThreshold 7 := le_max_right _ _
    omega
  have hs_le : (s_half : ℝ) ≤ (5 / 9 : ℝ) * L := Nat.floor_le hL_nonneg
  have hs_gt : (5 / 9 : ℝ) * L < (s_half : ℝ) + 1 := Nat.lt_floor_add_one ((5 / 9 : ℝ) * L)
  have h2s_cast : ((2 * s_half : ℕ) : ℝ) = 2 * (s_half : ℝ) := by push_cast; ring
  have hS_upper : ((2 * s_half : ℕ) : ℝ) ≤ (10 / 9 : ℝ) * L := by linarith
  have hS_lower : L ≤ ((2 * s_half : ℕ) : ℝ) := by linarith
  have h5ε_pos : 0 < 1 / (5 * ε) := by positivity
  have hexp_L : Real.exp L = 1 / (5 * ε) := Real.exp_log h5ε_pos
  have hexp_upper : Real.exp ((9 / 10 : ℝ) * ((2 * s_half : ℕ) : ℝ)) ≤ 1 / (5 * ε) := by
    rw [← hexp_L]
    exact Real.exp_le_exp.mpr (by linarith)
  have hexp_lower :
      Real.exp (-2) * (1 / (5 * ε)) ≤ Real.exp ((9 / 10 : ℝ) * ((2 * s_half : ℕ) : ℝ)) := by
    rw [← hexp_L, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  exact ⟨hL100, hL_fac, hlcm, h7, hS_lower, hS_upper, hexp_upper, hexp_lower⟩

private lemma inductiveW_bounds {r s_half : ℕ} {ε L : ℝ} (hL100 : 100 ≤ L)
    (hL_fac : 100 * Real.exp 2 * (Nat.factorial r : ℝ) ≤ L)
    (h5ε_eq : Real.exp L = 1 / (5 * ε))
    (hS_pos : 0 < ((2 * s_half : ℕ) : ℝ))
    (hS_upper : ((2 * s_half : ℕ) : ℝ) ≤ (10 / 9 : ℝ) * L)
    (hexp_lower :
      Real.exp (-2) * (1 / (5 * ε)) ≤ Real.exp ((9 / 10 : ℝ) * ((2 * s_half : ℕ) : ℝ))) :
    1 ≤ inductiveW r s_half ∧
    (inductiveW r s_half : ℝ) ≤ Real.exp ((9 / 10 : ℝ) * ((2 * s_half : ℕ) : ℝ)) /
      (((2 * s_half : ℕ) : ℝ) * (Nat.factorial (r - 1) : ℝ)) ∧
    Real.exp (-2) /
      (10 * ε * ((2 * s_half : ℕ) : ℝ) * (Nat.factorial (r - 1) : ℝ)) ≤
        (inductiveW r s_half : ℝ) := by
  set S : ℝ := ((2 * s_half : ℕ) : ℝ)
  set F1 : ℝ := (Nat.factorial (r - 1) : ℝ)
  have hF1_pos : 0 < F1 := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hSF_pos : 0 < S * F1 := mul_pos hS_pos hF1_pos
  set W_real : ℝ := Real.exp ((9 / 10 : ℝ) * S) / (S * F1)
  have hW_nonneg : 0 ≤ W_real := by positivity
  have hF_le : F1 ≤ (Nat.factorial r : ℝ) :=
    Nat.cast_le.mpr (Nat.factorial_le (Nat.sub_le r 1))
  have hexp_L2 : L ^ 2 / 4 ≤ 1 / (5 * ε) := by
    rw [← h5ε_eq]
    exact sq_div_four_le_exp (by linarith)
  have hexp_ge_quad : Real.exp (-2) * (L ^ 2 / 4) ≤ Real.exp ((9 / 10 : ℝ) * S) := by
    calc
      Real.exp (-2) * (L ^ 2 / 4)
        ≤ Real.exp (-2) * (1 / (5 * ε)) :=
          mul_le_mul_of_nonneg_left hexp_L2 (Real.exp_pos _).le
      _ ≤ Real.exp ((9 / 10 : ℝ) * S) := hexp_lower
  have hW_ge_two : 2 ≤ W_real := by
    rw [le_div_iff₀ hSF_pos]
    have hquad_ge : 25 * (Nat.factorial r : ℝ) * L ≤ Real.exp (-2) * (L ^ 2 / 4) := by
      have hmul : 100 * Real.exp 2 * (Nat.factorial r : ℝ) * L ≤ L ^ 2 := by
        have := mul_le_mul_of_nonneg_right hL_fac (by linarith : 0 ≤ L)
        linarith
      have hexp_cancel : Real.exp (-2) * Real.exp 2 = 1 := by
        rw [← Real.exp_add]
        norm_num
      have hmul2 := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ Real.exp (-2) / 4)
      calc
        25 * (Nat.factorial r : ℝ) * L
          = (Real.exp (-2) * Real.exp 2) * (25 * (Nat.factorial r : ℝ) * L) := by
              rw [hexp_cancel, one_mul]
        _ = (Real.exp (-2) / 4) * (100 * Real.exp 2 * (Nat.factorial r : ℝ) * L) := by ring
        _ ≤ (Real.exp (-2) / 4) * L ^ 2 := hmul2
        _ = Real.exp (-2) * (L ^ 2 / 4) := by ring
    have hSF_le : 2 * (S * F1) ≤ 25 * (Nat.factorial r : ℝ) * L := by
      have h1 : S * F1 ≤ ((10 / 9 : ℝ) * L) * (Nat.factorial r : ℝ) :=
        mul_le_mul hS_upper hF_le hF1_pos.le (by linarith)
      have : 0 ≤ (Nat.factorial r : ℝ) * L := by positivity
      linarith
    linarith
  have hw_ge2_nat : 2 ≤ inductiveW r s_half := by
    rw [inductiveW_def]
    exact Nat.le_floor hW_ge_two
  have hw_le : (inductiveW r s_half : ℝ) ≤ W_real := by
    rw [inductiveW_def]
    exact Nat.floor_le hW_nonneg
  have hw_gt : W_real - 1 < (inductiveW r s_half : ℝ) := by
    rw [inductiveW_def]
    have := Nat.lt_floor_add_one W_real
    linarith
  have hw_half : (1 / 2 : ℝ) * W_real ≤ (inductiveW r s_half : ℝ) := by linarith
  have hw_low : Real.exp (-2) / (10 * ε * S * F1) ≤ (inductiveW r s_half : ℝ) := by
    have hdiv_le :
        (Real.exp (-2) * (1 / (5 * ε))) / (S * F1) ≤ W_real :=
      div_le_div_of_nonneg_right hexp_lower hSF_pos.le
    have hrewrite :
        Real.exp (-2) / (10 * ε * S * F1) =
          (1 / 2 : ℝ) * ((Real.exp (-2) * (1 / (5 * ε))) / (S * F1)) := by ring
    linarith
  exact ⟨by omega, hw_le, hw_low⟩

private lemma inductiveKT_bounds {r k s_half : ℕ} {ε L : ℝ} (hr : 2 ≤ r)
    (hs : 1 ≤ s_half) (hε_pos : 0 < ε) (hε_le_one : ε ≤ 1) (hL100 : 100 ≤ L)
    (hS_pos : 0 < ((2 * s_half : ℕ) : ℝ))
    (hS_upper : ((2 * s_half : ℕ) : ℝ) ≤ (10 / 9 : ℝ) * L)
    (hk : (2 : ℝ) ^ r * (Nat.factorial r : ℝ) * ε⁻¹ * L ^ r ≤ (k : ℝ)) :
    let k₀ := inductiveK0 k r s_half
    let t := inductiveT k r s_half
    let S := ((2 * s_half : ℕ) : ℝ)
    (2 : ℝ) ^ (r - 1) * (Nat.factorial (r - 1) : ℝ) * ε⁻¹ * L ^ (r - 1) ≤ (k₀ : ℝ) ∧
    ε⁻¹ * L ^ (r - 1) ≤ (k₀ : ℝ) ∧
    (k : ℝ) / (2 * (r : ℝ) * S) ≤ (k₀ : ℝ) ∧
    (k₀ : ℝ) ≤ (k : ℝ) / ((r : ℝ) * S) ∧
    1 ≤ t ∧
    4 * r * s_half * t ≤ k ∧
    16 * s_half ≤ k ∧
    1 ≤ ε * (k : ℝ) ∧
    (3 / 8 : ℝ) * (k : ℝ) / S ≤ (r : ℝ) * (t : ℝ) ∧
    12 * S * (r : ℝ) * (Nat.factorial r : ℝ) <
      (3 / 2 : ℝ) * ε * (Nat.factorial (r - 1) : ℝ) * (k : ℝ) := by
  intro k₀ t S
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr1_add : (r - 1) + 1 = r := by omega
  have hfac_rec : (Nat.factorial r : ℝ) = (r : ℝ) * (Nat.factorial (r - 1) : ℝ) := by
    have hnat : Nat.factorial r = r * Nat.factorial (r - 1) := by
      conv_lhs => rw [← hr1_add, Nat.factorial_succ, hr1_add]
    exact_mod_cast hnat
  set B : ℝ := (2 : ℝ) ^ (r - 1) * (Nat.factorial (r - 1) : ℝ) * ε⁻¹ * L ^ (r - 1)
  have h2_rec : (2 : ℝ) ^ r = 2 * (2 : ℝ) ^ (r - 1) := by
    conv_lhs => rw [← hr1_add, pow_succ']
  have hL_rec : L ^ r = L * L ^ (r - 1) := by
    conv_lhs => rw [← hr1_add, pow_succ']
  have hk_eq_B :
      (2 : ℝ) ^ r * (Nat.factorial r : ℝ) * ε⁻¹ * L ^ r = 2 * (r : ℝ) * B * L := by
    rw [h2_rec, hfac_rec, hL_rec]
    ring
  have hε_inv_ge1 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε_pos).mpr hε_le_one
  have hL_pow_ge100 : 100 ≤ L ^ (r - 1) := by
    have hr1 : 1 ≤ r - 1 := by omega
    calc
      (100 : ℝ) = 100 ^ 1 := (pow_one 100).symm
      _ ≤ L ^ 1 := pow_le_pow_left₀ (by norm_num) hL100 1
      _ ≤ L ^ (r - 1) := pow_le_pow_right₀ (by linarith) hr1
  have hB_ge_core : ε⁻¹ * L ^ (r - 1) ≤ B := by
    have h2_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (r - 1) := one_le_pow₀ (by norm_num)
    have hF1_ge1 : (1 : ℝ) ≤ (Nat.factorial (r - 1) : ℝ) :=
      Nat.one_le_cast.mpr (Nat.factorial_pos _)
    have h1 : 1 ≤ (2 : ℝ) ^ (r - 1) * (Nat.factorial (r - 1) : ℝ) :=
      one_le_mul_of_one_le_of_one_le h2_ge1 hF1_ge1
    calc
      ε⁻¹ * L ^ (r - 1) = 1 * (ε⁻¹ * L ^ (r - 1)) := (one_mul _).symm
      _ ≤ ((2 : ℝ) ^ (r - 1) * (Nat.factorial (r - 1) : ℝ)) * (ε⁻¹ * L ^ (r - 1)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = B := by ring
  have hB_ge100 : 100 ≤ B := by
    have hcore100 : (100 : ℝ) ≤ ε⁻¹ * L ^ (r - 1) := by
      calc
        (100 : ℝ) = 1 * 100 := (one_mul _).symm
        _ ≤ ε⁻¹ * L ^ (r - 1) := mul_le_mul hε_inv_ge1 hL_pow_ge100 (by norm_num) (by positivity)
    linarith
  have hrS_pos : 0 < (r : ℝ) * S := mul_pos hr_pos hS_pos
  have hk_div_rS_ge : (9 / 5 : ℝ) * B ≤ (k : ℝ) / ((r : ℝ) * S) := by
    rw [le_div_iff₀ hrS_pos]
    have hmul : (9 / 5 : ℝ) * B * ((r : ℝ) * S) ≤
        (9 / 5 : ℝ) * B * ((r : ℝ) * ((10 / 9 : ℝ) * L)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact mul_le_mul_of_nonneg_left hS_upper hr_pos.le
    calc
      (9 / 5 : ℝ) * B * ((r : ℝ) * S)
        ≤ (9 / 5 : ℝ) * B * ((r : ℝ) * ((10 / 9 : ℝ) * L)) := hmul
      _ = 2 * (r : ℝ) * B * L := by ring
      _ = (2 : ℝ) ^ r * (Nat.factorial r : ℝ) * ε⁻¹ * L ^ r := hk_eq_B.symm
      _ ≤ (k : ℝ) := hk
  have h2rs_pos : 0 < 2 * r * s_half := Nat.mul_pos (by omega) hs
  have h2rs_cast : ((2 * r * s_half : ℕ) : ℝ) = (r : ℝ) * S := by
    dsimp only [S]
    push_cast
    ring
  have hk0_gt : (k : ℝ) / ((r : ℝ) * S) - 1 < (k₀ : ℝ) := by
    rw [show k₀ = k / (2 * r * s_half) from rfl, ← h2rs_cast]
    exact sub_one_lt_cast_div k (2 * r * s_half) h2rs_pos
  have hk0_le : (k₀ : ℝ) ≤ (k : ℝ) / ((r : ℝ) * S) := by
    rw [show k₀ = k / (2 * r * s_half) from rfl, ← h2rs_cast]
    exact cast_div_le k (2 * r * s_half) (by rw [h2rs_cast]; exact hrS_pos)
  have hk0_ge_B : B ≤ (k₀ : ℝ) := by linarith
  have hk0_ge_half : (k : ℝ) / (2 * (r : ℝ) * S) ≤ (k₀ : ℝ) := by
    have hrew : (k : ℝ) / (2 * (r : ℝ) * S) = (1 / 2 : ℝ) * ((k : ℝ) / ((r : ℝ) * S)) := by ring
    linarith
  have h4rs_pos : 0 < 4 * r * s_half := Nat.mul_pos (by omega) hs
  have h4rs_cast : ((4 * r * s_half : ℕ) : ℝ) = 2 * (r : ℝ) * S := by
    dsimp only [S]
    push_cast
    ring
  have ht_gt : (k : ℝ) / (2 * (r : ℝ) * S) - 1 < (t : ℝ) := by
    rw [show t = k / (4 * r * s_half) from rfl, ← h4rs_cast]
    exact sub_one_lt_cast_div k (4 * r * s_half) h4rs_pos
  have ht_ge2 : 2 ≤ t := by
    have hdiv_ge90 : 90 ≤ (k : ℝ) / (2 * (r : ℝ) * S) := by
      have hrew : (k : ℝ) / (2 * (r : ℝ) * S) = (1 / 2 : ℝ) * ((k : ℝ) / ((r : ℝ) * S)) := by ring
      linarith
    have ht_real : (2 : ℝ) ≤ (t : ℝ) := by linarith
    exact_mod_cast ht_real
  have ht_pos : 1 ≤ t := by omega
  have h4rst_le_k : 4 * r * s_half * t ≤ k := Nat.mul_div_le k (4 * r * s_half)
  have h16s_le_k : 16 * s_half ≤ k := by
    have hstep1 : 4 * 2 * s_half * 2 ≤ 4 * r * s_half * 2 :=
      Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right s_half (by omega))
    have hstep2 : 4 * r * s_half * 2 ≤ 4 * r * s_half * t :=
      Nat.mul_le_mul_left _ ht_ge2
    calc
      16 * s_half = 4 * 2 * s_half * 2 := by ring
      _ ≤ 4 * r * s_half * t := le_trans hstep1 hstep2
      _ ≤ k := h4rst_le_k
  have hrt_low : (3 / 8 : ℝ) * (k : ℝ) / S ≤ (r : ℝ) * (t : ℝ) := by
    have hmul_r := mul_lt_mul_of_pos_left ht_gt hr_pos
    have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
    have hcancel :
        (r : ℝ) * ((k : ℝ) / (2 * (r : ℝ) * S) - 1) =
          (1 / 2 : ℝ) * ((k : ℝ) / S) - (r : ℝ) := by
      field_simp
    have hkS_ge : 180 * (r : ℝ) ≤ (k : ℝ) / S := by
      have h180 : (180 : ℝ) ≤ (k : ℝ) / ((r : ℝ) * S) := by linarith
      have hmul180 := mul_le_mul_of_nonneg_left h180 hr_pos.le
      calc
        180 * (r : ℝ) = (r : ℝ) * 180 := mul_comm _ _
        _ ≤ (r : ℝ) * ((k : ℝ) / ((r : ℝ) * S)) := hmul180
        _ = (k : ℝ) / S := by field_simp
    have hrew : (3 / 8 : ℝ) * (k : ℝ) / S = (3 / 8 : ℝ) * ((k : ℝ) / S) := by ring
    linarith
  have hεk_ge : (2 : ℝ) ^ r * (Nat.factorial r : ℝ) * L ^ r ≤ ε * (k : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hk hε_pos.le
    have hε_ne : ε ≠ 0 := hε_pos.ne'
    have hlhs :
        ε * ((2 : ℝ) ^ r * (Nat.factorial r : ℝ) * ε⁻¹ * L ^ r) =
          (2 : ℝ) ^ r * (Nat.factorial r : ℝ) * L ^ r := by
      field_simp
    linarith
  have h1_le_εk : 1 ≤ ε * (k : ℝ) := by
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
    have hF : (1 : ℝ) ≤ (Nat.factorial r : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos _)
    have hLp : (1 : ℝ) ≤ L ^ r := one_le_pow₀ (by linarith)
    have hprod : (1 : ℝ) ≤ (2 : ℝ) ^ r * (Nat.factorial r : ℝ) * L ^ r :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h2 hF) hLp
    linarith
  have hk_special :
      12 * S * (r : ℝ) * (Nat.factorial r : ℝ) <
        (3 / 2 : ℝ) * ε * (Nat.factorial (r - 1) : ℝ) * (k : ℝ) := by
    have hr_le_pow : r ≤ 2 ^ (r - 1) := by
      have := @Nat.lt_two_pow_self (r - 1)
      omega
    have hr_le_powR : (r : ℝ) ≤ (2 : ℝ) ^ (r - 1) := by exact_mod_cast hr_le_pow
    have h2r_ge : 2 * (r : ℝ) ≤ (2 : ℝ) ^ r := by
      rw [h2_rec]
      linarith
    have hLr_ge : 100 * L ≤ L ^ r := by
      rw [hL_rec]
      have := mul_le_mul_of_nonneg_left hL_pow_ge100 (by linarith : 0 ≤ L)
      linarith
    have hF1_ge1 : (1 : ℝ) ≤ (Nat.factorial (r - 1) : ℝ) :=
      Nat.one_le_cast.mpr (Nat.factorial_pos _)
    have hfr_ge_r : (r : ℝ) ≤ (Nat.factorial r : ℝ) := by
      rw [hfac_rec]
      calc
        (r : ℝ) = (r : ℝ) * 1 := (mul_one _).symm
        _ ≤ (r : ℝ) * (Nat.factorial (r - 1) : ℝ) :=
            mul_le_mul_of_nonneg_left hF1_ge1 hr_pos.le
    have hεk_quad : 200 * (r : ℝ) ^ 2 * L ≤ ε * (k : ℝ) := by
      refine le_trans ?_ hεk_ge
      have hmul1 : (2 * (r : ℝ)) * (r : ℝ) ≤ (2 : ℝ) ^ r * (Nat.factorial r : ℝ) :=
        mul_le_mul h2r_ge hfr_ge_r hr_pos.le (by positivity)
      have hmul2 := mul_le_mul hmul1 hLr_ge (by linarith : 0 ≤ 100 * L) (by positivity)
      calc
        200 * (r : ℝ) ^ 2 * L = (2 * (r : ℝ)) * (r : ℝ) * (100 * L) := by ring
        _ ≤ (2 : ℝ) ^ r * (Nat.factorial r : ℝ) * L ^ r := hmul2
    have h8_lt : 8 * S * (r : ℝ) ^ 2 < ε * (k : ℝ) := by
      have hr2_pos : 0 < (r : ℝ) ^ 2 := by positivity
      have h8_le : 8 * S * (r : ℝ) ^ 2 ≤ (80 / 9 : ℝ) * (r : ℝ) ^ 2 * L := by
        have := mul_le_mul_of_nonneg_right hS_upper hr2_pos.le
        linarith
      have hstrict : (80 / 9 : ℝ) * (r : ℝ) ^ 2 * L < 200 * (r : ℝ) ^ 2 * L := by
        have : 0 < (r : ℝ) ^ 2 * L := mul_pos hr2_pos (by linarith)
        linarith
      linarith
    have hmul := mul_lt_mul_of_pos_left h8_lt
      (by positivity : 0 < (3 / 2 : ℝ) * (Nat.factorial (r - 1) : ℝ))
    calc
      12 * S * (r : ℝ) * (Nat.factorial r : ℝ)
        = (3 / 2 : ℝ) * (Nat.factorial (r - 1) : ℝ) * (8 * S * (r : ℝ) ^ 2) := by
            rw [hfac_rec]
            ring
      _ < (3 / 2 : ℝ) * (Nat.factorial (r - 1) : ℝ) * (ε * (k : ℝ)) := hmul
      _ = (3 / 2 : ℝ) * ε * (Nat.factorial (r - 1) : ℝ) * (k : ℝ) := by ring
  exact ⟨hk0_ge_B, le_trans hB_ge_core hk0_ge_B, hk0_ge_half, hk0_le, ht_pos, h4rst_le_k,
    h16s_le_k, h1_le_εk, hrt_low, hk_special⟩

private lemma inductiveM0_bounds {N_ind r s_half : ℕ} (hs : 1 ≤ s_half)
    (hN_ge : 2 * ((2 * s_half : ℕ) : ℝ) * (Nat.factorial (r - 1) : ℝ) ≤ (N_ind : ℝ)) :
    1 ≤ inductiveM0 N_ind r s_half ∧
    baseSize (inductiveM0 N_ind r s_half) r s_half ≤ N_ind ∧
    N_ind ≤ 2 * baseSize (inductiveM0 N_ind r s_half) r s_half := by
  set G : ℕ := (2 * s_half) * Nat.factorial (r - 1)
  have hG_pos : 0 < G := Nat.mul_pos (by omega) (Nat.factorial_pos _)
  have h2G_real : ((2 * G : ℕ) : ℝ) ≤ (N_ind : ℝ) := by
    have hcast : ((2 * G : ℕ) : ℝ) =
        2 * ((2 * s_half : ℕ) : ℝ) * (Nat.factorial (r - 1) : ℝ) := by
      dsimp only [G]
      push_cast
      ring
    linarith
  have h2G_nat : 2 * G ≤ N_ind := Nat.cast_le.mp h2G_real
  have hM0_ge2 : 2 ≤ inductiveM0 N_ind r s_half := by
    rw [inductiveM0_def]
    calc
      2 = (2 * G) / G := (Nat.mul_div_cancel 2 hG_pos).symm
      _ ≤ N_ind / G := Nat.div_le_div_right h2G_nat
  have hM0_pos : 1 ≤ inductiveM0 N_ind r s_half := by omega
  have hbase_eq : baseSize (inductiveM0 N_ind r s_half) r s_half = G * (N_ind / G) := by
    rw [baseSize_def, inductiveM0_def]
  have hbase_le : baseSize (inductiveM0 N_ind r s_half) r s_half ≤ N_ind := by
    rw [hbase_eq]
    exact Nat.mul_div_le N_ind G
  have hN_le_two_base : N_ind ≤ 2 * baseSize (inductiveM0 N_ind r s_half) r s_half := by
    have hdiv_mod : G * (N_ind / G) + N_ind % G = N_ind := Nat.div_add_mod N_ind G
    have hmod_lt : N_ind % G < G := Nat.mod_lt N_ind hG_pos
    have hG_le : G ≤ G * (N_ind / G) := by
      have : 1 ≤ N_ind / G := hM0_pos
      calc
        G = G * 1 := (Nat.mul_one G).symm
        _ ≤ G * (N_ind / G) := Nat.mul_le_mul_left G this
    rw [hbase_eq]
    omega
  exact ⟨hM0_pos, hbase_le, hN_le_two_base⟩

private lemma N_ind_ge_two_scale {r s_half k₀ N_ind : ℕ} {ε c_prev L : ℝ}
    (hr : 2 ≤ r) (hε_pos : 0 < ε) (hε_le_one : ε ≤ 1) (hc_prev : 0 < c_prev)
    (hε_c : ε ≤ c_prev / (10 * (2 : ℝ) ^ ((r - 1) ^ 2) * (Nat.factorial (r - 1) : ℝ)))
    (hL100 : 100 ≤ L) (hL_eq : L = Real.log (1 / (5 * ε)))
    (hS_upper : ((2 * s_half : ℕ) : ℝ) ≤ (10 / 9 : ℝ) * L)
    (hk0_ge : ε⁻¹ * L ^ (r - 1) ≤ (k₀ : ℝ))
    (hN_ind :
      c_prev * (k₀ : ℝ) ^ (r - 1) /
        (ε ^ (r - 2) * (Real.log (1 / ε)) ^ (Nat.choose r 2 - 1)) ≤ (N_ind : ℝ)) :
    2 * ((2 * s_half : ℕ) : ℝ) * (Nat.factorial (r - 1) : ℝ) ≤ (N_ind : ℝ) := by
  set L₁ : ℝ := Real.log (1 / ε)
  have h5ε_ne : 1 / (5 * ε) ≠ 0 := by positivity
  have hL1_eq : L₁ = Real.log 5 + L := by
    have hmul : (1 / ε : ℝ) = 5 * (1 / (5 * ε)) := by field_simp
    rw [show L₁ = Real.log (1 / ε) from rfl, hmul, Real.log_mul (by norm_num) h5ε_ne, ← hL_eq]
  have hlog5_pos : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hlog5_lt3 : Real.log 5 < 3 := log_five_lt_three
  have hL1_gt1 : 1 ≤ L₁ := by linarith
  have hL1_lt_2L : L₁ ≤ 2 * L := by linarith
  have hε_inv_ge1 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε_pos).mpr hε_le_one
  have hr1_sq_pos : 1 ≤ (r - 1) ^ 2 := by
    have : 1 ≤ r - 1 := by omega
    nlinarith
  have hL_pow_split : L ^ ((r - 1) ^ 2 - 1) * L = L ^ ((r - 1) ^ 2) := by
    rw [← pow_succ, Nat.sub_add_cancel hr1_sq_pos]
  have hk0_pow :
      ε⁻¹ * (L ^ ((r - 1) ^ 2 - 1) * L) ≤ (k₀ : ℝ) ^ (r - 1) := by
    have hbase_nonneg : 0 ≤ ε⁻¹ * L ^ (r - 1) := by positivity
    have hpow := pow_le_pow_left₀ hbase_nonneg hk0_ge (r - 1)
    rw [mul_pow, ← pow_mul, ← sq, ← hL_pow_split] at hpow
    have hr_sub : (r - 2) + 1 = r - 1 := by omega
    have hε_pow : ε⁻¹ ≤ (ε⁻¹) ^ (r - 1) := by
      conv_rhs => rw [← hr_sub, pow_succ]
      have h1 : (1 : ℝ) ≤ (ε⁻¹) ^ (r - 2) := one_le_pow₀ hε_inv_ge1
      calc
        ε⁻¹ = 1 * ε⁻¹ := (one_mul _).symm
        _ ≤ (ε⁻¹) ^ (r - 2) * ε⁻¹ := mul_le_mul_of_nonneg_right h1 (by positivity)
    refine le_trans ?_ hpow
    exact mul_le_mul_of_nonneg_right hε_pow (by positivity)
  have hden_pos : 0 < ε ^ (r - 2) * L₁ ^ (Nat.choose r 2 - 1) := by positivity
  have hden_le :
      ε ^ (r - 2) * L₁ ^ (Nat.choose r 2 - 1) ≤
        (2 : ℝ) ^ ((r - 1) ^ 2) * L ^ ((r - 1) ^ 2 - 1) := by
    have hε_pow_le1 : ε ^ (r - 2) ≤ 1 := pow_le_one₀ hε_pos.le hε_le_one
    have hL1_exp_le : L₁ ^ (Nat.choose r 2 - 1) ≤ L₁ ^ ((r - 1) ^ 2 - 1) :=
      pow_le_pow_right₀ hL1_gt1 (choose_two_sub_one_le hr)
    have hL1_2L : L₁ ^ ((r - 1) ^ 2 - 1) ≤ (2 * L) ^ ((r - 1) ^ 2 - 1) :=
      pow_le_pow_left₀ (by positivity) hL1_lt_2L _
    have h2_pow : (2 : ℝ) ^ ((r - 1) ^ 2 - 1) ≤ (2 : ℝ) ^ ((r - 1) ^ 2) :=
      pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ 1)
    calc
      ε ^ (r - 2) * L₁ ^ (Nat.choose r 2 - 1)
        ≤ 1 * L₁ ^ ((r - 1) ^ 2 - 1) :=
          mul_le_mul hε_pow_le1 hL1_exp_le (by positivity) zero_le_one
      _ ≤ (2 * L) ^ ((r - 1) ^ 2 - 1) := by simpa using hL1_2L
      _ = (2 : ℝ) ^ ((r - 1) ^ 2 - 1) * L ^ ((r - 1) ^ 2 - 1) := mul_pow 2 L _
      _ ≤ (2 : ℝ) ^ ((r - 1) ^ 2) * L ^ ((r - 1) ^ 2 - 1) :=
          mul_le_mul_of_nonneg_right h2_pow (by positivity)
  have hN_lower1 :
      (c_prev / (2 : ℝ) ^ ((r - 1) ^ 2)) * ε⁻¹ * L ≤ (N_ind : ℝ) := by
    refine le_trans ?_ hN_ind
    rw [le_div_iff₀ hden_pos]
    calc
      (c_prev / (2 : ℝ) ^ ((r - 1) ^ 2)) * ε⁻¹ * L *
          (ε ^ (r - 2) * L₁ ^ (Nat.choose r 2 - 1))
        ≤ (c_prev / (2 : ℝ) ^ ((r - 1) ^ 2)) * ε⁻¹ * L *
            ((2 : ℝ) ^ ((r - 1) ^ 2) * L ^ ((r - 1) ^ 2 - 1)) :=
            mul_le_mul_of_nonneg_left hden_le (by positivity)
      _ = c_prev * (ε⁻¹ * (L ^ ((r - 1) ^ 2 - 1) * L)) := by
            have h2ne : (2 : ℝ) ^ ((r - 1) ^ 2) ≠ 0 := by positivity
            field_simp
      _ ≤ c_prev * (k₀ : ℝ) ^ (r - 1) :=
            mul_le_mul_of_nonneg_left hk0_pow hc_prev.le
  have hc_eps :
      10 * (Nat.factorial (r - 1) : ℝ) ≤ (c_prev / (2 : ℝ) ^ ((r - 1) ^ 2)) * ε⁻¹ := by
    have hden_c_pos :
        0 < 10 * (2 : ℝ) ^ ((r - 1) ^ 2) * (Nat.factorial (r - 1) : ℝ) := by positivity
    have hmul :
        ε * (10 * (2 : ℝ) ^ ((r - 1) ^ 2) * (Nat.factorial (r - 1) : ℝ)) ≤ c_prev :=
      (le_div_iff₀ hden_c_pos).mp hε_c
    have hmul_inv := mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr hε_pos.le)
    have h2pos : 0 < (2 : ℝ) ^ ((r - 1) ^ 2) := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ h2pos]
    have hε_ne : ε ≠ 0 := hε_pos.ne'
    have hlhs :
        ε * (10 * (2 : ℝ) ^ ((r - 1) ^ 2) * (Nat.factorial (r - 1) : ℝ)) * ε⁻¹ =
          10 * (Nat.factorial (r - 1) : ℝ) * (2 : ℝ) ^ ((r - 1) ^ 2) := by
      field_simp
    linarith
  have hstep_S :
      2 * ((2 * s_half : ℕ) : ℝ) * (Nat.factorial (r - 1) : ℝ) ≤
        10 * (Nat.factorial (r - 1) : ℝ) * L := by
    have h1 := mul_le_mul_of_nonneg_right hS_upper
      (by positivity : 0 ≤ (Nat.factorial (r - 1) : ℝ))
    have h2 : 0 ≤ (Nat.factorial (r - 1) : ℝ) * L := by positivity
    linarith
  calc
    2 * ((2 * s_half : ℕ) : ℝ) * (Nat.factorial (r - 1) : ℝ)
      ≤ 10 * (Nat.factorial (r - 1) : ℝ) * L := hstep_S
    _ ≤ ((c_prev / (2 : ℝ) ^ ((r - 1) ^ 2)) * ε⁻¹) * L :=
        mul_le_mul_of_nonneg_right hc_eps (by linarith)
    _ ≤ (N_ind : ℝ) := hN_lower1

private lemma totalGridSize_binomial_lower {M₀ r s_half w t k k₀ N_ind : ℕ} {ε c_prev : ℝ}
    (hr : 2 ≤ r) (hε_pos : 0 < ε) (hc_prev : 0 < c_prev)
    (hL100 : 100 ≤ Real.log (1 / (5 * ε)))
    (hS_pos : 0 < ((2 * s_half : ℕ) : ℝ))
    (hS_upper : ((2 * s_half : ℕ) : ℝ) ≤ (10 / 9 : ℝ) * Real.log (1 / (5 * ε)))
    (hk0_ge_half : (k : ℝ) / (2 * (r : ℝ) * ((2 * s_half : ℕ) : ℝ)) ≤ (k₀ : ℝ))
    (hw_low :
      Real.exp (-2) /
        (10 * ε * ((2 * s_half : ℕ) : ℝ) * (Nat.factorial (r - 1) : ℝ)) ≤ (w : ℝ))
    (hrt_low : (3 / 8 : ℝ) * (k : ℝ) / ((2 * s_half : ℕ) : ℝ) ≤ (r : ℝ) * (t : ℝ))
    (hsum_low :
      (3 / 16 : ℝ) * ((2 * s_half : ℕ) : ℝ) * (N_ind : ℝ) ≤
        (sumBlockLen M₀ r s_half s_half : ℝ))
    (hN_ind :
      c_prev * (k₀ : ℝ) ^ (r - 1) /
        (ε ^ (r - 2) * (Real.log (1 / ε)) ^ (Nat.choose r 2 - 1)) ≤ (N_ind : ℝ)) :
    scaleCr r c_prev * (k : ℝ) ^ r /
      (ε ^ (r - 1) * (Real.log (1 / ε)) ^ (Nat.choose (r + 1) 2 - 1)) ≤
        (totalGridSize M₀ r s_half w t : ℝ) := by
  set S : ℝ := ((2 * s_half : ℕ) : ℝ)
  set L : ℝ := Real.log (1 / (5 * ε))
  set L₁ : ℝ := Real.log (1 / ε)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr1_add : (r - 1) + 1 = r := by omega
  have h5ε_ne : 1 / (5 * ε) ≠ 0 := by positivity
  have hL1_eq : L₁ = Real.log 5 + L := by
    have hmul : (1 / ε : ℝ) = 5 * (1 / (5 * ε)) := by field_simp
    rw [show L₁ = Real.log (1 / ε) from rfl, hmul, Real.log_mul (by norm_num) h5ε_ne]
  have hlog5_pos : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hL1_pos : 0 < L₁ := by linarith
  have hS_le_2L1 : S ≤ 2 * L₁ := by linarith
  have hSr_le : S ^ r ≤ (2 : ℝ) ^ r * L₁ ^ r := by
    calc
      S ^ r ≤ (2 * L₁) ^ r := pow_le_pow_left₀ hS_pos.le hS_le_2L1 r
      _ = (2 : ℝ) ^ r * L₁ ^ r := mul_pow 2 L₁ r
  have hchoose_eq : Nat.choose (r + 1) 2 - 1 = (Nat.choose r 2 - 1) + r :=
    (choose_succ_two_sub_one hr).symm
  have hL1_pow_split :
      L₁ ^ (Nat.choose (r + 1) 2 - 1) = L₁ ^ (Nat.choose r 2 - 1) * L₁ ^ r := by
    rw [hchoose_eq, pow_add]
  have hε_pow_split : ε ^ (r - 1) = ε * ε ^ (r - 2) := by
    have hr_sub : (r - 2) + 1 = r - 1 := by omega
    conv_lhs => rw [← hr_sub, pow_succ']
  have hk_pow_split : (k : ℝ) ^ r = (k : ℝ) * (k : ℝ) ^ (r - 1) := by
    conv_lhs => rw [← hr1_add, pow_succ']
  have hS_pow_split : S ^ r = S * S ^ (r - 1) := by
    conv_lhs => rw [← hr1_add, pow_succ']
  have hk0_pow_ge : ((k : ℝ) / (2 * (r : ℝ) * S)) ^ (r - 1) ≤ (k₀ : ℝ) ^ (r - 1) :=
    pow_le_pow_left₀ (by positivity) hk0_ge_half (r - 1)
  have hstep1 :
      scaleCr r c_prev * (k : ℝ) ^ r / (ε ^ (r - 1) * L₁ ^ (Nat.choose (r + 1) 2 - 1)) ≤
        (9 * Real.exp (-2) / (1280 * (Nat.factorial (r - 1) : ℝ))) *
          ((k : ℝ) / (ε * S)) *
          (c_prev * ((k : ℝ) / (2 * (r : ℝ) * S)) ^ (r - 1) /
            (ε ^ (r - 2) * L₁ ^ (Nat.choose r 2 - 1))) := by
    have h1 :
        scaleCr r c_prev * (k : ℝ) ^ r / (ε ^ (r - 1) * L₁ ^ (Nat.choose (r + 1) 2 - 1)) =
          (9 * Real.exp (-2) * c_prev * (k : ℝ) ^ r) /
            (1280 * (Nat.factorial (r - 1) : ℝ) * (2 * (r : ℝ)) ^ (r - 1) *
              ε ^ (r - 1) * L₁ ^ (Nat.choose r 2 - 1) * ((2 : ℝ) ^ r * L₁ ^ r)) := by
      dsimp only [scaleCr]
      rw [hL1_pow_split]
      ring
    have h2 :
        (9 * Real.exp (-2) * c_prev * (k : ℝ) ^ r) /
            (1280 * (Nat.factorial (r - 1) : ℝ) * (2 * (r : ℝ)) ^ (r - 1) *
              ε ^ (r - 1) * L₁ ^ (Nat.choose r 2 - 1) * S ^ r) =
          (9 * Real.exp (-2) / (1280 * (Nat.factorial (r - 1) : ℝ))) *
            ((k : ℝ) / (ε * S)) *
            (c_prev * ((k : ℝ) / (2 * (r : ℝ) * S)) ^ (r - 1) /
              (ε ^ (r - 2) * L₁ ^ (Nat.choose r 2 - 1))) := by
      rw [hk_pow_split, hε_pow_split, hS_pow_split, div_pow, mul_pow]
      ring
    rw [h1, ← h2]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    exact mul_le_mul_of_nonneg_left hSr_le (by positivity)
  have hstep2 :
      (9 * Real.exp (-2) / (1280 * (Nat.factorial (r - 1) : ℝ))) *
          ((k : ℝ) / (ε * S)) *
          (c_prev * ((k : ℝ) / (2 * (r : ℝ) * S)) ^ (r - 1) /
            (ε ^ (r - 2) * L₁ ^ (Nat.choose r 2 - 1))) ≤
        (9 * Real.exp (-2) / (1280 * (Nat.factorial (r - 1) : ℝ))) *
          ((k : ℝ) / (ε * S)) * (N_ind : ℝ) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine le_trans ?_ hN_ind
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hk0_pow_ge hc_prev.le) (by positivity)
  have hstep3 :
      (9 * Real.exp (-2) / (1280 * (Nat.factorial (r - 1) : ℝ))) *
          ((k : ℝ) / (ε * S)) * (N_ind : ℝ) =
        (Real.exp (-2) / (10 * ε * S * (Nat.factorial (r - 1) : ℝ))) *
          ((3 / 8 : ℝ) * (k : ℝ) / S) *
          ((3 / 16 : ℝ) * S * (N_ind : ℝ)) := by
    have hS_ne : S ≠ 0 := hS_pos.ne'
    field_simp
    ring
  have hstep4 :
      (Real.exp (-2) / (10 * ε * S * (Nat.factorial (r - 1) : ℝ))) *
          ((3 / 8 : ℝ) * (k : ℝ) / S) *
          ((3 / 16 : ℝ) * S * (N_ind : ℝ)) ≤
        (w : ℝ) * ((r : ℝ) * (t : ℝ)) * (sumBlockLen M₀ r s_half s_half : ℝ) := by
    have hmul1 :
        (Real.exp (-2) / (10 * ε * S * (Nat.factorial (r - 1) : ℝ))) *
            ((3 / 8 : ℝ) * (k : ℝ) / S) ≤
          (w : ℝ) * ((r : ℝ) * (t : ℝ)) :=
      mul_le_mul hw_low hrt_low (by positivity) (by positivity)
    exact mul_le_mul hmul1 hsum_low (by positivity) (by positivity)
  have htot_cast :
      (w : ℝ) * ((r : ℝ) * (t : ℝ)) * (sumBlockLen M₀ r s_half s_half : ℝ) =
        (totalGridSize M₀ r s_half w t : ℝ) := by
    rw [totalGridSize_def]
    push_cast
    ring
  linarith

/-- Inductive scale transitions and binomial-exponent lower-bound propagation:
given `2 ≤ r` and positive `(r - 1)`-color constants `ε₀_prev, c_prev > 0`, there exist
`ε₀, c_r > 0` with `ε₀ ≤ ε₀_prev` and `ε₀ < 1 / (2 * r)` such that for all `0 < ε ≤ ε₀` and all
`k` satisfying `2 ^ r * r! * ε⁻¹ * (log(1 / (5 * ε))) ^ r ≤ k`:
1. `k₀ = inductiveK0 k r (inductiveSHalf ε)` satisfies the `(r - 1)`-color length hypothesis
   `2 ^ (r - 1) * (r - 1)! * ε⁻¹ * (log(1 / (5 * ε))) ^ (r - 1) ≤ k₀`, and
2. for every `N_ind` satisfying the `(r - 1)`-color lower bound, setting
   `s_half = inductiveSHalf ε`, `w = inductiveW r s_half`, `t = inductiveT k r s_half`, and
   `M₀ = inductiveM0 N_ind r s_half` satisfies `baseSize M₀ r s_half ≤ N_ind`, all numerical
   side-conditions of the inductive coloring step, `1 ≤ totalGridSize M₀ r s_half w t`, and the
   `r`-color binomial-exponent lower bound. -/
theorem exists_inductive_scales {r : ℕ} (hr : 2 ≤ r) {ε₀_prev c_prev : ℝ}
    (hε₀_prev : 0 < ε₀_prev) (hc_prev : 0 < c_prev) :
    ∃ ε₀ c_r : ℝ, 0 < ε₀ ∧ ε₀ ≤ ε₀_prev ∧ ε₀ < 1 / (2 * (r : ℝ)) ∧ 0 < c_r ∧
      ∀ {ε : ℝ} {k : ℕ}, 0 < ε → ε ≤ ε₀ →
        (2 : ℝ) ^ r * (Nat.factorial r : ℝ) * ε⁻¹ *
          (Real.log (1 / (5 * ε))) ^ r ≤ (k : ℝ) →
        (2 : ℝ) ^ (r - 1) * (Nat.factorial (r - 1) : ℝ) * ε⁻¹ *
          (Real.log (1 / (5 * ε))) ^ (r - 1) ≤ (inductiveK0 k r (inductiveSHalf ε) : ℝ) ∧
        ∀ {N_ind : ℕ},
          c_prev * (inductiveK0 k r (inductiveSHalf ε) : ℝ) ^ (r - 1) /
            (ε ^ (r - 2) * (Real.log (1 / ε)) ^ (Nat.choose r 2 - 1)) ≤ (N_ind : ℝ) →
          let s_half := inductiveSHalf ε
          let w := inductiveW r s_half
          let t := inductiveT k r s_half
          let k₀ := inductiveK0 k r s_half
          let M₀ := inductiveM0 N_ind r s_half
          baseSize M₀ r s_half ≤ N_ind ∧
          1 ≤ M₀ ∧
          lcmThreshold ≤ s_half ∧
          7 ≤ s_half ∧
          1 ≤ w ∧
          1 ≤ t ∧
          16 * s_half ≤ k ∧
          1 ≤ ε * (k : ℝ) ∧
          4 * r * s_half * t ≤ k ∧
          (3 / 8 : ℝ) * (k : ℝ) / ((2 * s_half : ℕ) : ℝ) ≤ (r : ℝ) * (t : ℝ) ∧
          (w : ℝ) ≤ Real.exp ((9 / 10 : ℝ) * ((2 * s_half : ℕ) : ℝ)) /
            (((2 * s_half : ℕ) : ℝ) * (Nat.factorial (r - 1) : ℝ)) ∧
          Real.exp ((9 / 10 : ℝ) * ((2 * s_half : ℕ) : ℝ)) ≤ 1 / (5 * ε) ∧
          12 * ((2 * s_half : ℕ) : ℝ) * (r : ℝ) * (Nat.factorial r : ℝ) <
            (3 / 2 : ℝ) * ε * (Nat.factorial (r - 1) : ℝ) * (k : ℝ) ∧
          (k₀ : ℝ) ≤ (k : ℝ) / ((r : ℝ) * ((2 * s_half : ℕ) : ℝ)) ∧
          1 ≤ totalGridSize M₀ r s_half w t ∧
          c_r * (k : ℝ) ^ r /
            (ε ^ (r - 1) * (Real.log (1 / ε)) ^ (Nat.choose (r + 1) 2 - 1)) ≤
              (totalGridSize M₀ r s_half w t : ℝ) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hε₀_pos : 0 < scaleEps0 r ε₀_prev c_prev := by
    dsimp only [scaleEps0]
    exact lt_min (lt_min hε₀_prev (by positivity)) (lt_min (by positivity) (by positivity))
  have hε₀_le_prev : scaleEps0 r ε₀_prev c_prev ≤ ε₀_prev :=
    le_trans (min_le_left _ _) (min_le_left _ _)
  have hε₀_lt_2r : scaleEps0 r ε₀_prev c_prev < 1 / (2 * (r : ℝ)) := by
    have hle : scaleEps0 r ε₀_prev c_prev ≤ 1 / (4 * (r : ℝ)) :=
      le_trans (min_le_left _ _) (min_le_right _ _)
    have hlt : 1 / (4 * (r : ℝ)) < 1 / (2 * (r : ℝ)) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    exact lt_of_le_of_lt hle hlt
  have hc_r_pos : 0 < scaleCr r c_prev := by
    dsimp only [scaleCr]
    positivity
  refine ⟨scaleEps0 r ε₀_prev c_prev, scaleCr r c_prev, hε₀_pos, hε₀_le_prev, hε₀_lt_2r,
    hc_r_pos, ?_⟩
  intro ε k hε_pos hε_le hk
  have hε_exp : ε ≤ (1 / 5 : ℝ) * Real.exp (-scaleBL r) :=
    le_trans hε_le (le_trans (min_le_right _ _) (min_le_left _ _))
  have hε_c : ε ≤ c_prev / (10 * (2 : ℝ) ^ ((r - 1) ^ 2) * (Nat.factorial (r - 1) : ℝ)) :=
    le_trans hε_le (le_trans (min_le_right _ _) (min_le_right _ _))
  have hε_4r : ε ≤ 1 / (4 * (r : ℝ)) :=
    le_trans hε_le (le_trans (min_le_left _ _) (min_le_right _ _))
  have hε_le_one : ε ≤ 1 := by
    have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have h18 : 1 / (4 * (r : ℝ)) ≤ 1 / 8 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  obtain ⟨hL100, hL_fac, hlcm, h7, hS_lower, hS_upper, hexp_upper, hexp_lower⟩ :=
    inductiveSHalf_bounds hε_pos hε_exp
  have hS_pos : 0 < ((2 * inductiveSHalf ε : ℕ) : ℝ) := by linarith
  obtain ⟨hk0_ge_B, hk0_core, hk0_ge_half, hk0_le, ht_pos, h4rst_le_k, h16s_le_k, h1_le_εk,
      hrt_low, hk_special⟩ :=
    inductiveKT_bounds hr (by omega : 1 ≤ inductiveSHalf ε) hε_pos hε_le_one hL100 hS_pos
      hS_upper hk
  refine ⟨hk0_ge_B, ?_⟩
  intro N_ind hN_ind
  dsimp only
  have hexp_L : Real.exp (Real.log (1 / (5 * ε))) = 1 / (5 * ε) :=
    Real.exp_log (by positivity)
  obtain ⟨hw_pos, hw_le, hw_low⟩ :=
    inductiveW_bounds hL100 hL_fac hexp_L hS_pos hS_upper hexp_lower
  have hN_ge_2scale :
      2 * ((2 * inductiveSHalf ε : ℕ) : ℝ) * (Nat.factorial (r - 1) : ℝ) ≤ (N_ind : ℝ) :=
    N_ind_ge_two_scale hr hε_pos hε_le_one hc_prev hε_c hL100 rfl hS_upper hk0_core hN_ind
  obtain ⟨hM0_pos, hbase_le, hN_le_two_base⟩ :=
    inductiveM0_bounds (by omega : 1 ≤ inductiveSHalf ε) hN_ge_2scale
  have hsum_pos :
      1 ≤ sumBlockLen (inductiveM0 N_ind r (inductiveSHalf ε)) r
        (inductiveSHalf ε) (inductiveSHalf ε) := by
    have hfull := two_mul_sumBlockLen_full (inductiveM0 N_ind r (inductiveSHalf ε)) r
      (inductiveSHalf ε)
    have hrhs_pos :
        0 < inductiveSHalf ε * (3 * inductiveSHalf ε + 1) * Nat.factorial (r - 1) *
          inductiveM0 N_ind r (inductiveSHalf ε) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.factorial_pos _)) hM0_pos
    omega
  have htot_pos :
      1 ≤ totalGridSize (inductiveM0 N_ind r (inductiveSHalf ε)) r (inductiveSHalf ε)
        (inductiveW r (inductiveSHalf ε)) (inductiveT k r (inductiveSHalf ε)) := by
    rw [totalGridSize_def]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hw_pos) ht_pos) hsum_pos
  have hsum_low := sumBlockLen_real_lower hN_le_two_base
  have htot_low := totalGridSize_binomial_lower hr hε_pos hc_prev hL100 hS_pos hS_upper
    hk0_ge_half hw_low hrt_low hsum_low hN_ind
  exact ⟨hbase_le, hM0_pos, hlcm, h7, hw_pos, ht_pos, h16s_le_k, h1_le_εk, h4rst_le_k, hrt_low,
    hw_le, hexp_upper, hk_special, hk0_le, htot_pos, htot_low⟩

end Papers.arxiv_2102_04651
