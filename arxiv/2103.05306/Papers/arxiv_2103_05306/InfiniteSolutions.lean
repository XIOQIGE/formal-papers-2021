module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josep M. Brunat, Joan-Carles Lario, "A
   problem on concatenated integers", arXiv:2103.05306 (v1), https://arxiv.org/abs/2103.05306v1.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_05306.Concatenation
public import Papers.arxiv_2103_05306.PellSolutions
public import Papers.arxiv_2103_05306.ExplicitAsymptotics

import Mathlib.Data.Nat.Nth
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Infinitude of Concatenating Solutions and Main Conclusion

This module formalizes Sections 3 and 4 of Josep M. Brunat and Joan-Carles Lario,
*A problem on concatenated integers* (`arXiv:2103.05306v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2103.05306».solSet_add_one_ne_ten_pow`: **Proposition 5** (`\label{no power 10}`),
  showing that for every $(x, y) \in \mathcal{S}$ and every $\beta \ge 1$, neither $x + 1$ nor
  $y + 1$ is a power $10^\beta$.
- `Papers.«arxiv-2103.05306».solSet_delta_add_one`,
  `Papers.«arxiv-2103.05306».solSet_delta_eq_or_succ`, and
  `Papers.«arxiv-2103.05306».concatSolSet_eq_delta_eq`: **Corollary 1** (`\label{coro}`),
  showing $\delta(x) = \delta(x + 1)$, $\delta(y) = \delta(y + 1)$,
  $\delta(x) \in \{\delta(y), \delta(y) + 1\}$, and
  $\mathcal{C} = \{(x, y) \in \mathcal{S} : \delta(x) = \delta(y) + 1\}$.
- `Papers.«arxiv-2103.05306».phiReal_bounds`, `Papers.«arxiv-2103.05306».phiReal_sq_bounds`,
  `Papers.«arxiv-2103.05306».delta_mul_phiReal_bounds`,
  `Papers.«arxiv-2103.05306».delta_mul_phiReal_sq_bounds`,
  `Papers.«arxiv-2103.05306».delta_solX_eq_delta_lead`, and
  `Papers.«arxiv-2103.05306».delta_solY_eq_delta_lead`: the two Remarks (`\label{fites g}`)
  bounding $\delta(x\varphi)$ and $\delta(x\varphi^2)$ and identifying $\delta(x_{3n+k})$ and
  $\delta(y_{3n+k})$ with $\delta(A_k\sqrt{10}\varphi^n)$ and $\delta(A_k\varphi^n)$.
- `Papers.«arxiv-2103.05306».concatSolSet_step_three`,
  `Papers.«arxiv-2103.05306».not_three_consecutive_not_mem_concatSolSet`, and
  `Papers.«arxiv-2103.05306».concatSolSet_infinite`: **Proposition 6** (`\label{C infinite}`),
  proving that none of the three subsequences $(x_{3n+k}, y_{3n+k})$ has three consecutive
  terms outside $\mathcal{C}$, and hence $\mathcal{C}$ is infinite.
- `Papers.«arxiv-2103.05306».concat_ratio_sol_iff_mem_concatSolSet` and
  `Papers.«arxiv-2103.05306».exists_strictMono_concatSol_subseq`: complete resolution of the
  WhatsApp concatenation problem (Section 4), characterizing all solutions $x > y \ge 1$ as the
  infinite set $\mathcal{C}$ whose ratios $(y + 1)/(x + 1)$ strictly decrease to $1/\sqrt{10}$.

## Source correspondence

- `main.tex`, Sections 3–4 (`\label{no power 10}`, `\label{coro}`,
  `\label{fites g}`, `\label{C infinite}`), lines 579–745.
-/

@[expose] public section

namespace Papers.arxiv_2103_05306

open Filter Topology

/-! ### Modular periodicity of `(solX n, solY n)` -/

private lemma solSeq_zmod_nine_step :
    ∀ n : ℕ, 1 ≤ n →
      ((solX (n + 9) : ZMod 9), (solY (n + 9) : ZMod 9)) =
        ((solX n : ZMod 9), (solY n : ZMod 9))
  | 0, h => by omega
  | 1, _ => by decide
  | 2, _ => by decide
  | 3, _ => by decide
  | m + 4, _ => by
      have hm1 : 1 ≤ m + 1 := by omega
      have hm9 : 1 ≤ m + 1 + 9 := by omega
      obtain ⟨ihx, ihy⟩ := Prod.mk.inj (solSeq_zmod_nine_step (m + 1) hm1)
      have ha : m + 4 + 9 = (m + 1 + 9) + 3 := by omega
      have hb : m + 4 = (m + 1) + 3 := by omega
      simp only [ha, hb, solX_add_three hm9, solY_add_three hm9,
        solX_add_three hm1, solY_add_three hm1,
        Int.cast_add, Int.cast_mul, Int.cast_ofNat, ihx, ihy]

private lemma solSeq_zmod_nine_add_mul (r : ℕ) (hr : 1 ≤ r) :
    ∀ q : ℕ,
      ((solX (9 * q + r) : ZMod 9), (solY (9 * q + r) : ZMod 9)) =
        ((solX r : ZMod 9), (solY r : ZMod 9))
  | 0 => by simp
  | q + 1 => by
      rw [show 9 * (q + 1) + r = (9 * q + r) + 9 by omega,
        solSeq_zmod_nine_step (9 * q + r) (by omega),
        solSeq_zmod_nine_add_mul r hr q]

private lemma solSeq_zmod_nine_mod {n : ℕ} (hn : 1 ≤ n) :
    ((solX n : ZMod 9), (solY n : ZMod 9)) =
      ((solX ((n - 1) % 9 + 1) : ZMod 9), (solY ((n - 1) % 9 + 1) : ZMod 9)) := by
  have hn_eq : n = 9 * ((n - 1) / 9) + ((n - 1) % 9 + 1) := by omega
  conv_lhs => rw [hn_eq]
  exact solSeq_zmod_nine_add_mul ((n - 1) % 9 + 1) (by omega) ((n - 1) / 9)

private lemma solSeq_zmod_ten_step :
    ∀ n : ℕ, 1 ≤ n →
      ((solX (n + 30) : ZMod 10), (solY (n + 30) : ZMod 10)) =
        ((solX n : ZMod 10), (solY n : ZMod 10))
  | 0, h => by omega
  | 1, _ => by decide
  | 2, _ => by decide
  | 3, _ => by decide
  | m + 4, _ => by
      have hm1 : 1 ≤ m + 1 := by omega
      have hm30 : 1 ≤ m + 1 + 30 := by omega
      obtain ⟨ihx, ihy⟩ := Prod.mk.inj (solSeq_zmod_ten_step (m + 1) hm1)
      have ha : m + 4 + 30 = (m + 1 + 30) + 3 := by omega
      have hb : m + 4 = (m + 1) + 3 := by omega
      simp only [ha, hb, solX_add_three hm30, solY_add_three hm30,
        solX_add_three hm1, solY_add_three hm1,
        Int.cast_add, Int.cast_mul, Int.cast_ofNat, ihx, ihy]

private lemma solSeq_zmod_ten_add_mul (r : ℕ) (hr : 1 ≤ r) :
    ∀ q : ℕ,
      ((solX (30 * q + r) : ZMod 10), (solY (30 * q + r) : ZMod 10)) =
        ((solX r : ZMod 10), (solY r : ZMod 10))
  | 0 => by simp
  | q + 1 => by
      rw [show 30 * (q + 1) + r = (30 * q + r) + 30 by omega,
        solSeq_zmod_ten_step (30 * q + r) (by omega),
        solSeq_zmod_ten_add_mul r hr q]

private lemma solSeq_zmod_ten_mod {n : ℕ} (hn : 1 ≤ n) :
    ((solX n : ZMod 10), (solY n : ZMod 10)) =
      ((solX ((n - 1) % 30 + 1) : ZMod 10), (solY ((n - 1) % 30 + 1) : ZMod 10)) := by
  have hn_eq : n = 30 * ((n - 1) / 30) + ((n - 1) % 30 + 1) := by omega
  conv_lhs => rw [hn_eq]
  exact solSeq_zmod_ten_add_mul ((n - 1) % 30 + 1) (by omega) ((n - 1) / 30)

private lemma solSeq_zmod_thirtySeven_step :
    ∀ n : ℕ, 1 ≤ n →
      ((solX (n + 18) : ZMod 37), (solY (n + 18) : ZMod 37)) =
        ((solX n : ZMod 37), (solY n : ZMod 37))
  | 0, h => by omega
  | 1, _ => by decide
  | 2, _ => by decide
  | 3, _ => by decide
  | m + 4, _ => by
      have hm1 : 1 ≤ m + 1 := by omega
      have hm18 : 1 ≤ m + 1 + 18 := by omega
      obtain ⟨ihx, ihy⟩ := Prod.mk.inj (solSeq_zmod_thirtySeven_step (m + 1) hm1)
      have ha : m + 4 + 18 = (m + 1 + 18) + 3 := by omega
      have hb : m + 4 = (m + 1) + 3 := by omega
      simp only [ha, hb, solX_add_three hm18, solY_add_three hm18,
        solX_add_three hm1, solY_add_three hm1,
        Int.cast_add, Int.cast_mul, Int.cast_ofNat, ihx, ihy]

private lemma solSeq_zmod_thirtySeven_add_mul (r : ℕ) (hr : 1 ≤ r) :
    ∀ q : ℕ,
      ((solX (18 * q + r) : ZMod 37), (solY (18 * q + r) : ZMod 37)) =
        ((solX r : ZMod 37), (solY r : ZMod 37))
  | 0 => by simp
  | q + 1 => by
      rw [show 18 * (q + 1) + r = (18 * q + r) + 18 by omega,
        solSeq_zmod_thirtySeven_step (18 * q + r) (by omega),
        solSeq_zmod_thirtySeven_add_mul r hr q]

private lemma solSeq_zmod_thirtySeven_mod {n : ℕ} (hn : 1 ≤ n) :
    ((solX n : ZMod 37), (solY n : ZMod 37)) =
      ((solX ((n - 1) % 18 + 1) : ZMod 37), (solY ((n - 1) % 18 + 1) : ZMod 37)) := by
  have hn_eq : n = 18 * ((n - 1) / 18) + ((n - 1) % 18 + 1) := by omega
  conv_lhs => rw [hn_eq]
  exact solSeq_zmod_thirtySeven_add_mul ((n - 1) % 18 + 1) (by omega) ((n - 1) / 18)

/-! ### Non-occurrence of $10^\beta - 1$ in $\mathcal{S}$ (Proposition 5) -/

private lemma solY_add_one_ne_ten_pow {n : ℕ} (hn : 1 ≤ n) (β : ℕ) (hβ : 1 ≤ β) :
    solY n + 1 ≠ (10 : ℤ) ^ β := by
  intro heq
  have hmod9 : n % 3 = 0 ∨ n % 3 = 2 := by
    have hz9 : ((solY n + 1 : ℤ) : ZMod 9) = (((10 : ℤ) ^ β : ℤ) : ZMod 9) :=
      congrArg Int.cast heq
    have h10_9 : ((10 : ℤ) : ZMod 9) = 1 := by decide
    rw [Int.cast_add, Int.cast_one, Int.cast_pow, h10_9, one_pow] at hz9
    have hy9 : (solY ((n - 1) % 9 + 1) : ZMod 9) + 1 = 1 := by
      have hper := congrArg Prod.snd (solSeq_zmod_nine_mod hn)
      dsimp only at hper
      rw [← hper]
      exact hz9
    set r := (n - 1) % 9 + 1
    have hr1 : 1 ≤ r := by omega
    have hr9 : r ≤ 9 := by omega
    interval_cases h_r : r <;>
      first
      | exact absurd hy9 (by decide)
      | omega
  have hmod10 : n % 3 = 1 := by
    have hz10 : ((solY n + 1 : ℤ) : ZMod 10) = (((10 : ℤ) ^ β : ℤ) : ZMod 10) :=
      congrArg Int.cast heq
    have h10_10 : ((10 : ℤ) : ZMod 10) = 0 := by decide
    rw [Int.cast_add, Int.cast_one, Int.cast_pow, h10_10, zero_pow (by omega)] at hz10
    have hy10 : (solY ((n - 1) % 30 + 1) : ZMod 10) + 1 = 0 := by
      have hper := congrArg Prod.snd (solSeq_zmod_ten_mod hn)
      dsimp only at hper
      rw [← hper]
      exact hz10
    set r := (n - 1) % 30 + 1
    have hr1 : 1 ≤ r := by omega
    have hr30 : r ≤ 30 := by omega
    interval_cases h_r : r <;>
      first
      | exact absurd hy10 (by decide)
      | omega
  omega

private lemma zmod7_ten_pow_mod_six (m : ℕ) : (10 : ZMod 7) ^ m = (10 : ZMod 7) ^ (m % 6) := by
  conv_lhs => rw [← Nat.mod_add_div m 6]
  rw [pow_add, pow_mul, show (10 : ZMod 7) ^ 6 = 1 by decide, one_pow, mul_one]

private lemma zmod13_ten_pow_mod_six (m : ℕ) : (10 : ZMod 13) ^ m = (10 : ZMod 13) ^ (m % 6) := by
  conv_lhs => rw [← Nat.mod_add_div m 6]
  rw [pow_add, pow_mul, show (10 : ZMod 13) ^ 6 = 1 by decide, one_pow, mul_one]

private lemma zmod37_ten_pow_mod_three (m : ℕ) :
    (10 : ZMod 37) ^ m = (10 : ZMod 37) ^ (m % 3) := by
  conv_lhs => rw [← Nat.mod_add_div m 3]
  rw [pow_add, pow_mul, show (10 : ZMod 37) ^ 3 = 1 by decide, one_pow, mul_one]

private lemma solX_add_one_ne_ten_pow {n : ℕ} (hn : 1 ≤ n) (β : ℕ) (hβ : 1 ≤ β) :
    solX n + 1 ≠ (10 : ℤ) ^ β := by
  intro heq
  have hn_odd : n % 2 = 1 := by
    have hz10 : ((solX n + 1 : ℤ) : ZMod 10) = (((10 : ℤ) ^ β : ℤ) : ZMod 10) :=
      congrArg Int.cast heq
    have h10_10 : ((10 : ℤ) : ZMod 10) = 0 := by decide
    rw [Int.cast_add, Int.cast_one, Int.cast_pow, h10_10, zero_pow (by omega)] at hz10
    have hx10 : (solX ((n - 1) % 30 + 1) : ZMod 10) + 1 = 0 := by
      have hper := congrArg Prod.fst (solSeq_zmod_ten_mod hn)
      dsimp only at hper
      rw [← hper]
      exact hz10
    set r := (n - 1) % 30 + 1
    have hr1 : 1 ≤ r := by omega
    have hr30 : r ≤ 30 := by omega
    interval_cases h_r : r <;>
      first
      | exact absurd hx10 (by decide)
      | omega
  have hmem := solSeq_mem_solSet hn
  rw [mem_solSet_iff] at hmem
  have hdioph : solX n * (solX n + 1) = 10 * solY n * (solY n + 1) := hmem.2.2
  have hx_val : solX n = (10 : ℤ) ^ β - 1 := by omega
  have hpow_split : (10 : ℤ) ^ β = 10 * (10 : ℤ) ^ (β - 1) := by
    rw [← pow_succ', show β - 1 + 1 = β by omega]
  have hy_prod : ((10 : ℤ) ^ β - 1) * (10 : ℤ) ^ (β - 1) = solY n * (solY n + 1) := by
    have hcancel : 10 * (((10 : ℤ) ^ β - 1) * (10 : ℤ) ^ (β - 1)) =
        10 * (solY n * (solY n + 1)) := by
      calc 10 * (((10 : ℤ) ^ β - 1) * (10 : ℤ) ^ (β - 1))
          = ((10 : ℤ) ^ β - 1) * (10 * (10 : ℤ) ^ (β - 1)) := by ring
        _ = solX n * (solX n + 1) := by rw [← hpow_split, ← hx_val, ← heq]
        _ = 10 * solY n * (solY n + 1) := hdioph
        _ = 10 * (solY n * (solY n + 1)) := by ring
    linarith
  have hsq : (2 * solY n + 1) ^ 2 =
      4 * (10 : ℤ) ^ (2 * β - 1) - 4 * (10 : ℤ) ^ (β - 1) + 1 := by
    have h2b : (10 : ℤ) ^ (2 * β - 1) = (10 : ℤ) ^ β * (10 : ℤ) ^ (β - 1) := by
      rw [← pow_add]; congr 1; omega
    rw [h2b]
    linear_combination -4 * hy_prod
  have hbeta6 : β % 6 = 0 := by
    have hnot234 : β % 6 ≠ 2 ∧ β % 6 ≠ 3 ∧ β % 6 ≠ 4 := by
      have hz7 := congrArg (Int.cast : ℤ → ZMod 7) hsq
      push_cast at hz7
      rw [zmod7_ten_pow_mod_six (2 * β - 1), zmod7_ten_pow_mod_six (β - 1)] at hz7
      have he1 : (2 * β - 1) % 6 = (2 * (β % 6) + 5) % 6 := by omega
      have he2 : (β - 1) % 6 = (β % 6 + 5) % 6 := by omega
      rw [he1, he2] at hz7
      set r := β % 6
      have hr6 : r < 6 := Nat.mod_lt β (by decide)
      set u : ZMod 7 := 2 * (solY n : ZMod 7) + 1
      interval_cases r
      · refine ⟨by decide, by decide, by decide⟩
      · refine ⟨by decide, by decide, by decide⟩
      · exfalso
        exact (by decide : ∀ x : ZMod 7,
          x ^ 2 ≠ 4 * (10 : ZMod 7) ^ ((2 * 2 + 5) % 6) -
            4 * (10 : ZMod 7) ^ ((2 + 5) % 6) + 1) u hz7
      · exfalso
        exact (by decide : ∀ x : ZMod 7,
          x ^ 2 ≠ 4 * (10 : ZMod 7) ^ ((2 * 3 + 5) % 6) -
            4 * (10 : ZMod 7) ^ ((3 + 5) % 6) + 1) u hz7
      · exfalso
        exact (by decide : ∀ x : ZMod 7,
          x ^ 2 ≠ 4 * (10 : ZMod 7) ^ ((2 * 4 + 5) % 6) -
            4 * (10 : ZMod 7) ^ ((4 + 5) % 6) + 1) u hz7
      · refine ⟨by decide, by decide, by decide⟩
    have hnot15 : β % 6 ≠ 1 ∧ β % 6 ≠ 5 := by
      have hz13 := congrArg (Int.cast : ℤ → ZMod 13) hsq
      push_cast at hz13
      rw [zmod13_ten_pow_mod_six (2 * β - 1), zmod13_ten_pow_mod_six (β - 1)] at hz13
      have he1 : (2 * β - 1) % 6 = (2 * (β % 6) + 5) % 6 := by omega
      have he2 : (β - 1) % 6 = (β % 6 + 5) % 6 := by omega
      rw [he1, he2] at hz13
      set r := β % 6
      have hr6 : r < 6 := Nat.mod_lt β (by decide)
      set u : ZMod 13 := 2 * (solY n : ZMod 13) + 1
      interval_cases r
      · refine ⟨by decide, by decide⟩
      · exfalso
        exact (by decide : ∀ x : ZMod 13,
          x ^ 2 ≠ 4 * (10 : ZMod 13) ^ ((2 * 1 + 5) % 6) -
            4 * (10 : ZMod 13) ^ ((1 + 5) % 6) + 1) u hz13
      · refine ⟨by decide, by decide⟩
      · refine ⟨by decide, by decide⟩
      · refine ⟨by decide, by decide⟩
      · exfalso
        exact (by decide : ∀ x : ZMod 13,
          x ^ 2 ≠ 4 * (10 : ZMod 13) ^ ((2 * 5 + 5) % 6) -
            4 * (10 : ZMod 13) ^ ((5 + 5) % 6) + 1) u hz13
    omega
  have hmod9 : n % 9 = 0 := by
    have hz9 : ((solX n + 1 : ℤ) : ZMod 9) = (((10 : ℤ) ^ β : ℤ) : ZMod 9) :=
      congrArg Int.cast heq
    have h10_9 : ((10 : ℤ) : ZMod 9) = 1 := by decide
    rw [Int.cast_add, Int.cast_one, Int.cast_pow, h10_9, one_pow] at hz9
    have hx9 : (solX ((n - 1) % 9 + 1) : ZMod 9) + 1 = 1 := by
      have hper := congrArg Prod.fst (solSeq_zmod_nine_mod hn)
      dsimp only at hper
      rw [← hper]
      exact hz9
    set r := (n - 1) % 9 + 1
    have hr1 : 1 ≤ r := by omega
    have hr9 : r ≤ 9 := by omega
    interval_cases h_r : r <;>
      first
      | exact absurd hx9 (by decide)
      | omega
  have hmod37 : n % 18 = 8 ∨ n % 18 = 17 ∨ n % 18 = 0 := by
    have hz37 : ((solX n + 1 : ℤ) : ZMod 37) = (((10 : ℤ) ^ β : ℤ) : ZMod 37) :=
      congrArg Int.cast heq
    push_cast at hz37
    rw [zmod37_ten_pow_mod_three β, show β % 3 = 0 by omega, pow_zero] at hz37
    have hx37 : (solX ((n - 1) % 18 + 1) : ZMod 37) + 1 = 1 := by
      have hper := congrArg Prod.fst (solSeq_zmod_thirtySeven_mod hn)
      dsimp only at hper
      rw [← hper]
      exact hz37
    set r := (n - 1) % 18 + 1
    have hr1 : 1 ≤ r := by omega
    have hr18 : r ≤ 18 := by omega
    interval_cases h_r : r <;>
      first
      | exact absurd hx37 (by decide)
      | omega
  omega

/-- **Proposition 5** (`\label{no power 10}`): If $(x, y) \in \mathcal{S}$, then
$x + 1 \ne 10^\beta$ and $y + 1 \ne 10^\beta$ for all $\beta \ge 1$. -/
theorem solSet_add_one_ne_ten_pow {x y : ℤ} (hxy : (x, y) ∈ solSet) {β : ℕ} (hβ : 1 ≤ β) :
    x + 1 ≠ (10 : ℤ) ^ β ∧ y + 1 ≠ (10 : ℤ) ^ β := by
  rw [solSet_eq_range_solSeq] at hxy
  obtain ⟨n, hn, hp⟩ := hxy
  have hx : x = solX n := (congrArg Prod.fst hp).trans (solX_def n).symm
  have hy : y = solY n := (congrArg Prod.snd hp).trans (solY_def n).symm
  rw [hx, hy]
  exact ⟨solX_add_one_ne_ten_pow hn β hβ, solY_add_one_ne_ten_pow hn β hβ⟩

/-! ### Digit-length consequences for $\mathcal{S}$ and $\mathcal{C}$ (Corollary 1) -/

private lemma delta_int_eq_delta_add_one_of_ne_ten_pow {z : ℤ} (hz : 1 ≤ z)
    (hne : ∀ β : ℕ, 1 ≤ β → z + 1 ≠ (10 : ℤ) ^ β) :
    delta (z : ℝ) = delta ((z + 1 : ℤ) : ℝ) := by
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < z)
  have hz1_pos : (0 : ℝ) < ((z + 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < z + 1)
  set β : ℤ := delta (z : ℝ)
  have hβ_nonneg : 0 ≤ β := by
    have h0 : delta ((1 : ℤ) : ℝ) ≤ delta (z : ℝ) :=
      delta_mono (by norm_num) (by exact_mod_cast hz)
    have hd1 : delta ((1 : ℤ) : ℝ) = 0 := by
      rw [delta_eq_iff (by norm_num) 0]
      norm_num
    linarith
  obtain ⟨β', hβ'⟩ := Int.eq_ofNat_of_zero_le hβ_nonneg
  have hbounds := (delta_eq_iff hz_pos (β' : ℤ)).mp hβ'
  have hlow : (10 : ℤ) ^ β' ≤ z := by exact_mod_cast hbounds.1
  have hhigh : z < (10 : ℤ) ^ (β' + 1) := by
    have h1 : (z : ℝ) < ((10 : ℤ) ^ (β' + 1) : ℤ) := by
      push_cast; exact hbounds.2
    exact_mod_cast h1
  have hne1 : z + 1 ≠ (10 : ℤ) ^ (β' + 1) := hne (β' + 1) (by omega)
  have hstrict : z + 1 < (10 : ℤ) ^ (β' + 1) := by omega
  rw [hβ']
  symm
  rw [delta_eq_iff hz1_pos (β' : ℤ)]
  refine ⟨?_, ?_⟩
  · exact_mod_cast (by omega : (10 : ℤ) ^ β' ≤ z + 1)
  · exact_mod_cast hstrict

/-- **Corollary 1 (i)** (`\label{coro}`): For $(x, y) \in \mathcal{S}$,
$\delta(x) = \delta(x + 1)$ and $\delta(y) = \delta(y + 1)$. -/
theorem solSet_delta_add_one {x y : ℤ} (hxy : (x, y) ∈ solSet) :
    delta (x : ℝ) = delta ((x + 1 : ℤ) : ℝ) ∧
      delta (y : ℝ) = delta ((y + 1 : ℤ) : ℝ) := by
  have hmem := mem_solSet_iff.mp hxy
  refine ⟨delta_int_eq_delta_add_one_of_ne_ten_pow (by omega) fun β hβ ↦
    (solSet_add_one_ne_ten_pow hxy hβ).1, ?_⟩
  exact delta_int_eq_delta_add_one_of_ne_ten_pow hmem.1 fun β hβ ↦
    (solSet_add_one_ne_ten_pow hxy hβ).2

/-- **Corollary 1 (ii)** (`\label{coro}`): For $(x, y) \in \mathcal{S}$,
$\delta(x) = \delta(y)$ or $\delta(x) = \delta(y) + 1$. -/
theorem solSet_delta_eq_or_succ {x y : ℤ} (hxy : (x, y) ∈ solSet) :
    delta (x : ℝ) = delta (y : ℝ) ∨ delta (x : ℝ) = delta (y : ℝ) + 1 := by
  obtain ⟨hy1, hyx, hdioph⟩ := mem_solSet_iff.mp hxy
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < x)
  have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < y)
  have hx1_pos : (0 : ℝ) < ((x + 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < x + 1)
  have hy1_pos : (0 : ℝ) < ((y + 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < y + 1)
  obtain ⟨hdx, hdy⟩ := solSet_delta_add_one hxy
  set r : ℤ := delta (x : ℝ)
  set s : ℤ := delta (y : ℝ)
  have hrx := (delta_eq_iff hx_pos r).mp rfl
  have hrx1 := (delta_eq_iff hx1_pos r).mp hdx.symm
  have hsy := (delta_eq_iff hy_pos s).mp rfl
  have hsy1 := (delta_eq_iff hy1_pos s).mp hdy.symm
  have h10r : (0 : ℝ) < (10 : ℝ) ^ r := zpow_pos (by norm_num) r
  have h10s : (0 : ℝ) < (10 : ℝ) ^ s := zpow_pos (by norm_num) s
  have hprod_eq : (x : ℝ) * ((x + 1 : ℤ) : ℝ) = 10 * (y : ℝ) * ((y + 1 : ℤ) : ℝ) := by
    exact_mod_cast hdioph
  have hlow_x : (10 : ℝ) ^ (2 * r) ≤ (x : ℝ) * ((x + 1 : ℤ) : ℝ) := by
    calc (10 : ℝ) ^ (2 * r) = (10 : ℝ) ^ r * (10 : ℝ) ^ r := by
          rw [← zpow_add₀ (by norm_num), two_mul]
      _ ≤ (x : ℝ) * ((x + 1 : ℤ) : ℝ) := mul_le_mul hrx.1 hrx1.1 h10r.le hx_pos.le
  have hhigh_x : (x : ℝ) * ((x + 1 : ℤ) : ℝ) < (10 : ℝ) ^ (2 * r + 2) := by
    calc (x : ℝ) * ((x + 1 : ℤ) : ℝ)
        < (10 : ℝ) ^ (r + 1) * (10 : ℝ) ^ (r + 1) :=
          mul_lt_mul'' hrx.2 hrx1.2 hx_pos.le hx1_pos.le
      _ = (10 : ℝ) ^ (2 * r + 2) := by
          rw [← zpow_add₀ (by norm_num)]; congr 1; ring
  have hlow_y : (10 : ℝ) ^ (2 * s + 1) ≤ 10 * (y : ℝ) * ((y + 1 : ℤ) : ℝ) := by
    calc (10 : ℝ) ^ (2 * s + 1) = 10 * ((10 : ℝ) ^ s * (10 : ℝ) ^ s) := by
          rw [← zpow_add₀ (by norm_num), show 2 * s + 1 = 1 + (s + s) by ring,
            zpow_add₀ (by norm_num), zpow_one]
      _ ≤ 10 * ((y : ℝ) * ((y + 1 : ℤ) : ℝ)) := by
          gcongr
          · exact hsy.1
          · exact hsy1.1
      _ = 10 * (y : ℝ) * ((y + 1 : ℤ) : ℝ) := by ring
  have hhigh_y : 10 * (y : ℝ) * ((y + 1 : ℤ) : ℝ) < (10 : ℝ) ^ (2 * s + 3) := by
    calc 10 * (y : ℝ) * ((y + 1 : ℤ) : ℝ)
        = 10 * ((y : ℝ) * ((y + 1 : ℤ) : ℝ)) := by ring
      _ < 10 * ((10 : ℝ) ^ (s + 1) * (10 : ℝ) ^ (s + 1)) := by
          gcongr
          · exact hsy.2
          · exact hsy1.2
      _ = (10 : ℝ) ^ (2 * s + 3) := by
          rw [← zpow_add₀ (by norm_num),
            show (10 : ℝ) * (10 : ℝ) ^ (s + 1 + (s + 1)) =
              (10 : ℝ) ^ (1 : ℤ) * (10 : ℝ) ^ (s + 1 + (s + 1)) by norm_num,
            ← zpow_add₀ (by norm_num)]
          congr 1; ring
  have hlt1 : (10 : ℝ) ^ (2 * r) < (10 : ℝ) ^ (2 * s + 3) := by linarith
  have hlt2 : (10 : ℝ) ^ (2 * s + 1) < (10 : ℝ) ^ (2 * r + 2) := by linarith
  have hexp1 : 2 * r < 2 * s + 3 := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 10)).mp hlt1
  have hexp2 : 2 * s + 1 < 2 * r + 2 :=
    (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 10)).mp hlt2
  omega

/-- **Corollary 1** (`\label{coro}`):
$\mathcal{C} = \{(x, y) \in \mathcal{S} : \delta(x) = \delta(y) + 1\}$. -/
theorem concatSolSet_eq_delta_eq :
    concatSolSet = {p ∈ solSet | delta (p.1 : ℝ) = delta (p.2 : ℝ) + 1} := by
  ext ⟨x, y⟩
  simp only [mem_concatSolSet_iff_solSet, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hS, hd⟩ ↦ ⟨hS, ?_⟩, fun ⟨hS, hd⟩ ↦ ⟨hS, ?_⟩⟩
  · obtain ⟨hdx, hdy⟩ := solSet_delta_add_one hS
    push_cast at hdx hdy
    linarith
  · obtain ⟨hdx, hdy⟩ := solSet_delta_add_one hS
    push_cast at hdx hdy
    linarith

/-! ### Bounds on $\varphi$, $\varphi^2$, and $\delta$ of Binet leading terms (Remarks) -/

private lemma sqrt_ten_tight :
    (3162 / 1000 : ℝ) < Real.sqrt 10 ∧ Real.sqrt 10 < 316228 / 100000 := by
  constructor
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3162 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 316228 / 100000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- **Remark 1** (`\label{fites g}`): $37 < \varphi < 38$. -/
theorem phiReal_bounds : (37 : ℝ) < phiReal ∧ phiReal < 38 := by
  rw [phiReal_def]
  obtain ⟨hlo, hhi⟩ := sqrt_ten_tight
  constructor <;> linarith

/-- **Remark 1** (`\label{fites g}`): $1441 < \varphi^2 < 1442$. -/
theorem phiReal_sq_bounds : (1441 : ℝ) < phiReal ^ 2 ∧ phiReal ^ 2 < 1442 := by
  have hsq : phiReal ^ 2 = 721 + 228 * Real.sqrt 10 := by
    rw [phiReal_def]
    have h10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
    linear_combination 36 * h10
  rw [hsq]
  obtain ⟨hlo, hhi⟩ := sqrt_ten_tight
  constructor <;> linarith

/-- **Remark 1** (`\label{fites g}`): For every $x > 0$,
$\delta(x) + 1 \le \delta(x\varphi) \le \delta(x) + 2$. -/
theorem delta_mul_phiReal_bounds {x : ℝ} (hx : 0 < x) :
    delta x + 1 ≤ delta (x * phiReal) ∧ delta (x * phiReal) ≤ delta x + 2 := by
  obtain ⟨hlo, hhi⟩ := phiReal_bounds
  have hphi_pos : 0 < phiReal := by linarith
  have h1 : delta (x * 10) ≤ delta (x * phiReal) :=
    delta_mono (by positivity) (by nlinarith)
  have h2 : delta (x * phiReal) ≤ delta (x * 100) :=
    delta_mono (by positivity) (by nlinarith)
  have hd10 : delta (x * 10) = delta x + 1 := by
    rw [delta_eq_iff (by positivity) (delta x + 1)]
    have hb := (delta_eq_iff hx (delta x)).mp rfl
    rw [zpow_add₀ (by norm_num), zpow_one, zpow_add₀ (by norm_num), zpow_one]
    exact ⟨by nlinarith [hb.1], by nlinarith [hb.2]⟩
  have hd100 : delta (x * 100) = delta x + 2 := by
    rw [delta_eq_iff (by positivity) (delta x + 2)]
    have hb := (delta_eq_iff hx (delta x)).mp rfl
    rw [zpow_add₀ (by norm_num), show (10 : ℝ) ^ (2 : ℤ) = 100 by norm_num,
      show delta x + 2 + 1 = (delta x + 1) + 2 by ring,
      zpow_add₀ (by norm_num), show (10 : ℝ) ^ (2 : ℤ) = 100 by norm_num]
    exact ⟨by nlinarith [hb.1], by nlinarith [hb.2]⟩
  omega

/-- **Remark 1** (`\label{fites g}`): For every $x > 0$,
$\delta(x) + 3 \le \delta(x\varphi^2) \le \delta(x) + 4$. -/
theorem delta_mul_phiReal_sq_bounds {x : ℝ} (hx : 0 < x) :
    delta x + 3 ≤ delta (x * phiReal ^ 2) ∧ delta (x * phiReal ^ 2) ≤ delta x + 4 := by
  obtain ⟨hlo, hhi⟩ := phiReal_sq_bounds
  have hphi2_pos : 0 < phiReal ^ 2 := by linarith
  have h1 : delta (x * 1000) ≤ delta (x * phiReal ^ 2) :=
    delta_mono (by positivity) (by nlinarith)
  have h2 : delta (x * phiReal ^ 2) ≤ delta (x * 10000) :=
    delta_mono (by positivity) (by nlinarith)
  have hd1000 : delta (x * 1000) = delta x + 3 := by
    rw [delta_eq_iff (by positivity) (delta x + 3)]
    have hb := (delta_eq_iff hx (delta x)).mp rfl
    rw [zpow_add₀ (by norm_num), show (10 : ℝ) ^ (3 : ℤ) = 1000 by norm_num,
      show delta x + 3 + 1 = (delta x + 1) + 3 by ring,
      zpow_add₀ (by norm_num), show (10 : ℝ) ^ (3 : ℤ) = 1000 by norm_num]
    exact ⟨by nlinarith [hb.1], by nlinarith [hb.2]⟩
  have hd10000 : delta (x * 10000) = delta x + 4 := by
    rw [delta_eq_iff (by positivity) (delta x + 4)]
    have hb := (delta_eq_iff hx (delta x)).mp rfl
    rw [zpow_add₀ (by norm_num), show (10 : ℝ) ^ (4 : ℤ) = 10000 by norm_num,
      show delta x + 4 + 1 = (delta x + 1) + 4 by ring,
      zpow_add₀ (by norm_num), show (10 : ℝ) ^ (4 : ℤ) = 10000 by norm_num]
    exact ⟨by nlinarith [hb.1], by nlinarith [hb.2]⟩
  omega

private lemma delta_eq_delta_of_between {z : ℤ} {u : ℝ} (hz : 1 ≤ z)
    (hne : ∀ β : ℕ, 1 ≤ β → z + 1 ≠ (10 : ℤ) ^ β)
    (hzu : (z : ℝ) < u) (huz1 : u < (z : ℝ) + 1) :
    delta (z : ℝ) = delta u := by
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < z)
  have hu_pos : (0 : ℝ) < u := lt_trans hz_pos hzu
  have hd1 : delta (z : ℝ) = delta ((z + 1 : ℤ) : ℝ) :=
    delta_int_eq_delta_add_one_of_ne_ten_pow hz hne
  have hle1 : delta (z : ℝ) ≤ delta u := delta_mono hz_pos hzu.le
  have hle2 : delta u ≤ delta ((z + 1 : ℤ) : ℝ) := by
    refine delta_mono hu_pos ?_
    push_cast
    exact huz1.le
  omega

/-- **Remark 2**: For $k \in \{1, 2, 3\}$ and $n \in \mathbb{N}$,
$\delta(x_{3n+k}) = \delta(A_k\sqrt{10}\varphi^n)$. -/
theorem delta_solX_eq_delta_lead {k : ℕ} (hk : k ∈ ({1, 2, 3} : Set ℕ)) (n : ℕ) :
    delta (solX (3 * n + k) : ℝ) = delta (coeffA k * Real.sqrt 10 * phiReal ^ n) := by
  have hk1 : 1 ≤ k := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
    omega
  have hS : solSeq (3 * n + k) ∈ solSet := solSeq_mem_solSet (by omega)
  have hmem := mem_solSet_iff.mp hS
  have hx1 : 1 ≤ solX (3 * n + k) := by
    rw [solX_def]; omega
  have hbinet := solX_three_mul_add_eq hk n
  have hB_pos : 0 < coeffB k * Real.sqrt 10 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
    have hs : 0 < Real.sqrt 10 := by positivity
    have h10sq : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
    have hlo : (3162 / 1000 : ℝ) < Real.sqrt 10 := sqrt_ten_tight.1
    rcases hk with rfl | rfl | rfl
    · have heq : coeffB 1 * Real.sqrt 10 = (3 * Real.sqrt 10 - 9) / 4 := by
        rw [coeffB_def, solX_one, solY_one]; push_cast; field_simp [hs.ne']; nlinarith
      linarith
    · have heq : coeffB 2 * Real.sqrt 10 = (13 * Real.sqrt 10 - 41) / 4 := by
        rw [coeffB_def, solX_two, solY_two]; push_cast; field_simp [hs.ne']; nlinarith
      linarith
    · have heq : coeffB 3 * Real.sqrt 10 = (25 * Real.sqrt 10 - 79) / 4 := by
        rw [coeffB_def, solX_three, solY_three]; push_cast; field_simp [hs.ne']; nlinarith
      linarith
  have hB_lt : coeffB k * Real.sqrt 10 < 1 / 2 := by
    have habs := abs_coeffB_mul_sqrt_ten_lt_half hk
    rwa [abs_of_pos hB_pos] at habs
  have hphi_pos : 0 < phiReal := by linarith [phiReal_bounds.1]
  have hphi_gt1 : 1 < phiReal := by linarith [phiReal_bounds.1]
  have hinv_pos : 0 < phiReal⁻¹ ^ n := pow_pos (inv_pos.mpr hphi_pos) n
  have hinv_le1 : phiReal⁻¹ ^ n ≤ 1 :=
    pow_le_one₀ (inv_nonneg.mpr hphi_pos.le) (inv_lt_one_of_one_lt₀ hphi_gt1).le
  have herr_pos : 0 < coeffB k * Real.sqrt 10 * phiReal⁻¹ ^ n := mul_pos hB_pos hinv_pos
  have herr_lt : coeffB k * Real.sqrt 10 * phiReal⁻¹ ^ n < 1 / 2 := by
    calc coeffB k * Real.sqrt 10 * phiReal⁻¹ ^ n
        ≤ coeffB k * Real.sqrt 10 * 1 := mul_le_mul_of_nonneg_left hinv_le1 hB_pos.le
      _ < 1 / 2 := by linarith
  refine delta_eq_delta_of_between hx1 (fun β hβ ↦ ?_) (by linarith) (by linarith)
  have hp := solSet_add_one_ne_ten_pow hS hβ
  simpa [solX_def] using hp.1

/-- **Remark 2**: For $k \in \{1, 2, 3\}$ and $n \in \mathbb{N}$,
$\delta(y_{3n+k}) = \delta(A_k\varphi^n)$. -/
theorem delta_solY_eq_delta_lead {k : ℕ} (hk : k ∈ ({1, 2, 3} : Set ℕ)) (n : ℕ) :
    delta (solY (3 * n + k) : ℝ) = delta (coeffA k * phiReal ^ n) := by
  have hk1 : 1 ≤ k := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
    omega
  have hS : solSeq (3 * n + k) ∈ solSet := solSeq_mem_solSet (by omega)
  have hmem := mem_solSet_iff.mp hS
  have hy1 : 1 ≤ solY (3 * n + k) := by
    rw [solY_def]; exact hmem.1
  have hbinet := solY_three_mul_add_eq hk n
  have hB_pos : 0 < coeffB k := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
    have hs : 0 < Real.sqrt 10 := by positivity
    have h10sq : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
    have hlo : (3162 / 1000 : ℝ) < Real.sqrt 10 := sqrt_ten_tight.1
    rcases hk with rfl | rfl | rfl
    · have heq : coeffB 1 = (3 * Real.sqrt 10 - 9) / (4 * Real.sqrt 10) := by
        rw [coeffB_def, solX_one, solY_one]; push_cast; field_simp [hs.ne']; nlinarith
      rw [heq]; apply div_pos (by linarith) (by positivity)
    · have heq : coeffB 2 = (13 * Real.sqrt 10 - 41) / (4 * Real.sqrt 10) := by
        rw [coeffB_def, solX_two, solY_two]; push_cast; field_simp [hs.ne']; nlinarith
      rw [heq]; apply div_pos (by linarith) (by positivity)
    · have heq : coeffB 3 = (25 * Real.sqrt 10 - 79) / (4 * Real.sqrt 10) := by
        rw [coeffB_def, solX_three, solY_three]; push_cast; field_simp [hs.ne']; nlinarith
      rw [heq]; apply div_pos (by linarith) (by positivity)
  have hB_lt : coeffB k < 1 / 2 := by
    have habs := abs_coeffB_lt_half hk
    rwa [abs_of_pos hB_pos] at habs
  have hphi_pos : 0 < phiReal := by linarith [phiReal_bounds.1]
  have hphi_gt1 : 1 < phiReal := by linarith [phiReal_bounds.1]
  have hinv_pos : 0 < phiReal⁻¹ ^ n := pow_pos (inv_pos.mpr hphi_pos) n
  have hinv_le1 : phiReal⁻¹ ^ n ≤ 1 :=
    pow_le_one₀ (inv_nonneg.mpr hphi_pos.le) (inv_lt_one_of_one_lt₀ hphi_gt1).le
  have herr_pos : 0 < coeffB k * phiReal⁻¹ ^ n := mul_pos hB_pos hinv_pos
  have herr_lt : coeffB k * phiReal⁻¹ ^ n < 1 / 2 := by
    calc coeffB k * phiReal⁻¹ ^ n
        ≤ coeffB k * 1 := mul_le_mul_of_nonneg_left hinv_le1 hB_pos.le
      _ < 1 / 2 := by linarith
  refine delta_eq_delta_of_between hy1 (fun β hβ ↦ ?_) (by linarith) (by linarith)
  have hp := solSet_add_one_ne_ten_pow hS hβ
  simpa [solY_def] using hp.2

/-! ### Infinitude of $\mathcal{C}$ and resolution of the WhatsApp problem (Proposition 6 & §4) -/

private lemma mem_concatSolSet_iff_delta_lead {k : ℕ} (hk : k ∈ ({1, 2, 3} : Set ℕ)) (m : ℕ) :
    solSeq (3 * m + k) ∈ concatSolSet ↔
      delta (coeffA k * Real.sqrt 10 * phiReal ^ m) =
        delta (coeffA k * phiReal ^ m) + 1 := by
  have hk1 : 1 ≤ k := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
    omega
  rw [concatSolSet_eq_delta_eq, Set.mem_ofPred_eq]
  have hS : solSeq (3 * m + k) ∈ solSet := solSeq_mem_solSet (by omega)
  simp only [hS, true_and, ← solX_def, ← solY_def,
    delta_solX_eq_delta_lead hk m, delta_solY_eq_delta_lead hk m]

private lemma not_mem_concatSolSet_iff_delta_lead {k : ℕ} (hk : k ∈ ({1, 2, 3} : Set ℕ)) (m : ℕ) :
    solSeq (3 * m + k) ∉ concatSolSet ↔
      delta (coeffA k * Real.sqrt 10 * phiReal ^ m) =
        delta (coeffA k * phiReal ^ m) := by
  have hk1 : 1 ≤ k := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
    omega
  have hS : solSeq (3 * m + k) ∈ solSet := solSeq_mem_solSet (by omega)
  have hor := solSet_delta_eq_or_succ hS
  simp only [← solX_def, ← solY_def,
    delta_solX_eq_delta_lead hk m, delta_solY_eq_delta_lead hk m] at hor
  rw [mem_concatSolSet_iff_delta_lead hk m]
  omega

/-- **Proposition 6 (inductive gap bound)** (`\label{C infinite}`): For $k \in \{1, 2, 3\}$, if
$(x_{3n+k}, y_{3n+k}) \in \mathcal{C}$ and the next two terms in the arithmetic progression
lie in $\mathcal{S} \setminus \mathcal{C}$, then $(x_{3(n+3)+k}, y_{3(n+3)+k}) \in \mathcal{C}$. -/
theorem concatSolSet_step_three {k : ℕ} (hk : k ∈ ({1, 2, 3} : Set ℕ)) (n : ℕ)
    (h0 : solSeq (3 * n + k) ∈ concatSolSet)
    (h1 : solSeq (3 * (n + 1) + k) ∉ concatSolSet)
    (h2 : solSeq (3 * (n + 2) + k) ∉ concatSolSet) :
    solSeq (3 * (n + 3) + k) ∈ concatSolSet := by
  rw [mem_concatSolSet_iff_delta_lead hk n] at h0
  rw [not_mem_concatSolSet_iff_delta_lead hk (n + 1)] at h1
  rw [not_mem_concatSolSet_iff_delta_lead hk (n + 2)] at h2
  rw [mem_concatSolSet_iff_delta_lead hk (n + 3)]
  let p (m : ℕ) : ℝ := coeffA k * Real.sqrt 10 * phiReal ^ m
  let q (m : ℕ) : ℝ := coeffA k * phiReal ^ m
  have hA : 0 < coeffA k := coeffA_pos hk
  have hphi_pos : 0 < phiReal := by linarith [phiReal_bounds.1]
  have hp_pos (m : ℕ) : 0 < p m := by dsimp [p]; positivity
  have hq_pos (m : ℕ) : 0 < q m := by dsimp [q]; positivity
  have hp_succ (m : ℕ) : p (m + 1) = p m * phiReal := by dsimp [p]; rw [pow_succ]; ring
  have hq_succ (m : ℕ) : q (m + 1) = q m * phiReal := by dsimp [q]; rw [pow_succ]; ring
  have hp_add2 (m : ℕ) : p (m + 2) = p m * phiReal ^ 2 := by
    dsimp [p]; rw [show m + 2 = m + 1 + 1 by omega, pow_succ, pow_succ]; ring
  set β : ℤ := delta (p n)
  have hq0 : delta (q n) = β - 1 := by dsimp [β, p, q] at h0 ⊢; omega
  have hp1_b := delta_mul_phiReal_bounds (hp_pos n)
  have hq1_b := delta_mul_phiReal_bounds (hq_pos n)
  rw [← hp_succ n] at hp1_b
  rw [← hq_succ n, hq0] at hq1_b
  have hp1_eq : delta (p (n + 1)) = β + 1 := by
    have : delta (p (n + 1)) = delta (q (n + 1)) := h1
    omega
  have hp2_b1 := delta_mul_phiReal_bounds (hp_pos (n + 1))
  rw [← hp_succ (n + 1), hp1_eq, show n + 1 + 1 = n + 2 from rfl] at hp2_b1
  have hp2_b2 := delta_mul_phiReal_sq_bounds (hp_pos n)
  rw [← hp_add2 n] at hp2_b2
  have hp2_eq : delta (p (n + 2)) = β + 3 := by omega
  have hq2_eq : delta (q (n + 2)) = β + 3 := by
    have : delta (p (n + 2)) = delta (q (n + 2)) := h2
    omega
  have hp3_b := delta_mul_phiReal_bounds (hp_pos (n + 2))
  rw [← hp_succ (n + 2), hp2_eq, show n + 2 + 1 = n + 3 from rfl] at hp3_b
  have hq3_b := delta_mul_phiReal_bounds (hq_pos (n + 2))
  rw [← hq_succ (n + 2), hq2_eq, show n + 2 + 1 = n + 3 from rfl] at hq3_b
  have hq_n_lt : q n < (10 : ℝ) ^ β := by
    have hb := (delta_eq_iff (hq_pos n) (β - 1)).mp hq0
    rw [show β - 1 + 1 = β by ring] at hb
    exact hb.2
  have hq3_eq_mul : q (n + 3) = q n * phiReal ^ 3 := by
    dsimp [q]; rw [show n + 3 = n + 1 + 1 + 1 by omega, pow_succ, pow_succ, pow_succ]; ring
  have hphi_lt38 : phiReal < 38 := phiReal_bounds.2
  have hq3_lt : q (n + 3) < (10 : ℝ) ^ (β + 5) := by
    have hphi3_lt : phiReal ^ 3 < 100000 := by
      have : phiReal ^ 3 < 38 ^ 3 := pow_lt_pow_left₀ hphi_lt38 hphi_pos.le (by decide)
      linarith
    have h10_5 : (10 : ℝ) ^ (β + 5) = (10 : ℝ) ^ β * 100000 := by
      rw [zpow_add₀ (by norm_num), show (10 : ℝ) ^ (5 : ℤ) = 100000 by norm_num]
    rw [hq3_eq_mul, h10_5]
    nlinarith [hq_pos n]
  have hq3_le : delta (q (n + 3)) ≤ β + 4 := by
    have hlt_d : delta (q (n + 3)) < β + 5 := by
      have hb := (delta_eq_iff (hq_pos (n + 3)) (delta (q (n + 3)))).mp rfl
      have hpow_lt : (10 : ℝ) ^ delta (q (n + 3)) < (10 : ℝ) ^ (β + 5) :=
        lt_of_le_of_lt hb.1 hq3_lt
      exact (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 10)).mp hpow_lt
    omega
  have hq3_eq : delta (q (n + 3)) = β + 4 := by omega
  have hq2_ge : (10 : ℝ) ^ (β + 3) ≤ q (n + 2) :=
    ((delta_eq_iff (hq_pos (n + 2)) (β + 3)).mp hq2_eq).1
  have hp3_eq_mul : p (n + 3) = q (n + 2) * (phiReal * Real.sqrt 10) := by
    dsimp [p, q]; rw [show n + 3 = n + 2 + 1 by omega, pow_succ]; ring
  have hphi_gt37 : (37 : ℝ) < phiReal := phiReal_bounds.1
  have hs_gt3 : (3 : ℝ) < Real.sqrt 10 := by linarith [sqrt_ten_tight.1]
  have hp3_ge : (10 : ℝ) ^ (β + 5) ≤ p (n + 3) := by
    have h10_5 : (10 : ℝ) ^ (β + 5) = (10 : ℝ) ^ (β + 3) * 100 := by
      rw [show β + 5 = (β + 3) + 2 by ring, zpow_add₀ (by norm_num),
        show (10 : ℝ) ^ (2 : ℤ) = 100 by norm_num]
    rw [hp3_eq_mul, h10_5]
    have h10b : (0 : ℝ) < (10 : ℝ) ^ (β + 3) := zpow_pos (by norm_num) (β + 3)
    have hq2_pos : 0 < q (n + 2) := hq_pos (n + 2)
    have hmul_gt : (100 : ℝ) < phiReal * Real.sqrt 10 := by nlinarith
    nlinarith
  have hp3_ge_d : β + 5 ≤ delta (p (n + 3)) := by
    have hb := (delta_eq_iff (hp_pos (n + 3)) (delta (p (n + 3)))).mp rfl
    have hpow_lt : (10 : ℝ) ^ (β + 5) < (10 : ℝ) ^ (delta (p (n + 3)) + 1) :=
      lt_of_le_of_lt hp3_ge hb.2
    have hlt := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 10)).mp hpow_lt
    omega
  have hp3_eq : delta (p (n + 3)) = β + 5 := by omega
  dsimp [p, q] at hp3_eq hq3_eq
  omega

private lemma solSeq_two_mem_concatSolSet : solSeq 2 ∈ concatSolSet := by
  rw [concatSolSet_eq_delta_eq, Set.mem_ofPred_eq]
  refine ⟨solSeq_mem_solSet (by omega), ?_⟩
  rw [← solX_def, ← solY_def, solX_two, solY_two]
  have hd1 : delta ((20 : ℤ) : ℝ) = 1 := by
    rw [delta_eq_iff (by norm_num) 1]; norm_num
  have hd2 : delta ((6 : ℤ) : ℝ) = 0 := by
    rw [delta_eq_iff (by norm_num) 0]; norm_num
  rw [hd1, hd2]
  norm_num

private lemma solSeq_four_mem_concatSolSet : solSeq 4 ∈ concatSolSet := by
  have hx4 : solX 4 = 175 := by
    rw [show (4 : ℕ) = 1 + 3 by rfl, solX_add_three (by omega), solX_one, solY_one]; norm_num
  have hy4 : solY 4 = 55 := by
    rw [show (4 : ℕ) = 1 + 3 by rfl, solY_add_three (by omega), solX_one, solY_one]; norm_num
  rw [concatSolSet_eq_delta_eq, Set.mem_ofPred_eq]
  refine ⟨solSeq_mem_solSet (by omega), ?_⟩
  rw [← solX_def, ← solY_def, hx4, hy4]
  have hd1 : delta ((175 : ℤ) : ℝ) = 2 := by
    rw [delta_eq_iff (by norm_num) 2]; norm_num
  have hd2 : delta ((55 : ℤ) : ℝ) = 1 := by
    rw [delta_eq_iff (by norm_num) 1]; norm_num
  rw [hd1, hd2]
  norm_num

private lemma solSeq_six_mem_concatSolSet : solSeq 6 ∈ concatSolSet := by
  have hx6 : solX 6 = 1500 := by
    rw [show (6 : ℕ) = 3 + 3 by rfl, solX_add_three (by omega), solX_three, solY_three]; norm_num
  have hy6 : solY 6 = 474 := by
    rw [show (6 : ℕ) = 3 + 3 by rfl, solY_add_three (by omega), solX_three, solY_three]; norm_num
  rw [concatSolSet_eq_delta_eq, Set.mem_ofPred_eq]
  refine ⟨solSeq_mem_solSet (by omega), ?_⟩
  rw [← solX_def, ← solY_def, hx6, hy6]
  have hd1 : delta ((1500 : ℤ) : ℝ) = 3 := by
    rw [delta_eq_iff (by norm_num) 3]; norm_num
  have hd2 : delta ((474 : ℤ) : ℝ) = 2 := by
    rw [delta_eq_iff (by norm_num) 2]; norm_num
  rw [hd1, hd2]
  norm_num

/-- **Proposition 6** (`\label{C infinite}`): For $k \in \{1, 2, 3\}$ and every $n \in \mathbb{N}$,
among any three consecutive terms of $(x_{3m+k}, y_{3m+k})$, at least one lies in $\mathcal{C}$. -/
theorem not_three_consecutive_not_mem_concatSolSet {k : ℕ} (hk : k ∈ ({1, 2, 3} : Set ℕ)) :
    ∀ n : ℕ,
      solSeq (3 * n + k) ∈ concatSolSet ∨
      solSeq (3 * (n + 1) + k) ∈ concatSolSet ∨
      solSeq (3 * (n + 2) + k) ∈ concatSolSet
  | 0 => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
      rcases hk with rfl | rfl | rfl
      · exact Or.inr (Or.inl solSeq_four_mem_concatSolSet)
      · exact Or.inl solSeq_two_mem_concatSolSet
      · exact Or.inr (Or.inl solSeq_six_mem_concatSolSet)
  | m + 1 => by
      rcases not_three_consecutive_not_mem_concatSolSet hk m with h0 | h1 | h2
      · by_cases h1 : solSeq (3 * (m + 1) + k) ∈ concatSolSet
        · exact Or.inl h1
        · by_cases h2 : solSeq (3 * (m + 2) + k) ∈ concatSolSet
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (concatSolSet_step_three hk m h0 h1 h2))
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)

private lemma solSeq_injOn : Set.InjOn solSeq {n | 1 ≤ n} := by
  intro a ha b hb hab
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hx := solX_strictMonoOn ha hb hlt
    rw [solX_def, solX_def, hab] at hx
    exact lt_irrefl _ hx
  · have hx := solX_strictMonoOn hb ha hgt
    rw [solX_def, solX_def, hab] at hx
    exact lt_irrefl _ hx

/-- **Proposition 6** (`\label{C infinite}`): The set $\mathcal{C}$ of concatenating solutions
is infinite. -/
theorem concatSolSet_infinite : concatSolSet.Infinite := by
  have hex : ∀ m : ℕ, ∃ n : ℕ,
      9 * m + 4 ≤ n ∧ n ≤ 9 * m + 10 ∧ solSeq n ∈ concatSolSet := by
    intro m
    rcases not_three_consecutive_not_mem_concatSolSet
      (by simp : (1 : ℕ) ∈ ({1, 2, 3} : Set ℕ)) (3 * m + 1) with h1 | h2 | h3
    · exact ⟨3 * (3 * m + 1) + 1, by omega, by omega, h1⟩
    · exact ⟨3 * (3 * m + 2) + 1, by omega, by omega, h2⟩
    · exact ⟨3 * (3 * m + 3) + 1, by omega, by omega, h3⟩
  choose idx hlo hhi hmem using hex
  refine Set.infinite_of_injective_forall_mem (f := fun m ↦ solSeq (idx m)) ?_ hmem
  intro m₁ m₂ h
  have hlo1 := hlo m₁
  have hhi1 := hhi m₁
  have hlo2 := hlo m₂
  have hhi2 := hhi m₂
  have h1 : 1 ≤ idx m₁ := by omega
  have h2 : 1 ≤ idx m₂ := by omega
  have heq : idx m₁ = idx m₂ := solSeq_injOn h1 h2 h
  omega

/-- **Main characterization (Section 4)**: Positive integers $x > y \ge 1$ solve the
concatenation equation $(y + 1)/(x + 1) = (x \circ (y + 1))/(y \circ (x + 1))$ if and only if
$(x, y) \in \mathcal{C}$. -/
theorem concat_ratio_sol_iff_mem_concatSolSet {x y : ℕ} (hy : 1 ≤ y) (hxy : y < x) :
    ((y + 1 : ℚ) / (x + 1) =
        (concat x (y + 1) : ℚ) / (concat y (x + 1))) ↔
      ((x : ℤ), (y : ℤ)) ∈ concatSolSet := by
  rw [concat_ratio_iff hy hxy, mem_concatSolSet_iff_solSet, mem_solSet_iff]
  dsimp only
  refine ⟨fun ⟨hdioph, hδ⟩ ↦ ⟨⟨by exact_mod_cast hy, by exact_mod_cast hxy,
    by exact_mod_cast hdioph⟩, by simpa using hδ⟩,
    fun ⟨⟨_, _, hdioph⟩, hδ⟩ ↦ ⟨by exact_mod_cast hdioph, by simpa using hδ⟩⟩

/-- **Conclusion (Section 4)**: Enumerating $\mathcal{C}$ in order of increasing index yields
an infinite strictly increasing sequence of indices $n_0 < n_1 < n_2 < \cdots$ ($n_m \ge 1$)
whose terms $(x_{n_m}, y_{n_m})$ exhaust $\mathcal{C}$ and whose ratios
$(y_{n_m} + 1)/(x_{n_m} + 1)$ are strictly decreasing with limit $1/\sqrt{10}$. -/
theorem exists_strictMono_concatSol_subseq :
    ∃ idx : ℕ → ℕ,
      StrictMono idx ∧
      (∀ m : ℕ, 1 ≤ idx m) ∧
      (∀ m : ℕ, solSeq (idx m) ∈ concatSolSet) ∧
      (∀ n : ℕ, 1 ≤ n → solSeq n ∈ concatSolSet → ∃ m : ℕ, idx m = n) ∧
      StrictAnti (fun m : ℕ ↦ ((solY (idx m) : ℝ) + 1) / ((solX (idx m) : ℝ) + 1)) ∧
      Tendsto (fun m : ℕ ↦ ((solY (idx m) : ℝ) + 1) / ((solX (idx m) : ℝ) + 1))
        atTop (nhds (1 / Real.sqrt 10)) := by
  let P : ℕ → Prop := fun n ↦ 1 ≤ n ∧ solSeq n ∈ concatSolSet
  have himg_inf : (solSeq '' {n | P n}).Infinite := by
    refine concatSolSet_infinite.mono ?_
    rintro p hp
    have hpS : p ∈ solSet := hp.1
    rw [solSet_eq_range_solSeq] at hpS
    obtain ⟨n, hn, rfl⟩ := hpS
    exact ⟨n, ⟨hn, hp⟩, rfl⟩
  have hP_inf : {n | P n}.Infinite := himg_inf.of_image solSeq
  let idx : ℕ → ℕ := Nat.nth P
  have hstrict : StrictMono idx := Nat.nth_strictMono hP_inf
  have hmem : ∀ m : ℕ, P (idx m) := Nat.nth_mem_of_infinite hP_inf
  have hsub1 : StrictMono (fun m : ℕ ↦ idx m - 1) := by
    intro a b hab
    dsimp only
    have ha1 := (hmem a).1
    have hb1 := (hmem b).1
    have hlt := hstrict hab
    omega
  have hidx_eq : ∀ m : ℕ, idx m - 1 + 1 = idx m := fun m ↦ by
    have hm1 := (hmem m).1
    omega
  have hfn : ((fun n ↦ ((solY (n + 1) : ℝ) + 1) / ((solX (n + 1) : ℝ) + 1)) ∘
      (fun m ↦ idx m - 1)) =
      (fun m ↦ ((solY (idx m) : ℝ) + 1) / ((solX (idx m) : ℝ) + 1)) := by
    ext m
    dsimp only [Function.comp_apply]
    rw [hidx_eq m]
  refine ⟨idx, hstrict, fun m ↦ (hmem m).1, fun m ↦ (hmem m).2, ?_, ?_, ?_⟩
  · intro n hn hC
    obtain ⟨m, hm⟩ := Set.mem_range.mp (by
      rw [Nat.range_nth_of_infinite hP_inf]
      exact ⟨hn, hC⟩)
    exact ⟨m, hm⟩
  · have hcomp := strictAnti_solY_add_one_div_solX_add_one.comp_strictMono hsub1
    rwa [hfn] at hcomp
  · have ht := tendsto_solY_add_one_div_solX_add_one.comp hsub1.tendsto_atTop
    rwa [hfn] at ht

private lemma mem_concatSolSet_iff_nat_log {x y : ℕ} (hy : 1 ≤ y) (hxy : y < x)
    (hdioph : x * (x + 1) = 10 * y * (y + 1)) :
    ((x : ℤ), (y : ℤ)) ∈ concatSolSet ↔ Nat.log 10 x = Nat.log 10 y + 1 := by
  have hx : 1 ≤ x := by omega
  rw [concatSolSet_eq_delta_eq, Set.mem_ofPred_eq, mem_solSet_iff]
  dsimp only
  have hS : (1 : ℤ) ≤ y ∧ (y : ℤ) < x ∧ (x : ℤ) * ((x : ℤ) + 1) = 10 * y * ((y : ℤ) + 1) := by
    exact ⟨by exact_mod_cast hy, by exact_mod_cast hxy, by exact_mod_cast hdioph⟩
  have hdx : delta ((x : ℤ) : ℝ) = (Nat.log 10 x : ℤ) := by
    simpa using delta_natCast_eq_log hx
  have hdy : delta ((y : ℤ) : ℝ) = (Nat.log 10 y : ℤ) := by
    simpa using delta_natCast_eq_log hy
  simp only [hS, true_and, hdx, hdy]
  exact_mod_cast Iff.rfl

private lemma mem_concatSolSet_of_nat_log {x y : ℕ} (hy : 1 ≤ y) (hxy : y < x)
    (hdioph : x * (x + 1) = 10 * y * (y + 1)) (hlog : Nat.log 10 x = Nat.log 10 y + 1) :
    ((x : ℤ), (y : ℤ)) ∈ concatSolSet :=
  (mem_concatSolSet_iff_nat_log hy hxy hdioph).mpr hlog

private lemma not_mem_concatSolSet_of_nat_log {x y : ℕ} (hy : 1 ≤ y) (hxy : y < x)
    (hdioph : x * (x + 1) = 10 * y * (y + 1)) (hlog : Nat.log 10 x ≠ Nat.log 10 y + 1) :
    ((x : ℤ), (y : ℤ)) ∉ concatSolSet :=
  mt (mem_concatSolSet_iff_nat_log hy hxy hdioph).mp hlog

/-- **Table 1** (`\label{33first}`, `main.tex` lines 421–454): Verification of the first $26$
terms $(x_1, y_1), \dots, (x_{26}, y_{26})$ of $\mathcal{S}$ and which of them belong to
$\mathcal{C}$ (displayed in green in Table 1). -/
theorem table_first_terms_solSeq :
    (solSeq 1 = (4, 1) ∧ solSeq 1 ∉ concatSolSet) ∧
    (solSeq 2 = (20, 6) ∧ solSeq 2 ∈ concatSolSet) ∧
    (solSeq 3 = (39, 12) ∧ solSeq 3 ∉ concatSolSet) ∧
    (solSeq 4 = (175, 55) ∧ solSeq 4 ∈ concatSolSet) ∧
    (solSeq 5 = (779, 246) ∧ solSeq 5 ∉ concatSolSet) ∧
    (solSeq 6 = (1500, 474) ∧ solSeq 6 ∈ concatSolSet) ∧
    (solSeq 7 = (6664, 2107) ∧ solSeq 7 ∉ concatSolSet) ∧
    (solSeq 8 = (29600, 9360) ∧ solSeq 8 ∈ concatSolSet) ∧
    (solSeq 9 = (56979, 18018) ∧ solSeq 9 ∉ concatSolSet) ∧
    (solSeq 10 = (253075, 80029) ∧ solSeq 10 ∈ concatSolSet) ∧
    (solSeq 11 = (1124039, 355452) ∧ solSeq 11 ∈ concatSolSet) ∧
    (solSeq 12 = (2163720, 684228) ∧ solSeq 12 ∈ concatSolSet) ∧
    (solSeq 13 = (9610204, 3039013) ∧ solSeq 13 ∉ concatSolSet) ∧
    (solSeq 14 = (42683900, 13497834) ∧ solSeq 14 ∉ concatSolSet) ∧
    (solSeq 15 = (82164399, 25982664) ∧ solSeq 15 ∉ concatSolSet) ∧
    (solSeq 16 = (364934695, 115402483) ∧ solSeq 16 ∉ concatSolSet) ∧
    (solSeq 17 = (1620864179, 512562258) ∧ solSeq 17 ∈ concatSolSet) ∧
    (solSeq 18 = (3120083460, 986657022) ∧ solSeq 18 ∈ concatSolSet) ∧
    (solSeq 19 = (13857908224, 4382255359) ∧ solSeq 19 ∈ concatSolSet) ∧
    (solSeq 20 = (61550154920, 19463867988) ∧ solSeq 20 ∉ concatSolSet) ∧
    (solSeq 21 = (118481007099, 37466984190) ∧ solSeq 21 ∈ concatSolSet) ∧
    (solSeq 22 = (526235577835, 166410301177) ∧ solSeq 22 ∉ concatSolSet) ∧
    (solSeq 23 = (2337285022799, 739114421304) ∧ solSeq 23 ∈ concatSolSet) ∧
    (solSeq 24 = (4499158186320, 1422758742216) ∧ solSeq 24 ∉ concatSolSet) ∧
    (solSeq 25 = (19983094049524, 6319209189385) ∧ solSeq 25 ∈ concatSolSet) ∧
    (solSeq 26 = (88755280711460, 28066884141582) ∧ solSeq 26 ∉ concatSolSet) := by
  have h1 : solSeq 1 = (4, 1) := by decide
  have h2 : solSeq 2 = (20, 6) := by decide
  have h3 : solSeq 3 = (39, 12) := by decide
  have h4 : solSeq 4 = (175, 55) := by decide
  have h5 : solSeq 5 = (779, 246) := by decide
  have h6 : solSeq 6 = (1500, 474) := by decide
  have h7 : solSeq 7 = (6664, 2107) := by decide
  have h8 : solSeq 8 = (29600, 9360) := by decide
  have h9 : solSeq 9 = (56979, 18018) := by decide
  have h10 : solSeq 10 = (253075, 80029) := by decide
  have h11 : solSeq 11 = (1124039, 355452) := by decide
  have h12 : solSeq 12 = (2163720, 684228) := by decide
  have h13 : solSeq 13 = (9610204, 3039013) := by decide
  have h14 : solSeq 14 = (42683900, 13497834) := by decide
  have h15 : solSeq 15 = (82164399, 25982664) := by decide
  have h16 : solSeq 16 = (364934695, 115402483) := by decide
  have h17 : solSeq 17 = (1620864179, 512562258) := by decide
  have h18 : solSeq 18 = (3120083460, 986657022) := by decide
  have h19 : solSeq 19 = (13857908224, 4382255359) := by decide
  have h20 : solSeq 20 = (61550154920, 19463867988) := by decide
  have h21 : solSeq 21 = (118481007099, 37466984190) := by decide
  have h22 : solSeq 22 = (526235577835, 166410301177) := by decide
  have h23 : solSeq 23 = (2337285022799, 739114421304) := by decide
  have h24 : solSeq 24 = (4499158186320, 1422758742216) := by decide
  have h25 : solSeq 25 = (19983094049524, 6319209189385) := by decide
  have h26 : solSeq 26 = (88755280711460, 28066884141582) := by decide
  refine ⟨⟨h1, ?_⟩, ⟨h2, ?_⟩, ⟨h3, ?_⟩, ⟨h4, ?_⟩, ⟨h5, ?_⟩, ⟨h6, ?_⟩, ⟨h7, ?_⟩, ⟨h8, ?_⟩,
    ⟨h9, ?_⟩, ⟨h10, ?_⟩, ⟨h11, ?_⟩, ⟨h12, ?_⟩, ⟨h13, ?_⟩, ⟨h14, ?_⟩, ⟨h15, ?_⟩, ⟨h16, ?_⟩,
    ⟨h17, ?_⟩, ⟨h18, ?_⟩, ⟨h19, ?_⟩, ⟨h20, ?_⟩, ⟨h21, ?_⟩, ⟨h22, ?_⟩, ⟨h23, ?_⟩, ⟨h24, ?_⟩,
    ⟨h25, ?_⟩, ⟨h26, ?_⟩⟩
  · rw [h1]; exact not_mem_concatSolSet_of_nat_log (x := 4) (y := 1)
      (by decide) (by decide) (by decide) (by decide)
  · rw [h2]; exact mem_concatSolSet_of_nat_log (x := 20) (y := 6)
      (by decide) (by decide) (by decide) (by decide)
  · rw [h3]; exact not_mem_concatSolSet_of_nat_log (x := 39) (y := 12)
      (by decide) (by decide) (by decide) (by decide)
  · rw [h4]; exact mem_concatSolSet_of_nat_log (x := 175) (y := 55)
      (by decide) (by decide) (by decide) (by decide)
  · rw [h5]; exact not_mem_concatSolSet_of_nat_log (x := 779) (y := 246)
      (by decide) (by decide) (by decide) (by decide)
  · rw [h6]; exact mem_concatSolSet_of_nat_log (x := 1500) (y := 474)
      (by decide) (by decide) (by decide) (by decide)
  · rw [h7]; exact not_mem_concatSolSet_of_nat_log (x := 6664) (y := 2107)
      (by decide) (by decide) (by decide) (by decide)
  · rw [h8]; exact mem_concatSolSet_of_nat_log (x := 29600) (y := 9360)
      (by decide) (by decide) (by decide) (by decide)
  · rw [h9]; exact not_mem_concatSolSet_of_nat_log (x := 56979) (y := 18018)
      (by decide) (by decide) (by decide) (by decide)
  · rw [h10]; exact mem_concatSolSet_of_nat_log (x := 253075) (y := 80029)
      (by decide) (by decide) (by decide) (by decide)
  · rw [h11]; exact mem_concatSolSet_of_nat_log (x := 1124039) (y := 355452)
      (by decide) (by decide) (by decide) (by decide)
  · rw [h12]; exact mem_concatSolSet_of_nat_log (x := 2163720) (y := 684228)
      (by decide) (by decide) (by decide) (by decide)
  · rw [h13]; exact not_mem_concatSolSet_of_nat_log (x := 9610204) (y := 3039013)
      (by decide) (by decide) (by decide) (by decide)
  · rw [h14]; exact not_mem_concatSolSet_of_nat_log (x := 42683900) (y := 13497834)
      (by decide) (by decide) (by decide) (by decide)
  · rw [h15]; exact not_mem_concatSolSet_of_nat_log (x := 82164399) (y := 25982664)
      (by decide) (by decide) (by decide) (by decide)
  · rw [h16]; exact not_mem_concatSolSet_of_nat_log (x := 364934695) (y := 115402483)
      (by decide) (by decide) (by decide) (by decide)
  · rw [h17]; exact mem_concatSolSet_of_nat_log (x := 1620864179) (y := 512562258)
      (by decide) (by decide) (by decide) (by decide)
  · rw [h18]; exact mem_concatSolSet_of_nat_log (x := 3120083460) (y := 986657022)
      (by decide) (by decide) (by decide) (by decide)
  · rw [h19]; exact mem_concatSolSet_of_nat_log (x := 13857908224) (y := 4382255359)
      (by decide) (by decide) (by decide) (by decide)
  · rw [h20]; exact not_mem_concatSolSet_of_nat_log (x := 61550154920) (y := 19463867988)
      (by decide) (by decide) (by decide) (by decide)
  · rw [h21]; exact mem_concatSolSet_of_nat_log (x := 118481007099) (y := 37466984190)
      (by decide) (by decide) (by decide) (by decide)
  · rw [h22]; exact not_mem_concatSolSet_of_nat_log (x := 526235577835) (y := 166410301177)
      (by decide) (by decide) (by decide) (by decide)
  · rw [h23]; exact mem_concatSolSet_of_nat_log (x := 2337285022799) (y := 739114421304)
      (by decide) (by decide) (by decide) (by decide)
  · rw [h24]; exact not_mem_concatSolSet_of_nat_log (x := 4499158186320) (y := 1422758742216)
      (by decide) (by decide) (by decide) (by decide)
  · rw [h25]; exact mem_concatSolSet_of_nat_log (x := 19983094049524) (y := 6319209189385)
      (by decide) (by decide) (by decide) (by decide)
  · rw [h26]; exact not_mem_concatSolSet_of_nat_log (x := 88755280711460) (y := 28066884141582)
      (by decide) (by decide) (by decide) (by decide)

end Papers.arxiv_2103_05306
