module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcelo Campos, Matthew Coulson, Oriol
   Serra, Maximilian Wötzel, "The Typical Approximate Structure of Sets with Bounded Sumset",
   arXiv:2108.06253, https://arxiv.org/abs/2108.06253, DOI: https://doi.org/10.1137/22m1511801.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2108_06253.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.Binomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2108_06253.BinomialBounds

/-!
# Structural Counterexamples for Approximate Progression Coverings in `ℤ`

This module constructs genuine-carrier counterexamples on `Finset ℤ` showing that omitting the
progression-fit hypothesis `s₂ * m ≤ (s₁ + s₂) * n` invalidates Theorems 1.1 and 4.1 of Campos,
Coulson, Serra, and Wötzel (`arXiv:2108.06253`), and that omitting `α ≤ 1` likewise invalidates
Theorem 4.1, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2108.06253».not_thm_easymain_structure_without_prog_fit`:
  infinite family (`s₁ = k`, `s₂ = 7k`, `n = 8k`, `m = 16k` with `k = (1000 * M) ^ 4`) showing
  that omitting `s₂ * m ≤ (s₁ + s₂) * n` invalidates Theorem 1.1 (`\label{thm:easymain_structure}`).
* `Papers.«arxiv-2108.06253».not_thm_approximatestructure_without_prog_fit`:
  counterexample (`s₁ = 2^237`, `s₂ = 7 * 2^237`, `n = 2^240`, `m = 2^241`, `α = 1`) showing that
  omitting `s₂ * m ≤ (s₁ + s₂) * n` invalidates Theorem 4.1 (`\label{thm:approximatestructure}`).
* `Papers.«arxiv-2108.06253».not_thm_approximatestructure_unbounded_alpha`:
  counterexample (`s₁ = 3`, `s₂ = 3`, `n = 2^256`, `m = 2^36`, `α = 2^26`) showing that omitting
  `α ≤ 1` invalidates Theorem 4.1 even when `s₂ * m ≤ (s₁ + s₂) * n` holds.

## Source correspondence

* `main.tex:127-130` — `\label{thm:easymain_structure}` (Theorem 1.1).
* `main.tex:759-763` — `\label{thm:approximatestructure}` (Theorem 4.1).
* `main.tex:819, 837, 849` — proof steps in Section 4 invoking `α ≤ 1` and embedding progressions
  of lengths `s₁ * m / (s₁ + s₂)` and `s₂ * m / (s₁ + s₂)` inside `[n]`.

## Formalization notes

In `arXiv:2108.06253`, Theorem 1.1 (`main.tex:127-130`, `\label{thm:easymain_structure}`) and
Theorem 4.1 (`main.tex:759-763`, `\label{thm:approximatestructure}`) impose no upper bound
relating `s₂ * m / (s₁ + s₂)` to `n`, and Theorem 4.1 lets `α > 0` be an arbitrary positive real,
whereas the proof (`main.tex:819, 837, 849`) explicitly invokes `α ≤ 1` and embeds progressions of
lengths `s₁ * m / (s₁ + s₂)` and `s₂ * m / (s₁ + s₂)` inside `[n]` (`s₂ * m ≤ (s₁ + s₂) * n`).
All three omitted conditions are necessary (`not_thm_easymain_structure_without_prog_fit`,
`not_thm_approximatestructure_without_prog_fit`, and
`not_thm_approximatestructure_unbounded_alpha`).
-/

public section

namespace Papers.arxiv_2108_06253

open Finset
open scoped Pointwise

/-! ### Symbolic power, logarithm, binomial, and progression-covering helpers -/

private lemma two_pow_cast (e : ℕ) : (((2 ^ e : ℕ) : ℝ)) = (2 : ℝ) ^ e := by
  simp

private lemma two_pow_add_self (e : ℕ) :
    (2 : ℝ) ^ e + (2 : ℝ) ^ e = (2 : ℝ) ^ (e + 1) := by
  rw [← two_mul, ← pow_succ']

private lemma two_pow_add_self_nat (e : ℕ) :
    (2 : ℕ) ^ e + (2 : ℕ) ^ e = (2 : ℕ) ^ (e + 1) := by
  rw [← two_mul, ← pow_succ']

private lemma two_pow_mul_two_pow {a b c : ℕ} (h : a + b = c) :
    (2 : ℝ) ^ a * (2 : ℝ) ^ b = (2 : ℝ) ^ c := by
  rw [← pow_add, h]

private lemma two_pow_sq {a b : ℕ} (h : 2 * a = b) :
    ((2 : ℝ) ^ a) ^ 2 = (2 : ℝ) ^ b := by
  rw [← pow_mul, mul_comm, h]

private lemma two_pow_cube {a b : ℕ} (h : 3 * a = b) :
    ((2 : ℝ) ^ a) ^ 3 = (2 : ℝ) ^ b := by
  rw [← pow_mul, mul_comm, h]

private lemma two_pow_le {a b : ℕ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ b :=
  pow_le_pow_right₀ (by norm_num) h

private lemma two_pow_lt {a b : ℕ} (h : a < b) : (2 : ℝ) ^ a < (2 : ℝ) ^ b :=
  pow_lt_pow_right₀ (by norm_num) h

private lemma nat_lt_two_pow (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    rw [pow_succ']
    omega

private lemma log_two_pow_bounds {e : ℕ} (he : 1 ≤ e) :
    (e : ℝ) / 2 < Real.log (((2 ^ e : ℕ) : ℝ)) ∧ Real.log (((2 ^ e : ℕ) : ℝ)) < (e : ℝ) := by
  have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he
  have hlog2_lo : 1 / 2 < Real.log 2 := by
    have he4 : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
    have hlog := Real.log_lt_log (Real.exp_pos 1) he4
    rw [Real.log_exp, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow,
      Nat.cast_ofNat] at hlog
    linarith only [hlog]
  have hlog2_hi : Real.log 2 < 1 := by
    have hlog := Real.log_lt_log (by norm_num) Real.exp_one_gt_two
    rwa [Real.log_exp] at hlog
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  exact ⟨by nlinarith only [he_pos, hlog2_lo], by nlinarith only [he_pos, hlog2_hi]⟩

private lemma two_pow_rpow_le {a b : ℕ} {q : ℝ} (hq : (a : ℝ) * q ≤ (b : ℝ)) :
    (((2 ^ a : ℕ) : ℝ)) ^ q ≤ ((2 ^ b : ℕ) : ℝ) := by
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast 2 a,
    ← Real.rpow_natCast 2 b, ← Real.rpow_mul (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hq

private lemma one_sub_exp_neg_gt_half {x : ℝ} (hx : 1 ≤ x) : 1 / 2 < 1 - Real.exp (-x) := by
  have hexp_le : Real.exp (-x) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith only [hx])
  have hexp_lt : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact (inv_lt_inv₀ (Real.exp_pos 1) (by norm_num)).mpr Real.exp_one_gt_two
  linarith only [hexp_le, hexp_lt]

private lemma natChoose_le_pow (n r : ℕ) : n.choose r ≤ n ^ r := by
  by_cases hlt : n < r
  · simp [Nat.choose_eq_zero_of_lt hlt]
  push Not at hlt
  have hreal : (n.choose r : ℝ) ≤ ((n ^ r : ℕ) : ℝ) := by
    rw [← Ring.choose_natCast, ringChoose_eq_prod_div_factorial, Nat.cast_pow]
    have hfac : (1 : ℝ) ≤ (r.factorial : ℝ) := by exact_mod_cast r.factorial_pos
    have hprod : ∏ i ∈ range r, ((n : ℝ) - (i : ℝ)) ≤ (n : ℝ) ^ r := by
      have hconst : (n : ℝ) ^ r = ∏ _ ∈ range r, (n : ℝ) := by rw [prod_const, card_range]
      rw [hconst]
      refine Finset.prod_le_prod₀ (fun i hi ↦ ?_) fun i _ ↦ by
        linarith [show (0 : ℝ) ≤ (i : ℝ) by positivity]
      have hir : (i : ℝ) < (r : ℝ) := by exact_mod_cast mem_range.mp hi
      have hrn : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlt
      linarith only [hir, hrn]
    exact (div_le_self (Finset.prod_nonneg fun i hi ↦ by
      have hir : (i : ℝ) < (r : ℝ) := by exact_mod_cast mem_range.mp hi
      have hrn : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlt
      linarith only [hir, hrn]) hfac).trans hprod
  exact_mod_cast hreal

private lemma pow_le_mul_natChoose (c k : ℕ) (hc : 1 ≤ c) : c ^ k ≤ (c * k).choose k := by
  have hc_r : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast k.factorial_pos
  have hk_prod : ∏ i ∈ range k, ((k : ℝ) - (i : ℝ)) = (k.factorial : ℝ) := by
    have h1 : (1 : ℝ) = Ring.choose (k : ℝ) k := by
      rw [Ring.choose_natCast, Nat.choose_self, Nat.cast_one]
    rw [ringChoose_eq_prod_div_factorial, eq_div_iff hfac_pos.ne', one_mul] at h1
    exact h1.symm
  have hreal : ((c ^ k : ℕ) : ℝ) ≤ ((c * k).choose k : ℝ) := by
    rw [← Ring.choose_natCast, ringChoose_eq_prod_div_factorial, le_div_iff₀ hfac_pos,
      Nat.cast_pow, Nat.cast_mul, ← hk_prod]
    have hconst : (c : ℝ) ^ k = ∏ _ ∈ range k, (c : ℝ) := by rw [prod_const, card_range]
    rw [hconst, ← prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun i hi ↦ ?_) fun i _ ↦ ?_
    · have hik : (i : ℝ) < (k : ℝ) := by exact_mod_cast mem_range.mp hi
      exact mul_nonneg (by positivity) (by linarith only [hik])
    · have hi_nn : (0 : ℝ) ≤ (i : ℝ) := by positivity
      nlinarith only [hc_r, hi_nn]
  exact_mod_cast hreal

private lemma eight_thousand_mul_choose_le {T r : ℕ} (hr : r ≤ T) :
    ((8000 * T).choose r : ℝ) ≤ (2 : ℝ) ^ (26 * T) := by
  have hr_le_n : r ≤ 8000 * T := hr.trans (Nat.le_mul_of_pos_left T (by decide))
  have hsum := add_pow (1 / 1000 : ℝ) (1 : ℝ) (8000 * T)
  have hterm :
      (1 / 1000 : ℝ) ^ r * (1 : ℝ) ^ (8000 * T - r) * ((8000 * T).choose r : ℝ) ≤
        ((1 / 1000 : ℝ) + 1) ^ (8000 * T) := by
    rw [hsum]
    have hpos : ∀ j ∈ range (8000 * T + 1),
        (0 : ℝ) ≤ (1 / 1000 : ℝ) ^ j * (1 : ℝ) ^ (8000 * T - j) * ((8000 * T).choose j : ℝ) :=
      fun _ _ ↦ by positivity
    exact single_le_sum hpos (mem_range.mpr (Nat.lt_succ_of_le hr_le_n))
  rw [one_pow, mul_one, mul_comm] at hterm
  have hexp_step : (1 / 1000 : ℝ) + 1 ≤ Real.exp (1 / 1000 : ℝ) := by
    linarith only [Real.add_one_le_exp (1 / 1000 : ℝ)]
  have hexp_pow : ((1 / 1000 : ℝ) + 1) ^ (8000 * T) ≤ (Real.exp 1) ^ (8 * T) := by
    calc ((1 / 1000 : ℝ) + 1) ^ (8000 * T)
        ≤ (Real.exp (1 / 1000 : ℝ)) ^ (8000 * T) :=
          pow_le_pow_left₀ (by positivity) hexp_step _
      _ = Real.exp (((8000 * T : ℕ) : ℝ) * (1 / 1000 : ℝ)) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (((8 * T : ℕ) : ℝ) * 1) := by congr 1; push_cast; ring
      _ = (Real.exp 1) ^ (8 * T) := Real.exp_nat_mul 1 (8 * T)
  have he4 : Real.exp 1 ≤ (2 : ℝ) ^ 2 := by
    have hlt := Real.exp_one_lt_d9
    linarith only [hlt, show (2.7182818286 : ℝ) ≤ (2 : ℝ) ^ 2 by norm_num]
  have hexp_two : (Real.exp 1) ^ (8 * T) ≤ (2 : ℝ) ^ (16 * T) := by
    calc (Real.exp 1) ^ (8 * T)
        ≤ ((2 : ℝ) ^ 2) ^ (8 * T) := pow_le_pow_left₀ (Real.exp_pos 1).le he4 _
      _ = (2 : ℝ) ^ (16 * T) := by rw [← pow_mul]; congr 1; ring
  have h1000 : (1000 : ℝ) ^ r ≤ (2 : ℝ) ^ (10 * T) := by
    calc (1000 : ℝ) ^ r
        ≤ (1000 : ℝ) ^ T := pow_le_pow_right₀ (by norm_num) hr
      _ ≤ ((2 : ℝ) ^ 10) ^ T := pow_le_pow_left₀ (by norm_num) (by norm_num) T
      _ = (2 : ℝ) ^ (10 * T) := by rw [← pow_mul]
  have hchoose_le : ((8000 * T).choose r : ℝ) ≤
      ((1 / 1000 : ℝ) + 1) ^ (8000 * T) * (1000 : ℝ) ^ r := by
    have hmul := mul_le_mul_of_nonneg_right hterm (by positivity : (0 : ℝ) ≤ (1000 : ℝ) ^ r)
    have hcancel :
        ((8000 * T).choose r : ℝ) * (1 / 1000 : ℝ) ^ r * (1000 : ℝ) ^ r =
          ((8000 * T).choose r : ℝ) := by
      rw [mul_assoc, ← mul_pow, show (1 / 1000 : ℝ) * 1000 = 1 by norm_num, one_pow, mul_one]
    rwa [hcancel] at hmul
  calc ((8000 * T).choose r : ℝ)
      ≤ ((1 / 1000 : ℝ) + 1) ^ (8000 * T) * (1000 : ℝ) ^ r := hchoose_le
    _ ≤ (2 : ℝ) ^ (16 * T) * (2 : ℝ) ^ (10 * T) :=
        mul_le_mul (hexp_pow.trans hexp_two) h1000 (by positivity) (by positivity)
    _ = (2 : ℝ) ^ (26 * T) := two_pow_mul_two_pow (by ring)

private lemma exists_prog_superset_inter_natInterval {d : ℤ} {P : Finset ℤ} {n L_max : ℕ}
    (hP : IsIntArithProg d P) (hlen : #P ≤ L_max) (hQ : 2 ≤ #(P ∩ natInterval n)) :
    ∃ p ∈ natInterval n ×ˢ Icc (1 : ℤ) (n : ℤ),
      P ∩ natInterval n ⊆ intArithProg p.1 p.2 L_max := by
  let Q := P ∩ natInterval n
  have hQ_ne : Q.Nonempty := card_pos.mp (Nat.lt_of_lt_of_le (by decide) hQ)
  let q₀ := Q.min' hQ_ne
  let q₁ := Q.max' hQ_ne
  have hq₀_lt_q₁ : q₀ < q₁ := by
    by_contra hge
    have heq : q₀ = q₁ := le_antisymm (min'_le Q q₁ (max'_mem Q hQ_ne)) (by omega)
    have hsub1 : Q ⊆ {q₀} := fun x hx ↦ mem_singleton.mpr
      (le_antisymm (heq ▸ le_max' Q x hx) (min'_le Q x hx))
    have hc1 : #Q ≤ 1 := (card_le_card hsub1).trans (by simp)
    have hQ' : 2 ≤ #Q := hQ
    omega
  have hq₀_nat : q₀ ∈ natInterval n := (mem_inter.mp (min'_mem Q hQ_ne)).2
  have hq₁_nat : q₁ ∈ natInterval n := (mem_inter.mp (max'_mem Q hQ_ne)).2
  obtain ⟨hd_pos, a, L, rfl⟩ := isIntArithProg_iff.mp hP
  have hL_le : L ≤ L_max := by rwa [card_intArithProg hd_pos.ne' L] at hlen
  obtain ⟨k₀, _, hq₀_eq⟩ := mem_intArithProg_iff.mp (mem_inter.mp (min'_mem Q hQ_ne)).1
  obtain ⟨k₁, _, hq₁_eq⟩ := mem_intArithProg_iff.mp (mem_inter.mp (max'_mem Q hQ_ne)).1
  have hk₀_lt_k₁ : k₀ < k₁ := by
    by_contra hle
    have : (k₁ : ℤ) * d ≤ (k₀ : ℤ) * d := mul_le_mul_of_nonneg_right (by omega) hd_pos.le
    have h1 : a + (k₀ : ℤ) * d = q₀ := hq₀_eq
    have h2 : a + (k₁ : ℤ) * d = q₁ := hq₁_eq
    omega
  have hd_le_n : d ≤ (n : ℤ) := by
    have hdiff : 1 * d ≤ ((k₁ : ℤ) - (k₀ : ℤ)) * d :=
      mul_le_mul_of_nonneg_right (by omega) hd_pos.le
    have h1 := (mem_natInterval_iff.mp hq₀_nat).1
    have h2 := (mem_natInterval_iff.mp hq₁_nat).2
    have hid : ((k₁ : ℤ) - (k₀ : ℤ)) * d = q₁ - q₀ := by
      rw [← show a + (k₁ : ℤ) * d = q₁ from hq₁_eq, ← show a + (k₀ : ℤ) * d = q₀ from hq₀_eq]
      ring
    omega
  refine ⟨(q₀, d), mem_product.mpr ⟨hq₀_nat, mem_Icc.mpr ⟨by omega, hd_le_n⟩⟩, ?_⟩
  intro x hx
  have hq₀_le_x : q₀ ≤ x := min'_le Q x hx
  obtain ⟨j, hjL, hx_eq⟩ := mem_intArithProg_iff.mp (mem_inter.mp hx).1
  have hk₀_le_j : k₀ ≤ j := by
    by_contra hlt
    have : (j : ℤ) * d < (k₀ : ℤ) * d := mul_lt_mul_of_pos_right (by omega) hd_pos
    have h1 : a + (k₀ : ℤ) * d = q₀ := hq₀_eq
    have h2 : a + (j : ℤ) * d = x := hx_eq
    omega
  rw [mem_intArithProg_iff]
  refine ⟨j - k₀, by omega, ?_⟩
  dsimp
  rw [Int.ofNat_sub hk₀_le_j, ← show a + (k₀ : ℤ) * d = q₀ from hq₀_eq, ← hx_eq]
  ring

private lemma log_two_pow_rpow4_le {e : ℕ} (he1 : 1 ≤ e) (he256 : e ≤ 256) :
    Real.log (((2 ^ e : ℕ) : ℝ)) ^ ((1 : ℝ) / 4) ≤ 4 := by
  have hlog := log_two_pow_bounds he1
  have hlog_pos : 0 < Real.log (((2 ^ e : ℕ) : ℝ)) := by
    have : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he1
    linarith only [hlog.1, this]
  have hlog_le : Real.log (((2 ^ e : ℕ) : ℝ)) ≤ (4 : ℝ) ^ (4 : ℕ) := by
    have he_r : (e : ℝ) ≤ (4 : ℝ) ^ (4 : ℕ) := by
      calc (e : ℝ) ≤ ((256 : ℕ) : ℝ) := by exact_mod_cast he256
        _ = (4 : ℝ) ^ (4 : ℕ) := by norm_num
    linarith only [hlog.2, he_r]
  calc Real.log (((2 ^ e : ℕ) : ℝ)) ^ ((1 : ℝ) / 4)
      ≤ ((4 : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow hlog_pos.le hlog_le (by norm_num)
    _ = 4 := by
        rw [← Real.rpow_natCast 4 4, ← Real.rpow_mul (by norm_num)]; norm_num

private lemma log_two_pow_inv_cubed_ge {e : ℕ} (he1 : 1 ≤ e) (he256 : e ≤ 256) :
    (2 : ℝ)⁻¹ ^ 24 ≤ (Real.log (((2 ^ e : ℕ) : ℝ)))⁻¹ ^ 3 := by
  have hlog := log_two_pow_bounds he1
  have hlog_pos : 0 < Real.log (((2 ^ e : ℕ) : ℝ)) := by
    have : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he1
    linarith only [hlog.1, this]
  have hlog_le : Real.log (((2 ^ e : ℕ) : ℝ)) ≤ (2 : ℝ) ^ 8 := by
    have he_r : (e : ℝ) ≤ (2 : ℝ) ^ 8 := by
      calc (e : ℝ) ≤ ((256 : ℕ) : ℝ) := by exact_mod_cast he256
        _ = (2 : ℝ) ^ 8 := by norm_num
    linarith only [hlog.2, he_r]
  have hinv := inv_anti₀ hlog_pos hlog_le
  calc (2 : ℝ)⁻¹ ^ 24 = (((2 : ℝ) ^ 8)⁻¹) ^ 3 := by ring
    _ ≤ (Real.log (((2 ^ e : ℕ) : ℝ)))⁻¹ ^ 3 := pow_le_pow_left₀ (by positivity) hinv 3

private lemma sqrt_log_two_pow_bounds {e : ℕ} (he2 : 2 ≤ e) (he256 : e ≤ 256) :
    1 ≤ Real.sqrt (Real.log (((2 ^ e : ℕ) : ℝ))) ∧
      Real.sqrt (Real.log (((2 ^ e : ℕ) : ℝ))) ≤ 16 := by
  have hlog := log_two_pow_bounds (by omega : 1 ≤ e)
  have he_r : (2 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he2
  have he_ub : (e : ℝ) ≤ 256 := by exact_mod_cast he256
  have hlog_pos : 0 < Real.log (((2 ^ e : ℕ) : ℝ)) := by linarith only [hlog.1, he_r]
  refine ⟨?_, ?_⟩
  · rw [Real.le_sqrt (by norm_num) hlog_pos.le]; linarith only [hlog.1, he_r]
  · rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by linarith only [hlog.2, he_ub]⟩

private lemma counterexample_prob_lt_of_subset {F : Finset ℤ × Finset ℤ → Prop}
    {dF : DecidablePred F} {B H : Finset (Finset ℤ × Finset ℤ)} {q : ℝ}
    (hB_pos : 0 < #B) (hq : 1 / 2 < 1 - Real.exp (-q))
    (hfrac : 2 * #H ≤ #B)
    (hsub : @Finset.filter _ F dF B ⊆ H) :
    (#(@Finset.filter _ F dF B) : ℝ) < (1 - Real.exp (-q)) * (#B : ℝ) := by
  have h1 : (#(@Finset.filter _ F dF B) : ℝ) ≤ (#H : ℝ) :=
    Nat.cast_le.mpr (card_le_card hsub)
  have h2 : (#H : ℝ) ≤ (1 / 2) * (#B : ℝ) := by
    have hr : 2 * (#H : ℝ) ≤ (#B : ℝ) := by exact_mod_cast hfrac
    linarith only [hr]
  exact (h1.trans h2).trans_lt (mul_lt_mul_of_pos_right hq (Nat.cast_pos.mpr hB_pos))

/-! ### Genuine-carrier counterexamples for Theorem 1.1 and Theorem 4.1 -/

/-- Infinite family of counterexamples on genuine `Finset ℤ` carriers (`s₁ = k`, `s₂ = 7k`,
`n = 8k`, `m = 16k`, `k = (1000 * M)^4`, `c = 1/7`, `δ = 1/2`) demonstrating that without the
progression-fit condition `s₂ * m ≤ (s₁ + s₂) * n`, Theorem 1.1 (`\label{thm:easymain_structure}`)
fails even for arbitrarily large `n` and arbitrarily small `η` in `m ≤ η * s₂² / (log n)³`. -/
theorem not_thm_easymain_structure_without_prog_fit :
    ∃ (c δ : ℝ), 0 < c ∧ c ≤ 1 ∧ 0 < δ ∧ δ < 1 ∧
    ∀ (η : ℝ) (_hη : 0 < η) (N₀ : ℕ),
      ∃ (n s₂ s₁ m : ℕ),
        N₀ ≤ n ∧ 1 ≤ s₁ ∧ s₁ ≤ s₂ ∧ s₂ ≤ n ∧ c * (s₂ : ℝ) ≤ (s₁ : ℝ) ∧
        s₁ + s₂ ≤ m ∧ (m : ℝ) ≤ η * (s₂ : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 3 ∧
        (boundedSumsetPairs (natInterval n) (natInterval n) s₁ s₂ m).Nonempty ∧
        (#(@Finset.filter (Finset ℤ × Finset ℤ)
            (fun X ↦ ∃ (d : ℤ) (P₁ P₂ : Finset ℤ),
              IsIntArithProg d P₁ ∧ IsIntArithProg d P₂ ∧
              (#P₁ : ℝ) ≤ (1 + 1 / 4) * ((s₁ : ℝ) * (m : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ))) ∧
              (#P₂ : ℝ) ≤ (1 + 1 / 4) * ((s₂ : ℝ) * (m : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ))) ∧
              (#(X.1 \ P₁) : ℝ) ≤ (1 / 1000 : ℝ) * (s₁ : ℝ) ∧
              (#(X.2 \ P₂) : ℝ) ≤ (1 / 1000 : ℝ) * (s₂ : ℝ))
            (Classical.decPred _)
            (boundedSumsetPairs (natInterval n) (natInterval n) s₁ s₂ m)) : ℝ) <
          (1 - δ) * (#(boundedSumsetPairs (natInterval n) (natInterval n) s₁ s₂ m) : ℝ) := by
  classical
  refine ⟨1 / 7, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro η hη N₀
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (max (1 / η) (N₀ : ℝ))
  have hM_pos : 1 ≤ M := by
    have h0 : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (by positivity) ((le_max_left _ _).trans hM_gt.le)
    exact Nat.succ_le_of_lt (by exact_mod_cast h0)
  have hN₀_M : N₀ ≤ M := by
    exact_mod_cast ((le_max_right _ _).trans hM_gt.le)
  have hηM : 1 ≤ η * (M : ℝ) := by
    have hlt : 1 / η < (M : ℝ) := lt_of_le_of_lt (le_max_left _ _) hM_gt
    exact ((div_lt_iff₀ hη).mp hlt).le.trans_eq (mul_comm _ _)
  let T_max : ℕ := 1000 ^ 3 * M ^ 4
  let k : ℕ := 1000 * T_max
  let s₁ : ℕ := k
  let s₂ : ℕ := 7 * k
  let n : ℕ := 8 * k
  let m : ℕ := 16 * k
  let L_max : ℕ := 2500 * T_max
  have hT_pos : 1 ≤ T_max := Nat.mul_pos (by decide) (Nat.pow_pos hM_pos)
  have hk_pos : 1 ≤ k := Nat.mul_pos (by decide) hT_pos
  have hn_eq_8000T : n = 8000 * T_max := by dsimp [n, k]; ring
  have hk_eq_pow : k = (1000 * M) ^ 4 := by dsimp [k, T_max]; ring
  have hn_ge_N₀ : N₀ ≤ n := by
    calc N₀ ≤ M := hN₀_M
      _ ≤ M ^ 4 := Nat.le_self_pow (by decide) M
      _ ≤ T_max := Nat.le_mul_of_pos_left (M ^ 4) (by decide)
      _ ≤ n := by dsimp [n, k]; omega
  have hm_hi : (m : ℝ) ≤ η * (s₂ : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 3 := by
    have hn_ge8 : 8 ≤ n := by dsimp [n]; omega
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hn_le_pow4 : (n : ℝ) ≤ (2000 * (M : ℝ)) ^ 4 := by
      have hnat : n ≤ (2000 * M) ^ 4 := by
        rw [show n = 8 * k from rfl, hk_eq_pow]
        calc 8 * (1000 * M) ^ 4 ≤ 16 * (1000 * M) ^ 4 := by omega
          _ = (2000 * M) ^ 4 := by ring
      exact_mod_cast hnat
    have h2000_pos : (0 : ℝ) < 2000 * (M : ℝ) := by positivity
    have hlog_le : Real.log (n : ℝ) ≤ 8000 * (M : ℝ) := by
      calc Real.log (n : ℝ)
          ≤ Real.log ((2000 * (M : ℝ)) ^ 4) := Real.log_le_log (by positivity) hn_le_pow4
        _ = 4 * Real.log (2000 * (M : ℝ)) := by rw [Real.log_pow]; norm_num
        _ ≤ 4 * (2000 * (M : ℝ) - 1) :=
            mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h2000_pos) (by norm_num)
        _ ≤ 8000 * (M : ℝ) := by linarith
    have hlog3_le : (Real.log (n : ℝ)) ^ 3 ≤ 8000 ^ 3 * (M : ℝ) ^ 3 := by
      calc (Real.log (n : ℝ)) ^ 3
          ≤ (8000 * (M : ℝ)) ^ 3 := pow_le_pow_left₀ hlog_pos.le hlog_le 3
        _ = 8000 ^ 3 * (M : ℝ) ^ 3 := by ring
    have hk_r : (k : ℝ) = (1000 : ℝ) ^ 4 * (M : ℝ) ^ 4 := by
      rw [hk_eq_pow]; push_cast; ring
    have hmul_le : (m : ℝ) * (Real.log (n : ℝ)) ^ 3 ≤ η * (s₂ : ℝ) ^ 2 := by
      calc (m : ℝ) * (Real.log (n : ℝ)) ^ 3
          ≤ (16 * (k : ℝ)) * (8000 ^ 3 * (M : ℝ) ^ 3) := by
            refine mul_le_mul (by dsimp [m]; push_cast; rfl) hlog3_le (by positivity)
              (by positivity)
        _ = (16 * 8 ^ 3 : ℝ) * (1000 : ℝ) ^ 7 * (M : ℝ) ^ 7 := by rw [hk_r]; ring
        _ ≤ (49 * 1000 : ℝ) * (1000 : ℝ) ^ 7 * (M : ℝ) ^ 7 := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
        _ = 49 * (1000 : ℝ) ^ 8 * (M : ℝ) ^ 7 * 1 := by ring
        _ ≤ 49 * (1000 : ℝ) ^ 8 * (M : ℝ) ^ 7 * (η * (M : ℝ)) :=
            mul_le_mul_of_nonneg_left hηM (by positivity)
        _ = η * (s₂ : ℝ) ^ 2 := by dsimp [s₂]; push_cast; rw [hk_r]; ring
    exact (le_div_iff₀ (pow_pos hlog_pos 3)).mpr hmul_le
  have hbnd_eq : boundedSumsetPairs (natInterval n) (natInterval n) s₁ s₂ m =
      (natInterval n).powersetCard s₁ ×ˢ (natInterval n).powersetCard s₂ := by
    rw [boundedSumsetPairs_def, filter_true_of_mem]
    intro X hX
    rw [mem_product, mem_powersetCard, mem_powersetCard] at hX
    have hsub : X.1 + X.2 ⊆ Icc (2 : ℤ) ((2 * n : ℕ) : ℤ) := by
      intro z hz
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hz
      have ha' := mem_natInterval_iff.mp (hX.1.1 ha)
      have hb' := mem_natInterval_iff.mp (hX.2.1 hb)
      rw [mem_Icc]; omega
    calc #(X.1 + X.2) ≤ #(Icc (2 : ℤ) ((2 * n : ℕ) : ℤ)) := card_le_card hsub
      _ ≤ m := by rw [Int.card_Icc]; dsimp [n, m]; omega
  have hbnd_card : #(boundedSumsetPairs (natInterval n) (natInterval n) s₁ s₂ m) =
      n.choose s₁ * n.choose s₂ := by
    rw [hbnd_eq, card_product, card_powersetCard, card_powersetCard, card_natInterval]
  have hbnd_pos : 0 < #(boundedSumsetPairs (natInterval n) (natInterval n) s₁ s₂ m) := by
    rw [hbnd_card]
    exact Nat.mul_pos (Nat.choose_pos (by dsimp [n, s₁]; omega))
      (Nat.choose_pos (by dsimp [n, s₂]; omega))
  refine ⟨n, s₂, s₁, m, hn_ge_N₀, hk_pos, by dsimp [s₁, s₂]; omega,
    by dsimp [s₂, n]; omega, by dsimp [s₁, s₂]; push_cast; linarith,
    by dsimp [s₁, s₂, m]; omega, hm_hi, card_pos.mp hbnd_pos, ?_⟩
  have hP₁_eq : (1 + 1 / 4 : ℝ) * ((s₁ : ℝ) * (m : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ))) = (L_max : ℝ) := by
    have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk_pos
    dsimp [s₁, s₂, m, L_max, k]
    push_cast
    field_simp
    ring
  have hT₁_eq : (1 / 1000 : ℝ) * (s₁ : ℝ) = (T_max : ℝ) := by
    dsimp [s₁, k]; push_cast; ring
  let GoodX₁ := ((natInterval n).powersetCard s₁).filter (fun X₁ ↦
    ∃ (d : ℤ) (P₁ : Finset ℤ),
      IsIntArithProg d P₁ ∧ (#P₁ : ℝ) ≤ (L_max : ℝ) ∧ (#(X₁ \ P₁) : ℝ) ≤ (T_max : ℝ))
  let Pairs := natInterval n ×ˢ Icc (1 : ℤ) (n : ℤ)
  let YFam := Pairs.biUnion (fun p ↦ (intArithProg p.1 p.2 L_max).powerset)
  let ZFam := (range (T_max + 1)).biUnion (fun r ↦ (natInterval n).powersetCard r)
  have hGood_sub : GoodX₁ ⊆ (YFam ×ˢ ZFam).image (fun yz ↦ yz.2 ∪ yz.1) := by
    intro X₁ hX₁
    rw [mem_filter, mem_powersetCard] at hX₁
    obtain ⟨⟨hX₁_sub, hX₁_card⟩, d, P₁, hP₁_ap, hP₁_le, hsd_le⟩ := hX₁
    have hP₁_nat : #P₁ ≤ L_max := by exact_mod_cast hP₁_le
    have hsd_nat : #(X₁ \ P₁) ≤ T_max := by exact_mod_cast hsd_le
    have hQ_ge2 : 2 ≤ #(P₁ ∩ natInterval n) := by
      have hpart := card_inter_add_card_sdiff X₁ P₁
      have hsub_inter : X₁ ∩ P₁ ⊆ P₁ ∩ natInterval n :=
        subset_inter inter_subset_right (inter_subset_left.trans hX₁_sub)
      have hc := card_le_card hsub_inter
      dsimp [s₁, k] at hX₁_card
      omega
    obtain ⟨p, hp, hQ_sub⟩ := exists_prog_superset_inter_natInterval hP₁_ap hP₁_nat hQ_ge2
    let P' := intArithProg p.1 p.2 L_max
    have hsd_sub : X₁ \ P' ⊆ X₁ \ P₁ := fun x hx ↦ by
      rw [mem_sdiff] at hx ⊢
      refine ⟨hx.1, fun hxP ↦ hx.2 (hQ_sub (mem_inter.mpr ⟨hxP, hX₁_sub hx.1⟩))⟩
    have hZ_le : #(X₁ \ P') ≤ T_max := (card_le_card hsd_sub).trans hsd_nat
    rw [mem_image]
    refine ⟨(X₁ ∩ P', X₁ \ P'), mem_product.mpr ⟨?_, ?_⟩, sdiff_union_inter X₁ P'⟩
    · exact mem_biUnion.mpr ⟨p, hp, mem_powerset.mpr inter_subset_right⟩
    · exact mem_biUnion.mpr ⟨#(X₁ \ P'), mem_range.mpr (by omega),
        mem_powersetCard.mpr ⟨sdiff_subset.trans hX₁_sub, rfl⟩⟩
  have hYFam_card : (#YFam : ℝ) ≤ (n : ℝ) ^ 2 * (2 : ℝ) ^ (2500 * T_max) := by
    have hPairs_card : #Pairs = n ^ 2 := by
      rw [card_product, card_natInterval, Int.card_Icc]
      have : ((n : ℤ) + 1 - 1).toNat = n := by omega
      rw [this, sq]
    have hY_nat : #YFam ≤ n ^ 2 * 2 ^ L_max := by
      calc #YFam ≤ ∑ p ∈ Pairs, #((intArithProg p.1 p.2 L_max).powerset) := card_biUnion_le
        _ ≤ ∑ _p ∈ Pairs, 2 ^ L_max := sum_le_sum fun p hp ↦ by
            rw [card_powerset, card_intArithProg (by
              have := (mem_Icc.mp (mem_product.mp hp).2).1; omega)]
        _ = n ^ 2 * 2 ^ L_max := by rw [sum_const, smul_eq_mul, hPairs_card]
    exact_mod_cast hY_nat
  have hZFam_card : (#ZFam : ℝ) ≤ ((T_max + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (26 * T_max) := by
    have hZ_r : (#ZFam : ℝ) ≤ ∑ r ∈ range (T_max + 1), (n.choose r : ℝ) := by
      have hnat : #ZFam ≤ ∑ r ∈ range (T_max + 1), n.choose r := by
        calc #ZFam ≤ ∑ r ∈ range (T_max + 1), #((natInterval n).powersetCard r) := card_biUnion_le
          _ = ∑ r ∈ range (T_max + 1), n.choose r := sum_congr rfl fun r _ ↦ by
              rw [card_powersetCard, card_natInterval]
      exact_mod_cast hnat
    calc (#ZFam : ℝ) ≤ ∑ r ∈ range (T_max + 1), (n.choose r : ℝ) := hZ_r
      _ ≤ ∑ _r ∈ range (T_max + 1), (2 : ℝ) ^ (26 * T_max) := sum_le_sum fun r hr ↦ by
          rw [hn_eq_8000T]
          exact eight_thousand_mul_choose_le (Nat.lt_succ_iff.mp (mem_range.mp hr))
      _ = ((T_max + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (26 * T_max) := by
          rw [sum_const, card_range, nsmul_eq_mul]
  have hGoodX₁_lt : 2 * #GoodX₁ < n.choose s₁ := by
    have hGood_le : (#GoodX₁ : ℝ) ≤ (#YFam : ℝ) * (#ZFam : ℝ) := by
      have hnat : #GoodX₁ ≤ #YFam * #ZFam := by
        calc #GoodX₁ ≤ #((YFam ×ˢ ZFam).image (fun yz ↦ yz.2 ∪ yz.1)) := card_le_card hGood_sub
          _ ≤ #(YFam ×ˢ ZFam) := card_image_le
          _ = #YFam * #ZFam := card_product YFam ZFam
      exact_mod_cast hnat
    have hpoly_nat : 2 * n ^ 2 * (T_max + 1) < 2 ^ (474 * T_max) := by
      have hT1 : T_max + 1 ≤ 2 * T_max := by omega
      have h28 : 4 * 8000 ^ 2 < 2 ^ 28 := by decide
      have hT3 : T_max ^ 3 ≤ 2 ^ (3 * T_max) := by
        calc T_max ^ 3 ≤ (2 ^ T_max) ^ 3 := Nat.pow_le_pow_left (nat_lt_two_pow T_max).le 3
          _ = 2 ^ (3 * T_max) := by rw [← pow_mul, mul_comm]
      have hexp : 28 + 3 * T_max ≤ 474 * T_max := by omega
      calc 2 * n ^ 2 * (T_max + 1)
          ≤ 2 * (8000 * T_max) ^ 2 * (2 * T_max) := by
            rw [hn_eq_8000T]; exact Nat.mul_le_mul_left _ hT1
        _ = (4 * 8000 ^ 2) * T_max ^ 3 := by ring
        _ < 2 ^ 28 * T_max ^ 3 := Nat.mul_lt_mul_of_pos_right h28 (Nat.pow_pos hT_pos)
        _ ≤ 2 ^ 28 * 2 ^ (3 * T_max) := Nat.mul_le_mul_left _ hT3
        _ = 2 ^ (28 + 3 * T_max) := (pow_add 2 28 (3 * T_max)).symm
        _ ≤ 2 ^ (474 * T_max) := Nat.pow_le_pow_right (by decide) hexp
    have hpoly_r : (2 * (n : ℝ) ^ 2 * ((T_max + 1 : ℕ) : ℝ)) < (2 : ℝ) ^ (474 * T_max) := by
      exact_mod_cast hpoly_nat
    have h8k_le : (2 : ℝ) ^ (3000 * T_max) ≤ (n.choose s₁ : ℝ) := by
      have hnat : 8 ^ k ≤ n.choose s₁ := by
        change 8 ^ k ≤ (8 * k).choose k
        exact pow_le_mul_natChoose 8 k (by decide)
      have hreal : ((8 ^ k : ℕ) : ℝ) ≤ (n.choose s₁ : ℝ) := by exact_mod_cast hnat
      refine hreal.trans_eq' ?_
      rw [Nat.cast_pow, Nat.cast_ofNat, show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_mul]
      congr 1
      dsimp [k]
      ring
    have hlt_r : 2 * (#GoodX₁ : ℝ) < (n.choose s₁ : ℝ) := by
      calc 2 * (#GoodX₁ : ℝ)
          ≤ 2 * ((n : ℝ) ^ 2 * (2 : ℝ) ^ (2500 * T_max) *
              (((T_max + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (26 * T_max))) := by
            exact mul_le_mul_of_nonneg_left
              (hGood_le.trans (mul_le_mul hYFam_card hZFam_card (by positivity) (by positivity)))
              (by norm_num)
        _ = (2 * (n : ℝ) ^ 2 * ((T_max + 1 : ℕ) : ℝ)) *
              ((2 : ℝ) ^ (2500 * T_max) * (2 : ℝ) ^ (26 * T_max)) := by ring
        _ = (2 * (n : ℝ) ^ 2 * ((T_max + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ (2526 * T_max) := by
            rw [← pow_add, show 2500 * T_max + 26 * T_max = 2526 * T_max by ring]
        _ < (2 : ℝ) ^ (474 * T_max) * (2 : ℝ) ^ (2526 * T_max) :=
            mul_lt_mul_of_pos_right hpoly_r (by positivity)
        _ = (2 : ℝ) ^ (3000 * T_max) := by
            rw [← pow_add, show 474 * T_max + 2526 * T_max = 3000 * T_max by ring]
        _ ≤ (n.choose s₁ : ℝ) := h8k_le
    exact_mod_cast hlt_r
  have hsub_good :
      @Finset.filter (Finset ℤ × Finset ℤ)
        (fun X ↦ ∃ (d : ℤ) (P₁ P₂ : Finset ℤ),
          IsIntArithProg d P₁ ∧ IsIntArithProg d P₂ ∧
          (#P₁ : ℝ) ≤ (1 + 1 / 4) * ((s₁ : ℝ) * (m : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ))) ∧
          (#P₂ : ℝ) ≤ (1 + 1 / 4) * ((s₂ : ℝ) * (m : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ))) ∧
          (#(X.1 \ P₁) : ℝ) ≤ (1 / 1000 : ℝ) * (s₁ : ℝ) ∧
          (#(X.2 \ P₂) : ℝ) ≤ (1 / 1000 : ℝ) * (s₂ : ℝ))
        (Classical.decPred _) (boundedSumsetPairs (natInterval n) (natInterval n) s₁ s₂ m) ⊆
      GoodX₁ ×ˢ (natInterval n).powersetCard s₂ := by
    intro X hX
    rw [hbnd_eq] at hX
    rw [mem_filter, mem_product] at hX
    rw [mem_product, mem_filter]
    obtain ⟨⟨hX₁, hX₂⟩, d, P₁, _, hP₁_ap, _, hP₁_le, _, hsd₁, _⟩ := hX
    rw [hP₁_eq] at hP₁_le
    rw [hT₁_eq] at hsd₁
    exact ⟨⟨hX₁, d, P₁, hP₁_ap, hP₁_le, hsd₁⟩, hX₂⟩
  have hF_lt_nat :
      2 * #(@Finset.filter (Finset ℤ × Finset ℤ)
        (fun X ↦ ∃ (d : ℤ) (P₁ P₂ : Finset ℤ),
          IsIntArithProg d P₁ ∧ IsIntArithProg d P₂ ∧
          (#P₁ : ℝ) ≤ (1 + 1 / 4) * ((s₁ : ℝ) * (m : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ))) ∧
          (#P₂ : ℝ) ≤ (1 + 1 / 4) * ((s₂ : ℝ) * (m : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ))) ∧
          (#(X.1 \ P₁) : ℝ) ≤ (1 / 1000 : ℝ) * (s₁ : ℝ) ∧
          (#(X.2 \ P₂) : ℝ) ≤ (1 / 1000 : ℝ) * (s₂ : ℝ))
        (Classical.decPred _) (boundedSumsetPairs (natInterval n) (natInterval n) s₁ s₂ m)) <
      #(boundedSumsetPairs (natInterval n) (natInterval n) s₁ s₂ m) := by
    have hcs₂_pos : 0 < n.choose s₂ := Nat.choose_pos (by dsimp [s₂, n]; omega)
    calc 2 * #(@Finset.filter (Finset ℤ × Finset ℤ) _ (Classical.decPred _)
            (boundedSumsetPairs (natInterval n) (natInterval n) s₁ s₂ m))
        ≤ 2 * #(GoodX₁ ×ˢ (natInterval n).powersetCard s₂) :=
          Nat.mul_le_mul_left 2 (card_le_card hsub_good)
      _ = (2 * #GoodX₁) * n.choose s₂ := by
          rw [card_product, card_powersetCard, card_natInterval]; ring
      _ < n.choose s₁ * n.choose s₂ := Nat.mul_lt_mul_of_pos_right hGoodX₁_lt hcs₂_pos
      _ = #(boundedSumsetPairs (natInterval n) (natInterval n) s₁ s₂ m) := hbnd_card.symm
  have hF_lt_r : (2 : ℝ) * (#(@Finset.filter (Finset ℤ × Finset ℤ)
      (fun X ↦ ∃ (d : ℤ) (P₁ P₂ : Finset ℤ),
        IsIntArithProg d P₁ ∧ IsIntArithProg d P₂ ∧
        (#P₁ : ℝ) ≤ (1 + 1 / 4) * ((s₁ : ℝ) * (m : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ))) ∧
        (#P₂ : ℝ) ≤ (1 + 1 / 4) * ((s₂ : ℝ) * (m : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ))) ∧
        (#(X.1 \ P₁) : ℝ) ≤ (1 / 1000 : ℝ) * (s₁ : ℝ) ∧
        (#(X.2 \ P₂) : ℝ) ≤ (1 / 1000 : ℝ) * (s₂ : ℝ))
      (Classical.decPred _) (boundedSumsetPairs (natInterval n) (natInterval n) s₁ s₂ m)) : ℝ) <
      (#(boundedSumsetPairs (natInterval n) (natInterval n) s₁ s₂ m) : ℝ) := by
    exact_mod_cast hF_lt_nat
  linarith only [hF_lt_r]

/-- Counterexample on genuine `Finset ℤ` carriers (`s₁ = 2^237`, `s₂ = 7 * 2^237`, `n = 2^240`,
`m = 2^241`, `α = 1`) demonstrating that without the progression-fit condition
`s₂ * m ≤ (s₁ + s₂) * n`, all printed hypotheses of `\label{thm:approximatestructure}` hold with
`boundedSumsetPairs` nonempty while fewer than half of the bounded-sumset pairs admit the claimed
approximate progression cover. -/
theorem not_thm_approximatestructure_without_prog_fit :
    ∃ (s₁ s₂ n m : ℕ) (α : ℝ),
      0 < α ∧ α ≤ 1 ∧
      1 ≤ s₁ ∧ s₁ ≤ s₂ ∧
      2 ^ 10 * α⁻¹ * ((s₁ : ℝ) + (s₂ : ℝ)) ^ ((11 : ℝ) / 12) *
        Real.log (n : ℝ) ^ ((1 : ℝ) / 4) ≤ (s₁ : ℝ) ∧
      (1 + α) * ((s₁ : ℝ) + (s₂ : ℝ)) ≤ (m : ℝ) ∧
      (m : ℝ) < 2⁻¹ ^ 108 * α ^ 12 * (s₁ : ℝ) ^ 12 *
        ((s₁ : ℝ) + (s₂ : ℝ))⁻¹ ^ 10 * (Real.log (n : ℝ))⁻¹ ^ 3 ∧
      (boundedSumsetPairs (natInterval n) (natInterval n) s₁ s₂ m).Nonempty ∧
      (#(@Finset.filter (Finset ℤ × Finset ℤ)
          (fun X ↦ ∃ (d : ℤ) (P₁ P₂ T₁ T₂ : Finset ℤ),
            IsIntArithProg d P₁ ∧ IsIntArithProg d P₂ ∧
            T₁ ⊆ X.1 ∧ T₂ ⊆ X.2 ∧
            (#T₁ : ℝ) ≤ 2 ^ 11 * α⁻¹ * (m : ℝ) ^ ((1 : ℝ) / 6) *
              ((s₁ : ℝ) + (s₂ : ℝ)) ^ ((2 : ℝ) / 3) * Real.sqrt (Real.log (n : ℝ)) ∧
            (#T₂ : ℝ) ≤ 2 ^ 11 * α⁻¹ * (m : ℝ) ^ ((1 : ℝ) / 6) *
              ((s₁ : ℝ) + (s₂ : ℝ)) ^ ((2 : ℝ) / 3) * Real.sqrt (Real.log (n : ℝ)) ∧
            (#P₁ : ℝ) ≤ (s₁ : ℝ) * (m : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ)) +
              2 ^ 6 * (m : ℝ) ^ ((13 : ℝ) / 12) * ((s₁ : ℝ) + (s₂ : ℝ)) ^ (-(1 : ℝ) / 6) *
                Real.log (n : ℝ) ^ ((1 : ℝ) / 4) ∧
            (#P₂ : ℝ) ≤ (s₂ : ℝ) * (m : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ)) +
              2 ^ 6 * (m : ℝ) ^ ((13 : ℝ) / 12) * ((s₁ : ℝ) + (s₂ : ℝ)) ^ (-(1 : ℝ) / 6) *
                Real.log (n : ℝ) ^ ((1 : ℝ) / 4) ∧
            X.1 \ T₁ ⊆ P₁ ∧ X.2 \ T₂ ⊆ P₂)
          (Classical.decPred _)
          (boundedSumsetPairs (natInterval n) (natInterval n) s₁ s₂ m)) : ℝ) <
        (1 - Real.exp (-(2 ^ 5 * (m : ℝ) ^ ((1 : ℝ) / 6) *
          ((s₁ : ℝ) + (s₂ : ℝ)) ^ ((2 : ℝ) / 3) * Real.sqrt (Real.log (n : ℝ))))) *
          (#(boundedSumsetPairs (natInterval n) (natInterval n) s₁ s₂ m) : ℝ) := by
  classical
  obtain ⟨k, hk_def⟩ : ∃ x : ℕ, x = 2 ^ 237 := ⟨_, rfl⟩
  obtain ⟨s₁, hs₁_def⟩ : ∃ x : ℕ, x = k := ⟨_, rfl⟩
  obtain ⟨s₂, hs₂_def⟩ : ∃ x : ℕ, x = 7 * k := ⟨_, rfl⟩
  obtain ⟨n, hn_def⟩ : ∃ x : ℕ, x = 2 ^ 240 := ⟨_, rfl⟩
  obtain ⟨m, hm_def⟩ : ∃ x : ℕ, x = 2 ^ 241 := ⟨_, rfl⟩
  have hk_pos : 1 ≤ k := by rw [hk_def]; exact Nat.one_le_pow 237 2 (by decide)
  have hk_r : (k : ℝ) = (2 : ℝ) ^ 237 := by rw [hk_def, two_pow_cast]
  have hn_r : (n : ℝ) = (2 : ℝ) ^ 240 := by rw [hn_def, two_pow_cast]
  have hm_r : (m : ℝ) = (2 : ℝ) ^ 241 := by rw [hm_def, two_pow_cast]
  have hn_eq_8k : n = 8 * k := by
    rw [hn_def, hk_def, show (240 : ℕ) = 3 + 237 by decide, pow_add, show (2 : ℕ) ^ 3 = 8 by decide]
  have hm_eq_2n : m = 2 * n := by
    rw [hm_def, hn_def, show (241 : ℕ) = 1 + 240 by decide, pow_add, pow_one]
  have hS_nat : s₁ + s₂ = n := by rw [hn_eq_8k, hs₁_def, hs₂_def]; ring
  have hS_r : (s₁ : ℝ) + (s₂ : ℝ) = ((2 ^ 240 : ℕ) : ℝ) := by
    rw [← Nat.cast_add, hS_nat, hn_def]
  have hlog_rpow4 : Real.log (n : ℝ) ^ ((1 : ℝ) / 4) ≤ 4 := by
    rw [hn_def]; exact log_two_pow_rpow4_le (e := 240) (by decide) (by decide)
  obtain ⟨hsqrt_log_lo, hsqrt_log_hi⟩ :
      1 ≤ Real.sqrt (Real.log (n : ℝ)) ∧ Real.sqrt (Real.log (n : ℝ)) ≤ 16 := by
    rw [hn_def]; exact sqrt_log_two_pow_bounds (e := 240) (by decide) (by decide)
  have hs₁_hyp : 2 ^ 10 * (1 : ℝ)⁻¹ * ((s₁ : ℝ) + (s₂ : ℝ)) ^ ((11 : ℝ) / 12) *
      Real.log (n : ℝ) ^ ((1 : ℝ) / 4) ≤ (s₁ : ℝ) := by
    rw [hS_r]
    have hS11 : (((2 ^ 240 : ℕ) : ℝ)) ^ ((11 : ℝ) / 12) ≤ ((2 ^ 220 : ℕ) : ℝ) :=
      two_pow_rpow_le (by norm_num)
    have h1 : 2 ^ 10 * (1 : ℝ)⁻¹ * (((2 ^ 240 : ℕ) : ℝ)) ^ ((11 : ℝ) / 12) *
        Real.log (n : ℝ) ^ ((1 : ℝ) / 4) ≤ ((2 ^ 232 : ℕ) : ℝ) := by
      have h1' : 2 ^ 10 * (1 : ℝ)⁻¹ * (((2 ^ 240 : ℕ) : ℝ)) ^ ((11 : ℝ) / 12) ≤
          (2 : ℝ) ^ 10 * ((2 ^ 220 : ℕ) : ℝ) := by
        rw [inv_one, mul_one]; exact mul_le_mul_of_nonneg_left hS11 (by norm_num)
      calc 2 ^ 10 * (1 : ℝ)⁻¹ * (((2 ^ 240 : ℕ) : ℝ)) ^ ((11 : ℝ) / 12) *
            Real.log (n : ℝ) ^ ((1 : ℝ) / 4)
          ≤ ((2 : ℝ) ^ 10 * ((2 ^ 220 : ℕ) : ℝ)) * 4 :=
            mul_le_mul h1' hlog_rpow4 (by positivity) (by positivity)
        _ = ((2 ^ 232 : ℕ) : ℝ) := by
            rw [two_pow_cast, two_pow_cast, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num,
              mul_assoc, two_pow_mul_two_pow (by decide : 220 + 2 = 222),
              two_pow_mul_two_pow (by decide : 10 + 222 = 232)]
    refine h1.trans ?_
    rw [hs₁_def, hk_def]
    exact_mod_cast Nat.pow_le_pow_right (by decide) (by decide : 232 ≤ 237)
  have hm_lo_hyp : (1 + (1 : ℝ)) * ((s₁ : ℝ) + (s₂ : ℝ)) ≤ (m : ℝ) := by
    rw [← Nat.cast_add, hS_nat, hm_eq_2n]; push_cast; linarith
  have hm_hi_hyp : (m : ℝ) < 2⁻¹ ^ 108 * (1 : ℝ) ^ 12 * (s₁ : ℝ) ^ 12 *
      ((s₁ : ℝ) + (s₂ : ℝ))⁻¹ ^ 10 * (Real.log (n : ℝ))⁻¹ ^ 3 := by
    rw [hS_r]
    have hlog_inv : (2 : ℝ)⁻¹ ^ 24 ≤ (Real.log (n : ℝ))⁻¹ ^ 3 := by
      rw [hn_def]; exact log_two_pow_inv_cubed_ge (e := 240) (by decide) (by decide)
    have h2_312 : (2 : ℝ) ^ 312 = 2⁻¹ ^ 108 * (1 : ℝ) ^ 12 * (((2 ^ 237 : ℕ) : ℝ)) ^ 12 *
        (((2 ^ 240 : ℕ) : ℝ))⁻¹ ^ 10 * (2 : ℝ)⁻¹ ^ 24 := by
      rw [two_pow_cast 237, two_pow_cast 240, one_pow, mul_one, inv_pow, inv_pow, inv_pow]
      have hl : ((2 : ℝ) ^ 237) ^ 12 = (2 : ℝ) ^ 2844 := by rw [← pow_mul]
      have hr : (2 : ℝ) ^ 108 * (((2 : ℝ) ^ 240) ^ 10 * (2 : ℝ) ^ 24) = (2 : ℝ) ^ 2532 := by
        rw [← pow_mul, ← pow_add, ← pow_add]
      calc (2 : ℝ) ^ 312
          = (2 : ℝ) ^ 2844 * ((2 : ℝ) ^ 2532)⁻¹ := by
            rw [eq_mul_inv_iff_mul_eq₀ (by positivity), ← pow_add]
        _ = ((2 : ℝ) ^ 237) ^ 12 *
              ((2 : ℝ) ^ 108 * (((2 : ℝ) ^ 240) ^ 10 * (2 : ℝ) ^ 24))⁻¹ := by
            rw [hl, hr]
        _ = ((2 : ℝ) ^ 108)⁻¹ * ((2 : ℝ) ^ 237) ^ 12 *
              (((2 : ℝ) ^ 240) ^ 10)⁻¹ * ((2 : ℝ) ^ 24)⁻¹ := by
            rw [mul_inv, mul_inv]; ring
    have hrhs_ge : (2 : ℝ) ^ 312 ≤ 2⁻¹ ^ 108 * (1 : ℝ) ^ 12 * (s₁ : ℝ) ^ 12 *
        (((2 ^ 240 : ℕ) : ℝ))⁻¹ ^ 10 * (Real.log (n : ℝ))⁻¹ ^ 3 := by
      rw [hs₁_def, hk_def, h2_312]
      exact mul_le_mul_of_nonneg_left hlog_inv (by positivity)
    have hm_lt : (m : ℝ) < (2 : ℝ) ^ 312 := by
      rw [hm_r]
      exact two_pow_lt (by decide : 241 < 312)
    exact hm_lt.trans_le hrhs_ge
  have hbnd_eq : boundedSumsetPairs (natInterval n) (natInterval n) s₁ s₂ m =
      (natInterval n).powersetCard s₁ ×ˢ (natInterval n).powersetCard s₂ := by
    rw [boundedSumsetPairs_def, filter_true_of_mem]
    intro X hX
    rw [mem_product, mem_powersetCard, mem_powersetCard] at hX
    have hsub : X.1 + X.2 ⊆ Icc (2 : ℤ) ((2 * n : ℕ) : ℤ) := by
      intro z hz
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hz
      have ha' := mem_natInterval_iff.mp (hX.1.1 ha)
      have hb' := mem_natInterval_iff.mp (hX.2.1 hb)
      rw [mem_Icc]; omega
    calc #(X.1 + X.2) ≤ #(Icc (2 : ℤ) ((2 * n : ℕ) : ℤ)) := card_le_card hsub
      _ ≤ m := by rw [Int.card_Icc, hm_eq_2n]; omega
  have hbnd_card : #(boundedSumsetPairs (natInterval n) (natInterval n) s₁ s₂ m) =
      n.choose s₁ * n.choose s₂ := by
    rw [hbnd_eq, card_product, card_powersetCard, card_powersetCard, card_natInterval]
  have hbnd_pos : 0 < #(boundedSumsetPairs (natInterval n) (natInterval n) s₁ s₂ m) := by
    rw [hbnd_card]
    exact Nat.mul_pos (Nat.choose_pos (by rw [hn_eq_8k, hs₁_def]; omega))
      (Nat.choose_pos (by rw [hn_eq_8k, hs₂_def]; omega))
  refine ⟨s₁, s₂, n, m, 1, by norm_num, le_rfl, by rw [hs₁_def]; exact hk_pos,
    by rw [hs₁_def, hs₂_def]; omega, hs₁_hyp, hm_lo_hyp, hm_hi_hyp, card_pos.mp hbnd_pos, ?_⟩
  obtain ⟨T_max, hT_def⟩ : ∃ x : ℕ, x = 2 ^ 216 := ⟨_, rfl⟩
  obtain ⟨L_max, hL_def⟩ : ∃ x : ℕ, x = 2 * k + 2 ^ 230 := ⟨_, rfl⟩
  have hT_r : (T_max : ℝ) = (2 : ℝ) ^ 216 := by rw [hT_def, two_pow_cast]
  have hT_bound : 2 ^ 11 * (1 : ℝ)⁻¹ * (m : ℝ) ^ ((1 : ℝ) / 6) *
      ((s₁ : ℝ) + (s₂ : ℝ)) ^ ((2 : ℝ) / 3) * Real.sqrt (Real.log (n : ℝ)) ≤ (T_max : ℝ) := by
    rw [hS_r]
    have hm6 : (m : ℝ) ^ ((1 : ℝ) / 6) ≤ ((2 ^ 41 : ℕ) : ℝ) := by
      rw [hm_def]; exact two_pow_rpow_le (a := 241) (b := 41) (q := (1 : ℝ) / 6) (by norm_num)
    have hS23 := two_pow_rpow_le (a := 240) (b := 160) (q := (2 : ℝ) / 3) (by norm_num)
    calc 2 ^ 11 * (1 : ℝ)⁻¹ * (m : ℝ) ^ ((1 : ℝ) / 6) *
          (((2 ^ 240 : ℕ) : ℝ)) ^ ((2 : ℝ) / 3) * Real.sqrt (Real.log (n : ℝ))
        ≤ 2 ^ 11 * 1 * ((2 ^ 41 : ℕ) : ℝ) * ((2 ^ 160 : ℕ) : ℝ) * 16 := by
          refine mul_le_mul (mul_le_mul ?_ hS23 (by positivity) (by positivity))
            hsqrt_log_hi (by positivity) (by positivity)
          rw [inv_one]
          exact mul_le_mul_of_nonneg_left hm6 (by norm_num)
      _ = (T_max : ℝ) := by
          rw [hT_r, two_pow_cast 41, two_pow_cast 160, mul_one,
            show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num,
            two_pow_mul_two_pow (by decide : 11 + 41 = 52),
            two_pow_mul_two_pow (by decide : 52 + 160 = 212),
            two_pow_mul_two_pow (by decide : 212 + 4 = 216)]
  have hP₁_bound : (s₁ : ℝ) * (m : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ)) +
      2 ^ 6 * (m : ℝ) ^ ((13 : ℝ) / 12) * ((s₁ : ℝ) + (s₂ : ℝ)) ^ (-(1 : ℝ) / 6) *
        Real.log (n : ℝ) ^ ((1 : ℝ) / 4) ≤ (L_max : ℝ) := by
    have hn_pos_r : (n : ℝ) ≠ 0 := by rw [hn_r]; positivity
    have hmain : (s₁ : ℝ) * (m : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ)) = ((2 * k : ℕ) : ℝ) := by
      rw [← Nat.cast_add, hS_nat, hm_eq_2n, hs₁_def]
      push_cast
      field_simp
    have hm13 : (m : ℝ) ^ ((13 : ℝ) / 12) ≤ ((2 ^ 262 : ℕ) : ℝ) := by
      rw [hm_def]; exact two_pow_rpow_le (a := 241) (b := 262) (q := (13 : ℝ) / 12) (by norm_num)
    have hS_neg : (((2 ^ 240 : ℕ) : ℝ)) ^ (-(1 : ℝ) / 6) ≤ (2 : ℝ)⁻¹ ^ 40 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast 2 240, ← Real.rpow_mul (by norm_num),
        inv_pow, ← Real.rpow_natCast 2 40, ← Real.rpow_neg (by norm_num)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have herr : 2 ^ 6 * (m : ℝ) ^ ((13 : ℝ) / 12) *
        (((2 ^ 240 : ℕ) : ℝ)) ^ (-(1 : ℝ) / 6) * Real.log (n : ℝ) ^ ((1 : ℝ) / 4) ≤
        ((2 ^ 230 : ℕ) : ℝ) := by
      calc 2 ^ 6 * (m : ℝ) ^ ((13 : ℝ) / 12) *
            (((2 ^ 240 : ℕ) : ℝ)) ^ (-(1 : ℝ) / 6) * Real.log (n : ℝ) ^ ((1 : ℝ) / 4)
          ≤ 2 ^ 6 * ((2 ^ 262 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ 40 * 4 := by
            refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hm13 (by norm_num))
              hS_neg (by positivity) (by positivity)) hlog_rpow4 (by positivity) (by positivity)
        _ = ((2 ^ 230 : ℕ) : ℝ) := by
            rw [two_pow_cast 262, two_pow_cast 230, inv_pow,
              show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num]
            calc (2 : ℝ) ^ 6 * (2 : ℝ) ^ 262 * ((2 : ℝ) ^ 40)⁻¹ * (2 : ℝ) ^ 2
                = ((2 : ℝ) ^ 6 * (2 : ℝ) ^ 262 * (2 : ℝ) ^ 2) * ((2 : ℝ) ^ 40)⁻¹ :=
                  mul_right_comm _ _ _
              _ = ((2 : ℝ) ^ 230 * (2 : ℝ) ^ 40) * ((2 : ℝ) ^ 40)⁻¹ := by
                  rw [← pow_add, ← pow_add, ← pow_add, show 6 + 262 + 2 = 230 + 40 by decide]
              _ = (2 : ℝ) ^ 230 := by rw [mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
    rw [hmain, hS_r]
    have hL_r : (L_max : ℝ) = ((2 * k : ℕ) : ℝ) + ((2 ^ 230 : ℕ) : ℝ) := by
      rw [hL_def, Nat.cast_add]
    exact (add_le_add le_rfl herr).trans_eq hL_r.symm
  let GoodX₁ := ((natInterval n).powersetCard s₁).filter (fun X₁ ↦
    ∃ (d : ℤ) (P₁ T₁ : Finset ℤ),
      IsIntArithProg d P₁ ∧ T₁ ⊆ X₁ ∧ (#T₁ : ℝ) ≤ (T_max : ℝ) ∧
        (#P₁ : ℝ) ≤ (L_max : ℝ) ∧ X₁ \ T₁ ⊆ P₁)
  let Pairs := natInterval n ×ˢ Icc (1 : ℤ) (n : ℤ)
  let YFam := Pairs.biUnion (fun p ↦ (intArithProg p.1 p.2 L_max).powerset)
  let ZFam := (range (T_max + 1)).biUnion (fun r ↦ (natInterval n).powersetCard r)
  have hGood_sub : GoodX₁ ⊆ (YFam ×ˢ ZFam).image (fun yz ↦ yz.2 ∪ yz.1) := by
    intro X₁ hX₁
    rw [mem_filter, mem_powersetCard] at hX₁
    obtain ⟨⟨hX₁_sub, hX₁_card⟩, d, P₁, T₁, hP₁_ap, hT₁_sub, hT₁_le, hP₁_le, hcov⟩ := hX₁
    have hT₁_nat : #T₁ ≤ T_max := by exact_mod_cast hT₁_le
    have hP₁_nat : #P₁ ≤ L_max := by exact_mod_cast hP₁_le
    have hQ_ge2 : 2 ≤ #(P₁ ∩ natInterval n) := by
      have hcard_sd := card_sdiff_add_card_eq_card hT₁_sub
      have hc := card_le_card (subset_inter hcov (sdiff_subset.trans hX₁_sub))
      have hTk : T_max + 2 ≤ s₁ := by
        have h1 : T_max + T_max ≤ s₁ := by
          rw [hT_def, hs₁_def, hk_def, two_pow_add_self_nat 216]
          exact Nat.pow_le_pow_right (by decide) (by decide)
        have h2 : 2 ≤ T_max := by
          rw [hT_def]
          exact (pow_one 2).symm.le.trans (Nat.pow_le_pow_right (by decide) (by decide : 1 ≤ 216))
        omega
      omega
    obtain ⟨p, hp, hQ_sub⟩ := exists_prog_superset_inter_natInterval hP₁_ap hP₁_nat hQ_ge2
    let P' := intArithProg p.1 p.2 L_max
    have hcov' : X₁ \ T₁ ⊆ P' :=
      (subset_inter hcov (sdiff_subset.trans hX₁_sub)).trans hQ_sub
    have hsd_T₁ : X₁ \ P' ⊆ T₁ := fun x hx ↦ by
      rw [mem_sdiff] at hx; by_contra hxT
      exact hx.2 (hcov' (mem_sdiff.mpr ⟨hx.1, hxT⟩))
    have hZ_le : #(X₁ \ P') ≤ T_max := (card_le_card hsd_T₁).trans hT₁_nat
    rw [mem_image]
    refine ⟨(X₁ ∩ P', X₁ \ P'), mem_product.mpr ⟨?_, ?_⟩, sdiff_union_inter X₁ P'⟩
    · exact mem_biUnion.mpr ⟨p, hp, mem_powerset.mpr inter_subset_right⟩
    · exact mem_biUnion.mpr ⟨#(X₁ \ P'), mem_range.mpr (Nat.lt_succ_of_le hZ_le),
        mem_powersetCard.mpr ⟨sdiff_subset.trans hX₁_sub, rfl⟩⟩
  have hYFam_card : (#YFam : ℝ) ≤ (2 : ℝ) ^ (480 + (L_max : ℝ)) := by
    have hPairs_card : #Pairs = n ^ 2 := by
      rw [card_product, card_natInterval, Int.card_Icc]
      have : ((n : ℤ) + 1 - 1).toNat = n := by omega
      rw [this, sq]
    have hY_nat : #YFam ≤ n ^ 2 * 2 ^ L_max := by
      calc #YFam ≤ ∑ p ∈ Pairs, #((intArithProg p.1 p.2 L_max).powerset) := card_biUnion_le
        _ ≤ ∑ _p ∈ Pairs, 2 ^ L_max := sum_le_sum fun p hp ↦ by
            rw [card_powerset, card_intArithProg (by
              have := (mem_Icc.mp (mem_product.mp hp).2).1; omega)]
        _ = n ^ 2 * 2 ^ L_max := by rw [sum_const, smul_eq_mul, hPairs_card]
    have hY_r : (#YFam : ℝ) ≤ (2 : ℝ) ^ 480 * (2 : ℝ) ^ L_max := by
      have h1 : (#YFam : ℝ) ≤ (n : ℝ) ^ 2 * (2 : ℝ) ^ L_max := by exact_mod_cast hY_nat
      have hn2 : (n : ℝ) ^ 2 = (2 : ℝ) ^ 480 := by
        rw [hn_r, two_pow_sq (by decide : 2 * 240 = 480)]
      rwa [hn2] at h1
    refine hY_r.trans_eq ?_
    rw [← pow_add, ← Real.rpow_natCast 2 (480 + L_max), Nat.cast_add, Nat.cast_ofNat]
  have hZFam_card : (#ZFam : ℝ) ≤ (2 : ℝ) ^ (217 + (2 : ℝ) ^ 224) := by
    have hn_pos : 1 ≤ n := by rw [hn_def]; exact Nat.one_le_pow 240 2 (by decide)
    have hZ_nat : #ZFam ≤ (T_max + 1) * n ^ T_max := by
      calc #ZFam ≤ ∑ r ∈ range (T_max + 1), #((natInterval n).powersetCard r) := card_biUnion_le
        _ ≤ ∑ _r ∈ range (T_max + 1), n ^ T_max := sum_le_sum fun r hr ↦ by
            rw [card_powersetCard, card_natInterval]
            exact (natChoose_le_pow n r).trans
              (Nat.pow_le_pow_right hn_pos (Nat.lt_succ_iff.mp (mem_range.mp hr)))
        _ = (T_max + 1) * n ^ T_max := by rw [sum_const, card_range, smul_eq_mul]
    have hZ_r : (#ZFam : ℝ) ≤ (T_max + 1 : ℝ) * (n : ℝ) ^ T_max := by exact_mod_cast hZ_nat
    have hT1_le : (T_max + 1 : ℝ) ≤ (2 : ℝ) ^ 217 := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ 216 := one_le_pow₀ (by norm_num)
      linarith only [h1, hT_r, (two_pow_add_self 216).symm]
    have hnT_le : (n : ℝ) ^ T_max ≤ (2 : ℝ) ^ (2 ^ 224 : ℝ) := by
      have hn_eq : (n : ℝ) = (2 : ℝ) ^ ((240 : ℕ) : ℝ) := by
        rw [hn_r, Real.rpow_natCast]
      rw [hn_eq, ← Real.rpow_natCast ((2 : ℝ) ^ ((240 : ℕ) : ℝ)) T_max,
        ← Real.rpow_mul (by norm_num)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      rw [hT_r]
      have h240 : ((240 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 8 := by norm_num
      calc ((240 : ℕ) : ℝ) * (2 : ℝ) ^ 216
          ≤ (2 : ℝ) ^ 8 * (2 : ℝ) ^ 216 := mul_le_mul_of_nonneg_right h240 (by positivity)
        _ = (2 : ℝ) ^ 224 := two_pow_mul_two_pow (by decide : 8 + 216 = 224)
    calc (#ZFam : ℝ) ≤ (T_max + 1 : ℝ) * (n : ℝ) ^ T_max := hZ_r
      _ ≤ (2 : ℝ) ^ (217 : ℕ) * (2 : ℝ) ^ (2 ^ 224 : ℝ) :=
          mul_le_mul hT1_le hnT_le (by positivity) (by positivity)
      _ = (2 : ℝ) ^ ((217 : ℕ) : ℝ) * (2 : ℝ) ^ (2 ^ 224 : ℝ) := by rw [Real.rpow_natCast]
      _ = (2 : ℝ) ^ (217 + (2 : ℝ) ^ 224) := by
          rw [← Real.rpow_add (by norm_num), Nat.cast_ofNat]
  have hGoodX₁_lt : 2 * #GoodX₁ < n.choose s₁ := by
    have hGood_le : (#GoodX₁ : ℝ) ≤ (#YFam : ℝ) * (#ZFam : ℝ) := by
      have hnat : #GoodX₁ ≤ #YFam * #ZFam := by
        calc #GoodX₁ ≤ #((YFam ×ˢ ZFam).image (fun yz ↦ yz.2 ∪ yz.1)) := card_le_card hGood_sub
          _ ≤ #(YFam ×ˢ ZFam) := card_image_le
          _ = #YFam * #ZFam := card_product YFam ZFam
      exact_mod_cast hnat
    have h8k_le : (2 : ℝ) ^ (3 * (k : ℝ)) ≤ (n.choose s₁ : ℝ) := by
      have hnat : 8 ^ k ≤ n.choose s₁ := by
        rw [hn_eq_8k, hs₁_def]; exact pow_le_mul_natChoose 8 k (by decide)
      have hreal : ((8 ^ k : ℕ) : ℝ) ≤ (n.choose s₁ : ℝ) := by exact_mod_cast hnat
      refine hreal.trans_eq' ?_
      rw [Nat.cast_pow, Nat.cast_ofNat, show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num,
        ← Real.rpow_natCast ((2 : ℝ) ^ (3 : ℕ)) k, ← Real.rpow_natCast 2 3,
        ← Real.rpow_mul (by norm_num)]
      congr 1
    have hexp_lt : 1 + (480 + (L_max : ℝ)) + (217 + (2 : ℝ) ^ 224) < 3 * (k : ℝ) := by
      have hsmall1 : (1 : ℝ) + 480 + 217 ≤ (2 : ℝ) ^ 224 := by
        have h : (1 : ℝ) + 480 + 217 ≤ (2 : ℝ) ^ 10 := by norm_num
        exact h.trans (two_pow_le (by decide : 10 ≤ 224))
      have hsmall2 : (2 : ℝ) * (2 : ℝ) ^ 224 ≤ (2 : ℝ) ^ 230 := by
        rw [← pow_succ']
        exact two_pow_le (by decide : 225 ≤ 230)
      have hsmall3 : (2 : ℝ) * (2 : ℝ) ^ 230 < (2 : ℝ) ^ 237 := by
        rw [← pow_succ']
        exact two_pow_lt (by decide : 231 < 237)
      have hL_r : (L_max : ℝ) = 2 * (k : ℝ) + (2 : ℝ) ^ 230 := by
        rw [hL_def, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, two_pow_cast]
      linarith only [hsmall1, hsmall2, hsmall3, hL_r, hk_r]
    have hlt_r : 2 * (#GoodX₁ : ℝ) < (n.choose s₁ : ℝ) := by
      calc 2 * (#GoodX₁ : ℝ)
          ≤ (2 : ℝ) ^ (1 : ℝ) *
              ((2 : ℝ) ^ (480 + (L_max : ℝ)) * (2 : ℝ) ^ (217 + (2 : ℝ) ^ 224)) := by
            rw [Real.rpow_one]
            exact mul_le_mul_of_nonneg_left
              (hGood_le.trans (mul_le_mul hYFam_card hZFam_card (by positivity) (by positivity)))
              (by norm_num)
        _ = (2 : ℝ) ^ (1 + (480 + (L_max : ℝ)) + (217 + (2 : ℝ) ^ 224)) := by
            rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
            congr 1
            ring
        _ < (2 : ℝ) ^ (3 * (k : ℝ)) :=
            Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp_lt
        _ ≤ (n.choose s₁ : ℝ) := h8k_le
    exact_mod_cast hlt_r
  have hprob_gt_half : 1 / 2 < 1 - Real.exp (-(2 ^ 5 * (m : ℝ) ^ ((1 : ℝ) / 6) *
      ((s₁ : ℝ) + (s₂ : ℝ)) ^ ((2 : ℝ) / 3) * Real.sqrt (Real.log (n : ℝ)))) := by
    refine one_sub_exp_neg_gt_half ?_
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 6) :=
      Real.one_le_rpow (by rw [hm_def]; exact_mod_cast Nat.one_le_pow 241 2 (by decide))
        (by norm_num)
    have hS_ge1 : (1 : ℝ) ≤ ((s₁ : ℝ) + (s₂ : ℝ)) ^ ((2 : ℝ) / 3) := by
      rw [hS_r]
      exact Real.one_le_rpow (by exact_mod_cast Nat.one_le_pow 240 2 (by decide)) (by norm_num)
    calc (1 : ℝ) ≤ 2 ^ 5 * 1 * 1 * 1 := by norm_num
      _ ≤ 2 ^ 5 * (m : ℝ) ^ ((1 : ℝ) / 6) *
            ((s₁ : ℝ) + (s₂ : ℝ)) ^ ((2 : ℝ) / 3) * Real.sqrt (Real.log (n : ℝ)) := by
          refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hm_ge1 (by norm_num))
            hS_ge1 (by norm_num) (by positivity)) hsqrt_log_lo (by norm_num) (by positivity)
  refine counterexample_prob_lt_of_subset
      (H := GoodX₁ ×ˢ (natInterval n).powersetCard s₂) hbnd_pos hprob_gt_half ?_ ?_
  · rw [hbnd_card, card_product, card_powersetCard, card_natInterval]
    calc 2 * (#GoodX₁ * n.choose s₂) = (2 * #GoodX₁) * n.choose s₂ := by ring
      _ ≤ n.choose s₁ * n.choose s₂ := Nat.mul_le_mul_right _ hGoodX₁_lt.le
  · intro X hX
    rw [hbnd_eq] at hX
    rw [mem_filter, mem_product] at hX
    rw [mem_product, mem_filter]
    obtain ⟨⟨hX₁, hX₂⟩, d, P₁, _, T₁, _, hP₁_ap, _, hT₁_sub, _, hT₁_le, _, hP₁_le, _, hcov₁, _⟩ :=
      hX
    exact ⟨⟨hX₁, d, P₁, T₁, hP₁_ap, hT₁_sub, hT₁_le.trans hT_bound, hP₁_le.trans hP₁_bound,
      hcov₁⟩, hX₂⟩

/-- Counterexample on genuine `Finset ℤ` carriers (`s₁ = 3`, `s₂ = 3`, `n = 2^256`, `m = 2^36`,
`α = 2^26`) demonstrating that without `α ≤ 1`, all printed hypotheses of
`\label{thm:approximatestructure}` together with `s₂ * m ≤ (s₁ + s₂) * n` and nonemptiness of
`boundedSumsetPairs` hold while fewer than half of the bounded-sumset pairs admit the claimed
approximate progression cover. -/
theorem not_thm_approximatestructure_unbounded_alpha :
    ∃ (s₁ s₂ n m : ℕ) (α : ℝ),
      0 < α ∧
      1 ≤ s₁ ∧ s₁ ≤ s₂ ∧
      s₂ * m ≤ (s₁ + s₂) * n ∧
      2 ^ 10 * α⁻¹ * ((s₁ : ℝ) + (s₂ : ℝ)) ^ ((11 : ℝ) / 12) *
        Real.log (n : ℝ) ^ ((1 : ℝ) / 4) ≤ (s₁ : ℝ) ∧
      (1 + α) * ((s₁ : ℝ) + (s₂ : ℝ)) ≤ (m : ℝ) ∧
      (m : ℝ) < 2⁻¹ ^ 108 * α ^ 12 * (s₁ : ℝ) ^ 12 *
        ((s₁ : ℝ) + (s₂ : ℝ))⁻¹ ^ 10 * (Real.log (n : ℝ))⁻¹ ^ 3 ∧
      (boundedSumsetPairs (natInterval n) (natInterval n) s₁ s₂ m).Nonempty ∧
      (#(@Finset.filter (Finset ℤ × Finset ℤ)
          (fun X ↦ ∃ (d : ℤ) (P₁ P₂ T₁ T₂ : Finset ℤ),
            IsIntArithProg d P₁ ∧ IsIntArithProg d P₂ ∧
            T₁ ⊆ X.1 ∧ T₂ ⊆ X.2 ∧
            (#T₁ : ℝ) ≤ 2 ^ 11 * α⁻¹ * (m : ℝ) ^ ((1 : ℝ) / 6) *
              ((s₁ : ℝ) + (s₂ : ℝ)) ^ ((2 : ℝ) / 3) * Real.sqrt (Real.log (n : ℝ)) ∧
            (#T₂ : ℝ) ≤ 2 ^ 11 * α⁻¹ * (m : ℝ) ^ ((1 : ℝ) / 6) *
              ((s₁ : ℝ) + (s₂ : ℝ)) ^ ((2 : ℝ) / 3) * Real.sqrt (Real.log (n : ℝ)) ∧
            (#P₁ : ℝ) ≤ (s₁ : ℝ) * (m : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ)) +
              2 ^ 6 * (m : ℝ) ^ ((13 : ℝ) / 12) * ((s₁ : ℝ) + (s₂ : ℝ)) ^ (-(1 : ℝ) / 6) *
                Real.log (n : ℝ) ^ ((1 : ℝ) / 4) ∧
            (#P₂ : ℝ) ≤ (s₂ : ℝ) * (m : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ)) +
              2 ^ 6 * (m : ℝ) ^ ((13 : ℝ) / 12) * ((s₁ : ℝ) + (s₂ : ℝ)) ^ (-(1 : ℝ) / 6) *
                Real.log (n : ℝ) ^ ((1 : ℝ) / 4) ∧
            X.1 \ T₁ ⊆ P₁ ∧ X.2 \ T₂ ⊆ P₂)
          (Classical.decPred _)
          (boundedSumsetPairs (natInterval n) (natInterval n) s₁ s₂ m)) : ℝ) <
        (1 - Real.exp (-(2 ^ 5 * (m : ℝ) ^ ((1 : ℝ) / 6) *
          ((s₁ : ℝ) + (s₂ : ℝ)) ^ ((2 : ℝ) / 3) * Real.sqrt (Real.log (n : ℝ))))) *
          (#(boundedSumsetPairs (natInterval n) (natInterval n) s₁ s₂ m) : ℝ) := by
  classical
  obtain ⟨n, hn_def⟩ : ∃ x : ℕ, x = 2 ^ 256 := ⟨_, rfl⟩
  obtain ⟨m, hm_def⟩ : ∃ x : ℕ, x = 2 ^ 36 := ⟨_, rfl⟩
  let α : ℝ := (2 : ℝ) ^ 26
  have hn_r : (n : ℝ) = (2 : ℝ) ^ 256 := by rw [hn_def, two_pow_cast]
  have hm_r : (m : ℝ) = (2 : ℝ) ^ 36 := by rw [hm_def, two_pow_cast]
  have hlog_rpow4 : Real.log (n : ℝ) ^ ((1 : ℝ) / 4) ≤ 4 := by
    rw [hn_def]; exact log_two_pow_rpow4_le (e := 256) (by decide) (by decide)
  obtain ⟨hsqrt_log_lo, hsqrt_log_hi⟩ :
      1 ≤ Real.sqrt (Real.log (n : ℝ)) ∧ Real.sqrt (Real.log (n : ℝ)) ≤ 16 := by
    rw [hn_def]; exact sqrt_log_two_pow_bounds (e := 256) (by decide) (by decide)
  have h6_11 : (6 : ℝ) ^ ((11 : ℝ) / 12) ≤ 6 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (11 : ℝ) / 12 ≤ 1)).trans_eq
      (Real.rpow_one 6)
  have h6_23 : (6 : ℝ) ^ ((2 : ℝ) / 3) ≤ 6 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (2 : ℝ) / 3 ≤ 1)).trans_eq
      (Real.rpow_one 6)
  have h6_neg : (6 : ℝ) ^ (-(1 : ℝ) / 6) ≤ 1 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : -(1 : ℝ) / 6 ≤ 0)).trans_eq
      (Real.rpow_zero 6)
  have hfit : 3 * m ≤ (3 + 3) * n := by
    rw [hm_def, hn_def]
    calc 3 * 2 ^ 36 ≤ 6 * 2 ^ 36 := Nat.mul_le_mul_right _ (by decide)
      _ ≤ 6 * 2 ^ 256 := Nat.mul_le_mul_left 6 (Nat.pow_le_pow_right (by decide) (by decide))
  have hs₁_hyp : 2 ^ 10 * α⁻¹ * ((3 : ℝ) + (3 : ℝ)) ^ ((11 : ℝ) / 12) *
      Real.log (n : ℝ) ^ ((1 : ℝ) / 4) ≤ 3 := by
    rw [show (3 : ℝ) + (3 : ℝ) = 6 by norm_num]
    calc 2 ^ 10 * α⁻¹ * (6 : ℝ) ^ ((11 : ℝ) / 12) * Real.log (n : ℝ) ^ ((1 : ℝ) / 4)
        ≤ 2 ^ 10 * α⁻¹ * 6 * 4 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left h6_11 (by dsimp [α]; positivity))
            hlog_rpow4 (by positivity) (by dsimp [α]; positivity)
      _ ≤ 3 := by norm_num [α]
  have hm_lo_hyp : (1 + α) * ((3 : ℝ) + (3 : ℝ)) ≤ (m : ℝ) := by
    rw [hm_r]
    dsimp [α]
    have h126 : 1 + (2 : ℝ) ^ 26 ≤ 2 * (2 : ℝ) ^ 26 := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ 26 := one_le_pow₀ (by norm_num)
      linarith
    calc (1 + (2 : ℝ) ^ 26) * ((3 : ℝ) + (3 : ℝ))
        ≤ (2 * (2 : ℝ) ^ 26) * 8 := mul_le_mul h126 (by norm_num) (by norm_num) (by positivity)
      _ = (2 : ℝ) ^ 30 := by
          rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_succ',
            two_pow_mul_two_pow (by decide : 27 + 3 = 30)]
      _ ≤ (2 : ℝ) ^ 36 := two_pow_le (by decide : 30 ≤ 36)
  have hm_hi_hyp : (m : ℝ) < 2⁻¹ ^ 108 * α ^ 12 * (3 : ℝ) ^ 12 *
      ((3 : ℝ) + (3 : ℝ))⁻¹ ^ 10 * (Real.log (n : ℝ))⁻¹ ^ 3 := by
    have hlog_inv : (2 : ℝ)⁻¹ ^ 24 ≤ (Real.log (n : ℝ))⁻¹ ^ 3 := by
      rw [hn_def]; exact log_two_pow_inv_cubed_ge (e := 256) (by decide) (by decide)
    have hconst : (2 : ℝ) ^ 173 ≤ 2⁻¹ ^ 108 * α ^ 12 * (3 : ℝ) ^ 12 *
        ((3 : ℝ) + (3 : ℝ))⁻¹ ^ 10 * (2 : ℝ)⁻¹ ^ 24 := by
      dsimp [α]
      have h36 : (2 : ℝ)⁻¹ ^ 7 ≤ (3 : ℝ) ^ 12 * ((3 : ℝ) + (3 : ℝ))⁻¹ ^ 10 := by norm_num
      have hid : (2 : ℝ) ^ 173 = 2⁻¹ ^ 108 * ((2 : ℝ) ^ 26) ^ 12 * (2 : ℝ)⁻¹ ^ 7 *
          (2 : ℝ)⁻¹ ^ 24 := by
        rw [inv_pow, inv_pow, inv_pow, ← pow_mul]
        have hexp : (2 : ℝ) ^ (26 * 12) =
            (2 : ℝ) ^ 173 * ((2 : ℝ) ^ 108 * (2 : ℝ) ^ 7 * (2 : ℝ) ^ 24) := by
          rw [← pow_add, ← pow_add, ← pow_add, show 26 * 12 = 173 + 108 + 7 + 24 by decide]
        calc (2 : ℝ) ^ 173
            = (2 : ℝ) ^ 173 * (((2 : ℝ) ^ 108 * (2 : ℝ) ^ 7 * (2 : ℝ) ^ 24) *
                ((2 : ℝ) ^ 108 * (2 : ℝ) ^ 7 * (2 : ℝ) ^ 24)⁻¹) := by
              rw [mul_inv_cancel₀ (by positivity), mul_one]
          _ = ((2 : ℝ) ^ 173 * ((2 : ℝ) ^ 108 * (2 : ℝ) ^ 7 * (2 : ℝ) ^ 24)) *
                ((2 : ℝ) ^ 108)⁻¹ * ((2 : ℝ) ^ 7)⁻¹ * ((2 : ℝ) ^ 24)⁻¹ := by
              rw [mul_inv, mul_inv]; ring
          _ = _ := by rw [← hexp, mul_comm ((2 : ℝ) ^ (26 * 12))]
      calc (2 : ℝ) ^ 173
          = 2⁻¹ ^ 108 * ((2 : ℝ) ^ 26) ^ 12 * (2 : ℝ)⁻¹ ^ 7 * (2 : ℝ)⁻¹ ^ 24 := hid
        _ ≤ 2⁻¹ ^ 108 * ((2 : ℝ) ^ 26) ^ 12 *
              ((3 : ℝ) ^ 12 * ((3 : ℝ) + (3 : ℝ))⁻¹ ^ 10) * (2 : ℝ)⁻¹ ^ 24 := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h36 (by positivity)) (by positivity)
        _ = 2⁻¹ ^ 108 * ((2 : ℝ) ^ 26) ^ 12 * (3 : ℝ) ^ 12 *
              ((3 : ℝ) + (3 : ℝ))⁻¹ ^ 10 * (2 : ℝ)⁻¹ ^ 24 := by ring
    have hrhs_ge : (2 : ℝ) ^ 173 ≤ 2⁻¹ ^ 108 * α ^ 12 * (3 : ℝ) ^ 12 *
        ((3 : ℝ) + (3 : ℝ))⁻¹ ^ 10 * (Real.log (n : ℝ))⁻¹ ^ 3 :=
      hconst.trans (mul_le_mul_of_nonneg_left hlog_inv (by dsimp [α]; positivity))
    have hm_lt : (m : ℝ) < (2 : ℝ) ^ 173 := by
      rw [hm_r]
      exact two_pow_lt (by decide : 36 < 173)
    exact hm_lt.trans_le hrhs_ge
  have hbnd_eq : boundedSumsetPairs (natInterval n) (natInterval n) 3 3 m =
      (natInterval n).powersetCard 3 ×ˢ (natInterval n).powersetCard 3 := by
    rw [boundedSumsetPairs_def, filter_true_of_mem]
    intro X hX
    rw [mem_product, mem_powersetCard, mem_powersetCard] at hX
    have hm_ge9 : 9 ≤ m := by
      rw [hm_def]
      exact (by decide : 9 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right (by decide) (by decide : 4 ≤ 36))
    calc #(X.1 + X.2) ≤ #X.1 * #X.2 := card_add_le
      _ = 9 := by rw [hX.1.2, hX.2.2]
      _ ≤ m := hm_ge9
  have h3_le_n : 3 ≤ n := by
    rw [hn_def]
    exact (by decide : 3 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) (by decide : 2 ≤ 256))
  have hbnd_card : #(boundedSumsetPairs (natInterval n) (natInterval n) 3 3 m) =
      n.choose 3 * n.choose 3 := by
    rw [hbnd_eq, card_product]
    simp_rw [card_powersetCard, card_natInterval]
  have hbnd_pos : 0 < #(boundedSumsetPairs (natInterval n) (natInterval n) 3 3 m) := by
    rw [hbnd_card]; exact Nat.mul_pos (Nat.choose_pos h3_le_n) (Nat.choose_pos h3_le_n)
  refine ⟨3, 3, n, m, α, by dsimp [α]; positivity, by decide, le_rfl, hfit,
    hs₁_hyp, hm_lo_hyp, hm_hi_hyp, card_pos.mp hbnd_pos, ?_⟩
  obtain ⟨L_max, hL_def⟩ : ∃ x : ℕ, x = 2 ^ 48 := ⟨_, rfl⟩
  have hL_r : (L_max : ℝ) = (2 : ℝ) ^ 48 := by rw [hL_def, two_pow_cast]
  have hT_lt1 : 2 ^ 11 * α⁻¹ * (m : ℝ) ^ ((1 : ℝ) / 6) *
      ((3 : ℝ) + (3 : ℝ)) ^ ((2 : ℝ) / 3) * Real.sqrt (Real.log (n : ℝ)) < 1 := by
    rw [show (3 : ℝ) + (3 : ℝ) = 6 by norm_num]
    have hm6 : (m : ℝ) ^ ((1 : ℝ) / 6) ≤ ((2 ^ 6 : ℕ) : ℝ) := by
      rw [hm_def]; exact two_pow_rpow_le (a := 36) (b := 6) (q := (1 : ℝ) / 6) (by norm_num)
    calc 2 ^ 11 * α⁻¹ * (m : ℝ) ^ ((1 : ℝ) / 6) * (6 : ℝ) ^ ((2 : ℝ) / 3) *
          Real.sqrt (Real.log (n : ℝ))
        ≤ 2 ^ 11 * α⁻¹ * ((2 ^ 6 : ℕ) : ℝ) * 6 * 16 := by
          refine mul_le_mul (mul_le_mul
            (mul_le_mul_of_nonneg_left hm6 (by dsimp [α]; positivity))
            h6_23 (by positivity) (by dsimp [α]; positivity))
            hsqrt_log_hi (by positivity) (by dsimp [α]; positivity)
      _ < 1 := by norm_num [α]
  have hP₁_bound : (3 : ℝ) * (m : ℝ) / ((3 : ℝ) + (3 : ℝ)) +
      2 ^ 6 * (m : ℝ) ^ ((13 : ℝ) / 12) * ((3 : ℝ) + (3 : ℝ)) ^ (-(1 : ℝ) / 6) *
        Real.log (n : ℝ) ^ ((1 : ℝ) / 4) ≤ (L_max : ℝ) := by
    rw [show (3 : ℝ) + (3 : ℝ) = 6 by norm_num]
    have hm13 : (m : ℝ) ^ ((13 : ℝ) / 12) ≤ ((2 ^ 39 : ℕ) : ℝ) := by
      rw [hm_def]; exact two_pow_rpow_le (a := 36) (b := 39) (q := (13 : ℝ) / 12) (by norm_num)
    have hfirst : (3 : ℝ) * (m : ℝ) / 6 ≤ (2 : ℝ) ^ 47 := by
      have heq : (3 : ℝ) * (m : ℝ) / 6 = (2 : ℝ) ^ 35 := by
        rw [hm_r, show (2 : ℝ) ^ 36 = 2 * (2 : ℝ) ^ 35 by rw [← pow_succ']]; ring
      rw [heq]; exact two_pow_le (by decide : 35 ≤ 47)
    have hsecond : 2 ^ 6 * ((2 ^ 39 : ℕ) : ℝ) * 1 * 4 = (2 : ℝ) ^ 47 := by
      rw [two_pow_cast 39, mul_one, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num,
        two_pow_mul_two_pow (by decide : 6 + 39 = 45),
        two_pow_mul_two_pow (by decide : 45 + 2 = 47)]
    calc (3 : ℝ) * (m : ℝ) / 6 +
          2 ^ 6 * (m : ℝ) ^ ((13 : ℝ) / 12) * (6 : ℝ) ^ (-(1 : ℝ) / 6) *
            Real.log (n : ℝ) ^ ((1 : ℝ) / 4)
        ≤ (3 : ℝ) * (m : ℝ) / 6 + 2 ^ 6 * ((2 ^ 39 : ℕ) : ℝ) * 1 * 4 := by
          refine add_le_add le_rfl ?_
          exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hm13 (by norm_num))
            h6_neg (by positivity) (by positivity)) hlog_rpow4 (by positivity) (by positivity)
      _ ≤ (2 : ℝ) ^ 47 + (2 : ℝ) ^ 47 := add_le_add hfirst hsecond.le
      _ = (L_max : ℝ) := by rw [two_pow_add_self 47, hL_r]
  let Pairs := natInterval n ×ˢ Icc (1 : ℤ) (n : ℤ)
  let GoodX₁ := Pairs.biUnion (fun p ↦ (intArithProg p.1 p.2 L_max).powersetCard 3)
  have hGoodX₁_card : (#GoodX₁ : ℝ) ≤ (2 : ℝ) ^ 656 := by
    have hPairs_card : #Pairs = n ^ 2 := by
      rw [card_product, card_natInterval, Int.card_Icc]
      have : ((n : ℤ) + 1 - 1).toNat = n := by omega
      rw [this, sq]
    have hbi : #GoodX₁ ≤ n ^ 2 * L_max ^ 3 := by
      calc #GoodX₁ ≤ ∑ p ∈ Pairs, #((intArithProg p.1 p.2 L_max).powersetCard 3) :=
            card_biUnion_le
        _ ≤ ∑ _p ∈ Pairs, L_max ^ 3 := sum_le_sum fun p hp ↦ by
            rw [card_powersetCard, card_intArithProg (by
              have := (mem_Icc.mp (mem_product.mp hp).2).1; omega)]
            exact natChoose_le_pow L_max 3
        _ = n ^ 2 * L_max ^ 3 := by rw [sum_const, smul_eq_mul, hPairs_card]
    have hbi_r : (#GoodX₁ : ℝ) ≤ (n : ℝ) ^ 2 * (L_max : ℝ) ^ 3 := by exact_mod_cast hbi
    refine hbi_r.trans_eq ?_
    rw [hn_r, hL_r, two_pow_sq (by decide : 2 * 256 = 512),
      two_pow_cube (by decide : 3 * 48 = 144),
      two_pow_mul_two_pow (by decide : 512 + 144 = 656)]
  have hchoose3_lb : (2 : ℝ) ^ 762 ≤ (n.choose 3 : ℝ) := by
    have hn_ge : (2 : ℝ) ^ 255 + 2 ≤ (n : ℝ) := by
      have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ 255 :=
        (pow_one 2).symm.le.trans (two_pow_le (by decide : 1 ≤ 255))
      have hn_eq : (n : ℝ) = (2 : ℝ) ^ 255 + (2 : ℝ) ^ 255 := by
        rw [hn_r, two_pow_add_self 255]
      linarith only [h2, hn_eq]
    rw [← Ring.choose_natCast, ringChoose_eq_prod_div_factorial, le_div_iff₀ (by positivity)]
    have hprod_eq : ∏ i ∈ range 3, ((n : ℝ) - (i : ℝ)) =
        (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
      rw [prod_range_succ, prod_range_succ, prod_range_one]; simp [sub_zero]
    rw [hprod_eq, show (Nat.factorial 3 : ℝ) = 6 by norm_num]
    have hf1 : (2 : ℝ) ^ 255 ≤ (n : ℝ) := by linarith only [hn_ge]
    have hf2 : (2 : ℝ) ^ 255 ≤ (n : ℝ) - 1 := by linarith only [hn_ge]
    have hf3 : (2 : ℝ) ^ 255 ≤ (n : ℝ) - 2 := by linarith only [hn_ge]
    calc (2 : ℝ) ^ 762 * 6
        ≤ (2 : ℝ) ^ 762 * 8 := mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
      _ = (2 : ℝ) ^ 255 * (2 : ℝ) ^ 255 * (2 : ℝ) ^ 255 := by
          rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num,
            two_pow_mul_two_pow (by decide : 762 + 3 = 765),
            two_pow_mul_two_pow (by decide : 255 + 255 = 510),
            two_pow_mul_two_pow (by decide : 510 + 255 = 765)]
      _ ≤ (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) :=
          mul_le_mul (mul_le_mul hf1 hf2 (by positivity) (by positivity))
            hf3 (by positivity) (by positivity)
  have hGoodX₁_lt : 2 * #GoodX₁ < n.choose 3 := by
    have hlt_pow : (2 : ℝ) * (2 : ℝ) ^ 656 < (2 : ℝ) ^ 762 := by
      rw [← pow_succ']
      exact two_pow_lt (by decide : 657 < 762)
    exact_mod_cast (calc (2 : ℝ) * (#GoodX₁ : ℝ)
        ≤ (2 : ℝ) * (2 : ℝ) ^ 656 := mul_le_mul_of_nonneg_left hGoodX₁_card (by norm_num)
      _ < (2 : ℝ) ^ 762 := hlt_pow
      _ ≤ (n.choose 3 : ℝ) := hchoose3_lb)
  have hprob_gt_half : 1 / 2 < 1 - Real.exp (-(2 ^ 5 * (m : ℝ) ^ ((1 : ℝ) / 6) *
      ((3 : ℝ) + (3 : ℝ)) ^ ((2 : ℝ) / 3) * Real.sqrt (Real.log (n : ℝ)))) := by
    refine one_sub_exp_neg_gt_half ?_
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 6) :=
      Real.one_le_rpow (by rw [hm_def]; exact_mod_cast Nat.one_le_pow 36 2 (by decide))
        (by norm_num)
    have hS_ge1 : (1 : ℝ) ≤ ((3 : ℝ) + (3 : ℝ)) ^ ((2 : ℝ) / 3) :=
      Real.one_le_rpow (by norm_num) (by norm_num)
    calc (1 : ℝ) ≤ 2 ^ 5 * 1 * 1 * 1 := by norm_num
      _ ≤ 2 ^ 5 * (m : ℝ) ^ ((1 : ℝ) / 6) *
            ((3 : ℝ) + (3 : ℝ)) ^ ((2 : ℝ) / 3) * Real.sqrt (Real.log (n : ℝ)) := by
          refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hm_ge1 (by norm_num))
            hS_ge1 (by norm_num) (by positivity)) hsqrt_log_lo (by norm_num) (by positivity)
  refine counterexample_prob_lt_of_subset
      (H := GoodX₁ ×ˢ (natInterval n).powersetCard 3) hbnd_pos hprob_gt_half ?_ ?_
  · rw [hbnd_card, card_product]
    simp_rw [card_powersetCard, card_natInterval]
    calc 2 * (#GoodX₁ * n.choose 3) = (2 * #GoodX₁) * n.choose 3 := by ring
      _ ≤ n.choose 3 * n.choose 3 := Nat.mul_le_mul_right _ hGoodX₁_lt.le
  · intro X hX
    rw [hbnd_eq] at hX
    rw [mem_filter, mem_product] at hX
    rw [mem_product]
    obtain ⟨⟨hX₁, hX₂⟩, d, P₁, _, T₁, _, hP₁_ap, _, _, _, hT₁_le, _, hP₁_le, _, hcov₁, _⟩ := hX
    have hX₁' := mem_powersetCard.mp hX₁
    have hT₁_lt1 : #T₁ < 1 := by exact_mod_cast hT₁_le.trans_lt hT_lt1
    have hT₁_emp : T₁ = ∅ := card_eq_zero.mp (by omega)
    subst hT₁_emp
    rw [sdiff_empty] at hcov₁
    have hP₁_nat : #P₁ ≤ L_max := by exact_mod_cast hP₁_le.trans hP₁_bound
    have hQ_ge2 : 2 ≤ #(P₁ ∩ natInterval n) := by
      have hc := card_le_card (subset_inter hcov₁ hX₁'.1)
      have hc3 : #X.1 = 3 := hX₁'.2
      omega
    obtain ⟨p, hp, hQ_sub⟩ := exists_prog_superset_inter_natInterval hP₁_ap hP₁_nat hQ_ge2
    exact ⟨mem_biUnion.mpr ⟨p, hp, mem_powersetCard.mpr
      ⟨(subset_inter hcov₁ hX₁'.1).trans hQ_sub, hX₁'.2⟩⟩, hX₂⟩

end Papers.arxiv_2108_06253
