module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David J. Lee, Samuel McCauley, Shikha
   Singh, Max Stein, "Telescoping Filter: A Practical Adaptive Filter", arXiv:2107.02866,
   https://arxiv.org/abs/2107.02866. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix C: Arithmetic Coding Interval Soundness and Bit-Shift Identities

This module formalizes the mathematical properties of arithmetic coding used in Appendix C
(`main.tex:1116-1196`) of Lee, McCauley, Singh, and Stein, *Telescoping Filter: A Practical
Adaptive Filter* (`arXiv:2107.02866`):

1. **Appendix C.3 bit-shift floor identity (`main.tex:1176-1177`):**
   `bitShiftFloorMul_eq` proves that for all `m, n : ℕ`,
   `(m >>> n) * ((1 <<< n) - 1) + (m &&& ((1 <<< n) - 1)) -`
   `(if m &&& ((1 <<< n) - 1) ≠ 0 then 1 else 0)`
   equals `m * (2 ^ n - 1) / 2 ^ n = ⌊m · (2^n - 1) / 2^n⌋`.
2. **Appendix C.1 fixed-length arithmetic coding (`main.tex:1119-1133`):**
   * `arithEncodeInterval_width`: the interval width of a message `l_1 ... l_r` equals
     `∏_i w(l_i)`.
   * `arithEncodeInterval_subset_unit`: every encoded interval lies in `[0, 1]`.
   * `arithEncodeInterval_disjoint`: distinct equal-length messages map to disjoint half-open
     intervals (justifying omitting a stop symbol for fixed 64-symbol blocks, `main.tex:1132`).
   * `arithEncodeMidpoint_injective`: midpoint encoding is injective on equal-length messages when
     all letter weights are positive.
   * `arithEncodeInterval_negLog2_width`: `-log₂(width)` equals the sum of letter information
     contents `∑_i log₂(1 / w(l_i))`.
3. **Appendix C.4 EAF two-step interval subdivision (`main.tex:1191-1196`):**
   * `eafSubinterval_in_range` and `eafSubinterval_disjoint`: distinct fingerprint extensions
     `(ℓ, x)` (`ℓ ≥ 1`, `x < 2^ℓ`) map to pairwise disjoint subintervals inside `[L + r p₀, L + r)`.

## Main definitions

* `Papers.arxiv_2107_02866.bitShiftFloorMul`
* `Papers.arxiv_2107_02866.arithCdf`
* `Papers.arxiv_2107_02866.arithStep`
* `Papers.arxiv_2107_02866.arithEncodeInterval`
* `Papers.arxiv_2107_02866.arithMidpoint`
* `Papers.arxiv_2107_02866.eafSubinterval`

## Main results

* `Papers.arxiv_2107_02866.bitShiftFloorMul_eq`
* `Papers.arxiv_2107_02866.arithEncodeInterval_width`
* `Papers.arxiv_2107_02866.arithEncodeInterval_disjoint`
* `Papers.arxiv_2107_02866.arithEncodeMidpoint_injective`
* `Papers.arxiv_2107_02866.arithEncodeInterval_negLog2_width`
* `Papers.arxiv_2107_02866.eafSubinterval_in_range`
* `Papers.arxiv_2107_02866.eafSubinterval_disjoint`
-/

public section

namespace Papers.arxiv_2107_02866

open Finset
open scoped BigOperators

/-! ### Appendix C.3: Bit-Shift Floor Identity (`main.tex:1176-1177`) -/

/-- Bitwise formula from Appendix C.3 (`main.tex:1177`) for computing `⌊m * (2^n - 1) / 2^n⌋`
without division. -/
public def bitShiftFloorMul (m n : ℕ) : ℕ :=
  (m >>> n) * ((1 <<< n) - 1) + (m &&& ((1 <<< n) - 1)) -
    if (m &&& ((1 <<< n) - 1)) ≠ 0 then 1 else 0

/-- Exact correctness of the Appendix C.3 bit-shift floor formula (`main.tex:1176-1177`):
`bitShiftFloorMul m n = m * (2 ^ n - 1) / 2 ^ n` for all `m, n : ℕ`. -/
public theorem bitShiftFloorMul_eq (m n : ℕ) :
    bitShiftFloorMul m n = m * (2 ^ n - 1) / 2 ^ n := by
  unfold bitShiftFloorMul
  have h1l : 1 <<< n = 2 ^ n := by rw [Nat.shiftLeft_eq, one_mul]
  have hsr : m >>> n = m / 2 ^ n := Nat.shiftRight_eq_div_pow m n
  have hand : m &&& (2 ^ n - 1) = m % 2 ^ n := Nat.and_two_pow_sub_one_eq_mod m n
  rw [h1l, hsr, hand]
  set p : ℕ := 2 ^ n
  have hp_pos : 0 < p := Nat.two_pow_pos n
  set q : ℕ := m / p
  set r : ℕ := m % p
  have hr_lt : r < p := Nat.mod_lt m hp_pos
  have hdiv_mod : q * p + r = m := by
    have := Nat.div_add_mod m p
    dsimp only [q, r]
    rw [mul_comm]
    exact this
  by_cases hr0 : r = 0
  · simp only [hr0, ne_eq, not_true_eq_false, ↓reduceIte, add_zero, Nat.sub_zero]
    have hm : m = q * p := by omega
    rw [hm, show q * p * (p - 1) = q * (p - 1) * p by ring, Nat.mul_div_cancel _ hp_pos]
  · simp only [hr0, ne_eq, not_false_eq_true, ↓reduceIte]
    have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
    have hexpand : m * (p - 1) = p * (q * (p - 1) + (r - 1)) + (p - r) := by
      rw [← hdiv_mod]
      zify [Nat.one_le_of_lt hp_pos, hr1, le_of_lt hr_lt]
      ring
    rw [hexpand, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt (by omega : p - r < p), add_zero]
    omega

/-! ### Appendix C.1: Interval Arithmetic Coding (`main.tex:1119-1133`) -/

/-- Cumulative probability `∑_{i < a} w(i)` of letter `a : Fin k` (`main.tex:1123`). -/
public def arithCdf {k : ℕ} (w : Fin k → ℝ) (a : Fin k) : ℝ :=
  ∑ i : Fin k, if i.val < a.val then w i else 0

/-- Single-letter interval subdivision `[lo, hi) ↦ [lo + len · cdf(a), lo + len · (cdf(a) + w(a)))`
(`main.tex:1127-1128`). -/
public def arithStep {k : ℕ} (w : Fin k → ℝ) (iv : ℝ × ℝ) (a : Fin k) : ℝ × ℝ :=
  let len := iv.2 - iv.1
  (iv.1 + len * arithCdf w a, iv.1 + len * (arithCdf w a + w a))

/-- Encode a fixed-length message `msg : List (Fin k)` as a subinterval of `[0, 1]`
(`main.tex:1127-1129`). -/
public def arithEncodeInterval {k : ℕ} (w : Fin k → ℝ) (msg : List (Fin k)) : ℝ × ℝ :=
  msg.foldl (arithStep w) (0, 1)

/-- Midpoint code representative `(lo + hi) / 2` of an interval (`main.tex:1129`). -/
public noncomputable def arithMidpoint (iv : ℝ × ℝ) : ℝ := (iv.1 + iv.2) / 2

private theorem arithCdf_nonneg {k : ℕ} {w : Fin k → ℝ} (hw : ∀ a, 0 ≤ w a) (a : Fin k) :
    0 ≤ arithCdf w a :=
  Finset.sum_nonneg fun i _ ↦ by
    split_ifs
    · exact hw i
    · exact le_rfl

private theorem arithCdf_add_le_sum {k : ℕ} {w : Fin k → ℝ} (hw : ∀ a, 0 ≤ w a) (a : Fin k) :
    arithCdf w a + w a ≤ ∑ i : Fin k, w i := by
  unfold arithCdf
  have h1 : (∑ i : Fin k, if i.val < a.val then w i else 0) + w a =
      ∑ i : Fin k, if i.val ≤ a.val then w i else 0 := by
    have hsplit : ∑ i : Fin k, (if i.val ≤ a.val then w i else 0) =
        (∑ i : Fin k, if i.val < a.val then w i else 0) +
        (∑ i : Fin k, if i = a then w i else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hlt : i.val < a.val
      · have hle : i.val ≤ a.val := le_of_lt hlt
        have hne : i ≠ a := fun h ↦ by subst h; omega
        simp [hlt, hle, hne]
      · by_cases heq : i = a
        · subst heq; simp
        · have hne : i.val ≠ a.val := fun h ↦ heq (Fin.ext h)
          have hnle : ¬ i.val ≤ a.val := by omega
          simp [hlt, heq, hnle]
    rw [hsplit]; simp
  rw [h1]
  exact Finset.sum_le_sum fun i _ ↦ by
    split_ifs
    · exact le_rfl
    · exact hw i

private theorem arithCdf_add_le_of_lt {k : ℕ} {w : Fin k → ℝ} (hw : ∀ a, 0 ≤ w a)
    {a b : Fin k} (hab : a.val < b.val) :
    arithCdf w a + w a ≤ arithCdf w b := by
  unfold arithCdf
  have h1 : (∑ i : Fin k, if i.val < a.val then w i else 0) + w a =
      ∑ i : Fin k, if i.val ≤ a.val then w i else 0 := by
    have hsplit : ∑ i : Fin k, (if i.val ≤ a.val then w i else 0) =
        (∑ i : Fin k, if i.val < a.val then w i else 0) +
        (∑ i : Fin k, if i = a then w i else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hlt : i.val < a.val
      · have hle : i.val ≤ a.val := le_of_lt hlt
        have hne : i ≠ a := fun h ↦ by subst h; omega
        simp [hlt, hle, hne]
      · by_cases heq : i = a
        · subst heq; simp
        · have hne : i.val ≠ a.val := fun h ↦ heq (Fin.ext h)
          have hnle : ¬ i.val ≤ a.val := by omega
          simp [hlt, heq, hnle]
    rw [hsplit]; simp
  rw [h1]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hia : i.val ≤ a.val
  · have hib : i.val < b.val := lt_of_le_of_lt hia hab
    simp [hia, hib]
  · simp only [hia, ↓reduceIte]
    split_ifs
    · exact hw i
    · exact le_rfl

private theorem foldl_arithStep_width {k : ℕ} (w : Fin k → ℝ) (iv : ℝ × ℝ) (msg : List (Fin k)) :
    (msg.foldl (arithStep w) iv).2 - (msg.foldl (arithStep w) iv).1 =
      (iv.2 - iv.1) * (msg.map w).prod := by
  induction msg generalizing iv with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons]
    rw [ih (arithStep w iv a)]
    unfold arithStep
    ring

private theorem foldl_arithStep_sub {k : ℕ} {w : Fin k → ℝ} (hw : ∀ a, 0 ≤ w a)
    (hsum : ∑ a : Fin k, w a = 1) (iv : ℝ × ℝ) (hiv : iv.1 ≤ iv.2) (msg : List (Fin k)) :
    iv.1 ≤ (msg.foldl (arithStep w) iv).1 ∧
    (msg.foldl (arithStep w) iv).1 ≤ (msg.foldl (arithStep w) iv).2 ∧
    (msg.foldl (arithStep w) iv).2 ≤ iv.2 := by
  induction msg generalizing iv with
  | nil => exact ⟨le_rfl, hiv, le_rfl⟩
  | cons a rest ih =>
    simp only [List.foldl_cons]
    have hlen : 0 ≤ iv.2 - iv.1 := by linarith
    have hcdf_nn : 0 ≤ arithCdf w a := arithCdf_nonneg hw a
    have hcdf_le1 : arithCdf w a + w a ≤ 1 := hsum ▸ arithCdf_add_le_sum hw a
    have hstep1 : iv.1 ≤ (arithStep w iv a).1 := by
      unfold arithStep; dsimp only; nlinarith
    have hstep2 : (arithStep w iv a).1 ≤ (arithStep w iv a).2 := by
      unfold arithStep; dsimp only; have := hw a; nlinarith
    have hstep3 : (arithStep w iv a).2 ≤ iv.2 := by
      unfold arithStep; dsimp only; nlinarith
    obtain ⟨h1, h2, h3⟩ := ih (arithStep w iv a) hstep2
    exact ⟨hstep1.trans h1, h2, h3.trans hstep3⟩

/-- Interval width theorem (`main.tex:1126-1129`): encoding `msg` produces an interval of width
`∏_i w(msg_i)`. -/
public theorem arithEncodeInterval_width {k : ℕ} (w : Fin k → ℝ) (msg : List (Fin k)) :
    (arithEncodeInterval w msg).2 - (arithEncodeInterval w msg).1 = (msg.map w).prod := by
  unfold arithEncodeInterval
  rw [foldl_arithStep_width]
  ring

/-- Every encoded interval lies inside `[0, 1]` with `lo ≤ hi`. -/
public theorem arithEncodeInterval_subset_unit {k : ℕ} {w : Fin k → ℝ} (hw : ∀ a, 0 ≤ w a)
    (hsum : ∑ a : Fin k, w a = 1) (msg : List (Fin k)) :
    0 ≤ (arithEncodeInterval w msg).1 ∧
    (arithEncodeInterval w msg).1 ≤ (arithEncodeInterval w msg).2 ∧
    (arithEncodeInterval w msg).2 ≤ 1 :=
  foldl_arithStep_sub hw hsum (0, 1) (by norm_num) msg

private theorem foldl_arithStep_disjoint {k : ℕ} {w : Fin k → ℝ} (hw : ∀ a, 0 ≤ w a)
    (hsum : ∑ a : Fin k, w a = 1) (iv : ℝ × ℝ) (hiv : iv.1 ≤ iv.2)
    {msg₁ msg₂ : List (Fin k)} (hlen : msg₁.length = msg₂.length) (hne : msg₁ ≠ msg₂) :
    (msg₁.foldl (arithStep w) iv).2 ≤ (msg₂.foldl (arithStep w) iv).1 ∨
    (msg₂.foldl (arithStep w) iv).2 ≤ (msg₁.foldl (arithStep w) iv).1 := by
  induction msg₁ generalizing iv msg₂ with
  | nil =>
    cases msg₂ with
    | nil => exact absurd rfl hne
    | cons _ _ => simp at hlen
  | cons a₁ r₁ ih =>
    cases msg₂ with
    | nil => simp at hlen
    | cons a₂ r₂ =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.foldl_cons]
      by_cases ha : a₁ = a₂
      · subst ha
        have hrne : r₁ ≠ r₂ := fun h ↦ hne (congrArg (a₁ :: ·) h)
        have hstep_le : (arithStep w iv a₁).1 ≤ (arithStep w iv a₁).2 := by
          unfold arithStep; dsimp only; have := hw a₁; nlinarith
        exact ih (arithStep w iv a₁) hstep_le hlen hrne
      · have hval_ne : a₁.val ≠ a₂.val := fun h ↦ ha (Fin.ext h)
        have hstep1_le : (arithStep w iv a₁).1 ≤ (arithStep w iv a₁).2 := by
          unfold arithStep; dsimp only; have := hw a₁; nlinarith
        have hstep2_le : (arithStep w iv a₂).1 ≤ (arithStep w iv a₂).2 := by
          unfold arithStep; dsimp only; have := hw a₂; nlinarith
        have hsub1 := foldl_arithStep_sub hw hsum (arithStep w iv a₁) hstep1_le r₁
        have hsub2 := foldl_arithStep_sub hw hsum (arithStep w iv a₂) hstep2_le r₂
        rcases lt_or_gt_of_ne hval_ne with hlt | hgt
        · left
          have hcdf := arithCdf_add_le_of_lt hw hlt
          have hsep : (arithStep w iv a₁).2 ≤ (arithStep w iv a₂).1 := by
            unfold arithStep; dsimp only; nlinarith
          exact (hsub1.2.2.trans hsep).trans hsub2.1
        · right
          have hcdf := arithCdf_add_le_of_lt hw hgt
          have hsep : (arithStep w iv a₂).2 ≤ (arithStep w iv a₁).1 := by
            unfold arithStep; dsimp only; nlinarith
          exact (hsub2.2.2.trans hsep).trans hsub1.1

/-- Disjointness of equal-length arithmetic code intervals (`main.tex:1131-1132`): distinct
messages of equal length map to disjoint half-open intervals, so no stop character is required. -/
public theorem arithEncodeInterval_disjoint {k : ℕ} {w : Fin k → ℝ} (hw : ∀ a, 0 ≤ w a)
    (hsum : ∑ a : Fin k, w a = 1) {msg₁ msg₂ : List (Fin k)}
    (hlen : msg₁.length = msg₂.length) (hne : msg₁ ≠ msg₂) :
    (arithEncodeInterval w msg₁).2 ≤ (arithEncodeInterval w msg₂).1 ∨
    (arithEncodeInterval w msg₂).2 ≤ (arithEncodeInterval w msg₁).1 :=
  foldl_arithStep_disjoint hw hsum (0, 1) (by norm_num) hlen hne

/-- Injectivity of midpoint decoding on equal-length messages (`main.tex:1129-1132`) when every
letter has positive weight. -/
public theorem arithEncodeMidpoint_injective {k : ℕ} {w : Fin k → ℝ} (hw : ∀ a, 0 < w a)
    (hsum : ∑ a : Fin k, w a = 1) {msg₁ msg₂ : List (Fin k)} (hlen : msg₁.length = msg₂.length)
    (heq : arithMidpoint (arithEncodeInterval w msg₁) =
      arithMidpoint (arithEncodeInterval w msg₂)) :
    msg₁ = msg₂ := by
  by_contra hne
  have hw_nn : ∀ a, 0 ≤ w a := fun a ↦ le_of_lt (hw a)
  have hprod_pos : ∀ l : List (Fin k), 0 < (l.map w).prod := fun l ↦
    List.prod_pos fun x hx ↦ by
      rw [List.mem_map] at hx; obtain ⟨a, _, rfl⟩ := hx; exact hw a
  have hlt1 : (arithEncodeInterval w msg₁).1 < (arithEncodeInterval w msg₁).2 := by
    have := arithEncodeInterval_width w msg₁; have := hprod_pos msg₁; linarith
  have hlt2 : (arithEncodeInterval w msg₂).1 < (arithEncodeInterval w msg₂).2 := by
    have := arithEncodeInterval_width w msg₂; have := hprod_pos msg₂; linarith
  unfold arithMidpoint at heq
  rcases arithEncodeInterval_disjoint hw_nn hsum hlen hne with h12 | h21 <;> linarith

/-- Precision-length identity: for positive letter weights, `-log₂(width(msg))` equals the sum of
letter surprisals `∑_i (-log₂ w(msg_i))` (`main.tex:654, 1117`). -/
public theorem arithEncodeInterval_negLog2_width {k : ℕ} {w : Fin k → ℝ} (hw : ∀ a, 0 < w a)
    (msg : List (Fin k)) :
    -Real.logb 2 ((arithEncodeInterval w msg).2 - (arithEncodeInterval w msg).1) =
      (msg.map fun a ↦ -Real.logb 2 (w a)).sum := by
  rw [arithEncodeInterval_width]
  induction msg with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    have hprod_pos : 0 < (rest.map w).prod := List.prod_pos fun x hx ↦ by
      rw [List.mem_map] at hx; obtain ⟨b, _, rfl⟩ := hx; exact hw b
    rw [Real.logb_mul (ne_of_gt (hw a)) (ne_of_gt hprod_pos), neg_add, ih]

/-! ### Appendix C.4: Two-Step EAF Interval Subdivision (`main.tex:1191-1196`) -/

/-- Two-step subinterval `[lo, hi)` assigned to an EAF fingerprint extension of length `ℓ ≥ 1` and
bit-pattern index `x < 2^ℓ` inside `[L, L + r)` (`main.tex:1193-1196`). -/
public noncomputable def eafSubinterval (L r p₀ : ℝ) (ℓ x : ℕ) : ℝ × ℝ :=
  let pPos := 1 - p₀
  let alpha := r * pPos * ∑ i ∈ Finset.Icc 1 (ℓ - 1), (2 : ℝ)⁻¹ ^ i
  let width := r * pPos * ((2 : ℝ)⁻¹ ^ (2 * ℓ))
  let lo := L + r * p₀ + alpha + width * (x : ℝ)
  (lo, lo + width)

private theorem sum_inv_two_pow_Icc (k : ℕ) :
    ∑ i ∈ Finset.Icc 1 k, (2 : ℝ)⁻¹ ^ i = 1 - (2 : ℝ)⁻¹ ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.sum_insert hnot, ih, pow_succ]
    ring

/-- Every EAF extension subinterval `(ℓ, x)` (`ℓ ≥ 1`, `x < 2^ℓ`) fits inside
`[L + r p₀, L + r)`. -/
public theorem eafSubinterval_in_range {L r p₀ : ℝ} (hr : 0 ≤ r) (hp1 : p₀ ≤ 1)
    {ℓ x : ℕ} (hℓ : 1 ≤ ℓ) (hx : x < 2 ^ ℓ) :
    L + r * p₀ ≤ (eafSubinterval L r p₀ ℓ x).1 ∧
    (eafSubinterval L r p₀ ℓ x).1 ≤ (eafSubinterval L r p₀ ℓ x).2 ∧
    (eafSubinterval L r p₀ ℓ x).2 ≤ L + r := by
  unfold eafSubinterval
  dsimp only
  rw [sum_inv_two_pow_Icc]
  have hpPos : 0 ≤ 1 - p₀ := by linarith
  have hpow_le1 : (2 : ℝ)⁻¹ ^ (ℓ - 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have halpha_nn : 0 ≤ r * (1 - p₀) * (1 - (2 : ℝ)⁻¹ ^ (ℓ - 1)) :=
    mul_nonneg (mul_nonneg hr hpPos) (by linarith)
  have hw_nn : 0 ≤ r * (1 - p₀) * (2 : ℝ)⁻¹ ^ (2 * ℓ) := by positivity
  have hx_le : (x : ℝ) + 1 ≤ (2 : ℝ) ^ ℓ := by exact_mod_cast hx
  have hpow_rel : (2 : ℝ)⁻¹ ^ (2 * ℓ) * (2 : ℝ) ^ ℓ = (2 : ℝ)⁻¹ ^ ℓ := by
    rw [show 2 * ℓ = ℓ + ℓ by omega, pow_add, mul_assoc, ← mul_pow]
    norm_num
  have hpow_step : (2 : ℝ)⁻¹ ^ (ℓ - 1) = 2 * (2 : ℝ)⁻¹ ^ ℓ := by
    have h1 : ℓ = (ℓ - 1) + 1 := by omega
    conv_rhs => rw [h1, pow_succ]
    rw [show (2 : ℝ) * ((2 : ℝ)⁻¹ ^ (ℓ - 1) * (2 : ℝ)⁻¹) =
      (2 : ℝ)⁻¹ ^ (ℓ - 1) * (2 * (2 : ℝ)⁻¹) by ring]
    norm_num
  have hbeta_le : (2 : ℝ)⁻¹ ^ (2 * ℓ) * ((x : ℝ) + 1) ≤ (2 : ℝ)⁻¹ ^ ℓ := by
    calc
      (2 : ℝ)⁻¹ ^ (2 * ℓ) * ((x : ℝ) + 1) ≤ (2 : ℝ)⁻¹ ^ (2 * ℓ) * (2 : ℝ) ^ ℓ :=
        mul_le_mul_of_nonneg_left hx_le (by positivity)
      _ = (2 : ℝ)⁻¹ ^ ℓ := hpow_rel
  have htot_le : (1 - (2 : ℝ)⁻¹ ^ (ℓ - 1)) + (2 : ℝ)⁻¹ ^ (2 * ℓ) * ((x : ℝ) + 1) ≤ 1 := by
    rw [hpow_step]
    have : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ ℓ := by positivity
    linarith
  refine ⟨by nlinarith, by linarith, ?_⟩
  have hmul := mul_le_mul_of_nonneg_left htot_le (mul_nonneg hr hpPos)
  linarith

/-- Pairwise disjointness of EAF extension subintervals (`main.tex:1191-1196`): distinct pairs
`(ℓ₁, x₁) ≠ (ℓ₂, x₂)` with `1 ≤ ℓᵢ` and `xᵢ < 2 ^ ℓᵢ` map to disjoint half-open intervals. -/
public theorem eafSubinterval_disjoint {L r p₀ : ℝ} (hr : 0 ≤ r) (hp1 : p₀ ≤ 1)
    {ℓ₁ x₁ ℓ₂ x₂ : ℕ} (hℓ₁ : 1 ≤ ℓ₁) (hx₁ : x₁ < 2 ^ ℓ₁) (hℓ₂ : 1 ≤ ℓ₂) (hx₂ : x₂ < 2 ^ ℓ₂)
    (hne : (ℓ₁, x₁) ≠ (ℓ₂, x₂)) :
    (eafSubinterval L r p₀ ℓ₁ x₁).2 ≤ (eafSubinterval L r p₀ ℓ₂ x₂).1 ∨
    (eafSubinterval L r p₀ ℓ₂ x₂).2 ≤ (eafSubinterval L r p₀ ℓ₁ x₁).1 := by
  have hpPos : 0 ≤ 1 - p₀ := by linarith
  have hlen_sep : ∀ {a xa b xb : ℕ}, 1 ≤ a → xa < 2 ^ a → a < b →
      (eafSubinterval L r p₀ a xa).2 ≤ (eafSubinterval L r p₀ b xb).1 := by
    intro a xa b xb ha hxa hab
    unfold eafSubinterval; dsimp only
    rw [sum_inv_two_pow_Icc, sum_inv_two_pow_Icc]
    have hxa_le : (xa : ℝ) + 1 ≤ (2 : ℝ) ^ a := by exact_mod_cast hxa
    have hpow_rel : (2 : ℝ)⁻¹ ^ (2 * a) * (2 : ℝ) ^ a = (2 : ℝ)⁻¹ ^ a := by
      rw [show 2 * a = a + a by omega, pow_add, mul_assoc, ← mul_pow]; norm_num
    have hpow_step : (2 : ℝ)⁻¹ ^ (a - 1) = 2 * (2 : ℝ)⁻¹ ^ a := by
      have h1 : a = (a - 1) + 1 := by omega
      conv_rhs => rw [h1, pow_succ]
      rw [show (2 : ℝ) * ((2 : ℝ)⁻¹ ^ (a - 1) * (2 : ℝ)⁻¹) =
        (2 : ℝ)⁻¹ ^ (a - 1) * (2 * (2 : ℝ)⁻¹) by ring]
      norm_num
    have hpow_mono : (2 : ℝ)⁻¹ ^ (b - 1) ≤ (2 : ℝ)⁻¹ ^ a :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hbeta : (2 : ℝ)⁻¹ ^ (2 * a) * ((xa : ℝ) + 1) ≤ (2 : ℝ)⁻¹ ^ a :=
      (mul_le_mul_of_nonneg_left hxa_le (by positivity)).trans (le_of_eq hpow_rel)
    have hcmp : (1 - (2 : ℝ)⁻¹ ^ (a - 1)) + (2 : ℝ)⁻¹ ^ (2 * a) * ((xa : ℝ) + 1) ≤
        1 - (2 : ℝ)⁻¹ ^ (b - 1) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hcmp (mul_nonneg hr hpPos)
    have hxb_nn : 0 ≤ r * (1 - p₀) * (2 : ℝ)⁻¹ ^ (2 * b) * (xb : ℝ) := by positivity
    linarith
  by_cases hℓ : ℓ₁ = ℓ₂
  · subst hℓ
    have hxne : x₁ ≠ x₂ := fun h ↦ hne (Prod.ext rfl h)
    rcases lt_or_gt_of_ne hxne with hlt | hgt
    · left
      unfold eafSubinterval; dsimp only
      have hle : (x₁ : ℝ) + 1 ≤ (x₂ : ℝ) := by exact_mod_cast hlt
      have hw_nn : 0 ≤ r * (1 - p₀) * (2 : ℝ)⁻¹ ^ (2 * ℓ₁) := by positivity
      nlinarith
    · right
      unfold eafSubinterval; dsimp only
      have hle : (x₂ : ℝ) + 1 ≤ (x₁ : ℝ) := by exact_mod_cast hgt
      have hw_nn : 0 ≤ r * (1 - p₀) * (2 : ℝ)⁻¹ ^ (2 * ℓ₁) := by positivity
      nlinarith
  · rcases lt_or_gt_of_ne hℓ with hlt | hgt
    · exact Or.inl (hlen_sep hℓ₁ hx₁ hlt)
    · exact Or.inr (hlen_sep hℓ₂ hx₂ hgt)

end Papers.arxiv_2107_02866
