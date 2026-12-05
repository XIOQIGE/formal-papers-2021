module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Gayfulin, "On the derivative of the
   Minkowski question-mark function", arXiv:2107.00461, https://arxiv.org/abs/2107.00461, DOI:
   https://doi.org/10.1070/im9039. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.ContinuedFractions.Continuant
public import Papers.arxiv_2107_00461.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Monotone

/-!
# Continuant Lower Estimates and Variational Inequalities

This module formalizes elementary continuant splitting and concatenation bounds together with
Lemmas 3.4, 3.6, and 3.7 of Dmitry Gayfulin, *On the derivative of the Minkowski question-mark
function* (`arXiv:2107.00461`):

- Concatenation bounds `continuant_append_ge_mul` and `continuant_append_le_two_mul`, middle-entry
  splitting identity `continuant_split_mid` and ratio bound `mul_continuant_one_le_four_mul`, and
  the Fibonacci–golden-ratio bounds `fib_succ_gt_half_goldenRatio_pow`,
  `fib_succ_ge_half_goldenRatio_pow`, and `half_goldenRatio_pow_lt_continuant`.
- Lemma 3.4 (`\label{prodlem}`, `\label{contlowest}`): `continuant_ge_prod_gtOne`, bounding a
  continuant from below by `(1 / 2) * Φ^|A|` times the product of `d / 4` over entries `d > 1`.
- Lemma 3.6 (`\label{sumprodlem}`, `\label{sumprodlemeq}`): `prod_ge_rpow_sum_div` and
  `lemma_sumprodlem`, bounding the product of a finite sequence in `[α, β]` (`3 ≤ α < β`) with sum
  `s ≥ β` from below by `β ^ (s / β)` and `β ^ ⌊s / β⌋₊`.
- Lemma 3.7 (`\label{unitvar}`): `lemma_unitvar`, showing that replacing `(m, p)` by
  `(1, p + m - 1)` across a symmetric middle block `B` cannot increase the continuant when
  `1 ≤ m ≤ p`.

All proofs use standard Lean axioms only.

## Main declarations

- `Papers.«arxiv-2107.00461».continuant_append_ge_mul`
- `Papers.«arxiv-2107.00461».continuant_append_le_two_mul`
- `Papers.«arxiv-2107.00461».continuant_split_mid`
- `Papers.«arxiv-2107.00461».mul_continuant_one_le_four_mul`
- `Papers.«arxiv-2107.00461».fib_succ_gt_half_goldenRatio_pow`
- `Papers.«arxiv-2107.00461».fib_succ_ge_half_goldenRatio_pow`
- `Papers.«arxiv-2107.00461».half_goldenRatio_pow_lt_continuant`
- `Papers.«arxiv-2107.00461».continuant_ge_prod_gtOne`
- `Papers.«arxiv-2107.00461».prod_ge_rpow_sum_div`
- `Papers.«arxiv-2107.00461».lemma_sumprodlem`
- `Papers.«arxiv-2107.00461».lemma_unitvar`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2107.00461`), Section 3.2
(Lemma 3.4 `\label{prodlem}`, Lemma 3.6 `\label{sumprodlem}`) and Section 3.3 (Lemma 3.7
`\label{unitvar}`).
-/

public section

namespace Papers.arxiv_2107_00461

open Real GenContFract

/-! ### Elementary Continuant Matrix Entry Bounds and Splitting Identities -/

private theorem continuantMatrix_zero_one_le_zero_zero {A : List ℕ} (hA : ∀ a ∈ A, 1 ≤ a) :
    continuantMatrix A 0 1 ≤ continuantMatrix A 0 0 := by
  induction A using List.reverseRecOn with
  | nil =>
    simp [continuantMatrix_nil]
  | append_singleton A' z _ =>
    have hz : 1 ≤ z := hA z (by simp)
    rw [continuantMatrix_zero_one, continuantMatrix_zero_zero]
    have h00 : continuant (A' ++ [z]) =
        continuantMatrix A' 0 0 * z + continuantMatrix A' 0 1 := by
      rw [← continuantMatrix_zero_zero, continuantMatrix_append, continuantMatrix_singleton,
        Matrix.mul_apply, Fin.sum_univ_two]
      simp [simpStepMatrix_zero_zero, simpStepMatrix_one_zero]
    rw [h00, continuantMatrix_zero_zero]
    calc
      continuant A' = continuant A' * 1 := (mul_one _).symm
      _ ≤ continuant A' * z := Nat.mul_le_mul_left _ hz
      _ ≤ continuant A' * z + continuantMatrix A' 0 1 := Nat.le_add_right _ _

private theorem continuantMatrix_one_zero_le_zero_zero {B : List ℕ} (hB : ∀ b ∈ B, 1 ≤ b) :
    continuantMatrix B 1 0 ≤ continuantMatrix B 0 0 := by
  have hrev : ∀ b ∈ B.reverse, 1 ≤ b := fun b hb ↦ hB b (List.mem_reverse.mp hb)
  have h := continuantMatrix_zero_one_le_zero_zero hrev
  rw [← transpose_continuantMatrix] at h
  simpa [Matrix.transpose_apply] using h

private theorem continuant_append_eq_matrix (A B : List ℕ) :
    continuant (A ++ B) =
      continuantMatrix A 0 0 * continuantMatrix B 0 0 +
      continuantMatrix A 0 1 * continuantMatrix B 1 0 := by
  rw [← continuantMatrix_zero_zero, continuantMatrix_append, Matrix.mul_apply, Fin.sum_univ_two]

/-- Supermultiplicativity of Euler continuants under list concatenation:
`continuant A * continuant B ≤ continuant (A ++ B)`. -/
theorem continuant_append_ge_mul (A B : List ℕ) :
    continuant A * continuant B ≤ continuant (A ++ B) := by
  rw [continuant_append_eq_matrix, continuantMatrix_zero_zero, continuantMatrix_zero_zero]
  exact Nat.le_add_right _ _

/-- Submultiplicativity of Euler continuants up to a factor of `2`:
`continuant (A ++ B) ≤ 2 * (continuant A * continuant B)` for lists of positive integers. -/
theorem continuant_append_le_two_mul {A B : List ℕ}
    (hA : ∀ a ∈ A, 1 ≤ a) (hB : ∀ b ∈ B, 1 ≤ b) :
    continuant (A ++ B) ≤ 2 * (continuant A * continuant B) := by
  rw [continuant_append_eq_matrix]
  have h1 : continuantMatrix A 0 1 ≤ continuantMatrix A 0 0 :=
    continuantMatrix_zero_one_le_zero_zero hA
  have h2 : continuantMatrix B 1 0 ≤ continuantMatrix B 0 0 :=
    continuantMatrix_one_zero_le_zero_zero hB
  have hmul : continuantMatrix A 0 1 * continuantMatrix B 1 0 ≤
      continuantMatrix A 0 0 * continuantMatrix B 0 0 :=
    Nat.mul_le_mul h1 h2
  rw [continuantMatrix_zero_zero, continuantMatrix_zero_zero] at hmul ⊢
  omega

/-- Exact expansion of a continuant `⟨A, x, B⟩` with a distinguished middle entry `x` in terms
of the continuant matrices of `A` and `B`. -/
theorem continuant_split_mid (A B : List ℕ) (x : ℕ) :
    continuant (A ++ [x] ++ B) =
      x * continuant A * continuant B +
      continuantMatrix A 0 1 * continuant B +
      continuant A * continuantMatrix B 1 0 := by
  have hassoc : A ++ [x] ++ B = A ++ (x :: B) := by simp
  rw [hassoc, continuant_append_eq_matrix]
  have hcons : continuantMatrix (x :: B) = simpStepMatrix x * continuantMatrix B :=
    continuantMatrix_cons x B
  have h00 : continuantMatrix (x :: B) 0 0 =
      x * continuantMatrix B 0 0 + continuantMatrix B 1 0 := by
    rw [hcons, Matrix.mul_apply, Fin.sum_univ_two]
    simp [simpStepMatrix_zero_zero, simpStepMatrix_zero_one]
  have h10 : continuantMatrix (x :: B) 1 0 = continuantMatrix B 0 0 := by
    rw [hcons, Matrix.mul_apply, Fin.sum_univ_two]
    simp [simpStepMatrix_one_zero, simpStepMatrix_one_one]
  rw [h00, h10, continuantMatrix_zero_zero, continuantMatrix_zero_zero]
  ring

/-- Comparing a continuant with middle entry `x` to the continuant obtained by replacing `x`
with `1`: `x * continuant (A ++ [1] ++ B) ≤ 4 * continuant (A ++ [x] ++ B)` for positive-integer
blocks `A` and `B`. -/
theorem mul_continuant_one_le_four_mul {A B : List ℕ}
    (hA : ∀ a ∈ A, 1 ≤ a) (hB : ∀ b ∈ B, 1 ≤ b) (x : ℕ) :
    x * continuant (A ++ [1] ++ B) ≤ 4 * continuant (A ++ [x] ++ B) := by
  rw [continuant_split_mid A B 1, continuant_split_mid A B x, one_mul]
  have hA' : continuantMatrix A 0 1 ≤ continuant A := by
    simpa [continuantMatrix_zero_zero] using continuantMatrix_zero_one_le_zero_zero hA
  have hB' : continuantMatrix B 1 0 ≤ continuant B := by
    simpa [continuantMatrix_zero_zero] using continuantMatrix_one_zero_le_zero_zero hB
  have h1 : continuantMatrix A 0 1 * continuant B ≤ continuant A * continuant B :=
    Nat.mul_le_mul_right _ hA'
  have h2 : continuant A * continuantMatrix B 1 0 ≤ continuant A * continuant B :=
    Nat.mul_le_mul_left _ hB'
  have hle4 : continuant A * continuant B +
      continuantMatrix A 0 1 * continuant B +
      continuant A * continuantMatrix B 1 0 ≤ 4 * (continuant A * continuant B) := by
    omega
  calc
    x * (continuant A * continuant B +
        continuantMatrix A 0 1 * continuant B +
        continuant A * continuantMatrix B 1 0)
      ≤ x * (4 * (continuant A * continuant B)) := Nat.mul_le_mul_left x hle4
    _ = 4 * (x * continuant A * continuant B) := by ring
    _ ≤ 4 * (x * continuant A * continuant B +
        continuantMatrix A 0 1 * continuant B +
        continuant A * continuantMatrix B 1 0) :=
      Nat.mul_le_mul_left 4 (by omega)

/-- Strict lower bound `(1 / 2) * Φ^t < F_{t+1}` relating powers of the golden ratio to
Fibonacci numbers. -/
theorem fib_succ_gt_half_goldenRatio_pow (t : ℕ) :
    (1 / 2 : ℝ) * Real.goldenRatio ^ t < (Nat.fib (t + 1) : ℝ) := by
  induction t using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      norm_num
    | 1 =>
      have hlt : Real.goldenRatio < 2 := Real.goldenRatio_lt_two
      norm_num [Nat.fib]
      linarith
    | k + 2 =>
      have hk1 := ih (k + 1) (by omega)
      have hk0 := ih k (by omega)
      have hphi : Real.goldenRatio ^ (k + 2) =
          Real.goldenRatio ^ (k + 1) + Real.goldenRatio ^ k := by
        calc
          Real.goldenRatio ^ (k + 2) = Real.goldenRatio ^ k * Real.goldenRatio ^ 2 := by ring
          _ = Real.goldenRatio ^ k * (Real.goldenRatio + 1) := by rw [Real.goldenRatio_sq]
          _ = Real.goldenRatio ^ (k + 1) + Real.goldenRatio ^ k := by ring
      have hfib : (Nat.fib (k + 3) : ℝ) = (Nat.fib (k + 1) : ℝ) + (Nat.fib (k + 2) : ℝ) := by
        exact_mod_cast Nat.fib_add_two (n := k + 1)
      rw [hphi, hfib]
      linarith

/-- Lower bound `(1 / 2) * Φ^t ≤ F_{t+1}` relating powers of the golden ratio to Fibonacci
numbers. -/
theorem fib_succ_ge_half_goldenRatio_pow (t : ℕ) :
    (1 / 2 : ℝ) * Real.goldenRatio ^ t ≤ (Nat.fib (t + 1) : ℝ) :=
  (fib_succ_gt_half_goldenRatio_pow t).le

/-- Strict golden-ratio lower bound `(1 / 2) * Φ^{|A|} < ⟨A⟩` for any list `A` of positive
integers. -/
theorem half_goldenRatio_pow_lt_continuant {A : List ℕ} (hA : ∀ a ∈ A, 1 ≤ a) :
    (1 / 2 : ℝ) * Real.goldenRatio ^ A.length < ((GenContFract.continuant A : ℕ) : ℝ) := by
  have hfib : Nat.fib (A.length + 1) ≤ GenContFract.continuant A :=
    GenContFract.fib_succ_le_continuant hA
  have hfib_cast : (Nat.fib (A.length + 1) : ℝ) ≤ ((GenContFract.continuant A : ℕ) : ℝ) := by
    exact_mod_cast hfib
  exact lt_of_lt_of_le (fib_succ_gt_half_goldenRatio_pow A.length) hfib_cast

/-! ### Product Lower Estimate Over Entries Greater Than One -/

private theorem eq_replicate_one_of_countGtOne_eq_zero {A : List ℕ}
    (hA : ∀ a ∈ A, 1 ≤ a) (hw : countGtOne A = 0) :
    A = List.replicate A.length 1 := by
  rw [List.eq_replicate_iff]
  refine ⟨rfl, fun a ha ↦ ?_⟩
  have h1 : 1 ≤ a := hA a ha
  by_contra hne
  have hgt : 1 < a := by omega
  have hmem : a ∈ gtOneList A := mem_gtOneList.mpr ⟨ha, hgt⟩
  have hnil : gtOneList A = [] := by
    rw [countGtOne_def] at hw
    exact List.eq_nil_of_length_eq_zero hw
  rw [hnil] at hmem
  exact List.not_mem_nil hmem

private theorem exists_split_gtOne {A : List ℕ} (hw : 0 < countGtOne A) :
    ∃ L R : List ℕ, ∃ d : ℕ, 1 < d ∧ A = L ++ [d] ++ R := by
  have hne : gtOneList A ≠ [] := by
    intro hnil
    rw [countGtOne_def, hnil] at hw
    simp at hw
  obtain ⟨d, hd_mem⟩ := List.exists_mem_of_ne_nil (gtOneList A) hne
  obtain ⟨hdA, hd1⟩ := mem_gtOneList.mp hd_mem
  obtain ⟨L, R, rfl⟩ := List.append_of_mem hdA
  exact ⟨L, R, d, hd1, by simp⟩

/-- Continuant lower estimate in terms of the golden ratio and the entries strictly greater than
`1`: for any list `A` of positive integers (`∀ a ∈ A, 1 ≤ a`),
`(1 / 2) * Φ^{|A|} * ∏_{d ∈ gtOneList A} (d / 4) ≤ ⟨A⟩`. -/
theorem continuant_ge_prod_gtOne {A : List ℕ} (hA : ∀ a ∈ A, 1 ≤ a) :
    (1 / 2 : ℝ) * Real.goldenRatio ^ A.length *
      ((gtOneList A).map fun (d : ℕ) ↦ (d : ℝ) / 4).prod ≤
      ((GenContFract.continuant A : ℕ) : ℝ) := by
  generalize hw : countGtOne A = n
  induction n generalizing A with
  | zero =>
    have hrep : A = List.replicate A.length 1 := eq_replicate_one_of_countGtOne_eq_zero hA hw
    have hflt : gtOneList A = [] := by
      rw [countGtOne_def] at hw
      exact List.eq_nil_of_length_eq_zero hw
    rw [hflt, List.map_nil, List.prod_nil, mul_one]
    have hcont : GenContFract.continuant A = Nat.fib (A.length + 1) := by
      conv_lhs => rw [hrep]
      exact continuant_replicate_one A.length
    rw [hcont]
    exact fib_succ_ge_half_goldenRatio_pow A.length
  | succ n ih =>
    obtain ⟨L, R, d, hd1, hsplit⟩ := exists_split_gtOne (A := A) (by omega)
    let A' : List ℕ := L ++ [1] ++ R
    have hL : ∀ a ∈ L, 1 ≤ a := fun a ha ↦ hA a (by rw [hsplit]; simp [ha])
    have hR : ∀ b ∈ R, 1 ≤ b := fun b hb ↦ hA b (by rw [hsplit]; simp [hb])
    have hA' : ∀ a ∈ A', 1 ≤ a := by
      intro a ha
      simp only [A', List.mem_append, List.mem_singleton] at ha
      rcases ha with (ha | rfl) | ha
      · exact hL a ha
      · exact le_rfl
      · exact hR a ha
    have hlen : A'.length = A.length := by
      rw [hsplit]
      simp [A']
    have hgtA : gtOneList A = gtOneList L ++ [d] ++ gtOneList R := by
      rw [hsplit, gtOneList_append, gtOneList_append]
      have hd_flt : gtOneList [d] = [d] := by
        rw [gtOneList_def]
        simp [hd1]
      rw [hd_flt]
    have hgtA' : gtOneList A' = gtOneList L ++ gtOneList R := by
      simp only [A', gtOneList_append]
      have h1_flt : gtOneList [1] = [] := by
        rw [gtOneList_def]
        simp
      rw [h1_flt, List.append_nil]
    have hwA' : countGtOne A' = n := by
      rw [countGtOne_def, hgtA']
      rw [countGtOne_def, hgtA] at hw
      simp only [List.length_append, List.length_singleton] at hw ⊢
      omega
    have hih := ih hA' hwA'
    have hprod : ((gtOneList A).map fun (x : ℕ) ↦ (x : ℝ) / 4).prod =
        ((d : ℝ) / 4) * ((gtOneList A').map fun (x : ℕ) ↦ (x : ℝ) / 4).prod := by
      rw [hgtA, hgtA']
      simp only [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton]
      ring
    have hratio_nat : d * GenContFract.continuant A' ≤ 4 * GenContFract.continuant A := by
      rw [hsplit]
      exact mul_continuant_one_le_four_mul hL hR d
    have hratio : ((d : ℝ) / 4) * ((GenContFract.continuant A' : ℕ) : ℝ) ≤
        ((GenContFract.continuant A : ℕ) : ℝ) := by
      have hcast : (d : ℝ) * ((GenContFract.continuant A' : ℕ) : ℝ) ≤
          4 * ((GenContFract.continuant A : ℕ) : ℝ) := by
        exact_mod_cast hratio_nat
      linarith
    have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) / 4 := by positivity
    calc
      (1 / 2 : ℝ) * Real.goldenRatio ^ A.length *
          ((gtOneList A).map fun (x : ℕ) ↦ (x : ℝ) / 4).prod
        = ((d : ℝ) / 4) * ((1 / 2 : ℝ) * Real.goldenRatio ^ A'.length *
            ((gtOneList A').map fun (x : ℕ) ↦ (x : ℝ) / 4).prod) := by
          rw [hprod, hlen]
          ring
      _ ≤ ((d : ℝ) / 4) * ((GenContFract.continuant A' : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hih hd_nonneg
      _ ≤ ((GenContFract.continuant A : ℕ) : ℝ) := hratio

/-! ### Sum-Product Lower Bound on Bounded Real Sequences -/

private theorem exp_one_lt_three : Real.exp 1 < (3 : ℝ) := by
  linarith [Real.exp_one_lt_d9]

private theorem rpow_div_le_self_of_le {r β : ℝ} (hr : 3 ≤ r) (hrβ : r ≤ β) :
    β ^ (r / β) ≤ r := by
  have he3 : Real.exp 1 < 3 := exp_one_lt_three
  have hβ_pos : 0 < β := by linarith
  have hr_pos : 0 < r := by linarith
  have hant : Real.log β / β ≤ Real.log r / r :=
    Real.log_div_self_antitoneOn (Set.mem_Ici.mpr (by linarith))
      (Set.mem_Ici.mpr (by linarith)) hrβ
  have hmul : (r / β) * Real.log β ≤ Real.log r := by
    have h1 : r * (Real.log β / β) ≤ r * (Real.log r / r) :=
      mul_le_mul_of_nonneg_left hant hr_pos.le
    have hr_ne : r ≠ 0 := hr_pos.ne'
    have h2 : r * (Real.log r / r) = Real.log r := by field_simp [hr_ne]
    have h3 : r * (Real.log β / β) = (r / β) * Real.log β := by ring
    linarith
  rw [Real.rpow_def_of_pos hβ_pos, mul_comm (Real.log β)]
  calc
    Real.exp ((r / β) * Real.log β) ≤ Real.exp (Real.log r) :=
      Real.exp_le_exp.mpr hmul
    _ = r := Real.exp_log hr_pos

/-- Continuous-exponent sum-product inequality: for `3 ≤ α ≤ β` and any finite list `R` of real
numbers in `[α, β]`, `β ^ (R.sum / β) ≤ R.prod`. -/
theorem prod_ge_rpow_sum_div {α β : ℝ} (hα : 3 ≤ α) (hαβ : α ≤ β) {R : List ℝ}
    (hR : ∀ r ∈ R, α ≤ r ∧ r ≤ β) :
    β ^ (R.sum / β) ≤ R.prod := by
  have hβ_pos : 0 < β := by linarith
  induction R with
  | nil =>
    simp
  | cons r rest ih =>
    have hr : α ≤ r ∧ r ≤ β := hR r List.mem_cons_self
    have hrest : ∀ x ∈ rest, α ≤ x ∧ x ≤ β := fun x hx ↦ hR x (List.mem_cons_of_mem r hx)
    have hstep : β ^ (r / β) ≤ r := rpow_div_le_self_of_le (hα.trans hr.1) hr.2
    have htail : β ^ (rest.sum / β) ≤ rest.prod := ih hrest
    simp only [List.sum_cons, List.prod_cons, add_div]
    rw [Real.rpow_add hβ_pos]
    exact mul_le_mul hstep htail (Real.rpow_nonneg hβ_pos.le _) (by linarith)

/-- Sum-product lower bound: for arbitrary real numbers `3 ≤ α < β` and `β ≤ s`, and any finite
sequence `R` of real numbers satisfying `α ≤ r ≤ β` for all `r ∈ R` and `R.sum = s`, we have
`β ^ ⌊s / β⌋₊ ≤ R.prod`. -/
theorem lemma_sumprodlem {α β s : ℝ} (hα : 3 ≤ α) (hαβ : α < β) (hβs : β ≤ s)
    {R : List ℝ} (hR : ∀ r ∈ R, α ≤ r ∧ r ≤ β) (hsum : R.sum = s) :
    β ^ ⌊s / β⌋₊ ≤ R.prod := by
  have hβ_pos : 0 < β := by linarith
  have hβ_ge_one : (1 : ℝ) ≤ β := by linarith
  have hs_div_nonneg : 0 ≤ s / β := div_nonneg (by linarith) hβ_pos.le
  have hfloor : (⌊s / β⌋₊ : ℝ) ≤ s / β := Nat.floor_le hs_div_nonneg
  calc
    β ^ ⌊s / β⌋₊ = β ^ (⌊s / β⌋₊ : ℝ) := (Real.rpow_natCast β _).symm
    _ ≤ β ^ (s / β) := Real.rpow_le_rpow_of_exponent_le hβ_ge_one hfloor
    _ = β ^ (R.sum / β) := by rw [hsum]
    _ ≤ R.prod := prod_ge_rpow_sum_div hα hαβ.le hR

/-! ### Variational Inequality Across a Symmetric Block -/

private theorem continuant_five_block (A B C : List ℕ) (x y : ℕ) :
    continuant (A ++ [x] ++ B ++ [y] ++ C) =
      (x * continuantMatrix A 0 0 + continuantMatrix A 0 1) *
        (continuantMatrix B 0 0 * (y * continuantMatrix C 0 0 + continuantMatrix C 1 0) +
         continuantMatrix B 0 1 * continuantMatrix C 0 0) +
      continuantMatrix A 0 0 *
        (continuantMatrix B 1 0 * (y * continuantMatrix C 0 0 + continuantMatrix C 1 0) +
         continuantMatrix B 1 1 * continuantMatrix C 0 0) := by
  have hM : continuantMatrix (A ++ [x] ++ B ++ [y] ++ C) =
      (continuantMatrix A * simpStepMatrix x) *
      (continuantMatrix B * (simpStepMatrix y * continuantMatrix C)) := by
    simp only [continuantMatrix_append, continuantMatrix_singleton, Matrix.mul_assoc]
  rw [← continuantMatrix_zero_zero, hM, Matrix.mul_apply, Fin.sum_univ_two]
  have hAx0 : (continuantMatrix A * simpStepMatrix x) 0 0 =
      x * continuantMatrix A 0 0 + continuantMatrix A 0 1 := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp [simpStepMatrix_zero_zero, simpStepMatrix_one_zero]
    ring
  have hAx1 : (continuantMatrix A * simpStepMatrix x) 0 1 = continuantMatrix A 0 0 := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp [simpStepMatrix_zero_one, simpStepMatrix_one_one]
  have hyC0 : (simpStepMatrix y * continuantMatrix C) 0 0 =
      y * continuantMatrix C 0 0 + continuantMatrix C 1 0 := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp [simpStepMatrix_zero_zero, simpStepMatrix_zero_one]
  have hyC1 : (simpStepMatrix y * continuantMatrix C) 1 0 = continuantMatrix C 0 0 := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp [simpStepMatrix_one_zero, simpStepMatrix_one_one]
  have hByC0 : (continuantMatrix B * (simpStepMatrix y * continuantMatrix C)) 0 0 =
      continuantMatrix B 0 0 * (y * continuantMatrix C 0 0 + continuantMatrix C 1 0) +
      continuantMatrix B 0 1 * continuantMatrix C 0 0 := by
    rw [Matrix.mul_apply, Fin.sum_univ_two, hyC0, hyC1]
  have hByC1 : (continuantMatrix B * (simpStepMatrix y * continuantMatrix C)) 1 0 =
      continuantMatrix B 1 0 * (y * continuantMatrix C 0 0 + continuantMatrix C 1 0) +
      continuantMatrix B 1 1 * continuantMatrix C 0 0 := by
    rw [Matrix.mul_apply, Fin.sum_univ_two, hyC0, hyC1]
  rw [hAx0, hAx1, hByC0, hByC1]

/-- Variational inequality across a symmetric block: if `A`, `C` are (possibly empty) lists of
positive integers, `B` is a symmetric list (`B.reverse = B`) of positive integers, and
`1 ≤ m ≤ p`, then `⟨A, 1, B, p + m - 1, C⟩ ≤ ⟨A, m, B, p, C⟩`. (Over `ℕ`, nonnegativity of the
entries of `B` and `C` is automatic, so only `∀ a ∈ A, 1 ≤ a` is needed.) -/
theorem lemma_unitvar {A B C : List ℕ}
    (hA : ∀ a ∈ A, 1 ≤ a) (hBsym : B.reverse = B) {m p : ℕ} (hm : 1 ≤ m) (hmp : m ≤ p) :
    GenContFract.continuant (A ++ [1] ++ B ++ [p + m - 1] ++ C) ≤
      GenContFract.continuant (A ++ [m] ++ B ++ [p] ++ C) := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · simp
  · have hsym : continuantMatrix B 1 0 = continuantMatrix B 0 1 := by
      have ht : (continuantMatrix B).transpose = continuantMatrix B := by
        rw [transpose_continuantMatrix, hBsym]
      have h01 := congr_fun (congr_fun ht 0) 1
      simpa [Matrix.transpose_apply] using h01
    have hA_le : continuantMatrix A 0 1 ≤ continuantMatrix A 0 0 :=
      continuantMatrix_zero_one_le_zero_zero hA
    have hp2 : 2 ≤ p := by omega
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, by omega⟩
    obtain ⟨q, rfl⟩ : ∃ q : ℕ, p = q + 2 := ⟨p - 2, by omega⟩
    have hsub : q + 2 + (k + 1) - 1 = q + k + 2 := by omega
    rw [hsub]
    zify
    rw [continuant_five_block A B C 1 (q + k + 2), continuant_five_block A B C (k + 1) (q + 2),
      hsym]
    push_cast
    have ha_le_z : ((continuantMatrix A 0 1 : ℕ) : ℤ) ≤ ((continuantMatrix A 0 0 : ℕ) : ℤ) := by
      exact_mod_cast hA_le
    have ha00 : (0 : ℤ) ≤ ((continuantMatrix A 0 0 : ℕ) : ℤ) := Int.natCast_nonneg _
    have hb00 : (0 : ℤ) ≤ ((continuantMatrix B 0 0 : ℕ) : ℤ) := Int.natCast_nonneg _
    have hc00 : (0 : ℤ) ≤ ((continuantMatrix C 0 0 : ℕ) : ℤ) := Int.natCast_nonneg _
    have hc10 : (0 : ℤ) ≤ ((continuantMatrix C 1 0 : ℕ) : ℤ) := Int.natCast_nonneg _
    have hk : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg _
    have hq : (0 : ℤ) ≤ (q : ℤ) := Int.natCast_nonneg _
    set a00 : ℤ := ((continuantMatrix A 0 0 : ℕ) : ℤ)
    set a01 : ℤ := ((continuantMatrix A 0 1 : ℕ) : ℤ)
    set b00 : ℤ := ((continuantMatrix B 0 0 : ℕ) : ℤ)
    set b01 : ℤ := ((continuantMatrix B 0 1 : ℕ) : ℤ)
    set b11 : ℤ := ((continuantMatrix B 1 1 : ℕ) : ℤ)
    set c00 : ℤ := ((continuantMatrix C 0 0 : ℕ) : ℤ)
    set c10 : ℤ := ((continuantMatrix C 1 0 : ℕ) : ℤ)
    have ha_diff : 0 ≤ a00 - a01 := by linarith
    have hdiff :
        (((k : ℤ) + 1) * a00 + a01) * (b00 * (((q : ℤ) + 2) * c00 + c10) + b01 * c00) +
          a00 * (b01 * (((q : ℤ) + 2) * c00 + c10) + b11 * c00) -
        ((1 * a00 + a01) * (b00 * (((q : ℤ) + (k : ℤ) + 2) * c00 + c10) + b01 * c00) +
          a00 * (b01 * (((q : ℤ) + (k : ℤ) + 2) * c00 + c10) + b11 * c00)) =
        (k : ℤ) * b00 * (((q : ℤ) * a00 + (a00 - a01)) * c00 + a00 * c10) := by
      ring
    have hnonneg :
        0 ≤ (k : ℤ) * b00 * (((q : ℤ) * a00 + (a00 - a01)) * c00 + a00 * c10) := by
      positivity
    linarith

end Papers.arxiv_2107_00461
