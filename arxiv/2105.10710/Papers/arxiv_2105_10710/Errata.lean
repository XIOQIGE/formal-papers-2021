module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Addea Gupta, "Diophantus Equations and
   Partially Ordered Sets", arXiv:2105.10710, https://arxiv.org/abs/2105.10710. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2105_10710.FactorialRatios
public import «Papers».arxiv_2105_10710.RecurrenceApplications

/-!
# Ordering and Boundary Counterexamples (`arXiv:2105.10710`)

This file formalizes concrete counterexamples on genuine carriers showing the sharpness of the
ordering and boundary hypotheses documented in `Papers/arxiv_2105_10710/README.md`
(`## Formalization Notes`) for Addea Gupta, *Diophantus Equations and Partially Ordered Sets*
(`arXiv:2105.10710v1`, `Project.tex`):

1. **Section 1 & Theorem 2.1 (`Project.tex`, lines 68–75, 122–123)**: Both the inequality
   `a₁! ⋯ aₙ! ≥ b₁! ⋯ bₖ!` and its equality criterion `a = b` require `(a₁, …, aₙ)` and
   `(b₁, …, bₖ)` to be ordered non-increasingly (`a₁ ≥ ⋯ ≥ aₙ`, `b₁ ≥ ⋯ ≥ bₖ`).
   * `Papers.arxiv_2105_10710.erratum_majorizing_ineq_counterexample`: `(3, 2) ≻ (1, 4)` has
     `3! · 2! = 12 < 24 = 1! · 4!`.
   * `Papers.arxiv_2105_10710.erratum_majorizing_eq_counterexample`: `(2, 1) ≻ (1, 2)` has
     `2! · 1! = 1! · 2! = 2` despite `(2, 1) ≠ (1, 2)`.

2. **Section 1 Theorem A & Section 2 Theorem 2.3 (`Project.tex`, lines 80–85, 178–187)**:
   Both sequences must be ordered non-increasingly, and under weak majorization
   `a₁ + ⋯ + aₙ ≥ b₁ + ⋯ + bₖ` (Section 1, line 72) the sharp auxiliary condition
   `a.sum = b.sum ∨ f 1 ≤ f 2` (`a.sum = b.sum ∨ f 1 < f 2` for equality) for strictly
   increasing ratios, and `a.sum = b.sum ∨ f 2 ≤ f 1` (`a.sum = b.sum ∨ f 2 < f 1` for
   equality) for strictly decreasing ratios, is needed.
   * `Papers.arxiv_2105_10710.erratum_main_nonincreasing_counterexample`: `f(x) = 2^{x(x-1)/2}`
     on `(3, 2) ≻ (1, 4)` gives `f(3) f(2) = 16 < 64 = f(1) f(4)`.
   * `Papers.arxiv_2105_10710.erratum_main_mono_weak_sum_counterexample`:
     `f(x) = (1/4)^x · 2^{x(x-1)/2}` on `(2, 2) ≻ (2, 1)` gives
     `f(2) f(2) = 1/64 < 1/32 = f(2) f(1)`.
   * `Papers.arxiv_2105_10710.erratum_main_anti_weak_sum_counterexample`:
     `f(x) = 4^x · (1/2)^{x(x-1)/2}` on `(2, 2) ≻ (2, 1)` gives `f(2) f(1) = 32 < 64 = f(2) f(2)`.

3. **Section 1 Theorem B & Section 2 Theorem 2.4 (`Project.tex`, lines 93–98, 203–212)**:
   Both sequences must be ordered non-increasingly, and under weak majorization the sharp
   auxiliary condition `a.sum = b.sum ∨ f 1 ≤ f 2` (`a.sum = b.sum ∨ f 1 < f 2` for equality)
   for strictly increasing differences, and `a.sum = b.sum ∨ f 2 ≤ f 1`
   (`a.sum = b.sum ∨ f 2 < f 1` for equality) for strictly decreasing differences, is needed.
   * `Papers.arxiv_2105_10710.erratum_main2_nonincreasing_counterexample`: `f(x) = x^2` on
     `(3, 2) ≻ (1, 4)` gives `f(3) + f(2) = 13 < 17 = f(1) + f(4)`.
   * `Papers.arxiv_2105_10710.erratum_main2_mono_weak_sum_counterexample`: `f(x) = x^2 - 4x` on
     `(2, 2) ≻ (2, 1)` gives `f(2) + f(2) = -8 < -7 = f(2) + f(1)`.
   * `Papers.arxiv_2105_10710.erratum_main2_anti_weak_sum_counterexample`: `f(x) = 4x - x^2` on
     `(2, 2) ≻ (2, 1)` gives `f(2) + f(1) = 7 < 8 = f(2) + f(2)`.
   * `Papers.arxiv_2105_10710.erratum_weak_sum_equality_boundary_counterexamples`: `f 1 = f 2`
     counterexamples showing strict `<` is required for equality characterization in Theorems A/2.3
     and B/2.4.

4. **Section 3, Theorem 3.2(2) (`Project.tex`, line 234)**:
   Under weak majorization `a₁ + ⋯ + aₙ ≥ b₁ + ⋯ + bₖ` without `a.sum = b.sum`, the uniqueness
   characterization for `f(x) = x / ((x - 1)!)^(1 / (x - 1))` fails even when all entries are `≥ 2`
   or when both sequences have equal length.
   * `Papers.arxiv_2105_10710.erratum_thm3_2_part2_weak_sum_counterexample`:
     `(4, 4, 4, 4, 4, 4, 3, 3) ≻ (2, 2, 2, 2, 2, 2, 2, 2, 2)` evaluates to `512` on both sides.
   * `Papers.arxiv_2105_10710.erratum_thm3_2_part2_equal_len_counterexample`:
     `(4, 4, 4, 1) ≻ (2, 2, 2, 2)` has equal length and evaluates to `16` on both sides.

5. **Section 3, Theorem 3.3(ii)–(iii) (lines 281–289)**:
   The condition `n, k > 1` is required; for `n = 1` and `k = 2`, both sides of the equations
   in parts (ii) and (iii) evaluate to `1` even though `n ≠ k`.
   * `Papers.arxiv_2105_10710.erratum_thm3_3_unit_counterexample`.

6. **Section 3, Theorem 3.7 (lines 330–332)**:
   Under weak majorization `n₁ + ⋯ + n_k ≥ m₁ + ⋯ + m_ℓ`, the sequence `A_n = n + 1` (generated
   by `a = 2 > 0`, `b = -1 < 0`, `A_0 = 1`, `A_1 = 2`, with `A_1^2 - a A_1 - b = 1 > 0`) satisfies
   every hypothesis of Theorem 3.7, yet `(5) ≻ (2, 1)` gives `A_5 = 6 = A_2 · A_1` with
   `(5) ≠ (2, 1)`, so `¬ HasUniquenessProperty A` without equal sum `n.sum = m.sum`.
   * `Papers.arxiv_2105_10710.erratum_linearRecurrence_uniqueness_counterexample`.

7. **Section 3, Theorems 3.2 & 3.4 (lines 230–312)**:
   Without non-increasing order, `(2, 1) ≻ (1, 2)` and `(3, 2) ≻ (2, 3)` have equal length, equal
   sum, and `a ≠ b`, yet give equal products and sums for all parts of Theorems 3.2 and 3.4
   (including with all entries `≥ 2`).
   * `Papers.arxiv_2105_10710.counterexample_thm3_2_thm3_4_nonincreasing`.
   * `Papers.arxiv_2105_10710.counterexample_thm3_2_thm3_4_two_le_nonincreasing`.
-/

public section

open scoped Nat

namespace Papers.arxiv_2105_10710

private theorem majorizes_of_fin {l₁ l₂ : List ℕ+} (hlen : l₁.length ≤ l₂.length)
    (hpre : ∀ i : Fin (l₁.length + 1),
      ((l₁.take i).map PNat.val).sum ≥ ((l₂.take i).map PNat.val).sum)
    (hsum : (l₁.map PNat.val).sum ≥ (l₂.map PNat.val).sum) :
    Majorizes (PosSeq.ofList l₁) (PosSeq.ofList l₂) := by
  rw [majorizes_def]
  refine ⟨by simpa only [PosSeq.length_ofList] using hlen, fun i hi ↦ ?_,
    by simpa only [PosSeq.sum_ofList] using hsum⟩
  simp only [PosSeq.length_ofList] at hi
  simpa only [PosSeq.take_ofList, PosSeq.sum_ofList] using hpre ⟨i, Nat.lt_succ_of_le hi⟩

private theorem majorizes_32_14 :
    Majorizes (PosSeq.ofList [3, 2]) (PosSeq.ofList [1, 4]) :=
  majorizes_of_fin (by decide) (by decide) (by decide)

private theorem majorizes_21_12 :
    Majorizes (PosSeq.ofList [2, 1]) (PosSeq.ofList [1, 2]) :=
  majorizes_of_fin (by decide) (by decide) (by decide)

private theorem majorizes_22_21 :
    Majorizes (PosSeq.ofList [2, 2]) (PosSeq.ofList [2, 1]) :=
  majorizes_of_fin (by decide) (by decide) (by decide)

private theorem tri_succ_eq (x : ℕ) : (x + 1) * x / 2 = x * (x - 1) / 2 + x := by
  induction x with
  | zero => rfl
  | succ k ih =>
    simp only [Nat.add_sub_cancel] at ih ⊢
    have hk : (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
    rw [hk]
    omega

/-- **Counterexample 1(a) (Section 1 & Theorem 2.1, lines 68–75, 122–123)**:
Without non-increasing order, `(3, 2) ≻ (1, 4)` satisfies `3! · 2! = 12 < 24 = 1! · 4!`. -/
theorem erratum_majorizing_ineq_counterexample :
    let a := PosSeq.ofList [3, 2]
    let b := PosSeq.ofList [1, 4]
    Majorizes a b ∧ a.factorialProd < b.factorialProd :=
  ⟨majorizes_32_14, by simp only [PosSeq.factorialProd_cons, PosSeq.factorialProd_nil]; decide⟩

/-- **Counterexample 1(b) (Section 1 & Theorem 2.1, lines 68–75, 122–123)**:
Without non-increasing order, `(2, 1) ≻ (1, 2)` satisfies `2! · 1! = 1! · 2!` with
`(2, 1) ≠ (1, 2)`. -/
theorem erratum_majorizing_eq_counterexample :
    let a := PosSeq.ofList [2, 1]
    let b := PosSeq.ofList [1, 2]
    Majorizes a b ∧ a.factorialProd = b.factorialProd ∧ a ≠ b :=
  ⟨majorizes_21_12,
    by simp only [PosSeq.factorialProd_cons, PosSeq.factorialProd_nil]; decide,
    by rw [ne_eq, PosSeq.ext_iff]; decide⟩

/-- **Counterexample 2(a) (Section 1 Theorem A & Theorem 2.3, lines 80–85,
178–187)**:
Without non-increasing order, `f(x) = 2^{x(x-1)/2}` satisfies `f(0) = 1`, `f(x) > 0`, and strictly
increasing `f(x+1)/f(x) = 2^x`, yet `(3, 2) ≻ (1, 4)` with equal sum `5` gives
`f(3) f(2) = 16 < 64 = f(1) f(4)`. -/
theorem erratum_main_nonincreasing_counterexample :
    let f : ℕ → ℝ := fun x ↦ (2 : ℝ) ^ (x * (x - 1) / 2)
    let a := PosSeq.ofList [3, 2]
    let b := PosSeq.ofList [1, 4]
    f 0 = 1 ∧ (∀ x, 0 < f x) ∧ StrictMono (fun x ↦ f (x + 1) / f x) ∧
      Majorizes a b ∧ a.sum = b.sum ∧ a.evalProd f < b.evalProd f := by
  dsimp only
  refine ⟨by norm_num, fun _ ↦ by positivity, ?_, majorizes_32_14,
    by rw [PosSeq.sum_ofList, PosSeq.sum_ofList]; decide, ?_⟩
  · simp only [Nat.add_sub_cancel]
    have hratio : (fun x : ℕ ↦ (2 : ℝ) ^ ((x + 1) * x / 2) / (2 : ℝ) ^ (x * (x - 1) / 2)) =
        fun x : ℕ ↦ (2 : ℝ) ^ x := by
      ext x
      rw [tri_succ_eq, pow_add, mul_div_cancel_left₀ _ (by positivity)]
    rw [hratio]
    exact pow_right_strictMono₀ one_lt_two
  · simp only [PosSeq.evalProd_cons, PosSeq.evalProd_nil, PNat.val_ofNat]
    norm_num

/-- **Counterexample 2(b) (Section 1 Theorem A & Theorem 2.3, lines 80–85, 178–187)**:
Under weak majorization `a.sum ≥ b.sum`, without `a.sum = b.sum ∨ f 1 ≤ f 2`,
`f(x) = (1/4)^x · 2^{x(x-1)/2}` satisfies `f(0) = 1`, `f(x) > 0`, and strictly increasing
`f(x+1)/f(x) = (1/4) · 2^x`, yet non-increasing `(2, 2) ≻ (2, 1)` gives
`f(2) f(2) = 1/64 < 1/32 = f(2) f(1)`. -/
theorem erratum_main_mono_weak_sum_counterexample :
    let f : ℕ → ℝ := fun x ↦ (1 / 4 : ℝ) ^ x * (2 : ℝ) ^ (x * (x - 1) / 2)
    let a := PosSeq.ofList [2, 2]
    let b := PosSeq.ofList [2, 1]
    f 0 = 1 ∧ (∀ x, 0 < f x) ∧ StrictMono (fun x ↦ f (x + 1) / f x) ∧
      a.IsNonIncreasing ∧ b.IsNonIncreasing ∧ Majorizes a b ∧
      a.evalProd f < b.evalProd f := by
  dsimp only
  refine ⟨by norm_num, fun _ ↦ by positivity, ?_,
    by simp [PosSeq.isNonIncreasing_ofList], by simp [PosSeq.isNonIncreasing_ofList],
    majorizes_22_21, ?_⟩
  · simp only [Nat.add_sub_cancel]
    have hratio : (fun x : ℕ ↦
        ((1 / 4 : ℝ) ^ (x + 1) * (2 : ℝ) ^ ((x + 1) * x / 2)) /
          ((1 / 4 : ℝ) ^ x * (2 : ℝ) ^ (x * (x - 1) / 2))) =
        fun x : ℕ ↦ (1 / 4 : ℝ) * (2 : ℝ) ^ x := by
      ext x
      rw [pow_succ', tri_succ_eq, pow_add]
      have h1 : (1 / 4 : ℝ) ^ x ≠ 0 := by positivity
      have h2 : (2 : ℝ) ^ (x * (x - 1) / 2) ≠ 0 := by positivity
      field_simp [h1, h2]
    rw [hratio]
    exact (pow_right_strictMono₀ one_lt_two).const_mul (by norm_num)
  · simp only [PosSeq.evalProd_cons, PosSeq.evalProd_nil, PNat.val_ofNat]
    norm_num

/-- **Counterexample 2(c) (Section 1 Theorem A & Theorem 2.3, lines 80–85, 178–187)**:
Under weak majorization `a.sum ≥ b.sum`, without `a.sum = b.sum ∨ f 2 ≤ f 1`,
`f(x) = 4^x · (1/2)^{x(x-1)/2}` satisfies `f(0) = 1`, `f(x) > 0`, and strictly decreasing
`f(x+1)/f(x) = 4 · (1/2)^x`, yet non-increasing `(2, 2) ≻ (2, 1)` gives
`f(2) f(1) = 32 < 64 = f(2) f(2)`. -/
theorem erratum_main_anti_weak_sum_counterexample :
    let f : ℕ → ℝ := fun x ↦ (4 : ℝ) ^ x * (1 / 2 : ℝ) ^ (x * (x - 1) / 2)
    let a := PosSeq.ofList [2, 2]
    let b := PosSeq.ofList [2, 1]
    f 0 = 1 ∧ (∀ x, 0 < f x) ∧ StrictAnti (fun x ↦ f (x + 1) / f x) ∧
      a.IsNonIncreasing ∧ b.IsNonIncreasing ∧ Majorizes a b ∧
      b.evalProd f < a.evalProd f := by
  dsimp only
  refine ⟨by norm_num, fun _ ↦ by positivity, ?_,
    by simp [PosSeq.isNonIncreasing_ofList], by simp [PosSeq.isNonIncreasing_ofList],
    majorizes_22_21, ?_⟩
  · simp only [Nat.add_sub_cancel]
    have hratio : (fun x : ℕ ↦
        ((4 : ℝ) ^ (x + 1) * (1 / 2 : ℝ) ^ ((x + 1) * x / 2)) /
          ((4 : ℝ) ^ x * (1 / 2 : ℝ) ^ (x * (x - 1) / 2))) =
        fun x : ℕ ↦ (4 : ℝ) * (1 / 2 : ℝ) ^ x := by
      ext x
      rw [pow_succ', tri_succ_eq, pow_add]
      have h1 : (4 : ℝ) ^ x ≠ 0 := by positivity
      have h2 : (1 / 2 : ℝ) ^ (x * (x - 1) / 2) ≠ 0 := by positivity
      field_simp [h1, h2]
    rw [hratio]
    exact (pow_right_strictAnti₀ (by norm_num) (by norm_num)).const_mul (by norm_num)
  · simp only [PosSeq.evalProd_cons, PosSeq.evalProd_nil, PNat.val_ofNat]
    norm_num

/-- **Counterexample 3(a) (Section 1 Theorem B & Theorem 2.4, lines 93–98, 203–212)**:
Without non-increasing order, `f(x) = x^2` satisfies `f(0) = 0` and strictly increasing
`f(x+1) - f(x) = 2x + 1`, yet `(3, 2) ≻ (1, 4)` with equal sum `5` gives
`f(3) + f(2) = 13 < 17 = f(1) + f(4)`. -/
theorem erratum_main2_nonincreasing_counterexample :
    let f : ℕ → ℝ := fun x ↦ (x : ℝ) ^ 2
    let a := PosSeq.ofList [3, 2]
    let b := PosSeq.ofList [1, 4]
    f 0 = 0 ∧ StrictMono (fun x ↦ f (x + 1) - f x) ∧
      Majorizes a b ∧ a.sum = b.sum ∧ a.evalSum f < b.evalSum f := by
  dsimp only
  refine ⟨by norm_num, ?_, majorizes_32_14,
    by rw [PosSeq.sum_ofList, PosSeq.sum_ofList]; decide, ?_⟩
  · intro m n hmn
    have hlt : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hmn
    dsimp only
    push_cast
    nlinarith
  · simp only [PosSeq.evalSum_cons, PosSeq.evalSum_nil, PNat.val_ofNat]
    norm_num

/-- **Counterexample 3(b) (Section 1 Theorem B & Theorem 2.4, lines 93–98, 203–212)**:
Under weak majorization `a.sum ≥ b.sum`, without `a.sum = b.sum ∨ f 1 ≤ f 2`, `f(x) = x^2 - 4x`
satisfies `f(0) = 0` and strictly increasing `f(x+1) - f(x) = 2x - 3`, yet non-increasing
`(2, 2) ≻ (2, 1)` gives `f(2) + f(2) = -8 < -7 = f(2) + f(1)`. -/
theorem erratum_main2_mono_weak_sum_counterexample :
    let f : ℕ → ℝ := fun x ↦ (x : ℝ) ^ 2 - 4 * (x : ℝ)
    let a := PosSeq.ofList [2, 2]
    let b := PosSeq.ofList [2, 1]
    f 0 = 0 ∧ StrictMono (fun x ↦ f (x + 1) - f x) ∧
      a.IsNonIncreasing ∧ b.IsNonIncreasing ∧ Majorizes a b ∧
      a.evalSum f < b.evalSum f := by
  dsimp only
  refine ⟨by norm_num, ?_,
    by simp [PosSeq.isNonIncreasing_ofList], by simp [PosSeq.isNonIncreasing_ofList],
    majorizes_22_21, ?_⟩
  · intro m n hmn
    have hlt : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hmn
    dsimp only
    push_cast
    nlinarith
  · simp only [PosSeq.evalSum_cons, PosSeq.evalSum_nil, PNat.val_ofNat]
    norm_num

/-- **Counterexample 3(c) (Section 1 Theorem B & Theorem 2.4, lines 93–98, 203–212)**:
Under weak majorization `a.sum ≥ b.sum`, without `a.sum = b.sum ∨ f 2 ≤ f 1`, `f(x) = 4x - x^2`
satisfies `f(0) = 0` and strictly decreasing `f(x+1) - f(x) = 3 - 2x`, yet non-increasing
`(2, 2) ≻ (2, 1)` gives `f(2) + f(1) = 7 < 8 = f(2) + f(2)`. -/
theorem erratum_main2_anti_weak_sum_counterexample :
    let f : ℕ → ℝ := fun x ↦ 4 * (x : ℝ) - (x : ℝ) ^ 2
    let a := PosSeq.ofList [2, 2]
    let b := PosSeq.ofList [2, 1]
    f 0 = 0 ∧ StrictAnti (fun x ↦ f (x + 1) - f x) ∧
      a.IsNonIncreasing ∧ b.IsNonIncreasing ∧ Majorizes a b ∧
      b.evalSum f < a.evalSum f := by
  dsimp only
  refine ⟨by norm_num, ?_,
    by simp [PosSeq.isNonIncreasing_ofList], by simp [PosSeq.isNonIncreasing_ofList],
    majorizes_22_21, ?_⟩
  · intro m n hmn
    have hlt : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hmn
    dsimp only
    push_cast
    nlinarith
  · simp only [PosSeq.evalSum_cons, PosSeq.evalSum_nil, PNat.val_ofNat]
    norm_num

/-- **Counterexample 4 (Section 3, Theorem 3.3(ii)–(iii), lines 281–289)**:
For `n = 1` and `k = 2`, `n ≠ k` while both equations in Theorem 3.3(ii)–(iii) hold trivially as
`1 = 1`; thus the hypothesis `n, k > 1` is required. -/
theorem erratum_thm3_3_unit_counterexample :
    let n : ℕ+ := 1
    let k : ℕ+ := 2
    n ≠ k ∧
      ((k : ℝ) ^ ((k : ℕ) - 1) / (((k : ℕ) - 1)! : ℝ)) ^ ((n : ℕ) * ((n : ℕ) - 1)) =
        ((n : ℝ) ^ ((n : ℕ) - 1) / (((n : ℕ) - 1)! : ℝ)) ^ ((k : ℕ) * ((k : ℕ) - 1)) ∧
      ((k : ℝ) ^ ((k : ℕ) ^ 2 - 1) / (((k : ℕ) - 1)! : ℝ)) ^ ((n : ℕ) * ((n : ℕ) - 1)) =
        ((n : ℝ) ^ ((n : ℕ) ^ 2 - 1) / (((n : ℕ) - 1)! : ℝ)) ^ ((k : ℕ) * ((k : ℕ) - 1)) := by
  dsimp only; refine ⟨by decide, ?_, ?_⟩ <;> norm_num

private theorem majorizes_5_21 :
    Majorizes (PosSeq.ofList [5]) (PosSeq.ofList [2, 1]) :=
  majorizes_of_fin (by decide) (by decide) (by decide)

/-- **Counterexample 5 (Section 3, Theorem 3.7, lines 330–332)**:
With `a = 2 > 0`, `b = -1 < 0`, and `A_n = n + 1`, every hypothesis of Theorem 3.7 holds
(`A_0 = 1`, `A_1^2 - a A_1 - b = 1 > 0`, `A_{n+2} = a A_{n+1} + b A_n`), yet `(5) ≻ (2, 1)` gives
`A_5 = 6 = A_2 · A_1` with `(5) ≠ (2, 1)`, so `¬ HasUniquenessProperty A` without equal sum
`n.sum = m.sum`. -/
theorem erratum_linearRecurrence_uniqueness_counterexample :
    let a : ℤ := 2
    let b : ℤ := -1
    let A : ℕ → ℕ := fun n ↦ n + 1
    let n := PosSeq.ofList [5]
    let m := PosSeq.ofList [2, 1]
    0 < a ∧ b < 0 ∧ A 0 = 1 ∧ 0 < (A 1 : ℤ) ^ 2 - a * (A 1 : ℤ) - b ∧
      (∀ k, (A (k + 2) : ℤ) = a * (A (k + 1) : ℤ) + b * (A k : ℤ)) ∧
      n.IsStrictlyDecreasing ∧ m.IsStrictlyDecreasing ∧ Majorizes n m ∧
      (n.toList.map fun i : ℕ+ ↦ A (i : ℕ)).prod =
        (m.toList.map fun i : ℕ+ ↦ A (i : ℕ)).prod ∧
      n ≠ m ∧ ¬ HasUniquenessProperty A := by
  dsimp only
  have h1 : (0 : ℤ) < 2 := by norm_num
  have h2 : (-1 : ℤ) < 0 := by norm_num
  have h4 : (0 : ℤ) < ((1 + 1 : ℕ) : ℤ) ^ 2 - 2 * ((1 + 1 : ℕ) : ℤ) - -1 := by norm_num
  have hrec : ∀ k : ℕ, (((k + 2 + 1 : ℕ) : ℤ)) =
      2 * ((k + 1 + 1 : ℕ) : ℤ) + -1 * ((k + 1 : ℕ) : ℤ) := by
    intro k; push_cast; ring
  have hn : (PosSeq.ofList [5]).IsStrictlyDecreasing := by
    simp [PosSeq.isStrictlyDecreasing_ofList]
  have hm : (PosSeq.ofList [2, 1]).IsStrictlyDecreasing := by
    simp [PosSeq.isStrictlyDecreasing_ofList]
  have hprod : ((PosSeq.ofList [5]).toList.map fun i : ℕ+ ↦ (i : ℕ) + 1).prod =
      ((PosSeq.ofList [2, 1]).toList.map fun i : ℕ+ ↦ (i : ℕ) + 1).prod := by decide
  have hne : PosSeq.ofList [5] ≠ PosSeq.ofList [2, 1] := by
    rw [ne_eq, PosSeq.ext_iff]; decide
  refine ⟨h1, h2, rfl, h4, hrec, hn, hm, majorizes_5_21, hprod, hne, ?_⟩
  intro huniq
  exact hne (huniq (PosSeq.ofList [5]) (PosSeq.ofList [2, 1]) hn hm majorizes_5_21 hprod)

private theorem evalProd_replicate (f : ℕ → ℝ) (m : ℕ) (x : ℕ+) :
    (PosSeq.ofList (List.replicate m x)).evalProd f = (f (x : ℕ)) ^ m := by
  induction m with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, PosSeq.evalProd_cons, ih, pow_succ']

private theorem majorizes_4x6_3x2_2x9 :
    Majorizes (PosSeq.ofList [4, 4, 4, 4, 4, 4, 3, 3])
      (PosSeq.ofList [2, 2, 2, 2, 2, 2, 2, 2, 2]) :=
  majorizes_of_fin (by decide) (by decide) (by decide)

private theorem majorizes_4441_2222 :
    Majorizes (PosSeq.ofList [4, 4, 4, 1]) (PosSeq.ofList [2, 2, 2, 2]) :=
  majorizes_of_fin (by decide) (by decide) (by decide)

private theorem rawSelfDiv_two :
    (2 : ℝ) / (((2 - 1 : ℕ)! : ℝ) ^ (1 / ((2 : ℝ) - 1))) = 2 := by
  norm_num [Nat.factorial]

private theorem rawSelfDiv_three_sq :
    ((3 : ℝ) / (((3 - 1 : ℕ)! : ℝ) ^ (1 / ((3 : ℝ) - 1)))) ^ 2 = 9 / 2 := by
  have hfac : ((3 - 1 : ℕ)! : ℝ) = 2 := by norm_num [Nat.factorial]
  have hexp : (1 : ℝ) / ((3 : ℝ) - 1) = 1 / 2 := by norm_num
  rw [hfac, hexp, div_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 2 : ℝ)) 2,
    ← Real.rpow_mul (by norm_num)]
  norm_num

private theorem rawSelfDiv_four_cube :
    ((4 : ℝ) / (((4 - 1 : ℕ)! : ℝ) ^ (1 / ((4 : ℝ) - 1)))) ^ 3 = 32 / 3 := by
  have hfac : ((4 - 1 : ℕ)! : ℝ) = 6 := by norm_num [Nat.factorial]
  have hexp : (1 : ℝ) / ((4 : ℝ) - 1) = 1 / 3 := by norm_num
  rw [hfac, hexp, div_pow, ← Real.rpow_natCast ((6 : ℝ) ^ (1 / 3 : ℝ)) 3,
    ← Real.rpow_mul (by norm_num)]
  norm_num

/-- Counterexample for Section 3, Theorem 3.2(2) (`Project.tex`, line 234)
under weak majorization without equal sum: the non-increasing sequences `(4, 4, 4, 4, 4, 4, 3, 3)`
and `(2, 2, 2, 2, 2, 2, 2, 2, 2)` have all entries `≥ 2`, satisfy `a ≻ b` and `a ≠ b`, and yield
the same product `512` for both `selfDivFactorialRoot` and the raw formula
`x ↦ x / ((x - 1)!)^(1 / (x - 1))`. -/
theorem erratum_thm3_2_part2_weak_sum_counterexample :
    (let a := PosSeq.ofList [4, 4, 4, 4, 4, 4, 3, 3]
    let b := PosSeq.ofList [2, 2, 2, 2, 2, 2, 2, 2, 2]
    a.IsNonIncreasing ∧ b.IsNonIncreasing ∧
      (∀ x ∈ a.toList, 2 ≤ (x : ℕ)) ∧ (∀ y ∈ b.toList, 2 ≤ (y : ℕ)) ∧
      Majorizes a b ∧ a ≠ b ∧
      a.evalProd selfDivFactorialRoot = b.evalProd selfDivFactorialRoot ∧
      a.evalProd (fun x : ℕ ↦ (x : ℝ) / ((x - 1)! : ℝ) ^ (1 / ((x : ℝ) - 1))) =
        b.evalProd (fun x : ℕ ↦ (x : ℝ) / ((x - 1)! : ℝ) ^ (1 / ((x : ℝ) - 1)))) := by
  dsimp only
  let g : ℕ → ℝ := fun x ↦ (x : ℝ) / ((x - 1)! : ℝ) ^ (1 / ((x : ℝ) - 1))
  have ha_eq : PosSeq.ofList [4, 4, 4, 4, 4, 4, 3, 3] =
      PosSeq.ofList (List.replicate 6 (4 : ℕ+) ++ List.replicate 2 (3 : ℕ+)) := rfl
  have hb_eq : PosSeq.ofList [2, 2, 2, 2, 2, 2, 2, 2, 2] =
      PosSeq.ofList (List.replicate 9 (2 : ℕ+)) := rfl
  have hraw : (PosSeq.ofList [4, 4, 4, 4, 4, 4, 3, 3]).evalProd g =
      (PosSeq.ofList [2, 2, 2, 2, 2, 2, 2, 2, 2]).evalProd g := by
    rw [ha_eq, hb_eq, PosSeq.evalProd_append, evalProd_replicate, evalProd_replicate,
      evalProd_replicate]
    simp only [PNat.val_ofNat]
    have h46 : (g 4) ^ 6 = ((g 4) ^ 3) ^ 2 := by ring
    rw [h46, show g 4 ^ 3 = 32 / 3 from rawSelfDiv_four_cube,
      show g 3 ^ 2 = 9 / 2 from rawSelfDiv_three_sq, show g 2 = 2 from rawSelfDiv_two]
    norm_num
  have hself : (PosSeq.ofList [4, 4, 4, 4, 4, 4, 3, 3]).evalProd selfDivFactorialRoot =
      (PosSeq.ofList [2, 2, 2, 2, 2, 2, 2, 2, 2]).evalProd selfDivFactorialRoot := by
    rw [ha_eq, hb_eq, PosSeq.evalProd_append, evalProd_replicate, evalProd_replicate,
      evalProd_replicate]
    simp only [PNat.val_ofNat]
    rw [selfDivFactorialRoot_of_two_le (by omega : 2 ≤ 4),
      selfDivFactorialRoot_of_two_le (by omega : 2 ≤ 3),
      selfDivFactorialRoot_of_two_le (by omega : 2 ≤ 2)]
    have h46 : (g 4) ^ 6 = ((g 4) ^ 3) ^ 2 := by ring
    change (g 4) ^ 6 * (g 3) ^ 2 = (g 2) ^ 9
    rw [h46, show g 4 ^ 3 = 32 / 3 from rawSelfDiv_four_cube,
      show g 3 ^ 2 = 9 / 2 from rawSelfDiv_three_sq, show g 2 = 2 from rawSelfDiv_two]
    norm_num
  refine ⟨by simp [PosSeq.isNonIncreasing_ofList], by simp [PosSeq.isNonIncreasing_ofList],
    by decide, by decide, majorizes_4x6_3x2_2x9,
    by rw [ne_eq, PosSeq.ext_iff]; decide, hself, hraw⟩

/-- Counterexample for Section 3, Theorem 3.2(2) (`Project.tex`, line 234)
showing that equal length does not replace equal sum: the non-increasing sequences `(4, 4, 4, 1)`
and `(2, 2, 2, 2)` satisfy `a ≻ b`, `a.length = b.length`, `a ≠ b`, and yield the same product
`16` under `selfDivFactorialRoot`. -/
theorem erratum_thm3_2_part2_equal_len_counterexample :
    (let a := PosSeq.ofList [4, 4, 4, 1]
    let b := PosSeq.ofList [2, 2, 2, 2]
    a.IsNonIncreasing ∧ b.IsNonIncreasing ∧ Majorizes a b ∧ a.length = b.length ∧ a ≠ b ∧
      a.evalProd selfDivFactorialRoot = b.evalProd selfDivFactorialRoot) := by
  dsimp only
  have ha_eq : PosSeq.ofList [4, 4, 4, 1] =
      PosSeq.ofList (List.replicate 3 (4 : ℕ+) ++ [(1 : ℕ+)]) := rfl
  have hb_eq : PosSeq.ofList [2, 2, 2, 2] =
      PosSeq.ofList (List.replicate 4 (2 : ℕ+)) := rfl
  have hself : (PosSeq.ofList [4, 4, 4, 1]).evalProd selfDivFactorialRoot =
      (PosSeq.ofList [2, 2, 2, 2]).evalProd selfDivFactorialRoot := by
    rw [ha_eq, hb_eq, PosSeq.evalProd_append, evalProd_replicate, evalProd_replicate,
      PosSeq.evalProd_cons, PosSeq.evalProd_nil, mul_one]
    simp only [PNat.val_ofNat, selfDivFactorialRoot_one]
    rw [selfDivFactorialRoot_of_two_le (by omega : 2 ≤ 4),
      selfDivFactorialRoot_of_two_le (by omega : 2 ≤ 2)]
    simp only [Nat.cast_ofNat]
    rw [rawSelfDiv_four_cube, rawSelfDiv_two]
    norm_num
  refine ⟨by simp [PosSeq.isNonIncreasing_ofList], by simp [PosSeq.isNonIncreasing_ofList],
    majorizes_4441_2222, by simp [PosSeq.length_ofList],
    by rw [ne_eq, PosSeq.ext_iff]; decide, hself⟩

/-- **Counterexample 6 (Section 3, Theorems 3.2 & 3.4, `Project.tex`, lines 230–312)**:
When the non-increasing order hypothesis is dropped, `(2, 1) ≻ (1, 2)` has equal length, equal
sum, and `(2, 1) ≠ (1, 2)`, yet gives equal product for `factorialDivSelfPow` and equal sums for
`((n + 1)!)^(1 / (n + 2))` and `((n + 2)!)^(1 / (n + 2))`. -/
theorem counterexample_thm3_2_thm3_4_nonincreasing :
    (let a := PosSeq.ofList [2, 1]
    let b := PosSeq.ofList [1, 2]
    Majorizes a b ∧ a.length = b.length ∧ a.sum = b.sum ∧ a ≠ b ∧
      a.evalProd factorialDivSelfPow = b.evalProd factorialDivSelfPow ∧
      a.evalSum (fun n ↦ ((n + 1)! : ℝ) ^ (1 / ((n : ℝ) + 2))) =
        b.evalSum (fun n ↦ ((n + 1)! : ℝ) ^ (1 / ((n : ℝ) + 2))) ∧
      a.evalSum (fun n ↦ ((n + 2)! : ℝ) ^ (1 / ((n : ℝ) + 2))) =
        b.evalSum (fun n ↦ ((n + 2)! : ℝ) ^ (1 / ((n : ℝ) + 2)))) := by
  dsimp only
  refine ⟨majorizes_21_12, by simp [PosSeq.length_ofList],
    by rw [PosSeq.sum_ofList, PosSeq.sum_ofList]; decide,
    by rw [ne_eq, PosSeq.ext_iff]; decide, ?_, ?_, ?_⟩
  · simp only [PosSeq.evalProd_cons, PosSeq.evalProd_nil, PNat.val_ofNat]; ring
  · simp only [PosSeq.evalSum_cons, PosSeq.evalSum_nil, PNat.val_ofNat]; ring
  · simp only [PosSeq.evalSum_cons, PosSeq.evalSum_nil, PNat.val_ofNat]; ring

/-- **Counterexample 2(d) / 3(d) (Equality boundary `f 1 = f 2` in Theorems A/2.3 and B/2.4)**:
Even when the non-strict inequality holds (`f 1 ≤ f 2` or `f 2 ≤ f 1`), if `f 1 = f 2` then
`(2, 2) ≻ (2, 1)` yields equality despite `(2, 2) ≠ (2, 1)`, showing the strict `<` condition
in `prod_eq_iff_*` and `sum_eq_iff_*` is sharp in all four monotonicity variants. -/
theorem erratum_weak_sum_equality_boundary_counterexamples :
    let a := PosSeq.ofList [2, 2]
    let b := PosSeq.ofList [2, 1]
    let f₁ : ℕ → ℝ := fun x ↦ (1 / 2 : ℝ) ^ x * (2 : ℝ) ^ (x * (x - 1) / 2)
    let f₂ : ℕ → ℝ := fun x ↦ (2 : ℝ) ^ x * (1 / 2 : ℝ) ^ (x * (x - 1) / 2)
    let g₁ : ℕ → ℝ := fun x ↦ (x : ℝ) ^ 2 - 3 * (x : ℝ)
    let g₂ : ℕ → ℝ := fun x ↦ 3 * (x : ℝ) - (x : ℝ) ^ 2
    a.IsNonIncreasing ∧ b.IsNonIncreasing ∧ Majorizes a b ∧ a ≠ b ∧
      f₁ 0 = 1 ∧ (∀ x, 0 < f₁ x) ∧ StrictMono (fun x ↦ f₁ (x + 1) / f₁ x) ∧
      f₁ 1 = f₁ 2 ∧ a.evalProd f₁ = b.evalProd f₁ ∧
      f₂ 0 = 1 ∧ (∀ x, 0 < f₂ x) ∧ StrictAnti (fun x ↦ f₂ (x + 1) / f₂ x) ∧
      f₂ 1 = f₂ 2 ∧ a.evalProd f₂ = b.evalProd f₂ ∧
      g₁ 0 = 0 ∧ StrictMono (fun x ↦ g₁ (x + 1) - g₁ x) ∧
      g₁ 1 = g₁ 2 ∧ a.evalSum g₁ = b.evalSum g₁ ∧
      g₂ 0 = 0 ∧ StrictAnti (fun x ↦ g₂ (x + 1) - g₂ x) ∧
      g₂ 1 = g₂ 2 ∧ a.evalSum g₂ = b.evalSum g₂ := by
  dsimp only
  have hf₁_mono : StrictMono fun x : ℕ ↦
      ((1 / 2 : ℝ) ^ (x + 1) * (2 : ℝ) ^ ((x + 1) * (x + 1 - 1) / 2)) /
        ((1 / 2 : ℝ) ^ x * (2 : ℝ) ^ (x * (x - 1) / 2)) := by
    have hr : (fun x : ℕ ↦
        ((1 / 2 : ℝ) ^ (x + 1) * (2 : ℝ) ^ ((x + 1) * (x + 1 - 1) / 2)) /
          ((1 / 2 : ℝ) ^ x * (2 : ℝ) ^ (x * (x - 1) / 2))) =
        fun x : ℕ ↦ (1 / 2 : ℝ) * (2 : ℝ) ^ x := by
      ext x
      rw [Nat.add_sub_cancel, pow_succ', tri_succ_eq, pow_add]
      have h1 : (1 / 2 : ℝ) ^ x ≠ 0 := by positivity
      have h2 : (2 : ℝ) ^ (x * (x - 1) / 2) ≠ 0 := by positivity
      field_simp [h1, h2]
    rw [hr]
    exact (pow_right_strictMono₀ one_lt_two).const_mul (by norm_num)
  have hf₂_anti : StrictAnti fun x : ℕ ↦
      ((2 : ℝ) ^ (x + 1) * (1 / 2 : ℝ) ^ ((x + 1) * (x + 1 - 1) / 2)) /
        ((2 : ℝ) ^ x * (1 / 2 : ℝ) ^ (x * (x - 1) / 2)) := by
    have hr : (fun x : ℕ ↦
        ((2 : ℝ) ^ (x + 1) * (1 / 2 : ℝ) ^ ((x + 1) * (x + 1 - 1) / 2)) /
          ((2 : ℝ) ^ x * (1 / 2 : ℝ) ^ (x * (x - 1) / 2))) =
        fun x : ℕ ↦ (2 : ℝ) * (1 / 2 : ℝ) ^ x := by
      ext x
      rw [Nat.add_sub_cancel, pow_succ', tri_succ_eq, pow_add]
      have h1 : (2 : ℝ) ^ x ≠ 0 := by positivity
      have h2 : (1 / 2 : ℝ) ^ (x * (x - 1) / 2) ≠ 0 := by positivity
      field_simp [h1, h2]
    rw [hr]
    exact (pow_right_strictAnti₀ (by norm_num) (by norm_num)).const_mul (by norm_num)
  have hg₁_mono : StrictMono fun x : ℕ ↦
      (((x + 1 : ℕ) : ℝ) ^ 2 - 3 * ((x + 1 : ℕ) : ℝ)) - ((x : ℝ) ^ 2 - 3 * (x : ℝ)) := by
    intro m n hmn
    have hlt : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hmn
    dsimp only; push_cast; nlinarith
  have hg₂_anti : StrictAnti fun x : ℕ ↦
      (3 * ((x + 1 : ℕ) : ℝ) - ((x + 1 : ℕ) : ℝ) ^ 2) - (3 * (x : ℝ) - (x : ℝ) ^ 2) := by
    intro m n hmn
    have hlt : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hmn
    dsimp only; push_cast; nlinarith
  refine ⟨by simp [PosSeq.isNonIncreasing_ofList], by simp [PosSeq.isNonIncreasing_ofList],
    majorizes_22_21, by rw [ne_eq, PosSeq.ext_iff]; decide,
    by norm_num, fun _ ↦ by positivity, hf₁_mono, by norm_num, ?_,
    by norm_num, fun _ ↦ by positivity, hf₂_anti, by norm_num, ?_,
    by norm_num, hg₁_mono, by norm_num, ?_,
    by norm_num, hg₂_anti, by norm_num, ?_⟩ <;>
  · simp only [PosSeq.evalProd_cons, PosSeq.evalProd_nil, PosSeq.evalSum_cons,
      PosSeq.evalSum_nil, PNat.val_ofNat]
    norm_num

private theorem majorizes_32_23 :
    Majorizes (PosSeq.ofList [3, 2]) (PosSeq.ofList [2, 3]) :=
  majorizes_of_fin (by decide) (by decide) (by decide)

/-- **Counterexample 6(b) (Section 3, Theorems 3.2 & 3.4 with entries `≥ 2`, lines 230–312)**:
Without non-increasing order, `(3, 2) ≻ (2, 3)` has all entries `≥ 2`, equal length, equal sum,
and `(3, 2) ≠ (2, 3)`, yet gives equal products for all three equations of Theorem 3.2 and equal
sums for both equations of Theorem 3.4. -/
theorem counterexample_thm3_2_thm3_4_two_le_nonincreasing :
    (let a := PosSeq.ofList [3, 2]
    let b := PosSeq.ofList [2, 3]
    Majorizes a b ∧ a.length = b.length ∧ a.sum = b.sum ∧ a ≠ b ∧
      (∀ x ∈ a.toList, 2 ≤ (x : ℕ)) ∧ (∀ y ∈ b.toList, 2 ≤ (y : ℕ)) ∧
      a.evalProd factorialDivSelfPow = b.evalProd factorialDivSelfPow ∧
      a.evalProd selfDivFactorialRoot = b.evalProd selfDivFactorialRoot ∧
      a.evalProd (fun x : ℕ ↦ (x : ℝ) / ((x - 1)! : ℝ) ^ (1 / ((x : ℝ) - 1))) =
        b.evalProd (fun x : ℕ ↦ (x : ℝ) / ((x - 1)! : ℝ) ^ (1 / ((x : ℝ) - 1))) ∧
      a.evalProd (fun x : ℕ ↦ (x : ℝ) ^ (x + 1) / ((x - 1)! : ℝ) ^ (1 / ((x : ℝ) - 1))) =
        b.evalProd (fun x : ℕ ↦ (x : ℝ) ^ (x + 1) / ((x - 1)! : ℝ) ^ (1 / ((x : ℝ) - 1))) ∧
      a.evalSum (fun n ↦ ((n + 1)! : ℝ) ^ (1 / ((n : ℝ) + 2))) =
        b.evalSum (fun n ↦ ((n + 1)! : ℝ) ^ (1 / ((n : ℝ) + 2))) ∧
      a.evalSum (fun n ↦ ((n + 2)! : ℝ) ^ (1 / ((n : ℝ) + 2))) =
        b.evalSum (fun n ↦ ((n + 2)! : ℝ) ^ (1 / ((n : ℝ) + 2)))) := by
  dsimp only
  refine ⟨majorizes_32_23, by simp [PosSeq.length_ofList],
    by rw [PosSeq.sum_ofList, PosSeq.sum_ofList]; decide,
    by rw [ne_eq, PosSeq.ext_iff]; decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [PosSeq.evalProd_cons, PosSeq.evalProd_nil, PosSeq.evalSum_cons,
      PosSeq.evalSum_nil, PNat.val_ofNat]
    ring

end Papers.arxiv_2105_10710
