module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
José Eduardo Carvajal-Rubio, Juan Diego Sánchez-Torres, Michael Defoort,
Mohamed Djemai, Alexander G. Loukianov,
"On the Efficient Implementation of an Implicit Discrete-Time Differentiator",
arXiv:2105.00126 (v1), https://arxiv.org/abs/2105.00126.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2105_00126.OperationCounts

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Total Time Complexity and Section IV–V Comparative Bounds for HIDD Methods

Total per-step arithmetic time complexities, loop-linked decompositions, Section IV crossover and
ordering inequalities, benchmark evaluations at `n ∈ {2, 3, 4, 5, 7, 10, 30}`, the Shaw–Traub
constant-term statement discrepancy, Section V growth bounds, and robustness under actual direct
state multiplication counts for `arXiv:2105.00126v1`
(`conference_041818.tex`).

## Main declarations

- **Total complexities**: `bCoeffEvalLoop`, `bCoeffEvalCost`, `directTotalTimeComplexity`,
  `directTotalTimeComplexityActual`, `halfHornerTotalTimeComplexity`,
  `fullHornerTotalTimeComplexity`, `shawTraubComponentSum`, `shawTraubTotalTimeComplexity`.
- **Statement Discrepancy (Shaw–Traub total complexity at `conference_041818.tex:458–462`)**:
  `shawTraubComponentSum_eq`, `shawTraubTotalTimeComplexity_eq_componentSum_add_one`,
  `shawTraubTotalTimeComplexity_ne_componentSum`.
- **Section IV comparisons (`+74` and `+73`) & `directTotalTimeComplexityActual` robustness**:
  `halfHorner_lt_direct_of_two_le`, `shawTraub_lt_direct_of_four_lt`,
  `fullHorner_lt_direct_of_four_lt`, `strict_order_of_five_le`, `strict_order_two`,
  `strict_order_three`, `strict_order_four`,
  `two_hundred_forty_le_direct_sub_halfHorner_of_seven_le`,
  `two_mul_halfHorner_lt_direct_of_ten_le`, `table1_order_three`, `table2_order_seven`,
  `table3_order_ten`, `figure1_order_thirty`, and parallel `*_componentSum*` and
  `*directActual*` theorems.
- **Section V cubic-vs-quadratic growth bounds**: `directTotalTimeComplexity_cubic_bounds`,
  `horner_and_shawTraub_quadratic_bounds`, `quadratic_methods_lt_eps_mul_direct_eventually`.

## Source correspondence

- `conference_041818.tex` (`arXiv:2105.00126v1`):
  - Section III.A–III.C (`conference_041818.tex:265–465`): `bCoeffEvalCost`,
    `directTotalTimeComplexity`, `halfHornerTotalTimeComplexity`,
    `fullHornerTotalTimeComplexity`, `shawTraubComponentSum`, `shawTraubTotalTimeComplexity`.
  - Section IV (`conference_041818.tex:466–542`, Figure 1, Tables I–III):
    strict orderings and threshold bounds at `n ∈ {2, 3, 4, 5, 7, 10, 30}`.
  - Section V (`conference_041818.tex:544–547`): cubic-vs-quadratic growth bounds.

## Formalization Notes

- **Statement Discrepancy — Shaw–Traub constant term (`conference_041818.tex:458–462`)**:
  The component sum
  `shawTraubComponentSum n = hornerStateTimeComplexity n + shawTraubPolyTimeComplexity n +
  bCoeffEvalCost n` equals $2n^2 + 36n + 73$, whereas the paper's Shaw–Traub total complexity
  formula writes `shawTraubTotalTimeComplexity n = 2n^2 + 36n + 74`
  (`shawTraubTotalTimeComplexity_ne_componentSum`).
  All Section IV orderings for `3 ≤ n` (in particular Tables I–III and Figure 1) hold identically
  under both `+73` and `+74`; at `n = 2`, Full-Horner (`150`) remains below both (`153` and
  `154`). All Section IV inequalities also remain intact under `directTotalTimeComplexityActual`.
  See `README.md` for all formalization notes.
-/

public section

namespace Papers.arxiv_2105_00126

/-! ### Private arithmetic helpers -/

private lemma shifted_cubic_div_six_pos {n k : ℕ} (hk : k ≤ n) {b c d : ℚ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 < d) :
    0 < (((n : ℚ) - (k : ℚ)) * ((n : ℚ) ^ 2 + b * (n : ℚ) + c) + d) / 6 := by
  have hnk : (k : ℚ) ≤ (n : ℚ) := by exact_mod_cast hk
  have h0 : 0 ≤ (n : ℚ) - (k : ℚ) := sub_nonneg.mpr hnk
  have h1 : 0 ≤ (n : ℚ) ^ 2 + b * (n : ℚ) + c := by positivity
  positivity

private lemma shifted_cubic_div_six_nonneg {n k : ℕ} (hk : k ≤ n) {b c : ℚ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ ((n : ℚ) - (k : ℚ)) * ((n : ℚ) ^ 2 + b * (n : ℚ) + c) / 6 := by
  have hnk : (k : ℚ) ≤ (n : ℚ) := by exact_mod_cast hk
  have h0 : 0 ≤ (n : ℚ) - (k : ℚ) := sub_nonneg.mpr hnk
  have h1 : 0 ≤ (n : ℚ) ^ 2 + b * (n : ℚ) + c := by positivity
  positivity

/-! ### Section III: Total Time Complexities & Statement Discrepancy -/

/-- Loop counter for evaluating $b_k$ via `n` multiplications, `n` subtractions, and `1`
assignment. -/
def bCoeffEvalLoop (n : ℕ) : ℕ := n + n + 1
/-- Definitional formula for `bCoeffEvalLoop`. -/
theorem bCoeffEvalLoop_def (n : ℕ) : bCoeffEvalLoop n = n + n + 1 := by rfl

/-- Operation cost $2n + 1$ for evaluating $b_k$. -/
def bCoeffEvalCost (n : ℕ) : ℚ := 2 * (n : ℚ) + 1
/-- Definitional formula for `bCoeffEvalCost`. -/
theorem bCoeffEvalCost_def (n : ℕ) : bCoeffEvalCost n = 2 * (n : ℚ) + 1 := by rfl

/-- Exact identity `(bCoeffEvalLoop n : ℚ) = bCoeffEvalCost n`. -/
theorem bCoeffEvalLoop_cast_eq (n : ℕ) : (bCoeffEvalLoop n : ℚ) = bCoeffEvalCost n := by
  rw [bCoeffEvalLoop_def, bCoeffEvalCost_def]; push_cast; ring

/-- Benchmark values of `bCoeffEvalCost` at `n ∈ {0, 3, 7, 10, 30}`. -/
theorem bCoeffEvalCost_benchmarks :
    bCoeffEvalCost 0 = 1 ∧ bCoeffEvalCost 3 = 7 ∧ bCoeffEvalCost 7 = 15 ∧
      bCoeffEvalCost 10 = 21 ∧ bCoeffEvalCost 30 = 61 := by
  norm_num [bCoeffEvalCost_def]

/-- Total cubic time complexity
$T(n) = \frac{n^3}{6} + \frac{13}{2} n^2 + \frac{110}{6} n + 48$ of the direct evaluation
methodology. -/
def directTotalTimeComplexity (n : ℕ) : ℚ :=
  (n : ℚ) ^ 3 / 6 + 13 * (n : ℚ) ^ 2 / 2 + 110 * (n : ℚ) / 6 + 48
/-- Definitional formula for `directTotalTimeComplexity`. -/
theorem directTotalTimeComplexity_def (n : ℕ) :
    directTotalTimeComplexity n =
      (n : ℚ) ^ 3 / 6 + 13 * (n : ℚ) ^ 2 / 2 + 110 * (n : ℚ) / 6 + 48 := by rfl

/-- Decomposition of `directTotalTimeComplexity` into state, polynomial, and $b_k$ costs. -/
theorem directTotalTimeComplexity_eq_sum (n : ℕ) :
    directTotalTimeComplexity n =
      directStateTimeComplexity n + directPolyTimeComplexity n + bCoeffEvalCost n := by
  rw [directTotalTimeComplexity_def, directStateTimeComplexity_def, directPolyTimeComplexity_def,
    bCoeffEvalCost_def]; ring

/-- `directTotalTimeComplexity n` is an exact natural number for every `n : ℕ`. -/
theorem exists_nat_eq_directTotalTimeComplexity (n : ℕ) :
    ∃ k : ℕ, (k : ℚ) = directTotalTimeComplexity n := by
  rcases exists_nat_eq_directStateTimeComplexity n with ⟨k₁, hk₁⟩
  rcases exists_nat_eq_directPolyTimeComplexity n with ⟨k₂, hk₂⟩
  refine ⟨k₁ + k₂ + bCoeffEvalLoop n, ?_⟩
  push_cast
  rw [directTotalTimeComplexity_eq_sum, ← hk₁, ← hk₂, bCoeffEvalLoop_cast_eq]

/-- Value of `directTotalTimeComplexity` at `n = 2`. -/
@[simp, grind =] theorem directTotalTimeComplexity_two : directTotalTimeComplexity 2 = 112 := by
  norm_num [directTotalTimeComplexity_def]
/-- Value of `directTotalTimeComplexity` at `n = 3`. -/
@[simp, grind =] theorem directTotalTimeComplexity_three : directTotalTimeComplexity 3 = 166 := by
  norm_num [directTotalTimeComplexity_def]
/-- Value of `directTotalTimeComplexity` at `n = 4`. -/
@[simp, grind =] theorem directTotalTimeComplexity_four : directTotalTimeComplexity 4 = 236 := by
  norm_num [directTotalTimeComplexity_def]
/-- Value of `directTotalTimeComplexity` at `n = 5`. -/
@[simp, grind =] theorem directTotalTimeComplexity_five : directTotalTimeComplexity 5 = 323 := by
  norm_num [directTotalTimeComplexity_def]
/-- Value of `directTotalTimeComplexity` at `n = 7`. -/
@[simp, grind =] theorem directTotalTimeComplexity_seven : directTotalTimeComplexity 7 = 552 := by
  norm_num [directTotalTimeComplexity_def]
/-- Value of `directTotalTimeComplexity` at `n = 10`. -/
@[simp, grind =] theorem directTotalTimeComplexity_ten : directTotalTimeComplexity 10 = 1048 := by
  norm_num [directTotalTimeComplexity_def]
/-- Value of `directTotalTimeComplexity` at `n = 30`. -/
@[simp, grind =]
theorem directTotalTimeComplexity_thirty : directTotalTimeComplexity 30 = 10948 := by
  norm_num [directTotalTimeComplexity_def]

/-- Actual direct total time complexity using `directStateTimeComplexityActual` in place of the
paper's `directStateTimeComplexity`. -/
def directTotalTimeComplexityActual (n : ℕ) : ℚ :=
  (directStateTimeComplexityActual n : ℚ) + directPolyTimeComplexity n + bCoeffEvalCost n
/-- Definitional formula for `directTotalTimeComplexityActual`. -/
theorem directTotalTimeComplexityActual_def (n : ℕ) :
    directTotalTimeComplexityActual n =
      (directStateTimeComplexityActual n : ℚ) + directPolyTimeComplexity n +
        bCoeffEvalCost n := by rfl

/-- Exact offset `directTotalTimeComplexityActual n = directTotalTimeComplexity n + (n + 1)`. -/
theorem directTotalTimeComplexityActual_eq (n : ℕ) :
    directTotalTimeComplexityActual n = directTotalTimeComplexity n + ((n : ℚ) + 1) := by
  rw [directTotalTimeComplexityActual_def, directStateTimeComplexityActual_cast_eq,
    directTotalTimeComplexity_eq_sum]; ring

/-- For `1 ≤ n`, `directTotalTimeComplexityActual n` matches the combined loop counters. -/
theorem directTotalTimeComplexityActual_eq_loop {n : ℕ} (hn : 1 ≤ n) :
    directTotalTimeComplexityActual n =
      ((directStateTimeComplexityActual n + directPolyOpLoop n +
        bCoeffEvalLoop n : ℕ) : ℚ) := by
  rw [directTotalTimeComplexityActual_def, ← directPolyOpLoop_cast_eq hn,
    ← bCoeffEvalLoop_cast_eq]
  push_cast; ring

/-- `directTotalTimeComplexityActual n` is an exact natural number for every `n : ℕ`. -/
theorem exists_nat_eq_directTotalTimeComplexityActual (n : ℕ) :
    ∃ k : ℕ, (k : ℚ) = directTotalTimeComplexityActual n := by
  rcases exists_nat_eq_directTotalTimeComplexity n with ⟨k, hk⟩
  refine ⟨k + (n + 1), ?_⟩
  rw [directTotalTimeComplexityActual_eq, ← hk]; push_cast; ring

/-- Total quadratic time complexity $T(n) = 2 n^2 + 24 n + 46$ of Half-Horner. -/
def halfHornerTotalTimeComplexity (n : ℕ) : ℚ := 2 * (n : ℚ) ^ 2 + 24 * (n : ℚ) + 46
/-- Definitional formula for `halfHornerTotalTimeComplexity`. -/
theorem halfHornerTotalTimeComplexity_def (n : ℕ) :
    halfHornerTotalTimeComplexity n = 2 * (n : ℚ) ^ 2 + 24 * (n : ℚ) + 46 := by rfl

/-- Decomposition of `halfHornerTotalTimeComplexity` into Horner state, Half-Horner polynomial,
and $b_k$ costs. -/
theorem halfHornerTotalTimeComplexity_eq_sum (n : ℕ) :
    halfHornerTotalTimeComplexity n =
      hornerStateTimeComplexity n + halfHornerPolyTimeComplexity n + bCoeffEvalCost n := by
  rw [halfHornerTotalTimeComplexity_def, hornerStateTimeComplexity_def,
    halfHornerPolyTimeComplexity_def, bCoeffEvalCost_def]; ring

/-- For `1 ≤ n`, `halfHornerTotalTimeComplexity n` matches the combined loop counters. -/
theorem halfHornerTotalTimeComplexity_eq_loop {n : ℕ} (hn : 1 ≤ n) :
    halfHornerTotalTimeComplexity n =
      ((hornerStateOpLoop n + halfHornerPolyOpLoop n + bCoeffEvalLoop n : ℕ) : ℚ) := by
  rw [halfHornerTotalTimeComplexity_eq_sum, ← hornerStateOpLoop_cast_eq,
    ← halfHornerPolyOpLoop_cast_eq hn, ← bCoeffEvalLoop_cast_eq]
  push_cast; ring

/-- `halfHornerTotalTimeComplexity n` is an exact natural number for every `n : ℕ`. -/
theorem exists_nat_eq_halfHornerTotalTimeComplexity (n : ℕ) :
    ∃ k : ℕ, (k : ℚ) = halfHornerTotalTimeComplexity n := by
  refine ⟨2 * n ^ 2 + 24 * n + 46, ?_⟩
  rw [halfHornerTotalTimeComplexity_def]; push_cast; ring

/-- Value of `halfHornerTotalTimeComplexity` at `n = 2`. -/
@[simp, grind =]
theorem halfHornerTotalTimeComplexity_two : halfHornerTotalTimeComplexity 2 = 102 := by
  norm_num [halfHornerTotalTimeComplexity_def]
/-- Value of `halfHornerTotalTimeComplexity` at `n = 3`. -/
@[simp, grind =]
theorem halfHornerTotalTimeComplexity_three : halfHornerTotalTimeComplexity 3 = 136 := by
  norm_num [halfHornerTotalTimeComplexity_def]
/-- Value of `halfHornerTotalTimeComplexity` at `n = 4`. -/
@[simp, grind =]
theorem halfHornerTotalTimeComplexity_four : halfHornerTotalTimeComplexity 4 = 174 := by
  norm_num [halfHornerTotalTimeComplexity_def]
/-- Value of `halfHornerTotalTimeComplexity` at `n = 5`. -/
@[simp, grind =]
theorem halfHornerTotalTimeComplexity_five : halfHornerTotalTimeComplexity 5 = 216 := by
  norm_num [halfHornerTotalTimeComplexity_def]
/-- Value of `halfHornerTotalTimeComplexity` at `n = 7`. -/
@[simp, grind =]
theorem halfHornerTotalTimeComplexity_seven : halfHornerTotalTimeComplexity 7 = 312 := by
  norm_num [halfHornerTotalTimeComplexity_def]
/-- Value of `halfHornerTotalTimeComplexity` at `n = 10`. -/
@[simp, grind =]
theorem halfHornerTotalTimeComplexity_ten : halfHornerTotalTimeComplexity 10 = 486 := by
  norm_num [halfHornerTotalTimeComplexity_def]
/-- Value of `halfHornerTotalTimeComplexity` at `n = 30`. -/
@[simp, grind =]
theorem halfHornerTotalTimeComplexity_thirty : halfHornerTotalTimeComplexity 30 = 2566 := by
  norm_num [halfHornerTotalTimeComplexity_def]

/-- Total quadratic time complexity $T(n) = 2 n^2 + 42 n + 58$ of Full-Horner. -/
def fullHornerTotalTimeComplexity (n : ℕ) : ℚ := 2 * (n : ℚ) ^ 2 + 42 * (n : ℚ) + 58
/-- Definitional formula for `fullHornerTotalTimeComplexity`. -/
theorem fullHornerTotalTimeComplexity_def (n : ℕ) :
    fullHornerTotalTimeComplexity n = 2 * (n : ℚ) ^ 2 + 42 * (n : ℚ) + 58 := by rfl

/-- Decomposition of `fullHornerTotalTimeComplexity` into Horner state, Full-Horner polynomial,
and $b_k$ costs. -/
theorem fullHornerTotalTimeComplexity_eq_sum (n : ℕ) :
    fullHornerTotalTimeComplexity n =
      hornerStateTimeComplexity n + fullHornerPolyTimeComplexity n + bCoeffEvalCost n := by
  rw [fullHornerTotalTimeComplexity_def, hornerStateTimeComplexity_def,
    fullHornerPolyTimeComplexity_def, bCoeffEvalCost_def]; ring

/-- For `2 ≤ n`, `fullHornerTotalTimeComplexity n` matches the combined loop counters. -/
theorem fullHornerTotalTimeComplexity_eq_loop {n : ℕ} (hn : 2 ≤ n) :
    fullHornerTotalTimeComplexity n =
      ((hornerStateOpLoop n + fullHornerPolyOpLoop n + bCoeffEvalLoop n : ℕ) : ℚ) := by
  rw [fullHornerTotalTimeComplexity_eq_sum, ← hornerStateOpLoop_cast_eq,
    ← fullHornerPolyOpLoop_cast_eq hn, ← bCoeffEvalLoop_cast_eq]
  push_cast; ring

/-- `fullHornerTotalTimeComplexity n` is an exact natural number for every `n : ℕ`. -/
theorem exists_nat_eq_fullHornerTotalTimeComplexity (n : ℕ) :
    ∃ k : ℕ, (k : ℚ) = fullHornerTotalTimeComplexity n := by
  refine ⟨2 * n ^ 2 + 42 * n + 58, ?_⟩
  rw [fullHornerTotalTimeComplexity_def]; push_cast; ring

/-- Value of `fullHornerTotalTimeComplexity` at `n = 2`. -/
@[simp, grind =]
theorem fullHornerTotalTimeComplexity_two : fullHornerTotalTimeComplexity 2 = 150 := by
  norm_num [fullHornerTotalTimeComplexity_def]
/-- Value of `fullHornerTotalTimeComplexity` at `n = 3`. -/
@[simp, grind =]
theorem fullHornerTotalTimeComplexity_three : fullHornerTotalTimeComplexity 3 = 202 := by
  norm_num [fullHornerTotalTimeComplexity_def]
/-- Value of `fullHornerTotalTimeComplexity` at `n = 4`. -/
@[simp, grind =]
theorem fullHornerTotalTimeComplexity_four : fullHornerTotalTimeComplexity 4 = 258 := by
  norm_num [fullHornerTotalTimeComplexity_def]
/-- Value of `fullHornerTotalTimeComplexity` at `n = 5`. -/
@[simp, grind =]
theorem fullHornerTotalTimeComplexity_five : fullHornerTotalTimeComplexity 5 = 318 := by
  norm_num [fullHornerTotalTimeComplexity_def]
/-- Value of `fullHornerTotalTimeComplexity` at `n = 7`. -/
@[simp, grind =]
theorem fullHornerTotalTimeComplexity_seven : fullHornerTotalTimeComplexity 7 = 450 := by
  norm_num [fullHornerTotalTimeComplexity_def]
/-- Value of `fullHornerTotalTimeComplexity` at `n = 10`. -/
@[simp, grind =]
theorem fullHornerTotalTimeComplexity_ten : fullHornerTotalTimeComplexity 10 = 678 := by
  norm_num [fullHornerTotalTimeComplexity_def]
/-- Value of `fullHornerTotalTimeComplexity` at `n = 30`. -/
@[simp, grind =]
theorem fullHornerTotalTimeComplexity_thirty : fullHornerTotalTimeComplexity 30 = 3118 := by
  norm_num [fullHornerTotalTimeComplexity_def]

/-- True component sum $2 n^2 + 36 n + 73$ for the modified Shaw–Traub methodology (Horner
state evaluation plus $T_6(n)$ plus $b_k$ evaluation cost). -/
def shawTraubComponentSum (n : ℕ) : ℚ :=
  hornerStateTimeComplexity n + shawTraubPolyTimeComplexity n + bCoeffEvalCost n
/-- Definitional formula for `shawTraubComponentSum`. -/
theorem shawTraubComponentSum_def (n : ℕ) :
    shawTraubComponentSum n =
      hornerStateTimeComplexity n + shawTraubPolyTimeComplexity n + bCoeffEvalCost n := by rfl

/-- Closed-form polynomial $2 n^2 + 36 n + 73$ for `shawTraubComponentSum`. -/
theorem shawTraubComponentSum_eq (n : ℕ) :
    shawTraubComponentSum n = 2 * (n : ℚ) ^ 2 + 36 * (n : ℚ) + 73 := by
  rw [shawTraubComponentSum_def, hornerStateTimeComplexity_def, shawTraubPolyTimeComplexity_def,
    bCoeffEvalCost_def]; ring

/-- For `1 ≤ n`, `shawTraubComponentSum n` matches the combined loop counters. -/
theorem shawTraubComponentSum_eq_loop {n : ℕ} (hn : 1 ≤ n) :
    shawTraubComponentSum n =
      ((hornerStateOpLoop n + shawTraubPolyOpLoop n + bCoeffEvalLoop n : ℕ) : ℚ) := by
  rw [shawTraubComponentSum_def, ← hornerStateOpLoop_cast_eq,
    ← shawTraubPolyOpLoop_cast_eq hn, ← bCoeffEvalLoop_cast_eq]
  push_cast; ring

/-- `shawTraubComponentSum n` is an exact natural number for every `n : ℕ`. -/
theorem exists_nat_eq_shawTraubComponentSum (n : ℕ) :
    ∃ k : ℕ, (k : ℚ) = shawTraubComponentSum n := by
  refine ⟨2 * n ^ 2 + 36 * n + 73, ?_⟩
  rw [shawTraubComponentSum_eq]; push_cast; ring

/-- Value of `shawTraubComponentSum` at `n = 2`. -/
@[simp, grind =] theorem shawTraubComponentSum_two : shawTraubComponentSum 2 = 153 := by
  norm_num [shawTraubComponentSum_eq]
/-- Value of `shawTraubComponentSum` at `n = 3`. -/
@[simp, grind =] theorem shawTraubComponentSum_three : shawTraubComponentSum 3 = 199 := by
  norm_num [shawTraubComponentSum_eq]
/-- Value of `shawTraubComponentSum` at `n = 4`. -/
@[simp, grind =] theorem shawTraubComponentSum_four : shawTraubComponentSum 4 = 249 := by
  norm_num [shawTraubComponentSum_eq]
/-- Value of `shawTraubComponentSum` at `n = 5`. -/
@[simp, grind =] theorem shawTraubComponentSum_five : shawTraubComponentSum 5 = 303 := by
  norm_num [shawTraubComponentSum_eq]
/-- Value of `shawTraubComponentSum` at `n = 7`. -/
@[simp, grind =] theorem shawTraubComponentSum_seven : shawTraubComponentSum 7 = 423 := by
  norm_num [shawTraubComponentSum_eq]
/-- Value of `shawTraubComponentSum` at `n = 10`. -/
@[simp, grind =] theorem shawTraubComponentSum_ten : shawTraubComponentSum 10 = 633 := by
  norm_num [shawTraubComponentSum_eq]
/-- Value of `shawTraubComponentSum` at `n = 30`. -/
@[simp, grind =] theorem shawTraubComponentSum_thirty : shawTraubComponentSum 30 = 2953 := by
  norm_num [shawTraubComponentSum_eq]

/-- Paper's stated Shaw–Traub total complexity $2 n^2 + 36 n + 74$
(`conference_041818.tex:458–462`). -/
def shawTraubTotalTimeComplexity (n : ℕ) : ℚ := 2 * (n : ℚ) ^ 2 + 36 * (n : ℚ) + 74
/-- Definitional formula for `shawTraubTotalTimeComplexity`. -/
theorem shawTraubTotalTimeComplexity_def (n : ℕ) :
    shawTraubTotalTimeComplexity n = 2 * (n : ℚ) ^ 2 + 36 * (n : ℚ) + 74 := by rfl

/-- Statement discrepancy: the paper's Shaw–Traub formula (`conference_041818.tex:458–462`)
equals `shawTraubComponentSum n + 1`. -/
theorem shawTraubTotalTimeComplexity_eq_componentSum_add_one (n : ℕ) :
    shawTraubTotalTimeComplexity n = shawTraubComponentSum n + 1 := by
  rw [shawTraubTotalTimeComplexity_def, shawTraubComponentSum_eq]; ring

/-- Decomposition of `shawTraubTotalTimeComplexity` as component sum plus `1`. -/
theorem shawTraubTotalTimeComplexity_eq_sum_add_one (n : ℕ) :
    shawTraubTotalTimeComplexity n =
      hornerStateTimeComplexity n + shawTraubPolyTimeComplexity n + bCoeffEvalCost n + 1 := by
  rw [shawTraubTotalTimeComplexity_eq_componentSum_add_one, shawTraubComponentSum_def]

/-- Statement discrepancy (`conference_041818.tex:458–462`): the formula $2n^2 + 36n + 74$
disagrees with the component sum $2n^2 + 36n + 73$ for every `n : ℕ`. -/
theorem shawTraubTotalTimeComplexity_ne_componentSum (n : ℕ) :
    shawTraubTotalTimeComplexity n ≠ shawTraubComponentSum n := by
  rw [shawTraubTotalTimeComplexity_eq_componentSum_add_one]; linarith

/-- `shawTraubTotalTimeComplexity n` is an exact natural number for every `n : ℕ`. -/
theorem exists_nat_eq_shawTraubTotalTimeComplexity (n : ℕ) :
    ∃ k : ℕ, (k : ℚ) = shawTraubTotalTimeComplexity n := by
  refine ⟨2 * n ^ 2 + 36 * n + 74, ?_⟩
  rw [shawTraubTotalTimeComplexity_def]; push_cast; ring

/-- Value of `shawTraubTotalTimeComplexity` at `n = 2`. -/
@[simp, grind =]
theorem shawTraubTotalTimeComplexity_two : shawTraubTotalTimeComplexity 2 = 154 := by
  norm_num [shawTraubTotalTimeComplexity_def]
/-- Value of `shawTraubTotalTimeComplexity` at `n = 3`. -/
@[simp, grind =]
theorem shawTraubTotalTimeComplexity_three : shawTraubTotalTimeComplexity 3 = 200 := by
  norm_num [shawTraubTotalTimeComplexity_def]
/-- Value of `shawTraubTotalTimeComplexity` at `n = 4`. -/
@[simp, grind =]
theorem shawTraubTotalTimeComplexity_four : shawTraubTotalTimeComplexity 4 = 250 := by
  norm_num [shawTraubTotalTimeComplexity_def]
/-- Value of `shawTraubTotalTimeComplexity` at `n = 5`. -/
@[simp, grind =]
theorem shawTraubTotalTimeComplexity_five : shawTraubTotalTimeComplexity 5 = 304 := by
  norm_num [shawTraubTotalTimeComplexity_def]
/-- Value of `shawTraubTotalTimeComplexity` at `n = 7`. -/
@[simp, grind =]
theorem shawTraubTotalTimeComplexity_seven : shawTraubTotalTimeComplexity 7 = 424 := by
  norm_num [shawTraubTotalTimeComplexity_def]
/-- Value of `shawTraubTotalTimeComplexity` at `n = 10`. -/
@[simp, grind =]
theorem shawTraubTotalTimeComplexity_ten : shawTraubTotalTimeComplexity 10 = 634 := by
  norm_num [shawTraubTotalTimeComplexity_def]
/-- Value of `shawTraubTotalTimeComplexity` at `n = 30`. -/
@[simp, grind =]
theorem shawTraubTotalTimeComplexity_thirty : shawTraubTotalTimeComplexity 30 = 2954 := by
  norm_num [shawTraubTotalTimeComplexity_def]

/-! ### Section IV: Comparative Bounds for Paper Formula (`+74`) -/

section ComparativePaper

/-- For every `2 ≤ n`, Half-Horner requires strictly fewer operations than Direct evaluation. -/
theorem halfHorner_lt_direct_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    halfHornerTotalTimeComplexity n < directTotalTimeComplexity n := by
  have hsub : directTotalTimeComplexity n - halfHornerTotalTimeComplexity n =
      (((n : ℚ) - (2 : ℕ)) * ((n : ℚ) ^ 2 + 29 * (n : ℚ) + 24) + 60) / 6 := by
    rw [directTotalTimeComplexity_def, halfHornerTotalTimeComplexity_def]; norm_num; ring
  rw [← sub_pos, hsub]
  exact shifted_cubic_div_six_pos hn (by norm_num) (by norm_num) (by norm_num)

/-- For every `1 ≤ n`, Half-Horner requires strictly fewer operations than Full-Horner. -/
theorem halfHorner_lt_fullHorner_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    halfHornerTotalTimeComplexity n < fullHornerTotalTimeComplexity n := by
  have hn1 : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  rw [halfHornerTotalTimeComplexity_def, fullHornerTotalTimeComplexity_def]; linarith

/-- For every `2 ≤ n`, Half-Horner requires strictly fewer operations than Full-Horner. -/
theorem halfHorner_lt_fullHorner_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    halfHornerTotalTimeComplexity n < fullHornerTotalTimeComplexity n :=
  halfHorner_lt_fullHorner_of_one_le (Nat.le_trans (by decide) hn)

/-- For every `2 ≤ n`, Half-Horner requires strictly fewer operations than Shaw–Traub. -/
theorem halfHorner_lt_shawTraub_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    halfHornerTotalTimeComplexity n < shawTraubTotalTimeComplexity n := by
  have hn2 : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  rw [halfHornerTotalTimeComplexity_def, shawTraubTotalTimeComplexity_def]; linarith

/-- For every `3 ≤ n`, Shaw–Traub requires strictly fewer operations than Full-Horner. -/
theorem shawTraub_lt_fullHorner_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    shawTraubTotalTimeComplexity n < fullHornerTotalTimeComplexity n := by
  have hn3 : (3 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  rw [shawTraubTotalTimeComplexity_def, fullHornerTotalTimeComplexity_def]; linarith

/-- At `n = 2`, Full-Horner requires strictly fewer operations than Shaw–Traub (`150 < 154`). -/
theorem fullHorner_lt_shawTraub_two :
    fullHornerTotalTimeComplexity 2 < shawTraubTotalTimeComplexity 2 := by norm_num

/-- For `2 ≤ n ≤ 4`, Direct evaluation requires strictly fewer operations than Shaw–Traub. -/
theorem direct_lt_shawTraub_of_le_four {n : ℕ} (hn2 : 2 ≤ n) (hn4 : n ≤ 4) :
    directTotalTimeComplexity n < shawTraubTotalTimeComplexity n := by
  interval_cases n <;> norm_num

/-- For `2 ≤ n ≤ 4`, Direct evaluation requires strictly fewer operations than Full-Horner. -/
theorem direct_lt_fullHorner_of_le_four {n : ℕ} (hn2 : 2 ≤ n) (hn4 : n ≤ 4) :
    directTotalTimeComplexity n < fullHornerTotalTimeComplexity n := by
  interval_cases n <;> norm_num

/-- For every `4 < n`, Shaw–Traub requires strictly fewer operations than Direct evaluation. -/
theorem shawTraub_lt_direct_of_four_lt {n : ℕ} (hn : 4 < n) :
    shawTraubTotalTimeComplexity n < directTotalTimeComplexity n := by
  have hsub : directTotalTimeComplexity n - shawTraubTotalTimeComplexity n =
      (((n : ℚ) - (5 : ℕ)) * ((n : ℚ) ^ 2 + 32 * (n : ℚ) + 54) + 114) / 6 := by
    rw [directTotalTimeComplexity_def, shawTraubTotalTimeComplexity_def]; norm_num; ring
  rw [← sub_pos, hsub]
  exact shifted_cubic_div_six_pos hn (by norm_num) (by norm_num) (by norm_num)

/-- For every `4 < n`, Full-Horner requires strictly fewer operations than Direct evaluation. -/
theorem fullHorner_lt_direct_of_four_lt {n : ℕ} (hn : 4 < n) :
    fullHornerTotalTimeComplexity n < directTotalTimeComplexity n := by
  have hsub : directTotalTimeComplexity n - fullHornerTotalTimeComplexity n =
      (((n : ℚ) - (5 : ℕ)) * ((n : ℚ) ^ 2 + 32 * (n : ℚ) + 18) + 30) / 6 := by
    rw [directTotalTimeComplexity_def, fullHornerTotalTimeComplexity_def]; norm_num; ring
  rw [← sub_pos, hsub]
  exact shifted_cubic_div_six_pos hn (by norm_num) (by norm_num) (by norm_num)

/-- Complete strict ordering for `5 ≤ n`:
Half-Horner < Shaw–Traub < Full-Horner < Direct. -/
theorem strict_order_of_five_le {n : ℕ} (hn : 5 ≤ n) :
    halfHornerTotalTimeComplexity n < shawTraubTotalTimeComplexity n ∧
      shawTraubTotalTimeComplexity n < fullHornerTotalTimeComplexity n ∧
      fullHornerTotalTimeComplexity n < directTotalTimeComplexity n :=
  ⟨halfHorner_lt_shawTraub_of_two_le (by omega),
    shawTraub_lt_fullHorner_of_three_le (by omega),
    fullHorner_lt_direct_of_four_lt (by omega)⟩

/-- Strict ordering at `n = 2`: `102 < 112 < 150 < 154`. -/
theorem strict_order_two :
    halfHornerTotalTimeComplexity 2 < directTotalTimeComplexity 2 ∧
      directTotalTimeComplexity 2 < fullHornerTotalTimeComplexity 2 ∧
      fullHornerTotalTimeComplexity 2 < shawTraubTotalTimeComplexity 2 := by norm_num

/-- Strict ordering at `n = 3`: `136 < 166 < 200 < 202`. -/
theorem strict_order_three :
    halfHornerTotalTimeComplexity 3 < directTotalTimeComplexity 3 ∧
      directTotalTimeComplexity 3 < shawTraubTotalTimeComplexity 3 ∧
      shawTraubTotalTimeComplexity 3 < fullHornerTotalTimeComplexity 3 := by norm_num

/-- Strict ordering at `n = 4`: `174 < 236 < 250 < 258`. -/
theorem strict_order_four :
    halfHornerTotalTimeComplexity 4 < directTotalTimeComplexity 4 ∧
      directTotalTimeComplexity 4 < shawTraubTotalTimeComplexity 4 ∧
      shawTraubTotalTimeComplexity 4 < fullHornerTotalTimeComplexity 4 := by norm_num

/-- At `n = 7`, Direct exceeds Half-Horner by `240` (`552 - 312`). -/
theorem direct_sub_halfHorner_at_seven :
    directTotalTimeComplexity 7 - halfHornerTotalTimeComplexity 7 = 240 := by norm_num

/-- At `n = 7`, Direct exceeds Full-Horner by `102` (`552 - 450`). -/
theorem direct_sub_fullHorner_at_seven :
    directTotalTimeComplexity 7 - fullHornerTotalTimeComplexity 7 = 102 := by norm_num

/-- At `n = 7`, Direct exceeds Shaw–Traub by `128` (`552 - 424`). -/
theorem direct_sub_shawTraub_at_seven :
    directTotalTimeComplexity 7 - shawTraubTotalTimeComplexity 7 = 128 := by norm_num

/-- For every `7 ≤ n`, Direct requires at least `240` more operations than Half-Horner. -/
theorem two_hundred_forty_le_direct_sub_halfHorner_of_seven_le {n : ℕ} (hn : 7 ≤ n) :
    240 ≤ directTotalTimeComplexity n - halfHornerTotalTimeComplexity n := by
  rw [← sub_nonneg]
  have hsub : directTotalTimeComplexity n - halfHornerTotalTimeComplexity n - 240 =
      ((n : ℚ) - (7 : ℕ)) * ((n : ℚ) ^ 2 + 34 * (n : ℚ) + 204) / 6 := by
    rw [directTotalTimeComplexity_def, halfHornerTotalTimeComplexity_def]; norm_num; ring
  rw [hsub]; exact shifted_cubic_div_six_nonneg hn (by norm_num) (by norm_num)

/-- For every `7 ≤ n`, Direct requires at least `102` more operations than Full-Horner. -/
theorem one_hundred_two_le_direct_sub_fullHorner_of_seven_le {n : ℕ} (hn : 7 ≤ n) :
    102 ≤ directTotalTimeComplexity n - fullHornerTotalTimeComplexity n := by
  rw [← sub_nonneg]
  have hsub : directTotalTimeComplexity n - fullHornerTotalTimeComplexity n - 102 =
      ((n : ℚ) - (7 : ℕ)) * ((n : ℚ) ^ 2 + 34 * (n : ℚ) + 96) / 6 := by
    rw [directTotalTimeComplexity_def, fullHornerTotalTimeComplexity_def]; norm_num; ring
  rw [hsub]; exact shifted_cubic_div_six_nonneg hn (by norm_num) (by norm_num)

/-- For every `7 ≤ n`, Direct requires at least `128` more operations than Shaw–Traub. -/
theorem one_hundred_twenty_eight_le_direct_sub_shawTraub_of_seven_le {n : ℕ} (hn : 7 ≤ n) :
    128 ≤ directTotalTimeComplexity n - shawTraubTotalTimeComplexity n := by
  rw [← sub_nonneg]
  have hsub : directTotalTimeComplexity n - shawTraubTotalTimeComplexity n - 128 =
      ((n : ℚ) - (7 : ℕ)) * ((n : ℚ) ^ 2 + 34 * (n : ℚ) + 132) / 6 := by
    rw [directTotalTimeComplexity_def, shawTraubTotalTimeComplexity_def]; norm_num; ring
  rw [hsub]; exact shifted_cubic_div_six_nonneg hn (by norm_num) (by norm_num)

/-- For every `10 ≤ n`, Direct requires strictly more than twice as many ops as Half-Horner. -/
theorem two_mul_halfHorner_lt_direct_of_ten_le {n : ℕ} (hn : 10 ≤ n) :
    2 * halfHornerTotalTimeComplexity n < directTotalTimeComplexity n := by
  have hsub : directTotalTimeComplexity n - 2 * halfHornerTotalTimeComplexity n =
      (((n : ℚ) - (10 : ℕ)) * ((n : ℚ) ^ 2 + 25 * (n : ℚ) + 72) + 456) / 6 := by
    rw [directTotalTimeComplexity_def, halfHornerTotalTimeComplexity_def]; norm_num; ring
  rw [← sub_pos, hsub]
  exact shifted_cubic_div_six_pos hn (by norm_num) (by norm_num) (by norm_num)

/-- Summary comparison at `n = 3` (Table I): `136 < 166 < 200 < 202`. -/
theorem table1_order_three :
    halfHornerTotalTimeComplexity 3 = 136 ∧ directTotalTimeComplexity 3 = 166 ∧
      shawTraubTotalTimeComplexity 3 = 200 ∧ fullHornerTotalTimeComplexity 3 = 202 ∧
      halfHornerTotalTimeComplexity 3 < directTotalTimeComplexity 3 ∧
      directTotalTimeComplexity 3 < shawTraubTotalTimeComplexity 3 ∧
      shawTraubTotalTimeComplexity 3 < fullHornerTotalTimeComplexity 3 := by norm_num

/-- Summary comparison at `n = 7` (Table II): `312 < 424 < 450 < 552` and gap `240`. -/
theorem table2_order_seven :
    halfHornerTotalTimeComplexity 7 = 312 ∧ shawTraubTotalTimeComplexity 7 = 424 ∧
      fullHornerTotalTimeComplexity 7 = 450 ∧ directTotalTimeComplexity 7 = 552 ∧
      halfHornerTotalTimeComplexity 7 < shawTraubTotalTimeComplexity 7 ∧
      shawTraubTotalTimeComplexity 7 < fullHornerTotalTimeComplexity 7 ∧
      fullHornerTotalTimeComplexity 7 < directTotalTimeComplexity 7 ∧
      directTotalTimeComplexity 7 - halfHornerTotalTimeComplexity 7 = 240 := by norm_num

/-- Summary comparison at `n = 10` (Table III): `486 < 634 < 678 < 1048` and `2 * 486 < 1048`. -/
theorem table3_order_ten :
    halfHornerTotalTimeComplexity 10 = 486 ∧ shawTraubTotalTimeComplexity 10 = 634 ∧
      fullHornerTotalTimeComplexity 10 = 678 ∧ directTotalTimeComplexity 10 = 1048 ∧
      halfHornerTotalTimeComplexity 10 < shawTraubTotalTimeComplexity 10 ∧
      shawTraubTotalTimeComplexity 10 < fullHornerTotalTimeComplexity 10 ∧
      fullHornerTotalTimeComplexity 10 < directTotalTimeComplexity 10 ∧
      2 * halfHornerTotalTimeComplexity 10 < directTotalTimeComplexity 10 := by norm_num

/-- Summary comparison at `n = 30` (Figure 1): `2566 < 2954 < 3118 < 10948`. -/
theorem figure1_order_thirty :
    halfHornerTotalTimeComplexity 30 = 2566 ∧ shawTraubTotalTimeComplexity 30 = 2954 ∧
      fullHornerTotalTimeComplexity 30 = 3118 ∧ directTotalTimeComplexity 30 = 10948 ∧
      halfHornerTotalTimeComplexity 30 < shawTraubTotalTimeComplexity 30 ∧
      shawTraubTotalTimeComplexity 30 < fullHornerTotalTimeComplexity 30 ∧
      fullHornerTotalTimeComplexity 30 < directTotalTimeComplexity 30 := by norm_num

end ComparativePaper

/-! ### Section IV: Parallel Bounds for True Shaw–Traub Component Sum (`+73`) -/

section ComparativeComponentSum

/-- For `2 ≤ n`, Half-Horner is strictly smaller than `shawTraubComponentSum`. -/
theorem halfHorner_lt_shawTraubComponentSum_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    halfHornerTotalTimeComplexity n < shawTraubComponentSum n := by
  have hn2 : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  rw [halfHornerTotalTimeComplexity_def, shawTraubComponentSum_eq]; linarith

/-- For `3 ≤ n`, `shawTraubComponentSum` is strictly smaller than Full-Horner. -/
theorem shawTraubComponentSum_lt_fullHorner_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    shawTraubComponentSum n < fullHornerTotalTimeComplexity n := by
  have hn3 : (3 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  rw [shawTraubComponentSum_eq, fullHornerTotalTimeComplexity_def]; linarith

/-- At `n = 2`, Full-Horner (`150`) remains strictly below `shawTraubComponentSum 2` (`153`). -/
theorem fullHorner_lt_shawTraubComponentSum_two :
    fullHornerTotalTimeComplexity 2 < shawTraubComponentSum 2 := by norm_num

/-- For `2 ≤ n ≤ 4`, Direct is strictly smaller than `shawTraubComponentSum`. -/
theorem direct_lt_shawTraubComponentSum_of_le_four {n : ℕ} (hn2 : 2 ≤ n) (hn4 : n ≤ 4) :
    directTotalTimeComplexity n < shawTraubComponentSum n := by
  interval_cases n <;> norm_num

/-- For `4 < n`, `shawTraubComponentSum` is strictly smaller than Direct evaluation. -/
theorem shawTraubComponentSum_lt_direct_of_four_lt {n : ℕ} (hn : 4 < n) :
    shawTraubComponentSum n < directTotalTimeComplexity n := by
  have hsub : directTotalTimeComplexity n - shawTraubComponentSum n =
      (((n : ℚ) - (5 : ℕ)) * ((n : ℚ) ^ 2 + 32 * (n : ℚ) + 54) + 120) / 6 := by
    rw [directTotalTimeComplexity_def, shawTraubComponentSum_eq]; norm_num; ring
  rw [← sub_pos, hsub]
  exact shifted_cubic_div_six_pos hn (by norm_num) (by norm_num) (by norm_num)

/-- Complete strict ordering for `5 ≤ n` using `shawTraubComponentSum` (`+73`). -/
theorem strict_order_componentSum_of_five_le {n : ℕ} (hn : 5 ≤ n) :
    halfHornerTotalTimeComplexity n < shawTraubComponentSum n ∧
      shawTraubComponentSum n < fullHornerTotalTimeComplexity n ∧
      fullHornerTotalTimeComplexity n < directTotalTimeComplexity n :=
  ⟨halfHorner_lt_shawTraubComponentSum_of_two_le (by omega),
    shawTraubComponentSum_lt_fullHorner_of_three_le (by omega),
    fullHorner_lt_direct_of_four_lt (by omega)⟩

/-- Strict ordering at `n = 2` with `shawTraubComponentSum`: `102 < 112 < 150 < 153`. -/
theorem strict_order_componentSum_two :
    halfHornerTotalTimeComplexity 2 < directTotalTimeComplexity 2 ∧
      directTotalTimeComplexity 2 < fullHornerTotalTimeComplexity 2 ∧
      fullHornerTotalTimeComplexity 2 < shawTraubComponentSum 2 := by norm_num

/-- Strict ordering at `n = 3` with `shawTraubComponentSum`: `136 < 166 < 199 < 202`. -/
theorem strict_order_componentSum_three :
    halfHornerTotalTimeComplexity 3 < directTotalTimeComplexity 3 ∧
      directTotalTimeComplexity 3 < shawTraubComponentSum 3 ∧
      shawTraubComponentSum 3 < fullHornerTotalTimeComplexity 3 := by norm_num

/-- Strict ordering at `n = 4` with `shawTraubComponentSum`: `174 < 236 < 249 < 258`. -/
theorem strict_order_componentSum_four :
    halfHornerTotalTimeComplexity 4 < directTotalTimeComplexity 4 ∧
      directTotalTimeComplexity 4 < shawTraubComponentSum 4 ∧
      shawTraubComponentSum 4 < fullHornerTotalTimeComplexity 4 := by norm_num

/-- At `n = 7`, Direct exceeds `shawTraubComponentSum 7` by `129` (`552 - 423`). -/
theorem direct_sub_shawTraubComponentSum_at_seven :
    directTotalTimeComplexity 7 - shawTraubComponentSum 7 = 129 := by norm_num

/-- For `7 ≤ n`, Direct requires at least `129` more operations than `shawTraubComponentSum`. -/
theorem one_hundred_twenty_nine_le_direct_sub_shawTraubComponentSum_of_seven_le {n : ℕ}
    (hn : 7 ≤ n) :
    129 ≤ directTotalTimeComplexity n - shawTraubComponentSum n := by
  rw [← sub_nonneg]
  have hsub : directTotalTimeComplexity n - shawTraubComponentSum n - 129 =
      ((n : ℚ) - (7 : ℕ)) * ((n : ℚ) ^ 2 + 34 * (n : ℚ) + 132) / 6 := by
    rw [directTotalTimeComplexity_def, shawTraubComponentSum_eq]; norm_num; ring
  rw [hsub]; exact shifted_cubic_div_six_nonneg hn (by norm_num) (by norm_num)

/-- Summary at `n = 3` with `shawTraubComponentSum`: `136 < 166 < 199 < 202`. -/
theorem table1_order_three_componentSum :
    halfHornerTotalTimeComplexity 3 = 136 ∧ directTotalTimeComplexity 3 = 166 ∧
      shawTraubComponentSum 3 = 199 ∧ fullHornerTotalTimeComplexity 3 = 202 ∧
      halfHornerTotalTimeComplexity 3 < directTotalTimeComplexity 3 ∧
      directTotalTimeComplexity 3 < shawTraubComponentSum 3 ∧
      shawTraubComponentSum 3 < fullHornerTotalTimeComplexity 3 := by norm_num

/-- Summary at `n = 7` with `shawTraubComponentSum`: `312 < 423 < 450 < 552`. -/
theorem table2_order_seven_componentSum :
    halfHornerTotalTimeComplexity 7 = 312 ∧ shawTraubComponentSum 7 = 423 ∧
      fullHornerTotalTimeComplexity 7 = 450 ∧ directTotalTimeComplexity 7 = 552 ∧
      halfHornerTotalTimeComplexity 7 < shawTraubComponentSum 7 ∧
      shawTraubComponentSum 7 < fullHornerTotalTimeComplexity 7 ∧
      fullHornerTotalTimeComplexity 7 < directTotalTimeComplexity 7 ∧
      directTotalTimeComplexity 7 - halfHornerTotalTimeComplexity 7 = 240 := by norm_num

/-- Summary at `n = 10` with `shawTraubComponentSum`: `486 < 633 < 678 < 1048`. -/
theorem table3_order_ten_componentSum :
    halfHornerTotalTimeComplexity 10 = 486 ∧ shawTraubComponentSum 10 = 633 ∧
      fullHornerTotalTimeComplexity 10 = 678 ∧ directTotalTimeComplexity 10 = 1048 ∧
      halfHornerTotalTimeComplexity 10 < shawTraubComponentSum 10 ∧
      shawTraubComponentSum 10 < fullHornerTotalTimeComplexity 10 ∧
      fullHornerTotalTimeComplexity 10 < directTotalTimeComplexity 10 ∧
      2 * halfHornerTotalTimeComplexity 10 < directTotalTimeComplexity 10 := by norm_num

/-- Summary at `n = 30` with `shawTraubComponentSum`: `2566 < 2953 < 3118 < 10948`. -/
theorem figure1_order_thirty_componentSum :
    halfHornerTotalTimeComplexity 30 = 2566 ∧ shawTraubComponentSum 30 = 2953 ∧
      fullHornerTotalTimeComplexity 30 = 3118 ∧ directTotalTimeComplexity 30 = 10948 ∧
      halfHornerTotalTimeComplexity 30 < shawTraubComponentSum 30 ∧
      shawTraubComponentSum 30 < fullHornerTotalTimeComplexity 30 ∧
      fullHornerTotalTimeComplexity 30 < directTotalTimeComplexity 30 := by norm_num

end ComparativeComponentSum

/-! ### Section IV: Robustness Under Actual Direct State Multiplication Count -/

section RobustnessActualDirect

/-- For `2 ≤ n`, Half-Horner remains strictly below `directTotalTimeComplexityActual`. -/
theorem halfHorner_lt_directActual_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    halfHornerTotalTimeComplexity n < directTotalTimeComplexityActual n := by
  rw [directTotalTimeComplexityActual_eq]
  linarith [halfHorner_lt_direct_of_two_le hn, (by positivity : (0 : ℚ) < (n : ℚ) + 1)]

/-- For `2 ≤ n ≤ 4`, `directTotalTimeComplexityActual` remains strictly below Shaw–Traub. -/
theorem directActual_lt_shawTraub_of_le_four {n : ℕ} (hn2 : 2 ≤ n) (hn4 : n ≤ 4) :
    directTotalTimeComplexityActual n < shawTraubTotalTimeComplexity n := by
  rw [directTotalTimeComplexityActual_eq]; interval_cases n <;> norm_num

/-- For `2 ≤ n ≤ 4`, `directTotalTimeComplexityActual` remains strictly below Full-Horner. -/
theorem directActual_lt_fullHorner_of_le_four {n : ℕ} (hn2 : 2 ≤ n) (hn4 : n ≤ 4) :
    directTotalTimeComplexityActual n < fullHornerTotalTimeComplexity n := by
  rw [directTotalTimeComplexityActual_eq]; interval_cases n <;> norm_num

/-- For `4 < n`, Shaw–Traub remains strictly below `directTotalTimeComplexityActual`. -/
theorem shawTraub_lt_directActual_of_four_lt {n : ℕ} (hn : 4 < n) :
    shawTraubTotalTimeComplexity n < directTotalTimeComplexityActual n := by
  rw [directTotalTimeComplexityActual_eq]
  linarith [shawTraub_lt_direct_of_four_lt hn, (by positivity : (0 : ℚ) < (n : ℚ) + 1)]

/-- For `4 < n`, Full-Horner remains strictly below `directTotalTimeComplexityActual`. -/
theorem fullHorner_lt_directActual_of_four_lt {n : ℕ} (hn : 4 < n) :
    fullHornerTotalTimeComplexity n < directTotalTimeComplexityActual n := by
  rw [directTotalTimeComplexityActual_eq]
  linarith [fullHorner_lt_direct_of_four_lt hn, (by positivity : (0 : ℚ) < (n : ℚ) + 1)]

/-- For `7 ≤ n`, `directTotalTimeComplexityActual` exceeds Half-Horner by at least `240`. -/
theorem two_hundred_forty_le_directActual_sub_halfHorner_of_seven_le {n : ℕ} (hn : 7 ≤ n) :
    240 ≤ directTotalTimeComplexityActual n - halfHornerTotalTimeComplexity n := by
  rw [directTotalTimeComplexityActual_eq]
  linarith [two_hundred_forty_le_direct_sub_halfHorner_of_seven_le hn,
    (by positivity : (0 : ℚ) < (n : ℚ) + 1)]

/-- For `10 ≤ n`, `directTotalTimeComplexityActual` exceeds twice Half-Horner. -/
theorem two_mul_halfHorner_lt_directActual_of_ten_le {n : ℕ} (hn : 10 ≤ n) :
    2 * halfHornerTotalTimeComplexity n < directTotalTimeComplexityActual n := by
  rw [directTotalTimeComplexityActual_eq]
  linarith [two_mul_halfHorner_lt_direct_of_ten_le hn, (by positivity : (0 : ℚ) < (n : ℚ) + 1)]

end RobustnessActualDirect

/-! ### Section V: Cubic vs. Quadratic Complexity Growth Bounds -/

section AsymptoticOrder

/-- For every `1 ≤ n`, `directTotalTimeComplexity n` satisfies cubic two-sided bounds
`n ^ 3 / 6 ≤ T(n) ≤ 73 * n ^ 3`. -/
theorem directTotalTimeComplexity_cubic_bounds {n : ℕ} (hn : 1 ≤ n) :
    (n : ℚ) ^ 3 / 6 ≤ directTotalTimeComplexity n ∧
      directTotalTimeComplexity n ≤ 73 * (n : ℚ) ^ 3 := by
  have hn1 : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have h2_ge : (n : ℚ) ≤ (n : ℚ) ^ 2 := by nlinarith
  have h1 : (n : ℚ) ≤ (n : ℚ) ^ 3 := by nlinarith
  have h2 : (n : ℚ) ^ 2 ≤ (n : ℚ) ^ 3 := by nlinarith
  have h1c : (1 : ℚ) ≤ (n : ℚ) ^ 3 := by nlinarith
  have hsq : 0 ≤ (n : ℚ) ^ 2 := sq_nonneg (n : ℚ)
  rw [directTotalTimeComplexity_def]
  constructor <;> linarith

/-- For every `1 ≤ n`, `halfHornerTotalTimeComplexity n`, `fullHornerTotalTimeComplexity n`,
`shawTraubComponentSum n`, and `shawTraubTotalTimeComplexity n` satisfy quadratic two-sided
bounds `2 * n ^ 2 ≤ T(n) ≤ C * n ^ 2`. -/
theorem horner_and_shawTraub_quadratic_bounds {n : ℕ} (hn : 1 ≤ n) :
    (2 * (n : ℚ) ^ 2 ≤ halfHornerTotalTimeComplexity n ∧
      halfHornerTotalTimeComplexity n ≤ 72 * (n : ℚ) ^ 2) ∧
    (2 * (n : ℚ) ^ 2 ≤ fullHornerTotalTimeComplexity n ∧
      fullHornerTotalTimeComplexity n ≤ 102 * (n : ℚ) ^ 2) ∧
    (2 * (n : ℚ) ^ 2 ≤ shawTraubComponentSum n ∧
      shawTraubComponentSum n ≤ 111 * (n : ℚ) ^ 2) ∧
    (2 * (n : ℚ) ^ 2 ≤ shawTraubTotalTimeComplexity n ∧
      shawTraubTotalTimeComplexity n ≤ 112 * (n : ℚ) ^ 2) := by
  have hn1 : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have h1 : (n : ℚ) ≤ (n : ℚ) ^ 2 := by nlinarith
  have h1c : (1 : ℚ) ≤ (n : ℚ) ^ 2 := by nlinarith
  rw [halfHornerTotalTimeComplexity_def, fullHornerTotalTimeComplexity_def,
    shawTraubComponentSum_eq, shawTraubTotalTimeComplexity_def]
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- For any `ε > 0`, all three quadratic methodologies eventually satisfy
`T_method(n) < ε * T_Direct(n)`. -/
theorem quadratic_methods_lt_eps_mul_direct_eventually {ε : ℚ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      halfHornerTotalTimeComplexity n < ε * directTotalTimeComplexity n ∧
      fullHornerTotalTimeComplexity n < ε * directTotalTimeComplexity n ∧
      shawTraubComponentSum n < ε * directTotalTimeComplexity n ∧
      shawTraubTotalTimeComplexity n < ε * directTotalTimeComplexity n := by
  obtain ⟨N0, hN0⟩ := exists_nat_gt (672 / ε)
  refine ⟨max 1 N0, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hnN0 : N0 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn1
  have hn_sq : (0 : ℚ) < (n : ℚ) ^ 2 := by positivity
  have hgt : 672 / ε < (n : ℚ) := lt_of_lt_of_le hN0 (by exact_mod_cast hnN0)
  have h672 : 112 * (n : ℚ) ^ 2 < ε * ((n : ℚ) ^ 3 / 6) := by
    have hmul : 672 < ε * (n : ℚ) := (div_lt_iff₀' hε).mp hgt
    nlinarith
  have hdir : ε * ((n : ℚ) ^ 3 / 6) ≤ ε * directTotalTimeComplexity n :=
    mul_le_mul_of_nonneg_left (directTotalTimeComplexity_cubic_bounds hn1).1 hε.le
  obtain ⟨⟨_, hh⟩, ⟨_, hf⟩, ⟨_, hsc⟩, ⟨_, hst⟩⟩ := horner_and_shawTraub_quadratic_bounds hn1
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end AsymptoticOrder

end Papers.arxiv_2105_00126

end
