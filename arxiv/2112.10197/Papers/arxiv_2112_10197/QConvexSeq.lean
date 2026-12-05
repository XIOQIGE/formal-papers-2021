module

/- Source paper attribution (adapted work):
   Adapted from: Gábor Marcell Molnár and Zsolt Páles,
   "On convex and concave sequences and their applications",
   arXiv:2112.10197 (v1), https://arxiv.org/abs/2112.10197.
   Copyright (c) 2021 Gábor Marcell Molnár and Zsolt Páles, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted
   from the source preprint; no endorsement by the original authors is implied.
-/

public import Mathlib.Geometry.Convex.Cone.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2112_10197.Chebyshev

import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Convex, Concave, and `q`-Convex/Concave/Affine Sequences

Formalizes convex, concave, affine, strictly convex/concave, and `q`-convex, `q`-concave, and
`q`-affine sequences on `{n, …, m}`, their cone/subspace structures, Chebyshev representations,
Chebyshev inequalities, secant comparisons, and pointwise-minimum characterizations.

## Main declarations

* Sequence predicates & strict-to-`q` implications: `IsSeqConvex`, `IsSeqConcave`,
  `IsSeqAffine`, `IsStrictlySeqConvex`, `IsStrictlySeqConcave`,
  `IsQConvex`, `IsQConcave`, `IsQAffine`,
  `exists_gt_one_isQConvex_of_pos`, `exists_mem_Ioo_isQConvex_of_neg`,
  `exists_lt_one_isQConcave_of_interior_pos`,
  `exists_mem_Ioo_isQConcave_of_interior_pos`, `exists_mem_Ioo_isQConcave_of_pos`.
* Cones, subspaces & dimension: `qConvexCone`, `qConcaveCone`,
  `qAffineSubmodule`, `qAffineLinearEquiv`, `finrank_qAffineSubmodule`.
* Chebyshev representations & identities: `isQAffine_iff_exists_chebyshev`,
  `IsQAffine.eval_U_mul_add_eval_U_mul`, `IsQAffine.sub_add_add_eq_two_mul_eval_T`.
* Pointwise extrema of `q`-concave and `q`-convex sequences: `IsQConcave.inf`,
  `IsQConvex.sup`, `isQConcave_finset_inf'`, `isQConvex_finset_sup'`,
  `isQConcave_finset_inf'_of_isQAffine`, `isQConvex_finset_sup'_of_isQAffine`.
* Chebyshev inequalities for `q`-concave sequences: `IsQConcave.eval_U_mul_add_le`,
  `IsQConcave.sub_add_add_le_two_mul_eval_T`.
* `q`-affine secant sequences & comparison bounds: `qSecantSeq`,
  `isQAffine_qSecantSeq`, `qSecantSeq_eq_left`, `qSecantSeq_eq_right`,
  `qSecantSeq_le_of_mem_Ioo`, `le_qSecantSeq_of_lt_left`,
  `le_qSecantSeq_of_gt_right`, `IsQConcave.qSecantSeq_comparison`,
  `IsQConcave.qSecantSeq_comparison_of_cos_pi_div_le`.
* Majorant & pointwise-minimum characterizations: `isQConcave_of_forall_exists_qAffine_ge`,
  `isQConcave_iff_forall_exists_qAffine_ge`, `IsQConcave.eq_finset_inf'_qSecantSeq`,
  `IsQConcave.exists_eq_finset_inf'_qAffine`.
* Threshold counterexample: `counterexampleQuarterConcave`,
  `isQConcave_counterexampleQuarterConcave`,
  `qSecantSeq_counterexampleQuarterConcave_lt`,
  `counterexampleQuarterConcave_secant_counterexample`,
  `counterexampleQuarterConcave_not_forall_exists_qAffine_ge`.

## Source correspondence

Formalizes Sections 1 and 3 of Molnár and Páles (`arXiv:2112.10197v1`):
* Section 1 (lines 112–141): `IsSeqConvex`, `IsSeqConcave`, `IsSeqAffine`,
  `IsStrictlySeqConvex`, `IsStrictlySeqConcave`, `IsQConvex`,
  `IsQConcave`, `IsQAffine`, `exists_gt_one_isQConvex_of_pos`,
  `exists_mem_Ioo_isQConvex_of_neg`, `exists_lt_one_isQConcave_of_interior_pos`,
  `qConvexCone`, `qConcaveCone`, `qAffineSubmodule`.
* Section 3 dimension (line 353): `qAffineLinearEquiv`, `finrank_qAffineSubmodule`.
* Proposition 3.1 (`\label{PqJA}`, lines 355–367): `isQAffine_iff_exists_chebyshev`,
  `IsQAffine.eval_U_mul_add_eval_U_mul`, `IsQAffine.sub_add_add_eq_two_mul_eval_T`.
* Proposition 3.2 (`\label{PProps}`, lines 426–440): `IsQConcave.inf`,
  `IsQConvex.sup`, `isQConcave_finset_inf'`, `isQConvex_finset_sup'`,
  `isQConcave_finset_inf'_of_isQAffine`, `isQConvex_finset_sup'_of_isQAffine`.
* Proposition 3.3 (`\label{PqJC}`, lines 442–458): `IsQConcave.eval_U_mul_add_le`,
  `IsQConcave.sub_add_add_le_two_mul_eval_T`.
* Proposition 3.4 (`\label{P3}`, lines 503–569): `qSecantSeq`, `isQAffine_qSecantSeq`,
  `qSecantSeq_eq_left`, `qSecantSeq_eq_right`, `qSecantSeq_le_of_mem_Ioo`,
  `le_qSecantSeq_of_lt_left`, `le_qSecantSeq_of_gt_right`,
  `IsQConcave.qSecantSeq_comparison`,
  `IsQConcave.qSecantSeq_comparison_of_cos_pi_div_le`.
* Proposition 3.5 (`\label{P4}`, lines 573–594): `isQConcave_of_forall_exists_qAffine_ge`,
  `isQConcave_iff_forall_exists_qAffine_ge`, `IsQConcave.eq_finset_inf'_qSecantSeq`,
  `IsQConcave.exists_eq_finset_inf'_qAffine`.

## Formalization Notes

* `arXiv:2112.10197v1`, Proposition 3.4 (lines 503–569) and Proposition 3.5 (lines 573–594):
  * Proposition 3.4 assumes `j < k` and `q > cos(π / (k - j))` and concludes that
    `r = qSecantSeq q p j k` satisfies `r_i ≤ p_i` (`j < i < k`), `r_i = p_i` (`i ∈ {j, k}`),
    and `r_i ≥ p_i` (`i < j` or `k < i`). While `q`-affinity of `r`, endpoint equalities, and
    `r_i ≤ p_i` (`j < i < k`) hold as stated, `r_i ≥ p_i` for `i < j` (resp. `k < i`) applies
    Proposition 3.3 to `(i, j, k)` (resp. `(j, k, i)`), requiring `cos(π / max(j - i, k - j)) ≤ q`
    (resp. `cos(π / max(k - j, i - k)) ≤ q`), which is not implied by `q > cos(π / (k - j))`
    when `j - i > k - j` or `i - k > k - j`.
  * Proposition 3.5 states without threshold restriction on `q` that `p` is `q`-concave iff each
    consecutive pair `(j, j + 1)` admits a `q`-affine majorant `r ≥ p` matching `p` at `j, j + 1`.
    Sufficiency (`←`) holds unconditionally for all `q : ℝ`, while necessity (`→`) invokes
    Proposition 3.4 with `k = j + 1` across `{n, …, m}`, requiring `cos(π / (m - n - 1)) ≤ q`
    when `2 ≤ m - n`.
  * `counterexampleQuarterConcave` (`(1 / 2, -1, -1, 0, 0)` on `{0, 1, 2, 3, 4}` with `q = 1 / 4`)
    satisfies all standing and local hypotheses (`4 - 0 ≥ 2`, `0 < 1 / 4`,
    `cos(π / (4 - 3)) < 1 / 4`, `IsQConcave (1 / 4)`), while violating Proposition 3.4 at
    `(j, k, i) = (3, 4, 0)` (`0 = r_0 < 1 / 2 = p_0`,
    `counterexampleQuarterConcave_secant_counterexample`) and Proposition 3.5 at `j = 3`
    (`counterexampleQuarterConcave_not_forall_exists_qAffine_ge`).
-/

@[expose] public section

namespace Papers.arxiv_2112_10197

/-! ### Convex, Concave, Affine, and `q`-Convex/Concave/Affine Sequences -/

/-- A sequence `p : Set.Icc n m → ℝ` is convex if `2 * p_i ≤ p_{i-1} + p_{i+1}` for all
`i ∈ {n + 1, …, m - 1}`. -/
def IsSeqConvex {n m : ℤ} (p : Set.Icc n m → ℝ) : Prop :=
  ∀ (i : ℤ) (hi : i ∈ Set.Icc (n + 1) (m - 1)),
    2 * p ⟨i, ⟨by have := hi.1; omega, by have := hi.2; omega⟩⟩ ≤
      p ⟨i - 1, ⟨by have := hi.1; omega, by have := hi.2; omega⟩⟩ +
        p ⟨i + 1, ⟨by have := hi.1; omega, by have := hi.2; omega⟩⟩
/-- Definitional unfolding of `IsSeqConvex`. -/
theorem isSeqConvex_def {n m : ℤ} (p : Set.Icc n m → ℝ) :
    IsSeqConvex p ↔ ∀ (i : ℤ) (hi : i ∈ Set.Icc (n + 1) (m - 1)),
      2 * p ⟨i, ⟨by have := hi.1; omega, by have := hi.2; omega⟩⟩ ≤
        p ⟨i - 1, ⟨by have := hi.1; omega, by have := hi.2; omega⟩⟩ +
          p ⟨i + 1, ⟨by have := hi.1; omega, by have := hi.2; omega⟩⟩ :=
  Iff.rfl

/-- A sequence `p : Set.Icc n m → ℝ` is concave if `p_{i-1} + p_{i+1} ≤ 2 * p_i` for all
`i ∈ {n + 1, …, m - 1}`. -/
def IsSeqConcave {n m : ℤ} (p : Set.Icc n m → ℝ) : Prop :=
  ∀ (i : ℤ) (hi : i ∈ Set.Icc (n + 1) (m - 1)),
    p ⟨i - 1, ⟨by have := hi.1; omega, by have := hi.2; omega⟩⟩ +
        p ⟨i + 1, ⟨by have := hi.1; omega, by have := hi.2; omega⟩⟩ ≤
      2 * p ⟨i, ⟨by have := hi.1; omega, by have := hi.2; omega⟩⟩
/-- Definitional unfolding of `IsSeqConcave`. -/
theorem isSeqConcave_def {n m : ℤ} (p : Set.Icc n m → ℝ) :
    IsSeqConcave p ↔ ∀ (i : ℤ) (hi : i ∈ Set.Icc (n + 1) (m - 1)),
      p ⟨i - 1, ⟨by have := hi.1; omega, by have := hi.2; omega⟩⟩ +
          p ⟨i + 1, ⟨by have := hi.1; omega, by have := hi.2; omega⟩⟩ ≤
        2 * p ⟨i, ⟨by have := hi.1; omega, by have := hi.2; omega⟩⟩ :=
  Iff.rfl

/-- A sequence `p : Set.Icc n m → ℝ` is affine if it is both convex and concave. -/
def IsSeqAffine {n m : ℤ} (p : Set.Icc n m → ℝ) : Prop :=
  IsSeqConvex p ∧ IsSeqConcave p
/-- Definitional unfolding of `IsSeqAffine`. -/
theorem isSeqAffine_def {n m : ℤ} (p : Set.Icc n m → ℝ) :
    IsSeqAffine p ↔ IsSeqConvex p ∧ IsSeqConcave p :=
  Iff.rfl

/-- A sequence `p : Set.Icc n m → ℝ` is strictly convex if `2 * p_i < p_{i-1} + p_{i+1}` for all
`i ∈ {n + 1, …, m - 1}`. -/
def IsStrictlySeqConvex {n m : ℤ} (p : Set.Icc n m → ℝ) : Prop :=
  ∀ (i : ℤ) (hi : i ∈ Set.Icc (n + 1) (m - 1)),
    2 * p ⟨i, ⟨by have := hi.1; omega, by have := hi.2; omega⟩⟩ <
      p ⟨i - 1, ⟨by have := hi.1; omega, by have := hi.2; omega⟩⟩ +
        p ⟨i + 1, ⟨by have := hi.1; omega, by have := hi.2; omega⟩⟩
/-- Definitional unfolding of `IsStrictlySeqConvex`. -/
theorem isStrictlySeqConvex_def {n m : ℤ} (p : Set.Icc n m → ℝ) :
    IsStrictlySeqConvex p ↔ ∀ (i : ℤ) (hi : i ∈ Set.Icc (n + 1) (m - 1)),
      2 * p ⟨i, ⟨by have := hi.1; omega, by have := hi.2; omega⟩⟩ <
        p ⟨i - 1, ⟨by have := hi.1; omega, by have := hi.2; omega⟩⟩ +
          p ⟨i + 1, ⟨by have := hi.1; omega, by have := hi.2; omega⟩⟩ :=
  Iff.rfl

/-- A sequence `p : Set.Icc n m → ℝ` is strictly concave if `p_{i-1} + p_{i+1} < 2 * p_i` for all
`i ∈ {n + 1, …, m - 1}`. -/
def IsStrictlySeqConcave {n m : ℤ} (p : Set.Icc n m → ℝ) : Prop :=
  ∀ (i : ℤ) (hi : i ∈ Set.Icc (n + 1) (m - 1)),
    p ⟨i - 1, ⟨by have := hi.1; omega, by have := hi.2; omega⟩⟩ +
        p ⟨i + 1, ⟨by have := hi.1; omega, by have := hi.2; omega⟩⟩ <
      2 * p ⟨i, ⟨by have := hi.1; omega, by have := hi.2; omega⟩⟩
/-- Definitional unfolding of `IsStrictlySeqConcave`. -/
theorem isStrictlySeqConcave_def {n m : ℤ} (p : Set.Icc n m → ℝ) :
    IsStrictlySeqConcave p ↔ ∀ (i : ℤ) (hi : i ∈ Set.Icc (n + 1) (m - 1)),
      p ⟨i - 1, ⟨by have := hi.1; omega, by have := hi.2; omega⟩⟩ +
          p ⟨i + 1, ⟨by have := hi.1; omega, by have := hi.2; omega⟩⟩ <
        2 * p ⟨i, ⟨by have := hi.1; omega, by have := hi.2; omega⟩⟩ :=
  Iff.rfl

/-- A sequence `p : Set.Icc n m → ℝ` is `q`-convex if `2 * q * p_i ≤ p_{i-1} + p_{i+1}` for all
`i ∈ {n + 1, …, m - 1}`. -/
def IsQConvex (q : ℝ) {n m : ℤ} (p : Set.Icc n m → ℝ) : Prop :=
  ∀ (i : ℤ) (hi : i ∈ Set.Icc (n + 1) (m - 1)),
    2 * q * p ⟨i, ⟨by have := hi.1; omega, by have := hi.2; omega⟩⟩ ≤
      p ⟨i - 1, ⟨by have := hi.1; omega, by have := hi.2; omega⟩⟩ +
        p ⟨i + 1, ⟨by have := hi.1; omega, by have := hi.2; omega⟩⟩
/-- Definitional unfolding of `IsQConvex`. -/
theorem isQConvex_def (q : ℝ) {n m : ℤ} (p : Set.Icc n m → ℝ) :
    IsQConvex q p ↔ ∀ (i : ℤ) (hi : i ∈ Set.Icc (n + 1) (m - 1)),
      2 * q * p ⟨i, ⟨by have := hi.1; omega, by have := hi.2; omega⟩⟩ ≤
        p ⟨i - 1, ⟨by have := hi.1; omega, by have := hi.2; omega⟩⟩ +
          p ⟨i + 1, ⟨by have := hi.1; omega, by have := hi.2; omega⟩⟩ :=
  Iff.rfl

/-- A sequence `p : Set.Icc n m → ℝ` is `q`-concave if `p_{i-1} + p_{i+1} ≤ 2 * q * p_i` for all
`i ∈ {n + 1, …, m - 1}`. -/
def IsQConcave (q : ℝ) {n m : ℤ} (p : Set.Icc n m → ℝ) : Prop :=
  ∀ (i : ℤ) (hi : i ∈ Set.Icc (n + 1) (m - 1)),
    p ⟨i - 1, ⟨by have := hi.1; omega, by have := hi.2; omega⟩⟩ +
        p ⟨i + 1, ⟨by have := hi.1; omega, by have := hi.2; omega⟩⟩ ≤
      2 * q * p ⟨i, ⟨by have := hi.1; omega, by have := hi.2; omega⟩⟩
/-- Definitional unfolding of `IsQConcave`. -/
theorem isQConcave_def (q : ℝ) {n m : ℤ} (p : Set.Icc n m → ℝ) :
    IsQConcave q p ↔ ∀ (i : ℤ) (hi : i ∈ Set.Icc (n + 1) (m - 1)),
      p ⟨i - 1, ⟨by have := hi.1; omega, by have := hi.2; omega⟩⟩ +
          p ⟨i + 1, ⟨by have := hi.1; omega, by have := hi.2; omega⟩⟩ ≤
        2 * q * p ⟨i, ⟨by have := hi.1; omega, by have := hi.2; omega⟩⟩ :=
  Iff.rfl

/-- A sequence `p : Set.Icc n m → ℝ` is `q`-affine if it is both `q`-convex and `q`-concave. -/
def IsQAffine (q : ℝ) {n m : ℤ} (p : Set.Icc n m → ℝ) : Prop :=
  IsQConvex q p ∧ IsQConcave q p
/-- Definitional unfolding of `IsQAffine`. -/
theorem isQAffine_def (q : ℝ) {n m : ℤ} (p : Set.Icc n m → ℝ) :
    IsQAffine q p ↔ IsQConvex q p ∧ IsQConcave q p :=
  Iff.rfl

@[simp, grind =]
theorem isQConvex_one_iff {n m : ℤ} (p : Set.Icc n m → ℝ) :
    IsQConvex 1 p ↔ IsSeqConvex p := by
  simp [IsQConvex, IsSeqConvex]

@[simp, grind =]
theorem isQConcave_one_iff {n m : ℤ} (p : Set.Icc n m → ℝ) :
    IsQConcave 1 p ↔ IsSeqConcave p := by
  simp [IsQConcave, IsSeqConcave]

@[simp, grind =]
theorem isQAffine_one_iff {n m : ℤ} (p : Set.Icc n m → ℝ) :
    IsQAffine 1 p ↔ IsSeqAffine p := by
  simp [IsQAffine, IsSeqAffine]

/-- Pointwise recurrence characterization of `IsQAffine`. -/
theorem isQAffine_iff_forall_eq (q : ℝ) {n m : ℤ} (p : Set.Icc n m → ℝ) :
    IsQAffine q p ↔ ∀ (i : ℤ) (hi : i ∈ Set.Icc (n + 1) (m - 1)),
      p ⟨i - 1, ⟨by have := hi.1; omega, by have := hi.2; omega⟩⟩ +
          p ⟨i + 1, ⟨by have := hi.1; omega, by have := hi.2; omega⟩⟩ =
        2 * q * p ⟨i, ⟨by have := hi.1; omega, by have := hi.2; omega⟩⟩ :=
  ⟨fun ⟨hc, hv⟩ i hi ↦ le_antisymm (hv i hi) (hc i hi),
    fun h ↦ ⟨fun i hi ↦ (h i hi).ge, fun i hi ↦ (h i hi).le⟩⟩

/-- Pointwise recurrence characterization of `IsSeqAffine`. -/
theorem isSeqAffine_iff_forall_eq {n m : ℤ} (p : Set.Icc n m → ℝ) :
    IsSeqAffine p ↔ ∀ (i : ℤ) (hi : i ∈ Set.Icc (n + 1) (m - 1)),
      p ⟨i - 1, ⟨by have := hi.1; omega, by have := hi.2; omega⟩⟩ +
          p ⟨i + 1, ⟨by have := hi.1; omega, by have := hi.2; omega⟩⟩ =
        2 * p ⟨i, ⟨by have := hi.1; omega, by have := hi.2; omega⟩⟩ := by
  simpa using isQAffine_iff_forall_eq 1 p

@[simp, grind =]
theorem isQConvex_neg_seq_iff (q : ℝ) {n m : ℤ} (p : Set.Icc n m → ℝ) :
    IsQConvex q (-p) ↔ IsQConcave q p :=
  ⟨fun h i hi ↦ by have := h i hi; simp only [Pi.neg_apply] at this; linarith,
    fun h i hi ↦ by have := h i hi; simp only [Pi.neg_apply]; linarith⟩

@[simp, grind =]
theorem isQConcave_neg_seq_iff (q : ℝ) {n m : ℤ} (p : Set.Icc n m → ℝ) :
    IsQConcave q (-p) ↔ IsQConvex q p :=
  ⟨fun h i hi ↦ by have := h i hi; simp only [Pi.neg_apply] at this; linarith,
    fun h i hi ↦ by have := h i hi; simp only [Pi.neg_apply]; linarith⟩

@[simp, grind =]
theorem isQAffine_neg_seq_iff (q : ℝ) {n m : ℤ} (p : Set.Icc n m → ℝ) :
    IsQAffine q (-p) ↔ IsQAffine q p := by
  simp [IsQAffine, and_comm]

@[simp, grind =]
theorem isSeqConvex_neg_seq_iff {n m : ℤ} (p : Set.Icc n m → ℝ) :
    IsSeqConvex (-p) ↔ IsSeqConcave p := by
  simpa only [isQConvex_one_iff, isQConcave_one_iff] using isQConvex_neg_seq_iff 1 p

@[simp, grind =]
theorem isSeqConcave_neg_seq_iff {n m : ℤ} (p : Set.Icc n m → ℝ) :
    IsSeqConcave (-p) ↔ IsSeqConvex p := by
  simpa only [isQConcave_one_iff, isQConvex_one_iff] using isQConcave_neg_seq_iff 1 p

@[simp, grind =]
theorem isSeqAffine_neg_seq_iff {n m : ℤ} (p : Set.Icc n m → ℝ) :
    IsSeqAffine (-p) ↔ IsSeqAffine p := by
  simpa only [isQAffine_one_iff] using isQAffine_neg_seq_iff 1 p

@[simp, grind =]
theorem isStrictlySeqConvex_neg_seq_iff {n m : ℤ} (p : Set.Icc n m → ℝ) :
    IsStrictlySeqConvex (-p) ↔ IsStrictlySeqConcave p :=
  ⟨fun h i hi ↦ by have := h i hi; simp only [Pi.neg_apply] at this; linarith,
    fun h i hi ↦ by have := h i hi; simp only [Pi.neg_apply]; linarith⟩

@[simp, grind =]
theorem isStrictlySeqConcave_neg_seq_iff {n m : ℤ} (p : Set.Icc n m → ℝ) :
    IsStrictlySeqConcave (-p) ↔ IsStrictlySeqConvex p :=
  ⟨fun h i hi ↦ by have := h i hi; simp only [Pi.neg_apply] at this; linarith,
    fun h i hi ↦ by have := h i hi; simp only [Pi.neg_apply]; linarith⟩

/-- Strictly convex sequences are convex. -/
theorem IsStrictlySeqConvex.isSeqConvex {n m : ℤ} {p : Set.Icc n m → ℝ}
    (hp : IsStrictlySeqConvex p) : IsSeqConvex p := fun i hi ↦ (hp i hi).le

/-- Strictly concave sequences are concave. -/
theorem IsStrictlySeqConcave.isSeqConcave {n m : ℤ} {p : Set.Icc n m → ℝ}
    (hp : IsStrictlySeqConcave p) : IsSeqConcave p := fun i hi ↦ (hp i hi).le

/-- A `q`-affine sequence is `q`-convex. -/
theorem IsQAffine.isQConvex {q : ℝ} {n m : ℤ} {p : Set.Icc n m → ℝ} (hp : IsQAffine q p) :
    IsQConvex q p := hp.1

/-- A `q`-affine sequence is `q`-concave. -/
theorem IsQAffine.isQConcave {q : ℝ} {n m : ℤ} {p : Set.Icc n m → ℝ} (hp : IsQAffine q p) :
    IsQConcave q p := hp.2

/-- The zero sequence is `q`-convex. -/
theorem isQConvex_zero (q : ℝ) (n m : ℤ) : IsQConvex q (0 : Set.Icc n m → ℝ) := fun _ _ ↦ by simp

/-- The sum of two `q`-convex sequences is `q`-convex. -/
theorem IsQConvex.add {q : ℝ} {n m : ℤ} {p r : Set.Icc n m → ℝ} (hp : IsQConvex q p)
    (hr : IsQConvex q r) : IsQConvex q (p + r) := fun i hi ↦ by
  have := hp i hi; have := hr i hi; simp only [Pi.add_apply]; linarith

/-- Nonnegative scalar multiples of a `q`-convex sequence are `q`-convex. -/
theorem IsQConvex.smul {q : ℝ} {n m : ℤ} {p : Set.Icc n m → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hp : IsQConvex q p) : IsQConvex q (c • p) := fun i hi ↦ by
  have := hp i hi; simp only [Pi.smul_apply, smul_eq_mul]; nlinarith

/-- The zero sequence is `q`-concave. -/
theorem isQConcave_zero (q : ℝ) (n m : ℤ) : IsQConcave q (0 : Set.Icc n m → ℝ) := fun _ _ ↦ by simp

/-- The sum of two `q`-concave sequences is `q`-concave. -/
theorem IsQConcave.add {q : ℝ} {n m : ℤ} {p r : Set.Icc n m → ℝ} (hp : IsQConcave q p)
    (hr : IsQConcave q r) : IsQConcave q (p + r) := fun i hi ↦ by
  have := hp i hi; have := hr i hi; simp only [Pi.add_apply]; linarith

/-- Nonnegative scalar multiples of a `q`-concave sequence are `q`-concave. -/
theorem IsQConcave.smul {q : ℝ} {n m : ℤ} {p : Set.Icc n m → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hp : IsQConcave q p) : IsQConcave q (c • p) := fun i hi ↦ by
  have := hp i hi; simp only [Pi.smul_apply, smul_eq_mul]; nlinarith

/-- The zero sequence is `q`-affine. -/
theorem isQAffine_zero (q : ℝ) (n m : ℤ) : IsQAffine q (0 : Set.Icc n m → ℝ) :=
  ⟨isQConvex_zero q n m, isQConcave_zero q n m⟩

/-- The sum of two `q`-affine sequences is `q`-affine. -/
theorem IsQAffine.add {q : ℝ} {n m : ℤ} {p r : Set.Icc n m → ℝ} (hp : IsQAffine q p)
    (hr : IsQAffine q r) : IsQAffine q (p + r) :=
  ⟨hp.1.add hr.1, hp.2.add hr.2⟩

/-- The difference of two `q`-affine sequences is `q`-affine. -/
theorem IsQAffine.sub {q : ℝ} {n m : ℤ} {p r : Set.Icc n m → ℝ} (hp : IsQAffine q p)
    (hr : IsQAffine q r) : IsQAffine q (p - r) := by
  rw [sub_eq_add_neg]
  exact hp.add ((isQAffine_neg_seq_iff q r).mpr hr)

/-- Real scalar multiples of a `q`-affine sequence are `q`-affine. -/
theorem IsQAffine.smul {q : ℝ} {n m : ℤ} {p : Set.Icc n m → ℝ} (c : ℝ) (hp : IsQAffine q p) :
    IsQAffine q (c • p) := by
  rw [isQAffine_iff_forall_eq] at hp ⊢
  intro i hi
  have h1 := hp i hi
  simp only [Pi.smul_apply, smul_eq_mul]
  linear_combination c * h1

private noncomputable def interiorRatio {n m : ℤ} (p : Set.Icc n m → ℝ) (i : ℤ) : ℝ :=
  if hi : i ∈ Set.Icc (n + 1) (m - 1) then
    (p ⟨i - 1, ⟨by have := hi.1; omega, by have := hi.2; omega⟩⟩ +
      p ⟨i + 1, ⟨by have := hi.1; omega, by have := hi.2; omega⟩⟩) /
      (2 * p ⟨i, ⟨by have := hi.1; omega, by have := hi.2; omega⟩⟩)
  else 0

private lemma interiorRatio_of_mem {n m : ℤ} (p : Set.Icc n m → ℝ) {i : ℤ}
    (hi : i ∈ Set.Icc (n + 1) (m - 1)) :
    interiorRatio p i =
      (p ⟨i - 1, ⟨by have := hi.1; omega, by have := hi.2; omega⟩⟩ +
        p ⟨i + 1, ⟨by have := hi.1; omega, by have := hi.2; omega⟩⟩) /
        (2 * p ⟨i, ⟨by have := hi.1; omega, by have := hi.2; omega⟩⟩) := by
  simp only [interiorRatio, hi, ↓reduceDIte]

/-- Any positive strictly convex sequence on `{n, …, m}` (`2 ≤ m - n`) is `q`-convex for some
`q > 1`. -/
theorem exists_gt_one_isQConvex_of_pos {n m : ℤ} (hnm : 2 ≤ m - n) {p : Set.Icc n m → ℝ}
    (hpos : ∀ i, 0 < p i) (hconv : IsStrictlySeqConvex p) : ∃ q > 1, IsQConvex q p := by
  let s : Finset ℤ := Finset.Icc (n + 1) (m - 1)
  have hs : s.Nonempty := ⟨n + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  refine ⟨s.inf' hs (interiorRatio p), ?_, fun i hi ↦ ?_⟩
  · change 1 < s.inf' hs (interiorRatio p)
    rw [Finset.lt_inf'_iff]
    intro i hi
    have hi' := Finset.mem_Icc.mp hi
    rw [interiorRatio_of_mem p hi']
    exact (one_lt_div (mul_pos two_pos (hpos _))).mpr (hconv i hi')
  · have hle := Finset.inf'_le (interiorRatio p) (Finset.mem_Icc.mpr hi)
    rw [interiorRatio_of_mem p hi] at hle
    have hmul := (le_div_iff₀ (mul_pos two_pos (hpos _))).mp hle
    linarith

/-- Any negative strictly convex sequence on `{n, …, m}` (`2 ≤ m - n`) is `q`-convex for some
`q ∈ (0, 1)`. -/
theorem exists_mem_Ioo_isQConvex_of_neg {n m : ℤ} (hnm : 2 ≤ m - n) {p : Set.Icc n m → ℝ}
    (hneg : ∀ i, p i < 0) (hconv : IsStrictlySeqConvex p) :
    ∃ q, 0 < q ∧ q < 1 ∧ IsQConvex q p := by
  let s : Finset ℤ := Finset.Icc (n + 1) (m - 1)
  have hs : s.Nonempty := ⟨n + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  refine ⟨s.sup' hs (interiorRatio p), ?_, ?_, fun i hi ↦ ?_⟩
  · have h0 : n + 1 ∈ Set.Icc (n + 1) (m - 1) := ⟨le_rfl, by omega⟩
    have hle := Finset.le_sup' (interiorRatio p) (Finset.mem_Icc.mpr h0)
    rw [interiorRatio_of_mem p h0] at hle
    exact lt_of_lt_of_le (div_pos_of_neg_of_neg (add_neg (hneg _) (hneg _))
      (mul_neg_of_pos_of_neg two_pos (hneg _))) hle
  · rw [Finset.sup'_lt_iff]
    intro i hi
    have hi' := Finset.mem_Icc.mp hi
    rw [interiorRatio_of_mem p hi']
    exact (div_lt_one_of_neg (mul_neg_of_pos_of_neg two_pos (hneg _))).mpr (hconv i hi')
  · have hle := Finset.le_sup' (interiorRatio p) (Finset.mem_Icc.mpr hi)
    rw [interiorRatio_of_mem p hi] at hle
    have hmul := (div_le_iff_of_neg (mul_neg_of_pos_of_neg two_pos (hneg _))).mp hle
    linarith

/-- A strictly concave sequence on `{n, …, m}` (`2 ≤ m - n`) with nonnegative endpoints and
strictly positive interior terms is `q`-concave for some `q` with `0 ≤ q < 1`. -/
theorem exists_lt_one_isQConcave_of_interior_pos {n m : ℤ} (hnm : 2 ≤ m - n)
    {p : Set.Icc n m → ℝ} (hpn : 0 ≤ p ⟨n, ⟨le_refl n, by omega⟩⟩)
    (hpm : 0 ≤ p ⟨m, ⟨by omega, le_refl m⟩⟩)
    (hpos : ∀ (i : ℤ) (hi : i ∈ Set.Icc (n + 1) (m - 1)),
      0 < p ⟨i, ⟨by have := hi.1; omega, by have := hi.2; omega⟩⟩)
    (hconc : IsStrictlySeqConcave p) : ∃ q, 0 ≤ q ∧ q < 1 ∧ IsQConcave q p := by
  let s : Finset ℤ := Finset.Icc (n + 1) (m - 1)
  have hs : s.Nonempty := ⟨n + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hnonneg : ∀ (k : ℤ) (hk : k ∈ Set.Icc n m), 0 ≤ p ⟨k, hk⟩ := fun k hk ↦ by
    by_cases hkn : k = n
    · subst hkn; exact hpn
    · by_cases hkm : k = m
      · subst hkm; exact hpm
      · exact (hpos k ⟨by have := hk.1; omega, by have := hk.2; omega⟩).le
  refine ⟨s.sup' hs (interiorRatio p), ?_, ?_, fun i hi ↦ ?_⟩
  · have h0 : n + 1 ∈ Set.Icc (n + 1) (m - 1) := ⟨le_rfl, by omega⟩
    have hle := Finset.le_sup' (interiorRatio p) (Finset.mem_Icc.mpr h0)
    rw [interiorRatio_of_mem p h0] at hle
    exact le_trans (div_nonneg (add_nonneg (hnonneg _ _) (hnonneg _ _))
      (mul_pos two_pos (hpos (n + 1) h0)).le) hle
  · rw [Finset.sup'_lt_iff]
    intro i hi
    have hi' := Finset.mem_Icc.mp hi
    rw [interiorRatio_of_mem p hi']
    exact (div_lt_one (mul_pos two_pos (hpos i hi'))).mpr (hconc i hi')
  · have hle := Finset.le_sup' (interiorRatio p) (Finset.mem_Icc.mpr hi)
    rw [interiorRatio_of_mem p hi] at hle
    have hmul := (div_le_iff₀ (mul_pos two_pos (hpos i hi))).mp hle
    linarith

/-- A strictly concave sequence on `{n, …, m}` (`2 ≤ m - n`) with nonnegative endpoints and
strictly positive interior terms is `q`-concave for some `q ∈ (0, 1)`. -/
theorem exists_mem_Ioo_isQConcave_of_interior_pos {n m : ℤ} (hnm : 2 ≤ m - n)
    {p : Set.Icc n m → ℝ} (hpn : 0 ≤ p ⟨n, ⟨le_refl n, by omega⟩⟩)
    (hpm : 0 ≤ p ⟨m, ⟨by omega, le_refl m⟩⟩)
    (hpos : ∀ (i : ℤ) (hi : i ∈ Set.Icc (n + 1) (m - 1)),
      0 < p ⟨i, ⟨by have := hi.1; omega, by have := hi.2; omega⟩⟩)
    (hconc : IsStrictlySeqConcave p) : ∃ q, 0 < q ∧ q < 1 ∧ IsQConcave q p := by
  obtain ⟨q₀, hq₀0, hq₀1, hq₀⟩ :=
    exists_lt_one_isQConcave_of_interior_pos hnm hpn hpm hpos hconc
  refine ⟨(q₀ + 1) / 2, by linarith, by linarith, fun i hi ↦ ?_⟩
  have h1 := hq₀ i hi
  have hpi : 0 ≤ p ⟨i, ⟨by have := hi.1; omega, by have := hi.2; omega⟩⟩ := (hpos i hi).le
  have hq : q₀ ≤ (q₀ + 1) / 2 := by linarith
  nlinarith

/-- Any positive strictly concave sequence on `{n, …, m}` (`2 ≤ m - n`) is `q`-concave for some
`q ∈ (0, 1)`. -/
theorem exists_mem_Ioo_isQConcave_of_pos {n m : ℤ} (hnm : 2 ≤ m - n) {p : Set.Icc n m → ℝ}
    (hpos : ∀ i, 0 < p i) (hconc : IsStrictlySeqConcave p) :
    ∃ q, 0 < q ∧ q < 1 ∧ IsQConcave q p := by
  obtain ⟨q, hq0, hq1, hq⟩ := exists_mem_Ioo_isQConvex_of_neg hnm
    (fun i ↦ neg_lt_zero.mpr (hpos i)) ((isStrictlySeqConvex_neg_seq_iff p).mpr hconc)
  exact ⟨q, hq0, hq1, (isQConvex_neg_seq_iff q p).mp hq⟩

/-! ### Cones and Linear Subspace of `q`-Convex, `q`-Concave, and `q`-Affine Sequences -/

/-- The convex cone of `q`-convex sequences on `{n, …, m}`. -/
def qConvexCone (q : ℝ) (n m : ℤ) : ConvexCone ℝ (Set.Icc n m → ℝ) where
  carrier := {p | IsQConvex q p}
  smul_mem' _ hc _ hp := hp.smul hc.le
  add_mem' _ hp _ hr := hp.add hr

@[simp, grind =]
theorem mem_qConvexCone_iff {q : ℝ} {n m : ℤ} {p : Set.Icc n m → ℝ} :
    p ∈ qConvexCone q n m ↔ IsQConvex q p := Iff.rfl

/-- The convex cone of `q`-concave sequences on `{n, …, m}`. -/
def qConcaveCone (q : ℝ) (n m : ℤ) : ConvexCone ℝ (Set.Icc n m → ℝ) where
  carrier := {p | IsQConcave q p}
  smul_mem' _ hc _ hp := hp.smul hc.le
  add_mem' _ hp _ hr := hp.add hr

@[simp, grind =]
theorem mem_qConcaveCone_iff {q : ℝ} {n m : ℤ} {p : Set.Icc n m → ℝ} :
    p ∈ qConcaveCone q n m ↔ IsQConcave q p := Iff.rfl

/-- The linear subspace of `q`-affine sequences on `{n, …, m}`. -/
def qAffineSubmodule (q : ℝ) (n m : ℤ) : Submodule ℝ (Set.Icc n m → ℝ) where
  carrier := {p | IsQAffine q p}
  zero_mem' := isQAffine_zero q n m
  add_mem' hp hr := hp.add hr
  smul_mem' c _ hp := hp.smul c

@[simp, grind =]
theorem mem_qAffineSubmodule_iff {q : ℝ} {n m : ℤ} {p : Set.Icc n m → ℝ} :
    p ∈ qAffineSubmodule q n m ↔ IsQAffine q p := Iff.rfl

/-- The `q`-affine subspace is the intersection of the `q`-convex and `q`-concave cones. -/
theorem coe_qAffineSubmodule_eq_inter (q : ℝ) (n m : ℤ) :
    (qAffineSubmodule q n m : Set (Set.Icc n m → ℝ)) =
      (qConvexCone q n m : Set (Set.Icc n m → ℝ)) ∩
        (qConcaveCone q n m : Set (Set.Icc n m → ℝ)) := rfl

private lemma isQAffine_eq_chebyshevBasis {q : ℝ} {n m : ℤ} (hnm : 1 ≤ m - n)
    {p : Set.Icc n m → ℝ} (hp : IsQAffine q p) (i : Set.Icc n m) :
    p i = p ⟨n + 1, ⟨by omega, by omega⟩⟩ * (Polynomial.Chebyshev.U ℝ (i.1 - n - 1)).eval q +
      p ⟨n, ⟨le_refl n, by omega⟩⟩ * (Polynomial.Chebyshev.U ℝ (n - i.1)).eval q := by
  have hrec := (isQAffine_iff_forall_eq q p).mp hp
  have hind : ∀ d : ℕ, ∀ (hd : n + (d : ℤ) ≤ m),
      p ⟨n + d, ⟨by omega, hd⟩⟩ =
        p ⟨n + 1, ⟨by omega, by omega⟩⟩ * (Polynomial.Chebyshev.U ℝ ((d : ℤ) - 1)).eval q +
          p ⟨n, ⟨le_refl n, by omega⟩⟩ * (Polynomial.Chebyshev.U ℝ (-(d : ℤ))).eval q := by
    intro d
    induction d using Nat.twoStepInduction with
    | zero => intro hd; simp
    | one => intro hd; simp
    | more d ih0 ih1 =>
      intro hd
      have hmid := hrec (n + (d : ℤ) + 1) ⟨by omega, by omega⟩
      have hs0 : p ⟨n + (d : ℤ) + 1 - 1, ⟨by omega, by omega⟩⟩ =
          p ⟨n + (d : ℤ), ⟨by omega, by omega⟩⟩ := congr_arg p (Subtype.ext (by dsimp only; omega))
      have hs1 : p ⟨n + (d : ℤ) + 1, ⟨by omega, by omega⟩⟩ =
          p ⟨n + ((d + 1 : ℕ) : ℤ), ⟨by omega, by omega⟩⟩ :=
        congr_arg p (Subtype.ext (by dsimp only; omega))
      have hs2 : p ⟨n + (d : ℤ) + 1 + 1, ⟨by omega, by omega⟩⟩ =
          p ⟨n + ((d + 2 : ℕ) : ℤ), ⟨by omega, hd⟩⟩ :=
        congr_arg p (Subtype.ext (by dsimp only; omega))
      rw [hs0, hs1, hs2] at hmid
      have hp0 := ih0 (by omega)
      have hp1 := ih1 (by omega)
      have hu1 := congr_arg (Polynomial.eval q) (Polynomial.Chebyshev.U_add_one ℝ (d : ℤ))
      have hu2 := congr_arg (Polynomial.eval q) (Polynomial.Chebyshev.U_sub_one ℝ (-(d : ℤ) - 1))
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X] at hu1 hu2
      have hp_step : p ⟨n + ((d + 2 : ℕ) : ℤ), ⟨by omega, hd⟩⟩ =
          2 * q * p ⟨n + ((d + 1 : ℕ) : ℤ), ⟨by omega, by omega⟩⟩ -
            p ⟨n + (d : ℤ), ⟨by omega, by omega⟩⟩ := by linarith
      rw [hp_step, hp1, hp0,
        show ((d + 1 : ℕ) : ℤ) - 1 = (d : ℤ) by push_cast; ring,
        show -((d + 1 : ℕ) : ℤ) = -(d : ℤ) - 1 by push_cast; ring,
        show ((d + 2 : ℕ) : ℤ) - 1 = (d : ℤ) + 1 by push_cast; ring,
        show -((d + 2 : ℕ) : ℤ) = -(d : ℤ) - 1 - 1 by push_cast; ring]
      rw [show -(d : ℤ) - 1 + 1 = -(d : ℤ) by ring] at hu2
      rw [hu1, hu2]; ring
  set d : ℕ := (i.1 - n).toNat
  have hd_eq : (d : ℤ) = i.1 - n := Int.toNat_of_nonneg (by have := i.2.1; omega)
  have hsub : p i = p ⟨n + (d : ℤ), ⟨by omega, by have := i.2.2; omega⟩⟩ :=
    congr_arg p (Subtype.ext (by dsimp only; omega))
  rw [hsub, hind d (by have := i.2.2; omega),
    show (d : ℤ) - 1 = i.1 - n - 1 by omega, show -(d : ℤ) = n - i.1 by omega]

/-- Explicit linear isomorphism `qAffineSubmodule q n m ≃ₗ[ℝ] ℝ × ℝ` for `1 ≤ m - n`, given by
evaluating at `(n, n + 1)`, with inverse via second-kind Chebyshev polynomials. -/
noncomputable def qAffineLinearEquiv (q : ℝ) {n m : ℤ} (hnm : 1 ≤ m - n) :
    qAffineSubmodule q n m ≃ₗ[ℝ] ℝ × ℝ where
  toFun p := (p.1 ⟨n, ⟨le_refl n, by omega⟩⟩, p.1 ⟨n + 1, ⟨by omega, by omega⟩⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v :=
    ⟨fun i ↦ v.2 * (Polynomial.Chebyshev.U ℝ (i.1 - n - 1)).eval q +
        v.1 * (Polynomial.Chebyshev.U ℝ (n - i.1)).eval q, by
      rw [mem_qAffineSubmodule_iff, isQAffine_iff_forall_eq]
      intro i hi
      have hu1 := congr_arg (Polynomial.eval q) (Polynomial.Chebyshev.U_add_one ℝ (i - n - 1))
      have hu2 := congr_arg (Polynomial.eval q) (Polynomial.Chebyshev.U_add_one ℝ (n - i))
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X] at hu1 hu2
      rw [show i - 1 - n - 1 = (i - n - 1) - 1 by ring,
        show i + 1 - n - 1 = (i - n - 1) + 1 by ring,
        show n - (i - 1) = (n - i) + 1 by ring, show n - (i + 1) = (n - i) - 1 by ring]
      linear_combination v.2 * hu1 + v.1 * hu2⟩
  left_inv p := by ext i; exact (isQAffine_eq_chebyshevBasis hnm p.2 i).symm
  right_inv v := by ext <;> simp

@[simp]
theorem qAffineLinearEquiv_apply (q : ℝ) {n m : ℤ} (hnm : 1 ≤ m - n)
    (p : qAffineSubmodule q n m) :
    qAffineLinearEquiv q hnm p =
      ((p : Set.Icc n m → ℝ) ⟨n, ⟨le_refl n, by omega⟩⟩,
        (p : Set.Icc n m → ℝ) ⟨n + 1, ⟨by omega, by omega⟩⟩) := rfl

@[simp]
theorem qAffineLinearEquiv_symm_apply (q : ℝ) {n m : ℤ} (hnm : 1 ≤ m - n)
    (v : ℝ × ℝ) (i : Set.Icc n m) :
    ((qAffineLinearEquiv q hnm).symm v : Set.Icc n m → ℝ) i =
      v.2 * (Polynomial.Chebyshev.U ℝ (i.1 - n - 1)).eval q +
        v.1 * (Polynomial.Chebyshev.U ℝ (n - i.1)).eval q := rfl

/-- The `q`-affine subspace `qAffineSubmodule q n m` has dimension `2` whenever `1 ≤ m - n`. -/
theorem finrank_qAffineSubmodule (q : ℝ) {n m : ℤ} (hnm : 1 ≤ m - n) :
    Module.finrank ℝ (qAffineSubmodule q n m) = 2 := by
  rw [(qAffineLinearEquiv q hnm).finrank_eq, Module.finrank_prod, CommSemiring.finrank_self]

/-! ### Chebyshev Representations, Secant Comparisons, and Majorant Characterizations -/

/-- For `q ≠ 0`, a sequence `p : Set.Icc n m → ℝ` is `q`-affine if and only if there exist
`a, b : ℝ` such that `p_i = a U_{i - n}(q) + b T_{i - n}(q)` for all `i ∈ {n, …, m}`. -/
theorem isQAffine_iff_exists_chebyshev {q : ℝ} (hq : q ≠ 0) {n m : ℤ}
    (p : Set.Icc n m → ℝ) :
    IsQAffine q p ↔ ∃ a b : ℝ, ∀ i : Set.Icc n m,
      p i = a * (Polynomial.Chebyshev.U ℝ (i.1 - n)).eval q +
        b * (Polynomial.Chebyshev.T ℝ (i.1 - n)).eval q := by
  constructor
  · intro hp
    by_cases hm_lt : m < n
    · refine ⟨0, 0, fun i ↦ by exfalso; have := i.2.1; have := i.2.2; omega⟩
    · by_cases hm_eq : m = n
      · refine ⟨0, p ⟨n, ⟨le_refl n, by omega⟩⟩, fun i ↦ ?_⟩
        have hin : i = ⟨n, ⟨le_refl n, by omega⟩⟩ :=
          Subtype.ext (by dsimp only; have := i.2.1; have := i.2.2; omega)
        subst hin; simp
      · have hnm : 1 ≤ m - n := by omega
        let a : ℝ := p ⟨n + 1, ⟨by omega, by omega⟩⟩ / q - p ⟨n, ⟨le_refl n, by omega⟩⟩
        let b : ℝ := 2 * p ⟨n, ⟨le_refl n, by omega⟩⟩ - p ⟨n + 1, ⟨by omega, by omega⟩⟩ / q
        refine ⟨a, b, fun i ↦ ?_⟩
        have hrec := (isQAffine_iff_forall_eq q p).mp hp
        have hind : ∀ d : ℕ, ∀ (hd : n + (d : ℤ) ≤ m),
            p ⟨n + d, ⟨by omega, hd⟩⟩ =
              a * (Polynomial.Chebyshev.U ℝ (d : ℤ)).eval q +
                b * (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval q := by
          intro d
          induction d using Nat.twoStepInduction with
          | zero =>
            intro hd
            have h0 : p ⟨n + (0 : ℕ), ⟨by omega, hd⟩⟩ = p ⟨n, ⟨le_refl n, by omega⟩⟩ :=
              congr_arg p (Subtype.ext (by dsimp only; omega))
            rw [h0]
            simp only [Nat.cast_zero, Polynomial.Chebyshev.U_zero, Polynomial.Chebyshev.T_zero,
              Polynomial.eval_one, mul_one]
            dsimp [a, b]; ring
          | one =>
            intro hd
            have h1 : p ⟨n + (1 : ℕ), ⟨by omega, hd⟩⟩ = p ⟨n + 1, ⟨by omega, by omega⟩⟩ :=
              congr_arg p (Subtype.ext (by dsimp only; omega))
            rw [h1]
            simp only [Nat.cast_one, Polynomial.Chebyshev.U_one, Polynomial.Chebyshev.T_one,
              Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
            dsimp [a, b]; field_simp [hq]; ring
          | more d ih0 ih1 =>
            intro hd
            have hmid := hrec (n + (d : ℤ) + 1) ⟨by omega, by omega⟩
            have hs0 : p ⟨n + (d : ℤ) + 1 - 1, ⟨by omega, by omega⟩⟩ =
                p ⟨n + (d : ℤ), ⟨by omega, by omega⟩⟩ :=
              congr_arg p (Subtype.ext (by dsimp only; omega))
            have hs1 : p ⟨n + (d : ℤ) + 1, ⟨by omega, by omega⟩⟩ =
                p ⟨n + ((d + 1 : ℕ) : ℤ), ⟨by omega, by omega⟩⟩ :=
              congr_arg p (Subtype.ext (by dsimp only; omega))
            have hs2 : p ⟨n + (d : ℤ) + 1 + 1, ⟨by omega, by omega⟩⟩ =
                p ⟨n + ((d + 2 : ℕ) : ℤ), ⟨by omega, hd⟩⟩ :=
              congr_arg p (Subtype.ext (by dsimp only; omega))
            rw [hs0, hs1, hs2] at hmid
            have hp0 := ih0 (by omega)
            have hp1 := ih1 (by omega)
            have hu := congr_arg (Polynomial.eval q) (Polynomial.Chebyshev.U_add_two ℝ (d : ℤ))
            have ht := congr_arg (Polynomial.eval q) (Polynomial.Chebyshev.T_add_two ℝ (d : ℤ))
            simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
              Polynomial.eval_X] at hu ht
            have hp_step : p ⟨n + ((d + 2 : ℕ) : ℤ), ⟨by omega, hd⟩⟩ =
                2 * q * p ⟨n + ((d + 1 : ℕ) : ℤ), ⟨by omega, by omega⟩⟩ -
                  p ⟨n + (d : ℤ), ⟨by omega, by omega⟩⟩ := by linarith
            rw [hp_step, hp1, hp0,
              show ((d + 1 : ℕ) : ℤ) = (d : ℤ) + 1 by push_cast; ring,
              show ((d + 2 : ℕ) : ℤ) = (d : ℤ) + 2 by push_cast; ring, hu, ht]
            ring
        set d : ℕ := (i.1 - n).toNat
        have hd_eq : (d : ℤ) = i.1 - n := Int.toNat_of_nonneg (by have := i.2.1; omega)
        have hsub : p i = p ⟨n + (d : ℤ), ⟨by omega, by have := i.2.2; omega⟩⟩ :=
          congr_arg p (Subtype.ext (by dsimp only; omega))
        rw [hsub, hind d (by have := i.2.2; omega), hd_eq]
  · rintro ⟨a, b, h⟩
    rw [isQAffine_iff_forall_eq]
    intro i hi
    have hi1 := h ⟨i - 1, ⟨by have := hi.1; omega, by have := hi.2; omega⟩⟩
    have hi0 := h ⟨i, ⟨by have := hi.1; omega, by have := hi.2; omega⟩⟩
    have hi2 := h ⟨i + 1, ⟨by have := hi.1; omega, by have := hi.2; omega⟩⟩
    dsimp only at hi1 hi0 hi2
    have hu := congr_arg (Polynomial.eval q) (Polynomial.Chebyshev.U_add_one ℝ (i - n))
    have ht := congr_arg (Polynomial.eval q) (Polynomial.Chebyshev.T_add_one ℝ (i - n))
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X] at hu ht
    rw [show i - 1 - n = i - n - 1 by ring] at hi1
    rw [show i + 1 - n = i - n + 1 by ring] at hi2
    rw [hi1, hi2, hi0, hu, ht]; ring

/-- Three-index Chebyshev identity for `q`-affine sequences: for any `q`-affine sequence
`p : Set.Icc n m → ℝ` and any indices `i, j, k ∈ {n, …, m}`,
`U_{k - j - 1}(q) p_i + U_{j - i - 1}(q) p_k = U_{k - i - 1}(q) p_j`. -/
theorem IsQAffine.eval_U_mul_add_eval_U_mul {q : ℝ} {n m : ℤ} {p : Set.Icc n m → ℝ}
    (hp : IsQAffine q p) (i j k : Set.Icc n m) :
    (Polynomial.Chebyshev.U ℝ (k.1 - j.1 - 1)).eval q * p i +
        (Polynomial.Chebyshev.U ℝ (j.1 - i.1 - 1)).eval q * p k =
      (Polynomial.Chebyshev.U ℝ (k.1 - i.1 - 1)).eval q * p j := by
  by_cases hnm : 1 ≤ m - n
  · have hi := isQAffine_eq_chebyshevBasis hnm hp i
    have hj := isQAffine_eq_chebyshevBasis hnm hp j
    have hk := isQAffine_eq_chebyshevBasis hnm hp k
    have hid1 := eval_U_sub_one_mul_U_add (R := ℝ)
      (i.1 - n - 1) (j.1 - n - 1) (k.1 - n - 1) q
    have hid2 := eval_U_sub_one_mul_U_add (R := ℝ)
      (i.1 - n - 2) (j.1 - n - 2) (k.1 - n - 2) q
    rw [show (k.1 - n - 1) - (j.1 - n - 1) - 1 = k.1 - j.1 - 1 by ring,
      show (j.1 - n - 1) - (i.1 - n - 1) - 1 = j.1 - i.1 - 1 by ring,
      show (k.1 - n - 1) - (i.1 - n - 1) - 1 = k.1 - i.1 - 1 by ring] at hid1
    rw [show (k.1 - n - 2) - (j.1 - n - 2) - 1 = k.1 - j.1 - 1 by ring,
      show (j.1 - n - 2) - (i.1 - n - 2) - 1 = j.1 - i.1 - 1 by ring,
      show (k.1 - n - 2) - (i.1 - n - 2) - 1 = k.1 - i.1 - 1 by ring] at hid2
    have hneg : ∀ s : Set.Icc n m, (Polynomial.Chebyshev.U ℝ (s.1 - n - 2)).eval q =
        -(Polynomial.Chebyshev.U ℝ (n - s.1)).eval q := fun s ↦ by
      rw [show s.1 - n - 2 = -(n - s.1) - 2 by ring]
      simpa only [Polynomial.eval_neg] using
        congr_arg (Polynomial.eval q) (Polynomial.Chebyshev.U_neg_sub_two ℝ (n - s.1))
    rw [hneg i, hneg j, hneg k] at hid2
    linear_combination
      (Polynomial.Chebyshev.U ℝ (k.1 - j.1 - 1)).eval q * hi +
      (Polynomial.Chebyshev.U ℝ (j.1 - i.1 - 1)).eval q * hk -
      (Polynomial.Chebyshev.U ℝ (k.1 - i.1 - 1)).eval q * hj +
      p ⟨n + 1, ⟨by omega, by omega⟩⟩ * hid1 -
      p ⟨n, ⟨le_refl n, by omega⟩⟩ * hid2
  · have hij : i.1 = j.1 := by
      have := i.2.1; have := i.2.2; have := j.2.1; have := j.2.2; omega
    have hjk : j.1 = k.1 := by
      have := j.2.1; have := j.2.2; have := k.2.1; have := k.2.2; omega
    rw [hij, hjk]; simp

/-- Symmetric Chebyshev identity for `q`-affine sequences: for any `q`-affine sequence
`p : Set.Icc n m → ℝ`, any `i ∈ {n, …, m}`, and any `j ∈ {1, …, min (i - n) (m - i)}`,
`p_{i - j} + p_{i + j} = 2 T_j(q) p_i`. -/
theorem IsQAffine.sub_add_add_eq_two_mul_eval_T {q : ℝ} {n m : ℤ} {p : Set.Icc n m → ℝ}
    (hp : IsQAffine q p) {i : ℤ} (hi : i ∈ Set.Icc n m)
    {j : ℤ} (hj : j ∈ Set.Icc 1 (min (i - n) (m - i))) :
    p ⟨i - j, ⟨by have := hi.1; have := hj.1; have := hj.2; omega,
        by have := hi.2; have := hj.1; omega⟩⟩ +
      p ⟨i + j, ⟨by have := hi.1; have := hj.1; omega,
        by have := hi.2; have := hj.1; have := hj.2; omega⟩⟩ =
      2 * (Polynomial.Chebyshev.T ℝ j).eval q * p ⟨i, hi⟩ := by
  have hnm : 1 ≤ m - n := by have := hi.1; have := hi.2; have := hj.1; have := hj.2; omega
  have hsub := isQAffine_eq_chebyshevBasis hnm hp ⟨i - j,
    ⟨by have := hi.1; have := hj.1; have := hj.2; omega,
      by have := hi.2; have := hj.1; omega⟩⟩
  have hadd := isQAffine_eq_chebyshevBasis hnm hp ⟨i + j,
    ⟨by have := hi.1; have := hj.1; omega,
      by have := hi.2; have := hj.1; have := hj.2; omega⟩⟩
  have hmid := isQAffine_eq_chebyshevBasis hnm hp ⟨i, hi⟩
  dsimp only at hsub hadd hmid
  have hu1 := eval_U_sub_add_U_add (R := ℝ) (i - n - 1) j q
  have hu2 := eval_U_sub_add_U_add (R := ℝ) (n - i) j q
  rw [show i - j - n - 1 = i - n - 1 - j by ring, show n - (i - j) = n - i + j by ring] at hsub
  rw [show i + j - n - 1 = i - n - 1 + j by ring, show n - (i + j) = n - i - j by ring] at hadd
  linear_combination hsub + hadd - 2 * (Polynomial.Chebyshev.T ℝ j).eval q * hmid +
    p ⟨n + 1, ⟨by omega, by omega⟩⟩ * hu1 + p ⟨n, ⟨le_refl n, by omega⟩⟩ * hu2

/-- The pointwise minimum of two `q`-concave sequences is `q`-concave. -/
theorem IsQConcave.inf {q : ℝ} {n m : ℤ} {p r : Set.Icc n m → ℝ}
    (hp : IsQConcave q p) (hr : IsQConcave q r) : IsQConcave q (p ⊓ r) := by
  intro i hi
  simp only [Pi.inf_apply]
  rcases min_cases (p ⟨i, ⟨by have := hi.1; omega, by have := hi.2; omega⟩⟩)
      (r ⟨i, ⟨by have := hi.1; omega, by have := hi.2; omega⟩⟩) with ⟨hmin, _⟩ | ⟨hmin, _⟩
  · rw [hmin]
    exact le_trans (add_le_add (min_le_left _ _) (min_le_left _ _)) (hp i hi)
  · rw [hmin]
    exact le_trans (add_le_add (min_le_right _ _) (min_le_right _ _)) (hr i hi)

/-- The pointwise maximum of two `q`-convex sequences is `q`-convex. -/
theorem IsQConvex.sup {q : ℝ} {n m : ℤ} {p r : Set.Icc n m → ℝ}
    (hp : IsQConvex q p) (hr : IsQConvex q r) : IsQConvex q (p ⊔ r) := by
  intro i hi
  simp only [Pi.sup_apply]
  rcases max_cases (p ⟨i, ⟨by have := hi.1; omega, by have := hi.2; omega⟩⟩)
      (r ⟨i, ⟨by have := hi.1; omega, by have := hi.2; omega⟩⟩) with ⟨hmax, _⟩ | ⟨hmax, _⟩
  · rw [hmax]
    exact le_trans (hp i hi) (add_le_add (le_max_left _ _) (le_max_left _ _))
  · rw [hmax]
    exact le_trans (hr i hi) (add_le_add (le_max_right _ _) (le_max_right _ _))

/-- The pointwise minimum of a finite nonempty family of `q`-concave sequences is `q`-concave. -/
theorem isQConcave_finset_inf' {ι : Type*} {q : ℝ} {n m : ℤ} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → Set.Icc n m → ℝ} (hf : ∀ j ∈ s, IsQConcave q (f j)) :
    IsQConcave q (s.inf' hs f) :=
  Finset.inf'_mem {p : Set.Icc n m → ℝ | IsQConcave q p} (fun _ hx _ hy ↦ hx.inf hy) s hs f hf

/-- The pointwise maximum of a finite nonempty family of `q`-convex sequences is `q`-convex. -/
theorem isQConvex_finset_sup' {ι : Type*} {q : ℝ} {n m : ℤ} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → Set.Icc n m → ℝ} (hf : ∀ j ∈ s, IsQConvex q (f j)) :
    IsQConvex q (s.sup' hs f) :=
  Finset.sup'_mem {p : Set.Icc n m → ℝ | IsQConvex q p} (fun _ hx _ hy ↦ hx.sup hy) s hs f hf

/-- The pointwise minimum of a finite nonempty family of `q`-affine sequences is `q`-concave. -/
theorem isQConcave_finset_inf'_of_isQAffine {ι : Type*} {q : ℝ} {n m : ℤ} {s : Finset ι}
    (hs : s.Nonempty) {f : ι → Set.Icc n m → ℝ} (hf : ∀ j ∈ s, IsQAffine q (f j)) :
    IsQConcave q (s.inf' hs f) :=
  isQConcave_finset_inf' hs fun j hj ↦ (hf j hj).isQConcave

/-- The pointwise maximum of a finite nonempty family of `q`-affine sequences is `q`-convex. -/
theorem isQConvex_finset_sup'_of_isQAffine {ι : Type*} {q : ℝ} {n m : ℤ} {s : Finset ι}
    (hs : s.Nonempty) {f : ι → Set.Icc n m → ℝ} (hf : ∀ j ∈ s, IsQAffine q (f j)) :
    IsQConvex q (s.sup' hs f) :=
  isQConvex_finset_sup' hs fun j hj ↦ (hf j hj).isQConvex

private lemma cos_pi_div_le_of_le {a b : ℤ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≤ b) :
    Real.cos (Real.pi / (a : ℝ)) ≤ Real.cos (Real.pi / (b : ℝ)) := by
  have ha_r : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hb_r : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hab_r : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  apply Real.strictAntiOn_cos.antitoneOn
  · exact ⟨div_nonneg Real.pi_pos.le (by linarith), div_le_self Real.pi_pos.le hb_r⟩
  · exact ⟨div_nonneg Real.pi_pos.le (by linarith), div_le_self Real.pi_pos.le ha_r⟩
  · exact div_le_div_of_nonneg_left Real.pi_pos.le (by linarith) hab_r

private lemma cos_pi_div_lt_of_lt {a b : ℤ} (ha : 1 ≤ a) (hab : a < b) :
    Real.cos (Real.pi / (a : ℝ)) < Real.cos (Real.pi / (b : ℝ)) := by
  have ha_r : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hab_r : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
  apply Real.strictAntiOn_cos
  · exact ⟨div_nonneg Real.pi_pos.le (by linarith), div_le_self Real.pi_pos.le (by linarith)⟩
  · exact ⟨div_nonneg Real.pi_pos.le (by linarith), div_le_self Real.pi_pos.le ha_r⟩
  · exact div_lt_div_of_pos_left Real.pi_pos (by linarith) hab_r

private lemma isQConcave_reflect {q : ℝ} {n m : ℤ} {p : Set.Icc n m → ℝ}
    (hp : IsQConcave q p) :
    IsQConcave q (fun s : Set.Icc n m ↦ p ⟨n + m - s.1,
      ⟨by have := s.2.2; omega, by have := s.2.1; omega⟩⟩) := by
  intro i hi
  have hi_rev : n + m - i ∈ Set.Icc (n + 1) (m - 1) :=
    ⟨by have := hi.2; omega, by have := hi.1; omega⟩
  have hrec := hp (n + m - i) hi_rev
  have hs1 : p ⟨n + m - (i - 1), ⟨by have := hi.2; omega, by have := hi.1; omega⟩⟩ =
      p ⟨n + m - i + 1, ⟨by have := hi_rev.1; omega, by have := hi_rev.2; omega⟩⟩ :=
    congr_arg p (Subtype.ext (by dsimp only; omega))
  have hs2 : p ⟨n + m - (i + 1), ⟨by have := hi.2; omega, by have := hi.1; omega⟩⟩ =
      p ⟨n + m - i - 1, ⟨by have := hi_rev.1; omega, by have := hi_rev.2; omega⟩⟩ :=
    congr_arg p (Subtype.ext (by dsimp only; omega))
  dsimp only
  rw [hs1, hs2, add_comm]
  exact hrec

private lemma eval_U_mul_add_le_aux {q : ℝ} {n m : ℤ} :
    ∀ ℓ : ℕ, 2 ≤ ℓ → ∀ {i j k : Set.Icc n m}, i < j → j < k → k.1 - i.1 = (ℓ : ℤ) →
      Real.cos (Real.pi / (max (j.1 - i.1) (k.1 - j.1) : ℝ)) ≤ q →
      ∀ {p : Set.Icc n m → ℝ}, IsQConcave q p →
        (Polynomial.Chebyshev.U ℝ (k.1 - j.1 - 1)).eval q * p i +
            (Polynomial.Chebyshev.U ℝ (j.1 - i.1 - 1)).eval q * p k ≤
          (Polynomial.Chebyshev.U ℝ (k.1 - i.1 - 1)).eval q * p j := by
  intro ℓ
  induction ℓ using Nat.strong_induction_on with
  | ind ℓ ih =>
    intro hℓ2 i j k hij hjk hlen hq p hp
    have hij_z : i.1 < j.1 := hij
    have hjk_z : j.1 < k.1 := hjk
    by_cases hlen2 : ℓ = 2
    · subst hlen2
      have hji1 : j.1 - i.1 = 1 := by omega
      have hkj1 : k.1 - j.1 = 1 := by omega
      have hj_mem : j.1 ∈ Set.Icc (n + 1) (m - 1) := by
        have := i.2.1; have := k.2.2; exact ⟨by omega, by omega⟩
      have hrec := hp j.1 hj_mem
      have hi_eq : (⟨j.1 - 1, ⟨by have := hj_mem.1; omega, by have := hj_mem.2; omega⟩⟩ :
          Set.Icc n m) = i := Subtype.ext (by dsimp only; omega)
      have hj_eq : (⟨j.1, ⟨by have := hj_mem.1; omega, by have := hj_mem.2; omega⟩⟩ :
          Set.Icc n m) = j := Subtype.ext rfl
      have hk_eq : (⟨j.1 + 1, ⟨by have := hj_mem.1; omega, by have := hj_mem.2; omega⟩⟩ :
          Set.Icc n m) = k := Subtype.ext (by dsimp only; omega)
      rw [hi_eq, hj_eq, hk_eq] at hrec
      rw [hji1, hkj1, show k.1 - i.1 - 1 = 1 by omega, sub_self]
      simp only [Polynomial.Chebyshev.U_zero, Polynomial.Chebyshev.U_one, Polynomial.eval_one,
        Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X, one_mul]
      linarith
    · have hcase1 : ∀ {i₀ j₀ k₀ : Set.Icc n m}, i₀ < j₀ → j₀ < k₀ →
          k₀.1 - i₀.1 = (ℓ : ℤ) → 2 ≤ j₀.1 - i₀.1 →
          Real.cos (Real.pi / (max (j₀.1 - i₀.1) (k₀.1 - j₀.1) : ℝ)) ≤ q →
          ∀ {p₀ : Set.Icc n m → ℝ}, IsQConcave q p₀ →
            (Polynomial.Chebyshev.U ℝ (k₀.1 - j₀.1 - 1)).eval q * p₀ i₀ +
                (Polynomial.Chebyshev.U ℝ (j₀.1 - i₀.1 - 1)).eval q * p₀ k₀ ≤
              (Polynomial.Chebyshev.U ℝ (k₀.1 - i₀.1 - 1)).eval q * p₀ j₀ := by
        intro i₀ j₀ k₀ hij₀ hjk₀ hlen₀ hji2 hq₀ p₀ hp₀
        have hij₀_z : i₀.1 < j₀.1 := hij₀
        have hjk₀_z : j₀.1 < k₀.1 := hjk₀
        let i₁ : Set.Icc n m := ⟨i₀.1 + 1, ⟨by have := i₀.2.1; omega, by have := k₀.2.2; omega⟩⟩
        have hi₁_eq : i₁.1 = i₀.1 + 1 := rfl
        have hi₀₁ : i₀ < i₁ := show i₀.1 < i₀.1 + 1 by omega
        have hi₁j : i₁ < j₀ := show i₀.1 + 1 < j₀.1 by omega
        have hmax_cast : (max (j₀.1 - i₀.1) (k₀.1 - j₀.1) : ℝ) =
            ((max (j₀.1 - i₀.1) (k₀.1 - j₀.1) : ℤ) : ℝ) := by push_cast; rfl
        rw [hmax_cast] at hq₀
        have h_ijk1 := ih (ℓ - 1) (by omega) (by omega) hi₁j hjk₀ (by rw [hi₁_eq]; omega)
          (le_trans (by
            have h1 : (max (j₀.1 - i₁.1) (k₀.1 - j₀.1) : ℝ) =
                ((max (j₀.1 - i₁.1) (k₀.1 - j₀.1) : ℤ) : ℝ) := by push_cast; rfl
            rw [h1]
            exact cos_pi_div_le_of_le (by rw [hi₁_eq]; omega) (by omega)
              (by rw [hi₁_eq]; omega)) hq₀) hp₀
        have h_ijk2 := ih (j₀.1 - i₀.1).toNat (by omega) (by omega) hi₀₁ hi₁j
          ((Int.toNat_of_nonneg (by omega)).symm)
          (le_trans (by
            have h2 : (max (i₁.1 - i₀.1) (j₀.1 - i₁.1) : ℝ) =
                ((max (i₁.1 - i₀.1) (j₀.1 - i₁.1) : ℤ) : ℝ) := by push_cast; rfl
            rw [h2]
            exact cos_pi_div_le_of_le (by rw [hi₁_eq]; omega) (by omega)
              (by rw [hi₁_eq]; omega)) hq₀) hp₀
        have hU_ji_nonneg : 0 ≤ (Polynomial.Chebyshev.U ℝ (j₀.1 - i₀.1 - 1)).eval q :=
          eval_U_nonneg_of_cos_pi_div_le (by omega)
            (le_trans (cos_pi_div_le_of_le (by omega) (by omega) (le_max_left _ _)) hq₀)
        have hU_kj_nonneg : 0 ≤ (Polynomial.Chebyshev.U ℝ (k₀.1 - j₀.1 - 1)).eval q :=
          eval_U_nonneg_of_cos_pi_div_le (by omega)
            (le_trans (cos_pi_div_le_of_le (by omega) (by omega) (le_max_right _ _)) hq₀)
        have hmul1 := mul_le_mul_of_nonneg_left h_ijk1 hU_ji_nonneg
        have hmul2 := mul_le_mul_of_nonneg_left h_ijk2 hU_kj_nonneg
        have hid := eval_U_sub_one_mul_U_add (R := ℝ)
          (k₀.1 - j₀.1 - 1) (k₀.1 - i₀.1 - 2) (k₀.1 - i₀.1 - 1) q
        rw [show (k₀.1 - i₀.1 - 1) - (k₀.1 - i₀.1 - 2) - 1 = 0 by ring,
          show (k₀.1 - i₀.1 - 2) - (k₀.1 - j₀.1 - 1) - 1 = j₀.1 - i₀.1 - 2 by ring,
          show (k₀.1 - i₀.1 - 1) - (k₀.1 - j₀.1 - 1) - 1 = j₀.1 - i₀.1 - 1 by ring,
          Polynomial.Chebyshev.U_zero, Polynomial.eval_one] at hid
        rw [show j₀.1 - i₁.1 - 1 = j₀.1 - i₀.1 - 2 by rw [hi₁_eq]; ring,
          show k₀.1 - i₁.1 - 1 = k₀.1 - i₀.1 - 2 by rw [hi₁_eq]; ring] at hmul1
        rw [show j₀.1 - i₁.1 - 1 = j₀.1 - i₀.1 - 2 by rw [hi₁_eq]; ring,
          show i₁.1 - i₀.1 - 1 = 0 by rw [hi₁_eq]; ring,
          Polynomial.Chebyshev.U_zero, Polynomial.eval_one] at hmul2
        have hcomb : (Polynomial.Chebyshev.U ℝ (j₀.1 - i₀.1 - 2)).eval q *
              ((Polynomial.Chebyshev.U ℝ (k₀.1 - j₀.1 - 1)).eval q * p₀ i₀ +
                (Polynomial.Chebyshev.U ℝ (j₀.1 - i₀.1 - 1)).eval q * p₀ k₀) ≤
            (Polynomial.Chebyshev.U ℝ (j₀.1 - i₀.1 - 2)).eval q *
              ((Polynomial.Chebyshev.U ℝ (k₀.1 - i₀.1 - 1)).eval q * p₀ j₀) := by
          linear_combination hmul1 + hmul2 - p₀ j₀ * hid
        have hU_pos : 0 < (Polynomial.Chebyshev.U ℝ (j₀.1 - i₀.1 - 2)).eval q := by
          by_cases hji_eq : j₀.1 - i₀.1 = 2
          · rw [show j₀.1 - i₀.1 - 2 = 0 by omega, Polynomial.Chebyshev.U_zero,
              Polynomial.eval_one]
            exact zero_lt_one
          · have hcos_lt : Real.cos (Real.pi / ((j₀.1 - i₀.1 - 1 : ℤ) : ℝ)) < q :=
              lt_of_lt_of_le (cos_pi_div_lt_of_lt (by omega) (by omega)) hq₀
            have hU := eval_U_pos_of_cos_pi_div_lt (by omega) hcos_lt
            rwa [show j₀.1 - i₀.1 - 1 - 1 = j₀.1 - i₀.1 - 2 by ring] at hU
        exact le_of_mul_le_mul_left hcomb hU_pos
      by_cases hji2 : 2 ≤ j.1 - i.1
      · exact hcase1 hij hjk hlen hji2 hq hp
      · let i' : Set.Icc n m := ⟨n + m - k.1, ⟨by have := k.2.2; omega, by have := k.2.1; omega⟩⟩
        let j' : Set.Icc n m := ⟨n + m - j.1, ⟨by have := j.2.2; omega, by have := j.2.1; omega⟩⟩
        let k' : Set.Icc n m := ⟨n + m - i.1, ⟨by have := i.2.2; omega, by have := i.2.1; omega⟩⟩
        have hi'_eq : i'.1 = n + m - k.1 := rfl
        have hj'_eq : j'.1 = n + m - j.1 := rfl
        have hk'_eq : k'.1 = n + m - i.1 := rfl
        have hmax' : (max (j'.1 - i'.1) (k'.1 - j'.1) : ℝ) =
            (max (j.1 - i.1) (k.1 - j.1) : ℝ) := by
          rw [hi'_eq, hj'_eq, hk'_eq, max_comm (j.1 - i.1 : ℝ) (k.1 - j.1 : ℝ)]
          congr 1 <;> push_cast <;> ring
        have hrev := hcase1 (i₀ := i') (j₀ := j') (k₀ := k')
          (Subtype.mk_lt_mk.mpr (by omega))
          (Subtype.mk_lt_mk.mpr (by omega))
          (by rw [hi'_eq, hk'_eq]; omega)
          (by rw [hi'_eq, hj'_eq]; omega) (by rw [hmax']; exact hq) (isQConcave_reflect hp)
        have hp_i' : (⟨n + m - i'.1, ⟨by have := i'.2.2; omega, by have := i'.2.1; omega⟩⟩ :
            Set.Icc n m) = k := Subtype.ext (by dsimp [i']; ring)
        have hp_j' : (⟨n + m - j'.1, ⟨by have := j'.2.2; omega, by have := j'.2.1; omega⟩⟩ :
            Set.Icc n m) = j := Subtype.ext (by dsimp [j']; ring)
        have hp_k' : (⟨n + m - k'.1, ⟨by have := k'.2.2; omega, by have := k'.2.1; omega⟩⟩ :
            Set.Icc n m) = i := Subtype.ext (by dsimp [k']; ring)
        rw [show k'.1 - j'.1 - 1 = j.1 - i.1 - 1 by rw [hj'_eq, hk'_eq]; ring,
          show j'.1 - i'.1 - 1 = k.1 - j.1 - 1 by rw [hi'_eq, hj'_eq]; ring,
          show k'.1 - i'.1 - 1 = k.1 - i.1 - 1 by rw [hi'_eq, hk'_eq]; ring,
          hp_i', hp_j', hp_k'] at hrev
        linarith

/-- Three-index Chebyshev inequality for `q`-concave sequences: if `i < j < k` in `{n, …, m}` and
`cos(π / max(j - i, k - j)) ≤ q`, then any `q`-concave sequence `p : Set.Icc n m → ℝ` satisfies
`U_{k - j - 1}(q) p_i + U_{j - i - 1}(q) p_k ≤ U_{k - i - 1}(q) p_j`. -/
theorem IsQConcave.eval_U_mul_add_le {q : ℝ} {n m : ℤ} {i j k : Set.Icc n m}
    (hij : i < j) (hjk : j < k)
    (hq : Real.cos (Real.pi / (max (j.1 - i.1) (k.1 - j.1) : ℝ)) ≤ q)
    {p : Set.Icc n m → ℝ} (hp : IsQConcave q p) :
    (Polynomial.Chebyshev.U ℝ (k.1 - j.1 - 1)).eval q * p i +
        (Polynomial.Chebyshev.U ℝ (j.1 - i.1 - 1)).eval q * p k ≤
      (Polynomial.Chebyshev.U ℝ (k.1 - i.1 - 1)).eval q * p j := by
  have hij_z : i.1 < j.1 := hij
  have hjk_z : j.1 < k.1 := hjk
  set ℓ : ℕ := (k.1 - i.1).toNat
  have hℓ_eq : (ℓ : ℤ) = k.1 - i.1 := Int.toNat_of_nonneg (by omega)
  exact eval_U_mul_add_le_aux ℓ (by omega) hij hjk hℓ_eq.symm hq hp

/-- Symmetric Chebyshev inequality for `q`-concave sequences: for any `q`-concave sequence
`p : Set.Icc n m → ℝ`, `i ∈ {n + 1, …, m - 1}`, and `j ∈ {1, …, min (i - n) (m - i)}` with
`cos(π / j) < q`, we have `p_{i - j} + p_{i + j} ≤ 2 T_j(q) p_i`. -/
theorem IsQConcave.sub_add_add_le_two_mul_eval_T {q : ℝ} {n m : ℤ}
    {i : ℤ} (hi : i ∈ Set.Icc (n + 1) (m - 1))
    {j : ℤ} (hj : j ∈ Set.Icc 1 (min (i - n) (m - i)))
    (hq : Real.cos (Real.pi / (j : ℝ)) < q)
    {p : Set.Icc n m → ℝ} (hp : IsQConcave q p) :
    p ⟨i - j, ⟨by have := hi.1; have := hj.1; have := hj.2; omega,
        by have := hi.2; have := hj.1; omega⟩⟩ +
      p ⟨i + j, ⟨by have := hi.1; have := hj.1; omega,
        by have := hi.2; have := hj.1; have := hj.2; omega⟩⟩ ≤
      2 * (Polynomial.Chebyshev.T ℝ j).eval q *
        p ⟨i, ⟨by have := hi.1; omega, by have := hi.2; omega⟩⟩ := by
  let a : Set.Icc n m := ⟨i - j,
    ⟨by have := hi.1; have := hj.1; have := hj.2; omega, by have := hi.2; have := hj.1; omega⟩⟩
  let b : Set.Icc n m := ⟨i, ⟨by have := hi.1; omega, by have := hi.2; omega⟩⟩
  let c : Set.Icc n m := ⟨i + j,
    ⟨by have := hi.1; have := hj.1; omega, by have := hi.2; have := hj.1; have := hj.2; omega⟩⟩
  have hmax : (max (b.1 - a.1) (c.1 - b.1) : ℝ) = (j : ℝ) := by
    have h1 : (b.1 : ℝ) - (a.1 : ℝ) = (j : ℝ) := by dsimp [a, b]; push_cast; ring
    have h2 : (c.1 : ℝ) - (b.1 : ℝ) = (j : ℝ) := by dsimp [b, c]; push_cast; ring
    rw [h1, h2, max_self]
  have hineq := hp.eval_U_mul_add_le (i := a) (j := b) (k := c)
    (Subtype.mk_lt_mk.mpr (by have := hj.1; omega))
    (Subtype.mk_lt_mk.mpr (by have := hj.1; omega)) (by rw [hmax]; exact hq.le)
  rw [show c.1 - b.1 - 1 = j - 1 by dsimp [b, c]; ring,
    show b.1 - a.1 - 1 = j - 1 by dsimp [a, b]; ring,
    show c.1 - a.1 - 1 = 2 * j - 1 by dsimp [a, c]; ring] at hineq
  have hut := eval_U_sub_add_U_add (R := ℝ) (j - 1) j q
  rw [show (j - 1) - j = -1 by ring, show (j - 1) + j = 2 * j - 1 by ring,
    Polynomial.Chebyshev.U_neg_one, Polynomial.eval_zero, zero_add] at hut
  rw [hut] at hineq
  exact le_of_mul_le_mul_left (by linarith : (Polynomial.Chebyshev.U ℝ (j - 1)).eval q *
    (p a + p c) ≤ (Polynomial.Chebyshev.U ℝ (j - 1)).eval q *
      (2 * (Polynomial.Chebyshev.T ℝ j).eval q * p b))
    (eval_U_pos_of_cos_pi_div_lt hj.1 hq)

/-- The `q`-affine secant sequence interpolating `p` at `j` and `k`:
`p_k * (U_{i - j - 1}(q) / U_{k - j - 1}(q)) + p_j * (U_{k - i - 1}(q) / U_{k - j - 1}(q))`. -/
noncomputable def qSecantSeq (q : ℝ) {n m : ℤ} (p : Set.Icc n m → ℝ)
    (j k : Set.Icc n m) (i : Set.Icc n m) : ℝ :=
  p k * ((Polynomial.Chebyshev.U ℝ (i.1 - j.1 - 1)).eval q /
      (Polynomial.Chebyshev.U ℝ (k.1 - j.1 - 1)).eval q) +
    p j * ((Polynomial.Chebyshev.U ℝ (k.1 - i.1 - 1)).eval q /
      (Polynomial.Chebyshev.U ℝ (k.1 - j.1 - 1)).eval q)
/-- Definitional unfolding of `qSecantSeq`. -/
theorem qSecantSeq_def (q : ℝ) {n m : ℤ} (p : Set.Icc n m → ℝ) (j k i : Set.Icc n m) :
    qSecantSeq q p j k i =
      p k * ((Polynomial.Chebyshev.U ℝ (i.1 - j.1 - 1)).eval q /
          (Polynomial.Chebyshev.U ℝ (k.1 - j.1 - 1)).eval q) +
        p j * ((Polynomial.Chebyshev.U ℝ (k.1 - i.1 - 1)).eval q /
          (Polynomial.Chebyshev.U ℝ (k.1 - j.1 - 1)).eval q) := rfl

@[simp, grind =]
theorem qSecantSeq_apply (q : ℝ) {n m : ℤ} (p : Set.Icc n m → ℝ) (j k i : Set.Icc n m) :
    qSecantSeq q p j k i =
      p k * ((Polynomial.Chebyshev.U ℝ (i.1 - j.1 - 1)).eval q /
          (Polynomial.Chebyshev.U ℝ (k.1 - j.1 - 1)).eval q) +
        p j * ((Polynomial.Chebyshev.U ℝ (k.1 - i.1 - 1)).eval q /
          (Polynomial.Chebyshev.U ℝ (k.1 - j.1 - 1)).eval q) := rfl

/-- The secant sequence `qSecantSeq q p j k` is `q`-affine for all `q`, `p`, `j`, and `k`. -/
theorem isQAffine_qSecantSeq (q : ℝ) {n m : ℤ} (p : Set.Icc n m → ℝ)
    (j k : Set.Icc n m) : IsQAffine q (qSecantSeq q p j k) := by
  rw [isQAffine_iff_forall_eq]
  intro i hi
  simp only [qSecantSeq_apply]
  have hu1 := congr_arg (Polynomial.eval q) (Polynomial.Chebyshev.U_add_one ℝ (i - j.1 - 1))
  have hu2 := congr_arg (Polynomial.eval q) (Polynomial.Chebyshev.U_add_one ℝ (k.1 - i - 1))
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X] at hu1 hu2
  rw [show i - 1 - j.1 - 1 = i - j.1 - 1 - 1 by ring,
    show i + 1 - j.1 - 1 = i - j.1 - 1 + 1 by ring,
    show k.1 - (i - 1) - 1 = k.1 - i - 1 + 1 by ring,
    show k.1 - (i + 1) - 1 = k.1 - i - 1 - 1 by ring]
  set d : ℝ := (Polynomial.Chebyshev.U ℝ (k.1 - j.1 - 1)).eval q
  linear_combination (p k / d) * hu1 + (p j / d) * hu2

private lemma eval_U_denom_pos {q : ℝ} {n m : ℤ} {j k : Set.Icc n m} (hjk : j < k)
    (hq : Real.cos (Real.pi / (k.1 - j.1 : ℝ)) < q) :
    0 < (Polynomial.Chebyshev.U ℝ (k.1 - j.1 - 1)).eval q :=
  eval_U_pos_of_cos_pi_div_lt (show (1 : ℤ) ≤ k.1 - j.1 from by
    change j.1 < k.1 at hjk; omega) (by simpa using hq)

/-- For `j < k` in `{n, …, m}` with `cos(π / (k - j)) < q`, the secant sequence
`qSecantSeq q p j k` agrees with `p` at the left node `j`. -/
theorem qSecantSeq_eq_left {q : ℝ} {n m : ℤ} {j k : Set.Icc n m} (hjk : j < k)
    (hq : Real.cos (Real.pi / (k.1 - j.1 : ℝ)) < q) (p : Set.Icc n m → ℝ) :
    qSecantSeq q p j k j = p j := by
  have hpos := eval_U_denom_pos hjk hq
  simp only [qSecantSeq_apply, sub_self, zero_sub, Polynomial.Chebyshev.U_neg_one,
    Polynomial.eval_zero, zero_div, mul_zero, zero_add]
  rw [div_self hpos.ne', mul_one]

/-- For `j < k` in `{n, …, m}` with `cos(π / (k - j)) < q`, the secant sequence
`qSecantSeq q p j k` agrees with `p` at the right node `k`. -/
theorem qSecantSeq_eq_right {q : ℝ} {n m : ℤ} {j k : Set.Icc n m} (hjk : j < k)
    (hq : Real.cos (Real.pi / (k.1 - j.1 : ℝ)) < q) (p : Set.Icc n m → ℝ) :
    qSecantSeq q p j k k = p k := by
  have hpos := eval_U_denom_pos hjk hq
  simp only [qSecantSeq_apply, sub_self, zero_sub, Polynomial.Chebyshev.U_neg_one,
    Polynomial.eval_zero, zero_div, mul_zero, add_zero]
  rw [div_self hpos.ne', mul_one]

/-- Interior secant bound: for `j < i < k` in `{n, …, m}` with `cos(π / (k - j)) < q`, any
`q`-concave sequence `p : Set.Icc n m → ℝ` satisfies `qSecantSeq q p j k i ≤ p i`. -/
theorem qSecantSeq_le_of_mem_Ioo {q : ℝ} {n m : ℤ} {j k : Set.Icc n m} (hjk : j < k)
    (hq : Real.cos (Real.pi / (k.1 - j.1 : ℝ)) < q) {p : Set.Icc n m → ℝ}
    (hp : IsQConcave q p) {i : Set.Icc n m} (hji : j < i) (hik : i < k) :
    qSecantSeq q p j k i ≤ p i := by
  have hpos := eval_U_denom_pos hjk hq
  have hji_z : j.1 < i.1 := hji
  have hik_z : i.1 < k.1 := hik
  have hmax_cast : (max (i.1 - j.1) (k.1 - i.1) : ℝ) =
      ((max (i.1 - j.1) (k.1 - i.1) : ℤ) : ℝ) := by push_cast; rfl
  have hq_sub : Real.cos (Real.pi / (max (i.1 - j.1) (k.1 - i.1) : ℝ)) ≤ q := by
    rw [hmax_cast]
    exact le_trans (cos_pi_div_le_of_le (a := max (i.1 - j.1) (k.1 - i.1)) (b := k.1 - j.1)
      (by omega) (by omega) (by omega)) (by simpa using hq.le)
  have hp_le := hp.eval_U_mul_add_le hji hik hq_sub
  have hr_eq := (isQAffine_qSecantSeq q p j k).eval_U_mul_add_eval_U_mul j i k
  rw [qSecantSeq_eq_left hjk hq p, qSecantSeq_eq_right hjk hq p] at hr_eq
  exact le_of_mul_le_mul_left (by linarith :
    (Polynomial.Chebyshev.U ℝ (k.1 - j.1 - 1)).eval q * qSecantSeq q p j k i ≤
      (Polynomial.Chebyshev.U ℝ (k.1 - j.1 - 1)).eval q * p i) hpos

/-- Left exterior secant bound: for `i < j < k` in `{n, …, m}` with `cos(π / (k - j)) < q` and
`cos(π / max(j - i, k - j)) ≤ q`, any `q`-concave sequence `p : Set.Icc n m → ℝ` satisfies
`p i ≤ qSecantSeq q p j k i`. -/
theorem le_qSecantSeq_of_lt_left {q : ℝ} {n m : ℤ} {j k : Set.Icc n m} (hjk : j < k)
    (hq : Real.cos (Real.pi / (k.1 - j.1 : ℝ)) < q) {p : Set.Icc n m → ℝ}
    (hp : IsQConcave q p) {i : Set.Icc n m} (hij : i < j)
    (hqi : Real.cos (Real.pi / (max (j.1 - i.1) (k.1 - j.1) : ℝ)) ≤ q) :
    p i ≤ qSecantSeq q p j k i := by
  have hpos := eval_U_denom_pos hjk hq
  have hp_le := hp.eval_U_mul_add_le hij hjk hqi
  have hr_eq := (isQAffine_qSecantSeq q p j k).eval_U_mul_add_eval_U_mul i j k
  rw [qSecantSeq_eq_left hjk hq p, qSecantSeq_eq_right hjk hq p] at hr_eq
  exact le_of_mul_le_mul_left (by linarith :
    (Polynomial.Chebyshev.U ℝ (k.1 - j.1 - 1)).eval q * p i ≤
      (Polynomial.Chebyshev.U ℝ (k.1 - j.1 - 1)).eval q * qSecantSeq q p j k i) hpos

/-- Right exterior secant bound: for `j < k < i` in `{n, …, m}` with `cos(π / (k - j)) < q` and
`cos(π / max(k - j, i - k)) ≤ q`, any `q`-concave sequence `p : Set.Icc n m → ℝ` satisfies
`p i ≤ qSecantSeq q p j k i`. -/
theorem le_qSecantSeq_of_gt_right {q : ℝ} {n m : ℤ} {j k : Set.Icc n m} (hjk : j < k)
    (hq : Real.cos (Real.pi / (k.1 - j.1 : ℝ)) < q) {p : Set.Icc n m → ℝ}
    (hp : IsQConcave q p) {i : Set.Icc n m} (hki : k < i)
    (hqi : Real.cos (Real.pi / (max (k.1 - j.1) (i.1 - k.1) : ℝ)) ≤ q) :
    p i ≤ qSecantSeq q p j k i := by
  have hpos := eval_U_denom_pos hjk hq
  have hp_le := hp.eval_U_mul_add_le hjk hki hqi
  have hr_eq := (isQAffine_qSecantSeq q p j k).eval_U_mul_add_eval_U_mul j k i
  rw [qSecantSeq_eq_left hjk hq p, qSecantSeq_eq_right hjk hq p] at hr_eq
  exact le_of_mul_le_mul_left (by linarith :
    (Polynomial.Chebyshev.U ℝ (k.1 - j.1 - 1)).eval q * p i ≤
      (Polynomial.Chebyshev.U ℝ (k.1 - j.1 - 1)).eval q * qSecantSeq q p j k i) hpos

/-- For `j < k` in `{n, …, m}` with `cos(π / (k - j)) < q`,
`n < j → cos(π / max(j - n, k - j)) ≤ q`, and `k < m → cos(π / max(k - j, m - k)) ≤ q`, any
`q`-concave `p : Set.Icc n m → ℝ` satisfies `p i ≤ qSecantSeq q p j k i` for `i < j` or `k < i`,
equality at `i ∈ {j, k}`, and `qSecantSeq q p j k i ≤ p i` for `j < i < k`. -/
theorem IsQConcave.qSecantSeq_comparison {q : ℝ} {n m : ℤ} {j k : Set.Icc n m} (hjk : j < k)
    (hq : Real.cos (Real.pi / (k.1 - j.1 : ℝ)) < q)
    (hq_left : n < j.1 → Real.cos (Real.pi / (max (j.1 - n) (k.1 - j.1) : ℝ)) ≤ q)
    (hq_right : k.1 < m → Real.cos (Real.pi / (max (k.1 - j.1) (m - k.1) : ℝ)) ≤ q)
    {p : Set.Icc n m → ℝ} (hp : IsQConcave q p) :
    ∀ i : Set.Icc n m,
      ((i < j ∨ k < i) → p i ≤ qSecantSeq q p j k i) ∧
        ((i = j ∨ i = k) → qSecantSeq q p j k i = p i) ∧
        ((j < i ∧ i < k) → qSecantSeq q p j k i ≤ p i) := by
  intro i
  refine ⟨?_, ?_, ?_⟩
  · rintro (hij | hki)
    · have hij_z : i.1 < j.1 := hij
      have hjk_z : j.1 < k.1 := hjk
      have hnj : n < j.1 := by have := i.2.1; omega
      have hmax1 : (max (j.1 - i.1) (k.1 - j.1) : ℝ) =
          ((max (j.1 - i.1) (k.1 - j.1) : ℤ) : ℝ) := by push_cast; rfl
      have hmax2 : (max (j.1 - n) (k.1 - j.1) : ℝ) =
          ((max (j.1 - n) (k.1 - j.1) : ℤ) : ℝ) := by push_cast; rfl
      have hqi : Real.cos (Real.pi / (max (j.1 - i.1) (k.1 - j.1) : ℝ)) ≤ q := by
        rw [hmax1]
        have h1 := cos_pi_div_le_of_le (by omega) (by omega)
          (show max (j.1 - i.1) (k.1 - j.1) ≤ max (j.1 - n) (k.1 - j.1) by
            have := i.2.1; omega)
        rw [← hmax2] at h1
        exact le_trans h1 (hq_left hnj)
      exact le_qSecantSeq_of_lt_left hjk hq hp hij hqi
    · have hjk_z : j.1 < k.1 := hjk
      have hki_z : k.1 < i.1 := hki
      have hkm : k.1 < m := by have := i.2.2; omega
      have hmax1 : (max (k.1 - j.1) (i.1 - k.1) : ℝ) =
          ((max (k.1 - j.1) (i.1 - k.1) : ℤ) : ℝ) := by push_cast; rfl
      have hmax2 : (max (k.1 - j.1) (m - k.1) : ℝ) =
          ((max (k.1 - j.1) (m - k.1) : ℤ) : ℝ) := by push_cast; rfl
      have hqi : Real.cos (Real.pi / (max (k.1 - j.1) (i.1 - k.1) : ℝ)) ≤ q := by
        rw [hmax1]
        have h1 := cos_pi_div_le_of_le (by omega) (by omega)
          (show max (k.1 - j.1) (i.1 - k.1) ≤ max (k.1 - j.1) (m - k.1) by
            have := i.2.2; omega)
        rw [← hmax2] at h1
        exact le_trans h1 (hq_right hkm)
      exact le_qSecantSeq_of_gt_right hjk hq hp hki hqi
  · rintro (rfl | rfl)
    · exact qSecantSeq_eq_left hjk hq p
    · exact qSecantSeq_eq_right hjk hq p
  · rintro ⟨hji, hik⟩
    exact qSecantSeq_le_of_mem_Ioo hjk hq hp hji hik

/-- For `2 ≤ m - n`, `j < k` in `{n, …, m}`, `cos(π / (k - j)) < q`, and `cos(π / (m - n - 1)) ≤ q`,
any `q`-concave `p : Set.Icc n m → ℝ` satisfies `p i ≤ qSecantSeq q p j k i` for `i < j` or `k < i`,
equality at `i ∈ {j, k}`, and `qSecantSeq q p j k i ≤ p i` for `j < i < k`. -/
theorem IsQConcave.qSecantSeq_comparison_of_cos_pi_div_le {q : ℝ} {n m : ℤ}
    (hnm : 2 ≤ m - n) {j k : Set.Icc n m} (hjk : j < k)
    (hq : Real.cos (Real.pi / (k.1 - j.1 : ℝ)) < q)
    (hq_unif : Real.cos (Real.pi / (m - n - 1 : ℝ)) ≤ q)
    {p : Set.Icc n m → ℝ} (hp : IsQConcave q p) :
    ∀ i : Set.Icc n m,
      ((i < j ∨ k < i) → p i ≤ qSecantSeq q p j k i) ∧
        ((i = j ∨ i = k) → qSecantSeq q p j k i = p i) ∧
        ((j < i ∧ i < k) → qSecantSeq q p j k i ≤ p i) := by
  have hm1_ge : 1 ≤ m - n - 1 := Int.le_sub_one_of_lt (lt_of_lt_of_le one_lt_two hnm)
  have hjk_z : j.1 < k.1 := hjk
  refine hp.qSecantSeq_comparison hjk hq ?_ ?_
  · intro hnj
    have hmax1 : (max (j.1 - n) (k.1 - j.1) : ℝ) =
        ((max (j.1 - n) (k.1 - j.1) : ℤ) : ℝ) := by push_cast; rfl
    have hm1 : (m - n - 1 : ℝ) = ((m - n - 1 : ℤ) : ℝ) := by push_cast; rfl
    rw [hmax1]
    exact le_trans (cos_pi_div_le_of_le (by omega) hm1_ge
      (by have := k.2.2; omega)) (by rw [← hm1]; exact hq_unif)
  · intro hkm
    have hmax1 : (max (k.1 - j.1) (m - k.1) : ℝ) =
        ((max (k.1 - j.1) (m - k.1) : ℤ) : ℝ) := by push_cast; rfl
    have hm1 : (m - n - 1 : ℝ) = ((m - n - 1 : ℤ) : ℝ) := by push_cast; rfl
    rw [hmax1]
    exact le_trans (cos_pi_div_le_of_le (by omega) hm1_ge
      (by have := j.2.1; omega)) (by rw [← hm1]; exact hq_unif)

/-- The `(1 / 4)`-concave sequence `(1 / 2, -1, -1, 0, 0)` on `{0, 1, 2, 3, 4}`, witnessing failure
of exterior `q`-secant and consecutive-pair `q`-affine majorization below `cos(π / (m - n - 1))`. -/
noncomputable def counterexampleQuarterConcave (i : Set.Icc (0 : ℤ) 4) : ℝ :=
  if i.1 = 0 then 1 / 2 else if i.1 = 1 then -1 else if i.1 = 2 then -1 else 0
/-- Definitional unfolding of `counterexampleQuarterConcave`. -/
theorem counterexampleQuarterConcave_def (i : Set.Icc (0 : ℤ) 4) :
    counterexampleQuarterConcave i =
      if i.1 = 0 then 1 / 2 else if i.1 = 1 then -1 else if i.1 = 2 then -1 else 0 := rfl

@[simp, grind =]
theorem counterexampleQuarterConcave_zero :
    counterexampleQuarterConcave ⟨0, ⟨le_refl 0, by omega⟩⟩ = 1 / 2 := by
  simp [counterexampleQuarterConcave]

@[simp, grind =]
theorem counterexampleQuarterConcave_one :
    counterexampleQuarterConcave ⟨1, ⟨by omega, by omega⟩⟩ = -1 := by
  simp [counterexampleQuarterConcave]

@[simp, grind =]
theorem counterexampleQuarterConcave_two :
    counterexampleQuarterConcave ⟨2, ⟨by omega, by omega⟩⟩ = -1 := by
  simp [counterexampleQuarterConcave]

@[simp, grind =]
theorem counterexampleQuarterConcave_three :
    counterexampleQuarterConcave ⟨3, ⟨by omega, by omega⟩⟩ = 0 := by
  simp [counterexampleQuarterConcave]

@[simp, grind =]
theorem counterexampleQuarterConcave_four :
    counterexampleQuarterConcave ⟨4, ⟨by omega, le_refl 4⟩⟩ = 0 := by
  simp [counterexampleQuarterConcave]

/-- The sequence `counterexampleQuarterConcave` is `(1 / 4)`-concave on `{0, 1, 2, 3, 4}`. -/
theorem isQConcave_counterexampleQuarterConcave :
    IsQConcave (1 / 4) counterexampleQuarterConcave := by
  intro i hi
  have hi_mem : i = 1 ∨ i = 2 ∨ i = 3 := by have := hi.1; have := hi.2; omega
  rcases hi_mem with rfl | rfl | rfl <;>
    simp [counterexampleQuarterConcave] <;> norm_num

/-- At `(j, k, i) = (3, 4, 0)`, the `(1 / 4)`-secant sequence of `counterexampleQuarterConcave`
is strictly smaller than `counterexampleQuarterConcave 0`. -/
theorem qSecantSeq_counterexampleQuarterConcave_lt :
    qSecantSeq (1 / 4) counterexampleQuarterConcave ⟨3, ⟨by omega, by omega⟩⟩
      ⟨4, ⟨by omega, le_refl 4⟩⟩ ⟨0, ⟨le_refl 0, by omega⟩⟩ <
      counterexampleQuarterConcave ⟨0, ⟨le_refl 0, by omega⟩⟩ := by
  simp only [qSecantSeq_apply, counterexampleQuarterConcave_four,
    counterexampleQuarterConcave_three, counterexampleQuarterConcave_zero, zero_mul, add_zero]
  norm_num

/-- On `{0, …, 4}` (`2 ≤ 4 - 0`) with `q = 1 / 4 > 0` and nodes `j = 3 < 4 = k`, the local
threshold `cos(π / (4 - 3)) < 1 / 4` holds and `counterexampleQuarterConcave` is `(1 / 4)`-concave,
yet its `(1 / 4)`-secant sequence through `3` and `4` strictly underestimates it at `i = 0 < 3`. -/
theorem counterexampleQuarterConcave_secant_counterexample :
    (2 : ℤ) ≤ 4 - 0 ∧ (0 : ℝ) < 1 / 4 ∧
      (⟨3, ⟨by omega, by omega⟩⟩ : Set.Icc (0 : ℤ) 4) < ⟨4, ⟨by omega, le_refl 4⟩⟩ ∧
      Real.cos (Real.pi / ((4 : ℤ) - 3 : ℝ)) < 1 / 4 ∧
      IsQConcave (1 / 4) counterexampleQuarterConcave ∧
      qSecantSeq (1 / 4) counterexampleQuarterConcave ⟨3, ⟨by omega, by omega⟩⟩
        ⟨4, ⟨by omega, le_refl 4⟩⟩ ⟨0, ⟨le_refl 0, by omega⟩⟩ <
        counterexampleQuarterConcave ⟨0, ⟨le_refl 0, by omega⟩⟩ := by
  refine ⟨by omega, by norm_num, show (3 : ℤ) < 4 by omega, ?_,
    isQConcave_counterexampleQuarterConcave, qSecantSeq_counterexampleQuarterConcave_lt⟩
  norm_num

/-- For any `q : ℝ`, if every `j ∈ {n, …, m - 1}` admits a `q`-affine majorant `r ≥ p` agreeing
with `p` at `j` and `j + 1`, then `p` is `q`-concave. -/
theorem isQConcave_of_forall_exists_qAffine_ge {q : ℝ} {n m : ℤ} {p : Set.Icc n m → ℝ}
    (h : ∀ (j : ℤ) (hj : j ∈ Set.Icc n (m - 1)),
      ∃ r : Set.Icc n m → ℝ, IsQAffine q r ∧
        p ⟨j, ⟨by have := hj.1; omega, by have := hj.2; omega⟩⟩ =
          r ⟨j, ⟨by have := hj.1; omega, by have := hj.2; omega⟩⟩ ∧
        p ⟨j + 1, ⟨by have := hj.1; omega, by have := hj.2; omega⟩⟩ =
          r ⟨j + 1, ⟨by have := hj.1; omega, by have := hj.2; omega⟩⟩ ∧
        ∀ i, p i ≤ r i) :
    IsQConcave q p := by
  classical
  by_cases hnm : 2 ≤ m - n
  · have hne : (Finset.univ : Finset (Set.Icc n (m - 1))).Nonempty :=
      ⟨⟨n, ⟨le_rfl, by omega⟩⟩, Finset.mem_univ _⟩
    let r : Set.Icc n (m - 1) → Set.Icc n m → ℝ := fun j ↦ (h j.1 j.2).choose
    have hp_eq : p = Finset.univ.inf' hne r := by
      ext i
      rw [Finset.inf'_apply]
      apply le_antisymm
      · exact (Finset.le_inf'_iff _ _).mpr fun j _ ↦ (h j.1 j.2).choose_spec.2.2.2 i
      · by_cases him : i.1 ≤ m - 1
        · let j : Set.Icc n (m - 1) := ⟨i.1, ⟨i.2.1, him⟩⟩
          have hle := Finset.inf'_le (fun j ↦ r j i) (Finset.mem_univ j)
          linarith [(h j.1 j.2).choose_spec.2.1]
        · have him_eq : i.1 = m := by have := i.2.2; omega
          let j : Set.Icc n (m - 1) := ⟨m - 1, ⟨by omega, le_rfl⟩⟩
          have hle := Finset.inf'_le (fun j ↦ r j i) (Finset.mem_univ j)
          have h1 := (h j.1 j.2).choose_spec.2.2.1
          have hi_sub : r j i = r j ⟨j.1 + 1, ⟨by have := j.2.1; omega,
              by have := j.2.2; omega⟩⟩ := congr_arg (r j) (Subtype.ext (by dsimp [j]; omega))
          have hpi_sub : p i = p ⟨j.1 + 1, ⟨by have := j.2.1; omega,
              by have := j.2.2; omega⟩⟩ := congr_arg p (Subtype.ext (by dsimp [j]; omega))
          linarith
    rw [hp_eq]
    exact isQConcave_finset_inf'_of_isQAffine hne fun j _ ↦ (h j.1 j.2).choose_spec.1
  · intro i hi; exfalso; have := hi.1; have := hi.2; omega

private lemma le_qSecantSeq_succ {q : ℝ} {n m : ℤ} (hnm : 2 ≤ m - n)
    (hq : Real.cos (Real.pi / (m - n - 1 : ℝ)) ≤ q) {p : Set.Icc n m → ℝ}
    (hp : IsQConcave q p) (j : Set.Icc n (m - 1)) (i : Set.Icc n m) :
    p i ≤ qSecantSeq q p ⟨j.1, ⟨by have := j.2.1; omega, by have := j.2.2; omega⟩⟩
      ⟨j.1 + 1, ⟨by have := j.2.1; omega, by have := j.2.2; omega⟩⟩ i := by
  have hm1_ge : 1 ≤ m - n - 1 := Int.le_sub_one_of_lt (lt_of_lt_of_le one_lt_two hnm)
  let jpt : Set.Icc n m := ⟨j.1, ⟨by have := j.2.1; omega, by have := j.2.2; omega⟩⟩
  let kpt : Set.Icc n m := ⟨j.1 + 1, ⟨by have := j.2.1; omega, by have := j.2.2; omega⟩⟩
  have hjk' : jpt < kpt := Subtype.mk_lt_mk.mpr (by omega)
  have hm1 : (m - n - 1 : ℝ) = ((m - n - 1 : ℤ) : ℝ) := by push_cast; rfl
  have hi_cases : i.1 < j.1 ∨ i.1 = j.1 ∨ i.1 = j.1 + 1 ∨ j.1 + 1 < i.1 := by omega
  rcases hi_cases with hij | hij | hij | hki
  · have hmax : (max (jpt.1 - i.1) (kpt.1 - jpt.1) : ℝ) =
        ((max (j.1 - i.1) 1 : ℤ) : ℝ) := by dsimp [jpt, kpt]; push_cast; ring_nf
    have hqi : Real.cos (Real.pi / (max (jpt.1 - i.1) (kpt.1 - jpt.1) : ℝ)) ≤ q := by
      rw [hmax]
      exact le_trans (cos_pi_div_le_of_le (by omega) hm1_ge
        (by have := i.2.1; have := j.2.2; omega)) (by rw [← hm1]; exact hq)
    have hp_le := hp.eval_U_mul_add_le (Subtype.mk_lt_mk.mpr hij) hjk' hqi
    rw [show kpt.1 - jpt.1 - 1 = 0 by dsimp [jpt, kpt]; ring, Polynomial.Chebyshev.U_zero,
      Polynomial.eval_one, one_mul, show kpt.1 - i.1 - 1 = j.1 - i.1 by dsimp [kpt]; ring] at hp_le
    have hneg : (Polynomial.Chebyshev.U ℝ (i.1 - j.1 - 1)).eval q =
        -(Polynomial.Chebyshev.U ℝ (j.1 - i.1 - 1)).eval q := by
      rw [show i.1 - j.1 - 1 = -(j.1 - i.1 - 1) - 2 by ring]
      simpa only [Polynomial.eval_neg] using
        congr_arg (Polynomial.eval q) (Polynomial.Chebyshev.U_neg_sub_two ℝ (j.1 - i.1 - 1))
    simp only [qSecantSeq_apply, show j.1 + 1 - j.1 - 1 = (0 : ℤ) by ring,
      Polynomial.Chebyshev.U_zero, Polynomial.eval_one, div_one,
      show j.1 + 1 - i.1 - 1 = j.1 - i.1 by ring, hneg]
    linarith
  · have hij' : i = jpt := Subtype.ext hij
    subst hij'; dsimp [jpt, kpt]; simp
  · have hij' : i = kpt := Subtype.ext hij
    subst hij'; dsimp [jpt, kpt]; simp
  · have hmax : (max (kpt.1 - jpt.1) (i.1 - kpt.1) : ℝ) =
        ((max 1 (i.1 - (j.1 + 1)) : ℤ) : ℝ) := by dsimp [jpt, kpt]; push_cast; ring_nf
    have hqi : Real.cos (Real.pi / (max (kpt.1 - jpt.1) (i.1 - kpt.1) : ℝ)) ≤ q := by
      rw [hmax]
      exact le_trans (cos_pi_div_le_of_le (by omega) hm1_ge
        (by have := i.2.2; have := j.2.1; omega)) (by rw [← hm1]; exact hq)
    have hp_le := hp.eval_U_mul_add_le hjk' (Subtype.mk_lt_mk.mpr hki) hqi
    rw [show kpt.1 - jpt.1 - 1 = 0 by dsimp [jpt, kpt]; ring, Polynomial.Chebyshev.U_zero,
      Polynomial.eval_one, one_mul,
      show i.1 - kpt.1 - 1 = i.1 - j.1 - 2 by dsimp [kpt]; ring,
      show i.1 - jpt.1 - 1 = i.1 - j.1 - 1 by dsimp [jpt]] at hp_le
    have hneg : (Polynomial.Chebyshev.U ℝ (j.1 + 1 - i.1 - 1)).eval q =
        -(Polynomial.Chebyshev.U ℝ (i.1 - j.1 - 2)).eval q := by
      rw [show j.1 + 1 - i.1 - 1 = -(i.1 - j.1 - 2) - 2 by ring]
      simpa only [Polynomial.eval_neg] using
        congr_arg (Polynomial.eval q) (Polynomial.Chebyshev.U_neg_sub_two ℝ (i.1 - j.1 - 2))
    simp only [qSecantSeq_apply, show j.1 + 1 - j.1 - 1 = (0 : ℤ) by ring,
      Polynomial.Chebyshev.U_zero, Polynomial.eval_one, div_one, hneg]
    linarith

/-- When `2 ≤ m - n` and `cos(π / (m - n - 1)) ≤ q`, a sequence `p : Set.Icc n m → ℝ` is
`q`-concave if and only if for every `j ∈ {n, …, m - 1}` there exists a `q`-affine majorant
`r ≥ p` agreeing with `p` at `j` and `j + 1`. -/
theorem isQConcave_iff_forall_exists_qAffine_ge {q : ℝ} {n m : ℤ} (hnm : 2 ≤ m - n)
    (hq : Real.cos (Real.pi / (m - n - 1 : ℝ)) ≤ q) (p : Set.Icc n m → ℝ) :
    IsQConcave q p ↔
      ∀ (j : ℤ) (hj : j ∈ Set.Icc n (m - 1)),
        ∃ r : Set.Icc n m → ℝ, IsQAffine q r ∧
          p ⟨j, ⟨by have := hj.1; omega, by have := hj.2; omega⟩⟩ =
            r ⟨j, ⟨by have := hj.1; omega, by have := hj.2; omega⟩⟩ ∧
          p ⟨j + 1, ⟨by have := hj.1; omega, by have := hj.2; omega⟩⟩ =
            r ⟨j + 1, ⟨by have := hj.1; omega, by have := hj.2; omega⟩⟩ ∧
          ∀ i, p i ≤ r i := by
  refine ⟨fun hp j hj ↦ ?_, isQConcave_of_forall_exists_qAffine_ge⟩
  let jpt : Set.Icc n m := ⟨j, ⟨by have := hj.1; omega, by have := hj.2; omega⟩⟩
  let kpt : Set.Icc n m := ⟨j + 1, ⟨by have := hj.1; omega, by have := hj.2; omega⟩⟩
  exact ⟨qSecantSeq q p jpt kpt, isQAffine_qSecantSeq q p jpt kpt,
    by simp [qSecantSeq_apply, jpt, kpt], by simp [qSecantSeq_apply, jpt, kpt],
    le_qSecantSeq_succ hnm hq hp ⟨j, hj⟩⟩

/-- Explicit pointwise-minimum representation of a `q`-concave sequence (under `2 ≤ m - n` and
`cos(π / (m - n - 1)) ≤ q`) using the `q`-affine secant sequences at consecutive pairs
`(j, j + 1)`. -/
theorem IsQConcave.eq_finset_inf'_qSecantSeq {q : ℝ} {n m : ℤ} (hnm : 2 ≤ m - n)
    (hq : Real.cos (Real.pi / (m - n - 1 : ℝ)) ≤ q) {p : Set.Icc n m → ℝ}
    (hp : IsQConcave q p) :
    p = (Finset.univ : Finset (Set.Icc n (m - 1))).inf'
      ⟨⟨n, ⟨le_rfl, by omega⟩⟩, Finset.mem_univ _⟩
      (fun j ↦ qSecantSeq q p ⟨j.1, ⟨by have := j.2.1; omega, by have := j.2.2; omega⟩⟩
        ⟨j.1 + 1, ⟨by have := j.2.1; omega, by have := j.2.2; omega⟩⟩) := by
  let hne : (Finset.univ : Finset (Set.Icc n (m - 1))).Nonempty :=
    ⟨⟨n, ⟨le_rfl, by omega⟩⟩, Finset.mem_univ _⟩
  let r : Set.Icc n (m - 1) → Set.Icc n m → ℝ := fun j ↦
    qSecantSeq q p ⟨j.1, ⟨by have := j.2.1; omega, by have := j.2.2; omega⟩⟩
      ⟨j.1 + 1, ⟨by have := j.2.1; omega, by have := j.2.2; omega⟩⟩
  ext i
  change p i = (Finset.univ.inf' hne r) i
  rw [Finset.inf'_apply]
  apply le_antisymm
  · exact (Finset.le_inf'_iff _ _).mpr fun j _ ↦ le_qSecantSeq_succ hnm hq hp j i
  · by_cases him : i.1 ≤ m - 1
    · let j : Set.Icc n (m - 1) := ⟨i.1, ⟨i.2.1, him⟩⟩
      have hle := Finset.inf'_le (fun j ↦ r j i) (Finset.mem_univ j)
      have hjeq : r j i = p i := by dsimp [r]; simp [j]
      linarith
    · have him_eq : i.1 = m := by have := i.2.2; omega
      let j : Set.Icc n (m - 1) := ⟨m - 1, ⟨by omega, le_rfl⟩⟩
      have hle := Finset.inf'_le (fun j ↦ r j i) (Finset.mem_univ j)
      have hjeq : r j i = p i := by
        dsimp [r]
        simp [j, him_eq, show (⟨m, _⟩ : Set.Icc n m) = i from Subtype.ext him_eq.symm]
      linarith

/-- Under `2 ≤ m - n` and `cos(π / (m - n - 1)) ≤ q`, every `q`-concave sequence
`p : Set.Icc n m → ℝ` is the pointwise minimum of a family of `q`-affine sequences indexed by
`Set.Icc n (m - 1)`. -/
theorem IsQConcave.exists_eq_finset_inf'_qAffine {q : ℝ} {n m : ℤ} (hnm : 2 ≤ m - n)
    (hq : Real.cos (Real.pi / (m - n - 1 : ℝ)) ≤ q) {p : Set.Icc n m → ℝ}
    (hp : IsQConcave q p) :
    ∃ r : Set.Icc n (m - 1) → Set.Icc n m → ℝ,
      (∀ j, IsQAffine q (r j)) ∧
        p = (Finset.univ : Finset (Set.Icc n (m - 1))).inf'
          ⟨⟨n, ⟨le_rfl, by omega⟩⟩, Finset.mem_univ _⟩ r :=
  ⟨fun j ↦ qSecantSeq q p ⟨j.1, ⟨by have := j.2.1; omega, by have := j.2.2; omega⟩⟩
      ⟨j.1 + 1, ⟨by have := j.2.1; omega, by have := j.2.2; omega⟩⟩,
    fun j ↦ isQAffine_qSecantSeq q p _ _,
    hp.eq_finset_inf'_qSecantSeq hnm hq⟩

/-- The `(1 / 4)`-concave sequence `counterexampleQuarterConcave` on `{0, …, 4}` admits no family of
`(1 / 4)`-affine majorants matching it on every consecutive pair `(j, j + 1)` (`j ∈ {0, …, 3}`). -/
theorem counterexampleQuarterConcave_not_forall_exists_qAffine_ge :
    ¬ (∀ (j : ℤ) (hj : j ∈ Set.Icc (0 : ℤ) (4 - 1)),
      ∃ r : Set.Icc (0 : ℤ) 4 → ℝ, IsQAffine (1 / 4) r ∧
        counterexampleQuarterConcave ⟨j, ⟨by have := hj.1; omega, by have := hj.2; omega⟩⟩ =
          r ⟨j, ⟨by have := hj.1; omega, by have := hj.2; omega⟩⟩ ∧
        counterexampleQuarterConcave ⟨j + 1, ⟨by have := hj.1; omega, by have := hj.2; omega⟩⟩ =
          r ⟨j + 1, ⟨by have := hj.1; omega, by have := hj.2; omega⟩⟩ ∧
        ∀ i, counterexampleQuarterConcave i ≤ r i) := by
  intro h
  obtain ⟨r, hr_aff, hr3, hr4, hr_ge⟩ := h 3 ⟨by omega, by omega⟩
  rw [counterexampleQuarterConcave_three] at hr3
  simp only [Int.reduceAdd] at hr4
  rw [counterexampleQuarterConcave_four] at hr4
  have hrec := (isQAffine_iff_forall_eq (1 / 4) r).mp hr_aff
  have h3 := hrec 3 ⟨by omega, by omega⟩
  have h2 := hrec 2 ⟨by omega, by omega⟩
  have h1 := hrec 1 ⟨by omega, by omega⟩
  have hr2 : r ⟨2, ⟨by omega, by omega⟩⟩ = 0 := by linarith
  have hr1 : r ⟨1, ⟨by omega, by omega⟩⟩ = 0 := by linarith
  have hr0 : r ⟨0, ⟨le_refl 0, by omega⟩⟩ = 0 := by linarith
  have hle0 := hr_ge ⟨0, ⟨le_refl 0, by omega⟩⟩
  rw [counterexampleQuarterConcave_zero, hr0] at hle0
  norm_num at hle0

end Papers.arxiv_2112_10197
