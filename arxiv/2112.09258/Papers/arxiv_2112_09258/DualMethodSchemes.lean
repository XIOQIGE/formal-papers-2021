module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Pavel B. Dubovski and Jeffrey Slepoi,
"Dual Approach as Empirical Reliability for Fractional Differential Equations",
arXiv:2112.09258 (v1), https://arxiv.org/abs/2112.09258 (published in Journal of Physics:
Conference Series 2099 (2021) 012004, DOI: 10.1088/174206596/2099/1/012004).
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2112_09258.Defs
public import Papers.arxiv_2112_09258.FiniteDifferenceBounds
public import Papers.arxiv_2112_09258.RepresentationsAndQuadrature

import Mathlib.Analysis.Calculus.Taylor

/-!
# Discrete Dual-Approach Schemes and Reliability Criterion

Formalizes the grid-vector finite-difference stencil operators, discrete Caputo fractional
derivative operators for the substitution and integration-by-parts methods, discrete quasilinear
systems, and dual-approach empirical reliability criterion from Sections 1, 4.1, 4.2, and 5 of
Pavel B. Dubovski and Jeffrey Slepoi, *Dual Approach as Empirical Reliability for Fractional
Differential Equations* (`arXiv:2112.09258v1`):

- **Discrete grid stencil operators (`U : Fin (N + 1) → ℝ`)**:
  - First-derivative stencils `gridForwardDiff1`, `gridCentralDiff1`, `gridBackwardDiff1`, and
    composite vector `discreteFirstDerivSubst` (Section 4.1, eqs.,,).
  - Second-derivative stencils `gridForwardDiff2`, `gridCentralDiff2`, `gridBackwardDiff2`, and
    composite vector `discreteSecondDerivByParts` (Section 4.2, eqs.,,).
  - Exact sampling bridges to `forwardDiff1ThreePt`, `centralDiff1FivePt`, `backwardDiff1ThreePt`,
    `forwardDiff2FourPt`, `centralDiff2FivePt`, `backwardDiff2FourPt`, and uniform $O(h^2)$
    truncation bounds `abs_discreteFirstDerivSubst_sub_deriv_le` and
    `abs_discreteSecondDerivByParts_sub_iteratedDeriv_two_le`.
- **Discrete Caputo fractional operators**:
  - `discreteCaputoSubstFirstOrder` ($0 < \alpha < 1$, Section 4.1),
  - `discreteCaputoSubstSecondOrder` ($1 < \alpha < 2$, Section 4.1),
  - `discreteCaputoByPartsFirstOrder` ($0 < \alpha < 1$, Section 4.2).
- **Discrete quasilinear residuals, dual reliability criterion, and consistency**:
  - `discreteQLSubstResidualFirstOrder`, `discreteQLByPartsResidualFirstOrder`,
    `discreteSecondOrderInitDerivResidual`, and `IsDualReliableOnGrid` (Sections 1, 4.1, 4.2, 5).
  - Perturbation bounds `abs_discreteCaputoSubstFirstOrder_sub_substCaputoApprox_le` and
    `abs_discreteCaputoByPartsFirstOrder_sub_ibpCaputoApprox_le`, endpoint convergence theorems
    `tendsto_discreteCaputoSubstFirstOrder_endpoint` and
    `tendsto_discreteCaputoByPartsFirstOrder_endpoint`, and asymptotic dual reliability
    `isDualReliableOnGrid_of_smooth_solution` on smooth exact solutions.

## Source correspondence

* `Dubovski-Slepoi.Reliability_-_Copy.tex` (`arXiv:2112.09258v1`):
  - Section 4.1 (`\label{DiscrSubst}`, lines 185–207):
    `gridForwardDiff1`, `gridCentralDiff1`, `gridBackwardDiff1`, `discreteFirstDerivSubst`,
    `discreteCaputoSubstFirstOrder`, `discreteCaputoSubstSecondOrder`,
    `discreteQLSubstResidualFirstOrder`, `discreteSecondOrderInitDerivResidual`.
  - Section 4.2 (`\label{DiscrByParts}`,
    lines 208–221): `gridForwardDiff2`, `gridCentralDiff2`, `gridBackwardDiff2`,
    `discreteSecondDerivByParts`, `discreteCaputoByPartsFirstOrder`,
    `discreteQLByPartsResidualFirstOrder`.
  - Sections 1 & 5 (lines 101, 260–316): `IsDualReliableOnGrid`,
    `tendsto_discreteCaputoSubstFirstOrder_endpoint`,
    `tendsto_discreteCaputoByPartsFirstOrder_endpoint`,
    `isDualReliableOnGrid_of_smooth_solution`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Papers.arxiv_2112_09258

private lemma dite_of_true {α : Sort*} {P : Prop} [Decidable P] {t : P → α} {e : ¬ P → α}
    (h : P) : dite P t e = t h := by
  split_ifs; rfl

private lemma abs_lin3_le (a b c : ℝ) : |-5 * a + 4 * b - c| ≤ 5 * |a| + 4 * |b| + |c| := by
  have h1 := abs_sub (-5 * a + 4 * b) c
  have h2 := abs_add_le (-5 * a) (4 * b)
  rw [abs_mul, abs_mul, show |-5| = (5 : ℝ) by norm_num, show |(4 : ℝ)| = 4 by norm_num] at h2
  linarith

private lemma abs_lin4_le (a b c d : ℝ) :
    |-a + 16 * b + 16 * c - d| ≤ |a| + 16 * |b| + 16 * |c| + |d| := by
  have h1 := abs_sub (-a + 16 * b + 16 * c) d
  have h2 := abs_add_le (-a + 16 * b) (16 * c)
  have h3 := abs_add_le (-a) (16 * b)
  rw [abs_neg] at h3
  rw [abs_mul] at h2 h3; norm_num at h2 h3; linarith

/-! ### 1. Discrete Grid Stencil Operators (`U : Fin (N + 1) → ℝ`) -/

/-- Three-point forward first-difference stencil on a grid vector `U : Fin (N + 1) → ℝ` with
step `h` at index `k` (`k + 2 ≤ N`). -/
noncomputable def gridForwardDiff1 {N : ℕ} (U : Fin (N + 1) → ℝ) (h : ℝ) (k : ℕ) : ℝ :=
  if hk : k + 2 ≤ N then
    (-3 * U ⟨k, by omega⟩ + 4 * U ⟨k + 1, by omega⟩ - U ⟨k + 2, by omega⟩) / (2 * h)
  else 0

/-- Definitional unfolding of `Papers.arxiv_2112_09258.gridForwardDiff1`. -/
lemma gridForwardDiff1_def {N : ℕ} (U : Fin (N + 1) → ℝ) (h : ℝ) (k : ℕ) :
    gridForwardDiff1 U h k =
      if hk : k + 2 ≤ N then
        (-3 * U ⟨k, by omega⟩ + 4 * U ⟨k + 1, by omega⟩ - U ⟨k + 2, by omega⟩) / (2 * h)
      else 0 := rfl

/-- Five-point central first-difference stencil on a grid vector `U : Fin (N + 1) → ℝ` with
step `h` at index `k` (`2 ≤ k ∧ k + 2 ≤ N`). -/
noncomputable def gridCentralDiff1 {N : ℕ} (U : Fin (N + 1) → ℝ) (h : ℝ) (k : ℕ) : ℝ :=
  if hk : 2 ≤ k ∧ k + 2 ≤ N then
    (-U ⟨k + 2, by omega⟩ + 8 * U ⟨k + 1, by omega⟩ -
      8 * U ⟨k - 1, by omega⟩ + U ⟨k - 2, by omega⟩) / (12 * h)
  else 0

/-- Definitional unfolding of `Papers.arxiv_2112_09258.gridCentralDiff1`. -/
lemma gridCentralDiff1_def {N : ℕ} (U : Fin (N + 1) → ℝ) (h : ℝ) (k : ℕ) :
    gridCentralDiff1 U h k =
      if hk : 2 ≤ k ∧ k + 2 ≤ N then
        (-U ⟨k + 2, by omega⟩ + 8 * U ⟨k + 1, by omega⟩ -
          8 * U ⟨k - 1, by omega⟩ + U ⟨k - 2, by omega⟩) / (12 * h)
      else 0 := rfl

/-- Three-point backward first-difference stencil on a grid vector `U : Fin (N + 1) → ℝ` with
step `h` at index `k` (`2 ≤ k ∧ k ≤ N`). -/
noncomputable def gridBackwardDiff1 {N : ℕ} (U : Fin (N + 1) → ℝ) (h : ℝ) (k : ℕ) : ℝ :=
  if hk : 2 ≤ k ∧ k ≤ N then
    (3 * U ⟨k, by omega⟩ - 4 * U ⟨k - 1, by omega⟩ + U ⟨k - 2, by omega⟩) / (2 * h)
  else 0

/-- Definitional unfolding of `Papers.arxiv_2112_09258.gridBackwardDiff1`. -/
lemma gridBackwardDiff1_def {N : ℕ} (U : Fin (N + 1) → ℝ) (h : ℝ) (k : ℕ) :
    gridBackwardDiff1 U h k =
      if hk : 2 ≤ k ∧ k ≤ N then
        (3 * U ⟨k, by omega⟩ - 4 * U ⟨k - 1, by omega⟩ + U ⟨k - 2, by omega⟩) / (2 * h)
      else 0 := rfl

/-- Composite discrete first-derivative vector for Section 4.1: uses `gridForwardDiff1` for
`k < 2`, `gridCentralDiff1` for `2 ≤ k ∧ k + 2 ≤ N`, and `gridBackwardDiff1` for
`N < k + 2 ∧ k ≤ N`. -/
noncomputable def discreteFirstDerivSubst {N : ℕ} (U : Fin (N + 1) → ℝ) (h : ℝ) (k : ℕ) : ℝ :=
  if k < 2 then gridForwardDiff1 U h k
  else if k + 2 ≤ N then gridCentralDiff1 U h k
  else if k ≤ N then gridBackwardDiff1 U h k
  else 0

/-- Definitional unfolding of `Papers.arxiv_2112_09258.discreteFirstDerivSubst`. -/
lemma discreteFirstDerivSubst_def {N : ℕ} (U : Fin (N + 1) → ℝ) (h : ℝ) (k : ℕ) :
    discreteFirstDerivSubst U h k =
      if k < 2 then gridForwardDiff1 U h k
      else if k + 2 ≤ N then gridCentralDiff1 U h k
      else if k ≤ N then gridBackwardDiff1 U h k
      else 0 := rfl

/-- Four-point forward second-difference stencil on a grid vector `U : Fin (N + 1) → ℝ` with
step `h` at index `k` (`k + 3 ≤ N`). -/
noncomputable def gridForwardDiff2 {N : ℕ} (U : Fin (N + 1) → ℝ) (h : ℝ) (k : ℕ) : ℝ :=
  if hk : k + 3 ≤ N then
    (2 * U ⟨k, by omega⟩ - 5 * U ⟨k + 1, by omega⟩ +
      4 * U ⟨k + 2, by omega⟩ - U ⟨k + 3, by omega⟩) / h ^ 2
  else 0

/-- Definitional unfolding of `Papers.arxiv_2112_09258.gridForwardDiff2`. -/
lemma gridForwardDiff2_def {N : ℕ} (U : Fin (N + 1) → ℝ) (h : ℝ) (k : ℕ) :
    gridForwardDiff2 U h k =
      if hk : k + 3 ≤ N then
        (2 * U ⟨k, by omega⟩ - 5 * U ⟨k + 1, by omega⟩ +
          4 * U ⟨k + 2, by omega⟩ - U ⟨k + 3, by omega⟩) / h ^ 2
      else 0 := rfl

/-- Five-point central second-difference stencil on a grid vector `U : Fin (N + 1) → ℝ` with
step `h` at index `k` (`2 ≤ k ∧ k + 2 ≤ N`). -/
noncomputable def gridCentralDiff2 {N : ℕ} (U : Fin (N + 1) → ℝ) (h : ℝ) (k : ℕ) : ℝ :=
  if hk : 2 ≤ k ∧ k + 2 ≤ N then
    (-U ⟨k - 2, by omega⟩ + 16 * U ⟨k - 1, by omega⟩ - 30 * U ⟨k, by omega⟩ +
      16 * U ⟨k + 1, by omega⟩ - U ⟨k + 2, by omega⟩) / (12 * h ^ 2)
  else 0

/-- Definitional unfolding of `Papers.arxiv_2112_09258.gridCentralDiff2`. -/
lemma gridCentralDiff2_def {N : ℕ} (U : Fin (N + 1) → ℝ) (h : ℝ) (k : ℕ) :
    gridCentralDiff2 U h k =
      if hk : 2 ≤ k ∧ k + 2 ≤ N then
        (-U ⟨k - 2, by omega⟩ + 16 * U ⟨k - 1, by omega⟩ - 30 * U ⟨k, by omega⟩ +
          16 * U ⟨k + 1, by omega⟩ - U ⟨k + 2, by omega⟩) / (12 * h ^ 2)
      else 0 := rfl

/-- Four-point backward second-difference stencil on a grid vector `U : Fin (N + 1) → ℝ` with
step `h` at index `k` (`3 ≤ k ∧ k ≤ N`). -/
noncomputable def gridBackwardDiff2 {N : ℕ} (U : Fin (N + 1) → ℝ) (h : ℝ) (k : ℕ) : ℝ :=
  if hk : 3 ≤ k ∧ k ≤ N then
    (2 * U ⟨k, by omega⟩ - 5 * U ⟨k - 1, by omega⟩ +
      4 * U ⟨k - 2, by omega⟩ - U ⟨k - 3, by omega⟩) / h ^ 2
  else 0

/-- Definitional unfolding of `Papers.arxiv_2112_09258.gridBackwardDiff2`. -/
lemma gridBackwardDiff2_def {N : ℕ} (U : Fin (N + 1) → ℝ) (h : ℝ) (k : ℕ) :
    gridBackwardDiff2 U h k =
      if hk : 3 ≤ k ∧ k ≤ N then
        (2 * U ⟨k, by omega⟩ - 5 * U ⟨k - 1, by omega⟩ +
          4 * U ⟨k - 2, by omega⟩ - U ⟨k - 3, by omega⟩) / h ^ 2
      else 0 := rfl

/-- Composite discrete second-derivative vector for Section 4.2: uses `gridForwardDiff2` for
`k < 2`, `gridCentralDiff2` for `2 ≤ k ∧ k + 2 ≤ N`, and `gridBackwardDiff2` for
`N < k + 2 ∧ k ≤ N`. -/
noncomputable def discreteSecondDerivByParts {N : ℕ} (U : Fin (N + 1) → ℝ) (h : ℝ) (k : ℕ) : ℝ :=
  if k < 2 then gridForwardDiff2 U h k
  else if k + 2 ≤ N then gridCentralDiff2 U h k
  else if k ≤ N then gridBackwardDiff2 U h k
  else 0

/-- Definitional unfolding of `Papers.arxiv_2112_09258.discreteSecondDerivByParts`. -/
lemma discreteSecondDerivByParts_def {N : ℕ} (U : Fin (N + 1) → ℝ) (h : ℝ) (k : ℕ) :
    discreteSecondDerivByParts U h k =
      if k < 2 then gridForwardDiff2 U h k
      else if k + 2 ≤ N then gridCentralDiff2 U h k
      else if k ≤ N then gridBackwardDiff2 U h k
      else 0 := rfl

/-! ### 2. Sampling Bridges to Continuous Stencils and Uniform Truncation Bounds -/

/-- On a sampled grid `i ↦ u ((i : ℕ) * h)` with `k + 2 ≤ N`, `gridForwardDiff1` matches
`forwardDiff1ThreePt u h ((k : ℝ) * h)`. -/
theorem gridForwardDiff1_sample {N : ℕ} (u : ℝ → ℝ) (h : ℝ) {k : ℕ} (hk : k + 2 ≤ N) :
    gridForwardDiff1 (fun i : Fin (N + 1) ↦ u ((i : ℕ) * h)) h k =
      forwardDiff1ThreePt u h ((k : ℝ) * h) := by
  rw [gridForwardDiff1_def, dite_of_true hk, forwardDiff1ThreePt_def]
  dsimp only
  rw [show ((k + 1 : ℕ) : ℝ) * h = (k : ℝ) * h + h by push_cast; ring,
    show ((k + 2 : ℕ) : ℝ) * h = (k : ℝ) * h + 2 * h by push_cast; ring]

/-- On a sampled grid `i ↦ u ((i : ℕ) * h)` with `2 ≤ k` and `k + 2 ≤ N`, `gridCentralDiff1`
matches `centralDiff1FivePt u h ((k : ℝ) * h)`. -/
theorem gridCentralDiff1_sample {N : ℕ} (u : ℝ → ℝ) (h : ℝ) {k : ℕ}
    (hk1 : 2 ≤ k) (hk2 : k + 2 ≤ N) :
    gridCentralDiff1 (fun i : Fin (N + 1) ↦ u ((i : ℕ) * h)) h k =
      centralDiff1FivePt u h ((k : ℝ) * h) := by
  rw [gridCentralDiff1_def, dite_of_true ⟨hk1, hk2⟩, centralDiff1FivePt_def]
  dsimp only
  have h1 : ((k - 1 : ℕ) : ℝ) * h = (k : ℝ) * h - h := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; ring
  have h2 : ((k - 2 : ℕ) : ℝ) * h = (k : ℝ) * h - 2 * h := by
    rw [Nat.cast_sub hk1]; norm_num; ring
  rw [show ((k + 1 : ℕ) : ℝ) * h = (k : ℝ) * h + h by push_cast; ring,
    show ((k + 2 : ℕ) : ℝ) * h = (k : ℝ) * h + 2 * h by push_cast; ring, h1, h2]

/-- On a sampled grid `i ↦ u ((i : ℕ) * h)` with `2 ≤ k ≤ N`, `gridBackwardDiff1` matches
`backwardDiff1ThreePt u h ((k : ℝ) * h)`. -/
theorem gridBackwardDiff1_sample {N : ℕ} (u : ℝ → ℝ) (h : ℝ) {k : ℕ}
    (hk1 : 2 ≤ k) (hk2 : k ≤ N) :
    gridBackwardDiff1 (fun i : Fin (N + 1) ↦ u ((i : ℕ) * h)) h k =
      backwardDiff1ThreePt u h ((k : ℝ) * h) := by
  rw [gridBackwardDiff1_def, dite_of_true ⟨hk1, hk2⟩, backwardDiff1ThreePt_def]
  dsimp only
  have h1 : ((k - 1 : ℕ) : ℝ) * h = (k : ℝ) * h - h := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; ring
  have h2 : ((k - 2 : ℕ) : ℝ) * h = (k : ℝ) * h - 2 * h := by
    rw [Nat.cast_sub hk1]; norm_num; ring
  rw [h1, h2]

/-- On a sampled grid `i ↦ u ((i : ℕ) * h)` with `k + 3 ≤ N`, `gridForwardDiff2` matches
`forwardDiff2FourPt u h ((k : ℝ) * h)`. -/
theorem gridForwardDiff2_sample {N : ℕ} (u : ℝ → ℝ) (h : ℝ) {k : ℕ} (hk : k + 3 ≤ N) :
    gridForwardDiff2 (fun i : Fin (N + 1) ↦ u ((i : ℕ) * h)) h k =
      forwardDiff2FourPt u h ((k : ℝ) * h) := by
  rw [gridForwardDiff2_def, dite_of_true hk, forwardDiff2FourPt_def]
  dsimp only
  rw [show ((k + 1 : ℕ) : ℝ) * h = (k : ℝ) * h + h by push_cast; ring,
    show ((k + 2 : ℕ) : ℝ) * h = (k : ℝ) * h + 2 * h by push_cast; ring,
    show ((k + 3 : ℕ) : ℝ) * h = (k : ℝ) * h + 3 * h by push_cast; ring]

/-- On a sampled grid `i ↦ u ((i : ℕ) * h)` with `2 ≤ k` and `k + 2 ≤ N`, `gridCentralDiff2`
matches `centralDiff2FivePt u h ((k : ℝ) * h)`. -/
theorem gridCentralDiff2_sample {N : ℕ} (u : ℝ → ℝ) (h : ℝ) {k : ℕ}
    (hk1 : 2 ≤ k) (hk2 : k + 2 ≤ N) :
    gridCentralDiff2 (fun i : Fin (N + 1) ↦ u ((i : ℕ) * h)) h k =
      centralDiff2FivePt u h ((k : ℝ) * h) := by
  rw [gridCentralDiff2_def, dite_of_true ⟨hk1, hk2⟩, centralDiff2FivePt_def]
  dsimp only
  have h1 : ((k - 1 : ℕ) : ℝ) * h = (k : ℝ) * h - h := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; ring
  have h2 : ((k - 2 : ℕ) : ℝ) * h = (k : ℝ) * h - 2 * h := by
    rw [Nat.cast_sub hk1]; norm_num; ring
  rw [show ((k + 1 : ℕ) : ℝ) * h = (k : ℝ) * h + h by push_cast; ring,
    show ((k + 2 : ℕ) : ℝ) * h = (k : ℝ) * h + 2 * h by push_cast; ring, h1, h2]

/-- On a sampled grid `i ↦ u ((i : ℕ) * h)` with `3 ≤ k ≤ N`, `gridBackwardDiff2` matches
`backwardDiff2FourPt u h ((k : ℝ) * h)`. -/
theorem gridBackwardDiff2_sample {N : ℕ} (u : ℝ → ℝ) (h : ℝ) {k : ℕ}
    (hk1 : 3 ≤ k) (hk2 : k ≤ N) :
    gridBackwardDiff2 (fun i : Fin (N + 1) ↦ u ((i : ℕ) * h)) h k =
      backwardDiff2FourPt u h ((k : ℝ) * h) := by
  rw [gridBackwardDiff2_def, dite_of_true ⟨hk1, hk2⟩, backwardDiff2FourPt_def]
  dsimp only
  have h1 : ((k - 1 : ℕ) : ℝ) * h = (k : ℝ) * h - h := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; ring
  have h2 : ((k - 2 : ℕ) : ℝ) * h = (k : ℝ) * h - 2 * h := by
    rw [Nat.cast_sub (by omega : 2 ≤ k)]; norm_num; ring
  have h3 : ((k - 3 : ℕ) : ℝ) * h = (k : ℝ) * h - 3 * h := by
    rw [Nat.cast_sub hk1]; norm_num; ring
  rw [h1, h2, h3]

private lemma node_sub_mem_Icc {N k r : ℕ} {h : ℝ} (hh : 0 < h) (hr : r ≤ k) (hk : k ≤ N) :
    (k : ℝ) * h - (r : ℝ) * h ∈ Icc 0 ((N : ℝ) * h) := by
  refine ⟨?_, ?_⟩
  · have h1 : (r : ℝ) * h ≤ (k : ℝ) * h :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr) hh.le
    linarith
  · have h1 : (k : ℝ) * h ≤ (N : ℝ) * h :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hh.le
    have h2 : 0 ≤ (r : ℝ) * h := by positivity
    linarith

private lemma node_add_mem_Icc {N k r : ℕ} {h : ℝ} (hh : 0 < h) (hkr : k + r ≤ N) :
    (k : ℝ) * h + (r : ℝ) * h ∈ Icc 0 ((N : ℝ) * h) := by
  refine ⟨by positivity, ?_⟩
  have h1 : ((k + r : ℕ) : ℝ) * h ≤ (N : ℝ) * h :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkr) hh.le
  push_cast at h1
  linarith

private lemma nonneg_of_abs_le_on_Icc {u : ℝ → ℝ} {b M : ℝ} (hb : 0 ≤ b)
    (hM : ∀ y ∈ Icc 0 b, |u y| ≤ M) : 0 ≤ M :=
  (abs_nonneg _).trans (hM 0 ⟨le_rfl, hb⟩)

private lemma iteratedDerivWithin_eq_of_subset {u : ℝ → ℝ} {s₁ s : Set ℝ} {m : ℕ} {y : ℝ}
    (hsub : s₁ ⊆ s) (hs₁ : UniqueDiffOn ℝ s₁) (hs : UniqueDiffOn ℝ s)
    (hu : ContDiffOn ℝ m u s) (hy : y ∈ s₁) :
    iteratedDerivWithin m u s₁ y = iteratedDerivWithin m u s y := by
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin,
    iteratedFDerivWithin_subset hsub hs₁ hs hu hy]

private lemma abs_iteratedDerivWithin_le_of_Icc {u : ℝ → ℝ} {a b M : ℝ} {m : ℕ} (hab : a < b)
    (hu : ContDiffOn ℝ m u (Icc a b)) (hM : ∀ y ∈ Icc a b, |iteratedDeriv m u y| ≤ M) :
    ∀ y ∈ Icc a b, |iteratedDerivWithin m u (Icc a b) y| ≤ M := by
  set s := Icc a b
  have hs_uniq : UniqueDiffOn ℝ s := uniqueDiffOn_Icc hab
  have hcont : ContinuousOn (fun z ↦ |iteratedDerivWithin m u s z|) s :=
    (hu.continuousOn_iteratedDerivWithin le_rfl hs_uniq).norm
  have hclosed : IsClosed {z ∈ s | |iteratedDerivWithin m u s z| ≤ M} :=
    hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hsub : Ioo a b ⊆ {z ∈ s | |iteratedDerivWithin m u s z| ≤ M} := fun z hz ↦ by
    refine ⟨Ioo_subset_Icc_self hz, ?_⟩
    rw [iteratedDerivWithin_eq_iteratedDeriv hs_uniq
      (hu.contDiffAt (Icc_mem_nhds hz.1 hz.2)) (Ioo_subset_Icc_self hz)]
    exact hM z (Ioo_subset_Icc_self hz)
  have hcl : s ⊆ {z ∈ s | |iteratedDerivWithin m u s z| ≤ M} := by
    calc s = closure (Ioo a b) := (closure_Ioo hab.ne).symm
      _ ⊆ {z ∈ s | |iteratedDerivWithin m u s z| ≤ M} := hclosed.closure_subset_iff.mpr hsub
  exact fun y hy ↦ (hcl hy).2

/-- Uniform $O(h^2)$ truncation bound for `discreteFirstDerivSubst` relative to `derivWithin`
on $[0, N h]$ when $N \ge 4$, $h > 0$, and $u \in C^3([0, N h])$. -/
theorem abs_discreteFirstDerivSubst_sub_derivWithin_le {N k : ℕ} {u : ℝ → ℝ} {h M : ℝ}
    (hN : 4 ≤ N) (hh : 0 < h) (hu : ContDiffOn ℝ 3 u (Icc 0 ((N : ℝ) * h)))
    (hM : ∀ y ∈ Icc 0 ((N : ℝ) * h), |iteratedDeriv 3 u y| ≤ M) (hk : k ≤ N) :
    |discreteFirstDerivSubst (fun i : Fin (N + 1) ↦ u ((i : ℕ) * h)) h k -
      derivWithin u (Icc 0 ((N : ℝ) * h)) ((k : ℝ) * h)| ≤ 4 / 9 * M * h ^ 2 := by
  set s := Icc 0 ((N : ℝ) * h)
  have hNh : 0 < (N : ℝ) * h := by positivity
  have hs_uniq : UniqueDiffOn ℝ s := uniqueDiffOn_Icc hNh
  have hM0 : 0 ≤ M := nonneg_of_abs_le_on_Icc hNh.le hM
  have hM_within := abs_iteratedDerivWithin_le_of_Icc hNh hu hM
  rw [discreteFirstDerivSubst_def]
  split_ifs with hk2 hkn
  · have hkn2 : k + 2 ≤ N := by omega
    rw [gridForwardDiff1_sample u h hkn2]
    set s₁ := Icc ((k : ℝ) * h) ((k : ℝ) * h + 2 * h)
    have hhi1 : (k : ℝ) * h + 2 * h ≤ (N : ℝ) * h := by
      simpa using (node_add_mem_Icc hh hkn2).2
    have hs₁_sub : s₁ ⊆ s := fun y hy ↦
      ⟨(mul_nonneg (Nat.cast_nonneg k) hh.le).trans hy.1, hy.2.trans hhi1⟩
    have hs₁_uniq : UniqueDiffOn ℝ s₁ := uniqueDiffOn_Icc (by linarith)
    have hx_mem : (k : ℝ) * h ∈ s₁ := ⟨le_rfl, by linarith⟩
    rw [← iteratedDerivWithin_one,
      ← iteratedDerivWithin_eq_of_subset (m := 1) hs₁_sub hs₁_uniq hs_uniq
        (hu.of_le (by norm_num)) hx_mem,
      iteratedDerivWithin_one]
    have hbd := abs_forwardDiff1ThreePt_sub_derivWithin_le hh (hu.mono hs₁_sub) fun y hy ↦ by
      rw [iteratedDerivWithin_eq_of_subset (m := 3) hs₁_sub hs₁_uniq hs_uniq hu
        (Ioo_subset_Icc_self hy)]
      exact hM_within y (hs₁_sub (Ioo_subset_Icc_self hy))
    nlinarith [sq_nonneg h]
  · have hk_ge : 2 ≤ k := by omega
    rw [gridCentralDiff1_sample u h hk_ge hkn]
    set s₂ := Icc ((k : ℝ) * h - 2 * h) ((k : ℝ) * h + 2 * h)
    have hlo2 : 0 ≤ (k : ℝ) * h - 2 * h := by simpa using (node_sub_mem_Icc hh hk_ge hk).1
    have hhi2 : (k : ℝ) * h + 2 * h ≤ (N : ℝ) * h := by
      simpa using (node_add_mem_Icc hh hkn).2
    have hs₂_sub : s₂ ⊆ s := fun y hy ↦ ⟨hlo2.trans hy.1, hy.2.trans hhi2⟩
    have hx_int : (k : ℝ) * h ∈ Ioo 0 ((N : ℝ) * h) := ⟨by linarith, by linarith⟩
    rw [← iteratedDerivWithin_one, iteratedDerivWithin_eq_iteratedDeriv hs_uniq
      ((hu.contDiffAt (Icc_mem_nhds hx_int.1 hx_int.2)).of_le (by norm_num))
      (Ioo_subset_Icc_self hx_int), iteratedDeriv_one]
    exact abs_centralDiff1FivePt_sub_deriv_le_sq hh (hu.mono hs₂_sub) fun y hy ↦ hM y (hs₂_sub hy)
  · have hk_ge : 2 ≤ k := by omega
    rw [gridBackwardDiff1_sample u h hk_ge hk]
    set s₃ := Icc ((k : ℝ) * h - 2 * h) ((k : ℝ) * h)
    have hlo3 : 0 ≤ (k : ℝ) * h - 2 * h := by simpa using (node_sub_mem_Icc hh hk_ge hk).1
    have hhi3 : (k : ℝ) * h ≤ (N : ℝ) * h :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hh.le
    have hs₃_sub : s₃ ⊆ s := fun y hy ↦ ⟨hlo3.trans hy.1, hy.2.trans hhi3⟩
    have hs₃_uniq : UniqueDiffOn ℝ s₃ := uniqueDiffOn_Icc (by linarith)
    have hx_mem : (k : ℝ) * h ∈ s₃ := ⟨by linarith, le_rfl⟩
    rw [← iteratedDerivWithin_one,
      ← iteratedDerivWithin_eq_of_subset (m := 1) hs₃_sub hs₃_uniq hs_uniq
        (hu.of_le (by norm_num)) hx_mem,
      iteratedDerivWithin_one]
    have hbd := abs_backwardDiff1ThreePt_sub_derivWithin_le hh (hu.mono hs₃_sub) fun y hy ↦ by
      rw [iteratedDerivWithin_eq_of_subset (m := 3) hs₃_sub hs₃_uniq hs_uniq hu
        (Ioo_subset_Icc_self hy)]
      exact hM_within y (hs₃_sub (Ioo_subset_Icc_self hy))
    nlinarith [sq_nonneg h]

/-- Uniform $O(h^2)$ truncation bound for `discreteFirstDerivSubst` relative to `deriv u`:
if $N \ge 4$, $h > 0$, `u` is $C^3$ at every point of $[0, N h]$, and $|u^{(3)}| \le M$ on
$[0, N h]$, then at every grid node $k \le N$,
$$\bigl|\mathrm{discreteFirstDerivSubst}\ U\ h\ k - u'(k h)\bigr| \le \frac{4}{9} M h^2.$$ -/
theorem abs_discreteFirstDerivSubst_sub_deriv_le {N k : ℕ} {u : ℝ → ℝ} {h M : ℝ}
    (hN : 4 ≤ N) (hh : 0 < h) (hu : ∀ y ∈ Icc 0 ((N : ℝ) * h), ContDiffAt ℝ 3 u y)
    (hM : ∀ y ∈ Icc 0 ((N : ℝ) * h), |iteratedDeriv 3 u y| ≤ M) (hk : k ≤ N) :
    |discreteFirstDerivSubst (fun i : Fin (N + 1) ↦ u ((i : ℕ) * h)) h k -
      deriv u ((k : ℝ) * h)| ≤ 4 / 9 * M * h ^ 2 := by
  have hNh : 0 < (N : ℝ) * h := by positivity
  have hs_uniq : UniqueDiffOn ℝ (Icc 0 ((N : ℝ) * h)) := uniqueDiffOn_Icc hNh
  have hx_mem : (k : ℝ) * h ∈ Icc 0 ((N : ℝ) * h) :=
    ⟨by positivity, mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hh.le⟩
  have hd : derivWithin u (Icc 0 ((N : ℝ) * h)) ((k : ℝ) * h) = deriv u ((k : ℝ) * h) := by
    rw [← iteratedDerivWithin_one, ← iteratedDeriv_one]
    exact iteratedDerivWithin_eq_iteratedDeriv hs_uniq ((hu _ hx_mem).of_le (by norm_num)) hx_mem
  rw [← hd]
  exact abs_discreteFirstDerivSubst_sub_derivWithin_le hN hh
    (fun y hy ↦ (hu y hy).contDiffWithinAt) hM hk

/-- Global-$C^3$ specialization of `abs_discreteFirstDerivSubst_sub_deriv_le`. -/
theorem abs_discreteFirstDerivSubst_sub_deriv_le_of_contDiff {N k : ℕ} {u : ℝ → ℝ} {h M : ℝ}
    (hN : 4 ≤ N) (hh : 0 < h) (hu : ContDiff ℝ 3 u)
    (hM : ∀ y ∈ Icc 0 ((N : ℝ) * h), |iteratedDeriv 3 u y| ≤ M) (hk : k ≤ N) :
    |discreteFirstDerivSubst (fun i : Fin (N + 1) ↦ u ((i : ℕ) * h)) h k -
      deriv u ((k : ℝ) * h)| ≤ 4 / 9 * M * h ^ 2 :=
  abs_discreteFirstDerivSubst_sub_deriv_le hN hh (fun _ _ ↦ hu.contDiffAt) hM hk

private lemma abs_taylor_within_sub_le {u : ℝ → ℝ} {a b x δ M : ℝ} {n : ℕ}
    (hab : a < b) (hu : ContDiffOn ℝ (n + 1 : ℕ) u (Icc a b))
    (hM : ∀ y ∈ Icc a b, |iteratedDeriv (n + 1) u y| ≤ M)
    (hx : x ∈ Icc a b) (hxd : x + δ ∈ Icc a b) :
    |u (x + δ) - ∑ k ∈ Finset.range (n + 1),
      ((k.factorial : ℝ)⁻¹ * iteratedDerivWithin k u (Icc a b) x) * δ ^ k| ≤
      M * |δ| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  set s := Icc a b
  have hs_uniq : UniqueDiffOn ℝ s := uniqueDiffOn_Icc hab
  have hMn := abs_iteratedDerivWithin_le_of_Icc (m := n + 1) hab hu hM
  rcases eq_or_ne δ 0 with rfl | hδ0
  · simp [Finset.sum_range_succ']
  · have hsub : uIcc x (x + δ) ⊆ s := uIcc_subset_Icc hx hxd
    have hu_sub : UniqueDiffOn ℝ (uIcc x (x + δ)) :=
      uniqueDiffOn_uIcc (fun h ↦ hδ0 (by linarith))
    have hrem := taylor_integral_remainder (f := u) (x := x + δ) (x₀ := x) (n := n) (hu.mono hsub)
    have htay : taylorWithinEval u n (uIcc x (x + δ)) x (x + δ) =
        ∑ k ∈ Finset.range (n + 1),
          ((k.factorial : ℝ)⁻¹ * iteratedDerivWithin k u s x) * δ ^ k := by
      rw [taylor_within_apply]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : (k : ℕ∞ω) ≤ (n + 1 : ℕ) := by norm_cast; exact (Finset.mem_range.mp hk).le
      rw [smul_eq_mul, add_sub_cancel_left,
        iteratedDerivWithin_eq_of_subset hsub hu_sub hs_uniq (hu.of_le hk_le) left_mem_uIcc]
      ring
    rw [htay] at hrem
    have herr : u (x + δ) - ∑ k ∈ Finset.range (n + 1),
        ((k.factorial : ℝ)⁻¹ * iteratedDerivWithin k u s x) * δ ^ k =
        ∫ y in x..(x + δ),
          ((x + δ - y) ^ n / (n.factorial : ℝ)) * iteratedDerivWithin (n + 1) u s y := by
      rw [hrem]
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [smul_eq_mul, iteratedDerivWithin_eq_of_subset hsub hu_sub hs_uniq hu hy]
    rw [herr]
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rcases le_total x (x + δ) with hle | hge
    · rw [abs_of_nonneg (by linarith : 0 ≤ δ)]
      have hae : ∀ᵐ y ∂volume, y ∈ Ioc x (x + δ) →
          ‖((x + δ - y) ^ n / (n.factorial : ℝ)) * iteratedDerivWithin (n + 1) u s y‖ ≤
            M * ((x + δ - y) ^ n / (n.factorial : ℝ)) := by
        filter_upwards with y hy
        have hy_u : y ∈ uIcc x (x + δ) := by rw [uIcc_of_le hle]; exact ⟨hy.1.le, hy.2⟩
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (div_nonneg (pow_nonneg (by linarith [hy.2]) n) hfac_pos.le), mul_comm]
        exact mul_le_mul_of_nonneg_right (hMn y (hsub hy_u))
          (div_nonneg (pow_nonneg (by linarith [hy.2]) n) hfac_pos.le)
      have hF : ∀ y, HasDerivAt
          (fun z : ℝ ↦ -(M * ((x + δ - z) ^ (n + 1) / ((n + 1).factorial : ℝ))))
          (M * ((x + δ - y) ^ n / (n.factorial : ℝ))) y := fun y ↦ by
        have hd := (((hasDerivAt_const y (x + δ)).sub (hasDerivAt_id y)).pow (n + 1)).div_const
          ((n + 1).factorial : ℝ)
        refine (hd.const_mul M).neg.congr_deriv ?_
        dsimp only [Pi.sub_apply, id_eq]
        rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
        field_simp [hfac_pos.ne', hn1_ne]; ring
      have hcont : Continuous (fun y : ℝ ↦ M * ((x + δ - y) ^ n / (n.factorial : ℝ))) := by
        fun_prop
      refine (intervalIntegral.norm_integral_le_of_norm_le hle hae
        (hcont.intervalIntegrable x (x + δ))).trans_eq ?_
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hF y)
        (hcont.intervalIntegrable x (x + δ)), sub_self, zero_pow (Nat.succ_ne_zero n),
        add_sub_cancel_left]
      ring
    · rw [abs_of_nonpos (by linarith : δ ≤ 0), intervalIntegral.integral_symm, abs_neg]
      have hae : ∀ᵐ y ∂volume, y ∈ Ioc (x + δ) x →
          ‖((x + δ - y) ^ n / (n.factorial : ℝ)) * iteratedDerivWithin (n + 1) u s y‖ ≤
            M * ((y - (x + δ)) ^ n / (n.factorial : ℝ)) := by
        filter_upwards with y hy
        have hy_u : y ∈ uIcc x (x + δ) := by rw [uIcc_of_ge hge]; exact ⟨hy.1.le, hy.2⟩
        have hy_ab : |x + δ - y| = y - (x + δ) := by
          rw [abs_of_nonpos (by linarith [hy.1])]; ring
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, hy_ab, abs_of_pos hfac_pos, mul_comm]
        exact mul_le_mul_of_nonneg_right (hMn y (hsub hy_u))
          (div_nonneg (pow_nonneg (by linarith [hy.1]) n) hfac_pos.le)
      have hF : ∀ y, HasDerivAt
          (fun z : ℝ ↦ M * ((z - (x + δ)) ^ (n + 1) / ((n + 1).factorial : ℝ)))
          (M * ((y - (x + δ)) ^ n / (n.factorial : ℝ))) y := fun y ↦ by
        have hd := (((hasDerivAt_id y).sub_const (x + δ)).pow (n + 1)).div_const
          ((n + 1).factorial : ℝ)
        refine (hd.const_mul M).congr_deriv ?_
        dsimp only [id_eq]
        rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
        field_simp [hfac_pos.ne', hn1_ne]
      have hcont : Continuous (fun y : ℝ ↦ M * ((y - (x + δ)) ^ n / (n.factorial : ℝ))) := by
        fun_prop
      refine (intervalIntegral.norm_integral_le_of_norm_le hge hae
        (hcont.intervalIntegrable (x + δ) x)).trans_eq ?_
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hF y)
        (hcont.intervalIntegrable (x + δ) x), sub_self, zero_pow (Nat.succ_ne_zero n),
        sub_add_cancel_left]
      ring

private lemma abs_centralDiff2FivePt_sub_iteratedDeriv_two_le_sq {u : ℝ → ℝ} {h x M : ℝ}
    (hh : 0 < h) (hu : ContDiffOn ℝ 4 u (Icc (x - 2 * h) (x + 2 * h)))
    (hM : ∀ y ∈ Icc (x - 2 * h) (x + 2 * h), |iteratedDeriv 4 u y| ≤ M) :
    |centralDiff2FivePt u h x - iteratedDeriv 2 u x| ≤ 11 / 12 * M * h ^ 2 := by
  set s := Icc (x - 2 * h) (x + 2 * h)
  have hab : x - 2 * h < x + 2 * h := by linarith
  have hx_mem : x ∈ s := ⟨by linarith, by linarith⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x hx_mem)
  have hd2 : iteratedDerivWithin 2 u s x = iteratedDeriv 2 u x :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
      ((hu.contDiffAt (Icc_mem_nhds (by linarith) (by linarith))).of_le (by norm_num)) hx_mem
  have hstep : ∀ δ : ℝ, x + δ ∈ s →
      |u (x + δ) - (u x + derivWithin u s x * δ + iteratedDerivWithin 2 u s x / 2 * δ ^ 2 +
        iteratedDerivWithin 3 u s x / 6 * δ ^ 3)| ≤ M * |δ| ^ 4 / 24 := fun δ hxd ↦ by
    have hb := abs_taylor_within_sub_le (n := 3) hab hu hM hx_mem hxd
    norm_num [Finset.sum_range_succ, Nat.factorial] at hb
    refine le_trans (le_of_eq ?_) hb
    congr 1; ring
  have b2m := hstep (-2 * h) ⟨by linarith, by linarith⟩
  have b1m := hstep (-h) ⟨by linarith, by linarith⟩
  have b1p := hstep h ⟨by linarith, by linarith⟩
  have b2p := hstep (2 * h) ⟨by linarith, by linarith⟩
  rw [show |-2 * h| = 2 * h by rw [abs_mul, abs_neg, abs_of_pos two_pos, abs_of_pos hh]] at b2m
  rw [show |-h| = h by rw [abs_neg, abs_of_pos hh]] at b1m
  rw [abs_of_pos hh] at b1p
  rw [abs_of_pos (by positivity : 0 < 2 * h)] at b2p
  set r2m := u (x + -2 * h) - (u x + derivWithin u s x * (-2 * h) +
    iteratedDerivWithin 2 u s x / 2 * (-2 * h) ^ 2 + iteratedDerivWithin 3 u s x / 6 * (-2 * h) ^ 3)
  set r1m := u (x + -h) - (u x + derivWithin u s x * (-h) +
    iteratedDerivWithin 2 u s x / 2 * (-h) ^ 2 + iteratedDerivWithin 3 u s x / 6 * (-h) ^ 3)
  set r1p := u (x + h) - (u x + derivWithin u s x * h +
    iteratedDerivWithin 2 u s x / 2 * h ^ 2 + iteratedDerivWithin 3 u s x / 6 * h ^ 3)
  set r2p := u (x + 2 * h) - (u x + derivWithin u s x * (2 * h) +
    iteratedDerivWithin 2 u s x / 2 * (2 * h) ^ 2 + iteratedDerivWithin 3 u s x / 6 * (2 * h) ^ 3)
  have herr : centralDiff2FivePt u h x - iteratedDeriv 2 u x =
      (-r2m + 16 * r1m + 16 * r1p - r2p) / (12 * h ^ 2) := by
    rw [← hd2, centralDiff2FivePt_def, div_sub' (mul_ne_zero (by norm_num) (pow_ne_zero 2 hh.ne'))]
    dsimp [r2m, r1m, r1p, r2p]
    rw [show x + -2 * h = x - 2 * h by ring, show x + -h = x - h by ring]
    congr 1; ring
  rw [herr, abs_div, abs_of_pos (by positivity : 0 < 12 * h ^ 2), div_le_iff₀ (by positivity)]
  have h16 : (2 * h) ^ 4 = 16 * (h ^ 2 * h ^ 2) := by ring
  have hpow : h ^ 4 = h ^ 2 * h ^ 2 := by ring
  rw [h16] at b2m b2p
  rw [hpow] at b1m b1p
  nlinarith [abs_lin4_le r2m r1m r1p r2p, sq_nonneg h]

/-- Uniform $O(h^2)$ truncation bound for `discreteSecondDerivByParts` relative to
`iteratedDerivWithin 2` on $[0, N h]$ when $N \ge 5$, $h > 0$, and $u \in C^4([0, N h])$. -/
theorem abs_discreteSecondDerivByParts_sub_iteratedDerivWithin_two_le
    {N k : ℕ} {u : ℝ → ℝ} {h M : ℝ}
    (hN : 5 ≤ N) (hh : 0 < h) (hu : ContDiffOn ℝ 4 u (Icc 0 ((N : ℝ) * h)))
    (hM : ∀ y ∈ Icc 0 ((N : ℝ) * h), |iteratedDeriv 4 u y| ≤ M) (hk : k ≤ N) :
    |discreteSecondDerivByParts (fun i : Fin (N + 1) ↦ u ((i : ℕ) * h)) h k -
      iteratedDerivWithin 2 u (Icc 0 ((N : ℝ) * h)) ((k : ℝ) * h)| ≤ 11 / 12 * M * h ^ 2 := by
  set s := Icc 0 ((N : ℝ) * h)
  have hNh : 0 < (N : ℝ) * h := by positivity
  have hs_uniq : UniqueDiffOn ℝ s := uniqueDiffOn_Icc hNh
  have hM0 : 0 ≤ M := nonneg_of_abs_le_on_Icc hNh.le hM
  have hM_within := abs_iteratedDerivWithin_le_of_Icc hNh hu hM
  rw [discreteSecondDerivByParts_def]
  split_ifs with hk2 hkn
  · have hkn3 : k + 3 ≤ N := by omega
    rw [gridForwardDiff2_sample u h hkn3]
    set s₁ := Icc ((k : ℝ) * h) ((k : ℝ) * h + 3 * h)
    have hhi1 : (k : ℝ) * h + 3 * h ≤ (N : ℝ) * h := by
      simpa using (node_add_mem_Icc hh hkn3).2
    have hs₁_sub : s₁ ⊆ s := fun y hy ↦
      ⟨(mul_nonneg (Nat.cast_nonneg k) hh.le).trans hy.1, hy.2.trans hhi1⟩
    have hs₁_uniq : UniqueDiffOn ℝ s₁ := uniqueDiffOn_Icc (by linarith)
    have hx_mem : (k : ℝ) * h ∈ s₁ := ⟨le_rfl, by linarith⟩
    rw [← iteratedDerivWithin_eq_of_subset (m := 2) hs₁_sub hs₁_uniq hs_uniq
      (hu.of_le (by norm_num)) hx_mem]
    refine abs_forwardDiff2FourPt_sub_iteratedDerivWithin_two_le hh (hu.mono hs₁_sub) fun y hy ↦ ?_
    rw [iteratedDerivWithin_eq_of_subset (m := 4) hs₁_sub hs₁_uniq hs_uniq hu
      (Ioo_subset_Icc_self hy)]
    exact hM_within y (hs₁_sub (Ioo_subset_Icc_self hy))
  · have hk_ge : 2 ≤ k := by omega
    rw [gridCentralDiff2_sample u h hk_ge hkn]
    set s₂ := Icc ((k : ℝ) * h - 2 * h) ((k : ℝ) * h + 2 * h)
    have hlo2 : 0 ≤ (k : ℝ) * h - 2 * h := by simpa using (node_sub_mem_Icc hh hk_ge hk).1
    have hhi2 : (k : ℝ) * h + 2 * h ≤ (N : ℝ) * h := by
      simpa using (node_add_mem_Icc hh hkn).2
    have hs₂_sub : s₂ ⊆ s := fun y hy ↦ ⟨hlo2.trans hy.1, hy.2.trans hhi2⟩
    have hx_int : (k : ℝ) * h ∈ Ioo 0 ((N : ℝ) * h) := ⟨by linarith, by linarith⟩
    rw [iteratedDerivWithin_eq_iteratedDeriv hs_uniq
      ((hu.contDiffAt (Icc_mem_nhds hx_int.1 hx_int.2)).of_le (by norm_num))
      (Ioo_subset_Icc_self hx_int)]
    exact abs_centralDiff2FivePt_sub_iteratedDeriv_two_le_sq hh (hu.mono hs₂_sub)
      fun y hy ↦ hM y (hs₂_sub hy)
  · have hk_ge : 3 ≤ k := by omega
    rw [gridBackwardDiff2_sample u h hk_ge hk]
    set s₃ := Icc ((k : ℝ) * h - 3 * h) ((k : ℝ) * h)
    have hlo3 : 0 ≤ (k : ℝ) * h - 3 * h := by simpa using (node_sub_mem_Icc hh hk_ge hk).1
    have hhi3 : (k : ℝ) * h ≤ (N : ℝ) * h :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hh.le
    have hs₃_sub : s₃ ⊆ s := fun y hy ↦ ⟨hlo3.trans hy.1, hy.2.trans hhi3⟩
    have hs₃_uniq : UniqueDiffOn ℝ s₃ := uniqueDiffOn_Icc (by linarith)
    have hx_mem : (k : ℝ) * h ∈ s₃ := ⟨by linarith, le_rfl⟩
    rw [← iteratedDerivWithin_eq_of_subset (m := 2) hs₃_sub hs₃_uniq hs_uniq
      (hu.of_le (by norm_num)) hx_mem]
    refine abs_backwardDiff2FourPt_sub_iteratedDerivWithin_two_le hh (hu.mono hs₃_sub) fun y hy ↦ ?_
    rw [iteratedDerivWithin_eq_of_subset (m := 4) hs₃_sub hs₃_uniq hs_uniq hu
      (Ioo_subset_Icc_self hy)]
    exact hM_within y (hs₃_sub (Ioo_subset_Icc_self hy))

/-- Uniform $O(h^2)$ truncation bound for `discreteSecondDerivByParts` relative to
`iteratedDeriv 2 u`: if $N \ge 5$, $h > 0$, `u` is $C^4$ at every point of $[0, N h]$, and
$|u^{(4)}| \le M$ on $[0, N h]$, then at every grid node $k \le N$,
$$\bigl|\mathrm{discreteSecondDerivByParts}\ U\ h\ k - u''(k h)\bigr| \le
  \frac{11}{12} M h^2.$$ -/
theorem abs_discreteSecondDerivByParts_sub_iteratedDeriv_two_le {N k : ℕ} {u : ℝ → ℝ} {h M : ℝ}
    (hN : 5 ≤ N) (hh : 0 < h) (hu : ∀ y ∈ Icc 0 ((N : ℝ) * h), ContDiffAt ℝ 4 u y)
    (hM : ∀ y ∈ Icc 0 ((N : ℝ) * h), |iteratedDeriv 4 u y| ≤ M) (hk : k ≤ N) :
    |discreteSecondDerivByParts (fun i : Fin (N + 1) ↦ u ((i : ℕ) * h)) h k -
      iteratedDeriv 2 u ((k : ℝ) * h)| ≤ 11 / 12 * M * h ^ 2 := by
  have hNh : 0 < (N : ℝ) * h := by positivity
  have hs_uniq : UniqueDiffOn ℝ (Icc 0 ((N : ℝ) * h)) := uniqueDiffOn_Icc hNh
  have hx_mem : (k : ℝ) * h ∈ Icc 0 ((N : ℝ) * h) :=
    ⟨by positivity, mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hh.le⟩
  have hd : iteratedDerivWithin 2 u (Icc 0 ((N : ℝ) * h)) ((k : ℝ) * h) =
      iteratedDeriv 2 u ((k : ℝ) * h) :=
    iteratedDerivWithin_eq_iteratedDeriv hs_uniq ((hu _ hx_mem).of_le (by norm_num)) hx_mem
  rw [← hd]
  exact abs_discreteSecondDerivByParts_sub_iteratedDerivWithin_two_le hN hh
    (fun y hy ↦ (hu y hy).contDiffWithinAt) hM hk

/-- Global-$C^4$ specialization of `abs_discreteSecondDerivByParts_sub_iteratedDeriv_two_le`. -/
theorem abs_discreteSecondDerivByParts_sub_iteratedDeriv_two_le_of_contDiff
    {N k : ℕ} {u : ℝ → ℝ} {h M : ℝ}
    (hN : 5 ≤ N) (hh : 0 < h) (hu : ContDiff ℝ 4 u)
    (hM : ∀ y ∈ Icc 0 ((N : ℝ) * h), |iteratedDeriv 4 u y| ≤ M) (hk : k ≤ N) :
    |discreteSecondDerivByParts (fun i : Fin (N + 1) ↦ u ((i : ℕ) * h)) h k -
      iteratedDeriv 2 u ((k : ℝ) * h)| ≤ 11 / 12 * M * h ^ 2 :=
  abs_discreteSecondDerivByParts_sub_iteratedDeriv_two_le hN hh (fun _ _ ↦ hu.contDiffAt) hM hk

/-- $O(h)$ truncation bound for `discreteSecondDerivByParts` relative to `iteratedDeriv 2 u`
under $C^3$ regularity. -/
theorem abs_discreteSecondDerivByParts_sub_iteratedDeriv_two_le_of_c3
    {N k : ℕ} {u : ℝ → ℝ} {h M : ℝ}
    (hN : 5 ≤ N) (hh : 0 < h) (hu : ContDiff ℝ 3 u)
    (hM : ∀ y ∈ Icc 0 ((N : ℝ) * h), |iteratedDeriv 3 u y| ≤ M) (hk : k ≤ N) :
    |discreteSecondDerivByParts (fun i : Fin (N + 1) ↦ u ((i : ℕ) * h)) h k -
      iteratedDeriv 2 u ((k : ℝ) * h)| ≤ 32 / 3 * M * h := by
  set s := Icc 0 ((N : ℝ) * h)
  have hNh : 0 < (N : ℝ) * h := by positivity
  have hs_uniq : UniqueDiffOn ℝ s := uniqueDiffOn_Icc hNh
  have hM0 : 0 ≤ M := nonneg_of_abs_le_on_Icc hNh.le hM
  set x := (k : ℝ) * h
  have hx_mem : x ∈ s := ⟨by positivity, mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hh.le⟩
  have hstep : ∀ δ : ℝ, x + δ ∈ s →
      |u (x + δ) - (u x + deriv u x * δ + iteratedDeriv 2 u x / 2 * δ ^ 2)| ≤
        M * |δ| ^ 3 / 6 := fun δ hxd ↦ by
    have hb := abs_taylor_within_sub_le (n := 2) hNh hu.contDiffOn hM hx_mem hxd
    norm_num [Finset.sum_range_succ, Nat.factorial] at hb
    have hd1 : derivWithin u s x = deriv u x := by
      rw [← iteratedDerivWithin_one, ← iteratedDeriv_one]
      exact iteratedDerivWithin_eq_iteratedDeriv hs_uniq (hu.contDiffAt.of_le (by norm_num)) hx_mem
    have hd2 : iteratedDerivWithin 2 u s x = iteratedDeriv 2 u x :=
      iteratedDerivWithin_eq_iteratedDeriv hs_uniq (hu.contDiffAt.of_le (by norm_num)) hx_mem
    rw [hd1, hd2] at hb
    refine le_trans (le_of_eq ?_) hb
    congr 1; ring
  have hpow : h ^ 3 = h * h ^ 2 := by ring
  have h2 : (2 * h) ^ 3 = 8 * (h * h ^ 2) := by ring
  have h3 : (3 * h) ^ 3 = 27 * (h * h ^ 2) := by ring
  rw [discreteSecondDerivByParts_def]
  split_ifs with hk2 hkn
  · have hkn3 : k + 3 ≤ N := by omega
    rw [gridForwardDiff2_sample u h hkn3, forwardDiff2FourPt_def]
    have h1m : x + h ∈ s := by
      have hm := node_add_mem_Icc hh (by omega : k + 1 ≤ N); simpa [x, s] using hm
    have h2m : x + 2 * h ∈ s := by
      have hm := node_add_mem_Icc hh (by omega : k + 2 ≤ N); simpa [x, s] using hm
    have h3m : x + 3 * h ∈ s := by
      have hm := node_add_mem_Icc hh hkn3; simpa [x, s] using hm
    have b1 := hstep h h1m
    have b2 := hstep (2 * h) h2m
    have b3 := hstep (3 * h) h3m
    rw [abs_of_pos hh, hpow] at b1
    rw [abs_of_pos (by positivity : 0 < 2 * h), h2] at b2
    rw [abs_of_pos (by positivity : 0 < 3 * h), h3] at b3
    set r1 := u (x + h) - (u x + deriv u x * h + iteratedDeriv 2 u x / 2 * h ^ 2)
    set r2 := u (x + 2 * h) - (u x + deriv u x * (2 * h) + iteratedDeriv 2 u x / 2 * (2 * h) ^ 2)
    set r3 := u (x + 3 * h) - (u x + deriv u x * (3 * h) + iteratedDeriv 2 u x / 2 * (3 * h) ^ 2)
    have herr : (2 * u x - 5 * u (x + h) + 4 * u (x + 2 * h) - u (x + 3 * h)) / h ^ 2 -
        iteratedDeriv 2 u x = (-5 * r1 + 4 * r2 - r3) / h ^ 2 := by
      rw [div_sub' (pow_ne_zero 2 hh.ne')]; dsimp [r1, r2, r3]; congr 1; ring
    rw [herr, abs_div, abs_of_pos (by positivity : 0 < h ^ 2), div_le_iff₀ (by positivity)]
    nlinarith [abs_lin3_le r1 r2 r3, sq_nonneg h]
  · have hk_ge : 2 ≤ k := by omega
    rw [gridCentralDiff2_sample u h hk_ge hkn, centralDiff2FivePt_def]
    have h2n : x + -2 * h ∈ s := by
      have hm := node_sub_mem_Icc hh hk_ge hk; norm_num at hm
      exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
    have h1n : x + -h ∈ s := by
      have hm := node_sub_mem_Icc hh (by omega : 1 ≤ k) hk; norm_num at hm
      exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
    have h1p : x + h ∈ s := by
      have hm := node_add_mem_Icc hh (by omega : k + 1 ≤ N); simpa [x, s] using hm
    have h2p : x + 2 * h ∈ s := by
      have hm := node_add_mem_Icc hh hkn; simpa [x, s] using hm
    have b2m := hstep (-2 * h) h2n
    have b1m := hstep (-h) h1n
    have b1p := hstep h h1p
    have b2p := hstep (2 * h) h2p
    rw [show |-2 * h| = 2 * h by rw [abs_mul, abs_neg, abs_of_pos two_pos, abs_of_pos hh], h2]
      at b2m
    rw [show |-h| = h by rw [abs_neg, abs_of_pos hh], hpow] at b1m
    rw [abs_of_pos hh, hpow] at b1p
    rw [abs_of_pos (by positivity : 0 < 2 * h), h2] at b2p
    set r2m := u (x + -2 * h) - (u x + deriv u x * (-2 * h) +
      iteratedDeriv 2 u x / 2 * (-2 * h) ^ 2)
    set r1m := u (x + -h) - (u x + deriv u x * (-h) + iteratedDeriv 2 u x / 2 * (-h) ^ 2)
    set r1p := u (x + h) - (u x + deriv u x * h + iteratedDeriv 2 u x / 2 * h ^ 2)
    set r2p := u (x + 2 * h) - (u x + deriv u x * (2 * h) + iteratedDeriv 2 u x / 2 * (2 * h) ^ 2)
    have herr : (-u (x - 2 * h) + 16 * u (x - h) - 30 * u x + 16 * u (x + h) - u (x + 2 * h)) /
        (12 * h ^ 2) - iteratedDeriv 2 u x = (-r2m + 16 * r1m + 16 * r1p - r2p) / (12 * h ^ 2) := by
      rw [div_sub' (mul_ne_zero (by norm_num) (pow_ne_zero 2 hh.ne'))]; dsimp [r2m, r1m, r1p, r2p]
      rw [show x + -2 * h = x - 2 * h by ring, show x + -h = x - h by ring]; congr 1; ring
    rw [herr, abs_div, abs_of_pos (by positivity : 0 < 12 * h ^ 2), div_le_iff₀ (by positivity)]
    nlinarith [abs_lin4_le r2m r1m r1p r2p, sq_nonneg h,
      mul_nonneg hM0 (mul_nonneg hh.le (sq_nonneg h))]
  · have hk_ge : 3 ≤ k := by omega
    rw [gridBackwardDiff2_sample u h hk_ge hk, backwardDiff2FourPt_def]
    have h1n : x + -h ∈ s := by
      have hm := node_sub_mem_Icc hh (by omega : 1 ≤ k) hk; norm_num at hm
      exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
    have h2n : x + -2 * h ∈ s := by
      have hm := node_sub_mem_Icc hh (by omega : 2 ≤ k) hk; norm_num at hm
      exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
    have h3n : x + -3 * h ∈ s := by
      have hm := node_sub_mem_Icc hh hk_ge hk; norm_num at hm
      exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
    have b1 := hstep (-h) h1n
    have b2 := hstep (-2 * h) h2n
    have b3 := hstep (-3 * h) h3n
    rw [show |-h| = h by rw [abs_neg, abs_of_pos hh], hpow] at b1
    rw [show |-2 * h| = 2 * h by rw [abs_mul, abs_neg, abs_of_pos two_pos, abs_of_pos hh], h2]
      at b2
    rw [show |-3 * h| = 3 * h by
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos hh], h3] at b3
    set r1 := u (x + -h) - (u x + deriv u x * (-h) + iteratedDeriv 2 u x / 2 * (-h) ^ 2)
    set r2 := u (x + -2 * h) - (u x + deriv u x * (-2 * h) + iteratedDeriv 2 u x / 2 * (-2 * h) ^ 2)
    set r3 := u (x + -3 * h) - (u x + deriv u x * (-3 * h) + iteratedDeriv 2 u x / 2 * (-3 * h) ^ 2)
    have herr : (2 * u x - 5 * u (x - h) + 4 * u (x - 2 * h) - u (x - 3 * h)) / h ^ 2 -
        iteratedDeriv 2 u x = (-5 * r1 + 4 * r2 - r3) / h ^ 2 := by
      rw [div_sub' (pow_ne_zero 2 hh.ne')]; dsimp [r1, r2, r3]
      rw [show x + -h = x - h by ring, show x + -2 * h = x - 2 * h by ring,
        show x + -3 * h = x - 3 * h by ring]; congr 1; ring
    rw [herr, abs_div, abs_of_pos (by positivity : 0 < h ^ 2), div_le_iff₀ (by positivity)]
    nlinarith [abs_lin3_le r1 r2 r3, sq_nonneg h]

/-! ### 3. Discrete Caputo Fractional Operators (Substitution and By-Parts) -/

/-- Discrete substitution Caputo fractional derivative operator of order `0 < α < 1` (`n = 1`)
from Section 4.1 at grid node `m`. -/
noncomputable def discreteCaputoSubstFirstOrder {N : ℕ}
    (α h : ℝ) (U : Fin (N + 1) → ℝ) (m : ℕ) : ℝ :=
  (Real.Gamma (2 - α))⁻¹ *
    ∑ k ∈ Finset.Icc 1 m,
      ((discreteFirstDerivSubst U h k + discreteFirstDerivSubst U h (k - 1)) / 2) *
        ((((m : ℝ) - ((k - 1 : ℕ) : ℝ)) * h) ^ (1 - α) -
          (((m : ℝ) - (k : ℝ)) * h) ^ (1 - α))

/-- Definitional unfolding of `Papers.arxiv_2112_09258.discreteCaputoSubstFirstOrder`. -/
lemma discreteCaputoSubstFirstOrder_def {N : ℕ}
    (α h : ℝ) (U : Fin (N + 1) → ℝ) (m : ℕ) :
    discreteCaputoSubstFirstOrder α h U m =
      (Real.Gamma (2 - α))⁻¹ *
        ∑ k ∈ Finset.Icc 1 m,
          ((discreteFirstDerivSubst U h k + discreteFirstDerivSubst U h (k - 1)) / 2) *
            ((((m : ℝ) - ((k - 1 : ℕ) : ℝ)) * h) ^ (1 - α) -
              (((m : ℝ) - (k : ℝ)) * h) ^ (1 - α)) := rfl

/-- At `m = 0`, `discreteCaputoSubstFirstOrder α h U 0 = 0`. -/
@[simp] theorem discreteCaputoSubstFirstOrder_zero {N : ℕ}
    (α h : ℝ) (U : Fin (N + 1) → ℝ) :
    discreteCaputoSubstFirstOrder α h U 0 = 0 := by
  simp [discreteCaputoSubstFirstOrder_def]

/-- Discrete substitution Caputo fractional derivative operator of order `1 < α < 2` (`n = 2`)
from Section 4.1 at grid node `m`, using `discreteSecondDerivByParts`. -/
noncomputable def discreteCaputoSubstSecondOrder {N : ℕ}
    (α h : ℝ) (U : Fin (N + 1) → ℝ) (m : ℕ) : ℝ :=
  (Real.Gamma (3 - α))⁻¹ *
    ∑ k ∈ Finset.Icc 1 m,
      ((discreteSecondDerivByParts U h k + discreteSecondDerivByParts U h (k - 1)) / 2) *
        ((((m : ℝ) - ((k - 1 : ℕ) : ℝ)) * h) ^ (2 - α) -
          (((m : ℝ) - (k : ℝ)) * h) ^ (2 - α))

/-- Definitional unfolding of `Papers.arxiv_2112_09258.discreteCaputoSubstSecondOrder`. -/
lemma discreteCaputoSubstSecondOrder_def {N : ℕ}
    (α h : ℝ) (U : Fin (N + 1) → ℝ) (m : ℕ) :
    discreteCaputoSubstSecondOrder α h U m =
      (Real.Gamma (3 - α))⁻¹ *
        ∑ k ∈ Finset.Icc 1 m,
          ((discreteSecondDerivByParts U h k + discreteSecondDerivByParts U h (k - 1)) / 2) *
            ((((m : ℝ) - ((k - 1 : ℕ) : ℝ)) * h) ^ (2 - α) -
              (((m : ℝ) - (k : ℝ)) * h) ^ (2 - α)) := rfl

/-- At `m = 0`, `discreteCaputoSubstSecondOrder α h U 0 = 0`. -/
@[simp] theorem discreteCaputoSubstSecondOrder_zero {N : ℕ}
    (α h : ℝ) (U : Fin (N + 1) → ℝ) :
    discreteCaputoSubstSecondOrder α h U 0 = 0 := by
  simp [discreteCaputoSubstSecondOrder_def]

/-- Discrete integration-by-parts Caputo fractional derivative operator of order `0 < α < 1`
(`n = 1`) from Section 4.2 at grid node `m`, combining the initial derivative boundary term
`discreteFirstDerivSubst U h 0` and composite trapezoidal quadrature of
`discreteSecondDerivByParts`. -/
noncomputable def discreteCaputoByPartsFirstOrder {N : ℕ}
    (α h : ℝ) (U : Fin (N + 1) → ℝ) (m : ℕ) : ℝ :=
  (Real.Gamma (2 - α))⁻¹ *
    (discreteFirstDerivSubst U h 0 * ((m : ℝ) * h) ^ (1 - α) +
      (h / 2) *
        (((m : ℝ) * h) ^ (1 - α) * discreteSecondDerivByParts U h 0 +
          2 * ∑ j ∈ Finset.Icc 1 (m - 1),
            (((m : ℝ) - (j : ℝ)) * h) ^ (1 - α) * discreteSecondDerivByParts U h j))

/-- Definitional unfolding of `Papers.arxiv_2112_09258.discreteCaputoByPartsFirstOrder`. -/
lemma discreteCaputoByPartsFirstOrder_def {N : ℕ}
    (α h : ℝ) (U : Fin (N + 1) → ℝ) (m : ℕ) :
    discreteCaputoByPartsFirstOrder α h U m =
      (Real.Gamma (2 - α))⁻¹ *
        (discreteFirstDerivSubst U h 0 * ((m : ℝ) * h) ^ (1 - α) +
          (h / 2) *
            (((m : ℝ) * h) ^ (1 - α) * discreteSecondDerivByParts U h 0 +
              2 * ∑ j ∈ Finset.Icc 1 (m - 1),
                (((m : ℝ) - (j : ℝ)) * h) ^ (1 - α) * discreteSecondDerivByParts U h j)) := rfl

/-- At `m = 0` with `α < 1`, `discreteCaputoByPartsFirstOrder α h U 0 = 0`. -/
theorem discreteCaputoByPartsFirstOrder_zero {N : ℕ}
    {α : ℝ} (hα : α < 1) (h : ℝ) (U : Fin (N + 1) → ℝ) :
    discreteCaputoByPartsFirstOrder α h U 0 = 0 := by
  simp [discreteCaputoByPartsFirstOrder_def, Real.zero_rpow (sub_ne_zero.mpr hα.ne')]

/-! ### 4. Discrete Quasilinear Residuals and Dual-Approach Reliability Criterion -/

/-- Discrete quasilinear residual at grid node `k` for the first-order substitution scheme
(Section 4.1, eq.). -/
noncomputable def discreteQLSubstResidualFirstOrder {N : ℕ} {ι : Type*} [Fintype ι]
    (α : ι → ℝ) (K : ι → ℝ → ℝ → ℝ) (f g : ℝ → ℝ)
    (U : Fin (N + 1) → ℝ) (h : ℝ) (k : Fin (N + 1)) : ℝ :=
  g (U k) -
    ((∑ i, K i (U k) (((k : ℕ) : ℝ) * h) *
      discreteCaputoSubstFirstOrder (α i) h U (k : ℕ)) +
      f (((k : ℕ) : ℝ) * h))

/-- Definitional unfolding of `Papers.arxiv_2112_09258.discreteQLSubstResidualFirstOrder`. -/
lemma discreteQLSubstResidualFirstOrder_def {N : ℕ} {ι : Type*} [Fintype ι]
    (α : ι → ℝ) (K : ι → ℝ → ℝ → ℝ) (f g : ℝ → ℝ)
    (U : Fin (N + 1) → ℝ) (h : ℝ) (k : Fin (N + 1)) :
    discreteQLSubstResidualFirstOrder α K f g U h k =
      g (U k) -
        ((∑ i, K i (U k) (((k : ℕ) : ℝ) * h) *
          discreteCaputoSubstFirstOrder (α i) h U (k : ℕ)) +
          f (((k : ℕ) : ℝ) * h)) := rfl

/-- Discrete quasilinear residual at grid node `k` for the first-order integration-by-parts
scheme (Section 4.2, eq.). -/
noncomputable def discreteQLByPartsResidualFirstOrder {N : ℕ} {ι : Type*} [Fintype ι]
    (α : ι → ℝ) (K : ι → ℝ → ℝ → ℝ) (f g : ℝ → ℝ)
    (U : Fin (N + 1) → ℝ) (h : ℝ) (k : Fin (N + 1)) : ℝ :=
  g (U k) -
    ((∑ i, K i (U k) (((k : ℕ) : ℝ) * h) *
      discreteCaputoByPartsFirstOrder (α i) h U (k : ℕ)) +
      f (((k : ℕ) : ℝ) * h))

/-- Definitional unfolding of `Papers.arxiv_2112_09258.discreteQLByPartsResidualFirstOrder`. -/
lemma discreteQLByPartsResidualFirstOrder_def {N : ℕ} {ι : Type*} [Fintype ι]
    (α : ι → ℝ) (K : ι → ℝ → ℝ → ℝ) (f g : ℝ → ℝ)
    (U : Fin (N + 1) → ℝ) (h : ℝ) (k : Fin (N + 1)) :
    discreteQLByPartsResidualFirstOrder α K f g U h k =
      g (U k) -
        ((∑ i, K i (U k) (((k : ℕ) : ℝ) * h) *
          discreteCaputoByPartsFirstOrder (α i) h U (k : ℕ)) +
          f (((k : ℕ) : ℝ) * h)) := rfl

/-- Initial first-derivative discretization residual `gridForwardDiff1 U h 0 - du₀` for
second-order Caputo problems (`1 < α < 2`, Section 4.1). -/
noncomputable def discreteSecondOrderInitDerivResidual {N : ℕ}
    (U : Fin (N + 1) → ℝ) (h du₀ : ℝ) : ℝ :=
  gridForwardDiff1 U h 0 - du₀

/-- Definitional unfolding of `Papers.arxiv_2112_09258.discreteSecondOrderInitDerivResidual`. -/
lemma discreteSecondOrderInitDerivResidual_def {N : ℕ}
    (U : Fin (N + 1) → ℝ) (h du₀ : ℝ) :
    discreteSecondOrderInitDerivResidual U h du₀ = gridForwardDiff1 U h 0 - du₀ := rfl

/-- **Dual-approach empirical reliability criterion on a uniform grid** (Sections 1 and 5):
a pair of candidate discrete solutions `(U_subst, U_ibp)` on `Fin (N + 1)` with step `h` is
`(ε_res, ε_dual)`-reliable when both satisfy the initial condition and discrete quasilinear
residuals within `ε_res` at every positive grid node `1 ≤ k ≤ N`, and the two methods agree
within `ε_dual` across the entire grid. -/
def IsDualReliableOnGrid {N : ℕ} {ι : Type*} [Fintype ι]
    (h u₀ ε_res ε_dual : ℝ) (α : ι → ℝ) (K : ι → ℝ → ℝ → ℝ) (f g : ℝ → ℝ)
    (U_subst U_ibp : Fin (N + 1) → ℝ) : Prop :=
  |U_subst 0 - u₀| ≤ ε_res ∧
  |U_ibp 0 - u₀| ≤ ε_res ∧
  (∀ (k : ℕ) (hk : 1 ≤ k ∧ k ≤ N),
    |discreteQLSubstResidualFirstOrder α K f g U_subst h ⟨k, by omega⟩| ≤ ε_res) ∧
  (∀ (k : ℕ) (hk : 1 ≤ k ∧ k ≤ N),
    |discreteQLByPartsResidualFirstOrder α K f g U_ibp h ⟨k, by omega⟩| ≤ ε_res) ∧
  (∀ k : Fin (N + 1), |U_subst k - U_ibp k| ≤ ε_dual)

/-- Unfolding equivalence for `Papers.arxiv_2112_09258.IsDualReliableOnGrid`. -/
@[simp] theorem isDualReliableOnGrid_iff {N : ℕ} {ι : Type*} [Fintype ι]
    {h u₀ ε_res ε_dual : ℝ} {α : ι → ℝ} {K : ι → ℝ → ℝ → ℝ} {f g : ℝ → ℝ}
    {U_subst U_ibp : Fin (N + 1) → ℝ} :
    IsDualReliableOnGrid h u₀ ε_res ε_dual α K f g U_subst U_ibp ↔
      |U_subst 0 - u₀| ≤ ε_res ∧
      |U_ibp 0 - u₀| ≤ ε_res ∧
      (∀ (k : ℕ) (hk : 1 ≤ k ∧ k ≤ N),
        |discreteQLSubstResidualFirstOrder α K f g U_subst h ⟨k, by omega⟩| ≤ ε_res) ∧
      (∀ (k : ℕ) (hk : 1 ≤ k ∧ k ≤ N),
        |discreteQLByPartsResidualFirstOrder α K f g U_ibp h ⟨k, by omega⟩| ≤ ε_res) ∧
      (∀ k : Fin (N + 1), |U_subst k - U_ibp k| ≤ ε_dual) := Iff.rfl

end Papers.arxiv_2112_09258
