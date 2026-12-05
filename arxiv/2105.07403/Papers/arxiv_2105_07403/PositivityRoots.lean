module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiannis Hadjimichael, David I. Ketcheson,
   Lajos Lóczi, "Positivity preservation of implicit discretizations of the advection equation",
   arXiv:2105.07403 (v1), https://arxiv.org/abs/2105.07403. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2105_07403.AlgebraicEntries

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Root Analysis of the Sparse Positivity Polynomials `P_{L, k, θ}` and `P_{R, k}`

This module formalizes the first half of Section 3.2 of Yiannis Hadjimichael, David I. Ketcheson,
and Lajos Lóczi, *Positivity preservation of implicit discretizations of the advection equation*
(`arXiv:2105.07403v1`): sign reduction of the first row of `M(2k + 1, θ, ν)` to `P_{L, k, θ}` and
`P_{R, k}`, existence, uniqueness, sharp radical bounds, and asymptotic expansions of `y_R(k)`, and
monotonicity and boundary limits of the auxiliary function `Θ(y, k)` and root `y_L(k, θ)`, under
standard Lean axioms.

## Main declarations

- **Reduction to `P_{L, k, θ}` and `P_{R, k}`**: `centeredThetaMatrix_odd_zero_zero_nonneg_iff`,
  `centeredThetaMatrix_odd_firstRow_nonneg_iff`, `polyPjk_even_eq`, `polyPjk_even_pos`,
  `polyPjk_odd_sub_eq`, `polyPjk_odd_strictAnti`,
  `centeredThetaMatrix_odd_offDiag_firstRow_nonneg_iff`,
  `isEntrywiseNonneg_centeredThetaMatrix_odd_iff_poly`.
- **Root `y_R(k)` of `P_{R, k}` and asymptotics**: `existsUnique_polyPR_eq_zero`, `yR`,
  `yR_mem_Ioo`, `polyPR_yR`, `polyPR_lt_zero_iff`, `polyPR_pos_iff`, `polyPR_nonneg_iff`,
  `yR_lt_succ`, `yR_bounds`, `tendsto_yR_atTop`, `yR_lowerBound_asymptotic`,
  `yR_upperBound_asymptotic`, `yR_asymptotic`.
- **Auxiliary function `Θ(y, k)` and root `y_L(k, θ)` of `P_{L, k, θ}`**: `thetaAux`,
  `polyPL_eq_mul_sub_thetaAux`, `polyPL_lt_zero_iff_lt_thetaAux`,
  `polyPL_eq_zero_iff_eq_thetaAux`, `polyPL_pos_iff_thetaAux_lt`, `tendsto_thetaAux_zero`,
  `tendsto_thetaAux_one`, `strictMonoOn_thetaAux`, `polyPL_pos_of_ge_two_mul_div`,
  `existsUnique_polyPL_eq_zero`, `yL`, `yL_mem_Ioo`, `polyPL_yL`, `thetaAux_yL`,
  `polyPL_pos_of_lt_yL`, `polyPL_lt_zero_of_yL_lt`, `polyPL_nonneg_iff_le_yL`,
  `thetaAux_sub_eq`, `thetaAux_lt_succ`, `yL_succ_lt`, `tendsto_yL_atTop`, `strictMonoOn_yL`,
  `tendsto_yL_zero`, `tendsto_yL_two_mul_div`.

## Source correspondence

- Section 3.2 (``, `positivity.tex`, lines 1017–1150):
  - Corollary 2 (``): `centeredThetaMatrix_odd_zero_zero_nonneg_iff`,
    `centeredThetaMatrix_odd_firstRow_nonneg_iff`.
  - Lemma 1 (``): `polyPjk_even_eq`, `polyPjk_even_pos`, `polyPjk_odd_sub_eq`,
    `polyPjk_odd_strictAnti`.
  - Corollary 3 (``): `centeredThetaMatrix_odd_offDiag_firstRow_nonneg_iff`,
    `isEntrywiseNonneg_centeredThetaMatrix_odd_iff_poly`.
  - Lemma 2 & Remark (``, ``, ``):
    `existsUnique_polyPR_eq_zero`, `yR`, `yR_mem_Ioo`, `polyPR_yR`, `polyPR_lt_zero_iff`,
    `polyPR_pos_iff`, `polyPR_nonneg_iff`, `yR_lt_succ`, `yR_bounds`, `tendsto_yR_atTop`,
    `yR_lowerBound_asymptotic`, `yR_upperBound_asymptotic`, `yR_asymptotic`.
  - Lemma 3 (``, ``, ``, ``,
    ``): `thetaAux`, `polyPL_eq_mul_sub_thetaAux`,
    `polyPL_lt_zero_iff_lt_thetaAux`, `polyPL_eq_zero_iff_eq_thetaAux`,
    `polyPL_pos_iff_thetaAux_lt`, `tendsto_thetaAux_zero`, `tendsto_thetaAux_one`,
    `strictMonoOn_thetaAux`, `polyPL_pos_of_ge_two_mul_div`, `existsUnique_polyPL_eq_zero`, `yL`,
    `yL_mem_Ioo`, `polyPL_yL`, `thetaAux_yL`, `polyPL_pos_of_lt_yL`, `polyPL_lt_zero_of_yL_lt`,
    `polyPL_nonneg_iff_le_yL`, `thetaAux_sub_eq`, `thetaAux_lt_succ`, `yL_succ_lt`,
    `tendsto_yL_atTop`, `strictMonoOn_yL`, `tendsto_yL_zero`, `tendsto_yL_two_mul_div`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2105_07403

/-! ### 1. Sign reduction of `M_{1, j}` to the sparse polynomials `P_{L, k, θ}` and `P_{R, k}` -/

/-- For `1 ≤ k`, `0 < θ`, and `0 < ν`, the top-left entry `M_{1, 1}(2k + 1, θ, ν)` is non-negative
if and only if `polyPL k θ (yParam θ ν)` is non-negative. -/
theorem centeredThetaMatrix_odd_zero_zero_nonneg_iff {k : ℕ} (hk : 1 ≤ k) {θ ν : ℝ} (hθ : 0 < θ)
    (hν : 0 < ν) :
    0 ≤ centeredThetaMatrix (2 * k + 1) θ ν 0 0 ↔ 0 ≤ polyPL k θ (yParam θ ν) := by
  have hy := yParam_mem_Ioo hθ hν
  have h1y4 : 0 < 1 - (yParam θ ν) ^ (4 * k + 2) :=
    sub_pos.mpr (pow_lt_one₀ hy.1.le hy.2 (by omega))
  have hden : 0 < (1 + (yParam θ ν) ^ 2) * (1 - (yParam θ ν) ^ (4 * k + 2)) * θ := by
    refine mul_pos (mul_pos (by positivity) h1y4) hθ
  rw [centeredThetaMatrix_odd_zero_zero_eq hk hθ hν, div_nonneg_iff]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ by linarith [h2.2]), fun h ↦ Or.inl ⟨h, hden.le⟩⟩

/-- For `1 ≤ k`, `2 ≤ j ≤ 2k + 1`, `0 < θ`, and `0 < ν`, the first-row entry
`M_{1, j}(2k + 1, θ, ν)` is non-negative if and only if `polyPjk j k (yParam θ ν)` is
non-negative. -/
theorem centeredThetaMatrix_odd_firstRow_nonneg_iff {k j : ℕ} (hk : 1 ≤ k) (hj1 : 2 ≤ j)
    (hj2 : j ≤ 2 * k + 1) {θ ν : ℝ} (hθ : 0 < θ) (hν : 0 < ν) :
    0 ≤ centeredThetaMatrix (2 * k + 1) θ ν 0 ⟨j - 1, by omega⟩ ↔
      0 ≤ polyPjk j k (yParam θ ν) := by
  have hy := yParam_mem_Ioo hθ hν
  have h1y2 : 0 < 1 - (yParam θ ν) ^ 2 := by nlinarith [hy.1, hy.2]
  have h1y4 : 0 < 1 - (yParam θ ν) ^ (4 * k + 2) :=
    sub_pos.mpr (pow_lt_one₀ hy.1.le hy.2 (by omega))
  have hpref : 0 < ν * (1 - (yParam θ ν) ^ 2) ^ 2 /
      (2 * (1 + (yParam θ ν) ^ 2) * (1 - (yParam θ ν) ^ (4 * k + 2))) :=
    div_pos (mul_pos hν (sq_pos_of_pos h1y2)) (mul_pos (mul_pos two_pos (by positivity)) h1y4)
  rw [centeredThetaMatrix_odd_firstRow_eq hk hj1 hj2 hθ hν]
  exact mul_nonneg_iff_of_pos_left hpref

/-- Positive factored decomposition of `polyPjk (2 * ℓ) k y` at even indices `2 ≤ 2ℓ ≤ 2k`. -/
theorem polyPjk_even_eq {ℓ k : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ k) (y : ℝ) :
    polyPjk (2 * ℓ) k y =
      y ^ (2 * k - 2 * ℓ + 1) * (1 - y ^ (2 * k + 1)) +
        y ^ (2 * k + 2 * ℓ - 1) + y ^ (2 * ℓ - 2) := by
  set a : ℕ := 2 * k - 2 * ℓ + 1
  have hpow : y ^ (4 * k + 2 - 2 * ℓ) = y ^ a * y ^ (2 * k + 1) := by
    rw [← pow_add]; congr 1; omega
  rw [polyPjk_apply, Odd.neg_one_pow ⟨ℓ - 1, by omega⟩, Even.neg_one_pow ⟨ℓ, by omega⟩, hpow,
    show 2 * k - 1 + 2 * ℓ = 2 * k + 2 * ℓ - 1 by omega, show 2 * k + 1 - 2 * ℓ = a by omega]
  ring

/-- Strict positivity `0 < polyPjk (2 * ℓ) k y` at even column indices `1 ≤ ℓ ≤ k` for
`y ∈ (0, 1)`. -/
theorem polyPjk_even_pos {ℓ k : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ k) {y : ℝ}
    (hy : y ∈ Set.Ioo (0 : ℝ) 1) : 0 < polyPjk (2 * ℓ) k y := by
  have hy0 := hy.1
  have h1 : 0 < 1 - y ^ (2 * k + 1) := sub_pos.mpr (pow_lt_one₀ hy.1.le hy.2 (by omega))
  rw [polyPjk_even_eq hℓ1 hℓ2]; positivity

/-- Factored difference identity for consecutive odd-index polynomials
`polyPjk (2 * ℓ + 1) k y - polyPjk (2 * ℓ - 1) k y` (`2 ≤ ℓ ≤ k`). -/
theorem polyPjk_odd_sub_eq {ℓ k : ℕ} (hℓ1 : 2 ≤ ℓ) (hℓ2 : ℓ ≤ k) (y : ℝ) :
    polyPjk (2 * ℓ + 1) k y - polyPjk (2 * ℓ - 1) k y =
      -(1 - y ^ 2) *
        (y ^ (2 * k + 2 * ℓ - 2) + y ^ (2 * ℓ - 3) +
          y ^ (2 * k - 2 * ℓ) * (1 - y ^ (2 * k + 1))) := by
  set a : ℕ := 2 * k - 2 * ℓ; set b : ℕ := 2 * k + 2 * ℓ - 2
  set c : ℕ := 2 * ℓ - 3; set m : ℕ := 2 * k + 1
  have hp_hi : polyPjk (2 * ℓ + 1) k y = y ^ a * y ^ m + y ^ 2 * y ^ b - y ^ a + y ^ 2 * y ^ c := by
    rw [polyPjk_apply, show 2 * ℓ + 1 - 1 = 2 * ℓ by omega, Even.neg_one_pow ⟨ℓ, by omega⟩,
      Odd.neg_one_pow ⟨ℓ, rfl⟩, show 4 * k + 2 - (2 * ℓ + 1) = a + m by omega, pow_add,
      show 2 * k - 1 + (2 * ℓ + 1) = 2 + b by omega, pow_add,
      show 2 * k + 1 - (2 * ℓ + 1) = a by omega,
      show 2 * ℓ + 1 - 2 = 2 + c by omega, pow_add]; ring
  have hp_lo : polyPjk (2 * ℓ - 1) k y =
      y ^ 2 * (y ^ a * y ^ m) + y ^ b - y ^ 2 * y ^ a + y ^ c := by
    rw [polyPjk_apply, show 2 * ℓ - 1 - 1 = 2 * (ℓ - 1) by omega,
      Even.neg_one_pow ⟨ℓ - 1, by omega⟩, Odd.neg_one_pow ⟨ℓ - 1, by omega⟩,
      show 4 * k + 2 - (2 * ℓ - 1) = 2 + (a + m) by omega, pow_add, pow_add,
      show 2 * k - 1 + (2 * ℓ - 1) = b by omega,
      show 2 * k + 1 - (2 * ℓ - 1) = 2 + a by omega, pow_add,
      show 2 * ℓ - 1 - 2 = c by omega]; ring
  rw [hp_hi, hp_lo]; ring

/-- Strict decrease `polyPjk (2 * ℓ + 1) k y < polyPjk (2 * ℓ - 1) k y` along odd column indices
`2 ≤ ℓ ≤ k` for `y ∈ (0, 1)`. -/
theorem polyPjk_odd_strictAnti {ℓ k : ℕ} (hℓ1 : 2 ≤ ℓ) (hℓ2 : ℓ ≤ k) {y : ℝ}
    (hy : y ∈ Set.Ioo (0 : ℝ) 1) : polyPjk (2 * ℓ + 1) k y < polyPjk (2 * ℓ - 1) k y := by
  have hy0 := hy.1
  have h1y2 : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have h1ym : 0 < 1 - y ^ (2 * k + 1) := sub_pos.mpr (pow_lt_one₀ hy.1.le hy.2 (by omega))
  have hpos : 0 < (1 - y ^ 2) * (y ^ (2 * k + 2 * ℓ - 2) + y ^ (2 * ℓ - 3) +
      y ^ (2 * k - 2 * ℓ) * (1 - y ^ (2 * k + 1))) := by positivity
  linarith [polyPjk_odd_sub_eq hℓ1 hℓ2 y]

private lemma polyPR_le_polyPjk_odd {m k : ℕ} (hk : 1 ≤ k) (hm1 : 2 ≤ m) (hm2 : m ≤ k + 1)
    {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) : polyPR k y ≤ polyPjk (2 * m - 1) k y := by
  obtain ⟨d, hd⟩ : ∃ d, m + d = k + 1 := ⟨k + 1 - m, by omega⟩
  induction d generalizing m with
  | zero => rw [show 2 * m - 1 = 2 * k + 1 by omega, polyPjk_two_mul_add_one hk]
  | succ d ih =>
    have hstep := polyPjk_odd_strictAnti (ℓ := m) (k := k) hm1 (by omega) hy
    have hprev := ih (m := m + 1) (by omega) (by omega) (by omega)
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega] at hprev
    linarith

/-- Simultaneous non-negativity of the off-diagonal first-row entries `M_{1, j}` (`2 ≤ j ≤ 2k + 1`)
is equivalent to `0 ≤ polyPR k (yParam θ ν)` (`1 ≤ k`, `0 < θ`, `0 < ν`). -/
theorem centeredThetaMatrix_odd_offDiag_firstRow_nonneg_iff {k : ℕ} (hk : 1 ≤ k) {θ ν : ℝ}
    (hθ : 0 < θ) (hν : 0 < ν) :
    (∀ (j : ℕ) (hj1 : 2 ≤ j) (hj2 : j ≤ 2 * k + 1),
      0 ≤ centeredThetaMatrix (2 * k + 1) θ ν 0 ⟨j - 1, by omega⟩) ↔
      0 ≤ polyPR k (yParam θ ν) := by
  have hy := yParam_mem_Ioo hθ hν
  refine ⟨fun h ↦ ?_, fun h j hj1 hj2 ↦ ?_⟩
  · have hlast := (centeredThetaMatrix_odd_firstRow_nonneg_iff hk (by omega) le_rfl hθ hν).mp
      (h (2 * k + 1) (by omega) le_rfl)
    rwa [polyPjk_two_mul_add_one hk] at hlast
  · rw [centeredThetaMatrix_odd_firstRow_nonneg_iff hk hj1 hj2 hθ hν]
    rcases Nat.even_or_odd' j with ⟨ℓ, rfl | rfl⟩
    · exact (polyPjk_even_pos (by omega) (by omega) hy).le
    · rw [show 2 * ℓ + 1 = 2 * (ℓ + 1) - 1 by omega]
      exact h.trans (polyPR_le_polyPjk_odd hk (by omega) (by omega) hy)

/-- Entrywise non-negativity of `M(2k + 1, θ, ν)` is equivalent to simultaneous non-negativity of
`polyPL k θ (yParam θ ν)` and `polyPR k (yParam θ ν)` (`1 ≤ k`, `0 < θ`, `0 < ν`). -/
theorem isEntrywiseNonneg_centeredThetaMatrix_odd_iff_poly {k : ℕ} (hk : 1 ≤ k) {θ ν : ℝ}
    (hθ : 0 < θ) (hν : 0 < ν) :
    (centeredThetaMatrix (2 * k + 1) θ ν).IsEntrywiseNonneg ↔
      0 ≤ polyPL k θ (yParam θ ν) ∧ 0 ≤ polyPR k (yParam θ ν) := by
  have hm : 3 ≤ 2 * k + 1 := by omega
  have : NeZero (2 * k + 1) := ⟨by omega⟩
  rw [isEntrywiseNonneg_centeredThetaMatrix_iff_firstRow hm,
    ← centeredThetaMatrix_odd_zero_zero_nonneg_iff hk hθ hν,
    ← centeredThetaMatrix_odd_offDiag_firstRow_nonneg_iff hk hθ hν]
  refine ⟨fun h ↦ ⟨h 0, fun j hj1 hj2 ↦ h ⟨j - 1, by omega⟩⟩, fun ⟨h0, hrest⟩ r ↦ ?_⟩
  by_cases hr0 : (r : ℕ) = 0
  · have hr_eq : r = 0 := Fin.ext hr0; rwa [hr_eq]
  · simpa only [Nat.add_sub_cancel] using hrest ((r : ℕ) + 1) (by omega) (by have := r.isLt; omega)

/-! ### 2. Unique root `y_R(k)` of `P_{R, k}` and its radical bounds and asymptotics -/

private lemma strictMonoOn_polyPR {k : ℕ} (hk : 1 ≤ k) :
    StrictMonoOn (polyPR k) (Set.Ici (0 : ℝ)) := by
  intro x hx y _ hxy
  rw [Set.mem_Ici] at hx
  rw [polyPR_apply, polyPR_apply]
  have h1 := pow_lt_pow_left₀ hxy hx (by omega : 4 * k ≠ 0)
  have h2 := pow_lt_pow_left₀ hxy hx (by omega : 2 * k + 1 ≠ 0)
  have h3 := pow_lt_pow_left₀ hxy hx (by omega : 2 * k - 1 ≠ 0)
  linarith

private lemma continuous_polyPR (k : ℕ) : Continuous (polyPR k) := by
  rw [show polyPR k = fun y : ℝ ↦ y ^ (4 * k) + y ^ (2 * k + 1) + y ^ (2 * k - 1) - 1 from
    funext (polyPR_apply k)]
  fun_prop

/-- For each `1 ≤ k`, `polyPR k` has a unique root in `(0, 1)`. -/
theorem existsUnique_polyPR_eq_zero {k : ℕ} (hk : 1 ≤ k) :
    ∃! y : ℝ, y ∈ Set.Ioo (0 : ℝ) 1 ∧ polyPR k y = 0 := by
  have h0 : polyPR k 0 = -1 := by
    rw [polyPR_apply, zero_pow (by omega), zero_pow (by omega), zero_pow (by omega)]; ring
  have h1 : polyPR k 1 = 2 := by rw [polyPR_apply]; norm_num
  have hivt : (0 : ℝ) ∈ Set.Icc (polyPR k 0) (polyPR k 1) := by rw [h0, h1]; norm_num
  obtain ⟨y, hyIcc, hy0⟩ := intermediate_value_Icc zero_le_one
    (continuous_polyPR k).continuousOn hivt
  have hyIoo : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hyIcc.1 (fun h ↦ by subst h; linarith),
    lt_of_le_of_ne hyIcc.2 (fun h ↦ by subst h; linarith)⟩
  refine ⟨y, ⟨hyIoo, hy0⟩, fun z ⟨hzIoo, hz0⟩ ↦ ?_⟩
  exact (strictMonoOn_polyPR hk).injOn (Set.mem_Ici.mpr hzIoo.1.le) (Set.mem_Ici.mpr hyIoo.1.le)
    (hz0.trans hy0.symm)

/-- Unique root `y_R(k) ∈ (0, 1)` of `polyPR k y = 0` for `1 ≤ k` (and `0` at `k = 0`). -/
noncomputable def yR (k : ℕ) : ℝ :=
  if hk : 1 ≤ k then (existsUnique_polyPR_eq_zero hk).choose else 0

/-- Definitional expansion of `yR`. -/
theorem yR_def (k : ℕ) :
    yR k = if hk : 1 ≤ k then (existsUnique_polyPR_eq_zero hk).choose else 0 := by rfl

/-- For `1 ≤ k`, `yR k` lies strictly in `(0, 1)`. -/
theorem yR_mem_Ioo {k : ℕ} (hk : 1 ≤ k) : yR k ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [yR_def, dite_eq_left hk]
  exact (existsUnique_polyPR_eq_zero hk).choose_spec.1.1

/-- Root property `polyPR k (yR k) = 0` for `1 ≤ k`. -/
theorem polyPR_yR {k : ℕ} (hk : 1 ≤ k) : polyPR k (yR k) = 0 := by
  rw [yR_def, dite_eq_left hk]
  exact (existsUnique_polyPR_eq_zero hk).choose_spec.1.2

/-- For `1 ≤ k` and `y ∈ (0, 1)`, `polyPR k y < 0 ↔ y < yR k`. -/
theorem polyPR_lt_zero_iff {k : ℕ} (hk : 1 ≤ k) {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    polyPR k y < 0 ↔ y < yR k := by
  have hyR := yR_mem_Ioo hk; rw [← polyPR_yR hk]
  exact (strictMonoOn_polyPR hk).lt_iff_lt (Set.mem_Ici.mpr hy.1.le) (Set.mem_Ici.mpr hyR.1.le)

/-- For `1 ≤ k` and `y ∈ (0, 1)`, `0 < polyPR k y ↔ yR k < y`. -/
theorem polyPR_pos_iff {k : ℕ} (hk : 1 ≤ k) {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    0 < polyPR k y ↔ yR k < y := by
  have hyR := yR_mem_Ioo hk; rw [← polyPR_yR hk]
  exact (strictMonoOn_polyPR hk).lt_iff_lt (Set.mem_Ici.mpr hyR.1.le) (Set.mem_Ici.mpr hy.1.le)

/-- For `1 ≤ k` and `y ∈ (0, 1)`, `0 ≤ polyPR k y ↔ yR k ≤ y`. -/
theorem polyPR_nonneg_iff {k : ℕ} (hk : 1 ≤ k) {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ polyPR k y ↔ yR k ≤ y := by
  have hyR := yR_mem_Ioo hk; rw [← polyPR_yR hk]
  exact (strictMonoOn_polyPR hk).le_iff_le (Set.mem_Ici.mpr hyR.1.le) (Set.mem_Ici.mpr hy.1.le)

/-- Strict monotonicity `yR k < yR (k + 1)` for `1 ≤ k`. -/
theorem yR_lt_succ {k : ℕ} (hk : 1 ≤ k) : yR k < yR (k + 1) := by
  have hy := yR_mem_Ioo hk
  rw [← polyPR_lt_zero_iff (by omega) hy]
  have h1 := pow_lt_pow_right_of_lt_one₀ hy.1 hy.2 (by omega : 4 * k < 4 * (k + 1))
  have h2 := pow_lt_pow_right_of_lt_one₀ hy.1 hy.2 (by omega : 2 * k + 1 < 2 * (k + 1) + 1)
  have h3 := pow_lt_pow_right_of_lt_one₀ hy.1 hy.2 (by omega : 2 * k - 1 < 2 * (k + 1) - 1)
  have hprev := polyPR_yR hk; rw [polyPR_apply] at hprev ⊢; linarith

/-- `√2 - 1` lies strictly inside `(0, 1)`. -/
theorem sqrt_two_sub_one_mem_Ioo : Real.sqrt 2 - 1 ∈ Set.Ioo (0 : ℝ) 1 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  exact ⟨by nlinarith, by nlinarith⟩

/-- Two-sided sharp radical bounds
`(√2 - 1)^{1/(2k-1)} < yR k < (√2 - 1)^{1/(2k+1)}` for `1 ≤ k`. -/
theorem yR_bounds {k : ℕ} (hk : 1 ≤ k) :
    (Real.sqrt 2 - 1) ^ (1 / (2 * (k : ℝ) - 1)) < yR k ∧
      yR k < (Real.sqrt 2 - 1) ^ (1 / (2 * (k : ℝ) + 1)) := by
  set y : ℝ := yR k
  have hy := yR_mem_Ioo hk; have hy0 := hy.1
  have hs := sqrt_two_sub_one_mem_Ioo
  have hprod : (y ^ (2 * k - 1) + 1) * (y ^ (2 * k + 1) + 1) = 2 := by
    have h0 := polyPR_yR hk; rw [polyPR_apply] at h0
    have hmul : y ^ (2 * k - 1) * y ^ (2 * k + 1) = y ^ (4 * k) := by
      rw [← pow_add]; congr 1; omega
    linear_combination h0 + hmul
  have hp_lt : y ^ (2 * k + 1) < y ^ (2 * k - 1) :=
    pow_lt_pow_right_of_lt_one₀ hy.1 hy.2 (by omega)
  have hp1_pos : 0 < y ^ (2 * k + 1) + 1 := by positivity
  have hp2_pos : 0 < y ^ (2 * k - 1) + 1 := by positivity
  have hsq_lt : (y ^ (2 * k + 1) + 1) ^ 2 < 2 := by nlinarith
  have hsq_gt : 2 < (y ^ (2 * k - 1) + 1) ^ 2 := by nlinarith
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hk_lo : (0 : ℝ) < 2 * (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk; linarith
  have hk_hi : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
  refine ⟨?_, ?_⟩
  · have hr := Real.rpow_lt_rpow hs.1.le (by nlinarith : Real.sqrt 2 - 1 < y ^ (2 * k - 1))
      (one_div_pos.mpr hk_lo)
    have hpow_eq : (y ^ (2 * k - 1)) ^ (1 / (2 * (k : ℝ) - 1)) = y := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy.1.le,
        show ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 by
          rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one],
        mul_one_div_cancel hk_lo.ne', Real.rpow_one]
    rwa [hpow_eq] at hr
  · have hr := Real.rpow_lt_rpow (by positivity)
      (by nlinarith : y ^ (2 * k + 1) < Real.sqrt 2 - 1) (one_div_pos.mpr hk_hi)
    have hpow_eq : (y ^ (2 * k + 1)) ^ (1 / (2 * (k : ℝ) + 1)) = y := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy.1.le,
        show ((2 * k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 by push_cast; ring,
        mul_one_div_cancel hk_hi.ne', Real.rpow_one]
    rwa [hpow_eq] at hr

/-- Limit `lim_{k → ∞} yR k = 1`. -/
theorem tendsto_yR_atTop : Filter.Tendsto yR Filter.atTop (𝓝 1) := by
  have hs := sqrt_two_sub_one_mem_Ioo
  have hlin : Filter.Tendsto (fun k : ℕ ↦ 2 * (k : ℝ) - 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right _ (-1)
      ((Filter.tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 2)).mpr
        tendsto_natCast_atTop_atTop)
  have hexp : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / (2 * (k : ℝ) - 1)) Filter.atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hlin
  have hlo : Filter.Tendsto
      (fun k : ℕ ↦ (Real.sqrt 2 - 1) ^ (1 / (2 * (k : ℝ) - 1))) Filter.atTop (𝓝 1) := by
    simpa only [Real.rpow_zero] using
      (tendsto_const_nhds (x := Real.sqrt 2 - 1)).rpow hexp (Or.inl hs.1.ne')
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · exact Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ (yR_bounds hk).1.le⟩
  · exact Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ (yR_mem_Ioo hk).2.le⟩

private lemma rpow_inv_two_mul_shift_asymptotic (a δ : ℝ) (ha : 0 < a) (hδ : |δ| ≤ 1) :
    (fun k : ℕ ↦ a ^ (1 / (2 * (k : ℝ) + δ)) - (1 + Real.log a / (2 * (k : ℝ)))) =O[Filter.atTop]
      (fun k : ℕ ↦ 1 / (k : ℝ) ^ 2) := by
  set c : ℝ := Real.log a
  obtain ⟨N0, hN0⟩ := exists_nat_gt (|c| + 2)
  refine Asymptotics.isBigO_iff.mpr ⟨4 * c ^ 2 + 2 * |c| + 1, Filter.eventually_atTop.mpr ⟨N0, ?_⟩⟩
  intro k hk
  have hk_ge : |c| + 2 < (k : ℝ) := lt_of_lt_of_le hN0 (Nat.cast_le.mpr hk)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith [abs_nonneg c]
  have h1k : (1 : ℝ) ≤ (k : ℝ) := by linarith [abs_nonneg c]
  have hd_ge : (k : ℝ) ≤ 2 * (k : ℝ) + δ := by linarith [neg_abs_le δ]
  have hd_pos : 0 < 2 * (k : ℝ) + δ := lt_of_lt_of_le hk_pos hd_ge
  set x : ℝ := c / (2 * (k : ℝ) + δ)
  have hx_abs : |x| ≤ |c| / (k : ℝ) := by
    dsimp only [x]; rw [abs_div, abs_of_pos hd_pos]
    exact div_le_div_of_nonneg_left (abs_nonneg c) hk_pos hd_ge
  have hx_le1 : |x| ≤ 1 := hx_abs.trans ((div_le_one hk_pos).mpr (by linarith))
  have hexp_eq : a ^ (1 / (2 * (k : ℝ) + δ)) = Real.exp x := by
    rw [Real.rpow_def_of_pos ha,
      show Real.log a * (1 / (2 * (k : ℝ) + δ)) = x by dsimp [x, c]; ring]
  have hrem := Real.abs_exp_sub_one_sub_id_le hx_le1
  have hx_diff : |x - c / (2 * (k : ℝ))| ≤ |c| / (k : ℝ) ^ 2 := by
    have hdiff_eq : x - c / (2 * (k : ℝ)) = -(c * δ) / (2 * (k : ℝ) * (2 * (k : ℝ) + δ)) := by
      dsimp only [x]; field_simp [hk_pos.ne', hd_pos.ne']; ring
    rw [hdiff_eq, abs_div, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 2 * (k : ℝ) * _)]
    have hden_ge : (k : ℝ) ^ 2 ≤ 2 * (k : ℝ) * (2 * (k : ℝ) + δ) := by nlinarith
    calc |c| * |δ| / (2 * (k : ℝ) * (2 * (k : ℝ) + δ))
        ≤ |c| * 1 / (k : ℝ) ^ 2 := by gcongr
      _ = |c| / (k : ℝ) ^ 2 := by ring
  have hx2 : x ^ 2 ≤ c ^ 2 / (k : ℝ) ^ 2 := by
    rw [← sq_abs, ← sq_abs c, ← div_pow]; exact pow_le_pow_left₀ (abs_nonneg x) hx_abs 2
  rw [hexp_eq, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / (k : ℝ) ^ 2)]
  have htri : |Real.exp x - (1 + c / (2 * (k : ℝ)))| ≤
      |Real.exp x - 1 - x| + |x - c / (2 * (k : ℝ))| := by
    rw [show Real.exp x - (1 + c / (2 * (k : ℝ))) =
      (Real.exp x - 1 - x) + (x - c / (2 * (k : ℝ))) by ring]
    exact abs_add_le _ _
  calc |Real.exp x - (1 + c / (2 * (k : ℝ)))|
      ≤ c ^ 2 / (k : ℝ) ^ 2 + |c| / (k : ℝ) ^ 2 := by linarith
    _ = (c ^ 2 + |c|) * (1 / (k : ℝ) ^ 2) := by ring
    _ ≤ (4 * c ^ 2 + 2 * |c| + 1) * (1 / (k : ℝ) ^ 2) := by
        have h1k2 : 0 ≤ 1 / (k : ℝ) ^ 2 := by positivity
        nlinarith [sq_nonneg c, abs_nonneg c]

/-- Second-order asymptotic expansion `1 + ln(√2 - 1) / (2k) + O(1 / k²)` of the lower bound in
`yR_bounds`. -/
theorem yR_lowerBound_asymptotic :
    (fun k : ℕ ↦ (Real.sqrt 2 - 1) ^ (1 / (2 * (k : ℝ) - 1)) -
        (1 + Real.log (Real.sqrt 2 - 1) / (2 * (k : ℝ)))) =O[Filter.atTop]
      (fun k : ℕ ↦ 1 / (k : ℝ) ^ 2) := by
  simpa only [sub_eq_add_neg] using
    rpow_inv_two_mul_shift_asymptotic (Real.sqrt 2 - 1) (-1) sqrt_two_sub_one_mem_Ioo.1
      (by norm_num)

/-- Second-order asymptotic expansion `1 + ln(√2 - 1) / (2k) + O(1 / k²)` of the upper bound in
`yR_bounds`. -/
theorem yR_upperBound_asymptotic :
    (fun k : ℕ ↦ (Real.sqrt 2 - 1) ^ (1 / (2 * (k : ℝ) + 1)) -
        (1 + Real.log (Real.sqrt 2 - 1) / (2 * (k : ℝ)))) =O[Filter.atTop]
      (fun k : ℕ ↦ 1 / (k : ℝ) ^ 2) :=
  rpow_inv_two_mul_shift_asymptotic (Real.sqrt 2 - 1) 1 sqrt_two_sub_one_mem_Ioo.1 (by norm_num)

/-- Second-order asymptotic expansion `yR k = 1 + ln(√2 - 1) / (2k) + O(1 / k²)` as `k → ∞`. -/
theorem yR_asymptotic :
    (fun k : ℕ ↦ yR k - (1 + Real.log (Real.sqrt 2 - 1) / (2 * (k : ℝ)))) =O[Filter.atTop]
      (fun k : ℕ ↦ 1 / (k : ℝ) ^ 2) := by
  obtain ⟨C1, hC1⟩ := Asymptotics.isBigO_iff.mp yR_lowerBound_asymptotic
  obtain ⟨C2, hC2⟩ := Asymptotics.isBigO_iff.mp yR_upperBound_asymptotic
  refine Asymptotics.isBigO_iff.mpr ⟨|C1| + |C2|, ?_⟩
  filter_upwards [hC1, hC2, Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ yR_bounds hk⟩] with
    k hk1 hk2 ⟨hlo, hhi⟩
  rw [Real.norm_eq_abs] at hk1 hk2 ⊢
  set t : ℝ := 1 + Real.log (Real.sqrt 2 - 1) / (2 * (k : ℝ))
  have habs : |yR k - t| ≤
      |(Real.sqrt 2 - 1) ^ (1 / (2 * (k : ℝ) - 1)) - t| +
        |(Real.sqrt 2 - 1) ^ (1 / (2 * (k : ℝ) + 1)) - t| := by
    rw [abs_le]
    exact ⟨by linarith [neg_abs_le ((Real.sqrt 2 - 1) ^ (1 / (2 * (k : ℝ) - 1)) - t),
      abs_nonneg ((Real.sqrt 2 - 1) ^ (1 / (2 * (k : ℝ) + 1)) - t)],
      by linarith [le_abs_self ((Real.sqrt 2 - 1) ^ (1 / (2 * (k : ℝ) + 1)) - t),
        abs_nonneg ((Real.sqrt 2 - 1) ^ (1 / (2 * (k : ℝ) - 1)) - t)]⟩
  calc |yR k - t|
      ≤ C1 * ‖1 / (k : ℝ) ^ 2‖ + C2 * ‖1 / (k : ℝ) ^ 2‖ := by linarith
    _ ≤ (|C1| + |C2|) * ‖1 / (k : ℝ) ^ 2‖ := by
        nlinarith [le_abs_self C1, le_abs_self C2, norm_nonneg (1 / (k : ℝ) ^ 2)]

/-! ### 3. Auxiliary function `Θ(y, k)` and unique root `y_L(k, θ)` of `P_{L, k, θ}` -/

/-- Auxiliary threshold function `Θ(y, k) = 2 y² (1 - y^{4k}) / ((1 + y²) (1 - y^{4k+2}))`. -/
noncomputable def thetaAux (y : ℝ) (k : ℕ) : ℝ :=
  2 * y ^ 2 * (1 - y ^ (4 * k)) / ((1 + y ^ 2) * (1 - y ^ (4 * k + 2)))
/-- Definitional expansion of `thetaAux`. -/
theorem thetaAux_def (y : ℝ) (k : ℕ) :
    thetaAux y k = 2 * y ^ 2 * (1 - y ^ (4 * k)) / ((1 + y ^ 2) * (1 - y ^ (4 * k + 2))) := by rfl
/-- Evaluation of `thetaAux`. -/
@[simp, grind =] theorem thetaAux_apply (y : ℝ) (k : ℕ) :
    thetaAux y k = 2 * y ^ 2 * (1 - y ^ (4 * k)) / ((1 + y ^ 2) * (1 - y ^ (4 * k + 2))) := by rfl

/-- Linear-in-`θ` factorization `polyPL k θ y = (1 + y²) (1 - y^{4k+2}) (θ - thetaAux y k)` for
`y ∈ (0, 1)`. -/
theorem polyPL_eq_mul_sub_thetaAux (k : ℕ) (θ : ℝ) {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    polyPL k θ y = (1 + y ^ 2) * (1 - y ^ (4 * k + 2)) * (θ - thetaAux y k) := by
  have h1y4 : 1 - y ^ (4 * k + 2) ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ hy.1.le hy.2 (by omega))).ne'
  have h1y2 : 1 + y ^ 2 ≠ 0 := by positivity
  have hpow : y ^ (4 * k + 4) = y ^ 2 * y ^ (4 * k + 2) := by rw [← pow_add]; congr 1; omega
  rw [polyPL_apply, thetaAux_apply, hpow]; field_simp [h1y2, h1y4]; ring

/-- For `y ∈ (0, 1)`, `polyPL k θ y < 0 ↔ θ < thetaAux y k`. -/
theorem polyPL_lt_zero_iff_lt_thetaAux (k : ℕ) (θ : ℝ) {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    polyPL k θ y < 0 ↔ θ < thetaAux y k := by
  have hpos : 0 < (1 + y ^ 2) * (1 - y ^ (4 * k + 2)) :=
    mul_pos (by positivity) (sub_pos.mpr (pow_lt_one₀ hy.1.le hy.2 (by omega)))
  rw [polyPL_eq_mul_sub_thetaAux k θ hy, mul_neg_iff]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ by linarith [h1.2]) (fun h2 ↦ by linarith [h2.1]),
    fun h ↦ Or.inl ⟨hpos, sub_neg.mpr h⟩⟩

/-- For `y ∈ (0, 1)`, `polyPL k θ y = 0 ↔ θ = thetaAux y k`. -/
theorem polyPL_eq_zero_iff_eq_thetaAux (k : ℕ) (θ : ℝ) {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    polyPL k θ y = 0 ↔ θ = thetaAux y k := by
  have hpos : (1 + y ^ 2) * (1 - y ^ (4 * k + 2)) ≠ 0 :=
    (mul_pos (by positivity) (sub_pos.mpr (pow_lt_one₀ hy.1.le hy.2 (by omega)))).ne'
  rw [polyPL_eq_mul_sub_thetaAux k θ hy, mul_eq_zero, or_iff_right hpos, sub_eq_zero]

/-- For `y ∈ (0, 1)`, `0 < polyPL k θ y ↔ thetaAux y k < θ`. -/
theorem polyPL_pos_iff_thetaAux_lt (k : ℕ) (θ : ℝ) {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    0 < polyPL k θ y ↔ thetaAux y k < θ := by
  have hpos : 0 < (1 + y ^ 2) * (1 - y ^ (4 * k + 2)) :=
    mul_pos (by positivity) (sub_pos.mpr (pow_lt_one₀ hy.1.le hy.2 (by omega)))
  rw [polyPL_eq_mul_sub_thetaAux k θ hy, mul_pos_iff]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ sub_pos.mp h1.2) (fun h2 ↦ by linarith [h2.1]),
    fun h ↦ Or.inl ⟨hpos, sub_pos.mpr h⟩⟩

private lemma one_sub_pow_eq_mul_geom_sum (z : ℝ) (n : ℕ) :
    1 - z ^ n = (1 - z) * ∑ i ∈ Finset.range n, z ^ i := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ← ih, pow_succ]; ring

/-- Right-hand limit `lim_{y → 0⁺} thetaAux y k = 0`. -/
theorem tendsto_thetaAux_zero (k : ℕ) :
    Filter.Tendsto (fun y ↦ thetaAux y k) (𝓝[>] 0) (𝓝 0) := by
  have hcont : ContinuousAt (fun y : ℝ ↦
      2 * y ^ 2 * (1 - y ^ (4 * k)) / ((1 + y ^ 2) * (1 - y ^ (4 * k + 2)))) 0 := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    norm_num [zero_pow (by omega : 4 * k + 2 ≠ 0)]
  have hval : 2 * (0 : ℝ) ^ 2 * (1 - 0 ^ (4 * k)) / ((1 + 0 ^ 2) * (1 - 0 ^ (4 * k + 2))) = 0 := by
    norm_num
  rw [show (fun y ↦ thetaAux y k) = fun y ↦
    2 * y ^ 2 * (1 - y ^ (4 * k)) / ((1 + y ^ 2) * (1 - y ^ (4 * k + 2))) from
    funext fun y ↦ thetaAux_apply y k]
  simpa only [hval] using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))

/-- Left-hand limit `lim_{y → 1⁻} thetaAux y k = 2k / (2k + 1)`. -/
theorem tendsto_thetaAux_one (k : ℕ) :
    Filter.Tendsto (fun y ↦ thetaAux y k) (𝓝[<] 1) (𝓝 ((2 * (k : ℝ)) / (2 * (k : ℝ) + 1))) := by
  set g : ℝ → ℝ := fun y ↦
    (2 * y ^ 2 * ∑ i ∈ Finset.range (2 * k), (y ^ 2) ^ i) /
      ((1 + y ^ 2) * ∑ i ∈ Finset.range (2 * k + 1), (y ^ 2) ^ i)
  have hg_cont : ContinuousAt g 1 := by
    dsimp only [g]
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]; positivity
  have hg1 : g 1 = (2 * (k : ℝ)) / (2 * (k : ℝ) + 1) := by
    dsimp only [g]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    push_cast; have hden : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hden]; ring
  have hev : g =ᶠ[𝓝[<] 1] (fun y ↦ thetaAux y k) := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with y hy
    have h1y2 : 1 - y ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2]
    have hn : 1 - y ^ (4 * k) = (1 - y ^ 2) * ∑ i ∈ Finset.range (2 * k), (y ^ 2) ^ i := by
      rw [show y ^ (4 * k) = (y ^ 2) ^ (2 * k) by rw [← pow_mul]; ring]
      exact one_sub_pow_eq_mul_geom_sum (y ^ 2) (2 * k)
    have hd : 1 - y ^ (4 * k + 2) = (1 - y ^ 2) * ∑ i ∈ Finset.range (2 * k + 1), (y ^ 2) ^ i := by
      rw [show y ^ (4 * k + 2) = (y ^ 2) ^ (2 * k + 1) by rw [← pow_mul]; ring]
      exact one_sub_pow_eq_mul_geom_sum (y ^ 2) (2 * k + 1)
    rw [thetaAux_apply, hn, hd]; dsimp only [g]
    have hsum_pos : 0 < ∑ i ∈ Finset.range (2 * k + 1), (y ^ 2) ^ i := by
      rw [Finset.sum_range_succ]; have hy0 := hy.1; positivity
    field_simp [h1y2, hsum_pos.ne']
  rw [← hg1]; exact (hg_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' hev

private lemma auxPolyP_tilde_pos {k : ℕ} (hk : 1 ≤ k) {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    0 < 1 - (2 * (k : ℝ) + 1) * y ^ (4 * k) + (2 * (k : ℝ) + 1) * y ^ (4 * k + 4) -
      y ^ (8 * k + 4) := by
  set z : ℝ := y ^ 2
  have hz0 : 0 < z := sq_pos_of_pos hy.1
  have hz1 : z < 1 := by dsimp [z]; nlinarith [hy.1, hy.2]
  have h1z2 : 0 < 1 - z ^ 2 := by nlinarith
  have hsq_sum : (∑ i ∈ Finset.range (2 * k + 1), (z ^ i - z ^ (2 * k - i)) ^ 2) =
      2 * (∑ i ∈ Finset.range (2 * k + 1), (z ^ 2) ^ i) - 2 * (2 * (k : ℝ) + 1) * z ^ (2 * k) := by
    have hterm : ∀ i ∈ Finset.range (2 * k + 1),
        (z ^ i - z ^ (2 * k - i)) ^ 2 =
          (z ^ 2) ^ i + (z ^ 2) ^ (2 * k - i) - 2 * z ^ (2 * k) := fun i hi ↦ by
      rw [Finset.mem_range] at hi
      have hmul : z ^ i * z ^ (2 * k - i) = z ^ (2 * k) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega)]
      have hp1 : (z ^ i) ^ 2 = (z ^ 2) ^ i := pow_right_comm z i 2
      have hp2 : (z ^ (2 * k - i)) ^ 2 = (z ^ 2) ^ (2 * k - i) := pow_right_comm z (2 * k - i) 2
      have h1 : (z ^ i - z ^ (2 * k - i)) ^ 2 =
          (z ^ i) ^ 2 + (z ^ (2 * k - i)) ^ 2 - 2 * (z ^ i * z ^ (2 * k - i)) := by ring
      rw [h1, hp1, hp2, hmul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hreflect : (∑ i ∈ Finset.range (2 * k + 1), (z ^ 2) ^ (2 * k - i)) =
        ∑ i ∈ Finset.range (2 * k + 1), (z ^ 2) ^ i := by
      simpa only [Nat.add_sub_cancel] using
        Finset.sum_range_reflect (fun j ↦ (z ^ 2) ^ j) (2 * k + 1)
    rw [hreflect, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hgeom := one_sub_pow_eq_mul_geom_sum (z ^ 2) (2 * k + 1)
  have hy4k : y ^ (4 * k) = z ^ (2 * k) := by
    dsimp [z]; rw [← pow_mul, show 2 * (2 * k) = 4 * k by omega]
  have hy4k4 : y ^ (4 * k + 4) = z ^ (2 * k) * z ^ 2 := by
    rw [pow_add, hy4k]; dsimp [z]; ring
  have hy8k4 : y ^ (8 * k + 4) = (z ^ 2) ^ (2 * k + 1) := by
    dsimp [z]; rw [← pow_mul, ← pow_mul]; congr 1; omega
  have hident : 2 * (1 - (2 * (k : ℝ) + 1) * y ^ (4 * k) +
        (2 * (k : ℝ) + 1) * y ^ (4 * k + 4) - y ^ (8 * k + 4)) =
      (1 - z ^ 2) * ∑ i ∈ Finset.range (2 * k + 1), (z ^ i - z ^ (2 * k - i)) ^ 2 := by
    rw [hsq_sum]
    have hmul_sum :
        (1 - z ^ 2) * (2 * ∑ i ∈ Finset.range (2 * k + 1), (z ^ 2) ^ i) =
          2 * (1 - (z ^ 2) ^ (2 * k + 1)) := by
      calc (1 - z ^ 2) * (2 * ∑ i ∈ Finset.range (2 * k + 1), (z ^ 2) ^ i)
          = 2 * ((1 - z ^ 2) * ∑ i ∈ Finset.range (2 * k + 1), (z ^ 2) ^ i) := by ring
        _ = 2 * (1 - (z ^ 2) ^ (2 * k + 1)) := by rw [← hgeom]
    have hrhs : (1 - z ^ 2) * (2 * ∑ i ∈ Finset.range (2 * k + 1), (z ^ 2) ^ i -
          2 * (2 * (k : ℝ) + 1) * z ^ (2 * k)) =
        2 * (1 - (z ^ 2) ^ (2 * k + 1)) -
          (1 - z ^ 2) * (2 * (2 * (k : ℝ) + 1) * z ^ (2 * k)) := by
      rw [mul_sub, hmul_sum]
    rw [hrhs, hy4k, hy4k4, hy8k4]; ring
  have hterm0 : 0 < (z ^ 0 - z ^ (2 * k - 0)) ^ 2 :=
    sq_pos_of_ne_zero (sub_ne_zero.mpr (pow_lt_one₀ hz0.le hz1 (by omega)).ne')
  have h0_mem : 0 ∈ Finset.range (2 * k + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ _)
  have hsum_pos : 0 < ∑ i ∈ Finset.range (2 * k + 1), (z ^ i - z ^ (2 * k - i)) ^ 2 :=
    lt_of_lt_of_le hterm0
      (Finset.single_le_sum (f := fun i ↦ (z ^ i - z ^ (2 * k - i)) ^ 2)
        (fun _ _ ↦ sq_nonneg _) h0_mem)
  have hprod_pos :
      0 < (1 - z ^ 2) * ∑ i ∈ Finset.range (2 * k + 1), (z ^ i - z ^ (2 * k - i)) ^ 2 :=
    mul_pos h1z2 hsum_pos
  linarith

/-- Strict monotonicity of `y ↦ thetaAux y k` on `(0, 1)` for `1 ≤ k`. -/
theorem strictMonoOn_thetaAux {k : ℕ} (hk : 1 ≤ k) :
    StrictMonoOn (fun y ↦ thetaAux y k) (Set.Ioo (0 : ℝ) 1) := by
  set num : ℝ → ℝ := fun y ↦ 2 * y ^ 2 - 2 * y ^ (4 * k + 2)
  set den : ℝ → ℝ := fun y ↦ 1 + y ^ 2 - y ^ (4 * k + 2) - y ^ (4 * k + 4)
  set dval : ℝ → ℝ := fun y ↦
    4 * y * (1 - (2 * (k : ℝ) + 1) * y ^ (4 * k) + (2 * (k : ℝ) + 1) * y ^ (4 * k + 4) -
      y ^ (8 * k + 4)) / (den y) ^ 2
  have hTheta_eq : (fun y ↦ thetaAux y k) = fun y ↦ num y / den y := by
    funext y; rw [thetaAux_apply]; dsimp only [num, den]
    have h1 : y ^ 2 * y ^ (4 * k) = y ^ (4 * k + 2) := by rw [← pow_add]; congr 1; omega
    have h2 : y ^ 2 * y ^ (4 * k + 2) = y ^ (4 * k + 4) := by rw [← pow_add]; congr 1; omega
    congr 1 <;> [linear_combination -2 * h1; linear_combination -h2]
  have hderiv : ∀ y ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun x ↦ thetaAux x k) (dval y) y := by
    intro y hy; rw [hTheta_eq]
    have hden_eq : den y = (1 + y ^ 2) * (1 - y ^ (4 * k + 2)) := by
      dsimp only [den]
      have h2 : y ^ 2 * y ^ (4 * k + 2) = y ^ (4 * k + 4) := by rw [← pow_add]; congr 1; omega
      linear_combination h2
    have hden_pos : 0 < den y := by
      rw [hden_eq]
      exact mul_pos (by positivity) (sub_pos.mpr (pow_lt_one₀ hy.1.le hy.2 (by omega)))
    have hnum_d : HasDerivAt num
        (2 * ((2 : ℕ) * y ^ 1) - 2 * (((4 * k + 2 : ℕ) : ℝ) * y ^ (4 * k + 1))) y := by
      dsimp only [num]
      exact ((hasDerivAt_pow 2 y).const_mul 2).sub ((hasDerivAt_pow (4 * k + 2) y).const_mul 2)
    have hden_d : HasDerivAt den
        ((0 + (2 : ℕ) * y ^ 1) - ((4 * k + 2 : ℕ) : ℝ) * y ^ (4 * k + 1) -
          ((4 * k + 4 : ℕ) : ℝ) * y ^ (4 * k + 3)) y := by
      dsimp only [den]
      exact (((hasDerivAt_const y 1).add (hasDerivAt_pow 2 y)).sub
        (hasDerivAt_pow (4 * k + 2) y)).sub (hasDerivAt_pow (4 * k + 4) y)
    convert hnum_d.div hden_d hden_pos.ne' using 1
    dsimp only [dval, num, den]; congr 1; push_cast
    have p1 : y ^ (4 * k + 1) = y * y ^ (4 * k) := by rw [← pow_succ']
    have p2 : y ^ (4 * k + 2) = y ^ 2 * y ^ (4 * k) := by rw [← pow_add]; congr 1; omega
    have p3 : y ^ (4 * k + 3) = y ^ 3 * y ^ (4 * k) := by rw [← pow_add]; congr 1; omega
    have p4 : y ^ (4 * k + 4) = y ^ 4 * y ^ (4 * k) := by rw [← pow_add]; congr 1; omega
    have p5 : y ^ (8 * k + 4) = y ^ 4 * (y ^ (4 * k)) ^ 2 := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    rw [p1, p2, p3, p4, p5]; ring
  have hcont : ContinuousOn (fun y ↦ thetaAux y k) (Set.Ioo (0 : ℝ) 1) :=
    fun y hy ↦ (hderiv y hy).continuousAt.continuousWithinAt
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioo (0 : ℝ) 1) hcont
    (by rw [isOpen_Ioo.interior_eq]; exact fun y hy ↦ (hderiv y hy).hasDerivWithinAt) ?_
  rw [isOpen_Ioo.interior_eq]; intro y hy
  have hden_eq : den y = (1 + y ^ 2) * (1 - y ^ (4 * k + 2)) := by
    dsimp only [den]
    have h2 : y ^ 2 * y ^ (4 * k + 2) = y ^ (4 * k + 4) := by rw [← pow_add]; congr 1; omega
    linear_combination h2
  have hden_pos : 0 < den y := by
    rw [hden_eq]
    exact mul_pos (by positivity) (sub_pos.mpr (pow_lt_one₀ hy.1.le hy.2 (by omega)))
  have hP := auxPolyP_tilde_pos hk hy; have hy0 := hy.1; dsimp only [dval]; positivity

/-- For `1 ≤ k` and `y ∈ (0, 1)`, `thetaAux y k` lies strictly in `(0, 2k / (2k + 1))`. -/
theorem thetaAux_mem_Ioo {k : ℕ} (hk : 1 ≤ k) {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    thetaAux y k ∈ Set.Ioo (0 : ℝ) ((2 * (k : ℝ)) / (2 * (k : ℝ) + 1)) := by
  have hpos : 0 < thetaAux y k := by
    rw [thetaAux_apply]
    have hy0 := hy.1
    have h1 : 0 < 1 - y ^ (4 * k) := sub_pos.mpr (pow_lt_one₀ hy.1.le hy.2 (by omega))
    have h2 : 0 < 1 - y ^ (4 * k + 2) := sub_pos.mpr (pow_lt_one₀ hy.1.le hy.2 (by omega))
    positivity
  set w : ℝ := (y + 1) / 2
  have hw : w ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [w]; linarith [hy.1], by dsimp [w]; linarith [hy.2]⟩
  have hlt_w : thetaAux y k < thetaAux w k :=
    strictMonoOn_thetaAux hk hy hw (by dsimp [w]; linarith [hy.2])
  have hw_le : thetaAux w k ≤ (2 * (k : ℝ)) / (2 * (k : ℝ) + 1) := by
    refine ge_of_tendsto (tendsto_thetaAux_one k) ?_
    filter_upwards [Ioo_mem_nhdsLT hw.2] with x hx
    exact (strictMonoOn_thetaAux hk hw ⟨by linarith [hw.1, hx.1], hx.2⟩ hx.1).le
  exact ⟨hpos, lt_of_lt_of_le hlt_w hw_le⟩

/-- For `1 ≤ k`, `2k / (2k + 1) ≤ θ` (in particular `2k / (2k + 1) ≤ θ ≤ 1`), and `y ∈ (0, 1)`,
`polyPL k θ y` is strictly positive. -/
theorem polyPL_pos_of_ge_two_mul_div {k : ℕ} (hk : 1 ≤ k) {θ : ℝ}
    (hθ : (2 * (k : ℝ)) / (2 * (k : ℝ) + 1) ≤ θ) {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    0 < polyPL k θ y :=
  (polyPL_pos_iff_thetaAux_lt k θ hy).mpr (lt_of_lt_of_le (thetaAux_mem_Ioo hk hy).2 hθ)

/-- For `1 ≤ k` and `θ ∈ (0, 2k / (2k + 1))`, `polyPL k θ` has a unique root in `(0, 1)`. -/
theorem existsUnique_polyPL_eq_zero {k : ℕ} (hk : 1 ≤ k) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) ((2 * (k : ℝ)) / (2 * (k : ℝ) + 1))) :
    ∃! y : ℝ, y ∈ Set.Ioo (0 : ℝ) 1 ∧ polyPL k θ y = 0 := by
  obtain ⟨a, ha_mem, ha_lt⟩ : ∃ a ∈ Set.Ioo (0 : ℝ) 1, thetaAux a k < θ := by
    obtain ⟨a, ha1, ha2⟩ := ((tendsto_thetaAux_zero k).eventually (gt_mem_nhds hθ.1) |>.and
      (Ioo_mem_nhdsGT zero_lt_one)).exists
    exact ⟨a, ha2, ha1⟩
  obtain ⟨b, hb_mem, hb_gt⟩ : ∃ b ∈ Set.Ioo a 1, θ < thetaAux b k := by
    obtain ⟨b, hb1, hb2⟩ := ((tendsto_thetaAux_one k).eventually (lt_mem_nhds hθ.2) |>.and
      (Ioo_mem_nhdsLT ha_mem.2)).exists
    exact ⟨b, hb2, hb1⟩
  have hcont : ContinuousOn (fun y ↦ thetaAux y k) (Set.Icc a b) := fun y hy ↦ by
    have h1y4 : (1 + y ^ 2) * (1 - y ^ (4 * k + 2)) ≠ 0 :=
      (mul_pos (by positivity) (sub_pos.mpr (pow_lt_one₀
        (lt_of_lt_of_le ha_mem.1 hy.1).le (lt_of_le_of_lt hy.2 hb_mem.2) (by omega)))).ne'
    have hnum_c : ContinuousAt (fun x : ℝ ↦ 2 * x ^ 2 * (1 - x ^ (4 * k))) y := by fun_prop
    have hden_c : ContinuousAt (fun x : ℝ ↦ (1 + x ^ 2) * (1 - x ^ (4 * k + 2))) y := by fun_prop
    rw [show (fun x ↦ thetaAux x k) = fun x ↦
      2 * x ^ 2 * (1 - x ^ (4 * k)) / ((1 + x ^ 2) * (1 - x ^ (4 * k + 2))) from
      funext fun x ↦ thetaAux_apply x k]
    exact (hnum_c.div hden_c h1y4).continuousWithinAt
  obtain ⟨y, hyIcc, hy_eq⟩ := intermediate_value_Icc hb_mem.1.le hcont ⟨ha_lt.le, hb_gt.le⟩
  have hyIoo : y ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le ha_mem.1 hyIcc.1, lt_of_le_of_lt hyIcc.2 hb_mem.2⟩
  refine ⟨y, ⟨hyIoo, (polyPL_eq_zero_iff_eq_thetaAux k θ hyIoo).mpr hy_eq.symm⟩, ?_⟩
  intro z ⟨hzIoo, hz0⟩
  exact (strictMonoOn_thetaAux hk).injOn hzIoo hyIoo
    (((polyPL_eq_zero_iff_eq_thetaAux k θ hzIoo).mp hz0).symm.trans hy_eq.symm)

/-- Unique root `y_L(k, θ) ∈ (0, 1)` of `polyPL k θ y = 0` for `1 ≤ k` and
`θ ∈ (0, 2k / (2k + 1))` (and `0` outside that parameter range). -/
noncomputable def yL (k : ℕ) (θ : ℝ) : ℝ :=
  if h : 1 ≤ k ∧ θ ∈ Set.Ioo (0 : ℝ) ((2 * (k : ℝ)) / (2 * (k : ℝ) + 1)) then
    (existsUnique_polyPL_eq_zero h.1 h.2).choose
  else 0

/-- Definitional expansion of `yL`. -/
theorem yL_def (k : ℕ) (θ : ℝ) :
    yL k θ =
      if h : 1 ≤ k ∧ θ ∈ Set.Ioo (0 : ℝ) ((2 * (k : ℝ)) / (2 * (k : ℝ) + 1)) then
        (existsUnique_polyPL_eq_zero h.1 h.2).choose
      else 0 := by rfl

/-- For `1 ≤ k` and `θ ∈ (0, 2k / (2k + 1))`, `yL k θ` lies strictly in `(0, 1)`. -/
theorem yL_mem_Ioo {k : ℕ} (hk : 1 ≤ k) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) ((2 * (k : ℝ)) / (2 * (k : ℝ) + 1))) :
    yL k θ ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [yL_def, dite_eq_left ⟨hk, hθ⟩]
  exact (existsUnique_polyPL_eq_zero hk hθ).choose_spec.1.1

/-- Root property `polyPL k θ (yL k θ) = 0` for `1 ≤ k` and `θ ∈ (0, 2k / (2k + 1))`. -/
theorem polyPL_yL {k : ℕ} (hk : 1 ≤ k) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) ((2 * (k : ℝ)) / (2 * (k : ℝ) + 1))) :
    polyPL k θ (yL k θ) = 0 := by
  rw [yL_def, dite_eq_left ⟨hk, hθ⟩]
  exact (existsUnique_polyPL_eq_zero hk hθ).choose_spec.1.2

/-- Evaluation `thetaAux (yL k θ) k = θ` for `1 ≤ k` and `θ ∈ (0, 2k / (2k + 1))`. -/
theorem thetaAux_yL {k : ℕ} (hk : 1 ≤ k) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) ((2 * (k : ℝ)) / (2 * (k : ℝ) + 1))) :
    thetaAux (yL k θ) k = θ :=
  ((polyPL_eq_zero_iff_eq_thetaAux k θ (yL_mem_Ioo hk hθ)).mp (polyPL_yL hk hθ)).symm

/-- For `y ∈ (0, yL k θ)`, `0 < polyPL k θ y` (`1 ≤ k`, `θ ∈ (0, 2k / (2k + 1))`). -/
theorem polyPL_pos_of_lt_yL {k : ℕ} (hk : 1 ≤ k) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) ((2 * (k : ℝ)) / (2 * (k : ℝ) + 1))) {y : ℝ}
    (hy : y ∈ Set.Ioo (0 : ℝ) (yL k θ)) : 0 < polyPL k θ y := by
  have hyL := yL_mem_Ioo hk hθ
  have hyIoo : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨hy.1, lt_trans hy.2 hyL.2⟩
  rw [polyPL_pos_iff_thetaAux_lt k θ hyIoo, ← thetaAux_yL hk hθ]
  exact strictMonoOn_thetaAux hk hyIoo hyL hy.2

/-- For `y ∈ (yL k θ, 1)`, `polyPL k θ y < 0` (`1 ≤ k`, `θ ∈ (0, 2k / (2k + 1))`). -/
theorem polyPL_lt_zero_of_yL_lt {k : ℕ} (hk : 1 ≤ k) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) ((2 * (k : ℝ)) / (2 * (k : ℝ) + 1))) {y : ℝ}
    (hy : y ∈ Set.Ioo (yL k θ) 1) : polyPL k θ y < 0 := by
  have hyL := yL_mem_Ioo hk hθ
  have hyIoo : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans hyL.1 hy.1, hy.2⟩
  rw [polyPL_lt_zero_iff_lt_thetaAux k θ hyIoo, ← thetaAux_yL hk hθ]
  exact strictMonoOn_thetaAux hk hyL hyIoo hy.1

/-- For `y ∈ (0, 1)`, `0 ≤ polyPL k θ y ↔ y ≤ yL k θ` (`1 ≤ k`, `θ ∈ (0, 2k / (2k + 1))`). -/
theorem polyPL_nonneg_iff_le_yL {k : ℕ} (hk : 1 ≤ k) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) ((2 * (k : ℝ)) / (2 * (k : ℝ) + 1))) {y : ℝ}
    (hy : y ∈ Set.Ioo (0 : ℝ) 1) : 0 ≤ polyPL k θ y ↔ y ≤ yL k θ := by
  have hyL := yL_mem_Ioo hk hθ
  have hpos : 0 < (1 + y ^ 2) * (1 - y ^ (4 * k + 2)) :=
    mul_pos (by positivity) (sub_pos.mpr (pow_lt_one₀ hy.1.le hy.2 (by omega)))
  rw [polyPL_eq_mul_sub_thetaAux k θ hy, mul_nonneg_iff_of_pos_left hpos, sub_nonneg]
  have hmono := (strictMonoOn_thetaAux hk).le_iff_le hy hyL
  rwa [thetaAux_yL hk hθ] at hmono

/-- Difference identity
`thetaAux y (k + 1) - thetaAux y k = 2 (1 - y²)² y^{4k+2} / ((1 - y^{4k+2}) (1 - y^{4k+6}))` for
`y ∈ (0, 1)`. -/
theorem thetaAux_sub_eq (k : ℕ) {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    thetaAux y (k + 1) - thetaAux y k =
      2 * (1 - y ^ 2) ^ 2 * y ^ (4 * k + 2) /
        ((1 - y ^ (4 * k + 2)) * (1 - y ^ (4 * k + 6))) := by
  have h1y2 : 1 + y ^ 2 ≠ 0 := by positivity
  have h42 : 1 - y ^ (4 * k + 2) ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ hy.1.le hy.2 (by omega))).ne'
  have h46 : 1 - y ^ (4 * k + 6) ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ hy.1.le hy.2 (by omega))).ne'
  rw [thetaAux_apply, thetaAux_apply, show 4 * (k + 1) = 4 * k + 4 by omega,
    show 4 * k + 4 + 2 = 4 * k + 6 by omega]
  have p2 : y ^ (4 * k + 2) = y ^ 2 * y ^ (4 * k) := by rw [← pow_add]; congr 1; omega
  have p4 : y ^ (4 * k + 4) = y ^ 4 * y ^ (4 * k) := by rw [← pow_add]; congr 1; omega
  have p6 : y ^ (4 * k + 6) = y ^ 6 * y ^ (4 * k) := by rw [← pow_add]; congr 1; omega
  field_simp [h1y2, h42, h46]; rw [p2, p4, p6]; ring

/-- Strict monotonicity `thetaAux y k < thetaAux y (k + 1)` in `k` for `y ∈ (0, 1)`. -/
theorem thetaAux_lt_succ (k : ℕ) {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    thetaAux y k < thetaAux y (k + 1) := by
  have hy0 := hy.1
  have h1y2 : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have h42 : 0 < 1 - y ^ (4 * k + 2) := sub_pos.mpr (pow_lt_one₀ hy.1.le hy.2 (by omega))
  have h46 : 0 < 1 - y ^ (4 * k + 6) := sub_pos.mpr (pow_lt_one₀ hy.1.le hy.2 (by omega))
  have hpos : 0 < 2 * (1 - y ^ 2) ^ 2 * y ^ (4 * k + 2) /
      ((1 - y ^ (4 * k + 2)) * (1 - y ^ (4 * k + 6))) := by positivity
  linarith [thetaAux_sub_eq k hy]

/-- Strict monotonicity `2k / (2k + 1) < 2(k + 1) / (2(k + 1) + 1)`. -/
theorem two_mul_div_lt_succ (k : ℕ) :
    (2 * (k : ℝ)) / (2 * (k : ℝ) + 1) <
      (2 * ((k + 1 : ℕ) : ℝ)) / (2 * ((k + 1 : ℕ) : ℝ) + 1) := by
  have hd1 : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
  have hd2 : (0 : ℝ) < 2 * ((k + 1 : ℕ) : ℝ) + 1 := by positivity
  rw [div_lt_div_iff₀ hd1 hd2]; push_cast; linarith

/-- Strict decrease `yL (k + 1) θ < yL k θ` in `k` for `1 ≤ k` and `0 < θ < 2k / (2k + 1)`. -/
theorem yL_succ_lt {k : ℕ} (hk : 1 ≤ k) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) ((2 * (k : ℝ)) / (2 * (k : ℝ) + 1))) :
    yL (k + 1) θ < yL k θ := by
  have hθ' : θ ∈ Set.Ioo (0 : ℝ) ((2 * ((k + 1 : ℕ) : ℝ)) / (2 * ((k + 1 : ℕ) : ℝ) + 1)) :=
    ⟨hθ.1, lt_trans hθ.2 (two_mul_div_lt_succ k)⟩
  have hy1 := yL_mem_Ioo hk hθ; have hy2 := yL_mem_Ioo (by omega : 1 ≤ k + 1) hθ'
  have hlt : thetaAux (yL (k + 1) θ) (k + 1) < thetaAux (yL k θ) (k + 1) := by
    calc thetaAux (yL (k + 1) θ) (k + 1) = θ := thetaAux_yL (by omega) hθ'
      _ = thetaAux (yL k θ) k := (thetaAux_yL hk hθ).symm
      _ < thetaAux (yL k θ) (k + 1) := thetaAux_lt_succ k hy1
  by_contra hle; push Not at hle
  exact absurd ((strictMonoOn_thetaAux (by omega)).le_iff_le hy1 hy2 |>.mpr hle) (not_le.mpr hlt)

/-- Strict lower bound `√(θ / (2 - θ)) < yL k θ` for `1 ≤ k` and `θ ∈ (0, 2k / (2k + 1))`. -/
theorem yL_limit_lower_bound {k : ℕ} (hk : 1 ≤ k) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) ((2 * (k : ℝ)) / (2 * (k : ℝ) + 1))) :
    Real.sqrt (θ / (2 - θ)) < yL k θ := by
  have hθ0 := hθ.1
  have hθ1 : θ < 1 := by
    have : (2 * (k : ℝ)) / (2 * (k : ℝ) + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    linarith [hθ.2]
  set ys : ℝ := Real.sqrt (θ / (2 - θ))
  have hys_sq : ys ^ 2 = θ / (2 - θ) := Real.sq_sqrt (div_nonneg hθ0.le (by linarith))
  have hys_eq : 2 * ys ^ 2 / (1 + ys ^ 2) = θ := by
    rw [hys_sq]; field_simp [show (2 - θ : ℝ) ≠ 0 by linarith]; ring
  set y : ℝ := yL k θ
  have hy := yL_mem_Ioo hk hθ
  have haux_lt : thetaAux y k < 2 * y ^ 2 / (1 + y ^ 2) := by
    rw [thetaAux_apply]
    have h42 : 0 < 1 - y ^ (4 * k + 2) := sub_pos.mpr (pow_lt_one₀ hy.1.le hy.2 (by omega))
    have hlt : 1 - y ^ (4 * k) < 1 - y ^ (4 * k + 2) := by
      have := pow_lt_pow_right_of_lt_one₀ hy.1 hy.2 (by omega : 4 * k < 4 * k + 2); linarith
    have hy0 := hy.1
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hmul : 2 * y ^ 2 * (1 - y ^ (4 * k)) < 2 * y ^ 2 * (1 - y ^ (4 * k + 2)) :=
      mul_lt_mul_of_pos_left hlt (by positivity)
    nlinarith [sq_pos_of_pos hy0]
  have hfrac_lt : 2 * ys ^ 2 / (1 + ys ^ 2) < 2 * y ^ 2 / (1 + y ^ 2) := by
    rwa [hys_eq, ← thetaAux_yL hk hθ]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hfrac_lt
  have hsq_lt : ys ^ 2 < y ^ 2 := by linarith
  have hys_nn : 0 ≤ ys := Real.sqrt_nonneg _
  nlinarith [hy.1]

/-- For `θ ∈ (0, 1)`, `√(θ / (2 - θ)) ∈ (0, 1)` and `lim_{k → ∞} yL k θ = √(θ / (2 - θ))`. -/
theorem tendsto_yL_atTop {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    Real.sqrt (θ / (2 - θ)) ∈ Set.Ioo (0 : ℝ) 1 ∧
      Filter.Tendsto (fun k ↦ yL k θ) Filter.atTop (𝓝 (Real.sqrt (θ / (2 - θ)))) := by
  rcases hθ with ⟨hθ0, hθ1⟩
  set ys : ℝ := Real.sqrt (θ / (2 - θ))
  have hfrac_pos : 0 < θ / (2 - θ) := div_pos hθ0 (by linarith)
  have hfrac_lt1 : θ / (2 - θ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hys_pos : 0 < ys := Real.sqrt_pos.mpr hfrac_pos
  have hys_sq : ys ^ 2 = θ / (2 - θ) := Real.sq_sqrt hfrac_pos.le
  have hys_lt1 : ys < 1 := by nlinarith
  refine ⟨⟨hys_pos, hys_lt1⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  set y' : ℝ := min ((ys + 1) / 2) (ys + ε / 2)
  have hy'_gt : ys < y' := lt_min (by linarith) (by linarith)
  have hy'_lt1 : y' < 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hy'_mem : y' ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans hys_pos hy'_gt, hy'_lt1⟩
  have hy'_le_eps : y' < ys + ε := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hlim_gt : θ < 2 * y' ^ 2 / (1 + y' ^ 2) := by
    have hys_eq : θ = 2 * ys ^ 2 / (1 + ys ^ 2) := by
      rw [hys_sq]; field_simp [show (2 - θ : ℝ) ≠ 0 by linarith]; ring
    rw [hys_eq, div_lt_div_iff₀ (by positivity) (by positivity)]
    have : ys ^ 2 < y' ^ 2 := pow_lt_pow_left₀ hy'_gt hys_pos.le (by norm_num)
    linarith
  have htend_aux : Filter.Tendsto (fun k : ℕ ↦ thetaAux y' k) Filter.atTop
      (𝓝 (2 * y' ^ 2 / (1 + y' ^ 2))) := by
    have hp0 := tendsto_pow_atTop_nhds_zero_of_lt_one hy'_mem.1.le hy'_lt1
    have hp4k : Filter.Tendsto (fun k : ℕ ↦ y' ^ (4 * k)) Filter.atTop (𝓝 0) :=
      hp0.comp (Filter.tendsto_id.const_mul_atTop' (by norm_num : 0 < 4))
    have hp4k2 : Filter.Tendsto (fun k : ℕ ↦ y' ^ (4 * k + 2)) Filter.atTop (𝓝 0) :=
      hp0.comp ((Filter.tendsto_add_atTop_nat 2).comp
        (Filter.tendsto_id.const_mul_atTop' (by norm_num : 0 < 4)))
    have hnum : Filter.Tendsto (fun k : ℕ ↦ 2 * y' ^ 2 * (1 - y' ^ (4 * k))) Filter.atTop
        (𝓝 (2 * y' ^ 2 * (1 - 0))) :=
      (tendsto_const_nhds.sub hp4k).const_mul (2 * y' ^ 2)
    have hden : Filter.Tendsto (fun k : ℕ ↦ (1 + y' ^ 2) * (1 - y' ^ (4 * k + 2))) Filter.atTop
        (𝓝 ((1 + y' ^ 2) * (1 - 0))) :=
      (tendsto_const_nhds.sub hp4k2).const_mul (1 + y' ^ 2)
    have hdiv := hnum.div hden (by positivity)
    simpa only [sub_zero, mul_one, Pi.div_apply] using hdiv.congr fun k ↦ (thetaAux_apply y' k).symm
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp (htend_aux.eventually (lt_mem_nhds hlim_gt))
  obtain ⟨N2, hN2⟩ := exists_nat_gt (θ / (2 * (1 - θ)) + 1)
  refine ⟨max 1 (max N1 N2), fun k hk ↦ ?_⟩
  have hk1 : 1 ≤ k := le_trans (le_max_left _ _) hk
  have hkN1 : N1 ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
  have hkN2 : N2 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
  have hθ_lt : θ < (2 * (k : ℝ)) / (2 * (k : ℝ) + 1) := by
    have hk_gt : θ / (2 * (1 - θ)) + 1 < (k : ℝ) := lt_of_lt_of_le hN2 (Nat.cast_le.mpr hkN2)
    have h1m : 0 < 2 * (1 - θ) := by linarith
    have hlt_mul := (div_lt_iff₀ h1m).mp (by linarith : θ / (2 * (1 - θ)) < (k : ℝ))
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hθ_mem : θ ∈ Set.Ioo (0 : ℝ) ((2 * (k : ℝ)) / (2 * (k : ℝ) + 1)) := ⟨hθ0, hθ_lt⟩
  have hlo : ys < yL k θ := yL_limit_lower_bound hk1 hθ_mem
  have hhi : yL k θ < y' := by
    have haux_lt : thetaAux (yL k θ) k < thetaAux y' k := by
      rw [thetaAux_yL hk1 hθ_mem]; exact hN1 k hkN1
    by_contra hge; push Not at hge
    exact absurd ((strictMonoOn_thetaAux hk1).le_iff_le hy'_mem (yL_mem_Ioo hk1 hθ_mem) |>.mpr hge)
      (not_le.mpr haux_lt)
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hlo)]; linarith

/-- Strict monotonicity of `θ ↦ yL k θ` on `(0, 2k / (2k + 1))` for `1 ≤ k`. -/
theorem strictMonoOn_yL {k : ℕ} (hk : 1 ≤ k) :
    StrictMonoOn (yL k) (Set.Ioo (0 : ℝ) ((2 * (k : ℝ)) / (2 * (k : ℝ) + 1))) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hlt
  have hy₁ := yL_mem_Ioo hk hθ₁; have hy₂ := yL_mem_Ioo hk hθ₂
  have haux_lt : thetaAux (yL k θ₁) k < thetaAux (yL k θ₂) k := by
    rwa [thetaAux_yL hk hθ₁, thetaAux_yL hk hθ₂]
  by_contra hge; push Not at hge
  exact absurd ((strictMonoOn_thetaAux hk).le_iff_le hy₂ hy₁ |>.mpr hge) (not_le.mpr haux_lt)

/-- Right-hand limit `lim_{θ → 0⁺} yL k θ = 0` for `1 ≤ k`. -/
theorem tendsto_yL_zero {k : ℕ} (hk : 1 ≤ k) :
    Filter.Tendsto (yL k) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set y' : ℝ := min (1 / 2) (ε / 2)
  have hy' : y' ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_min (by norm_num) (by linarith),
    lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩
  have haux := thetaAux_mem_Ioo hk hy'
  refine ⟨thetaAux y' k, haux.1, fun θ hθ_pos hθ_dist ↦ ?_⟩
  rw [Set.mem_Ioi] at hθ_pos; rw [Real.dist_eq, sub_zero, abs_of_pos hθ_pos] at hθ_dist
  have hθ_mem : θ ∈ Set.Ioo (0 : ℝ) ((2 * (k : ℝ)) / (2 * (k : ℝ) + 1)) :=
    ⟨hθ_pos, lt_trans hθ_dist haux.2⟩
  have hyL := yL_mem_Ioo hk hθ_mem
  have hlt : yL k θ < y' := by
    by_contra hge; push Not at hge
    have := (strictMonoOn_thetaAux hk).le_iff_le hy' hyL |>.mpr hge
    rw [thetaAux_yL hk hθ_mem] at this; linarith
  have hy'_eps : y' < ε := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  rw [Real.dist_eq, sub_zero, abs_of_pos hyL.1]; linarith

/-- Left-hand limit `lim_{θ → (2k/(2k+1))⁻} yL k θ = 1` for `1 ≤ k`. -/
theorem tendsto_yL_two_mul_div {k : ℕ} (hk : 1 ≤ k) :
    Filter.Tendsto (yL k) (𝓝[<] ((2 * (k : ℝ)) / (2 * (k : ℝ) + 1))) (𝓝 1) := by
  set B : ℝ := (2 * (k : ℝ)) / (2 * (k : ℝ) + 1)
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set y' : ℝ := max (1 / 2) (1 - ε / 2)
  have hy' : y' ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    max_lt (by norm_num) (by linarith)⟩
  have haux := thetaAux_mem_Ioo hk hy'
  refine ⟨B - thetaAux y' k, sub_pos.mpr haux.2, fun θ hθ_lt hθ_dist ↦ ?_⟩
  rw [Set.mem_Iio] at hθ_lt; rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hθ_lt)] at hθ_dist
  have hθ_gt : thetaAux y' k < θ := by linarith
  have hθ_mem : θ ∈ Set.Ioo (0 : ℝ) B := ⟨lt_trans haux.1 hθ_gt, hθ_lt⟩
  have hyL := yL_mem_Ioo hk hθ_mem
  have hgt : y' < yL k θ := by
    by_contra hle; push Not at hle
    have := (strictMonoOn_thetaAux hk).le_iff_le hyL hy' |>.mpr hle
    rw [thetaAux_yL hk hθ_mem] at this; linarith
  have hy'_ge : 1 - ε / 2 ≤ y' := le_max_right _ _
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hyL.2)]; linarith

end Papers.arxiv_2105_07403
