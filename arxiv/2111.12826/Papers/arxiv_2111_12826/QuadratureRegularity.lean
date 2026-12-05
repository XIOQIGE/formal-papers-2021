module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dang Quang A, Pham Huy Dien, Dang Quang
   Long, "Numerical solution of a nonlinear functional integro-differential equation",
   arXiv:2111.12826, https://arxiv.org/abs/2111.12826. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
- Title: Numerical solution of a nonlinear functional integro-differential equation
- Authors: Dang Quang A, Pham Huy Dien, Dang Quang Long
- Source: arXiv:2111.12826 (arXiv:2111.12826v1), https://arxiv.org/abs/2111.12826
- Copyright: Copyright © 2021 Dang Quang A, Pham Huy Dien, Dang Quang Long
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- Disclaimer: Provided without warranties of any kind (see CC BY 4.0, Section 5).
- Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
- Non-endorsement: Nothing herein implies endorsement by the original authors or licensor.
-/

public import Papers.arxiv_2111_12826.ExistencePositivity

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Compound Trapezoidal Quadrature and $C^2$ Regularity Propagation

Uniform grid nodes, compound trapezoidal quadrature error bounds of order $O(h^2)$, and $C^2$
regularity propagation through the Fredholm operators $\mathcal{K}_0, \mathcal{K}_1$ and the
nonlinear fixed-point operator $A$, formalized under standard Lean axioms for
`arXiv:2111.12826v1`.

## Main declarations

* `Papers.arxiv_2111_12826.gridNode`, `Papers.arxiv_2111_12826.trapWeight`,
  `Papers.arxiv_2111_12826.trapQuad`: uniform grid $\bar{\omega}_h = \{i / N\}_{i=0}^N$,
  trapezoidal weights $\rho_j$, and compound trapezoidal quadrature rule on $[0, 1]$, with
  linearity, supremum bounds (`abs_trapQuad_le`, `abs_trapQuad_sub_le`), exactness on constants
  (`trapQuad_const`), and second-order Peano error bound (`abs_integral_sub_trapQuad_le`).
* `Papers.arxiv_2111_12826.abs_navierGreenOp_sub_trapQuad_le`,
  `Papers.arxiv_2111_12826.proposition2_trapQuad_error`: uniform $O(h^2)$ quadrature error for
  $\int_0^1 G(x, t)\psi(t)\,dt$ and $\int_0^1 G(\varphi(x_i), t)\psi(t)\,dt$ when
  $\psi \in C^2([0, 1])$.
* `Papers.arxiv_2111_12826.abs_fredholmOp_sub_trapQuad_le`: uniform $O(h^2)$ quadrature error
  for $\int_0^1 k(x, t)u(t)\,dt$ when $k \in C^2([0, 1]^2)$ and $u \in C^2([0, 1])$.
* `Papers.arxiv_2111_12826.contDiffOn_two_fredholmOp`,
  `Papers.arxiv_2111_12826.contDiffOn_two_functionalFredholmOp`,
  `Papers.arxiv_2111_12826.contDiffOn_two_fideOperator`: preservation of $C^2([0, 1])$
  regularity under $\mathcal{K}_0$, $\mathcal{K}_1$, and the nonlinear operator $A$.

## Source correspondence

* `ADL2Archive.tex`, Section 3:
  * Line 324 (uniform grid $\bar{\omega}_h$): `gridNode`, `gridNode_mem_Icc`.
  * Lines 340–347 (trapezoidal weights $\rho_j$): `trapWeight`, `trapQuad`.
  * Proposition 1 (`\label{prop1}`, lines 387–390, $C^2$ propagation):
    `contDiffOn_two_fredholmOp`, `contDiffOn_two_functionalFredholmOp`,
    `contDiffOn_two_fideOperator`.
  * Proposition 2 (`\label{prop2}`, `\eqref{eq:prop2}`, lines 397–406):
    `abs_integral_sub_trapQuad_le`, `abs_navierGreenOp_sub_trapQuad_le`,
    `proposition2_trapQuad_error`.

## Formalization Notes

* None.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_12826

open MeasureTheory Set Filter Topology
open scoped ContDiff BigOperators

/-! ### Part 1: Uniform grid nodes and compound trapezoidal quadrature -/

/-- Uniform grid node `x_i = i / N` on `[0, 1]` for `i : Fin (N + 1)`. -/
def gridNode (N : ℕ) (i : Fin (N + 1)) : ℝ :=
  (i.val : ℝ) / (N : ℝ)

theorem gridNode_def (N : ℕ) (i : Fin (N + 1)) :
    gridNode N i = (i.val : ℝ) / (N : ℝ) := by rfl

/-- Every uniform grid node lies in `[0, 1]` when `1 ≤ N`. -/
theorem gridNode_mem_Icc {N : ℕ} (hN : 1 ≤ N) (i : Fin (N + 1)) :
    gridNode N i ∈ Icc (0 : ℝ) 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hN)
  rw [gridNode_def, mem_Icc]
  refine ⟨div_nonneg (Nat.cast_nonneg _) hN_pos.le, ?_⟩
  rw [div_le_one hN_pos]
  exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.isLt)

/-- Compound trapezoidal quadrature weight `ρ_j` (`1 / 2` at endpoints `0, N`, `1` in interior). -/
def trapWeight (N : ℕ) (j : Fin (N + 1)) : ℝ :=
  if j.val = 0 ∨ j.val = N then 1 / 2 else 1

theorem trapWeight_def (N : ℕ) (j : Fin (N + 1)) :
    trapWeight N j = if j.val = 0 ∨ j.val = N then 1 / 2 else 1 := by rfl

theorem trapWeight_nonneg (N : ℕ) (j : Fin (N + 1)) : 0 ≤ trapWeight N j := by
  rw [trapWeight_def]
  split_ifs <;> norm_num

/-- Compound trapezoidal quadrature sum `∑ j, (1 / N) * ρ_j * g j` on `[0, 1]`. -/
def trapQuad (N : ℕ) (g : Fin (N + 1) → ℝ) : ℝ :=
  ∑ j : Fin (N + 1), (1 / (N : ℝ)) * trapWeight N j * g j

theorem trapQuad_def (N : ℕ) (g : Fin (N + 1) → ℝ) :
    trapQuad N g = ∑ j : Fin (N + 1), (1 / (N : ℝ)) * trapWeight N j * g j := by rfl

private lemma sum_trapWeight_eq_sum_pairs {n : ℕ} (f : ℕ → ℝ) :
    (∑ j ∈ Finset.range (n + 2),
        (if j = 0 ∨ j = n + 1 then (1 / 2 : ℝ) else 1) * f j) =
      ∑ k ∈ Finset.range (n + 1), (1 / 2 : ℝ) * (f k + f (k + 1)) := by
  induction n with
  | zero =>
    simp [Finset.sum_range_succ]
    ring
  | succ m ih =>
    rw [Finset.sum_range_succ]
    conv_lhs => rw [Finset.sum_range_succ]
    conv_rhs => rw [Finset.sum_range_succ]
    have htop : (if m + 2 = 0 ∨ m + 2 = m + 2 then (1 / 2 : ℝ) else 1) * f (m + 2) =
        (1 / 2 : ℝ) * f (m + 2) := by simp
    have hmid_new : (if m + 1 = 0 ∨ m + 1 = m + 2 then (1 / 2 : ℝ) else 1) * f (m + 1) =
        f (m + 1) := by simp
    have hmid_old : (if m + 1 = 0 ∨ m + 1 = m + 1 then (1 / 2 : ℝ) else 1) * f (m + 1) =
        (1 / 2 : ℝ) * f (m + 1) := by simp
    have hprefix :
        (∑ j ∈ Finset.range (m + 1),
            (if j = 0 ∨ j = m + 2 then (1 / 2 : ℝ) else 1) * f j) =
          ∑ j ∈ Finset.range (m + 1),
            (if j = 0 ∨ j = m + 1 then (1 / 2 : ℝ) else 1) * f j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < m + 1 := Finset.mem_range.mp hj
      simp [hj_lt.ne, (Nat.lt_succ_of_lt hj_lt).ne]
    rw [Finset.sum_range_succ] at ih
    rw [htop, hmid_new, hprefix]
    rw [hmid_old] at ih
    linarith

private lemma trapQuad_eq_sum_pairs_nat {N : ℕ} (hN : 1 ≤ N) (g : Fin (N + 1) → ℝ) :
    trapQuad N g =
      ∑ k ∈ Finset.range N,
        (1 / (2 * (N : ℝ))) *
          ((if hk : k < N + 1 then g ⟨k, hk⟩ else 0) +
            (if hk1 : k + 1 < N + 1 then g ⟨k + 1, hk1⟩ else 0)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hN)
  rw [trapQuad_def, ← Fin.sum_univ_eq_sum_range]
  let f : ℕ → ℝ := fun j ↦ if hj : j < n + 2 then g ⟨j, hj⟩ else 0
  have h1 : (∑ j : Fin (n + 2), (1 / ((n + 1 : ℕ) : ℝ)) * trapWeight (n + 1) j * g j) =
      (1 / ((n + 1 : ℕ) : ℝ)) *
        ∑ j ∈ Finset.range (n + 2),
          (if j = 0 ∨ j = n + 1 then (1 / 2 : ℝ) else 1) * f j := by
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [trapWeight_def, f, j.isLt, ↓reduceDIte]
    ring
  simp only [h1, sum_trapWeight_eq_sum_pairs, Finset.mul_sum, Nat.succ_eq_add_one]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (1 / ((n + 1 : ℕ) : ℝ)) * ((1 / 2 : ℝ) * (f k + f (k + 1))) =
        (1 / (2 * ((n + 1 : ℕ) : ℝ))) *
          ((if hk : k < n + 1 + 1 then g ⟨k, hk⟩ else 0) +
            (if hk1 : k + 1 < n + 1 + 1 then g ⟨k + 1, hk1⟩ else 0)) := by
    intro k _
    dsimp only [f]
    have hN_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    field_simp
  exact (Finset.sum_congr rfl hterm).trans (Finset.sum_range _)

/-- Exactness of `trapQuad N` on constant grid functions when `1 ≤ N`. -/
@[simp] theorem trapQuad_const {N : ℕ} (hN : 1 ≤ N) (c : ℝ) :
    trapQuad N (fun _ ↦ c) = c := by
  rw [trapQuad_eq_sum_pairs_nat hN]
  have hterm : ∀ k ∈ Finset.range N,
      (1 / (2 * (N : ℝ))) *
        ((if hk : k < N + 1 then c else 0) + (if hk1 : k + 1 < N + 1 then c else 0)) =
      (1 / (N : ℝ)) * c := by
    intro k hk
    have hk_lt : k < N := Finset.mem_range.mp hk
    simp only [Nat.lt_succ_of_lt hk_lt, Nat.succ_lt_succ hk_lt, ↓reduceDIte]
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hN)
    field_simp
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hN)
  field_simp

/-- Supremum bound `|trapQuad N g| ≤ B` when `|g j| ≤ B` at all grid nodes and `1 ≤ N`. -/
theorem abs_trapQuad_le {N : ℕ} (hN : 1 ≤ N) {g : Fin (N + 1) → ℝ} {B : ℝ}
    (hB : ∀ j : Fin (N + 1), |g j| ≤ B) :
    |trapQuad N g| ≤ B := by
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  rw [trapQuad_def]
  calc |∑ j : Fin (N + 1), (1 / (N : ℝ)) * trapWeight N j * g j|
      ≤ ∑ j : Fin (N + 1), |(1 / (N : ℝ)) * trapWeight N j * g j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin (N + 1), (1 / (N : ℝ)) * trapWeight N j * B := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hw : 0 ≤ (1 / (N : ℝ)) * trapWeight N j :=
          mul_nonneg (one_div_nonneg.mpr hN_nn) (trapWeight_nonneg N j)
        rw [abs_mul, abs_of_nonneg hw]
        exact mul_le_mul_of_nonneg_left (hB j) hw
    _ = trapQuad N (fun _ ↦ B) := rfl
    _ = B := trapQuad_const hN B

/-- Difference bound `|trapQuad N g₂ - trapQuad N g₁| ≤ B` when `|g₂ j - g₁ j| ≤ B` and `1 ≤ N`. -/
theorem abs_trapQuad_sub_le {N : ℕ} (hN : 1 ≤ N) {g₁ g₂ : Fin (N + 1) → ℝ} {B : ℝ}
    (hB : ∀ j : Fin (N + 1), |g₂ j - g₁ j| ≤ B) :
    |trapQuad N g₂ - trapQuad N g₁| ≤ B := by
  have hdiff : trapQuad N g₂ - trapQuad N g₁ = trapQuad N (fun j ↦ g₂ j - g₁ j) := by
    simp only [trapQuad_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hdiff]
  exact abs_trapQuad_le hN hB

private lemma integral_subinterval_split {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1))
    {N : ℕ} (hN : 1 ≤ N) :
    (∫ t in (0 : ℝ)..1, g t) =
      ∑ k ∈ Finset.range N, ∫ t in ((k : ℝ) / (N : ℝ))..(((k + 1 : ℕ) : ℝ) / (N : ℝ)), g t := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hN)
  have hprefix : ∀ m ≤ N,
      (∫ t in (0 : ℝ)..((m : ℝ) / (N : ℝ)), g t) =
        ∑ k ∈ Finset.range m,
          ∫ t in ((k : ℝ) / (N : ℝ))..(((k + 1 : ℕ) : ℝ) / (N : ℝ)), g t := by
    intro m hm
    induction m with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hm)]
      have hr0 : (0 : ℝ) ≤ (r : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg r) hN_pos.le
      have hr1 : (r : ℝ) / (N : ℝ) ≤ ((r + 1 : ℕ) : ℝ) / (N : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ r)) hN_pos.le
      have hr2 : ((r + 1 : ℕ) : ℝ) / (N : ℝ) ≤ 1 := by
        rw [div_le_one hN_pos]
        exact Nat.cast_le.mpr hm
      have hint1 : IntervalIntegrable g volume 0 ((r : ℝ) / (N : ℝ)) :=
        (hg.mono (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ ⟨hr0, hr1.trans hr2⟩)).intervalIntegrable
      have hint2 : IntervalIntegrable g volume ((r : ℝ) / (N : ℝ)) (((r + 1 : ℕ) : ℝ) / (N : ℝ)) :=
        (hg.mono (uIcc_subset_Icc ⟨hr0, hr1.trans hr2⟩ ⟨hr0.trans hr1, hr2⟩)).intervalIntegrable
      exact (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
  have hfull := hprefix N le_rfl
  rw [div_self hN_pos.ne'] at hfull
  exact hfull

private lemma trapezoid_subinterval_error {g : ℝ → ℝ} {a b M₂ : ℝ} (hab : a < b)
    (hg : ContDiffOn ℝ 2 g (Icc a b))
    (hM₂ : ∀ t ∈ Icc a b, |iteratedDerivWithin 2 g (Icc a b) t| ≤ M₂) :
    |(b - a) / 2 * (g a + g b) - ∫ t in a..b, g t| ≤ M₂ / 12 * (b - a) ^ 3 := by
  have hud : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hg1 : ContDiffOn ℝ 1 g (Icc a b) := hg.of_le (by norm_num)
  let g' : ℝ → ℝ := derivWithin g (Icc a b)
  let g'' : ℝ → ℝ := iteratedDerivWithin 2 g (Icc a b)
  have hg'_cd : ContDiffOn ℝ 1 g' (Icc a b) := hg.derivWithin hud (by norm_num)
  have hg''_eq : EqOn (derivWithin g' (Icc a b)) g'' (Icc a b) := fun t _ ↦ by
    dsimp only [g', g'']
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one]
  have hg''_cont : ContinuousOn g'' (Icc a b) :=
    (hg'_cd.continuousOn_derivWithin hud le_rfl).congr hg''_eq.symm
  let H : ℝ → ℝ := fun t ↦ (t - a) * (b - t) * g' t - (a + b - 2 * t) * g t
  let H' : ℝ → ℝ := fun t ↦ (t - a) * (b - t) * g'' t + 2 * g t
  have hH_cd : ContDiffOn ℝ 1 H (Icc a b) := by
    have hp1 : ContDiffOn ℝ 1 (fun t : ℝ ↦ (t - a) * (b - t)) (Icc a b) := by fun_prop
    have hp2 : ContDiffOn ℝ 1 (fun t : ℝ ↦ a + b - 2 * t) (Icc a b) := by fun_prop
    exact (hp1.mul hg'_cd).sub (hp2.mul hg1)
  have hH_deriv : ∀ t ∈ Icc a b, HasDerivWithinAt H (H' t) (Icc a b) t := fun t ht ↦ by
    have hd_w : HasDerivWithinAt (fun s : ℝ ↦ (s - a) * (b - s)) (a + b - 2 * t) (Icc a b) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s - a) 1 t := (hasDerivAt_id t).sub_const a
      have h2 : HasDerivAt (fun s : ℝ ↦ b - s) (-1) t :=
        ((hasDerivAt_id t).const_sub b).congr_deriv (by ring)
      exact ((h1.mul h2).congr_deriv (by ring)).hasDerivWithinAt
    have hd_l : HasDerivWithinAt (fun s : ℝ ↦ a + b - 2 * s) (-2) (Icc a b) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
        simpa using (hasDerivAt_id t).const_mul 2
      exact (((hasDerivAt_const t (a + b)).sub h1).congr_deriv (by ring)).hasDerivWithinAt
    have hd_g : HasDerivWithinAt g (g' t) (Icc a b) t :=
      (hg1.differentiableOn one_ne_zero t ht).hasDerivWithinAt
    have hd_g' : HasDerivWithinAt g' (g'' t) (Icc a b) t := by
      rw [← hg''_eq ht]
      exact (hg'_cd.differentiableOn one_ne_zero t ht).hasDerivWithinAt
    exact ((hd_w.mul hd_g').sub (hd_l.mul hd_g)).congr_deriv (by dsimp only [H']; ring)
  have hint_ibp := intervalIntegral.integral_derivWithin_Icc_of_contDiffOn_Icc hH_cd hab.le
  have hcongr_H' : (∫ t in a..b, derivWithin H (Icc a b) t) = ∫ t in a..b, H' t :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le hab.le] at ht
      exact (hH_deriv t ht).derivWithin (hud t ht)
  rw [hcongr_H'] at hint_ibp
  have hH_end : H b - H a = (b - a) * (g a + g b) := by
    dsimp only [H]; ring
  have hw_cont : ContinuousOn (fun t : ℝ ↦ (t - a) * (b - t)) (Icc a b) := by fun_prop
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ (t - a) * (b - t) * g'' t) volume a b :=
    ((hw_cont.mul hg''_cont).mono (uIcc_of_le hab.le).subset).intervalIntegrable
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ 2 * g t) volume a b :=
    ((continuousOn_const.mul hg1.continuousOn).mono (uIcc_of_le hab.le).subset).intervalIntegrable
  have hint_split : (∫ t in a..b, H' t) =
      (∫ t in a..b, (t - a) * (b - t) * g'' t) + 2 * ∫ t in a..b, g t := by
    dsimp only [H']
    rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul]
  have hpeano : (b - a) / 2 * (g a + g b) - ∫ t in a..b, g t =
      (1 / 2 : ℝ) * ∫ t in a..b, (t - a) * (b - t) * g'' t := by
    linarith
  have hw_int : (∫ t in a..b, (t - a) * (b - t)) = (b - a) ^ 3 / 6 := by
    have hderiv : ∀ t ∈ uIcc a b,
        HasDerivAt (fun s : ℝ ↦ (a + b) / 2 * s ^ 2 - a * b * s - s ^ 3 / 3)
          ((t - a) * (t - b) * (-1)) t := fun t _ ↦ by
      have h2 : HasDerivAt (fun s : ℝ ↦ (a + b) / 2 * s ^ 2) ((a + b) * t) t :=
        ((hasDerivAt_pow 2 t).const_mul ((a + b) / 2)).congr_deriv (by ring)
      have h1 : HasDerivAt (fun s : ℝ ↦ a * b * s) (a * b) t := by
        simpa using (hasDerivAt_id t).const_mul (a * b)
      have h3 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (t ^ 2) t :=
        ((hasDerivAt_pow 3 t).div_const 3).congr_deriv (by ring)
      exact ((h2.sub h1).sub h3).congr_deriv (by ring)
    have hcongr : (∫ t in a..b, (t - a) * (b - t)) =
        ∫ t in a..b, (t - a) * (t - b) * (-1) :=
      intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun t : ℝ ↦ (t - a) * (t - b) * (-1)).intervalIntegrable
        a b)]
    ring
  have habs_int : |∫ t in a..b, (t - a) * (b - t) * g'' t| ≤
      ∫ t in a..b, |(t - a) * (b - t) * g'' t| := by
    simpa only [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm
        (f := fun t : ℝ ↦ (t - a) * (b - t) * g'' t) hab.le
  have hmono : (∫ t in a..b, |(t - a) * (b - t) * g'' t|) ≤
      ∫ t in a..b, (t - a) * (b - t) * M₂ := by
    refine intervalIntegral.integral_mono_on hab.le
      ((hw_cont.mul hg''_cont).abs.mono (uIcc_of_le hab.le).subset).intervalIntegrable
      ((hw_cont.mul continuousOn_const).mono (uIcc_of_le hab.le).subset).intervalIntegrable
      fun t ht ↦ ?_
    have hw_nn : 0 ≤ (t - a) * (b - t) :=
      mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)
    rw [abs_mul, abs_of_nonneg hw_nn]
    exact mul_le_mul_of_nonneg_left (hM₂ t ht) hw_nn
  rw [intervalIntegral.integral_mul_const, hw_int] at hmono
  rw [hpeano, abs_mul, abs_of_nonneg (by norm_num)]
  calc (1 / 2 : ℝ) * |∫ t in a..b, (t - a) * (b - t) * g'' t|
      ≤ (1 / 2 : ℝ) * ((b - a) ^ 3 / 6 * M₂) :=
        mul_le_mul_of_nonneg_left (habs_int.trans hmono) (by norm_num)
    _ = M₂ / 12 * (b - a) ^ 3 := by ring

/-- Second-order error bound for the compound trapezoidal rule on `[0, 1]`: for `g ∈ C²([0, 1])`
with `|g''(t)| ≤ M₂` on `[0, 1]` and `1 ≤ N` (`h = 1 / N`),
`|∫ t in 0..1, g t - trapQuad N (fun j ↦ g (gridNode N j))| ≤ (M₂ / 12) * (1 / N) ^ 2`. -/
theorem abs_integral_sub_trapQuad_le {g : ℝ → ℝ} {M₂ : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hg : ContDiffOn ℝ 2 g (Icc 0 1))
    (hM₂ : ∀ t ∈ Icc (0 : ℝ) 1, |iteratedDerivWithin 2 g (Icc 0 1) t| ≤ M₂) :
    |(∫ t in (0 : ℝ)..1, g t) - trapQuad N (fun j ↦ g (gridNode N j))| ≤
      M₂ / 12 * (1 / (N : ℝ)) ^ 2 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hN)
  have hud01 : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  rw [integral_subinterval_split hg.continuousOn hN, trapQuad_eq_sum_pairs_nat hN,
    ← Finset.sum_sub_distrib]
  have hsub : ∀ k ∈ Finset.range N,
      |(∫ t in ((k : ℝ) / (N : ℝ))..(((k + 1 : ℕ) : ℝ) / (N : ℝ)), g t) -
        (1 / (2 * (N : ℝ))) *
          ((if hk : k < N + 1 then g (gridNode N ⟨k, hk⟩) else 0) +
            (if hk1 : k + 1 < N + 1 then g (gridNode N ⟨k + 1, hk1⟩) else 0))| ≤
        M₂ / 12 * (1 / (N : ℝ)) ^ 3 := by
    intro k hk
    have hk_lt : k < N := Finset.mem_range.mp hk
    simp only [Nat.lt_succ_of_lt hk_lt, Nat.succ_lt_succ hk_lt, ↓reduceDIte]
    let a : ℝ := (k : ℝ) / (N : ℝ)
    let b : ℝ := ((k + 1 : ℕ) : ℝ) / (N : ℝ)
    have hab : a < b := by
      dsimp only [a, b]
      exact div_lt_div_of_pos_right (Nat.cast_lt.mpr (Nat.lt_succ_self k)) hN_pos
    have hsub_Icc : Icc a b ⊆ Icc (0 : ℝ) 1 := by
      refine Icc_subset_Icc (div_nonneg (Nat.cast_nonneg k) hN_pos.le) ?_
      rw [div_le_one hN_pos]
      exact Nat.cast_le.mpr (Nat.succ_le_of_lt hk_lt)
    have hba : b - a = 1 / (N : ℝ) := by
      dsimp only [a, b]
      push_cast
      ring
    have hud_ab : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
    have hM₂_ab : ∀ t ∈ Icc a b, |iteratedDerivWithin 2 g (Icc a b) t| ≤ M₂ := fun t ht ↦ by
      have h1 : EqOn (iteratedDerivWithin 1 g (Icc a b))
          (iteratedDerivWithin 1 g (Icc 0 1)) (Icc a b) := fun s hs ↦ by
        rw [iteratedDerivWithin_one, iteratedDerivWithin_one]
        exact derivWithin_subset hsub_Icc (hud_ab s hs)
          ((hg.of_le (by norm_num)).differentiableOn one_ne_zero s (hsub_Icc hs))
      have hsuc : ∀ s : Set ℝ,
          iteratedDerivWithin 2 g s t = derivWithin (iteratedDerivWithin 1 g s) s t := fun s ↦ by
        rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ]
      have hdiff1 : DifferentiableWithinAt ℝ (iteratedDerivWithin 1 g (Icc 0 1)) (Icc 0 1) t := by
        rw [iteratedDerivWithin_one]
        exact (hg.derivWithin hud01 (by norm_num)).differentiableOn one_ne_zero t (hsub_Icc ht)
      have heq : iteratedDerivWithin 2 g (Icc a b) t = iteratedDerivWithin 2 g (Icc 0 1) t := by
        rw [hsuc (Icc a b), hsuc (Icc 0 1), derivWithin_congr h1 (h1 ht)]
        exact derivWithin_subset hsub_Icc (hud_ab t ht) hdiff1
      rw [heq]
      exact hM₂ t (hsub_Icc ht)
    have hstep := trapezoid_subinterval_error hab (hg.mono hsub_Icc) hM₂_ab
    rw [hba] at hstep
    have hhalf : (1 / (N : ℝ)) / 2 = 1 / (2 * (N : ℝ)) := by ring
    rw [hhalf] at hstep
    rw [abs_sub_comm]
    exact hstep
  calc |∑ k ∈ Finset.range N,
          ((∫ t in ((k : ℝ) / (N : ℝ))..(((k + 1 : ℕ) : ℝ) / (N : ℝ)), g t) -
            (1 / (2 * (N : ℝ))) *
              ((if hk : k < N + 1 then g (gridNode N ⟨k, hk⟩) else 0) +
                (if hk1 : k + 1 < N + 1 then g (gridNode N ⟨k + 1, hk1⟩) else 0)))|
      ≤ ∑ k ∈ Finset.range N,
          |(∫ t in ((k : ℝ) / (N : ℝ))..(((k + 1 : ℕ) : ℝ) / (N : ℝ)), g t) -
            (1 / (2 * (N : ℝ))) *
              ((if hk : k < N + 1 then g (gridNode N ⟨k, hk⟩) else 0) +
                (if hk1 : k + 1 < N + 1 then g (gridNode N ⟨k + 1, hk1⟩) else 0))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ Finset.range N, M₂ / 12 * (1 / (N : ℝ)) ^ 3 := Finset.sum_le_sum hsub
    _ = (N : ℝ) * (M₂ / 12 * (1 / (N : ℝ)) ^ 3) := by simp
    _ = M₂ / 12 * (1 / (N : ℝ)) ^ 2 := by
        have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
        field_simp

/-! ### Part 2: Quadrature bounds for Navier Green and Fredholm operators (Proposition 2) -/

private lemma iteratedDerivWithin_two_mul_Icc {u v : ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (Icc 0 1)) (hv : ContDiffOn ℝ 2 v (Icc 0 1))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    iteratedDerivWithin 2 (fun s ↦ u s * v s) (Icc 0 1) t =
      iteratedDerivWithin 2 u (Icc 0 1) t * v t +
        2 * (derivWithin u (Icc 0 1) t * derivWithin v (Icc 0 1) t) +
        u t * iteratedDerivWithin 2 v (Icc 0 1) t := by
  have hud : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hu1 : ContDiffOn ℝ 1 u (Icc 0 1) := hu.of_le (by norm_num)
  have hv1 : ContDiffOn ℝ 1 v (Icc 0 1) := hv.of_le (by norm_num)
  have hu'1 : ContDiffOn ℝ 1 (derivWithin u (Icc 0 1)) (Icc 0 1) := hu.derivWithin hud (by norm_num)
  have hv'1 : ContDiffOn ℝ 1 (derivWithin v (Icc 0 1)) (Icc 0 1) := hv.derivWithin hud (by norm_num)
  have hd1 : EqOn (iteratedDerivWithin 1 (fun s ↦ u s * v s) (Icc 0 1))
      (fun s ↦ derivWithin u (Icc 0 1) s * v s + u s * derivWithin v (Icc 0 1) s) (Icc 0 1) := by
    intro s hs
    rw [iteratedDerivWithin_one]
    exact ((hu1.differentiableOn one_ne_zero s hs).hasDerivWithinAt.mul
      (hv1.differentiableOn one_ne_zero s hs).hasDerivWithinAt).derivWithin (hud s hs)
  have hleft := (hu'1.differentiableOn one_ne_zero t ht).hasDerivWithinAt.mul
    (hv1.differentiableOn one_ne_zero t ht).hasDerivWithinAt
  have hright := (hu1.differentiableOn one_ne_zero t ht).hasDerivWithinAt.mul
    (hv'1.differentiableOn one_ne_zero t ht).hasDerivWithinAt
  have hd2_u : derivWithin (derivWithin u (Icc 0 1)) (Icc 0 1) t =
      iteratedDerivWithin 2 u (Icc 0 1) t := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one]
  have hd2_v : derivWithin (derivWithin v (Icc 0 1)) (Icc 0 1) t =
      iteratedDerivWithin 2 v (Icc 0 1) t := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one]
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, derivWithin_congr hd1 (hd1 ht)]
  exact ((hleft.add hright).derivWithin (hud t ht)).trans (by rw [hd2_u, hd2_v]; ring)

private lemma contDiffOn_two_bounds_Icc {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ 2 ψ (Icc 0 1)) :
    ∃ B₀ B₁ B₂ : ℝ, 0 ≤ B₀ ∧ 0 ≤ B₁ ∧ 0 ≤ B₂ ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        |ψ t| ≤ B₀ ∧ |derivWithin ψ (Icc 0 1) t| ≤ B₁ ∧
          |iteratedDerivWithin 2 ψ (Icc 0 1) t| ≤ B₂ := by
  have hud : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hc0 : ContinuousOn (fun t ↦ |ψ t|) (Icc 0 1) := hψ.continuousOn.abs
  have hc1 : ContinuousOn (fun t ↦ |derivWithin ψ (Icc 0 1) t|) (Icc 0 1) :=
    (hψ.continuousOn_derivWithin hud (by norm_num)).abs
  have hc2 : ContinuousOn (fun t ↦ |iteratedDerivWithin 2 ψ (Icc 0 1) t|) (Icc 0 1) :=
    (hψ.continuousOn_iteratedDerivWithin le_rfl hud).abs
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.bddAbove_image hc0
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.bddAbove_image hc1
  obtain ⟨B₂, hB₂⟩ := isCompact_Icc.bddAbove_image hc2
  refine ⟨max B₀ 0, max B₁ 0, max B₂ 0, le_max_right _ _, le_max_right _ _, le_max_right _ _,
    fun t ht ↦ ?_⟩
  exact ⟨(hB₀ ⟨t, ht, rfl⟩).trans (le_max_left _ _),
    (hB₁ ⟨t, ht, rfl⟩).trans (le_max_left _ _),
    (hB₂ ⟨t, ht, rfl⟩).trans (le_max_left _ _)⟩

/-- Uniform `O(h^2)` compound trapezoidal quadrature bound for `navierGreenOp ψ x` across all
`x ∈ [0, 1]` when `ψ ∈ C²([0, 1])`. -/
theorem abs_navierGreenOp_sub_trapQuad_le {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ 2 ψ (Icc 0 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 1 ≤ N → ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) 1 →
      |navierGreenOp ψ x - trapQuad N (fun j ↦ navierGreen x (gridNode N j) * ψ (gridNode N j))| ≤
        C * (1 / (N : ℝ)) ^ 2 := by
  have hud : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  obtain ⟨B₀, B₁, B₂, hB₀, hB₁, hB₂, hbounds⟩ := contDiffOn_two_bounds_Icc hψ
  let M₂ : ℝ := (1 / 4 : ℝ) * B₀ + (2 / 3 : ℝ) * B₁ + (1 / 48 : ℝ) * B₂
  have hM₂_nn : 0 ≤ M₂ := by dsimp only [M₂]; positivity
  refine ⟨M₂ / 12, div_nonneg hM₂_nn (by norm_num), fun {N} hN {x} hx ↦ ?_⟩
  have hg_cd : ContDiffOn ℝ 2 (navierGreen x) (Icc 0 1) :=
    contDiffOn_two_navierGreen_right x (Icc 0 1)
  have hprod_cd : ContDiffOn ℝ 2 (fun t ↦ navierGreen x t * ψ t) (Icc 0 1) := hg_cd.mul hψ
  have hprod_bound : ∀ t ∈ Icc (0 : ℝ) 1,
      |iteratedDerivWithin 2 (fun s ↦ navierGreen x s * ψ s) (Icc 0 1) t| ≤ M₂ := by
    intro t ht
    rw [iteratedDerivWithin_two_mul_Icc hg_cd hψ ht]
    have hd1_g : derivWithin (navierGreen x) (Icc 0 1) t = navierGreenDerivS x t :=
      (hasDerivAt_navierGreen_right x t).hasDerivWithinAt.derivWithin (hud t ht)
    have hd2_g : iteratedDerivWithin 2 (navierGreen x) (Icc 0 1) t = navierGreenDeriv2S x t := by
      rw [iteratedDerivWithin_eq_iteratedDeriv hud (contDiff_two_navierGreen_right x).contDiffAt ht,
        iteratedDeriv_succ, iteratedDeriv_one,
        show deriv (navierGreen x) = navierGreenDerivS x from funext (deriv_navierGreen_right x),
        deriv_navierGreenDerivS_right]
    rw [hd1_g, hd2_g]
    obtain ⟨h0, h1, h2⟩ := hbounds t ht
    have htri :
        |navierGreenDeriv2S x t * ψ t + 2 * (navierGreenDerivS x t * derivWithin ψ (Icc 0 1) t) +
          navierGreen x t * iteratedDerivWithin 2 ψ (Icc 0 1) t| ≤
        |navierGreenDeriv2S x t| * |ψ t| +
          2 * (|navierGreenDerivS x t| * |derivWithin ψ (Icc 0 1) t|) +
          |navierGreen x t| * |iteratedDerivWithin 2 ψ (Icc 0 1) t| := by
      calc _ ≤ |navierGreenDeriv2S x t * ψ t +
              2 * (navierGreenDerivS x t * derivWithin ψ (Icc 0 1) t)| +
              |navierGreen x t * iteratedDerivWithin 2 ψ (Icc 0 1) t| := abs_add_le _ _
        _ ≤ |navierGreenDeriv2S x t * ψ t| +
              |2 * (navierGreenDerivS x t * derivWithin ψ (Icc 0 1) t)| +
              |navierGreen x t * iteratedDerivWithin 2 ψ (Icc 0 1) t| := by
            gcongr; exact abs_add_le _ _
        _ = _ := by
            rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hg0 := abs_navierGreen_le hx ht
    have hg1 := abs_navierGreenDerivS_le hx ht
    have hg2 := abs_navierGreenDeriv2S_le hx ht
    have ht0 : |navierGreenDeriv2S x t| * |ψ t| ≤ (1 / 4 : ℝ) * B₀ :=
      mul_le_mul hg2 h0 (abs_nonneg _) (by norm_num)
    have ht1 : |navierGreenDerivS x t| * |derivWithin ψ (Icc 0 1) t| ≤ (1 / 3 : ℝ) * B₁ :=
      mul_le_mul hg1 h1 (abs_nonneg _) (by norm_num)
    have ht2 : |navierGreen x t| * |iteratedDerivWithin 2 ψ (Icc 0 1) t| ≤ (1 / 48 : ℝ) * B₂ :=
      mul_le_mul hg0 h2 (abs_nonneg _) (by norm_num)
    dsimp only [M₂]
    linarith
  rw [navierGreenOp_def]
  exact abs_integral_sub_trapQuad_le hN hprod_cd hprod_bound

/-- Proposition 2 (`\label{prop2}`, `\eqref{eq:prop2}`): for any `ψ ∈ C²([0, 1])` and
`φ : [0, 1] → [0, 1]`, both `∫₀¹ G(x_i, t) ψ(t) dt` and `∫₀¹ G(φ(x_i), t) ψ(t) dt` are
approximated by the compound trapezoidal rule on `\bar{ω}_h` to order `O(h²)`. -/
theorem proposition2_trapQuad_error {ψ φ : ℝ → ℝ}
    (hψ : ContDiffOn ℝ 2 ψ (Icc 0 1)) (hφ_maps : MapsTo φ (Icc 0 1) (Icc 0 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 1 ≤ N → ∀ i : Fin (N + 1),
      |navierGreenOp ψ (gridNode N i) -
          trapQuad N (fun j ↦ navierGreen (gridNode N i) (gridNode N j) * ψ (gridNode N j))| ≤
        C * (1 / (N : ℝ)) ^ 2 ∧
      |navierGreenOp ψ (φ (gridNode N i)) -
          trapQuad N (fun j ↦ navierGreen (φ (gridNode N i)) (gridNode N j) * ψ (gridNode N j))| ≤
        C * (1 / (N : ℝ)) ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := abs_navierGreenOp_sub_trapQuad_le hψ
  refine ⟨C, hC, fun {N} hN i ↦ ?_⟩
  have hxi : gridNode N i ∈ Icc (0 : ℝ) 1 := gridNode_mem_Icc hN i
  exact ⟨hbound hN hxi, hbound hN (hφ_maps hxi)⟩

/-- Uniform `O(h^2)` compound trapezoidal quadrature bound for `fredholmOp k u x` across all
`x ∈ [0, 1]` when `k ∈ C²([0, 1]²)` and `u ∈ C²([0, 1])`. -/
theorem abs_fredholmOp_sub_trapQuad_le {k : ℝ × ℝ → ℝ} {u : ℝ → ℝ}
    (hk : ContDiffOn ℝ 2 k (Icc 0 1 ×ˢ Icc 0 1)) (hu : ContDiffOn ℝ 2 u (Icc 0 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 1 ≤ N → ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) 1 →
      |fredholmOp k u x - trapQuad N (fun j ↦ k (x, gridNode N j) * u (gridNode N j))| ≤
        C * (1 / (N : ℝ)) ^ 2 := by
  have hud01 : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hudSq : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := hud01.prod hud01
  have hK_comp : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B₀, B₁, B₂, hB₀, hB₁, hB₂, hbounds⟩ := contDiffOn_two_bounds_Icc hu
  obtain ⟨K₀, hK₀⟩ := hK_comp.bddAbove_image hk.continuousOn.abs
  obtain ⟨K₁, hK₁⟩ := hK_comp.bddAbove_image
    ((hk.continuousOn_fderivWithin hudSq (by norm_num)).norm)
  obtain ⟨K₂, hK₂⟩ := hK_comp.bddAbove_image
    ((hk.continuousOn_iteratedFDerivWithin le_rfl hudSq).norm)
  let A₀ : ℝ := max K₀ 0
  let A₁ : ℝ := max K₁ 0
  let A₂ : ℝ := max K₂ 0
  have hA₀ : 0 ≤ A₀ := le_max_right _ _
  have hA₁ : 0 ≤ A₁ := le_max_right _ _
  have hA₂ : 0 ≤ A₂ := le_max_right _ _
  let M₂ : ℝ := A₂ * B₀ + 2 * (A₁ * B₁) + A₀ * B₂
  have hM₂_nn : 0 ≤ M₂ := by dsimp only [M₂]; positivity
  refine ⟨M₂ / 12, div_nonneg hM₂_nn (by norm_num), fun {N} hN {x} hx ↦ ?_⟩
  have hslice_map : ContDiffOn ℝ 2 (fun t : ℝ ↦ (x, t)) (Icc 0 1) :=
    contDiffOn_const.prodMk contDiffOn_id
  have hslice_cd : ContDiffOn ℝ 2 (fun t ↦ k (x, t)) (Icc 0 1) :=
    hk.comp hslice_map fun _ ht ↦ ⟨hx, ht⟩
  have hprod_cd : ContDiffOn ℝ 2 (fun t ↦ k (x, t) * u t) (Icc 0 1) := hslice_cd.mul hu
  have hprod_bound : ∀ t ∈ Icc (0 : ℝ) 1,
      |iteratedDerivWithin 2 (fun s ↦ k (x, s) * u s) (Icc 0 1) t| ≤ M₂ := by
    intro t ht
    have hpt : (x, t) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := ⟨hx, ht⟩
    rw [iteratedDerivWithin_two_mul_Icc hslice_cd hu ht]
    have hk0_le : |k (x, t)| ≤ A₀ := (hK₀ ⟨(x, t), hpt, rfl⟩).trans (le_max_left _ _)
    have hk1_le : |derivWithin (fun s ↦ k (x, s)) (Icc 0 1) t| ≤ A₁ := by
      have hfderiv_s : HasDerivWithinAt (fun s : ℝ ↦ (x, s)) (0, 1) (Icc 0 1) t :=
        (hasDerivWithinAt_const t (Icc 0 1) x).prodMk (hasDerivWithinAt_id t (Icc 0 1))
      have hfderiv_k : HasFDerivWithinAt k
          (fderivWithin ℝ k (Icc 0 1 ×ˢ Icc 0 1) (x, t)) (Icc 0 1 ×ˢ Icc 0 1) (x, t) :=
        (hk.differentiableOn (by norm_num) (x, t) hpt).hasFDerivWithinAt
      have hcomp : HasDerivWithinAt (fun s : ℝ ↦ k (x, s))
          (fderivWithin ℝ k (Icc 0 1 ×ˢ Icc 0 1) (x, t) (0, 1)) (Icc 0 1) t :=
        hfderiv_k.comp_hasDerivWithinAt t hfderiv_s fun _ hs ↦ ⟨hx, hs⟩
      rw [hcomp.derivWithin (hud01 t ht), ← Real.norm_eq_abs]
      have hnorm01 : ‖((0 : ℝ), (1 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
      calc ‖fderivWithin ℝ k (Icc 0 1 ×ˢ Icc 0 1) (x, t) (0, 1)‖
          ≤ ‖fderivWithin ℝ k (Icc 0 1 ×ˢ Icc 0 1) (x, t)‖ * ‖((0 : ℝ), (1 : ℝ))‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖fderivWithin ℝ k (Icc 0 1 ×ˢ Icc 0 1) (x, t)‖ * 1 :=
            mul_le_mul_of_nonneg_left hnorm01 (norm_nonneg _)
        _ ≤ A₁ := by rw [mul_one]; exact (hK₁ ⟨(x, t), hpt, rfl⟩).trans (le_max_left _ _)
    have hk2_le : |iteratedDerivWithin 2 (fun s ↦ k (x, s)) (Icc 0 1) t| ≤ A₂ := by
      have heq_fderiv : EqOn (fun s ↦ derivWithin (fun r ↦ k (x, r)) (Icc 0 1) s)
          (fun s ↦ fderivWithin ℝ k (Icc 0 1 ×ˢ Icc 0 1) (x, s) (0, 1)) (Icc 0 1) := by
        intro s hs
        have hfderiv_s : HasDerivWithinAt (fun r : ℝ ↦ (x, r)) (0, 1) (Icc 0 1) s :=
          (hasDerivWithinAt_const s (Icc 0 1) x).prodMk (hasDerivWithinAt_id s (Icc 0 1))
        have hfderiv_k : HasFDerivWithinAt k
            (fderivWithin ℝ k (Icc 0 1 ×ˢ Icc 0 1) (x, s)) (Icc 0 1 ×ˢ Icc 0 1) (x, s) :=
          (hk.differentiableOn (by norm_num) (x, s) ⟨hx, hs⟩).hasFDerivWithinAt
        exact (hfderiv_k.comp_hasDerivWithinAt s hfderiv_s fun _ hr ↦ ⟨hx, hr⟩).derivWithin
          (hud01 s hs)
      have hfd1 : ContDiffOn ℝ 1 (fderivWithin ℝ k (Icc 0 1 ×ˢ Icc 0 1))
          (Icc 0 1 ×ˢ Icc 0 1) := hk.fderivWithin hudSq (by norm_num)
      have hd_g : HasFDerivWithinAt (fderivWithin ℝ k (Icc 0 1 ×ˢ Icc 0 1))
          (fderivWithin ℝ (fderivWithin ℝ k (Icc 0 1 ×ˢ Icc 0 1)) (Icc 0 1 ×ˢ Icc 0 1) (x, t))
          (Icc 0 1 ×ˢ Icc 0 1) (x, t) :=
        (hfd1.differentiableOn one_ne_zero (x, t) hpt).hasFDerivWithinAt
      have hd_p := hd_g.clm_apply (hasFDerivWithinAt_const ((0 : ℝ), (1 : ℝ)) (x, t)
        (Icc 0 1 ×ˢ Icc 0 1))
      have hd_s : HasDerivWithinAt (fun r : ℝ ↦ (x, r)) (0, 1) (Icc 0 1) t :=
        (hasDerivWithinAt_const t (Icc 0 1) x).prodMk (hasDerivWithinAt_id t (Icc 0 1))
      have hcomp2 : HasDerivWithinAt (fun s ↦ fderivWithin ℝ k (Icc 0 1 ×ˢ Icc 0 1) (x, s) (0, 1))
          ((fderivWithin ℝ k (Icc 0 1 ×ˢ Icc 0 1) (x, t) ∘SL
              (0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) +
            (fderivWithin ℝ (fderivWithin ℝ k (Icc 0 1 ×ˢ Icc 0 1))
              (Icc 0 1 ×ˢ Icc 0 1) (x, t)).flip (0, 1)) (0, 1))
          (Icc 0 1) t :=
        hd_p.comp_hasDerivWithinAt (s := Icc 0 1) t hd_s fun _ hs ↦ ⟨hx, hs⟩
      conv_lhs =>
        rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one]
      rw [derivWithin_congr heq_fderiv (heq_fderiv ht), hcomp2.derivWithin (hud01 t ht),
        ← Real.norm_eq_abs]
      simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
        zero_apply, map_zero, zero_add, ContinuousLinearMap.flip_apply]
      have hiter2 : fderivWithin ℝ (fderivWithin ℝ k (Icc 0 1 ×ˢ Icc 0 1))
          (Icc 0 1 ×ˢ Icc 0 1) (x, t) (0, 1) (0, 1) =
          iteratedFDerivWithin ℝ 2 k (Icc 0 1 ×ˢ Icc 0 1) (x, t) ![(0, 1), (0, 1)] := by
        rw [iteratedFDerivWithin_succ_apply_right (hs := hudSq) (hx := hpt),
          iteratedFDerivWithin_one_apply (h := hudSq (x, t) hpt)]
        rfl
      rw [hiter2]
      have hnorm01 : ‖((0 : ℝ), (1 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
      calc ‖iteratedFDerivWithin ℝ 2 k (Icc 0 1 ×ˢ Icc 0 1) (x, t) ![(0, 1), (0, 1)]‖
          ≤ ‖iteratedFDerivWithin ℝ 2 k (Icc 0 1 ×ˢ Icc 0 1) (x, t)‖ *
              ∏ i : Fin 2, ‖(![((0 : ℝ), (1 : ℝ)), ((0 : ℝ), (1 : ℝ))] : Fin 2 → ℝ × ℝ) i‖ :=
            ContinuousMultilinearMap.le_opNorm _ _
        _ ≤ ‖iteratedFDerivWithin ℝ 2 k (Icc 0 1 ×ˢ Icc 0 1) (x, t)‖ * (1 * 1) := by
            simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
            exact mul_le_mul_of_nonneg_left (mul_le_mul hnorm01 hnorm01 (norm_nonneg _) zero_le_one)
              (norm_nonneg _)
        _ ≤ A₂ := by rw [mul_one, mul_one]; exact (hK₂ ⟨(x, t), hpt, rfl⟩).trans (le_max_left _ _)
    obtain ⟨h0, h1, h2⟩ := hbounds t ht
    have htri :
        |iteratedDerivWithin 2 (fun s ↦ k (x, s)) (Icc 0 1) t * u t +
          2 * (derivWithin (fun s ↦ k (x, s)) (Icc 0 1) t * derivWithin u (Icc 0 1) t) +
          k (x, t) * iteratedDerivWithin 2 u (Icc 0 1) t| ≤
        |iteratedDerivWithin 2 (fun s ↦ k (x, s)) (Icc 0 1) t| * |u t| +
          2 * (|derivWithin (fun s ↦ k (x, s)) (Icc 0 1) t| * |derivWithin u (Icc 0 1) t|) +
          |k (x, t)| * |iteratedDerivWithin 2 u (Icc 0 1) t| := by
      calc _ ≤ |iteratedDerivWithin 2 (fun s ↦ k (x, s)) (Icc 0 1) t * u t +
              2 * (derivWithin (fun s ↦ k (x, s)) (Icc 0 1) t * derivWithin u (Icc 0 1) t)| +
              |k (x, t) * iteratedDerivWithin 2 u (Icc 0 1) t| := abs_add_le _ _
        _ ≤ |iteratedDerivWithin 2 (fun s ↦ k (x, s)) (Icc 0 1) t * u t| +
              |2 * (derivWithin (fun s ↦ k (x, s)) (Icc 0 1) t * derivWithin u (Icc 0 1) t)| +
              |k (x, t) * iteratedDerivWithin 2 u (Icc 0 1) t| := by
            gcongr; exact abs_add_le _ _
        _ = _ := by
            rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have ht0 := mul_le_mul hk2_le h0 (abs_nonneg _) hA₂
    have ht1 := mul_le_mul hk1_le h1 (abs_nonneg _) hA₁
    have ht2 := mul_le_mul hk0_le h2 (abs_nonneg _) hA₀
    dsimp only [M₂]
    linarith
  rw [fredholmOp_def]
  exact abs_integral_sub_trapQuad_le hN hprod_cd hprod_bound

/-! ### Part 3: `C²` regularity propagation through `fredholmOp` and `fideOperator` -/

private lemma hasDerivAt_quad_piecewise {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ} {g g' : ℝ → ℝ}
    (hg0 : g 0 = a₀) (hg'0 : g' 0 = a₁)
    (hg1 : g 1 = b₀) (hg'1 : g' 1 = b₁)
    (hg_deriv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (g' x) (Icc 0 1) x)
    (x : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦
        if s < 0 then a₀ + a₁ * s + a₂ * s ^ 2 / 2
        else if s ≤ 1 then g s
        else b₀ + b₁ * (s - 1) + b₂ * (s - 1) ^ 2 / 2)
      (if x < 0 then a₁ + a₂ * x
        else if x ≤ 1 then g' x
        else b₁ + b₂ * (x - 1)) x := by
  let L : ℝ → ℝ := fun s ↦ a₀ + a₁ * s + a₂ * s ^ 2 / 2
  let L' : ℝ → ℝ := fun s ↦ a₁ + a₂ * s
  let R : ℝ → ℝ := fun s ↦ b₀ + b₁ * (s - 1) + b₂ * (s - 1) ^ 2 / 2
  let R' : ℝ → ℝ := fun s ↦ b₁ + b₂ * (s - 1)
  have hL : ∀ s : ℝ, HasDerivAt L (L' s) s := fun s ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ a₁ * t) a₁ s := by
      simpa using (hasDerivAt_id s).const_mul a₁
    have h2 : HasDerivAt (fun t : ℝ ↦ a₂ * t ^ 2 / 2) (a₂ * s) s :=
      (((hasDerivAt_pow 2 s).const_mul a₂).div_const 2).congr_deriv (by ring)
    exact (((hasDerivAt_const s a₀).add h1).add h2).congr_deriv (by dsimp only [L']; ring)
  have hR : ∀ s : ℝ, HasDerivAt R (R' s) s := fun s ↦ by
    have hs1 : HasDerivAt (fun t : ℝ ↦ t - 1) 1 s := (hasDerivAt_id s).sub_const 1
    have h1 : HasDerivAt (fun t : ℝ ↦ b₁ * (t - 1)) b₁ s := by
      simpa using hs1.const_mul b₁
    have h2 : HasDerivAt (fun t : ℝ ↦ b₂ * (t - 1) ^ 2 / 2) (b₂ * (s - 1)) s :=
      (((hs1.pow 2).const_mul b₂).div_const 2).congr_deriv (by ring)
    exact (((hasDerivAt_const s b₀).add h1).add h2).congr_deriv (by dsimp only [R']; ring)
  let F : ℝ → ℝ := fun s ↦ if s < 0 then L s else if s ≤ 1 then g s else R s
  have hF_neg : ∀ s < 0, F s = L s := fun s hs ↦ ite_eq_left hs
  have hF_mid : ∀ s ∈ Icc (0 : ℝ) 1, F s = g s := fun s hs ↦ by
    dsimp only [F]; rw [ite_eq_right (not_lt.mpr hs.1), ite_eq_left hs.2]
  have hF_pos : ∀ s > 1, F s = R s := fun s hs ↦ by
    dsimp only [F]; rw [ite_eq_right (by linarith), ite_eq_right (not_le.mpr hs)]
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0
  · rw [ite_eq_left hx0]
    exact (hL x).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hx0) fun s hs ↦ hF_neg s hs)
  · rw [ite_eq_right (lt_irrefl (0 : ℝ)), ite_eq_left zero_le_one]
    have hF0 : F 0 = L 0 := by
      rw [hF_mid 0 ⟨le_rfl, zero_le_one⟩, hg0]; dsimp only [L]; ring
    have hleft : HasDerivWithinAt F (g' 0) (Iic 0) 0 := by
      rw [hg'0]
      refine (((hL 0).congr_deriv (by dsimp only [L']; ring)).hasDerivWithinAt
        (s := Iic 0)).congr (fun s hs ↦ ?_) hF0
      rcases eq_or_lt_of_le hs with rfl | hlt
      · exact hF0
      · exact hF_neg s hlt
    have hright : HasDerivWithinAt F (g' 0) (Ici 0) 0 := by
      have hmid := (hg_deriv 0 ⟨le_rfl, zero_le_one⟩).congr_of_eventuallyEq
        (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦ hF_mid s hs)
        (hF_mid 0 ⟨le_rfl, zero_le_one⟩)
      exact hmid.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE zero_lt_one)
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hleft.union hright
  · rcases lt_trichotomy x 1 with hx1 | rfl | hx1
    · rw [ite_eq_right (not_lt.mpr hx0.le), ite_eq_left hx1.le]
      have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 x := Icc_mem_nhds hx0 hx1
      have hmid := (hg_deriv x ⟨hx0.le, hx1.le⟩).congr_of_eventuallyEq
        (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦ hF_mid s hs)
        (hF_mid x ⟨hx0.le, hx1.le⟩)
      exact hmid.hasDerivAt hnhds
    · rw [ite_eq_right (not_lt.mpr zero_le_one), ite_eq_left le_rfl]
      have hF1 : F 1 = R 1 := by
        rw [hF_mid 1 ⟨zero_le_one, le_rfl⟩, hg1]; dsimp only [R]; ring
      have hleft : HasDerivWithinAt F (g' 1) (Iic 1) 1 := by
        have hmid := (hg_deriv 1 ⟨zero_le_one, le_rfl⟩).congr_of_eventuallyEq
          (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦ hF_mid s hs)
          (hF_mid 1 ⟨zero_le_one, le_rfl⟩)
        exact hmid.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE zero_lt_one)
      have hright : HasDerivWithinAt F (g' 1) (Ici 1) 1 := by
        rw [hg'1]
        refine (((hR 1).congr_deriv (by dsimp only [R']; ring)).hasDerivWithinAt
          (s := Ici 1)).congr (fun s hs ↦ ?_) hF1
        rcases eq_or_lt_of_le hs with rfl | hgt
        · exact hF1
        · exact hF_pos s hgt
      simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hleft.union hright
    · rw [ite_eq_right (by linarith), ite_eq_right (not_le.mpr hx1)]
      exact (hR x).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds hx1) fun s hs ↦ hF_pos s hs)

private lemma hasDerivAt_lin_piecewise {a₁ a₂ b₁ b₂ : ℝ} {g' g'' : ℝ → ℝ}
    (hg'0 : g' 0 = a₁) (hg'1 : g' 1 = b₁)
    (hg''0 : g'' 0 = a₂) (hg''1 : g'' 1 = b₂)
    (hg'_deriv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g' (g'' x) (Icc 0 1) x)
    (x : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ if s < 0 then a₁ + a₂ * s else if s ≤ 1 then g' s else b₁ + b₂ * (s - 1))
      (if x < 0 then a₂ else if x ≤ 1 then g'' x else b₂) x := by
  let L : ℝ → ℝ := fun s ↦ a₁ + a₂ * s
  let R : ℝ → ℝ := fun s ↦ b₁ + b₂ * (s - 1)
  have hL : ∀ s : ℝ, HasDerivAt L a₂ s := fun s ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ a₂ * t) a₂ s := by
      simpa using (hasDerivAt_id s).const_mul a₂
    exact ((hasDerivAt_const s a₁).add h1).congr_deriv (by ring)
  have hR : ∀ s : ℝ, HasDerivAt R b₂ s := fun s ↦ by
    have hs1 : HasDerivAt (fun t : ℝ ↦ t - 1) 1 s := (hasDerivAt_id s).sub_const 1
    have h1 : HasDerivAt (fun t : ℝ ↦ b₂ * (t - 1)) b₂ s := by
      simpa using hs1.const_mul b₂
    exact ((hasDerivAt_const s b₁).add h1).congr_deriv (by ring)
  let F : ℝ → ℝ := fun s ↦ if s < 0 then L s else if s ≤ 1 then g' s else R s
  have hF_neg : ∀ s < 0, F s = L s := fun s hs ↦ ite_eq_left hs
  have hF_mid : ∀ s ∈ Icc (0 : ℝ) 1, F s = g' s := fun s hs ↦ by
    dsimp only [F]; rw [ite_eq_right (not_lt.mpr hs.1), ite_eq_left hs.2]
  have hF_pos : ∀ s > 1, F s = R s := fun s hs ↦ by
    dsimp only [F]; rw [ite_eq_right (by linarith), ite_eq_right (not_le.mpr hs)]
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0
  · rw [ite_eq_left hx0]
    exact (hL x).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hx0) fun s hs ↦ hF_neg s hs)
  · rw [ite_eq_right (lt_irrefl (0 : ℝ)), ite_eq_left zero_le_one]
    have hF0 : F 0 = L 0 := by
      rw [hF_mid 0 ⟨le_rfl, zero_le_one⟩, hg'0]; dsimp only [L]; ring
    have hleft : HasDerivWithinAt F (g'' 0) (Iic 0) 0 := by
      rw [hg''0]
      refine ((hL 0).hasDerivWithinAt (s := Iic 0)).congr (fun s hs ↦ ?_) hF0
      rcases eq_or_lt_of_le hs with rfl | hlt
      · exact hF0
      · exact hF_neg s hlt
    have hright : HasDerivWithinAt F (g'' 0) (Ici 0) 0 := by
      have hmid := (hg'_deriv 0 ⟨le_rfl, zero_le_one⟩).congr_of_eventuallyEq
        (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦ hF_mid s hs)
        (hF_mid 0 ⟨le_rfl, zero_le_one⟩)
      exact hmid.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE zero_lt_one)
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hleft.union hright
  · rcases lt_trichotomy x 1 with hx1 | rfl | hx1
    · rw [ite_eq_right (not_lt.mpr hx0.le), ite_eq_left hx1.le]
      have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 x := Icc_mem_nhds hx0 hx1
      have hmid := (hg'_deriv x ⟨hx0.le, hx1.le⟩).congr_of_eventuallyEq
        (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦ hF_mid s hs)
        (hF_mid x ⟨hx0.le, hx1.le⟩)
      exact hmid.hasDerivAt hnhds
    · rw [ite_eq_right (not_lt.mpr zero_le_one), ite_eq_left le_rfl]
      have hF1 : F 1 = R 1 := by
        rw [hF_mid 1 ⟨zero_le_one, le_rfl⟩, hg'1]; dsimp only [R]; ring
      have hleft : HasDerivWithinAt F (g'' 1) (Iic 1) 1 := by
        have hmid := (hg'_deriv 1 ⟨zero_le_one, le_rfl⟩).congr_of_eventuallyEq
          (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦ hF_mid s hs)
          (hF_mid 1 ⟨zero_le_one, le_rfl⟩)
        exact hmid.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE zero_lt_one)
      have hright : HasDerivWithinAt F (g'' 1) (Ici 1) 1 := by
        rw [hg''1]
        refine ((hR 1).hasDerivWithinAt (s := Ici 1)).congr (fun s hs ↦ ?_) hF1
        rcases eq_or_lt_of_le hs with rfl | hgt
        · exact hF1
        · exact hF_pos s hgt
      simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hleft.union hright
    · rw [ite_eq_right (by linarith), ite_eq_right (not_le.mpr hx1)]
      exact (hR x).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds hx1) fun s hs ↦ hF_pos s hs)

private lemma continuous_step_piecewise {a₂ b₂ : ℝ → ℝ} {g'' : ℝ → ℝ → ℝ}
    (ha₂ : ContinuousOn a₂ (Icc 0 1)) (hb₂ : ContinuousOn b₂ (Icc 0 1))
    (hg'' : ContinuousOn (fun p : ℝ × ℝ ↦ g'' p.1 p.2) (Icc 0 1 ×ˢ Icc 0 1))
    (hg''0 : ∀ t ∈ Icc (0 : ℝ) 1, g'' 0 t = a₂ t)
    (hg''1 : ∀ t ∈ Icc (0 : ℝ) 1, g'' 1 t = b₂ t) :
    ContinuousOn
      (fun p : ℝ × ℝ ↦ if p.1 < 0 then a₂ p.2 else if p.1 ≤ 1 then g'' p.1 p.2 else b₂ p.2)
      (univ ×ˢ Icc 0 1) := by
  let S₁ : Set (ℝ × ℝ) := Iic 0 ×ˢ Icc 0 1
  let S₂ : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1
  let S₃ : Set (ℝ × ℝ) := Ici 1 ×ˢ Icc 0 1
  have hclosed1 : IsClosed S₁ := isClosed_Iic.prod isClosed_Icc
  have hclosed2 : IsClosed S₂ := isClosed_Icc.prod isClosed_Icc
  have hclosed3 : IsClosed S₃ := isClosed_Ici.prod isClosed_Icc
  have hcover : (univ ×ˢ Icc (0 : ℝ) 1) ⊆ S₁ ∪ S₂ ∪ S₃ := by
    rintro ⟨x, t⟩ ⟨_, ht⟩
    rcases le_total x 0 with hx0 | hx0
    · exact Or.inl (Or.inl ⟨hx0, ht⟩)
    · rcases le_total x 1 with hx1 | hx1
      · exact Or.inl (Or.inr ⟨⟨hx0, hx1⟩, ht⟩)
      · exact Or.inr ⟨hx1, ht⟩
  refine ((ContinuousOn.union_of_isClosed
    (ContinuousOn.union_of_isClosed ?_ ?_ hclosed1 hclosed2) ?_
    (hclosed1.union hclosed2) hclosed3).mono hcover)
  · refine (ha₂.comp continuousOn_snd fun _ (hp : _ ∈ S₁) ↦ hp.2).congr fun ⟨x, t⟩ ⟨hx, ht⟩ ↦ ?_
    rcases eq_or_lt_of_le hx with rfl | hlt
    · simp [hg''0 t ht]
    · simp [hlt]
  · refine hg''.congr fun ⟨x, t⟩ ⟨hx, _⟩ ↦ ?_
    rw [ite_eq_right (not_lt.mpr hx.1), ite_eq_left hx.2]
  · refine (hb₂.comp continuousOn_snd fun _ (hp : _ ∈ S₃) ↦ hp.2).congr fun p ⟨hx, ht⟩ ↦ ?_
    rcases eq_or_lt_of_le hx with h1 | hgt
    · rw [← h1]
      simp [hg''1 p.2 ht]
    · simp [show ¬(p.1 < 0) by linarith, show ¬(p.1 ≤ 1) by linarith]

private lemma continuous_lin_piecewise {a₁ a₂ b₁ b₂ : ℝ → ℝ} {g' : ℝ → ℝ → ℝ}
    (ha₁ : ContinuousOn a₁ (Icc 0 1)) (ha₂ : ContinuousOn a₂ (Icc 0 1))
    (hb₁ : ContinuousOn b₁ (Icc 0 1)) (hb₂ : ContinuousOn b₂ (Icc 0 1))
    (hg' : ContinuousOn (fun p : ℝ × ℝ ↦ g' p.1 p.2) (Icc 0 1 ×ˢ Icc 0 1))
    (hg'0 : ∀ t ∈ Icc (0 : ℝ) 1, g' 0 t = a₁ t)
    (hg'1 : ∀ t ∈ Icc (0 : ℝ) 1, g' 1 t = b₁ t) :
    ContinuousOn
      (fun p : ℝ × ℝ ↦
        if p.1 < 0 then a₁ p.2 + a₂ p.2 * p.1
        else if p.1 ≤ 1 then g' p.1 p.2
        else b₁ p.2 + b₂ p.2 * (p.1 - 1))
      (univ ×ˢ Icc 0 1) := by
  let S₁ : Set (ℝ × ℝ) := Iic 0 ×ˢ Icc 0 1
  let S₂ : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1
  let S₃ : Set (ℝ × ℝ) := Ici 1 ×ˢ Icc 0 1
  have hcover : (univ ×ˢ Icc (0 : ℝ) 1) ⊆ S₁ ∪ S₂ ∪ S₃ := by
    rintro ⟨x, t⟩ ⟨_, ht⟩
    rcases le_total x 0 with hx0 | hx0
    · exact Or.inl (Or.inl ⟨hx0, ht⟩)
    · rcases le_total x 1 with hx1 | hx1
      · exact Or.inl (Or.inr ⟨⟨hx0, hx1⟩, ht⟩)
      · exact Or.inr ⟨hx1, ht⟩
  refine ((ContinuousOn.union_of_isClosed
    (ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_Iic.prod isClosed_Icc)
      (isClosed_Icc.prod isClosed_Icc)) ?_
    ((isClosed_Iic.prod isClosed_Icc).union (isClosed_Icc.prod isClosed_Icc))
    (isClosed_Ici.prod isClosed_Icc)).mono hcover)
  · have hc : ContinuousOn (fun p : ℝ × ℝ ↦ a₁ p.2 + a₂ p.2 * p.1) S₁ :=
      (ha₁.comp continuousOn_snd fun _ (hp : _ ∈ S₁) ↦ hp.2).add
        ((ha₂.comp continuousOn_snd fun _ (hp : _ ∈ S₁) ↦ hp.2).mul continuousOn_fst)
    refine hc.congr fun ⟨x, t⟩ ⟨hx, ht⟩ ↦ ?_
    rcases eq_or_lt_of_le hx with rfl | hlt
    · simp [hg'0 t ht]
    · simp [hlt]
  · refine hg'.congr fun ⟨x, t⟩ ⟨hx, _⟩ ↦ ?_
    rw [ite_eq_right (not_lt.mpr hx.1), ite_eq_left hx.2]
  · have hc : ContinuousOn (fun p : ℝ × ℝ ↦ b₁ p.2 + b₂ p.2 * (p.1 - 1)) S₃ :=
      (hb₁.comp continuousOn_snd fun _ (hp : _ ∈ S₃) ↦ hp.2).add
        ((hb₂.comp continuousOn_snd fun _ (hp : _ ∈ S₃) ↦ hp.2).mul
          (continuousOn_fst.sub continuousOn_const))
    refine hc.congr fun ⟨x, t⟩ ⟨hx, ht⟩ ↦ ?_
    rcases eq_or_lt_of_le hx with rfl | hgt
    · simp [hg'1 t ht]
    · rw [ite_eq_right (by linarith), ite_eq_right (not_le.mpr hgt)]

private lemma continuous_quad_piecewise {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ → ℝ} {g : ℝ → ℝ → ℝ}
    (ha₀ : ContinuousOn a₀ (Icc 0 1)) (ha₁ : ContinuousOn a₁ (Icc 0 1))
    (ha₂ : ContinuousOn a₂ (Icc 0 1)) (hb₀ : ContinuousOn b₀ (Icc 0 1))
    (hb₁ : ContinuousOn b₁ (Icc 0 1)) (hb₂ : ContinuousOn b₂ (Icc 0 1))
    (hg : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (Icc 0 1 ×ˢ Icc 0 1))
    (hg0 : ∀ t ∈ Icc (0 : ℝ) 1, g 0 t = a₀ t)
    (hg1 : ∀ t ∈ Icc (0 : ℝ) 1, g 1 t = b₀ t) :
    ContinuousOn
      (fun p : ℝ × ℝ ↦
        if p.1 < 0 then a₀ p.2 + a₁ p.2 * p.1 + a₂ p.2 * p.1 ^ 2 / 2
        else if p.1 ≤ 1 then g p.1 p.2
        else b₀ p.2 + b₁ p.2 * (p.1 - 1) + b₂ p.2 * (p.1 - 1) ^ 2 / 2)
      (univ ×ˢ Icc 0 1) := by
  let S₁ : Set (ℝ × ℝ) := Iic 0 ×ˢ Icc 0 1
  let S₂ : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1
  let S₃ : Set (ℝ × ℝ) := Ici 1 ×ˢ Icc 0 1
  have hcover : (univ ×ˢ Icc (0 : ℝ) 1) ⊆ S₁ ∪ S₂ ∪ S₃ := by
    rintro ⟨x, t⟩ ⟨_, ht⟩
    rcases le_total x 0 with hx0 | hx0
    · exact Or.inl (Or.inl ⟨hx0, ht⟩)
    · rcases le_total x 1 with hx1 | hx1
      · exact Or.inl (Or.inr ⟨⟨hx0, hx1⟩, ht⟩)
      · exact Or.inr ⟨hx1, ht⟩
  refine ((ContinuousOn.union_of_isClosed
    (ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_Iic.prod isClosed_Icc)
      (isClosed_Icc.prod isClosed_Icc)) ?_
    ((isClosed_Iic.prod isClosed_Icc).union (isClosed_Icc.prod isClosed_Icc))
    (isClosed_Ici.prod isClosed_Icc)).mono hcover)
  · have hc : ContinuousOn
        (fun p : ℝ × ℝ ↦ a₀ p.2 + a₁ p.2 * p.1 + a₂ p.2 * p.1 ^ 2 / 2) S₁ :=
      ((ha₀.comp continuousOn_snd fun _ (hp : _ ∈ S₁) ↦ hp.2).add
        ((ha₁.comp continuousOn_snd fun _ (hp : _ ∈ S₁) ↦ hp.2).mul continuousOn_fst)).add
        (((ha₂.comp continuousOn_snd fun _ (hp : _ ∈ S₁) ↦ hp.2).mul
          (continuousOn_fst.pow 2)).div_const 2)
    refine hc.congr fun ⟨x, t⟩ ⟨hx, ht⟩ ↦ ?_
    rcases eq_or_lt_of_le hx with rfl | hlt
    · simp [hg0 t ht]
    · simp [hlt]
  · refine hg.congr fun ⟨x, t⟩ ⟨hx, _⟩ ↦ ?_
    rw [ite_eq_right (not_lt.mpr hx.1), ite_eq_left hx.2]
  · have hc : ContinuousOn
        (fun p : ℝ × ℝ ↦ b₀ p.2 + b₁ p.2 * (p.1 - 1) + b₂ p.2 * (p.1 - 1) ^ 2 / 2) S₃ :=
      ((hb₀.comp continuousOn_snd fun _ (hp : _ ∈ S₃) ↦ hp.2).add
        ((hb₁.comp continuousOn_snd fun _ (hp : _ ∈ S₃) ↦ hp.2).mul
          (continuousOn_fst.sub continuousOn_const))).add
        (((hb₂.comp continuousOn_snd fun _ (hp : _ ∈ S₃) ↦ hp.2).mul
          ((continuousOn_fst.sub continuousOn_const).pow 2)).div_const 2)
    refine hc.congr fun ⟨x, t⟩ ⟨hx, ht⟩ ↦ ?_
    rcases eq_or_lt_of_le hx with rfl | hgt
    · simp [hg1 t ht]
    · rw [ite_eq_right (by linarith), ite_eq_right (not_le.mpr hgt)]

private lemma contDiffOn_two_parametric_integral {F0 F1 F2 : ℝ → ℝ → ℝ} {u : ℝ → ℝ}
    (hu : ContinuousOn u (Icc 0 1))
    (hF0_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F0 p.1 p.2) (univ ×ˢ Icc 0 1))
    (hF1_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F1 p.1 p.2) (univ ×ˢ Icc 0 1))
    (hF2_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F2 p.1 p.2) (univ ×ˢ Icc 0 1))
    (hF1_has : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ℝ, HasDerivAt (fun s ↦ F0 s t) (F1 x t) x)
    (hF2_has : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ℝ, HasDerivAt (fun s ↦ F1 s t) (F2 x t) x) :
    ContDiffOn ℝ 2 (fun x ↦ ∫ t in (0 : ℝ)..1, F0 x t * u t) (Icc 0 1) := by
  let box : Set (ℝ × ℝ) := Icc (-1 : ℝ) 2 ×ˢ Icc 0 1
  have hbox_comp : IsCompact box := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M₁, hM₁⟩ := hbox_comp.bddAbove_image
    ((hF1_cont.mono (prod_mono (subset_univ _) Subset.rfl)).mul
      (hu.comp continuousOn_snd fun _ hp ↦ hp.2)).abs
  obtain ⟨M₂, hM₂⟩ := hbox_comp.bddAbove_image
    ((hF2_cont.mono (prod_mono (subset_univ _) Subset.rfl)).mul
      (hu.comp continuousOn_snd fun _ hp ↦ hp.2)).abs
  let I0 : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..1, F0 x t * u t
  let I1 : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..1, F1 x t * u t
  let I2 : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..1, F2 x t * u t
  have hI0_deriv : ∀ x ∈ Ioo (-1 : ℝ) 2, HasDerivAt I0 (I1 x) x := by
    intro x hx
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume) (a := (0 : ℝ)) (b := (1 : ℝ))
      (F := fun y t ↦ F0 y t * u t) (F' := fun y t ↦ F1 y t * u t) (bound := fun _ ↦ M₁)
      (Ioo_mem_nhds hx.1 hx.2) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
    · refine Filter.Eventually.of_forall fun y ↦ ?_
      have hc : ContinuousOn (fun t ↦ F0 y t * u t) (Icc 0 1) :=
        (hF0_cont.comp (continuousOn_const.prodMk continuousOn_id)
          fun _ ht ↦ ⟨mem_univ _, ht⟩).mul hu
      exact ((hc.mono (uIcc_of_le zero_le_one).subset).aestronglyMeasurable
        (μ := volume) measurableSet_uIcc).mono_set Ioc_subset_Icc_self
    · have hc : ContinuousOn (fun t ↦ F0 x t * u t) (Icc 0 1) :=
        (hF0_cont.comp (continuousOn_const.prodMk continuousOn_id)
          fun _ ht ↦ ⟨mem_univ _, ht⟩).mul hu
      exact (hc.mono (uIcc_of_le zero_le_one).subset).intervalIntegrable
    · have hc : ContinuousOn (fun t ↦ F1 x t * u t) (Icc 0 1) :=
        (hF1_cont.comp (continuousOn_const.prodMk continuousOn_id)
          fun _ ht ↦ ⟨mem_univ _, ht⟩).mul hu
      exact ((hc.mono (uIcc_of_le zero_le_one).subset).aestronglyMeasurable
        (μ := volume) measurableSet_uIcc).mono_set Ioc_subset_Icc_self
    · refine Filter.Eventually.of_forall fun t ht y hy ↦ ?_
      rw [uIoc_of_le zero_le_one] at ht
      rw [Real.norm_eq_abs]
      exact hM₁ ⟨(y, t), ⟨Ioo_subset_Icc_self hy, Ioc_subset_Icc_self ht⟩, rfl⟩
    · refine Filter.Eventually.of_forall fun t ht y _ ↦ ?_
      rw [uIoc_of_le zero_le_one] at ht
      exact ((hF1_has t (Ioc_subset_Icc_self ht) y).mul_const (u t)).congr_deriv (by ring)
  have hI1_deriv : ∀ x ∈ Ioo (-1 : ℝ) 2, HasDerivAt I1 (I2 x) x := by
    intro x hx
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume) (a := (0 : ℝ)) (b := (1 : ℝ))
      (F := fun y t ↦ F1 y t * u t) (F' := fun y t ↦ F2 y t * u t) (bound := fun _ ↦ M₂)
      (Ioo_mem_nhds hx.1 hx.2) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
    · refine Filter.Eventually.of_forall fun y ↦ ?_
      have hc : ContinuousOn (fun t ↦ F1 y t * u t) (Icc 0 1) :=
        (hF1_cont.comp (continuousOn_const.prodMk continuousOn_id)
          fun _ ht ↦ ⟨mem_univ _, ht⟩).mul hu
      exact ((hc.mono (uIcc_of_le zero_le_one).subset).aestronglyMeasurable
        (μ := volume) measurableSet_uIcc).mono_set Ioc_subset_Icc_self
    · have hc : ContinuousOn (fun t ↦ F1 x t * u t) (Icc 0 1) :=
        (hF1_cont.comp (continuousOn_const.prodMk continuousOn_id)
          fun _ ht ↦ ⟨mem_univ _, ht⟩).mul hu
      exact (hc.mono (uIcc_of_le zero_le_one).subset).intervalIntegrable
    · have hc : ContinuousOn (fun t ↦ F2 x t * u t) (Icc 0 1) :=
        (hF2_cont.comp (continuousOn_const.prodMk continuousOn_id)
          fun _ ht ↦ ⟨mem_univ _, ht⟩).mul hu
      exact ((hc.mono (uIcc_of_le zero_le_one).subset).aestronglyMeasurable
        (μ := volume) measurableSet_uIcc).mono_set Ioc_subset_Icc_self
    · refine Filter.Eventually.of_forall fun t ht y hy ↦ ?_
      rw [uIoc_of_le zero_le_one] at ht
      rw [Real.norm_eq_abs]
      exact hM₂ ⟨(y, t), ⟨Ioo_subset_Icc_self hy, Ioc_subset_Icc_self ht⟩, rfl⟩
    · refine Filter.Eventually.of_forall fun t ht y _ ↦ ?_
      rw [uIoc_of_le zero_le_one] at ht
      exact ((hF2_has t (Ioc_subset_Icc_self ht) y).mul_const (u t)).congr_deriv (by ring)
  have hI2_cont : ContinuousOn I2 (Ioo (-1 : ℝ) 2) := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    have hK2_unif : UniformContinuousOn (fun p : ℝ × ℝ ↦ F2 p.1 p.2 * u p.2) box :=
      hbox_comp.uniformContinuousOn_of_continuous
        ((hF2_cont.mono (prod_mono (subset_univ _) Subset.rfl)).mul
          (hu.comp continuousOn_snd fun _ hp ↦ hp.2))
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hK2_unif (ε / 2) (half_pos hε)
    refine ⟨δ, hδ_pos, fun x' hx' hdist ↦ ?_⟩
    have hint_x' : IntervalIntegrable (fun t ↦ F2 x' t * u t) volume 0 1 :=
      (((hF2_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun _ ht ↦ ⟨mem_univ _, ht⟩).mul hu).mono
        (uIcc_of_le zero_le_one).subset).intervalIntegrable
    have hint_x : IntervalIntegrable (fun t ↦ F2 x t * u t) volume 0 1 :=
      (((hF2_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun _ ht ↦ ⟨mem_univ _, ht⟩).mul hu).mono
        (uIcc_of_le zero_le_one).subset).intervalIntegrable
    rw [Real.dist_eq]
    dsimp only [I2]
    rw [← intervalIntegral.integral_sub hint_x' hint_x]
    have habs_int : |∫ t in (0 : ℝ)..1, (F2 x' t * u t - F2 x t * u t)| ≤
        ∫ t in (0 : ℝ)..1, |F2 x' t * u t - F2 x t * u t| := by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm
          (f := fun t ↦ F2 x' t * u t - F2 x t * u t) zero_le_one
    have hmono : (∫ t in (0 : ℝ)..1, |F2 x' t * u t - F2 x t * u t|) ≤
        ∫ _ in (0 : ℝ)..1, (ε / 2) := by
      refine intervalIntegral.integral_mono_on zero_le_one
        (hint_x'.sub hint_x).norm intervalIntegrable_const fun t ht ↦ ?_
      have hpt_dist : dist (x', t) (x, t) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hdist
      exact (hδ (x', t) ⟨Ioo_subset_Icc_self hx', ht⟩ (x, t) ⟨Ioo_subset_Icc_self hx, ht⟩
        hpt_dist).le
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith
  have hud_open : UniqueDiffOn ℝ (Ioo (-1 : ℝ) 2) := isOpen_Ioo.uniqueDiffOn
  have hI1_cd : ContDiffOn ℝ 1 I1 (Ioo (-1 : ℝ) 2) := by
    rw [contDiffOn_one_iff_derivWithin hud_open]
    refine ⟨fun x hx ↦ (hI1_deriv x hx).differentiableAt.differentiableWithinAt, ?_⟩
    exact hI2_cont.congr fun x hx ↦ (hI1_deriv x hx).hasDerivWithinAt.derivWithin (hud_open x hx)
  have hI0_cd : ContDiffOn ℝ 2 I0 (Ioo (-1 : ℝ) 2) := by
    rw [show (2 : ℕ∞ω) = (1 : ℕ) + 1 from rfl, contDiffOn_succ_iff_derivWithin hud_open]
    refine ⟨fun x hx ↦ (hI0_deriv x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact hI1_cd.congr fun x hx ↦ (hI0_deriv x hx).hasDerivWithinAt.derivWithin (hud_open x hx)
  have hsub_open : Icc (0 : ℝ) 1 ⊆ Ioo (-1 : ℝ) 2 :=
    fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  exact hI0_cd.mono hsub_open

/-- `C²` regularity of `fredholmOp k u` on `[0, 1]` when `k ∈ C²([0, 1]²)` and `u ∈ C([0, 1])`. -/
theorem contDiffOn_two_fredholmOp {k : ℝ × ℝ → ℝ} {u : ℝ → ℝ}
    (hk : ContDiffOn ℝ 2 k (Icc 0 1 ×ˢ Icc 0 1)) (hu : ContinuousOn u (Icc 0 1)) :
    ContDiffOn ℝ 2 (fredholmOp k u) (Icc 0 1) := by
  have hud01 : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hudSq : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := hud01.prod hud01
  have hfd1 : ContDiffOn ℝ 1 (fderivWithin ℝ k (Icc 0 1 ×ˢ Icc 0 1))
      (Icc 0 1 ×ˢ Icc 0 1) := hk.fderivWithin hudSq (by norm_num)
  obtain ⟨dxk, hdxk_eq⟩ : ∃ dxk : ℝ → ℝ → ℝ,
      dxk = fun x t ↦ fderivWithin ℝ k (Icc 0 1 ×ˢ Icc 0 1) (x, t) (1, 0) := ⟨_, rfl⟩
  obtain ⟨dxxk, hdxxk_eq⟩ : ∃ dxxk : ℝ → ℝ → ℝ,
      dxxk = fun x t ↦
        iteratedFDerivWithin ℝ 2 k (Icc 0 1 ×ˢ Icc 0 1) (x, t) ![(1, 0), (1, 0)] := ⟨_, rfl⟩
  have hdxk_cont : ContinuousOn (fun p : ℝ × ℝ ↦ dxk p.1 p.2) (Icc 0 1 ×ˢ Icc 0 1) := by
    rw [hdxk_eq]
    exact (hfd1.clm_apply contDiffOn_const).continuousOn
  have hdxxk_cont : ContinuousOn (fun p : ℝ × ℝ ↦ dxxk p.1 p.2) (Icc 0 1 ×ˢ Icc 0 1) := by
    rw [hdxxk_eq]
    exact (continuous_eval_const ![(1, 0), (1, 0)]).comp_continuousOn
      (hk.continuousOn_iteratedFDerivWithin le_rfl hudSq)
  have hderiv1 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s ↦ k (s, t)) (dxk x t) (Icc 0 1) x := fun t ht x hx ↦ by
    rw [hdxk_eq]
    have hd_s : HasDerivWithinAt (fun s : ℝ ↦ (s, t)) (1, 0) (Icc 0 1) x :=
      (hasDerivWithinAt_id x (Icc 0 1)).prodMk (hasDerivWithinAt_const x (Icc 0 1) t)
    have hd_k : HasFDerivWithinAt k (fderivWithin ℝ k (Icc 0 1 ×ˢ Icc 0 1) (x, t))
        (Icc 0 1 ×ˢ Icc 0 1) (x, t) :=
      (hk.differentiableOn (by norm_num) (x, t) ⟨hx, ht⟩).hasFDerivWithinAt
    exact hd_k.comp_hasDerivWithinAt (s := Icc 0 1) x hd_s fun _ hs ↦ Set.mk_mem_prod hs ht
  have hderiv2 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s ↦ dxk s t) (dxxk x t) (Icc 0 1) x := fun t ht x hx ↦ by
    rw [hdxk_eq, hdxxk_eq]
    have hd_s : HasDerivWithinAt (fun s : ℝ ↦ (s, t)) (1, 0) (Icc 0 1) x :=
      (hasDerivWithinAt_id x (Icc 0 1)).prodMk (hasDerivWithinAt_const x (Icc 0 1) t)
    have hd_g : HasFDerivWithinAt (fderivWithin ℝ k (Icc 0 1 ×ˢ Icc 0 1))
        (fderivWithin ℝ (fderivWithin ℝ k (Icc 0 1 ×ˢ Icc 0 1)) (Icc 0 1 ×ˢ Icc 0 1) (x, t))
        (Icc 0 1 ×ˢ Icc 0 1) (x, t) :=
      (hfd1.differentiableOn one_ne_zero (x, t) ⟨hx, ht⟩).hasFDerivWithinAt
    have hd_p := hd_g.clm_apply (hasFDerivWithinAt_const ((1 : ℝ), (0 : ℝ)) (x, t)
      (Icc 0 1 ×ˢ Icc 0 1))
    have hcomp := hd_p.comp_hasDerivWithinAt (s := Icc 0 1) x hd_s fun _ hs ↦ Set.mk_mem_prod hs ht
    have heval : ((fderivWithin ℝ k (Icc 0 1 ×ˢ Icc 0 1) (x, t) ∘SL
          (0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) +
        (fderivWithin ℝ (fderivWithin ℝ k (Icc 0 1 ×ˢ Icc 0 1))
          (Icc 0 1 ×ˢ Icc 0 1) (x, t)).flip (1, 0)) (1, 0)) =
        iteratedFDerivWithin ℝ 2 k (Icc 0 1 ×ˢ Icc 0 1) (x, t) ![(1, 0), (1, 0)] := by
      simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
        zero_apply, map_zero, zero_add, ContinuousLinearMap.flip_apply]
      rw [iteratedFDerivWithin_succ_apply_right (hs := hudSq) (hx := ⟨hx, ht⟩),
        iteratedFDerivWithin_one_apply (h := hudSq (x, t) ⟨hx, ht⟩)]
      rfl
    rwa [heval] at hcomp
  have hk0_cont : ContinuousOn (fun t ↦ k (0, t)) (Icc 0 1) :=
    hk.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      fun _ ht ↦ ⟨⟨le_rfl, zero_le_one⟩, ht⟩
  have hk1_cont : ContinuousOn (fun t ↦ k (1, t)) (Icc 0 1) :=
    hk.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      fun _ ht ↦ ⟨⟨zero_le_one, le_rfl⟩, ht⟩
  have hdx0_cont : ContinuousOn (fun t ↦ dxk 0 t) (Icc 0 1) :=
    hdxk_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun _ ht ↦ ⟨⟨le_rfl, zero_le_one⟩, ht⟩
  have hdx1_cont : ContinuousOn (fun t ↦ dxk 1 t) (Icc 0 1) :=
    hdxk_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun _ ht ↦ ⟨⟨zero_le_one, le_rfl⟩, ht⟩
  have hdxx0_cont : ContinuousOn (fun t ↦ dxxk 0 t) (Icc 0 1) :=
    hdxxk_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun _ ht ↦ ⟨⟨le_rfl, zero_le_one⟩, ht⟩
  have hdxx1_cont : ContinuousOn (fun t ↦ dxxk 1 t) (Icc 0 1) :=
    hdxxk_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun _ ht ↦ ⟨⟨zero_le_one, le_rfl⟩, ht⟩
  have hcd_ext := contDiffOn_two_parametric_integral
    (F0 := fun x t ↦
      if x < 0 then k (0, t) + dxk 0 t * x + dxxk 0 t * x ^ 2 / 2
      else if x ≤ 1 then k (x, t)
      else k (1, t) + dxk 1 t * (x - 1) + dxxk 1 t * (x - 1) ^ 2 / 2)
    (F1 := fun x t ↦
      if x < 0 then dxk 0 t + dxxk 0 t * x
      else if x ≤ 1 then dxk x t
      else dxk 1 t + dxxk 1 t * (x - 1))
    (F2 := fun x t ↦
      if x < 0 then dxxk 0 t else if x ≤ 1 then dxxk x t else dxxk 1 t)
    hu
    (continuous_quad_piecewise (g := fun x t ↦ k (x, t))
      hk0_cont hdx0_cont hdxx0_cont hk1_cont hdx1_cont hdxx1_cont
      hk.continuousOn (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))
    (continuous_lin_piecewise hdx0_cont hdxx0_cont hdx1_cont hdxx1_cont
      hdxk_cont (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))
    (continuous_step_piecewise hdxx0_cont hdxx1_cont hdxxk_cont (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))
    (fun t ht x ↦ hasDerivAt_quad_piecewise rfl rfl rfl rfl (hderiv1 t ht) x)
    (fun t ht x ↦ hasDerivAt_lin_piecewise rfl rfl rfl rfl (hderiv2 t ht) x)
  refine hcd_ext.congr fun x hx ↦ ?_
  rw [fredholmOp_def]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht
  rw [ite_eq_right (not_lt.mpr hx.1), ite_eq_left hx.2]

/-- `C²` regularity of `functionalFredholmOp k φ u` on `[0, 1]` when `k ∈ C²([0, 1]²)`,
`φ : [0, 1] → [0, 1]` is continuous, and `u ∈ C([0, 1])`. -/
theorem contDiffOn_two_functionalFredholmOp {k : ℝ × ℝ → ℝ} {φ u : ℝ → ℝ}
    (hk : ContDiffOn ℝ 2 k (Icc 0 1 ×ˢ Icc 0 1))
    (hφ_cont : ContinuousOn φ (Icc 0 1)) (hφ_maps : MapsTo φ (Icc 0 1) (Icc 0 1))
    (hu : ContinuousOn u (Icc 0 1)) :
    ContDiffOn ℝ 2 (functionalFredholmOp k φ u) (Icc 0 1) := by
  rw [functionalFredholmOp_eq_fredholmOp_comp]
  exact contDiffOn_two_fredholmOp hk (hu.comp hφ_cont hφ_maps)

/-- `C²` regularity propagation through the nonlinear operator `fideOperator f k₀ k₁ φ ψ` on
`[0, 1]` when `f` is `C²` on an open neighborhood of `domainDM k₀ k₁ M`, `k₀, k₁ ∈ C²([0, 1]²)`,
`φ ∈ C²([0, 1])` maps `[0, 1]` into `[0, 1]`, and `ψ ∈ C([0, 1])` satisfies `|ψ| ≤ M`. -/
theorem contDiffOn_two_fideOperator {f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {k₀ k₁ : ℝ × ℝ → ℝ}
    {φ ψ : ℝ → ℝ} {M : ℝ} {U : Set (ℝ × ℝ × ℝ × ℝ × ℝ)}
    (hk₀ : ContDiffOn ℝ 2 k₀ (Icc 0 1 ×ˢ Icc 0 1))
    (hk₁ : ContDiffOn ℝ 2 k₁ (Icc 0 1 ×ˢ Icc 0 1))
    (hφ_cd : ContDiffOn ℝ 2 φ (Icc 0 1)) (hφ_maps : MapsTo φ (Icc 0 1) (Icc 0 1))
    (hU_sub : domainDM k₀ k₁ M ⊆ U) (hf_cd : ContDiffOn ℝ 2 f U)
    (hψ_cont : ContinuousOn ψ (Icc 0 1)) (hψ_bound : ∀ s ∈ Icc 0 1, |ψ s| ≤ M) :
    ContDiffOn ℝ 2 (fideOperator f k₀ k₁ φ ψ) (Icc 0 1) := by
  have hu_cd : ContDiffOn ℝ 2 (navierGreenOp ψ) (Icc 0 1) :=
    (contDiffOn_four_navierGreenOp hψ_cont).of_le (by norm_num)
  have hy_cd : ContDiffOn ℝ 2 (fun x ↦ navierGreenOp ψ (φ x)) (Icc 0 1) :=
    hu_cd.comp hφ_cd hφ_maps
  have hv_cd : ContDiffOn ℝ 2 (fredholmOp k₀ (navierGreenOp ψ)) (Icc 0 1) :=
    contDiffOn_two_fredholmOp hk₀ hu_cd.continuousOn
  have hz_cd : ContDiffOn ℝ 2 (functionalFredholmOp k₁ φ (navierGreenOp ψ)) (Icc 0 1) :=
    contDiffOn_two_functionalFredholmOp hk₁ hφ_cd.continuousOn hφ_maps hu_cd.continuousOn
  have hjet_cd : ContDiffOn ℝ 2
      (fun x ↦ (x, navierGreenOp ψ x, navierGreenOp ψ (φ x),
        fredholmOp k₀ (navierGreenOp ψ) x,
        functionalFredholmOp k₁ φ (navierGreenOp ψ) x)) (Icc 0 1) :=
    contDiffOn_id.prodMk (hu_cd.prodMk (hy_cd.prodMk (hv_cd.prodMk hz_cd)))
  rw [show fideOperator f k₀ k₁ φ ψ = fun x ↦
      f (x, navierGreenOp ψ x, navierGreenOp ψ (φ x),
        fredholmOp k₀ (navierGreenOp ψ) x,
        functionalFredholmOp k₁ φ (navierGreenOp ψ) x) from
    funext fun x ↦ (fideOperator_def f k₀ k₁ φ ψ x).trans (fideRHS_def _ _ _ _ _ _)]
  exact hf_cd.comp hjet_cd fun x hx ↦
    hU_sub (jet_navierGreenOp_mem_domainDM_of_bound hk₀.continuousOn hk₁.continuousOn
      hφ_cd.continuousOn hφ_maps hψ_cont hψ_bound hx)

end Papers.arxiv_2111_12826

end
