module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Kindermann, "Optimal-order
   convergence of Nesterov acceleration for linear ill-posed problems", arXiv:2101.08168 (v1),
   https://arxiv.org/abs/2101.08168, DOI: https://doi.org/10.1088/1361-6420/abf5bc. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical
public import PaperLib.Analysis.OrthogonalPolynomials.Legendre

import PaperLib.Analysis.MvPolynomial.MarkovBernstein.Univariate
import PaperLib.Analysis.OrthogonalPolynomials.TensorLegendre
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Residual and Spectral Filter Polynomials for Nesterov Acceleration

Formalizes the momentum schedule, residual and spectral filter polynomials, classical Gegenbauer /
Legendre / Chebyshev representations, $\beta \to -1^+$ boundary continuity, and scalar polynomial
stability bounds for linear Nesterov acceleration from Stefan Kindermann, *Optimal-order
convergence of Nesterov acceleration for linear ill-posed problems*
(`arXiv:2101.08168v1`, `mainnest.tex`).

## Main declarations

All declarations live in `namespace Papers.«arxiv-2101.08168»`:

* **Nesterov momentum sequence and $\beta = -1$ boundary limit**:
  `nesterovAlpha`, `nesterovAlpha_def`, `nesterovAlpha_one`,
  `nesterovAlpha_nonneg`, `nesterovAlpha_pos`, `nesterovAlpha_lt_one`,
  `nesterovAlphaNegOne`, `nesterovAlphaNegOne_def`, `nesterovAlphaNegOne_one`,
  `nesterovAlphaNegOne_of_ge_two`, `tendsto_nesterovAlpha_neg_one`.
* **Residual and spectral filter polynomials**:
  `nesterovResidualPoly`, `nesterovResidualPoly_def`,
  `nesterovResidualPoly_zero`, `nesterovResidualPoly_one`,
  `nesterovResidualPoly_add_two`, `nesterovResidualPoly_succ_of_pos`,
  `eval_zero_nesterovResidualPoly`, `eval_one_nesterovResidualPoly`,
  `natDegree_nesterovResidualPoly_le`, `nesterovResidualPoly_const_zero`,
  `nesterovFilterPoly`, `nesterovFilterPoly_def`,
  `nesterovFilterPoly_zero`, `nesterovFilterPoly_one`,
  `nesterovFilterPoly_add_two`, `nesterovFilterPoly_succ_of_pos`,
  `one_sub_nesterovResidualPoly_eq_X_mul`,
  `eval_nesterovFilterPoly_of_ne_zero`, `eval_zero_nesterovFilterPoly`.
* **Gegenbauer representation and classical specializations**:
  `nesterovResidualPoly_comp_one_sub_X_sq_eq_gegenbauer`,
  `eval_nesterovResidualPoly_eq_gegenbauer`,
  `eval_nesterovResidualPoly_zero_eq_legendre`,
  `eval_nesterovResidualPoly_one_eq_chebyshevU`,
  `nesterovResidualPoly_neg_one_comp_one_sub_X_sq`,
  `eval_nesterovResidualPoly_neg_one_eq_chebyshevT`,
  `tendsto_eval_nesterovResidualPoly_neg_one`,
  `tendsto_eval_nesterovFilterPoly_neg_one`.
* **Scalar residual and spectral filter estimates**:
  `abs_gegenbauerPoly_sqrt_one_sub_div_eval_one_le_one`,
  `abs_eval_nesterovResidualPoly_le_one`,
  `tendsto_eval_nesterovResidualPoly_nhds_zero_of_mem_Ioc`,
  `tendsto_eval_nesterovResidualPoly_nhds_zero`,
  `abs_eval_nesterovFilterPoly_le`, `abs_eval_nesterovFilterPoly_le_sq`,
  `mul_sq_eval_nesterovFilterPoly_le_tight`, `mul_sq_eval_nesterovFilterPoly_le`,
  `one_sub_mul_sq_le_eval_nesterovResidualPoly`.

## Source correspondence

* Section 1 (`\label{achoice}`, line 62): `nesterovAlpha`.
* Section 2 (`\label{resi}`, lines 156–180): `nesterovResidualPoly`,
  `nesterovFilterPoly`, `nesterovResidualPoly_const_zero`,
  `one_sub_nesterovResidualPoly_eq_X_mul`.
* Section 2, Theorem 1 (`\label{thone}`, `\label{resibesi}`, lines 212–270) and Remark 1
  (lines 276–293): `nesterovResidualPoly_comp_one_sub_X_sq_eq_gegenbauer` through
  `tendsto_eval_nesterovFilterPoly_neg_one`.
* Section 3.2 (`\label{Gegbound}`, `\label{resbound}`, `\label{rescon}`, Proposition 1
  `\label{estdata}`, lines 462–530):
  `abs_gegenbauerPoly_sqrt_one_sub_div_eval_one_le_one` through
  `one_sub_mul_sq_le_eval_nesterovResidualPoly`.

## Formalization Notes

None in this module (see `OrthogonalSchedules.lean` and `README.md` `## Formalization Notes`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2101_08168

open Polynomial

/-! ### 1. Nesterov Momentum Sequence -/

section MomentumParameters

/-- Nesterov momentum sequence $\alpha_k = \frac{k - 1}{k + \beta}$ parameterized by
$\beta \in \mathbb{R}$. -/
def nesterovAlpha (β : ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ) - 1) / ((k : ℝ) + β)

/-- Definitional formula for `nesterovAlpha`. -/
theorem nesterovAlpha_def (β : ℝ) (k : ℕ) :
    nesterovAlpha β k = ((k : ℝ) - 1) / ((k : ℝ) + β) := rfl

@[simp, grind =]
theorem nesterovAlpha_one (β : ℝ) : nesterovAlpha β 1 = 0 := by
  simp [nesterovAlpha_def]

/-- Nonnegativity of `nesterovAlpha β k` for `-1 < β` and `1 ≤ k`. -/
theorem nesterovAlpha_nonneg {β : ℝ} (hβ : -1 < β) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ nesterovAlpha β k := by
  rw [nesterovAlpha_def]
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  exact div_nonneg (by linarith) (by linarith)

/-- Strict positivity of `nesterovAlpha β k` for `-1 < β` and `2 ≤ k`. -/
theorem nesterovAlpha_pos {β : ℝ} (hβ : -1 < β) {k : ℕ} (hk : 2 ≤ k) :
    0 < nesterovAlpha β k := by
  rw [nesterovAlpha_def]
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  exact div_pos (by linarith) (by linarith)

/-- Strict upper bound `nesterovAlpha β k < 1` for `-1 < β` and `1 ≤ k`. -/
theorem nesterovAlpha_lt_one {β : ℝ} (hβ : -1 < β) {k : ℕ} (hk : 1 ≤ k) :
    nesterovAlpha β k < 1 := by
  rw [nesterovAlpha_def]
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [div_lt_one (by linarith)]
  linarith

/-- Boundary Nesterov momentum sequence at $\beta = -1$, equal to $0$ at $k = 1$ and $1$ for
$k \neq 1$. -/
def nesterovAlphaNegOne (k : ℕ) : ℝ :=
  if k = 1 then 0 else 1

/-- Definitional formula for `nesterovAlphaNegOne`. -/
theorem nesterovAlphaNegOne_def (k : ℕ) :
    nesterovAlphaNegOne k = if k = 1 then 0 else 1 := rfl

@[simp, grind =]
theorem nesterovAlphaNegOne_one : nesterovAlphaNegOne 1 = 0 := rfl

/-- For `2 ≤ k`, `nesterovAlphaNegOne k = 1`. -/
theorem nesterovAlphaNegOne_of_ge_two {k : ℕ} (hk : 2 ≤ k) :
    nesterovAlphaNegOne k = 1 := by
  rw [nesterovAlphaNegOne_def, ite_eq_right_iff.mpr (by omega)]

/-- Right-hand limit $\lim_{\beta \to -1^+} \alpha_k(\beta) = \alpha_k(-1)$ for every $k \ge 1$. -/
theorem tendsto_nesterovAlpha_neg_one {k : ℕ} (hk : 1 ≤ k) :
    Filter.Tendsto (fun β ↦ nesterovAlpha β k)
      (nhdsWithin (-1) (Set.Ioi (-1))) (nhds (nesterovAlphaNegOne k)) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp only [nesterovAlpha_one, nesterovAlphaNegOne_one]
    exact tendsto_const_nhds
  · rw [nesterovAlphaNegOne_of_ge_two hk2]
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    have hcont : Filter.Tendsto (fun β : ℝ ↦ ((k : ℝ) - 1) / ((k : ℝ) + β))
        (nhds (-1)) (nhds (((k : ℝ) - 1) / ((k : ℝ) + (-1)))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add Filter.tendsto_id) (by linarith)
    rw [show (k : ℝ) + (-1) = (k : ℝ) - 1 by ring, div_self (by linarith)] at hcont
    exact hcont.mono_left nhdsWithin_le_nhds

end MomentumParameters

/-! ### 2. Residual and Spectral Filter Polynomials -/

section ResidualAndFilter

/-- Residual polynomial $r_k(\lambda) \in \mathbb{R}[X]$ of linear Nesterov acceleration with
momentum sequence $\alpha \colon \mathbb{N} \to \mathbb{R}$. -/
def nesterovResidualPoly (α : ℕ → ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 1 - X
  | k + 2 =>
      (1 - X) * (nesterovResidualPoly α (k + 1) +
        C (α (k + 1)) * (nesterovResidualPoly α (k + 1) - nesterovResidualPoly α k))

/-- Definitional case split of `nesterovResidualPoly`. -/
theorem nesterovResidualPoly_def (α : ℕ → ℝ) (n : ℕ) :
    nesterovResidualPoly α n =
      match n with
      | 0 => 1
      | 1 => 1 - X
      | k + 2 =>
          (1 - X) * (nesterovResidualPoly α (k + 1) +
            C (α (k + 1)) * (nesterovResidualPoly α (k + 1) - nesterovResidualPoly α k)) := by
  rcases n with _ | _ | k <;> rfl

@[simp, grind =]
theorem nesterovResidualPoly_zero (α : ℕ → ℝ) : nesterovResidualPoly α 0 = 1 := rfl

@[simp, grind =]
theorem nesterovResidualPoly_one (α : ℕ → ℝ) : nesterovResidualPoly α 1 = 1 - X := rfl

/-- Three-term recurrence for `nesterovResidualPoly α (k + 2)`. -/
theorem nesterovResidualPoly_add_two (α : ℕ → ℝ) (k : ℕ) :
    nesterovResidualPoly α (k + 2) =
      (1 - X) * (nesterovResidualPoly α (k + 1) +
        C (α (k + 1)) * (nesterovResidualPoly α (k + 1) - nesterovResidualPoly α k)) := rfl

/-- Three-term recurrence for `nesterovResidualPoly α (k + 1)` when `1 ≤ k`. -/
theorem nesterovResidualPoly_succ_of_pos (α : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    nesterovResidualPoly α (k + 1) =
      (1 - X) * (nesterovResidualPoly α k +
        C (α k) * (nesterovResidualPoly α k - nesterovResidualPoly α (k - 1))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl

/-- Every residual polynomial satisfies the normalization $r_k(0) = 1$. -/
@[simp, grind =]
theorem eval_zero_nesterovResidualPoly (α : ℕ → ℝ) (k : ℕ) :
    (nesterovResidualPoly α k).eval 0 = 1 := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 => rw [nesterovResidualPoly_add_two]; simp [ih0, ih1]

/-- For every `1 ≤ k`, the residual polynomial vanishes at `1`: $r_k(1) = 0$. -/
theorem eval_one_nesterovResidualPoly (α : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (nesterovResidualPoly α k).eval 1 = 0 := by
  rcases k with _ | _ | m
  · omega
  · simp
  · rw [nesterovResidualPoly_add_two]; simp

/-- Degree bound $\deg(r_k) \le k$ for every momentum sequence $\alpha$. -/
theorem natDegree_nesterovResidualPoly_le (α : ℕ → ℝ) (k : ℕ) :
    (nesterovResidualPoly α k).natDegree ≤ k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [nesterovResidualPoly_one]
    exact (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
  | more k ih0 ih1 =>
    rw [nesterovResidualPoly_add_two]
    have h1X : (1 - X : ℝ[X]).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
    have hsub : (nesterovResidualPoly α (k + 1) - nesterovResidualPoly α k).natDegree ≤ k + 1 :=
      (natDegree_sub_le _ _).trans (max_le ih1 (ih0.trans (Nat.le_succ k)))
    have hcomb : (nesterovResidualPoly α (k + 1) +
        C (α (k + 1)) * (nesterovResidualPoly α (k + 1) -
          nesterovResidualPoly α k)).natDegree ≤ k + 1 :=
      (natDegree_add_le _ _).trans (max_le ih1 ((natDegree_C_mul_le _ _).trans hsub))
    exact natDegree_mul_le.trans (by omega)

/-- Landweber specialization: when $\alpha_k = 0$ identically, $r_k(X) = (1 - X)^k$. -/
theorem nesterovResidualPoly_const_zero (k : ℕ) :
    nesterovResidualPoly (fun _ ↦ 0) k = (1 - X) ^ k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k _ ih1 => rw [nesterovResidualPoly_add_two, ih1, map_zero, zero_mul, add_zero]; ring

/-- Spectral filter polynomial $g_k(\lambda) \in \mathbb{R}[X]$ associated with Nesterov
acceleration, satisfying $1 - r_k(X) = X g_k(X)$. -/
def nesterovFilterPoly (α : ℕ → ℝ) : ℕ → ℝ[X]
  | 0 => 0
  | 1 => 1
  | k + 2 =>
      nesterovFilterPoly α (k + 1) +
        C (α (k + 1)) * (nesterovFilterPoly α (k + 1) - nesterovFilterPoly α k) +
        nesterovResidualPoly α (k + 1) +
        C (α (k + 1)) * (nesterovResidualPoly α (k + 1) - nesterovResidualPoly α k)

/-- Definitional case split of `nesterovFilterPoly`. -/
theorem nesterovFilterPoly_def (α : ℕ → ℝ) (n : ℕ) :
    nesterovFilterPoly α n =
      match n with
      | 0 => 0
      | 1 => 1
      | k + 2 =>
          nesterovFilterPoly α (k + 1) +
            C (α (k + 1)) * (nesterovFilterPoly α (k + 1) - nesterovFilterPoly α k) +
            nesterovResidualPoly α (k + 1) +
            C (α (k + 1)) * (nesterovResidualPoly α (k + 1) - nesterovResidualPoly α k) := by
  rcases n with _ | _ | k <;> rfl

@[simp, grind =]
theorem nesterovFilterPoly_zero (α : ℕ → ℝ) : nesterovFilterPoly α 0 = 0 := rfl

@[simp, grind =]
theorem nesterovFilterPoly_one (α : ℕ → ℝ) : nesterovFilterPoly α 1 = 1 := rfl

/-- Recurrence relation for `nesterovFilterPoly α (k + 2)`. -/
theorem nesterovFilterPoly_add_two (α : ℕ → ℝ) (k : ℕ) :
    nesterovFilterPoly α (k + 2) =
      nesterovFilterPoly α (k + 1) +
        C (α (k + 1)) * (nesterovFilterPoly α (k + 1) - nesterovFilterPoly α k) +
        nesterovResidualPoly α (k + 1) +
        C (α (k + 1)) * (nesterovResidualPoly α (k + 1) - nesterovResidualPoly α k) := rfl

/-- Recurrence relation for `nesterovFilterPoly α (k + 1)` when `1 ≤ k`. -/
theorem nesterovFilterPoly_succ_of_pos (α : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    nesterovFilterPoly α (k + 1) =
      nesterovFilterPoly α k +
        C (α k) * (nesterovFilterPoly α k - nesterovFilterPoly α (k - 1)) +
        nesterovResidualPoly α k +
        C (α k) * (nesterovResidualPoly α k - nesterovResidualPoly α (k - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl

/-- Exact polynomial factorization $1 - r_k(X) = X g_k(X)$ in $\mathbb{R}[X]$. -/
theorem one_sub_nesterovResidualPoly_eq_X_mul (α : ℕ → ℝ) (k : ℕ) :
    1 - nesterovResidualPoly α k = X * nesterovFilterPoly α k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    rw [nesterovResidualPoly_add_two, nesterovFilterPoly_add_two]
    linear_combination (1 + C (α (k + 1))) * ih1 - C (α (k + 1)) * ih0

/-- For $\lambda \neq 0$, the spectral filter polynomial evaluates to
$g_k(\lambda) = \frac{1 - r_k(\lambda)}{\lambda}$. -/
theorem eval_nesterovFilterPoly_of_ne_zero (α : ℕ → ℝ) (k : ℕ) {lam : ℝ} (hlam : lam ≠ 0) :
    (nesterovFilterPoly α k).eval lam = (1 - (nesterovResidualPoly α k).eval lam) / lam := by
  have h := congrArg (eval lam) (one_sub_nesterovResidualPoly_eq_X_mul α k)
  simp only [eval_sub, eval_one, eval_mul, eval_X] at h
  exact (eq_div_iff hlam).mpr (by linarith)

/-- At $\lambda = 0$, $g_k(0) = -r_k'(0)$. -/
theorem eval_zero_nesterovFilterPoly (α : ℕ → ℝ) (k : ℕ) :
    (nesterovFilterPoly α k).eval 0 = -(nesterovResidualPoly α k).derivative.eval 0 := by
  have h := congrArg derivative (one_sub_nesterovResidualPoly_eq_X_mul α k)
  rw [derivative_sub, derivative_one, zero_sub, derivative_mul, derivative_X, one_mul] at h
  have hev := congrArg (eval 0) h
  simp only [eval_neg, eval_add, eval_mul, eval_X, zero_mul, add_zero] at hev
  linarith

end ResidualAndFilter

/-! ### 3. Gegenbauer Representation and Classical Specializations -/

section GegenbauerRepresentation

private lemma sqrt_one_sub_pow_eq_rpow {lam : ℝ} (hlam : lam ≤ 1) (n : ℕ) :
    (Real.sqrt (1 - lam)) ^ n = (1 - lam) ^ ((n : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ n, ← Real.rpow_mul (sub_nonneg.mpr hlam)]
  congr 1; ring

private lemma succ_mul_eval_one_gegenbauerPoly (γ : ℝ) (m : ℕ) :
    ((m : ℝ) + 1) * (gegenbauerPoly ℝ γ (m + 1)).eval 1 =
      ((m : ℝ) + 2 * γ) * (gegenbauerPoly ℝ γ m).eval 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hrec := eval_gegenbauerPoly_recurrence ℝ γ m 1
    simp only [mul_one, Nat.cast_add, Nat.cast_one] at hrec ⊢
    linarith

private lemma normalized_gegenbauerPoly_recurrence {β : ℝ} (hβ : -1 < β) (n : ℕ) :
    C ((gegenbauerPoly ℝ ((β + 1) / 2) (n + 2)).eval 1)⁻¹ *
        gegenbauerPoly ℝ ((β + 1) / 2) (n + 2) =
      C (1 + nesterovAlpha β (n + 2)) * X *
        (C ((gegenbauerPoly ℝ ((β + 1) / 2) (n + 1)).eval 1)⁻¹ *
          gegenbauerPoly ℝ ((β + 1) / 2) (n + 1)) -
      C (nesterovAlpha β (n + 2)) *
        (C ((gegenbauerPoly ℝ ((β + 1) / 2) n).eval 1)⁻¹ *
          gegenbauerPoly ℝ ((β + 1) / 2) n) := by
  set γ : ℝ := (β + 1) / 2
  have hγ : 0 < γ := by dsimp [γ]; linarith
  set g0 := (gegenbauerPoly ℝ γ n).eval 1
  set g1 := (gegenbauerPoly ℝ γ (n + 1)).eval 1
  set g2 := (gegenbauerPoly ℝ γ (n + 2)).eval 1
  have hg0 : g0 ≠ 0 := (eval_one_gegenbauerPoly_pos hγ n).ne'
  have hg1 : g1 ≠ 0 := (eval_one_gegenbauerPoly_pos hγ (n + 1)).ne'
  have hg2 : g2 ≠ 0 := (eval_one_gegenbauerPoly_pos hγ (n + 2)).ne'
  have hn2 : ((n : ℝ) + 2) ≠ 0 := by positivity
  have hnβ : ((n : ℝ) + 2 + β) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hstep0 : ((n : ℝ) + 1) * g1 = ((n : ℝ) + 2 * γ) * g0 :=
    succ_mul_eval_one_gegenbauerPoly γ n
  have hstep1 : ((n : ℝ) + 2) * g2 = ((n : ℝ) + 1 + 2 * γ) * g1 := by
    have h := succ_mul_eval_one_gegenbauerPoly γ (n + 1)
    rw [show (((n + 1 : ℕ) : ℝ) + 1) = (n : ℝ) + 2 by push_cast; ring,
      show (((n + 1 : ℕ) : ℝ) + 2 * γ) = (n : ℝ) + 1 + 2 * γ by push_cast; ring] at h
    exact h
  have hc1 : g2⁻¹ * (2 * ((n : ℝ) + 1 + γ) / ((n : ℝ) + 2)) =
      (1 + nesterovAlpha β (n + 2)) * g1⁻¹ := by
    rw [nesterovAlpha_def]; push_cast; field_simp [hg1, hg2, hn2, hnβ]
    dsimp only [γ] at hstep1 ⊢
    linear_combination -((n : ℝ) + 2 + β + ((n : ℝ) + 2 - 1)) * hstep1
  have hc0 : g2⁻¹ * (((n : ℝ) + 2 * γ) / ((n : ℝ) + 2)) = nesterovAlpha β (n + 2) * g0⁻¹ := by
    rw [nesterovAlpha_def]; push_cast; field_simp [hg0, hg2, hn2, hnβ]
    dsimp only [γ] at hstep0 hstep1 ⊢
    linear_combination -((n : ℝ) + 2 + β) * hstep0 - ((n : ℝ) + 1) * hstep1
  rw [gegenbauerPoly_add_two, mul_sub]
  congr 1
  · rw [show C g2⁻¹ *
          (C (2 * ((n : ℝ) + 1 + γ) / ((n : ℝ) + 2)) * X * gegenbauerPoly ℝ γ (n + 1)) =
        C (g2⁻¹ * (2 * ((n : ℝ) + 1 + γ) / ((n : ℝ) + 2))) * X * gegenbauerPoly ℝ γ (n + 1) by
        simp only [map_mul]; ring, hc1,
      show C (1 + nesterovAlpha β (n + 2)) * X * (C g1⁻¹ * gegenbauerPoly ℝ γ (n + 1)) =
        C ((1 + nesterovAlpha β (n + 2)) * g1⁻¹) * X * gegenbauerPoly ℝ γ (n + 1) by
        simp only [map_mul]; ring]
  · rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, hc0]

/-- Polynomial Gegenbauer representation of Nesterov residual polynomials under the substitution
$\lambda = 1 - X^2$: for $\beta > -1$ and $k \ge 1$,
$r_k(1 - X^2) = C_{k - 1}^{(\frac{\beta + 1}{2})}(1)^{-1} X^{k + 1}
C_{k - 1}^{(\frac{\beta + 1}{2})}(X)$. -/
theorem nesterovResidualPoly_comp_one_sub_X_sq_eq_gegenbauer {β : ℝ} (hβ : -1 < β) {k : ℕ}
    (hk : 1 ≤ k) :
    (nesterovResidualPoly (nesterovAlpha β) k).comp (1 - X ^ 2) =
      C ((gegenbauerPoly ℝ ((β + 1) / 2) (k - 1)).eval 1)⁻¹ *
        (X ^ (k + 1) * gegenbauerPoly ℝ ((β + 1) / 2) (k - 1)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  simp only [Nat.add_sub_cancel]
  induction n using Nat.twoStepInduction with
  | zero => simp [sub_comp]
  | one =>
    have h2γ : 2 * ((β + 1) / 2) ≠ 0 := by linarith
    rw [nesterovResidualPoly_add_two, nesterovAlpha_one, map_zero, zero_mul, add_zero,
      nesterovResidualPoly_one, mul_comp, sub_comp, one_comp, X_comp, gegenbauerPoly_one,
      eval_mul, eval_C, eval_X, mul_one,
      show X ^ (1 + 1 + 1) * (C (2 * ((β + 1) / 2)) * X) =
        C (2 * ((β + 1) / 2)) * X ^ 4 by ring,
      ← mul_assoc, ← map_mul, inv_mul_cancel₀ h2γ, map_one, one_mul]
    ring
  | more n ih0 ih1 =>
    rw [show n + 2 + 1 = (n + 1) + 2 by omega, nesterovResidualPoly_add_two, mul_comp, add_comp,
      mul_comp, sub_comp, C_comp, sub_comp, one_comp, X_comp, ih1, ih0,
      show (1 : ℝ[X]) - (1 - X ^ 2) = X ^ 2 by ring]
    let γ : ℝ := (β + 1) / 2
    let Q : ℕ → ℝ[X] := fun m ↦ C ((gegenbauerPoly ℝ γ m).eval 1)⁻¹ * gegenbauerPoly ℝ γ m
    have hQ : ∀ m, C ((gegenbauerPoly ℝ γ m).eval 1)⁻¹ * (X ^ (m + 1 + 1) * gegenbauerPoly ℝ γ m) =
        X ^ (m + 2) * Q m := fun m ↦ by dsimp [Q]; ring
    rw [hQ (n + 1), hQ n, show (n + 1) + 2 + 1 = (n + 2) + 1 + 1 by omega, hQ (n + 2)]
    dsimp only [Q, γ]
    rw [normalized_gegenbauerPoly_recurrence hβ n, show n + 1 + 1 = n + 2 by omega]
    simp only [map_add, map_one]; ring

/-- Pointwise Gegenbauer representation of Nesterov residual polynomials: for $\beta > -1$,
$k \ge 1$, and $\lambda \le 1$,
$r_k(\lambda) = (1 - \lambda)^{\frac{k + 1}{2}}
\frac{C_{k - 1}^{(\frac{\beta + 1}{2})}(\sqrt{1 - \lambda})}{
C_{k - 1}^{(\frac{\beta + 1}{2})}(1)}$. -/
theorem eval_nesterovResidualPoly_eq_gegenbauer {β : ℝ} (hβ : -1 < β) {k : ℕ} (hk : 1 ≤ k)
    {lam : ℝ} (hlam : lam ≤ 1) :
    (nesterovResidualPoly (nesterovAlpha β) k).eval lam =
      (1 - lam) ^ (((k : ℝ) + 1) / 2) *
        ((gegenbauerPoly ℝ ((β + 1) / 2) (k - 1)).eval (Real.sqrt (1 - lam)) /
          (gegenbauerPoly ℝ ((β + 1) / 2) (k - 1)).eval 1) := by
  set t : ℝ := Real.sqrt (1 - lam)
  have hev := congrArg (eval t) (nesterovResidualPoly_comp_one_sub_X_sq_eq_gegenbauer hβ hk)
  simp only [eval_comp, eval_sub, eval_one, eval_pow, eval_X, eval_mul, eval_C] at hev
  rw [show 1 - t ^ 2 = lam by dsimp [t]; rw [Real.sq_sqrt (sub_nonneg.mpr hlam)]; ring] at hev
  rw [hev, sqrt_one_sub_pow_eq_rpow hlam (k + 1), Nat.cast_add, Nat.cast_one, div_eq_mul_inv]; ring

/-- Legendre specialization at $\beta = 0$: for $k \ge 1$ and $\lambda \le 1$,
$r_k(\lambda) = (1 - \lambda)^{\frac{k + 1}{2}} P_{k - 1}(\sqrt{1 - \lambda})$. -/
theorem eval_nesterovResidualPoly_zero_eq_legendre {k : ℕ} (hk : 1 ≤ k) {lam : ℝ}
    (hlam : lam ≤ 1) :
    (nesterovResidualPoly (nesterovAlpha 0) k).eval lam =
      (1 - lam) ^ (((k : ℝ) + 1) / 2) *
        (jacobiPoly ℝ 0 0 (k - 1)).eval (Real.sqrt (1 - lam)) := by
  rw [eval_nesterovResidualPoly_eq_gegenbauer (by norm_num : (-1 : ℝ) < 0) hk hlam]
  congr 1
  rw [show ((0 : ℝ) + 1) / 2 = 1 / 2 by ring]
  have hgeg := gegenbauerPoly_eq_C_mul_jacobiPoly (lam := 1 / 2) (by norm_num) (k - 1)
  rw [show (1 / 2 : ℝ) - 1 / 2 = 0 by ring] at hgeg
  have hev1 : (jacobiPoly ℝ 0 0 (k - 1)).eval 1 = 1 := by
    rw [eval_one_jacobiPoly, zero_add, Ring.choose_natCast, Nat.choose_self, Nat.cast_one]
  have hgeg1 := congrArg (eval 1) hgeg
  simp only [eval_mul, eval_C, hev1, mul_one] at hgeg1
  have hevt := congrArg (eval (Real.sqrt (1 - lam))) hgeg
  simp only [eval_mul, eval_C] at hevt
  rw [hevt, ← hgeg1,
    mul_div_cancel_left₀ _ (eval_one_gegenbauerPoly_pos (by norm_num) (k - 1)).ne']

/-- Chebyshev-II specialization at $\beta = 1$: for $k \ge 1$ and $\lambda \le 1$,
$r_k(\lambda) = (1 - \lambda)^{\frac{k + 1}{2}} \frac{U_{k - 1}(\sqrt{1 - \lambda})}{k}$. -/
theorem eval_nesterovResidualPoly_one_eq_chebyshevU {k : ℕ} (hk : 1 ≤ k) {lam : ℝ}
    (hlam : lam ≤ 1) :
    (nesterovResidualPoly (nesterovAlpha 1) k).eval lam =
      (1 - lam) ^ (((k : ℝ) + 1) / 2) *
        ((Chebyshev.U ℝ ((k - 1 : ℕ) : ℤ)).eval (Real.sqrt (1 - lam)) / (k : ℝ)) := by
  rw [eval_nesterovResidualPoly_eq_gegenbauer (by norm_num : (-1 : ℝ) < 1) hk hlam]
  congr 1
  rw [show ((1 : ℝ) + 1) / 2 = 1 by ring, gegenbauerPoly_one_eq_chebyshevU ℝ (k - 1),
    Chebyshev.U_eval_one]
  congr 1; push_cast [Nat.cast_sub hk]; ring

/-- Polynomial Chebyshev-I representation at the boundary parameter $\beta = -1$:
$r_k(1 - X^2) = X^{k + 1} T_{k - 1}(X)$ for every $k \ge 1$. -/
theorem nesterovResidualPoly_neg_one_comp_one_sub_X_sq {k : ℕ} (hk : 1 ≤ k) :
    (nesterovResidualPoly nesterovAlphaNegOne k).comp (1 - X ^ 2) =
      X ^ (k + 1) * Chebyshev.T ℝ ((k - 1 : ℕ) : ℤ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  simp only [Nat.add_sub_cancel]
  induction n using Nat.twoStepInduction with
  | zero => simp [sub_comp]
  | one =>
    rw [nesterovResidualPoly_add_two, nesterovAlphaNegOne_one, map_zero, zero_mul, add_zero,
      nesterovResidualPoly_one, mul_comp, sub_comp, one_comp, X_comp, Int.ofNat_one,
      Chebyshev.T_one]
    ring
  | more n ih0 ih1 =>
    rw [show n + 2 + 1 = (n + 1) + 2 by omega, nesterovResidualPoly_add_two,
      nesterovAlphaNegOne_of_ge_two (by omega), map_one, one_mul, mul_comp, add_comp, sub_comp,
      sub_comp, one_comp, X_comp, ih1, ih0]
    have hT := Chebyshev.T_add_two ℝ (n : ℤ)
    rw [show (n : ℤ) + 2 = ((n + 2 : ℕ) : ℤ) by omega,
      show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by omega] at hT
    rw [show (n + 1) + 2 + 1 = n + 4 by omega, hT]; ring

/-- Pointwise Chebyshev-I representation at $\beta = -1$: for $k \ge 1$ and $\lambda \le 1$,
$r_k(\lambda) = (1 - \lambda)^{\frac{k + 1}{2}} T_{k - 1}(\sqrt{1 - \lambda})$. -/
theorem eval_nesterovResidualPoly_neg_one_eq_chebyshevT {k : ℕ} (hk : 1 ≤ k) {lam : ℝ}
    (hlam : lam ≤ 1) :
    (nesterovResidualPoly nesterovAlphaNegOne k).eval lam =
      (1 - lam) ^ (((k : ℝ) + 1) / 2) *
        (Chebyshev.T ℝ ((k - 1 : ℕ) : ℤ)).eval (Real.sqrt (1 - lam)) := by
  set t : ℝ := Real.sqrt (1 - lam)
  have hev := congrArg (eval t) (nesterovResidualPoly_neg_one_comp_one_sub_X_sq hk)
  simp only [eval_comp, eval_sub, eval_one, eval_pow, eval_X, eval_mul] at hev
  rw [show 1 - t ^ 2 = lam by dsimp [t]; rw [Real.sq_sqrt (sub_nonneg.mpr hlam)]; ring] at hev
  rw [hev, sqrt_one_sub_pow_eq_rpow hlam (k + 1), Nat.cast_add, Nat.cast_one]

/-- Continuity of the Nesterov residual polynomial at the boundary $\beta \to -1^+$:
$\lim_{\beta \to -1^+} r_k^{(\beta)}(\lambda) = r_k^{(-1)}(\lambda)$ for all $k$ and $\lambda$. -/
theorem tendsto_eval_nesterovResidualPoly_neg_one (k : ℕ) (lam : ℝ) :
    Filter.Tendsto (fun β ↦ (nesterovResidualPoly (nesterovAlpha β) k).eval lam)
      (nhdsWithin (-1) (Set.Ioi (-1)))
      (nhds ((nesterovResidualPoly nesterovAlphaNegOne k).eval lam)) := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    simp only [nesterovResidualPoly_add_two, eval_mul, eval_sub, eval_one, eval_X, eval_add,
      eval_C]
    exact tendsto_const_nhds.mul
      (ih1.add ((tendsto_nesterovAlpha_neg_one (by omega)).mul (ih1.sub ih0)))

/-- Continuity of the Nesterov spectral filter polynomial at the boundary $\beta \to -1^+$:
$\lim_{\beta \to -1^+} g_k^{(\beta)}(\lambda) = g_k^{(-1)}(\lambda)$ for all $k$ and $\lambda$. -/
theorem tendsto_eval_nesterovFilterPoly_neg_one (k : ℕ) (lam : ℝ) :
    Filter.Tendsto (fun β ↦ (nesterovFilterPoly (nesterovAlpha β) k).eval lam)
      (nhdsWithin (-1) (Set.Ioi (-1)))
      (nhds ((nesterovFilterPoly nesterovAlphaNegOne k).eval lam)) := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    simp only [nesterovFilterPoly_add_two, eval_add, eval_mul, eval_sub, eval_C]
    have hα := tendsto_nesterovAlpha_neg_one (k := k + 1) (by omega)
    have hr1 := tendsto_eval_nesterovResidualPoly_neg_one (k + 1) lam
    have hr0 := tendsto_eval_nesterovResidualPoly_neg_one k lam
    exact ((ih1.add (hα.mul (ih1.sub ih0))).add hr1).add (hα.mul (hr1.sub hr0))

end GegenbauerRepresentation


/-! ### 4. Scalar Residual and Spectral Filter Estimates -/

section ScalarEstimates

/-- Uniform bound $\left|\frac{C_{k - 1}^{(\frac{\beta + 1}{2})}(\sqrt{1 - \lambda})}{
C_{k - 1}^{(\frac{\beta + 1}{2})}(1)}\right| \le 1$ for $\beta > -1$ and $\lambda \in [0, 1]$. -/
theorem abs_gegenbauerPoly_sqrt_one_sub_div_eval_one_le_one {β : ℝ} (hβ : -1 < β) (k : ℕ)
    {lam : ℝ} (hlam : lam ∈ Set.Icc 0 1) :
    |(gegenbauerPoly ℝ ((β + 1) / 2) (k - 1)).eval (Real.sqrt (1 - lam)) /
      (gegenbauerPoly ℝ ((β + 1) / 2) (k - 1)).eval 1| ≤ 1 := by
  have hγ : 0 < (β + 1) / 2 := by linarith
  have ht_nonneg : 0 ≤ Real.sqrt (1 - lam) := Real.sqrt_nonneg _
  have ht_le_one : Real.sqrt (1 - lam) ≤ 1 := by
    conv_rhs => rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith [hlam.1])
  have hpos := eval_one_gegenbauerPoly_pos hγ (k - 1)
  rw [abs_div, abs_of_pos hpos, div_le_one hpos]
  exact abs_gegenbauerPoly_eval_le_eval_one hγ (k - 1) ⟨by linarith, ht_le_one⟩

/-- Uniform contractivity $|r_k(\lambda)| \le 1$ of Nesterov residual polynomials on $[0, 1]$ for
$\beta > -1$. -/
theorem abs_eval_nesterovResidualPoly_le_one {β : ℝ} (hβ : -1 < β) (k : ℕ) {lam : ℝ}
    (hlam : lam ∈ Set.Icc 0 1) :
    |(nesterovResidualPoly (nesterovAlpha β) k).eval lam| ≤ 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [eval_nesterovResidualPoly_eq_gegenbauer hβ hk hlam.2, abs_mul]
    have hpow_nonneg : 0 ≤ (1 - lam) ^ (((k : ℝ) + 1) / 2) :=
      Real.rpow_nonneg (sub_nonneg.mpr hlam.2) _
    have hpow_le : (1 - lam) ^ (((k : ℝ) + 1) / 2) ≤ 1 :=
      Real.rpow_le_one (sub_nonneg.mpr hlam.2) (by linarith [hlam.1]) (by positivity)
    rw [abs_of_nonneg hpow_nonneg]
    exact (mul_le_mul hpow_le
      (abs_gegenbauerPoly_sqrt_one_sub_div_eval_one_le_one hβ k hlam) (abs_nonneg _)
      zero_le_one).trans (by norm_num)

/-- Pointwise decay $\lim_{k \to \infty} r_k(\lambda) = 0$ for $\beta > -1$ and
$\lambda \in (0, 1]$. -/
theorem tendsto_eval_nesterovResidualPoly_nhds_zero_of_mem_Ioc {β : ℝ} (hβ : -1 < β) {lam : ℝ}
    (hlam : lam ∈ Set.Ioc 0 1) :
    Filter.Tendsto (fun k ↦ (nesterovResidualPoly (nesterovAlpha β) k).eval lam)
      Filter.atTop (nhds 0) := by
  set t : ℝ := Real.sqrt (1 - lam)
  have ht_nonneg : 0 ≤ t := Real.sqrt_nonneg _
  have ht_lt_one : t < 1 := by
    dsimp [t]; conv_rhs => rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (sub_nonneg.mpr hlam.2) (by linarith [hlam.1])
  refine squeeze_zero_norm' ?_
    ((tendsto_pow_atTop_nhds_zero_of_lt_one ht_nonneg ht_lt_one).comp
      (Filter.tendsto_add_atTop_nat 1))
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  rw [Real.norm_eq_abs, eval_nesterovResidualPoly_eq_gegenbauer hβ hk hlam.2, abs_mul,
    show ((k : ℝ) + 1) / 2 = ((k + 1 : ℕ) : ℝ) / 2 by push_cast; ring,
    ← sqrt_one_sub_pow_eq_rpow hlam.2 (k + 1), abs_of_nonneg (pow_nonneg ht_nonneg _)]
  exact mul_le_of_le_one_right (pow_nonneg ht_nonneg _)
    (abs_gegenbauerPoly_sqrt_one_sub_div_eval_one_le_one hβ k ⟨hlam.1.le, hlam.2⟩)

/-- Pointwise decay $\lim_{k \to \infty} r_k(\lambda) = 0$ for $\beta > -1$ and
$\lambda \in (0, 1)$. -/
theorem tendsto_eval_nesterovResidualPoly_nhds_zero {β : ℝ} (hβ : -1 < β) {lam : ℝ}
    (hlam : lam ∈ Set.Ioo 0 1) :
    Filter.Tendsto (fun k ↦ (nesterovResidualPoly (nesterovAlpha β) k).eval lam)
      Filter.atTop (nhds 0) :=
  tendsto_eval_nesterovResidualPoly_nhds_zero_of_mem_Ioc hβ (Set.Ioo_subset_Ioc_self hlam)

private lemma abs_eval_derivative_nesterovResidualPoly_le {β : ℝ} (hβ : -1 < β) {k : ℕ}
    (hk : 1 ≤ k) {ξ : ℝ} (hξ : ξ ∈ Set.Icc 0 1) :
    |(nesterovResidualPoly (nesterovAlpha β) k).derivative.eval ξ| ≤
      ((k : ℝ) + 1) / 2 + ((k : ℝ) - 1) ^ 2 := by
  set γ : ℝ := (β + 1) / 2
  have hγ : 0 < γ := by dsimp [γ]; linarith
  let Q : ℝ[X] := C ((gegenbauerPoly ℝ γ (k - 1)).eval 1)⁻¹ * gegenbauerPoly ℝ γ (k - 1)
  have hQ_deg : Q.natDegree ≤ k - 1 :=
    (natDegree_C_mul_le _ _).trans (natDegree_gegenbauerPoly_le ℝ γ (k - 1))
  have hQ_bound : ∀ u ∈ Set.Icc (-1 : ℝ) 1, |Q.eval u| ≤ 1 := fun u hu ↦ by
    dsimp [Q]; have hpos := eval_one_gegenbauerPoly_pos hγ (k - 1)
    rw [eval_mul, eval_C, ← div_eq_inv_mul, abs_div, abs_of_pos hpos, div_le_one hpos]
    exact abs_gegenbauerPoly_eval_le_eval_one hγ (k - 1) hu
  have hcomp : (nesterovResidualPoly (nesterovAlpha β) k).comp (1 - X ^ 2) = X ^ (k + 1) * Q := by
    rw [nesterovResidualPoly_comp_one_sub_X_sq_eq_gegenbauer hβ hk]; dsimp [Q, γ]; ring
  have hder := congrArg derivative hcomp
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  simp only [Nat.add_sub_cancel] at hQ_deg hder ⊢
  rw [derivative_comp, derivative_sub, derivative_one, derivative_X_pow, zero_sub,
    derivative_mul, derivative_X_pow] at hder
  have hcancel : -C 2 * (nesterovResidualPoly (nesterovAlpha β) (m + 1)).derivative.comp
        (1 - X ^ 2) =
      C ((m : ℝ) + 2) * X ^ m * Q + X ^ (m + 1) * Q.derivative := by
    apply mul_left_cancel₀ (X_ne_zero (R := ℝ))
    simp only [show 2 - 1 = 1 by rfl, show m + 1 + 1 - 1 = m + 1 by omega, pow_one,
      Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, map_add, map_one, map_ofNat] at hder ⊢
    linear_combination hder
  set t : ℝ := Real.sqrt (1 - ξ)
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht1 : t ≤ 1 := by
    dsimp [t]; conv_rhs => rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith [hξ.1])
  have ht_mem : t ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, ht1⟩
  have hev := congrArg (eval t) hcancel
  simp only [eval_mul, eval_neg, eval_C, eval_comp, eval_sub, eval_one, eval_pow, eval_X,
    eval_add, show 1 - t ^ 2 = ξ by dsimp [t]; rw [Real.sq_sqrt (sub_nonneg.mpr hξ.2)]; ring] at hev
  have hderiv_eq : (nesterovResidualPoly (nesterovAlpha β) (m + 1)).derivative.eval ξ =
      -((((m : ℝ) + 2) / 2) * t ^ m * Q.eval t + (1 / 2) * t ^ (m + 1) * Q.derivative.eval t) := by
    linarith
  have hQ_t : |Q.eval t| ≤ 1 := hQ_bound t ht_mem
  have hQd_t : |Q.derivative.eval t| ≤ (m : ℝ) ^ 2 := by
    simpa using abs_eval_derivative_le hQ_deg hQ_bound ht_mem
  have htm : t ^ m ≤ 1 := pow_le_one₀ ht0 ht1
  have htm1 : t ^ (m + 1) ≤ 1 := pow_le_one₀ ht0 ht1
  have hterm1 : |(((m : ℝ) + 2) / 2) * t ^ m * Q.eval t| ≤ ((m : ℝ) + 2) / 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (pow_nonneg ht0 _)]
    calc (((m : ℝ) + 2) / 2) * t ^ m * |Q.eval t| ≤ (((m : ℝ) + 2) / 2) * 1 * 1 := by gcongr
      _ = ((m : ℝ) + 2) / 2 := by ring
  have hterm2 : |(1 / 2 : ℝ) * t ^ (m + 1) * Q.derivative.eval t| ≤ (1 / 2) * (m : ℝ) ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (pow_nonneg ht0 _)]
    calc (1 / 2 : ℝ) * t ^ (m + 1) * |Q.derivative.eval t|
        ≤ (1 / 2 : ℝ) * 1 * (m : ℝ) ^ 2 := by gcongr
      _ = (1 / 2) * (m : ℝ) ^ 2 := by ring
  rw [hderiv_eq, abs_neg, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  calc |(((m : ℝ) + 2) / 2) * t ^ m * Q.eval t + (1 / 2) * t ^ (m + 1) * Q.derivative.eval t|
      ≤ |(((m : ℝ) + 2) / 2) * t ^ m * Q.eval t| +
          |(1 / 2 : ℝ) * t ^ (m + 1) * Q.derivative.eval t| := abs_add_le _ _
    _ ≤ ((m : ℝ) + 2) / 2 + (1 / 2) * (m : ℝ) ^ 2 := add_le_add hterm1 hterm2
    _ ≤ ((m : ℝ) + 1 + 1) / 2 + (m : ℝ) ^ 2 := by nlinarith [sq_nonneg (m : ℝ)]

/-- Markov-inequality stability bound on the Nesterov spectral filter polynomial: for $\beta > -1$,
$k \ge 1$, and $\lambda \in [0, 1]$,
$|g_k(\lambda)| \le \frac{k + 1}{2} + (k - 1)^2$. -/
theorem abs_eval_nesterovFilterPoly_le {β : ℝ} (hβ : -1 < β) {k : ℕ} (hk : 1 ≤ k) {lam : ℝ}
    (hlam : lam ∈ Set.Icc 0 1) :
    |(nesterovFilterPoly (nesterovAlpha β) k).eval lam| ≤
      ((k : ℝ) + 1) / 2 + ((k : ℝ) - 1) ^ 2 := by
  rcases eq_or_lt_of_le hlam.1 with rfl | hlam_pos
  · rw [eval_zero_nesterovFilterPoly, abs_neg]
    exact abs_eval_derivative_nesterovResidualPoly_le hβ hk ⟨le_rfl, zero_le_one⟩
  · let r := nesterovResidualPoly (nesterovAlpha β) k
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment'
      (f := fun x ↦ r.eval x) (f' := fun x ↦ r.derivative.eval x) (a := 0) (b := 1)
      (C := ((k : ℝ) + 1) / 2 + ((k : ℝ) - 1) ^ 2)
      (fun x _ ↦ (r.hasDerivAt x).hasDerivWithinAt)
      (fun x hx ↦ by
        rw [Real.norm_eq_abs]
        exact abs_eval_derivative_nesterovResidualPoly_le hβ hk (Set.Ico_subset_Icc_self hx))
      lam hlam
    rw [Real.norm_eq_abs, sub_zero, eval_zero_nesterovResidualPoly, abs_sub_comm] at hmvt
    rwa [eval_nesterovFilterPoly_of_ne_zero _ _ hlam_pos.ne', abs_div, abs_of_pos hlam_pos,
      div_le_iff₀ hlam_pos]

/-- Simplified quadratic bound $|g_k(\lambda)| \le k^2$ on $[0, 1]$ for all $k \in \mathbb{N}$ and
$\beta > -1$. -/
theorem abs_eval_nesterovFilterPoly_le_sq {β : ℝ} (hβ : -1 < β) (k : ℕ) {lam : ℝ}
    (hlam : lam ∈ Set.Icc 0 1) :
    |(nesterovFilterPoly (nesterovAlpha β) k).eval lam| ≤ (k : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · refine (abs_eval_nesterovFilterPoly_le hβ hk hlam).trans ?_
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith

private lemma mul_sq_eval_nesterovFilterPoly_le_two_mul_abs {β : ℝ} (hβ : -1 < β) (k : ℕ)
    {lam : ℝ} (hlam : lam ∈ Set.Icc 0 1) :
    lam * ((nesterovFilterPoly (nesterovAlpha β) k).eval lam) ^ 2 ≤
      2 * |(nesterovFilterPoly (nesterovAlpha β) k).eval lam| := by
  have hfac : lam * ((nesterovFilterPoly (nesterovAlpha β) k).eval lam) ^ 2 =
      (1 - (nesterovResidualPoly (nesterovAlpha β) k).eval lam) *
        (nesterovFilterPoly (nesterovAlpha β) k).eval lam := by
    have h := congrArg (eval lam) (one_sub_nesterovResidualPoly_eq_X_mul (nesterovAlpha β) k)
    simp only [eval_sub, eval_one, eval_mul, eval_X] at h
    linear_combination (nesterovFilterPoly (nesterovAlpha β) k).eval lam * h.symm
  have hr := abs_eval_nesterovResidualPoly_le_one hβ k hlam
  have h1r : |1 - (nesterovResidualPoly (nesterovAlpha β) k).eval lam| ≤ 2 :=
    abs_le.mpr ⟨by linarith [(abs_le.mp hr).2], by linarith [(abs_le.mp hr).1]⟩
  calc lam * ((nesterovFilterPoly (nesterovAlpha β) k).eval lam) ^ 2
      ≤ |lam * ((nesterovFilterPoly (nesterovAlpha β) k).eval lam) ^ 2| := le_abs_self _
    _ = |1 - (nesterovResidualPoly (nesterovAlpha β) k).eval lam| *
          |(nesterovFilterPoly (nesterovAlpha β) k).eval lam| := by rw [hfac, abs_mul]
    _ ≤ 2 * |(nesterovFilterPoly (nesterovAlpha β) k).eval lam| :=
        mul_le_mul_of_nonneg_right h1r (abs_nonneg _)

/-- Sharp data-error stability bound $\lambda g_k(\lambda)^2 \le 2 \left((k - 1)^2 +
\frac{k + 1}{2}\right)$ on $[0, 1]$ for all $k \in \mathbb{N}$ and $\beta > -1$. -/
theorem mul_sq_eval_nesterovFilterPoly_le_tight {β : ℝ} (hβ : -1 < β) (k : ℕ) {lam : ℝ}
    (hlam : lam ∈ Set.Icc 0 1) :
    lam * ((nesterovFilterPoly (nesterovAlpha β) k).eval lam) ^ 2 ≤
      2 * (((k : ℝ) - 1) ^ 2 + ((k : ℝ) + 1) / 2) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp; norm_num
  · refine (mul_sq_eval_nesterovFilterPoly_le_two_mul_abs hβ k hlam).trans ?_
    linarith [abs_eval_nesterovFilterPoly_le hβ hk hlam]

/-- Quadratic data-error stability bound $\lambda g_k(\lambda)^2 \le 2 k^2$ on $[0, 1]$ for all
$k \in \mathbb{N}$ and $\beta > -1$. -/
theorem mul_sq_eval_nesterovFilterPoly_le {β : ℝ} (hβ : -1 < β) (k : ℕ) {lam : ℝ}
    (hlam : lam ∈ Set.Icc 0 1) :
    lam * ((nesterovFilterPoly (nesterovAlpha β) k).eval lam) ^ 2 ≤ 2 * (k : ℝ) ^ 2 :=
  (mul_sq_eval_nesterovFilterPoly_le_two_mul_abs hβ k hlam).trans
    (mul_le_mul_of_nonneg_left (abs_eval_nesterovFilterPoly_le_sq hβ k hlam) (by norm_num))

/-- Lower bound $1 - \lambda k^2 \le r_k(\lambda)$ on $[0, 1]$ for all $k \in \mathbb{N}$ and
$\beta > -1$. -/
theorem one_sub_mul_sq_le_eval_nesterovResidualPoly {β : ℝ} (hβ : -1 < β) (k : ℕ) {lam : ℝ}
    (hlam : lam ∈ Set.Icc 0 1) :
    1 - lam * (k : ℝ) ^ 2 ≤ (nesterovResidualPoly (nesterovAlpha β) k).eval lam := by
  have h := congrArg (eval lam) (one_sub_nesterovResidualPoly_eq_X_mul (nesterovAlpha β) k)
  simp only [eval_sub, eval_one, eval_mul, eval_X] at h
  have hg : (nesterovFilterPoly (nesterovAlpha β) k).eval lam ≤ (k : ℝ) ^ 2 :=
    (le_abs_self _).trans (abs_eval_nesterovFilterPoly_le_sq hβ k hlam)
  linarith [mul_le_mul_of_nonneg_left hg hlam.1]

end ScalarEstimates

end Papers.arxiv_2101_08168

end
