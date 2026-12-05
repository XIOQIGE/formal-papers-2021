module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Guccione, Juan José Guccione,
   Christian Valqui, "Cocommutative q-cycle coalgebra structures on the dual of the truncated
   polynomial algebra", arXiv:2107.08340 (v1), https://arxiv.org/abs/2107.08340. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2107_08340.BivariateSeries

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Standard Cycle Coalgebra Generating Series `g`, `G`, and `sccCoeff`

Let `K` be a field of characteristic zero, `v₀ ≥ 1`, and `f(x) = 1 + ∑_{v ≥ v₀} p_v x^v ∈ K⟦x⟧`
with `p_{v₀} = 1` (`IsStandardParamSeries`). Following Section 3 (lines 613–671, 695–703, and
841–849) of Guccione, Guccione, and Valqui (`arXiv:2107.08340v1`), this module establishes
`g(x) = f(f^{v₀} - 1) / f'` (`sccSmallG`), the recursive `y`-coefficients `g_v(x)` (`sccGSeq`),
the bivariate series `G(x, y)` and `G̅(x, y)` (`sccBigG`, `sccOverG`), the structure constants
`sccCoeff f v₀ u v w`, the six properties of `G` and `sccCoeff`, and the boundary cases `i = 0`,
`j = 0`, `k = 0` of `R(i, j, k)`.

## Main declarations

* `Papers.arxiv_2107_08340.IsStandardParamSeries`: bundled standing hypothesis on `(f, v₀)`.
* `Papers.arxiv_2107_08340.sccSmallG`, `Papers.arxiv_2107_08340.sccGSeq`,
  `Papers.arxiv_2107_08340.sccBigG`, `Papers.arxiv_2107_08340.sccOverG`,
  `Papers.arxiv_2107_08340.sccCoeff`: `g(x)`, `g_v(x)`, `G(x, y)`, `G̅(x, y)`, and
  `\mathfrak{p}_{uv}^w`.
* `Papers.arxiv_2107_08340.sccGSeq_eq_zero_of_lt`, `Papers.arxiv_2107_08340.sccGSeq_self`,
  `Papers.arxiv_2107_08340.sccBigG_zero_left`,
  `Papers.arxiv_2107_08340.pderiv_x_sccBigG_zero_left`,
  `Papers.arxiv_2107_08340.sccCoeff_one_one`,
  `Papers.arxiv_2107_08340.sccCoeff_eq_zero_of_lt`: properties of `G` and `sccCoeff`.
* `Papers.arxiv_2107_08340.braidSumR_sccCoeff_zero_left`,
  `Papers.arxiv_2107_08340.braidSumR_sccCoeff_eq_of_zero_mid`,
  `Papers.arxiv_2107_08340.braidSumR_sccCoeff_eq_of_zero_right`: braid equation boundary cases.

## Source correspondence

* `main.tex` (`arXiv:2107.08340v1`, Section 3, lines 613–671,
  695–703, and 841–849):
  * ``: `sccSmallG`, `sccSmallG_mul_derivative`
  * ``, ``: `sccGSeq`, `sccBigG`,
    `pderiv_y_sccBigG`
  * ``, ``: `sccCoeff`
  * ``: `sccGSeq_eq_zero_of_lt`, `sccGSeq_self`, `sccBigG_zero_left`,
    `pderiv_x_sccBigG_zero_left`, `sccCoeff_one_one`, `sccCoeff_eq_zero_of_lt`
  * ``, ``: `sccOverG`,
    `sccSmallG_y_mul_pderiv_y_sccBigG`
  * `` (and line 670): `braidSumR_sccCoeff_zero_left`,
    `braidSumR_sccCoeff_eq_of_zero_mid`, `braidSumR_sccCoeff_eq_of_zero_right`,
    `braidSumR_sccCoeff_eq_of_zero`

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_08340

open PowerSeries

/-! ### 1. Parameter Series Predicate and Generating Series Definitions -/

section GeneratingSeriesDefs

variable {K : Type*} [Field K]

/-- Standing parameter hypothesis on `f(x) = 1 + ∑_{v ≥ v₀} p_v x^v ∈ K⟦X⟧` and `v₀ ≥ 1`:
`1 ≤ v₀`, `f_0 = 1`, `f_v = 0` for `0 < v < v₀`, and `f_{v₀} = 1`. -/
def IsStandardParamSeries (f : PowerSeries K) (v₀ : ℕ) : Prop :=
  1 ≤ v₀ ∧ coeff 0 f = 1 ∧ (∀ v, 0 < v → v < v₀ → coeff v f = 0) ∧ coeff v₀ f = 1

@[simp, grind =] theorem isStandardParamSeries_iff {f : PowerSeries K} {v₀ : ℕ} :
    IsStandardParamSeries f v₀ ↔
      1 ≤ v₀ ∧ coeff 0 f = 1 ∧ (∀ v, 0 < v → v < v₀ → coeff v f = 0) ∧ coeff v₀ f = 1 := by rfl

/-- First projection `1 ≤ v₀` from `IsStandardParamSeries f v₀`. -/
theorem IsStandardParamSeries.one_le {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) : 1 ≤ v₀ := (isStandardParamSeries_iff.mp hf).1
/-- Constant-term condition `f_0 = 1` from `IsStandardParamSeries f v₀`. -/
theorem IsStandardParamSeries.coeff_zero {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) : coeff 0 f = 1 := (isStandardParamSeries_iff.mp hf).2.1
/-- Constant coefficient `f(0) = 1` from `IsStandardParamSeries f v₀`. -/
theorem IsStandardParamSeries.constantCoeff {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) : PowerSeries.constantCoeff f = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, hf.coeff_zero]
/-- Vanishing of intermediate coefficients `f_v = 0` for `0 < v < v₀`. -/
theorem IsStandardParamSeries.coeff_eq_zero_of_lt {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) {v : ℕ} (hv0 : 0 < v) (hv : v < v₀) :
    coeff v f = 0 := (isStandardParamSeries_iff.mp hf).2.2.1 v hv0 hv
/-- Normalization `f_{v₀} = 1` from `IsStandardParamSeries f v₀`. -/
theorem IsStandardParamSeries.coeff_self {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) : coeff v₀ f = 1 := (isStandardParamSeries_iff.mp hf).2.2.2

/-- Non-vacuity witness: `1 + X^{v₀} ∈ K⟦X⟧` satisfies `IsStandardParamSeries` for `v₀ ≥ 1`. -/
theorem isStandardParamSeries_one_add_X_pow {v₀ : ℕ} (hv₀ : 1 ≤ v₀) :
    IsStandardParamSeries (1 + X ^ v₀ : PowerSeries K) v₀ := by
  rw [isStandardParamSeries_iff]
  refine ⟨hv₀, ?_, fun v hv0 hv ↦ ?_, ?_⟩
  · rw [map_add, coeff_one, ite_eq_left rfl, coeff_X_pow, ite_eq_right (by omega), add_zero]
  · rw [map_add, coeff_one, ite_eq_right (by omega), coeff_X_pow, ite_eq_right (by omega), add_zero]
  · rw [map_add, coeff_one, ite_eq_right (by omega), coeff_X_pow, ite_eq_left rfl, zero_add]

/-- Shifted derivative series `u(x) = ∑_{m ≥ 0} (m + v₀) f_{m + v₀} x^m` satisfying
`f'(x) = x^{v₀ - 1} u(x)` whenever `f_v = 0` for `0 < v < v₀`. -/
def sccShiftDeriv (f : PowerSeries K) (v₀ : ℕ) : PowerSeries K :=
  mk fun m ↦ coeff (m + v₀) f * (m + v₀ : K)

theorem sccShiftDeriv_def (f : PowerSeries K) (v₀ : ℕ) :
    sccShiftDeriv f v₀ = mk fun m ↦ coeff (m + v₀) f * (m + v₀ : K) := by rfl
@[simp] theorem coeff_sccShiftDeriv (f : PowerSeries K) (v₀ m : ℕ) :
    coeff m (sccShiftDeriv f v₀) = coeff (m + v₀) f * (m + v₀ : K) := by
  rw [sccShiftDeriv_def, coeff_mk]

/-- Constant coefficient `u(0) = v₀ f_{v₀}` of `sccShiftDeriv f v₀`. -/
theorem constantCoeff_sccShiftDeriv (f : PowerSeries K) (v₀ : ℕ) :
    constantCoeff (sccShiftDeriv f v₀) = coeff v₀ f * (v₀ : K) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_sccShiftDeriv, zero_add, Nat.cast_zero, zero_add]

/-- Factorization `x^{v₀ - 1} u(x) = f'(x)` when `f_v = 0` for `0 < v < v₀`. -/
theorem X_pow_mul_sccShiftDeriv (f : PowerSeries K) {v₀ : ℕ} (hv₀ : 1 ≤ v₀)
    (hgap : ∀ v, 0 < v → v < v₀ → coeff v f = 0) :
    X ^ (v₀ - 1) * sccShiftDeriv f v₀ = derivative f := by
  ext n; rw [coeff_X_pow_mul', coeff_derivative]
  split_ifs with hle
  · have hidx : n - (v₀ - 1) + v₀ = n + 1 := by omega
    have hcast : ((n - (v₀ - 1) : ℕ) : K) + (v₀ : K) = (n : K) + 1 := by
      rw [← Nat.cast_add, hidx, Nat.cast_add, Nat.cast_one]
    rw [coeff_sccShiftDeriv, hidx, hcast]
  · rw [hgap (n + 1) (Nat.succ_pos n) (by omega), zero_mul]

/-- Shifted series `w(x) = ∑_{m ≥ 0} coeff (m + v₀) (f^{v₀} - 1) x^m` satisfying
`f(x)^{v₀} - 1 = x^{v₀} w(x)` whenever `f(0) = 1` and `f_v = 0` for `0 < v < v₀`. -/
def sccShiftPowSubOne (f : PowerSeries K) (v₀ : ℕ) : PowerSeries K :=
  mk fun m ↦ coeff (m + v₀) (f ^ v₀ - 1)

theorem sccShiftPowSubOne_def (f : PowerSeries K) (v₀ : ℕ) :
    sccShiftPowSubOne f v₀ = mk fun m ↦ coeff (m + v₀) (f ^ v₀ - 1) := by rfl
@[simp] theorem coeff_sccShiftPowSubOne (f : PowerSeries K) (v₀ m : ℕ) :
    coeff m (sccShiftPowSubOne f v₀) = coeff (m + v₀) (f ^ v₀ - 1) := by
  rw [sccShiftPowSubOne_def, coeff_mk]

private lemma coeff_sub_one_lt {f : PowerSeries K} {v₀ : ℕ} (hf0 : coeff 0 f = 1)
    (hgap : ∀ v, 0 < v → v < v₀ → coeff v f = 0) {m : ℕ} (hm : m < v₀) :
    coeff m (f - 1) = 0 := by
  rcases m with _ | m
  · rw [map_sub, hf0, coeff_one, ite_eq_left rfl, sub_self]
  · rw [map_sub, hgap (m + 1) (Nat.succ_pos m) hm, coeff_one, ite_eq_right (Nat.succ_ne_zero m),
      sub_zero]

private lemma pow_sub_one_coeff_lt {f : PowerSeries K} {v₀ : ℕ} (hf0 : coeff 0 f = 1)
    (hgap : ∀ v, 0 < v → v < v₀ → coeff v f = 0) (k : ℕ) {m : ℕ} (hm : m < v₀) :
    coeff m (f ^ k - 1) = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : f ^ (k + 1) - 1 = f ^ k * (f - 1) + (f ^ k - 1) := by ring
    rw [hsplit, map_add, ih, add_zero, coeff_mul]
    refine Finset.sum_eq_zero fun ab hab ↦ ?_
    rw [Finset.mem_antidiagonal] at hab; rw [coeff_sub_one_lt hf0 hgap (by omega), mul_zero]

private lemma pow_sub_one_coeff_v0 {f : PowerSeries K} {v₀ : ℕ} (hv₀ : 1 ≤ v₀)
    (hf0 : coeff 0 f = 1) (hgap : ∀ v, 0 < v → v < v₀ → coeff v f = 0)
    (hfv0 : coeff v₀ f = 1) (k : ℕ) : coeff v₀ (f ^ k - 1) = (k : K) := by
  have hcf : constantCoeff f = 1 := by rw [← coeff_zero_eq_constantCoeff_apply, hf0]
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : f ^ (k + 1) - 1 = f ^ k * (f - 1) + (f ^ k - 1) := by ring
    rw [hsplit, map_add, ih, coeff_mul, Finset.sum_eq_single (0, v₀)]
    · rw [coeff_zero_eq_constantCoeff_apply, map_pow, hcf, one_pow, one_mul, map_sub, hfv0,
        coeff_one, ite_eq_right (by omega), sub_zero]
      push_cast; ring
    · intro ab hab hne; rw [Finset.mem_antidiagonal] at hab
      have hlt : ab.2 < v₀ := by
        have : ab.2 ≠ v₀ := fun h2 ↦ hne (by ext <;> omega)
        omega
      rw [coeff_sub_one_lt hf0 hgap hlt, mul_zero]
    · simp

/-- Factorization `x^{v₀} w(x) = f(x)^{v₀} - 1` when `f(0) = 1` and `f_v = 0` for `0 < v < v₀`. -/
theorem X_pow_mul_sccShiftPowSubOne (f : PowerSeries K) {v₀ : ℕ} (hf0 : coeff 0 f = 1)
    (hgap : ∀ v, 0 < v → v < v₀ → coeff v f = 0) :
    X ^ v₀ * sccShiftPowSubOne f v₀ = f ^ v₀ - 1 := by
  ext n; rw [coeff_X_pow_mul']
  split_ifs with hle
  · rw [coeff_sccShiftPowSubOne, Nat.sub_add_cancel hle]
  · exact (pow_sub_one_coeff_lt hf0 hgap v₀ (not_le.mp hle)).symm

/-- Constant coefficient `w(0) = v₀` of `sccShiftPowSubOne f v₀`. -/
theorem constantCoeff_sccShiftPowSubOne {f : PowerSeries K} {v₀ : ℕ} (hv₀ : 1 ≤ v₀)
    (hf0 : coeff 0 f = 1) (hgap : ∀ v, 0 < v → v < v₀ → coeff v f = 0)
    (hfv0 : coeff v₀ f = 1) : constantCoeff (sccShiftPowSubOne f v₀) = (v₀ : K) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_sccShiftPowSubOne, zero_add,
    pow_sub_one_coeff_v0 hv₀ hf0 hgap hfv0 v₀]

/-- The univariate formal power series `g(x) = f(x)(f(x)^{v₀} - 1) / f'(x) ∈ K⟦X⟧`. -/
def sccSmallG (f : PowerSeries K) (v₀ : ℕ) : PowerSeries K :=
  X * f * sccShiftPowSubOne f v₀ * (sccShiftDeriv f v₀)⁻¹
theorem sccSmallG_def (f : PowerSeries K) (v₀ : ℕ) :
    sccSmallG f v₀ = X * f * sccShiftPowSubOne f v₀ * (sccShiftDeriv f v₀)⁻¹ := by rfl
@[simp] theorem constantCoeff_sccSmallG (f : PowerSeries K) (v₀ : ℕ) :
    constantCoeff (sccSmallG f v₀) = 0 := by simp [sccSmallG_def]
/-- Vanishing degree-zero coefficient `g_0 = 0` of `sccSmallG f v₀`. -/
theorem coeff_zero_sccSmallG (f : PowerSeries K) (v₀ : ℕ) : coeff 0 (sccSmallG f v₀) = 0 := by simp

/-- Recursive sequence of `y`-coefficients `g_v(x) ∈ K⟦X⟧` of `G(x, y)` with `g_0(x) = x`. -/
def sccGSeq (f : PowerSeries K) (v₀ : ℕ) : ℕ → PowerSeries K
  | 0 => X
  | v + 1 =>
    ((v + 1 : ℕ) : K)⁻¹ •
      (sccSmallG f v₀ *
          (∑ l : Fin (v + 1),
            (((v - l.1 + 1 : ℕ) : K) * coeff (v - l.1 + 1) f) • derivative (sccGSeq f v₀ l.1)) -
        ∑ l : Fin v, (coeff (v - l.1) f * ((l.1 + 1 : ℕ) : K)) • sccGSeq f v₀ (l.1 + 1))
@[simp] theorem sccGSeq_zero (f : PowerSeries K) (v₀ : ℕ) : sccGSeq f v₀ 0 = X := by rw [sccGSeq]
theorem sccGSeq_succ (f : PowerSeries K) (v₀ v : ℕ) :
    sccGSeq f v₀ (v + 1) =
      ((v + 1 : ℕ) : K)⁻¹ •
        (sccSmallG f v₀ *
            (∑ l : Fin (v + 1),
              (((v - l.1 + 1 : ℕ) : K) * coeff (v - l.1 + 1) f) • derivative (sccGSeq f v₀ l.1)) -
          ∑ l : Fin v, (coeff (v - l.1) f * ((l.1 + 1 : ℕ) : K)) • sccGSeq f v₀ (l.1 + 1)) := by
  rw [sccGSeq]

/-- The bivariate generating series `G(x, y) = ∑_{v ≥ 0} g_v(x) y^v ∈ MvPowerSeries (Fin 2) K`. -/
def sccBigG (f : PowerSeries K) (v₀ : ℕ) : MvPowerSeries (Fin 2) K := bivarMkY (sccGSeq f v₀)
theorem sccBigG_def (f : PowerSeries K) (v₀ : ℕ) : sccBigG f v₀ = bivarMkY (sccGSeq f v₀) := by rfl
@[simp, grind =] theorem bivarYCoeff_sccBigG (f : PowerSeries K) (v₀ v : ℕ) :
    bivarYCoeff v (sccBigG f v₀) = sccGSeq f v₀ v := by simp [sccBigG_def]
@[simp, grind =] theorem bivarCoeff_sccBigG (f : PowerSeries K) (v₀ u v : ℕ) :
    bivarCoeff u v (sccBigG f v₀) = coeff u (sccGSeq f v₀ v) := by simp [sccBigG_def]

/-- The reduced bivariate series `G̅(x, y) = G(x, y) - x`. -/
def sccOverG (f : PowerSeries K) (v₀ : ℕ) : MvPowerSeries (Fin 2) K :=
  sccBigG f v₀ - MvPowerSeries.X 0
theorem sccOverG_def (f : PowerSeries K) (v₀ : ℕ) :
    sccOverG f v₀ = sccBigG f v₀ - MvPowerSeries.X 0 := by rfl
/-- Decomposition `G(x, y) = x + G̅(x, y)`. -/
theorem sccBigG_eq_X_add_sccOverG (f : PowerSeries K) (v₀ : ℕ) :
    sccBigG f v₀ = MvPowerSeries.X 0 + sccOverG f v₀ := by rw [sccOverG_def, add_sub_cancel]
@[simp, grind =] theorem bivarYCoeff_sccOverG (f : PowerSeries K) (v₀ v : ℕ) :
    bivarYCoeff v (sccOverG f v₀) = if v = 0 then 0 else sccGSeq f v₀ v := by
  rw [sccOverG_def, map_sub, bivarYCoeff_sccBigG, ← bivarOfX_X, bivarYCoeff_bivarOfX]
  split_ifs with hv
  · subst hv; simp
  · simp
/-- Monomial `(u, v)`-coefficient of `G̅(x, y)` in terms of `g_v(x)`. -/
theorem bivarCoeff_sccOverG (f : PowerSeries K) (v₀ u v : ℕ) :
    bivarCoeff u v (sccOverG f v₀) = if v = 0 then 0 else coeff u (sccGSeq f v₀ v) := by
  rw [← coeff_bivarYCoeff, bivarYCoeff_sccOverG]; split_ifs <;> simp

/-- Standard cycle coalgebra structure constants `sccCoeff f v₀ u v w` (`\mathfrak{p}_{uv}^w`),
defined by `\mathfrak{p}_{uv}^0 = \delta_{0, u+v}`, `\mathfrak{p}_{uv}^1 = G_{uv}`, and Cauchy
convolution in `(u, v)` for `w > 1`. -/
def sccCoeff (f : PowerSeries K) (v₀ : ℕ) : ℕ → ℕ → ℕ → K
  | u, v, 0 => if u + v = 0 then 1 else 0
  | u, v, 1 => bivarCoeff u v (sccBigG f v₀)
  | u, v, w + 2 =>
    ∑ u12 ∈ Finset.antidiagonal u, ∑ v12 ∈ Finset.antidiagonal v,
      bivarCoeff u12.1 v12.1 (sccBigG f v₀) * sccCoeff f v₀ u12.2 v12.2 (w + 1)
@[simp, grind =] theorem sccCoeff_zero (f : PowerSeries K) (v₀ u v : ℕ) :
    sccCoeff f v₀ u v 0 = if u + v = 0 then 1 else 0 := by rw [sccCoeff]
@[simp, grind =] theorem sccCoeff_one (f : PowerSeries K) (v₀ u v : ℕ) :
    sccCoeff f v₀ u v 1 = bivarCoeff u v (sccBigG f v₀) := by rw [sccCoeff]
theorem sccCoeff_succ_succ (f : PowerSeries K) (v₀ u v w : ℕ) :
    sccCoeff f v₀ u v (w + 2) =
      ∑ u12 ∈ Finset.antidiagonal u, ∑ v12 ∈ Finset.antidiagonal v,
        sccCoeff f v₀ u12.1 v12.1 1 * sccCoeff f v₀ u12.2 v12.2 (w + 1) := by
  conv_lhs => rw [sccCoeff]
  simp only [sccCoeff_one]
/-- One-step Cauchy recurrence for `sccCoeff f v₀ u v (w + 1)` across all `w ≥ 0`. -/
theorem sccCoeff_succ (f : PowerSeries K) (v₀ u v w : ℕ) :
    sccCoeff f v₀ u v (w + 1) =
      ∑ u12 ∈ Finset.antidiagonal u, ∑ v12 ∈ Finset.antidiagonal v,
        sccCoeff f v₀ u12.1 v12.1 1 * sccCoeff f v₀ u12.2 v12.2 w := by
  rcases w with _ | w
  · simp only [sccCoeff_one, sccCoeff_zero]
    rw [Finset.sum_eq_single (u, 0), Finset.sum_eq_single (v, 0)]
    · simp
    · intro v12 hv12 hne; rw [Finset.mem_antidiagonal] at hv12
      have h2 : v12.2 ≠ 0 := fun h0 ↦ hne (by ext <;> omega)
      rw [ite_eq_right (by omega), mul_zero]
    · simp
    · intro u12 hu12 hne; rw [Finset.mem_antidiagonal] at hu12
      have h2 : u12.2 ≠ 0 := fun h0 ↦ hne (by ext <;> omega)
      refine Finset.sum_eq_zero fun v12 _ ↦ ?_; rw [ite_eq_right (by omega), mul_zero]
    · simp
  · exact sccCoeff_succ_succ f v₀ u v w

/-- Identification of `\mathfrak{p}_{uv}^w` with the `(u, v)`-coefficient of `G(x, y)^w`. -/
theorem sccCoeff_eq_bivarCoeff_pow (f : PowerSeries K) (v₀ u v w : ℕ) :
    sccCoeff f v₀ u v w = bivarCoeff u v (sccBigG f v₀ ^ w) := by
  induction w generalizing u v with
  | zero =>
    have h1 : (1 : MvPowerSeries (Fin 2) K) = bivarOfX (C 1) := by simp
    rw [sccCoeff_zero, pow_zero, h1, bivarCoeff_bivarOfX, coeff_C]
    by_cases huv : u + v = 0
    · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp huv; simp
    · rw [ite_eq_right huv]
      by_cases hv : v = 0
      · subst hv; rw [ite_eq_left rfl, ite_eq_right (by omega)]
      · rw [ite_eq_right hv]
  | succ w ih =>
    rw [sccCoeff_succ, pow_succ', ← coeff_bivarYCoeff, bivarYCoeff_mul, map_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v12 _ ↦ ?_
    rw [coeff_mul]; refine Finset.sum_congr rfl fun u12 _ ↦ ?_
    rw [coeff_bivarYCoeff, coeff_bivarYCoeff, ← ih, sccCoeff_one]

@[simp] theorem sccCoeff_zero_mid (f : PowerSeries K) (v₀ u w : ℕ) :
    sccCoeff f v₀ u 0 w = if u = w then 1 else 0 := by
  rw [sccCoeff_eq_bivarCoeff_pow, ← coeff_bivarYCoeff]
  have hy0 : bivarYCoeff 0 (sccBigG f v₀ ^ w) = X ^ w := by
    induction w with
    | zero =>
      have h1 : (1 : MvPowerSeries (Fin 2) K) = bivarOfX 1 := by simp
      rw [pow_zero, pow_zero, h1, bivarYCoeff_bivarOfX, ite_eq_left rfl]
    | succ w ih =>
      rw [pow_succ, bivarYCoeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, ih,
        bivarYCoeff_sccBigG, sccGSeq_zero, pow_succ]
  rw [hy0, coeff_X_pow]
@[simp] theorem bivarCoeff_sccOverG_zero (f : PowerSeries K) (v₀ u : ℕ) :
    bivarCoeff u 0 (sccOverG f v₀) = 0 := by rw [bivarCoeff_sccOverG, ite_eq_left rfl]

/-- Evaluation `R(i, 0, k) = \mathfrak{p}_{ik}^1` for `sccCoeff f v₀`. -/
theorem braidSumR_sccCoeff_zero_mid (f : PowerSeries K) (v₀ i k : ℕ) :
    braidSumR (sccCoeff f v₀) i 0 k = sccCoeff f v₀ i k 1 := by
  rw [braidSumR_def, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
  simp only [sccCoeff_zero_mid]; rw [Finset.sum_eq_single i, Finset.sum_eq_single k]
  · simp
  · intro l _ hlk; rw [ite_eq_right (Ne.symm hlk), mul_zero, zero_mul]
  · intro hk; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hk
  · intro h _ hhi
    refine Finset.sum_eq_zero fun l _ ↦ ?_; rw [ite_eq_right (Ne.symm hhi), zero_mul, zero_mul]
  · intro hi; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self i)) hi

end GeneratingSeriesDefs

/-! ### 2. Characteristic-Zero Differential Equations, Properties of `G`, and Braid Base Cases -/

section GeneratingSeriesCharZero

variable {K : Type*} [Field K] [CharZero K]

private lemma sum_antidiagonal_snd {M : Type*} [AddCommMonoid M] (v : ℕ) (g : ℕ × ℕ → M) :
    ∑ ab ∈ Finset.antidiagonal v, g ab = ∑ k ∈ Finset.range (v + 1), g (v - k, k) := by
  refine Finset.sum_bij (fun ab _ ↦ ab.2) (fun ab hab ↦ ?_) (fun ab₁ hab₁ ab₂ hab₂ h ↦ ?_)
    (fun k hk ↦ ⟨(v - k, k), ?_, rfl⟩) (fun ab hab ↦ ?_)
  · rw [Finset.mem_antidiagonal] at hab; rw [Finset.mem_range]; omega
  · rw [Finset.mem_antidiagonal] at hab₁ hab₂; ext <;> omega
  · rw [Finset.mem_range] at hk; rw [Finset.mem_antidiagonal]; omega
  · rw [Finset.mem_antidiagonal] at hab; congr 1; ext <;> [omega; rfl]

/-- Defining differential relation `g(x) f'(x) = f(x)(f(x)^{v₀} - 1)`. -/
theorem sccSmallG_mul_derivative {f : PowerSeries K} {v₀ : ℕ} (hv₀ : 1 ≤ v₀)
    (hf0 : coeff 0 f = 1) (hgap : ∀ v, 0 < v → v < v₀ → coeff v f = 0)
    (hfv0 : coeff v₀ f = 1) : sccSmallG f v₀ * derivative f = f * (f ^ v₀ - 1) := by
  have hc : constantCoeff (sccShiftDeriv f v₀) ≠ 0 := by
    rw [constantCoeff_sccShiftDeriv, hfv0, one_mul]; exact Nat.cast_ne_zero.mpr (by omega)
  have hpow : (X : PowerSeries K) * X ^ (v₀ - 1) = X ^ v₀ := by
    rw [← pow_succ', Nat.sub_add_cancel hv₀]
  calc
    sccSmallG f v₀ * derivative f
        = X * f * sccShiftPowSubOne f v₀ * (sccShiftDeriv f v₀)⁻¹ *
            (X ^ (v₀ - 1) * sccShiftDeriv f v₀) := by
          rw [sccSmallG_def, X_pow_mul_sccShiftDeriv f hv₀ hgap]
    _ = f * ((X * X ^ (v₀ - 1)) * sccShiftPowSubOne f v₀) *
          ((sccShiftDeriv f v₀)⁻¹ * sccShiftDeriv f v₀) := by ring
    _ = f * (f ^ v₀ - 1) := by
          rw [hpow, X_pow_mul_sccShiftPowSubOne f hf0 hgap, PowerSeries.inv_mul_cancel _ hc,
            mul_one]

/-- Linear coefficient `g_1 = 1` (`g ∈ x + x^2 K⟦x⟧`). -/
theorem coeff_one_sccSmallG {f : PowerSeries K} {v₀ : ℕ} (hv₀ : 1 ≤ v₀)
    (hf0 : coeff 0 f = 1) (hgap : ∀ v, 0 < v → v < v₀ → coeff v f = 0)
    (hfv0 : coeff v₀ f = 1) : coeff 1 (sccSmallG f v₀) = 1 := by
  have hv0_ne : (v₀ : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcu : constantCoeff (sccShiftDeriv f v₀) = (v₀ : K) := by
    rw [constantCoeff_sccShiftDeriv, hfv0, one_mul]
  have hcinv : constantCoeff (sccShiftDeriv f v₀)⁻¹ = (v₀ : K)⁻¹ := by
    have hmul := congrArg (constantCoeff (R := K))
      (PowerSeries.mul_inv_cancel (sccShiftDeriv f v₀) (hcu ▸ hv0_ne))
    rw [map_mul, map_one, hcu] at hmul; exact eq_inv_of_mul_eq_one_right hmul
  have hcf0 : constantCoeff f = 1 := by rw [← coeff_zero_eq_constantCoeff_apply, hf0]
  rw [sccSmallG_def, mul_assoc X, mul_assoc X, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply,
    map_mul, map_mul, hcf0, one_mul, constantCoeff_sccShiftPowSubOne hv₀ hf0 hgap hfv0, hcinv,
    mul_inv_cancel₀ hv0_ne]

/-- Constant coefficient `g'(0) = 1` of `derivative (sccSmallG f v₀)`. -/
theorem constantCoeff_derivative_sccSmallG {f : PowerSeries K} {v₀ : ℕ} (hv₀ : 1 ≤ v₀)
    (hf0 : coeff 0 f = 1) (hgap : ∀ v, 0 < v → v < v₀ → coeff v f = 0)
    (hfv0 : coeff v₀ f = 1) : constantCoeff (derivative (sccSmallG f v₀)) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_derivative, zero_add, Nat.cast_zero, zero_add,
    mul_one, coeff_one_sccSmallG hv₀ hf0 hgap hfv0]

/-- Unscaled degree-`v` recurrence for `sccGSeq`. -/
theorem nsmul_sccGSeq_succ (f : PowerSeries K) (v₀ v : ℕ) :
    ((v + 1 : ℕ) : K) • sccGSeq f v₀ (v + 1) =
      sccSmallG f v₀ *
          (∑ l ∈ Finset.Iic v,
            (((v - l + 1 : ℕ) : K) * coeff (v - l + 1) f) • derivative (sccGSeq f v₀ l)) -
        ∑ l ∈ Finset.Icc 1 v, (coeff (v - l + 1) f * (l : K)) • sccGSeq f v₀ l := by
  have hv : ((v + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero v)
  rw [sccGSeq_succ, smul_inv_smul₀ hv]; congr 1
  · congr 1
    refine Finset.sum_bij (fun l _ ↦ l.1) (fun l _ ↦ Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp l.2))
      (fun a _ b _ h ↦ Fin.ext h)
      (fun l hl ↦ ⟨⟨l, Nat.lt_succ_of_le (Finset.mem_Iic.mp hl)⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  · refine Finset.sum_bij (fun l _ ↦ l.1 + 1)
      (fun l _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun a _ b _ h ↦ Fin.ext (by omega))
      (fun l hl ↦ ⟨⟨l - 1, by rw [Finset.mem_Icc] at hl; omega⟩, Finset.mem_univ _, by
        rw [Finset.mem_Icc] at hl; dsimp; omega⟩)
      (fun l _ ↦ by rw [show v - (l.1 + 1) + 1 = v - l.1 by omega])

/-- Truncated-upper-limit degree recurrence when `f_m = 0` for `0 < m < v₀` and `1 ≤ v₀`. -/
theorem sccGSeq_succ_eq_sum_sub {f : PowerSeries K} {v₀ : ℕ} (hv₀ : 1 ≤ v₀)
    (hgap : ∀ m, 0 < m → m < v₀ → coeff m f = 0) (v : ℕ) :
    ((v + 1 : ℕ) : K) • sccGSeq f v₀ (v + 1) =
      sccSmallG f v₀ *
          (∑ l ∈ Finset.range (if v + 1 < v₀ then 0 else v + 1 - v₀ + 1),
            (((v - l + 1 : ℕ) : K) * coeff (v - l + 1) f) • derivative (sccGSeq f v₀ l)) -
        ∑ l ∈ Finset.Icc 1 (v + 1 - v₀), (coeff (v - l + 1) f * (l : K)) • sccGSeq f v₀ l := by
  rw [nsmul_sccGSeq_succ]; congr 1
  · congr 1
    have hsub : Finset.range (if v + 1 < v₀ then 0 else v + 1 - v₀ + 1) ⊆ Finset.Iic v := by
      intro l hl; split_ifs at hl with hlt
      · simp at hl
      · rw [Finset.mem_range] at hl; rw [Finset.mem_Iic]; omega
    refine (Finset.sum_subset hsub fun l hl hnot ↦ ?_).symm
    rw [Finset.mem_Iic] at hl
    have hlt : v - l + 1 < v₀ := by
      split_ifs at hnot
      · omega
      · rw [Finset.mem_range] at hnot; omega
    rw [hgap (v - l + 1) (by omega) hlt, mul_zero, zero_smul]
  · have hsub : Finset.Icc 1 (v + 1 - v₀) ⊆ Finset.Icc 1 v := fun l hl ↦ by
      rw [Finset.mem_Icc] at hl ⊢; omega
    refine (Finset.sum_subset hsub fun l hl hnot ↦ ?_).symm
    rw [Finset.mem_Icc] at hl hnot; rw [hgap (v - l + 1) (by omega) (by omega), zero_mul, zero_smul]

/-- Defining bivariate PDE `G_y(x, y) = g(x) f'(y) G_x(x, y) - (f(y) - 1) G_y(x, y)`. -/
theorem pderiv_y_sccBigG {f : PowerSeries K} (hf0 : coeff 0 f = 1) (v₀ : ℕ) :
    MvPowerSeries.pderiv 1 (sccBigG f v₀) =
      bivarOfX (sccSmallG f v₀) * bivarOfY (derivative f) * MvPowerSeries.pderiv 0 (sccBigG f v₀) -
        bivarOfY (f - 1) * MvPowerSeries.pderiv 1 (sccBigG f v₀) := by
  refine bivar_ext_yCoeff fun v ↦ ?_
  have hv_cast : (v + 1 : K) = ((v + 1 : ℕ) : K) := by push_cast; rfl
  rw [map_sub, bivarYCoeff_pderiv_one, bivarYCoeff_sccBigG, hv_cast, nsmul_sccGSeq_succ,
    mul_assoc, bivarYCoeff_bivarOfX_mul]
  congr 1
  · congr 1
    rw [bivarYCoeff_mul, sum_antidiagonal_snd, Nat.range_succ_eq_Iic]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [bivarYCoeff_bivarOfY, coeff_derivative, bivarYCoeff_pderiv_zero,
      bivarYCoeff_sccBigG, ← smul_eq_C_mul]
    have hcast : ((v - l : ℕ) : K) + 1 = ((v - l + 1 : ℕ) : K) := by push_cast; rfl
    rw [hcast, mul_comm]
  · have hc0 : coeff 0 (f - 1) = 0 := by
      rw [map_sub, hf0, coeff_one, ite_eq_left rfl, sub_self]
    rw [bivarYCoeff_mul, sum_antidiagonal_snd, Finset.sum_range_succ, Nat.sub_self,
      bivarYCoeff_bivarOfY, hc0, map_zero, zero_mul, add_zero]
    symm
    refine Finset.sum_bij (fun k _ ↦ k + 1) (fun k hk ↦ ?_) (fun k₁ _ k₂ _ h ↦ by omega)
      (fun l hl ↦ ⟨l - 1, ?_, by rw [Finset.mem_Icc] at hl; omega⟩) (fun k hk ↦ ?_)
    · rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
    · rw [Finset.mem_Icc] at hl; rw [Finset.mem_range]; omega
    · rw [Finset.mem_range] at hk
      rw [bivarYCoeff_bivarOfY, bivarYCoeff_pderiv_one, bivarYCoeff_sccBigG,
        show v - (k + 1) + 1 = v - k by omega, map_sub, coeff_one, ite_eq_right (by omega),
        sub_zero, ← smul_eq_C_mul, smul_smul]
      have hcast : (k : K) + 1 = ((k + 1 : ℕ) : K) := by push_cast; rfl
      rw [hcast]

/-- Equivalent factored form `f(y) G_y(x, y) = g(x) f'(y) G_x(x, y)` of the defining PDE. -/
theorem f_y_mul_pderiv_y_sccBigG {f : PowerSeries K} (hf0 : coeff 0 f = 1) (v₀ : ℕ) :
    bivarOfY f * MvPowerSeries.pderiv 1 (sccBigG f v₀) =
      bivarOfX (sccSmallG f v₀) * bivarOfY (derivative f) *
        MvPowerSeries.pderiv 0 (sccBigG f v₀) := by
  have hpde := pderiv_y_sccBigG hf0 v₀
  have hf_split : bivarOfY f = 1 + bivarOfY (f - 1) := by rw [map_sub, map_one, add_sub_cancel]
  rw [hf_split]; linear_combination hpde

/-- Uniqueness of `G(x, y)` as a solution to `R_0(x) = x` and
`f(y) R_y(x, y) = g(x) f'(y) R_x(x, y)` in `(K⟦x⟧)⟦y⟧`. -/
theorem eq_sccBigG_of_pderiv_eq {f : PowerSeries K} (hf0 : coeff 0 f = 1)
    {v₀ : ℕ} {R : MvPowerSeries (Fin 2) K} (hR0 : bivarYCoeff 0 R = X)
    (hpde : bivarOfY f * MvPowerSeries.pderiv 1 R =
      bivarOfX (sccSmallG f v₀) * bivarOfY (derivative f) * MvPowerSeries.pderiv 0 R) :
    R = sccBigG f v₀ := by
  set D : MvPowerSeries (Fin 2) K := R - sccBigG f v₀
  suffices hD : ∀ v : ℕ, bivarYCoeff v D = 0 by
    exact sub_eq_zero.mp (bivar_ext_yCoeff fun v ↦ by rw [hD v, map_zero])
  have hD_pde : bivarOfY f * MvPowerSeries.pderiv 1 D =
      bivarOfX (sccSmallG f v₀) * bivarOfY (derivative f) * MvPowerSeries.pderiv 0 D := by
    simp only [D, map_sub, mul_sub]; rw [hpde, f_y_mul_pderiv_y_sccBigG hf0 v₀]
  intro v; induction v using Nat.strongRecOn with
  | ind v ih =>
    rcases v with _ | v
    · simp [D, hR0]
    · have hc := congrArg (bivarYCoeff v) hD_pde
      rw [bivarYCoeff_mul, mul_assoc, bivarYCoeff_bivarOfX_mul, bivarYCoeff_mul] at hc
      have hrhs : ∑ ab ∈ Finset.antidiagonal v,
            bivarYCoeff ab.1 (bivarOfY (derivative f)) *
              bivarYCoeff ab.2 (MvPowerSeries.pderiv 0 D) = 0 := by
        refine Finset.sum_eq_zero fun ab hab ↦ ?_
        rw [Finset.mem_antidiagonal] at hab
        rw [bivarYCoeff_pderiv_zero, ih ab.2 (by omega), map_zero, mul_zero]
      rw [hrhs, mul_zero, Finset.sum_eq_single (0, v)] at hc
      · rw [bivarYCoeff_bivarOfY, hf0, map_one, one_mul, bivarYCoeff_pderiv_one] at hc
        have hv1 : (v + 1 : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero v
        exact (smul_eq_zero.mp hc).resolve_left hv1
      · intro ab hab hne; rw [Finset.mem_antidiagonal] at hab
        have hlt : ab.2 + 1 < v + 1 := by
          have : ab.2 ≠ v := fun h2 ↦ hne (by ext <;> omega)
          omega
        rw [bivarYCoeff_pderiv_one, ih (ab.2 + 1) hlt, smul_zero, mul_zero]
      · simp

/-- Identity `g(y) G_y(x, y) = (f(y)^{v₀} - 1) g(x) G_x(x, y)`. -/
theorem sccSmallG_y_mul_pderiv_y_sccBigG {f : PowerSeries K} {v₀ : ℕ} (hv₀ : 1 ≤ v₀)
    (hf0 : coeff 0 f = 1) (hgap : ∀ v, 0 < v → v < v₀ → coeff v f = 0) (hfv0 : coeff v₀ f = 1) :
    bivarOfY (sccSmallG f v₀) * MvPowerSeries.pderiv 1 (sccBigG f v₀) =
      bivarOfY (f ^ v₀ - 1) * bivarOfX (sccSmallG f v₀) *
        MvPowerSeries.pderiv 0 (sccBigG f v₀) := by
  have hrel := congrArg (bivarOfY (K := K)) (sccSmallG_mul_derivative hv₀ hf0 hgap hfv0)
  simp only [map_mul] at hrel
  have hpde := f_y_mul_pderiv_y_sccBigG hf0 v₀
  have hfy_ne : bivarOfY f ≠ 0 := fun h0 ↦ by
    have hc := congrArg (bivarCoeff 0 0) h0; simp [hf0] at hc
  apply mul_left_cancel₀ hfy_ne
  calc
    bivarOfY f * (bivarOfY (sccSmallG f v₀) * MvPowerSeries.pderiv 1 (sccBigG f v₀))
        = bivarOfY (sccSmallG f v₀) * (bivarOfY f * MvPowerSeries.pderiv 1 (sccBigG f v₀)) := by
          ring
    _ = bivarOfY (sccSmallG f v₀) *
          (bivarOfX (sccSmallG f v₀) * bivarOfY (derivative f) *
            MvPowerSeries.pderiv 0 (sccBigG f v₀)) := by rw [hpde]
    _ = (bivarOfY (sccSmallG f v₀) * bivarOfY (derivative f)) *
          bivarOfX (sccSmallG f v₀) * MvPowerSeries.pderiv 0 (sccBigG f v₀) := by ring
    _ = bivarOfY f *
          (bivarOfY (f ^ v₀ - 1) * bivarOfX (sccSmallG f v₀) *
            MvPowerSeries.pderiv 0 (sccBigG f v₀)) := by rw [hrel]; ring

/-- Vanishing `g_v = 0` for `0 < v < v₀` when `f_m = 0` for `0 < m < v₀`. -/
theorem sccGSeq_eq_zero_of_lt {f : PowerSeries K} {v₀ : ℕ}
    (hgap : ∀ m, 0 < m → m < v₀ → coeff m f = 0) {v : ℕ} (hv0 : 0 < v) (hv : v < v₀) :
    sccGSeq f v₀ v = 0 := by
  rcases v with _ | v
  · omega
  · have hv0_pos : 1 ≤ v₀ := by omega
    have hv_ne : ((v + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero v)
    have h := sccGSeq_succ_eq_sum_sub hv0_pos hgap v
    rw [ite_eq_left hv, show v + 1 - v₀ = 0 by omega, Finset.range_zero, Finset.sum_empty,
      mul_zero, Finset.Icc_eq_empty (by omega), Finset.sum_empty, sub_zero] at h
    exact (smul_eq_zero.mp h).resolve_left hv_ne

/-- Identification `g_{v₀} = g` when `1 ≤ v₀`, `f_m = 0` for `0 < m < v₀`, and `f_{v₀} = 1`. -/
theorem sccGSeq_self {f : PowerSeries K} {v₀ : ℕ} (hv₀ : 1 ≤ v₀)
    (hgap : ∀ m, 0 < m → m < v₀ → coeff m f = 0) (hfv0 : coeff v₀ f = 1) :
    sccGSeq f v₀ v₀ = sccSmallG f v₀ := by
  obtain ⟨m, rfl⟩ : ∃ m, v₀ = m + 1 := ⟨v₀ - 1, by omega⟩
  have hm_ne : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have h := sccGSeq_succ_eq_sum_sub hv₀ hgap m
  rw [ite_eq_right (lt_irrefl _), Nat.sub_self, zero_add, Finset.range_one, Finset.sum_singleton,
    Nat.sub_zero, hfv0, mul_one, sccGSeq_zero, derivative_X, Finset.Icc_eq_empty (by omega),
    Finset.sum_empty, sub_zero, Algebra.mul_smul_comm, mul_one] at h
  exact smul_right_injective (M := PowerSeries K) hm_ne h

@[simp] theorem constantCoeff_sccGSeq (f : PowerSeries K) (v₀ v : ℕ) :
    constantCoeff (sccGSeq f v₀ v) = 0 := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    rcases v with _ | v
    · simp
    · have hv_ne : ((v + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero v)
      have h := congrArg (constantCoeff (R := K)) (nsmul_sccGSeq_succ f v₀ v)
      rw [constantCoeff_smul, map_sub, map_mul, constantCoeff_sccSmallG, zero_mul,
        zero_sub, map_sum] at h
      have hsum : ∑ x ∈ Finset.Icc 1 v,
          constantCoeff ((coeff (v - x + 1) f * (x : K)) • sccGSeq f v₀ x) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        rw [Finset.mem_Icc] at hx; rw [constantCoeff_smul, ih x (by omega), smul_zero]
      rw [hsum, neg_zero] at h; exact (mul_eq_zero.mp h).resolve_left hv_ne

/-- Vanishing `(0, v)`-coefficient `G_{0v} = 0` of `G(x, y)` for all `v`. -/
theorem bivarCoeff_zero_sccBigG (f : PowerSeries K) (v₀ v : ℕ) :
    bivarCoeff 0 v (sccBigG f v₀) = 0 := by simp

@[simp] theorem constantCoeff_sccBigG (f : PowerSeries K) (v₀ : ℕ) :
    MvPowerSeries.constantCoeff (sccBigG f v₀) = 0 := by
  rw [constantCoeff_bivar, bivarCoeff_zero_sccBigG]
@[simp] theorem bivarCoeff_zero_sccOverG (f : PowerSeries K) (v₀ v : ℕ) :
    bivarCoeff 0 v (sccOverG f v₀) = 0 := by rw [bivarCoeff_sccOverG]; split_ifs <;> simp
@[simp] theorem constantCoeff_sccOverG (f : PowerSeries K) (v₀ : ℕ) :
    MvPowerSeries.constantCoeff (sccOverG f v₀) = 0 := by
  rw [constantCoeff_bivar, bivarCoeff_zero_sccOverG]

/-- Specialization `G(0, y) = 0`. -/
theorem sccBigG_zero_left (f : PowerSeries K) (v₀ : ℕ) :
    bivarEvalZeroLeft (sccBigG f v₀) = 0 := by
  ext v; rw [coeff_bivarEvalZeroLeft, bivarCoeff_zero_sccBigG, map_zero]

/-- Specialization `G_x(0, y) = f(y)` of the `x`-partial derivative of `G` at `x = 0`. -/
theorem pderiv_x_sccBigG_zero_left {f : PowerSeries K} {v₀ : ℕ} (hv₀ : 1 ≤ v₀)
    (hf0 : coeff 0 f = 1) (hgap : ∀ v, 0 < v → v < v₀ → coeff v f = 0) (hfv0 : coeff v₀ f = 1) :
    bivarEvalZeroLeft (MvPowerSeries.pderiv 0 (sccBigG f v₀)) = f := by
  set fHat : PowerSeries K := bivarEvalZeroLeft (MvPowerSeries.pderiv 0 (sccBigG f v₀))
  have hfHat0 : constantCoeff fHat = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_bivarEvalZeroLeft, bivarCoeff_pderiv_zero,
      zero_add, Nat.cast_zero, zero_add, mul_one, bivarCoeff_sccBigG, sccGSeq_zero, coeff_one_X]
  have hpde_eval := congrArg bivarEvalZeroLeft
    (congrArg (MvPowerSeries.pderiv 0) (f_y_mul_pderiv_y_sccBigG hf0 v₀))
  have hcomm_pderiv : MvPowerSeries.pderiv 0 (MvPowerSeries.pderiv 1 (sccBigG f v₀)) =
      MvPowerSeries.pderiv 1 (MvPowerSeries.pderiv 0 (sccBigG f v₀)) :=
    bivar_ext fun u v ↦ by
      rw [bivarCoeff_pderiv_zero, bivarCoeff_pderiv_one, bivarCoeff_pderiv_one,
        bivarCoeff_pderiv_zero]; ring
  have hlhs : bivarEvalZeroLeft (MvPowerSeries.pderiv 0
      (bivarOfY f * MvPowerSeries.pderiv 1 (sccBigG f v₀))) = f * derivative fHat := by
    rw [Derivation.leibniz, pderiv_zero_bivarOfY, smul_zero, add_zero, smul_eq_mul,
      hcomm_pderiv, map_mul, bivarEvalZeroLeft_bivarOfY, ← derivative_bivarEvalZeroLeft]
  have hrhs : bivarEvalZeroLeft (MvPowerSeries.pderiv 0
      (bivarOfX (sccSmallG f v₀) * bivarOfY (derivative f) *
        MvPowerSeries.pderiv 0 (sccBigG f v₀))) = derivative f * fHat := by
    rw [Derivation.leibniz, Derivation.leibniz]
    simp only [smul_eq_mul, pderiv_zero_bivarOfX, pderiv_zero_bivarOfY, mul_zero,
      map_add, map_mul, bivarEvalZeroLeft_bivarOfX, bivarEvalZeroLeft_bivarOfY,
      constantCoeff_sccSmallG, constantCoeff_derivative_sccSmallG hv₀ hf0 hgap hfv0,
      map_zero, map_one, zero_mul, zero_add]
    change fHat * (derivative f * 1) = derivative f * fHat; ring
  rw [hlhs, hrhs] at hpde_eval
  have hfc : constantCoeff f ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hf0]; exact one_ne_zero
  have hquot_deriv : derivative (fHat * f⁻¹) = 0 := by
    rw [Derivation.leibniz, derivative_inv', smul_eq_mul, smul_eq_mul]
    have hfinv : f * f⁻¹ = 1 := PowerSeries.mul_inv_cancel f hfc
    linear_combination f⁻¹ ^ 2 * hpde_eval - (f⁻¹ * derivative fHat) * hfinv
  have hquot_const : constantCoeff (fHat * f⁻¹) = 1 := by
    have hmul := congrArg (constantCoeff (R := K)) (PowerSeries.mul_inv_cancel f hfc)
    rw [map_mul, map_one, ← coeff_zero_eq_constantCoeff_apply, hf0, one_mul] at hmul
    rw [map_mul, hfHat0, hmul, one_mul]
  have hquot_eq : fHat * f⁻¹ = 1 :=
    derivative.ext (by rw [hquot_deriv, derivative_one]) (by rw [hquot_const, map_one])
  calc
    fHat = fHat * (f⁻¹ * f) := by rw [PowerSeries.inv_mul_cancel f hfc, mul_one]
    _ = (fHat * f⁻¹) * f := by ring
    _ = f := by rw [hquot_eq, one_mul]

/-- Recovery of the parameter coefficients `\mathfrak{p}_{1v}^1 = f_v` for all `v ≥ 0`. -/
theorem sccCoeff_one_one {f : PowerSeries K} {v₀ : ℕ} (hv₀ : 1 ≤ v₀)
    (hf0 : coeff 0 f = 1) (hgap : ∀ v, 0 < v → v < v₀ → coeff v f = 0)
    (hfv0 : coeff v₀ f = 1) (v : ℕ) : sccCoeff f v₀ 1 v 1 = coeff v f := by
  have h := congrArg (coeff v) (pderiv_x_sccBigG_zero_left hv₀ hf0 hgap hfv0)
  rw [coeff_bivarEvalZeroLeft, bivarCoeff_pderiv_zero, zero_add, Nat.cast_zero, zero_add,
    mul_one, ← sccCoeff_one] at h; exact h

/-- Upper-triangular vanishing `\mathfrak{p}_{uv}^w = 0` whenever `u < w`. -/
theorem sccCoeff_eq_zero_of_lt (f : PowerSeries K) (v₀ : ℕ) {u v w : ℕ} (huw : u < w) :
    sccCoeff f v₀ u v w = 0 := by
  induction w generalizing u v with
  | zero => omega
  | succ w ih =>
    rw [sccCoeff_succ]
    refine Finset.sum_eq_zero fun u12 hu12 ↦ Finset.sum_eq_zero fun v12 _ ↦ ?_
    rw [Finset.mem_antidiagonal] at hu12
    rcases Nat.eq_zero_or_pos u12.1 with hu1 | hu1
    · rw [hu1, sccCoeff_one, bivarCoeff_zero_sccBigG, zero_mul]
    · rw [ih (u := u12.2) (v := v12.2) (by omega), mul_zero]

/-! ### 3. Bundled `IsStandardParamSeries` API and Braid-Sum Boundary Cases -/

/-- Bundled form of `sccSmallG_mul_derivative` under `IsStandardParamSeries f v₀`. -/
theorem IsStandardParamSeries.sccSmallG_mul_derivative {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) : sccSmallG f v₀ * derivative f = f * (f ^ v₀ - 1) :=
  Papers.arxiv_2107_08340.sccSmallG_mul_derivative hf.one_le hf.coeff_zero
    (fun _ ↦ hf.coeff_eq_zero_of_lt) hf.coeff_self
/-- Bundled form of `coeff_one_sccSmallG` under `IsStandardParamSeries f v₀`. -/
theorem IsStandardParamSeries.coeff_one_sccSmallG {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) : coeff 1 (sccSmallG f v₀) = 1 :=
  Papers.arxiv_2107_08340.coeff_one_sccSmallG hf.one_le hf.coeff_zero
    (fun _ ↦ hf.coeff_eq_zero_of_lt) hf.coeff_self
/-- Bundled form of `sccSmallG_y_mul_pderiv_y_sccBigG` under `IsStandardParamSeries f v₀`. -/
theorem IsStandardParamSeries.sccSmallG_y_mul_pderiv_y_sccBigG {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) :
    bivarOfY (sccSmallG f v₀) * MvPowerSeries.pderiv 1 (sccBigG f v₀) =
      bivarOfY (f ^ v₀ - 1) * bivarOfX (sccSmallG f v₀) * MvPowerSeries.pderiv 0 (sccBigG f v₀) :=
  Papers.arxiv_2107_08340.sccSmallG_y_mul_pderiv_y_sccBigG hf.one_le hf.coeff_zero
    (fun _ ↦ hf.coeff_eq_zero_of_lt) hf.coeff_self
/-- Bundled form of `sccGSeq_eq_zero_of_lt` under `IsStandardParamSeries f v₀`. -/
theorem IsStandardParamSeries.sccGSeq_eq_zero_of_lt {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) {v : ℕ} (hv0 : 0 < v) (hv : v < v₀) :
    sccGSeq f v₀ v = 0 :=
  Papers.arxiv_2107_08340.sccGSeq_eq_zero_of_lt (fun _ ↦ hf.coeff_eq_zero_of_lt) hv0 hv
/-- Bundled form of `sccGSeq_self` under `IsStandardParamSeries f v₀`. -/
theorem IsStandardParamSeries.sccGSeq_self {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) : sccGSeq f v₀ v₀ = sccSmallG f v₀ :=
  Papers.arxiv_2107_08340.sccGSeq_self hf.one_le (fun _ ↦ hf.coeff_eq_zero_of_lt) hf.coeff_self
/-- Bundled form of `pderiv_x_sccBigG_zero_left` under `IsStandardParamSeries f v₀`. -/
theorem IsStandardParamSeries.pderiv_x_sccBigG_zero_left {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) :
    bivarEvalZeroLeft (MvPowerSeries.pderiv 0 (sccBigG f v₀)) = f :=
  Papers.arxiv_2107_08340.pderiv_x_sccBigG_zero_left hf.one_le hf.coeff_zero
    (fun _ ↦ hf.coeff_eq_zero_of_lt) hf.coeff_self
/-- Bundled form of `sccCoeff_one_one` under `IsStandardParamSeries f v₀`. -/
theorem IsStandardParamSeries.sccCoeff_one_one {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) (v : ℕ) : sccCoeff f v₀ 1 v 1 = coeff v f :=
  Papers.arxiv_2107_08340.sccCoeff_one_one hf.one_le hf.coeff_zero
    (fun _ ↦ hf.coeff_eq_zero_of_lt) hf.coeff_self v

/-- Direct verification that `R(0, j, k) = 0` for `sccCoeff f v₀`. -/
@[simp] theorem braidSumR_sccCoeff_zero_left (f : PowerSeries K) (v₀ j k : ℕ) :
    braidSumR (sccCoeff f v₀) 0 j k = 0 := by
  rw [braidSumR_def]; refine Finset.sum_eq_zero fun ab _ ↦ ?_
  rw [zero_add, Finset.range_one, Finset.sum_singleton]
  refine Finset.sum_eq_zero fun l _ ↦ ?_; rw [sccCoeff_one, bivarCoeff_zero_sccBigG, mul_zero]
/-- Evaluation `R(i, j, 0) = \mathfrak{p}_{ij}^1` for `sccCoeff f v₀`. -/
theorem braidSumR_sccCoeff_zero_right (f : PowerSeries K) (v₀ i j : ℕ) :
    braidSumR (sccCoeff f v₀) i j 0 = sccCoeff f v₀ i j 1 := by
  rcases i with _ | i
  · rw [braidSumR_sccCoeff_zero_left, sccCoeff_one, bivarCoeff_zero_sccBigG]
  · rw [braidSumR_def]
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, sccCoeff_zero, sccCoeff_zero_mid]
    rw [Finset.sum_eq_single (j, 0), Finset.sum_eq_single 1]
    · simp
    · intro h _ hh1; rw [ite_eq_right hh1, mul_zero]
    · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1
    · intro ab hab hne; rw [Finset.mem_antidiagonal] at hab
      have hb : ab.2 ≠ 0 := fun hb0 ↦ hne (by ext <;> omega)
      refine Finset.sum_eq_zero fun h _ ↦ ?_; rw [ite_eq_right hb, mul_zero, zero_mul]
    · intro hj; exact absurd (Finset.mem_antidiagonal.mpr (Nat.add_zero j)) hj
/-- Braid equation `R(i, j, k) = R(i, k, j)` for `sccCoeff f v₀` when `j = 0`. -/
theorem braidSumR_sccCoeff_eq_of_zero_mid (f : PowerSeries K) (v₀ : ℕ) {i j k : ℕ}
    (hj : j = 0) : braidSumR (sccCoeff f v₀) i j k = braidSumR (sccCoeff f v₀) i k j := by
  subst hj; rw [braidSumR_sccCoeff_zero_mid, braidSumR_sccCoeff_zero_right]
/-- Braid equation `R(i, j, k) = R(i, k, j)` for `sccCoeff f v₀` when `k = 0`. -/
theorem braidSumR_sccCoeff_eq_of_zero_right (f : PowerSeries K) (v₀ : ℕ) {i j k : ℕ}
    (hk : k = 0) : braidSumR (sccCoeff f v₀) i j k = braidSumR (sccCoeff f v₀) i k j := by
  subst hk; rw [braidSumR_sccCoeff_zero_right, braidSumR_sccCoeff_zero_mid]
/-- Braid equation `R(i, j, k) = R(i, k, j)` for `sccCoeff f v₀` whenever `i = 0`, `j = 0`, or
`k = 0`. -/
theorem braidSumR_sccCoeff_eq_of_zero (f : PowerSeries K) (v₀ : ℕ) {i j k : ℕ}
    (h : i = 0 ∨ j = 0 ∨ k = 0) :
    braidSumR (sccCoeff f v₀) i j k = braidSumR (sccCoeff f v₀) i k j := by
  rcases h with rfl | hj | hk
  · simp
  · exact braidSumR_sccCoeff_eq_of_zero_mid f v₀ hj
  · exact braidSumR_sccCoeff_eq_of_zero_right f v₀ hk

end GeneratingSeriesCharZero

end Papers.arxiv_2107_08340

end

end
