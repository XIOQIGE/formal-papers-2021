module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meijia Yang, Yong Xia, Shu Wang, "Unifying
   Farkas lemma and S-lemma: new theory and applications in nonquadratic nonconvex
   optimization", arXiv:2109.03001, https://arxiv.org/abs/2109.03001. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2109_03001.BackwardError
public import Papers.arxiv_2109_03001.BlockSchur
public import Papers.arxiv_2109_03001.Preliminaries

import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.Order.Compact
import Papers.arxiv_2109_03001.HyperboloidZero

/-!
# Global Minimizer Recovery and Sphere Trust-Region Bisection for (BE)

This module formalizes the optimal-solution recovery theorems and sphere trust-region bisection
procedure in Section 4.2 (`main.tex`, lines 487–525) of Yang, Xia, and Wang
(`arXiv:2109.03001v1`), together with the compiling counterexample for the omitted Eq. (20)
feasibility bound:

1. **Optimal dual multiplier attainment and optimal radial radius `z^*`
   (`backwardErrorZStar`, `backwardErrorZStar_pos`, `backwardError_exists_dual_multiplier`)**:
   when `0 < ‖A‖`, `0 < euclidNorm b`, and `0 < backwardErrorVal A b`, there exists an optimal
   dual multiplier `lamStar > t^* ‖A‖^2` attaining `t^* = backwardErrorVal A b ^ 2`, defining
   `z^* = (t^* ‖A‖ ‖b‖ / (lamStar - t^* ‖A‖^2))^2 > 0`.
2. **Necessary and sufficient global minimizer recovery (`backwardError_recover_iff`,
   `backwardError_recover_easy_iff`, `backwardError_recover_hard_iff`)**:
   at an optimal dual multiplier `lamStar` and radius `z^* = backwardErrorZStar ...`, a vector
   `x^* : n → ℝ` globally minimizes `backwardErrorObj A b` **if and only if**
   `x^* ⬝ᵥ x^* = z^*` and `euclidNorm (A *ᵥ x^* - b)^2 = t^* (‖A‖ √z^* + ‖b‖)^2`.
3. **Primal attainment, trust-region subproblems on `‖x‖^2 = z^*`, and 1D sphere bisection
   (`backwardError_exists_minimizer`, `backwardError_trustRegion_exists`,
   `backwardError_trustRegion_recover`, `backwardError_sphere_bisection`)**:
   (BE) attains its global infimum, the sphere trust-region subproblems
   `min / max_{‖x‖^2 = z^*} ‖Ax - b‖^2` attain their extrema `x_m, x_M`, `x_m` solves (BE)
   globally, and for any non-antipodal spherical pair `(x_m, x_M)` bracketing a target residual
   `target`, the normalized interpolant
   `x(α) = √z^* (x_m + α(x_M - x_m)) / ‖x_m + α(x_M - x_m)‖` hits `‖Ax(α^*) - b‖^2 = target` at
   some `α^* ∈ (0, 1)`.
4. **Counterexample for the omitted Eq. (`\label{cf:4}`) feasibility constraint
   (`backwardError_eq16_domain_erratum_counterexample`)**:
   proves that on `A = [I₂; 0]` and `b = (1, 0, 1)ᵀ`, all standing assumptions hold
   (`‖A‖ = 1 > 0`, `‖b‖ = √2 > 0`, `v(BE)^2 = (2 - √2)/4 > 0`), yet omitting
   `q(lam) < ‖b‖^2` admits `lam = 3 / 5 ∈ (0, λ_{\min}(Aᵀ A))` where `q(3 / 5) = 5 / 2 > 2` and
   the unguarded objective evaluates to `-7 / 3 < 0`.

## Main declarations

- `Papers.arxiv_2109_03001.backwardErrorZStar`,
  `Papers.arxiv_2109_03001.backwardErrorZStar_pos`: optimal radial variable `z^*` (line 489) and
  strict positivity.
- `Papers.arxiv_2109_03001.backwardError_exists_dual_multiplier`: attainment of the optimal dual
  multiplier `lamStar` for Eq. (19)–Eq. (20) (`\label{cf:3}`–`\label{cf:4}`).
- `Papers.arxiv_2109_03001.backwardError_recover_iff`,
  `Papers.arxiv_2109_03001.backwardError_recover_easy_iff`,
  `Papers.arxiv_2109_03001.backwardError_recover_hard_iff`: exact `↔` characterization of
  global minimizers `x^*` of (BE) (lines 510–513).
- `Papers.arxiv_2109_03001.backwardError_exists_minimizer`,
  `Papers.arxiv_2109_03001.backwardError_trustRegion_exists`,
  `Papers.arxiv_2109_03001.backwardError_trustRegion_recover`,
  `Papers.arxiv_2109_03001.backwardError_sphere_bisection`: primal attainment, trust-region
  subproblem recovery, and 1D sphere bisection along `x(α)` (lines 514–525).
- `Papers.arxiv_2109_03001.backwardError_eq16_domain_erratum_counterexample`: compiling
  counterexample for the omitted `< ‖b‖^2` constraint in Eq. (20) (`\label{cf:4}`).

## Source correspondence

Source file `main.tex` (`arXiv:2109.03001v1`):
- Section 4.2, optimal `z^*` and necessary/sufficient global optimality (lines 487–513):
  `backwardErrorZStar`, `backwardErrorZStar_pos`, `backwardError_exists_dual_multiplier`,
  `backwardError_recover_iff`, `backwardError_recover_easy_iff`, `backwardError_recover_hard_iff`.
- Section 4.2, trust-region subproblems and bisection recovery (lines 514–525):
  `backwardError_exists_minimizer`, `backwardError_trustRegion_exists`,
  `backwardError_trustRegion_recover`, `backwardError_sphere_bisection`.
- Section 4.2, Eq. (20) (`\label{cf:4}`, lines 472–479) domain-guard counterexample (see also
  `README.md` `## Formalization Notes`):
  `backwardError_eq16_domain_erratum_counterexample`.
-/

public section

open Matrix
open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2109_03001

universe u

private lemma euclidNorm_eq_sqrt_rec {k : Type*} [Fintype k] (x : k → ℝ) :
    euclidNorm x = Real.sqrt (x ⬝ᵥ x) := by
  rw [← Real.sqrt_sq (euclidNorm_nonneg x), euclidNorm_sq]

private lemma euclidNorm_mulVec_sub_sq_rec {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) :
    euclidNorm (A *ᵥ x - b) ^ 2 =
      x ⬝ᵥ (Aᵀ * A) *ᵥ x + 2 * ((-(Aᵀ *ᵥ b)) ⬝ᵥ x) + euclidNorm b ^ 2 := by
  have h1 : x ⬝ᵥ (Aᵀ * A) *ᵥ x = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have h2 : (-(Aᵀ *ᵥ b)) ⬝ᵥ x = -(b ⬝ᵥ (A *ᵥ x)) := by
    rw [neg_dotProduct, Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
  rw [euclidNorm_sq, euclidNorm_sq, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    h1, h2, dotProduct_comm (A *ᵥ x) b]
  ring

/-! ### Optimal Radial Variable `z^*`, Dual Attainment, and Recovery `↔` -/

/-- Optimal radial variable `z^* = (t^* * ‖A‖ * ‖b‖ / (λ^* - t^* * ‖A‖^2))^2` (line 489). -/
noncomputable def backwardErrorZStar (sA sb tStar lamStar : ℝ) : ℝ :=
  ((tStar * sA * sb) / (lamStar - tStar * sA ^ 2)) ^ 2

/-- Evaluation formula for `backwardErrorZStar`. -/
lemma backwardErrorZStar_apply (sA sb tStar lamStar : ℝ) :
    backwardErrorZStar sA sb tStar lamStar =
      ((tStar * sA * sb) / (lamStar - tStar * sA ^ 2)) ^ 2 := by
  rw [backwardErrorZStar]

/-- `backwardErrorZStar` is strictly positive whenever `0 < sA`, `0 < sb`, `0 < tStar`, and
`tStar * sA ^ 2 < lamStar`. -/
lemma backwardErrorZStar_pos {sA sb tStar lamStar : ℝ}
    (hsA : 0 < sA) (hsb : 0 < sb) (ht : 0 < tStar) (hgt : tStar * sA ^ 2 < lamStar) :
    0 < backwardErrorZStar sA sb tStar lamStar := by
  rw [backwardErrorZStar_apply]
  exact sq_pos_of_pos (div_pos (mul_pos (mul_pos ht hsA) hsb) (sub_pos.mpr hgt))

/-- **Existence of an optimal dual multiplier `(w^*, λ^*)` (`\label{cf:3}`)**: when `0 < ‖A‖`,
`0 < euclidNorm b`, and `0 < backwardErrorVal A b`, there exist `wStar < euclidNorm b ^ 2` and
`lamStar > 0` attaining
`t^* = backwardErrorVal A b ^ 2 = backwardErrorT ‖A‖ (euclidNorm b) wStar lamStar` with
`t^* * ‖A‖^2 < lamStar` and
`(homogQuadMatrix (Aᵀ * A - lamStar • 1) (-(Aᵀ *ᵥ b)) wStar).PosSemidef`. -/
theorem backwardError_exists_dual_multiplier {m n : Type u} [Fintype m]
    [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix m n ℝ) (hA : 0 < ‖A‖) {b : m → ℝ} (hb : 0 < euclidNorm b)
    (hval_pos : 0 < backwardErrorVal A b) :
    let tStar : ℝ := backwardErrorVal A b ^ 2
    ∃ (wStar lamStar : ℝ),
      wStar < euclidNorm b ^ 2 ∧
      0 < lamStar ∧
      tStar * ‖A‖ ^ 2 < lamStar ∧
      (Matrix.homogQuadMatrix (Aᵀ * A - lamStar • 1) (-(Aᵀ *ᵥ b)) wStar).PosSemidef ∧
      tStar = backwardErrorT ‖A‖ (euclidNorm b) wStar lamStar := by
  intro tStar
  have htStar_pos : 0 < tStar := sq_pos_of_pos hval_pos
  have hall_tStar : ∀ x : n → ℝ, tStar ≤ backwardErrorObj A b x ^ 2 := fun x ↦
    sq_le_sq' (by linarith [backwardErrorVal_nonneg A b, backwardErrorObj_nonneg A b x])
      (backwardErrorVal_le A b x)
  obtain ⟨wStar, lamStar, hw_lt, hlam, hpsd, ht_le⟩ :=
    (backwardError_changeOfVars_iff A hA hb htStar_pos).mp hall_tStar
  obtain ⟨hT_pos, hgt_T, _⟩ := backwardErrorT_gt_and_W_eq hA hb hw_lt hlam
  have ht_ge : backwardErrorT ‖A‖ (euclidNorm b) wStar lamStar ≤ tStar := by
    have hall_T : ∀ x : n → ℝ,
        backwardErrorT ‖A‖ (euclidNorm b) wStar lamStar ≤ backwardErrorObj A b x ^ 2 :=
      (backwardError_changeOfVars_iff A hA hb hT_pos).mpr
        ⟨wStar, lamStar, hw_lt, hlam, hpsd, le_rfl⟩
    have hsqrt_le : ∀ x : n → ℝ,
        Real.sqrt (backwardErrorT ‖A‖ (euclidNorm b) wStar lamStar) ≤ backwardErrorObj A b x := by
      intro x
      have h1 := hall_T x
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (backwardErrorObj_nonneg A b x)] at h2
    have h2 : Real.sqrt (backwardErrorT ‖A‖ (euclidNorm b) wStar lamStar) ≤ backwardErrorVal A b :=
      le_backwardErrorVal A b hsqrt_le
    have h3 := sq_le_sq'
      (by linarith [Real.sqrt_nonneg (backwardErrorT ‖A‖ (euclidNorm b) wStar lamStar)]) h2
    rwa [Real.sq_sqrt hT_pos.le] at h3
  have ht_eq : tStar = backwardErrorT ‖A‖ (euclidNorm b) wStar lamStar :=
    le_antisymm ht_le ht_ge
  have hgt : tStar * ‖A‖ ^ 2 < lamStar := by
    rw [ht_eq]; exact hgt_T
  exact ⟨wStar, lamStar, hw_lt, hlam, hgt, hpsd, ht_eq⟩

private lemma backwardError_recover_core {m n : Type u} [Fintype m]
    [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (hA : 0 < ‖A‖) {b : m → ℝ} (hb : 0 < euclidNorm b)
    (hval_pos : 0 < backwardErrorVal A b)
    {wStar lamStar : ℝ}
    (hgt : backwardErrorVal A b ^ 2 * ‖A‖ ^ 2 < lamStar)
    (hpsd : (Matrix.homogQuadMatrix (Aᵀ * A - lamStar • 1) (-(Aᵀ *ᵥ b)) wStar).PosSemidef)
    (ht_eq : backwardErrorVal A b ^ 2 = backwardErrorT ‖A‖ (euclidNorm b) wStar lamStar)
    (xStar : n → ℝ) :
    (backwardErrorObj A b xStar = backwardErrorVal A b ∧
      ∀ x : n → ℝ, backwardErrorObj A b xStar ≤ backwardErrorObj A b x) ↔
    (xStar ⬝ᵥ xStar =
        backwardErrorZStar ‖A‖ (euclidNorm b) (backwardErrorVal A b ^ 2) lamStar ∧
      euclidNorm (A *ᵥ xStar - b) ^ 2 =
        backwardErrorVal A b ^ 2 *
          (‖A‖ *
              Real.sqrt
                (backwardErrorZStar ‖A‖ (euclidNorm b) (backwardErrorVal A b ^ 2) lamStar) +
            euclidNorm b) ^ 2) := by
  let tStar : ℝ := backwardErrorVal A b ^ 2
  let zStar : ℝ := backwardErrorZStar ‖A‖ (euclidNorm b) tStar lamStar
  let sA : ℝ := ‖A‖
  let sb : ℝ := euclidNorm b
  have htStar_pos : 0 < tStar := sq_pos_of_pos hval_pos
  have hdiff_pos : 0 < lamStar - tStar * sA ^ 2 := sub_pos.mpr hgt
  constructor
  · rintro ⟨hobj_eq, _⟩
    have hAtA : (Aᵀ * A).IsSymm := isSymm_transpose_mul_self_rect A
    have hsymm : (Aᵀ * A - lamStar • (1 : Matrix n n ℝ)).IsSymm :=
      hAtA.sub (Matrix.isSymm_one.smul lamStar)
    have hquad_nn : 0 ≤ xStar ⬝ᵥ (Aᵀ * A - lamStar • 1) *ᵥ xStar +
        2 * ((-(Aᵀ *ᵥ b)) ⬝ᵥ xStar) + wStar :=
      (homogQuadMatrix_posSemidef_iff hsymm _ _).mpr hpsd xStar
    have hsub_quad : xStar ⬝ᵥ (Aᵀ * A - lamStar • 1) *ᵥ xStar =
        xStar ⬝ᵥ (Aᵀ * A) *ᵥ xStar - lamStar * (xStar ⬝ᵥ xStar) := by
      simp [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    rw [hsub_quad] at hquad_nn
    have hw_lt : wStar < sb ^ 2 := by
      have hsum_pos : 0 < sA ^ 2 / lamStar + sb ^ 2 / (sb ^ 2 - wStar) := by
        have hpos_t : 0 < 1 / (sA ^ 2 / lamStar + sb ^ 2 / (sb ^ 2 - wStar)) := by
          rw [← backwardErrorT_apply sA sb wStar lamStar, ← ht_eq]
          exact htStar_pos
        exact one_div_pos.mp hpos_t
      by_contra hge
      push Not at hge
      have hnonpos : sb ^ 2 / (sb ^ 2 - wStar) ≤ 0 :=
        div_nonpos_of_nonneg_of_nonpos (sq_nonneg sb) (sub_nonpos.mpr hge)
      have hlam_pos : 0 < lamStar := by
        have : 0 < tStar * sA ^ 2 := mul_pos htStar_pos (sq_pos_of_pos hA)
        linarith
      have hpos1 : 0 < sA ^ 2 / lamStar := div_pos (sq_pos_of_pos hA) hlam_pos
      have hle_inv : lamStar ≤ backwardErrorT sA sb wStar lamStar * sA ^ 2 := by
        rw [backwardErrorT_apply, one_div_mul_eq_div, le_div_iff₀ hsum_pos]
        have hmul : lamStar * (sA ^ 2 / lamStar + sb ^ 2 / (sb ^ 2 - wStar)) =
            sA ^ 2 + lamStar * (sb ^ 2 / (sb ^ 2 - wStar)) := by
          rw [mul_add, mul_div_cancel₀ _ hlam_pos.ne']
        rw [hmul]
        have : lamStar * (sb ^ 2 / (sb ^ 2 - wStar)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hlam_pos.le hnonpos
        linarith
      dsimp [sA, sb] at hle_inv hgt
      rw [← ht_eq] at hle_inv
      linarith
    have hlam_pos : 0 < lamStar := by
      have : 0 < tStar * sA ^ 2 := mul_pos htStar_pos (sq_pos_of_pos hA)
      linarith
    have hW_eq : backwardErrorW sA sb tStar lamStar = wStar := by
      have h := (backwardErrorT_gt_and_W_eq hA hb hw_lt hlam_pos).2.2
      dsimp [sA, sb] at h ⊢
      rw [← ht_eq] at h
      exact h
    let u : ℝ := (tStar * sA * sb) / (lamStar - tStar * sA ^ 2)
    have hrad_nn : 0 ≤ (lamStar - tStar * sA ^ 2) * (euclidNorm xStar - u) ^ 2 :=
      mul_nonneg hdiff_pos.le (sq_nonneg _)
    have hres_zero : euclidNorm (A *ᵥ xStar - b) ^ 2 -
        tStar * (sA * euclidNorm xStar + sb) ^ 2 = 0 := by
      have h1 : backwardErrorObj A b xStar ^ 2 = tStar := by
        dsimp [tStar]; rw [hobj_eq]
      have h2 := (backwardError_sq_ge_iff A hb (t := tStar) xStar).mp (le_of_eq h1.symm)
      have h3 : ¬ (0 < euclidNorm (A *ᵥ xStar - b) ^ 2 -
          tStar * (sA * euclidNorm xStar + sb) ^ 2) := by
        intro hpos
        have hdenom : 0 < sA * euclidNorm xStar + sb := by
          have : 0 ≤ sA * euclidNorm xStar := mul_nonneg hA.le (euclidNorm_nonneg xStar)
          dsimp [sb]; linarith
        have hgt_obj : tStar < backwardErrorObj A b xStar ^ 2 := by
          rw [backwardErrorObj_apply, div_pow, lt_div_iff₀ (sq_pos_of_pos hdenom)]
          dsimp [sA, sb] at hpos
          linarith
        linarith
      linarith
    have hdecomp :
        (xStar ⬝ᵥ (Aᵀ * A) *ᵥ xStar - lamStar * (xStar ⬝ᵥ xStar) +
          2 * ((-(Aᵀ *ᵥ b)) ⬝ᵥ xStar) + wStar) +
        (lamStar - tStar * sA ^ 2) * (euclidNorm xStar - u) ^ 2 =
        euclidNorm (A *ᵥ xStar - b) ^ 2 - tStar * (sA * euclidNorm xStar + sb) ^ 2 := by
      rw [euclidNorm_mulVec_sub_sq_rec, ← hW_eq, backwardErrorW_apply]
      have hsq_x : xStar ⬝ᵥ xStar = euclidNorm xStar ^ 2 := (euclidNorm_sq xStar).symm
      rw [hsq_x]
      dsimp [u, sA, sb] at hdiff_pos ⊢
      field_simp [hdiff_pos.ne']
      ring
    have hrad_zero : (lamStar - tStar * sA ^ 2) * (euclidNorm xStar - u) ^ 2 = 0 := by
      linarith
    have hen_eq_u : euclidNorm xStar = u := by
      have hsq0 : (euclidNorm xStar - u) ^ 2 = 0 :=
        (mul_eq_zero.mp hrad_zero).resolve_left hdiff_pos.ne'
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hnorm_eq : xStar ⬝ᵥ xStar = zStar := by
      rw [← euclidNorm_sq xStar, hen_eq_u]
      rfl
    refine ⟨hnorm_eq, ?_⟩
    have hsqrt_z : Real.sqrt zStar = euclidNorm xStar := by
      rw [← hnorm_eq, ← euclidNorm_eq_sqrt_rec]
    rw [hsqrt_z]
    dsimp [sA, sb] at hres_zero
    linarith
  · rintro ⟨hnorm, hres⟩
    have hen : euclidNorm xStar = Real.sqrt zStar := by
      rw [euclidNorm_eq_sqrt_rec, hnorm]
    have hdenom : 0 < ‖A‖ * Real.sqrt zStar + euclidNorm b := by
      have : 0 ≤ ‖A‖ * Real.sqrt zStar := mul_nonneg (norm_nonneg A) (Real.sqrt_nonneg _)
      linarith
    have hsq_eq : backwardErrorObj A b xStar ^ 2 = backwardErrorVal A b ^ 2 := by
      rw [backwardErrorObj_apply, div_pow, hen, hres,
        mul_div_cancel_right₀ _ (sq_pos_of_pos hdenom).ne']
    have heq : backwardErrorObj A b xStar = backwardErrorVal A b := by
      have h1 := sq_eq_sq₀ (backwardErrorObj_nonneg A b xStar) (backwardErrorVal_nonneg A b)
      exact h1.mp hsq_eq
    refine ⟨heq, fun x ↦ ?_⟩
    rw [heq]
    exact backwardErrorVal_le A b x

/-- **Necessary and sufficient global minimizer characterization (lines 510–513)**:
when `0 < ‖A‖`, `0 < euclidNorm b`, `0 < backwardErrorVal A b`, and `(wStar, lamStar)` is an
optimal dual pair attaining `t^* = backwardErrorVal A b ^ 2` with `t^* * ‖A‖^2 < lamStar` and
`(homogQuadMatrix (Aᵀ * A - lamStar • 1) (-(Aᵀ *ᵥ b)) wStar).PosSemidef`, let
`z^* = backwardErrorZStar ‖A‖ (euclidNorm b) t^* lamStar`. Then `x^* : n → ℝ` globally minimizes
`backwardErrorObj A b` **if and only if** `x^* ⬝ᵥ x^* = z^*` and
`euclidNorm (A *ᵥ x^* - b) ^ 2 = t^* * (‖A‖ * Real.sqrt z^* + euclidNorm b) ^ 2`. -/
theorem backwardError_recover_iff {m n : Type u} [Fintype m]
    [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (hA : 0 < ‖A‖) {b : m → ℝ} (hb : 0 < euclidNorm b)
    (hval_pos : 0 < backwardErrorVal A b)
    {wStar lamStar : ℝ}
    (hgt : backwardErrorVal A b ^ 2 * ‖A‖ ^ 2 < lamStar)
    (hpsd : (Matrix.homogQuadMatrix (Aᵀ * A - lamStar • 1) (-(Aᵀ *ᵥ b)) wStar).PosSemidef)
    (ht_eq : backwardErrorVal A b ^ 2 = backwardErrorT ‖A‖ (euclidNorm b) wStar lamStar)
    (xStar : n → ℝ) :
    let tStar : ℝ := backwardErrorVal A b ^ 2
    let zStar : ℝ := backwardErrorZStar ‖A‖ (euclidNorm b) tStar lamStar
    (backwardErrorObj A b xStar = backwardErrorVal A b ∧
      ∀ x : n → ℝ, backwardErrorObj A b xStar ≤ backwardErrorObj A b x) ↔
    (xStar ⬝ᵥ xStar = zStar ∧
      euclidNorm (A *ᵥ xStar - b) ^ 2 =
        tStar * (‖A‖ * Real.sqrt zStar + euclidNorm b) ^ 2) :=
  backwardError_recover_core A hA hb hval_pos hgt hpsd ht_eq xStar

/-- **Global minimizer recovery in the easy case (lines 487–513)**: when `0 < ‖A‖`,
`0 < euclidNorm b`, `0 < backwardErrorVal A b`, and `lamStar ∈ backwardErrorDomEasy A b` attains
`1 / backwardErrorDualEasy A b lamStar = backwardErrorVal A b ^ 2`, `x^*` globally minimizes (BE)
iff `x^* ⬝ᵥ x^* = z^*` and `euclidNorm (A *ᵥ x^* - b)^2 = t^* (‖A‖ √z^* + ‖b‖)^2`. -/
theorem backwardError_recover_easy_iff {m n : Type u} [Fintype m] [Fintype n]
    [DecidableEq n] [Nonempty n] (A : Matrix m n ℝ) (hA : 0 < ‖A‖)
    {b : m → ℝ} (hb : 0 < euclidNorm b) (hval_pos : 0 < backwardErrorVal A b)
    {lamStar : ℝ} (hlam : lamStar ∈ backwardErrorDomEasy A b)
    (hopt : backwardErrorVal A b ^ 2 = 1 / backwardErrorDualEasy A b lamStar)
    (xStar : n → ℝ) :
    let tStar : ℝ := backwardErrorVal A b ^ 2
    let zStar : ℝ := backwardErrorZStar ‖A‖ (euclidNorm b) tStar lamStar
    (backwardErrorObj A b xStar = backwardErrorVal A b ∧
        ∀ x : n → ℝ, backwardErrorObj A b xStar ≤ backwardErrorObj A b x) ↔
      (xStar ⬝ᵥ xStar = zStar ∧
        euclidNorm (A *ᵥ xStar - b) ^ 2 = tStar * (‖A‖ * Real.sqrt zStar + euclidNorm b) ^ 2) := by
  let hAtA : (Aᵀ * A).IsSymm := isSymm_transpose_mul_self_rect A
  obtain ⟨hlam0, hlam_lt, hq_lt⟩ := (mem_backwardErrorDomEasy_iff A b lamStar).mp hlam
  let wStar : ℝ := (Aᵀ *ᵥ b) ⬝ᵥ (Aᵀ * A - lamStar • 1)⁻¹ *ᵥ (Aᵀ *ᵥ b)
  have ht_eq : backwardErrorVal A b ^ 2 = backwardErrorT ‖A‖ (euclidNorm b) wStar lamStar := by
    rw [hopt, backwardErrorDualEasy_apply, backwardErrorT_apply]
  have hgt : backwardErrorVal A b ^ 2 * ‖A‖ ^ 2 < lamStar := by
    rw [ht_eq]
    exact (backwardErrorT_gt_and_W_eq hA hb hq_lt hlam0).2.1
  have hpd : (Aᵀ * A - lamStar • (1 : Matrix n n ℝ)).PosDef :=
    (posDef_sub_smul_one_iff hAtA lamStar).mpr hlam_lt
  have hquad_neg : (-(Aᵀ *ᵥ b)) ⬝ᵥ (Aᵀ * A - lamStar • 1)⁻¹ *ᵥ (-(Aᵀ *ᵥ b)) = wStar := by
    dsimp [wStar]
    rw [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
  have hpsd : (Matrix.homogQuadMatrix (Aᵀ * A - lamStar • 1) (-(Aᵀ *ᵥ b)) wStar).PosSemidef := by
    rw [homogQuadMatrix_posSemidef_iff_of_posDef hpd]
    exact hquad_neg.le
  exact backwardError_recover_core A hA hb hval_pos hgt hpsd ht_eq xStar

/-- **Global minimizer recovery in the hard case (lines 487–513)**: when `0 < ‖A‖`,
`0 < euclidNorm b`, `0 < backwardErrorVal A b`,
`Aᵀ *ᵥ b ∈ Set.range (Aᵀ * A - hAtA.minEigenvalue • 1).mulVec`, and
`lamStar ∈ backwardErrorDomHard A b` attains
`1 / backwardErrorDualHard A b lamStar = backwardErrorVal A b ^ 2`, `x^*` globally minimizes (BE)
iff `x^* ⬝ᵥ x^* = z^*` and `euclidNorm (A *ᵥ x^* - b)^2 = t^* (‖A‖ √z^* + ‖b‖)^2`. -/
theorem backwardError_recover_hard_iff {m n : Type u} [Fintype m] [Fintype n]
    [DecidableEq n] [Nonempty n] (A : Matrix m n ℝ) (hA : 0 < ‖A‖)
    {b : m → ℝ} (hb : 0 < euclidNorm b) (hval_pos : 0 < backwardErrorVal A b)
    (hb_hard :
      let hAtA : (Aᵀ * A).IsSymm := isSymm_transpose_mul_self_rect A
      Aᵀ *ᵥ b ∈ Set.range (Aᵀ * A - hAtA.minEigenvalue • 1).mulVec)
    {lamStar : ℝ} (hlam : lamStar ∈ backwardErrorDomHard A b)
    (hopt : backwardErrorVal A b ^ 2 = 1 / backwardErrorDualHard A b lamStar)
    (xStar : n → ℝ) :
    (backwardErrorObj A b xStar = backwardErrorVal A b ∧
        ∀ x : n → ℝ, backwardErrorObj A b xStar ≤ backwardErrorObj A b x) ↔
      (xStar ⬝ᵥ xStar =
          backwardErrorZStar ‖A‖ (euclidNorm b) (backwardErrorVal A b ^ 2) lamStar ∧
        euclidNorm (A *ᵥ xStar - b) ^ 2 = backwardErrorVal A b ^ 2 *
          (‖A‖ * Real.sqrt
            (backwardErrorZStar ‖A‖ (euclidNorm b) (backwardErrorVal A b ^ 2) lamStar) +
            euclidNorm b) ^ 2) := by
  let hAtA : (Aᵀ * A).IsSymm := isSymm_transpose_mul_self_rect A
  dsimp only at hb_hard
  obtain ⟨hlam0, hlam_le, hq_lt⟩ := (mem_backwardErrorDomHard_iff A b lamStar).mp hlam
  let wStar : ℝ := (Aᵀ *ᵥ b) ⬝ᵥ (Aᵀ * A - lamStar • 1).pinv *ᵥ (Aᵀ *ᵥ b)
  have ht_eq : backwardErrorVal A b ^ 2 = backwardErrorT ‖A‖ (euclidNorm b) wStar lamStar := by
    rw [hopt, backwardErrorDualHard_apply, backwardErrorT_apply]
  have hgt : backwardErrorVal A b ^ 2 * ‖A‖ ^ 2 < lamStar := by
    rw [ht_eq]
    exact (backwardErrorT_gt_and_W_eq hA hb hq_lt hlam0).2.1
  have hpsd_shift : (Aᵀ * A - lamStar • (1 : Matrix n n ℝ)).PosSemidef :=
    (posSemidef_sub_smul_one_iff hAtA lamStar).mpr hlam_le
  have hrange : -(Aᵀ *ᵥ b) ∈ Set.range (Aᵀ * A - lamStar • (1 : Matrix n n ℝ)).mulVec := by
    obtain ⟨v, hv⟩ := mem_range_sub_smul_one_of_mem_range_sub_minEigenvalue hAtA hb_hard hlam_le
    exact ⟨-v, by rw [Matrix.mulVec_neg, hv]⟩
  have hquad_neg : (-(Aᵀ *ᵥ b)) ⬝ᵥ (Aᵀ * A - lamStar • 1).pinv *ᵥ (-(Aᵀ *ᵥ b)) = wStar := by
    dsimp [wStar]
    rw [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
  have hpsd : (Matrix.homogQuadMatrix (Aᵀ * A - lamStar • 1) (-(Aᵀ *ᵥ b)) wStar).PosSemidef := by
    rw [homogQuadMatrix_posSemidef_iff_schur]
    exact ⟨hpsd_shift, hrange, hquad_neg.le⟩
  exact backwardError_recover_core A hA hb hval_pos hgt hpsd ht_eq xStar

/-! ### Global Minimizer Attainment, Sphere Trust-Region Subproblems, and 1D Bisection -/

private lemma continuous_euclidNorm_vec {k : Type*} [Fintype k] :
    Continuous (fun x : k → ℝ ↦ euclidNorm x) := by
  simp only [euclidNorm_eq_sqrt_rec, dotProduct]
  fun_prop

private lemma continuous_backwardErrorObj {m n : Type u} [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) {b : m → ℝ} (hb : 0 < euclidNorm b) :
    Continuous (backwardErrorObj A b) := by
  have heq : backwardErrorObj A b =
      fun x : n → ℝ ↦ euclidNorm (A *ᵥ x - b) / (‖A‖ * euclidNorm x + euclidNorm b) :=
    funext (backwardErrorObj_apply A b)
  rw [heq]
  refine Continuous.div ?_ ?_ fun x ↦ ?_
  · have hlin : Continuous (fun x : n → ℝ ↦ A *ᵥ x - b) := by
      refine Continuous.sub ?_ continuous_const
      refine continuous_pi fun i ↦ ?_
      simp only [Matrix.mulVec, dotProduct]
      fun_prop
    exact continuous_euclidNorm_vec.comp hlin
  · exact (continuous_const.mul continuous_euclidNorm_vec).add continuous_const
  · have : 0 ≤ ‖A‖ * euclidNorm x := mul_nonneg (norm_nonneg A) (euclidNorm_nonneg x)
    linarith

private lemma isCompact_sphere_dotProduct {n : Type*} [Fintype n] (z : ℝ) :
    IsCompact {x : n → ℝ | x ⬝ᵥ x = z} := by
  have hsub : {x : n → ℝ | x ⬝ᵥ x = z} ⊆ Metric.closedBall (0 : n → ℝ) (Real.sqrt (max z 0)) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, Pi.norm_def]
    have hx_le : ∀ i : n, ‖x i‖₊ ≤ Real.toNNReal (Real.sqrt (max z 0)) := by
      intro i
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (Real.sqrt_nonneg _), coe_nnNorm,
        Real.norm_eq_abs]
      have hsq : (x i) ^ 2 ≤ x ⬝ᵥ x := by
        simpa [dotProduct, sq] using
          Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)
      have hsq' : (x i) ^ 2 ≤ max z 0 := by
        rw [hx] at hsq; exact hsq.trans (le_max_left _ _)
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq'
    have hsup : Finset.univ.sup (fun i : n ↦ ‖x i‖₊) ≤ Real.toNNReal (Real.sqrt (max z 0)) :=
      Finset.sup_le fun i _ ↦ hx_le i
    simpa [Real.coe_toNNReal _ (Real.sqrt_nonneg _)] using NNReal.coe_le_coe.mpr hsup
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : n → ℝ) _) ?_ hsub
  refine isClosed_eq ?_ continuous_const
  simp only [dotProduct]
  fun_prop

/-- **Attainment of a global minimizer of (BE)**: when `0 < ‖A‖`, `0 < euclidNorm b`, and
`0 < backwardErrorVal A b`, there exists `xOpt : n → ℝ` attaining
`backwardErrorObj A b xOpt = backwardErrorVal A b`. -/
theorem backwardError_exists_minimizer {m n : Type u} [Fintype m]
    [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix m n ℝ) (hA : 0 < ‖A‖) {b : m → ℝ} (hb : 0 < euclidNorm b)
    (hval_pos : 0 < backwardErrorVal A b) :
    ∃ xOpt : n → ℝ,
      backwardErrorObj A b xOpt = backwardErrorVal A b ∧
        ∀ x : n → ℝ, backwardErrorObj A b xOpt ≤ backwardErrorObj A b x := by
  obtain ⟨wStar, lamStar, _, _, hgt, hpsd, ht_eq⟩ :=
    backwardError_exists_dual_multiplier A hA hb hval_pos
  have hAtA : (Aᵀ * A).IsSymm := isSymm_transpose_mul_self_rect A
  have hsymm : (Aᵀ * A - lamStar • (1 : Matrix n n ℝ)).IsSymm :=
    hAtA.sub (Matrix.isSymm_one.smul lamStar)
  have hquad_all := (homogQuadMatrix_posSemidef_iff hsymm _ _).mpr hpsd
  have hlam_pos : 0 < lamStar := by
    have : 0 < backwardErrorVal A b ^ 2 * ‖A‖ ^ 2 :=
      mul_pos (sq_pos_of_pos hval_pos) (sq_pos_of_pos hA)
    linarith
  have hray_lo : ∀ x : n → ℝ, lamStar * (x ⬝ᵥ x) ≤ x ⬝ᵥ (Aᵀ * A) *ᵥ x := fun x ↦ by
    by_contra hlt
    push Not at hlt
    let d : ℝ := lamStar * (x ⬝ᵥ x) - x ⬝ᵥ (Aᵀ * A) *ᵥ x
    have hd_pos : 0 < d := sub_pos.mpr hlt
    let c : ℝ := 2 * (-(Aᵀ *ᵥ b) ⬝ᵥ x)
    let t : ℝ := (|c| + |wStar| + 1) / d + 1
    have ht_ge1 : 1 ≤ t := by
      have : 0 ≤ (|c| + |wStar| + 1) / d := div_nonneg (by positivity) hd_pos.le
      dsimp [t]; linarith
    have ht_pos : 0 < t := by linarith
    have ht_sq_ge : t ≤ t ^ 2 := by nlinarith
    have htd : |c| + |wStar| + 1 ≤ t * d := by
      have h1 : (|c| + |wStar| + 1) / d ≤ t := by dsimp [t]; linarith
      exact (div_le_iff₀ hd_pos).mp h1
    have ht2d : t * |c| + |wStar| + 1 ≤ t ^ 2 * d := by
      have h1 : t * (|c| + |wStar| + 1) ≤ t * (t * d) :=
        mul_le_mul_of_nonneg_left htd ht_pos.le
      have h2 : |wStar| ≤ t * |wStar| := by nlinarith [abs_nonneg wStar]
      nlinarith
    have hquad_t := hquad_all (t • x)
    have hexp :
        (t • x) ⬝ᵥ (Aᵀ * A - lamStar • 1) *ᵥ (t • x) +
          2 * ((-(Aᵀ *ᵥ b)) ⬝ᵥ (t • x)) + wStar =
        -(t ^ 2 * d) + t * c + wStar := by
      simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
        Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, smul_eq_mul, d, c]
      ring
    rw [hexp] at hquad_t
    have hc_le : t * c ≤ t * |c| := mul_le_mul_of_nonneg_left (le_abs_self c) ht_pos.le
    have hw_le : wStar ≤ |wStar| := le_abs_self wStar
    linarith
  have hcoercive : ∀ x : n → ℝ,
      Real.sqrt lamStar * euclidNorm x ≤ euclidNorm (A *ᵥ x) := fun x ↦ by
    have h1 : lamStar * euclidNorm x ^ 2 ≤ euclidNorm (A *ᵥ x) ^ 2 := by
      have hq : x ⬝ᵥ (Aᵀ * A) *ᵥ x = euclidNorm (A *ᵥ x) ^ 2 := by
        rw [euclidNorm_sq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          Matrix.vecMul_transpose, dotProduct_comm]
      rw [← hq, euclidNorm_sq]
      exact hray_lo x
    calc Real.sqrt lamStar * euclidNorm x
        = Real.sqrt (lamStar * euclidNorm x ^ 2) := by
            rw [Real.sqrt_mul hlam_pos.le, Real.sqrt_sq (euclidNorm_nonneg x)]
      _ ≤ Real.sqrt (euclidNorm (A *ᵥ x) ^ 2) := Real.sqrt_le_sqrt h1
      _ = euclidNorm (A *ᵥ x) := Real.sqrt_sq (euclidNorm_nonneg _)
  have hval_lt : backwardErrorVal A b < Real.sqrt lamStar / ‖A‖ := by
    have hsq : backwardErrorVal A b ^ 2 < (Real.sqrt lamStar / ‖A‖) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hlam_pos.le, lt_div_iff₀ (sq_pos_of_pos hA)]
      exact hgt
    by_contra hge
    push Not at hge
    have h1 := sq_le_sq' (by linarith [div_nonneg (Real.sqrt_nonneg lamStar) hA.le]) hge
    linarith
  let mid : ℝ := (backwardErrorVal A b + Real.sqrt lamStar / ‖A‖) / 2
  let eps : ℝ := (Real.sqrt lamStar / ‖A‖ - backwardErrorVal A b) / 2
  have heps : 0 < eps := by dsimp [eps]; linarith
  have hval_lt_mid : backwardErrorVal A b < mid := by dsimp [mid]; linarith
  have hmid_nonneg : 0 ≤ mid := le_trans (backwardErrorVal_nonneg A b) hval_lt_mid.le
  let R : ℝ := ((mid + 1) * euclidNorm b) / (eps * ‖A‖) + 1
  have hR_pos : 0 < R := by
    have hnum : 0 < (mid + 1) * euclidNorm b := mul_pos (by linarith) hb
    have hden : 0 < eps * ‖A‖ := mul_pos heps hA
    have : 0 < ((mid + 1) * euclidNorm b) / (eps * ‖A‖) := div_pos hnum hden
    linarith
  have houtside : ∀ x : n → ℝ, R < ‖x‖ → mid ≤ backwardErrorObj A b x := by
    intro x hxR
    have hx_enorm : R < euclidNorm x := by
      rw [Pi.norm_def] at hxR
      have hsup_lt : Real.toNNReal R < Finset.univ.sup (fun i : n ↦ ‖x i‖₊) := by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal R hR_pos.le]
        exact hxR
      obtain ⟨i₀, hi₀, hi₀_gt⟩ := Finset.lt_sup_iff.mp hsup_lt
      have hxi₀_lt : R < |x i₀| := by
        have h1 := NNReal.coe_lt_coe.mpr hi₀_gt
        rwa [Real.coe_toNNReal R hR_pos.le, coe_nnNorm, Real.norm_eq_abs] at h1
      have hsq1 : R ^ 2 < (x i₀) ^ 2 := by
        have h1 : R ^ 2 < |x i₀| ^ 2 := sq_lt_sq' (by linarith) hxi₀_lt
        rwa [sq_abs] at h1
      have hsq2 : (x i₀) ^ 2 ≤ x ⬝ᵥ x := by
        simpa [dotProduct, sq] using
          Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) hi₀
      have hsq3 : R ^ 2 < euclidNorm x ^ 2 := by
        rw [euclidNorm_sq]; linarith
      by_contra hle
      push Not at hle
      have := sq_le_sq' (by linarith [euclidNorm_nonneg x]) hle
      linarith
    have htri : euclidNorm (A *ᵥ x) - euclidNorm b ≤ euclidNorm (A *ᵥ x - b) := by
      have h := norm_sub_norm_le (WithLp.toLp 2 (A *ᵥ x)) (WithLp.toLp 2 b)
      simpa [EuclideanSpace.norm_eq, euclidNorm_eq_sqrt_rec, dotProduct, sq] using h
    have hdenom : 0 < ‖A‖ * euclidNorm x + euclidNorm b := by
      have : 0 ≤ ‖A‖ * euclidNorm x := mul_nonneg hA.le (euclidNorm_nonneg x)
      linarith
    rw [backwardErrorObj_apply, le_div_iff₀ hdenom]
    have hR_bound : (mid + 1) * euclidNorm b ≤ eps * ‖A‖ * euclidNorm x := by
      have h1 : ((mid + 1) * euclidNorm b) / (eps * ‖A‖) ≤ euclidNorm x := by
        linarith
      rw [div_le_iff₀ (mul_pos heps hA)] at h1
      linarith
    have heps_mul : eps * ‖A‖ = Real.sqrt lamStar - mid * ‖A‖ := by
      have h1 : eps = Real.sqrt lamStar / ‖A‖ - mid := by dsimp [eps, mid]; ring
      rw [h1, sub_mul, div_mul_cancel₀ _ hA.ne']
    have h1 := hcoercive x
    nlinarith [euclidNorm_nonneg (A *ᵥ x)]
  have hcomp : IsCompact (Metric.closedBall (0 : n → ℝ) R) := isCompact_closedBall 0 R
  have hne_ball : (Metric.closedBall (0 : n → ℝ) R).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hR_pos.le⟩
  obtain ⟨xOpt, _, hxOpt_min⟩ :=
    hcomp.exists_isMinOn hne_ball (continuous_backwardErrorObj A hb).continuousOn
  have hall_min : ∀ x : n → ℝ, backwardErrorObj A b xOpt ≤ backwardErrorObj A b x := by
    intro x
    by_cases hx : x ∈ Metric.closedBall (0 : n → ℝ) R
    · exact hxOpt_min hx
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      by_contra hlt
      push Not at hlt
      have hmid_lt_opt : mid < backwardErrorObj A b xOpt :=
        lt_of_le_of_lt (houtside x hx) hlt
      have hall_mid : ∀ y : n → ℝ, mid ≤ backwardErrorObj A b y := fun y ↦ by
        by_cases hy : y ∈ Metric.closedBall (0 : n → ℝ) R
        · exact le_of_lt (lt_of_lt_of_le hmid_lt_opt (hxOpt_min hy))
        · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
          exact houtside y hy
      have : mid ≤ backwardErrorVal A b := le_backwardErrorVal A b hall_mid
      linarith
  have hval_eq : backwardErrorObj A b xOpt = backwardErrorVal A b :=
    le_antisymm (le_backwardErrorVal A b hall_min) (backwardErrorVal_le A b xOpt)
  exact ⟨xOpt, hval_eq, hall_min⟩

/-- **Existence of sphere trust-region extrema `x_m` and `x_M` (line 516)**:
for any `z > 0` and `[Nonempty n]`, the sphere `{x : n → ℝ | x ⬝ᵥ x = z}` is nonempty and
compact, so `x ↦ euclidNorm (A *ᵥ x - b) ^ 2` attains both its minimum `x_m` and maximum `x_M`
on `{x : n → ℝ | x ⬝ᵥ x = z}`. -/
theorem backwardError_trustRegion_exists {m n : Type u} [Fintype m]
    [Fintype n] [Nonempty n] (A : Matrix m n ℝ) (b : m → ℝ) {z : ℝ} (hz : 0 < z) :
    ∃ (xm xM : n → ℝ),
      xm ⬝ᵥ xm = z ∧
      xM ⬝ᵥ xM = z ∧
      IsMinOn (fun x : n → ℝ ↦ euclidNorm (A *ᵥ x - b) ^ 2) {x : n → ℝ | x ⬝ᵥ x = z} xm ∧
      IsMaxOn (fun x : n → ℝ ↦ euclidNorm (A *ᵥ x - b) ^ 2) {x : n → ℝ | x ⬝ᵥ x = z} xM := by
  classical
  let S : Set (n → ℝ) := {x : n → ℝ | x ⬝ᵥ x = z}
  let i₀ : n := Classical.arbitrary n
  let x₀ : n → ℝ := (Real.sqrt z) • Pi.single i₀ 1
  have hx₀_mem : x₀ ∈ S := by
    dsimp [S, x₀]
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have h1 : (Pi.single i₀ (1 : ℝ) : n → ℝ) ⬝ᵥ Pi.single i₀ 1 = 1 := by
      simp [dotProduct, Pi.single_apply]
    rw [h1, mul_one, ← sq, Real.sq_sqrt hz.le]
  have hcont : Continuous (fun x : n → ℝ ↦ euclidNorm (A *ᵥ x - b) ^ 2) := by
    simp only [euclidNorm_mulVec_sub_sq_rec, dotProduct, Matrix.mulVec]
    fun_prop
  obtain ⟨xm, hxm_mem, hxm_min⟩ :=
    (isCompact_sphere_dotProduct z).exists_isMinOn ⟨x₀, hx₀_mem⟩ hcont.continuousOn
  obtain ⟨xM, hxM_mem, hxM_max⟩ :=
    (isCompact_sphere_dotProduct z).exists_isMaxOn ⟨x₀, hx₀_mem⟩ hcont.continuousOn
  exact ⟨xm, xM, hxm_mem, hxM_mem, hxm_min, hxM_max⟩

/-- **Trust-region subproblem recovery (lines 515–518)**: when `0 < ‖A‖`, `0 < euclidNorm b`,
`0 < backwardErrorVal A b`, and `(wStar, lamStar)` is an optimal dual pair attaining
`t^* = backwardErrorVal A b ^ 2` with `t^* * ‖A‖^2 < lamStar` and
`(homogQuadMatrix (Aᵀ * A - lamStar • 1) (-(Aᵀ *ᵥ b)) wStar).PosSemidef`, any minimizer `x_m`
of `euclidNorm (A *ᵥ x - b) ^ 2` on the sphere `{x | x ⬝ᵥ x = z^*}` where
`z^* = backwardErrorZStar ‖A‖ (euclidNorm b) t^* lamStar` is a global minimizer of (BE). -/
theorem backwardError_trustRegion_recover {m n : Type u} [Fintype m]
    [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix m n ℝ) (hA : 0 < ‖A‖) {b : m → ℝ} (hb : 0 < euclidNorm b)
    (hval_pos : 0 < backwardErrorVal A b)
    {wStar lamStar : ℝ}
    (hgt : backwardErrorVal A b ^ 2 * ‖A‖ ^ 2 < lamStar)
    (hpsd : (Matrix.homogQuadMatrix (Aᵀ * A - lamStar • 1) (-(Aᵀ *ᵥ b)) wStar).PosSemidef)
    (ht_eq : backwardErrorVal A b ^ 2 = backwardErrorT ‖A‖ (euclidNorm b) wStar lamStar)
    {xm : n → ℝ}
    (hxm_min :
      let tStar : ℝ := backwardErrorVal A b ^ 2
      let zStar : ℝ := backwardErrorZStar ‖A‖ (euclidNorm b) tStar lamStar
      xm ⬝ᵥ xm = zStar ∧
        IsMinOn (fun x : n → ℝ ↦ euclidNorm (A *ᵥ x - b) ^ 2) {x : n → ℝ | x ⬝ᵥ x = zStar} xm) :
    backwardErrorObj A b xm = backwardErrorVal A b ∧
      ∀ x : n → ℝ, backwardErrorObj A b xm ≤ backwardErrorObj A b x := by
  let tStar : ℝ := backwardErrorVal A b ^ 2
  let zStar : ℝ := backwardErrorZStar ‖A‖ (euclidNorm b) tStar lamStar
  rcases hxm_min with ⟨hxm_norm, hxm_isMin⟩
  obtain ⟨xOpt, hxOpt_eq, hxOpt_all⟩ := backwardError_exists_minimizer A hA hb hval_pos
  obtain ⟨hxOpt_norm, hxOpt_res⟩ :=
    (backwardError_recover_core A hA hb hval_pos hgt hpsd ht_eq xOpt).mp ⟨hxOpt_eq, hxOpt_all⟩
  have hxm_le_opt : euclidNorm (A *ᵥ xm - b) ^ 2 ≤ euclidNorm (A *ᵥ xOpt - b) ^ 2 :=
    hxm_isMin hxOpt_norm
  have hopt_le_xm : backwardErrorVal A b ^ 2 ≤ backwardErrorObj A b xm ^ 2 :=
    sq_le_sq' (by linarith [backwardErrorVal_nonneg A b, backwardErrorObj_nonneg A b xm])
      (backwardErrorVal_le A b xm)
  have hopt_res_le :
      tStar * (‖A‖ * Real.sqrt zStar + euclidNorm b) ^ 2 ≤ euclidNorm (A *ᵥ xm - b) ^ 2 := by
    have h1 := (backwardError_sq_ge_iff A hb (t := tStar) xm).mp hopt_le_xm
    have h2 : euclidNorm xm = Real.sqrt zStar := by
      rw [euclidNorm_eq_sqrt_rec, hxm_norm]
    rw [h2] at h1
    linarith
  have hxm_res :
      euclidNorm (A *ᵥ xm - b) ^ 2 = tStar * (‖A‖ * Real.sqrt zStar + euclidNorm b) ^ 2 :=
    le_antisymm (hxm_le_opt.trans_eq hxOpt_res) hopt_res_le
  exact (backwardError_recover_core A hA hb hval_pos hgt hpsd ht_eq xm).mpr ⟨hxm_norm, hxm_res⟩

private lemma continuousOn_sum_finset_rec {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {S : Set ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun α : ℝ ↦ ∑ i ∈ s, f i α) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
    have h1 : (fun α : ℝ ↦ ∑ i ∈ insert a s, f i α) =
        fun α : ℝ ↦ f a α + ∑ i ∈ s, f i α := by
      ext α; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **1D spherical bisection interpolation on `{x | x ⬝ᵥ x = z}` (lines 518–525)**:
given two non-antipodal points `x_m, x_M : n → ℝ` (`x_M ≠ -x_m`) on the sphere `x ⬝ᵥ x = z`
(`0 < z`) strictly bracketing `target` (`euclidNorm (A *ᵥ x_m - b) ^ 2 < target` and
`target < euclidNorm (A *ᵥ x_M - b) ^ 2`), there exists an interior parameter `α^* ∈ (0, 1)` such
that the normalized interpolant
`x(α^*) = (Real.sqrt z / euclidNorm (x_m + α^* • (x_M - x_m))) • (x_m + α^* • (x_M - x_m))`
lies on `{x | x ⬝ᵥ x = z}` and satisfies `euclidNorm (A *ᵥ x(α^*) - b) ^ 2 = target`. -/
theorem backwardError_sphere_bisection {m n : Type u} [Fintype m]
    [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    {z target : ℝ} (hz : 0 < z)
    {xm xM : n → ℝ} (hxm_norm : xm ⬝ᵥ xm = z) (hxM_norm : xM ⬝ᵥ xM = z)
    (hne_anti : xM ≠ -xm)
    (hxm_lt : euclidNorm (A *ᵥ xm - b) ^ 2 < target)
    (hxM_gt : target < euclidNorm (A *ᵥ xM - b) ^ 2) :
    ∃ α ∈ Set.Ioo (0 : ℝ) 1,
      let d : n → ℝ := xm + α • (xM - xm)
      let xStar : n → ℝ := (Real.sqrt z / euclidNorm d) • d
      xStar ⬝ᵥ xStar = z ∧ euclidNorm (A *ᵥ xStar - b) ^ 2 = target := by
  let dir : ℝ → n → ℝ := fun α ↦ xm + α • (xM - xm)
  let curve : ℝ → n → ℝ := fun α ↦ (Real.sqrt z / euclidNorm (dir α)) • dir α
  let phi : ℝ → ℝ := fun α ↦ euclidNorm (A *ᵥ curve α - b) ^ 2
  have hsqrt_pos : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz
  have hne_seg : ∀ α ∈ Set.Icc (0 : ℝ) 1, dir α ≠ 0 := by
    intro α hα h0
    have hlin : (1 - α) • xm + α • xM = 0 := by
      have : xm + α • (xM - xm) = (1 - α) • xm + α • xM := by
        ext i; simp; ring
      rwa [← this]
    have heq_neg : α • xM = -((1 - α) • xm) := eq_neg_of_add_eq_zero_right hlin
    have hnorm_eq : |α| * Real.sqrt z = |1 - α| * Real.sqrt z := by
      have h1 : euclidNorm (α • xM) = euclidNorm (-((1 - α) • xm)) := by rw [heq_neg]
      have hneg : ∀ v : n → ℝ, euclidNorm (-v) = euclidNorm v := fun v ↦ by
        have hv : -v = (-1 : ℝ) • v := by ext i; simp
        rw [hv, euclidNorm_smul]; norm_num
      rw [hneg, euclidNorm_smul, euclidNorm_smul, euclidNorm_eq_sqrt_rec,
        euclidNorm_eq_sqrt_rec, hxm_norm, hxM_norm] at h1
      exact h1
    have habs_eq : |α| = |1 - α| := mul_right_cancel₀ hsqrt_pos.ne' hnorm_eq
    rcases hα with ⟨hα0, hα1⟩
    rw [abs_of_nonneg hα0, abs_of_nonneg (sub_nonneg.mpr hα1)] at habs_eq
    have hα_half : α = 1 / 2 := by linarith
    rw [hα_half] at hlin
    apply hne_anti
    ext i
    have hi := congrFun hlin i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Pi.neg_apply] at hi ⊢
    linarith
  have hcurve_norm : ∀ α ∈ Set.Icc (0 : ℝ) 1, curve α ⬝ᵥ curve α = z := fun α hα ↦ by
    have hd_ne : dir α ≠ 0 := hne_seg α hα
    have hd_enorm_ne : euclidNorm (dir α) ≠ 0 := (euclidNorm_eq_zero_iff (dir α)).not.mpr hd_ne
    dsimp [curve]
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← euclidNorm_sq (dir α)]
    field_simp [hd_enorm_ne]
    exact Real.sq_sqrt hz.le
  have hcurve0 : curve 0 = xm := by
    have hd0 : dir 0 = xm := by simp [dir]
    have hen_xm : euclidNorm xm = Real.sqrt z := by rw [euclidNorm_eq_sqrt_rec, hxm_norm]
    dsimp [curve]
    rw [hd0, hen_xm, div_self hsqrt_pos.ne', one_smul]
  have hcurve1 : curve 1 = xM := by
    have hd1 : dir 1 = xM := by simp [dir]
    have hen_xM : euclidNorm xM = Real.sqrt z := by rw [euclidNorm_eq_sqrt_rec, hxM_norm]
    dsimp [curve]
    rw [hd1, hen_xM, div_self hsqrt_pos.ne', one_smul]
  have hphi0 : phi 0 < target := by dsimp [phi]; rw [hcurve0]; exact hxm_lt
  have hphi1 : target < phi 1 := by dsimp [phi]; rw [hcurve1]; exact hxM_gt
  have hcont_dir : Continuous dir := by
    dsimp [dir]; fun_prop
  have hcont_enorm : Continuous (fun α : ℝ ↦ euclidNorm (dir α)) := by
    simp only [euclidNorm_eq_sqrt_rec, dotProduct]
    fun_prop
  have hcont_curve : ContinuousOn curve (Set.Icc (0 : ℝ) 1) := by
    refine continuousOn_pi.mpr fun i ↦ ?_
    dsimp [curve]
    refine ContinuousOn.mul ?_ ((continuous_apply i).comp_continuousOn hcont_dir.continuousOn)
    refine ContinuousOn.div continuousOn_const hcont_enorm.continuousOn fun α hα ↦ ?_
    exact (euclidNorm_eq_zero_iff (dir α)).not.mpr (hne_seg α hα)
  have hcont_phi : ContinuousOn phi (Set.Icc (0 : ℝ) 1) := by
    have hmul : ContinuousOn (fun α : ℝ ↦ A *ᵥ curve α - b) (Set.Icc (0 : ℝ) 1) := by
      refine ContinuousOn.sub ?_ continuousOn_const
      refine continuousOn_pi.mpr fun i ↦ ?_
      simp only [Matrix.mulVec, dotProduct]
      refine continuousOn_sum_finset_rec Finset.univ fun j _ ↦ ?_
      exact continuousOn_const.mul ((continuous_apply j).comp_continuousOn hcont_curve)
    have hsq : ContinuousOn (fun α : ℝ ↦ (A *ᵥ curve α - b) ⬝ᵥ (A *ᵥ curve α - b))
        (Set.Icc (0 : ℝ) 1) := by
      simp only [dotProduct]
      refine continuousOn_sum_finset_rec Finset.univ fun i _ ↦ ?_
      exact ((continuous_apply i).comp_continuousOn hmul).mul
        ((continuous_apply i).comp_continuousOn hmul)
    simpa only [phi, euclidNorm_sq] using hsq
  obtain ⟨α, hα, hphi_eq⟩ :=
    exists_eq_on_Icc_of_continuous zero_le_one hcont_phi (Or.inl ⟨hphi0.le, hphi1.le⟩)
  have hα_ne0 : α ≠ 0 := fun h0 ↦ by rw [h0] at hphi_eq; linarith
  have hα_ne1 : α ≠ 1 := fun h1 ↦ by rw [h1] at hphi_eq; linarith
  refine ⟨α, ⟨lt_of_le_of_ne hα.1 (Ne.symm hα_ne0), lt_of_le_of_ne hα.2 hα_ne1⟩, ?_⟩
  exact ⟨hcurve_norm α hα, hphi_eq⟩

/-! ### Counterexample for the Omitted Eq. (`\label{cf:4}`) Feasibility Bound -/

/-- **Counterexample for the omitted Eq. (`\label{cf:4}`) feasibility constraint
`bᵀ A (Aᵀ A - λ I)⁻¹ Aᵀ b < ‖b‖^2` (lines 472–479)**: for `A = [I₂; 0] : Matrix (Fin 3) (Fin 2) ℝ`
and `b = (1, 0, 1)ᵀ : Fin 3 → ℝ`, every standing assumption of Section 4.2 holds (`‖A‖ = 1 > 0`,
`‖b‖ = √2 > 0`, `backwardErrorVal A b ^ 2 = (2 - √2) / 4 > 0`, and
`Aᵀ *ᵥ b ∉ Set.range (Aᵀ * A - hAtA.minEigenvalue • 1).mulVec` with
`hAtA.minEigenvalue = 1`), yet at `lam = 3 / 5 ∈ (0, 1)` the omitted bound fails since
`(Aᵀ *ᵥ b) ⬝ᵥ (Aᵀ * A - lam • 1)⁻¹ *ᵥ (Aᵀ *ᵥ b) = 5 / 2 > 2 = euclidNorm b ^ 2`, driving the
unguarded Eq. (`\label{cf:4}`) objective `backwardErrorDualEasy A b (3 / 5)` to `-7 / 3 < 0`. -/
theorem backwardError_eq16_domain_erratum_counterexample :
    let A : Matrix (Fin 3) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i.val = j.val then (1 : ℝ) else 0
    let b : Fin 3 → ℝ := fun i ↦ if i.val = 1 then (0 : ℝ) else 1
    let hAtA : (Aᵀ * A).IsSymm := isSymm_transpose_mul_self_rect A
    ‖A‖ = 1 ∧ 0 < ‖A‖ ∧ 0 < euclidNorm b ∧ 0 < backwardErrorVal A b ∧
      backwardErrorVal A b ^ 2 = (2 - Real.sqrt 2) / 4 ∧
      hAtA.minEigenvalue = 1 ∧
      Aᵀ *ᵥ b ∈ Set.range Aᵀ.mulVec ∧
      Aᵀ *ᵥ b ∉ Set.range (Aᵀ * A - hAtA.minEigenvalue • 1).mulVec ∧
      (3 / 5 : ℝ) ∈ Set.Ioo 0 hAtA.minEigenvalue ∧
      euclidNorm b ^ 2 <
        (Aᵀ *ᵥ b) ⬝ᵥ (Aᵀ * A - (3 / 5 : ℝ) • 1)⁻¹ *ᵥ (Aᵀ *ᵥ b) ∧
      backwardErrorDualEasy A b (3 / 5) = -7 / 3 := by
  intro A b hAtA
  have hAtA_eq : Aᵀ * A = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_three]
  have hnormA : ‖A‖ = 1 := by
    have hconj : Aᴴ * A = Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [A, Matrix.mul_apply, Fin.sum_univ_three]
    have hmul : ‖A‖ * ‖A‖ = 1 := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hconj, Matrix.l2_opNorm_diagonal]
      simp [Pi.norm_def, Fin.univ_succ]
    nlinarith [norm_nonneg A]
  have hA_pos : 0 < ‖A‖ := by linarith
  have hb_sq : euclidNorm b ^ 2 = 2 := by
    rw [euclidNorm_sq]
    simp [b, dotProduct, Fin.sum_univ_three]
    norm_num
  have hb_pos : 0 < euclidNorm b := by
    have : 0 < euclidNorm b ^ 2 := by linarith
    nlinarith [euclidNorm_nonneg b]
  have hmin_eq : hAtA.minEigenvalue = 1 := by
    obtain ⟨v, hv1, heig⟩ := hAtA.exists_unit_eigenvector_minEigenvalue
    have h1 : v ⬝ᵥ (Aᵀ * A) *ᵥ v = hAtA.minEigenvalue := by
      rw [heig, dotProduct_smul, hv1, smul_eq_mul, mul_one]
    have h2 : v ⬝ᵥ (Aᵀ * A) *ᵥ v = 1 := by
      rw [hAtA_eq, Matrix.one_mulVec, hv1]
    linarith
  have hshift_zero : Aᵀ * A - hAtA.minEigenvalue • (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
    rw [hmin_eq, one_smul, hAtA_eq, sub_self]
  have h_not_range : Aᵀ *ᵥ b ∉ Set.range (Aᵀ * A - hAtA.minEigenvalue • 1).mulVec := by
    rw [hshift_zero]
    rintro ⟨v, hv⟩
    have h0 := congrFun hv 0
    simp [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0
  have hAtb : Aᵀ *ᵥ b = fun j : Fin 2 ↦ if j.val = 0 then (1 : ℝ) else 0 := by
    ext j
    fin_cases j <;> simp [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hinv_formula : ∀ lam : ℝ, lam ≠ 1 →
      (Aᵀ * A - lam • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
        Matrix.diagonal (fun _ : Fin 2 ↦ (1 - lam)⁻¹) := by
    intro lam hlam
    have hne : 1 - lam ≠ 0 := sub_ne_zero.mpr hlam.symm
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hAtA_eq, Matrix.mul_apply, Matrix.diagonal, hne]
  have hq_formula : ∀ lam : ℝ, lam ≠ 1 →
      (Aᵀ *ᵥ b) ⬝ᵥ (Aᵀ * A - lam • 1)⁻¹ *ᵥ (Aᵀ *ᵥ b) = (1 - lam)⁻¹ := by
    intro lam hlam
    rw [hinv_formula lam hlam, hAtb]
    simp [Matrix.mulVec, Matrix.diagonal, dotProduct]
  have hsqrt2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  let t₀ : ℝ := (2 - Real.sqrt 2) / 4
  have ht₀_pos : 0 < t₀ := by
    dsimp [t₀]
    nlinarith
  let lamStar : ℝ := (2 - Real.sqrt 2) / 2
  have hlamStar_pos : 0 < lamStar := by
    dsimp [lamStar]
    nlinarith
  have hlamStar_lt : lamStar < hAtA.minEigenvalue := by
    rw [hmin_eq]
    dsimp [lamStar]
    nlinarith
  have hlamStar_ne : lamStar ≠ 1 := by linarith [hmin_eq]
  have hq_star_lt : (Aᵀ *ᵥ b) ⬝ᵥ (Aᵀ * A - lamStar • 1)⁻¹ *ᵥ (Aᵀ *ᵥ b) < euclidNorm b ^ 2 := by
    rw [hq_formula lamStar hlamStar_ne, hb_sq]
    have h1 : 0 < 1 - lamStar := by dsimp [lamStar]; linarith
    rw [inv_lt_comm₀ h1 (by norm_num)]
    dsimp [lamStar]
    nlinarith
  have hT_star : backwardErrorT ‖A‖ (euclidNorm b)
      ((Aᵀ *ᵥ b) ⬝ᵥ (Aᵀ * A - lamStar • 1)⁻¹ *ᵥ (Aᵀ *ᵥ b)) lamStar = t₀ := by
    rw [hq_formula lamStar hlamStar_ne, backwardErrorT_apply, hnormA, hb_sq]
    dsimp [t₀, lamStar]
    have h1 : 2 - Real.sqrt 2 ≠ 0 := by nlinarith
    have h3 : Real.sqrt 2 - 1 ≠ 0 := by nlinarith
    have h4 :
        2 * (2 - (2 - Real.sqrt 2) - 1) + (2 - Real.sqrt 2) * (2 - (2 - Real.sqrt 2)) ≠ 0 := by
      ring_nf
      nlinarith
    field_simp [h1, h3, h4]
    nlinarith [hsqrt2]
  have hlow : ∀ x : Fin 2 → ℝ, t₀ ≤ backwardErrorObj A b x ^ 2 :=
    (backwardError_schur_easy_iff A hA_pos hb_pos h_not_range ht₀_pos).mpr
      ⟨lamStar, hlamStar_pos, hlamStar_lt, hq_star_lt, le_of_eq hT_star.symm⟩
  let x₀ : Fin 2 → ℝ := fun j ↦ if j.val = 0 then Real.sqrt 2 else 0
  have hx₀_obj_sq : backwardErrorObj A b x₀ ^ 2 = t₀ := by
    have hAx₀ : euclidNorm (A *ᵥ x₀ - b) ^ 2 = 4 - 2 * Real.sqrt 2 := by
      rw [euclidNorm_sq]
      simp [A, b, x₀, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring_nf
      nlinarith [hsqrt2]
    have hx₀_norm : euclidNorm x₀ = Real.sqrt 2 := by
      rw [euclidNorm_eq_sqrt_rec]
      have hdot : x₀ ⬝ᵥ x₀ = 2 := by
        simp [x₀, dotProduct]
      rw [hdot]
    have hb_norm : euclidNorm b = Real.sqrt 2 := by
      rw [euclidNorm_eq_sqrt_rec]
      have hdot : b ⬝ᵥ b = 2 := by
        simp [b, dotProduct, Fin.sum_univ_three]; norm_num
      rw [hdot]
    rw [backwardErrorObj_apply, div_pow, hAx₀, hnormA, hx₀_norm, hb_norm, one_mul]
    dsimp [t₀]
    have hden : (Real.sqrt 2 + Real.sqrt 2) ^ 2 = 8 := by
      ring_nf
      nlinarith [hsqrt2]
    rw [hden]
    linarith
  have hval_sq_eq : backwardErrorVal A b ^ 2 = t₀ := by
    refine le_antisymm ?_ ?_
    · have hle : backwardErrorVal A b ≤ backwardErrorObj A b x₀ := backwardErrorVal_le A b x₀
      have h1 := sq_le_sq'
        (by linarith [backwardErrorVal_nonneg A b, backwardErrorObj_nonneg A b x₀]) hle
      linarith
    · have hsqrt_le : ∀ x : Fin 2 → ℝ, Real.sqrt t₀ ≤ backwardErrorObj A b x := fun x ↦ by
        have h1 := Real.sqrt_le_sqrt (hlow x)
        rwa [Real.sqrt_sq (backwardErrorObj_nonneg A b x)] at h1
      have h2 : Real.sqrt t₀ ≤ backwardErrorVal A b := le_backwardErrorVal A b hsqrt_le
      have h3 := sq_le_sq' (by linarith [Real.sqrt_nonneg t₀]) h2
      rwa [Real.sq_sqrt ht₀_pos.le] at h3
  have hval_pos : 0 < backwardErrorVal A b := by
    by_contra hle
    push Not at hle
    have hv0 : backwardErrorVal A b = 0 := le_antisymm hle (backwardErrorVal_nonneg A b)
    rw [hv0] at hval_sq_eq
    linarith
  have hq_three_fifths :
      (Aᵀ *ᵥ b) ⬝ᵥ (Aᵀ * A - (3 / 5 : ℝ) • 1)⁻¹ *ᵥ (Aᵀ *ᵥ b) = 5 / 2 := by
    rw [hq_formula (3 / 5 : ℝ) (by norm_num)]
    norm_num
  have hdual_three_fifths : backwardErrorDualEasy A b (3 / 5) = -7 / 3 := by
    rw [backwardErrorDualEasy_apply, hq_three_fifths, hnormA, hb_sq]
    norm_num
  refine ⟨hnormA, hA_pos, hb_pos, hval_pos, hval_sq_eq, hmin_eq, ⟨b, rfl⟩, h_not_range, ?_, ?_,
    hdual_three_fifths⟩
  · rw [hmin_eq, Set.mem_Ioo]
    norm_num
  · rw [hq_three_fifths, hb_sq]
    norm_num

end Papers.arxiv_2109_03001

end
