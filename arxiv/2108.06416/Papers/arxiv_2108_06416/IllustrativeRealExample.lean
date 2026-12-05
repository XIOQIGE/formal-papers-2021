module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Castañeda, Ignacio Huerta, Gonzalo
   Robledo, "An application of a nonuniform global stability problem to the study of
   parametrized polynomial automorphisms", arXiv:2108.06416 (v8),
   https://arxiv.org/abs/2108.06416. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06416.Defs
public import Papers.arxiv_2108_06416.PolynomialAutomorphisms

import Papers.arxiv_2108_06416.CubicPolynomialMaps
import Papers.arxiv_2108_06416.KarafyllisStability

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases

/-!
# Four-Dimensional Real Illustrative Cubic Example and Remark 12 (`arXiv:2108.06416v8` §4.2)

Formalization of `arXiv:2108.06416v8` §4.2 (`main.tex:1223–1380`): `\eqref{ejemploM}`, Jacobian
`\eqref{JH}`, operator norm (`line 1295`), `(H2)`/`(H3)`, `(G1)`–`(G3*)`, polynomial invertibility,
sign mismatch with `N_t`, and Remark 12 (refutation + repaired stability). Standard Lean axioms.

## Main declarations

* `ejemploMH`, `ejemploM`, `ejemploMa`, `ejemploMb`, `ejemploMJacMat`,
  `continuous_uncurry_ejemploM`, `contDiff_ejemploM`, `fderiv_ejemploMH_eq`, `fderiv_ejemploM_eq`,
  `sq_ejemploMJacMat`, `isNilpotent_ejemploMJacMat`, `norm_fderiv_ejemploMH_eq`.
* `ejemploM_h2`, `ejemploM_h3_of_lt_one`, `ejemploM_h3_fails_at_eps_two`,
  `satisfiesG1_ejemploM`, `satisfiesG2_ejemploM`, `satisfiesG3Star_ejemploM`, `ejemploMInv`,
  `bijective_ejemploM`, `hasPolyInverse_ejemploMPoly`, `ejemploM_ne_realify_ejemploN_witness`.
* `ejemploM_sum_zero_two`, `ejemploM_sum_one_three`, `ejemploM_decoupled_derivs`,
  `remark12_coordinatewise_bound_counterexample`, `ejemploMShiftSol`, `ejemploMGain`,
  `isShiftForwardComplete_ejemploM`, `isGUAS_shiftDiffField_ejemploM`, `isGUAS_ejemploM`,
  `satisfiesBNNMYC_shiftDiffField_ejemploM`, `satisfiesBNNMYC_ejemploM`.

## Source correspondence

* `main.tex` (`arXiv:2108.06416v8`, §4.2, lines 1223–1380).

## Formalization Notes

* `main.tex:1224, 1328–1330` pairs `\eqref{ejemploM}` with `N_t` whose signs differ from
  `Re((X+Y)³)`/`Im((X+Y)³)` (`ejemploM_ne_realify_ejemploN_witness`).
* `main.tex:1306–1308` gives `(H3)` for `0 < ε < 1`, failing at `ε = 2`.
* Remark 12 (`main.tex:1362, 1377, 1379`) coordinatewise Gronwall bounds fail at `x₀ = 0, z₀ ≠ 0`
  (`remark12_coordinatewise_bound_counterexample`), repaired via `ejemploMGain`.
-/

public section

namespace Papers.arxiv_2108_06416

open Filter Function MeasureTheory Matrix MvPolynomial Set
open scoped NNReal Topology

local notation "Euc " n:arg => EuclideanSpace ℝ (Fin n)
local notation "CEuc " n:arg => EuclideanSpace ℂ (Fin n)
local notation "Op " n:arg => EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)

/-! ### 1. Definitions, Regularity, Jacobian `\eqref{JH}`, and Operator Norm -/

section MapAndJacobian

/-- Cubic perturbation `H(t, u)` of `\eqref{ejemploM}` (`main.tex:1228–1235`). -/
noncomputable def ejemploMH (t : ℝ) (u : Euc 4) : Euc 4 :=
  let e := Real.exp (-t)
  WithLp.toLp 2 ![-e * (3 * (u 3 + u 1) ^ 2 * (u 0 + u 2) + (u 0 + u 2) ^ 3),
    -e * (3 * (u 0 + u 2) ^ 2 * (u 3 + u 1) + (u 3 + u 1) ^ 3),
    e * (3 * (u 3 + u 1) ^ 2 * (u 0 + u 2) + (u 0 + u 2) ^ 3),
    e * (3 * (u 0 + u 2) ^ 2 * (u 3 + u 1) + (u 3 + u 1) ^ 3)]

theorem ejemploMH_def (t : ℝ) (u : Euc 4) : ejemploMH t u = WithLp.toLp 2
    ![-Real.exp (-t) * (3 * (u 3 + u 1) ^ 2 * (u 0 + u 2) + (u 0 + u 2) ^ 3),
      -Real.exp (-t) * (3 * (u 0 + u 2) ^ 2 * (u 3 + u 1) + (u 3 + u 1) ^ 3),
      Real.exp (-t) * (3 * (u 3 + u 1) ^ 2 * (u 0 + u 2) + (u 0 + u 2) ^ 3),
      Real.exp (-t) * (3 * (u 0 + u 2) ^ 2 * (u 3 + u 1) + (u 3 + u 1) ^ 3)] := by rfl

@[simp, grind =] theorem ejemploMH_apply_zero (t : ℝ) (u : Euc 4) : ejemploMH t u 0 =
    -Real.exp (-t) * (3 * (u 3 + u 1) ^ 2 * (u 0 + u 2) + (u 0 + u 2) ^ 3) := by rfl

@[simp, grind =] theorem ejemploMH_apply_one (t : ℝ) (u : Euc 4) : ejemploMH t u 1 =
    -Real.exp (-t) * (3 * (u 0 + u 2) ^ 2 * (u 3 + u 1) + (u 3 + u 1) ^ 3) := by rfl

@[simp, grind =] theorem ejemploMH_apply_two (t : ℝ) (u : Euc 4) : ejemploMH t u 2 =
    Real.exp (-t) * (3 * (u 3 + u 1) ^ 2 * (u 0 + u 2) + (u 0 + u 2) ^ 3) := by rfl

@[simp, grind =] theorem ejemploMH_apply_three (t : ℝ) (u : Euc 4) : ejemploMH t u 3 =
    Real.exp (-t) * (3 * (u 0 + u 2) ^ 2 * (u 3 + u 1) + (u 3 + u 1) ^ 3) := by rfl

/-- Shifted 4D real map `M(λ, t, u) = λ u + H(t, u)` (`\eqref{ejemploM}`, `main.tex:1228–1235`).
-/
noncomputable def ejemploM (lam t : ℝ) (u : Euc 4) : Euc 4 := lam • u + ejemploMH t u

theorem ejemploM_def (lam t : ℝ) (u : Euc 4) :
    ejemploM lam t u = lam • u + ejemploMH t u := by rfl

@[simp, grind =] theorem ejemploM_apply (lam t : ℝ) (u : Euc 4) :
    ejemploM lam t u = lam • u + ejemploMH t u := by rfl

/-- Quadratic coefficient `a(u) = (u 3 + u 1)² + (u 0 + u 2)²` in `\eqref{JH}`. -/
def ejemploMa (u : Euc 4) : ℝ := (u 3 + u 1) ^ 2 + (u 0 + u 2) ^ 2

theorem ejemploMa_def (u : Euc 4) : ejemploMa u = (u 3 + u 1) ^ 2 + (u 0 + u 2) ^ 2 := by rfl

@[simp, grind =] theorem ejemploMa_apply (u : Euc 4) :
    ejemploMa u = (u 3 + u 1) ^ 2 + (u 0 + u 2) ^ 2 := by rfl

/-- Quadratic coefficient `b(u) = 2 (u 3 + u 1) (u 0 + u 2)` in `\eqref{JH}`. -/
def ejemploMb (u : Euc 4) : ℝ := 2 * (u 3 + u 1) * (u 0 + u 2)

theorem ejemploMb_def (u : Euc 4) : ejemploMb u = 2 * (u 3 + u 1) * (u 0 + u 2) := by rfl

@[simp, grind =] theorem ejemploMb_apply (u : Euc 4) :
    ejemploMb u = 2 * (u 3 + u 1) * (u 0 + u 2) := by rfl

/-- Explicit `4 × 4` Jacobian matrix `JH(t, u)` (`\eqref{JH}`, `main.tex:1266–1277`). -/
noncomputable def ejemploMJacMat (t : ℝ) (u : Euc 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  let a := ejemploMa u; let b := ejemploMb u
  (3 * Real.exp (-t)) • !![-a, -b, -a, -b; -b, -a, -b, -a; a, b, a, b; b, a, b, a]

theorem ejemploMJacMat_def (t : ℝ) (u : Euc 4) : ejemploMJacMat t u = (3 * Real.exp (-t)) •
    !![-ejemploMa u, -ejemploMb u, -ejemploMa u, -ejemploMb u;
      -ejemploMb u, -ejemploMa u, -ejemploMb u, -ejemploMa u;
      ejemploMa u, ejemploMb u, ejemploMa u, ejemploMb u;
      ejemploMb u, ejemploMa u, ejemploMb u, ejemploMa u] := by rfl

private lemma norm_sq_euc4 (u : Euc 4) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp only [Real.norm_eq_abs, sq_abs]

private lemma contDiff_ejemploMH (t : ℝ) : ContDiff ℝ ⊤ (ejemploMH t) := by
  change ContDiff ℝ ⊤ ((EuclideanSpace.equiv (Fin 4) ℝ).symm ∘ fun u (i : Fin 4) ↦ ejemploMH t u i)
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
  have hcoord (j : Fin 4) : ContDiff ℝ ⊤ (fun u : Euc 4 ↦ u j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) j).contDiff
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
    simp only [ejemploMH_apply_zero, ejemploMH_apply_one, ejemploMH_apply_two,
      ejemploMH_apply_three] <;> fun_prop

/-- Joint continuity `(t, u) ↦ ejemploM lam t u` on `ℝ × ℝ⁴` (`(i)`). -/
theorem continuous_uncurry_ejemploM (lam : ℝ) : Continuous (Function.uncurry (ejemploM lam)) := by
  have hMH : Continuous (Function.uncurry ejemploMH) := by
    change Continuous ((EuclideanSpace.equiv (Fin 4) ℝ).symm ∘
      fun q : ℝ × Euc 4 ↦ fun i : Fin 4 ↦ ejemploMH q.1 q.2 i)
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi_iff.mpr fun i ↦ ?_)
    have hc (j : Fin 4) : Continuous (fun q : ℝ × Euc 4 ↦ q.2 j) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) j).continuous.comp continuous_snd
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      simp only [ejemploMH_apply_zero, ejemploMH_apply_one, ejemploMH_apply_two,
        ejemploMH_apply_three] <;> fun_prop
  exact (continuous_snd.const_smul lam).add hMH |>.congr fun _ ↦ rfl

/-- Smoothness (`ContDiff ℝ ⊤`) of `u ↦ ejemploM lam t u` for fixed `lam, t : ℝ`. -/
theorem contDiff_ejemploM (lam t : ℝ) : ContDiff ℝ ⊤ (ejemploM lam t) :=
  (contDiff_id.const_smul lam).add (contDiff_ejemploMH t)

private lemma hasFDerivAt_ejemploMH_pair (j₀ j₁ j₂ j₃ : Fin 4) (u : Euc 4) :
    let p : Euc 4 → ℝ := fun v ↦ v j₀ + v j₂; let q : Euc 4 → ℝ := fun v ↦ v j₃ + v j₁
    let pr (k : Fin 4) : Euc 4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) k
    HasFDerivAt (fun v : Euc 4 ↦ 3 * q v ^ 2 * p v + p v ^ 3)
      ((3 * (q u ^ 2 + p u ^ 2)) • (pr j₀ + pr j₂) + (6 * q u * p u) • (pr j₃ + pr j₁)) u := by
  intro p q pr
  have hp : HasFDerivAt p (pr j₀ + pr j₂) u := (pr j₀).hasFDerivAt.add (pr j₂).hasFDerivAt
  have hq : HasFDerivAt q (pr j₃ + pr j₁) u := (pr j₃).hasFDerivAt.add (pr j₁).hasFDerivAt
  refine ((((hq.pow 2).const_mul 3).mul hp).add (hp.pow 3)).congr_fderiv ?_
  ext1 v; simp only [add_apply, smul_apply, smul_eq_mul, pr]; ring

/-- Exact Fréchet derivative of `ejemploMH t` at `u` (`\eqref{JH}`, `main.tex:1266–1277`). -/
theorem fderiv_ejemploMH_eq (t : ℝ) (u : Euc 4) :
    fderiv ℝ (ejemploMH t) u = matrixToEuclideanCLM (ejemploMJacMat t u) := by
  let L := matrixToEuclideanCLM (ejemploMJacMat t u)
  let p02 := hasFDerivAt_ejemploMH_pair 0 1 2 3 u; let p13 := hasFDerivAt_ejemploMH_pair 3 2 1 0 u
  have hf_pi : HasFDerivAt (fun v : Euc 4 ↦ fun i : Fin 4 ↦ ejemploMH t v i)
      (ContinuousLinearMap.pi fun i ↦
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) i).toContinuousLinearMap.comp L) u := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    have hchk (d : Euc 4 →L[ℝ] ℝ) (s : ℝ) (j : Fin 4)
        (h : ∀ v : Euc 4, s * d v = (ejemploMJacMat t u).mulVec v.ofLp j) :
        s • d = (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) j).toContinuousLinearMap.comp L := by
      ext1 v; change s * d v = L v j; rw [h v, matrixToEuclideanCLM_apply]; rfl
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · exact (p02.const_mul (-Real.exp (-t))).congr_fderiv (hchk _ _ 0 fun v ↦ by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, ejemploMJacMat]; ring)
    · exact (p13.const_mul (-Real.exp (-t))).congr_fderiv (hchk _ _ 1 fun v ↦ by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, ejemploMJacMat]; ring)
    · exact (p02.const_mul (Real.exp (-t))).congr_fderiv (hchk _ _ 2 fun v ↦ by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, ejemploMJacMat]; ring)
    · exact (p13.const_mul (Real.exp (-t))).congr_fderiv (hchk _ _ 3 fun v ↦ by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, ejemploMJacMat]; ring)
  exact ((EuclideanSpace.equiv (Fin 4) ℝ).symm.hasFDerivAt.comp u hf_pi).fderiv.trans
    (by ext1 v; ext i; rfl)

/-- Exact Fréchet derivative of `ejemploM lam t` at `u`. -/
theorem fderiv_ejemploM_eq (lam t : ℝ) (u : Euc 4) :
    fderiv ℝ (ejemploM lam t) u =
      lam • ContinuousLinearMap.id ℝ (Euc 4) + matrixToEuclideanCLM (ejemploMJacMat t u) := by
  have h1 : HasFDerivAt (fun v : Euc 4 ↦ lam • v)
      (lam • ContinuousLinearMap.id ℝ (Euc 4)) u := (hasFDerivAt_id u).const_smul lam
  have h2 : HasFDerivAt (ejemploMH t) (matrixToEuclideanCLM (ejemploMJacMat t u)) u :=
    fderiv_ejemploMH_eq t u ▸
      ((contDiff_ejemploMH t).differentiable (by simp)).differentiableAt.hasFDerivAt
  rw [show ejemploM lam t = (fun v : Euc 4 ↦ lam • v) + ejemploMH t from
    funext (ejemploM_apply lam t), (h1.add h2).fderiv]

/-- Square-zero nilpotency of `ejemploMJacMat t u` (`(ii)`, `main.tex:1290`). -/
theorem sq_ejemploMJacMat (t : ℝ) (u : Euc 4) : (ejemploMJacMat t u) ^ 2 = 0 := by
  rw [ejemploMJacMat_def, smul_pow]
  have h0 : (!![-ejemploMa u, -ejemploMb u, -ejemploMa u, -ejemploMb u;
      -ejemploMb u, -ejemploMa u, -ejemploMb u, -ejemploMa u;
      ejemploMa u, ejemploMb u, ejemploMa u, ejemploMb u;
      ejemploMb u, ejemploMa u, ejemploMb u, ejemploMa u] : Matrix (Fin 4) (Fin 4) ℝ) ^ 2 = 0 := by
    rw [sq]; ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  rw [h0, smul_zero]

/-- Nilpotency of `ejemploMJacMat t u` for all `t : ℝ` and `u : Euc 4` (`(ii)`). -/
theorem isNilpotent_ejemploMJacMat (t : ℝ) (u : Euc 4) : IsNilpotent (ejemploMJacMat t u) :=
  ⟨2, sq_ejemploMJacMat t u⟩

/-- Exact Euclidean operator norm of `JH(t, u)` (`main.tex:1295`). -/
theorem norm_fderiv_ejemploMH_eq (t : ℝ) (u : Euc 4) : ‖fderiv ℝ (ejemploMH t) u‖ =
    6 * Real.exp (-t) * max |ejemploMa u + ejemploMb u| |ejemploMa u - ejemploMb u| := by
  rw [fderiv_ejemploMH_eq]
  let L := matrixToEuclideanCLM (ejemploMJacMat t u)
  let e := Real.exp (-t); let a := ejemploMa u; let b := ejemploMb u; let M := max |a + b| |a - b|
  have he : 0 ≤ e := Real.exp_nonneg _; have hM : 0 ≤ M := le_max_of_le_left (abs_nonneg _)
  have hL_sq (v : Euc 4) : ‖L v‖ ^ 2 = 9 * e ^ 2 *
      ((a + b) ^ 2 * ((v 0 + v 2) + (v 1 + v 3)) ^ 2 +
        (a - b) ^ 2 * ((v 0 + v 2) - (v 1 + v 3)) ^ 2) := by
    have hr (i : Fin 4) : L v i = (ejemploMJacMat t u).mulVec v.ofLp i := by
      change (matrixToEuclideanCLM (ejemploMJacMat t u) v) i = _; rw [matrixToEuclideanCLM_apply]
      rfl
    have h02 : L v 0 = -3 * e * (a * (v 0 + v 2) + b * (v 1 + v 3)) ∧ L v 2 = -L v 0 := by
      simp [hr, Matrix.mulVec, dotProduct, Fin.sum_univ_four, ejemploMJacMat, e, a, b]
      constructor <;> ring
    have h13 : L v 1 = -3 * e * (b * (v 0 + v 2) + a * (v 1 + v 3)) ∧ L v 3 = -L v 1 := by
      simp [hr, Matrix.mulVec, dotProduct, Fin.sum_univ_four, ejemploMJacMat, e, a, b]
      constructor <;> ring
    rw [norm_sq_euc4, h02.2, h13.2, h02.1, h13.1]; ring
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound L (by positivity) fun v ↦ ?_) ?_
  · rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), hL_sq v]
    let p₁ := (v 0 + v 2) + (v 1 + v 3); let p₂ := (v 0 + v 2) - (v 1 + v 3)
    have hp_le : p₁ ^ 2 + p₂ ^ 2 ≤ 4 * ‖v‖ ^ 2 := by
      rw [norm_sq_euc4 v]; dsimp only [p₁, p₂]; nlinarith [sq_nonneg (v 0 - v 2), sq_nonneg (v 1 -
        v 3)]
    have haM : (a + b) ^ 2 ≤ M ^ 2 :=
      (sq_abs (a + b)) ▸ pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
    have hbM : (a - b) ^ 2 ≤ M ^ 2 :=
      (sq_abs (a - b)) ▸ pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
    calc 9 * e ^ 2 * ((a + b) ^ 2 * p₁ ^ 2 + (a - b) ^ 2 * p₂ ^ 2)
        ≤ 9 * e ^ 2 * (M ^ 2 * p₁ ^ 2 + M ^ 2 * p₂ ^ 2) := by gcongr
      _ ≤ 9 * e ^ 2 * (M ^ 2 * (4 * ‖v‖ ^ 2)) := by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hp_le (sq_nonneg M)) (by positivity)
      _ = (6 * e * M * ‖v‖) ^ 2 := by ring
  · rw [mul_max_of_nonneg _ _ (by positivity)]
    have htest (v : Euc 4) (s : ℝ) (hv : ‖v‖ = 2) (hLv : ‖L v‖ = 12 * e * s) :
        6 * e * s ≤ ‖L‖ := by have h := L.le_opNorm v; rw [hv, hLv] at h; linarith
    refine max_le (htest (WithLp.toLp 2 ![1, 1, 1, 1]) |a + b| ?_ ?_)
      (htest (WithLp.toLp 2 ![1, -1, 1, -1]) |a - b| ?_ ?_)
    · rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), norm_sq_euc4]; norm_num
    · rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), hL_sq, mul_pow, mul_pow, sq_abs]
      norm_num; ring
    · rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), norm_sq_euc4]; norm_num
    · rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), hL_sq, mul_pow, mul_pow, sq_abs]
      norm_num; ring

end MapAndJacobian

/-! ### 2. Conditions `H2)`, `H3)`, `(G2)`, `(G3*)`, and Polynomial Invertibility -/

section HypothesesAndInverse

/-- Cubic norm estimate and `H2)` boundedness `Real.exp (-t) ≤ 1` for `t ≥ 0` (`main.tex:1290`). -/
theorem ejemploM_h2 : ContinuousOn (fun t : ℝ ↦ Real.exp (-t)) (Ici 0) ∧
    (∀ t : ℝ, 0 ≤ t → Real.exp (-t) ≤ 1) ∧
    (∀ (t : ℝ) (u : Euc 4), ‖ejemploMH t u‖ ≤ 8 * Real.exp (-t) * ‖u‖ ^ 3) := by
  refine ⟨(Real.continuous_exp.comp continuous_neg).continuousOn,
    fun t ht ↦ Real.exp_le_one_iff.mpr (by linarith), fun t u ↦ ?_⟩
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), norm_sq_euc4]
  let r₀ := u 0 + u 2; let r₁ := u 3 + u 1
  have hsq : ejemploMH t u 0 ^ 2 + ejemploMH t u 1 ^ 2 + ejemploMH t u 2 ^ 2 +
      ejemploMH t u 3 ^ 2 = Real.exp (-t) ^ 2 * ((r₀ + r₁) ^ 6 + (r₀ - r₁) ^ 6) := by
    simp only [ejemploMH_apply_zero, ejemploMH_apply_one, ejemploMH_apply_two,
      ejemploMH_apply_three]; dsimp only [r₀, r₁]; ring
  have hsum_sq : (r₀ + r₁) ^ 2 + (r₀ - r₁) ^ 2 ≤ 4 * ‖u‖ ^ 2 := by
    rw [norm_sq_euc4 u]; dsimp only [r₀, r₁]; nlinarith [sq_nonneg (u 0 - u 2), sq_nonneg (u 3 -
      u 1)]
  have hp6 : (r₀ + r₁) ^ 6 + (r₀ - r₁) ^ 6 ≤ 64 * ‖u‖ ^ 6 := by
    have hcube := pow_le_pow_left₀ (by positivity) hsum_sq 3
    nlinarith [show 0 ≤ 3 * (r₀ + r₁) ^ 2 * (r₀ - r₁) ^ 2 * ((r₀ + r₁) ^ 2 + (r₀ - r₁) ^ 2) by
      positivity]
  rw [hsq]; exact (mul_le_mul_of_nonneg_left hp6 (sq_nonneg _)).trans_eq (by ring)

private lemma norm_fderiv_ejemploMH_le_24 (t : ℝ) (u : Euc 4) :
    ‖fderiv ℝ (ejemploMH t) u‖ ≤ 24 * ‖u‖ ^ 2 * Real.exp (-t) := by
  have h4 (x₀ x₁ x₂ x₃ : ℝ) : (x₀ + x₁ + x₂ + x₃) ^ 2 ≤ 4 * (x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2) :=
    by nlinarith [sq_nonneg (x₀ - x₁), sq_nonneg (x₀ - x₂), sq_nonneg (x₀ - x₃),
      sq_nonneg (x₁ - x₂), sq_nonneg (x₁ - x₃), sq_nonneg (x₂ - x₃)]
  have hap : |ejemploMa u + ejemploMb u| ≤ 4 * ‖u‖ ^ 2 := by
    rw [ejemploMa_apply, ejemploMb_apply, norm_sq_euc4,
      show (u 3 + u 1) ^ 2 + (u 0 + u 2) ^ 2 + 2 * (u 3 + u 1) * (u 0 + u 2) =
        (u 0 + u 1 + u 2 + u 3) ^ 2 by ring, abs_of_nonneg (sq_nonneg _)]
    exact h4 _ _ _ _
  have ham : |ejemploMa u - ejemploMb u| ≤ 4 * ‖u‖ ^ 2 := by
    rw [ejemploMa_apply, ejemploMb_apply, norm_sq_euc4,
      show (u 3 + u 1) ^ 2 + (u 0 + u 2) ^ 2 - 2 * (u 3 + u 1) * (u 0 + u 2) =
        (-u 0 + u 1 + -u 2 + u 3) ^ 2 by ring, abs_of_nonneg (sq_nonneg _)]
    simpa only [neg_sq] using h4 (-u 0) (u 1) (-u 2) (u 3)
  rw [norm_fderiv_ejemploMH_eq]
  exact (mul_le_mul_of_nonneg_left (max_le hap ham) (by positivity)).trans_eq (by ring)

/-- Verification of `H3)` (`main.tex:1306–1308`) for every `0 < ε < 1` when `lam < 0`. -/
theorem ejemploM_h3_of_lt_one {lam ε : ℝ} (hlam : lam < 0) (_ : 0 < ε) (hε1 : ε < 1) :
    ∀ ω : ℝ → Euc 4, IsBoundedPiecewiseContinuous ω →
      ∃ T_ω δ : ℝ, δ < -lam ∧ ∀ t : ℝ, 0 ≤ t → T_ω ≤ t →
        ‖fderiv ℝ (ejemploMH t) (ω t)‖ ≤ δ * Real.exp (-ε * t) := by
  intro ω hω; obtain ⟨_, B, hB⟩ := isBoundedPiecewiseContinuous_iff.mp hω
  let B₀ := max B 0; let M := 24 * B₀ ^ 2 + 1; let δ := (-lam) / 2
  have hM : 0 < M := by positivity
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have h1e : 0 < 1 - ε := sub_pos.mpr hε1
  refine ⟨(1 - ε)⁻¹ * Real.log (M / δ), δ, by dsimp only [δ]; linarith, fun t ht0 htT ↦ ?_⟩
  have hω_le : ‖ω t‖ ≤ B₀ := (hB t ht0).trans (le_max_left B 0)
  have hsq : 24 * ‖ω t‖ ^ 2 ≤ 24 * B₀ ^ 2 := by gcongr
  have hnorm_le : ‖fderiv ℝ (ejemploMH t) (ω t)‖ ≤ M * Real.exp (-t) :=
    (norm_fderiv_ejemploMH_le_24 t (ω t)).trans
      (mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) (Real.exp_nonneg _))
  have hexp : M / δ ≤ Real.exp ((1 - ε) * t) := by
    rw [← Real.exp_log (div_pos hM hδ)]
    exact Real.exp_le_exp.mpr ((show Real.log (M / δ) = (1 - ε) * ((1 - ε)⁻¹ * Real.log (M / δ))
      by field_simp [h1e.ne']).symm ▸ mul_le_mul_of_nonneg_left htT h1e.le)
  have hM_le : M ≤ δ * Real.exp ((1 - ε) * t) := ((div_le_iff₀ hδ).mp hexp).trans_eq (mul_comm _ _)
  calc ‖fderiv ℝ (ejemploMH t) (ω t)‖ ≤ M * Real.exp (-t) := hnorm_le
    _ ≤ (δ * Real.exp ((1 - ε) * t)) * Real.exp (-t) :=
        mul_le_mul_of_nonneg_right hM_le (Real.exp_nonneg _)
    _ = δ * Real.exp (-ε * t) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Failure of `H3)` at `ε = 2` (`main.tex:1306–1308`) along `ω ≡ (1, 0, 0, 0)`. -/
theorem ejemploM_h3_fails_at_eps_two (lam : ℝ) :
    ¬ (∀ ω : ℝ → Euc 4, IsBoundedPiecewiseContinuous ω →
      ∃ T_ω δ : ℝ, δ < -lam ∧ ∀ t : ℝ, 0 ≤ t → T_ω ≤ t →
        ‖fderiv ℝ (ejemploMH t) (ω t)‖ ≤ δ * Real.exp (-2 * t)) := by
  intro h; let v₀ : Euc 4 := WithLp.toLp 2 ![1, 0, 0, 0]
  have hω : IsBoundedPiecewiseContinuous (fun _ : ℝ ↦ v₀) :=
    isBoundedPiecewiseContinuous_iff.mpr ⟨isPiecewiseContinuousOnIci_iff.mpr fun _ _ ↦
      ⟨⟨‖v₀‖, by rintro _ ⟨_, _, rfl⟩; rfl⟩, ∅, continuousOn_const⟩, ‖v₀‖, fun _ _ ↦ le_rfl⟩
  obtain ⟨T_ω, δ, _, hbound⟩ := h (fun _ ↦ v₀) hω
  let t := max 0 (max T_ω (|δ| + 1))
  have hbt := hbound t (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
  have hnorm : ‖fderiv ℝ (ejemploMH t) v₀‖ = 6 * Real.exp (-t) := by
    rw [norm_fderiv_ejemploMH_eq]; simp [v₀]
  rw [hnorm] at hbt
  have hmul := mul_le_mul_of_nonneg_right hbt (Real.exp_nonneg (2 * t))
  rw [mul_assoc, ← Real.exp_add, show -t + 2 * t = t by ring, mul_assoc, ← Real.exp_add,
    show -2 * t + 2 * t = 0 by ring, Real.exp_zero, mul_one] at hmul
  have ht_ge : |δ| + 1 ≤ t := (le_max_right T_ω _).trans (le_max_right 0 _)
  nlinarith [Real.add_one_le_exp t, le_abs_self δ, abs_nonneg δ]

private lemma continuous_ejemploMJacMat : Continuous (fun q : ℝ × Euc 4 ↦ ejemploMJacMat q.1 q.2) :=
  by
  have hc (k : Fin 4) : Continuous (fun q : ℝ × Euc 4 ↦ q.2 k) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) k).continuous.comp continuous_snd
  refine continuous_pi_iff.mpr fun i ↦ continuous_pi_iff.mpr fun j ↦ ?_
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
  rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
    simp only [ejemploMJacMat, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, smul_eq_mul, ejemploMa, ejemploMb] <;> fun_prop

private lemma continuous_fderiv_ejemploM (lam : ℝ) :
    Continuous (fun q : ℝ × Euc 4 ↦ fderiv ℝ (ejemploM lam q.1) q.2) :=
  (continuous_const.add (matrixToEuclideanCLM.toLinearMap.continuous_of_finiteDimensional.comp
    continuous_ejemploMJacMat)).congr fun q ↦ (fderiv_ejemploM_eq lam q.1 q.2).symm

private lemma integral_exp_neg_le_one {a b : ℝ} (ha : 0 ≤ a) (_ : a ≤ b) :
    ∫ τ in a..b, Real.exp (-τ) ≤ 1 := by
  have hd : ∀ τ ∈ uIcc a b, HasDerivAt (fun s : ℝ ↦ -Real.exp (-s)) (Real.exp (-τ)) τ :=
    fun τ _ ↦ ((hasDerivAt_id τ).neg.exp.neg).congr_deriv (by simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun τ : ℝ ↦ Real.exp (-τ)).intervalIntegrable a b)]
  linarith [Real.exp_le_one_iff.mpr (by linarith : -a ≤ 0), Real.exp_nonneg (-b)]

/-- Origin equilibrium condition `(G2)` for `ejemploM lam`. -/
theorem satisfiesG2_ejemploM (lam : ℝ) : SatisfiesG2 (ejemploM lam) :=
  satisfiesG2_iff.mpr fun t _ ↦ by ext i; fin_cases i <;> simp [ejemploM_apply]

/-- Condition `(G3*)` holds for `ejemploM lam` whenever `lam < 0`. -/
theorem satisfiesG3Star_ejemploM {lam : ℝ} (hlam : lam < 0) : SatisfiesG3Star (ejemploM lam) := by
  rw [satisfiesG3Star_iff]; intro ω hω μ hμ_spec; by_contra hμ_lt
  have hμ_nonneg : 0 ≤ μ := not_lt.mp hμ_lt
  obtain ⟨_, B, hB⟩ := isBoundedPiecewiseContinuous_iff.mp hω
  let M := 24 * (max B 0) ^ 2; have hM : 0 ≤ M := by positivity
  let A₀ : ℝ → Op 4 := fun _ ↦ lam • ContinuousLinearMap.id ℝ (Euc 4)
  let B_op : ℝ → Op 4 := fun t ↦ matrixToEuclideanCLM (ejemploMJacMat t (ω t))
  let A : ℝ → Op 4 := fun t ↦ A₀ t + B_op t
  have hA_eq : (fun t ↦ fderiv ℝ (ejemploM lam t) (ω t)) = A :=
    funext fun t ↦ fderiv_ejemploM_eq lam t (ω t)
  rw [hA_eq] at hμ_spec
  have hA_loc : LocallyIntegrableOn A (Ici 0) volume := hA_eq ▸
    locallyIntegrableOn_comp_piecewiseContinuous (continuous_fderiv_ejemploM lam).continuousOn
      hω.isPiecewiseContinuousOnIci
  have hA₀ : LocallyIntegrableOn A₀ (Ici 0) volume := locallyIntegrableOn_const _
  have hB_loc : LocallyIntegrableOn B_op (Ici 0) volume :=
    locallyIntegrableOn_comp_piecewiseContinuous
      (matrixToEuclideanCLM.toLinearMap.continuous_of_finiteDimensional.comp
        continuous_ejemploMJacMat).continuousOn hω.isPiecewiseContinuousOnIci
  have hB_bnd (t : ℝ) (ht : 0 ≤ t) : ‖B_op t‖ ≤ M * Real.exp (-t) := by
    rw [show B_op t = fderiv ℝ (ejemploMH t) (ω t) from (fderiv_ejemploMH_eq t (ω t)).symm]
    exact (norm_fderiv_ejemploMH_le_24 t (ω t)).trans (mul_le_mul_of_nonneg_right
      (by have : ‖ω t‖ ≤ max B 0 := (hB t ht).trans (le_max_left B 0); dsimp only [M]; gcongr)
      (Real.exp_nonneg _))
  have hnorm_A (t s : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
      ‖linEvol A t s‖ ≤ Real.exp M * Real.exp (lam * (t - s)) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    let u : ℝ → ℝ := fun r ↦ Real.exp (-lam * (r - s)) * ‖linEvol A r s v‖
    let k : ℝ → ℝ := fun τ ↦ M * Real.exp (-τ)
    have hlin_cont : ContinuousOn (fun r ↦ linEvol A r s v) (Icc s t) :=
      (ContinuousLinearMap.apply ℝ (Euc 4) v).continuous.comp_continuousOn
        ((continuousOn_linEvol hA_loc).comp (continuousOn_id.prodMk continuousOn_const)
          fun _ hr ↦ ⟨hs.trans hr.1, hs⟩)
    have hle_int (r : ℝ) (hr : r ∈ Icc s t) : u r ≤ ‖v‖ + ∫ τ in s..r, k τ * u τ := by
      have hr0 : 0 ≤ r := hs.trans hr.1
      have hduh := linEvol_add_eq_duhamel hA₀ hB_loc hr0 hs v
      rw [linEvol_const_smul_id lam hr0 hs, smul_apply, ContinuousLinearMap.id_apply] at hduh
      have hnorm_int : ‖∫ τ in s..r, linEvol A₀ r τ (B_op τ (linEvol A τ s v))‖ ≤
          ∫ τ in s..r, Real.exp (lam * (r - τ)) * (k τ * ‖linEvol A τ s v‖) :=
        intervalIntegral.norm_integral_le_of_norm_le hr.1 (Eventually.of_forall fun τ hτ ↦ by
          have hτ0 : 0 ≤ τ := hs.trans hτ.1.le
          rw [linEvol_const_smul_id lam hr0 hτ0, smul_apply, ContinuousLinearMap.id_apply,
            norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
          exact mul_le_mul_of_nonneg_left (((B_op τ).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (hB_bnd τ hτ0) (norm_nonneg _))) (Real.exp_nonneg _))
          (((by fun_prop : Continuous fun τ : ℝ ↦ Real.exp (lam * (r - τ))).continuousOn.mul
            ((by dsimp only [k]; fun_prop : Continuous k).continuousOn.mul
              (hlin_cont.mono (Icc_subset_Icc_right hr.2)).norm)).intervalIntegrable_of_Icc hr.1)
      have hnorm_Ar : ‖linEvol A r s v‖ ≤ Real.exp (lam * (r - s)) * ‖v‖ +
          ∫ τ in s..r, Real.exp (lam * (r - τ)) * (k τ * ‖linEvol A τ s v‖) := by
        rw [hduh]; refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]; linarith
      have hmul := mul_le_mul_of_nonneg_left hnorm_Ar (Real.exp_nonneg (-lam * (r - s)))
      rw [mul_add, ← mul_assoc, ← Real.exp_add, show -lam * (r - s) + lam * (r - s) = 0 by ring,
        Real.exp_zero, one_mul, ← intervalIntegral.integral_const_mul] at hmul
      refine hmul.trans_eq (congrArg (‖v‖ + ·) (intervalIntegral.integral_congr fun τ _ ↦ ?_))
      dsimp only [u]
      rw [show Real.exp (-lam * (r - s)) * (Real.exp (lam * (r - τ)) * (k τ * ‖linEvol A τ s v‖))
          = k τ * ((Real.exp (-lam * (r - s)) * Real.exp (lam * (r - τ))) *
              ‖linEvol A τ s v‖) by ring,
        ← Real.exp_add, show -lam * (r - s) + lam * (r - τ) = -lam * (τ - s) by ring]
    have hgron := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1
      ((by fun_prop : Continuous fun r : ℝ ↦ Real.exp (-lam * (r - s))).continuousOn.mul
        hlin_cont.norm)
      ((by dsimp only [k]; fun_prop : Continuous k).continuousOn.integrableOn_Icc)
      (Eventually.of_forall fun _ ↦ mul_nonneg hM (Real.exp_nonneg _)) hle_int t ⟨hst, le_rfl⟩
    have hint_k : ∫ τ in s..t, k τ ≤ M := by
      dsimp only [k]; rw [intervalIntegral.integral_const_mul]
      exact (mul_le_mul_of_nonneg_left (integral_exp_neg_le_one hs hst) hM).trans_eq (mul_one M)
    have hmul := mul_le_mul_of_nonneg_left
      (hgron.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hint_k) (norm_nonneg _)))
      (Real.exp_nonneg (lam * (t - s)))
    have hleft : Real.exp (lam * (t - s)) * u t = ‖linEvol A t s v‖ := by
      dsimp only [u]; rw [← mul_assoc, ← Real.exp_add,
        show lam * (t - s) + -lam * (t - s) = 0 by ring, Real.exp_zero, one_mul]
    exact (hleft ▸ hmul).trans_eq (by ring)
  exact (mem_nonuniformSpectrum_iff.mp hμ_spec) (admitsNUED_iff.mpr ⟨_, Real.exp M, μ - lam, 0,
    (isNUESOnWith_iff_hasNUEDOnWith_id _ _ _ _ _).mp (isNUESOnWith_iff.mpr ⟨Subset.rfl,
      Real.one_le_exp hM, by linarith, le_rfl, by linarith, fun t ht s hs hst ↦ by
        rw [linEvol_sub_smul_id hA_loc μ ht hs, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
        refine (mul_le_mul_of_nonneg_left (hnorm_A t s hs hst) (Real.exp_nonneg _)).trans_eq ?_
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring⟩)⟩)

/-- Explicit inverse `ejemploMInv lam t v = λ⁻¹ (v - ejemploMH t (λ⁻¹ v))` of `ejemploM lam t`.
-/
noncomputable def ejemploMInv (lam t : ℝ) (v : Euc 4) : Euc 4 :=
  lam⁻¹ • (v - ejemploMH t (lam⁻¹ • v))

theorem ejemploMInv_def (lam t : ℝ) (v : Euc 4) :
    ejemploMInv lam t v = lam⁻¹ • (v - ejemploMH t (lam⁻¹ • v)) := by rfl

@[simp, grind =] theorem ejemploMInv_apply (lam t : ℝ) (v : Euc 4) :
    ejemploMInv lam t v = lam⁻¹ • (v - ejemploMH t (lam⁻¹ • v)) := by rfl

/-- Two-sided inverse property for `ejemploMInv lam t` and `ejemploM lam t` when `lam ≠ 0`. -/
theorem isInverse_ejemploM {lam : ℝ} (hlam : lam ≠ 0) (t : ℝ) :
    Function.LeftInverse (ejemploMInv lam t) (ejemploM lam t) ∧
      Function.RightInverse (ejemploMInv lam t) (ejemploM lam t) := by
  have heq : ∀ {u v : Euc 4}, u 0 + u 2 = v 0 + v 2 → u 3 + u 1 = v 3 + v 1 →
      ejemploMH t u = ejemploMH t v := fun h02 h13 ↦ by rw [ejemploMH_def, ejemploMH_def, h02, h13]
  refine ⟨fun u ↦ ?_, fun v ↦ ?_⟩
  · have hH : ejemploMH t (lam⁻¹ • ejemploM lam t u) = ejemploMH t u :=
      heq (by simp; field_simp [hlam]; ring) (by simp; field_simp [hlam]; ring)
    rw [ejemploMInv_apply, hH, ejemploM_apply]; ext i; simp [smul_eq_mul]; field_simp [hlam]
  · have hH : ejemploMH t (ejemploMInv lam t v) = ejemploMH t (lam⁻¹ • v) :=
      heq (by simp; ring) (by simp; ring)
    rw [ejemploM_apply, hH, ejemploMInv_apply]; ext i; simp [smul_eq_mul]; field_simp [hlam]; ring

/-- Bijectivity of `ejemploM lam t` on `ℝ⁴` for `lam ≠ 0` and `t : ℝ`. -/
theorem bijective_ejemploM {lam : ℝ} (hlam : lam ≠ 0) (t : ℝ) :
    Function.Bijective (ejemploM lam t) :=
  ⟨(isInverse_ejemploM hlam t).1.injective, (isInverse_ejemploM hlam t).2.surjective⟩

/-- Formal polynomial map `Fin 4 → MvPolynomial (Fin 4) ℝ` realizing `\eqref{ejemploM}`. -/
noncomputable def ejemploMPoly (lam t : ℝ) : Fin 4 → MvPolynomial (Fin 4) ℝ :=
  let s02 := X 0 + X 2; let s13 := X 3 + X 1
  ![C lam * X 0 - C (Real.exp (-t)) * (3 * s13 ^ 2 * s02 + s02 ^ 3),
    C lam * X 1 - C (Real.exp (-t)) * (3 * s02 ^ 2 * s13 + s13 ^ 3),
    C lam * X 2 + C (Real.exp (-t)) * (3 * s13 ^ 2 * s02 + s02 ^ 3),
    C lam * X 3 + C (Real.exp (-t)) * (3 * s02 ^ 2 * s13 + s13 ^ 3)]

/-- Explicit formal polynomial inverse `Fin 4 → MvPolynomial (Fin 4) ℝ` of `ejemploMPoly lam t`. -/
noncomputable def ejemploMInvPoly (lam t : ℝ) : Fin 4 → MvPolynomial (Fin 4) ℝ :=
  let s02 := C lam⁻¹ * (X 0 + X 2); let s13 := C lam⁻¹ * (X 3 + X 1)
  ![C lam⁻¹ * (X 0 + C (Real.exp (-t)) * (3 * s13 ^ 2 * s02 + s02 ^ 3)),
    C lam⁻¹ * (X 1 + C (Real.exp (-t)) * (3 * s02 ^ 2 * s13 + s13 ^ 3)),
    C lam⁻¹ * (X 2 - C (Real.exp (-t)) * (3 * s13 ^ 2 * s02 + s02 ^ 3)),
    C lam⁻¹ * (X 3 - C (Real.exp (-t)) * (3 * s02 ^ 2 * s13 + s13 ^ 3))]

/-- Two-sided polynomial invertibility of `ejemploMPoly lam t` on `ℝ⁴` for `lam ≠ 0`. -/
theorem isPolyInverse_ejemploMPoly {lam : ℝ} (hlam : lam ≠ 0) (t : ℝ) :
    MvPolynomial.IsPolyInverse (ejemploMPoly lam t) (ejemploMInvPoly lam t) := by
  rw [MvPolynomial.isPolyInverse_iff_eval]
  have hevM (x : Fin 4 → ℝ) :
      WithLp.toLp 2 (fun j ↦ MvPolynomial.eval x (ejemploMPoly lam t j)) =
        ejemploM lam t (WithLp.toLp 2 x) := by
    ext j; fin_cases j <;> simp [ejemploMPoly, ejemploM_apply, sub_eq_add_neg]
  have hevInv (y : Fin 4 → ℝ) :
      WithLp.toLp 2 (fun j ↦ MvPolynomial.eval y (ejemploMInvPoly lam t j)) =
        ejemploMInv lam t (WithLp.toLp 2 y) := by
    ext j; fin_cases j <;> simp [ejemploMInvPoly, ejemploMInv_apply, sub_eq_add_neg] <;> ring
  refine ⟨fun x ↦ funext fun i ↦ congrArg (fun u : Euc 4 ↦ u i) ((hevInv _).trans
      ((congrArg (ejemploMInv lam t) (hevM x)).trans ((isInverse_ejemploM hlam t).1 _))),
    fun y ↦ funext fun i ↦ congrArg (fun u : Euc 4 ↦ u i) ((hevM _).trans
      ((congrArg (ejemploM lam t) (hevInv y)).trans ((isInverse_ejemploM hlam t).2 _)))⟩

/-- Polynomial invertibility `MvPolynomial.HasPolyInverse (ejemploMPoly lam t)` on `ℝ⁴`. -/
theorem hasPolyInverse_ejemploMPoly {lam : ℝ} (hlam : lam ≠ 0) (t : ℝ) :
    MvPolynomial.HasPolyInverse (ejemploMPoly lam t) :=
  (MvPolynomial.hasPolyInverse_def _).mpr ⟨ejemploMInvPoly lam t, isPolyInverse_ejemploMPoly hlam t⟩

/-- Complex map `N_t(X, Y) = (λ X - e^{-t} (X + Y)³, λ Y + e^{-t} (X + Y)³)` (`main.tex:1329`).
-/
noncomputable def ejemploNMap (lam t : ℝ) (Z : CEuc 2) : CEuc 2 :=
  WithLp.toLp 2
    ![(lam : ℂ) * Z 0 - (Real.exp (-t) : ℂ) * (Z 0 + Z 1) ^ 3,
      (lam : ℂ) * Z 1 + (Real.exp (-t) : ℂ) * (Z 0 + Z 1) ^ 3]

/-- Witness proving the sign mismatch between `\eqref{ejemploM}` (`main.tex:1228–1235`) and
`realifyFamily (ejemploNMap lam)` (`main.tex:1329`). -/
theorem ejemploM_ne_realify_ejemploN_witness (lam : ℝ) :
    ejemploM lam 0 (WithLp.toLp 2 ![1, 1, 0, 0]) ≠
      complexToRealEuclidean 2
        (WithLp.toLp 2 ![(lam : ℂ) - (1 + Complex.I) ^ 3,
          (lam : ℂ) * Complex.I + (1 + Complex.I) ^ 3]) ∧
      ejemploM lam 0 (WithLp.toLp 2 ![1, 1, 0, 0]) ≠
        realifyFamily (ejemploNMap lam) 0 (WithLp.toLp 2 ![1, 1, 0, 0]) ∧
      realifyFamily (ejemploNMap lam) 0 (WithLp.toLp 2 ![1, 0, 0, 1]) =
        complexToRealEuclidean 2
          (WithLp.toLp 2 ![(lam : ℂ) - (1 + Complex.I) ^ 3,
            (lam : ℂ) * Complex.I + (1 + Complex.I) ^ 3]) := by
  have hidx : (2 : Fin 4) = ⟨2 * (1 : Fin 2).1, by omega⟩ := rfl
  have h2_M : ejemploM lam 0 (WithLp.toLp 2 ![1, 1, 0, 0]) 2 = 4 := by simp; norm_num
  have h2_C : complexToRealEuclidean 2
      (WithLp.toLp 2 ![(lam : ℂ) - (1 + Complex.I) ^ 3,
        (lam : ℂ) * Complex.I + (1 + Complex.I) ^ 3]) 2 = -2 := by
    rw [hidx, complexToRealEuclidean_apply_two_mul]; simp [pow_three]; ring
  have hs11 : (complexToRealEuclidean 2).symm (WithLp.toLp 2 ![1, 1, 0, 0]) =
      WithLp.toLp 2 ![1 + Complex.I, 0] := by
    ext i; fin_cases i <;> apply Complex.ext <;> rw [complexToRealEuclidean_symm_apply] <;> simp
  have hs10 : (complexToRealEuclidean 2).symm (WithLp.toLp 2 ![1, 0, 0, 1]) =
      WithLp.toLp 2 ![1, Complex.I] := by
    ext i; fin_cases i <;> apply Complex.ext <;> rw [complexToRealEuclidean_symm_apply] <;> simp
  have h2_N : realifyFamily (ejemploNMap lam) 0 (WithLp.toLp 2 ![1, 1, 0, 0]) 2 = -2 := by
    rw [realifyFamily_apply, hs11, hidx, complexToRealEuclidean_apply_two_mul]
    simp [ejemploNMap, pow_three]; norm_num
  refine ⟨fun h ↦ by linarith [congrArg (fun v : Euc 4 ↦ v 2) h],
    fun h ↦ by linarith [congrArg (fun v : Euc 4 ↦ v 2) h], ?_⟩
  rw [realifyFamily_apply, hs10]; congr 1; ext i; fin_cases i <;> simp [ejemploNMap]

end HypothesesAndInverse

/-! ### 3. Remark 12: Decoupled ODEs, Counterexample, and Repaired Global Stability -/

section Remark12

private lemma hasDerivAt_toLp_fin4 {f₀ f₁ f₂ f₃ : ℝ → ℝ} {d₀ d₁ d₂ d₃ t : ℝ}
    (h₀ : HasDerivAt f₀ d₀ t) (h₁ : HasDerivAt f₁ d₁ t)
    (h₂ : HasDerivAt f₂ d₂ t) (h₃ : HasDerivAt f₃ d₃ t) :
    HasDerivAt (fun s ↦ (WithLp.toLp 2 ![f₀ s, f₁ s, f₂ s, f₃ s] : Euc 4))
      (WithLp.toLp 2 ![d₀, d₁, d₂, d₃]) t := by
  have hpi : HasFDerivAt (fun s (i : Fin 4) ↦ ![f₀ s, f₁ s, f₂ s, f₃ s] i)
      (ContinuousLinearMap.pi fun i ↦
        ContinuousLinearMap.toSpanSingleton ℝ (![d₀, d₁, d₂, d₃] i)) t :=
    hasFDerivAt_pi.mpr fun i ↦ by
      rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
      · exact h₀.hasFDerivAt
      · exact h₁.hasFDerivAt
      · exact h₂.hasFDerivAt
      · exact h₃.hasFDerivAt
  exact ((EuclideanSpace.equiv (Fin 4) ℝ).symm.hasFDerivAt.comp_hasDerivAt t
    hpi.hasDerivAt).congr_deriv (by ext i; simp)

private lemma sum_exp_const_of_isForwardSol {lam t₀ : ℝ} {u₀ : Euc 4} {u : ℝ → Euc 4}
    (hu : IsForwardSol (ejemploM lam) t₀ u₀ u) (i j : Fin 4)
    (hij : ∀ t : ℝ, ejemploMH t (u t) i + ejemploMH t (u t) j = 0)
    {t : ℝ} (ht : t₀ ≤ t) : u t i + u t j = Real.exp (lam * (t - t₀)) * (u₀ i + u₀ j) := by
  let s : ℝ → ℝ := fun r ↦ u r i + u r j; let g : ℝ → ℝ := fun r ↦ Real.exp (-lam * r) * s r
  have hg_deriv (r : ℝ) (hr : r ∈ Ici t₀) : HasDerivWithinAt g 0 (Ici t₀) r := by
    have hri := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) i).hasFDerivAt.comp_hasDerivWithinAt r
      (hu.hasDerivWithinAt hr)
    have hrj := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) j).hasFDerivAt.comp_hasDerivWithinAt r
      (hu.hasDerivWithinAt hr)
    have hrs : HasDerivWithinAt s (lam * s r) (Ici t₀) r := (hri.add hrj).congr_deriv (by
      change ejemploM lam r (u r) i + ejemploM lam r (u r) j = lam * (u r i + u r j)
      simp only [ejemploM_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith [hij r])
    have hre : HasDerivWithinAt (fun x ↦ Real.exp (-lam * x)) (-lam * Real.exp (-lam * r))
        (Ici t₀) r := by
      simpa [mul_comm] using (((hasDerivAt_id r).const_mul (-lam)).exp).hasDerivWithinAt
    exact (hre.mul hrs).congr_deriv (by ring)
  have hg_eq : g t = g t₀ := (convex_Ici t₀).is_const_of_fderivWithin_eq_zero
    (fun r hr ↦ (hg_deriv r hr).differentiableWithinAt) (fun r hr ↦ by
      rw [(hg_deriv r hr).hasFDerivWithinAt.fderivWithin ((uniqueDiffOn_Ici t₀) r hr)]; simp) ht
    le_rfl
  have hmul := congrArg (fun x ↦ Real.exp (lam * t) * x) hg_eq
  dsimp only [g, s] at hmul
  rw [← mul_assoc, ← Real.exp_add, show lam * t + -lam * t = 0 by ring, Real.exp_zero, one_mul,
    ← mul_assoc, ← Real.exp_add, show lam * t + -lam * t₀ = lam * (t - t₀) by ring,
    hu.initial] at hmul
  exact hmul

/-- Sum invariant `u t 0 + u t 2 = exp(λ(t - t₀)) (u₀ 0 + u₀ 2)` (`main.tex:1343`). -/
theorem ejemploM_sum_zero_two {lam t₀ : ℝ} {u₀ : Euc 4} {u : ℝ → Euc 4}
    (hu : IsForwardSol (ejemploM lam) t₀ u₀ u) {t : ℝ} (ht : t₀ ≤ t) :
    u t 0 + u t 2 = Real.exp (lam * (t - t₀)) * (u₀ 0 + u₀ 2) :=
  sum_exp_const_of_isForwardSol hu 0 2 (fun _ ↦ by simp) ht

/-- Sum invariant `u t 1 + u t 3 = exp(λ(t - t₀)) (u₀ 1 + u₀ 3)` (`main.tex:1346`). -/
theorem ejemploM_sum_one_three {lam t₀ : ℝ} {u₀ : Euc 4} {u : ℝ → Euc 4}
    (hu : IsForwardSol (ejemploM lam) t₀ u₀ u) {t : ℝ} (ht : t₀ ≤ t) :
    u t 1 + u t 3 = Real.exp (lam * (t - t₀)) * (u₀ 1 + u₀ 3) :=
  sum_exp_const_of_isForwardSol hu 1 3 (fun _ ↦ by simp) ht

/-- Exact decoupled ODEs along any forward solution of `ejemploM lam` (`main.tex:1350–1355`). -/
theorem ejemploM_decoupled_derivs {lam t₀ : ℝ} {u₀ : Euc 4} {u : ℝ → Euc 4}
    (hu : IsForwardSol (ejemploM lam) t₀ u₀ u) {t : ℝ} (ht : t₀ ≤ t) :
    HasDerivWithinAt (fun s ↦ u s 0) (lam * u t 0 - Real.exp (-t) *
        Real.exp (3 * lam * (t - t₀)) * (3 * (u₀ 3 + u₀ 1) ^ 2 * (u₀ 0 + u₀ 2) +
          (u₀ 0 + u₀ 2) ^ 3)) (Ici t₀) t ∧
      HasDerivWithinAt (fun s ↦ u s 1) (lam * u t 1 - Real.exp (-t) *
        Real.exp (3 * lam * (t - t₀)) * (3 * (u₀ 0 + u₀ 2) ^ 2 * (u₀ 3 + u₀ 1) +
          (u₀ 3 + u₀ 1) ^ 3)) (Ici t₀) t ∧
      HasDerivWithinAt (fun s ↦ u s 2) (lam * u t 2 + Real.exp (-t) *
        Real.exp (3 * lam * (t - t₀)) * (3 * (u₀ 3 + u₀ 1) ^ 2 * (u₀ 0 + u₀ 2) +
          (u₀ 0 + u₀ 2) ^ 3)) (Ici t₀) t ∧
      HasDerivWithinAt (fun s ↦ u s 3) (lam * u t 3 + Real.exp (-t) *
        Real.exp (3 * lam * (t - t₀)) * (3 * (u₀ 0 + u₀ 2) ^ 2 * (u₀ 3 + u₀ 1) +
          (u₀ 3 + u₀ 1) ^ 3)) (Ici t₀) t := by
  have h02 := ejemploM_sum_zero_two hu ht
  have h13 : u t 3 + u t 1 = Real.exp (lam * (t - t₀)) * (u₀ 3 + u₀ 1) := by
    simpa only [add_comm] using ejemploM_sum_one_three hu ht
  have hexp3 : Real.exp (lam * (t - t₀)) ^ 3 = Real.exp (3 * lam * (t - t₀)) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hc (i : Fin 4) : HasDerivWithinAt (fun s ↦ u s i) (ejemploM lam t (u t) i) (Ici t₀) t :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) i).hasFDerivAt.comp_hasDerivWithinAt t
      (hu.hasDerivWithinAt ht)).congr_deriv rfl
  refine ⟨(hc 0).congr_deriv ?_, (hc 1).congr_deriv ?_, (hc 2).congr_deriv ?_,
    (hc 3).congr_deriv ?_⟩ <;>
  · simp only [ejemploM_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      ejemploMH_apply_zero, ejemploMH_apply_one, ejemploMH_apply_two, ejemploMH_apply_three,
      h02, h13, ← hexp3]; ring

/-- Explicit refutation of the faulty coordinatewise Gronwall inequalities in Remark 12
(`main.tex:1362, 1377, 1379`) at `λ = -1`, `t₀ = 0`, `u₀ = (0, 0, 1, 0)`. -/
theorem remark12_coordinatewise_bound_counterexample :
    let u₀ : Euc 4 := WithLp.toLp 2 ![0, 0, 1, 0]
    let u : ℝ → Euc 4 := fun t ↦ WithLp.toLp 2
      ![-(Real.exp (-t) - Real.exp (-4 * t)) / 3, 0,
        (4 * Real.exp (-t) - Real.exp (-4 * t)) / 3, 0]
    IsForwardSol (ejemploM (-1)) 0 u₀ u ∧ u₀ 0 = 0 ∧ (∀ t > 0, 0 < |u t 0|) ∧
      (∀ t > 0, ¬ (|u t 0| ≤ Real.exp (-1 * (t - 0)) * |u₀ 0| +
        ∫ s in (0 : ℝ)..t, Real.exp (-1 * (t - s)) * |u s 0| *
          Real.exp (-s) * Real.exp (3 * (-1) * (s - 0)) * 1)) ∧
      (∀ C : ℝ, ∀ t > 0, ¬ (|u t 0| ≤ |u₀ 0| * Real.exp C * Real.exp (-t))) ∧
      (∀ β : ℝ → ℝ, β 0 = 0 → ∀ t > 0, ¬ (|u t 0| ≤ β |u₀ 0| * Real.exp (-t))) := by
  let u₀ : Euc 4 := WithLp.toLp 2 ![0, 0, 1, 0]
  let u : ℝ → Euc 4 := fun t ↦ WithLp.toLp 2
    ![-(Real.exp (-t) - Real.exp (-4 * t)) / 3, 0, (4 * Real.exp (-t) - Real.exp (-4 * t)) / 3, 0]
  have hsol : IsForwardSol (ejemploM (-1)) 0 u₀ u := by
    refine isForwardSol_iff.mpr ⟨by ext i; fin_cases i <;> simp [u, u₀]; norm_num, fun t _ ↦ ?_⟩
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    have h4 : HasDerivAt (fun s : ℝ ↦ Real.exp (-4 * s)) (-4 * Real.exp (-4 * t)) t :=
      (((hasDerivAt_id t).const_mul (-4)).exp).congr_deriv (by simp; ring)
    have hd := hasDerivAt_toLp_fin4 ((h1.sub h4).neg.div_const 3) (hasDerivAt_const t (0 : ℝ))
      (((h1.const_mul 4).sub h4).div_const 3) (hasDerivAt_const t (0 : ℝ))
    refine hd.hasDerivWithinAt.congr_deriv ?_
    have hsum : u t 0 + u t 2 = Real.exp (-t) := by
      change -(Real.exp (-t) - Real.exp (-4 * t)) / 3 +
        (4 * Real.exp (-t) - Real.exp (-4 * t)) / 3 = Real.exp (-t); ring
    have hexp4 : Real.exp (-t) * Real.exp (-t) ^ 3 = Real.exp (-4 * t) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    ext i; fin_cases i
    · change -(-Real.exp (-t) - -4 * Real.exp (-4 * t)) / 3 = ejemploM (-1) t (u t) 0
      simp only [ejemploM_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        ejemploMH_apply_zero, hsum, show u t 3 + u t 1 = 0 by change 0 + 0 = 0; ring]
      dsimp [u]; linarith [hexp4]
    · simp [u, ejemploM_apply]
    · change (4 * -Real.exp (-t) - -4 * Real.exp (-4 * t)) / 3 = ejemploM (-1) t (u t) 2
      simp only [ejemploM_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        ejemploMH_apply_two, hsum, show u t 3 + u t 1 = 0 by change 0 + 0 = 0; ring]
      dsimp [u]; linarith [hexp4]
    · simp [u, ejemploM_apply]
  have hpos (t : ℝ) (ht : t > 0) : 0 < |u t 0| := by
    have hlt : Real.exp (-4 * t) < Real.exp (-t) := Real.exp_lt_exp.mpr (by linarith)
    change 0 < |-(Real.exp (-t) - Real.exp (-4 * t)) / 3|; rw [abs_of_neg (by linarith)]; linarith
  have hu0 : u₀ 0 = 0 := rfl
  refine ⟨hsol, hu0, hpos, fun t ht hle ↦ ?_, fun C t ht hle ↦ ?_, fun β hβ t ht hle ↦ ?_⟩
  · have hus (r : ℝ) (hr : 0 ≤ r) : |u r 0| = Real.exp (-r) * (1 - Real.exp (-3 * r)) / 3 := by
      have hle_r : Real.exp (-4 * r) ≤ Real.exp (-r) := Real.exp_le_exp.mpr (by linarith)
      have hfac : Real.exp (-r) - Real.exp (-4 * r) = Real.exp (-r) * (1 - Real.exp (-3 * r)) := by
        rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
      change |-(Real.exp (-r) - Real.exp (-4 * r)) / 3| =
        _; rw [abs_of_nonpos (by linarith), ← hfac]
      ring
    have hint_le : ∫ s in (0 : ℝ)..t, Real.exp (-1 * (t - s)) * |u s 0| *
          Real.exp (-s) * Real.exp (3 * (-1) * (s - 0)) * 1 ≤
        ∫ s in (0 : ℝ)..t, |u t 0| * Real.exp (-4 * s) := by
      have hcf : Continuous (fun s : ℝ ↦ Real.exp (-1 * (t - s)) * |u s 0| *
          Real.exp (-s) * Real.exp (3 * (-1) * (s - 0)) * 1) := by
        have : Continuous (fun s ↦ u s 0) := by
          change Continuous (fun s ↦ -(Real.exp (-s) - Real.exp (-4 * s)) / 3); fun_prop
        fun_prop
      refine intervalIntegral.integral_mono_on ht.le (hcf.intervalIntegrable 0 t)
        ((by fun_prop : Continuous fun s : ℝ ↦ |u t 0| * Real.exp (-4 * s)).intervalIntegrable
          0 t) fun s hs ↦ ?_
      have hexp4 : Real.exp (-1 * (t - s)) * Real.exp (-s) * Real.exp (-s) *
          Real.exp (3 * (-1) * (s - 0)) = Real.exp (-t) * Real.exp (-4 * s) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have hst : (1 - Real.exp (-3 * s)) / 3 ≤ (1 - Real.exp (-3 * t)) / 3 := by
        linarith [Real.exp_le_exp.mpr (by linarith [hs.2] : -3 * t ≤ -3 * s)]
      rw [hus s hs.1, hus t ht.le, show Real.exp (-1 * (t - s)) * (Real.exp (-s) *
          (1 - Real.exp (-3 * s)) / 3) * Real.exp (-s) * Real.exp (3 * (-1) * (s - 0)) * 1 =
        ((1 - Real.exp (-3 * s)) / 3) * (Real.exp (-1 * (t - s)) * Real.exp (-s) *
          Real.exp (-s) * Real.exp (3 * (-1) * (s - 0))) by ring, hexp4]
      exact (mul_le_mul_of_nonneg_right hst (by positivity)).trans_eq (by ring)
    have hint_rhs : ∫ s in (0 : ℝ)..t, |u t 0| * Real.exp (-4 * s) =
        |u t 0| * ((1 - Real.exp (-4 * t)) / 4) := by
      rw [intervalIntegral.integral_const_mul]; congr 1
      have hd : ∀ s ∈ uIcc 0 t,
          HasDerivAt (fun r : ℝ ↦ -Real.exp (-4 * r) / 4) (Real.exp (-4 * s)) s := fun s _ ↦
        ((((hasDerivAt_id s).const_mul (-4)).exp).neg.div_const 4).congr_deriv (by simp)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-4 * s)).intervalIntegrable 0 t)]
      simp; ring
    have hlt_ut : |u t 0| * ((1 - Real.exp (-4 * t)) / 4) < |u t 0| := by
      simpa only [mul_one] using mul_lt_mul_of_pos_left
        (by linarith [Real.exp_pos (-4 * t)] : (1 - Real.exp (-4 * t)) / 4 < 1) (hpos t ht)
    rw [hu0, abs_zero, mul_zero, zero_add] at hle
    change |u t 0| ≤ ∫ s in (0 : ℝ)..t, Real.exp (-1 * (t - s)) * |u s 0| *
      Real.exp (-s) * Real.exp (3 * (-1) * (s - 0)) * 1 at hle
    linarith
  · rw [hu0, abs_zero, zero_mul, zero_mul] at hle; linarith [hpos t ht]
  · rw [hu0, abs_zero, hβ, zero_mul] at hle; linarith [hpos t ht]

private noncomputable def shiftForcing (p0 p1 c0 c1 lam t₀ τ : ℝ) : ℝ :=
  let q0 := Real.exp (lam * (τ - t₀)) * p0 + c0
  let q1 := Real.exp (lam * (τ - t₀)) * p1 + c1
  Real.exp (-τ) * ((3 * q1 ^ 2 * q0 + q0 ^ 3) - (3 * c1 ^ 2 * c0 + c0 ^ 3))

private noncomputable def duhamelCoord (lam : ℝ) (g : ℝ → ℝ) (t₀ v₀ t : ℝ) : ℝ :=
  Real.exp (lam * t) * (Real.exp (-lam * t₀) * v₀ + ∫ τ in t₀..t, Real.exp (-lam * τ) * g τ)

private lemma duhamelCoord_add_neg (lam : ℝ) (g : ℝ → ℝ) (t₀ a b t : ℝ) :
    duhamelCoord lam (fun τ ↦ -g τ) t₀ a t + duhamelCoord lam g t₀ b t =
      Real.exp (lam * (t - t₀)) * (a + b) := by
  simp only [duhamelCoord, mul_neg, intervalIntegral.integral_neg]
  rw [← show Real.exp (lam * t) * Real.exp (-lam * t₀) = Real.exp (lam * (t - t₀)) from
    by rw [← Real.exp_add]; congr 1; ring]; ring

private lemma hasDerivAt_duhamelCoord (lam : ℝ) {g : ℝ → ℝ} (hg : Continuous g) (t₀ v₀ t : ℝ) :
    HasDerivAt (duhamelCoord lam g t₀ v₀) (lam * duhamelCoord lam g t₀ v₀ t + g t) t := by
  let f : ℝ → ℝ := fun τ ↦ Real.exp (-lam * τ) * g τ
  have hf : Continuous f := by dsimp only [f]; fun_prop
  have hI := intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable t₀ t)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  have hH := ((hasDerivAt_const t (Real.exp (-lam * t₀) * v₀)).add hI).congr_deriv (zero_add _)
  have he : HasDerivAt (fun s : ℝ ↦ Real.exp (lam * s)) (lam * Real.exp (lam * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul lam).exp
  refine (he.mul hH).congr_deriv ?_
  have hinv : Real.exp (lam * t) * Real.exp (-lam * t) = 1 := by
    rw [← Real.exp_add, show lam * t + -lam * t = 0 by ring, Real.exp_zero]
  simp only [duhamelCoord, f, Pi.add_apply]
  calc _ = lam * (Real.exp (lam * t) * (Real.exp (-lam * t₀) * v₀ +
        ∫ τ in t₀..t, Real.exp (-lam * τ) * g τ)) + (Real.exp (lam * t) * Real.exp (-lam * t)) *
        g t := by ring
    _ = _ := by rw [hinv, one_mul]

/-- Explicit global Duhamel solution of `z' = shiftDiffField (ejemploM lam) c t z` with
`z(t₀) = u₀`. -/
noncomputable def ejemploMShiftSol (lam : ℝ) (c : Euc 4) (t₀ : ℝ) (u₀ : Euc 4) (t : ℝ) : Euc 4 :=
  let g0 := shiftForcing (u₀ 0 + u₀ 2) (u₀ 1 + u₀ 3) (c 0 + c 2) (c 3 + c 1) lam t₀
  let g1 := shiftForcing (u₀ 1 + u₀ 3) (u₀ 0 + u₀ 2) (c 3 + c 1) (c 0 + c 2) lam t₀
  WithLp.toLp 2
    ![duhamelCoord lam (fun τ ↦ -g0 τ) t₀ (u₀ 0) t, duhamelCoord lam (fun τ ↦ -g1 τ) t₀ (u₀ 1) t,
      duhamelCoord lam g0 t₀ (u₀ 2) t, duhamelCoord lam g1 t₀ (u₀ 3) t]

@[simp] theorem ejemploMShiftSol_initial (lam : ℝ) (c : Euc 4) (t₀ : ℝ) (u₀ : Euc 4) :
    ejemploMShiftSol lam c t₀ u₀ t₀ = u₀ := by
  have hinv : Real.exp (lam * t₀) * Real.exp (-(lam * t₀)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  ext i; rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with
    rfl | rfl | rfl | rfl <;> simp [ejemploMShiftSol, duhamelCoord, ← mul_assoc, hinv]

/-- Exact derivative verification for `ejemploMShiftSol` along `shiftDiffField (ejemploM lam) c`.
-/
theorem hasDerivAt_ejemploMShiftSol (lam : ℝ) (c : Euc 4) (t₀ : ℝ) (u₀ : Euc 4) (t : ℝ) :
    HasDerivAt (ejemploMShiftSol lam c t₀ u₀)
      (shiftDiffField (ejemploM lam) c t (ejemploMShiftSol lam c t₀ u₀ t)) t := by
  let g0 : ℝ → ℝ := fun τ ↦
    shiftForcing (u₀ 0 + u₀ 2) (u₀ 1 + u₀ 3) (c 0 + c 2) (c 3 + c 1) lam t₀ τ
  let g1 : ℝ → ℝ := fun τ ↦
    shiftForcing (u₀ 1 + u₀ 3) (u₀ 0 + u₀ 2) (c 3 + c 1) (c 0 + c 2) lam t₀ τ
  have hc0 : Continuous g0 := by dsimp only [g0, shiftForcing]; fun_prop
  have hc1 : Continuous g1 := by dsimp only [g1, shiftForcing]; fun_prop
  have hc0n : Continuous (fun τ ↦ -g0 τ) := hc0.neg
  have hc1n : Continuous (fun τ ↦ -g1 τ) := hc1.neg
  refine (hasDerivAt_toLp_fin4 (hasDerivAt_duhamelCoord lam hc0n t₀ (u₀ 0) t)
    (hasDerivAt_duhamelCoord lam hc1n t₀ (u₀ 1) t)
    (hasDerivAt_duhamelCoord lam hc0 t₀ (u₀ 2) t)
    (hasDerivAt_duhamelCoord lam hc1 t₀ (u₀ 3) t)).congr_deriv ?_
  have hs02 : ejemploMShiftSol lam c t₀ u₀ t 0 + ejemploMShiftSol lam c t₀ u₀ t 2 =
      Real.exp (lam * (t - t₀)) * (u₀ 0 + u₀ 2) := duhamelCoord_add_neg lam g0 t₀ _ _ t
  have hs13 : ejemploMShiftSol lam c t₀ u₀ t 3 + ejemploMShiftSol lam c t₀ u₀ t 1 =
      Real.exp (lam * (t - t₀)) * (u₀ 1 + u₀ 3) := by
    rw [add_comm]; exact duhamelCoord_add_neg lam g1 t₀ _ _ t
  have h02' : ejemploMShiftSol lam c t₀ u₀ t 0 + c 0 +
      (ejemploMShiftSol lam c t₀ u₀ t 2 + c 2) =
      Real.exp (lam * (t - t₀)) * (u₀ 0 + u₀ 2) + (c 0 + c 2) := by linarith [hs02]
  have h13' : ejemploMShiftSol lam c t₀ u₀ t 3 + c 3 +
      (ejemploMShiftSol lam c t₀ u₀ t 1 + c 1) =
      Real.exp (lam * (t - t₀)) * (u₀ 1 + u₀ 3) + (c 3 + c 1) := by linarith [hs13]
  have hz0 : ejemploMShiftSol lam c t₀ u₀ t 0 = duhamelCoord lam (fun τ ↦ -g0 τ) t₀ (u₀ 0) t := rfl
  have hz1 : ejemploMShiftSol lam c t₀ u₀ t 1 = duhamelCoord lam (fun τ ↦ -g1 τ) t₀ (u₀ 1) t := rfl
  have hz2 : ejemploMShiftSol lam c t₀ u₀ t 2 = duhamelCoord lam g0 t₀ (u₀ 2) t := rfl
  have hz3 : ejemploMShiftSol lam c t₀ u₀ t 3 = duhamelCoord lam g1 t₀ (u₀ 3) t := rfl
  ext i; fin_cases i
  · simp [shiftDiffField_apply, h02', h13']; simp [hz0, g0, shiftForcing]; ring
  · simp [shiftDiffField_apply, h02', h13']; simp [hz1, g1, shiftForcing]; ring
  · simp [shiftDiffField_apply, h02', h13']; simp [hz2, g0, shiftForcing]; ring
  · simp [shiftDiffField_apply, h02', h13']; simp [hz3, g1, shiftForcing]; ring

/-- Forward completeness of all spatial shifts `shiftDiffField (ejemploM lam) c`. -/
theorem isShiftForwardComplete_ejemploM (lam : ℝ) : IsShiftForwardComplete (ejemploM lam) :=
  isShiftForwardComplete_iff.mpr fun c t₀ _ u₀ ↦
    ⟨ejemploMShiftSol lam c t₀ u₀, isForwardSol_iff.mpr
      ⟨ejemploMShiftSol_initial lam c t₀ u₀,
        fun t _ ↦ (hasDerivAt_ejemploMShiftSol lam c t₀ u₀ t).hasDerivWithinAt⟩⟩

/-- Condition `(G1)` holds for `ejemploM lam` for every `lam : ℝ`. -/
theorem satisfiesG1_ejemploM (lam : ℝ) : SatisfiesG1 (ejemploM lam) := by
  refine satisfiesG1_iff.mpr ⟨(continuous_uncurry_ejemploM lam).continuousOn,
    fun t _ ↦ (contDiff_ejemploM lam t).of_le le_top,
    (continuous_fderiv_ejemploM lam).continuousOn, fun t₀ ht₀ u₀ ↦ ?_⟩
  refine ⟨ejemploMShiftSol lam 0 t₀ u₀, isForwardSol_iff.mpr
    ⟨ejemploMShiftSol_initial lam 0 t₀ u₀, fun t ht ↦
      (hasDerivAt_ejemploMShiftSol lam 0 t₀ u₀ t).hasDerivWithinAt.congr_deriv ?_⟩⟩
  rw [shiftDiffField_apply, add_zero, satisfiesG2_iff.mp (satisfiesG2_ejemploM lam) t
    (ht₀.trans ht), sub_zero]

/-- Polynomial `ODE.IsClassKInf` coordinate gain for `ejemploM` shifted by `‖c‖ ≤ R`. -/
def ejemploMCoordGain (R r : ℝ) : ℝ := (1 + 96 * R ^ 2) * r + 96 * R * r ^ 2 + 32 * r ^ 3

/-- Combined Euclidean `ODE.IsClassKInf` norm gain `2 * ejemploMCoordGain R r`. -/
def ejemploMGain (R r : ℝ) : ℝ := 2 * ejemploMCoordGain R r

/-- `ejemploMGain R` belongs to `ODE.IsClassKInf` for every `0 ≤ R`. -/
theorem isClassKInf_ejemploMGain {R : ℝ} (hR : 0 ≤ R) : ODE.IsClassKInf (ejemploMGain R) := by
  have hC : ODE.IsClassKInf (ejemploMCoordGain R) := by
    rw [ODE.isClassKInf_iff]
    refine ⟨⟨by unfold ejemploMCoordGain; fun_prop, by simp [ejemploMCoordGain],
        fun a ha b _ hab ↦ ?_⟩, Filter.tendsto_atTop_mono' atTop ?_ tendsto_id⟩
    · dsimp only [ejemploMCoordGain]
      have h1 : (1 + 96 * R ^ 2) * a < (1 + 96 * R ^ 2) * b := mul_lt_mul_of_pos_left hab
        (by positivity)
      have h2 : 96 * R * a ^ 2 ≤ 96 * R * b ^ 2 := by gcongr
      have h3 : 32 * a ^ 3 < 32 * b ^ 3 :=
        mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hab ha (by decide)) (by norm_num)
      linarith
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
      dsimp only [ejemploMCoordGain, id]; nlinarith [sq_nonneg R, sq_nonneg r,
        mul_nonneg hR (sq_nonneg r)]
  exact hC.const_mul (by norm_num)

private lemma abs_shiftForcing_le {lam p0 p1 c0 c1 R r t₀ τ : ℝ} (hlam : lam < 0) (hR : 0 ≤ R)
    (hr : 0 ≤ r) (hp0 : |p0| ≤ 2 * r) (hp1 : |p1| ≤ 2 * r) (hc0 : |c0| ≤ 2 * R)
    (hc1 : |c1| ≤ 2 * R) (ht : t₀ ≤ τ) :
    |shiftForcing p0 p1 c0 c1 lam t₀ τ| ≤
      Real.exp (-τ) * ((96 * R ^ 2 * r + 96 * R * r ^ 2 + 32 * r ^ 3) *
        Real.exp (lam * (τ - t₀))) := by
  let e := Real.exp (lam * (τ - t₀)); have he : 0 ≤ e := Real.exp_nonneg _
  have he1 : e ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hlam.le
    (sub_nonneg.mpr ht))
  let w := e * p0; let s := e * p1
  have hw_dec : |w| ≤ 2 * r * e := by rw [abs_mul, abs_of_nonneg he, mul_comm]; gcongr
  have hs_dec : |s| ≤ 2 * r * e := by rw [abs_mul, abs_of_nonneg he, mul_comm]; gcongr
  have hw_le : |w| ≤ 2 * r := hw_dec.trans (mul_le_of_le_one_right (by positivity) he1)
  have hs_le : |s| ≤ 2 * r := hs_dec.trans (mul_le_of_le_one_right (by positivity) he1)
  have ha2 : |s + 2 * c1| ≤ 2 * r + 4 * R := (abs_add_le _ _).trans (by
    rw [abs_mul (2 : ℝ) c1, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith)
  have hb2 : |w + c0| ≤ 2 * r + 2 * R := (abs_add_le _ _).trans (by linarith)
  have h1 : |3 * s * (s + 2 * c1) * (w + c0)| ≤
      3 * (2 * r * e) * (2 * r + 4 * R) * (2 * r + 2 * R) := by
    simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]; gcongr
  have h2 : |3 * c1 ^ 2 * w| ≤ 3 * (2 * R) ^ 2 * (2 * r * e) := by
    simp only [abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]; gcongr
  have h3 : |w * (w ^ 2 + 3 * c0 * w + 3 * c0 ^ 2)| ≤
      (2 * r * e) * (4 * r ^ 2 + 12 * R * r + 12 * R ^ 2) := by
    rw [abs_mul]; refine mul_le_mul hw_dec ?_ (abs_nonneg _) (by positivity)
    calc |w ^ 2 + 3 * c0 * w + 3 * c0 ^ 2| ≤ |w ^ 2| + |3 * c0 * w| + |3 * c0 ^ 2| :=
          (abs_add_le (w ^ 2 + 3 * c0 * w) (3 * c0 ^ 2)).trans
            (add_le_add (abs_add_le (w ^ 2) (3 * c0 * w)) le_rfl)
      _ ≤ (2 * r) ^ 2 + 3 * (2 * R) * (2 * r) + 3 * (2 * R) ^ 2 := by
          simp only [abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]; gcongr
      _ = _ := by ring
  dsimp only [shiftForcing]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
  rw [show (3 * (e * p1 + c1) ^ 2 * (e * p0 + c0) + (e * p0 + c0) ^ 3) -
      (3 * c1 ^ 2 * c0 + c0 ^ 3) = 3 * s * (s + 2 * c1) * (w + c0) + 3 * c1 ^ 2 * w +
        w * (w ^ 2 + 3 * c0 * w + 3 * c0 ^ 2) by dsimp only [s, w]; ring]
  have hsum : 3 * (2 * r * e) * (2 * r + 4 * R) * (2 * r + 2 * R) +
      3 * (2 * R) ^ 2 * (2 * r * e) + (2 * r * e) * (4 * r ^ 2 + 12 * R * r + 12 * R ^ 2) =
      (96 * R ^ 2 * r + 96 * R * r ^ 2 + 32 * r ^ 3) * e := by ring
  exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
    ((add_le_add (add_le_add h1 h2) h3).trans_eq hsum)

private lemma abs_duhamel_coord_le {lam C : ℝ} (hC : 0 ≤ C) {t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t)
    (v₀ : ℝ) {r : ℝ} (hvr : |v₀| ≤ r) {g : ℝ → ℝ}
    (hg : ∀ τ ∈ Ioc t₀ t, |g τ| ≤ Real.exp (-τ) * (C * Real.exp (lam * (τ - t₀)))) :
    |duhamelCoord lam g t₀ v₀ t| ≤ (r + C) * Real.exp (lam * (t - t₀)) := by
  let bnd : ℝ → ℝ := fun τ ↦ Real.exp (-lam * t₀) * C * Real.exp (-τ)
  have hbnd (τ : ℝ) (hτ : τ ∈ Ioc t₀ t) : |Real.exp (-lam * τ) * g τ| ≤ bnd τ := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    refine (mul_le_mul_of_nonneg_left (hg τ hτ) (Real.exp_nonneg _)).trans_eq ?_
    dsimp only [bnd]
    rw [show Real.exp (-lam * τ) * (Real.exp (-τ) * (C * Real.exp (lam * (τ - t₀)))) =
        (Real.exp (-lam * τ) * Real.exp (lam * (τ - t₀))) * C * Real.exp (-τ) by ring,
      ← Real.exp_add, show -lam * τ + lam * (τ - t₀) = -lam * t₀ by ring]
  have hint_le : |∫ τ in t₀..t, Real.exp (-lam * τ) * g τ| ≤ Real.exp (-lam * t₀) * C :=
    calc |∫ τ in t₀..t, Real.exp (-lam * τ) * g τ|
        = ‖∫ τ in t₀..t, Real.exp (-lam * τ) * g τ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ τ in t₀..t, bnd τ := intervalIntegral.norm_integral_le_of_norm_le ht
          (Eventually.of_forall fun τ hτ ↦ by simpa [Real.norm_eq_abs] using hbnd τ hτ)
          ((by fun_prop : Continuous bnd).intervalIntegrable t₀ t)
      _ = Real.exp (-lam * t₀) * C * ∫ τ in t₀..t, Real.exp (-τ) := by
          dsimp only [bnd]; rw [intervalIntegral.integral_const_mul]
      _ ≤ Real.exp (-lam * t₀) * C * 1 := mul_le_mul_of_nonneg_left
          (integral_exp_neg_le_one ht₀ ht) (by positivity)
      _ = Real.exp (-lam * t₀) * C := mul_one _
  rw [duhamelCoord, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hinner : |Real.exp (-lam * t₀) * v₀ + ∫ τ in t₀..t, Real.exp (-lam * τ) * g τ| ≤
      Real.exp (-lam * t₀) * (r + C) := by
    have hv : |Real.exp (-lam * t₀) * v₀| ≤ Real.exp (-lam * t₀) * r := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]; exact mul_le_mul_of_nonneg_left hvr
        (Real.exp_nonneg _)
    exact (abs_add_le _ _).trans ((add_le_add hv hint_le).trans_eq (by ring))
  calc Real.exp (lam * t) * |Real.exp (-lam * t₀) * v₀ +
        ∫ τ in t₀..t, Real.exp (-lam * τ) * g τ|
      ≤ Real.exp (lam * t) * (Real.exp (-lam * t₀) * (r + C)) :=
        mul_le_mul_of_nonneg_left hinner (Real.exp_nonneg _)
    _ = (r + C) * Real.exp (lam * (t - t₀)) := by
        rw [← mul_assoc, ← Real.exp_add, show lam * t + -lam * t₀ = lam * (t - t₀) by ring]; ring

/-- Exponential `ODE.IsClassKInf` decay bound for every forward solution of any spatial shift
`shiftDiffField (ejemploM lam) c` when `lam < 0`. -/
theorem norm_forwardSol_shiftDiffField_ejemploM_le {lam : ℝ} (hlam : lam < 0) (c : Euc 4)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {u₀ : Euc 4} {u : ℝ → Euc 4}
    (hu : IsForwardSol (shiftDiffField (ejemploM lam) c) t₀ u₀ u) {t : ℝ} (ht : t₀ ≤ t) :
    ‖u t‖ ≤ ejemploMGain ‖c‖ ‖u₀‖ * Real.exp (lam * (t - t₀)) := by
  have hG1 := satisfiesG1_shiftDiffField_of_forwardExists (satisfiesG1_ejemploM lam)
    (isShiftForwardComplete_iff.mp (isShiftForwardComplete_ejemploM lam) c)
  have hsol_ex : IsForwardSol (shiftDiffField (ejemploM lam) c) t₀ u₀
      (ejemploMShiftSol lam c t₀ u₀) :=
    isForwardSol_iff.mpr ⟨ejemploMShiftSol_initial lam c t₀ u₀,
      fun r _ ↦ (hasDerivAt_ejemploMShiftSol lam c t₀ u₀ r).hasDerivWithinAt⟩
  rw [(eqOn_forwardSol_of_isForwardSol hG1.hasUniqueGlobalForwardSolutions ht₀ hu ht).trans
    (eqOn_forwardSol_of_isForwardSol hG1.hasUniqueGlobalForwardSolutions ht₀ hsol_ex ht).symm]
  let r := ‖u₀‖; let R := ‖c‖; let C₀ := 96 * R ^ 2 * r + 96 * R * r ^ 2 + 32 * r ^ 3
  have hC₀ : 0 ≤ C₀ := by positivity
  have hsum_le (x : Euc 4) (i j : Fin 4) : |x i + x j| ≤ 2 * ‖x‖ := (abs_add_le _ _).trans (by
    linarith [Real.norm_eq_abs (x i) ▸ PiLp.norm_apply_le x i,
      Real.norm_eq_abs (x j) ▸ PiLp.norm_apply_le x j])
  have hg0 (τ : ℝ) (hτ : τ ∈ Ioc t₀ t) :
      |shiftForcing (u₀ 0 + u₀ 2) (u₀ 1 + u₀ 3) (c 0 + c 2) (c 3 + c 1) lam t₀ τ| ≤
        Real.exp (-τ) * (C₀ * Real.exp (lam * (τ - t₀))) :=
    abs_shiftForcing_le hlam (norm_nonneg c) (norm_nonneg u₀) (hsum_le u₀ 0 2) (hsum_le u₀ 1 3)
      (hsum_le c 0 2) (hsum_le c 3 1) hτ.1.le
  have hg1 (τ : ℝ) (hτ : τ ∈ Ioc t₀ t) :
      |shiftForcing (u₀ 1 + u₀ 3) (u₀ 0 + u₀ 2) (c 3 + c 1) (c 0 + c 2) lam t₀ τ| ≤
        Real.exp (-τ) * (C₀ * Real.exp (lam * (τ - t₀))) :=
    abs_shiftForcing_le hlam (norm_nonneg c) (norm_nonneg u₀) (hsum_le u₀ 1 3) (hsum_le u₀ 0 2)
      (hsum_le c 3 1) (hsum_le c 0 2) hτ.1.le
  have hc_coord (i : Fin 4) :
      |ejemploMShiftSol lam c t₀ u₀ t i| ≤ ejemploMCoordGain R r * Real.exp (lam * (t - t₀)) := by
    have hgain : r + C₀ = ejemploMCoordGain R r := by dsimp only [C₀, ejemploMCoordGain]; ring
    fin_cases i <;> rw [← hgain]
    · exact abs_duhamel_coord_le hC₀ ht₀ ht (u₀ 0)
        (Real.norm_eq_abs (u₀ 0) ▸ PiLp.norm_apply_le u₀ 0)
        fun τ hτ ↦ by simpa using hg0 τ hτ
    · exact abs_duhamel_coord_le hC₀ ht₀ ht (u₀ 1)
        (Real.norm_eq_abs (u₀ 1) ▸ PiLp.norm_apply_le u₀ 1)
        fun τ hτ ↦ by simpa using hg1 τ hτ
    · exact abs_duhamel_coord_le hC₀ ht₀ ht (u₀ 2)
        (Real.norm_eq_abs (u₀ 2) ▸ PiLp.norm_apply_le u₀ 2) hg0
    · exact abs_duhamel_coord_le hC₀ ht₀ ht (u₀ 3)
        (Real.norm_eq_abs (u₀ 3) ▸ PiLp.norm_apply_le u₀ 3) hg1
  have hG_nonneg : 0 ≤ ejemploMGain R r * Real.exp (lam * (t - t₀)) := mul_nonneg
    ((isClassKInf_ejemploMGain (norm_nonneg c)).isClassK.nonneg (norm_nonneg u₀))
      (Real.exp_nonneg _)
  rw [← sq_le_sq₀ (norm_nonneg _) hG_nonneg, norm_sq_euc4]
  have hsq (i : Fin 4) : ejemploMShiftSol lam c t₀ u₀ t i ^ 2 ≤
      (ejemploMCoordGain R r * Real.exp (lam * (t - t₀))) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hc_coord i) 2
  calc ejemploMShiftSol lam c t₀ u₀ t 0 ^ 2 + ejemploMShiftSol lam c t₀ u₀ t 1 ^ 2 +
        ejemploMShiftSol lam c t₀ u₀ t 2 ^ 2 + ejemploMShiftSol lam c t₀ u₀ t 3 ^ 2
      ≤ 4 * (ejemploMCoordGain R r * Real.exp (lam * (t - t₀))) ^ 2 := by
        linarith [hsq 0, hsq 1, hsq 2, hsq 3]
    _ = (ejemploMGain R r * Real.exp (lam * (t - t₀))) ^ 2 := by dsimp only [ejemploMGain]; ring

/-- Global uniform asymptotic stability (`IsGUAS`) of `shiftDiffField (ejemploM lam) c`. -/
theorem isGUAS_shiftDiffField_ejemploM {lam : ℝ} (hlam : lam < 0) (c : Euc 4) :
    IsGUAS (shiftDiffField (ejemploM lam) c) := by
  have hKL : ODE.IsClassKL (fun r s : ℝ ↦ ejemploMGain ‖c‖ r * Real.exp (lam * s)) := by
    simpa only [one_mul, neg_neg] using (ODE.isClassKL_mul_exp zero_lt_one
      (neg_pos.mpr hlam)).comp_left (isClassKInf_ejemploMGain (norm_nonneg c)).isClassK
  exact isGUAS_of_kl_bound_const_one hKL fun t₀ ht₀ u₀ u hu t ht ↦
    norm_forwardSol_shiftDiffField_ejemploM_le hlam c ht₀ hu ht

/-- Global nonuniform asymptotic stability (`IsGNUAS`) of `shiftDiffField (ejemploM lam) c`. -/
theorem isGNUAS_shiftDiffField_ejemploM {lam : ℝ} (hlam : lam < 0) (c : Euc 4) :
    IsGNUAS (shiftDiffField (ejemploM lam) c) :=
  (isGUAS_shiftDiffField_ejemploM hlam c).isGNUAS

/-- Verification of `SatisfiesBNNMYC` on every spatial shift `shiftDiffField (ejemploM lam) c`. -/
theorem satisfiesBNNMYC_shiftDiffField_ejemploM {lam : ℝ} (hlam : lam < 0) (c : Euc 4) :
    SatisfiesBNNMYC (shiftDiffField (ejemploM lam) c) :=
  satisfiesBNNMYC_iff.mpr fun _ _ _ ↦ isGNUAS_shiftDiffField_ejemploM hlam c

/-- Repaired Remark 12 global uniform asymptotic stability (`IsGUAS`) of `ejemploM lam`. -/
theorem isGUAS_ejemploM {lam : ℝ} (hlam : lam < 0) : IsGUAS (ejemploM lam) := by
  have h0 := isGUAS_shiftDiffField_ejemploM hlam 0
  have hM0 := satisfiesG2_iff.mp (satisfiesG2_ejemploM lam)
  have hcongr (t₀ : ℝ) (ht₀ : 0 ≤ t₀) (u₀ : Euc 4) (u : ℝ → Euc 4)
      (hu : IsForwardSol (ejemploM lam) t₀ u₀ u) :
      IsForwardSol (shiftDiffField (ejemploM lam) 0) t₀ u₀ u := isForwardSol_iff.mpr ⟨hu.initial,
    fun t ht ↦ (hu.hasDerivWithinAt ht).congr_deriv (by rw [shiftDiffField_apply, add_zero,
      hM0 t (ht₀.trans ht), sub_zero])⟩
  rw [isGUAS_iff] at h0 ⊢
  exact ⟨fun η hη ↦ let ⟨δ, hδ, hb⟩ := h0.1 η hη
      ⟨δ, hδ, fun t₀ ht₀ u₀ hu₀ u hu t ht ↦ hb t₀ ht₀ u₀ hu₀ u (hcongr t₀ ht₀ u₀ u hu) t ht⟩,
    fun t₀ ht₀ u₀ u hu ↦ h0.2 t₀ ht₀ u₀ u (hcongr t₀ ht₀ u₀ u hu)⟩

/-- Repaired Remark 12 global nonuniform asymptotic stability (`IsGNUAS`) of `ejemploM lam`. -/
theorem isGNUAS_ejemploM {lam : ℝ} (hlam : lam < 0) : IsGNUAS (ejemploM lam) :=
  (isGUAS_ejemploM hlam).isGNUAS

/-- Verification of `SatisfiesBNNMYC` for `ejemploM lam` (`lam < 0`). -/
theorem satisfiesBNNMYC_ejemploM {lam : ℝ} (hlam : lam < 0) : SatisfiesBNNMYC (ejemploM lam) :=
  satisfiesBNNMYC_iff.mpr fun _ _ _ ↦ isGNUAS_ejemploM hlam

end Remark12

end Papers.arxiv_2108_06416
