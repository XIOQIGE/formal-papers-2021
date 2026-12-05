module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: U. A. Rozikov and S. S. Xudayarov,
   "Quadratic non-stochastic operators: Examples of splitted chaos", arXiv:2106.15958 (v1),
   https://arxiv.org/abs/2106.15958. Original paper copyright (c) 2021 U. A. Rozikov and
   S. S. Xudayarov, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Dynamics.IntervalMap.TentLogistic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2106_15958.SimplexOperators

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Two-Dimensional Non-Chaotic QnSO Model, Fixed Points, and Fréchet Jacobian

This module formalizes the parametric two-dimensional quadratic non-stochastic operator $V_3$
on $S^2$ (`nonChaoticCubic`), its planar reduction $W$ on the triangle
$T = \{(y, z) \mid 0 \le y, 0 \le z, y + z \le 1\}$ (`twoDimTriangle`,
`reducedPlanarOp`) via the homeomorphism `simplexThreeHomeomorphTriangle`,
the four fixed points $s_1, s_2, s_3, s_4$, the Fréchet derivative Jacobian matrix
`reducedPlanarJacobian` (derived from `fderiv`), the spectral hyperbolicity
classification (Proposition 1), global convergence of `logisticMap 3` on $(0, 1)$, and
boundary trajectory convergence for $a = 0$ and $a = 3$ (Remark 5) of Section 4.2 of
U. A. Rozikov and S. S. Xudayarov, *Quadratic non-stochastic operators: Examples of splitted chaos*
(`arXiv:2106.15958v1`).

All declarations in this module live in `namespace Papers.arxiv_2106_15958`.

## Main declarations

- **Simplex operator $V_3$ and planar reduction $W$**:
  `nonChaoticCubic`, `isSymmetricCubic_nonChaoticCubic`,
  `mapsTo_quadOp_nonChaoticCubic_iff`, `mapsTo_quadOp_nonChaoticCubic`,
  `isQuadNonStochasticOp_nonChaoticCubic`, `twoDimTriangle`,
  `isClosed_twoDimTriangle`, `isCompact_twoDimTriangle`,
  `nonempty_twoDimTriangle`, `mem_twoDimTriangle_of_mem_simplexSet`,
  `simplexThreeHomeomorphTriangle`,
  `reducedPlanarOp`, `continuous_reducedPlanarOp`,
  `mapsTo_reducedPlanarOp_twoDimTriangle_iff`,
  `mapsTo_reducedPlanarOp_twoDimTriangle`,
  `isTopologicalConjugacy_simplexThreeHomeomorphTriangle`,
  `reducedPlanarOp_swap`, `iterate_reducedPlanarOp_swap`,
  `mem_simplexSet_swap`, `quadOp_nonChaoticCubic_swap_apply`,
  `iterate_quadOp_nonChaoticCubic_swap_apply`,
  `tendsto_iterate_quadOp_swap`.
- **Fixed points $s_1, s_2, s_3, s_4$**:
  `fixedPtS1`, `fixedPtS2`, `fixedPtS3`, `fixedPtS4`,
  `triS1`, `triS2`, `triS3`, `triS4`,
  `reducedPlanarOp_eq_self_iff`, `quadOp_nonChaoticCubic_eq_self_iff`.
- **Fréchet Jacobian and Proposition 1**:
  `reducedPlanarVecOp`, `reducedPlanarJacobian`,
  `hasFDerivAt_reducedPlanarVecOp`, `toMatrix_fderiv_reducedPlanarVecOp`,
  `IsHyperbolicJacobian`, `IsAttractingJacobian`,
  `IsRepellingJacobian`, `IsSaddleJacobian`,
  `IsSemiRepellingJacobian`, `IsSemiAttractingJacobian`,
  `charpoly_reducedPlanarJacobian_triS1`, `charpoly_reducedPlanarJacobian_triS2`,
  `charpoly_reducedPlanarJacobian_triS3`, `charpoly_reducedPlanarJacobian_triS4`,
  `isHyperbolicJacobian_triS1`, `isRepellingJacobian_triS1`,
  `isSemiRepellingJacobian_triS2`, `isSemiRepellingJacobian_triS3`,
  `triS4_eigenvalue_mem_Ioo`, `isSemiAttractingJacobian_triS4`.
- **Logistic map $L_3$ and Remark 5 ($a = 0$, $a = 3$)**:
  `tendsto_iterate_logisticMap_three_of_mem_Ioo`,
  `iterate_logisticMap_three_boundary`,
  `quadOp_nonChaoticCubic_zero_two_eq`,
  `iterate_quadOp_nonChaoticCubic_zero_two_eq`,
  `tendsto_iterate_quadOp_nonChaoticCubic_zero_of_two_mem_Ioo`,
  `tendsto_iterate_quadOp_nonChaoticCubic_zero_of_two_eq_zero_of_one_mem_Ioo`,
  `tendsto_iterate_quadOp_nonChaoticCubic_zero_of_boundary`,
  `quadOp_nonChaoticCubic_three_one_eq`,
  `iterate_quadOp_nonChaoticCubic_three_one_eq`,
  `tendsto_iterate_quadOp_nonChaoticCubic_three_of_one_mem_Ioo`,
  `tendsto_iterate_quadOp_nonChaoticCubic_three_of_one_eq_zero_of_two_mem_Ioo`,
  `tendsto_iterate_quadOp_nonChaoticCubic_three_of_boundary`.

## Source correspondence

- `RX-nsQSO.tex`, Section 4.2 (lines 580–657):
  - Eq. `\label{V3}` (lines 581–595): `nonChaoticCubic`,
    `isSymmetricCubic_nonChaoticCubic`, `mapsTo_quadOp_nonChaoticCubic_iff`,
    `isQuadNonStochasticOp_nonChaoticCubic`.
  - Remark 5 (lines 596–601): `tendsto_iterate_quadOp_nonChaoticCubic_zero_*` and
    `tendsto_iterate_quadOp_nonChaoticCubic_three_*`.
  - Fixed points `\label{ss}` (lines 603–609): `fixedPtS1`–`fixedPtS4`,
    `quadOp_nonChaoticCubic_eq_self_iff`.
  - Planar operator `\label{W}` (lines 623–630): `twoDimTriangle`,
    `simplexThreeHomeomorphTriangle`, `reducedPlanarOp`,
    `isTopologicalConjugacy_simplexThreeHomeomorphTriangle`.
  - Jacobian & Proposition 1 (lines 611–657): `reducedPlanarJacobian`,
    `toMatrix_fderiv_reducedPlanarVecOp`, `IsHyperbolicJacobian`,
    `IsAttractingJacobian`, `IsRepellingJacobian`, `IsSaddleJacobian`,
    `IsSemiRepellingJacobian`, `IsSemiAttractingJacobian`,
    `isRepellingJacobian_triS1`, `isSemiRepellingJacobian_triS2`,
    `isSemiRepellingJacobian_triS3`, `triS4_eigenvalue_mem_Ioo`,
    `isSemiAttractingJacobian_triS4`.

## Formalization Notes

- For Proposition 1 (lines 646–648), the source paper relies on a Maple plot to conclude
  $0 < \lambda_1 < 1$ at $s_4$; we verify algebraically that
  $\lambda_1 = 3(a^2 - 3a + 3) / (a^2 - 3a + 9) \in (0, 1)$ for all $a \in (0, 3)$.
- For Remark 5 ($a = 0$ and $a = 3$), we supply complete trajectory convergence covering both
  interior and boundary initial conditions.
-/

@[expose] public section

open Filter Function Set
open scoped Topology

namespace Papers.arxiv_2106_15958

open Dynamics

private lemma forall_fin_three {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ k : Fin 3, P k :=
  fun k ↦ match k with | 0 => h0 | 1 => h1 | 2 => h2

/-! ### Operator V₃, symmetry, and simplex preservation -/

section NonChaoticCubicOp

/-- Cubic matrix of the two-dimensional QnSO $V_3$ on $S^2$ parameterized by $a \in \mathbb{R}$:
$P_{ii,0} = 1$, $P_{ij,0} = -1/2$ ($i \ne j$), $P_{01,1} = P_{02,2} = 3/2$,
$P_{12,1} = a/2$, and $P_{12,2} = (3 - a)/2$. -/
noncomputable def nonChaoticCubic (a : ℝ) : Fin 3 → Fin 3 → Fin 3 → ℝ :=
  fun i j k ↦
    if i = j then if k = 0 then 1 else 0
    else if k = 0 then -1 / 2
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then if k = 1 then 3 / 2 else 0
    else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then if k = 2 then 3 / 2 else 0
    else if k = 1 then a / 2 else (3 - a) / 2

/-- Definitional unfolding of `nonChaoticCubic`. -/
theorem nonChaoticCubic_def (a : ℝ) :
    nonChaoticCubic a = fun i j k : Fin 3 ↦
      if i = j then if k = 0 then 1 else 0
      else if k = 0 then -1 / 2
      else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then if k = 1 then 3 / 2 else 0
      else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then if k = 2 then 3 / 2 else 0
      else if k = 1 then a / 2 else (3 - a) / 2 := rfl

/-- Entrywise evaluation of `nonChaoticCubic`. -/
@[simp, grind =] theorem nonChaoticCubic_apply (a : ℝ) (i j k : Fin 3) :
    nonChaoticCubic a i j k =
      if i = j then if k = 0 then 1 else 0
      else if k = 0 then -1 / 2
      else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then if k = 1 then 3 / 2 else 0
      else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then if k = 2 then 3 / 2 else 0
      else if k = 1 then a / 2 else (3 - a) / 2 := rfl

/-- `nonChaoticCubic a` is symmetric in its first two indices. -/
theorem isSymmetricCubic_nonChaoticCubic (a : ℝ) :
    IsSymmetricCubic (nonChaoticCubic a) := by
  rw [isSymmetricCubic_iff]; intro i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp

/-- First coordinate of `quadOp (nonChaoticCubic a) x`. -/
theorem quadOp_nonChaoticCubic_zero_apply (a : ℝ) (x : Fin 3 → ℝ) :
    quadOp (nonChaoticCubic a) x 0 =
      x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 - x 0 * x 1 - x 0 * x 2 - x 1 * x 2 := by
  rw [quadOp_apply]; simp only [Fin.sum_univ_three, nonChaoticCubic_apply]; norm_num; ring

/-- Sum-of-squares identity for the first coordinate of `quadOp (nonChaoticCubic a) x`. -/
theorem quadOp_nonChaoticCubic_zero_eq_half_sum_sq (a : ℝ) (x : Fin 3 → ℝ) :
    quadOp (nonChaoticCubic a) x 0 =
      ((x 0 - x 1) ^ 2 + (x 1 - x 2) ^ 2 + (x 2 - x 0) ^ 2) / 2 := by
  rw [quadOp_nonChaoticCubic_zero_apply]; ring

/-- Second coordinate of `quadOp (nonChaoticCubic a) x`. -/
theorem quadOp_nonChaoticCubic_one_apply (a : ℝ) (x : Fin 3 → ℝ) :
    quadOp (nonChaoticCubic a) x 1 = 3 * x 0 * x 1 + a * x 1 * x 2 := by
  rw [quadOp_apply]; simp only [Fin.sum_univ_three, nonChaoticCubic_apply]; norm_num; ring

/-- Third coordinate of `quadOp (nonChaoticCubic a) x`. -/
theorem quadOp_nonChaoticCubic_two_apply (a : ℝ) (x : Fin 3 → ℝ) :
    quadOp (nonChaoticCubic a) x 2 = 3 * x 0 * x 2 + (3 - a) * x 1 * x 2 := by
  rw [quadOp_apply]; simp only [Fin.sum_univ_three, nonChaoticCubic_apply]; norm_num; ring

/-- Coordinate sum of `quadOp (nonChaoticCubic a) x`. -/
theorem sum_quadOp_nonChaoticCubic (a : ℝ) (x : Fin 3 → ℝ) :
    ∑ k : Fin 3, quadOp (nonChaoticCubic a) x k = (∑ i : Fin 3, x i) ^ 2 := by
  simp only [Fin.sum_univ_three, quadOp_nonChaoticCubic_zero_apply,
    quadOp_nonChaoticCubic_one_apply, quadOp_nonChaoticCubic_two_apply]
  ring

/-- `quadOp (nonChaoticCubic a)` preserves `simplexSet 3` if and only if $a \in [0, 3]$. -/
theorem mapsTo_quadOp_nonChaoticCubic_iff (a : ℝ) :
    Set.MapsTo (quadOp (nonChaoticCubic a)) (simplexSet 3) (simplexSet 3) ↔ a ∈ Icc 0 3 := by
  constructor
  · intro hmaps
    let x : Fin 3 → ℝ := fun i ↦ if i = 0 then 0 else 1 / 2
    have hx : x ∈ simplexSet 3 := by
      rw [mem_simplexSet_iff]
      refine ⟨fun i ↦ ?_, ?_⟩
      · fin_cases i <;> norm_num [x]
      · simp [Fin.sum_univ_three, x]; norm_num
    have hmem := hmaps hx
    have h1 := nonneg_of_mem_simplexSet hmem 1
    have h2 := nonneg_of_mem_simplexSet hmem 2
    rw [quadOp_nonChaoticCubic_one_apply] at h1
    rw [quadOp_nonChaoticCubic_two_apply] at h2
    simp only [x] at h1 h2
    norm_num at h1 h2
    exact ⟨by linarith, by linarith⟩
  · intro ha x hx
    rw [mem_simplexSet_iff] at hx ⊢
    refine ⟨forall_fin_three ?_ ?_ ?_, ?_⟩
    · rw [quadOp_nonChaoticCubic_zero_eq_half_sum_sq]
      positivity
    · rw [quadOp_nonChaoticCubic_one_apply]
      have hx0 := hx.1 0; have hx1 := hx.1 1; have hx2 := hx.1 2; have ha0 := ha.1
      nlinarith [mul_nonneg hx0 hx1, mul_nonneg hx1 hx2]
    · rw [quadOp_nonChaoticCubic_two_apply]
      have hx0 := hx.1 0; have hx1 := hx.1 1; have hx2 := hx.1 2
      have ha3 : 0 ≤ 3 - a := sub_nonneg.mpr ha.2
      nlinarith [mul_nonneg hx0 hx2, mul_nonneg hx1 hx2]
    · rw [sum_quadOp_nonChaoticCubic, hx.2, one_pow]

/-- For $a \in [0, 3]$, `quadOp (nonChaoticCubic a)` preserves `simplexSet 3`. -/
theorem mapsTo_quadOp_nonChaoticCubic {a : ℝ} (ha : a ∈ Icc 0 3) :
    Set.MapsTo (quadOp (nonChaoticCubic a)) (simplexSet 3) (simplexSet 3) :=
  (mapsTo_quadOp_nonChaoticCubic_iff a).mpr ha

/-- For every $a \in [0, 3]$, `nonChaoticCubic a` defines a QnSO on `simplexSet 3`. -/
theorem isQuadNonStochasticOp_nonChaoticCubic {a : ℝ} (ha : a ∈ Icc 0 3) :
    IsQuadNonStochasticOp (nonChaoticCubic a) := by
  rw [isQuadNonStochasticOp_iff]
  refine ⟨isSymmetricCubic_nonChaoticCubic a, mapsTo_quadOp_nonChaoticCubic ha, 0, 1, 0,
    by decide, ?_⟩
  simp only [nonChaoticCubic_apply]
  norm_num

/-- Coordinate-swap conjugacy between `nonChaoticCubic a` and `nonChaoticCubic (3 - a)`. -/
theorem quadOp_nonChaoticCubic_swap_apply (a : ℝ) (x : Fin 3 → ℝ) :
    (quadOp (nonChaoticCubic a) (x ∘ Equiv.swap (1 : Fin 3) 2)) ∘ Equiv.swap (1 : Fin 3) 2 =
      quadOp (nonChaoticCubic (3 - a)) x := by
  have h0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
  have h1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
  have h2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
  refine funext (forall_fin_three ?_ ?_ ?_)
  · simp only [Function.comp_apply, h0, quadOp_nonChaoticCubic_zero_apply, h1, h2]; ring
  · simp only [Function.comp_apply, h1, quadOp_nonChaoticCubic_two_apply, h0, h2,
      quadOp_nonChaoticCubic_one_apply]; ring
  · simp only [Function.comp_apply, h2, quadOp_nonChaoticCubic_one_apply, h0, h1,
      quadOp_nonChaoticCubic_two_apply]; ring

/-- Iterated coordinate-swap conjugacy between `nonChaoticCubic a` and
`nonChaoticCubic (3 - a)`. -/
theorem iterate_quadOp_nonChaoticCubic_swap_apply (a : ℝ) (n : ℕ) (x : Fin 3 → ℝ) :
    ((quadOp (nonChaoticCubic a))^[n] (x ∘ Equiv.swap (1 : Fin 3) 2)) ∘ Equiv.swap (1 : Fin 3) 2 =
      (quadOp (nonChaoticCubic (3 - a)))^[n] x := by
  induction n generalizing x with
  | zero =>
    ext k
    simp [Function.comp_apply]
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hcomp :
        (quadOp (nonChaoticCubic a))^[n] (x ∘ Equiv.swap (1 : Fin 3) 2) =
          ((quadOp (nonChaoticCubic (3 - a)))^[n] x) ∘ Equiv.swap (1 : Fin 3) 2 := by
      ext k
      have hk := congrFun (ih x) ((Equiv.swap (1 : Fin 3) 2) k)
      simpa [Function.comp_apply] using hk
    rw [hcomp, quadOp_nonChaoticCubic_swap_apply]

/-- Swapping coordinates $1 \leftrightarrow 2$ preserves membership in `simplexSet 3`. -/
theorem mem_simplexSet_swap {x : Fin 3 → ℝ} (hx : x ∈ simplexSet 3) :
    x ∘ Equiv.swap (1 : Fin 3) 2 ∈ simplexSet 3 := by
  have h0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
  have h1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
  have h2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
  rw [mem_simplexSet_iff]
  refine ⟨fun i ↦ nonneg_of_mem_simplexSet hx _, ?_⟩
  have hs := sum_eq_one_of_mem_simplexSet hx
  simp only [Fin.sum_univ_three, Function.comp_apply, h0, h1, h2] at hs ⊢
  linarith

/-- Trajectory convergence transport under the coordinate swap $1 \leftrightarrow 2$ between
`nonChaoticCubic a` and `nonChaoticCubic (3 - a)`. -/
theorem tendsto_iterate_quadOp_swap {a : ℝ} {x L : Fin 3 → ℝ}
    (hlim : Tendsto (fun n : ℕ ↦ (quadOp (nonChaoticCubic a))^[n] (x ∘ Equiv.swap (1 : Fin 3) 2))
      atTop (nhds L)) :
    Tendsto (fun n : ℕ ↦ (quadOp (nonChaoticCubic (3 - a)))^[n] x) atTop
      (nhds (L ∘ Equiv.swap (1 : Fin 3) 2)) := by
  have heq : (fun n : ℕ ↦ (quadOp (nonChaoticCubic (3 - a)))^[n] x) =
      fun n ↦ ((quadOp (nonChaoticCubic a))^[n] (x ∘ Equiv.swap (1 : Fin 3) 2)) ∘
        Equiv.swap (1 : Fin 3) 2 := by
    ext n i
    exact (congrFun (iterate_quadOp_nonChaoticCubic_swap_apply a n x) i).symm
  rw [heq, tendsto_pi_nhds]
  intro i
  exact (tendsto_pi_nhds.mp hlim) (Equiv.swap (1 : Fin 3) 2 i)

end NonChaoticCubicOp

/-! ### Planar triangle carrier, reduced operator W, and conjugacy -/

section ReducedPlanarOperator

/-- The planar triangle $T = \{(y, z) \in \mathbb{R}^2 \mid y \ge 0,\; z \ge 0,\; y + z \le 1\}$.
-/
def twoDimTriangle : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

/-- Definitional unfolding of `twoDimTriangle`. -/
theorem twoDimTriangle_def :
    twoDimTriangle = {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} :=
  rfl
/-- Membership characterization for `twoDimTriangle`. -/
@[simp, grind =]
theorem mem_twoDimTriangle_iff {p : ℝ × ℝ} :
    p ∈ twoDimTriangle ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1 :=
  Iff.rfl
/-- `twoDimTriangle` is closed in `ℝ × ℝ`. -/
theorem isClosed_twoDimTriangle : IsClosed twoDimTriangle := by
  rw [twoDimTriangle_def]
  have h1 : IsClosed {p : ℝ × ℝ | 0 ≤ p.1} := isClosed_Ici.preimage continuous_fst
  have h2 : IsClosed {p : ℝ × ℝ | 0 ≤ p.2} := isClosed_Ici.preimage continuous_snd
  have h3 : IsClosed {p : ℝ × ℝ | p.1 + p.2 ≤ 1} :=
    isClosed_Iic.preimage (continuous_fst.add continuous_snd)
  exact h1.inter (h2.inter h3)

/-- `twoDimTriangle` is compact in `ℝ × ℝ`. -/
theorem isCompact_twoDimTriangle : IsCompact twoDimTriangle := by
  refine IsCompact.of_isClosed_subset
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1)))
    isClosed_twoDimTriangle ?_
  intro p hp
  rw [mem_twoDimTriangle_iff] at hp
  exact ⟨⟨hp.1, by linarith⟩, ⟨hp.2.1, by linarith⟩⟩

/-- `twoDimTriangle` is nonempty. -/
theorem nonempty_twoDimTriangle : twoDimTriangle.Nonempty :=
  ⟨(0, 0), by norm_num⟩

/-- Projection $(x_1, x_2)$ of any point $x \in S^2$ lies in `twoDimTriangle`. -/
theorem mem_twoDimTriangle_of_mem_simplexSet {x : Fin 3 → ℝ} (hx : x ∈ simplexSet 3) :
    (x 1, x 2) ∈ twoDimTriangle := by
  have hx' := mem_simplexSet_iff.mp hx
  refine ⟨hx'.1 1, hx'.1 2, ?_⟩
  have hsum : x 0 + x 1 + x 2 = 1 := by simpa [Fin.sum_univ_three] using hx'.2
  linarith [hx'.1 0]

/-- Canonical homeomorphism `↥(simplexSet 3) ≃ₜ ↥twoDimTriangle` projecting $(x, y, z) \mapsto
(y, z)$ with inverse $(y, z) \mapsto (1 - y - z, y, z)$. -/
noncomputable def simplexThreeHomeomorphTriangle : ↥(simplexSet 3) ≃ₜ ↥twoDimTriangle where
  toFun x := ⟨(x.1 1, x.1 2), mem_twoDimTriangle_of_mem_simplexSet x.2⟩
  invFun p := ⟨fun i : Fin 3 ↦ if i = 0 then 1 - p.1.1 - p.1.2 else if i = 1 then p.1.1 else p.1.2,
    by
      have hp := mem_twoDimTriangle_iff.mp p.2
      rw [mem_simplexSet_iff]
      refine ⟨fun i ↦ ?_, ?_⟩
      · fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]; linarith
        · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]; exact hp.1
        · simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hp.2.1
      · simp [Fin.sum_univ_three]; ring⟩
  left_inv x := by
    ext i
    have hsum : x.1 0 + x.1 1 + x.1 2 = 1 := by
      simpa [Fin.sum_univ_three] using sum_eq_one_of_mem_simplexSet x.2
    fin_cases i
    · simp; linarith
    · simp
    · simp
  right_inv p := by ext <;> simp
  continuous_toFun :=
    Continuous.subtype_mk
      (((continuous_apply 1).comp continuous_subtype_val).prodMk
        ((continuous_apply 2).comp continuous_subtype_val))
      fun x ↦ mem_twoDimTriangle_of_mem_simplexSet x.2
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    fin_cases i <;> dsimp <;> fun_prop

/-- Definitional unfolding of `simplexThreeHomeomorphTriangle` at a point.
-/
theorem simplexThreeHomeomorphTriangle_def (x : ↥(simplexSet 3)) :
    (simplexThreeHomeomorphTriangle x : ℝ × ℝ) = (x.1 1, x.1 2) :=
  rfl
/-- Evaluation of `simplexThreeHomeomorphTriangle` in `ℝ × ℝ`. -/
@[simp]
theorem simplexThreeHomeomorphTriangle_apply (x : ↥(simplexSet 3)) :
    (simplexThreeHomeomorphTriangle x : ℝ × ℝ) = (x.1 1, x.1 2) :=
  rfl
/-- Inverse evaluation of `simplexThreeHomeomorphTriangle` in `Fin 3 → ℝ`.
-/
@[simp]
theorem simplexThreeHomeomorphTriangle_symm_apply (p : ↥twoDimTriangle) (i : Fin 3) :
    ((simplexThreeHomeomorphTriangle.symm p : ↥(simplexSet 3)).1 i) =
      if i = 0 then 1 - p.1.1 - p.1.2 else if i = 1 then p.1.1 else p.1.2 :=
  rfl
/-- Reduced planar operator $W(y, z) = (y(3 - 3y + (a - 3)z),\, z(3 - ay - 3z))$ on
$\mathbb{R}^2$. -/
def reducedPlanarOp (a : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * (3 - 3 * p.1 + (a - 3) * p.2), p.2 * (3 - a * p.1 - 3 * p.2))

/-- Definitional unfolding of `reducedPlanarOp`. -/
theorem reducedPlanarOp_def (a : ℝ) :
    reducedPlanarOp a =
      fun p : ℝ × ℝ ↦ (p.1 * (3 - 3 * p.1 + (a - 3) * p.2), p.2 * (3 - a * p.1 - 3 * p.2)) :=
  rfl
/-- Pointwise evaluation of `reducedPlanarOp`. -/
@[simp, grind =]
theorem reducedPlanarOp_apply (a : ℝ) (p : ℝ × ℝ) :
    reducedPlanarOp a p =
      (p.1 * (3 - 3 * p.1 + (a - 3) * p.2), p.2 * (3 - a * p.1 - 3 * p.2)) :=
  rfl
/-- Continuity of `reducedPlanarOp a` on `ℝ × ℝ`. -/
theorem continuous_reducedPlanarOp (a : ℝ) : Continuous (reducedPlanarOp a) := by
  rw [reducedPlanarOp_def]
  fun_prop

/-- Intertwining equation between `quadOp (nonChaoticCubic a)` on `simplexSet 3` and
`reducedPlanarOp a` on `ℝ × ℝ`. -/
theorem quadOp_nonChaoticCubic_proj_eq (a : ℝ) {x : Fin 3 → ℝ} (hx : x ∈ simplexSet 3) :
    (quadOp (nonChaoticCubic a) x 1, quadOp (nonChaoticCubic a) x 2) =
      reducedPlanarOp a (x 1, x 2) := by
  have hsum : x 0 + x 1 + x 2 = 1 := by
    simpa [Fin.sum_univ_three] using sum_eq_one_of_mem_simplexSet hx
  have hx0 : x 0 = 1 - x 1 - x 2 := by linarith
  ext
  · rw [quadOp_nonChaoticCubic_one_apply, reducedPlanarOp_apply, hx0]; ring
  · rw [quadOp_nonChaoticCubic_two_apply, reducedPlanarOp_apply, hx0]; ring

/-- `reducedPlanarOp a` preserves `twoDimTriangle` if and only if $a \in [0, 3]$. -/
theorem mapsTo_reducedPlanarOp_twoDimTriangle_iff (a : ℝ) :
    Set.MapsTo (reducedPlanarOp a) twoDimTriangle twoDimTriangle ↔ a ∈ Icc 0 3 := by
  constructor
  · intro hmaps
    have hmem := hmaps (x := (1 / 2, 1 / 2)) (by norm_num)
    rw [mem_twoDimTriangle_iff, reducedPlanarOp_apply] at hmem
    norm_num at hmem
    exact ⟨by linarith, by linarith⟩
  · intro ha p hp
    let q : ↥twoDimTriangle := ⟨p, hp⟩
    let x := simplexThreeHomeomorphTriangle.symm q
    have hx_img := mapsTo_quadOp_nonChaoticCubic ha x.2
    have hproj := quadOp_nonChaoticCubic_proj_eq a x.2
    have hx1 : x.1 1 = p.1 := by simp [x, q]
    have hx2 : x.1 2 = p.2 := by simp [x, q]
    rw [hx1, hx2] at hproj
    have hq' := mem_twoDimTriangle_iff.mp
      (simplexThreeHomeomorphTriangle ⟨quadOp (nonChaoticCubic a) x.1, hx_img⟩).2
    rw [simplexThreeHomeomorphTriangle_apply, hproj] at hq'
    exact hq'

/-- For $a \in [0, 3]$, `reducedPlanarOp a` preserves `twoDimTriangle`. -/
theorem mapsTo_reducedPlanarOp_twoDimTriangle {a : ℝ} (ha : a ∈ Icc 0 3) :
    Set.MapsTo (reducedPlanarOp a) twoDimTriangle twoDimTriangle :=
  (mapsTo_reducedPlanarOp_twoDimTriangle_iff a).mpr ha

/-- For $a \in [0, 3]$, `simplexThreeHomeomorphTriangle` is a topological conjugacy between
`quadOp (nonChaoticCubic a)` on `simplexSet 3` and `reducedPlanarOp a` on `twoDimTriangle`. -/
theorem isTopologicalConjugacy_simplexThreeHomeomorphTriangle {a : ℝ} (ha : a ∈ Icc 0 3) :
    simplexThreeHomeomorphTriangle.IsTopologicalConjugacy
      ((mapsTo_quadOp_nonChaoticCubic ha).restrict
        (quadOp (nonChaoticCubic a)) (simplexSet 3) (simplexSet 3))
      ((mapsTo_reducedPlanarOp_twoDimTriangle ha).restrict
        (reducedPlanarOp a) twoDimTriangle twoDimTriangle) := by
  rw [Homeomorph.isTopologicalConjugacy_iff]
  intro x
  exact Subtype.ext (quadOp_nonChaoticCubic_proj_eq a x.2)

/-- Swapping the planar coordinates $(y, z) \mapsto (z, y)$ conjugates `reducedPlanarOp a` to
`reducedPlanarOp (3 - a)`. -/
theorem reducedPlanarOp_swap (a : ℝ) (p : ℝ × ℝ) :
    Prod.swap (reducedPlanarOp a (Prod.swap p)) = reducedPlanarOp (3 - a) p := by
  ext <;> dsimp [reducedPlanarOp] <;> ring

/-- Iterated swap conjugacy between `reducedPlanarOp a` and `reducedPlanarOp (3 - a)`. -/
theorem iterate_reducedPlanarOp_swap (a : ℝ) (n : ℕ) (p : ℝ × ℝ) :
    Prod.swap ((reducedPlanarOp a)^[n] (Prod.swap p)) = (reducedPlanarOp (3 - a))^[n] p := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hstep :
        (reducedPlanarOp a)^[n] (Prod.swap p) = Prod.swap ((reducedPlanarOp (3 - a))^[n] p) := by
      rw [← ih p, Prod.swap_swap]
    rw [hstep, reducedPlanarOp_swap]

end ReducedPlanarOperator

/-! ### Fixed points s₁, s₂, s₃, s₄ and classification -/

section FixedPoints

private lemma quad_denom_pos (a : ℝ) : 0 < a ^ 2 - 3 * a + 9 := by
  nlinarith [sq_nonneg (a - 3 / 2)]

private lemma quad_num_pos (a : ℝ) : 0 < a ^ 2 - 3 * a + 3 := by
  nlinarith [sq_nonneg (a - 3 / 2)]

/-- Fixed point $s_1 = (1, 0, 0) \in S^2$. -/
def fixedPtS1 : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 else 0
/-- Definitional unfolding of `fixedPtS1`. -/
theorem fixedPtS1_def : fixedPtS1 = fun i : Fin 3 ↦ if i = 0 then 1 else 0 := rfl
/-- Coordinate evaluation of `fixedPtS1`. -/
@[simp, grind =] theorem fixedPtS1_apply (i : Fin 3) :
    fixedPtS1 i = if i = 0 then 1 else 0 := rfl

/-- Fixed point $s_2 = (1/3, 0, 2/3) \in S^2$. -/
noncomputable def fixedPtS2 : Fin 3 → ℝ :=
  fun i ↦ if i = 0 then 1 / 3 else if i = 1 then 0 else 2 / 3
/-- Definitional unfolding of `fixedPtS2`. -/
theorem fixedPtS2_def :
    fixedPtS2 = fun i : Fin 3 ↦ if i = 0 then 1 / 3 else if i = 1 then 0 else 2 / 3 := rfl
/-- Coordinate evaluation of `fixedPtS2`. -/
@[simp, grind =] theorem fixedPtS2_apply (i : Fin 3) :
    fixedPtS2 i = if i = 0 then 1 / 3 else if i = 1 then 0 else 2 / 3 := rfl

/-- Fixed point $s_3 = (1/3, 2/3, 0) \in S^2$. -/
noncomputable def fixedPtS3 : Fin 3 → ℝ :=
  fun i ↦ if i = 0 then 1 / 3 else if i = 1 then 2 / 3 else 0
/-- Definitional unfolding of `fixedPtS3`. -/
theorem fixedPtS3_def :
    fixedPtS3 = fun i : Fin 3 ↦ if i = 0 then 1 / 3 else if i = 1 then 2 / 3 else 0 := rfl
/-- Coordinate evaluation of `fixedPtS3`. -/
@[simp, grind =] theorem fixedPtS3_apply (i : Fin 3) :
    fixedPtS3 i = if i = 0 then 1 / 3 else if i = 1 then 2 / 3 else 0 := rfl

/-- Fixed point $s_4 = \frac{1}{a^2 - 3a + 9}(a^2 - 3a + 3,\, 2a,\, 2(3 - a)) \in S^2$. -/
noncomputable def fixedPtS4 (a : ℝ) : Fin 3 → ℝ :=
  let d := a ^ 2 - 3 * a + 9
  fun i ↦ if i = 0 then (a ^ 2 - 3 * a + 3) / d else if i = 1 then (2 * a) / d else
    (2 * (3 - a)) / d
/-- Definitional unfolding of `fixedPtS4`. -/
theorem fixedPtS4_def (a : ℝ) :
    fixedPtS4 a = fun i : Fin 3 ↦
      if i = 0 then (a ^ 2 - 3 * a + 3) / (a ^ 2 - 3 * a + 9)
      else if i = 1 then (2 * a) / (a ^ 2 - 3 * a + 9)
      else (2 * (3 - a)) / (a ^ 2 - 3 * a + 9) := rfl
/-- Coordinate evaluation of `fixedPtS4`. -/
@[simp, grind =] theorem fixedPtS4_apply (a : ℝ) (i : Fin 3) :
    fixedPtS4 a i =
      if i = 0 then (a ^ 2 - 3 * a + 3) / (a ^ 2 - 3 * a + 9)
      else if i = 1 then (2 * a) / (a ^ 2 - 3 * a + 9)
      else (2 * (3 - a)) / (a ^ 2 - 3 * a + 9) := rfl

/-- Planar representative $(0, 0) \in T$ of $s_1$. -/
def triS1 : ℝ × ℝ := (0, 0)
/-- Definitional unfolding of `triS1`. -/
theorem triS1_def : triS1 = (0, 0) := rfl
/-- First coordinate of `triS1`. -/
@[simp, grind =] theorem triS1_fst : triS1.1 = 0 := rfl
/-- Second coordinate of `triS1`. -/
@[simp, grind =] theorem triS1_snd : triS1.2 = 0 := rfl
/-- Planar representative $(0, 2/3) \in T$ of $s_2$. -/
noncomputable def triS2 : ℝ × ℝ := (0, 2 / 3)
/-- Definitional unfolding of `triS2`. -/
theorem triS2_def : triS2 = (0, 2 / 3) := rfl
/-- First coordinate of `triS2`. -/
@[simp, grind =] theorem triS2_fst : triS2.1 = 0 := rfl
/-- Second coordinate of `triS2`. -/
@[simp, grind =] theorem triS2_snd : triS2.2 = 2 / 3 := rfl
/-- Planar representative $(2/3, 0) \in T$ of $s_3$. -/
noncomputable def triS3 : ℝ × ℝ := (2 / 3, 0)
/-- Definitional unfolding of `triS3`. -/
theorem triS3_def : triS3 = (2 / 3, 0) := rfl
/-- First coordinate of `triS3`. -/
@[simp, grind =] theorem triS3_fst : triS3.1 = 2 / 3 := rfl
/-- Second coordinate of `triS3`. -/
@[simp, grind =] theorem triS3_snd : triS3.2 = 0 := rfl
/-- Planar representative $(2a / (a^2 - 3a + 9),\, 2(3 - a) / (a^2 - 3a + 9)) \in T$ of $s_4$. -/
noncomputable def triS4 (a : ℝ) : ℝ × ℝ :=
  ((2 * a) / (a ^ 2 - 3 * a + 9), (2 * (3 - a)) / (a ^ 2 - 3 * a + 9))
/-- Definitional unfolding of `triS4`. -/
theorem triS4_def (a : ℝ) :
    triS4 a = ((2 * a) / (a ^ 2 - 3 * a + 9), (2 * (3 - a)) / (a ^ 2 - 3 * a + 9)) := rfl
/-- First coordinate of `triS4`. -/
@[simp, grind =] theorem triS4_fst (a : ℝ) : (triS4 a).1 = (2 * a) / (a ^ 2 - 3 * a + 9) := rfl
/-- Second coordinate of `triS4`. -/
@[simp, grind =] theorem triS4_snd (a : ℝ) : (triS4 a).2 = (2 * (3 - a)) / (a ^ 2 - 3 * a + 9) :=
  rfl
/-- `fixedPtS1` belongs to `simplexSet 3`. -/
theorem fixedPtS1_mem_simplexSet : fixedPtS1 ∈ simplexSet 3 := by
  rw [mem_simplexSet_iff]
  refine ⟨fun i ↦ ?_, by simp⟩
  fin_cases i <;> norm_num

/-- `fixedPtS2` belongs to `simplexSet 3`. -/
theorem fixedPtS2_mem_simplexSet : fixedPtS2 ∈ simplexSet 3 := by
  rw [mem_simplexSet_iff]
  refine ⟨fun i ↦ ?_, by simp [Fin.sum_univ_three]; norm_num⟩
  fin_cases i <;> norm_num

/-- `fixedPtS3` belongs to `simplexSet 3`. -/
theorem fixedPtS3_mem_simplexSet : fixedPtS3 ∈ simplexSet 3 := by
  rw [mem_simplexSet_iff]
  refine ⟨fun i ↦ ?_, by simp [Fin.sum_univ_three]; norm_num⟩
  fin_cases i <;> norm_num

/-- For $a \in [0, 3]$, `fixedPtS4 a` belongs to `simplexSet 3`. -/
theorem fixedPtS4_mem_simplexSet {a : ℝ} (ha : a ∈ Icc 0 3) :
    fixedPtS4 a ∈ simplexSet 3 := by
  have hd : 0 < a ^ 2 - 3 * a + 9 := quad_denom_pos a
  rw [mem_simplexSet_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i
    · exact div_nonneg (quad_num_pos a).le hd.le
    · exact div_nonneg (mul_nonneg zero_le_two ha.1) hd.le
    · exact div_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr ha.2)) hd.le
  · simp only [Fin.sum_univ_three, fixedPtS4_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq]
    have hsq : a ^ 2 - 3 * a + 9 = (a - 3 / 2) ^ 2 + 27 / 4 := by ring
    rw [hsq]
    field_simp
    ring

/-- `triS1` belongs to `twoDimTriangle`. -/
theorem triS1_mem_twoDimTriangle : triS1 ∈ twoDimTriangle := by norm_num
/-- `triS2` belongs to `twoDimTriangle`. -/
theorem triS2_mem_twoDimTriangle : triS2 ∈ twoDimTriangle := by norm_num
/-- `triS3` belongs to `twoDimTriangle`. -/
theorem triS3_mem_twoDimTriangle : triS3 ∈ twoDimTriangle := by norm_num
/-- For $a \in [0, 3]$, `triS4 a` belongs to `twoDimTriangle`. -/
theorem triS4_mem_twoDimTriangle {a : ℝ} (ha : a ∈ Icc 0 3) : triS4 a ∈ twoDimTriangle := by
  have hd : 0 < a ^ 2 - 3 * a + 9 := quad_denom_pos a
  rw [mem_twoDimTriangle_iff]
  refine ⟨div_nonneg (mul_nonneg zero_le_two ha.1) hd.le,
    div_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr ha.2)) hd.le, ?_⟩
  rw [triS4_fst, triS4_snd, ← add_div, div_le_one hd]
  nlinarith [sq_nonneg (a - 3 / 2)]

/-- `simplexThreeHomeomorphTriangle` maps `fixedPtS1` to `triS1`. -/
theorem simplexThreeHomeomorphTriangle_fixedPtS1 :
    (simplexThreeHomeomorphTriangle ⟨fixedPtS1, fixedPtS1_mem_simplexSet⟩ : ℝ × ℝ) = triS1 := by
  ext <;> simp
/-- `simplexThreeHomeomorphTriangle` maps `fixedPtS2` to `triS2`. -/
theorem simplexThreeHomeomorphTriangle_fixedPtS2 :
    (simplexThreeHomeomorphTriangle ⟨fixedPtS2, fixedPtS2_mem_simplexSet⟩ : ℝ × ℝ) = triS2 := by
  ext <;> simp
/-- `simplexThreeHomeomorphTriangle` maps `fixedPtS3` to `triS3`. -/
theorem simplexThreeHomeomorphTriangle_fixedPtS3 :
    (simplexThreeHomeomorphTriangle ⟨fixedPtS3, fixedPtS3_mem_simplexSet⟩ : ℝ × ℝ) = triS3 := by
  ext <;> simp
/-- `simplexThreeHomeomorphTriangle` maps `fixedPtS4 a` to `triS4 a`. -/
theorem simplexThreeHomeomorphTriangle_fixedPtS4 {a : ℝ} (ha : a ∈ Icc 0 3) :
    (simplexThreeHomeomorphTriangle ⟨fixedPtS4 a, fixedPtS4_mem_simplexSet ha⟩ : ℝ × ℝ) =
      triS4 a := by
  ext <;> simp

/-- Fixed points of `reducedPlanarOp a` in `ℝ × ℝ` are precisely `triS1`, `triS2`, `triS3`,
and `triS4 a`. -/
theorem reducedPlanarOp_eq_self_iff (a : ℝ) (p : ℝ × ℝ) :
    reducedPlanarOp a p = p ↔ p = triS1 ∨ p = triS2 ∨ p = triS3 ∨ p = triS4 a := by
  constructor
  · intro hp
    have h1 := congrArg Prod.fst hp
    have h2 := congrArg Prod.snd hp
    simp only [reducedPlanarOp_apply] at h1 h2
    have hf1 : p.1 * (2 - 3 * p.1 + (a - 3) * p.2) = 0 := by linarith
    have hf2 : p.2 * (2 - a * p.1 - 3 * p.2) = 0 := by linarith
    rcases mul_eq_zero.mp hf1 with hy0 | hy1 <;> rcases mul_eq_zero.mp hf2 with hz0 | hz1
    · exact Or.inl (Prod.ext hy0 hz0)
    · refine Or.inr (Or.inl (Prod.ext hy0 ?_))
      rw [hy0] at hz1; rw [triS2_snd]; linarith
    · refine Or.inr (Or.inr (Or.inl (Prod.ext ?_ hz0)))
      rw [hz0] at hy1; rw [triS3_fst]; linarith
    · have hd : a ^ 2 - 3 * a + 9 ≠ 0 := (quad_denom_pos a).ne'
      refine Or.inr (Or.inr (Or.inr (Prod.ext ?_ ?_)))
      · rw [triS4_fst, eq_div_iff hd]
        linear_combination -3 * hy1 - (a - 3) * hz1
      · rw [triS4_snd, eq_div_iff hd]
        linear_combination a * hy1 - 3 * hz1
  · rintro (rfl | rfl | rfl | rfl)
    · exact Prod.ext (by simp [reducedPlanarOp_apply]) (by simp [reducedPlanarOp_apply])
    · exact Prod.ext (by simp [reducedPlanarOp_apply]) (by norm_num [reducedPlanarOp_apply])
    · exact Prod.ext (by norm_num [reducedPlanarOp_apply]) (by simp [reducedPlanarOp_apply])
    · have hd : a ^ 2 - 3 * a + 9 = (a - 3 / 2) ^ 2 + 27 / 4 := by ring
      ext <;> simp only [reducedPlanarOp_apply, triS4_fst, triS4_snd, hd] <;> field_simp <;> ring

/-- Fixed points of `quadOp (nonChaoticCubic a)` in `simplexSet 3` are precisely `fixedPtS1`,
`fixedPtS2`, `fixedPtS3`, and `fixedPtS4 a`. -/
theorem quadOp_nonChaoticCubic_eq_self_iff {a : ℝ} (ha : a ∈ Icc 0 3) {x : Fin 3 → ℝ}
    (hx : x ∈ simplexSet 3) :
    quadOp (nonChaoticCubic a) x = x ↔
      x = fixedPtS1 ∨ x = fixedPtS2 ∨ x = fixedPtS3 ∨ x = fixedPtS4 a := by
  have hsum : x 0 + x 1 + x 2 = 1 := by
    simpa [Fin.sum_univ_three] using sum_eq_one_of_mem_simplexSet hx
  have hiff :
      quadOp (nonChaoticCubic a) x = x ↔ reducedPlanarOp a (x 1, x 2) = (x 1, x 2) := by
    constructor
    · intro hfix; rw [← quadOp_nonChaoticCubic_proj_eq a hx, hfix]
    · intro hp
      have hproj := quadOp_nonChaoticCubic_proj_eq a hx
      rw [hp] at hproj
      have hx1 : quadOp (nonChaoticCubic a) x 1 = x 1 := congrArg Prod.fst hproj
      have hx2 : quadOp (nonChaoticCubic a) x 2 = x 2 := congrArg Prod.snd hproj
      have hsum' := sum_quadOp_nonChaoticCubic a x
      rw [sum_eq_one_of_mem_simplexSet hx, one_pow] at hsum'
      simp only [Fin.sum_univ_three] at hsum'
      refine funext (forall_fin_three ?_ hx1 hx2)
      linarith
  rw [hiff, reducedPlanarOp_eq_self_iff]
  have hmatch (q : Fin 3 → ℝ) (hq : q ∈ simplexSet 3) :
      (x 1, x 2) = (q 1, q 2) ↔ x = q := by
    have hqsum : q 0 + q 1 + q 2 = 1 := by
      simpa [Fin.sum_univ_three] using sum_eq_one_of_mem_simplexSet hq
    constructor
    · intro heq
      have heq1 : x 1 = q 1 := congrArg Prod.fst heq
      have heq2 : x 2 = q 2 := congrArg Prod.snd heq
      refine funext (forall_fin_three ?_ heq1 heq2)
      linarith
    · intro heq; rw [heq]
  have htri1 : triS1 = (fixedPtS1 1, fixedPtS1 2) := by ext <;> simp
  have htri2 : triS2 = (fixedPtS2 1, fixedPtS2 2) := by ext <;> simp
  have htri3 : triS3 = (fixedPtS3 1, fixedPtS3 2) := by ext <;> simp
  have htri4 : triS4 a = (fixedPtS4 a 1, fixedPtS4 a 2) := by ext <;> simp
  rw [htri1, htri2, htri3, htri4,
    hmatch fixedPtS1 fixedPtS1_mem_simplexSet,
    hmatch fixedPtS2 fixedPtS2_mem_simplexSet,
    hmatch fixedPtS3 fixedPtS3_mem_simplexSet,
    hmatch (fixedPtS4 a) (fixedPtS4_mem_simplexSet ha)]

end FixedPoints

/-! ### Fréchet Jacobian, eigenvalues, and Proposition 1 -/

section FrechetJacobianAndEigenvalues

/-- Vector form `Fin 2 → ℝ → Fin 2 → ℝ` of `reducedPlanarOp a`. -/
def reducedPlanarVecOp (a : ℝ) (v : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then (reducedPlanarOp a (v 0, v 1)).1 else (reducedPlanarOp a (v 0, v 1)).2

/-- Definitional unfolding of `reducedPlanarVecOp`. -/
theorem reducedPlanarVecOp_def (a : ℝ) :
    reducedPlanarVecOp a =
      fun v i ↦ if i = 0 then (reducedPlanarOp a (v 0, v 1)).1
        else (reducedPlanarOp a (v 0, v 1)).2 := rfl

/-- Coordinate evaluation of `reducedPlanarVecOp`. -/
@[simp, grind =]
theorem reducedPlanarVecOp_apply (a : ℝ) (v : Fin 2 → ℝ) (i : Fin 2) :
    reducedPlanarVecOp a v i =
      if i = 0 then v 0 * (3 - 3 * v 0 + (a - 3) * v 1)
      else v 1 * (3 - a * v 0 - 3 * v 1) := by
  fin_cases i <;> simp [reducedPlanarVecOp, reducedPlanarOp_apply]

/-- Jacobian matrix $J_W(y, z)$ of the reduced planar operator $W$ at $(y, z) \in \mathbb{R}^2$.
-/
def reducedPlanarJacobian (a : ℝ) (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then 3 - 6 * p.1 + (a - 3) * p.2 else (a - 3) * p.1
    else
      if j = 0 then -a * p.2 else 3 - a * p.1 - 6 * p.2

/-- Definitional unfolding of `reducedPlanarJacobian`. -/
theorem reducedPlanarJacobian_def (a : ℝ) (p : ℝ × ℝ) :
    reducedPlanarJacobian a p =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then
          if j = 0 then 3 - 6 * p.1 + (a - 3) * p.2 else (a - 3) * p.1
        else
          if j = 0 then -a * p.2 else 3 - a * p.1 - 6 * p.2 := rfl

/-- Entrywise evaluation of `reducedPlanarJacobian`. -/
@[simp, grind =]
theorem reducedPlanarJacobian_apply (a : ℝ) (p : ℝ × ℝ) (i j : Fin 2) :
    reducedPlanarJacobian a p i j =
      if i = 0 then
        if j = 0 then 3 - 6 * p.1 + (a - 3) * p.2 else (a - 3) * p.1
      else
        if j = 0 then -a * p.2 else 3 - a * p.1 - 6 * p.2 := rfl

/-- Explicit Fréchet differentiability of `reducedPlanarVecOp a` with derivative given by
`reducedPlanarJacobian a (v 0, v 1)`. -/
theorem hasFDerivAt_reducedPlanarVecOp (a : ℝ) (v : Fin 2 → ℝ) :
    HasFDerivAt (reducedPlanarVecOp a)
      (ContinuousLinearMap.pi fun i : Fin 2 ↦
        (reducedPlanarJacobian a (v 0, v 1) i 0) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
          (reducedPlanarJacobian a (v 0, v 1) i 1) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) v := by
  let p₀ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
  let p₁ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  rw [hasFDerivAt_pi']
  intro i
  rw [ContinuousLinearMap.proj_pi]
  have hp₀ : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w 0) p₀ v := p₀.hasFDerivAt
  have hp₁ : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w 1) p₁ v := p₁.hasFDerivAt
  fin_cases i <;> dsimp
  · have hlin :
        HasFDerivAt (fun w : Fin 2 → ℝ ↦ 3 - 3 * w 0 + (a - 3) * w 1)
          ((-(3 : ℝ) • p₀) + ((a - 3) • p₁)) v := by
      have hadd := ((hasFDerivAt_const (3 : ℝ) v).sub (hp₀.const_mul 3)).add
        (hp₁.const_mul (a - 3))
      convert hadd using 1; ext w; simp [p₀, p₁]
    have hmul := hp₀.mul hlin
    rw [show (fun w : Fin 2 → ℝ ↦ reducedPlanarVecOp a w 0) =
        (fun w : Fin 2 → ℝ ↦ w 0) * (fun w : Fin 2 → ℝ ↦ 3 - 3 * w 0 + (a - 3) * w 1) from by
      ext w; simp [reducedPlanarVecOp_apply]]
    refine hmul.congr_fderiv ?_; ext w; simp [p₀, p₁]; ring
  · have hlin :
        HasFDerivAt (fun w : Fin 2 → ℝ ↦ 3 - a * w 0 - 3 * w 1)
          (((-a) • p₀) - ((3 : ℝ) • p₁)) v := by
      have hsub := ((hasFDerivAt_const (3 : ℝ) v).sub (hp₀.const_mul a)).sub (hp₁.const_mul 3)
      convert hsub using 1; ext w; simp [p₀, p₁]
    have hmul := hp₁.mul hlin
    rw [show (fun w : Fin 2 → ℝ ↦ reducedPlanarVecOp a w 1) =
        (fun w : Fin 2 → ℝ ↦ w 1) * (fun w : Fin 2 → ℝ ↦ 3 - a * w 0 - 3 * w 1) from by
      ext w; simp [reducedPlanarVecOp_apply]]
    refine hmul.congr_fderiv ?_; ext w; simp [p₀, p₁]; ring

/-- The matrix of the Fréchet derivative `fderiv ℝ (reducedPlanarVecOp a) v` in the standard
basis `Pi.basisFun ℝ (Fin 2)` equals `reducedPlanarJacobian a (v 0, v 1)`. -/
theorem toMatrix_fderiv_reducedPlanarVecOp (a : ℝ) (v : Fin 2 → ℝ) :
    LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
        (fderiv ℝ (reducedPlanarVecOp a) v : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) =
      reducedPlanarJacobian a (v 0, v 1) := by
  ext i j
  rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, (hasFDerivAt_reducedPlanarVecOp a v).fderiv]
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.pi_apply,
    add_apply, smul_apply, ContinuousLinearMap.proj_apply, Pi.basisFun_apply, smul_eq_mul]
  fin_cases j <;> simp

/-- A real square matrix $J$ is hyperbolic if none of its complex eigenvalues (roots of
`J.charpoly`) lie on the unit circle. -/
def IsHyperbolicJacobian {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ z : ℂ, (J.charpoly.map (algebraMap ℝ ℂ)).IsRoot z → ‖z‖ ≠ 1
/-- Definitional unfolding of `IsHyperbolicJacobian`. -/
theorem isHyperbolicJacobian_def {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) :
    IsHyperbolicJacobian J =
      ∀ z : ℂ, (J.charpoly.map (algebraMap ℝ ℂ)).IsRoot z → ‖z‖ ≠ 1 := rfl
/-- Logical characterization of `IsHyperbolicJacobian`. -/
@[simp, grind =] theorem isHyperbolicJacobian_iff {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ} :
    IsHyperbolicJacobian J ↔ ∀ z : ℂ, (J.charpoly.map (algebraMap ℝ ℂ)).IsRoot z → ‖z‖ ≠ 1 :=
  Iff.rfl
/-- A real square matrix $J$ is attracting if it is hyperbolic and all of its complex
eigenvalues satisfy $\|z\| < 1$. -/
def IsAttractingJacobian {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsHyperbolicJacobian J ∧ ∀ z : ℂ, (J.charpoly.map (algebraMap ℝ ℂ)).IsRoot z → ‖z‖ < 1
/-- Definitional unfolding of `IsAttractingJacobian`. -/
theorem isAttractingJacobian_def {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) :
    IsAttractingJacobian J =
      (IsHyperbolicJacobian J ∧ ∀ z : ℂ, (J.charpoly.map (algebraMap ℝ ℂ)).IsRoot z → ‖z‖ < 1) :=
  rfl
/-- Logical characterization of `IsAttractingJacobian`. -/
@[simp, grind =] theorem isAttractingJacobian_iff {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ} :
    IsAttractingJacobian J ↔
      IsHyperbolicJacobian J ∧ ∀ z : ℂ, (J.charpoly.map (algebraMap ℝ ℂ)).IsRoot z → ‖z‖ < 1 :=
  Iff.rfl
/-- A real square matrix $J$ is repelling if it is hyperbolic and all of its complex eigenvalues
satisfy $1 < \|z\|$. -/
def IsRepellingJacobian {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsHyperbolicJacobian J ∧ ∀ z : ℂ, (J.charpoly.map (algebraMap ℝ ℂ)).IsRoot z → 1 < ‖z‖
/-- Definitional unfolding of `IsRepellingJacobian`. -/
theorem isRepellingJacobian_def {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) :
    IsRepellingJacobian J =
      (IsHyperbolicJacobian J ∧ ∀ z : ℂ, (J.charpoly.map (algebraMap ℝ ℂ)).IsRoot z → 1 < ‖z‖) :=
  rfl
/-- Logical characterization of `IsRepellingJacobian`. -/
@[simp, grind =] theorem isRepellingJacobian_iff {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ} :
    IsRepellingJacobian J ↔
      IsHyperbolicJacobian J ∧ ∀ z : ℂ, (J.charpoly.map (algebraMap ℝ ℂ)).IsRoot z → 1 < ‖z‖ :=
  Iff.rfl
/-- A real square matrix $J$ is a saddle if it is hyperbolic, has an eigenvalue with
$\|z\| < 1$, and has an eigenvalue with $1 < \|z\|$. -/
def IsSaddleJacobian {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsHyperbolicJacobian J ∧
    (∃ z : ℂ, (J.charpoly.map (algebraMap ℝ ℂ)).IsRoot z ∧ ‖z‖ < 1) ∧
    (∃ z : ℂ, (J.charpoly.map (algebraMap ℝ ℂ)).IsRoot z ∧ 1 < ‖z‖)
/-- Definitional unfolding of `IsSaddleJacobian`. -/
theorem isSaddleJacobian_def {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) :
    IsSaddleJacobian J =
      (IsHyperbolicJacobian J ∧
        (∃ z : ℂ, (J.charpoly.map (algebraMap ℝ ℂ)).IsRoot z ∧ ‖z‖ < 1) ∧
        (∃ z : ℂ, (J.charpoly.map (algebraMap ℝ ℂ)).IsRoot z ∧ 1 < ‖z‖)) := rfl
/-- Logical characterization of `IsSaddleJacobian`. -/
@[simp, grind =] theorem isSaddleJacobian_iff {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ} :
    IsSaddleJacobian J ↔
      IsHyperbolicJacobian J ∧
        (∃ z : ℂ, (J.charpoly.map (algebraMap ℝ ℂ)).IsRoot z ∧ ‖z‖ < 1) ∧
        (∃ z : ℂ, (J.charpoly.map (algebraMap ℝ ℂ)).IsRoot z ∧ 1 < ‖z‖) := Iff.rfl

/-- A $2 \times 2$ real matrix $J$ is semi-repelling if it is non-hyperbolic and has an
eigenvalue strictly outside the unit disk ($1 < \|z\|$). -/
def IsSemiRepellingJacobian (J : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ¬ IsHyperbolicJacobian J ∧ ∃ z : ℂ, (J.charpoly.map (algebraMap ℝ ℂ)).IsRoot z ∧ 1 < ‖z‖
/-- Definitional unfolding of `IsSemiRepellingJacobian`. -/
theorem isSemiRepellingJacobian_def (J : Matrix (Fin 2) (Fin 2) ℝ) :
    IsSemiRepellingJacobian J =
      (¬ IsHyperbolicJacobian J ∧
        ∃ z : ℂ, (J.charpoly.map (algebraMap ℝ ℂ)).IsRoot z ∧ 1 < ‖z‖) := rfl
/-- Logical characterization of `IsSemiRepellingJacobian`. -/
@[simp, grind =] theorem isSemiRepellingJacobian_iff {J : Matrix (Fin 2) (Fin 2) ℝ} :
    IsSemiRepellingJacobian J ↔
      ¬ IsHyperbolicJacobian J ∧ ∃ z : ℂ, (J.charpoly.map (algebraMap ℝ ℂ)).IsRoot z ∧ 1 < ‖z‖ :=
  Iff.rfl
/-- A $2 \times 2$ real matrix $J$ is semi-attracting if it is non-hyperbolic and has an
eigenvalue strictly inside the unit disk ($\|z\| < 1$). -/
def IsSemiAttractingJacobian (J : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ¬ IsHyperbolicJacobian J ∧ ∃ z : ℂ, (J.charpoly.map (algebraMap ℝ ℂ)).IsRoot z ∧ ‖z‖ < 1
/-- Definitional unfolding of `IsSemiAttractingJacobian`. -/
theorem isSemiAttractingJacobian_def (J : Matrix (Fin 2) (Fin 2) ℝ) :
    IsSemiAttractingJacobian J =
      (¬ IsHyperbolicJacobian J ∧
        ∃ z : ℂ, (J.charpoly.map (algebraMap ℝ ℂ)).IsRoot z ∧ ‖z‖ < 1) := rfl
/-- Logical characterization of `IsSemiAttractingJacobian`. -/
@[simp, grind =] theorem isSemiAttractingJacobian_iff {J : Matrix (Fin 2) (Fin 2) ℝ} :
    IsSemiAttractingJacobian J ↔
      ¬ IsHyperbolicJacobian J ∧ ∃ z : ℂ, (J.charpoly.map (algebraMap ℝ ℂ)).IsRoot z ∧ ‖z‖ < 1 :=
  Iff.rfl

private lemma charpoly_fin_two_eq_factor {M : Matrix (Fin 2) (Fin 2) ℝ} {r₁ r₂ : ℝ}
    (htr : M.trace = r₁ + r₂) (hdet : M.det = r₁ * r₂) :
    M.charpoly = (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) := by
  rw [Matrix.charpoly_fin_two, htr, hdet]; simp only [map_add, map_mul]; ring

private lemma complex_root_charpoly_factor_iff {M : Matrix (Fin 2) (Fin 2) ℝ} {r₁ r₂ : ℝ}
    (hchar : M.charpoly = (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂))
    (z : ℂ) :
    (M.charpoly.map (algebraMap ℝ ℂ)).IsRoot z ↔ z = (r₁ : ℂ) ∨ z = (r₂ : ℂ) := by
  rw [hchar, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_C, Polynomial.map_C]
  simp [Polynomial.IsRoot, mul_eq_zero, sub_eq_zero]

/-- Characteristic polynomial of `reducedPlanarJacobian a triS1` is $(X - 3)^2$. -/
theorem charpoly_reducedPlanarJacobian_triS1 (a : ℝ) :
    (reducedPlanarJacobian a triS1).charpoly = (Polynomial.X - Polynomial.C 3) ^ 2 := by
  rw [sq]
  refine charpoly_fin_two_eq_factor ?_ ?_ <;> simp [Matrix.trace_fin_two, Matrix.det_fin_two]
/-- Characteristic polynomial of `reducedPlanarJacobian a triS2` is
$(X - (1 + 2a/3))(X + 1)$. -/
theorem charpoly_reducedPlanarJacobian_triS2 (a : ℝ) :
    (reducedPlanarJacobian a triS2).charpoly =
      (Polynomial.X - Polynomial.C (1 + 2 * a / 3)) * (Polynomial.X + 1) := by
  rw [show (Polynomial.X + 1 : Polynomial ℝ) = Polynomial.X - Polynomial.C (-1) by
    simp [sub_neg_eq_add]]
  refine charpoly_fin_two_eq_factor ?_ ?_
  · simp [Matrix.trace_fin_two]; ring
  · simp [Matrix.det_fin_two]; ring
/-- Characteristic polynomial of `reducedPlanarJacobian a triS3` is
$(X + 1)(X - (3 - 2a/3))$. -/
theorem charpoly_reducedPlanarJacobian_triS3 (a : ℝ) :
    (reducedPlanarJacobian a triS3).charpoly =
      (Polynomial.X + 1) * (Polynomial.X - Polynomial.C (3 - 2 * a / 3)) := by
  rw [show (Polynomial.X + 1 : Polynomial ℝ) = Polynomial.X - Polynomial.C (-1) by
    simp [sub_neg_eq_add]]
  refine charpoly_fin_two_eq_factor ?_ ?_
  · simp [Matrix.trace_fin_two]; ring
  · simp [Matrix.det_fin_two]; ring

/-- Characteristic polynomial of `reducedPlanarJacobian a (triS4 a)` is
$(X - \lambda_1(a))(X + 1)$ where $\lambda_1(a) = 3(a^2 - 3a + 3)/(a^2 - 3a + 9)$. -/
theorem charpoly_reducedPlanarJacobian_triS4 (a : ℝ) :
    (reducedPlanarJacobian a (triS4 a)).charpoly =
      (Polynomial.X - Polynomial.C ((3 * (a ^ 2 - 3 * a + 3)) / (a ^ 2 - 3 * a + 9))) *
        (Polynomial.X + 1) := by
  have hd : a ^ 2 - 3 * a + 9 = (a - 3 / 2) ^ 2 + 27 / 4 := by ring
  rw [show (Polynomial.X + 1 : Polynomial ℝ) = Polynomial.X - Polynomial.C (-1) by
    simp [sub_neg_eq_add]]
  refine charpoly_fin_two_eq_factor ?_ ?_
  · simp only [Matrix.trace_fin_two, reducedPlanarJacobian_apply, triS4_fst, triS4_snd,
      ↓reduceIte, Fin.isValue, Fin.reduceEq, hd]
    field_simp
    ring
  · simp only [Matrix.det_fin_two, reducedPlanarJacobian_apply, triS4_fst, triS4_snd,
      ↓reduceIte, Fin.isValue, Fin.reduceEq, hd]
    field_simp
    ring

/-- $s_1$ (`triS1`) is hyperbolic and repelling for every $a \in \mathbb{R}$. -/
theorem isRepellingJacobian_triS1 (a : ℝ) :
    IsRepellingJacobian (reducedPlanarJacobian a triS1) := by
  have hchar := charpoly_reducedPlanarJacobian_triS1 a
  rw [sq] at hchar
  have hroots := complex_root_charpoly_factor_iff hchar
  have heig : ∀ z : ℂ, ((reducedPlanarJacobian a triS1).charpoly.map (algebraMap ℝ ℂ)).IsRoot z →
      1 < ‖z‖ := by
    intro z hz
    rcases (hroots z).mp hz with rfl | rfl <;> norm_num
  exact ⟨fun z hz ↦ (heig z hz).ne', heig⟩

/-- $s_1$ (`triS1`) is hyperbolic for every $a \in \mathbb{R}$. -/
theorem isHyperbolicJacobian_triS1 (a : ℝ) :
    IsHyperbolicJacobian (reducedPlanarJacobian a triS1) :=
  (isRepellingJacobian_triS1 a).1

/-- For $a \in (0, 3)$, $s_2$ (`triS2`) is non-hyperbolic and semi-repelling. -/
theorem isSemiRepellingJacobian_triS2 {a : ℝ} (ha : a ∈ Ioo 0 3) :
    IsSemiRepellingJacobian (reducedPlanarJacobian a triS2) := by
  have hchar := charpoly_reducedPlanarJacobian_triS2 a
  rw [show (Polynomial.X + 1 : Polynomial ℝ) = Polynomial.X - Polynomial.C (-1) by
    simp [sub_neg_eq_add]] at hchar
  have hroots := complex_root_charpoly_factor_iff hchar
  refine ⟨fun hhyp ↦ ?_, ⟨((1 + 2 * a / 3 : ℝ) : ℂ), (hroots _).mpr (Or.inl rfl), ?_⟩⟩
  · have h1 := hhyp (-1 : ℂ) ((hroots (-1 : ℂ)).mpr (Or.inr (by norm_cast)))
    norm_num at h1
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [ha.1])]
    linarith [ha.1]

/-- For $a \in (0, 3)$, $s_3$ (`triS3`) is non-hyperbolic and semi-repelling. -/
theorem isSemiRepellingJacobian_triS3 {a : ℝ} (ha : a ∈ Ioo 0 3) :
    IsSemiRepellingJacobian (reducedPlanarJacobian a triS3) := by
  have hchar := charpoly_reducedPlanarJacobian_triS3 a
  rw [show (Polynomial.X + 1 : Polynomial ℝ) = Polynomial.X - Polynomial.C (-1) by
    simp [sub_neg_eq_add]] at hchar
  have hroots := complex_root_charpoly_factor_iff hchar
  refine ⟨fun hhyp ↦ ?_, ⟨((3 - 2 * a / 3 : ℝ) : ℂ), (hroots _).mpr (Or.inr rfl), ?_⟩⟩
  · have h1 := hhyp (-1 : ℂ) ((hroots (-1 : ℂ)).mpr (Or.inl (by norm_cast)))
    norm_num at h1
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [ha.2])]
    linarith [ha.2]

/-- For all $a \in (0, 3)$, the leading eigenvalue $\lambda_1(a) = 3(a^2 - 3a + 3)/(a^2 - 3a + 9)$
of the Jacobian at $s_4(a)$ lies strictly in $(0, 1)$. -/
theorem triS4_eigenvalue_mem_Ioo {a : ℝ} (ha : a ∈ Ioo 0 3) :
    (3 * (a ^ 2 - 3 * a + 3)) / (a ^ 2 - 3 * a + 9) ∈ Ioo 0 1 := by
  have hd : 0 < a ^ 2 - 3 * a + 9 := quad_denom_pos a
  have hn : 0 < 3 * (a ^ 2 - 3 * a + 3) := mul_pos (by norm_num) (quad_num_pos a)
  refine ⟨div_pos hn hd, (div_lt_one hd).mpr ?_⟩
  nlinarith [ha.1, ha.2]

/-- For $a \in (0, 3)$, $s_4(a)$ (`triS4 a`) is non-hyperbolic and semi-attracting. -/
theorem isSemiAttractingJacobian_triS4 {a : ℝ} (ha : a ∈ Ioo 0 3) :
    IsSemiAttractingJacobian (reducedPlanarJacobian a (triS4 a)) := by
  set lam : ℝ := (3 * (a ^ 2 - 3 * a + 3)) / (a ^ 2 - 3 * a + 9)
  have hlam : lam ∈ Ioo 0 1 := triS4_eigenvalue_mem_Ioo ha
  have hchar := charpoly_reducedPlanarJacobian_triS4 a
  rw [show (Polynomial.X + 1 : Polynomial ℝ) = Polynomial.X - Polynomial.C (-1) by
    simp [sub_neg_eq_add]] at hchar
  have hroots := complex_root_charpoly_factor_iff hchar
  refine ⟨fun hhyp ↦ ?_, ⟨(lam : ℂ), (hroots _).mpr (Or.inl rfl), ?_⟩⟩
  · have h1 := hhyp (-1 : ℂ) ((hroots (-1 : ℂ)).mpr (Or.inr (by norm_cast)))
    norm_num at h1
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam.1]
    exact hlam.2

end FrechetJacobianAndEigenvalues

/-! ### Logistic map L₃ convergence and Remark 5 (a = 0 and a = 3) -/

section LogisticThreeAndRemarkFive

private lemma logisticMap_three_mem_Icc_half_three_quarters {t : ℝ}
    (ht : t ∈ Icc (2 / 3) (3 / 4)) : logisticMap 3 t ∈ Icc (1 / 2) (2 / 3) := by
  rw [logisticMap_apply]; refine ⟨?_, ?_⟩ <;> nlinarith [ht.1, ht.2]

private lemma logisticMap_three_mem_Icc_two_thirds {t : ℝ} (ht : t ∈ Icc (1 / 2) (2 / 3)) :
    logisticMap 3 t ∈ Icc (2 / 3) (3 / 4) := by
  rw [logisticMap_apply]; refine ⟨?_, ?_⟩ <;> nlinarith [ht.1, ht.2, sq_nonneg (t - 1 / 2)]

private lemma logisticMap_three_two_iter_mem {t : ℝ} (ht : t ∈ Icc (2 / 3) (3 / 4)) :
    (logisticMap 3)^[2] t ∈ Icc (2 / 3) t := by
  change logisticMap 3 (logisticMap 3 t) ∈ Icc (2 / 3) t
  have h2 :=
    logisticMap_three_mem_Icc_two_thirds (logisticMap_three_mem_Icc_half_three_quarters ht)
  refine ⟨h2.1, ?_⟩
  let u : ℝ := t - 2 / 3
  have hu0 : 0 ≤ u := sub_nonneg.mpr ht.1
  have hid : logisticMap 3 (logisticMap 3 t) - t = -(9 * u ^ 3 * (2 + 3 * u)) := by
    simp only [logisticMap_apply, u]; ring
  have hnonneg : 0 ≤ 9 * u ^ 3 * (2 + 3 * u) := by positivity
  linarith

private lemma exists_iterate_logisticMap_three_mem_Icc {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ N : ℕ, (logisticMap 3)^[N] t ∈ Icc (2 / 3) (3 / 4) := by
  have hstep1 : logisticMap 3 t ∈ Ioc (0 : ℝ) (3 / 4) := by
    rw [logisticMap_apply]
    refine ⟨mul_pos (mul_pos (by norm_num) ht.1) (sub_pos.mpr ht.2), ?_⟩
    nlinarith [sq_nonneg (t - 1 / 2)]
  have hinv_Ioc : ∀ s ∈ Ioc (0 : ℝ) (3 / 4), logisticMap 3 s ∈ Ioc (0 : ℝ) (3 / 4) := by
    intro s hs; rw [logisticMap_apply]
    refine ⟨mul_pos (mul_pos (by norm_num) hs.1) (by linarith [hs.2]), ?_⟩
    nlinarith [sq_nonneg (s - 1 / 2)]
  have hreach_half : ∃ k : ℕ, 1 ≤ k ∧ (logisticMap 3)^[k] t ∈ Icc (1 / 2) (3 / 4) := by
    by_contra! hlt
    have hmem_Ioo : ∀ k : ℕ, 1 ≤ k → (logisticMap 3)^[k] t ∈ Ioo (0 : ℝ) (1 / 2) := by
      intro k hk
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
      have hm_Ioc : ∀ m : ℕ, (logisticMap 3)^[m + 1] t ∈ Ioc (0 : ℝ) (3 / 4) := fun m ↦ by
        induction m with
        | zero => simpa using hstep1
        | succ m ih =>
          rw [show (logisticMap 3)^[m + 1 + 1] t = logisticMap 3 ((logisticMap 3)^[m + 1] t) from
            Function.iterate_succ_apply' (logisticMap 3) (m + 1) t]
          exact hinv_Ioc _ ih
      exact ⟨(hm_Ioc m).1, lt_of_not_ge fun hge ↦ hlt (m + 1) (by omega) ⟨hge, (hm_Ioc m).2⟩⟩
    have hmono : Monotone fun m : ℕ ↦ (logisticMap 3)^[m + 1] t :=
      monotone_nat_of_le_succ fun m ↦ by
        rw [show (logisticMap 3)^[m + 1 + 1] t = logisticMap 3 ((logisticMap 3)^[m + 1] t) from
          Function.iterate_succ_apply' (logisticMap 3) (m + 1) t, logisticMap_apply]
        have hm := hmem_Ioo (m + 1) (by omega)
        nlinarith [hm.1, hm.2]
    let seq := fun m : ℕ ↦ (logisticMap 3)^[m + 1] t
    have hbdd : BddAbove (range seq) :=
      ⟨1 / 2, Set.forall_mem_range.mpr fun m ↦ (hmem_Ioo (m + 1) (by omega)).2.le⟩
    have hL := tendsto_atTop_ciSup hmono hbdd
    set L := ⨆ m, seq m
    have hL_ge : logisticMap 3 t ≤ L := hmono.ge_of_tendsto hL 0
    have hL_le : L ≤ 1 / 2 :=
      le_of_tendsto hL (Filter.Eventually.of_forall fun m ↦ (hmem_Ioo (m + 1) (by omega)).2.le)
    have hL_fix : logisticMap 3 L = L := by
      have hsucc : Tendsto (fun m : ℕ ↦ logisticMap 3 (seq m)) atTop (nhds (logisticMap 3 L)) :=
        (continuous_logisticMap 3).continuousAt.tendsto.comp hL
      have hshift : Tendsto (fun m : ℕ ↦ seq (m + 1)) atTop (nhds L) :=
        (tendsto_add_atTop_iff_nat 1).mpr hL
      have heq : (fun m : ℕ ↦ logisticMap 3 (seq m)) = fun m : ℕ ↦ seq (m + 1) := by
        ext m; exact (Function.iterate_succ_apply' (logisticMap 3) (m + 1) t).symm
      rw [heq] at hsucc; exact tendsto_nhds_unique hsucc hshift
    rw [logisticMap_apply] at hL_fix
    rcases mul_eq_zero.mp (by linarith : L * (2 - 3 * L) = 0) with hL0 | hL2 <;>
      linarith [hstep1.1]
  obtain ⟨k, _, hk⟩ := hreach_half
  rcases le_total ((logisticMap 3)^[k] t) (2 / 3) with hle | hge
  · refine ⟨k + 1, ?_⟩
    rw [Function.iterate_succ_apply']
    exact logisticMap_three_mem_Icc_two_thirds ⟨hk.1, hle⟩
  · exact ⟨k, hge, hk.2⟩

private lemma tendsto_of_even_odd {α : Type*} [TopologicalSpace α] {u : ℕ → α} {L : α}
    (heven : Tendsto (fun j : ℕ ↦ u (2 * j)) atTop (nhds L))
    (hodd : Tendsto (fun j : ℕ ↦ u (2 * j + 1)) atTop (nhds L)) :
    Tendsto u atTop (nhds L) := by
  rw [tendsto_iff_forall_eventually_mem]
  intro s hs
  obtain ⟨J₁, hJ₁⟩ := Filter.eventually_atTop.mp (heven.eventually hs)
  obtain ⟨J₂, hJ₂⟩ := Filter.eventually_atTop.mp (hodd.eventually hs)
  refine Filter.eventually_atTop.mpr ⟨2 * max J₁ J₂, fun m hm ↦ ?_⟩
  rcases Nat.even_or_odd m with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · simpa [two_mul] using hJ₁ j (by omega)
  · simpa using hJ₂ j (by omega)

/-- Global convergence of `Dynamics.logisticMap 3` on $(0, 1)$: for every $t \in (0, 1)$,
$(L_3)^n(t) \to 2/3$ as $n \to \infty$. -/
theorem tendsto_iterate_logisticMap_three_of_mem_Ioo {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ (logisticMap 3)^[n] t) atTop (nhds (2 / 3)) := by
  obtain ⟨N, hN⟩ := exists_iterate_logisticMap_three_mem_Icc ht
  let u : ℕ → ℝ := fun j ↦ (logisticMap 3)^[N + 2 * j] t
  have hu_step : ∀ j : ℕ, u (j + 1) = (logisticMap 3)^[2] (u j) := fun j ↦ by
    change (logisticMap 3)^[N + 2 * (j + 1)] t =
      (logisticMap 3)^[2] ((logisticMap 3)^[N + 2 * j] t)
    rw [show N + 2 * (j + 1) = 2 + (N + 2 * j) by ring, Function.iterate_add_apply]
  have hu_mem : ∀ j : ℕ, u j ∈ Icc (2 / 3) (3 / 4) := fun j ↦ by
    induction j with
    | zero => simpa [u] using hN
    | succ j ih =>
      rw [hu_step]; have h2 := logisticMap_three_two_iter_mem ih; exact ⟨h2.1, h2.2.trans ih.2⟩
  have hu_anti : Antitone u := antitone_nat_of_succ_le fun j ↦ by
    rw [hu_step]; exact (logisticMap_three_two_iter_mem (hu_mem j)).2
  have hbdd : BddBelow (range u) := ⟨2 / 3, Set.forall_mem_range.mpr fun j ↦ (hu_mem j).1⟩
  have hL := tendsto_atTop_ciInf hu_anti hbdd
  set L := ⨅ j, u j
  have hL_ge : 2 / 3 ≤ L := ge_of_tendsto hL (Filter.Eventually.of_forall fun j ↦ (hu_mem j).1)
  have hL_fix2 : (logisticMap 3)^[2] L = L := by
    have hcomp := ((continuous_logisticMap 3).iterate 2).continuousAt.tendsto.comp hL
    have hshift : Tendsto (fun j : ℕ ↦ u (j + 1)) atTop (nhds L) :=
      (tendsto_add_atTop_iff_nat 1).mpr hL
    change Tendsto (fun j ↦ (logisticMap 3)^[2] (u j)) atTop
      (nhds ((logisticMap 3)^[2] L)) at hcomp
    rw [show (fun j ↦ (logisticMap 3)^[2] (u j)) = fun j ↦ u (j + 1) from
      funext fun j ↦ (hu_step j).symm] at hcomp
    exact tendsto_nhds_unique hcomp hshift
  have hL_eq : L = 2 / 3 := by
    let v : ℝ := L - 2 / 3
    have hv0 : 0 ≤ v := sub_nonneg.mpr hL_ge
    have hid : (logisticMap 3)^[2] L - L = -(9 * v ^ 3 * (2 + 3 * v)) := by
      change logisticMap 3 (logisticMap 3 L) - L = -(9 * v ^ 3 * (2 + 3 * v))
      simp only [logisticMap_apply, v]; ring
    rcases mul_eq_zero.mp (by linarith : 9 * v ^ 3 * (2 + 3 * v) = 0) with hv3 | hvlin
    · linarith [show L - 2 / 3 = 0 from mul_self_eq_zero.mp (by nlinarith : v * v = 0)]
    · linarith
  rw [hL_eq] at hL
  have hL_odd :
      Tendsto (fun j : ℕ ↦ (logisticMap 3)^[N + (2 * j + 1)] t) atTop (nhds (2 / 3)) := by
    have hcont := (continuous_logisticMap 3).continuousAt.tendsto.comp hL
    rw [show logisticMap 3 (2 / 3) = 2 / 3 by rw [logisticMap_apply]; norm_num] at hcont
    refine hcont.congr fun j ↦ ?_
    change logisticMap 3 ((logisticMap 3)^[N + 2 * j] t) = (logisticMap 3)^[N + (2 * j + 1)] t
    rw [show N + (2 * j + 1) = (N + 2 * j) + 1 by ring, Function.iterate_succ_apply']
  rw [← tendsto_add_atTop_iff_nat N]
  exact tendsto_of_even_odd
    (by simpa only [u, add_comm N] using hL)
    (by simpa only [add_comm N, add_assoc] using hL_odd)

/-- Boundary iterates of `Dynamics.logisticMap 3` at $t = 0$ and $t = 1$ vanish for $n \ge 1$. -/
theorem iterate_logisticMap_three_boundary {t : ℝ} (ht : t = 0 ∨ t = 1) {n : ℕ} (hn : 1 ≤ n) :
    (logisticMap 3)^[n] t = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hstep1 : logisticMap 3 t = 0 := by rcases ht with rfl | rfl <;> simp [logisticMap_apply]
  have hzero : ∀ k : ℕ, (logisticMap 3)^[k] 0 = 0 := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, logisticMap_zero]
  rw [Function.iterate_succ_apply, hstep1, hzero]

/-- At $a = 0$, the third coordinate of `quadOp (nonChaoticCubic 0) x` reduces to
`logisticMap 3 (x 2)` whenever $\sum_i x_i = 1$. -/
theorem quadOp_nonChaoticCubic_zero_two_eq {x : Fin 3 → ℝ} (hx : ∑ i : Fin 3, x i = 1) :
    quadOp (nonChaoticCubic 0) x 2 = logisticMap 3 (x 2) := by
  have hsum : x 0 + x 1 + x 2 = 1 := by simpa [Fin.sum_univ_three] using hx
  rw [quadOp_nonChaoticCubic_two_apply, logisticMap_apply]
  have hx01 : x 0 + x 1 = 1 - x 2 := by linarith
  calc 3 * x 0 * x 2 + (3 - 0) * x 1 * x 2 = 3 * (x 0 + x 1) * x 2 := by ring
    _ = 3 * x 2 * (1 - x 2) := by rw [hx01]; ring

/-- At $a = 0$, the third coordinate of the $n$-th iterate of `quadOp (nonChaoticCubic 0)` at
$x \in S^2$ equals `(logisticMap 3)^[n] (x 2)`. -/
theorem iterate_quadOp_nonChaoticCubic_zero_two_eq {x : Fin 3 → ℝ} (hx : x ∈ simplexSet 3)
    (n : ℕ) : ((quadOp (nonChaoticCubic 0))^[n] x) 2 = (logisticMap 3)^[n] (x 2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hmem := (mapsTo_quadOp_nonChaoticCubic (by norm_num : (0 : ℝ) ∈ Icc 0 3)).iterate n hx
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      quadOp_nonChaoticCubic_zero_two_eq (sum_eq_one_of_mem_simplexSet hmem), ih]

/-- For $a = 0$ and $x \in S^2$ with $x_2 \in (0, 1)$,
$(V_3|_{a=0})^n(x) \to s_2 = (1/3, 0, 2/3)$ as $n \to \infty$. -/
theorem tendsto_iterate_quadOp_nonChaoticCubic_zero_of_two_mem_Ioo {x : Fin 3 → ℝ}
    (hx : x ∈ simplexSet 3) (hx2 : x 2 ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ (quadOp (nonChaoticCubic 0))^[n] x) atTop (nhds fixedPtS2) := by
  let V := quadOp (nonChaoticCubic 0)
  have hV := mapsTo_quadOp_nonChaoticCubic (by norm_num : (0 : ℝ) ∈ Icc 0 3)
  let xseq : ℕ → ℝ := fun n ↦ (V^[n] x) 0
  let yseq : ℕ → ℝ := fun n ↦ (V^[n] x) 1
  let zseq : ℕ → ℝ := fun n ↦ (V^[n] x) 2
  have hz_eq : ∀ n : ℕ, zseq n = (logisticMap 3)^[n] (x 2) :=
    iterate_quadOp_nonChaoticCubic_zero_two_eq hx
  have hz_tend : Tendsto zseq atTop (nhds (2 / 3)) := by
    rw [show zseq = fun n ↦ (logisticMap 3)^[n] (x 2) from funext hz_eq]
    exact tendsto_iterate_logisticMap_three_of_mem_Ioo hx2
  have hmem : ∀ n : ℕ, V^[n] x ∈ simplexSet 3 := fun n ↦ hV.iterate n hx
  have hy_nonneg : ∀ n : ℕ, 0 ≤ yseq n := fun n ↦ nonneg_of_mem_simplexSet (hmem n) 1
  have hz_step : ∀ n : ℕ, zseq (n + 1) = logisticMap 3 (zseq n) := fun n ↦ by
    change (V^[n + 1] x) 2 = logisticMap 3 ((V^[n] x) 2)
    rw [Function.iterate_succ_apply']; dsimp only [V]
    exact quadOp_nonChaoticCubic_zero_two_eq (sum_eq_one_of_mem_simplexSet (hmem n))
  have hy_step : ∀ n : ℕ, yseq (n + 1) = 3 * (1 - zseq n) * yseq n - 3 * yseq n ^ 2 := fun n ↦ by
    have hs : xseq n + yseq n + zseq n = 1 := by
      simpa [Fin.sum_univ_three, xseq, yseq, zseq] using sum_eq_one_of_mem_simplexSet (hmem n)
    have hx_eq : (V^[n] x) 0 = 1 - zseq n - yseq n := by dsimp [xseq, yseq, zseq] at hs ⊢; linarith
    change (V^[n + 1] x) 1 = 3 * (1 - zseq n) * ((V^[n] x) 1) - 3 * ((V^[n] x) 1) ^ 2
    rw [Function.iterate_succ_apply']; dsimp only [V]
    rw [quadOp_nonChaoticCubic_one_apply, zero_mul, zero_mul, add_zero, hx_eq]
    dsimp [yseq]; ring
  have hy_tend : Tendsto yseq atTop (nhds 0) := by
    obtain ⟨N, hN⟩ := exists_iterate_logisticMap_three_mem_Icc hx2
    have hz_even_mem : ∀ j : ℕ, zseq (N + 2 * j) ∈ Icc (2 / 3) (3 / 4) := fun j ↦ by
      rw [hz_eq]
      induction j with
      | zero => simpa using hN
      | succ j ih =>
        rw [show N + 2 * (j + 1) = 2 + (N + 2 * j) by ring, Function.iterate_add_apply]
        have h2 := logisticMap_three_two_iter_mem ih
        exact ⟨h2.1, h2.2.trans ih.2⟩
    have hy_even_anti : Antitone fun j : ℕ ↦ yseq (N + 2 * j) :=
      antitone_nat_of_succ_le fun j ↦ by
        set u : ℝ := zseq (N + 2 * j) - 2 / 3
        have hu0 : 0 ≤ u := sub_nonneg.mpr (hz_even_mem j).1
        have hc1 : 0 ≤ 3 * (1 - zseq (N + 2 * j + 1)) := by
          have := le_one_of_mem_simplexSet (hmem (N + 2 * j + 1)) 2
          dsimp [zseq] at *; linarith
        have hstep1 : yseq (N + 2 * j + 1) ≤ 3 * (1 - zseq (N + 2 * j)) * yseq (N + 2 * j) := by
          rw [hy_step]; linarith [sq_nonneg (yseq (N + 2 * j))]
        have hstep2 :
            yseq (N + 2 * (j + 1)) ≤ 3 * (1 - zseq (N + 2 * j + 1)) * yseq (N + 2 * j + 1) := by
          rw [show N + 2 * (j + 1) = (N + 2 * j + 1) + 1 by ring, hy_step]
          linarith [sq_nonneg (yseq (N + 2 * j + 1))]
        have hprod :
            3 * (1 - zseq (N + 2 * j + 1)) * (3 * (1 - zseq (N + 2 * j))) = 1 - 27 * u ^ 3 := by
          rw [hz_step, logisticMap_apply]; dsimp [u]; ring
        calc yseq (N + 2 * (j + 1))
            ≤ 3 * (1 - zseq (N + 2 * j + 1)) * yseq (N + 2 * j + 1) := hstep2
          _ ≤ 3 * (1 - zseq (N + 2 * j + 1)) * (3 * (1 - zseq (N + 2 * j)) * yseq (N + 2 * j)) :=
            mul_le_mul_of_nonneg_left hstep1 hc1
          _ = (1 - 27 * u ^ 3) * yseq (N + 2 * j) := by rw [← mul_assoc, hprod]
          _ ≤ 1 * yseq (N + 2 * j) :=
            mul_le_mul_of_nonneg_right (by nlinarith [hu0, sq_nonneg u]) (hy_nonneg (N + 2 * j))
          _ = yseq (N + 2 * j) := one_mul _
    have hL := tendsto_atTop_ciInf hy_even_anti
      ⟨0, Set.forall_mem_range.mpr fun j ↦ hy_nonneg (N + 2 * j)⟩
    set L := ⨅ j, yseq (N + 2 * j)
    have hz_even : Tendsto (fun j : ℕ ↦ zseq (N + 2 * j)) atTop (nhds (2 / 3)) :=
      hz_tend.comp (tendsto_atTop_atTop.mpr fun m ↦ ⟨m, fun j hj ↦ by omega⟩)
    have hsub_odd : Tendsto (fun j : ℕ ↦ N + 2 * j + 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun m ↦ ⟨m, fun j hj ↦ by omega⟩
    have hz_odd : Tendsto (fun j : ℕ ↦ zseq (N + 2 * j + 1)) atTop (nhds (2 / 3)) :=
      hz_tend.comp hsub_odd
    have hy_odd : Tendsto (fun j : ℕ ↦ yseq (N + 2 * j + 1)) atTop (nhds (L - 3 * L ^ 2)) := by
      rw [show (fun j ↦ yseq (N + 2 * j + 1)) =
          fun j ↦ 3 * (1 - zseq (N + 2 * j)) * yseq (N + 2 * j) - 3 * yseq (N + 2 * j) ^ 2 from
        funext fun j ↦ hy_step (N + 2 * j)]
      convert ((tendsto_const_nhds.mul (tendsto_const_nhds.sub hz_even)).mul hL).sub
        (tendsto_const_nhds.mul (hL.pow 2)) using 2; ring
    have hy_even2 :
        Tendsto (fun j : ℕ ↦ yseq (N + 2 * (j + 1))) atTop
          (nhds ((L - 3 * L ^ 2) - 3 * (L - 3 * L ^ 2) ^ 2)) := by
      rw [show (fun j ↦ yseq (N + 2 * (j + 1))) =
          fun j ↦ 3 * (1 - zseq (N + 2 * j + 1)) * yseq (N + 2 * j + 1) -
            3 * yseq (N + 2 * j + 1) ^ 2 from funext fun j ↦ by
        rw [show N + 2 * (j + 1) = (N + 2 * j + 1) + 1 by ring, hy_step]]
      convert ((tendsto_const_nhds.mul (tendsto_const_nhds.sub hz_odd)).mul hy_odd).sub
        (tendsto_const_nhds.mul (hy_odd.pow 2)) using 2; ring
    have heqL := tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mpr hL) hy_even2
    have hL0 : L = 0 := mul_self_eq_zero.mp (by nlinarith [sq_nonneg (L - 3 * L ^ 2)] : L * L = 0)
    rw [hL0] at hL hy_odd
    rw [show (0 - 3 * 0 ^ 2 : ℝ) = 0 by norm_num] at hy_odd
    rw [← tendsto_add_atTop_iff_nat N]
    exact tendsto_of_even_odd
      (by simpa only [add_comm N] using hL)
      (by simpa only [add_comm N, add_assoc] using hy_odd)
  have hx_tend : Tendsto xseq atTop (nhds (1 / 3)) := by
    rw [show xseq = fun n ↦ 1 - yseq n - zseq n from funext fun n ↦ by
      have hs : xseq n + yseq n + zseq n = 1 := by
        simpa [Fin.sum_univ_three, xseq, yseq, zseq] using sum_eq_one_of_mem_simplexSet (hmem n)
      linarith]
    convert (tendsto_const_nhds.sub hy_tend).sub hz_tend using 2; norm_num
  rw [tendsto_pi_nhds]
  intro i
  fin_cases i
  · simpa [fixedPtS2_apply] using hx_tend
  · simpa [fixedPtS2_apply] using hy_tend
  · simpa [fixedPtS2_apply] using hz_tend

/-- For $a = 0$ and $x \in S^2$ with $x_2 = 0$ and $x_1 \in (0, 1)$,
$(V_3|_{a=0})^n(x) \to s_3 = (1/3, 2/3, 0)$ as $n \to \infty$. -/
theorem tendsto_iterate_quadOp_nonChaoticCubic_zero_of_two_eq_zero_of_one_mem_Ioo
    {x : Fin 3 → ℝ} (hx : x ∈ simplexSet 3) (hx2 : x 2 = 0) (hx1 : x 1 ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ (quadOp (nonChaoticCubic 0))^[n] x) atTop (nhds fixedPtS3) := by
  have hz_zero : ∀ n : ℕ, ((quadOp (nonChaoticCubic 0))^[n] x) 2 = 0 := fun n ↦ by
    rw [iterate_quadOp_nonChaoticCubic_zero_two_eq hx n, hx2]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rfl
    · exact iterate_logisticMap_three_boundary (Or.inl rfl) hn
  have hy_eq : ∀ n : ℕ, ((quadOp (nonChaoticCubic 0))^[n] x) 1 = (logisticMap 3)^[n] (x 1) :=
    fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih =>
        have hmem := (mapsTo_quadOp_nonChaoticCubic (by norm_num : (0 : ℝ) ∈ Icc 0 3)).iterate n hx
        have hsum : ((quadOp (nonChaoticCubic 0))^[n] x) 0 +
            ((quadOp (nonChaoticCubic 0))^[n] x) 1 +
            ((quadOp (nonChaoticCubic 0))^[n] x) 2 = 1 := by
          simpa [Fin.sum_univ_three] using sum_eq_one_of_mem_simplexSet hmem
        have hx0 : ((quadOp (nonChaoticCubic 0))^[n] x) 0 =
            1 - ((quadOp (nonChaoticCubic 0))^[n] x) 1 := by linarith [hz_zero n]
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          quadOp_nonChaoticCubic_one_apply, zero_mul, zero_mul, add_zero, hx0, ih,
          logisticMap_apply]
        ring
  have hy_tend :
      Tendsto (fun n ↦ ((quadOp (nonChaoticCubic 0))^[n] x) 1) atTop (nhds (2 / 3)) := by
    simpa [hy_eq] using tendsto_iterate_logisticMap_three_of_mem_Ioo hx1
  have hx_tend :
      Tendsto (fun n ↦ ((quadOp (nonChaoticCubic 0))^[n] x) 0) atTop (nhds (1 / 3)) := by
    rw [show (fun n ↦ ((quadOp (nonChaoticCubic 0))^[n] x) 0) =
        fun n ↦ 1 - ((quadOp (nonChaoticCubic 0))^[n] x) 1 from funext fun n ↦ by
      have hmem := (mapsTo_quadOp_nonChaoticCubic (by norm_num : (0 : ℝ) ∈ Icc 0 3)).iterate n hx
      have hsum : ((quadOp (nonChaoticCubic 0))^[n] x) 0 +
          ((quadOp (nonChaoticCubic 0))^[n] x) 1 +
          ((quadOp (nonChaoticCubic 0))^[n] x) 2 = 1 := by
        simpa [Fin.sum_univ_three] using sum_eq_one_of_mem_simplexSet hmem
      linarith [hz_zero n]]
    convert tendsto_const_nhds.sub hy_tend using 2; norm_num
  rw [tendsto_pi_nhds]
  intro i
  fin_cases i
  · simpa [fixedPtS3_apply] using hx_tend
  · simpa [fixedPtS3_apply] using hy_tend
  · simp [fixedPtS3_apply, hz_zero]

/-- For $a = 0$ and $x \in S^2$ with $x_2 = 1$ or $(x_2 = 0 \land (x_1 = 0 \lor x_1 = 1))$, the
orbit $(V_3|_{a=0})^n(x)$ reaches and remains at $s_1$ for all $n \ge 1$. -/
theorem tendsto_iterate_quadOp_nonChaoticCubic_zero_of_boundary {x : Fin 3 → ℝ}
    (hx : x ∈ simplexSet 3) (hbd : x 2 = 1 ∨ (x 2 = 0 ∧ (x 1 = 0 ∨ x 1 = 1))) :
    Tendsto (fun n : ℕ ↦ (quadOp (nonChaoticCubic 0))^[n] x) atTop (nhds fixedPtS1) := by
  have hsum : x 0 + x 1 + x 2 = 1 := by
    simpa [Fin.sum_univ_three] using sum_eq_one_of_mem_simplexSet hx
  have hstep1 : quadOp (nonChaoticCubic 0) x = fixedPtS1 := by
    have h01 : (x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 1) ∨ (x 0 = 1 ∧ x 1 = 0 ∧ x 2 = 0) ∨
        (x 0 = 0 ∧ x 1 = 1 ∧ x 2 = 0) := by
      rcases hbd with hz1 | ⟨hz0, hy0 | hy1⟩
      · exact Or.inl ⟨by linarith [nonneg_of_mem_simplexSet hx 0, nonneg_of_mem_simplexSet hx 1],
          by linarith [nonneg_of_mem_simplexSet hx 0, nonneg_of_mem_simplexSet hx 1], hz1⟩
      · exact Or.inr (Or.inl ⟨by linarith, hy0, hz0⟩)
      · exact Or.inr (Or.inr ⟨by linarith, hy1, hz0⟩)
    refine funext (forall_fin_three ?_ ?_ ?_)
    · rw [quadOp_nonChaoticCubic_zero_apply, fixedPtS1_apply]
      rcases h01 with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> simp [h0, h1, h2]
    · rw [quadOp_nonChaoticCubic_one_apply, fixedPtS1_apply]
      rcases h01 with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> simp [h0, h1, h2]
    · rw [quadOp_nonChaoticCubic_two_apply, fixedPtS1_apply]
      rcases h01 with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> simp [h0, h1, h2]
  have hfix : quadOp (nonChaoticCubic 0) fixedPtS1 = fixedPtS1 := by
    refine funext (forall_fin_three ?_ ?_ ?_) <;> simp
  have htail : ∀ n ≥ 1, (quadOp (nonChaoticCubic 0))^[n] x = fixedPtS1 := fun n hn ↦ by
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Function.iterate_succ_apply, hstep1]
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih (by omega), hfix]
  exact tendsto_atTop_of_eventually_const (i₀ := 1) htail

/-- At $a = 3$, the second coordinate of `quadOp (nonChaoticCubic 3) x` reduces to
`logisticMap 3 (x 1)` whenever $\sum_i x_i = 1$. -/
theorem quadOp_nonChaoticCubic_three_one_eq {x : Fin 3 → ℝ} (hx : ∑ i : Fin 3, x i = 1) :
    quadOp (nonChaoticCubic 3) x 1 = logisticMap 3 (x 1) := by
  have hsum : x 0 + x 1 + x 2 = 1 := by simpa [Fin.sum_univ_three] using hx
  rw [quadOp_nonChaoticCubic_one_apply, logisticMap_apply]
  have hx02 : x 0 + x 2 = 1 - x 1 := by linarith
  calc 3 * x 0 * x 1 + 3 * x 1 * x 2 = 3 * (x 0 + x 2) * x 1 := by ring
    _ = 3 * x 1 * (1 - x 1) := by rw [hx02]; ring

/-- At $a = 3$, the second coordinate of the $n$-th iterate of `quadOp (nonChaoticCubic 3)` at
$x \in S^2$ equals `(logisticMap 3)^[n] (x 1)`. -/
theorem iterate_quadOp_nonChaoticCubic_three_one_eq {x : Fin 3 → ℝ} (hx : x ∈ simplexSet 3)
    (n : ℕ) : ((quadOp (nonChaoticCubic 3))^[n] x) 1 = (logisticMap 3)^[n] (x 1) := by
  have h1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
  have hswap := iterate_quadOp_nonChaoticCubic_swap_apply 0 n x
  rw [show (3 - 0 : ℝ) = 3 by norm_num] at hswap
  have heq := congrFun hswap 1
  simp only [Function.comp_apply, h1] at heq
  rw [← heq]
  simpa [Function.comp_apply, h1] using
    iterate_quadOp_nonChaoticCubic_zero_two_eq (mem_simplexSet_swap hx) n

private lemma swap_fin_three_apply :
    Equiv.swap (1 : Fin 3) 2 0 = 0 ∧ Equiv.swap (1 : Fin 3) 2 1 = 2 ∧
      Equiv.swap (1 : Fin 3) 2 2 = 1 :=
  ⟨by decide, by decide, by decide⟩

/-- For $a = 3$ and $x \in S^2$ with $x_1 \in (0, 1)$,
$(V_3|_{a=3})^n(x) \to s_3 = (1/3, 2/3, 0)$ as $n \to \infty$. -/
theorem tendsto_iterate_quadOp_nonChaoticCubic_three_of_one_mem_Ioo {x : Fin 3 → ℝ}
    (hx : x ∈ simplexSet 3) (hx1 : x 1 ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ (quadOp (nonChaoticCubic 3))^[n] x) atTop (nhds fixedPtS3) := by
  have ⟨h0, h1, h2⟩ := swap_fin_three_apply
  have hlim := tendsto_iterate_quadOp_swap
    (tendsto_iterate_quadOp_nonChaoticCubic_zero_of_two_mem_Ioo (mem_simplexSet_swap hx)
      (by simpa [Function.comp_apply, h2] using hx1))
  rw [show (3 - 0 : ℝ) = 3 by norm_num] at hlim
  rwa [show fixedPtS2 ∘ Equiv.swap (1 : Fin 3) 2 = fixedPtS3 from by
    ext i; fin_cases i <;> simp [Function.comp_apply, h0, h1, h2]] at hlim

/-- For $a = 3$ and $x \in S^2$ with $x_1 = 0$ and $x_2 \in (0, 1)$,
$(V_3|_{a=3})^n(x) \to s_2 = (1/3, 0, 2/3)$ as $n \to \infty$. -/
theorem tendsto_iterate_quadOp_nonChaoticCubic_three_of_one_eq_zero_of_two_mem_Ioo
    {x : Fin 3 → ℝ} (hx : x ∈ simplexSet 3) (hx1 : x 1 = 0) (hx2 : x 2 ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ (quadOp (nonChaoticCubic 3))^[n] x) atTop (nhds fixedPtS2) := by
  have ⟨h0, h1, h2⟩ := swap_fin_three_apply
  have hlim := tendsto_iterate_quadOp_swap
    (tendsto_iterate_quadOp_nonChaoticCubic_zero_of_two_eq_zero_of_one_mem_Ioo
      (mem_simplexSet_swap hx) (by simpa [Function.comp_apply, h2] using hx1)
      (by simpa [Function.comp_apply, h1] using hx2))
  rw [show (3 - 0 : ℝ) = 3 by norm_num] at hlim
  rwa [show fixedPtS3 ∘ Equiv.swap (1 : Fin 3) 2 = fixedPtS2 from by
    ext i; fin_cases i <;> simp [Function.comp_apply, h0, h1, h2]] at hlim

/-- For $a = 3$ and $x \in S^2$ with $x_1 = 1$ or $(x_1 = 0 \land (x_2 = 0 \lor x_2 = 1))$, the
orbit $(V_3|_{a=3})^n(x)$ reaches and remains at $s_1$ for all $n \ge 1$. -/
theorem tendsto_iterate_quadOp_nonChaoticCubic_three_of_boundary {x : Fin 3 → ℝ}
    (hx : x ∈ simplexSet 3) (hbd : x 1 = 1 ∨ (x 1 = 0 ∧ (x 2 = 0 ∨ x 2 = 1))) :
    Tendsto (fun n : ℕ ↦ (quadOp (nonChaoticCubic 3))^[n] x) atTop (nhds fixedPtS1) := by
  have ⟨h0, h1, h2⟩ := swap_fin_three_apply
  have hlim := tendsto_iterate_quadOp_swap
    (tendsto_iterate_quadOp_nonChaoticCubic_zero_of_boundary (mem_simplexSet_swap hx)
      (by simpa [Function.comp_apply, h1, h2] using hbd))
  rw [show (3 - 0 : ℝ) = 3 by norm_num] at hlim
  rwa [show fixedPtS1 ∘ Equiv.swap (1 : Fin 3) 2 = fixedPtS1 from by
    ext i; fin_cases i <;> simp [Function.comp_apply, h0, h1, h2]] at hlim

end LogisticThreeAndRemarkFive

end Papers.arxiv_2106_15958
