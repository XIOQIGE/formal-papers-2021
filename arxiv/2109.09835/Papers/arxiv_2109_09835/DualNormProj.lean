module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilnura Usmanova, Maryam Kamgarpour, Andreas
   Krause, Kfir Yehuda Levy, "Fast Projection Onto Convex Smooth Constraints", arXiv:2109.09835v1,
   https://arxiv.org/abs/2109.09835. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.SemismoothProjection
public import PaperLib.Optimization.VariationalAnalysis.NearestPoint
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2109_09835.CuttingPlane
public import Papers.arxiv_2109_09835.Defs
public import Papers.arxiv_2109_09835.NormDuality

import PaperLib.Optimization.Minimax.SionMinimax
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Compactness.Compact

/-!
# Exact Dual Projection Oracle, Norm-Ball Conversion, and Polar-Set Projection

Exact Lagrangian dual evaluation, primal recovery, exact dual derivative (with chain-rule sign
repair and concrete counterexample), logarithmic-complexity dual-to-primal norm-ball projection
conversion, polar-set extension on canonical `InnerProductSpace.oneSidedPolar` and
`Convex.supportFun`, and a concrete non-smooth $\ell_1 / \ell_\infty$ benchmark witness using
`Optimization.projLinfBall 1` for `arXiv:2109.09835v1`, proved in Lean under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2109_09835.normBallDualObj`, `Papers.arxiv_2109_09835.normBallPrimalSol`,
  `Papers.arxiv_2109_09835.normBallDualObj_eq_dualProj`,
  `Papers.arxiv_2109_09835.normBallPrimalSol_isMinOn`: norm-ball Lagrangian dual objective,
  closed-form primal recovery via the dual-norm ball projection oracle, exact dual value identity,
  and unique unconstrained primal optimality.
* `Papers.arxiv_2109_09835.normBallDualObj_supergrad`,
  `Papers.arxiv_2109_09835.hasDerivAt_normBallDualObj`,
  `Papers.arxiv_2109_09835.not_hasDerivAt_paper_dualExactGrad_sign`,
  `Papers.arxiv_2109_09835.dualProjOracle`, `Papers.arxiv_2109_09835.dualProjOracle_spec`:
  global supergradient inequality, repaired exact dual derivative formula, concrete Euclidean
  disproof of the `+`-sign typo, and exact dual value/derivative/primal oracle.
* `Papers.arxiv_2109_09835.normBallDualTol`, `Papers.arxiv_2109_09835.normBallBisectSteps`,
  `Papers.arxiv_2109_09835.dualNormBallProject`,
  `Papers.arxiv_2109_09835.dualNormBallProject_querySet`,
  `Papers.arxiv_2109_09835.card_dualNormBallProject_querySet_le`,
  `Papers.arxiv_2109_09835.dualNormBallProject_eq_of_eqOn_querySet`,
  `Papers.arxiv_2109_09835.dualNormBallProject_isApproxProjection`,
  `Papers.arxiv_2109_09835.polarDualTol`, `Papers.arxiv_2109_09835.polarBisectSteps`,
  `Papers.arxiv_2109_09835.polarSetProject_isApproxProjection`,
  `Papers.arxiv_2109_09835.polarNormBallProject_isApproxProjection`: $O(\log(1/\varepsilon))$
  dual-to-primal norm-ball projection conversion, semantic query-set locality and cardinality bound,
  and general (non-symmetric and symmetric) polar-set projection conversion.
* `Papers.arxiv_2109_09835.dualNorm_l1_eq_linfNorm`,
  `Papers.arxiv_2109_09835.isMetricProj_projLinfBall_one`,
  `Papers.arxiv_2109_09835.l1NormBall_dualProj_witness`: $\ell_1 / \ell_\infty$ norm duality,
  metric projection property of `Optimization.projLinfBall 1`, and non-smooth $\ell_1$-ball
  projection witness in $\mathbb{R}^2$.

## Source correspondence

From `main.tex` and `appendix.tex`
(`arXiv:2109.09835v1`):

* `appendix.tex:490-596`: `normBallDualObj`,
  `normBallDualObj_eq_dualObj`, `normBallPrimalSol`, `normBallDualObj_eq_dualProj`,
  `normBallPrimalSol_isMinOn`, `normBallDualObj_supergrad`, `hasDerivAt_normBallDualObj`,
  `not_hasDerivAt_paper_dualExactGrad_sign`, `dualProjOracle`, `dualProjOracle_spec`.
* `main.tex:368-376`, `appendix.tex:613-633`: `normBallDualTol`,
  `normBallBisectSteps`, `dualNormBallProject`, `dualNormBallProject_querySet`,
  `card_dualNormBallProject_querySet_le`, `dualNormBallProject_eq_of_eqOn_querySet`,
  `dualNormBallProject_isApproxProjection`, `polarDualTol`, `polarBisectSteps`,
  `polarSetProject_isApproxProjection`, `polarNormBallProject_isApproxProjection`.
* `main.tex:168, 359, 366`: `dualNorm_l1_eq_linfNorm`, `isMetricProj_projLinfBall_one`,
  `l1NormBall_dualProj_witness`.

## Formalization Notes

* `appendix.tex:521-522` and `appendix.tex:555`: differentiating
  $-\lambda + \|x_0\|^2 - \frac{\lambda^2}{4}\|\Pi_*(2x_0/\lambda) - 2x_0/\lambda\|^2$ with respect
  to $\lambda > 0$ yields
  $-1 - \frac{\lambda}{2}\|\Pi_*(2x_0/\lambda) - 2x_0/\lambda\|^2
  - \langle \Pi_*(2x_0/\lambda) - 2x_0/\lambda, x_0\rangle$
  (matching $P(x_\lambda) - 1$) rather than the printed
  $+\langle \Pi_*(2x_0/\lambda) - 2x_0/\lambda, x_0\rangle$ sign. Verified by
  `hasDerivAt_normBallDualObj` and witnessed on $n = 1$, $P(x) = \|x\|$, $x_0 = 2 e_0$,
  $\lambda = 1$ by `not_hasDerivAt_paper_dualExactGrad_sign`, where the true derivative is $1/2$
  while the printed `+`-sign expression evaluates to $-23/2$.
-/

@[expose] public section
noncomputable section

open Filter Metric Set Topology
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2109_09835

/-! ### 1. Exact Dual Value, Dual Derivative (with Sign Repair), Primal Recovery, and Oracle -/

section DualOracleAndGrad

/-- Norm-ball Lagrangian dual objective
$d_{\mathrm{norm}}(\lambda) = \inf_{x \in \mathbb{R}^n} (\|x_0 - x\|^2 + \lambda (P(x) - 1))$. -/
def normBallDualObj {n : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    (P : EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℝ) : ℝ :=
  sInf ((fun x ↦ ‖x0 - x‖ ^ 2 + lam * (P x - 1)) '' Set.univ)

/-- Definitional unfolding of `normBallDualObj`. -/
theorem normBallDualObj_def {n : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    (P : EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℝ) :
    normBallDualObj x0 P lam = sInf ((fun x ↦ ‖x0 - x‖ ^ 2 + lam * (P x - 1)) '' Set.univ) := rfl

/-- Equivalence between `normBallDualObj` and the single-constraint specialization of `dualObj`. -/
theorem normBallDualObj_eq_dualObj {n : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    (P : EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℝ) :
    normBallDualObj x0 P lam =
      dualObj x0 (fun _ : Fin 1 ↦ fun x ↦ P x - 1) (WithLp.toLp 2 fun _ ↦ lam) := by
  rw [normBallDualObj_def, dualObj_def]
  congr 1; ext v; constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x, hx, ?_⟩
    dsimp only
    rw [lagrangian_eq_add_sum, norm_sub_rev x x0]
    simp
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x, hx, ?_⟩
    dsimp only
    rw [lagrangian_eq_add_sum, norm_sub_rev x x0]
    simp

/-- Primal point recovered from a dual-ball projection selector `projDual`:
$x_\lambda = x_0 - \frac{\lambda}{2} \Pi_*(2 x_0 / \lambda)$ for $\lambda \ne 0$, and $x_0$ at
$\lambda = 0$. -/
def normBallPrimalSol {n : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    (projDual : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  if lam = 0 then x0 else x0 - (lam / 2) • projDual ((2 / lam) • x0)

/-- Definitional unfolding of `normBallPrimalSol`. -/
theorem normBallPrimalSol_def {n : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    (projDual : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    normBallPrimalSol x0 projDual lam =
      if lam = 0 then x0 else x0 - (lam / 2) • projDual ((2 / lam) • x0) := rfl

/-- At $\lambda = 0$, `normBallPrimalSol` evaluates to `x0`. -/
theorem normBallPrimalSol_zero {n : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    (projDual : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    normBallPrimalSol x0 projDual 0 = x0 := by
  simp [normBallPrimalSol_def]

/-- For $\lambda > 0$, `normBallPrimalSol` evaluates to
$x_0 - \frac{\lambda}{2} \Pi_*(2 x_0 / \lambda)$. -/
theorem normBallPrimalSol_of_pos {n : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    (projDual : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 < lam) :
    normBallPrimalSol x0 projDual lam = x0 - (lam / 2) • projDual ((2 / lam) • x0) := by
  rw [normBallPrimalSol_def, ite_eq_right_iff.2 fun h ↦ absurd h hlam.ne']

private lemma complete_square_normBall {n : ℕ} (x0 x y : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    ‖x0 - x‖ ^ 2 + lam * (⟪x, y⟫_ℝ - 1) =
      ‖x - (x0 - (lam / 2) • y)‖ ^ 2 + (-lam + ‖x0‖ ^ 2 - ‖(lam / 2) • y - x0‖ ^ 2) := by
  rw [norm_sub_sq_real x0 x, norm_sub_sq_real x (x0 - (lam / 2) • y),
    norm_sub_rev x0 ((lam / 2) • y), inner_sub_right, real_inner_smul_right, real_inner_comm x x0]
  ring

private lemma quad_norm_factor {n : ℕ} (x0 y : EuclideanSpace ℝ (Fin n)) {lam : ℝ}
    (hlam : lam ≠ 0) :
    ‖(lam / 2) • y - x0‖ ^ 2 = lam ^ 2 / 4 * ‖y - (2 / lam) • x0‖ ^ 2 := by
  have h1 : (lam / 2) • y - x0 = (lam / 2) • (y - (2 / lam) • x0) := by
    rw [smul_sub, smul_smul]
    have hmul : lam / 2 * (2 / lam) = 1 := by field_simp
    rw [hmul, one_smul]
  rw [h1, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

private lemma sion_minimax_supportFun {n : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    {Y : Set (EuclideanSpace ℝ (Fin n))} {P : EuclideanSpace ℝ (Fin n) → ℝ}
    (hY0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ Y) (hY_conv : Convex ℝ Y) (hY_comp : IsCompact Y)
    (hP_sup : ∀ x, sSup ((fun y ↦ ⟪x, y⟫_ℝ) '' Y) = P x) (lam : ℝ) (hlam : 0 ≤ lam) :
    let M : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
      fun x y ↦ ‖x0 - x‖ ^ 2 + lam * (⟪x, y⟫_ℝ - 1)
    Y.Nonempty ∧ Convex ℝ Y ∧ IsCompact Y ∧
      (∀ y ∈ Y, StrongConvexOn Set.univ 2 (fun x ↦ M x y)) ∧
      (∀ y ∈ Y, Continuous (fun x ↦ M x y)) ∧
      (∀ x, ContinuousOn (fun y ↦ M x y) Y) ∧
      (∀ x, ConcaveOn ℝ Y (fun y ↦ M x y)) ∧
      (∀ x, sSup ((fun y ↦ M x y) '' Y) = ‖x0 - x‖ ^ 2 + lam * (P x - 1)) ∧
      (∀ y, sInf ((fun x ↦ M x y) '' Set.univ) =
        -lam + ‖x0‖ ^ 2 - ‖(lam / 2) • y - x0‖ ^ 2) ∧
      sSup ((fun y ↦ sInf ((fun x ↦ M x y) '' Set.univ)) '' Y) =
        sInf ((fun x ↦ sSup ((fun y ↦ M x y) '' Y)) '' Set.univ) := by
  intro M
  have hY_ne : Y.Nonempty := ⟨0, hY0⟩
  have hsc : ∀ y ∈ Y, StrongConvexOn Set.univ 2 (fun x ↦ M x y) := by
    intro y _
    have h1 := strongConvexOn_norm_sub_sq x0
    have haff : ConvexOn ℝ Set.univ (fun x ↦ lam * (⟪x, y⟫_ℝ - 1)) := by
      let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ :=
        { toFun := fun x ↦ lam * ⟪x, y⟫_ℝ
          map_add' := fun a b ↦ by simp [inner_add_left, mul_add]
          map_smul' := fun c a ↦ by simp [real_inner_smul_left]; ring }
      have heq : (fun x ↦ lam * (⟪x, y⟫_ℝ - 1)) = fun x ↦ L x + (-lam) := by
        ext x; simp [L]; ring
      rw [heq]
      exact (L.convexOn convex_univ).add (convexOn_const (-lam) convex_univ)
    have hadd := h1.add (strongConvexOn_zero.2 haff)
    refine ⟨convex_univ, fun x hx z hz a b ha hb hab ↦ ?_⟩
    simpa [M, norm_sub_rev x0 x, norm_sub_rev x0 z, norm_sub_rev x0 (a • x + b • z)] using
      hadd.2 hx hz ha hb hab
  have hcont_x : ∀ y ∈ Y, Continuous (fun x ↦ M x y) := fun y _ ↦ by fun_prop
  have hcont_y : ∀ x, ContinuousOn (fun y ↦ M x y) Y := fun x ↦ by fun_prop
  have hconc_y : ∀ x, ConcaveOn ℝ Y (fun y ↦ M x y) := fun x ↦ by
    let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ :=
      { toFun := fun y ↦ lam * ⟪x, y⟫_ℝ
        map_add' := fun a b ↦ by simp [inner_add_right, mul_add]
        map_smul' := fun c a ↦ by simp [real_inner_smul_right]; ring }
    have heq : (fun y ↦ M x y) = fun y ↦ L y + (‖x0 - x‖ ^ 2 - lam) := by
      ext y; simp [M, L]; ring
    rw [heq]
    exact (L.concaveOn hY_conv).add (concaveOn_const _ hY_conv)
  have hsup_x : ∀ x, sSup ((fun y ↦ M x y) '' Y) = ‖x0 - x‖ ^ 2 + lam * (P x - 1) := fun x ↦ by
    have hP_eq : sSup ((fun y ↦ ⟪x, y⟫_ℝ) '' Y) = P x := hP_sup x
    have hcont_inner : ContinuousOn (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪x, y⟫_ℝ) Y :=
      (by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪x, y⟫_ℝ).continuousOn
    obtain ⟨yMax, hyMax, hyMax_is⟩ := hY_comp.exists_isMaxOn hY_ne hcont_inner
    have hyMax_eq : ⟪x, yMax⟫_ℝ = P x := by
      rw [← hP_eq]
      have hG1 : IsGreatest ((fun y ↦ ⟪x, y⟫_ℝ) '' Y) ⟪x, yMax⟫_ℝ :=
        ⟨⟨yMax, hyMax, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hyMax_is hy⟩
      exact hG1.csSup_eq.symm
    have hG2 : IsGreatest ((fun y ↦ M x y) '' Y) (‖x0 - x‖ ^ 2 + lam * (P x - 1)) := by
      refine ⟨⟨yMax, hyMax, ?_⟩, ?_⟩
      · dsimp only [M]; rw [hyMax_eq]
      · rintro _ ⟨y, hy, rfl⟩
        have hy_le : ⟪x, y⟫_ℝ ≤ P x := by rw [← hyMax_eq]; exact hyMax_is hy
        dsimp only [M]
        nlinarith [mul_le_mul_of_nonneg_left hy_le hlam]
    exact hG2.csSup_eq
  have hinf_y : ∀ y, sInf ((fun x ↦ M x y) '' Set.univ) =
      -lam + ‖x0‖ ^ 2 - ‖(lam / 2) • y - x0‖ ^ 2 := fun y ↦ by
    set u := x0 - (lam / 2) • y
    have hL : IsLeast ((fun x ↦ M x y) '' Set.univ)
        (-lam + ‖x0‖ ^ 2 - ‖(lam / 2) • y - x0‖ ^ 2) := by
      refine ⟨⟨u, mem_univ u, ?_⟩, ?_⟩
      · dsimp only [M]; rw [complete_square_normBall]; simp [u]
      · rintro _ ⟨x, -, rfl⟩
        dsimp only [M]; rw [complete_square_normBall]
        linarith [sq_nonneg ‖x - u‖]
    exact hL.csInf_eq
  have hbdd_col : ∀ y ∈ Y, BddBelow ((fun x ↦ M x y) '' Set.univ) := fun y _ ↦ by
    refine ⟨-lam + ‖x0‖ ^ 2 - ‖(lam / 2) • y - x0‖ ^ 2, ?_⟩
    rintro _ ⟨x, -, rfl⟩
    dsimp only [M]; rw [complete_square_normBall]
    linarith [sq_nonneg ‖x - (x0 - (lam / 2) • y)‖]
  have hstrong : sSup ((fun y ↦ sInf ((fun x ↦ M x y) '' Set.univ)) '' Y) =
      sInf ((fun x ↦ sSup ((fun y ↦ M x y) '' Y)) '' Set.univ) := by
    have hval := Optimization.maximinValue_eq_minimaxValue_of_convexOn_concaveOn
      Set.univ_nonempty hY_ne hY_comp hbdd_col
      (fun y hy ↦ (hcont_x y hy).continuousOn)
      (fun y hy ↦ strongConvexOn_zero.1 ((hsc y hy).mono zero_le_two))
      (fun x _ ↦ hcont_y x) (fun x _ ↦ hconc_y x)
    rwa [GameTheory.maximinValue_def, GameTheory.minimaxValue_def] at hval
  exact ⟨hY_ne, hY_conv, hY_comp, hsc, hcont_x, hcont_y, hconc_y, hsup_x, hinf_y, hstrong⟩

private lemma vectorNorm_dualUnitBall_spec {n : ℕ} {P : EuclideanSpace ℝ (Fin n) → ℝ}
    (hP : IsVectorNorm P) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ normUnitBall (dualNorm P) ∧
      Convex ℝ (normUnitBall (dualNorm P)) ∧
      IsCompact (normUnitBall (dualNorm P)) ∧
      ∀ x, sSup ((fun y ↦ ⟪x, y⟫_ℝ) '' normUnitBall (dualNorm P)) = P x := by
  have hPstar := isVectorNorm_dualNorm hP
  refine ⟨hPstar.zero_mem_normUnitBall, hPstar.convex_normUnitBall,
    isCompact_normUnitBall hPstar, fun x ↦ ?_⟩
  rw [← dualNorm_dualNorm hP x, dualNorm_def]
  congr 1; ext r; simp [real_inner_comm]

private lemma isGreatest_supportFun_maximin {n : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    {Y : Set (EuclideanSpace ℝ (Fin n))} {P : EuclideanSpace ℝ (Fin n) → ℝ}
    (hY0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ Y) (hY_conv : Convex ℝ Y) (hY_comp : IsCompact Y)
    (hP_sup : ∀ x, sSup ((fun y ↦ ⟪x, y⟫_ℝ) '' Y) = P x)
    {projDual : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hproj : VariationalAnalysis.IsMetricProj Y projDual)
    {lam : ℝ} (hlam : 0 < lam) :
    let M : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
      fun x y ↦ ‖x0 - x‖ ^ 2 + lam * (⟪x, y⟫_ℝ - 1)
    let yBar := projDual ((2 / lam) • x0)
    IsGreatest ((fun y ↦ sInf ((fun x ↦ M x y) '' Set.univ)) '' Y)
      (sInf ((fun x ↦ M x yBar) '' Set.univ)) := by
  intro M yBar
  obtain ⟨_, _, _, _, _, _, _, _, hinf_y, _⟩ :=
    sion_minimax_supportFun x0 hY0 hY_conv hY_comp hP_sup lam hlam.le
  refine ⟨⟨yBar, hproj.apply_mem _, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  dsimp only
  rw [hinf_y y, hinf_y yBar, quad_norm_factor x0 y hlam.ne', quad_norm_factor x0 yBar hlam.ne']
  have hdist : ‖yBar - (2 / lam) • x0‖ ≤ ‖y - (2 / lam) • x0‖ := by
    simpa only [dist_eq_norm, norm_sub_rev] using hproj.dist_le ((2 / lam) • x0) hy
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hdist 2, sq_nonneg lam]

private lemma supportFunDualObj_eq_dualProj {n : ℕ} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {P : EuclideanSpace ℝ (Fin n) → ℝ} (hY0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ Y)
    (hY_conv : Convex ℝ Y) (hY_comp : IsCompact Y)
    (hP_sup : ∀ x, sSup ((fun y ↦ ⟪x, y⟫_ℝ) '' Y) = P x)
    (x0 : EuclideanSpace ℝ (Fin n))
    {projDual : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hproj : VariationalAnalysis.IsMetricProj Y projDual)
    {lam : ℝ} (hlam : 0 < lam) :
    normBallDualObj x0 P lam =
      -lam + ‖x0‖ ^ 2 - lam ^ 2 / 4 * ‖projDual ((2 / lam) • x0) - (2 / lam) • x0‖ ^ 2 := by
  obtain ⟨_, _, _, _, _, _, _, hsup_x, hinf_y, hstrong⟩ :=
    sion_minimax_supportFun x0 hY0 hY_conv hY_comp hP_sup lam hlam.le
  set M : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x y ↦ ‖x0 - x‖ ^ 2 + lam * (⟪x, y⟫_ℝ - 1)
  have hd_eq : normBallDualObj x0 P lam =
      sInf ((fun x ↦ sSup ((fun y ↦ M x y) '' Y)) '' Set.univ) := by
    rw [normBallDualObj_def]
    congr 1; ext v; simp only [mem_image, mem_univ, true_and]
    exact exists_congr fun x ↦ by rw [hsup_x x]
  rw [hd_eq, ← hstrong,
    (isGreatest_supportFun_maximin x0 hY0 hY_conv hY_comp hP_sup hproj hlam).csSup_eq,
    hinf_y _, quad_norm_factor x0 _ hlam.ne']

/-- **Exact Dual Value Formula via Dual-Norm Ball Projection**: for any vector norm `P`, dual-ball
metric projection `projDual`, and $\lambda > 0$,
$d_{\mathrm{norm}}(\lambda) = -\lambda + \|x_0\|^2 - \frac{\lambda^2}{4}
\|\Pi_*(2 x_0 / \lambda) - 2 x_0 / \lambda\|^2$. -/
theorem normBallDualObj_eq_dualProj {n : ℕ} {P : EuclideanSpace ℝ (Fin n) → ℝ}
    (hP : IsVectorNorm P) (x0 : EuclideanSpace ℝ (Fin n))
    {projDual : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hproj : VariationalAnalysis.IsMetricProj (normUnitBall (dualNorm P)) projDual)
    {lam : ℝ} (hlam : 0 < lam) :
    normBallDualObj x0 P lam =
      -lam + ‖x0‖ ^ 2 - lam ^ 2 / 4 * ‖projDual ((2 / lam) • x0) - (2 / lam) • x0‖ ^ 2 := by
  obtain ⟨hY0, hY_conv, hY_comp, hP_sup⟩ := vectorNorm_dualUnitBall_spec hP
  exact supportFunDualObj_eq_dualProj hY0 hY_conv hY_comp hP_sup x0 hproj hlam

private lemma supportFunPrimalSol_isMinOn {n : ℕ} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {P : EuclideanSpace ℝ (Fin n) → ℝ} (hY0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ Y)
    (hY_conv : Convex ℝ Y) (hY_comp : IsCompact Y)
    (hP_sup : ∀ x, sSup ((fun y ↦ ⟪x, y⟫_ℝ) '' Y) = P x)
    (hP_cont : Continuous P) (hP_conv : ConvexOn ℝ Set.univ P)
    (x0 : EuclideanSpace ℝ (Fin n))
    {projDual : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hproj : VariationalAnalysis.IsMetricProj Y projDual)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    IsMinOn (fun x ↦ ‖x0 - x‖ ^ 2 + lam * (P x - 1)) Set.univ
      (normBallPrimalSol x0 projDual lam) ∧
      (∀ x, IsMinOn (fun z ↦ ‖x0 - z‖ ^ 2 + lam * (P z - 1)) Set.univ x →
        x = normBallPrimalSol x0 projDual lam) ∧
      normBallDualObj x0 P lam =
        ‖x0 - normBallPrimalSol x0 projDual lam‖ ^ 2 +
          lam * (P (normBallPrimalSol x0 projDual lam) - 1) := by
  have hh_cont : ∀ _ : Fin 1, Continuous (fun x ↦ P x - 1) :=
    fun _ ↦ hP_cont.sub continuous_const
  have hh_conv : ∀ _ : Fin 1, ConvexOn ℝ Set.univ (fun x ↦ P x - 1) :=
    fun _ ↦ hP_conv.sub (concaveOn_const 1 convex_univ)
  set hvec : Fin 1 → EuclideanSpace ℝ (Fin n) → ℝ := fun _ x ↦ P x - 1
  set lvec : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ‖x0 - x‖ ^ 2 + lam * (P x - 1)
  have hlvec_eq : ∀ x, lvec x = lagrangian x0 hvec x (WithLp.toLp 2 fun _ ↦ lam) := fun x ↦ by
    dsimp only [lvec]
    rw [lagrangian_eq_add_sum, norm_sub_rev x x0]; simp [hvec]
  have hlam_nn : dualNonneg (WithLp.toLp 2 fun _ : Fin 1 ↦ lam) := fun _ ↦ hlam
  set xOpt := primalMinimizer x0 hvec (WithLp.toLp 2 fun _ ↦ lam)
  have hxOpt_min : IsMinOn lvec Set.univ xOpt := fun x hx ↦ by
    change lvec xOpt ≤ lvec x
    rw [hlvec_eq xOpt, hlvec_eq x]
    exact primalMinimizer_isMinOn x0 hh_cont hh_conv hlam_nn hx
  have hxOpt_uniq : ∀ x, IsMinOn lvec Set.univ x → x = xOpt := fun x hx ↦
    primalMinimizer_unique x0 hh_cont hh_conv hlam_nn (fun z hz ↦ by
      change lagrangian x0 hvec x _ ≤ lagrangian x0 hvec z _
      rw [← hlvec_eq x, ← hlvec_eq z]; exact hx hz)
  have hd_eq_opt : normBallDualObj x0 P lam = lvec xOpt := by
    rw [normBallDualObj_eq_dualObj,
      dualObj_eq_lagrangian_primalMinimizer x0 hh_cont hh_conv hlam_nn, hlvec_eq xOpt]
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · have hx0_min : IsMinOn lvec Set.univ x0 := fun x _ ↦ by simp [lvec, norm_nonneg]
    have hx0_eq : x0 = xOpt := hxOpt_uniq x0 hx0_min
    rw [normBallPrimalSol_zero]
    refine ⟨hx0_min, fun x hx ↦ (hxOpt_uniq x hx).trans hx0_eq.symm, ?_⟩
    rw [hd_eq_opt, ← hx0_eq]
  · obtain ⟨_, _, _, hsc, hcont_x, hcont_y, hconc_y, hsup_x, _, _⟩ :=
      sion_minimax_supportFun x0 hY0 hY_conv hY_comp hP_sup lam hlam
    set M : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
      fun x y ↦ ‖x0 - x‖ ^ 2 + lam * (⟪x, y⟫_ℝ - 1)
    set yBar := projDual ((2 / lam) • x0)
    have hyBar : yBar ∈ Y := hproj.apply_mem _
    have hxOpt_least : IsLeast ((fun x ↦ sSup ((fun y ↦ M x y) '' Y)) '' Set.univ)
        (sSup ((fun y ↦ M xOpt y) '' Y)) := by
      refine ⟨⟨xOpt, mem_univ xOpt, rfl⟩, ?_⟩
      rintro _ ⟨x, -, rfl⟩
      dsimp only
      rw [hsup_x xOpt, hsup_x x]
      exact hxOpt_min (mem_univ x)
    set xSol := normBallPrimalSol x0 projDual lam
    have hxSol_eq : xSol = x0 - (lam / 2) • yBar := normBallPrimalSol_of_pos x0 projDual hlam_pos
    have hxSol_min_M : IsMinOn (fun x ↦ M x yBar) Set.univ xSol := fun x _ ↦ by
      change M xSol yBar ≤ M x yBar
      dsimp only [M]
      rw [complete_square_normBall x0 xSol yBar lam, complete_square_normBall x0 x yBar lam,
        hxSol_eq]
      simp
    obtain ⟨_, hxOpt_eq_xSol⟩ := minimax_eq_argmin_at_maximin_euclidean (n := n) (μ := 2)
      zero_lt_two (mem_univ xOpt) hyBar hY_comp
      (fun y hy ↦ (hcont_x y hy).continuousOn) hsc
      (fun x _ ↦ hcont_y x) (fun x _ ↦ hconc_y x)
      hxOpt_least (isGreatest_supportFun_maximin x0 hY0 hY_conv hY_comp hP_sup hproj hlam_pos)
      (mem_univ xSol) hxSol_min_M
    rw [← hxOpt_eq_xSol]
    exact ⟨hxOpt_min, hxOpt_uniq, hd_eq_opt⟩

/-- **Exact Primal Minimizer Recovery**: for any vector norm `P`, dual-ball metric projection
`projDual`, and $\lambda \ge 0$, `normBallPrimalSol x0 projDual lam` is the unique global minimizer
of $x \mapsto \|x_0 - x\|^2 + \lambda (P(x) - 1)$ on $\mathbb{R}^n$, and attains
`normBallDualObj x0 P lam`. -/
theorem normBallPrimalSol_isMinOn {n : ℕ} {P : EuclideanSpace ℝ (Fin n) → ℝ} (hP : IsVectorNorm P)
    (x0 : EuclideanSpace ℝ (Fin n))
    {projDual : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hproj : VariationalAnalysis.IsMetricProj (normUnitBall (dualNorm P)) projDual)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    IsMinOn (fun x ↦ ‖x0 - x‖ ^ 2 + lam * (P x - 1)) Set.univ
      (normBallPrimalSol x0 projDual lam) ∧
      (∀ x, IsMinOn (fun z ↦ ‖x0 - z‖ ^ 2 + lam * (P z - 1)) Set.univ x →
        x = normBallPrimalSol x0 projDual lam) ∧
      normBallDualObj x0 P lam =
        ‖x0 - normBallPrimalSol x0 projDual lam‖ ^ 2 +
          lam * (P (normBallPrimalSol x0 projDual lam) - 1) := by
  obtain ⟨hY0, hY_conv, hY_comp, hP_sup⟩ := vectorNorm_dualUnitBall_spec hP
  exact supportFunPrimalSol_isMinOn hY0 hY_conv hY_comp hP_sup hP.continuous hP.convexOn
    x0 hproj hlam

private lemma inner_supportFunPrimalSol_eq {n : ℕ} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {P : EuclideanSpace ℝ (Fin n) → ℝ} (hY0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ Y)
    (hY_conv : Convex ℝ Y) (hY_comp : IsCompact Y)
    (hP_sup : ∀ x, sSup ((fun y ↦ ⟪x, y⟫_ℝ) '' Y) = P x)
    (hP_cont : Continuous P) (hP_conv : ConvexOn ℝ Set.univ P)
    (x0 : EuclideanSpace ℝ (Fin n))
    {projDual : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hproj : VariationalAnalysis.IsMetricProj Y projDual)
    {lam : ℝ} (hlam : 0 < lam) :
    let xSol := normBallPrimalSol x0 projDual lam
    let yLam := projDual ((2 / lam) • x0)
    ⟪xSol, yLam⟫_ℝ = P xSol ∧
      P xSol - 1 = -1 - lam / 2 * ‖yLam - (2 / lam) • x0‖ ^ 2 - ⟪yLam - (2 / lam) • x0, x0⟫_ℝ ∧
      P xSol - 1 = -1 - lam / 2 * ‖yLam‖ ^ 2 + ⟪yLam, x0⟫_ℝ := by
  intro xSol yLam
  obtain ⟨_, _, _, _, _, _, _, hsup_x, _, hstrong⟩ :=
    sion_minimax_supportFun x0 hY0 hY_conv hY_comp hP_sup lam hlam.le
  set M : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x y ↦ ‖x0 - x‖ ^ 2 + lam * (⟪x, y⟫_ℝ - 1)
  have hxSol_eq : xSol = x0 - (lam / 2) • yLam := normBallPrimalSol_of_pos x0 projDual hlam
  have hmin_M : IsMinOn (fun x ↦ M x yLam) Set.univ xSol := fun x _ ↦ by
    change M xSol yLam ≤ M x yLam
    dsimp only [M]
    rw [complete_square_normBall x0 xSol yLam lam, complete_square_normBall x0 x yLam lam,
      hxSol_eq]
    simp
  have hxSol_min : IsMinOn (fun x ↦ ‖x0 - x‖ ^ 2 + lam * (P x - 1)) Set.univ xSol :=
    (supportFunPrimalSol_isMinOn hY0 hY_conv hY_comp hP_sup hP_cont hP_conv x0 hproj hlam.le).1
  have hxSol_least : IsLeast ((fun x ↦ sSup ((fun y ↦ M x y) '' Y)) '' Set.univ)
      (sSup ((fun y ↦ M xSol y) '' Y)) := by
    refine ⟨⟨xSol, mem_univ xSol, rfl⟩, ?_⟩
    rintro _ ⟨x, -, rfl⟩
    dsimp only
    rw [hsup_x xSol, hsup_x x]
    exact hxSol_min (mem_univ x)
  have hchain : M xSol yLam = ‖x0 - xSol‖ ^ 2 + lam * (P xSol - 1) := by
    have hL : IsLeast ((fun x ↦ M x yLam) '' Set.univ) (M xSol yLam) :=
      ⟨⟨xSol, mem_univ xSol, rfl⟩, by rintro _ ⟨x, -, rfl⟩; exact hmin_M (mem_univ x)⟩
    have hinf_eq : sInf ((fun x ↦ M x yLam) '' Set.univ) = M xSol yLam := hL.csInf_eq
    rw [← hsup_x xSol, ← hxSol_least.csInf_eq, ← hstrong,
      (isGreatest_supportFun_maximin x0 hY0 hY_conv hY_comp hP_sup hproj hlam).csSup_eq, hinf_eq]
  have hinner : ⟪xSol, yLam⟫_ℝ = P xSol := by
    have hmul : lam * (⟪xSol, yLam⟫_ℝ - 1) = lam * (P xSol - 1) := by linarith
    have heq := mul_left_cancel₀ hlam.ne' hmul
    linarith
  have h1 : ⟪xSol, yLam⟫_ℝ - 1 = -1 - lam / 2 * ‖yLam‖ ^ 2 + ⟪yLam, x0⟫_ℝ := by
    change ⟪normBallPrimalSol x0 projDual lam, yLam⟫_ℝ - 1 = _
    rw [normBallPrimalSol_of_pos x0 projDual hlam, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_comm x0 yLam]
    ring
  have h2 : -1 - lam / 2 * ‖yLam - (2 / lam) • x0‖ ^ 2 - ⟪yLam - (2 / lam) • x0, x0⟫_ℝ =
      -1 - lam / 2 * ‖yLam‖ ^ 2 + ⟪yLam, x0⟫_ℝ := by
    rw [norm_sub_sq_real yLam ((2 / lam) • x0), inner_sub_left, real_inner_smul_left,
      real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_self_eq_norm_sq]
    have hne : lam ≠ 0 := hlam.ne'
    field_simp
    ring
  exact ⟨hinner, by linarith, by linarith⟩

private lemma supportFunDualObj_supergrad {n : ℕ} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {P : EuclideanSpace ℝ (Fin n) → ℝ} (hY0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ Y)
    (hY_conv : Convex ℝ Y) (hY_comp : IsCompact Y)
    (hP_sup : ∀ x, sSup ((fun y ↦ ⟪x, y⟫_ℝ) '' Y) = P x)
    (hP_cont : Continuous P) (hP_conv : ConvexOn ℝ Set.univ P)
    (x0 : EuclideanSpace ℝ (Fin n))
    {projDual : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hproj : VariationalAnalysis.IsMetricProj Y projDual)
    {lam1 lam2 : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) :
    normBallDualObj x0 P lam2 ≤ normBallDualObj x0 P lam1 +
      (P (normBallPrimalSol x0 projDual lam1) - 1) * (lam2 - lam1) := by
  set x1 := normBallPrimalSol x0 projDual lam1
  have h1 : normBallDualObj x0 P lam1 = ‖x0 - x1‖ ^ 2 + lam1 * (P x1 - 1) :=
    (supportFunPrimalSol_isMinOn hY0 hY_conv hY_comp hP_sup hP_cont hP_conv x0 hproj hlam1).2.2
  have h2 := supportFunPrimalSol_isMinOn hY0 hY_conv hY_comp hP_sup hP_cont hP_conv x0 hproj hlam2
  have hmin : ‖x0 - normBallPrimalSol x0 projDual lam2‖ ^ 2 +
      lam2 * (P (normBallPrimalSol x0 projDual lam2) - 1) ≤
      ‖x0 - x1‖ ^ 2 + lam2 * (P x1 - 1) := h2.1 (mem_univ x1)
  have h2eq := h2.2.2
  linarith

/-- Global concave supergradient inequality for `normBallDualObj x0 P`: for every
$\lambda_1, \lambda_2 \ge 0$,
$d_{\mathrm{norm}}(\lambda_2) \le d_{\mathrm{norm}}(\lambda_1)
+ (P(x_{\lambda_1}) - 1)(\lambda_2 - \lambda_1)$. -/
theorem normBallDualObj_supergrad {n : ℕ} {P : EuclideanSpace ℝ (Fin n) → ℝ} (hP : IsVectorNorm P)
    (x0 : EuclideanSpace ℝ (Fin n))
    {projDual : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hproj : VariationalAnalysis.IsMetricProj (normUnitBall (dualNorm P)) projDual)
    {lam1 lam2 : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) :
    normBallDualObj x0 P lam2 ≤ normBallDualObj x0 P lam1 +
      (P (normBallPrimalSol x0 projDual lam1) - 1) * (lam2 - lam1) := by
  obtain ⟨hY0, hY_conv, hY_comp, hP_sup⟩ := vectorNorm_dualUnitBall_spec hP
  exact supportFunDualObj_supergrad hY0 hY_conv hY_comp hP_sup hP.continuous hP.convexOn
    x0 hproj hlam1 hlam2

private lemma hasDerivAt_supportFunDualObj {n : ℕ} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {P : EuclideanSpace ℝ (Fin n) → ℝ} (hY0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ Y)
    (hY_conv : Convex ℝ Y) (hY_comp : IsCompact Y)
    (hP_sup : ∀ x, sSup ((fun y ↦ ⟪x, y⟫_ℝ) '' Y) = P x)
    (hP_cont : Continuous P) (hP_conv : ConvexOn ℝ Set.univ P)
    (x0 : EuclideanSpace ℝ (Fin n))
    {projDual : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hproj : VariationalAnalysis.IsMetricProj Y projDual)
    {lam : ℝ} (hlam : 0 < lam) :
    let yLam := projDual ((2 / lam) • x0)
    let g := -1 - lam / 2 * ‖yLam - (2 / lam) • x0‖ ^ 2 - ⟪yLam - (2 / lam) • x0, x0⟫_ℝ
    HasDerivAt (normBallDualObj x0 P) g lam ∧
      g = -1 - lam / 2 * ‖yLam‖ ^ 2 + ⟪yLam, x0⟫_ℝ ∧
      g = P (normBallPrimalSol x0 projDual lam) - 1 := by
  intro yLam g
  obtain ⟨_, hEq1, hEq2⟩ :=
    inner_supportFunPrimalSol_eq hY0 hY_conv hY_comp hP_sup hP_cont hP_conv x0 hproj hlam
  have hg_eq : g = P (normBallPrimalSol x0 projDual lam) - 1 := hEq1.symm
  refine ⟨?_, hg_eq.trans hEq2, hg_eq⟩
  rw [hg_eq]
  set f : ℝ → ℝ := fun μ ↦ P (normBallPrimalSol x0 projDual μ) - 1
  have hcont_proj : Continuous projDual :=
    (hproj.lipschitzWith_one_of_convex hY_conv).continuous
  have hcont_sol : ContinuousAt (fun μ ↦ normBallPrimalSol x0 projDual μ) lam := by
    have hcont_raw : ContinuousAt
        (fun μ : ℝ ↦ x0 - (μ / 2) • projDual ((2 / μ) • x0)) lam := by
      refine ContinuousAt.sub continuousAt_const ((continuousAt_id.div_const 2).smul ?_)
      refine hcont_proj.continuousAt.comp ?_
      exact (continuousAt_const.div continuousAt_id hlam.ne').smul continuousAt_const
    refine hcont_raw.congr ?_
    filter_upwards [eventually_gt_nhds hlam] with μ hμ
    exact (normBallPrimalSol_of_pos x0 projDual hμ).symm
  have hcont_f : ContinuousAt f lam :=
    (hP_cont.continuousAt.comp hcont_sol).sub continuousAt_const
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ1, hδ1_pos, hδ1⟩ := Metric.continuousAt_iff.1 hcont_f ε hε
  refine ⟨min (lam / 2) δ1, lt_min (half_pos hlam) hδ1_pos, fun {μ} hμ_ne hμ_dist ↦ ?_⟩
  have hμ_abs : |μ - lam| < min (lam / 2) δ1 := by simpa [Real.dist_eq] using hμ_dist
  have hμ_pos : 0 < μ := by
    have hlt_half : -(lam / 2) < μ - lam := (abs_lt.1 (hμ_abs.trans_le (min_le_left _ _))).1
    linarith
  have hf_close : |f μ - f lam| < ε := by
    simpa [Real.dist_eq] using hδ1 (hμ_dist.trans_le (min_le_right _ _))
  have hsup1 := supportFunDualObj_supergrad hY0 hY_conv hY_comp hP_sup hP_cont hP_conv
    x0 hproj hlam.le hμ_pos.le
  have hsup2 := supportFunDualObj_supergrad hY0 hY_conv hY_comp hP_sup hP_cont hP_conv
    x0 hproj hμ_pos.le hlam.le
  have hslope_bounds :
      (μ > lam → f μ ≤ slope (normBallDualObj x0 P) lam μ ∧
        slope (normBallDualObj x0 P) lam μ ≤ f lam) ∧
      (μ < lam → f lam ≤ slope (normBallDualObj x0 P) lam μ ∧
        slope (normBallDualObj x0 P) lam μ ≤ f μ) := by
    rw [slope_def_field]
    constructor
    · intro hgt
      have hpos : 0 < μ - lam := sub_pos.2 hgt
      exact ⟨(le_div_iff₀ hpos).2 (by linarith), (div_le_iff₀ hpos).2 (by linarith)⟩
    · intro hlt
      have hneg : μ - lam < 0 := sub_neg.2 hlt
      exact ⟨(le_div_iff_of_neg hneg).2 (by linarith), (div_le_iff_of_neg hneg).2 (by linarith)⟩
  have habs_slope : |slope (normBallDualObj x0 P) lam μ - f lam| ≤ |f μ - f lam| := by
    rcases ne_iff_lt_or_gt.1 hμ_ne with hlt | hgt
    · obtain ⟨hlo, hhi⟩ := hslope_bounds.2 hlt
      exact abs_le.2 ⟨by linarith [abs_nonneg (f μ - f lam)],
        by linarith [le_abs_self (f μ - f lam)]⟩
    · obtain ⟨hlo, hhi⟩ := hslope_bounds.1 hgt
      exact abs_le.2 ⟨by linarith [neg_le_abs (f μ - f lam)],
        by linarith [abs_nonneg (f μ - f lam)]⟩
  rw [Real.dist_eq]
  exact habs_slope.trans_lt hf_close

/-- **Exact Dual Derivative Formula**: for any vector norm `P`, dual-ball metric projection
`projDual`, and $\lambda > 0$, letting $y_\lambda = \Pi_*(2 x_0 / \lambda)$ and
$x_\lambda = x_0 - (\lambda/2) y_\lambda$:
1. `normBallDualObj x0 P` is differentiable at $\lambda$ with derivative
   $-1 - \frac{\lambda}{2}\|y_\lambda - 2 x_0 / \lambda\|^2 - \langle y_\lambda - 2 x_0 / \lambda,
   x_0\rangle$;
2. this derivative equals $-1 - \frac{\lambda}{2}\|y_\lambda\|^2 + \langle y_\lambda, x_0\rangle$;
3. and this derivative equals $P(x_\lambda) - 1$. -/
theorem hasDerivAt_normBallDualObj {n : ℕ} {P : EuclideanSpace ℝ (Fin n) → ℝ} (hP : IsVectorNorm P)
    (x0 : EuclideanSpace ℝ (Fin n))
    {projDual : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hproj : VariationalAnalysis.IsMetricProj (normUnitBall (dualNorm P)) projDual)
    {lam : ℝ} (hlam : 0 < lam) :
    let yLam := projDual ((2 / lam) • x0)
    let g := -1 - lam / 2 * ‖yLam - (2 / lam) • x0‖ ^ 2 - ⟪yLam - (2 / lam) • x0, x0⟫_ℝ
    HasDerivAt (normBallDualObj x0 P) g lam ∧
      g = -1 - lam / 2 * ‖yLam‖ ^ 2 + ⟪yLam, x0⟫_ℝ ∧
      g = P (normBallPrimalSol x0 projDual lam) - 1 := by
  obtain ⟨hY0, hY_conv, hY_comp, hP_sup⟩ := vectorNorm_dualUnitBall_spec hP
  exact hasDerivAt_supportFunDualObj hY0 hY_conv hY_comp hP_sup hP.continuous hP.convexOn
    x0 hproj hlam

/-- Concrete Euclidean counterexample refuting the `+`-sign variant of the dual derivative formula:
on `EuclideanSpace ℝ (Fin 1)` with $P(x) = \|x\|$, $x_0 = 2 e_0$, and $\lambda = 1$, we have
$y_1 = \Pi_*(2 x_0) = e_0$, the true derivative of `normBallDualObj x0 P` at $1$ is $1/2$, whereas
$-1 - \frac{1}{2}\|y_1 - 2 x_0\|^2 + \langle y_1 - 2 x_0, x_0\rangle = -23/2 \ne 1/2$. -/
theorem not_hasDerivAt_paper_dualExactGrad_sign :
    let P : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ‖x‖
    let x0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 2
    let projDual : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun y ↦ if ‖y‖ ≤ 1 then y else (‖y‖⁻¹) • y
    let y1 := projDual ((2 / (1 : ℝ)) • x0)
    let paperGrad := -1 - (1 : ℝ) / 2 * ‖y1 - (2 / (1 : ℝ)) • x0‖ ^ 2 +
      ⟪y1 - (2 / (1 : ℝ)) • x0, x0⟫_ℝ
    IsVectorNorm P ∧
      VariationalAnalysis.IsMetricProj (normUnitBall (dualNorm P)) projDual ∧
      HasDerivAt (normBallDualObj x0 P) (1 / 2 : ℝ) 1 ∧
      paperGrad = (-23 / 2 : ℝ) ∧
      ¬ HasDerivAt (normBallDualObj x0 P) paperGrad 1 := by
  intro P x0 projDual y1 paperGrad
  have hP : IsVectorNorm P := isVectorNorm_euclidean 1
  have hne_P : (normUnitBall P).Nonempty := ⟨0, hP.zero_mem_normUnitBall⟩
  have hdual_eq : ∀ z : EuclideanSpace ℝ (Fin 1), dualNorm P z = ‖z‖ := fun z ↦ by
    refine le_antisymm ?_ ?_
    · rw [dualNorm_def]
      refine csSup_le (Set.Nonempty.image _ hne_P) ?_
      rintro _ ⟨w, hw, rfl⟩
      calc (fun z_1 ↦ ⟪z_1, z⟫_ℝ) w ≤ ‖w‖ * ‖z‖ := real_inner_le_norm w z
        _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hw (norm_nonneg z)
        _ = ‖z‖ := one_mul _
    · by_cases hz : z = 0
      · simp [hz, (isVectorNorm_dualNorm hP).zero_eq]
      · have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz
        set w : EuclideanSpace ℝ (Fin 1) := (‖z‖⁻¹) • z
        have hw_mem : w ∈ normUnitBall P := by
          simp [mem_normUnitBall_iff, P, w, norm_smul, inv_mul_cancel₀ hzn.ne']
        have hle : ⟪w, z⟫_ℝ ≤ dualNorm P z :=
          le_csSup (hP.bddAbove_dualNorm_image z) ⟨w, hw_mem, rfl⟩
        have hw_val : ⟪w, z⟫_ℝ = ‖z‖ := by
          rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
            inv_mul_cancel₀ hzn.ne', one_mul]
        linarith
  have hball_eq : normUnitBall (dualNorm P) =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    ext z; simp [mem_normUnitBall_iff, hdual_eq, dist_zero_right]
  have hproj : VariationalAnalysis.IsMetricProj (normUnitBall (dualNorm P)) projDual := by
    intro y
    rw [hball_eq, VariationalAnalysis.mem_nearestPts_iff_inner_le_zero_of_convex
      (convex_closedBall 0 1)]
    by_cases hy : ‖y‖ ≤ 1
    · simp [projDual, hy, dist_zero_right]
    · have hyn : 0 < ‖y‖ := lt_trans zero_lt_one (not_le.1 hy)
      have hpy_norm : ‖(‖y‖⁻¹) • y‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hyn.ne']
      refine ⟨by simp [projDual, hy, mem_closedBall, dist_zero_right, hpy_norm], fun z hz ↦ ?_⟩
      simp only [projDual, hy, ↓reduceIte]
      have hz_norm : ‖z‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hz
      have hsub : y - (‖y‖⁻¹) • y = (1 - ‖y‖⁻¹) • y := by rw [sub_smul, one_smul]
      rw [hsub, real_inner_smul_left, inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      have hc_nn : 0 ≤ 1 - ‖y‖⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ (not_le.1 hy).le)
      have hcz : ⟪y, z⟫_ℝ ≤ ‖y‖ := (real_inner_le_norm y z).trans (by
        calc ‖y‖ * ‖z‖ ≤ ‖y‖ * 1 := mul_le_mul_of_nonneg_left hz_norm hyn.le
          _ = ‖y‖ := mul_one _)
      have hdiff : ⟪y, z⟫_ℝ - ‖y‖⁻¹ * ‖y‖ ^ 2 ≤ 0 := by
        have hsq : ‖y‖⁻¹ * ‖y‖ ^ 2 = ‖y‖ := by field_simp [hyn.ne']
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos hc_nn hdiff
  have hx0_norm : ‖x0‖ = 2 := by
    rw [EuclideanSpace.norm_eq]
    simp [x0]
  have h2x0_norm : ‖(2 / (1 : ℝ)) • x0‖ = 4 := by
    rw [div_one, norm_smul, Real.norm_ofNat, hx0_norm]; norm_num
  have hy1_eq : y1 = EuclideanSpace.single 0 1 := by
    have hnot : ¬ ‖(2 / (1 : ℝ)) • x0‖ ≤ 1 := by rw [h2x0_norm]; norm_num
    have hvec : (‖(2 / (1 : ℝ)) • x0‖⁻¹) • ((2 / (1 : ℝ)) • x0) = EuclideanSpace.single 0 1 := by
      rw [h2x0_norm, div_one, smul_smul]
      refine PiLp.ext fun i ↦ ?_
      fin_cases i
      simp [x0]
      norm_num
    change (if ‖(2 / (1 : ℝ)) • x0‖ ≤ 1 then (2 / (1 : ℝ)) • x0
      else (‖(2 / (1 : ℝ)) • x0‖⁻¹) • ((2 / (1 : ℝ)) • x0)) = EuclideanSpace.single 0 1
    rw [ite_eq_right_iff.2 fun h ↦ absurd h hnot, hvec]
  have hdiff_eq : y1 - (2 / (1 : ℝ)) • x0 = EuclideanSpace.single 0 (-3 : ℝ) := by
    rw [hy1_eq, div_one]
    refine PiLp.ext fun i ↦ ?_
    fin_cases i
    simp [x0]
    norm_num
  have hdiff_norm : ‖y1 - (2 / (1 : ℝ)) • x0‖ = 3 := by
    rw [hdiff_eq, EuclideanSpace.norm_eq]; simp
  have hinner_diff : ⟪y1 - (2 / (1 : ℝ)) • x0, x0⟫_ℝ = -6 := by
    rw [hdiff_eq, PiLp.inner_apply]
    simp [x0]
    norm_num
  obtain ⟨hd, _, _⟩ := hasDerivAt_normBallDualObj hP x0 hproj zero_lt_one
  have hg_val : (-1 - (1 : ℝ) / 2 * ‖y1 - (2 / (1 : ℝ)) • x0‖ ^ 2 -
      ⟪y1 - (2 / (1 : ℝ)) • x0, x0⟫_ℝ) = 1 / 2 := by
    rw [hdiff_norm, hinner_diff]; norm_num
  have hd_half : HasDerivAt (normBallDualObj x0 P) (1 / 2 : ℝ) 1 := hg_val ▸ hd
  have hpaper_val : paperGrad = (-23 / 2 : ℝ) := by
    dsimp only [paperGrad]
    rw [hdiff_norm, hinner_diff]; norm_num
  refine ⟨hP, hproj, hd_half, hpaper_val, fun hbad ↦ ?_⟩
  have heq := hd_half.unique hbad
  rw [hpaper_val] at heq
  norm_num at heq

/-- Exact dual projection oracle: given $\lambda \ge 0$ and dual-ball metric projection `projDual`,
returns $(x_\lambda, g_\lambda, v_\lambda)$ consisting of the primal minimizer $x_\lambda$, exact
dual derivative $g_\lambda$, and shifted exact dual value
$v_\lambda = d_{\mathrm{norm}}(\lambda) - \|x_0\|^2$. -/
def dualProjOracle {n : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    (projDual : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    EuclideanSpace ℝ (Fin n) × ℝ × ℝ :=
  if lam = 0 then (x0, 0, 0) else
    let yLam := projDual ((2 / lam) • x0)
    let xLam := x0 - (lam / 2) • yLam
    let vLam := -lam - lam ^ 2 / 4 * ‖yLam - (2 / lam) • x0‖ ^ 2
    let gLam := -1 - lam / 2 * ‖yLam - (2 / lam) • x0‖ ^ 2 - ⟪yLam - (2 / lam) • x0, x0⟫_ℝ
    (xLam, gLam, vLam)

/-- Definitional unfolding of `dualProjOracle`. -/
theorem dualProjOracle_def {n : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    (projDual : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    dualProjOracle x0 projDual lam =
      if lam = 0 then (x0, 0, 0) else
        let yLam := projDual ((2 / lam) • x0)
        let xLam := x0 - (lam / 2) • yLam
        let vLam := -lam - lam ^ 2 / 4 * ‖yLam - (2 / lam) • x0‖ ^ 2
        let gLam := -1 - lam / 2 * ‖yLam - (2 / lam) • x0‖ ^ 2 - ⟪yLam - (2 / lam) • x0, x0⟫_ℝ
        (xLam, gLam, vLam) := rfl

/-- The first output component of `dualProjOracle` equals `normBallPrimalSol`. -/
theorem dualProjOracle_fst_eq {n : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    (projDual : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    (dualProjOracle x0 projDual lam).1 = normBallPrimalSol x0 projDual lam := by
  by_cases h : lam = 0 <;> simp [dualProjOracle_def, normBallPrimalSol_def, h]

private lemma supportFun_dualProjOracle_spec {n : ℕ} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {P : EuclideanSpace ℝ (Fin n) → ℝ} (hY0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ Y)
    (hY_conv : Convex ℝ Y) (hY_comp : IsCompact Y)
    (hP_sup : ∀ x, sSup ((fun y ↦ ⟪x, y⟫_ℝ) '' Y) = P x)
    (hP_cont : Continuous P) (hP_conv : ConvexOn ℝ Set.univ P)
    (x0 : EuclideanSpace ℝ (Fin n))
    {projDual : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hproj : VariationalAnalysis.IsMetricProj Y projDual)
    {lam : ℝ} (hlam : 0 < lam) :
    (dualProjOracle x0 projDual lam).1 = normBallPrimalSol x0 projDual lam ∧
      (dualProjOracle x0 projDual lam).2.1 = P (normBallPrimalSol x0 projDual lam) - 1 ∧
      (dualProjOracle x0 projDual lam).2.2 = normBallDualObj x0 P lam - ‖x0‖ ^ 2 := by
  have hne : lam ≠ 0 := hlam.ne'
  obtain ⟨_, _, hg_eq⟩ :=
    hasDerivAt_supportFunDualObj hY0 hY_conv hY_comp hP_sup hP_cont hP_conv x0 hproj hlam
  have hd_eq := supportFunDualObj_eq_dualProj hY0 hY_conv hY_comp hP_sup x0 hproj hlam
  refine ⟨dualProjOracle_fst_eq x0 projDual lam, ?_, ?_⟩
  · simp only [dualProjOracle_def, hne, ↓reduceIte]
    exact hg_eq
  · simp only [dualProjOracle_def, hne, ↓reduceIte]
    linarith

/-- Exact correctness of `dualProjOracle` for $\lambda > 0$: its three outputs equal
`normBallPrimalSol x0 projDual lam`, `P (normBallPrimalSol x0 projDual lam) - 1`, and
`normBallDualObj x0 P lam - ‖x0‖ ^ 2`. -/
theorem dualProjOracle_spec {n : ℕ} {P : EuclideanSpace ℝ (Fin n) → ℝ} (hP : IsVectorNorm P)
    (x0 : EuclideanSpace ℝ (Fin n))
    {projDual : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hproj : VariationalAnalysis.IsMetricProj (normUnitBall (dualNorm P)) projDual)
    {lam : ℝ} (hlam : 0 < lam) :
    (dualProjOracle x0 projDual lam).1 = normBallPrimalSol x0 projDual lam ∧
      (dualProjOracle x0 projDual lam).2.1 = P (normBallPrimalSol x0 projDual lam) - 1 ∧
      (dualProjOracle x0 projDual lam).2.2 = normBallDualObj x0 P lam - ‖x0‖ ^ 2 := by
  obtain ⟨hY0, hY_conv, hY_comp, hP_sup⟩ := vectorNorm_dualUnitBall_spec hP
  exact supportFun_dualProjOracle_spec hY0 hY_conv hY_comp hP_sup hP.continuous hP.convexOn
    x0 hproj hlam

end DualOracleAndGrad

/-! ### 2. Norm-Ball Dual Projection Conversion & Polar-Set Extension -/

section DualProjConversion

/-- Explicit dual-gap tolerance $\delta(\varepsilon, P, x_0) > 0$ ensuring that any
$\bar{\lambda} \ge 0$ with $d(\lambda^*) - d(\bar{\lambda}) \le \delta$ yields an
$\varepsilon$-approximate projection onto `normUnitBall P`. -/
def normBallDualTol {n : ℕ} (P : EuclideanSpace ℝ (Fin n) → ℝ)
    (x0 : EuclideanSpace ℝ (Fin n)) (ε : ℝ) : ℝ :=
  min ((ε / max 1 (normBasisLip P)) ^ 2)
    (min ((ε / (4 * (‖x0‖ + 1))) ^ 2) (ε / 2))

/-- Definitional unfolding of `normBallDualTol`. -/
theorem normBallDualTol_def {n : ℕ} (P : EuclideanSpace ℝ (Fin n) → ℝ)
    (x0 : EuclideanSpace ℝ (Fin n)) (ε : ℝ) :
    normBallDualTol P x0 ε =
      min ((ε / max 1 (normBasisLip P)) ^ 2)
        (min ((ε / (4 * (‖x0‖ + 1))) ^ 2) (ε / 2)) := rfl

/-- `normBallDualTol P x0 ε` is strictly positive whenever `0 < ε`. -/
theorem normBallDualTol_pos {n : ℕ} (P : EuclideanSpace ℝ (Fin n) → ℝ)
    (x0 : EuclideanSpace ℝ (Fin n)) {ε : ℝ} (hε : 0 < ε) :
    0 < normBallDualTol P x0 ε := by
  have h1 : 0 < max 1 (normBasisLip P) := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have h2 : 0 < 4 * (‖x0‖ + 1) := by positivity
  exact lt_min (sq_pos_of_pos (div_pos hε h1))
    (lt_min (sq_pos_of_pos (div_pos hε h2)) (half_pos hε))

/-- Explicit $O(\log(1 / \varepsilon))$ bisection iteration count for dual-to-primal norm-ball
projection conversion. -/
def normBallBisectSteps {n : ℕ} (P : EuclideanSpace ℝ (Fin n) → ℝ)
    (x0 : EuclideanSpace ℝ (Fin n)) (ε : ℝ) : ℕ :=
  Nat.ceil (Real.log ((normBasisLip P * ‖x0‖ + 1) * max 1 (‖x0‖ ^ 2) /
    normBallDualTol P x0 ε) / Real.log 2) + 1

/-- Definitional unfolding of `normBallBisectSteps`. -/
theorem normBallBisectSteps_def {n : ℕ} (P : EuclideanSpace ℝ (Fin n) → ℝ)
    (x0 : EuclideanSpace ℝ (Fin n)) (ε : ℝ) :
    normBallBisectSteps P x0 ε =
      Nat.ceil (Real.log ((normBasisLip P * ‖x0‖ + 1) * max 1 (‖x0‖ ^ 2) /
        normBallDualTol P x0 ε) / Real.log 2) + 1 := rfl

/-- Explicit `T`-step dual-to-primal norm-ball projection algorithm: runs one-dimensional concave
bisection on `[0, max 1 (‖x0‖ ^ 2)]` using `dualProjOracle` for `T` steps to obtain
$\bar{\lambda}$ and returns $\bar{x} = x_{\bar{\lambda}}$ (`≤ max 1 T` calls to `projDual`). -/
def dualNormBallProject {n : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    (projDual : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (T : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  let R := max 1 (‖x0‖ ^ 2)
  let Og : ℝ → ℝ := fun lam ↦ (dualProjOracle x0 projDual lam).2.1
  let Ov : ℝ → ℝ := fun lam ↦ (dualProjOracle x0 projDual lam).2.2
  normBallPrimalSol x0 projDual (bisect1DOutput Og Ov R T)

/-- Definitional unfolding of `dualNormBallProject`. -/
theorem dualNormBallProject_def {n : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    (projDual : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (T : ℕ) :
    dualNormBallProject x0 projDual T =
      let R := max 1 (‖x0‖ ^ 2)
      let Og : ℝ → ℝ := fun lam ↦ (dualProjOracle x0 projDual lam).2.1
      let Ov : ℝ → ℝ := fun lam ↦ (dualProjOracle x0 projDual lam).2.2
      normBallPrimalSol x0 projDual (bisect1DOutput Og Ov R T) := rfl

private lemma bisect1DMid_pos_of_pos_bound {Og : ℝ → ℝ} {R : ℝ} (hR : 0 < R) (t : ℕ) :
    0 < bisect1DMid Og R t := by
  have hsub : ∀ k, (bisect1DState Og R k).1 < (bisect1DState Og R k).2 := fun k ↦ by
    have hlen := bisect1DState_sub_eq Og R k
    have hpos : 0 < R / (2 : ℝ) ^ k := div_pos hR (by positivity)
    linarith
  have hbounds := bisect1DState_bounds Og hR.le t
  rw [bisect1DMid_def]
  linarith [hbounds.1, hsub t]

/-- Exact finite set of dual projection oracle query points evaluated by
`dualNormBallProject x0 projDual T`. -/
def dualNormBallProject_querySet {n : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    (projDual : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (T : ℕ) :
    Finset (EuclideanSpace ℝ (Fin n)) :=
  let R := max 1 (‖x0‖ ^ 2)
  let Og : ℝ → ℝ := fun lam ↦ (dualProjOracle x0 projDual lam).2.1
  (Finset.range (max 1 T)).image (fun k ↦ (2 / bisect1DMid Og R k) • x0)

/-- Definitional unfolding of `dualNormBallProject_querySet`. -/
theorem dualNormBallProject_querySet_def {n : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    (projDual : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (T : ℕ) :
    dualNormBallProject_querySet x0 projDual T =
      let R := max 1 (‖x0‖ ^ 2)
      let Og : ℝ → ℝ := fun lam ↦ (dualProjOracle x0 projDual lam).2.1
      (Finset.range (max 1 T)).image (fun k ↦ (2 / bisect1DMid Og R k) • x0) := rfl

/-- Upper bound on the number of distinct dual projection oracle queries issued by
`dualNormBallProject x0 projDual T`: at most `max 1 T` (hence at most `T` whenever `1 ≤ T`). -/
theorem card_dualNormBallProject_querySet_le {n : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    (projDual : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (T : ℕ) :
    (dualNormBallProject_querySet x0 projDual T).card ≤ max 1 T ∧
      (1 ≤ T → (dualNormBallProject_querySet x0 projDual T).card ≤ T) := by
  have hle : (dualNormBallProject_querySet x0 projDual T).card ≤ max 1 T := by
    rw [dualNormBallProject_querySet_def]
    exact Finset.card_image_le.trans (by simp)
  exact ⟨hle, fun hT ↦ hle.trans (max_eq_right hT).le⟩

/-- **Semantic Oracle-Query Locality of `dualNormBallProject`**: `dualNormBallProject x0 projDual T`
depends on the dual projection oracle `projDual` exclusively through its values on
`dualNormBallProject_querySet x0 projDual T` (at most `max 1 T` queries, and `≤ T` for `1 ≤ T`). -/
theorem dualNormBallProject_eq_of_eqOn_querySet {n : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    {projDual1 projDual2 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {T : ℕ}
    (heq : ∀ y ∈ dualNormBallProject_querySet x0 projDual1 T, projDual1 y = projDual2 y) :
    dualNormBallProject x0 projDual1 T = dualNormBallProject x0 projDual2 T := by
  set R : ℝ := max 1 (‖x0‖ ^ 2)
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  set Og1 : ℝ → ℝ := fun lam ↦ (dualProjOracle x0 projDual1 lam).2.1
  set Ov1 : ℝ → ℝ := fun lam ↦ (dualProjOracle x0 projDual1 lam).2.2
  set Og2 : ℝ → ℝ := fun lam ↦ (dualProjOracle x0 projDual2 lam).2.1
  set Ov2 : ℝ → ℝ := fun lam ↦ (dualProjOracle x0 projDual2 lam).2.2
  have horacle_eq : ∀ {lam : ℝ}, lam ≠ 0 →
      projDual1 ((2 / lam) • x0) = projDual2 ((2 / lam) • x0) →
      dualProjOracle x0 projDual1 lam = dualProjOracle x0 projDual2 lam := by
    intro lam hne hp
    simp only [dualProjOracle_def, hne, ↓reduceIte, hp]
  have hmem_query : ∀ {k : ℕ}, k < max 1 T →
      (2 / bisect1DMid Og1 R k) • x0 ∈ dualNormBallProject_querySet x0 projDual1 T := by
    intro k hk
    rw [dualNormBallProject_querySet_def]
    exact Finset.mem_image.2 ⟨k, Finset.mem_range.2 hk, rfl⟩
  have hstate_eq : ∀ t ≤ max 1 T, bisect1DState Og1 R t = bisect1DState Og2 R t := by
    intro t ht
    induction t with
    | zero => rfl
    | succ k ih =>
      have hk : k < max 1 T := Nat.lt_of_succ_le ht
      have ihk : bisect1DState Og1 R k = bisect1DState Og2 R k := ih hk.le
      have hmid_pos : 0 < bisect1DMid Og1 R k := bisect1DMid_pos_of_pos_bound hR k
      have horc := horacle_eq hmid_pos.ne' (heq _ (hmem_query hk))
      have hog_eq : Og1 (bisect1DMid Og1 R k) = Og2 (bisect1DMid Og1 R k) :=
        congrArg (fun p ↦ p.2.1) horc
      rw [bisect1DState_succ, bisect1DState_succ, ihk]
      change (let ab := bisect1DState Og2 R k; let mid := (ab.1 + ab.2) / 2;
          if 0 < Og1 mid then (mid, ab.2) else (ab.1, mid)) =
        (let ab := bisect1DState Og2 R k; let mid := (ab.1 + ab.2) / 2;
          if 0 < Og2 mid then (mid, ab.2) else (ab.1, mid))
      dsimp only
      have hmid_eq2 : ((bisect1DState Og2 R k).1 + (bisect1DState Og2 R k).2) / 2 =
          bisect1DMid Og1 R k := by rw [← ihk]; rfl
      rw [hmid_eq2, hog_eq]
  have hmid_all : ∀ {k : ℕ}, k < max 1 T →
      bisect1DMid Og1 R k = bisect1DMid Og2 R k ∧
        Ov1 (bisect1DMid Og1 R k) = Ov2 (bisect1DMid Og2 R k) := by
    intro k hk
    have hmid_eq : bisect1DMid Og1 R k = bisect1DMid Og2 R k := by
      rw [bisect1DMid_def, bisect1DMid_def, hstate_eq k hk.le]
    have hmid_pos : 0 < bisect1DMid Og1 R k := bisect1DMid_pos_of_pos_bound hR k
    have horc := horacle_eq hmid_pos.ne' (heq _ (hmem_query hk))
    refine ⟨hmid_eq, ?_⟩
    rw [← hmid_eq]
    exact congrArg (fun p ↦ p.2.2) horc
  have hbest : ∀ s ≤ T, bisect1DBestIdx Og1 Ov1 R s < max 1 T ∧
      bisect1DBestIdx Og1 Ov1 R s = bisect1DBestIdx Og2 Ov2 R s := by
    intro s hs
    induction s with
    | zero => exact ⟨lt_of_lt_of_le zero_lt_one (le_max_left 1 T), rfl⟩
    | succ k ih =>
      cases k with
      | zero => exact ⟨lt_of_lt_of_le zero_lt_one (le_max_left 1 T), rfl⟩
      | succ m =>
        have hm1_lt_T : m + 1 < T := Nat.lt_of_succ_le hs
        have hm1_lt : m + 1 < max 1 T := lt_of_lt_of_le hm1_lt_T (le_max_right 1 T)
        obtain ⟨hbest_lt, hbest_eq⟩ := ih hm1_lt_T.le
        have hbest_lt2 : bisect1DBestIdx Og2 Ov2 R (m + 1) < max 1 T := hbest_eq ▸ hbest_lt
        have hov_best := (hmid_all hbest_lt).2
        have hov_m1 := (hmid_all hm1_lt).2
        change (let best := bisect1DBestIdx Og1 Ov1 R (m + 1);
            if Ov1 (bisect1DMid Og1 R best) < Ov1 (bisect1DMid Og1 R (m + 1)) then m + 1
            else best) < max 1 T ∧
          (let best := bisect1DBestIdx Og1 Ov1 R (m + 1);
            if Ov1 (bisect1DMid Og1 R best) < Ov1 (bisect1DMid Og1 R (m + 1)) then m + 1
            else best) =
          (let best := bisect1DBestIdx Og2 Ov2 R (m + 1);
            if Ov2 (bisect1DMid Og2 R best) < Ov2 (bisect1DMid Og2 R (m + 1)) then m + 1
            else best)
        dsimp only
        rw [hov_best, hov_m1, hbest_eq]
        split_ifs
        · exact ⟨hm1_lt, rfl⟩
        · exact ⟨hbest_lt2, rfl⟩
  obtain ⟨hbestT_lt, hbestT_eq⟩ := hbest T le_rfl
  have hout_eq : bisect1DOutput Og1 Ov1 R T = bisect1DOutput Og2 Ov2 R T := by
    rw [bisect1DOutput_def, bisect1DOutput_def, ← hbestT_eq]
    exact (hmid_all hbestT_lt).1
  have hout_pos : 0 < bisect1DOutput Og1 Ov1 R T := by
    rw [bisect1DOutput_def]
    exact bisect1DMid_pos_of_pos_bound hR _
  have hproj_out : projDual1 ((2 / bisect1DOutput Og1 Ov1 R T) • x0) =
      projDual2 ((2 / bisect1DOutput Og1 Ov1 R T) • x0) := by
    rw [bisect1DOutput_def]
    exact heq _ (hmem_query hbestT_lt)
  rw [dualNormBallProject_def, dualNormBallProject_def]
  dsimp only
  change normBallPrimalSol x0 projDual1 (bisect1DOutput Og1 Ov1 R T) =
    normBallPrimalSol x0 projDual2 (bisect1DOutput Og2 Ov2 R T)
  rw [← hout_eq, normBallPrimalSol_of_pos x0 projDual1 hout_pos,
    normBallPrimalSol_of_pos x0 projDual2 hout_pos, hproj_out]

private lemma norm_normBallPrimalSol_le_of_zero_mem {n : ℕ} {Y : Set (EuclideanSpace ℝ (Fin n))}
    (hY0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ Y) (x0 : EuclideanSpace ℝ (Fin n))
    {projDual : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hproj : VariationalAnalysis.IsMetricProj Y projDual)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ‖normBallPrimalSol x0 projDual lam‖ ≤ ‖x0‖ := by
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · rw [normBallPrimalSol_zero]
  · set y := projDual ((2 / lam) • x0)
    have hdist : ‖y - (2 / lam) • x0‖ ≤ ‖(0 : EuclideanSpace ℝ (Fin n)) - (2 / lam) • x0‖ := by
      simpa only [dist_eq_norm, norm_sub_rev] using hproj.dist_le ((2 / lam) • x0) hY0
    have hmul : ‖(lam / 2) • y - x0‖ ^ 2 ≤ ‖x0‖ ^ 2 := by
      rw [quad_norm_factor x0 y hlam_pos.ne']
      have hsq : ‖y - (2 / lam) • x0‖ ^ 2 ≤ ‖-(2 / lam) • x0‖ ^ 2 := by
        simpa [zero_sub] using pow_le_pow_left₀ (norm_nonneg _) hdist 2
      have hle := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ lam ^ 2 / 4)
      have hrhs : lam ^ 2 / 4 * ‖-(2 / lam) • x0‖ ^ 2 = ‖x0‖ ^ 2 := by
        rw [neg_smul, norm_neg, norm_smul, mul_pow, Real.norm_of_nonneg (by positivity)]
        have hne : lam ≠ 0 := hlam_pos.ne'
        field_simp
        ring
      exact hle.trans_eq hrhs
    have hsol : normBallPrimalSol x0 projDual lam = -((lam / 2) • y - x0) := by
      rw [normBallPrimalSol_of_pos x0 projDual hlam_pos]; abel
    rw [hsol, norm_neg]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hmul

private lemma bisect1DState_eq_of_eq_on_pos {Og1 Og2 : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (heq : ∀ lam, 0 < lam → Og1 lam = Og2 lam) (t : ℕ) :
    bisect1DState Og1 R t = bisect1DState Og2 R t := by
  induction t with
  | zero => rfl
  | succ k ih =>
    have hmid_pos : 0 < bisect1DMid Og1 R k := bisect1DMid_pos_of_pos_bound hR k
    rw [bisect1DState_succ, bisect1DState_succ, ih]
    change (let ab := bisect1DState Og2 R k; let mid := (ab.1 + ab.2) / 2;
        if 0 < Og1 mid then (mid, ab.2) else (ab.1, mid)) =
      (let ab := bisect1DState Og2 R k; let mid := (ab.1 + ab.2) / 2;
        if 0 < Og2 mid then (mid, ab.2) else (ab.1, mid))
    dsimp only
    have hmid_eq2 : ((bisect1DState Og2 R k).1 + (bisect1DState Og2 R k).2) / 2 =
        bisect1DMid Og1 R k := by rw [← ih]; rfl
    rw [hmid_eq2, heq _ hmid_pos]

private lemma bisect1DBestIdx_eq_of_eq_on_pos_shift {Og1 Og2 Ov1 Ov2 : ℝ → ℝ} {R C : ℝ}
    (hR : 0 < R) (heq_g : ∀ lam, 0 < lam → Og1 lam = Og2 lam)
    (heq_v : ∀ lam, 0 < lam → Ov1 lam = Ov2 lam + C) (T : ℕ) :
    bisect1DBestIdx Og1 Ov1 R T = bisect1DBestIdx Og2 Ov2 R T := by
  have hmid_eq : ∀ k, bisect1DMid Og1 R k = bisect1DMid Og2 R k := fun k ↦ by
    rw [bisect1DMid_def, bisect1DMid_def, bisect1DState_eq_of_eq_on_pos hR heq_g k]
  induction T with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ m =>
      change (let best := bisect1DBestIdx Og1 Ov1 R (m + 1);
          if Ov1 (bisect1DMid Og1 R best) < Ov1 (bisect1DMid Og1 R (m + 1)) then m + 1
          else best) =
        (let best := bisect1DBestIdx Og2 Ov2 R (m + 1);
          if Ov2 (bisect1DMid Og2 R best) < Ov2 (bisect1DMid Og2 R (m + 1)) then m + 1
          else best)
      dsimp only
      rw [ih, ← hmid_eq (bisect1DBestIdx Og2 Ov2 R (m + 1)), ← hmid_eq (m + 1),
        heq_v _ (bisect1DMid_pos_of_pos_bound hR _),
        heq_v _ (bisect1DMid_pos_of_pos_bound hR (m + 1))]
      simp only [add_lt_add_iff_right]

private lemma bisect1DOutput_eq_of_eq_on_pos_shift {Og1 Og2 Ov1 Ov2 : ℝ → ℝ} {R C : ℝ}
    (hR : 0 < R) (heq_g : ∀ lam, 0 < lam → Og1 lam = Og2 lam)
    (heq_v : ∀ lam, 0 < lam → Ov1 lam = Ov2 lam + C) (T : ℕ) :
    bisect1DOutput Og1 Ov1 R T = bisect1DOutput Og2 Ov2 R T := by
  rw [bisect1DOutput_def, bisect1DOutput_def,
    bisect1DBestIdx_eq_of_eq_on_pos_shift hR heq_g heq_v T,
    bisect1DMid_def, bisect1DMid_def, bisect1DState_eq_of_eq_on_pos hR heq_g]

private lemma supportFunProject_isApproxProjection {n : ℕ} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {P : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hY0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ Y) (hY_conv : Convex ℝ Y) (hY_comp : IsCompact Y)
    (hP_sup : ∀ x, sSup ((fun y ↦ ⟪x, y⟫_ℝ) '' Y) = P x)
    (hP_cont : Continuous P) (hP_conv : ConvexOn ℝ Set.univ P)
    (hP_nn : ∀ x, 0 ≤ P x) (hP_zero : P 0 = 0)
    (hL_nn : 0 ≤ L) (hP_lip : ∀ x y, |P x - P y| ≤ L * ‖x - y‖)
    (x0 : EuclideanSpace ℝ (Fin n))
    {projDual : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hproj : VariationalAnalysis.IsMetricProj Y projDual)
    {ε : ℝ} (hε : 0 < ε) {T : ℕ}
    (hT : Nat.ceil (Real.log ((L * ‖x0‖ + 1) * max 1 (‖x0‖ ^ 2) /
      min ((ε / max 1 L) ^ 2) (min ((ε / (4 * (‖x0‖ + 1))) ^ 2) (ε / 2))) / Real.log 2) + 1 ≤ T) :
    let xBar := dualNormBallProject x0 projDual T
    (∀ x, P x ≤ 1 → ‖xBar - x0‖ ^ 2 ≤ ‖x - x0‖ ^ 2 + ε) ∧ P xBar ≤ 1 + ε ∧
      IsApproxProjection x0 (fun _ : Fin 1 ↦ fun x ↦ P x - 1) ε ε xBar := by
  intro xBar
  set h : Fin 1 → EuclideanSpace ℝ (Fin n) → ℝ := fun _ x ↦ P x - 1
  have hh_cont : ∀ i : Fin 1, Continuous (h i) := fun _ ↦ hP_cont.sub continuous_const
  have hh_conv : ∀ i : Fin 1, ConvexOn ℝ Set.univ (h i) :=
    fun _ ↦ hP_conv.sub (concaveOn_const 1 convex_univ)
  have hK_eq : constraintSet h = {x | P x ≤ 1} := by
    rw [constraintSet_def]; ext x; simp [h]
  have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ {x | P x ≤ 1} := by
    simp [hP_zero]
  have hK_ne : (constraintSet h).Nonempty := by rw [hK_eq]; exact ⟨0, h0_mem⟩
  have hK_closed : IsClosed (constraintSet h) := isClosed_constraintSet hh_cont
  have hK_conv : Convex ℝ (constraintSet h) := convex_constraintSet hh_conv
  obtain ⟨xStar, ⟨hxStar_mem, hxStar_min⟩, _⟩ :=
    existsUnique_primalProjection x0 hK_ne hK_closed hK_conv
  have hSlater : ∃ xHat, ∀ i : Fin 1, h i xHat < 0 := ⟨0, fun _ ↦ by simp [h, hP_zero]⟩
  obtain ⟨lamVec, hlamVec_nn, hlamVec_max, hstrong, hbound, _, _⟩ :=
    strong_duality_of_slater x0 hh_cont hh_conv hSlater hxStar_mem hxStar_min
  set lamStar : ℝ := lamVec 0
  set R : ℝ := max 1 (‖x0‖ ^ 2)
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hlamStar_le : lamStar ≤ R := by
    have h0 := hbound 0 (fun _ ↦ by simp [h, hP_zero]) 0
    simp only [h, hP_zero, zero_sub, neg_neg, div_one, norm_neg] at h0
    exact h0.trans (le_max_right 1 _)
  have hlamStar_mem : lamStar ∈ Set.Icc 0 R := ⟨hlamVec_nn 0, hlamStar_le⟩
  set gTrue : ℝ → ℝ := fun lam ↦ P (normBallPrimalSol x0 projDual lam) - 1
  have hconc : ∀ lam1 ∈ Set.Icc 0 R, ∀ lam2 ∈ Set.Icc 0 R,
      normBallDualObj x0 P lam2 ≤ normBallDualObj x0 P lam1 + gTrue lam1 * (lam2 - lam1) :=
    fun lam1 h1 lam2 h2 ↦
      supportFunDualObj_supergrad hY0 hY_conv hY_comp hP_sup hP_cont hP_conv x0 hproj h1.1 h2.1
  set M : ℝ := L * ‖x0‖ + 1
  have hM : ∀ lam ∈ Set.Icc 0 R, |gTrue lam| ≤ M := fun lam hlam ↦ by
    set xLam := normBallPrimalSol x0 projDual lam
    have hPx : P xLam ≤ L * ‖xLam‖ := by
      have hlip0 := hP_lip xLam 0
      rw [hP_zero, sub_zero, sub_zero, abs_of_nonneg (hP_nn xLam)] at hlip0
      exact hlip0
    have hnorm_le : ‖xLam‖ ≤ ‖x0‖ := norm_normBallPrimalSol_le_of_zero_mem hY0 x0 hproj hlam.1
    have h1 : 0 ≤ P xLam := hP_nn xLam
    have h2 : P xLam ≤ L * ‖x0‖ := hPx.trans (mul_le_mul_of_nonneg_left hnorm_le hL_nn)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have heq_vec : lamVec = WithLp.toLp 2 (fun _ : Fin 1 ↦ lamStar) :=
    PiLp.ext fun i ↦ by fin_cases i; rfl
  have hmax : IsMaxOn (normBallDualObj x0 P) (Set.Icc 0 R) lamStar := by
    intro lam hlam
    change normBallDualObj x0 P lam ≤ normBallDualObj x0 P lamStar
    rw [normBallDualObj_eq_dualObj, normBallDualObj_eq_dualObj, ← heq_vec]
    exact hlamVec_max (fun _ ↦ hlam.1)
  set δ := min ((ε / max 1 L) ^ 2) (min ((ε / (4 * (‖x0‖ + 1))) ^ 2) (ε / 2))
  have hLip_pos : 0 < max 1 L := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hδ : 0 < δ := lt_min (sq_pos_of_pos (div_pos hε hLip_pos))
    (lt_min (sq_pos_of_pos (div_pos hε (by positivity))) (half_pos hε))
  obtain ⟨hlamBar_mem, hgap⟩ := bisect1D_exact_convergence_of_steps hR hδ hconc hM hlamStar_mem
    hmax hT
  set Og : ℝ → ℝ := fun lam ↦ (dualProjOracle x0 projDual lam).2.1
  set Ov : ℝ → ℝ := fun lam ↦ (dualProjOracle x0 projDual lam).2.2
  have hlamBar_eq : bisect1DOutput Og Ov R T =
      bisect1DOutput gTrue (normBallDualObj x0 P) R T := by
    refine bisect1DOutput_eq_of_eq_on_pos_shift (C := -(‖x0‖ ^ 2)) hR ?_ ?_ T
    · intro lam hlam
      exact (supportFun_dualProjOracle_spec hY0 hY_conv hY_comp hP_sup hP_cont hP_conv
        x0 hproj hlam).2.1
    · intro lam hlam
      have hv := (supportFun_dualProjOracle_spec hY0 hY_conv hY_comp hP_sup hP_cont hP_conv
        x0 hproj hlam).2.2
      linarith
  set lamBar : ℝ := bisect1DOutput gTrue (normBallDualObj x0 P) R T
  have hxBar_eq : xBar = normBallPrimalSol x0 projDual lamBar := by
    dsimp only [xBar, dualNormBallProject]
    rw [hlamBar_eq]
  have hxStar_dist_le : ‖xStar - x0‖ ≤ ‖x0‖ := by
    have hmin0 : ‖xStar - x0‖ ^ 2 ≤ ‖0 - x0‖ ^ 2 :=
      hxStar_min (by rw [hK_eq]; exact h0_mem)
    simpa using (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hmin0
  have hd_lamStar : normBallDualObj x0 P lamStar = ‖xStar - x0‖ ^ 2 := by
    rw [normBallDualObj_eq_dualObj, ← heq_vec, hstrong, norm_sub_rev xStar x0]
  have hlag_sc : StrongConvexOn Set.univ 2 (fun x ↦ ‖x0 - x‖ ^ 2 + lamBar * (P x - 1)) := by
    have h1 := strongConvexOn_norm_sub_sq x0
    have haff : ConvexOn ℝ Set.univ (fun x ↦ lamBar * (P x - 1)) :=
      (hP_conv.sub (concaveOn_const 1 convex_univ)).smul hlamBar_mem.1
    have hadd := h1.add (strongConvexOn_zero.2 haff)
    refine ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
    simpa [norm_sub_rev x0 x, norm_sub_rev x0 y, norm_sub_rev x0 (a • x + b • y)] using
      hadd.2 hx hy ha hb hab
  have hxBar_min_spec :=
    supportFunPrimalSol_isMinOn hY0 hY_conv hY_comp hP_sup hP_cont hP_conv x0 hproj hlamBar_mem.1
  have hgrow : ‖xStar - xBar‖ ^ 2 ≤
      (‖x0 - xStar‖ ^ 2 + lamBar * (P xStar - 1)) - normBallDualObj x0 P lamBar := by
    have h := strongConvexOn_quad_growth_of_isMinOn hlag_sc hxBar_min_spec.1 xStar
    rw [← hxBar_eq] at h
    rw [hxBar_min_spec.2.2, ← hxBar_eq]
    linarith
  have hxStar_ball : P xStar ≤ 1 := by
    have hx := hxStar_mem
    rwa [hK_eq] at hx
  have hlamBar_nonpos : lamBar * (P xStar - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hlamBar_mem.1 (sub_nonpos.2 hxStar_ball)
  have hdist_sq : ‖xBar - xStar‖ ^ 2 ≤ δ := by
    rw [norm_sub_rev xBar xStar]
    have h0 : ‖x0 - xStar‖ ^ 2 = ‖xStar - x0‖ ^ 2 := by rw [norm_sub_rev]
    linarith
  have hdist_sqrt : ‖xBar - xStar‖ ≤ Real.sqrt δ := by
    rw [← Real.sqrt_sq (norm_nonneg (xBar - xStar))]
    exact Real.sqrt_le_sqrt hdist_sq
  have hδ_le_1 : δ ≤ (ε / max 1 L) ^ 2 := min_le_left _ _
  have hδ_le_2 : δ ≤ (ε / (4 * (‖x0‖ + 1))) ^ 2 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le_3 : δ ≤ ε / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hP_viol : P xBar ≤ 1 + ε := by
    have h1 : P xBar - P xStar ≤ L * ‖xBar - xStar‖ :=
      (le_abs_self _).trans (hP_lip xBar xStar)
    have h2 : L * ‖xBar - xStar‖ ≤ max 1 L * Real.sqrt δ :=
      mul_le_mul (le_max_right 1 _) hdist_sqrt (norm_nonneg _) hLip_pos.le
    have h3 : Real.sqrt δ ≤ ε / max 1 L := by
      calc Real.sqrt δ ≤ Real.sqrt ((ε / max 1 L) ^ 2) := Real.sqrt_le_sqrt hδ_le_1
        _ = ε / max 1 L := Real.sqrt_sq (div_pos hε hLip_pos).le
    have h4 : max 1 L * Real.sqrt δ ≤ ε :=
      (mul_le_mul_of_nonneg_left h3 hLip_pos.le).trans_eq (mul_div_cancel₀ ε hLip_pos.ne')
    linarith
  have hObj_gap : ∀ x, P x ≤ 1 → ‖xBar - x0‖ ^ 2 ≤ ‖x - x0‖ ^ 2 + ε := by
    intro x hx
    have hx_min : ‖xStar - x0‖ ^ 2 ≤ ‖x - x0‖ ^ 2 := hxStar_min (by rw [hK_eq]; exact hx)
    have htri : ‖xBar - x0‖ ≤ ‖xStar - x0‖ + ‖xBar - xStar‖ := by
      have heq : xBar - x0 = (xStar - x0) + (xBar - xStar) := by abel
      rw [heq]; exact norm_add_le _ _
    have hsq_tri : ‖xBar - x0‖ ^ 2 ≤
        ‖xStar - x0‖ ^ 2 + 2 * ‖xStar - x0‖ * ‖xBar - xStar‖ + ‖xBar - xStar‖ ^ 2 := by
      have hpow := pow_le_pow_left₀ (norm_nonneg (xBar - x0)) htri 2
      linarith
    have hsqrt2 : Real.sqrt δ ≤ ε / (4 * (‖x0‖ + 1)) := by
      calc Real.sqrt δ ≤ Real.sqrt ((ε / (4 * (‖x0‖ + 1))) ^ 2) := Real.sqrt_le_sqrt hδ_le_2
        _ = ε / (4 * (‖x0‖ + 1)) := Real.sqrt_sq (by positivity)
    have hcross : 2 * ‖xStar - x0‖ * ‖xBar - xStar‖ ≤ ε / 2 := by
      have h1 : 2 * ‖xStar - x0‖ * ‖xBar - xStar‖ ≤ 2 * ‖x0‖ * Real.sqrt δ :=
        mul_le_mul (mul_le_mul_of_nonneg_left hxStar_dist_le zero_le_two) hdist_sqrt
          (norm_nonneg _) (by positivity)
      have h2 : 2 * ‖x0‖ * Real.sqrt δ ≤ 2 * (‖x0‖ + 1) * (ε / (4 * (‖x0‖ + 1))) :=
        mul_le_mul (by linarith) hsqrt2 (Real.sqrt_nonneg δ) (by positivity)
      have h3 : 2 * (‖x0‖ + 1) * (ε / (4 * (‖x0‖ + 1))) = ε / 2 := by
        have hne : ‖x0‖ + 1 ≠ 0 := by positivity
        field_simp
        ring
      linarith
    linarith
  refine ⟨hObj_gap, hP_viol, ?_⟩
  rw [isApproxProjection_iff, hK_eq]
  exact ⟨fun x hx ↦ hObj_gap x hx, fun _ ↦ sub_le_iff_le_add'.2 hP_viol⟩

/-- **Dual-to-Primal Norm-Ball Projection Conversion**: given a vector norm `P`, a metric projection
oracle `projDual` onto `normUnitBall (dualNorm P)`, a query point `x0`, and accuracy `0 < ε`,
running `dualNormBallProject x0 projDual T` for `T ≥ normBallBisectSteps P x0 ε` steps computes an
$\varepsilon$-approximate projection onto `normUnitBall P`:
`(∀ x ∈ normUnitBall P, ‖xBar - x0‖ ^ 2 ≤ ‖x - x0‖ ^ 2 + ε) ∧ P xBar ≤ 1 + ε`
(equivalently `IsApproxProjection x0 (fun _ ↦ fun x ↦ P x - 1) ε ε xBar`). -/
theorem dualNormBallProject_isApproxProjection {n : ℕ} {P : EuclideanSpace ℝ (Fin n) → ℝ}
    (hP : IsVectorNorm P) (x0 : EuclideanSpace ℝ (Fin n))
    {projDual : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hproj : VariationalAnalysis.IsMetricProj (normUnitBall (dualNorm P)) projDual)
    {ε : ℝ} (hε : 0 < ε) {T : ℕ} (hT : normBallBisectSteps P x0 ε ≤ T) :
    let xBar := dualNormBallProject x0 projDual T
    (∀ x ∈ normUnitBall P, ‖xBar - x0‖ ^ 2 ≤ ‖x - x0‖ ^ 2 + ε) ∧ P xBar ≤ 1 + ε ∧
      IsApproxProjection x0 (fun _ : Fin 1 ↦ fun x ↦ P x - 1) ε ε xBar := by
  obtain ⟨hY0, hY_conv, hY_comp, hP_sup⟩ := vectorNorm_dualUnitBall_spec hP
  exact supportFunProject_isApproxProjection hY0 hY_conv hY_comp hP_sup hP.continuous hP.convexOn
    hP.1 hP.zero_eq (normBasisLip_nonneg P) (abs_sub_le_normBasisLip hP) x0 hproj hε hT

/-- Explicit dual-gap tolerance $\delta(\varepsilon, r_0, x_0) > 0$ for polar-set projection onto a
compact convex set `K` containing `Metric.ball 0 r0`. -/
def polarDualTol {n : ℕ} (r0 : ℝ) (x0 : EuclideanSpace ℝ (Fin n)) (ε : ℝ) : ℝ :=
  min ((ε / max 1 (1 / r0)) ^ 2)
    (min ((ε / (4 * (‖x0‖ + 1))) ^ 2) (ε / 2))

/-- Definitional unfolding of `polarDualTol`. -/
theorem polarDualTol_def {n : ℕ} (r0 : ℝ) (x0 : EuclideanSpace ℝ (Fin n)) (ε : ℝ) :
    polarDualTol r0 x0 ε =
      min ((ε / max 1 (1 / r0)) ^ 2)
        (min ((ε / (4 * (‖x0‖ + 1))) ^ 2) (ε / 2)) := rfl

/-- `polarDualTol r0 x0 ε` is strictly positive whenever `0 < ε`. -/
theorem polarDualTol_pos {n : ℕ} (r0 : ℝ) (x0 : EuclideanSpace ℝ (Fin n)) {ε : ℝ} (hε : 0 < ε) :
    0 < polarDualTol r0 x0 ε := by
  have h1 : 0 < max 1 (1 / r0) := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  exact lt_min (sq_pos_of_pos (div_pos hε h1))
    (lt_min (sq_pos_of_pos (div_pos hε (by positivity))) (half_pos hε))

/-- Explicit $O(\log(1 / \varepsilon))$ bisection iteration count for polar-set projection onto a
compact convex set `K` containing `Metric.ball 0 r0` (without requiring symmetry of `K`). -/
def polarBisectSteps {n : ℕ} (r0 : ℝ) (x0 : EuclideanSpace ℝ (Fin n)) (ε : ℝ) : ℕ :=
  Nat.ceil (Real.log (((1 / r0) * ‖x0‖ + 1) * max 1 (‖x0‖ ^ 2) /
    polarDualTol r0 x0 ε) / Real.log 2) + 1

/-- Definitional unfolding of `polarBisectSteps`. -/
theorem polarBisectSteps_def {n : ℕ} (r0 : ℝ) (x0 : EuclideanSpace ℝ (Fin n)) (ε : ℝ) :
    polarBisectSteps r0 x0 ε =
      Nat.ceil (Real.log (((1 / r0) * ‖x0‖ + 1) * max 1 (‖x0‖ ^ 2) /
        polarDualTol r0 x0 ε) / Real.log 2) + 1 := rfl

/-- **General Polar-Set Projection Conversion (Without Symmetry)**: for any compact convex set
`K ⊆ EuclideanSpace ℝ (Fin n)` containing an open ball `Metric.ball 0 r0` (`0 < r0`), given a metric
projection oracle `projPolar` onto `InnerProductSpace.oneSidedPolar K`, running
`dualNormBallProject x0 projPolar T` for `T ≥ polarBisectSteps r0 x0 ε` steps (`≤ T` oracle calls to
`projPolar`) computes `xBar` satisfying `(∀ x ∈ K, ‖xBar - x0‖ ^ 2 ≤ ‖x - x0‖ ^ 2 + ε)` and
`Convex.supportFun (InnerProductSpace.oneSidedPolar K) xBar ≤ 1 + ε`. -/
theorem polarSetProject_isApproxProjection {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    {r0 : ℝ} (hr0 : 0 < r0) (hball : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r0 ⊆ K)
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (x0 : EuclideanSpace ℝ (Fin n))
    {projPolar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hproj : VariationalAnalysis.IsMetricProj (InnerProductSpace.oneSidedPolar K) projPolar)
    {ε : ℝ} (hε : 0 < ε) {T : ℕ} (hT : polarBisectSteps r0 x0 ε ≤ T) :
    let P := Convex.supportFun (InnerProductSpace.oneSidedPolar K)
    let xBar := dualNormBallProject x0 projPolar T
    IsCompact (InnerProductSpace.oneSidedPolar K) ∧
      Convex ℝ (InnerProductSpace.oneSidedPolar K) ∧
      (∀ x, x ∈ K ↔ P x ≤ 1) ∧
      (dualNormBallProject_querySet x0 projPolar T).card ≤ T ∧
      (∀ x ∈ K, ‖xBar - x0‖ ^ 2 ≤ ‖x - x0‖ ^ 2 + ε) ∧ P xBar ≤ 1 + ε ∧
      IsApproxProjection x0 (fun _ : Fin 1 ↦ fun x ↦ P x - 1) ε ε xBar := by
  intro P xBar
  have hPol_comp := isCompact_oneSidedPolar_of_ball_subset hr0 hball
  have hPol_conv := InnerProductSpace.convex_oneSidedPolar K
  have hPol_zero := InnerProductSpace.zero_mem_oneSidedPolar K
  have hP_sup : ∀ x, sSup ((fun y ↦ ⟪x, y⟫_ℝ) '' InnerProductSpace.oneSidedPolar K) = P x :=
    fun x ↦ by
      dsimp only [P]; rw [Convex.supportFun_def]; congr 1; ext r; simp [real_inner_comm]
  have hbipolar : ∀ x, x ∈ K ↔ P x ≤ 1 :=
    mem_iff_supportFun_oneSidedPolar_le_one hr0 hball hK_comp.isClosed hK_conv
  obtain ⟨hObj, hViol, hApprox⟩ := supportFunProject_isApproxProjection hPol_zero hPol_conv
    hPol_comp hP_sup (continuous_supportFun_oneSidedPolar hr0 hball)
    (convexOn_supportFun_oneSidedPolar hr0 hball)
    (Convex.supportFun_nonneg_of_zero_mem hPol_comp.isBounded hPol_zero)
    (Convex.supportFun_zero_right ⟨0, hPol_zero⟩) (by positivity : 0 ≤ 1 / r0)
    (abs_supportFun_oneSidedPolar_sub_le hr0 hball) x0 hproj hε hT
  have hT_ge_one : 1 ≤ T := le_trans (Nat.le_add_left 1 _) hT
  exact ⟨hPol_comp, hPol_conv, hbipolar,
    (card_dualNormBallProject_querySet_le x0 projPolar T).2 hT_ge_one,
    fun x hx ↦ hObj x ((hbipolar x).1 hx), hViol, hApprox⟩

/-- **Symmetric Polar-Set Projection Conversion**: when `K` is additionally symmetric (`∀ x ∈ K,
-x ∈ K`), `Convex.supportFun (InnerProductSpace.oneSidedPolar K)` is a vector norm with unit ball
`K` and dual unit ball `InnerProductSpace.oneSidedPolar K`. -/
theorem polarNormBallProject_isApproxProjection {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    {r0 : ℝ} (hr0 : 0 < r0) (hball : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r0 ⊆ K)
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (hK_symm : ∀ x ∈ K, -x ∈ K)
    (x0 : EuclideanSpace ℝ (Fin n))
    {projPolar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hproj : VariationalAnalysis.IsMetricProj (InnerProductSpace.oneSidedPolar K) projPolar)
    {ε : ℝ} (hε : 0 < ε) {T : ℕ}
    (hT : normBallBisectSteps (Convex.supportFun (InnerProductSpace.oneSidedPolar K)) x0 ε ≤ T) :
    let P := Convex.supportFun (InnerProductSpace.oneSidedPolar K)
    let xBar := dualNormBallProject x0 projPolar T
    IsVectorNorm P ∧ normUnitBall P = K ∧
      normUnitBall (dualNorm P) = InnerProductSpace.oneSidedPolar K ∧
      (∀ x ∈ K, ‖xBar - x0‖ ^ 2 ≤ ‖x - x0‖ ^ 2 + ε) ∧ P xBar ≤ 1 + ε := by
  intro P xBar
  obtain ⟨hP, hunit, hdual_unit⟩ :=
    isVectorNorm_supportFun_oneSidedPolar hr0 hball hK_comp hK_conv hK_symm
  have hproj' : VariationalAnalysis.IsMetricProj (normUnitBall (dualNorm P)) projPolar := by
    rwa [hdual_unit]
  obtain ⟨hObj, hViol, _⟩ := dualNormBallProject_isApproxProjection hP x0 hproj' hε hT
  refine ⟨hP, hunit, hdual_unit, ?_, hViol⟩
  intro x hx
  exact hObj x (by rw [hunit]; exact hx)

end DualProjConversion

/-! ### 3. Non-Smooth $\ell_1 / \ell_\infty$ Dual Projection Benchmark Witness -/

section L1LinfWitness

/-- The dual norm of the $\ell_1$ norm `x ↦ ∑ i, |x i|` on `EuclideanSpace ℝ (Fin n)` equals
`linfNorm`. -/
theorem dualNorm_l1_eq_linfNorm (n : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    dualNorm (fun x ↦ ∑ i, |x i|) y = linfNorm y := by
  set P : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ∑ i, |x i|
  have hP : IsVectorNorm P := isVectorNorm_l1 n
  have hPstar : IsVectorNorm (dualNorm P) := isVectorNorm_dualNorm hP
  have hne : (normUnitBall P).Nonempty := ⟨0, hP.zero_mem_normUnitBall⟩
  refine le_antisymm ?_ ?_
  · rw [dualNorm_def]
    refine csSup_le (Set.Nonempty.image _ hne) ?_
    rintro _ ⟨z, hz, rfl⟩
    dsimp only
    rw [PiLp.inner_apply]
    calc ∑ i : Fin n, inner ℝ (z i) (y i)
        ≤ ∑ i : Fin n, |inner ℝ (z i) (y i)| := Finset.sum_le_sum fun _ _ ↦ le_abs_self _
      _ = ∑ i : Fin n, |y i| * |z i| := Finset.sum_congr rfl fun i _ ↦ by
          change |y i * z i| = |y i| * |z i|
          exact abs_mul (y i) (z i)
      _ ≤ ∑ i : Fin n, linfNorm y * |z i| := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (abs_apply_le_linfNorm y i) (abs_nonneg _)
      _ = linfNorm y * ∑ i : Fin n, |z i| := (Finset.mul_sum _ _ _).symm
      _ ≤ linfNorm y * 1 := mul_le_mul_of_nonneg_left hz (linfNorm_nonneg y)
      _ = linfNorm y := mul_one _
  · refine (linfNorm_le_iff (hPstar.1 y)).2 fun i ↦ ?_
    set s : ℝ := if 0 ≤ y i then 1 else -1
    have hs_abs : |s| = 1 := by
      by_cases hyi : 0 ≤ y i <;> simp [s, hyi]
    set z : EuclideanSpace ℝ (Fin n) := s • EuclideanSpace.single i 1
    have hz_mem : z ∈ normUnitBall P := by
      rw [mem_normUnitBall_iff, hP.2.2.1, hs_abs, one_mul]
      simp [P, apply_ite abs]
    have hz_inner : ⟪z, y⟫_ℝ = |y i| := by
      rw [real_inner_smul_left, PiLp.inner_apply]
      have hsingle : ∑ j : Fin n, inner ℝ ((EuclideanSpace.single i (1 : ℝ)) j) (y j) = y i := by
        simp
      rw [hsingle]
      by_cases hyi : 0 ≤ y i
      · simp [s, hyi, abs_of_nonneg hyi]
      · have hlt : y i < 0 := not_le.1 hyi
        simp [s, hyi, abs_of_neg hlt]
    rw [← hz_inner]
    exact le_csSup (hP.bddAbove_dualNorm_image y) ⟨z, hz_mem, rfl⟩

/-- Canonical `Optimization.projLinfBall 1` is a Euclidean metric projection onto the dual norm unit
ball of the $\ell_1$ norm (`{y | linfNorm y ≤ 1}`). -/
theorem isMetricProj_projLinfBall_one (n : ℕ) :
    VariationalAnalysis.IsMetricProj
      (normUnitBall (dualNorm (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i, |x i|)))
      (Optimization.projLinfBall 1) := by
  set P : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ∑ i, |x i|
  have hPstar : IsVectorNorm (dualNorm P) := isVectorNorm_dualNorm (isVectorNorm_l1 n)
  intro y
  rw [VariationalAnalysis.mem_nearestPts_iff_inner_le_zero_of_convex hPstar.convex_normUnitBall]
  refine ⟨?_, fun z hz ↦ ?_⟩
  · rw [mem_normUnitBall_iff, dualNorm_l1_eq_linfNorm, linfNorm_le_iff zero_le_one]
    intro i
    change |max (-1) (min 1 (y i))| ≤ 1
    exact abs_le.2 ⟨le_max_left (-1) _, max_le (by norm_num) (min_le_left 1 _)⟩
  · rw [mem_normUnitBall_iff, dualNorm_l1_eq_linfNorm, linfNorm_le_iff zero_le_one] at hz
    rw [PiLp.inner_apply]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    have hzi := abs_le.1 (hz i)
    change (z i - max (-1) (min 1 (y i))) * (y i - max (-1) (min 1 (y i))) ≤ 0
    rcases lt_or_ge (y i) (-1) with hlt | hge
    · have hmin : min 1 (y i) = y i := min_eq_right (by linarith)
      rw [hmin, max_eq_left hlt.le]
      nlinarith
    · rcases le_or_gt (y i) 1 with hle | hgt
      · rw [min_eq_right hle, max_eq_right hge]
        ring_nf; exact le_rfl
      · rw [min_eq_left hgt.le, max_eq_right (by norm_num)]
        nlinarith

/-- Concrete non-smooth benchmark witness on `EuclideanSpace ℝ (Fin 2)` instantiating
`dualNormBallProject_isApproxProjection` for the $\ell_1$ norm `P x = ∑ i : Fin 2, |x i|` and
exterior query point `x0 = (2, 2) ∉ normUnitBall P`: `dualNorm P` coincides with `linfNorm`,
canonical `Optimization.projLinfBall 1` is an exact metric projection onto
`normUnitBall (dualNorm P)`, and for every `0 < ε`, `dualNormBallProject` produces an
`ε`-approximate $\ell_1$-ball projection in `normBallBisectSteps P x0 ε` steps. -/
theorem l1NormBall_dualProj_witness :
    let P : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ∑ i, |x i|
    let x0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 2]
    IsVectorNorm P ∧
      (∀ y, dualNorm P y = linfNorm y) ∧
      VariationalAnalysis.IsMetricProj (normUnitBall (dualNorm P)) (Optimization.projLinfBall 1) ∧
      x0 ∉ normUnitBall P ∧
      ∀ {ε : ℝ}, 0 < ε →
        let xBar :=
          dualNormBallProject x0 (Optimization.projLinfBall 1) (normBallBisectSteps P x0 ε)
        (∀ x ∈ normUnitBall P, ‖xBar - x0‖ ^ 2 ≤ ‖x - x0‖ ^ 2 + ε) ∧ P xBar ≤ 1 + ε ∧
          IsApproxProjection x0 (fun _ : Fin 1 ↦ fun x ↦ P x - 1) ε ε xBar := by
  intro P x0
  have hP : IsVectorNorm P := isVectorNorm_l1 2
  have hnot_mem : x0 ∉ normUnitBall P := by
    rw [mem_normUnitBall_iff]
    dsimp only [P, x0]
    rw [Fin.sum_univ_two]
    norm_num
  exact ⟨hP, dualNorm_l1_eq_linfNorm 2, isMetricProj_projLinfBall_one 2, hnot_mem,
    fun hε ↦ dualNormBallProject_isApproxProjection hP x0 (isMetricProj_projLinfBall_one 2) hε
      le_rfl⟩

end L1LinfWitness

end Papers.arxiv_2109_09835

end
