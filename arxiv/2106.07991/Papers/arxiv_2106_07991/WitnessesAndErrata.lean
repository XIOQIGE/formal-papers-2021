module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Risheng Liu, Xuan Liu, Xiaoming Yuan,
   Shangzhi Zeng, Jin Zhang, "A Value-Function-based Interior-point Method for Non-convex
   Bi-level Optimization", arXiv:2106.07991, https://arxiv.org/abs/2106.07991. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_07991.Epiconvergence

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Intended-Domain Witness and Erratum Counterexample for `arXiv:2106.07991`

1. **Intended-domain non-vacuity witness** (Section 6.1, Eq. (30), `BIM0611.tex:537–539`):
   instantiates the bi-level optimization problem
   $$\min_{x \in [-\pi, \pi],\, y \in \mathbb{R}} \|x - a\|^2 + \|y - a\|^2
     \quad\text{s.t.}\quad y \in \arg\min_{y \in \mathbb{R}} \sin(x + y),$$
   proving that the lower-level solution set $\mathcal{S}(x)$ is genuinely non-singleton, that
   `BVFIMStandingAssumptions` and `IsLocallyUniformlyBoundedBelowOn` hold, that $(-\pi/4, -\pi/4)$
   achieves the global optimal value $\pi^2 / 8$ for $a = 0$, and that Proposition 2 and Theorem 1's
   epiconvergence and convergence conclusions apply on this instance.
2. **Compiling counterexample for Proposition 2 and Theorem 1**:
   constructs smooth $C^\infty$ objectives $F, f : \mathbb{R}^1 \times \mathbb{R}^1 \to \mathbb{R}$
   on the compact set $\mathcal{X} = [-1, 1]$ satisfying every hypothesis of Assumption 1,
   Proposition 2, and Theorem 1—with $F$
   locally uniformly level-bounded in $y$ and $\mathcal{S}(x) \ne \emptyset$ everywhere—for
   which the unconstrained barrier value function $\varphi_k(x)$ of Eq. (13) diverges
   to $-\infty$ along $x_k \to 0$, refuting $\varphi_k + \delta_{\mathcal{X}} \xrightarrow{e}
   \varphi + \delta_{\mathcal{X}}$ and $\inf_{\mathcal{X}} \varphi_k \to \inf_{\mathcal{X}} \varphi$
   unless the slack constraint $f^*_{\mu_k}(x) - f(x, y) \le 1$ (or local uniform lower boundedness
   of $f$) is enforced.
-/

public section

namespace Papers.arxiv_2106_07991

open Filter Topology

private lemma norm_sq_fin1 (y : EuclideanSpace ℝ (Fin 1)) : ‖y‖ ^ 2 = (y 0) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]

private lemma norm_fin1_eq_abs (y : EuclideanSpace ℝ (Fin 1)) : ‖y‖ = |y 0| := by
  have hSq : ‖y‖ ^ 2 = |y 0| ^ 2 := by rw [norm_sq_fin1, sq_abs]
  nlinarith [norm_nonneg y, abs_nonneg (y 0)]

private lemma contDiff_coord0 :
    ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).contDiff

section IntendedDomainWitness

/-- Upper-level objective $F(x, y) = \|x - a\|^2 + \|y - a\|^2$ from Section 6.1 on
$\mathbb{R}^1 \times \mathbb{R}^1$. -/
@[nolint defsWithUnderscore]
noncomputable def toyUpperObj (a : ℝ)
    (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) : ℝ :=
  ‖p.1 - WithLp.toLp 2 ![a]‖ ^ 2 + ‖p.2 - WithLp.toLp 2 ![a]‖ ^ 2

/-- Lower-level non-convex objective $f(x, y) = \sin(x + y)$ from Section 6.1 on $\mathbb{R}^1
\times \mathbb{R}^1$. -/
@[nolint defsWithUnderscore]
noncomputable def toyLowerObj
    (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) : ℝ :=
  Real.sin (p.1 0 + p.2 0)

/-- Compact upper-level constraint set $\mathcal{X} = [-\pi, \pi] \subset \mathbb{R}^1$. -/
@[nolint defsWithUnderscore]
noncomputable def toyConstraintSet : Set (EuclideanSpace ℝ (Fin 1)) :=
  Metric.closedBall 0 Real.pi

lemma toyUpperObj_eq (a : ℝ) (x y : EuclideanSpace ℝ (Fin 1)) :
    toyUpperObj a (x, y) = (x 0 - a) ^ 2 + (y 0 - a) ^ 2 := by
  simp only [toyUpperObj, norm_sq_fin1, PiLp.sub_apply, Matrix.cons_val_zero]

lemma toyLowerObj_mem_llSolSet_iff (x y : EuclideanSpace ℝ (Fin 1)) :
    y ∈ llSolSet toyLowerObj x ↔ Real.sin (x 0 + y 0) = -1 := by
  rw [mem_llSolSet_iff]
  constructor
  · intro hMin
    let yStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-Real.pi / 2 - x 0]
    have hLe : Real.sin (x 0 + y 0) ≤ Real.sin (x 0 + yStar 0) := hMin yStar
    have hArg : x 0 + yStar 0 = -(Real.pi / 2) := by
      simp only [yStar, Matrix.cons_val_zero]
      ring
    rw [hArg, Real.sin_neg, Real.sin_pi_div_two] at hLe
    exact le_antisymm hLe (Real.neg_one_le_sin _)
  · intro hEq y'
    simp only [toyLowerObj, hEq]
    exact Real.neg_one_le_sin _

/-- For every $x \in \mathbb{R}^1$, the lower-level solution set $\mathcal{S}(x)$ of
$f(x, y) = \sin(x + y)$ contains at least two distinct minimizers, violating LLS/LLC. -/
theorem toyLowerObj_nonSingleton_llSolSet (x : EuclideanSpace ℝ (Fin 1)) :
    ∃ y₁ y₂ : EuclideanSpace ℝ (Fin 1),
      y₁ ∈ llSolSet toyLowerObj x ∧ y₂ ∈ llSolSet toyLowerObj x ∧ y₁ ≠ y₂ := by
  let y₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-Real.pi / 2 - x 0]
  let y₂ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![3 * Real.pi / 2 - x 0]
  refine ⟨y₁, y₂, ?_, ?_, ?_⟩
  · rw [toyLowerObj_mem_llSolSet_iff]
    have hArg : x 0 + y₁ 0 = -(Real.pi / 2) := by
      simp only [y₁, Matrix.cons_val_zero]
      ring
    rw [hArg, Real.sin_neg, Real.sin_pi_div_two]
  · rw [toyLowerObj_mem_llSolSet_iff]
    have hArg : x 0 + y₂ 0 = -(Real.pi / 2) + 2 * Real.pi := by
      simp only [y₂, Matrix.cons_val_zero]
      ring
    rw [hArg, Real.sin_add_two_pi, Real.sin_neg, Real.sin_pi_div_two]
  · intro hEq
    have h0 : y₁ 0 = y₂ 0 := congrFun (congrArg WithLp.ofLp hEq) 0
    simp only [y₁, y₂, Matrix.cons_val_zero] at h0
    linarith [Real.pi_pos]

/-- Section 6.1's bi-level optimization problem satisfies all hypotheses of Assumption 1
(`BVFIMStandingAssumptions`) and `IsLocallyUniformlyBoundedBelowOn`. -/
theorem toyExample_standingAssumptions (a : ℝ) :
    BVFIMStandingAssumptions toyConstraintSet (toyUpperObj a) toyLowerObj ∧
      IsLocallyUniformlyBoundedBelowOn toyLowerObj toyConstraintSet := by
  refine ⟨⟨?_, ?_, ?_, Or.inl ?_⟩, ?_⟩
  · intro x _
    rcases toyLowerObj_nonSingleton_llSolSet x with ⟨y₁, _, hy₁, _, _⟩
    exact ⟨y₁, hy₁⟩
  · have hEq : toyUpperObj a =
        fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          (p.1 0 - a) ^ 2 + (p.2 0 - a) ^ 2 := by
      funext p
      exact toyUpperObj_eq a p.1 p.2
    rw [hEq]
    have h1 : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        (p.1 0 - a) ^ 2) :=
      ((contDiff_coord0.comp contDiff_fst).sub contDiff_const).pow 2
    have h2 : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        (p.2 0 - a) ^ 2) :=
      ((contDiff_coord0.comp contDiff_snd).sub contDiff_const).pow 2
    exact h1.add h2
  · exact Real.contDiff_sin.comp
      ((contDiff_coord0.comp contDiff_fst).add (contDiff_coord0.comp contDiff_snd))
  · rw [isLevelBoundedLocallyUniformlyOn_def]
    intro xBar _
    rw [isLevelBoundedLocallyUniformlyAt_def]
    intro c
    refine ⟨1, zero_lt_one, Metric.closedBall 0 (|a| + max c 0 + 1),
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) (|a| + max c 0 + 1)).isBounded,
      fun x _ y hy ↦ ?_⟩
    rw [toyUpperObj_eq] at hy
    have h1 : 0 ≤ (x 0 - a) ^ 2 := sq_nonneg _
    have h2 : (y 0 - a) ^ 2 ≤ max c 0 := by linarith [le_max_left c 0]
    have hAbsSub : |y 0 - a| ≤ max c 0 + 1 := by
      nlinarith [abs_nonneg (y 0 - a), sq_abs (y 0 - a), le_max_right c 0]
    have hAbsY : |y 0| ≤ |a| + max c 0 + 1 := by
      have hTri : |y 0| ≤ |y 0 - a| + |a| := by
        simpa [sub_add_cancel] using abs_add_le (y 0 - a) a
      linarith
    rw [Metric.mem_closedBall, dist_zero_right, norm_fin1_eq_abs]
    exact hAbsY
  · rw [isLocallyUniformlyBoundedBelowOn_def]
    intro xBar _
    refine ⟨1, zero_lt_one, -1, fun x _ y ↦ ?_⟩
    simp only [toyLowerObj]
    exact Real.neg_one_le_sin (x 0 + y 0)

/-- For $a = 0$, the point $(x^*, y^*) = (-\pi/4, -\pi/4) \in \mathcal{X} \times \mathbb{R}$
attains the exact global bi-level optimal value $F^*_{a=0} = \pi^2 / 8$ reported in Section 6.1. -/
theorem toyExample_optimal_value_zero :
    let xStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-Real.pi / 4]
    xStar ∈ toyConstraintSet ∧
      bilevelValue (toyUpperObj 0) toyLowerObj xStar = ((Real.pi ^ 2 / 8 : ℝ) : EReal) ∧
      ∀ x : EuclideanSpace ℝ (Fin 1),
        ((Real.pi ^ 2 / 8 : ℝ) : EReal) ≤ bilevelValue (toyUpperObj 0) toyLowerObj x := by
  intro xStar
  let yStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-Real.pi / 4]
  have hxMem : xStar ∈ toyConstraintSet := by
    rw [toyConstraintSet, Metric.mem_closedBall, dist_zero_right, norm_fin1_eq_abs]
    simp only [xStar, Matrix.cons_val_zero]
    rw [abs_div, abs_neg, abs_of_pos Real.pi_pos, abs_of_pos (by positivity : (0 : ℝ) < 4)]
    linarith [Real.pi_pos]
  have hyStarMem : yStar ∈ llSolSet toyLowerObj xStar := by
    rw [toyLowerObj_mem_llSolSet_iff]
    have hArg : xStar 0 + yStar 0 = -(Real.pi / 2) := by
      simp only [xStar, yStar, Matrix.cons_val_zero]
      ring
    rw [hArg, Real.sin_neg, Real.sin_pi_div_two]
  have hLowerBound : ∀ x : EuclideanSpace ℝ (Fin 1),
      ((Real.pi ^ 2 / 8 : ℝ) : EReal) ≤ bilevelValue (toyUpperObj 0) toyLowerObj x := by
    intro x
    rw [bilevelValue_def, le_iInf_iff]
    intro y
    rw [le_iInf_iff]
    intro hy
    rw [toyLowerObj_mem_llSolSet_iff] at hy
    rw [EReal.coe_le_coe_iff, toyUpperObj_eq]
    have hNotIoo : x 0 + y 0 ∉ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      rintro ⟨hGt, hLt⟩
      have hMem1 : -(Real.pi / 2) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨le_rfl, by linarith [Real.pi_pos]⟩
      have hMem2 : x 0 + y 0 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨hGt.le, hLt.le⟩
      have hSinLt := Real.strictMonoOn_sin hMem1 hMem2 hGt
      rw [Real.sin_neg, Real.sin_pi_div_two, hy] at hSinLt
      linarith
    have hSqSum : (Real.pi / 2) ^ 2 ≤ (x 0 + y 0) ^ 2 := by
      rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hNotIoo
      rcases hNotIoo with hLe | hGe
      · nlinarith [Real.pi_pos]
      · nlinarith [Real.pi_pos]
    have hQuad : (x 0 + y 0) ^ 2 ≤ 2 * ((x 0 - 0) ^ 2 + (y 0 - 0) ^ 2) := by
      nlinarith [sq_nonneg (x 0 - y 0)]
    linarith
  refine ⟨hxMem, le_antisymm ?_ (hLowerBound xStar), hLowerBound⟩
  have hLe := bilevelValue_le_of_mem_llSolSet (F := toyUpperObj 0) hyStarMem
  have hVal : toyUpperObj 0 (xStar, yStar) = Real.pi ^ 2 / 8 := by
    rw [toyUpperObj_eq]
    simp only [xStar, yStar, Matrix.cons_val_zero]
    ring
  rwa [hVal] at hLe

/-- End-to-end instantiation of Proposition 2 and Theorem 1 (`bvfi_convergence_of_boundedBelow`)
on Section 6.1's non-convex lower-level problem. -/
theorem toyExample_bvfi_convergence (a : ℝ) (p : BVFIParameterSeq) :
    Epiconverges
      (fun k ↦ addIndicatorEReal toyConstraintSet
        (barrierValue (toyUpperObj a) toyLowerObj (p.μ k) (p.θ k) (p.τ k)))
      (addIndicatorEReal toyConstraintSet (bilevelValue (toyUpperObj a) toyLowerObj)) ∧
    limsup (fun k ↦ ⨅ x ∈ toyConstraintSet,
      barrierValue (toyUpperObj a) toyLowerObj (p.μ k) (p.θ k) (p.τ k) x) atTop ≤
      ⨅ x ∈ toyConstraintSet, bilevelValue (toyUpperObj a) toyLowerObj x := by
  rcases toyExample_standingAssumptions a with ⟨hAsm, hBdd⟩
  have hComp : IsCompact toyConstraintSet :=
    isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) Real.pi
  exact ⟨epiconverges_barrierValue_add_indicator_of_boundedBelow hComp hAsm hBdd p,
    (bvfi_convergence_of_boundedBelow hComp hAsm hBdd p).1⟩

end IntendedDomainWitness

section ErratumCounterexample

/-- Smooth upper-level objective $F(x, y) = \ln(1 + \ln(1 + y^2))$ on
$\mathbb{R}^1 \times \mathbb{R}^1$: $C^\infty$, nonnegative, and level-bounded in $y$
uniformly in $x$. -/
@[nolint defsWithUnderscore]
noncomputable def erratumUpperObj
    (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) : ℝ :=
  Real.log (1 + Real.log (1 + (p.2 0) ^ 2))

/-- Smooth polynomial lower-level objective $f(x, y) = x^4 y^4 - 2 x y^2$ on
$\mathbb{R}^1 \times \mathbb{R}^1$: $C^\infty$ with $\mathcal{S}(x) \ne \emptyset$ for all
$x \in \mathbb{R}^1$. -/
@[nolint defsWithUnderscore]
noncomputable def erratumLowerObj
    (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (p.1 0) ^ 4 * (p.2 0) ^ 4 - 2 * (p.1 0) * (p.2 0) ^ 2

/-- Compact upper-level constraint set $\mathcal{X} = [-1, 1] \subset \mathbb{R}^1$. -/
@[nolint defsWithUnderscore]
noncomputable def erratumConstraintSet : Set (EuclideanSpace ℝ (Fin 1)) :=
  Metric.closedBall 0 1

/-- Explicit positive parameter sequence $(\mu_{k,1}, \mu_{k,2}, \theta_k, \tau_k)$ satisfying
all hypotheses of Theorem 1. -/
@[nolint defsWithUnderscore]
noncomputable def erratumParamSeq : BVFIParameterSeq where
  μ₁ k := 1 / ((k : ℝ) + 1)
  μ₂ k := 1 / ((k : ℝ) + 1)
  θ k := (Real.exp (-((k : ℝ) + 1) ^ 4)) ^ 8
  τ k := 1 / ((k : ℝ) + 1)
  μ₁_pos k := by positivity
  μ₂_pos k := by positivity
  θ_pos k := pow_pos (Real.exp_pos _) 8
  τ_pos k := by positivity
  tendsto_μ₁ := tendsto_one_div_add_atTop_nhds_zero_nat
  tendsto_μ₂ := tendsto_one_div_add_atTop_nhds_zero_nat
  tendsto_θ := by
    have hPow : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ 4) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hExp : Tendsto (fun k : ℕ ↦ Real.exp (-((k : ℝ) + 1) ^ 4)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hPow)
    simpa using hExp.pow 8
  tendsto_τ := tendsto_one_div_add_atTop_nhds_zero_nat
  tendsto_τ_mul_log_μ₂ := by
    have hLower : ∀ k : ℕ,
        -2 / Real.sqrt ((k : ℝ) + 1) ≤
          (1 / ((k : ℝ) + 1)) * Real.log (1 / ((k : ℝ) + 1)) := by
      intro k
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hkPos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hSqrtPos : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr hkPos
      have hTwo : (2 : ℝ) * Real.log (Real.sqrt ((k : ℝ) + 1)) =
          ((2 : ℕ) : ℝ) * Real.log (Real.sqrt ((k : ℝ) + 1)) := by norm_num
      have hLogSqrt : Real.log ((k : ℝ) + 1) = 2 * Real.log (Real.sqrt ((k : ℝ) + 1)) := by
        rw [hTwo, ← Real.log_pow, Real.sq_sqrt hkPos.le]
      have hLogBound : Real.log (Real.sqrt ((k : ℝ) + 1)) ≤ Real.sqrt ((k : ℝ) + 1) :=
        (Real.log_le_sub_one_of_pos hSqrtPos).trans (by linarith)
      have hLogInv : Real.log (1 / ((k : ℝ) + 1)) = -Real.log ((k : ℝ) + 1) := by
        rw [one_div, Real.log_inv]
      rw [hLogInv, hLogSqrt]
      have hDiv : (2 * Real.sqrt ((k : ℝ) + 1)) / ((k : ℝ) + 1) =
          2 / Real.sqrt ((k : ℝ) + 1) := by
        calc
          (2 * Real.sqrt ((k : ℝ) + 1)) / ((k : ℝ) + 1)
            = (2 * Real.sqrt ((k : ℝ) + 1)) /
                (Real.sqrt ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1)) := by
                rw [Real.mul_self_sqrt hkPos.le]
          _ = 2 / Real.sqrt ((k : ℝ) + 1) := by field_simp
      have hProd : (1 / ((k : ℝ) + 1)) * (2 * Real.log (Real.sqrt ((k : ℝ) + 1))) ≤
          2 / Real.sqrt ((k : ℝ) + 1) := by
        calc
          (1 / ((k : ℝ) + 1)) * (2 * Real.log (Real.sqrt ((k : ℝ) + 1)))
            ≤ (1 / ((k : ℝ) + 1)) * (2 * Real.sqrt ((k : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = (2 * Real.sqrt ((k : ℝ) + 1)) / ((k : ℝ) + 1) := by ring
          _ = 2 / Real.sqrt ((k : ℝ) + 1) := hDiv
      have hNeg : (1 / ((k : ℝ) + 1)) * -(2 * Real.log (Real.sqrt ((k : ℝ) + 1))) =
          -((1 / ((k : ℝ) + 1)) * (2 * Real.log (Real.sqrt ((k : ℝ) + 1)))) := by ring
      have hNegDiv : -2 / Real.sqrt ((k : ℝ) + 1) = -(2 / Real.sqrt ((k : ℝ) + 1)) := by ring
      linarith
    have hUpper : ∀ k : ℕ, (1 / ((k : ℝ) + 1)) * Real.log (1 / ((k : ℝ) + 1)) ≤ 0 := by
      intro k
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hkPos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hLogInv : Real.log (1 / ((k : ℝ) + 1)) = -Real.log ((k : ℝ) + 1) := by
        rw [one_div, Real.log_inv]
      rw [hLogInv]
      have hLogNonneg : 0 ≤ Real.log ((k : ℝ) + 1) := Real.log_nonneg hk1
      have hPos : 0 ≤ (1 / ((k : ℝ) + 1)) * Real.log ((k : ℝ) + 1) := by positivity
      linarith
    have hSqrtTop : Tendsto (fun k : ℕ ↦ Real.sqrt ((k : ℝ) + 1)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hZero : Tendsto (fun k : ℕ ↦ -2 / Real.sqrt ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hSqrtTop
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hZero tendsto_const_nhds hLower hUpper

/-- The counterexample pair `(erratumUpperObj, erratumLowerObj)` satisfies every hypothesis of
Assumption 1 (`BVFIMStandingAssumptions`) on the compact set `erratumConstraintSet`. -/
theorem erratum_standingAssumptions :
    BVFIMStandingAssumptions erratumConstraintSet erratumUpperObj erratumLowerObj := by
  refine ⟨?_, ?_, ?_, Or.inl ?_⟩
  · intro x _
    by_cases hx0 : x 0 = 0
    · refine ⟨0, mem_llSolSet_iff.mpr fun y' ↦ ?_⟩
      simp [erratumLowerObj, hx0]
    · by_cases hxPos : 0 < x 0
      · let yStar : EuclideanSpace ℝ (Fin 1) :=
          WithLp.toLp 2 ![1 / (x 0 * Real.sqrt (x 0))]
        refine ⟨yStar, mem_llSolSet_iff.mpr fun y' ↦ ?_⟩
        have hVal : erratumLowerObj (x, yStar) = -(1 / (x 0) ^ 2) := by
          simp only [erratumLowerObj, yStar, Matrix.cons_val_zero]
          have hSqrtSq : Real.sqrt (x 0) ^ 2 = x 0 := Real.sq_sqrt hxPos.le
          have hY2 : (1 / (x 0 * Real.sqrt (x 0))) ^ 2 = 1 / (x 0) ^ 3 := by
            calc
              (1 / (x 0 * Real.sqrt (x 0))) ^ 2 = 1 / ((x 0) ^ 2 * Real.sqrt (x 0) ^ 2) := by
                ring
              _ = 1 / ((x 0) ^ 2 * x 0) := by rw [hSqrtSq]
              _ = 1 / (x 0) ^ 3 := by ring
          have hY4 : (1 / (x 0 * Real.sqrt (x 0))) ^ 4 = 1 / (x 0) ^ 6 := by
            calc
              (1 / (x 0 * Real.sqrt (x 0))) ^ 4 = ((1 / (x 0 * Real.sqrt (x 0))) ^ 2) ^ 2 := by
                ring
              _ = (1 / (x 0) ^ 3) ^ 2 := by rw [hY2]
              _ = 1 / (x 0) ^ 6 := by ring
          rw [hY4, hY2]
          field_simp
          ring
        rw [hVal]
        have hSq : 0 ≤ ((x 0) ^ 2 * (y' 0) ^ 2 - 1 / x 0) ^ 2 := sq_nonneg _
        have hExpand : ((x 0) ^ 2 * (y' 0) ^ 2 - 1 / x 0) ^ 2 =
            erratumLowerObj (x, y') + 1 / (x 0) ^ 2 := by
          simp only [erratumLowerObj]
          field_simp
          ring
        linarith
      · have hxNeg : x 0 < 0 := lt_of_le_of_ne (not_lt.mp hxPos) hx0
        refine ⟨0, mem_llSolSet_iff.mpr fun y' ↦ ?_⟩
        simp only [erratumLowerObj, PiLp.zero_apply]
        have h1 : 0 ≤ (x 0) ^ 4 * (y' 0) ^ 4 := by positivity
        have h2 : 0 ≤ -2 * (x 0) * (y' 0) ^ 2 := by
          have : 0 ≤ -2 * x 0 := by linarith
          positivity
        linarith
  · have hInner : ContDiff ℝ 1
        (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ 1 + (p.2 0) ^ 2) :=
      contDiff_const.add ((contDiff_coord0.comp contDiff_snd).pow 2)
    have hLog1 : ContDiff ℝ 1
        (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          1 + Real.log (1 + (p.2 0) ^ 2)) :=
      contDiff_const.add (hInner.log fun p ↦ by positivity)
    exact hLog1.log fun p ↦ by
      have hNonneg : 0 ≤ Real.log (1 + (p.2 0) ^ 2) :=
        Real.log_nonneg (by linarith [sq_nonneg (p.2 0)])
      linarith
  · have hX : ContDiff ℝ 1
        (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ p.1 0) :=
      contDiff_coord0.comp contDiff_fst
    have hY : ContDiff ℝ 1
        (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ p.2 0) :=
      contDiff_coord0.comp contDiff_snd
    exact ((hX.pow 4).mul (hY.pow 4)).sub ((contDiff_const.mul hX).mul (hY.pow 2))
  · rw [isLevelBoundedLocallyUniformlyOn_def]
    intro xBar _
    rw [isLevelBoundedLocallyUniformlyAt_def]
    intro c
    refine ⟨1, zero_lt_one, Metric.closedBall 0 (Real.exp (Real.exp (max c 0))),
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1))
        (Real.exp (Real.exp (max c 0)))).isBounded,
      fun x _ y hy ↦ ?_⟩
    have h1 : 0 ≤ Real.log (1 + (y 0) ^ 2) := Real.log_nonneg (by linarith [sq_nonneg (y 0)])
    have hLog1Le : Real.log (1 + Real.log (1 + (y 0) ^ 2)) ≤ max c 0 :=
      hy.trans (le_max_left c 0)
    have hInner1 : 1 + Real.log (1 + (y 0) ^ 2) ≤ Real.exp (max c 0) := by
      have hExp := Real.exp_le_exp.mpr hLog1Le
      rwa [Real.exp_log (by linarith)] at hExp
    have hInner2 : 1 + (y 0) ^ 2 ≤ Real.exp (Real.exp (max c 0)) := by
      have hExp := Real.exp_le_exp.mpr (by linarith : Real.log (1 + (y 0) ^ 2) ≤ Real.exp (max c 0))
      rwa [Real.exp_log (by positivity)] at hExp
    have hExpGe1 : 1 ≤ Real.exp (Real.exp (max c 0)) := Real.one_le_exp (Real.exp_nonneg _)
    rw [Metric.mem_closedBall, dist_zero_right, norm_fin1_eq_abs]
    nlinarith [sq_abs (y 0), abs_nonneg (y 0)]

/-- At $x = 0$, the true bi-level value is $\varphi(0) = 0$. -/
theorem erratum_bilevelValue_zero :
    bilevelValue erratumUpperObj erratumLowerObj 0 = (0 : EReal) := by
  have h0Mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ llSolSet erratumLowerObj 0 := by
    rw [mem_llSolSet_iff]
    intro y'
    simp [erratumLowerObj]
  apply le_antisymm
  · have hLe := bilevelValue_le_of_mem_llSolSet (F := erratumUpperObj) h0Mem
    have hVal : erratumUpperObj (0, 0) = 0 := by simp [erratumUpperObj]
    rwa [hVal] at hLe
  · rw [bilevelValue_def, le_iInf_iff]
    intro y
    rw [le_iInf_iff]
    intro _
    have h1 : 0 ≤ Real.log (1 + (y 0) ^ 2) := Real.log_nonneg (by linarith [sq_nonneg (y 0)])
    have h2 : 0 ≤ erratumUpperObj (0, y) := Real.log_nonneg (by linarith)
    exact EReal.coe_le_coe_iff.mpr h2

private lemma exp_neg_pow4_small (k : ℕ) :
    4 * (Real.exp (-((k : ℝ) + 1) ^ 4)) ^ 2 ≤ 1 / ((k : ℝ) + 1) := by
  set s : ℝ := Real.exp (-((k : ℝ) + 1) ^ 4)
  have hsPos : 0 < s := Real.exp_pos _
  have hExpLe : s ≤ 1 / (((k : ℝ) + 1) ^ 4 + 1) := by
    have h1 := Real.add_one_le_exp (((k : ℝ) + 1) ^ 4)
    have hInv : s = (Real.exp (((k : ℝ) + 1) ^ 4))⁻¹ := Real.exp_neg _
    rw [hInv, one_div]
    exact inv_anti₀ (by positivity) h1
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hSqGe1 : 1 ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
  have hPowGe : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 4 := by
    nlinarith [sq_nonneg ((k : ℝ) + 1)]
  have hSLe1 : s ≤ 1 := hExpLe.trans (by rw [div_le_one (by positivity)]; linarith)
  have hS4 : 4 * s ≤ 4 / (((k : ℝ) + 1) ^ 4 + 1) := by
    linarith [show 4 * (1 / (((k : ℝ) + 1) ^ 4 + 1)) = 4 / (((k : ℝ) + 1) ^ 4 + 1) by ring]
  by_cases hk0 : k = 0
  · subst hk0
    simp only [Nat.cast_zero, zero_add] at hExpLe ⊢
    nlinarith
  · have hkGe1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hk0)
    have hSq4 : 4 ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
    have hGe : 4 * ((k : ℝ) + 1) ≤ ((k : ℝ) + 1) ^ 4 + 1 := by
      nlinarith [sq_nonneg ((k : ℝ) + 1)]
    have h1 : 4 * s ^ 2 ≤ 4 * s := by nlinarith
    have h2 : 4 / (((k : ℝ) + 1) ^ 4 + 1) ≤ 1 / ((k : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith

/-- **Counterexample to Proposition 2 and Theorem 1**:
along $x_k = s_k^2 \to 0$ with $s_k = \exp(-(k+1)^4)$, every $x_k$ lies in $\mathcal{X} = [-1, 1]$,
yet evaluating $\varphi_k(x_k)$ at $y_k = s_k^{-3}$ yields $\varphi_k(x_k) \to \bot$, so
$\liminf_{k \to \infty} (\varphi_k(x_k) + \delta_{\mathcal{X}}(x_k)) = \bot < 0 =
\varphi(0) + \delta_{\mathcal{X}}(0)$ and $\inf_{x \in \mathcal{X}} \varphi_k(x) \to \bot
\ne 0 = \inf_{x \in \mathcal{X}} \varphi(x)$. -/
theorem erratum_counterexample_refutation :
    let xSeq : ℕ → EuclideanSpace ℝ (Fin 1) :=
      fun k ↦ WithLp.toLp 2 ![(Real.exp (-((k : ℝ) + 1) ^ 4)) ^ 2]
    Tendsto xSeq atTop (𝓝 0) ∧
      (∀ k : ℕ, xSeq k ∈ erratumConstraintSet) ∧
      liminf (fun k ↦ addIndicatorEReal erratumConstraintSet
        (barrierValue erratumUpperObj erratumLowerObj
          (erratumParamSeq.μ k) (erratumParamSeq.θ k) (erratumParamSeq.τ k)) (xSeq k)) atTop <
        addIndicatorEReal erratumConstraintSet
          (bilevelValue erratumUpperObj erratumLowerObj) 0 ∧
      Tendsto (fun k ↦ ⨅ x ∈ erratumConstraintSet,
        barrierValue erratumUpperObj erratumLowerObj
          (erratumParamSeq.μ k) (erratumParamSeq.θ k) (erratumParamSeq.τ k) x) atTop (𝓝 ⊥) := by
  intro xSeq
  have hxMem : ∀ k : ℕ, xSeq k ∈ erratumConstraintSet := by
    intro k
    rw [erratumConstraintSet, Metric.mem_closedBall, dist_zero_right, norm_fin1_eq_abs]
    simp only [xSeq, Matrix.cons_val_zero]
    have hExpPos : 0 < Real.exp (-((k : ℝ) + 1) ^ 4) := Real.exp_pos _
    have hExpLe1 : Real.exp (-((k : ℝ) + 1) ^ 4) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith
  have hxTendsto : Tendsto xSeq atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hPow : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ 4) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hExp : Tendsto (fun k : ℕ ↦ (Real.exp (-((k : ℝ) + 1) ^ 4)) ^ 2) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hPow)).pow 2
    refine (hExp.eventually (Metric.ball_mem_nhds 0 hε)).mono fun k hk ↦ ?_
    rw [dist_zero_right, norm_fin1_eq_abs]
    simpa [xSeq, dist_zero_right] using hk
  let ySeq : ℕ → EuclideanSpace ℝ (Fin 1) :=
    fun k ↦ WithLp.toLp 2 ![1 / (Real.exp (-((k : ℝ) + 1) ^ 4)) ^ 3]
  have hRegGe : ∀ k : ℕ, erratumParamSeq.μ₂ k ≤
      regLLValue erratumLowerObj (erratumParamSeq.μ k) (xSeq k) := by
    intro k
    set s : ℝ := Real.exp (-((k : ℝ) + 1) ^ 4)
    rw [regLLValue_def]
    refine le_ciInf fun y ↦ ?_
    have hQuad : ‖y‖ ^ 2 = (y 0) ^ 2 := norm_sq_fin1 y
    have hX0 : xSeq k 0 = s ^ 2 := by simp [xSeq, s]
    have hsSmall : 4 * s ^ 2 ≤ erratumParamSeq.μ₁ k := exp_neg_pow4_small k
    rw [regLLObj_def, BVFIParameterSeq.μ_fst, BVFIParameterSeq.μ_snd]
    simp only [erratumLowerObj, hX0, hQuad]
    have hTerm1 : 0 ≤ (s ^ 2) ^ 4 * (y 0) ^ 4 := by positivity
    have hTerm2 : 0 ≤ (erratumParamSeq.μ₁ k / 2 - 2 * s ^ 2) * (y 0) ^ 2 := by
      have : 0 ≤ erratumParamSeq.μ₁ k / 2 - 2 * s ^ 2 := by linarith
      positivity
    linarith
  have hUpperReal : ∀ k : ℕ,
      barrierValue erratumUpperObj erratumLowerObj
        (erratumParamSeq.μ k) (erratumParamSeq.θ k) (erratumParamSeq.τ k) (xSeq k) ≤
      (barrierObj erratumUpperObj erratumLowerObj
        (erratumParamSeq.μ k) (erratumParamSeq.θ k) (erratumParamSeq.τ k) (xSeq k) (ySeq k) :
        EReal) := by
    intro k
    set s : ℝ := Real.exp (-((k : ℝ) + 1) ^ 4)
    have hsPos : 0 < s := Real.exp_pos _
    have hfVal : erratumLowerObj (xSeq k, ySeq k) = -(1 / s ^ 4) := by
      have hX0 : xSeq k 0 = s ^ 2 := by simp [xSeq, s]
      have hY0 : ySeq k 0 = 1 / s ^ 3 := by simp [ySeq, s]
      simp only [erratumLowerObj, hX0, hY0]
      field_simp
      ring
    have hFeas : erratumLowerObj (xSeq k, ySeq k) <
        regLLValue erratumLowerObj (erratumParamSeq.μ k) (xSeq k) := by
      have hMu2 := erratumParamSeq.μ₂_pos k
      have hPos : 0 < 1 / s ^ 4 := by positivity
      linarith [hRegGe k]
    exact barrierValue_le hFeas
  have hObjAtBot : Tendsto (fun k : ℕ ↦
      barrierObj erratumUpperObj erratumLowerObj
        (erratumParamSeq.μ k) (erratumParamSeq.θ k) (erratumParamSeq.τ k) (xSeq k) (ySeq k))
      atTop atBot := by
    have hBound : ∀ k : ℕ,
        barrierObj erratumUpperObj erratumLowerObj
          (erratumParamSeq.μ k) (erratumParamSeq.θ k) (erratumParamSeq.τ k) (xSeq k) (ySeq k) ≤
        6 * ((k : ℝ) + 1) ^ 2 + 1 - 4 * ((k : ℝ) + 1) ^ 3 := by
      intro k
      set t : ℝ := ((k : ℝ) + 1) ^ 4
      set s : ℝ := Real.exp (-t)
      have hsPos : 0 < s := Real.exp_pos _
      have hsLe1 : s ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      have hX0 : xSeq k 0 = s ^ 2 := by simp [xSeq, s, t]
      have hY0 : ySeq k 0 = 1 / s ^ 3 := by simp [ySeq, s, t]
      have hFLe : erratumUpperObj (xSeq k, ySeq k) ≤ 6 * ((k : ℝ) + 1) ^ 2 := by
        simp only [erratumUpperObj, hY0]
        have hs6Pos : 0 < s ^ 6 := by positivity
        have hs6Le1 : s ^ 6 ≤ 1 := pow_le_one₀ hsPos.le hsLe1
        have h1 : 1 + (1 / s ^ 3) ^ 2 ≤ 2 * (1 / s ^ 6) := by
          rw [div_pow, one_pow, ← pow_mul]
          have : 1 ≤ 1 / s ^ 6 := (one_le_div hs6Pos).mpr hs6Le1
          linarith
        have hLog1 : Real.log (1 + (1 / s ^ 3) ^ 2) ≤ Real.log (2 * (1 / s ^ 6)) :=
          Real.log_le_log (by linarith [sq_nonneg (1 / s ^ 3)]) h1
        have hLogSplit : Real.log (2 * (1 / s ^ 6)) = Real.log 2 + 6 * t := by
          rw [Real.log_mul (by norm_num) (by positivity), one_div, Real.log_inv, Real.log_pow]
          simp only [s, Real.log_exp]
          ring
        have hLog2Le : Real.log 2 ≤ 1 :=
          (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
        have hInnerLe : 1 + Real.log (1 + (1 / s ^ 3) ^ 2) ≤ (3 * ((k : ℝ) + 1) ^ 2) ^ 2 := by
          have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
          have htGe1 : (1 : ℝ) ≤ t := one_le_pow₀ hk1
          have hSqId : (3 * ((k : ℝ) + 1) ^ 2) ^ 2 = 9 * t := by
            dsimp only [t]
            ring
          linarith
        have hArgPos : 0 < 1 + Real.log (1 + (1 / s ^ 3) ^ 2) := by
          have : 0 ≤ Real.log (1 + (1 / s ^ 3) ^ 2) :=
            Real.log_nonneg (by linarith [sq_nonneg (1 / s ^ 3)])
          linarith
        have hSqrtLe : Real.sqrt (1 + Real.log (1 + (1 / s ^ 3) ^ 2)) ≤ 3 * ((k : ℝ) + 1) ^ 2 := by
          rw [Real.sqrt_le_iff]
          exact ⟨by positivity, hInnerLe⟩
        have hTwo : (2 : ℝ) * Real.log (Real.sqrt (1 + Real.log (1 + (1 / s ^ 3) ^ 2))) =
            ((2 : ℕ) : ℝ) * Real.log (Real.sqrt (1 + Real.log (1 + (1 / s ^ 3) ^ 2))) := by
          norm_num
        have hLogSqrt : Real.log (1 + Real.log (1 + (1 / s ^ 3) ^ 2)) =
            2 * Real.log (Real.sqrt (1 + Real.log (1 + (1 / s ^ 3) ^ 2))) := by
          rw [hTwo, ← Real.log_pow, Real.sq_sqrt hArgPos.le]
        have hLogBound : Real.log (Real.sqrt (1 + Real.log (1 + (1 / s ^ 3) ^ 2))) ≤
            Real.sqrt (1 + Real.log (1 + (1 / s ^ 3) ^ 2)) :=
          (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hArgPos)).trans (by linarith)
        linarith
      have hQuadLe : (erratumParamSeq.θ k / 2) * ‖ySeq k‖ ^ 2 ≤ 1 := by
        rw [norm_sq_fin1, hY0]
        have hTheta : erratumParamSeq.θ k = s ^ 8 := by simp [erratumParamSeq, s, t]
        rw [hTheta]
        have hId : (s ^ 8 / 2) * (1 / s ^ 3) ^ 2 = s ^ 2 / 2 := by
          field_simp
        rw [hId]
        have hs2Le1 : s ^ 2 ≤ 1 := pow_le_one₀ hsPos.le hsLe1
        linarith
      have hfVal : erratumLowerObj (xSeq k, ySeq k) = -(1 / s ^ 4) := by
        simp only [erratumLowerObj, hX0, hY0]
        field_simp
        ring
      have hSlackGe : 1 / s ^ 4 ≤
          regLLValue erratumLowerObj (erratumParamSeq.μ k) (xSeq k) -
            erratumLowerObj (xSeq k, ySeq k) := by
        have hMu2 := erratumParamSeq.μ₂_pos k
        linarith [hRegGe k]
      have hLogSlack : 4 * t ≤
          Real.log (regLLValue erratumLowerObj (erratumParamSeq.μ k) (xSeq k) -
            erratumLowerObj (xSeq k, ySeq k)) := by
        have h1 : Real.log (1 / s ^ 4) ≤
            Real.log (regLLValue erratumLowerObj (erratumParamSeq.μ k) (xSeq k) -
              erratumLowerObj (xSeq k, ySeq k)) :=
          Real.log_le_log (by positivity) hSlackGe
        have h2 : Real.log (1 / s ^ 4) = 4 * t := by
          rw [one_div, Real.log_inv, Real.log_pow]
          simp only [s, Real.log_exp]
          ring
        linarith
      have hTauMul : 4 * ((k : ℝ) + 1) ^ 3 ≤
          erratumParamSeq.τ k *
            Real.log (regLLValue erratumLowerObj (erratumParamSeq.μ k) (xSeq k) -
              erratumLowerObj (xSeq k, ySeq k)) := by
        have hTauPos := erratumParamSeq.τ_pos k
        have h1 := mul_le_mul_of_nonneg_left hLogSlack hTauPos.le
        have hTauEq : erratumParamSeq.τ k * (4 * t) = 4 * ((k : ℝ) + 1) ^ 3 := by
          dsimp only [erratumParamSeq, t]
          field_simp
        linarith
      rw [barrierObj_def]
      linarith
    have hPolyAtBot : Tendsto
        (fun k : ℕ ↦ 6 * ((k : ℝ) + 1) ^ 2 + 1 - 4 * ((k : ℝ) + 1) ^ 3) atTop atBot := by
      have hDom : ∀ k : ℕ,
          6 * ((k : ℝ) + 1) ^ 2 + 1 - 4 * ((k : ℝ) + 1) ^ 3 ≤
            100 - ((k : ℝ) + 1) := by
        intro k
        have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        by_cases hk2 : (k : ℝ) + 1 ≤ 3
        · nlinarith [sq_nonneg ((k : ℝ) + 1)]
        · push Not at hk2
          nlinarith [sq_nonneg ((k : ℝ) + 1)]
      have hNegSeq : Tendsto (fun k : ℕ ↦ -((k : ℝ) + 1)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hLin : Tendsto (fun k : ℕ ↦ (100 : ℝ) - ((k : ℝ) + 1)) atTop atBot := by
        simpa [sub_eq_add_neg, add_comm] using
          tendsto_atBot_add_const_left atTop (100 : ℝ) hNegSeq
      exact tendsto_atBot_mono hDom hLin
    exact tendsto_atBot_mono hBound hPolyAtBot
  have hCoeBot : Tendsto (fun k : ℕ ↦
      (barrierObj erratumUpperObj erratumLowerObj
        (erratumParamSeq.μ k) (erratumParamSeq.θ k) (erratumParamSeq.τ k)
        (xSeq k) (ySeq k) : EReal)) atTop (𝓝 ⊥) :=
    EReal.tendsto_coe_atBot.comp hObjAtBot
  have hSeqBot : Tendsto (fun k : ℕ ↦
      addIndicatorEReal erratumConstraintSet
        (barrierValue erratumUpperObj erratumLowerObj
          (erratumParamSeq.μ k) (erratumParamSeq.θ k) (erratumParamSeq.τ k)) (xSeq k))
      atTop (𝓝 ⊥) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hCoeBot
      (fun _ ↦ bot_le) (fun k ↦ ?_)
    rw [addIndicatorEReal_of_mem (hxMem k)]
    exact hUpperReal k
  have hInfBot : Tendsto (fun k : ℕ ↦
      ⨅ x ∈ erratumConstraintSet,
        barrierValue erratumUpperObj erratumLowerObj
          (erratumParamSeq.μ k) (erratumParamSeq.θ k) (erratumParamSeq.τ k) x)
      atTop (𝓝 ⊥) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hCoeBot
      (fun _ ↦ bot_le) (fun k ↦ ?_)
    exact (biInf_le (fun x ↦ barrierValue erratumUpperObj erratumLowerObj
      (erratumParamSeq.μ k) (erratumParamSeq.θ k) (erratumParamSeq.τ k) x)
      (hxMem k)).trans (hUpperReal k)
  refine ⟨hxTendsto, hxMem, ?_, hInfBot⟩
  rw [hSeqBot.liminf_eq]
  have h0Mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ erratumConstraintSet := by
    rw [erratumConstraintSet]
    exact Metric.mem_closedBall_self zero_le_one
  rw [addIndicatorEReal_of_mem h0Mem, erratum_bilevelValue_zero]
  exact EReal.bot_lt_coe 0

end ErratumCounterexample

end Papers.arxiv_2106_07991
