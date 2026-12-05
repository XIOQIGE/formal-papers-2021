module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismail T. Huseynov, Nazim I. Mahmudov,
   "Perturbation theory and linear partial differential equations with delay", arXiv:2110.12515,
   https://arxiv.org/abs/2110.12515. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_12515.Defs
public import Papers.arxiv_2110_12515.SineBasisHeat
public import Papers.arxiv_2110_12515.FundamentalSolution
public import Papers.arxiv_2110_12515.FundamentalSolutionLaplace

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Application: One-Dimensional Delayed Heat Equation (Section 5)

This module formalizes the application of the delayed Dyson–Phillips framework to the
one-dimensional Dirichlet delayed heat equation on $X = L^2([0, \pi], \mathbb{R})$ in Section 5
of Huseynov and Mahmudov (`arXiv:2110.12515`), under standard Lean axioms:
- **Delayed reaction operator and commutation**: `heatDelayOp`, `heatDelayOp_hasSum`, and
  `commute_heatSemigroup1D_heatDelayOp`.
- **Fundamental solution spectral expansion**: `heatFundamentalMode`, `heatFundamental_repr`, and
  `heatFundamental_hasSum`.
- **Spectral solution expansions**: `heatSolution_formula2_hasSum` and
  `heatSolution_formula1_hasSum`.
- **Unit-parameter specialization and Fourier sine series**: `remark37_unit_params_formula2`,
  `remark37_unit_params_formula1`, `fourierSineCoeff`,
  `inner_dirichletSineBasis_eq_fourierSineCoeff`, `remark38_fourier_coeff_eq`,
  `remark38_fourier_series_formula2`, and `remark38_fourier_series_formula1`.
- **Non-vacuity witness**: `delayedHeat_nonvacuity`, exhibiting a non-degenerate realization of
  the delayed heat semigroup, generator, and fundamental solution on $L^2([0, \pi], \mathbb{R})$.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology NNReal InnerProductSpace

namespace Papers.arxiv_2110_12515

/-! ## Private Continuity and Interval-Integrability Helpers -/

/-- For `0 < τ` and any `t : ℝ`, there exists `N : ℕ` with `t ≤ (N + 1) * τ`. -/
private theorem exists_nat_le_succ_mul {τ : ℝ} (hτ : 0 < τ) (t : ℝ) :
    ∃ N : ℕ, t ≤ ((N + 1 : ℕ) : ℝ) * τ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (t / τ)
  have h1 : t < (N : ℝ) * τ := (div_lt_iff₀ hτ).mp hN
  have h2 : (N : ℝ) * τ ≤ ((N + 1 : ℕ) : ℝ) * τ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ N) hτ.le
  exact ⟨N, by linarith⟩

/-- Joint continuity of `(r, y) ↦ dysonSeries T A₁ τ r y` on `[0, ∞) × X`. -/
private theorem continuousOn_dysonSeries_apply_prod
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ : ℝ} (hτ : 0 < τ) :
    ContinuousOn (fun p : ℝ × X => dysonSeries T A₁ τ p.1 p.2)
      (Set.Ici (0 : ℝ) ×ˢ Set.univ) := by
  obtain ⟨ω, M, hb⟩ := T.existsGrowthBound
  have hM0 : 0 ≤ M := le_trans zero_le_one hb.one_le
  set α : ℝ := ω + M * ‖A₁‖ * Real.exp (-ω * τ)
  intro ⟨r₀, y₀⟩ hp₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set R : ℝ := r₀ + 1
  have hr₀ : 0 ≤ r₀ := hp₀.1
  set C : ℝ := M * Real.exp (max α 0 * R) + 1
  have hC_pos : 0 < C := by positivity
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.continuousWithinAt_iff.mp (continuousOn_dysonSeries_apply T A₁ hτ y₀ r₀ hr₀)
      (ε / 2) (half_pos hε)
  set δ₂ : ℝ := ε / (2 * C)
  refine ⟨min (min δ₁ δ₂) 1,
    lt_min (lt_min hδ₁_pos (div_pos hε (by positivity))) zero_lt_one,
    fun ⟨r, y⟩ hp hdist => ?_⟩
  have hdr : dist r r₀ < min (min δ₁ δ₂) 1 := lt_of_le_of_lt (le_max_left _ _) hdist
  have hdy : dist y y₀ < min (min δ₁ δ₂) 1 := lt_of_le_of_lt (le_max_right _ _) hdist
  have hr_ge : 0 ≤ r := hp.1
  have hr_le_R : r ≤ R := by
    have h1 : |r - r₀| < 1 := by
      simpa [Real.dist_eq] using lt_of_lt_of_le hdr (min_le_right _ _)
    linarith [(abs_lt.mp h1).2]
  have hnorm_le : ‖dysonSeries T A₁ τ r‖ ≤ C := by
    have h1 := norm_dysonSeries_le_exp T A₁ hτ hb hr_ge
    have hexp : Real.exp (α * r) ≤ Real.exp (max α 0 * R) :=
      Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_max_left α 0) hr_ge).trans
        (mul_le_mul_of_nonneg_left hr_le_R (le_max_right α 0)))
    have h2 : M * Real.exp (α * r) ≤ M * Real.exp (max α 0 * R) :=
      mul_le_mul_of_nonneg_left hexp hM0
    linarith
  have hterm1 : dist (dysonSeries T A₁ τ r y) (dysonSeries T A₁ τ r y₀) < ε / 2 := by
    rw [dist_eq_norm, ← map_sub]
    calc ‖dysonSeries T A₁ τ r (y - y₀)‖
        ≤ ‖dysonSeries T A₁ τ r‖ * ‖y - y₀‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * dist y y₀ := by
          rw [dist_eq_norm]
          exact mul_le_mul_of_nonneg_right hnorm_le (norm_nonneg _)
      _ < C * δ₂ := mul_lt_mul_of_pos_left
          (lt_of_lt_of_le hdy (le_trans (min_le_left _ _) (min_le_right _ _))) hC_pos
      _ = ε / 2 := by
          simp only [δ₂]
          field_simp [hC_pos.ne']
  have hterm2 : dist (dysonSeries T A₁ τ r y₀) (dysonSeries T A₁ τ r₀ y₀) < ε / 2 :=
    hδ₁ hr_ge (lt_of_lt_of_le hdr (le_trans (min_le_left _ _) (min_le_left _ _)))
  calc dist (dysonSeries T A₁ τ r y) (dysonSeries T A₁ τ r₀ y₀)
      ≤ dist (dysonSeries T A₁ τ r y) (dysonSeries T A₁ τ r y₀) +
          dist (dysonSeries T A₁ τ r y₀) (dysonSeries T A₁ τ r₀ y₀) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hterm1 hterm2
    _ = ε := add_halves ε

/-- A function vanishing on `(a, b]` (with `a ≤ b`) is interval-integrable on `a..b`. -/
private theorem intervalIntegrable_of_eq_zero_Ioc
    {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {a b : ℝ} (hab : a ≤ b) (h0 : ∀ s ∈ Set.Ioc a b, f s = 0) :
    IntervalIntegrable f volume a b := by
  refine (intervalIntegrable_const (c := (0 : E))).congr_ae ?_
  rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le hab]
  exact Filter.Eventually.of_forall fun s hs => (h0 s hs).symm

/-- For `a ≤ b` and `f` continuous on `[a, b]`, the delayed convolution integrand
`s ↦ dysonSeries T A₁ τ (c - s) (f s)` is interval-integrable on `a..b` for every `c : ℝ`. -/
private theorem intervalIntegrable_dysonSeries_sub
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ a b : ℝ} (hτ : 0 < τ) (hab : a ≤ b) (c : ℝ) {f : ℝ → X}
    (hf : ContinuousOn f (Set.Icc a b)) :
    IntervalIntegrable (fun s => dysonSeries T A₁ τ (c - s) (f s)) volume a b := by
  have hcont_sub : ∀ {u v : ℝ}, u ≤ v → Set.Icc u v ⊆ Set.Icc a b → v ≤ c →
      IntervalIntegrable (fun s => dysonSeries T A₁ τ (c - s) (f s)) volume u v := by
    intro u v huv hsub hvc
    have hcomp : ContinuousOn (fun s => dysonSeries T A₁ τ (c - s) (f s)) (Set.Icc u v) :=
      (continuousOn_dysonSeries_apply_prod T A₁ hτ).comp
        ((continuousOn_const.sub continuousOn_id).prodMk (hf.mono hsub))
        fun s hs => ⟨sub_nonneg.mpr (le_trans hs.2 hvc), trivial⟩
    exact hcomp.intervalIntegrable_of_Icc huv
  by_cases hbc : b ≤ c
  · exact hcont_sub hab Subset.rfl hbc
  · push Not at hbc
    by_cases hca : c ≤ a
    · exact intervalIntegrable_of_eq_zero_Ioc hab fun s hs => by
        rw [dysonSeries_of_neg T A₁ τ (by linarith [hs.1]), zero_apply]
    · push Not at hca
      have h1 : IntervalIntegrable (fun s => dysonSeries T A₁ τ (c - s) (f s)) volume a c :=
        hcont_sub hca.le (Set.Icc_subset_Icc_right hbc.le) le_rfl
      have h2 : IntervalIntegrable (fun s => dysonSeries T A₁ τ (c - s) (f s)) volume c b :=
        intervalIntegrable_of_eq_zero_Ioc hbc.le fun s hs => by
          rw [dysonSeries_of_neg T A₁ τ (by linarith [hs.1]), zero_apply]
      exact h1.trans h2

/-- When `t < 0`, `s ↦ dysonSeries T A₁ τ (t - s) (ψ s)` vanishes on `uIoc 0 t` and is
interval-integrable on `0..t`. -/
private theorem intervalIntegrable_dysonSeries_sub_of_neg
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    (τ : ℝ) {t : ℝ} (ht : t < 0) (ψ : ℝ → X) :
    IntervalIntegrable (fun s => dysonSeries T A₁ τ (t - s) (ψ s)) volume 0 t := by
  exact (intervalIntegrable_of_eq_zero_Ioc ht.le fun s hs => by
    rw [dysonSeries_of_neg T A₁ τ (by linarith [hs.1]), zero_apply]).symm

/-! ## 1. Delayed Reaction Operator and Commutation -/

/-- The bounded linear delayed reaction operator $A_1 u = b u$ on `heatSpace`. -/
def heatDelayOp (b : ℝ) : heatSpace →L[ℝ] heatSpace :=
  b • ContinuousLinearMap.id ℝ heatSpace

/-- Unfolding lemma for `heatDelayOp`. -/
theorem heatDelayOp_def (b : ℝ) :
    heatDelayOp b = b • ContinuousLinearMap.id ℝ heatSpace := by rfl

/-- Pointwise evaluation of `heatDelayOp`. -/
@[simp]
theorem heatDelayOp_apply (b : ℝ) (u : heatSpace) :
    heatDelayOp b u = b • u := by
  rw [heatDelayOp_def]
  rfl

/-- Iterated action of `heatDelayOp b`: `(heatDelayOp b ^ k) u = b ^ k • u`. -/
theorem heatDelayOp_pow_apply (b : ℝ) (k : ℕ) (u : heatSpace) :
    (heatDelayOp b ^ k) u = b ^ k • u := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, heatDelayOp_apply, smul_smul, pow_succ']

/-- Spectral series representation of the delayed reaction operator $A_1 u = b u$ in the
Dirichlet sine orthonormal basis. -/
theorem heatDelayOp_hasSum (b : ℝ) (u : heatSpace) :
    HasSum
      (fun n : ℕ => (b * ⟪u, dirichletSineBasis n⟫_ℝ) • dirichletSineBasis n)
      (heatDelayOp b u) := by
  refine (dirichletSineBasis.hasSum_repr (heatDelayOp b u)).congr_fun fun n => ?_
  rw [heatDelayOp_apply, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    dirichletSineBasis_repr_eq_inner]

/-- The 1D Dirichlet heat semigroup commutes with the scalar delayed reaction operator `A₁ = b I`
for every `t ≥ 0`. -/
theorem commute_heatSemigroup1D_heatDelayOp (a b : ℝ) :
    ∀ t ≥ 0, Commute ((heatSemigroup1D a).realOperator t) (heatDelayOp b) := by
  intro t _
  refine ContinuousLinearMap.ext fun u => ?_
  simp only [mul_apply_eq_comp, heatDelayOp_apply, map_smul]

/-! ## 2. Fundamental Solution of the Delayed 1D Heat Equation -/

/-- The `n`-th spectral mode kernel
$\exp(-a^2 (n+1)^2 t) \exp_\tau(b \exp(a^2 (n+1)^2 \tau) t)$ for $t \ge 0$ (and `0` for $t < 0$)
of the delayed 1D Dirichlet heat equation. -/
def heatFundamentalMode (a b τ : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  if t < 0 then 0
  else Real.exp (-(a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * t)) *
    pureDelayedExpScaled τ (b * Real.exp (a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * τ)) t

/-- Unfolding lemma for `heatFundamentalMode`. -/
theorem heatFundamentalMode_def (a b τ : ℝ) (n : ℕ) (t : ℝ) :
    heatFundamentalMode a b τ n t =
      if t < 0 then 0
      else Real.exp (-(a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * t)) *
        pureDelayedExpScaled τ (b * Real.exp (a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * τ)) t := by rfl

/-- `heatFundamentalMode` vanishes for `t < 0`. -/
@[simp]
theorem heatFundamentalMode_of_neg {a b τ : ℝ} {n : ℕ} {t : ℝ} (ht : t < 0) :
    heatFundamentalMode a b τ n t = 0 := by
  rw [heatFundamentalMode_def, ite_eq_left_iff.mpr fun h => absurd ht h]

/-- Evaluation of `heatFundamentalMode` for `t ≥ 0`. -/
theorem heatFundamentalMode_of_nonneg {a b τ : ℝ} {n : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    heatFundamentalMode a b τ n t =
      Real.exp (-(a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * t)) *
        pureDelayedExpScaled τ (b * Real.exp (a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * τ)) t := by
  rw [heatFundamentalMode_def, ite_eq_right_iff.mpr fun h => absurd h (not_lt.mpr ht)]

/-- For every `t : ℝ`, `heatFundamentalMode` equals the product of the heat decay factor and the
scaled pure delayed exponential (since `pureDelayedExpScaled` vanishes for `t < 0`). -/
theorem heatFundamentalMode_eq_exp_mul (a b τ : ℝ) (n : ℕ) (t : ℝ) :
    heatFundamentalMode a b τ n t =
      Real.exp (-(a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * t)) *
        pureDelayedExpScaled τ (b * Real.exp (a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * τ)) t := by
  by_cases ht : t < 0
  · rw [heatFundamentalMode_of_neg ht, pureDelayedExpScaled_of_neg ht, mul_zero]
  · exact heatFundamentalMode_of_nonneg (not_lt.mp ht)

/-- Spectral coefficient formula for the fundamental solution of the delayed 1D heat equation:
for `0 < τ` and all `t : ℝ`, `⟪S(t; τ) u, u_n⟫ = heatFundamentalMode a b τ n t * ⟪u, u_n⟫`. -/
theorem heatFundamental_repr (a b : ℝ) {τ : ℝ} (hτ : 0 < τ) (t : ℝ) (u : heatSpace) (n : ℕ) :
    ⟪dysonSeries (heatSemigroup1D a) (heatDelayOp b) τ t u, dirichletSineBasis n⟫_ℝ =
      heatFundamentalMode a b τ n t * ⟪u, dirichletSineBasis n⟫_ℝ := by
  by_cases ht : t < 0
  · rw [dysonSeries_of_neg _ _ _ ht, zero_apply, inner_zero_left,
      heatFundamentalMode_of_neg ht, zero_mul]
  · push Not at ht
    obtain ⟨N, hN⟩ := exists_nat_le_succ_mul hτ t
    rw [dysonSeries_eq_sum (heatSemigroup1D a) (heatDelayOp b) hτ ht hN,
      FunLike.coe_sum, Finset.sum_apply, sum_inner,
      heatFundamentalMode_of_nonneg ht, pureDelayedExpScaled_eq_sum hτ ht hN,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [dysonTerm_of_commute (heatSemigroup1D a) (heatDelayOp b)
      (commute_heatSemigroup1D_heatDelayOp a b) hτ k t]
    by_cases hk : (k : ℝ) * τ ≤ t
    · simp only [delayIndicator_of_le hk, mul_one]
      rw [smul_apply, mul_apply_eq_comp, heatDelayOp_pow_apply, inner_smul_left, inner_smul_left,
        conj_trivial, conj_trivial, ← dirichletSineBasis_repr_eq_inner,
        heatSemigroup1D_repr_apply a (sub_nonneg.mpr hk) u n, dirichletSineBasis_repr_eq_inner]
      have hexp :
          Real.exp (-(a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * t)) *
              (b * Real.exp (a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * τ)) ^ k =
            b ^ k * Real.exp (-(a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * (t - (k : ℝ) * τ))) := by
        rw [mul_pow, ← Real.exp_nat_mul]
        calc Real.exp (-(a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * t)) *
                (b ^ k * Real.exp ((k : ℝ) * (a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * τ)))
            = b ^ k * (Real.exp (-(a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * t)) *
                Real.exp ((k : ℝ) * (a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * τ))) := by ring
          _ = b ^ k * Real.exp (-(a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * (t - (k : ℝ) * τ))) := by
              rw [← Real.exp_add]; congr 2; ring
      calc ((t - (k : ℝ) * τ) ^ k / (k.factorial : ℝ)) *
              (b ^ k * (Real.exp (-(a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * (t - (k : ℝ) * τ))) *
                ⟪u, dirichletSineBasis n⟫_ℝ))
          = (b ^ k * Real.exp (-(a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * (t - (k : ℝ) * τ)))) *
              ((t - (k : ℝ) * τ) ^ k / (k.factorial : ℝ)) * ⟪u, dirichletSineBasis n⟫_ℝ := by ring
        _ = (Real.exp (-(a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * t)) *
              (b * Real.exp (a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * τ)) ^ k) *
              ((t - (k : ℝ) * τ) ^ k / (k.factorial : ℝ)) * ⟪u, dirichletSineBasis n⟫_ℝ := by
            rw [hexp]
        _ = Real.exp (-(a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * t)) *
              ((b * Real.exp (a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * τ)) ^ k *
                ((t - (k : ℝ) * τ) ^ k / (k.factorial : ℝ))) * ⟪u, dirichletSineBasis n⟫_ℝ := by
            ring
    · push Not at hk
      simp [delayIndicator_of_lt hk]

/-- Spectral series representation of the fundamental solution of the 1D delayed heat equation
for `0 < τ` and `t ≥ 0`. -/
theorem heatFundamental_hasSum (a b : ℝ) {τ t : ℝ} (hτ : 0 < τ) (ht : 0 ≤ t) (u : heatSpace) :
    HasSum
      (fun n : ℕ =>
        (Real.exp (-(a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * t)) *
          pureDelayedExpScaled τ (b * Real.exp (a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * τ)) t *
          ⟪u, dirichletSineBasis n⟫_ℝ) • dirichletSineBasis n)
      (dysonSeries (heatSemigroup1D a) (heatDelayOp b) τ t u) := by
  refine (dirichletSineBasis.hasSum_repr
    (dysonSeries (heatSemigroup1D a) (heatDelayOp b) τ t u)).congr_fun fun n => ?_
  rw [dirichletSineBasis_repr_eq_inner, heatFundamental_repr a b hτ t u n,
    heatFundamentalMode_of_nonneg ht]

/-! ## 3. Spectral Expansions of the Solution Formulas -/

/-- Totalized evaluation of the 1D Dirichlet heat generator `(heatSemigroup1D a).generator` on
`heatSpace` (matching the generator on `(heatSemigroup1D a).domain` and returning `0` outside).
-/
def heatGeneratorApply (a : ℝ) (u : heatSpace) : heatSpace :=
  let _ := Classical.propDecidable (u ∈ (heatSemigroup1D a).domain)
  if hu : u ∈ (heatSemigroup1D a).domain then
    (heatSemigroup1D a).generator ⟨u, by rw [(heatSemigroup1D a).generator_domain]; exact hu⟩
  else 0

/-- On `(heatSemigroup1D a).domain`, `heatGeneratorApply a u` equals the infinitesimal generator. -/
theorem heatGeneratorApply_of_mem (a : ℝ) {u : heatSpace} (hu : u ∈ (heatSemigroup1D a).domain) :
    heatGeneratorApply a u =
      (heatSemigroup1D a).generator
        ⟨u, by rw [(heatSemigroup1D a).generator_domain]; exact hu⟩ := by
  simp [heatGeneratorApply, hu]

/-- Outside `(heatSemigroup1D a).domain`, `heatGeneratorApply a u` returns `0`. -/
theorem heatGeneratorApply_of_notMem (a : ℝ) {u : heatSpace}
    (hu : u ∉ (heatSemigroup1D a).domain) :
    heatGeneratorApply a u = 0 := by
  simp [heatGeneratorApply, hu]

/-- Spectral inner product of `heatGeneratorApply a u` for `u ∈ (heatSemigroup1D a).domain`. -/
theorem inner_heatGeneratorApply (a : ℝ) {u : heatSpace} (hu : u ∈ (heatSemigroup1D a).domain)
    (n : ℕ) :
    ⟪heatGeneratorApply a u, dirichletSineBasis n⟫_ℝ =
      -(a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) * ⟪u, dirichletSineBasis n⟫_ℝ := by
  rw [heatGeneratorApply_of_mem a hu, ← dirichletSineBasis_repr_eq_inner,
    heatSemigroup1D_generator_repr a ⟨u, hu⟩ n, dirichletSineBasis_repr_eq_inner]

/-- Pulling `⟪·, dirichletSineBasis n⟫_ℝ` inside an interval integral. -/
private theorem inner_intervalIntegral_dirichletSineBasis {f : ℝ → heatSpace} {u v : ℝ}
    (hf : IntervalIntegrable f volume u v) (n : ℕ) :
    ⟪∫ s in u..v, f s, dirichletSineBasis n⟫_ℝ =
      ∫ s in u..v, ⟪f s, dirichletSineBasis n⟫_ℝ := by
  rw [real_inner_comm]
  change (innerSL ℝ (dirichletSineBasis n)) (∫ s in u..v, f s) = _
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm (innerSL ℝ (dirichletSineBasis n)) hf]
  refine intervalIntegral.integral_congr fun s _ => ?_
  change ⟪dirichletSineBasis n, f s⟫_ℝ = ⟪f s, dirichletSineBasis n⟫_ℝ
  exact real_inner_comm _ _

/-- Spectral inner-product formula for the second variation-of-constants solution expression. -/
private theorem inner_heatSolution_formula2 (a b : ℝ) {τ t : ℝ} (hτ : 0 < τ) (ht : 0 ≤ t)
    {φ ψ : ℝ → heatSpace} (hφ : ContinuousOn φ (Set.Icc (-τ) 0))
    (hψ : ContinuousOn ψ (Set.Icc 0 t)) (n : ℕ) :
    ⟪dysonSeries (heatSemigroup1D a) (heatDelayOp b) τ t (φ 0) +
        (∫ s in (-τ)..(0 : ℝ),
          dysonSeries (heatSemigroup1D a) (heatDelayOp b) τ (t - τ - s) (heatDelayOp b (φ s))) +
        (∫ s in (0 : ℝ)..t,
          dysonSeries (heatSemigroup1D a) (heatDelayOp b) τ (t - s) (ψ s)),
      dirichletSineBasis n⟫_ℝ =
      Real.exp (-(a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * t)) *
          pureDelayedExpScaled τ (b * Real.exp (a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * τ)) t *
          ⟪φ 0, dirichletSineBasis n⟫_ℝ +
        b * (∫ s in (-τ)..(0 : ℝ),
          heatFundamentalMode a b τ n (t - τ - s) * ⟪φ s, dirichletSineBasis n⟫_ℝ) +
        (∫ s in (0 : ℝ)..t,
          heatFundamentalMode a b τ n (t - s) * ⟪ψ s, dirichletSineBasis n⟫_ℝ) := by
  have hint1 : IntervalIntegrable
      (fun s => dysonSeries (heatSemigroup1D a) (heatDelayOp b) τ (t - τ - s)
        (heatDelayOp b (φ s)))
      volume (-τ) 0 :=
    intervalIntegrable_dysonSeries_sub (heatSemigroup1D a) (heatDelayOp b) hτ
      (by linarith) (t - τ) ((heatDelayOp b).continuous.comp_continuousOn hφ)
  have hint2 : IntervalIntegrable
      (fun s => dysonSeries (heatSemigroup1D a) (heatDelayOp b) τ (t - s) (ψ s))
      volume 0 t :=
    intervalIntegrable_dysonSeries_sub (heatSemigroup1D a) (heatDelayOp b) hτ ht t hψ
  rw [inner_add_left, inner_add_left,
    heatFundamental_repr a b hτ t (φ 0) n, heatFundamentalMode_of_nonneg ht,
    inner_intervalIntegral_dirichletSineBasis hint1 n,
    inner_intervalIntegral_dirichletSineBasis hint2 n]
  congr 1
  · congr 1
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [heatFundamental_repr a b hτ (t - τ - s) (heatDelayOp b (φ s)) n,
      heatDelayOp_apply, inner_smul_left, conj_trivial]
    ring
  · refine intervalIntegral.integral_congr fun s _ => ?_
    exact heatFundamental_repr a b hτ (t - s) (ψ s) n

/-- Spectral expansion of the second solution formula for the 1D delayed heat equation for
`0 < τ` and `t ≥ 0`. -/
theorem heatSolution_formula2_hasSum (a b : ℝ) {τ t : ℝ} (hτ : 0 < τ) (ht : 0 ≤ t)
    {φ ψ : ℝ → heatSpace} (hφ : ContinuousOn φ (Set.Icc (-τ) 0))
    (hψ : ContinuousOn ψ (Set.Icc 0 t)) :
    HasSum
      (fun n : ℕ =>
        (Real.exp (-(a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * t)) *
            pureDelayedExpScaled τ (b * Real.exp (a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * τ)) t *
            ⟪φ 0, dirichletSineBasis n⟫_ℝ +
          b * (∫ s in (-τ)..(0 : ℝ),
            heatFundamentalMode a b τ n (t - τ - s) * ⟪φ s, dirichletSineBasis n⟫_ℝ) +
          (∫ s in (0 : ℝ)..t,
            heatFundamentalMode a b τ n (t - s) * ⟪ψ s, dirichletSineBasis n⟫_ℝ)) •
        dirichletSineBasis n)
      (dysonSeries (heatSemigroup1D a) (heatDelayOp b) τ t (φ 0) +
        (∫ s in (-τ)..(0 : ℝ),
          dysonSeries (heatSemigroup1D a) (heatDelayOp b) τ (t - τ - s) (heatDelayOp b (φ s))) +
        (∫ s in (0 : ℝ)..t,
          dysonSeries (heatSemigroup1D a) (heatDelayOp b) τ (t - s) (ψ s))) := by
  refine (dirichletSineBasis.hasSum_repr _).congr_fun fun n => ?_
  rw [dirichletSineBasis_repr_eq_inner, inner_heatSolution_formula2 a b hτ ht hφ hψ n]

/-- Spectral inner-product formula for the first variation-of-constants solution expression
for all `t ≥ -τ`. -/
private theorem inner_heatSolution_formula1 (a b : ℝ) {τ t : ℝ} (hτ : 0 < τ) (ht : -τ ≤ t)
    {φ φ' ψ : ℝ → heatSpace}
    (hφ_dom : ∀ s ∈ Set.Icc (-τ) 0, φ s ∈ (heatSemigroup1D a).domain)
    (hφ_cont : ContinuousOn (fun s => φ' s - heatGeneratorApply a (φ s)) (Set.Icc (-τ) 0))
    (hψ : ContinuousOn ψ (Set.Icc 0 (max t 0))) (n : ℕ) :
    ⟪dysonSeries (heatSemigroup1D a) (heatDelayOp b) τ (t + τ) (φ (-τ)) +
        (∫ s in (-τ)..(0 : ℝ),
          dysonSeries (heatSemigroup1D a) (heatDelayOp b) τ (t - s)
            (φ' s - heatGeneratorApply a (φ s))) +
        (∫ s in (0 : ℝ)..t,
          dysonSeries (heatSemigroup1D a) (heatDelayOp b) τ (t - s) (ψ s)),
      dirichletSineBasis n⟫_ℝ =
      Real.exp (-(a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * (t + τ))) *
          pureDelayedExpScaled τ (b * Real.exp (a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * τ)) (t + τ) *
          ⟪φ (-τ), dirichletSineBasis n⟫_ℝ +
        (∫ s in (-τ)..(0 : ℝ),
          heatFundamentalMode a b τ n (t - s) *
            ⟪φ' s + (a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) • φ s, dirichletSineBasis n⟫_ℝ) +
        (∫ s in (0 : ℝ)..t,
          heatFundamentalMode a b τ n (t - s) * ⟪ψ s, dirichletSineBasis n⟫_ℝ) := by
  have hint1 : IntervalIntegrable
      (fun s => dysonSeries (heatSemigroup1D a) (heatDelayOp b) τ (t - s)
        (φ' s - heatGeneratorApply a (φ s)))
      volume (-τ) 0 :=
    intervalIntegrable_dysonSeries_sub (heatSemigroup1D a) (heatDelayOp b) hτ
      (by linarith) t hφ_cont
  have hint2 : IntervalIntegrable
      (fun s => dysonSeries (heatSemigroup1D a) (heatDelayOp b) τ (t - s) (ψ s))
      volume 0 t := by
    by_cases ht0 : 0 ≤ t
    · have hψ' : ContinuousOn ψ (Set.Icc 0 t) := by simpa [max_eq_left ht0] using hψ
      exact intervalIntegrable_dysonSeries_sub (heatSemigroup1D a) (heatDelayOp b) hτ ht0 t hψ'
    · push Not at ht0
      exact intervalIntegrable_dysonSeries_sub_of_neg (heatSemigroup1D a) (heatDelayOp b) τ ht0 ψ
  rw [inner_add_left, inner_add_left,
    heatFundamental_repr a b hτ (t + τ) (φ (-τ)) n,
    heatFundamentalMode_of_nonneg (by linarith),
    inner_intervalIntegral_dirichletSineBasis hint1 n,
    inner_intervalIntegral_dirichletSineBasis hint2 n]
  congr 1
  · congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le (by linarith : -τ ≤ 0)] at hs
    rw [heatFundamental_repr a b hτ (t - s) (φ' s - heatGeneratorApply a (φ s)) n,
      inner_sub_left, inner_heatGeneratorApply a (hφ_dom s hs) n,
      inner_add_left, inner_smul_left, conj_trivial]
    ring
  · refine intervalIntegral.integral_congr fun s _ => ?_
    exact heatFundamental_repr a b hτ (t - s) (ψ s) n

/-- Spectral expansion of the first solution formula for the 1D delayed heat equation for
`0 < τ` and all `t ≥ -τ`, where `hφ_dom` ensures `φ(s) ∈ D(A₀)` throughout `[-τ, 0]`. -/
theorem heatSolution_formula1_hasSum (a b : ℝ) {τ t : ℝ} (hτ : 0 < τ) (ht : -τ ≤ t)
    {φ φ' ψ : ℝ → heatSpace}
    (hφ_dom : ∀ s ∈ Set.Icc (-τ) 0, φ s ∈ (heatSemigroup1D a).domain)
    (hφ_cont : ContinuousOn (fun s => φ' s - heatGeneratorApply a (φ s)) (Set.Icc (-τ) 0))
    (hψ : ContinuousOn ψ (Set.Icc 0 (max t 0))) :
    HasSum
      (fun n : ℕ =>
        (Real.exp (-(a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * (t + τ))) *
            pureDelayedExpScaled τ (b * Real.exp (a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * τ)) (t + τ) *
            ⟪φ (-τ), dirichletSineBasis n⟫_ℝ +
          (∫ s in (-τ)..(0 : ℝ),
            heatFundamentalMode a b τ n (t - s) *
              ⟪φ' s + (a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) • φ s, dirichletSineBasis n⟫_ℝ) +
          (∫ s in (0 : ℝ)..t,
            heatFundamentalMode a b τ n (t - s) * ⟪ψ s, dirichletSineBasis n⟫_ℝ)) •
        dirichletSineBasis n)
      (dysonSeries (heatSemigroup1D a) (heatDelayOp b) τ (t + τ) (φ (-τ)) +
        (∫ s in (-τ)..(0 : ℝ),
          dysonSeries (heatSemigroup1D a) (heatDelayOp b) τ (t - s)
            (φ' s - heatGeneratorApply a (φ s))) +
        (∫ s in (0 : ℝ)..t,
          dysonSeries (heatSemigroup1D a) (heatDelayOp b) τ (t - s) (ψ s))) := by
  refine (dirichletSineBasis.hasSum_repr _).congr_fun fun n => ?_
  rw [dirichletSineBasis_repr_eq_inner,
    inner_heatSolution_formula1 a b hτ ht hφ_dom hφ_cont hψ n]

/-! ## 4. Unit-Parameter Specialization and Fourier Sine Series -/

/-- Unit-parameter specialization (`a = 1`, `τ = 1`, `b = L`) of the second solution formula
for `t ≥ 0`. -/
theorem remark37_unit_params_formula2 (L : ℝ) {t : ℝ} (ht : 0 ≤ t)
    {φ ψ : ℝ → heatSpace} (hφ : ContinuousOn φ (Set.Icc (-1) 0))
    (hψ : ContinuousOn ψ (Set.Icc 0 t)) :
    HasSum
      (fun n : ℕ =>
        (Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * t)) *
            pureDelayedExpScaled 1 (L * Real.exp (((n + 1 : ℕ) : ℝ) ^ 2)) t *
            ⟪φ 0, dirichletSineBasis n⟫_ℝ +
          L * (∫ s in (-1 : ℝ)..(0 : ℝ),
            heatFundamentalMode 1 L 1 n (t - 1 - s) * ⟪φ s, dirichletSineBasis n⟫_ℝ) +
          (∫ s in (0 : ℝ)..t,
            heatFundamentalMode 1 L 1 n (t - s) * ⟪ψ s, dirichletSineBasis n⟫_ℝ)) •
        dirichletSineBasis n)
      (dysonSeries (heatSemigroup1D 1) (heatDelayOp L) 1 t (φ 0) +
        (∫ s in (-1 : ℝ)..(0 : ℝ),
          dysonSeries (heatSemigroup1D 1) (heatDelayOp L) 1 (t - 1 - s) (heatDelayOp L (φ s))) +
        (∫ s in (0 : ℝ)..t,
          dysonSeries (heatSemigroup1D 1) (heatDelayOp L) 1 (t - s) (ψ s))) := by
  simpa only [one_pow, one_mul, mul_one] using
    heatSolution_formula2_hasSum 1 L zero_lt_one ht hφ hψ

/-- Unit-parameter specialization (`a = 1`, `τ = 1`, `b = L`) of the first solution formula
for `t ≥ -1`. -/
theorem remark37_unit_params_formula1 (L : ℝ) {t : ℝ} (ht : -1 ≤ t)
    {φ φ' ψ : ℝ → heatSpace}
    (hφ_dom : ∀ s ∈ Set.Icc (-1) 0, φ s ∈ (heatSemigroup1D 1).domain)
    (hφ_cont : ContinuousOn (fun s => φ' s - heatGeneratorApply 1 (φ s)) (Set.Icc (-1) 0))
    (hψ : ContinuousOn ψ (Set.Icc 0 (max t 0))) :
    HasSum
      (fun n : ℕ =>
        (Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * (t + 1))) *
            pureDelayedExpScaled 1 (L * Real.exp (((n + 1 : ℕ) : ℝ) ^ 2)) (t + 1) *
            ⟪φ (-1), dirichletSineBasis n⟫_ℝ +
          (∫ s in (-1 : ℝ)..(0 : ℝ),
            heatFundamentalMode 1 L 1 n (t - s) *
              ⟪φ' s + (((n + 1 : ℕ) : ℝ) ^ 2) • φ s, dirichletSineBasis n⟫_ℝ) +
          (∫ s in (0 : ℝ)..t,
            heatFundamentalMode 1 L 1 n (t - s) * ⟪ψ s, dirichletSineBasis n⟫_ℝ)) •
        dirichletSineBasis n)
      (dysonSeries (heatSemigroup1D 1) (heatDelayOp L) 1 (t + 1) (φ (-1)) +
        (∫ s in (-1 : ℝ)..(0 : ℝ),
          dysonSeries (heatSemigroup1D 1) (heatDelayOp L) 1 (t - s)
            (φ' s - heatGeneratorApply 1 (φ s))) +
        (∫ s in (0 : ℝ)..t,
          dysonSeries (heatSemigroup1D 1) (heatDelayOp L) 1 (t - s) (ψ s))) := by
  simpa only [one_pow, one_mul, mul_one] using
    heatSolution_formula1_hasSum 1 L zero_lt_one ht hφ_dom hφ_cont hψ

/-- Positive-part series formula for the unit-delay pure delayed exponential at mode parameter
`b_n = L * exp ((n + 1) ^ 2)` for `t ≥ 0`. -/
theorem remark37_pureDelayedExp_eq_tsum (L : ℝ) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    pureDelayedExpScaled 1 (L * Real.exp (((n + 1 : ℕ) : ℝ) ^ 2)) t =
      ∑' k : ℕ,
        (L * Real.exp (((n + 1 : ℕ) : ℝ) ^ 2)) ^ k *
          (posPart (t - (k : ℝ)) ^ k / (k.factorial : ℝ)) := by
  simpa only [mul_one] using
    pureDelayedExpScaled_eq_tsum_posPart (τ := 1) (c := L * Real.exp (((n + 1 : ℕ) : ℝ) ^ 2))
      zero_lt_one ht

/-- Classical Fourier sine coefficient
$\frac{2}{\pi} \int_0^\pi f(\xi) \sin((n + 1)\xi)\, \mathrm{d}\xi$ of `f : heatSpace`. -/
def fourierSineCoeff (f : heatSpace) (n : ℕ) : ℝ :=
  (2 / Real.pi) * ∫ ξ in (0 : ℝ)..Real.pi, f ξ * Real.sin (((n + 1 : ℕ) : ℝ) * ξ)

/-- Unfolding lemma for `fourierSineCoeff`. -/
theorem fourierSineCoeff_def (f : heatSpace) (n : ℕ) :
    fourierSineCoeff f n =
      (2 / Real.pi) * ∫ ξ in (0 : ℝ)..Real.pi, f ξ * Real.sin (((n + 1 : ℕ) : ℝ) * ξ) := by rfl

/-- Normalization identity `√(π / 2) * (2 / π) = √(2 / π)`. -/
private theorem sqrt_pi_div_two_mul_two_div_pi :
    Real.sqrt (Real.pi / 2) * (2 / Real.pi) = Real.sqrt (2 / Real.pi) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq : (Real.sqrt (Real.pi / 2) * (2 / Real.pi)) ^ 2 = Real.sqrt (2 / Real.pi) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp [hpi.ne']
  have hl : 0 ≤ Real.sqrt (Real.pi / 2) * (2 / Real.pi) := by positivity
  have hr : 0 ≤ Real.sqrt (2 / Real.pi) := Real.sqrt_nonneg _
  nlinarith [sq_nonneg (Real.sqrt (Real.pi / 2) * (2 / Real.pi) - Real.sqrt (2 / Real.pi))]

/-- Normalization identity `√(π / 2) * √(2 / π) = 1`. -/
private theorem sqrt_pi_div_two_mul_sqrt_two_div_pi :
    Real.sqrt (Real.pi / 2) * Real.sqrt (2 / Real.pi) = 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [← Real.sqrt_mul (by positivity)]
  have h1 : Real.pi / 2 * (2 / Real.pi) = 1 := by field_simp [hpi.ne']
  rw [h1, Real.sqrt_one]

/-- Relation between the orthonormal Dirichlet sine inner product and the classical Fourier sine
coefficient: `⟪f, dirichletSineBasis n⟫_ℝ = √(π / 2) * fourierSineCoeff f n`. -/
theorem inner_dirichletSineBasis_eq_fourierSineCoeff (f : heatSpace) (n : ℕ) :
    ⟪f, dirichletSineBasis n⟫_ℝ = Real.sqrt (Real.pi / 2) * fourierSineCoeff f n := by
  rw [inner_eq_integral_dirichletSineBasis, fourierSineCoeff_def, ← mul_assoc,
    sqrt_pi_div_two_mul_two_div_pi, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun ξ _ => ?_
  rw [dirichletSineFun_def]
  ring

/-- `fourierSineCoeff · n` is linear in `f`, scaling `innerSL ℝ (dirichletSineBasis n)` by
`√(2 / π)`. -/
theorem fourierSineCoeff_eq_sqrt_mul_inner (f : heatSpace) (n : ℕ) :
    fourierSineCoeff f n = Real.sqrt (2 / Real.pi) * ⟪f, dirichletSineBasis n⟫_ℝ := by
  rw [inner_dirichletSineBasis_eq_fourierSineCoeff, ← mul_assoc, mul_comm (Real.sqrt (2 / Real.pi)),
    sqrt_pi_div_two_mul_sqrt_two_div_pi, one_mul]

/-- Differentiating `t ↦ fourierSineCoeff (φ t) n` produces `fourierSineCoeff (φ' t) n`. -/
theorem hasDerivAt_fourierSineCoeff {φ : ℝ → heatSpace} {φ' : heatSpace} {t : ℝ}
    (hφ : HasDerivAt φ φ' t) (n : ℕ) :
    HasDerivAt (fun s => fourierSineCoeff (φ s) n) (fourierSineCoeff φ' n) t := by
  have hd := ((innerSL ℝ (dirichletSineBasis n)).hasFDerivAt.comp_hasDerivAt t hφ).const_mul
    (Real.sqrt (2 / Real.pi))
  have hfun : (fun s => Real.sqrt (2 / Real.pi) * ((innerSL ℝ (dirichletSineBasis n)) ∘ φ) s) =
      fun s => fourierSineCoeff (φ s) n := by
    ext s
    rw [fourierSineCoeff_eq_sqrt_mul_inner]
    change Real.sqrt (2 / Real.pi) * ⟪dirichletSineBasis n, φ s⟫_ℝ = _
    rw [real_inner_comm]
  have hval : Real.sqrt (2 / Real.pi) * (innerSL ℝ (dirichletSineBasis n)) φ' =
      fourierSineCoeff φ' n := by
    rw [fourierSineCoeff_eq_sqrt_mul_inner]
    change Real.sqrt (2 / Real.pi) * ⟪dirichletSineBasis n, φ'⟫_ℝ = _
    rw [real_inner_comm]
  rwa [hfun, hval] at hd

/-- Pointwise a.e. identification of `√(π / 2) • dirichletSineBasis n` with
`ξ ↦ sin ((n + 1) * ξ)` on `(0, π]`. -/
theorem coeFn_sqrt_smul_dirichletSineBasis (n : ℕ) :
    (((Real.sqrt (Real.pi / 2) • dirichletSineBasis n : heatSpace) : ℝ → ℝ)) =ᵐ[heatMeasure]
      fun ξ => Real.sin (((n + 1 : ℕ) : ℝ) * ξ) := by
  filter_upwards [Lp.coeFn_smul (Real.sqrt (Real.pi / 2)) (dirichletSineBasis n),
    dirichletSineBasis_apply n ▸ coeFn_dirichletSineLp n] with ξ h1 h2
  rw [h1, Pi.smul_apply, smul_eq_mul, h2, dirichletSineFun_def, ← mul_assoc,
    sqrt_pi_div_two_mul_sqrt_two_div_pi, one_mul]

/-- Pointwise a.e. identification of the `n`-th orthonormal projection
`⟪f, dirichletSineBasis n⟫ • dirichletSineBasis n` with the classical Fourier sine term
`ξ ↦ fourierSineCoeff f n * sin ((n + 1) * ξ)`. -/
theorem remark38_fourier_coeff_eq (f : heatSpace) (n : ℕ) :
    (((⟪f, dirichletSineBasis n⟫_ℝ • dirichletSineBasis n : heatSpace) : ℝ → ℝ)) =ᵐ[heatMeasure]
      fun ξ => fourierSineCoeff f n * Real.sin (((n + 1 : ℕ) : ℝ) * ξ) := by
  rw [inner_dirichletSineBasis_eq_fourierSineCoeff, mul_comm, mul_smul]
  filter_upwards [Lp.coeFn_smul (fourierSineCoeff f n)
      (Real.sqrt (Real.pi / 2) • dirichletSineBasis n),
    coeFn_sqrt_smul_dirichletSineBasis n] with ξ h1 h2
  rw [h1, Pi.smul_apply, smul_eq_mul, h2]

/-- Fourier sine series form of the second solution formula for `0 < τ` and `t ≥ 0`, expressed
with classical Fourier sine coefficients `fourierSineCoeff` and basis modes
`√(π / 2) • dirichletSineBasis n` (representing `ξ ↦ sin ((n + 1) * ξ)`). -/
theorem remark38_fourier_series_formula2 (a b : ℝ) {τ t : ℝ} (hτ : 0 < τ) (ht : 0 ≤ t)
    {φ ψ : ℝ → heatSpace} (hφ : ContinuousOn φ (Set.Icc (-τ) 0))
    (hψ : ContinuousOn ψ (Set.Icc 0 t)) :
    HasSum
      (fun n : ℕ =>
        (Real.exp (-(a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * t)) *
            pureDelayedExpScaled τ (b * Real.exp (a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * τ)) t *
            fourierSineCoeff (φ 0) n +
          b * (∫ s in (-τ)..(0 : ℝ),
            heatFundamentalMode a b τ n (t - τ - s) * fourierSineCoeff (φ s) n) +
          (∫ s in (0 : ℝ)..t,
            heatFundamentalMode a b τ n (t - s) * fourierSineCoeff (ψ s) n)) •
        (Real.sqrt (Real.pi / 2) • dirichletSineBasis n))
      (dysonSeries (heatSemigroup1D a) (heatDelayOp b) τ t (φ 0) +
        (∫ s in (-τ)..(0 : ℝ),
          dysonSeries (heatSemigroup1D a) (heatDelayOp b) τ (t - τ - s) (heatDelayOp b (φ s))) +
        (∫ s in (0 : ℝ)..t,
          dysonSeries (heatSemigroup1D a) (heatDelayOp b) τ (t - s) (ψ s))) := by
  refine (heatSolution_formula2_hasSum a b hτ ht hφ hψ).congr_fun fun n => ?_
  rw [smul_smul]
  congr 1
  simp_rw [inner_dirichletSineBasis_eq_fourierSineCoeff]
  have h1 : ∫ s in (-τ)..(0 : ℝ),
      heatFundamentalMode a b τ n (t - τ - s) *
        (Real.sqrt (Real.pi / 2) * fourierSineCoeff (φ s) n) =
      Real.sqrt (Real.pi / 2) * ∫ s in (-τ)..(0 : ℝ),
        heatFundamentalMode a b τ n (t - τ - s) * fourierSineCoeff (φ s) n := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ => by ring
  have h2 : ∫ s in (0 : ℝ)..t,
      heatFundamentalMode a b τ n (t - s) *
        (Real.sqrt (Real.pi / 2) * fourierSineCoeff (ψ s) n) =
      Real.sqrt (Real.pi / 2) * ∫ s in (0 : ℝ)..t,
        heatFundamentalMode a b τ n (t - s) * fourierSineCoeff (ψ s) n := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ => by ring
  rw [h1, h2]
  ring

/-- Fourier sine series form of the first solution formula for `0 < τ` and `t ≥ -τ`, expressed
with classical Fourier sine coefficients `fourierSineCoeff` and basis modes
`√(π / 2) • dirichletSineBasis n` (representing `ξ ↦ sin ((n + 1) * ξ)`). -/
theorem remark38_fourier_series_formula1 (a b : ℝ) {τ t : ℝ} (hτ : 0 < τ) (ht : -τ ≤ t)
    {φ φ' ψ : ℝ → heatSpace}
    (hφ_dom : ∀ s ∈ Set.Icc (-τ) 0, φ s ∈ (heatSemigroup1D a).domain)
    (hφ_cont : ContinuousOn (fun s => φ' s - heatGeneratorApply a (φ s)) (Set.Icc (-τ) 0))
    (hψ : ContinuousOn ψ (Set.Icc 0 (max t 0))) :
    HasSum
      (fun n : ℕ =>
        (Real.exp (-(a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * (t + τ))) *
            pureDelayedExpScaled τ (b * Real.exp (a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * τ)) (t + τ) *
            fourierSineCoeff (φ (-τ)) n +
          (∫ s in (-τ)..(0 : ℝ),
            heatFundamentalMode a b τ n (t - s) *
              (fourierSineCoeff (φ' s) n +
                a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * fourierSineCoeff (φ s) n)) +
          (∫ s in (0 : ℝ)..t,
            heatFundamentalMode a b τ n (t - s) * fourierSineCoeff (ψ s) n)) •
        (Real.sqrt (Real.pi / 2) • dirichletSineBasis n))
      (dysonSeries (heatSemigroup1D a) (heatDelayOp b) τ (t + τ) (φ (-τ)) +
        (∫ s in (-τ)..(0 : ℝ),
          dysonSeries (heatSemigroup1D a) (heatDelayOp b) τ (t - s)
            (φ' s - heatGeneratorApply a (φ s))) +
        (∫ s in (0 : ℝ)..t,
          dysonSeries (heatSemigroup1D a) (heatDelayOp b) τ (t - s) (ψ s))) := by
  refine (heatSolution_formula1_hasSum a b hτ ht hφ_dom hφ_cont hψ).congr_fun fun n => ?_
  rw [smul_smul]
  congr 1
  have h1 : ∫ s in (-τ)..(0 : ℝ),
      heatFundamentalMode a b τ n (t - s) *
        ⟪φ' s + (a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) • φ s, dirichletSineBasis n⟫_ℝ =
      Real.sqrt (Real.pi / 2) * ∫ s in (-τ)..(0 : ℝ),
        heatFundamentalMode a b τ n (t - s) *
          (fourierSineCoeff (φ' s) n +
            a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * fourierSineCoeff (φ s) n) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [inner_add_left, inner_smul_left, conj_trivial,
      inner_dirichletSineBasis_eq_fourierSineCoeff,
      inner_dirichletSineBasis_eq_fourierSineCoeff]
    ring
  have h2 : ∫ s in (0 : ℝ)..t,
      heatFundamentalMode a b τ n (t - s) * ⟪ψ s, dirichletSineBasis n⟫_ℝ =
      Real.sqrt (Real.pi / 2) * ∫ s in (0 : ℝ)..t,
        heatFundamentalMode a b τ n (t - s) * fourierSineCoeff (ψ s) n := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [inner_dirichletSineBasis_eq_fourierSineCoeff]
    ring
  rw [inner_dirichletSineBasis_eq_fourierSineCoeff, h1, h2]
  ring

/-! ## 5. Non-Vacuity Witness -/

/-- Explicit non-degenerate realization of the delayed 1D heat equation framework on
`heatSpace = L²([0, π], ℝ)` with `a = 1`, `b = 1`, `τ = 1`, `T = heatSemigroup1D 1`,
`A₁ = heatDelayOp 1`, and first Dirichlet eigenfunction `x = dirichletSineBasis 0 ≠ 0`:
- `x ∈ T.domain`,
- `T.generator ⟨x, _⟩ = -x ≠ 0`,
- `IsFundamentalSolution T A₁ 1 (dysonSeries T A₁ 1)`,
- `dysonSeries T A₁ 1 1 x = exp (-1) • x ≠ 0`. -/
theorem delayedHeat_nonvacuity :
    ∃ (hx : dirichletSineBasis 0 ∈ (heatSemigroup1D 1).domain),
      dirichletSineBasis 0 ≠ 0 ∧
      (heatSemigroup1D 1).generator
          ⟨dirichletSineBasis 0,
            by rw [(heatSemigroup1D 1).generator_domain]; exact hx⟩ =
        -(dirichletSineBasis 0) ∧
      -(dirichletSineBasis 0) ≠ 0 ∧
      IsFundamentalSolution (heatSemigroup1D 1) (heatDelayOp 1) 1
        (dysonSeries (heatSemigroup1D 1) (heatDelayOp 1) 1) ∧
      dysonSeries (heatSemigroup1D 1) (heatDelayOp 1) 1 1 (dirichletSineBasis 0) =
        Real.exp (-1) • dirichletSineBasis 0 ∧
      Real.exp (-1) • dirichletSineBasis 0 ≠ 0 := by
  have hx_ne : dirichletSineBasis 0 ≠ 0 := by
    intro h0
    have h1 := dirichletSineBasis.orthonormal.1 0
    rw [h0, norm_zero] at h1
    norm_num at h1
  have hrepr : ∀ n : ℕ,
      dirichletSineBasis.repr (dirichletSineBasis 0) n = if n = 0 then 1 else 0 := by
    intro n
    rw [dirichletSineBasis_repr_eq_inner]
    split_ifs with hn
    · subst hn
      rw [real_inner_self_eq_norm_sq, dirichletSineBasis.orthonormal.1 0, one_pow]
    · exact dirichletSineBasis.orthonormal.2 (Ne.symm hn)
  have hx_dom : dirichletSineBasis 0 ∈ (heatSemigroup1D 1).domain := by
    rw [mem_heatSemigroup1D_domain_iff]
    refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
    have hne : n ≠ 0 := by simpa using hn
    rw [hrepr n, ite_eq_right_iff.mpr fun h => absurd h hne, mul_zero, zero_pow two_ne_zero]
  refine ⟨hx_dom, hx_ne, ?_, neg_ne_zero.mpr hx_ne,
    theorem5_isFundamentalSolution (heatSemigroup1D 1) (heatDelayOp 1) zero_lt_one, ?_,
    smul_ne_zero (Real.exp_ne_zero _) hx_ne⟩
  · apply dirichletSineBasis.repr.injective
    ext n
    rw [heatSemigroup1D_generator_repr 1 ⟨dirichletSineBasis 0, hx_dom⟩ n,
      map_neg, lp.coeFn_neg, Pi.neg_apply, hrepr n]
    split_ifs with hn
    · subst hn; norm_num
    · simp
  · apply dirichletSineBasis.repr.injective
    ext n
    rw [dirichletSineBasis_repr_eq_inner,
      heatFundamental_repr 1 1 zero_lt_one 1 (dirichletSineBasis 0) n,
      heatFundamentalMode_of_nonneg zero_le_one,
      ← dirichletSineBasis_repr_eq_inner, map_smul, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, hrepr n]
    split_ifs with hn
    · subst hn
      have hp :
          pureDelayedExpScaled 1 (1 * Real.exp (1 ^ 2 * ((0 + 1 : ℕ) : ℝ) ^ 2 * 1)) 1 = 1 := by
        rw [pureDelayedExpScaled_eq_sum zero_lt_one zero_le_one (N := 0) (by norm_num)]
        simp
      rw [hp]
      norm_num
    · simp

end Papers.arxiv_2110_12515

end
