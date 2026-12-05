/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darinka Dentcheva, Yang Lin, "Bias
   Reduction in Sample-Based Optimization", arXiv:2103.07553 (v1),
   https://arxiv.org/abs/2103.07553, DOI: https://doi.org/10.1137/20m1326428. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Probability.Decision.RiskMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2103_07553.Moduli

import Papers.arxiv_2103_07553.Consistency
import Papers.arxiv_2103_07553.ConvexBias
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.StochasticOrder

/-!
# AVaR Portfolio Optimization, Exact Gaussian AVaR, and Smoothed Stop-Loss Integrals

Complete formalization of Section 4.3 (Portfolio Optimization with Average Value-at-Risk) and
Section 5 (Univariate AVaR Variational Formula, Exact Gaussian AVaR, and Uniform/Epanechnikov
Smoothed Stop-Loss Integrals) of Dentcheva and Lin, *"Bias Reduction in Sample-Based Optimization"*
(`arXiv:2103.07553v1`):

1. **Portfolio Optimization with Average Value-at-Risk**: compact capital-allocation polyhedron
   `portfolioFeasibleSet`, mean-AVaR integrand `portfolioAVaRLoss`, spatial convexity, parameter
   continuity, spatial Lipschitz modulus $c(\kappa + (1 - \kappa)/\beta)\|z\|$, linear envelope,
   exact Rockafellar–Uryasev variational bridge, rigorous compact $\eta$-interval reduction via
   stochastic-order quantile bounds, almost-sure consistency, and turnkey convex bias/MAD/SD/RMSE
   bounds.
2. **Univariate AVaR, Exact Gaussian AVaR, and Three-Regime Smoothed Call Integrals**: univariate
   sample loss `avarSampleLoss` and expected-shortfall variational identity, exact closed-form
   Gaussian AVaR formula $\mu_0 + \sigma \exp(-q^2 / 2) / (\alpha \sqrt{2 \pi})$ attained at
   $\mu_0 + \sigma q$, exact three-regime piecewise closed-form stop-loss convolution integrals for
   `uniformBallKernel 1` and `epanechnikovKernel1D`, and active `[Nontrivial]` witnesses.

## Main declarations

* `portfolioFeasibleSet`, `isCompact_portfolioFeasibleSet`,
  `exists_mem_portfolioFeasibleSet_fin2`, `portfolioAVaRLoss`,
  `convexOn_portfolioAVaRLoss`,
  `abs_portfolioAVaRLoss_add_sub_le`,
  `abs_portfolioAVaRLoss_le`.
* `expectedObjective_portfolioAVaRLoss_eq`,
  `exists_compact_eta_interval_stochOptVal_portfolioAVaRLoss`,
  `ae_tendsto_portfolioAVaR_kernelOptVal_and_excessDist`,
  `exists_bandwidth_portfolioAVaR_convex_bounds`.
* `avarSampleLoss`,
  `stochOptVal_avarSampleLoss_eq_rvExpectedShortfall`,
  `sInf_range_rockafellarUryasevObj_gaussianReal`,
  `integral_max_add_smul_uniformBallKernel_one`,
  `integral_max_add_smul_epanechnikovKernel1D`,
  `exists_nontrivial_portfolioAVaR_and_gaussian_witness`.

## Source correspondence

* `main.tex`, Section 4.3 (``, lines 877–911):
  allocation set $U$ (line 884), mean-AVaR integrand $F(u, \eta, x)$ (line 890), compact
  $\eta$-interval reduction (line 896), Lipschitz modulus (lines 898–906), consistency, and convex
  bias bounds (lines 907–911).
* `main.tex`, Section 5 (``, lines
  914–980): AVaR variational formula (line 920), normal distribution $\mathcal{N}(\mu_0, \sigma^2)$
  AVaR formula (line 927), uniform kernel smoothing (line 931), and Epanechnikov kernel smoothing
  (line 978).

## Formalization Notes

* Line 886: prose writes "$l_i$ and $u_i$ are lower and upper bounds" ($u_i$ typo for $b_i$ in
  $l_i \le u_i \le b_i$ on line 884).
* Line 924: displayed kernel AVaR objective omits both the sample-average factor $N^{-1}$ and the
  rescaled-density Jacobian $h_N^{-1}$, and writes $n$ and $h_m$ for $N$ and $h_N$.
* Line 927: $-q^2 / 2$ is rounded to $-1.36$ ($\alpha = 0.05$) and $-0.36$ ($\alpha = 0.2$);
  `sInf_range_rockafellarUryasevObj_gaussianReal` proves the exact symbolic Gaussian formula.
* Lines 931 and 978: write rescaled support $|z| \le h_N$ instead of unit reference support
  $|z| \le 1$ under $x + h_N z$ change of variables.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2103_07553

/-! ### Internal 1D Euclidean and Convexity Helpers -/

private lemma norm_fin_one_eq_abs (z : EuclideanSpace ℝ (Fin 1)) : ‖z‖ = |z.ofLp 0| := by
  rw [EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
private lemma integral_fin_one_eq_real (φ : ℝ → ℝ) :
    ∫ z : EuclideanSpace ℝ (Fin 1), φ (z.ofLp 0) ∂volume = ∫ t : ℝ, φ t ∂volume := by
  let e : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  simpa [e] using ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
    (volume_preserving_funUnique (Fin 1) ℝ)).integral_comp' φ
private lemma convexOn_sub_inner_const {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (c₁ c₂ : ℝ) :
    ConvexOn ℝ univ fun x : EuclideanSpace ℝ (Fin n) ↦ c₁ * ⟪v, x⟫ + c₂ :=
  ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ by
    simp only [smul_eq_mul, inner_add_right, real_inner_smul_right]
    rw [show a * (c₁ * ⟪v, x⟫ + c₂) + b * (c₁ * ⟪v, y⟫ + c₂) =
        c₁ * (a * ⟪v, x⟫ + b * ⟪v, y⟫) + c₂ * (a + b) by ring, hab, mul_one]⟩
private lemma tendsto_mul_max_zero_nhdsGT (L : ℝ) :
    Tendsto (fun t : ℝ ↦ L * max 0 t) (𝓝[>] 0) (𝓝 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds <| by
    have hc : Continuous fun t : ℝ ↦ L * max 0 t :=
      continuous_const.mul (continuous_const.max continuous_id)
    simpa using hc.tendsto (0 : ℝ)

/-! ### 1. Portfolio Optimization with Average Value-at-Risk -/

section PortfolioAVaR

/-- Portfolio allocation feasible set
$U = \{u \in \mathbb{R}^m \mid \sum_{i=1}^m u_i = \mathrm{cap},\; l_i \le u_i \le b_i\}$. -/
def portfolioFeasibleSet {m : ℕ} (cap : ℝ) (l b : Fin m → ℝ) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {u | (∑ i : Fin m, u.ofLp i = cap) ∧ ∀ i : Fin m, l i ≤ u.ofLp i ∧ u.ofLp i ≤ b i}
theorem portfolioFeasibleSet_def {m : ℕ} (cap : ℝ) (l b : Fin m → ℝ) :
    portfolioFeasibleSet cap l b =
      {u | (∑ i : Fin m, u.ofLp i = cap) ∧ ∀ i : Fin m, l i ≤ u.ofLp i ∧ u.ofLp i ≤ b i} := rfl
@[simp, grind =] theorem mem_portfolioFeasibleSet_iff {m : ℕ} {cap : ℝ} {l b : Fin m → ℝ}
    {u : EuclideanSpace ℝ (Fin m)} : u ∈ portfolioFeasibleSet cap l b ↔
      (∑ i : Fin m, u.ofLp i = cap) ∧ ∀ i : Fin m, l i ≤ u.ofLp i ∧ u.ofLp i ≤ b i := Iff.rfl
/-- Compactness of `portfolioFeasibleSet cap l b` in `EuclideanSpace ℝ (Fin m)`. -/
theorem isCompact_portfolioFeasibleSet {m : ℕ} (cap : ℝ) (l b : Fin m → ℝ) :
    IsCompact (portfolioFeasibleSet cap l b) := by
  let B : Set (Fin m → ℝ) := {v | (∑ i : Fin m, v i = cap) ∧ ∀ i : Fin m, l i ≤ v i ∧ v i ≤ b i}
  have hB_eq : B = {v : Fin m → ℝ | ∑ i : Fin m, v i = cap} ∩ Set.pi univ fun i ↦ Icc (l i) (b i) :=
    by ext v; simp only [B, mem_inter_iff, mem_ofPred_eq, mem_univ_pi, mem_Icc]
  have hB_comp : IsCompact B := hB_eq ▸ (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_left
    (isClosed_eq (continuous_finsetSum _ fun i _ ↦ continuous_apply i) continuous_const)
  exact (show portfolioFeasibleSet cap l b = WithLp.toLp 2 '' B from
    Set.ext fun u ↦ ⟨fun hu ↦ ⟨u.ofLp, hu, rfl⟩, fun ⟨_, hv, hv_eq⟩ ↦ hv_eq ▸ hv⟩) ▸
      hB_comp.image (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ))
/-- Active `[Nontrivial]` witness on `EuclideanSpace ℝ (Fin 2)` for `portfolioFeasibleSet`. -/
theorem exists_mem_portfolioFeasibleSet_fin2 :
    let U := portfolioFeasibleSet (1 : ℝ) (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ))
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      (WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 / 2 : ℝ) else 1 / 2)) ∈ U ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∉ U := by
  intro U
  refine ⟨⟨0, EuclideanSpace.single 0 1, fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h; norm_num at h0⟩, ?_, ?_⟩
  · rw [mem_portfolioFeasibleSet_iff, Fin.sum_univ_two]
    exact ⟨by norm_num, fun i ↦ by fin_cases i <;> norm_num⟩
  · rw [mem_portfolioFeasibleSet_iff]; rintro ⟨hsum, _⟩; norm_num at hsum
/-- Portfolio mean-AVaR objective kernel
$F(u, \eta, x) = -\kappa \langle u, x \rangle + (1 - \kappa)(-\eta + \beta^{-1} \max\{0, \eta -
\langle u, x \rangle\})$. -/
def portfolioAVaRLoss {m : ℕ} (κ β : ℝ) (p : EuclideanSpace ℝ (Fin m) × ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  -κ * ⟪p.1, x⟫ + (1 - κ) * (-p.2 + β⁻¹ * max 0 (p.2 - ⟪p.1, x⟫))
theorem portfolioAVaRLoss_def {m : ℕ} (κ β : ℝ) (p : EuclideanSpace ℝ (Fin m) × ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : portfolioAVaRLoss κ β p x =
      -κ * ⟪p.1, x⟫ + (1 - κ) * (-p.2 + β⁻¹ * max 0 (p.2 - ⟪p.1, x⟫)) := rfl
@[simp, grind =] theorem portfolioAVaRLoss_apply {m : ℕ} (κ β : ℝ)
    (p : EuclideanSpace ℝ (Fin m) × ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    portfolioAVaRLoss κ β p x =
      -κ * ⟪p.1, x⟫ + (1 - κ) * (-p.2 + β⁻¹ * max 0 (p.2 - ⟪p.1, x⟫)) := rfl
/-- Spatial convexity of `portfolioAVaRLoss κ β p` on `Set.univ` for `κ ≤ 1` and `0 ≤ β`. -/
theorem convexOn_portfolioAVaRLoss {m : ℕ} {κ β : ℝ} (hκ : κ ≤ 1) (hβ : 0 ≤ β)
    (p : EuclideanSpace ℝ (Fin m) × ℝ) : ConvexOn ℝ univ (portfolioAVaRLoss κ β p) := by
  have hmax : ConvexOn ℝ univ fun x : EuclideanSpace ℝ (Fin m) ↦ max 0 (p.2 - ⟪p.1, x⟫) :=
    (show (fun x : EuclideanSpace ℝ (Fin m) ↦ max 0 (p.2 - ⟪p.1, x⟫)) =
        fun x ↦ max 0 ((-1) * ⟪p.1, x⟫ + p.2) by ext x; simp [sub_eq_add_neg, add_comm]) ▸
      (convexOn_const (0 : ℝ) convex_univ).sup (convexOn_sub_inner_const p.1 (-1) p.2)
  have hlin1 : ConvexOn ℝ univ fun x : EuclideanSpace ℝ (Fin m) ↦ -κ * ⟪p.1, x⟫ :=
    (show (fun x : EuclideanSpace ℝ (Fin m) ↦ -κ * ⟪p.1, x⟫) =
        fun x ↦ (-κ) * ⟪p.1, x⟫ + 0 by ext x; ring) ▸ convexOn_sub_inner_const p.1 (-κ) 0
  exact (funext (portfolioAVaRLoss_apply κ β p)) ▸ (hlin1.add
    (((convexOn_const (-p.2) convex_univ).add (hmax.smul (inv_nonneg.mpr hβ))).smul
      (sub_nonneg.mpr hκ)))
/-- Parameter continuity of `(u, η) ↦ portfolioAVaRLoss κ β (u, η) x`. -/
theorem continuous_portfolioAVaRLoss_param {m : ℕ} (κ β : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    Continuous fun p : EuclideanSpace ℝ (Fin m) × ℝ ↦ portfolioAVaRLoss κ β p x :=
  (funext fun p ↦ portfolioAVaRLoss_apply κ β p x) ▸
    ((continuous_const.mul (continuous_fst.inner continuous_const)).add
      (continuous_const.mul (continuous_snd.neg.add
        (continuous_const.mul (continuous_const.max (continuous_snd.sub
          (continuous_fst.inner continuous_const)))))))
/-- Exact spatial Lipschitz modulus `c * (κ + (1 - κ) / β) * ‖z‖` of `portfolioAVaRLoss κ β`
for `‖p.1‖ ≤ c` ($0 \le \kappa \le 1$, $0 < \beta$). -/
theorem abs_portfolioAVaRLoss_add_sub_le {m : ℕ} {κ β c : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hβ : 0 < β) {p : EuclideanSpace ℝ (Fin m) × ℝ} (hp : ‖p.1‖ ≤ c)
    (x z : EuclideanSpace ℝ (Fin m)) :
    |portfolioAVaRLoss κ β p (x + z) - portfolioAVaRLoss κ β p x| ≤
      c * (κ + (1 - κ) / β) * ‖z‖ := by
  rw [portfolioAVaRLoss_apply, portfolioAVaRLoss_apply]
  have hdiff : -κ * ⟪p.1, x + z⟫ + (1 - κ) * (-p.2 + β⁻¹ * max 0 (p.2 - ⟪p.1, x + z⟫)) -
      (-κ * ⟪p.1, x⟫ + (1 - κ) * (-p.2 + β⁻¹ * max 0 (p.2 - ⟪p.1, x⟫))) =
      (-κ * ⟪p.1, z⟫) + ((1 - κ) / β) *
        (max (p.2 - ⟪p.1, x + z⟫) 0 - max (p.2 - ⟪p.1, x⟫) 0) := by
    rw [inner_add_right, max_comm 0 (p.2 - (⟪p.1, x⟫ + ⟪p.1, z⟫)), max_comm 0 (p.2 - ⟪p.1, x⟫)]
    ring
  have h1 : |-κ * ⟪p.1, z⟫| ≤ κ * (c * ‖z‖) := by
    rw [abs_mul, abs_neg, abs_of_nonneg hκ0]
    exact mul_le_mul_of_nonneg_left
      ((abs_real_inner_le_norm p.1 z).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg z))) hκ0
  have hcoeff : 0 ≤ (1 - κ) / β := div_nonneg (sub_nonneg.mpr hκ1) hβ.le
  have h2 : |((1 - κ) / β) * (max (p.2 - ⟪p.1, x + z⟫) 0 - max (p.2 - ⟪p.1, x⟫) 0)| ≤
      ((1 - κ) / β) * (c * ‖z‖) := by
    rw [abs_mul, abs_of_nonneg hcoeff]; refine mul_le_mul_of_nonneg_left ?_ hcoeff
    have hsub : (p.2 - ⟪p.1, x + z⟫) - (p.2 - ⟪p.1, x⟫) = -⟪p.1, z⟫ := by rw [inner_add_right]; ring
    refine (abs_max_sub_max_le_abs _ _ 0).trans ?_
    rw [hsub, abs_neg]; exact (abs_real_inner_le_norm p.1 z).trans
      (mul_le_mul_of_nonneg_right hp (norm_nonneg z))
  exact (hdiff ▸ abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
/-- Envelope bound `|portfolioAVaRLoss κ β p x| ≤ c * (κ + (1 - κ) / β) * ‖x‖ +
(1 - κ) * (1 + β⁻¹) * M` when `‖p.1‖ ≤ c` and `|p.2| ≤ M`. -/
theorem abs_portfolioAVaRLoss_le {m : ℕ} {κ β c M : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hβ : 0 < β) {p : EuclideanSpace ℝ (Fin m) × ℝ} (hp1 : ‖p.1‖ ≤ c) (hp2 : |p.2| ≤ M)
    (x : EuclideanSpace ℝ (Fin m)) :
    |portfolioAVaRLoss κ β p x| ≤ c * (κ + (1 - κ) / β) * ‖x‖ + (1 - κ) * (1 + β⁻¹) * M := by
  rw [portfolioAVaRLoss_apply]
  have hc0 : 0 ≤ c := (norm_nonneg p.1).trans hp1; have hM0 : 0 ≤ M := (abs_nonneg p.2).trans hp2
  have hin : |⟪p.1, x⟫| ≤ c * ‖x‖ :=
    (abs_real_inner_le_norm p.1 x).trans (mul_le_mul_of_nonneg_right hp1 (norm_nonneg x))
  have hmax : |max 0 (p.2 - ⟪p.1, x⟫)| ≤ M + c * ‖x‖ := by
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le (add_nonneg hM0 (mul_nonneg hc0 (norm_nonneg x)))
      (by linarith [(abs_le.mp hp2).2, (abs_le.mp hin).1])
  have h1 : |-κ * ⟪p.1, x⟫| ≤ κ * (c * ‖x‖) := by
    rw [abs_mul, abs_neg, abs_of_nonneg hκ0]; exact mul_le_mul_of_nonneg_left hin hκ0
  have h2 : |(1 - κ) * (-p.2 + β⁻¹ * max 0 (p.2 - ⟪p.1, x⟫))| ≤
      (1 - κ) * (M + β⁻¹ * (M + c * ‖x‖)) := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hκ1)]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by
      rw [abs_neg, abs_mul, abs_of_nonneg (inv_nonneg.mpr hβ.le)]
      exact add_le_add hp2 (mul_le_mul_of_nonneg_left hmax (inv_nonneg.mpr hβ.le))))
      (sub_nonneg.mpr hκ1)
  exact (abs_add_le _ _).trans (by
    linarith [show κ * (c * ‖x‖) + (1 - κ) * (M + β⁻¹ * (M + c * ‖x‖)) =
      c * (κ + (1 - κ) / β) * ‖x‖ + (1 - κ) * (1 + β⁻¹) * M by rw [div_eq_mul_inv]; ring])
/-- **Exact Rockafellar–Uryasev Variational Bridge** for `portfolioAVaRLoss κ β (u, η)`:
`expectedObjective P (portfolioAVaRLoss κ β) (u, η) =
-κ * ∫ x, ⟪u, x⟫ ∂P + (1 - κ) * rockafellarUryasevObj (P.map fun x ↦ -⟪u, x⟫) (1 - β) (-η)`. -/
theorem expectedObjective_portfolioAVaRLoss_eq {m : ℕ} {P : Measure (EuclideanSpace ℝ (Fin m))}
    [IsProbabilityMeasure P] (hP : Integrable norm P) (κ β : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (η : ℝ) :
    expectedObjective P (portfolioAVaRLoss κ β) (u, η) = -κ * ∫ x, ⟪u, x⟫ ∂P +
      (1 - κ) * rockafellarUryasevObj (P.map fun x ↦ -⟪u, x⟫) (1 - β) (-η) := by
  have hint_in : Integrable (fun x : EuclideanSpace ℝ (Fin m) ↦ ⟪u, x⟫) P :=
    (hP.const_mul ‖u‖).mono' (innerSL ℝ u).continuous.measurable.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm u x)
  have hint_max : Integrable (fun x : EuclideanSpace ℝ (Fin m) ↦ max 0 (η - ⟪u, x⟫)) P := by
    refine ((integrable_const |η|).add (hP.const_mul ‖u‖)).mono' (continuous_const.max
        (continuous_const.sub (innerSL ℝ u).continuous)).measurable.aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]; dsimp only [Pi.add_apply]
    exact max_le (add_nonneg (abs_nonneg η) (mul_nonneg (norm_nonneg u) (norm_nonneg x)))
      (by linarith [le_abs_self η, (abs_le.mp (abs_real_inner_le_norm u x)).1])
  have hint_sec : Integrable (fun x : EuclideanSpace ℝ (Fin m) ↦ -η + β⁻¹ * max 0 (η - ⟪u, x⟫)) P :=
    (integrable_const (-η)).add (hint_max.const_mul β⁻¹)
  rw [expectedObjective_apply]; simp_rw [portfolioAVaRLoss_apply]
  rw [integral_add (hint_in.const_mul (-κ)) (hint_sec.const_mul (1 - κ)),
    integral_const_mul, integral_const_mul, integral_add (integrable_const (-η))
      (hint_max.const_mul β⁻¹), integral_const, probReal_univ, one_smul, integral_const_mul,
    rockafellarUryasevObj_apply, sub_sub_cancel]
  have hc : Continuous fun y : ℝ ↦ max (y - (-η)) 0 := by fun_prop
  have hm : Measurable fun x : EuclideanSpace ℝ (Fin m) ↦ -⟪u, x⟫ :=
    (innerSL ℝ u).continuous.neg.measurable
  have hcongr : ∫ x, max (-⟪u, x⟫ - (-η)) 0 ∂P = ∫ x, max 0 (η - ⟪u, x⟫) ∂P :=
    integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [max_comm]; ring_nf)
  rw [integral_map hm.aemeasurable hc.aestronglyMeasurable, hcongr]
/-- **Rigorous Compact $\eta$-Interval Reduction** for mean-AVaR portfolio optimization:
for $\beta \in (0, 1)$, $\kappa \in (0, 1)$, $P$ a probability measure with `Integrable norm P`, and
any nonempty compact $U \subseteq \mathbb{R}^m$, there exists a nonempty compact interval
$[\eta_{\mathrm{lo}}, \eta_{\mathrm{hi}}]$ such that restricting $\eta \in \mathbb{R}$ to
$\eta \in [\eta_{\mathrm{lo}}, \eta_{\mathrm{hi}}]$ preserves the optimal value. -/
theorem exists_compact_eta_interval_stochOptVal_portfolioAVaRLoss {m : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin m))} [IsProbabilityMeasure P] (hP : Integrable norm P)
    {κ β : ℝ} (hκ : κ ∈ Ioo 0 1) (hβ : β ∈ Ioo 0 1)
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsCompact U) (hUne : U.Nonempty) :
    ∃ η_lo η_hi : ℝ, η_lo ≤ η_hi ∧
      stochOptVal P (U ×ˢ Icc η_lo η_hi) (portfolioAVaRLoss κ β) =
        stochOptVal P (U ×ˢ univ) (portfolioAVaRLoss κ β) := by
  have h1β : 1 - β ∈ Ioo 0 1 := ⟨sub_pos.mpr hβ.2, by linarith [hβ.1]⟩
  obtain ⟨c, _, hc_norm⟩ : ∃ c > 0, ∀ u ∈ U, ‖u‖ ≤ c :=
    let ⟨c₀, hc₀⟩ := (hU.image continuous_norm).bddAbove
    ⟨max 1 c₀, lt_of_lt_of_le zero_lt_one (le_max_left 1 c₀),
      fun u hu ↦ (hc₀ ⟨u, hu, rfl⟩).trans (le_max_right 1 c₀)⟩
  let ν_abs : Measure ℝ := P.map fun x ↦ c * ‖x‖; let ν_neg : Measure ℝ := P.map fun x ↦ -(c * ‖x‖)
  have _ : IsProbabilityMeasure ν_abs := (Measure.isProbabilityMeasure_map_iff
    (measurable_const.mul continuous_norm.measurable).aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure ν_neg := (Measure.isProbabilityMeasure_map_iff
    (measurable_const.mul continuous_norm.measurable).neg.aemeasurable).mpr inferInstance
  let μ_u : EuclideanSpace ℝ (Fin m) → Measure ℝ := fun u ↦ P.map fun x ↦ -⟪u, x⟫
  have hprob_u : ∀ u, IsProbabilityMeasure (μ_u u) := fun u ↦
    (Measure.isProbabilityMeasure_map_iff (innerSL ℝ u).continuous.neg.measurable.aemeasurable).mpr
      inferInstance
  let η_lo := -valueAtRisk ν_abs (1 - β); let η_hi := -valueAtRisk ν_neg (1 - β)
  have hLa : HasLaw (fun x ↦ c * ‖x‖) ν_abs P :=
    ⟨(measurable_const.mul continuous_norm.measurable).aemeasurable, rfl⟩
  have hLn : HasLaw (fun x ↦ -(c * ‖x‖)) ν_neg P :=
    ⟨(measurable_const.mul continuous_norm.measurable).neg.aemeasurable, rfl⟩
  have h_le_all : ∀ u ∈ U, -valueAtRisk (μ_u u) (1 - β) ∈ Icc η_lo η_hi := fun u hu ↦ by
    have _ := hprob_u u
    have hLu : HasLaw (fun x ↦ -⟪u, x⟫) (μ_u u) P :=
      ⟨(innerSL ℝ u).continuous.neg.measurable.aemeasurable, rfl⟩
    simp only [mem_Icc, η_lo, η_hi, valueAtRisk_apply]
    exact ⟨neg_le_neg ((Measure.cdf_le_iff_quantile_le (μ_u u) ν_abs).mp (fun t ↦
        hLu.cdf_le_of_ae_le hLa (ae_of_all _ fun x ↦ by
          have := mul_le_mul_of_nonneg_right (hc_norm u hu) (norm_nonneg x)
          linarith [(abs_le.mp (abs_real_inner_le_norm u x)).1]) t) (1 - β) h1β.1 h1β.2),
      neg_le_neg ((Measure.cdf_le_iff_quantile_le ν_neg (μ_u u)).mp (fun t ↦
        hLn.cdf_le_of_ae_le hLu (ae_of_all _ fun x ↦ by
          have := mul_le_mul_of_nonneg_right (hc_norm u hu) (norm_nonneg x)
          linarith [(abs_le.mp (abs_real_inner_le_norm u x)).2]) t) (1 - β) h1β.1 h1β.2)⟩
  rcases hUne with ⟨u₀, hu₀⟩
  have hη_le : η_lo ≤ η_hi := (h_le_all u₀ hu₀).1.trans (h_le_all u₀ hu₀).2
  have hopt_all : ∀ u ∈ U, ∀ η : ℝ,
      expectedObjective P (portfolioAVaRLoss κ β) (u, -valueAtRisk (μ_u u) (1 - β)) ≤
      expectedObjective P (portfolioAVaRLoss κ β) (u, η) := fun u _ η ↦ by
    have _ := hprob_u u
    have hμ_int : Integrable id (μ_u u) := (integrable_map_measure aestronglyMeasurable_id
      (innerSL ℝ u).continuous.neg.measurable.aemeasurable).mpr ((hP.const_mul ‖u‖).mono'
        (innerSL ℝ u).continuous.neg.measurable.aestronglyMeasurable (ae_of_all _ fun x ↦ by
          change |(-⟪u, x⟫)| ≤ ‖u‖ * ‖x‖; rw [abs_neg]; exact abs_real_inner_le_norm u x))
    rw [expectedObjective_portfolioAVaRLoss_eq hP κ β u,
      expectedObjective_portfolioAVaRLoss_eq hP κ β u, neg_neg]
    exact add_le_add_right (mul_le_mul_of_nonneg_left
      (isMinOn_rockafellarUryasevObj_valueAtRisk (μ := μ_u u) hμ_int h1β (mem_univ (-η)))
      (sub_nonneg.mpr hκ.2.le)) _
  let L₀ : ℝ := c * (κ + (1 - κ) / β)
  have hbdd_Icc : BddBelow (expectedObjective P (portfolioAVaRLoss κ β) '' (U ×ˢ Icc η_lo η_hi)) :=
    ((hU.prod isCompact_Icc).image_of_continuousOn (continuousOn_expectedObjective
      (isCaratheodoryFamilyOn_of_uniformModulus P (tendsto_mul_max_zero_nhdsGT L₀)
        (fun p hp x z ↦ (abs_portfolioAVaRLoss_add_sub_le hκ.1.le hκ.2.le hβ.1
          (hc_norm p.1 hp.1) x z).trans_eq (by dsimp [L₀]; rw [max_eq_right (norm_nonneg z)]))
        (fun x ↦ (continuous_portfolioAVaRLoss_param κ β x).continuousOn))
      ((hP.const_mul L₀).add (integrable_const ((1 - κ) * (1 + β⁻¹) * max |η_lo| |η_hi|)))
      fun p hp ↦ ae_of_all _ fun x ↦ abs_portfolioAVaRLoss_le hκ.1.le hκ.2.le hβ.1
        (hc_norm p.1 hp.1) (abs_le.mpr
          ⟨by linarith [le_abs_self (-η_lo), abs_neg η_lo, le_max_left |η_lo| |η_hi|, hp.2.1],
           by linarith [le_abs_self η_hi, le_max_right |η_lo| |η_hi|, hp.2.2]⟩) x)).bddBelow
  refine ⟨η_lo, η_hi, hη_le, le_antisymm (le_stochOptVal ⟨(u₀, 0), mk_mem_prod hu₀ (mem_univ 0)⟩
      fun p hp ↦ (stochOptVal_le_expectedObjective hbdd_Icc
        (mk_mem_prod hp.1 (h_le_all p.1 hp.1))).trans (hopt_all p.1 hp.1 p.2)) ?_⟩
  exact le_stochOptVal ⟨(u₀, η_lo), mk_mem_prod hu₀ (mem_Icc.mpr ⟨le_rfl, hη_le⟩)⟩ fun p hp ↦
    stochOptVal_le_expectedObjective ⟨stochOptVal P (U ×ˢ Icc η_lo η_hi) (portfolioAVaRLoss κ β),
      by rintro _ ⟨q, hq, rfl⟩; exact (stochOptVal_le_expectedObjective hbdd_Icc
        (mk_mem_prod hq.1 (h_le_all q.1 hq.1))).trans (hopt_all q.1 hq.1 q.2)⟩
      ⟨hp.1, mem_univ p.2⟩
/-- **AVaR Portfolio Strong Consistency**: over any compact allocation set $U \subseteq
\mathbb{R}^m$ with norm bound `∀ u ∈ U, ‖u‖ ≤ c` ($0 \le c$) and compact $\eta$-interval
$[\eta_{\mathrm{lo}}, \eta_{\mathrm{hi}}]$, the kernel-smoothed optimal value and optimal solution
set converge almost surely to their population counterparts. -/
theorem ae_tendsto_portfolioAVaR_kernelOptVal_and_excessDist {Ω : Type*} [MeasurableSpace Ω]
    {m : ℕ} {κ β c η_lo η_hi : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hβ : 0 < β) (hc : 0 ≤ c)
    {K : EuclideanSpace ℝ (Fin m) → ℝ} (hK : IsSymmetricDensityKernel K)
    (hK2 : HasPosFiniteSecondMoment K) {P : Measure (EuclideanSpace ℝ (Fin m))}
    [IsProbabilityMeasure P] (hP : Integrable norm P)
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsCompact U)
    (hU_bdd : ∀ u ∈ U, ‖u‖ ≤ c) {μ : Measure Ω} {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝 0))
    {X_seq : ℕ → Ω → EuclideanSpace ℝ (Fin m)} (hX : ∀ n, Measurable (X_seq n))
    (hmap : ∀ n, μ.map (X_seq n) = P) (hindep : Pairwise fun i j ↦ X_seq i ⟂ᵢ[μ] X_seq j) :
    let V := U ×ˢ Icc η_lo η_hi
    ∀ᵐ ω ∂μ,
      Tendsto (fun N ↦ kernelOptVal K (h N) (fun i : Fin N ↦ X_seq i ω) V
        (portfolioAVaRLoss κ β))
        atTop (𝓝 (stochOptVal P V (portfolioAVaRLoss κ β))) ∧
      Tendsto (fun N ↦ excessDist
        (kernelOptSet K (h N) (fun i : Fin N ↦ X_seq i ω) V (portfolioAVaRLoss κ β))
        (stochOptSet P V (portfolioAVaRLoss κ β)))
        atTop (𝓝 0) := by
  intro V
  have hV_comp : IsCompact V := hU.prod isCompact_Icc
  let L : ℝ := c * (κ + (1 - κ) / β); let M : ℝ := max |η_lo| |η_hi|
  have hL : 0 ≤ L := mul_nonneg hc (add_nonneg hκ0 (div_nonneg (sub_nonneg.mpr hκ1) hβ.le))
  exact ae_tendsto_kernelOptVal_and_excessDist_of_uniformModulus hK hV_comp
    (fun _ _ ↦ mul_nonneg hL (le_max_left 0 _))
    (fun _ _ _ _ hab ↦ mul_le_mul_of_nonneg_left (max_le_max_left 0 hab) hL)
    (tendsto_mul_max_zero_nhdsGT L) (fun p hp x z ↦ (abs_portfolioAVaRLoss_add_sub_le hκ0 hκ1 hβ
      (hU_bdd p.1 hp.1) x z).trans_eq (by dsimp [L]; rw [max_eq_right (norm_nonneg z)]))
    ((show (fun z : EuclideanSpace ℝ (Fin m) ↦ (L * max 0 ‖z‖) * K z) =
        fun z ↦ L * (‖z‖ ^ (1 : ℝ) * K z) from funext fun z ↦ by
      rw [max_eq_right (norm_nonneg z), Real.rpow_one]; ring) ▸
      (integrable_rpow_norm_mul_of_hasPosFiniteSecondMoment hK hK2
        ⟨zero_le_one, by norm_num⟩).const_mul L)
    ((hP.const_mul L).add (integrable_const ((1 - κ) * (1 + β⁻¹) * M)))
    (fun p hp x ↦ abs_portfolioAVaRLoss_le hκ0 hκ1 hβ (hU_bdd p.1 hp.1) (abs_le.mpr
      ⟨by linarith [le_abs_self (-η_lo), abs_neg η_lo, le_max_left |η_lo| |η_hi|, hp.2.1],
       by linarith [le_abs_self η_hi, le_max_right |η_lo| |η_hi|, hp.2.2]⟩) x)
    (fun x ↦ (continuous_portfolioAVaRLoss_param κ β x).continuousOn) hh hX hmap hindep
/-- **Turnkey AVaR portfolio convex bias-reduction, MAD, SD, and RMSE bounds** on $(0, h^*)$
under `MemLp norm 2 P` and strict downward SAA bias. -/
theorem exists_bandwidth_portfolioAVaR_convex_bounds {Ω : Type*} [MeasurableSpace Ω] {m N : ℕ}
    (hN : 0 < N) {κ β c η_lo η_hi : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hβ : 0 < β) (hc : 0 ≤ c)
    (hη : η_lo ≤ η_hi) {K : EuclideanSpace ℝ (Fin m) → ℝ} (hK : IsSymmetricDensityKernel K)
    (hK2 : HasPosFiniteSecondMoment K) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Measure (EuclideanSpace ℝ (Fin m))} (hP : MemLp norm 2 P)
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsCompact U) (hUne : U.Nonempty)
    (hU_bdd : ∀ u ∈ U, ‖u‖ ≤ c) {X_seq : Fin N → Ω → EuclideanSpace ℝ (Fin m)}
    (hX : ∀ i, Measurable (X_seq i)) (hident : ∀ i, μ.map (X_seq i) = P)
    (hsaa_lt : ∫ ω, saaOptVal (fun i ↦ X_seq i ω) (U ×ˢ Icc η_lo η_hi)
      (portfolioAVaRLoss κ β) ∂μ < stochOptVal P (U ×ˢ Icc η_lo η_hi) (portfolioAVaRLoss κ β)) :
    (let V := U ×ˢ Icc η_lo η_hi
    let L_tot : ℝ := c * (κ + (1 - κ) / β) * kernelAbsMoment K 1
    let θ_S : Ω → ℝ := fun ω ↦ saaOptVal (fun i ↦ X_seq i ω) V (portfolioAVaRLoss κ β)
    let θ_K : ℝ → Ω → ℝ := fun h ω ↦ kernelOptVal K h (fun i ↦ X_seq i ω) V (portfolioAVaRLoss κ β)
    ∃ h_star > 0, ∀ h ∈ Ioo 0 h_star,
      (|∫ ω, θ_K h ω ∂μ - stochOptVal P V (portfolioAVaRLoss κ β)| ≤
        |∫ ω, θ_S ω ∂μ - stochOptVal P V (portfolioAVaRLoss κ β)|) ∧
      (∫ ω, |θ_K h ω - ∫ ω', θ_K h ω' ∂μ| ∂μ ≤
        ∫ ω, |θ_S ω - ∫ ω', θ_S ω' ∂μ| ∂μ + L_tot * h ^ (1 : ℝ)) ∧
      ((∫ ω, (θ_K h ω - ∫ ω', θ_K h ω' ∂μ) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) ≤
        (∫ ω, (θ_S ω - ∫ ω', θ_S ω' ∂μ) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) + L_tot * h ^ (1 : ℝ)) ∧
      ((∫ ω, (θ_K h ω - stochOptVal P V (portfolioAVaRLoss κ β)) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) ≤
        (∫ ω, (θ_S ω - stochOptVal P V (portfolioAVaRLoss κ β)) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) +
          L_tot * h ^ (1 : ℝ))) := by
  intro V L_tot θ_S θ_K
  let L₀ : ℝ := c * (κ + (1 - κ) / β); let M : ℝ := max |η_lo| |η_hi|
  have _ : IsProbabilityMeasure P := (hident ⟨0, hN⟩) ▸
    (Measure.isProbabilityMeasure_map_iff (hX ⟨0, hN⟩).aemeasurable).mpr inferInstance
  have hV_comp : IsCompact V := hU.prod isCompact_Icc
  simpa [Fintype.sum_unique, Finset.univ_unique, L₀, L_tot] using
    exists_bandwidth_convex_kernel_bounds_of_isCompact (ι := Unit) hN hK hK2 hX hident hV_comp
      (hUne.prod ⟨η_lo, mem_Icc.mpr ⟨le_rfl, hη⟩⟩)
      (fun p _ ↦ convexOn_portfolioAVaRLoss hκ1 hβ.le p)
      (fun x ↦ (continuous_portfolioAVaRLoss_param κ β x).continuousOn)
      ((hP.const_mul L₀).add (memLp_const ((1 - κ) * (1 + β⁻¹) * M)))
      (fun p hp x ↦ abs_portfolioAVaRLoss_le hκ0 hκ1 hβ (hU_bdd p.1 hp.1) (abs_le.mpr
        ⟨by linarith [le_abs_self (-η_lo), abs_neg η_lo, le_max_left |η_lo| |η_hi|, hp.2.1],
         by linarith [le_abs_self η_hi, le_max_right |η_lo| |η_hi|, hp.2.2]⟩) x)
      (fun _ ↦ mul_nonneg hc (add_nonneg hκ0 (div_nonneg (sub_nonneg.mpr hκ1) hβ.le)))
      (fun _ ↦ ⟨zero_lt_one, by norm_num⟩) (fun p hp x z ↦
        (abs_portfolioAVaRLoss_add_sub_le hκ0 hκ1 hβ (hU_bdd p.1 hp.1) x z).trans_eq (by simp))
      hsaa_lt
end PortfolioAVaR

/-! ### 2. Univariate AVaR Variational Formula, Exact Gaussian AVaR & Smoothed Integrals -/

section UnivariateAVaRAndGaussian

/-- Univariate AVaR variational sample loss $z + \alpha^{-1} \max\{0, x_0 - z\}$. -/
def avarSampleLoss (α : ℝ) (z : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  z + α⁻¹ * max 0 (x.ofLp 0 - z)
theorem avarSampleLoss_def (α z : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    avarSampleLoss α z x = z + α⁻¹ * max 0 (x.ofLp 0 - z) := rfl
@[simp, grind =] theorem avarSampleLoss_apply (α z : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    avarSampleLoss α z x = z + α⁻¹ * max 0 (x.ofLp 0 - z) := rfl
/-- **Rockafellar–Uryasev variational formula** for univariate Average Value-at-Risk:
$\inf_{z \in \mathbb{R}} \big\{z + \alpha^{-1} \mathbb{E}[\max\{0, X_0 - z\}]\big\} =
\mathrm{ES}_{1 - \alpha}(X_0)$ for $\alpha \in (0, 1)$. -/
theorem stochOptVal_avarSampleLoss_eq_rvExpectedShortfall
    {P : Measure (EuclideanSpace ℝ (Fin 1))} [IsProbabilityMeasure P] (hP : Integrable norm P)
    {α : ℝ} (hα : α ∈ Ioo 0 1) :
    stochOptVal P univ (avarSampleLoss α) = rvExpectedShortfall P (1 - α) (fun x ↦ x.ofLp 0) := by
  let X : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x.ofLp 0; let μ_X : Measure ℝ := P.map X
  have hX_meas : Measurable X := (PiLp.continuous_apply 2 _ 0).measurable
  have _ : IsProbabilityMeasure μ_X :=
    (Measure.isProbabilityMeasure_map_iff hX_meas.aemeasurable).mpr inferInstance
  have hμ_int : Integrable id μ_X := (integrable_map_measure aestronglyMeasurable_id
    hX_meas.aemeasurable).mpr (hP.mono' hX_meas.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact (norm_fin_one_eq_abs x).ge))
  have hbridge : ∀ z : ℝ, expectedObjective P (avarSampleLoss α) z =
      rockafellarUryasevObj μ_X (1 - α) z := fun z ↦ by
    have hmax_int : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ max 0 (X x - z)) P :=
      ((integrable_const |z|).add hP).mono' (continuous_const.max
          ((PiLp.continuous_apply 2 _ 0).sub continuous_const)).measurable.aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]; dsimp only [Pi.add_apply]
          have hx : |X x| ≤ ‖x‖ := (norm_fin_one_eq_abs x).ge
          exact max_le (add_nonneg (abs_nonneg z) (norm_nonneg x))
            (by linarith [(abs_le.mp hx).2, le_abs_self (-z), abs_neg z]))
    rw [expectedObjective_apply]; simp_rw [avarSampleLoss_apply]
    rw [integral_add (integrable_const z) (hmax_int.const_mul α⁻¹), integral_const, probReal_univ,
      one_smul, integral_const_mul, rockafellarUryasevObj_apply, sub_sub_cancel]
    have hc : Continuous fun y : ℝ ↦ max (y - z) 0 :=
      (continuous_id.sub continuous_const).max continuous_const
    rw [integral_map hX_meas.aemeasurable hc.aestronglyMeasurable]
    congr 2; exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [max_comm])
  rw [stochOptVal_def, show expectedObjective P (avarSampleLoss α) '' univ =
      Set.range (rockafellarUryasevObj μ_X (1 - α)) from Set.ext fun y ↦ by
    simp only [mem_image, mem_univ, true_and, mem_range]
    exact ⟨fun ⟨z, hz⟩ ↦ ⟨z, hz ▸ (hbridge z).symm⟩, fun ⟨z, hz⟩ ↦ ⟨z, hz ▸ hbridge z⟩⟩,
    rvExpectedShortfall_apply]
  exact (isLeast_range_rockafellarUryasevObj hμ_int ⟨sub_pos.mpr hα.2, by linarith [hα.1]⟩).csInf_eq

private lemma integral_max_sub_gaussianReal_zero_one {q α : ℝ}
    (hcdf : cdf (gaussianReal 0 1) q = 1 - α) :
    ∫ t : ℝ, max (t - q) 0 ∂gaussianReal 0 1 =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-q ^ 2 / 2) - q * α := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [smul_eq_mul, mul_comm (gaussianPDFReal 0 1 _)]
  have hint_t : Integrable (fun t : ℝ ↦ t * gaussianPDFReal 0 1 t) volume := (show (fun t : ℝ ↦
      t * gaussianPDFReal 0 1 t) = fun t ↦ (Real.sqrt (2 * Real.pi))⁻¹ * (t * Real.exp
      (-(1 / 2 : ℝ) * t ^ 2)) from funext fun t ↦ by
        rw [TauCeti.Probability.gaussianPDFReal_zero_one]; ring_nf) ▸
      (integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
  have hint_prod : Integrable (fun t : ℝ ↦ max (t - q) 0 * gaussianPDFReal 0 1 t) volume :=
    ((hint_t.abs).add ((integrable_gaussianPDFReal 0 1).const_mul |q|)).mono'
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul
        (measurable_gaussianPDFReal 0 1).aestronglyMeasurable) (ae_of_all _ fun t ↦ by
      have hpdf := gaussianPDFReal_nonneg 0 1 t
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpdf]; dsimp only [Pi.add_apply]
      have hmax_le : |max (t - q) 0| ≤ |t| + |q| := (abs_of_nonneg (le_max_right (t - q) 0)).symm ▸
        max_le (by linarith [le_abs_self t, le_abs_self (-q), abs_neg q])
          (add_nonneg (abs_nonneg t) (abs_nonneg q))
      simpa [abs_mul, abs_of_nonneg hpdf, add_mul] using mul_le_mul_of_nonneg_right hmax_le hpdf)
  have hIic : ∫ t in Iic q, max (t - q) 0 * gaussianPDFReal 0 1 t = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
      rw [max_eq_right (sub_nonpos.mpr (mem_Iic.mp ht)), zero_mul]
  have hIoi : ∫ t in Ioi q, max (t - q) 0 * gaussianPDFReal 0 1 t =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-q ^ 2 / 2) - q * α := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht ↦ by
          dsimp only; rw [max_eq_left (sub_nonneg.mpr (mem_Ioi.mp ht).le)]; ring :
          EqOn (fun t ↦ max (t - q) 0 * gaussianPDFReal 0 1 t)
            (fun t ↦ t * gaussianPDFReal 0 1 t - q * gaussianPDFReal 0 1 t) (Ioi q)),
      integral_sub hint_t.integrableOn ((integrable_gaussianPDFReal 0 1).const_mul q).integrableOn,
      integral_const_mul, show ∫ t in Ioi q, gaussianPDFReal 0 1 t = α from by
        rw [TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf 0 one_ne_zero q, zero_sub,
          neg_div, NNReal.coe_one, Real.sqrt_one, div_one,
          TauCeti.Probability.cdf_gaussianReal_zero_one_neg, hcdf]; ring]
    let F : ℝ → ℝ := fun t ↦ -(Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2)
    have hderiv : ∀ t ∈ Ici q, HasDerivAt F (t * gaussianPDFReal 0 1 t) t := fun t _ ↦ by
      have hd_arg : HasDerivAt (fun x : ℝ ↦ -x ^ 2 / 2) (-t) t := by
        convert ((hasDerivAt_pow 2 t).neg.div_const 2) using 1; ring
      convert (hd_arg.exp.const_mul (-(Real.sqrt (2 * Real.pi))⁻¹)) using 1
      rw [TauCeti.Probability.gaussianPDFReal_zero_one]; ring_nf
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_t.integrableOn (by
      simpa [F] using (Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).atBot_div_const
          (by norm_num : (0 : ℝ) < 2))).const_mul (-(Real.sqrt (2 * Real.pi))⁻¹)), zero_sub]
    dsimp [F]; ring
  rw [← intervalIntegral.integral_Iic_add_Ioi hint_prod.integrableOn hint_prod.integrableOn,
    hIic, hIoi, zero_add]
/-- **Exact closed-form Gaussian AVaR formula**: for `μ₀ : ℝ`, `0 < σ`, `α ∈ (0, 1)`, and standard
normal quantile `q : ℝ` satisfying `(gaussianReal 0 1).real (Iic q) = 1 - α`,
`sInf (Set.range (rockafellarUryasevObj (gaussianReal μ₀ ⟨σ ^ 2, sq_nonneg σ⟩) (1 - α))) =
μ₀ + σ * Real.exp (-q ^ 2 / 2) / (α * Real.sqrt (2 * Real.pi))`, attained at `z = μ₀ + σ * q`. -/
theorem sInf_range_rockafellarUryasevObj_gaussianReal {μ₀ σ α q : ℝ} (hσ : 0 < σ)
    (hα : α ∈ Ioo 0 1) (hq : (gaussianReal 0 1).real (Iic q) = 1 - α) :
    let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    IsLeast (Set.range (rockafellarUryasevObj (gaussianReal μ₀ v) (1 - α)))
      (μ₀ + σ * Real.exp (-q ^ 2 / 2) / (α * Real.sqrt (2 * Real.pi))) ∧
    rockafellarUryasevObj (gaussianReal μ₀ v) (1 - α) (μ₀ + σ * q) =
      μ₀ + σ * Real.exp (-q ^ 2 / 2) / (α * Real.sqrt (2 * Real.pi)) := by
  intro v
  have hv : v ≠ 0 := fun hz ↦ by
    have h0 : (v : ℝ) = 0 := congrArg NNReal.toReal hz; change σ ^ 2 = 0 at h0; nlinarith
  have h1α : 1 - α ∈ Ioo 0 1 := ⟨sub_pos.mpr hα.2, by linarith [hα.1]⟩
  have hcdf_q : cdf (gaussianReal 0 1) q = 1 - α := by rwa [cdf_eq_real]
  have hμ_int : Integrable id (gaussianReal μ₀ v) :=
    (memLp_id_gaussianReal' 1 ENNReal.one_ne_top).integrable le_rfl
  have hleast := isLeast_range_rockafellarUryasevObj hμ_int h1α
  have hat := rockafellarUryasevObj_valueAtRisk hμ_int h1α
  rw [(valueAtRisk_apply _ _).trans (Measure.quantile_eq_of_cdf_eq (gaussianReal μ₀ v)
    ((TauCeti.Probability.strictMono_cdf_gaussianReal μ₀ hv).strictMonoOn _) (by
      rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one μ₀ hv,
        show √(v : ℝ) = σ from Real.sqrt_sq hσ.le, add_sub_cancel_left,
        mul_div_cancel_left₀ q hσ.ne', hcdf_q]) h1α)] at hat
  have hgauss_int : rockafellarUryasevObj (gaussianReal μ₀ v) (1 - α) (μ₀ + σ * q) =
      μ₀ + σ * Real.exp (-q ^ 2 / 2) / (α * Real.sqrt (2 * Real.pi)) := by
    rw [rockafellarUryasevObj_apply, sub_sub_cancel]
    have hmap : gaussianReal μ₀ v = (gaussianReal 0 1).map (fun t ↦ μ₀ + σ * t) := by
      rw [show (fun t : ℝ ↦ μ₀ + σ * t) = (fun s ↦ μ₀ + s) ∘ (fun t ↦ σ * t) from rfl,
        ← Measure.map_map (continuous_const_add μ₀).measurable (continuous_const_mul σ).measurable,
        gaussianReal_map_const_mul σ, gaussianReal_map_const_add μ₀, mul_zero, zero_add, mul_one]
      rfl
    have hc : Continuous fun x : ℝ ↦ max (x - (μ₀ + σ * q)) 0 :=
      (continuous_id.sub continuous_const).max continuous_const
    have hm : Measurable fun t : ℝ ↦ μ₀ + σ * t :=
      (continuous_const_add μ₀).measurable.comp (continuous_const_mul σ).measurable
    conv_lhs => rw [hmap]
    rw [integral_map hm.aemeasurable hc.aestronglyMeasurable,
      show (fun t : ℝ ↦ max ((μ₀ + σ * t) - (μ₀ + σ * q)) 0) = fun t ↦ σ * max (t - q) 0 from
        funext fun t ↦ by rw [show (μ₀ + σ * t) - (μ₀ + σ * q) = σ * (t - q) by ring,
          mul_max_of_nonneg _ _ hσ.le, mul_zero],
      integral_const_mul, integral_max_sub_gaussianReal_zero_one hcdf_q]
    have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    field_simp [hα.1.ne', hsqrt_pos.ne']; ring
  rw [← hat, hgauss_int] at hleast; exact ⟨hleast, hgauss_int⟩
private lemma hasDerivAt_poly4 (c₁ c₂ c₃ c₄ t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ c₁ * s + c₂ * s ^ 2 / 2 + c₃ * s ^ 3 / 3 + c₄ * s ^ 4 / 4)
      (c₁ + c₂ * t + c₃ * t ^ 2 + c₄ * t ^ 3) t :=
  ((((by simpa using (hasDerivAt_id t).const_mul c₁ : HasDerivAt (fun s : ℝ ↦ c₁ * s) c₁ t).add
    (by convert ((hasDerivAt_pow 2 t).const_mul c₂).div_const 2 using 1; ring)).add
    (by convert ((hasDerivAt_pow 3 t).const_mul c₃).div_const 3 using 1; ring)).add
    (by convert ((hasDerivAt_pow 4 t).const_mul c₄).div_const 4 using 1; ring))
private lemma integral_Icc_max_mul_three_regimes {x₀ η h : ℝ} (hh : 0 < h) {φ : ℝ → ℝ}
    (hφ : Continuous φ) : ∫ t in (-1 : ℝ)..1, max 0 (x₀ - η + h * t) * φ t =
      if x₀ + h ≤ η then 0
      else if η ≤ x₀ - h then ∫ t in (-1 : ℝ)..1, (x₀ - η + h * t) * φ t
      else ∫ t in ((η - x₀) / h)..1, (h * (t - (η - x₀) / h)) * φ t := by
  let a : ℝ := (η - x₀) / h
  have harg_eq : ∀ t : ℝ, x₀ - η + h * t = h * (t - a) := fun t ↦ by
    dsimp [a]; field_simp [hh.ne']; ring
  have hzero_Icc : ∀ s r : ℝ, s ≤ r → r ≤ a → ∫ t in s..r, max 0 (x₀ - η + h * t) * φ t = 0 :=
    fun s r hsr hra ↦ (intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le hsr] at ht; rw [max_eq_left (by
        rw [harg_eq]; exact mul_nonpos_of_nonneg_of_nonpos hh.le (by linarith [ht.2])),
        zero_mul]).trans intervalIntegral.integral_zero
  have hc_cont : Continuous fun t : ℝ ↦ max 0 (x₀ - η + h * t) * φ t := by fun_prop
  split_ifs with htop hbot
  · exact hzero_Icc (-1) 1 (by norm_num) ((one_le_div hh).mpr (by linarith))
  · exact intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
      have ha : a ≤ -1 := (div_le_iff₀ hh).mpr (by linarith)
      rw [max_eq_right (by rw [harg_eq]; exact mul_nonneg hh.le (by linarith [ht.1]))]
  · push Not at htop hbot
    have ha_mem : a ∈ Ioo (-1 : ℝ) 1 :=
      ⟨(lt_div_iff₀ hh).mpr (by linarith), (div_lt_iff₀ hh).mpr (by linarith)⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc_cont.intervalIntegrable (-1) a)
      (hc_cont.intervalIntegrable a 1), hzero_Icc (-1) a ha_mem.1.le le_rfl, zero_add]
    exact intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le ha_mem.2.le] at ht
      rw [harg_eq, max_eq_right (mul_nonneg hh.le (by linarith [ht.1]))]
/-- **Exact closed-form uniform-kernel stop-loss integral**: for $h > 0$,
$\int_{\mathbb{R}} \max\{0, x_0 + h z_0 - \eta\} K_{\mathrm{ball}}(z)\,dz$ equals $0$ when
$x_0 + h \le \eta$, $(x_0 + h - \eta)^2 / (4 h)$ when $\eta \in (x_0 - h, x_0 + h)$, and
$x_0 - \eta$ when $\eta \le x_0 - h$. -/
theorem integral_max_add_smul_uniformBallKernel_one (x₀ η : ℝ) {h : ℝ} (hh : 0 < h) :
    ∫ z : EuclideanSpace ℝ (Fin 1), max 0 (x₀ + h * z.ofLp 0 - η) * uniformBallKernel 1 z ∂volume =
      if x₀ + h ≤ η then 0 else if η ≤ x₀ - h then x₀ - η else (x₀ + h - η) ^ 2 / (4 * h) := by
  let B : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  have hm_iff : ∀ z : EuclideanSpace ℝ (Fin 1), z ∈ B ↔ z.ofLp 0 ∈ Icc (-1 : ℝ) 1 := fun z ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, norm_fin_one_eq_abs, mem_Icc, abs_le]
  have hvol2 : volume.real B = 2 := by
    have h1 := (isSymmetricDensityKernel_uniformBallKernel 1).integral_eq_one
    rw [show (fun z : EuclideanSpace ℝ (Fin 1) ↦ uniformBallKernel 1 z) = fun z ↦
        (volume.real B)⁻¹ * (Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) (z.ofLp 0) from
      funext fun z ↦ by
        rw [uniformBallKernel_apply]; by_cases hz : z ∈ B
        · rw [indicator_of_mem hz, indicator_of_mem ((hm_iff z).mp hz)]
        · rw [indicator_of_notMem hz, indicator_of_notMem fun hm ↦ hz ((hm_iff z).mpr hm)],
      integral_fin_one_eq_real (fun t ↦ (volume.real B)⁻¹ * (Icc (-1 : ℝ) 1).indicator
        (fun _ ↦ (1 : ℝ)) t), integral_const_mul, integral_indicator_const 1 measurableSet_Icc,
      Real.volume_real_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 1), smul_eq_mul, mul_one] at h1
    have hpos : volume.real B ≠ 0 := fun hz ↦ by simp [hz] at h1
    field_simp [hpos] at h1; linarith
  have heq_real : (fun z : EuclideanSpace ℝ (Fin 1) ↦
        max 0 (x₀ + h * z.ofLp 0 - η) * uniformBallKernel 1 z) = fun z ↦ (Icc (-1 : ℝ) 1).indicator
        (fun t : ℝ ↦ (1 / 2 : ℝ) * (max 0 (x₀ - η + h * t) * 1)) (z.ofLp 0) :=
    funext fun z ↦ by
      rw [uniformBallKernel_apply, hvol2]; by_cases hz : z ∈ B
      · rw [indicator_of_mem hz, indicator_of_mem ((hm_iff z).mp hz), mul_one,
          show x₀ + h * z.ofLp 0 - η = x₀ - η + h * z.ofLp 0 by ring]; ring
      · rw [indicator_of_notMem hz, indicator_of_notMem fun hm ↦ hz ((hm_iff z).mpr hm),
          mul_zero, mul_zero]
  rw [heq_real, integral_fin_one_eq_real, integral_indicator measurableSet_Icc,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    intervalIntegral.integral_const_mul, integral_Icc_max_mul_three_regimes hh continuous_const]
  split_ifs with htop hbot
  · rw [mul_zero]
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ by convert hasDerivAt_poly4 (x₀ - η) h 0 0 t using 1; ring)
      ((by fun_prop : Continuous fun t : ℝ ↦ (x₀ - η + h * t) * 1).intervalIntegrable (-1) 1)]
    ring
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ by
        convert hasDerivAt_poly4 (-h * ((η - x₀) / h)) h 0 0 t using 1; ring)
      ((by fun_prop : Continuous fun t : ℝ ↦ (h * (t - (η - x₀) / h)) * 1).intervalIntegrable
        ((η - x₀) / h) 1)]
    field_simp [hh.ne']; ring
/-- **Exact closed-form Epanechnikov-kernel stop-loss integral**: for $h > 0$,
$\int_{\mathbb{R}} \max\{0, x_0 + h z_0 - \eta\} K_{\mathrm{Ep}}(z)\,dz$ equals $0$ when
$x_0 + h \le \eta$, $(x_0 + h - \eta)^3 (3 h + \eta - x_0) / (16 h^3)$ when
$\eta \in (x_0 - h, x_0 + h)$, and $x_0 - \eta$ when $\eta \le x_0 - h$. -/
theorem integral_max_add_smul_epanechnikovKernel1D (x₀ η : ℝ) {h : ℝ} (hh : 0 < h) :
    ∫ z : EuclideanSpace ℝ (Fin 1), max 0 (x₀ + h * z.ofLp 0 - η) * epanechnikovKernel1D z ∂volume =
      if x₀ + h ≤ η then 0 else if η ≤ x₀ - h then x₀ - η
      else (x₀ + h - η) ^ 3 * (3 * h + η - x₀) / (16 * h ^ 3) := by
  have heq_real : (fun z : EuclideanSpace ℝ (Fin 1) ↦
        max 0 (x₀ + h * z.ofLp 0 - η) * epanechnikovKernel1D z) = fun z ↦ (Icc (-1 : ℝ) 1).indicator
        (fun t : ℝ ↦ (3 / 4 : ℝ) * (max 0 (x₀ - η + h * t) * (1 - t ^ 2))) (z.ofLp 0) :=
    funext fun z ↦ by
      simp only [epanechnikovKernel1D_apply]; by_cases hz : |z.ofLp 0| ≤ 1
      · have hm : z.ofLp 0 ∈ Icc (-1 : ℝ) 1 := abs_le.mp hz
        simp only [hz, ↓reduceIte, indicator_of_mem hm]
        rw [show x₀ + h * z.ofLp 0 - η = x₀ - η + h * z.ofLp 0 by ring]; ring
      · have hm : z.ofLp 0 ∉ Icc (-1 : ℝ) 1 := fun hmem ↦ hz (abs_le.mpr hmem)
        simp only [hz, ↓reduceIte, mul_zero, indicator_of_notMem hm]
  rw [heq_real, integral_fin_one_eq_real, integral_indicator measurableSet_Icc,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    intervalIntegral.integral_const_mul,
    integral_Icc_max_mul_three_regimes hh (by fun_prop : Continuous fun t : ℝ ↦ 1 - t ^ 2)]
  split_ifs with htop hbot
  · rw [mul_zero]
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ by convert hasDerivAt_poly4 (x₀ - η) h (-(x₀ - η)) (-h) t using 1; ring)
      ((by fun_prop : Continuous fun t : ℝ ↦ (x₀ - η + h * t) * (1 - t ^ 2)).intervalIntegrable
        (-1) 1)]
    ring
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ by
        convert hasDerivAt_poly4 (-h * ((η - x₀) / h)) h (h * ((η - x₀) / h)) (-h) t using 1
        ring)
      ((by fun_prop : Continuous fun t : ℝ ↦
        h * (t - (η - x₀) / h) * (1 - t ^ 2)).intervalIntegrable ((η - x₀) / h) 1)]
    field_simp [hh.ne']; ring
/-- Active `[Nontrivial]` witness for portfolio allocation, exact Gaussian AVaR, and smoothed
stop-loss integrals: verifies non-vacuity and separation of `portfolioFeasibleSet` on
`EuclideanSpace ℝ (Fin 2)` together with exact median Gaussian AVaR (`q = 0`, `α = 1 / 2`) and
exact uniform and Epanechnikov smoothed call integrals at `η = x₀` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem exists_nontrivial_portfolioAVaR_and_gaussian_witness :
    let U₂ := portfolioFeasibleSet (1 : ℝ) (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ))
    Nontrivial (EuclideanSpace ℝ (Fin 1)) ∧ Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      (WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 / 2 : ℝ) else 1 / 2)) ∈ U₂ ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∉ U₂ ∧
      (∀ (x₀ : ℝ) (h : ℝ), 0 < h →
        ∫ z : EuclideanSpace ℝ (Fin 1),
          max 0 (x₀ + h * z.ofLp 0 - x₀) * uniformBallKernel 1 z ∂volume = h / 4 ∧
        ∫ z : EuclideanSpace ℝ (Fin 1),
          max 0 (x₀ + h * z.ofLp 0 - x₀) * epanechnikovKernel1D z ∂volume = 3 * h / 16) ∧
      (sInf (Set.range (rockafellarUryasevObj (gaussianReal 10 ⟨3, by norm_num⟩) (1 - 1 / 2))) =
        10 + Real.sqrt 3 / ((1 / 2 : ℝ) * Real.sqrt (2 * Real.pi))) := by
  intro U₂
  obtain ⟨hnt2, hmem2, hnot2⟩ := exists_mem_portfolioFeasibleSet_fin2
  refine ⟨⟨0, EuclideanSpace.single 0 1, fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h; norm_num at h0⟩,
    hnt2, hmem2, hnot2, fun x₀ h hh ↦ ?_, ?_⟩
  · have hu := integral_max_add_smul_uniformBallKernel_one x₀ x₀ hh
    have he := integral_max_add_smul_epanechnikovKernel1D x₀ x₀ hh
    simp only [show ¬x₀ + h ≤ x₀ by linarith, show ¬x₀ ≤ x₀ - h by linarith, ↓reduceIte] at hu he
    exact ⟨hu.trans (by field_simp [hh.ne']; ring), he.trans (by field_simp [hh.ne']; ring)⟩
  · have hq0 : (gaussianReal 0 1).real (Iic 0) = 1 - 1 / 2 := by
      rw [← cdf_eq_real, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]; norm_num
    have hres := sInf_range_rockafellarUryasevObj_gaussianReal (μ₀ := 10) (σ := Real.sqrt 3)
      (α := 1 / 2) (q := 0) (Real.sqrt_pos.mpr (by norm_num)) ⟨by norm_num, by norm_num⟩ hq0
    rw [show (⟨(Real.sqrt 3) ^ 2, sq_nonneg _⟩ : ℝ≥0) = ⟨3, by norm_num⟩ from
      Subtype.ext (Real.sq_sqrt (by norm_num))] at hres
    simpa using hres.1.csInf_eq
end UnivariateAVaRAndGaussian
end Papers.arxiv_2103_07553
end
