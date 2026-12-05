module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick S. Hagan, Andrew Lesniewski,
   Georgios E. Skoufis, Diana E. Woodward, "Portfolio risk allocation through Shapley value",
   arXiv:2103.05453 (v1), https://arxiv.org/abs/2103.05453, DOI:
   https://doi.org/10.13140/RG.2.2.34681.80484. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.ItoFormula.MultiItoProcess.Basic
public import PaperLib.Probability.StochasticCalculus.QuadraticVariation.Bracket
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Covariance

import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Smooth

/-!
# Normal Black–Scholes Greeks, Chain Rule, and SABR Quadratic Covariation

Formalizes the calculus and stochastic-process foundations of Section 4.1 of
Hagan, Lesniewski, Skoufis, and Woodward (2021), *Portfolio risk allocation through Shapley value*
(`arXiv:2103.05453v1`), under standard Lean axioms.

* **Main declarations**: `normalDPlus`, `normalDMinus`, `normalCallPrice`, `normalPutPrice`,
  `hasFDerivAt_normalCallPrice`, `hasFDerivAt_normalPutPrice`, `contDiffOn_normalCallPrice`,
  `contDiffOn_normalPutPrice`, `bachelier_pde_deriv`, `compositeOptionValue`,
  `hasFDerivAt_compositeOptionValue`, `secondOrderGreeks_eq_of_dσImp_F_zero_dσImp_σ_one`,
  `quadSmile_normalCall_forward_greeks`, `sabrBrownian{W,WPerp,Z,ZPerp}`,
  `sabrForward_vol_itoCovariation`, `sabrVol_itoQuadVar`, `sabrOrthDelta_vol_itoCovariation`.
* **Source discrepancies**:
  - `main.tex:510` omits `√(1 - ρ²)` in `dσ^⊥_t = α σ_t dW^⊥_t` (`sabrVolDiff` uses
    `α σ_t √(1 - ρ²)`; counterexample in `SABRStochasticCalculus.lean`).
  - `main.tex:531–540` omits `∂σ^imp/∂F` and `∂σ^imp/∂σ` chain-rule terms in `Γ`, `VA`, `VO`
    (`secondOrderGreeks_eq_of_dσImp_F_zero_dσImp_σ_one`; `quadSmileVol` counterexample in
    `DerivativesAttribution.lean`).
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter TauCeti TauCeti.Probability
open scoped NNReal Topology

namespace Papers.arxiv_2103_05453

/-! ### 1. Normal Black–Scholes (Bachelier) pricing, total derivative, and exact Greeks -/

/-- Normalized moneyness `d_+ = (F - K) / (σ √τ)` in the normal Black–Scholes model. -/
def normalDPlus (τ F K σ : ℝ) : ℝ := (F - K) / (σ * Real.sqrt τ)
theorem normalDPlus_def (τ F K σ : ℝ) :
    normalDPlus τ F K σ = (F - K) / (σ * Real.sqrt τ) := by rw [normalDPlus.eq_def]

/-- Normalized moneyness `d_- = -(F - K) / (σ √τ)` in the normal Black–Scholes model. -/
def normalDMinus (τ F K σ : ℝ) : ℝ := -((F - K) / (σ * Real.sqrt τ))
theorem normalDMinus_def (τ F K σ : ℝ) :
    normalDMinus τ F K σ = -((F - K) / (σ * Real.sqrt τ)) := by rw [normalDMinus.eq_def]

/-- Symmetry `d_- = -d_+` between normal Black–Scholes moneyness parameters. -/
theorem normalDMinus_eq_neg_normalDPlus (τ F K σ : ℝ) :
    normalDMinus τ F K σ = -normalDPlus τ F K σ := by rw [normalDMinus_def, normalDPlus_def]

/-- Normal Black–Scholes European call option price `σ √τ (d_+ N(d_+) + N'(d_+))`. -/
def normalCallPrice (τ F K σ : ℝ) : ℝ :=
  σ * Real.sqrt τ *
    (normalDPlus τ F K σ * cdf (gaussianReal 0 1) (normalDPlus τ F K σ) +
      gaussianPDFReal 0 1 (normalDPlus τ F K σ))
theorem normalCallPrice_def (τ F K σ : ℝ) :
    normalCallPrice τ F K σ =
      σ * Real.sqrt τ *
        (normalDPlus τ F K σ * cdf (gaussianReal 0 1) (normalDPlus τ F K σ) +
          gaussianPDFReal 0 1 (normalDPlus τ F K σ)) := by rw [normalCallPrice.eq_def]

/-- Normal Black–Scholes European put option price `σ √τ (d_- N(d_-) + N'(d_-))`. -/
def normalPutPrice (τ F K σ : ℝ) : ℝ :=
  σ * Real.sqrt τ *
    (normalDMinus τ F K σ * cdf (gaussianReal 0 1) (normalDMinus τ F K σ) +
      gaussianPDFReal 0 1 (normalDMinus τ F K σ))
theorem normalPutPrice_def (τ F K σ : ℝ) :
    normalPutPrice τ F K σ =
      σ * Real.sqrt τ *
        (normalDMinus τ F K σ * cdf (gaussianReal 0 1) (normalDMinus τ F K σ) +
          gaussianPDFReal 0 1 (normalDMinus τ F K σ)) := by rw [normalPutPrice.eq_def]

private lemma gaussianPDFReal_zero_one_neg (x : ℝ) :
    gaussianPDFReal 0 1 (-x) = gaussianPDFReal 0 1 x := by
  simp only [gaussianPDFReal_def, sub_zero, neg_sq]

private lemma normalBachelierFactor_nonneg (x : ℝ) :
    0 ≤ x * cdf (gaussianReal 0 1) x + gaussianPDFReal 0 1 x := by
  rcases le_or_gt x 0 with hx | hx
  · have hcdf : cdf (gaussianReal 0 1) x = gaussianQ (-x) := by rw [gaussianQ_eq_cdf_neg, neg_neg]
    have hlt := mul_gaussianQ_lt_gaussianPDFReal (-x)
    rw [gaussianPDFReal_zero_one_neg] at hlt; rw [hcdf]; linarith
  · exact add_nonneg (mul_nonneg hx.le (cdf_nonneg _ _)) (gaussianPDFReal_nonneg 0 1 x)

/-- Put–call parity in the normal Black–Scholes model: `C - P = F - K` for `0 < σ` and `0 < τ`. -/
theorem normalCallPrice_sub_normalPutPrice {τ F K σ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) :
    normalCallPrice τ F K σ - normalPutPrice τ F K σ = F - K := by
  rw [normalCallPrice_def, normalPutPrice_def, normalDMinus_eq_neg_normalDPlus,
    TauCeti.Probability.cdf_gaussianReal_zero_one_neg, gaussianPDFReal_zero_one_neg,
    normalDPlus_def]
  field_simp [hσ.ne', (Real.sqrt_pos.mpr hτ).ne']; ring

/-- Nonnegativity of the normal Black–Scholes call price for `0 ≤ σ`. -/
theorem normalCallPrice_nonneg (τ F K : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) : 0 ≤ normalCallPrice τ F K σ := by
  rw [normalCallPrice_def]
  exact mul_nonneg (mul_nonneg hσ (Real.sqrt_nonneg τ)) (normalBachelierFactor_nonneg _)

/-- Nonnegativity of the normal Black–Scholes put price for `0 ≤ σ`. -/
theorem normalPutPrice_nonneg (τ F K : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) : 0 ≤ normalPutPrice τ F K σ := by
  rw [normalPutPrice_def]
  exact mul_nonneg (mul_nonneg hσ (Real.sqrt_nonneg τ)) (normalBachelierFactor_nonneg _)

/-- Linear functional `(u, v, w) ↦ a * u + b * v + c * w` on `ℝ × ℝ × ℝ`. -/
def triLinearMap (a b c : ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  a • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
    b • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
    c • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
theorem triLinearMap_def (a b c : ℝ) : triLinearMap a b c =
    a • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
      b • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
      c • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) := by
  rw [triLinearMap.eq_def]

@[simp, grind =] theorem triLinearMap_apply (a b c : ℝ) (p : ℝ × ℝ × ℝ) :
    triLinearMap a b c p = a * p.1 + b * p.2.1 + c * p.2.2 := by
  simp only [triLinearMap_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', add_apply, smul_apply, smul_eq_mul]

private lemma hasDerivAt_bachelierCore (x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ u * cdf (gaussianReal 0 1) u + gaussianPDFReal 0 1 u)
      (cdf (gaussianReal 0 1) x) x := by
  have hcdf := TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x
  refine (((hasDerivAt_id x).mul hcdf).add
    (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x)).congr_deriv ?_
  simp only [id_eq, one_mul, NNReal.coe_one, sub_zero, div_one]; ring

private lemma hasDerivAt_of_triLinear_fst {f : ℝ × ℝ × ℝ → ℝ} {a b c x y z : ℝ}
    (hf : HasFDerivAt f (triLinearMap a b c) (x, y, z)) :
    HasDerivAt (fun x' ↦ f (x', y, z)) a x :=
  (hf.comp_hasDerivAt x (HasDerivAt.prodMk (hasDerivAt_id x)
    (hasDerivAt_const x (y, z)))).congr_deriv (by simp)
private lemma hasDerivAt_of_triLinear_snd {f : ℝ × ℝ × ℝ → ℝ} {a b c x y z : ℝ}
    (hf : HasFDerivAt f (triLinearMap a b c) (x, y, z)) :
    HasDerivAt (fun y' ↦ f (x, y', z)) b y :=
  (hf.comp_hasDerivAt y (HasDerivAt.prodMk (hasDerivAt_const y x)
    (HasDerivAt.prodMk (hasDerivAt_id y) (hasDerivAt_const y z)))).congr_deriv (by simp)
private lemma hasDerivAt_of_triLinear_trd {f : ℝ × ℝ × ℝ → ℝ} {a b c x y z : ℝ}
    (hf : HasFDerivAt f (triLinearMap a b c) (x, y, z)) :
    HasDerivAt (fun z' ↦ f (x, y, z')) c z :=
  (hf.comp_hasDerivAt z (HasDerivAt.prodMk (hasDerivAt_const z x)
    (HasDerivAt.prodMk (hasDerivAt_const z y) (hasDerivAt_id z)))).congr_deriv (by simp)

private lemma hasFDerivAt_coord_snd (p : ℝ × ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
  hasFDerivAt_fst.comp p hasFDerivAt_snd
private lemma hasFDerivAt_coord_trd (p : ℝ × ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
  hasFDerivAt_snd.comp p hasFDerivAt_snd
private lemma hasFDerivAt_coord_sqrt {τ F σ : ℝ} (hτ : 0 < τ) :
    HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ Real.sqrt q.1)
      ((1 / (2 * Real.sqrt τ)) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) (τ, F, σ) :=
  ((Real.hasDerivAt_sqrt hτ.ne').comp_hasFDerivAt (τ, F, σ) hasFDerivAt_fst).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨u, v, w⟩ ↦ by simp [smul_eq_mul, mul_comm])

private lemma hasFDerivAt_volSqrt {τ F σ : ℝ} (hτ : 0 < τ) :
    HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.2.2 * Real.sqrt q.1)
      (triLinearMap (σ / (2 * Real.sqrt τ)) 0 (Real.sqrt τ)) (τ, F, σ) := by
  refine ((hasFDerivAt_coord_trd (τ, F, σ)).mul (hasFDerivAt_coord_sqrt hτ)).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨u, v, w⟩ ↦ ?_)
  simp [triLinearMap_apply, smul_eq_mul]; ring

private lemma hasFDerivAt_normalDPlus {τ F K σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) :
    HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ normalDPlus p.1 p.2.1 K p.2.2)
      (triLinearMap (-normalDPlus τ F K σ / (2 * τ)) (1 / (σ * Real.sqrt τ))
        (-normalDPlus τ F K σ / σ)) (τ, F, σ) := by
  have hinv := (hasDerivAt_inv (mul_ne_zero hσ.ne' (Real.sqrt_pos.mpr hτ).ne')).comp_hasFDerivAt
    (τ, F, σ) (hasFDerivAt_volSqrt hτ)
  refine ((((hasFDerivAt_coord_snd (τ, F, σ)).sub_const K).mul hinv).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨u, v, w⟩ ↦ ?_)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun p ↦ by
      simp only [Function.comp_apply, Pi.mul_apply, normalDPlus_def, div_eq_mul_inv])
  simp only [triLinearMap_apply, Function.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', add_apply, smul_apply,
    smul_eq_mul, normalDPlus_def]
  field_simp [hσ.ne', (Real.sqrt_pos.mpr hτ).ne', hτ.ne']; ring_nf; simp only [Real.sq_sqrt hτ.le]

/-- Total Fréchet derivative of `(τ, F, σ) ↦ normalCallPrice τ F K σ` for `0 < τ`, `0 < σ`. -/
theorem hasFDerivAt_normalCallPrice {τ F K σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) :
    HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ normalCallPrice p.1 p.2.1 K p.2.2)
      (triLinearMap ((σ / (2 * Real.sqrt τ)) * gaussianPDFReal 0 1 (normalDPlus τ F K σ))
        (cdf (gaussianReal 0 1) (normalDPlus τ F K σ))
        (Real.sqrt τ * gaussianPDFReal 0 1 (normalDPlus τ F K σ))) (τ, F, σ) := by
  have hcore := (hasDerivAt_bachelierCore (normalDPlus τ F K σ)).comp_hasFDerivAt (τ, F, σ)
    (hasFDerivAt_normalDPlus hτ hσ)
  refine (((hasFDerivAt_volSqrt hτ).mul hcore).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨u, v, w⟩ ↦ ?_)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by simp only [Function.comp_apply, Pi.mul_apply,
      normalCallPrice_def])
  simp only [triLinearMap_apply, Function.comp_apply, add_apply, smul_apply, smul_eq_mul,
    normalDPlus_def]
  field_simp [hσ.ne', (Real.sqrt_pos.mpr hτ).ne', hτ.ne']
  ring_nf; simp only [Real.sq_sqrt hτ.le]; ring

/-- Total Fréchet derivative of `(τ, F, σ) ↦ normalPutPrice τ F K σ` for `0 < τ`, `0 < σ`. -/
theorem hasFDerivAt_normalPutPrice {τ F K σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) :
    HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ normalPutPrice p.1 p.2.1 K p.2.2)
      (triLinearMap ((σ / (2 * Real.sqrt τ)) * gaussianPDFReal 0 1 (normalDPlus τ F K σ))
        (-cdf (gaussianReal 0 1) (normalDMinus τ F K σ))
        (Real.sqrt τ * gaussianPDFReal 0 1 (normalDPlus τ F K σ))) (τ, F, σ) := by
  have hopen : IsOpen {p : ℝ × ℝ × ℝ | 0 < p.1 ∧ 0 < p.2.2} :=
    (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_const (continuous_snd.comp continuous_snd))
  refine (((hasFDerivAt_normalCallPrice (K := K) hτ hσ).sub
    ((hasFDerivAt_coord_snd (τ, F, σ)).sub_const K)).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨u, v, w⟩ ↦ ?_)).congr_of_eventuallyEq ?_
  · simp only [triLinearMap_apply, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      normalDMinus_eq_neg_normalDPlus, cdf_gaussianReal_zero_one_neg]
    ring
  · filter_upwards [hopen.mem_nhds ⟨hτ, hσ⟩] with p hp
    dsimp only [Pi.sub_apply]
    linarith [normalCallPrice_sub_normalPutPrice (τ := p.1) (F := p.2.1) (K := K) hp.2 hp.1]

/-- Fréchet derivative of normal call delta `N(d_+)`. -/
theorem hasFDerivAt_normalCallDelta {τ F K σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) :
    HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ cdf (gaussianReal 0 1) (normalDPlus p.1 p.2.1 K p.2.2))
      (triLinearMap
        ((-normalDPlus τ F K σ / (2 * τ)) * gaussianPDFReal 0 1 (normalDPlus τ F K σ))
        (gaussianPDFReal 0 1 (normalDPlus τ F K σ) / (σ * Real.sqrt τ))
        (-(normalDPlus τ F K σ / σ) * gaussianPDFReal 0 1 (normalDPlus τ F K σ))) (τ, F, σ) := by
  have hcdf := TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero (normalDPlus τ F K σ)
  refine (hcdf.comp_hasFDerivAt (τ, F, σ) (hasFDerivAt_normalDPlus hτ hσ)).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨u, v, w⟩ ↦ ?_)
  simp only [triLinearMap_apply, smul_apply, smul_eq_mul]; ring

/-- Fréchet derivative of normal call vega `√τ N'(d_+)`. -/
theorem hasFDerivAt_normalCallVega {τ F K σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) :
    HasFDerivAt
      (fun p : ℝ × ℝ × ℝ ↦ Real.sqrt p.1 * gaussianPDFReal 0 1 (normalDPlus p.1 p.2.1 K p.2.2))
      (triLinearMap
        ((1 / (2 * Real.sqrt τ) + (normalDPlus τ F K σ) ^ 2 / (2 * Real.sqrt τ)) *
          gaussianPDFReal 0 1 (normalDPlus τ F K σ))
        (-(normalDPlus τ F K σ / σ) * gaussianPDFReal 0 1 (normalDPlus τ F K σ))
        (((normalDPlus τ F K σ) ^ 2 * Real.sqrt τ / σ) *
          gaussianPDFReal 0 1 (normalDPlus τ F K σ))) (τ, F, σ) := by
  have hpdf := (hasDerivAt_gaussianPDFReal 0 1 (normalDPlus τ F K σ)).comp_hasFDerivAt
    (τ, F, σ) (hasFDerivAt_normalDPlus hτ hσ)
  refine ((hasFDerivAt_coord_sqrt hτ).mul hpdf).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨u, v, w⟩ ↦ ?_)
  simp only [triLinearMap_apply, Function.comp_apply, ContinuousLinearMap.coe_fst', add_apply,
    smul_apply, smul_eq_mul, NNReal.coe_one, sub_zero, div_one]
  field_simp [hσ.ne', (Real.sqrt_pos.mpr hτ).ne', hτ.ne']
  ring_nf; simp only [Real.sq_sqrt hτ.le]; ring

/-- Exact forward derivative (delta) of `normalCallPrice`: `∂B_call/∂F = N(d_+)`. -/
theorem hasDerivAt_normalCallPrice_forward {τ F K σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) :
    HasDerivAt (fun F' ↦ normalCallPrice τ F' K σ)
      (cdf (gaussianReal 0 1) (normalDPlus τ F K σ)) F :=
  hasDerivAt_of_triLinear_snd (hasFDerivAt_normalCallPrice hτ hσ)

/-- Exact forward derivative (delta) of `normalPutPrice`: `∂B_put/∂F = -N(d_-)`. -/
theorem hasDerivAt_normalPutPrice_forward {τ F K σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) :
    HasDerivAt (fun F' ↦ normalPutPrice τ F' K σ)
      (-cdf (gaussianReal 0 1) (normalDMinus τ F K σ)) F := by
  refine (((hasDerivAt_normalCallPrice_forward (K := K) hτ hσ).sub
    ((hasDerivAt_id F).sub_const K)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun F' ↦ by
        dsimp only [Pi.sub_apply, id_eq]
        linarith [normalCallPrice_sub_normalPutPrice (F := F') (K := K) hσ hτ])).congr_deriv ?_
  rw [normalDMinus_eq_neg_normalDPlus, cdf_gaussianReal_zero_one_neg]; ring

/-- Exact volatility derivative (vega) of `normalCallPrice`: `∂B_call/∂σ = √τ N'(d_+)`. -/
theorem hasDerivAt_normalCallPrice_vol {τ F K σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) :
    HasDerivAt (fun σ' ↦ normalCallPrice τ F K σ')
      (Real.sqrt τ * gaussianPDFReal 0 1 (normalDPlus τ F K σ)) σ :=
  hasDerivAt_of_triLinear_trd (hasFDerivAt_normalCallPrice hτ hσ)

/-- Exact volatility derivative (vega) of `normalPutPrice`: `∂B_put/∂σ = √τ N'(d_+)`. -/
theorem hasDerivAt_normalPutPrice_vol {τ F K σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) :
    HasDerivAt (fun σ' ↦ normalPutPrice τ F K σ')
      (Real.sqrt τ * gaussianPDFReal 0 1 (normalDPlus τ F K σ)) σ := by
  refine ((hasDerivAt_normalCallPrice_vol hτ hσ).sub_const (F - K)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hσ] with σ' hσ'
  linarith [normalCallPrice_sub_normalPutPrice (τ := τ) (F := F) (K := K) hσ' hτ]

/-- Exact maturity derivative (minus theta) of `normalCallPrice`. -/
theorem hasDerivAt_normalCallPrice_tau {τ F K σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) :
    HasDerivAt (fun τ' ↦ normalCallPrice τ' F K σ)
      ((σ / (2 * Real.sqrt τ)) * gaussianPDFReal 0 1 (normalDPlus τ F K σ)) τ :=
  hasDerivAt_of_triLinear_fst (hasFDerivAt_normalCallPrice hτ hσ)

/-- Exact maturity derivative (minus theta) of `normalPutPrice`. -/
theorem hasDerivAt_normalPutPrice_tau {τ F K σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) :
    HasDerivAt (fun τ' ↦ normalPutPrice τ' F K σ)
      ((σ / (2 * Real.sqrt τ)) * gaussianPDFReal 0 1 (normalDPlus τ F K σ)) τ := by
  refine ((hasDerivAt_normalCallPrice_tau hτ hσ).sub_const (F - K)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hτ] with τ' hτ'
  linarith [normalCallPrice_sub_normalPutPrice (τ := τ') (F := F) (K := K) hσ hτ']

/-- Second forward derivative (gamma) of `normalCallPrice`: `∂²B_call/∂F² = N'(d_+) / (σ √τ)`. -/
theorem hasDerivAt_normalCallDelta_forward {τ F K σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) :
    HasDerivAt (fun F' ↦ cdf (gaussianReal 0 1) (normalDPlus τ F' K σ))
      (gaussianPDFReal 0 1 (normalDPlus τ F K σ) / (σ * Real.sqrt τ)) F :=
  hasDerivAt_of_triLinear_snd (hasFDerivAt_normalCallDelta hτ hσ)

/-- `deriv`-based statement of `normalCallPrice` gamma for `0 < τ`, `0 < σ`. -/
theorem hasDerivAt_deriv_normalCallPrice_forward_forward {τ F K σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) :
    HasDerivAt (fun F' ↦ deriv (fun u ↦ normalCallPrice τ u K σ) F')
      (gaussianPDFReal 0 1 (normalDPlus τ F K σ) / (σ * Real.sqrt τ)) F :=
  (hasDerivAt_normalCallDelta_forward hτ hσ).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ (hasDerivAt_normalCallPrice_forward hτ hσ).deriv)

/-- `deriv`-based statement of `normalPutPrice` gamma for `0 < τ`, `0 < σ`. -/
theorem hasDerivAt_deriv_normalPutPrice_forward_forward {τ F K σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) :
    HasDerivAt (fun F' ↦ deriv (fun u ↦ normalPutPrice τ u K σ) F')
      (gaussianPDFReal 0 1 (normalDPlus τ F K σ) / (σ * Real.sqrt τ)) F := by
  refine ((hasDerivAt_deriv_normalCallPrice_forward_forward hτ hσ).sub_const 1
    ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun F' ↦ ?_)
  dsimp only
  rw [(hasDerivAt_normalPutPrice_forward (F := F') hτ hσ).deriv,
    (hasDerivAt_normalCallPrice_forward (F := F') hτ hσ).deriv, normalDMinus_eq_neg_normalDPlus,
    cdf_gaussianReal_zero_one_neg]; ring

/-- Mixed second partial (vanna) of `normalCallPrice`: `∂²B_call/(∂F ∂σ) = -(d_+/σ) N'(d_+)`. -/
theorem hasDerivAt_normalCallDelta_vol {τ F K σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) :
    HasDerivAt (fun σ' ↦ cdf (gaussianReal 0 1) (normalDPlus τ F K σ'))
      (-(normalDPlus τ F K σ / σ) * gaussianPDFReal 0 1 (normalDPlus τ F K σ)) σ :=
  hasDerivAt_of_triLinear_trd (hasFDerivAt_normalCallDelta hτ hσ)

/-- `deriv`-based mixed second partial (vanna) of `normalCallPrice`:
`∂²B_call/(∂F ∂σ) = -(d_+ / σ) N'(d_+)`. -/
theorem hasDerivAt_deriv_normalCallPrice_forward_vol {τ F K σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) :
    HasDerivAt (fun σ' ↦ deriv (fun u ↦ normalCallPrice τ u K σ') F)
      (-(normalDPlus τ F K σ / σ) * gaussianPDFReal 0 1 (normalDPlus τ F K σ)) σ := by
  refine (hasDerivAt_normalCallDelta_vol hτ hσ).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hσ] with σ' hσ'
  exact (hasDerivAt_normalCallPrice_forward hτ hσ').deriv

/-- `deriv`-based mixed second partial (vanna) of `normalPutPrice`:
`∂²B_put/(∂F ∂σ) = -(d_+ / σ) N'(d_+)`. -/
theorem hasDerivAt_deriv_normalPutPrice_forward_vol {τ F K σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) :
    HasDerivAt (fun σ' ↦ deriv (fun u ↦ normalPutPrice τ u K σ') F)
      (-(normalDPlus τ F K σ / σ) * gaussianPDFReal 0 1 (normalDPlus τ F K σ)) σ := by
  refine ((hasDerivAt_normalCallDelta_vol hτ hσ).sub_const 1).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hσ] with σ' hσ'
  rw [(hasDerivAt_normalPutPrice_forward hτ hσ').deriv, normalDMinus_eq_neg_normalDPlus,
    cdf_gaussianReal_zero_one_neg]; ring

/-- Schwarz symmetry for `normalCallPrice` vanna: `∂(vega)/∂F = -(d_+ / σ) N'(d_+)`. -/
theorem hasDerivAt_normalCallVega_forward {τ F K σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) :
    HasDerivAt (fun F' ↦ Real.sqrt τ * gaussianPDFReal 0 1 (normalDPlus τ F' K σ))
      (-(normalDPlus τ F K σ / σ) * gaussianPDFReal 0 1 (normalDPlus τ F K σ)) F :=
  hasDerivAt_of_triLinear_snd (hasFDerivAt_normalCallVega hτ hσ)

/-- Second volatility derivative (volga) of `normalCallPrice`. -/
theorem hasDerivAt_normalCallVega_vol {τ F K σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) :
    HasDerivAt (fun σ' ↦ Real.sqrt τ * gaussianPDFReal 0 1 (normalDPlus τ F K σ'))
      (((normalDPlus τ F K σ) ^ 2 * Real.sqrt τ / σ) *
        gaussianPDFReal 0 1 (normalDPlus τ F K σ)) σ :=
  hasDerivAt_of_triLinear_trd (hasFDerivAt_normalCallVega hτ hσ)

/-- `deriv`-based second volatility derivative (volga) of `normalCallPrice`:
`∂²B_call/∂σ² = (d_+^2 √τ / σ) N'(d_+)`. -/
theorem hasDerivAt_deriv_normalCallPrice_vol_vol {τ F K σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) :
    HasDerivAt (fun σ' ↦ deriv (fun u ↦ normalCallPrice τ F K u) σ')
      (((normalDPlus τ F K σ) ^ 2 * Real.sqrt τ / σ) *
        gaussianPDFReal 0 1 (normalDPlus τ F K σ)) σ := by
  refine (hasDerivAt_normalCallVega_vol hτ hσ).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hσ] with σ' hσ'
  exact (hasDerivAt_normalCallPrice_vol hτ hσ').deriv

/-- `deriv`-based second volatility derivative (volga) of `normalPutPrice`:
`∂²B_put/∂σ² = (d_+^2 √τ / σ) N'(d_+)`. -/
theorem hasDerivAt_deriv_normalPutPrice_vol_vol {τ F K σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) :
    HasDerivAt (fun σ' ↦ deriv (fun u ↦ normalPutPrice τ F K u) σ')
      (((normalDPlus τ F K σ) ^ 2 * Real.sqrt τ / σ) *
        gaussianPDFReal 0 1 (normalDPlus τ F K σ)) σ := by
  refine (hasDerivAt_normalCallVega_vol hτ hσ).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hσ] with σ' hσ'
  exact (hasDerivAt_normalPutPrice_vol hτ hσ').deriv

/-- Bachelier PDE identity in closed form: `∂B/∂τ = (1/2) σ² ∂²B/∂F²` for `0 < τ`, `σ ≠ 0`. -/
theorem bachelier_pde {τ F K σ : ℝ} (hτ : 0 < τ) (hσ : σ ≠ 0) :
    (σ / (2 * Real.sqrt τ)) * gaussianPDFReal 0 1 (normalDPlus τ F K σ) =
      (1 / 2) * σ ^ 2 * (gaussianPDFReal 0 1 (normalDPlus τ F K σ) / (σ * Real.sqrt τ)) := by
  field_simp [hσ, (Real.sqrt_pos.mpr hτ).ne']

/-- Bachelier PDE expressed directly in terms of `deriv` of `normalCallPrice`. -/
theorem bachelier_pde_deriv {τ F K σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) :
    deriv (fun τ' ↦ normalCallPrice τ' F K σ) τ =
      (1 / 2) * σ ^ 2 * deriv (fun F' ↦ deriv (fun u ↦ normalCallPrice τ u K σ) F') F := by
  rw [(hasDerivAt_normalCallPrice_tau hτ hσ).deriv,
    (hasDerivAt_deriv_normalCallPrice_forward_forward hτ hσ).deriv, bachelier_pde hτ hσ.ne']

/-- Bachelier PDE expressed directly in terms of `deriv` of `normalPutPrice`. -/
theorem bachelier_put_pde_deriv {τ F K σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) :
    deriv (fun τ' ↦ normalPutPrice τ' F K σ) τ =
      (1 / 2) * σ ^ 2 * deriv (fun F' ↦ deriv (fun u ↦ normalPutPrice τ u K σ) F') F := by
  rw [(hasDerivAt_normalPutPrice_tau hτ hσ).deriv,
    (hasDerivAt_deriv_normalPutPrice_forward_forward hτ hσ).deriv, bachelier_pde hτ hσ.ne']

/-- Second-order continuous differentiability (`C²`) of `normalCallPrice` on
`{0 < τ} × ℝ × {0 < σ}`. -/
theorem contDiffOn_normalCallPrice (K : ℝ) :
    ContDiffOn ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ normalCallPrice p.1 p.2.1 K p.2.2)
      {p : ℝ × ℝ × ℝ | 0 < p.1 ∧ 0 < p.2.2} := by
  set S : Set (ℝ × ℝ × ℝ) := {p : ℝ × ℝ × ℝ | 0 < p.1 ∧ 0 < p.2.2}
  have h1 : ContDiffOn ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ p.1) S := contDiffOn_fst
  have h2 : ContDiffOn ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ p.2.1) S :=
    (contDiff_fst.comp contDiff_snd).contDiffOn
  have h3 : ContDiffOn ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ p.2.2) S :=
    (contDiff_snd.comp contDiff_snd).contDiffOn
  have hvolSqrt : ContDiffOn ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ p.2.2 * Real.sqrt p.1) S :=
    h3.mul (h1.sqrt fun p hp ↦ hp.1.ne')
  have hd : ContDiffOn ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ normalDPlus p.1 p.2.1 K p.2.2) S := by
    refine ((h2.sub (contDiffOn_const (c := K))).div hvolSqrt fun p hp ↦
      mul_ne_zero hp.2.ne' (Real.sqrt_pos.mpr hp.1).ne').congr fun p _ ↦ ?_
    simp only [Pi.div_apply, normalDPlus_def]
  have hcdf : ContDiffOn ℝ 2
      (fun p : ℝ × ℝ × ℝ ↦ cdf (gaussianReal 0 1) (normalDPlus p.1 p.2.1 K p.2.2)) S :=
    (TauCeti.Probability.contDiff_cdf_gaussianReal 0 one_ne_zero).comp_contDiffOn hd
  have hpdf : ContDiffOn ℝ 2
      (fun p : ℝ × ℝ × ℝ ↦ gaussianPDFReal 0 1 (normalDPlus p.1 p.2.1 K p.2.2)) S :=
    (TauCeti.Probability.contDiff_gaussianPDFReal 0 1).comp_contDiffOn hd
  refine (hvolSqrt.mul ((hd.mul hcdf).add hpdf)).congr fun p _ ↦ ?_
  simp only [normalCallPrice_def]

/-- Second-order continuous differentiability (`C²`) of `normalPutPrice` on
`{0 < τ} × ℝ × {0 < σ}`. -/
theorem contDiffOn_normalPutPrice (K : ℝ) :
    ContDiffOn ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ normalPutPrice p.1 p.2.1 K p.2.2)
      {p : ℝ × ℝ × ℝ | 0 < p.1 ∧ 0 < p.2.2} := by
  have hF : ContDiffOn ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ p.2.1) {p : ℝ × ℝ × ℝ | 0 < p.1 ∧ 0 < p.2.2} :=
    (contDiff_fst.comp contDiff_snd).contDiffOn
  refine ((contDiffOn_normalCallPrice K).sub (hF.sub (contDiffOn_const (c := K)))).congr
    fun p hp ↦ ?_
  linarith [normalCallPrice_sub_normalPutPrice (τ := p.1) (F := p.2.1) (K := K) hp.2 hp.1]

/-! ### 2. Multivariable chain rule for composite SABR option values -/

/-- Composite SABR option value `V(t, F, σ) = B(T - t, F, σ^imp(T - t, F, σ))`. -/
def compositeOptionValue (B σImp : ℝ × ℝ × ℝ → ℝ) (T t F σ : ℝ) : ℝ :=
  B (T - t, F, σImp (T - t, F, σ))
@[simp, grind =] theorem compositeOptionValue_def (B σImp : ℝ × ℝ × ℝ → ℝ) (T t F σ : ℝ) :
    compositeOptionValue B σImp T t F σ =
      B (T - t, F, σImp (T - t, F, σ)) := by rw [compositeOptionValue.eq_def]

/-- Multivariable chain rule (`HasFDerivAt`) for `compositeOptionValue B σImp T`. -/
theorem hasFDerivAt_compositeOptionValue {B σImp : ℝ × ℝ × ℝ → ℝ}
    {T t F σ dB_dτ dB_dF dB_dσ dσImp_dτ dσImp_dF dσImp_dσ : ℝ}
    (hB : HasFDerivAt B (triLinearMap dB_dτ dB_dF dB_dσ) (T - t, F, σImp (T - t, F, σ)))
    (hσ : HasFDerivAt σImp (triLinearMap dσImp_dτ dσImp_dF dσImp_dσ) (T - t, F, σ)) :
    HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ compositeOptionValue B σImp T p.1 p.2.1 p.2.2)
      (triLinearMap (-(dB_dτ + dB_dσ * dσImp_dτ)) (dB_dF + dB_dσ * dσImp_dF)
        (dB_dσ * dσImp_dσ)) (t, F, σ) := by
  have hτ := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ) (p := (t, F, σ))).const_sub T
  have hσ_comp := hσ.comp (t, F, σ) (HasFDerivAt.prodMk hτ
    (HasFDerivAt.prodMk (hasFDerivAt_coord_snd _) (hasFDerivAt_coord_trd _)))
  have hcomp := hB.comp (t, F, σ)
    (HasFDerivAt.prodMk hτ (HasFDerivAt.prodMk (hasFDerivAt_coord_snd _) hσ_comp))
  refine (hcomp.congr_fderiv (ContinuousLinearMap.ext fun ⟨u, v, w⟩ ↦ ?_)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by simp only [Function.comp_apply,
      compositeOptionValue_def])
  simp only [triLinearMap_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    neg_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']; ring

/-- Time partial derivative `∂V/∂t = -Θ` of `compositeOptionValue`. -/
theorem hasDerivAt_compositeOptionValue_time {B σImp : ℝ × ℝ × ℝ → ℝ}
    {T t F σ dB_dτ dB_dF dB_dσ dσImp_dτ dσImp_dF dσImp_dσ : ℝ}
    (hB : HasFDerivAt B (triLinearMap dB_dτ dB_dF dB_dσ) (T - t, F, σImp (T - t, F, σ)))
    (hσ : HasFDerivAt σImp (triLinearMap dσImp_dτ dσImp_dF dσImp_dσ) (T - t, F, σ)) :
    HasDerivAt (fun t' ↦ compositeOptionValue B σImp T t' F σ) (-(dB_dτ + dB_dσ * dσImp_dτ)) t :=
  hasDerivAt_of_triLinear_fst (hasFDerivAt_compositeOptionValue hB hσ)

/-- Forward partial derivative `Δ = ∂V/∂F = ∂B/∂F + (∂B/∂σ)(∂σ^imp/∂F)`. -/
theorem hasDerivAt_compositeOptionValue_forward {B σImp : ℝ × ℝ × ℝ → ℝ}
    {T t F σ dB_dτ dB_dF dB_dσ dσImp_dτ dσImp_dF dσImp_dσ : ℝ}
    (hB : HasFDerivAt B (triLinearMap dB_dτ dB_dF dB_dσ) (T - t, F, σImp (T - t, F, σ)))
    (hσ : HasFDerivAt σImp (triLinearMap dσImp_dτ dσImp_dF dσImp_dσ) (T - t, F, σ)) :
    HasDerivAt (fun F' ↦ compositeOptionValue B σImp T t F' σ) (dB_dF + dB_dσ * dσImp_dF) F :=
  hasDerivAt_of_triLinear_snd (hasFDerivAt_compositeOptionValue hB hσ)

/-- Volatility partial derivative `Λ = ∂V/∂σ = (∂B/∂σ)(∂σ^imp/∂σ)`. -/
theorem hasDerivAt_compositeOptionValue_vol {B σImp : ℝ × ℝ × ℝ → ℝ}
    {T t F σ dB_dτ dB_dF dB_dσ dσImp_dτ dσImp_dF dσImp_dσ : ℝ}
    (hB : HasFDerivAt B (triLinearMap dB_dτ dB_dF dB_dσ) (T - t, F, σImp (T - t, F, σ)))
    (hσ : HasFDerivAt σImp (triLinearMap dσImp_dτ dσImp_dF dσImp_dσ) (T - t, F, σ)) :
    HasDerivAt (fun σ' ↦ compositeOptionValue B σImp T t F σ') (dB_dσ * dσImp_dσ) σ :=
  hasDerivAt_of_triLinear_trd (hasFDerivAt_compositeOptionValue hB hσ)

/-- Exact second-order forward derivative `∂²V/∂F²` of `compositeOptionValue`. -/
theorem hasDerivAt_compositeOptionValue_delta_forward
    {B σImp dB_dτ dB_dF dB_dσ dσImp_dτ dσImp_dF dσImp_dσ : ℝ × ℝ × ℝ → ℝ}
    {T t F σ d2B_dF2 d2B_dFdσ d2B_dσ2 d2σImp_dF2 dB_dF_τ dB_dσ_τ : ℝ}
    (hB_nhds : ∀ᶠ F' in 𝓝 F, HasFDerivAt B (triLinearMap (dB_dτ (T - t, F', σImp (T - t, F', σ)))
      (dB_dF (T - t, F', σImp (T - t, F', σ))) (dB_dσ (T - t, F', σImp (T - t, F', σ))))
      (T - t, F', σImp (T - t, F', σ)))
    (hσ_nhds : ∀ᶠ F' in 𝓝 F, HasFDerivAt σImp (triLinearMap (dσImp_dτ (T - t, F', σ))
      (dσImp_dF (T - t, F', σ)) (dσImp_dσ (T - t, F', σ))) (T - t, F', σ))
    (hdB_F : HasFDerivAt dB_dF (triLinearMap dB_dF_τ d2B_dF2 d2B_dFdσ)
      (T - t, F, σImp (T - t, F, σ)))
    (hdB_σ : HasFDerivAt dB_dσ (triLinearMap dB_dσ_τ d2B_dFdσ d2B_dσ2)
      (T - t, F, σImp (T - t, F, σ)))
    (hdσImp_F : HasDerivAt (fun F' ↦ dσImp_dF (T - t, F', σ)) d2σImp_dF2 F) :
    HasDerivAt (fun F' ↦ deriv (fun u ↦ compositeOptionValue B σImp T t u σ) F')
      (d2B_dF2 + 2 * d2B_dFdσ * dσImp_dF (T - t, F, σ) + d2B_dσ2 * (dσImp_dF (T - t, F, σ)) ^ 2 +
        dB_dσ (T - t, F, σImp (T - t, F, σ)) * d2σImp_dF2) F := by
  have hpath := (hasDerivAt_const F (T - t)).prodMk
    ((hasDerivAt_id F).prodMk (hasDerivAt_of_triLinear_snd hσ_nhds.self_of_nhds))
  refine (((hdB_F.comp_hasDerivAt F hpath).add
    ((hdB_σ.comp_hasDerivAt F hpath).mul hdσImp_F)).congr_deriv
      (by simp only [Function.comp_apply, triLinearMap_apply,
        id_eq]; ring)).congr_of_eventuallyEq ?_
  filter_upwards [hB_nhds, hσ_nhds] with F' hBF' hσF'
  exact (hasDerivAt_compositeOptionValue_forward hBF' hσF').deriv

/-- Exact mixed second partial derivative `∂²V/(∂F ∂σ)` of `compositeOptionValue`. -/
theorem hasDerivAt_compositeOptionValue_delta_vol
    {B σImp dB_dτ dB_dF dB_dσ dσImp_dτ dσImp_dF dσImp_dσ : ℝ × ℝ × ℝ → ℝ}
    {T t F σ d2B_dFdσ d2B_dσ2 d2σImp_dFdσ dB_dF_τ dB_dF_F dB_dσ_τ dB_dσ_F : ℝ}
    (hB_nhds : ∀ᶠ σ' in 𝓝 σ, HasFDerivAt B (triLinearMap (dB_dτ (T - t, F, σImp (T - t, F, σ')))
      (dB_dF (T - t, F, σImp (T - t, F, σ'))) (dB_dσ (T - t, F, σImp (T - t, F, σ'))))
      (T - t, F, σImp (T - t, F, σ')))
    (hσ_nhds : ∀ᶠ σ' in 𝓝 σ, HasFDerivAt σImp (triLinearMap (dσImp_dτ (T - t, F, σ'))
      (dσImp_dF (T - t, F, σ')) (dσImp_dσ (T - t, F, σ'))) (T - t, F, σ'))
    (hdB_F : HasFDerivAt dB_dF (triLinearMap dB_dF_τ dB_dF_F d2B_dFdσ)
      (T - t, F, σImp (T - t, F, σ)))
    (hdB_σ : HasFDerivAt dB_dσ (triLinearMap dB_dσ_τ dB_dσ_F d2B_dσ2)
      (T - t, F, σImp (T - t, F, σ)))
    (hdσImp_F : HasDerivAt (fun σ' ↦ dσImp_dF (T - t, F, σ')) d2σImp_dFdσ σ) :
    HasDerivAt (fun σ' ↦ deriv (fun u ↦ compositeOptionValue B σImp T t u σ') F)
      (d2B_dFdσ * dσImp_dσ (T - t, F, σ) + d2B_dσ2 * dσImp_dF (T - t, F, σ) *
        dσImp_dσ (T - t, F, σ) + dB_dσ (T - t, F, σImp (T - t, F, σ)) * d2σImp_dFdσ) σ := by
  have hpath := (hasDerivAt_const σ (T - t)).prodMk
    ((hasDerivAt_const σ F).prodMk (hasDerivAt_of_triLinear_trd hσ_nhds.self_of_nhds))
  refine (((hdB_F.comp_hasDerivAt σ hpath).add
    ((hdB_σ.comp_hasDerivAt σ hpath).mul hdσImp_F)).congr_deriv
      (by simp only [Function.comp_apply, triLinearMap_apply]; ring)).congr_of_eventuallyEq ?_
  filter_upwards [hB_nhds, hσ_nhds] with σ' hBσ' hσσ'
  exact (hasDerivAt_compositeOptionValue_forward hBσ' hσσ').deriv

/-- Exact second-order volatility derivative `∂²V/∂σ²` of `compositeOptionValue`. -/
theorem hasDerivAt_compositeOptionValue_vega_vol
    {B σImp dB_dτ dB_dF dB_dσ dσImp_dτ dσImp_dF dσImp_dσ : ℝ × ℝ × ℝ → ℝ}
    {T t F σ d2B_dσ2 d2σImp_dσ2 dB_dσ_τ dB_dσ_F : ℝ}
    (hB_nhds : ∀ᶠ σ' in 𝓝 σ, HasFDerivAt B (triLinearMap (dB_dτ (T - t, F, σImp (T - t, F, σ')))
      (dB_dF (T - t, F, σImp (T - t, F, σ'))) (dB_dσ (T - t, F, σImp (T - t, F, σ'))))
      (T - t, F, σImp (T - t, F, σ')))
    (hσ_nhds : ∀ᶠ σ' in 𝓝 σ, HasFDerivAt σImp (triLinearMap (dσImp_dτ (T - t, F, σ'))
      (dσImp_dF (T - t, F, σ')) (dσImp_dσ (T - t, F, σ'))) (T - t, F, σ'))
    (hdB_σ : HasFDerivAt dB_dσ (triLinearMap dB_dσ_τ dB_dσ_F d2B_dσ2)
      (T - t, F, σImp (T - t, F, σ)))
    (hdσImp_σ : HasDerivAt (fun σ' ↦ dσImp_dσ (T - t, F, σ')) d2σImp_dσ2 σ) :
    HasDerivAt (fun σ' ↦ deriv (fun u ↦ compositeOptionValue B σImp T t F u) σ')
      (d2B_dσ2 * (dσImp_dσ (T - t, F, σ)) ^ 2 +
        dB_dσ (T - t, F, σImp (T - t, F, σ)) * d2σImp_dσ2) σ := by
  have hpath := (hasDerivAt_const σ (T - t)).prodMk
    ((hasDerivAt_const σ F).prodMk (hasDerivAt_of_triLinear_trd hσ_nhds.self_of_nhds))
  refine (((hdB_σ.comp_hasDerivAt σ hpath).mul hdσImp_σ).congr_deriv
    (by simp only [Function.comp_apply, triLinearMap_apply]; ring)).congr_of_eventuallyEq ?_
  filter_upwards [hB_nhds, hσ_nhds] with σ' hBσ' hσσ'
  exact (hasDerivAt_compositeOptionValue_vol hBσ' hσσ').deriv

/-- Second-order `compositeOptionValue` derivatives when `∂σ^imp/∂F = 0` and `∂σ^imp/∂σ = 1`. -/
theorem secondOrderGreeks_eq_of_dσImp_F_zero_dσImp_σ_one
    {B σImp dB_dτ dB_dF dB_dσ dσImp_dτ dσImp_dF dσImp_dσ : ℝ × ℝ × ℝ → ℝ}
    {T t F σ d2B_dF2 d2B_dFdσ d2B_dσ2 d2σImp_dF2 d2σImp_dFdσ d2σImp_dσ2 dB_dF_τ dB_dσ_τ : ℝ}
    (hB_F : ∀ᶠ F' in 𝓝 F, HasFDerivAt B (triLinearMap (dB_dτ (T - t, F', σImp (T - t, F', σ)))
      (dB_dF (T - t, F', σImp (T - t, F', σ))) (dB_dσ (T - t, F', σImp (T - t, F', σ))))
      (T - t, F', σImp (T - t, F', σ)))
    (hσ_F : ∀ᶠ F' in 𝓝 F, HasFDerivAt σImp (triLinearMap (dσImp_dτ (T - t, F', σ))
      (dσImp_dF (T - t, F', σ)) (dσImp_dσ (T - t, F', σ))) (T - t, F', σ))
    (hB_σ : ∀ᶠ σ' in 𝓝 σ, HasFDerivAt B (triLinearMap (dB_dτ (T - t, F, σImp (T - t, F, σ')))
      (dB_dF (T - t, F, σImp (T - t, F, σ'))) (dB_dσ (T - t, F, σImp (T - t, F, σ'))))
      (T - t, F, σImp (T - t, F, σ')))
    (hσ_σ : ∀ᶠ σ' in 𝓝 σ, HasFDerivAt σImp (triLinearMap (dσImp_dτ (T - t, F, σ'))
      (dσImp_dF (T - t, F, σ')) (dσImp_dσ (T - t, F, σ'))) (T - t, F, σ'))
    (hdB_F : HasFDerivAt dB_dF (triLinearMap dB_dF_τ d2B_dF2 d2B_dFdσ)
      (T - t, F, σImp (T - t, F, σ)))
    (hdB_σ : HasFDerivAt dB_dσ (triLinearMap dB_dσ_τ d2B_dFdσ d2B_dσ2)
      (T - t, F, σImp (T - t, F, σ)))
    (hdσImp_F : HasDerivAt (fun F' ↦ dσImp_dF (T - t, F', σ)) d2σImp_dF2 F)
    (hdσImp_Fσ : HasDerivAt (fun σ' ↦ dσImp_dF (T - t, F, σ')) d2σImp_dFdσ σ)
    (hdσImp_σ : HasDerivAt (fun σ' ↦ dσImp_dσ (T - t, F, σ')) d2σImp_dσ2 σ)
    (hF0 : dσImp_dF (T - t, F, σ) = 0) (hσ1 : dσImp_dσ (T - t, F, σ) = 1) :
    HasDerivAt (fun F' ↦ deriv (fun u ↦ compositeOptionValue B σImp T t u σ) F')
        (d2B_dF2 + dB_dσ (T - t, F, σImp (T - t, F, σ)) * d2σImp_dF2) F ∧
      HasDerivAt (fun σ' ↦ deriv (fun u ↦ compositeOptionValue B σImp T t u σ') F)
        (d2B_dFdσ + dB_dσ (T - t, F, σImp (T - t, F, σ)) * d2σImp_dFdσ) σ ∧
      HasDerivAt (fun σ' ↦ deriv (fun u ↦ compositeOptionValue B σImp T t F u) σ')
        (d2B_dσ2 + dB_dσ (T - t, F, σImp (T - t, F, σ)) * d2σImp_dσ2) σ :=
  ⟨by simpa [hF0] using
        hasDerivAt_compositeOptionValue_delta_forward hB_F hσ_F hdB_F hdB_σ hdσImp_F,
    by simpa [hF0, hσ1] using
        hasDerivAt_compositeOptionValue_delta_vol hB_σ hσ_σ hdB_F hdB_σ hdσImp_Fσ,
    by simpa [hσ1] using hasDerivAt_compositeOptionValue_vega_vol hB_σ hσ_σ hdB_σ hdσImp_σ⟩

/-- Smooth quadratic implied volatility smile `σ^imp(τ, F, σ) = σ + c (F - K)^2`. -/
def quadSmileVol (K c : ℝ) (p : ℝ × ℝ × ℝ) : ℝ := p.2.2 + c * (p.2.1 - K) ^ 2
@[simp, grind =] theorem quadSmileVol_def (K c : ℝ) (p : ℝ × ℝ × ℝ) :
    quadSmileVol K c p = p.2.2 + c * (p.2.1 - K) ^ 2 := by rw [quadSmileVol.eq_def]

/-- Fréchet derivative of the quadratic implied volatility smile `quadSmileVol K c`. -/
theorem hasFDerivAt_quadSmileVol (K c τ F σ : ℝ) :
    HasFDerivAt (quadSmileVol K c) (triLinearMap 0 (2 * c * (F - K)) 1) (τ, F, σ) := by
  have hsq := (((hasFDerivAt_coord_snd (τ, F, σ)).sub_const K).pow 2).const_mul c
  refine (((hasFDerivAt_coord_trd (τ, F, σ)).add hsq).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨u, v, w⟩ ↦ ?_)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by simp only [Pi.add_apply, quadSmileVol_def])
  simp only [triLinearMap_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', add_apply, smul_apply, smul_eq_mul]; ring

/-- Concrete instantiation of first- and second-order forward Greeks for
`V(t, F, σ) = normalCallPrice(T - t, F, K, σ + c (F - K)^2)` (`t < T`, `0 < σ`, `0 ≤ c`). -/
theorem quadSmile_normalCall_forward_greeks {K c T t F σ : ℝ}
    (htT : t < T) (hσ : 0 < σ) (hc : 0 ≤ c) :
    let B : ℝ × ℝ × ℝ → ℝ := fun p ↦ normalCallPrice p.1 p.2.1 K p.2.2
    let τ := T - t; let σeff := σ + c * (F - K) ^ 2
    let d := normalDPlus τ F K σeff; let dσF := 2 * c * (F - K)
    HasDerivAt (fun F' ↦ compositeOptionValue B (quadSmileVol K c) T t F' σ)
        (cdf (gaussianReal 0 1) d + (Real.sqrt τ * gaussianPDFReal 0 1 d) * dσF) F ∧
      HasDerivAt (fun F' ↦ deriv (fun u ↦ compositeOptionValue B (quadSmileVol K c) T t u σ) F')
        (gaussianPDFReal 0 1 d / (σeff * Real.sqrt τ) +
          2 * (-(d / σeff) * gaussianPDFReal 0 1 d) * dσF +
          ((d ^ 2 * Real.sqrt τ / σeff) * gaussianPDFReal 0 1 d) * dσF ^ 2 +
          (Real.sqrt τ * gaussianPDFReal 0 1 d) * (2 * c)) F := by
  intro B τ σeff d dσF
  have hτ : 0 < τ := sub_pos.mpr htT
  have hσeff : ∀ F' : ℝ, 0 < σ + c * (F' - K) ^ 2 :=
    fun F' ↦ add_pos_of_pos_of_nonneg hσ (mul_nonneg hc (sq_nonneg _))
  refine ⟨hasDerivAt_compositeOptionValue_forward
      (dB_dτ := (σeff / (2 * Real.sqrt τ)) * gaussianPDFReal 0 1 d) ?_
      (hasFDerivAt_quadSmileVol K c τ F σ), ?_⟩
  · simpa only [quadSmileVol_def] using hasFDerivAt_normalCallPrice (K := K) hτ (hσeff F)
  exact hasDerivAt_compositeOptionValue_delta_forward
    (dB_dτ := fun p ↦ (p.2.2 / (2 * Real.sqrt p.1)) *
      gaussianPDFReal 0 1 (normalDPlus p.1 p.2.1 K p.2.2))
    (dB_dF := fun p ↦ cdf (gaussianReal 0 1) (normalDPlus p.1 p.2.1 K p.2.2))
    (dB_dσ := fun p ↦ Real.sqrt p.1 * gaussianPDFReal 0 1 (normalDPlus p.1 p.2.1 K p.2.2))
    (dσImp_dτ := fun _ ↦ 0) (dσImp_dF := fun p ↦ 2 * c * (p.2.1 - K)) (dσImp_dσ := fun _ ↦ 1)
    (Filter.Eventually.of_forall fun F' ↦ by
      simpa only [quadSmileVol_def] using hasFDerivAt_normalCallPrice (K := K) hτ (hσeff F'))
    (Filter.Eventually.of_forall fun F' ↦ hasFDerivAt_quadSmileVol K c τ F' σ)
    (by simpa only [quadSmileVol_def] using hasFDerivAt_normalCallDelta (K := K) hτ (hσeff F))
    (by simpa only [quadSmileVol_def] using hasFDerivAt_normalCallVega (K := K) hτ (hσeff F))
    ((((hasDerivAt_id F).sub_const K).const_mul (2 * c)).congr_deriv (by ring))

/-! ### 3. Correlated Brownian motions and SABR quadratic covariation -/

/-- First driving Brownian motion `W_t` on `MultiWienerSpace (Fin 2)`. -/
def sabrBrownianW (t : ℝ≥0) (ω : MultiWienerSpace (Fin 2)) : ℝ := multiWienerCoord 0 t ω
@[simp, grind =] theorem sabrBrownianW_def (t : ℝ≥0) (ω : MultiWienerSpace (Fin 2)) :
    sabrBrownianW t ω = multiWienerCoord 0 t ω := by rw [sabrBrownianW.eq_def]

/-- Orthogonal Brownian motion `W^⊥_t` on `MultiWienerSpace (Fin 2)`. -/
def sabrBrownianWPerp (t : ℝ≥0) (ω : MultiWienerSpace (Fin 2)) : ℝ := multiWienerCoord 1 t ω
@[simp, grind =] theorem sabrBrownianWPerp_def (t : ℝ≥0) (ω : MultiWienerSpace (Fin 2)) :
    sabrBrownianWPerp t ω = multiWienerCoord 1 t ω := by rw [sabrBrownianWPerp.eq_def]

/-- Correlated Brownian motion `Z_t = ρ W_t + √(1 - ρ²) W^⊥_t`. -/
def sabrBrownianZ (ρ : ℝ) (t : ℝ≥0) (ω : MultiWienerSpace (Fin 2)) : ℝ :=
  ρ * sabrBrownianW t ω + Real.sqrt (1 - ρ ^ 2) * sabrBrownianWPerp t ω
@[simp, grind =] theorem sabrBrownianZ_def (ρ : ℝ) (t : ℝ≥0) (ω : MultiWienerSpace (Fin 2)) :
    sabrBrownianZ ρ t ω =
      ρ * multiWienerCoord 0 t ω + Real.sqrt (1 - ρ ^ 2) * multiWienerCoord 1 t ω := by
  simp only [sabrBrownianZ.eq_def, sabrBrownianW_def, sabrBrownianWPerp_def]

/-- Complementary orthogonal Brownian motion `Z^⊥_t = √(1 - ρ²) W_t - ρ W^⊥_t`. -/
def sabrBrownianZPerp (ρ : ℝ) (t : ℝ≥0) (ω : MultiWienerSpace (Fin 2)) : ℝ :=
  Real.sqrt (1 - ρ ^ 2) * sabrBrownianW t ω - ρ * sabrBrownianWPerp t ω
@[simp, grind =] theorem sabrBrownianZPerp_def (ρ : ℝ) (t : ℝ≥0) (ω : MultiWienerSpace (Fin 2)) :
    sabrBrownianZPerp ρ t ω =
      Real.sqrt (1 - ρ ^ 2) * multiWienerCoord 0 t ω - ρ * multiWienerCoord 1 t ω := by
  simp only [sabrBrownianZPerp.eq_def, sabrBrownianW_def, sabrBrownianWPerp_def]

/-- Dual orthogonal decomposition `W_t = ρ Z_t + √(1 - ρ²) Z^⊥_t`. -/
theorem sabrBrownianW_eq_decomp {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1)
    (t : ℝ≥0) (ω : MultiWienerSpace (Fin 2)) :
    sabrBrownianW t ω =
      ρ * sabrBrownianZ ρ t ω + Real.sqrt (1 - ρ ^ 2) * sabrBrownianZPerp ρ t ω := by
  have hsq : Real.sqrt (1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (by nlinarith [hρ.1, hρ.2])
  rw [sabrBrownianW_def, sabrBrownianZ_def, sabrBrownianZPerp_def]
  calc multiWienerCoord 0 t ω = (ρ ^ 2 + (1 - ρ ^ 2)) * multiWienerCoord 0 t ω := by ring
    _ = _ := by nth_rw 1 [← hsq]; ring

/-- `sabrBrownianZ ρ` is an `IsMultiLocalItoProcess` on `MultiWienerSpace (Fin 2)`. -/
theorem isMultiLocalItoProcess_sabrBrownianZ (ρ : ℝ) :
    IsMultiLocalItoProcess (sabrBrownianZ ρ) (fun _ ↦ 0) (fun _ _ ↦ 0)
      (fun k _ _ ↦ if k = (0 : Fin 2) then ρ else Real.sqrt (1 - ρ ^ 2)) := by
  have hcomb :=
    ((IsMultiLocalItoProcess.of_multiWienerCoord (κ := Fin 2) 0).smul ρ).add
      ((IsMultiLocalItoProcess.of_multiWienerCoord (κ := Fin 2) 1).smul (Real.sqrt (1 - ρ ^ 2)))
  have hX_eq : (fun t ω ↦ ρ * multiWienerCoord 0 t ω) +
      (fun t ω ↦ Real.sqrt (1 - ρ ^ 2) * multiWienerCoord 1 t ω) = sabrBrownianZ ρ := by
    ext t ω; simp only [Pi.add_apply, sabrBrownianZ_def]
  have hX_pred : IsStronglyPredictable (multiWienerFiltration (Fin 2)) (sabrBrownianZ ρ) := by
    rw [← hX_eq]; exact hcomb.isStronglyPredictable_X
  refine hcomb.congr_ae hX_pred stronglyMeasurable_const (fun _ ↦ stronglyMeasurable_const)
    (.of_forall fun _ _ ↦ by simp only [Pi.add_apply, sabrBrownianZ_def])
    (.of_forall fun _ ↦ by simp only [Pi.add_apply, mul_zero, add_zero])
    (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by
      simp only [Pi.add_apply, mul_zero, add_zero])
    (fun k _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by fin_cases k <;> simp)

/-- `sabrBrownianZPerp ρ` is an `IsMultiLocalItoProcess` on `MultiWienerSpace (Fin 2)`. -/
theorem isMultiLocalItoProcess_sabrBrownianZPerp (ρ : ℝ) :
    IsMultiLocalItoProcess (sabrBrownianZPerp ρ) (fun _ ↦ 0) (fun _ _ ↦ 0)
      (fun k _ _ ↦ if k = (0 : Fin 2) then Real.sqrt (1 - ρ ^ 2) else -ρ) := by
  have hcomb :=
    ((IsMultiLocalItoProcess.of_multiWienerCoord (κ := Fin 2) 0).smul (Real.sqrt (1 - ρ ^ 2))).sub
      ((IsMultiLocalItoProcess.of_multiWienerCoord (κ := Fin 2) 1).smul ρ)
  have hX_eq : (fun t ω ↦ Real.sqrt (1 - ρ ^ 2) * multiWienerCoord 0 t ω) -
      (fun t ω ↦ ρ * multiWienerCoord 1 t ω) = sabrBrownianZPerp ρ := by
    ext t ω; simp only [Pi.sub_apply, sabrBrownianZPerp_def]
  have hX_pred : IsStronglyPredictable (multiWienerFiltration (Fin 2)) (sabrBrownianZPerp ρ) := by
    rw [← hX_eq]; exact hcomb.isStronglyPredictable_X
  refine hcomb.congr_ae hX_pred stronglyMeasurable_const (fun _ ↦ stronglyMeasurable_const)
    (.of_forall fun _ _ ↦ by simp only [Pi.sub_apply, sabrBrownianZPerp_def])
    (.of_forall fun _ ↦ by simp only [Pi.sub_apply, mul_zero, sub_zero])
    (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by
      simp only [Pi.sub_apply, mul_zero, sub_zero])
    (fun k _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by fin_cases k <;> simp)

private lemma memLp_multiWienerCoord (k : Fin 2) (t : ℝ≥0) :
    MemLp (multiWienerCoord k t) 2 (multiWienerMeasure (Fin 2)) := by
  convert memLp_sub_multiWienerCoord (κ := Fin 2) k (zero_le : (0 : ℝ≥0) ≤ t) (2 : ℝ≥0) using 1
  <;> first | (ext ω; simp) | norm_num

private lemma variance_multiWienerCoord (k : Fin 2) (t : ℝ≥0) :
    Var[multiWienerCoord k t; multiWienerMeasure (Fin 2)] = (t : ℝ) := by
  have hlaw : HasLaw (multiWienerCoord k t) (gaussianReal 0 t) (multiWienerMeasure (Fin 2)) := by
    simpa only [tsub_zero, show multiWienerCoord k t - multiWienerCoord k 0 = multiWienerCoord k t
      by ext ω; simp] using hasLaw_sub_multiWienerCoord (κ := Fin 2) k (zero_le : (0 : ℝ≥0) ≤ t)
  rw [← variance_id_map hlaw.aemeasurable, hlaw.map_eq, variance_id_gaussianReal]

private lemma sabrBrownianW_eq (t : ℝ≥0) : sabrBrownianW t = multiWienerCoord 0 t := rfl
private lemma sabrBrownianWPerp_eq (t : ℝ≥0) : sabrBrownianWPerp t = multiWienerCoord 1 t := rfl
private lemma sabrBrownianZ_eq (ρ : ℝ) (t : ℝ≥0) :
    sabrBrownianZ ρ t = (fun ω ↦ ρ * multiWienerCoord 0 t ω) +
      (fun ω ↦ Real.sqrt (1 - ρ ^ 2) * multiWienerCoord 1 t ω) := by
  ext ω; simp only [Pi.add_apply, sabrBrownianZ_def]

/-- Orthogonal Brownian motions `W_t` and `W^⊥_t` have zero instantaneous covariance. -/
theorem covariance_sabrBrownianW_sabrBrownianWPerp (t : ℝ≥0) :
    cov[sabrBrownianW t, sabrBrownianWPerp t; multiWienerMeasure (Fin 2)] = 0 := by
  have hi : multiWienerCoord 0 t ⟂ᵢ[multiWienerMeasure (Fin 2)] multiWienerCoord 1 t := by
    simpa only [multiWienerCoord_zero, sub_zero] using
      (iIndepFun_sub_multiWienerCoord (κ := Fin 2) (s := 0) (t := t)).indepFun
        (by decide : (0 : Fin 2) ≠ 1)
  rw [sabrBrownianW_eq, sabrBrownianWPerp_eq]
  exact hi.covariance_eq_zero (memLp_multiWienerCoord 0 t) (memLp_multiWienerCoord 1 t)

/-- Instantaneous covariance `cov[W_t, Z_t] = ρ t`. -/
theorem covariance_sabrBrownianW_sabrBrownianZ (ρ : ℝ) (t : ℝ≥0) :
    cov[sabrBrownianW t, sabrBrownianZ ρ t; multiWienerMeasure (Fin 2)] = ρ * (t : ℝ) := by
  have h0 := memLp_multiWienerCoord 0 t; have h1 := memLp_multiWienerCoord 1 t
  rw [sabrBrownianW_eq, sabrBrownianZ_eq,
    covariance_add_right h0 (h0.const_mul _) (h1.const_mul _),
    covariance_const_mul_right, covariance_const_mul_right, covariance_self h0.aemeasurable,
    variance_multiWienerCoord 0 t, ← sabrBrownianW_eq, ← sabrBrownianWPerp_eq,
    covariance_sabrBrownianW_sabrBrownianWPerp t, mul_zero, add_zero]

private lemma covariance_sabrBrownianWPerp_sabrBrownianZ (ρ : ℝ) (t : ℝ≥0) :
    cov[sabrBrownianWPerp t, sabrBrownianZ ρ t; multiWienerMeasure (Fin 2)] =
      Real.sqrt (1 - ρ ^ 2) * (t : ℝ) := by
  have h0 := memLp_multiWienerCoord 0 t; have h1 := memLp_multiWienerCoord 1 t
  rw [sabrBrownianWPerp_eq, sabrBrownianZ_eq,
    covariance_add_right h1 (h0.const_mul _) (h1.const_mul _),
    covariance_const_mul_right, covariance_const_mul_right, covariance_comm, ← sabrBrownianW_eq,
    ← sabrBrownianWPerp_eq, covariance_sabrBrownianW_sabrBrownianWPerp t, mul_zero, zero_add,
    sabrBrownianWPerp_eq, covariance_self h1.aemeasurable, variance_multiWienerCoord 1 t]

/-- Instantaneous variance `cov[Z_t, Z_t] = t` for `ρ ∈ [-1, 1]`. -/
theorem covariance_sabrBrownianZ_self {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (t : ℝ≥0) :
    cov[sabrBrownianZ ρ t, sabrBrownianZ ρ t; multiWienerMeasure (Fin 2)] = (t : ℝ) := by
  have h0 := memLp_multiWienerCoord 0 t; have h1 := memLp_multiWienerCoord 1 t
  have hsq : Real.sqrt (1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (by nlinarith [hρ.1, hρ.2])
  have hZm : MemLp (sabrBrownianZ ρ t) 2 (multiWienerMeasure (Fin 2)) := by
    rw [sabrBrownianZ_eq]; exact (h0.const_mul ρ).add (h1.const_mul _)
  nth_rw 1 [sabrBrownianZ_eq]
  rw [covariance_add_left (h0.const_mul _) (h1.const_mul _) hZm, covariance_const_mul_left,
    covariance_const_mul_left, ← sabrBrownianW_eq, ← sabrBrownianWPerp_eq,
    covariance_sabrBrownianW_sabrBrownianZ ρ t, covariance_sabrBrownianWPerp_sabrBrownianZ ρ t,
    show ρ * (ρ * (t : ℝ)) + Real.sqrt (1 - ρ ^ 2) * (Real.sqrt (1 - ρ ^ 2) * (t : ℝ)) =
      (ρ ^ 2 + Real.sqrt (1 - ρ ^ 2) ^ 2) * (t : ℝ) by ring, hsq]; ring

/-- Zero instantaneous covariance `cov[Z_t, Z^⊥_t] = 0` between `Z_t` and `Z^⊥_t`. -/
theorem covariance_sabrBrownianZ_sabrBrownianZPerp (ρ : ℝ) (t : ℝ≥0) :
    cov[sabrBrownianZ ρ t, sabrBrownianZPerp ρ t; multiWienerMeasure (Fin 2)] = 0 := by
  have h0 := memLp_multiWienerCoord 0 t; have h1 := memLp_multiWienerCoord 1 t
  have hZp : sabrBrownianZPerp ρ t = (fun ω ↦ Real.sqrt (1 - ρ ^ 2) * multiWienerCoord 0 t ω) -
      (fun ω ↦ ρ * multiWienerCoord 1 t ω) := by ext ω; simp [sabrBrownianZPerp_def]
  have hZm : MemLp (sabrBrownianZ ρ t) 2 (multiWienerMeasure (Fin 2)) := by
    rw [sabrBrownianZ_eq]; exact (h0.const_mul ρ).add (h1.const_mul _)
  rw [hZp, covariance_sub_right hZm (h0.const_mul _) (h1.const_mul _), covariance_const_mul_right,
    covariance_const_mul_right, ← sabrBrownianW_eq, ← sabrBrownianWPerp_eq, covariance_comm,
    covariance_sabrBrownianW_sabrBrownianZ ρ t, covariance_comm (sabrBrownianZ ρ t),
    covariance_sabrBrownianWPerp_sabrBrownianZ ρ t]; ring

/-- SABR forward diffusion vector `(σ_t C(F_t), 0)` driven by `(W, W^⊥)`. -/
def sabrForwardDiff (C : ℝ → ℝ) (F σProc : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ)
    (k : Fin 2) (t : ℝ≥0) (ω : MultiWienerSpace (Fin 2)) : ℝ :=
  if k = 0 then σProc t ω * C (F t ω) else 0
@[simp, grind =] theorem sabrForwardDiff_def (C : ℝ → ℝ)
    (F σProc : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ) (k : Fin 2) (t : ℝ≥0)
    (ω : MultiWienerSpace (Fin 2)) :
    sabrForwardDiff C F σProc k t ω =
      if k = 0 then σProc t ω * C (F t ω) else 0 := by rw [sabrForwardDiff.eq_def]

/-- SABR volatility diffusion vector `(α σ_t ρ, α σ_t √(1 - ρ²))` driven by `(W, W^⊥)`. -/
def sabrVolDiff (ρ α : ℝ) (σProc : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ)
    (k : Fin 2) (t : ℝ≥0) (ω : MultiWienerSpace (Fin 2)) : ℝ :=
  if k = 0 then α * σProc t ω * ρ else α * σProc t ω * Real.sqrt (1 - ρ ^ 2)
@[simp, grind =] theorem sabrVolDiff_def (ρ α : ℝ) (σProc : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ)
    (k : Fin 2) (t : ℝ≥0) (ω : MultiWienerSpace (Fin 2)) :
    sabrVolDiff ρ α σProc k t ω =
      if k = 0 then α * σProc t ω * ρ else α * σProc t ω * Real.sqrt (1 - ρ ^ 2) := by
  rw [sabrVolDiff.eq_def]

/-- Exact SABR cross-variation bracket `⟨F, σ⟩_t = ∫₀ᵗ ρ α σ_s² C(F_s) ds`. -/
theorem sabrForward_vol_itoCovariation (C : ℝ → ℝ) (F σProc : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ)
    (ρ α : ℝ) (t : ℝ≥0) (ω : MultiWienerSpace (Fin 2)) :
    ∑ k : Fin 2, itoCovariation (sabrForwardDiff C F σProc k) (sabrVolDiff ρ α σProc k) t ω =
      ∫ s in Set.Ioc 0 t, ρ * α * (σProc s ω) ^ 2 * C (F s ω) ∂nnvolume := by
  rw [Fin.sum_univ_two]
  simp only [itoCovariation_apply, sabrForwardDiff_def, sabrVolDiff_def, ↓reduceIte,
    Fin.isValue, one_ne_zero, zero_mul, integral_zero, add_zero]
  exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by ring

/-- Exact SABR forward quadratic variation `⟨F⟩_t = ∫₀ᵗ (σ_s C(F_s))² ds`. -/
theorem sabrForward_itoQuadVar (C : ℝ → ℝ) (F σProc : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ)
    (t : ℝ≥0) (ω : MultiWienerSpace (Fin 2)) :
    ∑ k : Fin 2, itoQuadVar (sabrForwardDiff C F σProc k) t ω =
      ∫ s in Set.Ioc 0 t, (σProc s ω * C (F s ω)) ^ 2 ∂nnvolume := by
  rw [Fin.sum_univ_two]
  simp only [itoQuadVar_apply, sabrForwardDiff_def, ↓reduceIte, Fin.isValue, one_ne_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero, add_zero]

/-- Exact SABR volatility quadratic variation `⟨σ⟩_t = ∫₀ᵗ α² σ_s² ds` for `ρ ∈ [-1, 1]`. -/
theorem sabrVol_itoQuadVar (σProc : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ) {ρ α : ℝ}
    (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) {t : ℝ≥0} {ω : MultiWienerSpace (Fin 2)}
    (hσ : IntegrableOn (fun s ↦ (σProc s ω) ^ 2) (Set.Ioc 0 t) nnvolume) :
    ∑ k : Fin 2, itoQuadVar (sabrVolDiff ρ α σProc k) t ω =
      ∫ s in Set.Ioc 0 t, α ^ 2 * (σProc s ω) ^ 2 ∂nnvolume := by
  have hsq : Real.sqrt (1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (by nlinarith [hρ.1, hρ.2])
  have ha (s : ℝ≥0) : (α * σProc s ω * ρ) ^ 2 = α ^ 2 * ρ ^ 2 * (σProc s ω) ^ 2 := by ring
  have hb (s : ℝ≥0) : (α * σProc s ω * Real.sqrt (1 - ρ ^ 2)) ^ 2 =
      α ^ 2 * Real.sqrt (1 - ρ ^ 2) ^ 2 * (σProc s ω) ^ 2 := by ring
  rw [Fin.sum_univ_two]; simp only [itoQuadVar_apply, sabrVolDiff_def, ↓reduceIte, Fin.isValue,
    one_ne_zero]
  rw [← integral_add ((hσ.const_mul _).congr (Filter.Eventually.of_forall fun s ↦ (ha s).symm))
      ((hσ.const_mul _).congr (Filter.Eventually.of_forall fun s ↦ (hb s).symm))]
  exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by rw [ha s, hb s, hsq]; ring

/-- Almost-sure pathwise SABR volatility quadratic variation for `LocallyBrownianIntegrable`. -/
theorem ae_sabrVol_itoQuadVar {σProc : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ}
    (hσ : LocallyBrownianIntegrable (multiWienerFiltration (Fin 2))
      (multiWienerMeasure (Fin 2)) σProc) {ρ α : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    ∀ᵐ ω ∂(multiWienerMeasure (Fin 2)), ∀ t : ℝ≥0,
      ∑ k : Fin 2, itoQuadVar (sabrVolDiff ρ α σProc k) t ω =
        ∫ s in Set.Ioc 0 t, α ^ 2 * (σProc s ω) ^ 2 ∂nnvolume :=
  hσ.ae_integrableOn_sq.mono fun _ hω t ↦ sabrVol_itoQuadVar σProc hρ (hω t)

/-- Orthogonality of Bartlett volatility residual `b_σ^⊥` with `b_F`: `⟨F, σ^⊥⟩_t = 0`. -/
theorem sabrForward_orthVega_itoCovariation (C : ℝ → ℝ)
    (F σProc : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ) (ρ α : ℝ) {t : ℝ≥0}
    {ω : MultiWienerSpace (Fin 2)} (hC : ∀ s ∈ Set.Ioc 0 t, C (F s ω) ≠ 0) :
    ∑ k : Fin 2, itoCovariation (sabrForwardDiff C F σProc k)
        (fun s ω' ↦ sabrVolDiff ρ α σProc k s ω' -
          (ρ * α / C (F s ω')) * sabrForwardDiff C F σProc k s ω') t ω = 0 := by
  rw [Fin.sum_univ_two]
  simp only [itoCovariation_apply, sabrForwardDiff_def, sabrVolDiff_def, ↓reduceIte,
    Fin.isValue, one_ne_zero, mul_zero, sub_zero, zero_mul, integral_zero, add_zero]
  rw [setIntegral_congr_fun (g := fun _ ↦ (0 : ℝ)) measurableSet_Ioc fun s hs ↦ by
    have hsC := hC s hs; field_simp [hsC]; ring, integral_zero]

/-- Orthogonality of Bartlett forward residual `b_F^⊥` with `b_σ`: `⟨F^⊥, σ⟩_t = 0`. -/
theorem sabrOrthDelta_vol_itoCovariation (C : ℝ → ℝ)
    (F σProc : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ) {ρ α : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1)
    (hα : α ≠ 0) {t : ℝ≥0} {ω : MultiWienerSpace (Fin 2)}
    (hint : IntegrableOn (fun s ↦ (σProc s ω) ^ 2 * C (F s ω)) (Set.Ioc 0 t) nnvolume) :
    ∑ k : Fin 2, itoCovariation
        (fun s ω' ↦ sabrForwardDiff C F σProc k s ω' -
          (ρ * C (F s ω') / α) * sabrVolDiff ρ α σProc k s ω')
        (sabrVolDiff ρ α σProc k) t ω = 0 := by
  have hsq : Real.sqrt (1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (by nlinarith [hρ.1, hρ.2])
  have ha (s : ℝ≥0) : (σProc s ω * C (F s ω) - ρ * C (F s ω) / α * (α * σProc s ω * ρ)) *
      (α * σProc s ω * ρ) = α * ρ * (1 - ρ ^ 2) * ((σProc s ω) ^ 2 * C (F s ω)) := by
        field_simp [hα]
  have hb (s : ℝ≥0) : (0 - ρ * C (F s ω) / α * (α * σProc s ω * Real.sqrt (1 - ρ ^ 2))) *
      (α * σProc s ω * Real.sqrt (1 - ρ ^ 2)) =
      -(α * ρ * Real.sqrt (1 - ρ ^ 2) ^ 2) * ((σProc s ω) ^ 2 * C (F s ω)) := by
    field_simp [hα]; ring
  rw [Fin.sum_univ_two]; simp only [itoCovariation_apply, sabrForwardDiff_def, sabrVolDiff_def,
    ↓reduceIte,
    Fin.isValue, one_ne_zero]
  rw [← integral_add ((hint.const_mul _).congr (Filter.Eventually.of_forall fun s ↦ (ha s).symm))
      ((hint.const_mul _).congr (Filter.Eventually.of_forall fun s ↦ (hb s).symm)),
    setIntegral_congr_fun (g := fun _ ↦ (0 : ℝ)) measurableSet_Ioc fun s _ ↦ by
      rw [ha s, hb s, hsq]; ring, integral_zero]

end Papers.arxiv_2103_05453
