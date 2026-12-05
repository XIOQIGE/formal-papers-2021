module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Gutjahr, Sina Hale, Karsten Keller,
   Philipp Blum, Steffen Winter, "Quantification of fracture roughness by change probabilities
   and Hurst exponents", arXiv:2111.08661 (v1), https://arxiv.org/abs/2111.08661, DOI:
   https://doi.org/10.1007/s11004-021-09985-3. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticProcess.FractionalBrownian
public import Papers.arxiv_2111_08661.ChangeProbability

import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Fractional Brownian Roughness, Change Probabilities, and Autocorrelation Scaling

Formalization in Lean under standard Lean axioms of the roughness theory of fractional Brownian
motion (fBm) via change probabilities, delay-dependent Hurst exponents, strict stationarity of
fractional Brownian noise, Coeurjolly's identity, and asymptotic unit-increment autocorrelation
power laws from `arXiv:2111.08661v1`.

## Main declarations

- **Increment covariances and standing conditions `(A1)`–`(A4)` for fBm**:
  `fbmCov_mul`, `covariance_sub_sub_of_isFractionalBrownianMotion`,
  `variance_sub_of_isFractionalBrownianMotion`,
  `covariance_unit_increment_shift_of_isFractionalBrownianMotion`,
  `covariance_unit_increment_shift_eq_of_isFractionalBrownianMotion`,
  `variance_pos_of_isFractionalBrownianMotion`, `le_one_of_isFractionalBrownianMotion`.
- **Self-affinity and scale invariance of change probabilities and delay Hurst exponents**:
  `identDistrib_comp_mul_isFractionalBrownianMotion`,
  `identDistrib_finset_comp_mul_isFractionalBrownianMotion`, `isFractionalBrownianMotion_comp_mul`,
  `changeProb_eq_changeProb_one_of_isFractionalBrownianMotion`,
  `changeProb_eq_changeProb_of_isFractionalBrownianMotion`,
  `hurstDelay_eq_hurstDelay_one_of_isFractionalBrownianMotion`,
  `hurstDelay_eq_hurstDelay_of_isFractionalBrownianMotion`.
- **Strict stationarity of unit increments and fractional Brownian noise**:
  `isGaussianProcess_unitIncrement`, `identDistrib_unitIncrement_shift_of_isGaussianProcess`,
  `identDistrib_unitIncrement_shift_of_isFractionalBrownianMotion`,
  `changeProbAt_eq_changeProb_of_isFractionalBrownianMotion`.
- **Coeurjolly's characterization of `changeProb` and `hurstDelay` for fBm**:
  `changeProb_eq_of_isFractionalBrownianMotion`,
  `changeProb_mem_Ioo_two_thirds_of_isFractionalBrownianMotion`,
  `changeProb_le_two_thirds_of_isFractionalBrownianMotion`,
  `hurstDelay_eq_of_isFractionalBrownianMotion`,
  `hurstTransform_changeProb_eq_of_isFractionalBrownianMotion`,
  `changeProb_eq_half_of_isFractionalBrownianMotion_half`,
  `changeProb_eq_half_of_isBrownianReal`,
  `changeProb_eq_zero_of_isFractionalBrownianMotion_one`,
  `hurstDelay_eq_one_of_isFractionalBrownianMotion_one`,
  `exists_isFractionalBrownianMotion_with_changeProb`.
- **Unit-increment autocorrelation formula and asymptotic power law**:
  `incrAutocorr_eq_of_isFractionalBrownianMotion`,
  `incrAutocorr_eq_zero_of_isFractionalBrownianMotion_half`,
  `incrAutocorr_eq_zero_of_isBrownianReal`,
  `tendsto_incrAutocorr_div_rpow_of_isFractionalBrownianMotion`.

## Source correspondence

- `arxiv_2021-10-29.tex` (`arXiv:2111.08661v1`):
  - Section 2.2 (`\label{sec:fbm}`, `\label{a1}`, `\label{a2}`, `\label{a3}`, lines 259–285) and
    Section 2.3 (`\label{a4}`, line 352):
    `covariance_sub_sub_of_isFractionalBrownianMotion`,
    `covariance_unit_increment_shift_of_isFractionalBrownianMotion`,
    `covariance_unit_increment_shift_eq_of_isFractionalBrownianMotion`,
    `variance_pos_of_isFractionalBrownianMotion`,
    `identDistrib_unitIncrement_shift_of_isGaussianProcess`,
    `identDistrib_unitIncrement_shift_of_isFractionalBrownianMotion`,
    `changeProbAt_eq_changeProb_of_isFractionalBrownianMotion`.
  - Section 2.2 (self-affinity and scale invariance of `p(τ)`, lines 272–276):
    `fbmCov_mul`, `identDistrib_comp_mul_isFractionalBrownianMotion`,
    `identDistrib_finset_comp_mul_isFractionalBrownianMotion`,
    `isFractionalBrownianMotion_comp_mul`,
    `changeProb_eq_changeProb_one_of_isFractionalBrownianMotion`,
    `changeProb_eq_changeProb_of_isFractionalBrownianMotion`.
  - Section 2.2 (`\label{eq:h}`, Coeurjolly's characterization `h(p(τ)) = H` and `p(τ) ≤ 2/3`,
    lines 287–299):
    `changeProb_eq_of_isFractionalBrownianMotion`,
    `changeProb_mem_Ioo_two_thirds_of_isFractionalBrownianMotion`,
    `changeProb_le_two_thirds_of_isFractionalBrownianMotion`,
    `hurstDelay_eq_of_isFractionalBrownianMotion`,
    `hurstTransform_changeProb_eq_of_isFractionalBrownianMotion`,
    `exists_isFractionalBrownianMotion_with_changeProb`.
  - Section 2.3 (fBm increment autocorrelation formula and asymptotic power law, lines 359–366):
    `incrAutocorr_eq_of_isFractionalBrownianMotion`,
    `incrAutocorr_eq_zero_of_isFractionalBrownianMotion_half`,
    `incrAutocorr_eq_zero_of_isBrownianReal`,
    `tendsto_incrAutocorr_div_rpow_of_isFractionalBrownianMotion`.

-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2111_08661

/-! ### Increment covariances and standing conditions `(A1)`–`(A4)` for fBm -/

section IncrementCovariances

/-- Homogeneous scaling of the fractional Brownian covariance kernel:
`fbmCov H (α * s) (α * t) = (α : ℝ) ^ (2 * H) * fbmCov H s t` for all `H : ℝ` and
`α s t : ℝ≥0`. -/
theorem fbmCov_mul (H : ℝ) (α s t : ℝ≥0) :
    fbmCov H (α * s) (α * t) = (α : ℝ) ^ (2 * H) * fbmCov H s t := by
  rw [fbmCov_apply, fbmCov_apply, NNReal.coe_mul, NNReal.coe_mul,
    Real.mul_rpow α.coe_nonneg s.coe_nonneg,
    Real.mul_rpow α.coe_nonneg t.coe_nonneg,
    show (α : ℝ) * (t : ℝ) - (α : ℝ) * (s : ℝ) = (α : ℝ) * ((t : ℝ) - (s : ℝ)) by ring,
    abs_mul, abs_of_nonneg α.coe_nonneg,
    Real.mul_rpow α.coe_nonneg (abs_nonneg _)]
  ring

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Four-point increment covariance formula** for fractional Brownian motion: for any `H : ℝ`,
any `IsFractionalBrownianMotion H X P`, and any times `a b c d : ℝ≥0`,
`cov[X b - X a, X d - X c; P] = (1 / 2) * (|a - d| ^ (2 * H) + |b - c| ^ (2 * H) -
|a - c| ^ (2 * H) - |b - d| ^ (2 * H))`. -/
theorem covariance_sub_sub_of_isFractionalBrownianMotion
    {H : ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hfbm : IsFractionalBrownianMotion H X P) (a b c d : ℝ≥0) :
    cov[X b - X a, X d - X c; P] =
      (1 / 2 : ℝ) *
        (|(a : ℝ) - d| ^ (2 * H) + |(b : ℝ) - c| ^ (2 * H) -
          |(a : ℝ) - c| ^ (2 * H) - |(b : ℝ) - d| ^ (2 * H)) := by
  have : IsProbabilityMeasure P := hfbm.isProbabilityMeasure
  have hm : ∀ u : ℝ≥0, MemLp (X u) 2 P :=
    fun u ↦ (hfbm.isGaussianProcess.hasGaussianLaw_eval u).memLp_two
  rw [covariance_sub_left (hm b) (hm a) ((hm d).sub (hm c)),
    covariance_sub_right (hm b) (hm d) (hm c),
    covariance_sub_right (hm a) (hm d) (hm c),
    hfbm.covariance_eval b d, hfbm.covariance_eval b c,
    hfbm.covariance_eval a d, hfbm.covariance_eval a c,
    fbmCov_apply, fbmCov_apply, fbmCov_apply, fbmCov_apply,
    abs_sub_comm (d : ℝ) b, abs_sub_comm (c : ℝ) b,
    abs_sub_comm (d : ℝ) a, abs_sub_comm (c : ℝ) a]
  ring

/-- Increment variance formula for fractional Brownian motion (`H ≠ 0`):
`Var[X t - X s; P] = |(t : ℝ) - (s : ℝ)| ^ (2 * H)`. -/
theorem variance_sub_of_isFractionalBrownianMotion
    {H : ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hfbm : IsFractionalBrownianMotion H X P) (hH : H ≠ 0) (s t : ℝ≥0) :
    Var[X t - X s; P] = |(t : ℝ) - (s : ℝ)| ^ (2 * H) := by
  have : IsProbabilityMeasure P := hfbm.isProbabilityMeasure
  rw [← covariance_self hfbm.isGaussianProcess.hasGaussianLaw_sub.aemeasurable,
    covariance_sub_sub_of_isFractionalBrownianMotion hfbm s t s t,
    sub_self, sub_self, abs_zero, Real.zero_rpow (mul_ne_zero two_ne_zero hH),
    abs_sub_comm (s : ℝ) t]
  ring

/-- **Unit-increment lag covariance formula** for fractional Brownian motion: for all `τ t : ℝ≥0`,
`cov[X (t + τ + 1) - X (t + τ), X (t + 1) - X t; P] =
(1 / 2) * (|τ + 1| ^ (2 * H) - 2 * |τ| ^ (2 * H) + |τ - 1| ^ (2 * H))`. -/
theorem covariance_unit_increment_shift_of_isFractionalBrownianMotion
    {H : ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hfbm : IsFractionalBrownianMotion H X P) (τ t : ℝ≥0) :
    cov[X (t + τ + 1) - X (t + τ), X (t + 1) - X t; P] =
      (1 / 2 : ℝ) *
        (|(τ : ℝ) + 1| ^ (2 * H) - 2 * |(τ : ℝ)| ^ (2 * H) + |(τ : ℝ) - 1| ^ (2 * H)) := by
  rw [covariance_sub_sub_of_isFractionalBrownianMotion hfbm (t + τ) (t + τ + 1) t (t + 1)]
  push_cast
  rw [show (t : ℝ) + (τ : ℝ) - ((t : ℝ) + 1) = (τ : ℝ) - 1 by ring,
    show (t : ℝ) + (τ : ℝ) + 1 - (t : ℝ) = (τ : ℝ) + 1 by ring,
    show (t : ℝ) + (τ : ℝ) - (t : ℝ) = (τ : ℝ) by ring,
    show (t : ℝ) + (τ : ℝ) + 1 - ((t : ℝ) + 1) = (τ : ℝ) by ring]
  ring

/-- **Covariance shift-invariance of unit increments for fractional Brownian motion**: the lag-`τ`
unit-increment covariance `cov[X (t + τ + 1) - X (t + τ), X (t + 1) - X t; P]` is independent of
the base location `t : ℝ≥0`. -/
theorem covariance_unit_increment_shift_eq_of_isFractionalBrownianMotion
    {H : ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hfbm : IsFractionalBrownianMotion H X P) (τ t₁ t₂ : ℝ≥0) :
    cov[X (t₁ + τ + 1) - X (t₁ + τ), X (t₁ + 1) - X t₁; P] =
      cov[X (t₂ + τ + 1) - X (t₂ + τ), X (t₂ + 1) - X t₂; P] := by
  rw [covariance_unit_increment_shift_of_isFractionalBrownianMotion hfbm τ t₁,
    covariance_unit_increment_shift_of_isFractionalBrownianMotion hfbm τ t₂]

/-- **Positive marginal variance for fractional Brownian motion**: for `0 < H` and every positive
time `t > 0`, the marginal variance `Var[X t; P]` is strictly positive. -/
theorem variance_pos_of_isFractionalBrownianMotion
    {H : ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hfbm : IsFractionalBrownianMotion H X P) (hH0 : 0 < H) {t : ℝ≥0} (ht : 0 < t) :
    0 < Var[X t; P] := by
  rw [hfbm.variance_eval hH0.ne' t]
  exact Real.rpow_pos_of_pos (NNReal.coe_pos.mpr ht) (2 * H)

/-- Any fractional Brownian motion `X` with positive Hurst parameter `0 < H` necessarily satisfies
`H ≤ 1` (by Cauchy–Schwarz on two consecutive unit increments). -/
theorem le_one_of_isFractionalBrownianMotion
    {H : ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hfbm : IsFractionalBrownianMotion H X P) (hH0 : 0 < H) :
    H ≤ 1 := by
  have : IsProbabilityMeasure P := hfbm.isProbabilityMeasure
  let Y₁ : Ω → ℝ := X 1 - X 0
  let Y₂ : Ω → ℝ := X 2 - X 1
  have hY₁ : MemLp Y₁ 2 P := (hfbm.isGaussianProcess.hasGaussianLaw_sub (s := 1) (t := 0)).memLp_two
  have hY₂ : MemLp Y₂ 2 P := (hfbm.isGaussianProcess.hasGaussianLaw_sub (s := 2) (t := 1)).memLp_two
  have hsum : Y₁ + Y₂ = X 2 - X 0 := by ext ω; simp [Y₁, Y₂]
  have hvar1 : Var[Y₁; P] = 1 := by
    rw [variance_sub_of_isFractionalBrownianMotion hfbm hH0.ne' 0 1]
    simp
  have hvar2 : Var[Y₂; P] = 1 := by
    rw [variance_sub_of_isFractionalBrownianMotion hfbm hH0.ne' 1 2]
    norm_num
  have hvar_sum : Var[Y₁ + Y₂; P] = (2 : ℝ) ^ (2 * H) := by
    rw [hsum, variance_sub_of_isFractionalBrownianMotion hfbm hH0.ne' 0 2,
      NNReal.coe_zero, sub_zero, NNReal.coe_ofNat, abs_of_nonneg zero_le_two]
  have hdiff_nonneg : 0 ≤ Var[Y₁ - Y₂; P] := variance_nonneg _ P
  rw [variance_sub hY₁ hY₂, hvar1, hvar2] at hdiff_nonneg
  have hcov_le : cov[Y₁, Y₂; P] ≤ 1 := by linarith
  have hvar_add := variance_add hY₁ hY₂
  rw [hvar_sum, hvar1, hvar2] at hvar_add
  have hpow_le : (2 : ℝ) ^ (2 * H) ≤ (2 : ℝ) ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    linarith
  have h2H_le : 2 * H ≤ 2 := (Real.rpow_le_rpow_left_iff one_lt_two).mp hpow_le
  linarith

end IncrementCovariances

/-! ### Centered Gaussian vector distributional equality and self-affinity of fBm -/

section SelfAffinityAndStationarity

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma dual_fin_apply_sum {k : ℕ} (L : StrongDual ℝ (Fin k → ℝ)) (v : Fin k → ℝ) :
    L v = ∑ i : Fin k, L (Pi.single i 1) * v i := by
  have hv : v = ∑ i : Fin k, v i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm]

private lemma hasGaussianLaw_fin_tuple {U : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hU : IsGaussianProcess U P) {k : ℕ} (idx : Fin k → ℝ≥0) :
    HasGaussianLaw (fun ω (i : Fin k) ↦ U (idx i) ω) P := by
  let S : Finset (Fin k) := Finset.univ
  let proj : (S → ℝ) →L[ℝ] (Fin k → ℝ) :=
    ContinuousLinearMap.pi fun i ↦
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) (⟨i, Finset.mem_univ i⟩ : S)
  exact ((hU.comp_right idx).hasGaussianLaw S).map_fun proj

private lemma identDistrib_fin_of_isGaussianProcess_eq_cov
    {U V : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hU : IsGaussianProcess U P) (hV : IsGaussianProcess V P)
    (hmU : ∀ t : ℝ≥0, ∫ ω, U t ω ∂P = 0) (hmV : ∀ t : ℝ≥0, ∫ ω, V t ω ∂P = 0)
    {k : ℕ} (idx : Fin k → ℝ≥0)
    (hcov : ∀ i j : Fin k, cov[U (idx i), U (idx j); P] = cov[V (idx i), V (idx j); P]) :
    IdentDistrib (fun ω i ↦ U (idx i) ω) (fun ω i ↦ V (idx i) ω) P P := by
  have : IsProbabilityMeasure P := hU.isProbabilityMeasure
  have hgU := hasGaussianLaw_fin_tuple hU idx
  have hgV := hasGaussianLaw_fin_tuple hV idx
  refine ⟨hgU.aemeasurable, hgV.aemeasurable, Measure.ext_of_charFunDual (funext fun L ↦ ?_)⟩
  rw [hgU.charFunDual_map_eq_fun L, hgV.charFunDual_map_eq_fun L]
  have hlinU : (fun ω ↦ L (fun i : Fin k ↦ U (idx i) ω)) =
      fun ω ↦ ∑ i : Fin k, L (Pi.single i 1) * U (idx i) ω :=
    funext fun ω ↦ dual_fin_apply_sum L _
  have hlinV : (fun ω ↦ L (fun i : Fin k ↦ V (idx i) ω)) =
      fun ω ↦ ∑ i : Fin k, L (Pi.single i 1) * V (idx i) ω :=
    funext fun ω ↦ dual_fin_apply_sum L _
  rw [hlinU, hlinV]
  have hintU : ∫ ω, (∑ i : Fin k, L (Pi.single i 1) * U (idx i) ω) ∂P = 0 := by
    rw [integral_finsetSum Finset.univ fun i _ ↦
      ((hU.hasGaussianLaw_eval (idx i)).integrable).const_mul _]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_const_mul, hmU (idx i), mul_zero]
  have hintV : ∫ ω, (∑ i : Fin k, L (Pi.single i 1) * V (idx i) ω) ∂P = 0 := by
    rw [integral_finsetSum Finset.univ fun i _ ↦
      ((hV.hasGaussianLaw_eval (idx i)).integrable).const_mul _]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_const_mul, hmV (idx i), mul_zero]
  have hmemU : ∀ i : Fin k, MemLp (fun ω ↦ L (Pi.single i 1) * U (idx i) ω) 2 P :=
    fun i ↦ ((hU.hasGaussianLaw_eval (idx i)).memLp_two).const_mul _
  have hmemV : ∀ i : Fin k, MemLp (fun ω ↦ L (Pi.single i 1) * V (idx i) ω) 2 P :=
    fun i ↦ ((hV.hasGaussianLaw_eval (idx i)).memLp_two).const_mul _
  have haeU : AEMeasurable (fun ω ↦ ∑ i : Fin k, L (Pi.single i 1) * U (idx i) ω) P :=
    Finset.univ.aemeasurable_fun_sum fun i _ ↦ (hmemU i).aemeasurable
  have haeV : AEMeasurable (fun ω ↦ ∑ i : Fin k, L (Pi.single i 1) * V (idx i) ω) P :=
    Finset.univ.aemeasurable_fun_sum fun i _ ↦ (hmemV i).aemeasurable
  have hvar :
      Var[fun ω ↦ ∑ i : Fin k, L (Pi.single i 1) * U (idx i) ω; P] =
        Var[fun ω ↦ ∑ i : Fin k, L (Pi.single i 1) * V (idx i) ω; P] := by
    rw [← covariance_self haeU, ← covariance_self haeV,
      covariance_fun_sum_fun_sum hmemU hmemU,
      covariance_fun_sum_fun_sum hmemV hmemV]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [covariance_const_mul_left, covariance_const_mul_right,
      covariance_const_mul_left, covariance_const_mul_right, hcov i j]
  rw [hintU, hintV, hvar]

/-- **Self-affinity of finite-dimensional distributions of fractional Brownian motion**:
for any `IsFractionalBrownianMotion H X P`, any scale factor `α : ℝ≥0`, and any finite tuple
`idx : Fin k → ℝ≥0`, `(X (α * idx i))_{i}` and `((α : ℝ) ^ H * X (idx i))_{i}` have the same
joint distribution under `P`. -/
theorem identDistrib_comp_mul_isFractionalBrownianMotion
    {H : ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hfbm : IsFractionalBrownianMotion H X P) (α : ℝ≥0) {k : ℕ} (idx : Fin k → ℝ≥0) :
    IdentDistrib (fun ω i ↦ X (α * idx i) ω)
      (fun ω i ↦ (α : ℝ) ^ H * X (idx i) ω) P P := by
  have : IsProbabilityMeasure P := hfbm.isProbabilityMeasure
  let U : ℝ≥0 → Ω → ℝ := fun t ω ↦ X (α * t) ω
  let V : ℝ≥0 → Ω → ℝ := fun t ω ↦ (α : ℝ) ^ H * X t ω
  have hU : IsGaussianProcess U P := hfbm.isGaussianProcess.comp_right (α * ·)
  have hV : IsGaussianProcess V P := hfbm.isGaussianProcess.smul fun _ ↦ (α : ℝ) ^ H
  have hmU : ∀ t : ℝ≥0, ∫ ω, U t ω ∂P = 0 := fun t ↦ hfbm.integral_eval (α * t)
  have hmV : ∀ t : ℝ≥0, ∫ ω, V t ω ∂P = 0 := fun t ↦ by
    dsimp [V]
    rw [integral_const_mul, hfbm.integral_eval t, mul_zero]
  refine identDistrib_fin_of_isGaussianProcess_eq_cov hU hV hmU hmV idx fun i j ↦ ?_
  dsimp [U, V]
  rw [hfbm.covariance_eval (α * idx i) (α * idx j), fbmCov_mul,
    covariance_const_mul_left, covariance_const_mul_right,
    hfbm.covariance_eval (idx i) (idx j), ← mul_assoc, ← sq, ← Real.rpow_two,
    ← Real.rpow_mul α.coe_nonneg, show H * 2 = 2 * H by ring]

/-- Finset-indexed **self-affinity of finite-dimensional distributions** of fractional Brownian
motion: for any finite set `I : Finset ℝ≥0` and `α : ℝ≥0`, `(X (α * t))_{t ∈ I}` and
`((α : ℝ) ^ H * X t)_{t ∈ I}` have the same joint distribution under `P`. -/
theorem identDistrib_finset_comp_mul_isFractionalBrownianMotion
    {H : ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hfbm : IsFractionalBrownianMotion H X P) (α : ℝ≥0) (I : Finset ℝ≥0) :
    IdentDistrib (fun ω (t : I) ↦ X (α * t.1) ω)
      (fun ω (t : I) ↦ (α : ℝ) ^ H * X t.1 ω) P P := by
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  have hfin := identDistrib_comp_mul_isFractionalBrownianMotion hfbm α (fun j ↦ (e.symm j).1)
  have hmeas : Measurable (fun (v : Fin (Fintype.card I) → ℝ) (t : I) ↦ v (e t)) :=
    Measurable.of_eval fun t ↦ measurable_pi_apply (e t)
  simpa only [Function.comp_def, Equiv.symm_apply_apply] using hfin.comp hmeas

/-- **Self-affinity of fractional Brownian motion as a process**: for any positive scale factor
`α > 0`, the rescaled process `(t, ω) ↦ (α : ℝ) ^ (-H) * X (α * t) ω` is again a fractional
Brownian motion with Hurst parameter `H` under `P`. -/
theorem isFractionalBrownianMotion_comp_mul
    {H : ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hfbm : IsFractionalBrownianMotion H X P) {α : ℝ≥0} (hα : 0 < α) :
    IsFractionalBrownianMotion H (fun t ω ↦ (α : ℝ) ^ (-H) * X (α * t) ω) P where
  isGaussianProcess :=
    (hfbm.isGaussianProcess.comp_right (α * ·)).smul fun _ ↦ (α : ℝ) ^ (-H)
  integral_eval t := by
    rw [integral_const_mul, hfbm.integral_eval (α * t), mul_zero]
  covariance_eval s t := by
    have : IsProbabilityMeasure P := hfbm.isProbabilityMeasure
    have hα_pos : (0 : ℝ) < (α : ℝ) := NNReal.coe_pos.mpr hα
    rw [covariance_const_mul_left, covariance_const_mul_right,
      hfbm.covariance_eval (α * s) (α * t), fbmCov_mul, ← mul_assoc, ← mul_assoc,
      ← Real.rpow_add hα_pos, show -H + -H = -(2 * H) by ring,
      ← Real.rpow_add hα_pos, neg_add_cancel, Real.rpow_zero, one_mul]
  ae_continuous := by
    filter_upwards [hfbm.ae_continuous] with ω hcont
    exact continuous_const.mul (hcont.comp (continuous_const.mul continuous_id))

private lemma changeProb_eq_of_identDistrib_triple
    {U V : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {r₁ r₂ : ℝ≥0}
    (h : IdentDistrib
      (fun ω ↦ (![U 0 ω, U r₁ ω, U (2 * r₁) ω] : Fin 3 → ℝ))
      (fun ω ↦ (![V 0 ω, V r₂ ω, V (2 * r₂) ω] : Fin 3 → ℝ)) P P) :
    changeProb U P r₁ = changeProb V P r₂ := by
  rw [changeProb_apply, changeProb_apply]
  let S₁ : Set (Fin 3 → ℝ) := {v | v 0 < v 1 ∧ v 2 ≤ v 1}
  let S₂ : Set (Fin 3 → ℝ) := {v | v 1 ≤ v 0 ∧ v 1 < v 2}
  have hS₁ : MeasurableSet S₁ :=
    (measurableSet_lt (measurable_pi_apply 0) (measurable_pi_apply 1)).inter
      (measurableSet_le (measurable_pi_apply 2) (measurable_pi_apply 1))
  have hS₂ : MeasurableSet S₂ :=
    (measurableSet_le (measurable_pi_apply 1) (measurable_pi_apply 0)).inter
      (measurableSet_lt (measurable_pi_apply 1) (measurable_pi_apply 2))
  have heq1 := congrArg ENNReal.toReal (h.measure_mem_eq hS₁)
  have heq2 := congrArg ENNReal.toReal (h.measure_mem_eq hS₂)
  exact congrArg₂ (· + ·) heq1 heq2

/-- **Scale invariance of `changeProb` for fractional Brownian motion**: for every positive delay
`τ > 0`, `changeProb X P τ = changeProb X P 1`. -/
theorem changeProb_eq_changeProb_one_of_isFractionalBrownianMotion
    {H : ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hfbm : IsFractionalBrownianMotion H X P) {τ : ℝ≥0} (hτ : 0 < τ) :
    changeProb X P τ = changeProb X P 1 := by
  have hscale_pos : 0 < (τ : ℝ) ^ H := Real.rpow_pos_of_pos (NNReal.coe_pos.mpr hτ) H
  have hmono : StrictMono (fun y : ℝ ↦ (τ : ℝ) ^ H * y) := strictMono_id.const_mul hscale_pos
  rw [← changeProb_comp_strictMono hmono X P 1]
  refine changeProb_eq_of_identDistrib_triple (V := fun t ω ↦ (τ : ℝ) ^ H * X t ω) ?_
  have hid := identDistrib_comp_mul_isFractionalBrownianMotion hfbm τ ![0, 1, 2]
  have hL : (fun ω i ↦ X (τ * ![0, 1, 2] i) ω) =
      fun ω ↦ (![X 0 ω, X τ ω, X (2 * τ) ω] : Fin 3 → ℝ) := by
    ext ω i
    fin_cases i
    · simp
    · simp
    · simp [mul_comm τ 2]
  have hR : (fun ω i ↦ (τ : ℝ) ^ H * X (![0, 1, 2] i) ω) =
      fun ω ↦ (![(τ : ℝ) ^ H * X 0 ω, (τ : ℝ) ^ H * X 1 ω,
        (τ : ℝ) ^ H * X (2 * 1) ω] : Fin 3 → ℝ) := by
    ext ω i
    fin_cases i <;> simp
  rwa [hL, hR] at hid

/-- For fractional Brownian motion, `changeProb X P τ₁ = changeProb X P τ₂` for all positive
delays `τ₁ > 0` and `τ₂ > 0`. -/
theorem changeProb_eq_changeProb_of_isFractionalBrownianMotion
    {H : ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hfbm : IsFractionalBrownianMotion H X P)
    {τ₁ τ₂ : ℝ≥0} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) :
    changeProb X P τ₁ = changeProb X P τ₂ := by
  rw [changeProb_eq_changeProb_one_of_isFractionalBrownianMotion hfbm hτ₁,
    changeProb_eq_changeProb_one_of_isFractionalBrownianMotion hfbm hτ₂]

/-- **Scale invariance of `hurstDelay` for fractional Brownian motion**: for every positive delay
`τ > 0`, `hurstDelay X P τ = hurstDelay X P 1`. -/
theorem hurstDelay_eq_hurstDelay_one_of_isFractionalBrownianMotion
    {H : ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hfbm : IsFractionalBrownianMotion H X P) {τ : ℝ≥0} (hτ : 0 < τ) :
    hurstDelay X P τ = hurstDelay X P 1 := by
  rw [hurstDelay_apply, hurstDelay_apply,
    changeProb_eq_changeProb_one_of_isFractionalBrownianMotion hfbm hτ]

/-- For fractional Brownian motion, `hurstDelay X P τ₁ = hurstDelay X P τ₂` for all positive
delays `τ₁ > 0` and `τ₂ > 0`. -/
theorem hurstDelay_eq_hurstDelay_of_isFractionalBrownianMotion
    {H : ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hfbm : IsFractionalBrownianMotion H X P)
    {τ₁ τ₂ : ℝ≥0} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) :
    hurstDelay X P τ₁ = hurstDelay X P τ₂ := by
  rw [hurstDelay_eq_hurstDelay_one_of_isFractionalBrownianMotion hfbm hτ₁,
    hurstDelay_eq_hurstDelay_one_of_isFractionalBrownianMotion hfbm hτ₂]

/-! ### Strict stationarity of continuous-time unit increments and fractional Brownian noise -/

private lemma isGaussianProcess_stepIncrement
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hgp : IsGaussianProcess X P) (τ : ℝ≥0) :
    IsGaussianProcess (fun t ω ↦ X (t + τ) ω - X t ω) P where
  hasGaussianLaw I := by
    classical
    let J : Finset ℝ≥0 := I ∪ I.image (· + τ)
    have hmem0 : ∀ i : I, i.1 ∈ J := fun i ↦ Finset.mem_union_left _ i.2
    have hmem1 : ∀ i : I, i.1 + τ ∈ J :=
      fun i ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ i.2)
    let L : (J → ℝ) →L[ℝ] (I → ℝ) :=
      ContinuousLinearMap.pi fun i ↦
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J ↦ ℝ) (⟨i.1 + τ, hmem1 i⟩ : J) -
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J ↦ ℝ) (⟨i.1, hmem0 i⟩ : J)
    exact ((hgp.hasGaussianLaw J).map_fun L).congr (.of_forall fun _ ↦ rfl)

/-- The unit-increment process `(t, ω) ↦ X (t + 1) ω - X t ω` of any Gaussian process `X` on
`ℝ≥0` is again a Gaussian process under `P`. -/
theorem isGaussianProcess_unitIncrement
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hgp : IsGaussianProcess X P) :
    IsGaussianProcess (fun t ω ↦ X (t + 1) ω - X t ω) P :=
  isGaussianProcess_stepIncrement hgp 1

private lemma cov_unitIncrement_shift
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hstat : ∀ τ t₁ t₂ : ℝ≥0,
      cov[X (t₁ + τ + 1) - X (t₁ + τ), X (t₁ + 1) - X t₁; P] =
        cov[X (t₂ + τ + 1) - X (t₂ + τ), X (t₂ + 1) - X t₂; P])
    (s a b : ℝ≥0) :
    cov[X (s + a + 1) - X (s + a), X (s + b + 1) - X (s + b); P] =
      cov[X (a + 1) - X a, X (b + 1) - X b; P] := by
  rcases le_total b a with hba | hab
  · have ha : b + (a - b) = a := add_tsub_cancel_of_le hba
    have hsa : (s + b) + (a - b) = s + a := by rw [add_assoc, ha]
    have h := hstat (a - b) (s + b) b
    rwa [hsa, ha] at h
  · have hb : a + (b - a) = b := add_tsub_cancel_of_le hab
    have hsb : (s + a) + (b - a) = s + b := by rw [add_assoc, hb]
    rw [covariance_comm, covariance_comm (X (a + 1) - X a)]
    have h := hstat (b - a) (s + a) a
    rwa [hsb, hb] at h

/-- **Strict stationarity of continuous-time unit increments**: for any zero-mean Gaussian process
`X : ℝ≥0 → Ω → ℝ` whose unit increments `Y t ω = X (t + 1) ω - X t ω` have shift-invariant lag
covariances, every continuous-time shift `s : ℝ≥0` preserves all finite-dimensional distributions
of `Y`. -/
theorem identDistrib_unitIncrement_shift_of_isGaussianProcess
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hgp : IsGaussianProcess X P)
    (hmean : ∀ t : ℝ≥0, ∫ ω, X t ω ∂P = 0)
    (hstat : ∀ τ t₁ t₂ : ℝ≥0,
      cov[X (t₁ + τ + 1) - X (t₁ + τ), X (t₁ + 1) - X t₁; P] =
        cov[X (t₂ + τ + 1) - X (t₂ + τ), X (t₂ + 1) - X t₂; P])
    (s : ℝ≥0) {k : ℕ} (idx : Fin k → ℝ≥0) :
    IdentDistrib
      (fun ω i ↦ X (s + idx i + 1) ω - X (s + idx i) ω)
      (fun ω i ↦ X (idx i + 1) ω - X (idx i) ω) P P := by
  let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ X (t + 1) ω - X t ω
  have hY : IsGaussianProcess Y P := isGaussianProcess_unitIncrement hgp
  have hYs : IsGaussianProcess (fun t ω ↦ Y (s + t) ω) P := hY.comp_right (s + ·)
  have hmY : ∀ t : ℝ≥0, ∫ ω, Y t ω ∂P = 0 := fun t ↦ by
    dsimp [Y]
    rw [integral_sub (hgp.hasGaussianLaw_eval (t + 1)).integrable
      (hgp.hasGaussianLaw_eval t).integrable, hmean (t + 1), hmean t, sub_zero]
  exact identDistrib_fin_of_isGaussianProcess_eq_cov hYs hY (fun t ↦ hmY (s + t)) hmY idx
    fun i j ↦ cov_unitIncrement_shift hstat s (idx i) (idx j)

/-- **Strict stationarity of fractional Brownian noise**: for any fractional Brownian motion `X`,
every continuous-time shift `s : ℝ≥0` preserves all finite-dimensional distributions of the
unit-increment process `Y t ω = X (t + 1) ω - X t ω`. -/
theorem identDistrib_unitIncrement_shift_of_isFractionalBrownianMotion
    {H : ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hfbm : IsFractionalBrownianMotion H X P) (s : ℝ≥0) {k : ℕ} (idx : Fin k → ℝ≥0) :
    IdentDistrib
      (fun ω i ↦ X (s + idx i + 1) ω - X (s + idx i) ω)
      (fun ω i ↦ X (idx i + 1) ω - X (idx i) ω) P P :=
  identDistrib_unitIncrement_shift_of_isGaussianProcess hfbm.isGaussianProcess hfbm.integral_eval
    (covariance_unit_increment_shift_eq_of_isFractionalBrownianMotion hfbm) s idx

/-- **Pattern-occurrence stationarity at all continuous locations and delays for fBm**:
`changeProbAt X P t τ = changeProb X P τ` for every `t τ : ℝ≥0`. -/
theorem changeProbAt_eq_changeProb_of_isFractionalBrownianMotion
    {H : ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hfbm : IsFractionalBrownianMotion H X P) (t τ : ℝ≥0) :
    changeProbAt X P t τ = changeProb X P τ := by
  refine changeProbAt_eq_changeProb_of_identDistrib_increments ?_
  let Z : ℝ≥0 → Ω → ℝ := fun s ω ↦ X (s + τ) ω - X s ω
  have hZ : IsGaussianProcess Z P := isGaussianProcess_stepIncrement hfbm.isGaussianProcess τ
  have hZt : IsGaussianProcess (fun s ω ↦ Z (t + s) ω) P := hZ.comp_right (t + ·)
  have hmZ : ∀ s : ℝ≥0, ∫ ω, Z s ω ∂P = 0 := fun s ↦ by
    dsimp [Z]
    rw [integral_sub (hfbm.integrable_eval (s + τ)) (hfbm.integrable_eval s),
      hfbm.integral_eval (s + τ), hfbm.integral_eval s, sub_zero]
  have hfin := identDistrib_fin_of_isGaussianProcess_eq_cov hZt hZ
    (fun s ↦ hmZ (t + s)) hmZ ![0, τ] fun i j ↦ by
      change cov[X (t + ![0, τ] i + τ) - X (t + ![0, τ] i),
          X (t + ![0, τ] j + τ) - X (t + ![0, τ] j); P] =
        cov[X (![0, τ] i + τ) - X (![0, τ] i), X (![0, τ] j + τ) - X (![0, τ] j); P]
      rw [covariance_sub_sub_of_isFractionalBrownianMotion hfbm,
        covariance_sub_sub_of_isFractionalBrownianMotion hfbm]
      push_cast
      congr 1
      ring_nf
  have hmeas : Measurable (fun v : Fin 2 → ℝ ↦ (v 0, v 1)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have hcomp := hfin.comp hmeas
  have hL : ((fun v : Fin 2 → ℝ ↦ (v 0, v 1)) ∘ fun ω i ↦ Z (t + ![0, τ] i) ω) =
      fun ω ↦ (X (t + τ) ω - X t ω, X (t + 2 * τ) ω - X (t + τ) ω) := by
    ext ω <;> simp [Z, two_mul, add_assoc]
  have hR : ((fun v : Fin 2 → ℝ ↦ (v 0, v 1)) ∘ fun ω i ↦ Z (![0, τ] i) ω) =
      fun ω ↦ (X τ ω - X 0 ω, X (2 * τ) ω - X τ ω) := by
    ext ω <;> simp [Z, two_mul]
  rwa [hL, hR] at hcomp

end SelfAffinityAndStationarity

/-! ### Coeurjolly's characterization of `changeProb` and `hurstDelay` for fBm -/

section CoeurjollyCharacterization

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Closed-form change probability of fractional Brownian motion**: for `0 < H` and every
positive delay `τ > 0`,
`changeProb X P τ = 1 - (2 / π) * arcsin(2 ^ (H - 1))`. -/
theorem changeProb_eq_of_isFractionalBrownianMotion
    {H : ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hfbm : IsFractionalBrownianMotion H X P) (hH0 : 0 < H) {τ : ℝ≥0} (hτ : 0 < τ) :
    changeProb X P τ = 1 - (2 / Real.pi) * Real.arcsin ((2 : ℝ) ^ (H - 1)) := by
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := NNReal.coe_pos.mpr hτ
  have hpow_pos : (0 : ℝ) < (τ : ℝ) ^ (2 * H) := Real.rpow_pos_of_pos hτ_pos (2 * H)
  have hv1 : Var[X τ - X 0; P] = (τ : ℝ) ^ (2 * H) := by
    rw [variance_sub_of_isFractionalBrownianMotion hfbm hH0.ne' 0 τ, NNReal.coe_zero, sub_zero,
      abs_of_nonneg τ.coe_nonneg]
  have hv2 : Var[X (2 * τ) - X τ; P] = (τ : ℝ) ^ (2 * H) := by
    rw [variance_sub_of_isFractionalBrownianMotion hfbm hH0.ne' τ (2 * τ), NNReal.coe_mul,
      NNReal.coe_ofNat, show 2 * (τ : ℝ) - (τ : ℝ) = (τ : ℝ) by ring,
      abs_of_nonneg τ.coe_nonneg]
  have hcov : cov[X τ - X 0, X (2 * τ) - X τ; P] =
      ((2 : ℝ) ^ (2 * H - 1) - 1) * (τ : ℝ) ^ (2 * H) := by
    rw [covariance_sub_sub_of_isFractionalBrownianMotion hfbm 0 τ τ (2 * τ),
      NNReal.coe_zero, NNReal.coe_mul, NNReal.coe_ofNat,
      sub_self, abs_zero, Real.zero_rpow (mul_ne_zero two_ne_zero hH0.ne'),
      zero_sub, abs_neg, abs_of_nonneg (mul_nonneg zero_le_two τ.coe_nonneg),
      zero_sub, abs_neg, abs_of_nonneg τ.coe_nonneg,
      show (τ : ℝ) - 2 * (τ : ℝ) = -(τ : ℝ) by ring, abs_neg, abs_of_nonneg τ.coe_nonneg,
      Real.mul_rpow zero_le_two τ.coe_nonneg]
    have h2pow : (1 / 2 : ℝ) * (2 : ℝ) ^ (2 * H) = (2 : ℝ) ^ (2 * H - 1) := by
      rw [Real.rpow_sub two_pos, Real.rpow_one]
      ring
    calc
      (1 / 2 : ℝ) * ((2 : ℝ) ^ (2 * H) * (τ : ℝ) ^ (2 * H) + 0 -
          (τ : ℝ) ^ (2 * H) - (τ : ℝ) ^ (2 * H))
          = ((1 / 2 : ℝ) * (2 : ℝ) ^ (2 * H) - 1) * (τ : ℝ) ^ (2 * H) := by ring
      _ = ((2 : ℝ) ^ (2 * H - 1) - 1) * (τ : ℝ) ^ (2 * H) := by rw [h2pow]
  rw [changeProb_eq_arcsin_of_isGaussianProcess hfbm.isGaussianProcess hfbm.integral_eval
    (hv1 ▸ hpow_pos) (hv2 ▸ hpow_pos), hv1, hv2, hcov, ← sq, Real.sqrt_sq hpow_pos.le]
  have hrad :
      (((2 : ℝ) ^ (2 * H - 1) - 1) * (τ : ℝ) ^ (2 * H)) / (2 * (τ : ℝ) ^ (2 * H)) + 1 / 2 =
        ((2 : ℝ) ^ (H - 1)) ^ 2 := by
    have hcancel :
        (((2 : ℝ) ^ (2 * H - 1) - 1) * (τ : ℝ) ^ (2 * H)) / (2 * (τ : ℝ) ^ (2 * H)) + 1 / 2 =
          (2 : ℝ) ^ (2 * H - 1) / (2 : ℝ) ^ (1 : ℝ) := by
      rw [Real.rpow_one]
      field_simp [hpow_pos.ne']
      ring
    rw [hcancel, ← Real.rpow_sub two_pos (2 * H - 1) 1,
      ← Real.rpow_two, ← Real.rpow_mul zero_le_two,
      show 2 * H - 1 - 1 = (H - 1) * 2 by ring]
  rw [hrad, Real.sqrt_sq (Real.rpow_nonneg zero_le_two _)]

/-- For `H ∈ (0, 1)` and `τ > 0`, the change probability of a fractional Brownian motion lies
strictly in `(0, 2 / 3)`. -/
theorem changeProb_mem_Ioo_two_thirds_of_isFractionalBrownianMotion
    {H : ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hfbm : IsFractionalBrownianMotion H X P) (hH0 : 0 < H) (hH1 : H < 1)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    changeProb X P τ ∈ Set.Ioo 0 (2 / 3) := by
  rw [changeProb_eq_of_isFractionalBrownianMotion hfbm hH0 hτ]
  have h2_gt_half : (1 / 2 : ℝ) < (2 : ℝ) ^ (H - 1) := by
    have hhalf : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
    rw [hhalf]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
  have h2_lt_one : (2 : ℝ) ^ (H - 1) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have harcsin_lt : Real.arcsin ((2 : ℝ) ^ (H - 1)) < Real.pi / 2 := by
    rw [← Real.arcsin_one]
    exact Real.arcsin_lt_arcsin (by linarith) h2_lt_one le_rfl
  have harcsin_gt : Real.pi / 6 < Real.arcsin ((2 : ℝ) ^ (H - 1)) := by
    have hsin_six : Real.arcsin (1 / 2 : ℝ) = Real.pi / 6 := by
      rw [← Real.sin_pi_div_six]
      exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    rw [← hsin_six]
    exact Real.arcsin_lt_arcsin (by norm_num) h2_gt_half h2_lt_one.le
  have hpi : 0 < 2 / Real.pi := div_pos two_pos Real.pi_pos
  refine ⟨?_, ?_⟩
  · have hmul : (2 / Real.pi) * Real.arcsin ((2 : ℝ) ^ (H - 1)) < 1 := by
      calc
        (2 / Real.pi) * Real.arcsin ((2 : ℝ) ^ (H - 1))
            < (2 / Real.pi) * (Real.pi / 2) := mul_lt_mul_of_pos_left harcsin_lt hpi
        _ = 1 := by field_simp [Real.pi_ne_zero]
    linarith
  · have hmul : (1 / 3 : ℝ) < (2 / Real.pi) * Real.arcsin ((2 : ℝ) ^ (H - 1)) := by
      calc
        (1 / 3 : ℝ) = (2 / Real.pi) * (Real.pi / 6) := by field_simp [Real.pi_ne_zero]; ring
        _ < (2 / Real.pi) * Real.arcsin ((2 : ℝ) ^ (H - 1)) :=
            mul_lt_mul_of_pos_left harcsin_gt hpi
    linarith

/-- For any fractional Brownian motion with `0 < H` and any delay `τ : ℝ≥0`,
`changeProb X P τ ≤ 2 / 3`. -/
theorem changeProb_le_two_thirds_of_isFractionalBrownianMotion
    {H : ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hfbm : IsFractionalBrownianMotion H X P) (hH0 : 0 < H) (τ : ℝ≥0) :
    changeProb X P τ ≤ 2 / 3 := by
  rcases eq_or_ne τ 0 with rfl | hτ0
  · rw [changeProb_zero]
    norm_num
  · have hτ : 0 < τ := pos_iff_ne_zero.mpr hτ0
    rcases (le_one_of_isFractionalBrownianMotion hfbm hH0).eq_or_lt with rfl | hH1
    · rw [changeProb_eq_of_isFractionalBrownianMotion hfbm zero_lt_one hτ, sub_self,
        Real.rpow_zero, Real.arcsin_one]
      have : 1 - 2 / Real.pi * (Real.pi / 2) = 0 := by field_simp [Real.pi_ne_zero]; ring
      rw [this]
      norm_num
    · exact (changeProb_mem_Ioo_two_thirds_of_isFractionalBrownianMotion hfbm hH0 hH1 hτ).2.le

/-- **Coeurjolly's identity for fractional Brownian motion**: for `0 < H` and every positive delay
`τ > 0`, the delay-dependent Hurst exponent recovers the true Hurst parameter:
`hurstDelay X P τ = H`. -/
theorem hurstDelay_eq_of_isFractionalBrownianMotion
    {H : ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hfbm : IsFractionalBrownianMotion H X P) (hH0 : 0 < H) {τ : ℝ≥0} (hτ : 0 < τ) :
    hurstDelay X P τ = H := by
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := NNReal.coe_pos.mpr hτ
  have hv1 : Var[X τ; P] = (τ : ℝ) ^ (2 * H) := hfbm.variance_eval hH0.ne' τ
  have hv2 : Var[X (2 * τ); P] = (2 * (τ : ℝ)) ^ (2 * H) := by
    simpa only [NNReal.coe_mul, NNReal.coe_ofNat] using hfbm.variance_eval hH0.ne' (2 * τ)
  have hv_sub : Var[X (2 * τ) - X τ; P] = (τ : ℝ) ^ (2 * H) := by
    rw [variance_sub_of_isFractionalBrownianMotion hfbm hH0.ne' τ (2 * τ),
      NNReal.coe_mul, NNReal.coe_ofNat, show 2 * (τ : ℝ) - (τ : ℝ) = (τ : ℝ) by ring,
      abs_of_nonneg τ.coe_nonneg]
  have hpow1 : 0 < (τ : ℝ) ^ (2 * H) := Real.rpow_pos_of_pos hτ_pos (2 * H)
  have hpow2 : 0 < (2 * (τ : ℝ)) ^ (2 * H) :=
    Real.rpow_pos_of_pos (mul_pos two_pos hτ_pos) (2 * H)
  rw [hurstDelay_eq_half_logb_variance_ratio hfbm.isGaussianProcess
      (hfbm.eval_zero_ae_eq_zero hH0) hfbm.integral_eval (hv1 ▸ hpow1) (hv1.trans hv_sub.symm)
      (hv2 ▸ hpow2),
    hv2, hv1, Real.mul_rpow zero_le_two τ.coe_nonneg,
    mul_div_cancel_right₀ _ hpow1.ne',
    Real.logb_rpow_eq_mul_logb_of_pos two_pos,
    Real.logb_self_eq_one one_lt_two]
  ring

/-- Equivalent `hurstTransform` form of **Coeurjolly's identity**: for `0 < H` and `τ > 0`,
`hurstTransform (changeProb X P τ) = H`. -/
theorem hurstTransform_changeProb_eq_of_isFractionalBrownianMotion
    {H : ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hfbm : IsFractionalBrownianMotion H X P) (hH0 : 0 < H) {τ : ℝ≥0} (hτ : 0 < τ) :
    hurstTransform (changeProb X P τ) = H := by
  rw [← hurstDelay_apply]
  exact hurstDelay_eq_of_isFractionalBrownianMotion hfbm hH0 hτ

/-- At `H = 1 / 2`, a fractional Brownian motion has change probability `1 / 2` at every positive
delay `τ > 0`. -/
theorem changeProb_eq_half_of_isFractionalBrownianMotion_half
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hfbm : IsFractionalBrownianMotion (1 / 2) X P) {τ : ℝ≥0} (hτ : 0 < τ) :
    changeProb X P τ = 1 / 2 := by
  rw [changeProb_eq_of_isFractionalBrownianMotion hfbm (by norm_num) hτ,
    show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num,
    Real.rpow_neg zero_le_two, ← Real.sqrt_eq_rpow]
  have harg : ((√2)⁻¹ : ℝ) = Real.sin (Real.pi / 4) := by
    rw [Real.sin_pi_div_four]
    field_simp
    rw [Real.sq_sqrt zero_le_two]
  rw [harg, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  field_simp [Real.pi_ne_zero]
  ring

/-- A standard Brownian motion (`IsBrownianReal X P`) has change probability `1 / 2` at every
positive delay `τ > 0`. -/
theorem changeProb_eq_half_of_isBrownianReal
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsBrownianReal X P) {τ : ℝ≥0} (hτ : 0 < τ) :
    changeProb X P τ = 1 / 2 :=
  changeProb_eq_half_of_isFractionalBrownianMotion_half
    (isBrownianReal_iff_isFractionalBrownianMotion_half.mp hB) hτ

/-- At the smooth boundary `H = 1`, a fractional Brownian motion has change probability `0` at
every delay `τ : ℝ≥0`. -/
theorem changeProb_eq_zero_of_isFractionalBrownianMotion_one
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hfbm : IsFractionalBrownianMotion 1 X P) (τ : ℝ≥0) :
    changeProb X P τ = 0 := by
  rcases eq_or_ne τ 0 with rfl | hτ0
  · exact changeProb_zero X P
  · have hτ : 0 < τ := pos_iff_ne_zero.mpr hτ0
    rw [changeProb_eq_of_isFractionalBrownianMotion hfbm zero_lt_one hτ, sub_self,
      Real.rpow_zero, Real.arcsin_one]
    field_simp [Real.pi_ne_zero]
    ring

/-- At the smooth boundary `H = 1`, a fractional Brownian motion has delay-dependent Hurst exponent
`1` at every delay `τ : ℝ≥0`. -/
theorem hurstDelay_eq_one_of_isFractionalBrownianMotion_one
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hfbm : IsFractionalBrownianMotion 1 X P) (τ : ℝ≥0) :
    hurstDelay X P τ = 1 := by
  rw [hurstDelay_apply, changeProb_eq_zero_of_isFractionalBrownianMotion_one hfbm τ,
    hurstTransform_zero]

/-- **Surjectivity of fractional Brownian change probabilities onto `(0, 2 / 3)`**: for every
target change probability `p ∈ Set.Ioo (0 : ℝ) (2 / 3)`, there exist a probability measure `P` on
`ℝ≥0 → ℝ` and an everywhere-continuous fractional Brownian motion `X` with Hurst parameter
`hurstTransform p ∈ Set.Ioo 0 1` whose change probability equals `p` at every positive delay
`τ > 0`. -/
theorem exists_isFractionalBrownianMotion_with_changeProb
    {p : ℝ} (hp : p ∈ Set.Ioo 0 (2 / 3)) :
    hurstTransform p ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∃ (P : Measure (ℝ≥0 → ℝ)) (_ : IsProbabilityMeasure P)
        (X : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ),
        IsFractionalBrownianMotion (hurstTransform p) X P ∧
        (∀ ω, Continuous (X · ω)) ∧
        (∀ τ : ℝ≥0, 0 < τ → changeProb X P τ = p) ∧
        (∀ τ : ℝ≥0, 0 < τ → hurstDelay X P τ = hurstTransform p) := by
  have hH_mem : hurstTransform p ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [← image_hurstTransform_Ioo]
    exact ⟨p, hp, rfl⟩
  obtain ⟨P, hP, X, hfbm, hcont, _, _⟩ :=
    exists_continuous_isFractionalBrownianMotion hH_mem.1 hH_mem.2.le
  refine ⟨hH_mem, P, hP, X, hfbm, hcont, fun τ hτ ↦ ?_, fun τ hτ ↦
    hurstDelay_eq_of_isFractionalBrownianMotion hfbm hH_mem.1 hτ⟩
  have hcp_mem :=
    changeProb_mem_Ioo_two_thirds_of_isFractionalBrownianMotion hfbm hH_mem.1 hH_mem.2 hτ
  exact strictAntiOn_hurstTransform.injOn hcp_mem hp
    (hurstTransform_changeProb_eq_of_isFractionalBrownianMotion hfbm hH_mem.1 hτ)

end CoeurjollyCharacterization

/-! ### Unit-increment autocorrelation formula and asymptotic power law for fBm -/

section AutocorrelationAsymptotics

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma covariance_eq_of_ae_eq {P : Measure Ω} {f₁ f₂ g₁ g₂ : Ω → ℝ}
    (hf : f₁ =ᵐ[P] f₂) (hg : g₁ =ᵐ[P] g₂) :
    cov[f₁, g₁; P] = cov[f₂, g₂; P] := by
  simp only [covariance, integral_congr_ae hf, integral_congr_ae hg]
  refine integral_congr_ae ?_
  filter_upwards [hf, hg] with ω hωf hωg
  rw [hωf, hωg]

/-- **Unit-increment autocorrelation formula for fractional Brownian motion**: for `0 < H` and
every lag `τ : ℝ≥0`,
`incrAutocorr X P τ = (1 / 2) * (|τ + 1| ^ (2 * H) - 2 * |τ| ^ (2 * H) + |τ - 1| ^ (2 * H))`. -/
theorem incrAutocorr_eq_of_isFractionalBrownianMotion
    {H : ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hfbm : IsFractionalBrownianMotion H X P) (hH0 : 0 < H) (τ : ℝ≥0) :
    incrAutocorr X P τ =
      (1 / 2 : ℝ) *
        (|(τ : ℝ) + 1| ^ (2 * H) - 2 * |(τ : ℝ)| ^ (2 * H) + |(τ : ℝ) - 1| ^ (2 * H)) := by
  rw [incrAutocorr_apply, hfbm.variance_eval hH0.ne' 1, NNReal.coe_one, Real.one_rpow, div_one]
  have hsub1 : X (0 + 1) - X 0 =ᵐ[P] X 1 := by
    filter_upwards [hfbm.eval_zero_ae_eq_zero hH0] with ω hω
    simp [hω]
  have hcov :
      cov[X (τ + 1) - X τ, X 1; P] = cov[X (0 + τ + 1) - X (0 + τ), X (0 + 1) - X 0; P] := by
    rw [zero_add]
    exact covariance_eq_of_ae_eq EventuallyEq.rfl hsub1.symm
  rw [hcov, covariance_unit_increment_shift_of_isFractionalBrownianMotion hfbm τ 0]

/-- At `H = 1 / 2`, unit increments of fractional Brownian motion at lags `τ ≥ 1` are
uncorrelated: `incrAutocorr X P τ = 0`. -/
theorem incrAutocorr_eq_zero_of_isFractionalBrownianMotion_half
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hfbm : IsFractionalBrownianMotion (1 / 2) X P) {τ : ℝ≥0} (hτ : 1 ≤ τ) :
    incrAutocorr X P τ = 0 := by
  have hτ1 : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ
  rw [incrAutocorr_eq_of_isFractionalBrownianMotion hfbm (by norm_num) τ,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num,
    Real.rpow_one, Real.rpow_one, Real.rpow_one,
    abs_of_nonneg (by positivity), abs_of_nonneg τ.coe_nonneg,
    abs_of_nonneg (sub_nonneg.mpr hτ1)]
  ring

/-- For a standard Brownian motion (`IsBrownianReal X P`), `incrAutocorr X P τ = 0` for every lag
`τ ≥ 1`. -/
theorem incrAutocorr_eq_zero_of_isBrownianReal
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsBrownianReal X P) {τ : ℝ≥0} (hτ : 1 ≤ τ) :
    incrAutocorr X P τ = 0 :=
  incrAutocorr_eq_zero_of_isFractionalBrownianMotion_half
    (isBrownianReal_iff_isFractionalBrownianMotion_half.mp hB) hτ

private lemma hasDerivAt_one_add_rpow (p : ℝ) {u : ℝ} (hu : -1 < u) :
    HasDerivAt (fun x : ℝ ↦ (1 + x) ^ p) (p * (1 + u) ^ (p - 1)) u := by
  have h := (((hasStrictDerivAt_id u).const_add 1).rpow
    (hasStrictDerivAt_const u p) (show 0 < 1 + u by linarith)).hasDerivAt
  dsimp only [id_eq] at h
  exact h.congr_deriv (by ring)

private lemma hasDerivAt_one_sub_rpow (p : ℝ) {u : ℝ} (hu : u < 1) :
    HasDerivAt (fun x : ℝ ↦ (1 - x) ^ p) (-p * (1 - u) ^ (p - 1)) u := by
  have h := (((hasStrictDerivAt_id u).const_sub 1).rpow
    (hasStrictDerivAt_const u p) (show 0 < 1 - u by linarith)).hasDerivAt
  dsimp only [id_eq] at h
  exact h.congr_deriv (by ring)

private lemma continuousOn_one_pm_rpow (q : ℝ) :
    ContinuousOn (fun u : ℝ ↦ (1 + u) ^ q) (Ico 0 (1 / 2)) ∧
      ContinuousOn (fun u : ℝ ↦ (1 - u) ^ q) (Ico 0 (1 / 2)) := by
  refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · exact ((hasDerivAt_one_add_rpow q (by linarith [hu.1])).continuousAt).continuousWithinAt
  · exact ((hasDerivAt_one_sub_rpow q (by linarith [hu.2])).continuousAt).continuousWithinAt

private lemma tendsto_second_diff_rpow_nhdsGT_zero (p : ℝ) :
    Tendsto (fun u : ℝ ↦ ((1 + u) ^ p + (1 - u) ^ p - 2) / (2 * u ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (p * (p - 1) / 2)) := by
  let f : ℝ → ℝ := fun u ↦ (1 + u) ^ p + (1 - u) ^ p - 2
  let f' : ℝ → ℝ := fun u ↦ p * ((1 + u) ^ (p - 1) - (1 - u) ^ (p - 1))
  let f'' : ℝ → ℝ := fun u ↦ p * ((p - 1) * (1 + u) ^ (p - 2) + (p - 1) * (1 - u) ^ (p - 2))
  let g : ℝ → ℝ := fun u ↦ 2 * u ^ 2
  let g' : ℝ → ℝ := fun u ↦ 4 * u
  have hab : (0 : ℝ) < 1 / 2 := by norm_num
  have hdiv1 : Tendsto (fun u : ℝ ↦ f' u / g' u) (𝓝[>] (0 : ℝ)) (𝓝 (p * (p - 1) / 2)) := by
    refine HasDerivAt.lhopital_zero_right_on_Ico hab
      (f' := f'') (g' := fun _ ↦ (4 : ℝ)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro u hu
      have hd1 := hasDerivAt_one_add_rpow (p - 1) (by linarith [hu.1])
      have hd2 := hasDerivAt_one_sub_rpow (p - 1) (by linarith [hu.2])
      refine ((hd1.sub hd2).const_mul p).congr_deriv ?_
      dsimp only [f'']
      rw [show p - 1 - 1 = p - 2 by ring]
      ring
    · intro u _
      simpa using (hasDerivAt_id u).const_mul (4 : ℝ)
    · exact ((continuousOn_one_pm_rpow (p - 1)).1.sub
        (continuousOn_one_pm_rpow (p - 1)).2).const_mul p
    · exact Continuous.continuousOn (by fun_prop)
    · intro _ _; norm_num
    · dsimp only [f']; simp
    · dsimp only [g']; norm_num
    · have hc1 := (hasDerivAt_one_add_rpow (p - 2) (u := 0) (by norm_num)).continuousAt
      have hc2 := (hasDerivAt_one_sub_rpow (p - 2) (u := 0) (by norm_num)).continuousAt
      have hcont : ContinuousAt (fun u : ℝ ↦ f'' u / 4) 0 := by
        dsimp [f'']
        exact (((hc1.const_mul (p - 1)).add (hc2.const_mul (p - 1))).const_mul p).div_const 4
      have hval : f'' 0 / 4 = p * (p - 1) / 2 := by
        simp only [f'', add_zero, sub_zero, Real.one_rpow]
        ring
      rw [← hval]
      exact tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto
  refine HasDerivAt.lhopital_zero_right_on_Ico hab
    (f' := f') (g' := g') ?_ ?_ ?_ ?_ ?_ ?_ ?_ hdiv1
  · intro u hu
    have hd1 := hasDerivAt_one_add_rpow p (by linarith [hu.1])
    have hd2 := hasDerivAt_one_sub_rpow p (by linarith [hu.2])
    refine ((hd1.add hd2).sub_const 2).congr_deriv ?_
    dsimp only [f']
    ring
  · intro u _
    have hd : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
    refine (hd.const_mul 2).congr_deriv ?_
    dsimp only [g']
    ring
  · exact (((continuousOn_one_pm_rpow p).1.add (continuousOn_one_pm_rpow p).2).sub
      continuousOn_const)
  · exact Continuous.continuousOn (by fun_prop)
  · intro u hu; linarith [hu.1]
  · rw [add_zero, sub_zero, Real.one_rpow]; norm_num
  · norm_num

/-- **Asymptotic power law of the unit-increment autocorrelation of fBm**: for `0 < H`,
`incrAutocorr X P τ / (τ : ℝ) ^ (2 * H - 2) → H * (2 * H - 1)` as `τ → ∞` in `ℝ≥0`. -/
theorem tendsto_incrAutocorr_div_rpow_of_isFractionalBrownianMotion
    {H : ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hfbm : IsFractionalBrownianMotion H X P) (hH0 : 0 < H) :
    Tendsto (fun τ : ℝ≥0 ↦ incrAutocorr X P τ / (τ : ℝ) ^ (2 * H - 2))
      atTop (𝓝 (H * (2 * H - 1))) := by
  have hinv : Tendsto (fun τ : ℝ≥0 ↦ ((τ : ℝ))⁻¹) atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_inv_atTop_zero.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with τ hτ
    exact inv_pos.mpr (NNReal.coe_pos.mpr hτ)
  have hlim := (tendsto_second_diff_rpow_nhdsGT_zero (2 * H)).comp hinv
  rw [show 2 * H * (2 * H - 1) / 2 = H * (2 * H - 1) by ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ≥0)] with τ hτ
  dsimp only [Function.comp_def]
  have hτ2 : (2 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := by linarith
  have hu_pos : 0 < ((τ : ℝ))⁻¹ := inv_pos.mpr hτ_pos
  have hu_le : ((τ : ℝ))⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ zero_lt_two hτ2
  rw [incrAutocorr_eq_of_isFractionalBrownianMotion hfbm hH0 τ,
    abs_of_nonneg (by positivity), abs_of_nonneg hτ_pos.le,
    abs_of_nonneg (by linarith)]
  have h1 : (τ : ℝ) + 1 = (τ : ℝ) * (1 + ((τ : ℝ))⁻¹) := by
    field_simp [hτ_pos.ne']
  have h2 : (τ : ℝ) - 1 = (τ : ℝ) * (1 - ((τ : ℝ))⁻¹) := by
    field_simp [hτ_pos.ne']
  rw [h1, h2, Real.mul_rpow hτ_pos.le (by positivity),
    Real.mul_rpow hτ_pos.le (by linarith),
    Real.rpow_sub hτ_pos, Real.rpow_two]
  have hpow_ne : (τ : ℝ) ^ (2 * H) ≠ 0 := (Real.rpow_pos_of_pos hτ_pos (2 * H)).ne'
  field_simp [hpow_ne, hτ_pos.ne']
  ring

end AutocorrelationAsymptotics

end Papers.arxiv_2111_08661
