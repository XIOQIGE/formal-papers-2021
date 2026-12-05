module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. R. Mirotin, "Hausdorff Operators on Some
   Spaces of Holomorphic Functions on the Unit Disc", arXiv:2101.05227,
   https://arxiv.org/abs/2101.05227. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskSpace.WeightedBergman
public import Papers.arxiv_2101_05227.Defs

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Complex.Conformal.Area
import TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# Identity Approximation by Disc Hausdorff Operators in Weighted $L^p$ Spaces

This module formalizes Section 3 (eqs. (12)--(18) and Theorem 4) of A. R. Mirotin,
*Hausdorff Operators on Some Spaces of Holomorphic Functions on the Unit Disc*
(`arXiv:2101.05227`), proving uniform boundedness for $\varepsilon \in (0, 1/2)$ and strong
identity approximation in $L^p(\mathbb{D}, dA_\alpha)$ ($1 \le p < \infty$, $\alpha > -1$) for
the normalized weighted area probability measure
$dA_\alpha(z) = (\alpha + 1)(1 - |z|^2)^\alpha\, dA(z)$.

## Main declarations

* `Papers.«arxiv-2101.05227».normalizedWeightedDiskAreaMeasure`: the probability measure
  $dA_\alpha = (\alpha + 1)(1 - |z|^2)^\alpha\, dA$ on $\mathbb{D}$.
* `Papers.«arxiv-2101.05227».approxCompOpWeightedBergman`,
  `Papers.«arxiv-2101.05227».approxCompOpWeightedBergman_apply_ae`, and
  `Papers.«arxiv-2101.05227».norm_approxCompOpWeightedBergman_le_of_lt_half`:
  dilated reflection-composition operators $f \mapsto (f \circ \varphi_{\varepsilon w})^\triangle$
  on $L^p(dA_\alpha)$ with uniform bound $2^{2(2+\alpha)/p}$ for $\varepsilon \in (0, 1/2)$
  (`main.tex:522-529`, eq. (18)).
* `Papers.«arxiv-2101.05227».approxHausdorffOpWeightedBergman`,
  `Papers.«arxiv-2101.05227».approxHausdorffOpWeightedBergman_apply_ae`, and
  `Papers.«arxiv-2101.05227».norm_approxHausdorffOpWeightedBergman_le_of_lt_half`:
  the approximating Hausdorff operator $\mathcal{H}_\varepsilon$ on $L^p(dA_\alpha)$ with
  uniform norm bound $2^{2(2+\alpha)/p}\|K\|_{L^1(dA_\alpha)}$ (`main.tex:508-530`, eqs. (15),
  (17)), using `Papers.«arxiv-2101.05227».bochner_integral_eval_ae_of_weighted_l1` for
  $dA_\alpha$-a.e. evaluation.
* `Papers.«arxiv-2101.05227».tendsto_approxHausdorffOpWeightedBergman`:
  **Theorem 4** (`main.tex:500-504`, eq. (14)), proving
  $\lim_{\varepsilon \to 0^+} \|\mathcal{H}_\varepsilon f - f\|_{L^p(dA_\alpha)} = 0$
  whenever $K \in L^1(dA_\alpha)$ satisfies $\int_{\mathbb{D}} K\, dA_\alpha = 1$.

## Source correspondence

* `main.tex` (`arXiv:2101.05227`):
  - Normalized measure $dA_\alpha$ (`main.tex:211`): `normalizedWeightedDiskAreaMeasure`.
  - Section 3 eqs. (12)--(13), (15), (17)--(18) and Theorem 4 (`main.tex:487-543`):
    `approxCompOpWeightedBergman`, `norm_approxCompOpWeightedBergman_le_of_lt_half`,
    `approxHausdorffOpWeightedBergman`, `approxHausdorffOpWeightedBergman_apply_ae`,
    `norm_approxHausdorffOpWeightedBergman_le_of_lt_half`,
    `tendsto_approxHausdorffOpWeightedBergman`.
-/

public section

namespace Papers.arxiv_2101_05227

open Complex MeasureTheory Metric Set Filter
open scoped ENNReal Topology

/-! ### Normalized weighted area probability measure $dA_\alpha$ -/

/-- The normalized weighted area measure
$dA_\alpha(z) = (\alpha + 1)(1 - |z|^2)^\alpha\, dA(z)$ on the unit disc $\mathbb{D}$
(`main.tex:211`). -/
noncomputable def normalizedWeightedDiskAreaMeasure (α : ℝ) : Measure ℂ :=
  ENNReal.ofReal (α + 1) • Complex.weightedDiskAreaMeasure α

/-- Definitional unfolding of `normalizedWeightedDiskAreaMeasure`. -/
theorem normalizedWeightedDiskAreaMeasure_def (α : ℝ) :
    normalizedWeightedDiskAreaMeasure α =
      ENNReal.ofReal (α + 1) • Complex.weightedDiskAreaMeasure α := by rfl

/-- At $\alpha = 0$, `normalizedWeightedDiskAreaMeasure` reduces to `Complex.diskAreaMeasure`. -/
@[simp]
theorem normalizedWeightedDiskAreaMeasure_zero :
    normalizedWeightedDiskAreaMeasure 0 = Complex.diskAreaMeasure := by
  simp [normalizedWeightedDiskAreaMeasure_def, Complex.weightedDiskAreaMeasure_zero]

/-- For $\alpha > -1$, `normalizedWeightedDiskAreaMeasure α` is a probability measure on `ℂ`. -/
theorem isProbabilityMeasure_normalizedWeightedDiskAreaMeasure (α : ℝ) [Fact (-1 < α)] :
    IsProbabilityMeasure (normalizedWeightedDiskAreaMeasure α) := by
  constructor
  have hα : 0 < α + 1 := by linarith [Fact.out (p := -1 < α)]
  rw [normalizedWeightedDiskAreaMeasure_def, smul_apply, smul_eq_mul,
    Complex.weightedDiskAreaMeasure_univ, ← ENNReal.ofReal_mul hα.le,
    mul_one_div_cancel hα.ne', ENNReal.ofReal_one]

/-- `normalizedWeightedDiskAreaMeasure α` is concentrated on the open unit disc `ball 0 1`. -/
theorem ae_mem_ball_normalizedWeightedDiskAreaMeasure (α : ℝ) :
    ∀ᵐ z ∂normalizedWeightedDiskAreaMeasure α, z ∈ ball (0 : ℂ) 1 := by
  rw [ae_iff, normalizedWeightedDiskAreaMeasure_def, smul_apply, smul_eq_mul,
    ae_iff.mp (Complex.ae_mem_ball_weightedDiskAreaMeasure α), mul_zero]

/-- Restricting `normalizedWeightedDiskAreaMeasure α` to `ball 0 1` leaves it unchanged. -/
theorem normalizedWeightedDiskAreaMeasure_restrict_ball (α : ℝ) :
    (normalizedWeightedDiskAreaMeasure α).restrict (ball (0 : ℂ) 1) =
      normalizedWeightedDiskAreaMeasure α := by
  ext s hs
  rw [Measure.restrict_apply hs]
  have hnull : normalizedWeightedDiskAreaMeasure α (s \ ball (0 : ℂ) 1) = 0 :=
    measure_mono_null (fun _ h ↦ h.2)
      (ae_iff.mp (ae_mem_ball_normalizedWeightedDiskAreaMeasure α))
  have hle1 : normalizedWeightedDiskAreaMeasure α (s ∩ ball (0 : ℂ) 1) ≤
      normalizedWeightedDiskAreaMeasure α s := measure_mono Set.inter_subset_left
  have hle2 : normalizedWeightedDiskAreaMeasure α s ≤
      normalizedWeightedDiskAreaMeasure α (s ∩ ball (0 : ℂ) 1) +
        normalizedWeightedDiskAreaMeasure α (s \ ball (0 : ℂ) 1) := by
    calc
      normalizedWeightedDiskAreaMeasure α s
        ≤ normalizedWeightedDiskAreaMeasure α ((s ∩ ball (0 : ℂ) 1) ∪ (s \ ball (0 : ℂ) 1)) :=
          measure_mono fun z hz ↦ by
            by_cases hzb : z ∈ ball (0 : ℂ) 1
            · exact Or.inl ⟨hz, hzb⟩
            · exact Or.inr ⟨hz, hzb⟩
      _ ≤ _ := measure_union_le _ _
  rw [hnull, add_zero] at hle2
  exact le_antisymm hle1 hle2

/-! ### Auxiliary Möbius Jacobian and dilated reflection estimates -/

private lemma mapsTo_neg_ball : MapsTo (Neg.neg : ℂ → ℂ) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  intro z hz
  simpa [mem_ball_zero_iff] using hz

private lemma smul_mem_ball_of_mem_Ioo {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    (ε : ℂ) * w ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff] at hw ⊢
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0]
  nlinarith [norm_nonneg w]

private lemma tendsto_norm_zero_of_rpow {E : Type*} [NormedAddCommGroup E]
    {ι : Type*} {l : Filter ι} {u : ι → E} {p : ℝ} (hp : 0 < p)
    (h : Tendsto (fun i ↦ ‖u i‖ ^ p) l (𝓝 (0 : ℝ))) :
    Tendsto (fun i ↦ ‖u i‖) l (𝓝 (0 : ℝ)) := by
  have h1 : Tendsto (fun i ↦ (‖u i‖ ^ p) ^ (1 / p)) l (𝓝 ((0 : ℝ) ^ (1 / p))) :=
    (Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / p)).continuousAt.tendsto.comp h
  rw [Real.zero_rpow (one_div_ne_zero hp.ne')] at h1
  refine h1.congr fun i ↦ ?_
  rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]

private lemma tendsto_diskInvolutiveMobius_neg_left (z : ℂ) :
    Tendsto (fun u : ℂ ↦ diskInvolutiveMobius u (-z)) (𝓝 (0 : ℂ)) (𝓝 z) := by
  have hnum : Tendsto (fun u : ℂ ↦ u - -z) (𝓝 (0 : ℂ)) (𝓝 (0 - -z)) :=
    tendsto_id.sub tendsto_const_nhds
  have hden : Tendsto (fun u : ℂ ↦ 1 - starRingEnd ℂ u * (-z)) (𝓝 (0 : ℂ))
      (𝓝 (1 - starRingEnd ℂ 0 * (-z))) :=
    tendsto_const_nhds.sub
      ((Complex.continuous_conj.continuousAt.tendsto).mul tendsto_const_nhds)
  have hquot :
      Tendsto (fun u : ℂ ↦ (u - -z) / (1 - starRingEnd ℂ u * (-z))) (𝓝 (0 : ℂ))
        (𝓝 ((0 - -z) / (1 - starRingEnd ℂ 0 * (-z)))) :=
    hnum.div hden (by simp)
  have hval : (0 - -z) / (1 - starRingEnd ℂ 0 * (-z)) = z := by simp
  rw [hval] at hquot
  simpa only [diskInvolutiveMobius_apply] using hquot

private lemma measurable_diskInvolutiveMobius_neg_left (a : ℂ) :
    Measurable (fun z : ℂ ↦ diskInvolutiveMobius a (-z)) := by
  simp_rw [diskInvolutiveMobius_apply]
  exact (measurable_const.sub measurable_neg).div
    (measurable_const.sub (measurable_const.mul measurable_neg))

private lemma measurable_diskInvolutiveMobius_neg_uncurry (ε : ℝ) :
    Measurable (fun p : ℂ × ℂ ↦ diskInvolutiveMobius ((ε : ℂ) * p.1) (-p.2)) := by
  simp_rw [diskInvolutiveMobius_apply]
  refine ((measurable_const.mul measurable_fst).sub measurable_snd.neg).div
    (measurable_const.sub
      (((continuous_conj.comp (continuous_const.mul continuous_fst)).measurable).mul
        measurable_snd.neg))

private lemma lintegral_comp_diskInvolutiveMobius_neg (α : ℝ)
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) {g : ℂ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, g (diskInvolutiveMobius a (-z)) ∂normalizedWeightedDiskAreaMeasure α =
      ∫⁻ u,
        ENNReal.ofReal
          ((1 - ‖a‖ ^ 2) ^ (2 + α) / ‖1 - starRingEnd ℂ a * u‖ ^ (2 * (2 + α))) * g u
        ∂normalizedWeightedDiskAreaMeasure α := by
  let T : ℂ → ℂ := fun z ↦ diskInvolutiveMobius a (-z)
  let S : ℂ → ℂ := fun u ↦ (u - a) / (1 - starRingEnd ℂ a * u)
  let wt : ℂ → ℝ := fun u ↦
    (1 - ‖a‖ ^ 2) ^ (2 + α) / ‖1 - starRingEnd ℂ a * u‖ ^ (2 * (2 + α))
  have ha_norm : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hna_norm : ‖-a‖ < 1 := by simpa using ha_norm
  have hT_eq : ∀ z : ℂ, T z = (z - (-a)) / (1 - starRingEnd ℂ (-a) * z) := by
    intro z
    simp [T, diskInvolutiveMobius_apply, sub_eq_add_neg, add_comm]
  have hS_maps : MapsTo S (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha_norm
  have hT_maps : MapsTo T (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    fun z hz ↦ mapsTo_diskInvolutiveMobius ha (mapsTo_neg_ball hz)
  have hST_inv : ∀ z ∈ ball (0 : ℂ) 1, S (T z) = z := by
    intro z hz
    have hinv := TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hna_norm hz
    have hS' : ∀ u, (u - (-(-a))) / (1 - starRingEnd ℂ (-(-a)) * u) = S u := by
      intro u
      simp [S]
    rw [hT_eq z]
    simpa [hS'] using hinv
  have hTS_inv : ∀ u ∈ ball (0 : ℂ) 1, T (S u) = u := by
    intro u hu
    have hinv := TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one ha_norm hu
    rw [hT_eq (S u)]
    exact hinv
  have hS_img : S '' ball (0 : ℂ) 1 = ball (0 : ℂ) 1 := by
    ext z
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact hS_maps hu
    · intro hz
      exact ⟨T z, hT_maps hz, hST_inv z hz⟩
  have hS_inj : InjOn S (ball (0 : ℂ) 1) := by
    intro u₁ hu₁ u₂ hu₂ h12
    have h := congrArg T h12
    rwa [hTS_inv u₁ hu₁, hTS_inv u₂ hu₂] at h
  have hS_diff : ∀ u ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ S u := fun u hu ↦
    (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ha_norm u hu).differentiableAt
      (isOpen_ball.mem_nhds hu)
  have hmeas_w : Measurable (fun z : ℂ ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ α)) :=
    ((measurable_const.sub (continuous_norm.measurable.pow_const 2)).pow_const α).ennreal_ofReal
  have hmeas_T : Measurable T := measurable_diskInvolutiveMobius_neg_left a
  have hmeas_wt : Measurable (fun u : ℂ ↦ ENNReal.ofReal (wt u)) :=
    (measurable_const.div
      ((continuous_const.sub (continuous_const.mul continuous_id)).norm.measurable.pow_const
        (2 * (2 + α)))).ennreal_ofReal
  have hLHS :
      ∫⁻ z, g (T z) ∂normalizedWeightedDiskAreaMeasure α =
        ENNReal.ofReal (α + 1) * ENNReal.ofReal Real.pi⁻¹ *
          ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ α) * g (T z) := by
    rw [normalizedWeightedDiskAreaMeasure_def, lintegral_smul_measure,
      Complex.weightedDiskAreaMeasure_def]
    rw [@lintegral_withDensity_eq_lintegral_mul _ _ Complex.diskAreaMeasure _ hmeas_w
      (fun z ↦ g (T z)) (hg.comp hmeas_T)]
    simp only [Pi.mul_apply]
    rw [Complex.diskAreaMeasure_def, lintegral_smul_measure, smul_eq_mul, smul_eq_mul, mul_assoc]
  have hRHS :
      ∫⁻ u, ENNReal.ofReal (wt u) * g u ∂normalizedWeightedDiskAreaMeasure α =
        ENNReal.ofReal (α + 1) * ENNReal.ofReal Real.pi⁻¹ *
          ∫⁻ u in ball (0 : ℂ) 1,
            ENNReal.ofReal ((1 - ‖u‖ ^ 2) ^ α) * (ENNReal.ofReal (wt u) * g u) := by
    rw [normalizedWeightedDiskAreaMeasure_def, lintegral_smul_measure,
      Complex.weightedDiskAreaMeasure_def]
    rw [@lintegral_withDensity_eq_lintegral_mul _ _ Complex.diskAreaMeasure _ hmeas_w
      (fun u ↦ ENNReal.ofReal (wt u) * g u) (hmeas_wt.mul hg)]
    simp only [Pi.mul_apply]
    rw [Complex.diskAreaMeasure_def, lintegral_smul_measure, smul_eq_mul, smul_eq_mul, mul_assoc]
  rw [hLHS, hRHS]
  congr 1
  have hch :
      ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ α) * g (T z) =
        ∫⁻ u in ball (0 : ℂ) 1,
          ‖deriv S u‖ₑ ^ 2 * (ENNReal.ofReal ((1 - ‖S u‖ ^ 2) ^ α) * g (T (S u))) := by
    conv_lhs => rw [← hS_img]
    exact TauCeti.lintegral_image_eq_lintegral_enorm_deriv_sq_mul hS_diff measurableSet_ball hS_inj
      (fun z ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ α) * g (T z))
  rw [hch]
  refine setLIntegral_congr_fun measurableSet_ball fun u hu ↦ ?_
  have hu_norm : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
  have hden : 1 - starRingEnd ℂ a * u ≠ 0 :=
    one_sub_star_mul_ne_zero ha (ball_subset_closedBall hu)
  have hden_pos : 0 < ‖1 - starRingEnd ℂ a * u‖ := norm_pos_iff.mpr hden
  have ha_sq : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hu_sq : 0 < 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  have hderiv : deriv S u = (((1 - ‖a‖ ^ 2 : ℝ) : ℂ)) / (1 - starRingEnd ℂ a * u) ^ 2 := by
    rw [(TauCeti.hasDerivAt_unitDiscMoebiusFormula a u hden).deriv]
    congr 1
    rw [mul_comm (starRingEnd ℂ a) a, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  have hnorm_deriv : ‖deriv S u‖ = (1 - ‖a‖ ^ 2) / ‖1 - starRingEnd ℂ a * u‖ ^ 2 := by
    rw [hderiv, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha_sq]
  have hSu_neg : S u = -diskInvolutiveMobius a u := by
    simp only [S, diskInvolutiveMobius_apply]
    rw [← neg_div, neg_sub]
  have h1Su :
      1 - ‖S u‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖u‖ ^ 2) / ‖1 - starRingEnd ℂ a * u‖ ^ 2 := by
    rw [hSu_neg, norm_neg]
    exact one_sub_norm_sq_diskInvolutiveMobius hden
  have h1Su_pos : 0 < 1 - ‖S u‖ ^ 2 := by
    rw [h1Su]
    exact div_pos (mul_pos ha_sq hu_sq) (sq_pos_of_ne_zero hden_pos.ne')
  have hen : ‖deriv S u‖ₑ ^ 2 = ENNReal.ofReal (‖deriv S u‖ ^ 2) := by
    rw [← ofReal_norm (deriv S u), ← ENNReal.ofReal_pow (norm_nonneg _)]
  have hreal_eq :
      ‖deriv S u‖ ^ 2 * (1 - ‖S u‖ ^ 2) ^ α = (1 - ‖u‖ ^ 2) ^ α * wt u := by
    have hden2_pos : 0 < ‖1 - starRingEnd ℂ a * u‖ ^ 2 := sq_pos_of_pos hden_pos
    rw [hnorm_deriv, h1Su, div_pow, Real.div_rpow (mul_nonneg ha_sq.le hu_sq.le) hden2_pos.le,
      Real.mul_rpow ha_sq.le hu_sq.le]
    have hnum_pow : (1 - ‖a‖ ^ 2) ^ 2 * (1 - ‖a‖ ^ 2) ^ α = (1 - ‖a‖ ^ 2) ^ (2 + α) := by
      rw [← Real.rpow_natCast (1 - ‖a‖ ^ 2) 2, ← Real.rpow_add ha_sq]
      norm_num
    have hden_pow :
        (‖1 - starRingEnd ℂ a * u‖ ^ 2) ^ 2 * (‖1 - starRingEnd ℂ a * u‖ ^ 2) ^ α =
          ‖1 - starRingEnd ℂ a * u‖ ^ (2 * (2 + α)) := by
      rw [← Real.rpow_natCast (‖1 - starRingEnd ℂ a * u‖ ^ 2) 2,
        ← Real.rpow_add hden2_pos, ← Real.rpow_natCast ‖1 - starRingEnd ℂ a * u‖ 2,
        ← Real.rpow_mul hden_pos.le]
      norm_num
    dsimp only [wt]
    calc
      (1 - ‖a‖ ^ 2) ^ 2 / (‖1 - starRingEnd ℂ a * u‖ ^ 2) ^ 2 *
          ((1 - ‖a‖ ^ 2) ^ α * (1 - ‖u‖ ^ 2) ^ α / (‖1 - starRingEnd ℂ a * u‖ ^ 2) ^ α)
        = (1 - ‖u‖ ^ 2) ^ α * (((1 - ‖a‖ ^ 2) ^ 2 * (1 - ‖a‖ ^ 2) ^ α) /
            ((‖1 - starRingEnd ℂ a * u‖ ^ 2) ^ 2 * (‖1 - starRingEnd ℂ a * u‖ ^ 2) ^ α)) := by
          ring
      _ = (1 - ‖u‖ ^ 2) ^ α *
            ((1 - ‖a‖ ^ 2) ^ (2 + α) / ‖1 - starRingEnd ℂ a * u‖ ^ (2 * (2 + α))) := by
          rw [hnum_pow, hden_pow]
  rw [hTS_inv u hu, ← mul_assoc, hen, ← ENNReal.ofReal_mul (sq_nonneg _), hreal_eq,
    ENNReal.ofReal_mul (Real.rpow_nonneg hu_sq.le _), mul_assoc]

private lemma quasiMeasurePreserving_diskInvolutiveMobius_neg (α : ℝ)
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    QuasiMeasurePreserving (fun z : ℂ ↦ diskInvolutiveMobius a (-z))
      (normalizedWeightedDiskAreaMeasure α) (normalizedWeightedDiskAreaMeasure α) := by
  let m := normalizedWeightedDiskAreaMeasure α
  let T : ℂ → ℂ := fun z ↦ diskInvolutiveMobius a (-z)
  have hT_meas : Measurable T := measurable_diskInvolutiveMobius_neg_left a
  refine ⟨hT_meas.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_⟩
  rw [Measure.map_apply hT_meas hs, ← lintegral_indicator_one (hT_meas hs)]
  have hcomp :
      (fun z ↦ (T ⁻¹' s).indicator (1 : ℂ → ℝ≥0∞) z) =
        fun z ↦ s.indicator (1 : ℂ → ℝ≥0∞) (T z) := by
    ext z
    by_cases hz : T z ∈ s <;> simp [hz]
  simp_rw [hcomp]
  rw [lintegral_comp_diskInvolutiveMobius_neg α ha (measurable_one.indicator hs)]
  have hae_zero :
      (fun u ↦ ENNReal.ofReal
        ((1 - ‖a‖ ^ 2) ^ (2 + α) / ‖1 - starRingEnd ℂ a * u‖ ^ (2 * (2 + α))) *
          s.indicator (1 : ℂ → ℝ≥0∞) u) =ᵐ[m] 0 := by
    have hns : ∀ᵐ u ∂m, u ∉ s := compl_mem_ae_iff.mpr hs0
    filter_upwards [hns] with u hu
    simp [hu]
  rw [lintegral_congr_ae hae_zero]
  simp

private lemma quasiMeasurePreserving_diskInvolutiveMobius_neg_uncurry (α : ℝ) [Fact (-1 < α)]
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    QuasiMeasurePreserving (fun p : ℂ × ℂ ↦ diskInvolutiveMobius ((ε : ℂ) * p.1) (-p.2))
      ((normalizedWeightedDiskAreaMeasure α).prod (normalizedWeightedDiskAreaMeasure α))
      (normalizedWeightedDiskAreaMeasure α) := by
  let m := normalizedWeightedDiskAreaMeasure α
  have : IsProbabilityMeasure m := isProbabilityMeasure_normalizedWeightedDiskAreaMeasure α
  let Φ : ℂ × ℂ → ℂ := fun p ↦ diskInvolutiveMobius ((ε : ℂ) * p.1) (-p.2)
  have hΦ_meas : Measurable Φ := measurable_diskInvolutiveMobius_neg_uncurry ε
  refine ⟨hΦ_meas.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_⟩
  rw [Measure.map_apply hΦ_meas hs, Measure.prod_apply (hΦ_meas hs)]
  have hae_slice : ∀ᵐ w ∂m, m (Prod.mk w ⁻¹' (Φ ⁻¹' s)) = 0 := by
    filter_upwards [ae_mem_ball_normalizedWeightedDiskAreaMeasure α] with w hw
    have hεw : (ε : ℂ) * w ∈ ball (0 : ℂ) 1 := smul_mem_ball_of_mem_Ioo hε0 hε1 hw
    have hqmp := quasiMeasurePreserving_diskInvolutiveMobius_neg α hεw
    have heq_set :
        Prod.mk w ⁻¹' (Φ ⁻¹' s) =
          (fun z : ℂ ↦ diskInvolutiveMobius ((ε : ℂ) * w) (-z)) ⁻¹' s := rfl
    rw [heq_set, ← Measure.map_apply (measurable_diskInvolutiveMobius_neg_left ((ε : ℂ) * w)) hs]
    exact hqmp.absolutelyContinuous hs0
  rw [lintegral_congr_ae hae_slice]
  simp

private lemma weight_le_of_mem_ball {α : ℝ} [Fact (-1 < α)] {a u : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) (hu : u ∈ ball (0 : ℂ) 1) :
    (1 - ‖a‖ ^ 2) ^ (2 + α) / ‖1 - starRingEnd ℂ a * u‖ ^ (2 * (2 + α)) ≤
      (1 - ‖a‖) ^ (-(2 * (2 + α))) := by
  have hα2 : 0 < 2 + α := by linarith [Fact.out (p := -1 < α)]
  have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hu_lt : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
  have h1a_pos : 0 < 1 - ‖a‖ := sub_pos.mpr ha_lt
  have h1a2_nn : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have h1a2_le : 1 - ‖a‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg a]
  have hnum_le : (1 - ‖a‖ ^ 2) ^ (2 + α) ≤ 1 :=
    Real.rpow_le_one h1a2_nn h1a2_le hα2.le
  have hden_ge : 1 - ‖a‖ ≤ ‖1 - starRingEnd ℂ a * u‖ := by
    have h := norm_one_sub_star_mul_ge a u
    have hmul : ‖a‖ * ‖u‖ ≤ ‖a‖ * 1 := mul_le_mul_of_nonneg_left hu_lt.le (norm_nonneg a)
    linarith
  have hden_pow : (1 - ‖a‖) ^ (2 * (2 + α)) ≤ ‖1 - starRingEnd ℂ a * u‖ ^ (2 * (2 + α)) :=
    Real.rpow_le_rpow h1a_pos.le hden_ge (by positivity)
  have hden_pow_pos : 0 < (1 - ‖a‖) ^ (2 * (2 + α)) := Real.rpow_pos_of_pos h1a_pos _
  calc
    (1 - ‖a‖ ^ 2) ^ (2 + α) / ‖1 - starRingEnd ℂ a * u‖ ^ (2 * (2 + α))
      ≤ 1 / (1 - ‖a‖) ^ (2 * (2 + α)) :=
        div_le_div₀ zero_le_one hnum_le hden_pow_pos hden_pow
    _ = (1 - ‖a‖) ^ (-(2 * (2 + α))) := by rw [one_div, ← Real.rpow_neg h1a_pos.le]

private lemma eLpNorm_comp_diskInvolutiveMobius_neg_le {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (f : Lp ℂ (ENNReal.ofReal p) (normalizedWeightedDiskAreaMeasure α)) :
    eLpNorm (fun z : ℂ ↦ f (diskInvolutiveMobius a (-z))) (ENNReal.ofReal p)
      (normalizedWeightedDiskAreaMeasure α) ≤
      ENNReal.ofReal ((1 - ‖a‖) ^ (-(2 * (2 + α) / p))) *
        eLpNorm (f : ℂ → ℂ) (ENNReal.ofReal p) (normalizedWeightedDiskAreaMeasure α) := by
  let m := normalizedWeightedDiskAreaMeasure α
  let T : ℂ → ℂ := fun z ↦ diskInvolutiveMobius a (-z)
  have hp : 1 ≤ p := Fact.out
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hα2 : 0 < 2 + α := by linarith [Fact.out (p := -1 < α)]
  have ha_norm : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have h1a_pos : 0 < 1 - ‖a‖ := sub_pos.mpr ha_norm
  have hTqmp : QuasiMeasurePreserving T m m :=
    quasiMeasurePreserving_diskInvolutiveMobius_neg α ha
  have hf_meas : AEStronglyMeasurable (f : ℂ → ℂ) m := Lp.aestronglyMeasurable f
  have hcomp_meas : AEStronglyMeasurable (fun z ↦ f (T z)) m :=
    hf_meas.comp_quasiMeasurePreserving hTqmp
  let f₀ : ℂ → ℂ := hf_meas.mk f
  have hf₀_sm : StronglyMeasurable f₀ := hf_meas.stronglyMeasurable_mk
  have hf_eq : (f : ℂ → ℂ) =ᵐ[m] f₀ := hf_meas.ae_eq_mk
  have hcomp_eq : (fun z ↦ f (T z)) =ᵐ[m] (fun z ↦ f₀ (T z)) :=
    hTqmp.tendsto_ae.eventually hf_eq
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hp_ne_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  have hg_meas : Measurable (fun u : ℂ ↦ ‖f₀ u‖ₑ ^ p) :=
    (continuous_eNorm.measurable.comp hf₀_sm.measurable).pow_const p
  let C : ℝ := (1 - ‖a‖) ^ (-(2 * (2 + α)))
  have hC_pos : 0 < C := Real.rpow_pos_of_pos h1a_pos _
  have hint_bound :
      ∫⁻ z, ‖f (T z)‖ₑ ^ p ∂m ≤ ENNReal.ofReal C * ∫⁻ u, ‖f u‖ₑ ^ p ∂m := by
    calc
      ∫⁻ z, ‖f (T z)‖ₑ ^ p ∂m
        = ∫⁻ z, ‖f₀ (T z)‖ₑ ^ p ∂m :=
          lintegral_congr_ae (hcomp_eq.mono fun z hz ↦ by dsimp only at hz ⊢; rw [hz])
      _ = ∫⁻ u, ENNReal.ofReal
            ((1 - ‖a‖ ^ 2) ^ (2 + α) / ‖1 - starRingEnd ℂ a * u‖ ^ (2 * (2 + α))) *
            (‖f₀ u‖ₑ ^ p) ∂m := lintegral_comp_diskInvolutiveMobius_neg α ha hg_meas
      _ ≤ ∫⁻ u, ENNReal.ofReal C * (‖f₀ u‖ₑ ^ p) ∂m := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_mem_ball_normalizedWeightedDiskAreaMeasure α] with u hu
          exact mul_le_mul_of_nonneg_right
            (ENNReal.ofReal_le_ofReal (weight_le_of_mem_ball ha hu)) zero_le
      _ = ENNReal.ofReal C * ∫⁻ u, ‖f₀ u‖ₑ ^ p ∂m := lintegral_const_mul _ hg_meas
      _ = ENNReal.ofReal C * ∫⁻ u, ‖f u‖ₑ ^ p ∂m := by
          congr 1
          exact lintegral_congr_ae (hf_eq.symm.mono fun u hu ↦ by dsimp only at hu ⊢; rw [hu])
  have heLp_f : eLpNorm (f : ℂ → ℂ) (ENNReal.ofReal p) m = (∫⁻ u, ‖f u‖ₑ ^ p ∂m) ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_ne_top hf_meas, hp_toReal]
  have heLp_comp :
      eLpNorm (fun z ↦ f (T z)) (ENNReal.ofReal p) m =
        (∫⁻ z, ‖f (T z)‖ₑ ^ p ∂m) ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_ne_top hcomp_meas, hp_toReal]
  have hC_rpow :
      (ENNReal.ofReal C) ^ (1 / p) = ENNReal.ofReal ((1 - ‖a‖) ^ (-(2 * (2 + α) / p))) := by
    rw [ENNReal.ofReal_rpow_of_pos hC_pos]
    congr 1
    dsimp only [C]
    rw [← Real.rpow_mul h1a_pos.le]
    congr 1
    ring
  rw [heLp_comp, heLp_f, ← hC_rpow, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  exact ENNReal.rpow_le_rpow hint_bound (by positivity)

private lemma memLp_comp_diskInvolutiveMobius_neg {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (f : Lp ℂ (ENNReal.ofReal p) (normalizedWeightedDiskAreaMeasure α)) :
    MemLp (fun z : ℂ ↦ f (diskInvolutiveMobius a (-z))) (ENNReal.ofReal p)
      (normalizedWeightedDiskAreaMeasure α) := by
  rw [MemLp]
  exact lt_of_le_of_lt (eLpNorm_comp_diskInvolutiveMobius_neg_le ha f)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top f))

/-! ### Dilated reflection-composition operators on $L^p(dA_\alpha)$ -/

/-- The dilated reflection-composition operator
$f \mapsto (f \circ \varphi_{\varepsilon w})^\triangle$ (`z ↦ f (φ_{εw}(-z))`) on
`Lp ℂ (ENNReal.ofReal p) (normalizedWeightedDiskAreaMeasure α)` for $0 < \varepsilon < 1$ and
$w \in \mathbb{D}$ (`main.tex:487-491, 522-529`). -/
noncomputable def approxCompOpWeightedBergman (p α : ℝ) [Fact (1 ≤ p)] [Fact (-1 < α)]
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    Lp ℂ (ENNReal.ofReal p) (normalizedWeightedDiskAreaMeasure α) →L[ℂ]
      Lp ℂ (ENNReal.ofReal p) (normalizedWeightedDiskAreaMeasure α) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        MemLp.toLp (fun z ↦ f (diskInvolutiveMobius ((ε : ℂ) * w) (-z)))
          (memLp_comp_diskInvolutiveMobius_neg (smul_mem_ball_of_mem_Ioo hε0 hε1 hw) f)
      map_add' := fun f g ↦ by
        have ha : (ε : ℂ) * w ∈ ball (0 : ℂ) 1 := smul_mem_ball_of_mem_Ioo hε0 hε1 hw
        have hqmp := quasiMeasurePreserving_diskInvolutiveMobius_neg α ha
        have hf := (memLp_comp_diskInvolutiveMobius_neg ha f).coeFn_toLp
        have hg := (memLp_comp_diskInvolutiveMobius_neg ha g).coeFn_toLp
        have hfg := (memLp_comp_diskInvolutiveMobius_neg ha (f + g)).coeFn_toLp
        have hadd_comp := hqmp.tendsto_ae.eventually (Lp.coeFn_add f g)
        have h3 := Lp.coeFn_add
          (MemLp.toLp (fun z ↦ f (diskInvolutiveMobius ((ε : ℂ) * w) (-z)))
            (memLp_comp_diskInvolutiveMobius_neg ha f))
          (MemLp.toLp (fun z ↦ g (diskInvolutiveMobius ((ε : ℂ) * w) (-z)))
            (memLp_comp_diskInvolutiveMobius_neg ha g))
        refine Lp.ext ?_
        filter_upwards [hfg, hadd_comp, h3, hf, hg] with z h1 h2 h3z h4 h5
        rw [h1, h2, Pi.add_apply, h3z, Pi.add_apply, h4, h5]
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply]
        have ha : (ε : ℂ) * w ∈ ball (0 : ℂ) 1 := smul_mem_ball_of_mem_Ioo hε0 hε1 hw
        have hqmp := quasiMeasurePreserving_diskInvolutiveMobius_neg α ha
        have hf := (memLp_comp_diskInvolutiveMobius_neg ha f).coeFn_toLp
        have hcf := (memLp_comp_diskInvolutiveMobius_neg ha (c • f)).coeFn_toLp
        have hsmul_comp := hqmp.tendsto_ae.eventually (Lp.coeFn_smul c f)
        have h3 := Lp.coeFn_smul c
          (MemLp.toLp (fun z ↦ f (diskInvolutiveMobius ((ε : ℂ) * w) (-z)))
            (memLp_comp_diskInvolutiveMobius_neg ha f))
        refine Lp.ext ?_
        filter_upwards [hcf, hsmul_comp, h3, hf] with z h1 h2 h3z h4
        rw [h1, h2, Pi.smul_apply, h3z, Pi.smul_apply, h4] }
    ((1 - ‖(ε : ℂ) * w‖) ^ (-(2 * (2 + α) / p)))
    fun f ↦ by
      have ha : (ε : ℂ) * w ∈ ball (0 : ℂ) 1 := smul_mem_ball_of_mem_Ioo hε0 hε1 hw
      have h1a_pos : 0 < 1 - ‖(ε : ℂ) * w‖ := sub_pos.mpr (mem_ball_zero_iff.mp ha)
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_toLp, Lp.norm_def]
      have hle := eLpNorm_comp_diskInvolutiveMobius_neg_le ha f
      have hnorm := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_lt_top f).ne) hle
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg h1a_pos.le _)] at hnorm

/-- $dA_\alpha$-almost-everywhere pointwise action of `approxCompOpWeightedBergman`. -/
theorem approxCompOpWeightedBergman_apply_ae (p α : ℝ) [Fact (1 ≤ p)] [Fact (-1 < α)]
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (f : Lp ℂ (ENNReal.ofReal p) (normalizedWeightedDiskAreaMeasure α)) :
    ∀ᵐ z ∂normalizedWeightedDiskAreaMeasure α,
      approxCompOpWeightedBergman p α hε0 hε1 hw f z =
        f (diskInvolutiveMobius ((ε : ℂ) * w) (-z)) :=
  (memLp_comp_diskInvolutiveMobius_neg (smul_mem_ball_of_mem_Ioo hε0 hε1 hw) f).coeFn_toLp

/-- Operator-norm bound for `approxCompOpWeightedBergman` for any $\varepsilon \in (0, 1)$
and $w \in \mathbb{D}$ (`main.tex:525-528`). -/
theorem norm_approxCompOpWeightedBergman_le (p α : ℝ) [Fact (1 ≤ p)] [Fact (-1 < α)]
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ‖approxCompOpWeightedBergman p α hε0 hε1 hw‖ ≤
      (1 - ‖(ε : ℂ) * w‖) ^ (-(2 * (2 + α) / p)) := by
  have hlt := mem_ball_zero_iff.mp (smul_mem_ball_of_mem_Ioo hε0 hε1 hw)
  exact LinearMap.mkContinuous_norm_le _ (Real.rpow_nonneg (sub_pos.mpr hlt).le _) _

/-- Uniform operator-norm bound
$\|C_{\varphi_{\varepsilon w}}^\triangle\| \le (1 - \varepsilon)^{-2(2+\alpha)/p}$
for $\varepsilon \in (0, 1)$ (`main.tex:528`). -/
theorem norm_approxCompOpWeightedBergman_le_of_eps (p α : ℝ) [Fact (1 ≤ p)] [Fact (-1 < α)]
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ‖approxCompOpWeightedBergman p α hε0 hε1 hw‖ ≤ (1 - ε) ^ (-(2 * (2 + α) / p)) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one Fact.out
  have hα2 : 0 < 2 + α := by linarith [Fact.out (p := -1 < α)]
  have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε1
  have hnorm_le : ‖(ε : ℂ) * w‖ ≤ ε := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0]
    nlinarith [norm_nonneg w]
  calc
    ‖approxCompOpWeightedBergman p α hε0 hε1 hw‖
      ≤ (1 - ‖(ε : ℂ) * w‖) ^ (-(2 * (2 + α) / p)) :=
        norm_approxCompOpWeightedBergman_le p α hε0 hε1 hw
    _ ≤ (1 - ε) ^ (-(2 * (2 + α) / p)) := by
        rw [Real.rpow_neg (by linarith), Real.rpow_neg h1ε_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos h1ε_pos _)
          (Real.rpow_le_rpow h1ε_pos.le (by linarith) (by positivity))

/-- Uniform operator-norm bound
$\|f \mapsto (f \circ \varphi_{\varepsilon w})^\triangle\|_{L^p \to L^p} \le 2^{2(2+\alpha)/p}$
for $\varepsilon \in (0, 1/2)$ (`main.tex:522-529`, eq. (18)). -/
theorem norm_approxCompOpWeightedBergman_le_of_lt_half (p α : ℝ) [Fact (1 ≤ p)] [Fact (-1 < α)]
    {ε : ℝ} (hε0 : 0 < ε) (hεhalf : ε < 1 / 2) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ‖approxCompOpWeightedBergman p α hε0 (by linarith) hw‖ ≤
      (2 : ℝ) ^ (2 * (2 + α) / p) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one Fact.out
  have hα2 : 0 < 2 + α := by linarith [Fact.out (p := -1 < α)]
  have hε1 : ε < 1 := by linarith
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε1
  calc
    ‖approxCompOpWeightedBergman p α hε0 hε1 hw‖
      ≤ (1 - ε) ^ (-(2 * (2 + α) / p)) :=
        norm_approxCompOpWeightedBergman_le_of_eps p α hε0 hε1 hw
    _ = (1 - ε)⁻¹ ^ (2 * (2 + α) / p) := by
        rw [Real.rpow_neg h1ε_pos.le, ← Real.inv_rpow h1ε_pos.le]
    _ ≤ (2 : ℝ) ^ (2 * (2 + α) / p) := by
        refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
        rw [inv_le_comm₀ h1ε_pos zero_lt_two]
        linarith

private noncomputable def approxCompOpWeightedBergmanExt (p α : ℝ)
    [Fact (1 ≤ p)] [Fact (-1 < α)] {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (f : Lp ℂ (ENNReal.ofReal p) (normalizedWeightedDiskAreaMeasure α)) (w : ℂ) :
    Lp ℂ (ENNReal.ofReal p) (normalizedWeightedDiskAreaMeasure α) := by
  classical
  exact if hw : w ∈ ball (0 : ℂ) 1 then approxCompOpWeightedBergman p α hε0 hε1 hw f else 0

private lemma approxCompOpWeightedBergmanExt_of_mem (p α : ℝ)
    [Fact (1 ≤ p)] [Fact (-1 < α)] {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (f : Lp ℂ (ENNReal.ofReal p) (normalizedWeightedDiskAreaMeasure α))
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    approxCompOpWeightedBergmanExt p α hε0 hε1 f w =
      approxCompOpWeightedBergman p α hε0 hε1 hw f := by
  unfold approxCompOpWeightedBergmanExt
  split_ifs
  rfl

private lemma approxCompOpWeightedBergmanExt_of_notMem (p α : ℝ)
    [Fact (1 ≤ p)] [Fact (-1 < α)] {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (f : Lp ℂ (ENNReal.ofReal p) (normalizedWeightedDiskAreaMeasure α))
    {w : ℂ} (hw : w ∉ ball (0 : ℂ) 1) :
    approxCompOpWeightedBergmanExt p α hε0 hε1 f w = 0 := by
  unfold approxCompOpWeightedBergmanExt
  split_ifs
  rfl

private lemma norm_lp_rpow_eq_integral {p α : ℝ} [Fact (1 ≤ p)]
    (u : Lp ℂ (ENNReal.ofReal p) (normalizedWeightedDiskAreaMeasure α)) {v : ℂ → ℂ}
    (huv : (u : ℂ → ℂ) =ᵐ[normalizedWeightedDiskAreaMeasure α] v)
    (hv_int : Integrable (fun z ↦ ‖v z‖ ^ p) (normalizedWeightedDiskAreaMeasure α)) :
    ‖u‖ ^ p = ∫ z, ‖v z‖ ^ p ∂normalizedWeightedDiskAreaMeasure α := by
  let m := normalizedWeightedDiskAreaMeasure α
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one Fact.out
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hp_ne_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  have hu_eq :
      ‖u‖ ^ p = (∫⁻ z, ‖u z‖ₑ ^ p ∂m).toReal := by
    rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_ne_top
      (Lp.aestronglyMeasurable u), hp_toReal,
      ENNReal.toReal_rpow, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  have hlint : ∫⁻ z, ‖u z‖ₑ ^ p ∂m = ENNReal.ofReal (∫ z, ‖v z‖ ^ p ∂m) := by
    have hcongr : ∫⁻ z, ‖u z‖ₑ ^ p ∂m = ∫⁻ z, ENNReal.ofReal (‖v z‖ ^ p) ∂m := by
      refine lintegral_congr_ae (huv.mono fun z hz ↦ ?_)
      dsimp only at hz ⊢
      rw [hz, ← ofReal_norm (v z), ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
    rw [hcongr, ofReal_integral_eq_lintegral_ofReal hv_int
      (Eventually.of_forall fun z ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  rw [hu_eq, hlint,
    ENNReal.toReal_ofReal (integral_nonneg fun z ↦ Real.rpow_nonneg (norm_nonneg _) _)]

private lemma integrable_rpow_diff_of_bdd (p α : ℝ) [Fact (1 ≤ p)] [Fact (-1 < α)]
    (g : BoundedContinuousFunction ℂ ℂ) (a b : ℂ) :
    Integrable (fun z ↦ ‖g (diskInvolutiveMobius a (-z)) - g (diskInvolutiveMobius b (-z))‖ ^ p)
      (normalizedWeightedDiskAreaMeasure α) := by
  let m := normalizedWeightedDiskAreaMeasure α
  have : IsProbabilityMeasure m := isProbabilityMeasure_normalizedWeightedDiskAreaMeasure α
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one Fact.out
  have hmeas :
      Measurable (fun z ↦
        ‖g (diskInvolutiveMobius a (-z)) - g (diskInvolutiveMobius b (-z))‖ ^ p) :=
    (((g.continuous.measurable.comp (measurable_diskInvolutiveMobius_neg_left a)).sub
      (g.continuous.measurable.comp (measurable_diskInvolutiveMobius_neg_left b))).norm).pow_const p
  refine (integrable_const ((2 * ‖g‖) ^ p)).mono' hmeas.aestronglyMeasurable
    (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp0.le
  calc
    ‖g (diskInvolutiveMobius a (-z)) - g (diskInvolutiveMobius b (-z))‖
      ≤ ‖g (diskInvolutiveMobius a (-z))‖ + ‖g (diskInvolutiveMobius b (-z))‖ := norm_sub_le _ _
    _ ≤ ‖g‖ + ‖g‖ := add_le_add (g.norm_coe_le_norm _) (g.norm_coe_le_norm _)
    _ = 2 * ‖g‖ := by ring

private lemma continuousOn_approxCompOpWeightedBergman_of_bcf (p α : ℝ)
    [Fact (1 ≤ p)] [Fact (-1 < α)]
    [IsProbabilityMeasure (normalizedWeightedDiskAreaMeasure α)]
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (g : BoundedContinuousFunction ℂ ℂ) :
    ContinuousOn
      (approxCompOpWeightedBergmanExt p α hε0 hε1
        (BoundedContinuousFunction.toLp (ENNReal.ofReal p)
          (normalizedWeightedDiskAreaMeasure α) ℂ g))
      (ball (0 : ℂ) 1) := by
  let m := normalizedWeightedDiskAreaMeasure α
  let gLp := BoundedContinuousFunction.toLp (ENNReal.ofReal p) m ℂ g
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one Fact.out
  intro w₀ hw₀
  rw [ContinuousWithinAt, nhdsWithin_eq_nhds.mpr (isOpen_ball.mem_nhds hw₀), Metric.tendsto_nhds]
  intro η hη
  have hpow_lim :
      Tendsto (fun w : ℂ ↦
        ‖approxCompOpWeightedBergmanExt p α hε0 hε1 gLp w -
          approxCompOpWeightedBergmanExt p α hε0 hε1 gLp w₀‖ ^ p)
        (𝓝 w₀) (𝓝 (∫ _z : ℂ, (0 : ℝ) ∂m)) := by
    have hcongr :
        (fun w : ℂ ↦
          ‖approxCompOpWeightedBergmanExt p α hε0 hε1 gLp w -
            approxCompOpWeightedBergmanExt p α hε0 hε1 gLp w₀‖ ^ p) =ᶠ[𝓝 w₀]
        fun w : ℂ ↦ ∫ z : ℂ,
          ‖g (diskInvolutiveMobius ((ε : ℂ) * w) (-z)) -
            g (diskInvolutiveMobius ((ε : ℂ) * w₀) (-z))‖ ^ p ∂m := by
      filter_upwards [isOpen_ball.mem_nhds hw₀] with w hw
      rw [approxCompOpWeightedBergmanExt_of_mem p α hε0 hε1 gLp hw,
        approxCompOpWeightedBergmanExt_of_mem p α hε0 hε1 gLp hw₀]
      have hqmp := quasiMeasurePreserving_diskInvolutiveMobius_neg α
        (smul_mem_ball_of_mem_Ioo hε0 hε1 hw)
      have hqmp0 := quasiMeasurePreserving_diskInvolutiveMobius_neg α
        (smul_mem_ball_of_mem_Ioo hε0 hε1 hw₀)
      have huv :
          ((approxCompOpWeightedBergman p α hε0 hε1 hw gLp -
            approxCompOpWeightedBergman p α hε0 hε1 hw₀ gLp :
              Lp ℂ (ENNReal.ofReal p) m) : ℂ → ℂ) =ᵐ[m]
            fun z ↦ g (diskInvolutiveMobius ((ε : ℂ) * w) (-z)) -
              g (diskInvolutiveMobius ((ε : ℂ) * w₀) (-z)) := by
        filter_upwards [Lp.coeFn_sub
            (approxCompOpWeightedBergman p α hε0 hε1 hw gLp)
            (approxCompOpWeightedBergman p α hε0 hε1 hw₀ gLp),
          approxCompOpWeightedBergman_apply_ae p α hε0 hε1 hw gLp,
          approxCompOpWeightedBergman_apply_ae p α hε0 hε1 hw₀ gLp,
          hqmp.tendsto_ae.eventually (BoundedContinuousFunction.coeFn_toLp (p := ENNReal.ofReal p)
            (μ := m) (𝕜 := ℂ) g),
          hqmp0.tendsto_ae.eventually (BoundedContinuousFunction.coeFn_toLp (p := ENNReal.ofReal p)
            (μ := m) (𝕜 := ℂ) g)]
          with z h1 h2 h3 h4 h5
        rw [h1, Pi.sub_apply, h2, h3, h4, h5]
      exact norm_lp_rpow_eq_integral _ huv
        (integrable_rpow_diff_of_bdd p α g ((ε : ℂ) * w) ((ε : ℂ) * w₀))
    refine Tendsto.congr' (hcongr.mono fun _ h ↦ h.symm) ?_
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (2 * ‖g‖) ^ p)
      (Eventually.of_forall fun w ↦
        (integrable_rpow_diff_of_bdd p α g ((ε : ℂ) * w) ((ε : ℂ) * w₀)).aestronglyMeasurable)
      ?_ (integrable_const _) ?_
    · filter_upwards [isOpen_ball.mem_nhds hw₀] with w _
      refine Eventually.of_forall fun z ↦ ?_
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp0.le
      calc
        ‖g (diskInvolutiveMobius ((ε : ℂ) * w) (-z)) -
            g (diskInvolutiveMobius ((ε : ℂ) * w₀) (-z))‖
          ≤ ‖g (diskInvolutiveMobius ((ε : ℂ) * w) (-z))‖ +
              ‖g (diskInvolutiveMobius ((ε : ℂ) * w₀) (-z))‖ := norm_sub_le _ _
        _ ≤ ‖g‖ + ‖g‖ := add_le_add (g.norm_coe_le_norm _) (g.norm_coe_le_norm _)
        _ = 2 * ‖g‖ := by ring
    · filter_upwards [ae_mem_ball_normalizedWeightedDiskAreaMeasure α] with z hz
      have hεw₀ : (ε : ℂ) * w₀ ∈ ball (0 : ℂ) 1 := smul_mem_ball_of_mem_Ioo hε0 hε1 hw₀
      have hden0 : 1 - starRingEnd ℂ ((ε : ℂ) * w₀) * (-z) ≠ 0 :=
        one_sub_star_mul_ne_zero hεw₀ (ball_subset_closedBall (mapsTo_neg_ball hz))
      have hmob_cont : ContinuousAt (fun w : ℂ ↦ diskInvolutiveMobius ((ε : ℂ) * w) (-z)) w₀ := by
        simp_rw [diskInvolutiveMobius_apply]
        exact ((continuousAt_const.mul continuousAt_id).sub continuousAt_const).div
          (continuousAt_const.sub
            (((Complex.continuous_conj.continuousAt).comp
              (continuousAt_const.mul continuousAt_id)).mul continuousAt_const))
          hden0
      have hg_cont :
          ContinuousAt (fun u : ℂ ↦ ‖g u - g (diskInvolutiveMobius ((ε : ℂ) * w₀) (-z))‖ ^ p)
            (diskInvolutiveMobius ((ε : ℂ) * w₀) (-z)) :=
        (((g.continuous.continuousAt).sub continuousAt_const).norm).rpow_const (Or.inr hp0.le)
      have h0 :
          ‖g (diskInvolutiveMobius ((ε : ℂ) * w₀) (-z)) -
            g (diskInvolutiveMobius ((ε : ℂ) * w₀) (-z))‖ ^ p = 0 := by
        simp [Real.zero_rpow hp0.ne']
      have hc := hg_cont.tendsto.comp hmob_cont.tendsto
      rw [Function.comp_def, h0] at hc
      exact hc
  rw [integral_zero] at hpow_lim
  have hnorm_lim := tendsto_norm_zero_of_rpow hp0 hpow_lim
  filter_upwards [Metric.tendsto_nhds.mp hnorm_lim η hη] with w hw
  simpa [dist_eq_norm] using hw

private lemma continuousOn_approxCompOpWeightedBergman (p α : ℝ)
    [Fact (1 ≤ p)] [Fact (-1 < α)] {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (f : Lp ℂ (ENNReal.ofReal p) (normalizedWeightedDiskAreaMeasure α)) :
    ContinuousOn (approxCompOpWeightedBergmanExt p α hε0 hε1 f) (ball (0 : ℂ) 1) := by
  let m := normalizedWeightedDiskAreaMeasure α
  have : IsProbabilityMeasure m := isProbabilityMeasure_normalizedWeightedDiskAreaMeasure α
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one Fact.out
  have hα2 : 0 < 2 + α := by linarith [Fact.out (p := -1 < α)]
  let B : ℝ := (1 - ε) ^ (-(2 * (2 + α) / p))
  have hB_pos : 0 < B := Real.rpow_pos_of_pos (sub_pos.mpr hε1) _
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr Fact.out⟩
  have hdense :
      DenseRange (BoundedContinuousFunction.toLp (ENNReal.ofReal p) m ℂ :
        BoundedContinuousFunction ℂ ℂ →L[ℂ] Lp ℂ (ENNReal.ofReal p) m) :=
    BoundedContinuousFunction.toLp_denseRange ℂ m ℂ ENNReal.ofReal_ne_top
  intro w₀ hw₀
  rw [ContinuousWithinAt, nhdsWithin_eq_nhds.mpr (isOpen_ball.mem_nhds hw₀), Metric.tendsto_nhds]
  intro η hη
  obtain ⟨g, hg_dist⟩ := Metric.denseRange_iff.mp hdense f (η / (4 * B)) (by positivity)
  let gLp : Lp ℂ (ENNReal.ofReal p) m := BoundedContinuousFunction.toLp (ENNReal.ofReal p) m ℂ g
  have hgf_lt : ‖gLp - f‖ < η / (4 * B) := by
    simpa [gLp, dist_eq_norm, norm_sub_rev] using hg_dist
  have hg_cont : ContinuousAt (approxCompOpWeightedBergmanExt p α hε0 hε1 gLp) w₀ :=
    (continuousOn_approxCompOpWeightedBergman_of_bcf p α hε0 hε1 g w₀ hw₀).continuousAt
      (isOpen_ball.mem_nhds hw₀)
  have hC_bound : ∀ {w : ℂ}, w ∈ ball (0 : ℂ) 1 →
      ‖approxCompOpWeightedBergmanExt p α hε0 hε1 (f - gLp) w‖ ≤ B * ‖f - gLp‖ := by
    intro w hw
    rw [approxCompOpWeightedBergmanExt_of_mem p α hε0 hε1 (f - gLp) hw]
    calc
      ‖approxCompOpWeightedBergman p α hε0 hε1 hw (f - gLp)‖
        ≤ ‖approxCompOpWeightedBergman p α hε0 hε1 hw‖ * ‖f - gLp‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ B * ‖f - gLp‖ :=
          mul_le_mul_of_nonneg_right
            (norm_approxCompOpWeightedBergman_le_of_eps p α hε0 hε1 hw) (norm_nonneg _)
  filter_upwards [isOpen_ball.mem_nhds hw₀,
    Metric.tendsto_nhds.mp hg_cont.tendsto (η / 2) (half_pos hη)] with w hw hwg
  rw [dist_eq_norm] at hwg ⊢
  have hlin :
      approxCompOpWeightedBergmanExt p α hε0 hε1 f w -
          approxCompOpWeightedBergmanExt p α hε0 hε1 f w₀ =
        approxCompOpWeightedBergmanExt p α hε0 hε1 (f - gLp) w +
          (approxCompOpWeightedBergmanExt p α hε0 hε1 gLp w -
            approxCompOpWeightedBergmanExt p α hε0 hε1 gLp w₀) -
          approxCompOpWeightedBergmanExt p α hε0 hε1 (f - gLp) w₀ := by
    rw [approxCompOpWeightedBergmanExt_of_mem p α hε0 hε1 f hw,
      approxCompOpWeightedBergmanExt_of_mem p α hε0 hε1 f hw₀,
      approxCompOpWeightedBergmanExt_of_mem p α hε0 hε1 (f - gLp) hw,
      approxCompOpWeightedBergmanExt_of_mem p α hε0 hε1 (f - gLp) hw₀,
      approxCompOpWeightedBergmanExt_of_mem p α hε0 hε1 gLp hw,
      approxCompOpWeightedBergmanExt_of_mem p α hε0 hε1 gLp hw₀]
    simp only [map_sub]
    abel
  rw [hlin]
  calc
    ‖approxCompOpWeightedBergmanExt p α hε0 hε1 (f - gLp) w +
        (approxCompOpWeightedBergmanExt p α hε0 hε1 gLp w -
          approxCompOpWeightedBergmanExt p α hε0 hε1 gLp w₀) -
        approxCompOpWeightedBergmanExt p α hε0 hε1 (f - gLp) w₀‖
      ≤ ‖approxCompOpWeightedBergmanExt p α hε0 hε1 (f - gLp) w +
          (approxCompOpWeightedBergmanExt p α hε0 hε1 gLp w -
            approxCompOpWeightedBergmanExt p α hε0 hε1 gLp w₀)‖ +
          ‖approxCompOpWeightedBergmanExt p α hε0 hε1 (f - gLp) w₀‖ := norm_sub_le _ _
    _ ≤ ‖approxCompOpWeightedBergmanExt p α hε0 hε1 (f - gLp) w‖ +
          ‖approxCompOpWeightedBergmanExt p α hε0 hε1 gLp w -
            approxCompOpWeightedBergmanExt p α hε0 hε1 gLp w₀‖ +
          ‖approxCompOpWeightedBergmanExt p α hε0 hε1 (f - gLp) w₀‖ := by
        gcongr
        exact norm_add_le _ _
    _ ≤ B * ‖f - gLp‖ +
          ‖approxCompOpWeightedBergmanExt p α hε0 hε1 gLp w -
            approxCompOpWeightedBergmanExt p α hε0 hε1 gLp w₀‖ +
          B * ‖f - gLp‖ := by
        gcongr
        · exact hC_bound hw
        · exact hC_bound hw₀
    _ = 2 * B * ‖gLp - f‖ +
          ‖approxCompOpWeightedBergmanExt p α hε0 hε1 gLp w -
            approxCompOpWeightedBergmanExt p α hε0 hε1 gLp w₀‖ := by
        rw [norm_sub_rev]
        ring
    _ < 2 * B * (η / (4 * B)) + η / 2 := by
        have h1 : 2 * B * ‖gLp - f‖ < 2 * B * (η / (4 * B)) :=
          mul_lt_mul_of_pos_left hgf_lt (by positivity)
        linarith
    _ = η := by field_simp [hB_pos.ne']; ring

/-! ### Approximating Hausdorff operators $\mathcal{H}_\varepsilon$ and Theorem 4 -/

private noncomputable def approxWeightedBergmanIntegrand (p α : ℝ)
    [Fact (1 ≤ p)] [Fact (-1 < α)] (K : ℂ → ℂ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (f : Lp ℂ (ENNReal.ofReal p) (normalizedWeightedDiskAreaMeasure α)) (w : ℂ) :
    Lp ℂ (ENNReal.ofReal p) (normalizedWeightedDiskAreaMeasure α) :=
  K w • approxCompOpWeightedBergmanExt p α hε0 hε1 f w

private lemma approxWeightedBergmanIntegrand_of_mem (p α : ℝ)
    [Fact (1 ≤ p)] [Fact (-1 < α)] (K : ℂ → ℂ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (f : Lp ℂ (ENNReal.ofReal p) (normalizedWeightedDiskAreaMeasure α))
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    approxWeightedBergmanIntegrand p α K hε0 hε1 f w =
      K w • approxCompOpWeightedBergman p α hε0 hε1 hw f := by
  rw [approxWeightedBergmanIntegrand, approxCompOpWeightedBergmanExt_of_mem p α hε0 hε1 f hw]

private lemma approxWeightedBergmanIntegrand_of_notMem (p α : ℝ)
    [Fact (1 ≤ p)] [Fact (-1 < α)] (K : ℂ → ℂ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (f : Lp ℂ (ENNReal.ofReal p) (normalizedWeightedDiskAreaMeasure α))
    {w : ℂ} (hw : w ∉ ball (0 : ℂ) 1) :
    approxWeightedBergmanIntegrand p α K hε0 hε1 f w = 0 := by
  rw [approxWeightedBergmanIntegrand, approxCompOpWeightedBergmanExt_of_notMem p α hε0 hε1 f hw,
    smul_zero]

private lemma integrableOn_approxWeightedBergmanIntegrand (p α : ℝ)
    [Fact (1 ≤ p)] [Fact (-1 < α)] {K : ℂ → ℂ}
    (hK : IntegrableOn K (ball (0 : ℂ) 1) (normalizedWeightedDiskAreaMeasure α))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (f : Lp ℂ (ENNReal.ofReal p) (normalizedWeightedDiskAreaMeasure α)) :
    IntegrableOn (approxWeightedBergmanIntegrand p α K hε0 hε1 f) (ball (0 : ℂ) 1)
      (normalizedWeightedDiskAreaMeasure α) := by
  let B : ℝ := (1 - ε) ^ (-(2 * (2 + α) / p))
  have hmeas :
      AEStronglyMeasurable (approxWeightedBergmanIntegrand p α K hε0 hε1 f)
        ((normalizedWeightedDiskAreaMeasure α).restrict (ball (0 : ℂ) 1)) :=
    hK.1.smul ((continuousOn_approxCompOpWeightedBergman p α hε0 hε1 f).aestronglyMeasurable
      measurableSet_ball)
  refine (hK.norm.mul_const (B * ‖f‖)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
  rw [approxWeightedBergmanIntegrand_of_mem p α K hε0 hε1 f hw, norm_smul]
  calc
    ‖K w‖ * ‖approxCompOpWeightedBergman p α hε0 hε1 hw f‖
      ≤ ‖K w‖ * (‖approxCompOpWeightedBergman p α hε0 hε1 hw‖ * ‖f‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ ≤ ‖K w‖ * (B * ‖f‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right
            (norm_approxCompOpWeightedBergman_le_of_eps p α hε0 hε1 hw) (norm_nonneg _))
          (norm_nonneg _)

/-- The approximating Hausdorff operator $\mathcal{H}_\varepsilon$ on
$L^p(\mathbb{D}, dA_\alpha)$ ($1 \le p < \infty$, $\alpha > -1$, $0 < \varepsilon < 1$)
for $K \in L^1(\mathbb{D}, dA_\alpha)$ (`main.tex:487-491, 500-509`, eqs. (12), (15)). -/
noncomputable def approxHausdorffOpWeightedBergman (p α : ℝ)
    [Fact (1 ≤ p)] [Fact (-1 < α)] (K : ℂ → ℂ)
    (hK : IntegrableOn K (ball (0 : ℂ) 1) (normalizedWeightedDiskAreaMeasure α))
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    Lp ℂ (ENNReal.ofReal p) (normalizedWeightedDiskAreaMeasure α) →L[ℂ]
      Lp ℂ (ENNReal.ofReal p) (normalizedWeightedDiskAreaMeasure α) :=
  let m := normalizedWeightedDiskAreaMeasure α
  let B : ℝ := (1 - ε) ^ (-(2 * (2 + α) / p))
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ w in ball (0 : ℂ) 1, approxWeightedBergmanIntegrand p α K hε0 hε1 f w ∂m
      map_add' := fun f g ↦ by
        have hrew : approxWeightedBergmanIntegrand p α K hε0 hε1 (f + g) =
            fun w ↦ approxWeightedBergmanIntegrand p α K hε0 hε1 f w +
              approxWeightedBergmanIntegrand p α K hε0 hε1 g w := by
          ext w
          by_cases hw : w ∈ ball (0 : ℂ) 1
          · simp [approxWeightedBergmanIntegrand_of_mem p α K hε0 hε1 _ hw]
          · simp [approxWeightedBergmanIntegrand_of_notMem p α K hε0 hε1 _ hw]
        rw [hrew]
        exact integral_add
          (integrableOn_approxWeightedBergmanIntegrand p α hK hε0 hε1 f)
          (integrableOn_approxWeightedBergmanIntegrand p α hK hε0 hε1 g)
      map_smul' := fun c f ↦ by
        have hrew : approxWeightedBergmanIntegrand p α K hε0 hε1 (c • f) =
            fun w ↦ c • approxWeightedBergmanIntegrand p α K hε0 hε1 f w := by
          ext w
          by_cases hw : w ∈ ball (0 : ℂ) 1
          · rw [approxWeightedBergmanIntegrand_of_mem p α K hε0 hε1 _ hw,
              approxWeightedBergmanIntegrand_of_mem p α K hε0 hε1 _ hw,
              map_smul, smul_comm (K w) c]
          · simp [approxWeightedBergmanIntegrand_of_notMem p α K hε0 hε1 _ hw]
        rw [hrew, RingHom.id_apply]
        exact integral_smul c _ }
    (B * ∫ w in ball (0 : ℂ) 1, ‖K w‖ ∂m)
    (fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      calc
        ‖∫ w in ball (0 : ℂ) 1, approxWeightedBergmanIntegrand p α K hε0 hε1 f w ∂m‖
          ≤ ∫ w in ball (0 : ℂ) 1,
              ‖approxWeightedBergmanIntegrand p α K hε0 hε1 f w‖ ∂m :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ w in ball (0 : ℂ) 1, ‖K w‖ * (B * ‖f‖) ∂m := by
            refine setIntegral_mono_on
              (integrableOn_approxWeightedBergmanIntegrand p α hK hε0 hε1 f).norm
              (hK.norm.mul_const (B * ‖f‖)) measurableSet_ball fun w hw ↦ ?_
            rw [approxWeightedBergmanIntegrand_of_mem p α K hε0 hε1 f hw, norm_smul]
            calc
              ‖K w‖ * ‖approxCompOpWeightedBergman p α hε0 hε1 hw f‖
                ≤ ‖K w‖ * (‖approxCompOpWeightedBergman p α hε0 hε1 hw‖ * ‖f‖) :=
                  mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
              _ ≤ ‖K w‖ * (B * ‖f‖) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right
                      (norm_approxCompOpWeightedBergman_le_of_eps p α hε0 hε1 hw) (norm_nonneg _))
                    (norm_nonneg _)
        _ = (∫ w in ball (0 : ℂ) 1, ‖K w‖ ∂m) * (B * ‖f‖) := integral_mul_const _ _
        _ = B * (∫ w in ball (0 : ℂ) 1, ‖K w‖ ∂m) * ‖f‖ := by ring)

/-- $dA_\alpha$-almost-everywhere evaluation of `approxHausdorffOpWeightedBergman` reproduces
`approxHausdorffOpVal K (normalizedWeightedDiskAreaMeasure α) ε f z` (`main.tex:490`, eq. (12))
via `bochner_integral_eval_ae_of_weighted_l1`. -/
theorem approxHausdorffOpWeightedBergman_apply_ae (p α : ℝ) [Fact (1 ≤ p)] [Fact (-1 < α)]
    (K : ℂ → ℂ)
    (hK : IntegrableOn K (ball (0 : ℂ) 1) (normalizedWeightedDiskAreaMeasure α))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (f : Lp ℂ (ENNReal.ofReal p) (normalizedWeightedDiskAreaMeasure α)) :
    ∀ᵐ z ∂normalizedWeightedDiskAreaMeasure α,
      approxHausdorffOpWeightedBergman p α K hK ε hε0 hε1 f z =
        approxHausdorffOpVal K (normalizedWeightedDiskAreaMeasure α) ε f z := by
  let m := normalizedWeightedDiskAreaMeasure α
  have : IsProbabilityMeasure m := isProbabilityMeasure_normalizedWeightedDiskAreaMeasure α
  have hp : 1 ≤ p := Fact.out
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp
  have hm_ball : m.restrict (ball (0 : ℂ) 1) = m :=
    normalizedWeightedDiskAreaMeasure_restrict_ball α
  have hK_m : Integrable K m := by
    rwa [IntegrableOn, hm_ball] at hK
  let K₀ : ℂ → ℂ := hK_m.aestronglyMeasurable.mk K
  have hK₀_sm : StronglyMeasurable K₀ := hK_m.aestronglyMeasurable.stronglyMeasurable_mk
  have hK_eq : K =ᵐ[m] K₀ := hK_m.aestronglyMeasurable.ae_eq_mk
  let f₀ : ℂ → ℂ := (Lp.aestronglyMeasurable f).mk (f : ℂ → ℂ)
  have hf₀_sm : StronglyMeasurable f₀ := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk
  have hf_eq : (f : ℂ → ℂ) =ᵐ[m] f₀ := (Lp.aestronglyMeasurable f).ae_eq_mk
  let Ffun : ℂ → ℂ → ℂ := fun w z ↦ K₀ w * f₀ (diskInvolutiveMobius ((ε : ℂ) * w) (-z))
  let Φ : ℂ → Lp ℂ (ENNReal.ofReal p) m := approxWeightedBergmanIntegrand p α K hε0 hε1 f
  have hΦ : Integrable Φ m := by
    have hint := integrableOn_approxWeightedBergmanIntegrand p α hK hε0 hε1 f
    rwa [IntegrableOn, hm_ball] at hint
  have hdom :
      ∀ g : Lp ℂ (ENNReal.ofReal p) m,
        Integrable (fun z ↦ (1 : ℝ) * ‖g z‖) m ∧ ∫ z, (1 : ℝ) * ‖g z‖ ∂m ≤ (1 : ℝ) * ‖g‖ := by
    intro g
    have hg_norm_int : Integrable (fun z ↦ ‖g z‖) m := ((Lp.memLp g).integrable hp1).norm
    have hg_int : Integrable (fun z ↦ (1 : ℝ) * ‖g z‖) m := by
      simpa only [one_mul] using hg_norm_int
    refine ⟨hg_int, ?_⟩
    have hnorm1 :
        ENNReal.ofReal (∫ z, (1 : ℝ) * ‖g z‖ ∂m) = eLpNorm (g : ℂ → ℂ) 1 m := by
      simp_rw [one_mul]
      rw [ofReal_integral_eq_lintegral_ofReal hg_norm_int
        (Eventually.of_forall fun _ ↦ norm_nonneg _)]
      simp_rw [ofReal_norm]
      exact (eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable g)).symm
    have hcomp :
        eLpNorm (g : ℂ → ℂ) 1 m ≤ eLpNorm (g : ℂ → ℂ) (ENNReal.ofReal p) m := by
      have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp1 (Lp.aestronglyMeasurable g)
      simpa [measure_univ] using h
    rw [← hnorm1] at hcomp
    have hle := ENNReal.toReal_mono (Lp.eLpNorm_lt_top g).ne hcomp
    rw [ENNReal.toReal_ofReal (integral_nonneg fun z ↦ by simp [norm_nonneg])] at hle
    simpa [Lp.norm_def] using hle
  have hrep : ∀ᵐ w ∂m, (Φ w : ℂ → ℂ) =ᵐ[m] Ffun w := by
    filter_upwards [ae_mem_ball_normalizedWeightedDiskAreaMeasure α, hK_eq] with w hw hKw
    have hεw : (ε : ℂ) * w ∈ ball (0 : ℂ) 1 := smul_mem_ball_of_mem_Ioo hε0 hε1 hw
    have hqmp := quasiMeasurePreserving_diskInvolutiveMobius_neg α hεw
    have hf_comp : (fun z ↦ f (diskInvolutiveMobius ((ε : ℂ) * w) (-z))) =ᵐ[m]
        (fun z ↦ f₀ (diskInvolutiveMobius ((ε : ℂ) * w) (-z))) :=
      hqmp.tendsto_ae.eventually hf_eq
    have hΦ_eq : Φ w = K w • approxCompOpWeightedBergman p α hε0 hε1 hw f :=
      approxWeightedBergmanIntegrand_of_mem p α K hε0 hε1 f hw
    rw [hΦ_eq]
    filter_upwards [Lp.coeFn_smul (K w) (approxCompOpWeightedBergman p α hε0 hε1 hw f),
      approxCompOpWeightedBergman_apply_ae p α hε0 hε1 hw f, hf_comp] with z h1 h2 h3
    dsimp only [Ffun] at h1 h2 h3 ⊢
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3, hKw]
  have hjoint : AEStronglyMeasurable (Function.uncurry Ffun) (m.prod m) := by
    have hK_prod : Measurable (fun p : ℂ × ℂ ↦ K₀ p.1) := hK₀_sm.measurable.comp measurable_fst
    have hf_prod : Measurable (fun p : ℂ × ℂ ↦
        f₀ (diskInvolutiveMobius ((ε : ℂ) * p.1) (-p.2))) :=
      hf₀_sm.measurable.comp (measurable_diskInvolutiveMobius_neg_uncurry ε)
    exact (hK_prod.mul hf_prod).aestronglyMeasurable
  have heval := bochner_integral_eval_ae_of_weighted_l1
    (fun (g : Lp ℂ (ENNReal.ofReal p) m) (z : ℂ) ↦ (g : ℂ → ℂ) z)
    (fun f g ↦ Lp.coeFn_add f g) (fun c f ↦ Lp.coeFn_smul c f) Lp.aestronglyMeasurable
    measurable_const (fun _ ↦ zero_le_one) (Eventually.of_forall fun _ ↦ zero_lt_one)
    hdom hΦ hrep hjoint
  have hqmp_prod := quasiMeasurePreserving_diskInvolutiveMobius_neg_uncurry α hε0 hε1
  have hprod_ae :
      ∀ᵐ p : ℂ × ℂ ∂(m.prod m),
        f (diskInvolutiveMobius ((ε : ℂ) * p.1) (-p.2)) =
          f₀ (diskInvolutiveMobius ((ε : ℂ) * p.1) (-p.2)) :=
    hqmp_prod.tendsto_ae.eventually hf_eq
  have hprod_swap :
      ∀ᵐ p : ℂ × ℂ ∂(m.prod m),
        f (diskInvolutiveMobius ((ε : ℂ) * p.2) (-p.1)) =
          f₀ (diskInvolutiveMobius ((ε : ℂ) * p.2) (-p.1)) :=
    (Measure.measurePreserving_swap (μ := m) (ν := m)).quasiMeasurePreserving.tendsto_ae.eventually
      hprod_ae
  have hslice_ae :
      ∀ᵐ z ∂m, ∀ᵐ w ∂m,
        f (diskInvolutiveMobius ((ε : ℂ) * w) (-z)) =
          f₀ (diskInvolutiveMobius ((ε : ℂ) * w) (-z)) :=
    Measure.ae_ae_of_ae_prod hprod_swap
  filter_upwards [heval, hslice_ae] with z hz hzw
  have hΦ_eq : approxHausdorffOpWeightedBergman p α K hK ε hε0 hε1 f = ∫ w, Φ w ∂m := by
    change ∫ w in ball (0 : ℂ) 1, Φ w ∂m = ∫ w, Φ w ∂m
    rw [hm_ball]
  have hz' :
      ((∫ w, Φ w ∂m : Lp ℂ (ENNReal.ofReal p) (normalizedWeightedDiskAreaMeasure α)) : ℂ → ℂ) z =
        ∫ w, Ffun w z ∂m := hz
  rw [hΦ_eq, hz', approxHausdorffOpVal_apply, hm_ball]
  refine integral_congr_ae ?_
  filter_upwards [hK_eq, hzw] with w hKw hfw
  dsimp only [Ffun]
  rw [hKw, hfw]

/-- Operator-norm bound for `approxHausdorffOpWeightedBergman` for any $\varepsilon \in (0, 1)$
(`main.tex:514-530`). -/
theorem norm_approxHausdorffOpWeightedBergman_le (p α : ℝ)
    [Fact (1 ≤ p)] [Fact (-1 < α)] (K : ℂ → ℂ)
    (hK : IntegrableOn K (ball (0 : ℂ) 1) (normalizedWeightedDiskAreaMeasure α))
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ‖approxHausdorffOpWeightedBergman p α K hK ε hε0 hε1‖ ≤
      (1 - ε) ^ (-(2 * (2 + α) / p)) *
        ∫ w in ball (0 : ℂ) 1, ‖K w‖ ∂normalizedWeightedDiskAreaMeasure α := by
  unfold approxHausdorffOpWeightedBergman
  dsimp only
  exact LinearMap.mkContinuous_norm_le _
    (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hε1).le _)
      (setIntegral_nonneg measurableSet_ball fun _ _ ↦ norm_nonneg _))
    _

/-- Uniform operator-norm bound
$\|\mathcal{H}_\varepsilon\|_{L^p(dA_\alpha) \to L^p(dA_\alpha)} \le 2^{2(2+\alpha)/p}
\int_{\mathbb{D}} |K(w)|\, dA_\alpha(w)$ for $\varepsilon \in (0, 1/2)$ (`main.tex:516`,
eq. (17)). -/
theorem norm_approxHausdorffOpWeightedBergman_le_of_lt_half (p α : ℝ)
    [Fact (1 ≤ p)] [Fact (-1 < α)] (K : ℂ → ℂ)
    (hK : IntegrableOn K (ball (0 : ℂ) 1) (normalizedWeightedDiskAreaMeasure α))
    {ε : ℝ} (hε0 : 0 < ε) (hεhalf : ε < 1 / 2) :
    ‖approxHausdorffOpWeightedBergman p α K hK ε hε0 (by linarith)‖ ≤
      (2 : ℝ) ^ (2 * (2 + α) / p) *
        ∫ w in ball (0 : ℂ) 1, ‖K w‖ ∂normalizedWeightedDiskAreaMeasure α := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one Fact.out
  have hα2 : 0 < 2 + α := by linarith [Fact.out (p := -1 < α)]
  have hε1 : ε < 1 := by linarith
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε1
  have hpow : (1 - ε) ^ (-(2 * (2 + α) / p)) ≤ (2 : ℝ) ^ (2 * (2 + α) / p) := by
    rw [Real.rpow_neg h1ε_pos.le, ← Real.inv_rpow h1ε_pos.le]
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    rw [inv_le_comm₀ h1ε_pos zero_lt_two]
    linarith
  calc
    ‖approxHausdorffOpWeightedBergman p α K hK ε hε0 hε1‖
      ≤ (1 - ε) ^ (-(2 * (2 + α) / p)) *
          ∫ w in ball (0 : ℂ) 1, ‖K w‖ ∂normalizedWeightedDiskAreaMeasure α :=
        norm_approxHausdorffOpWeightedBergman_le p α K hK ε hε0 hε1
    _ ≤ (2 : ℝ) ^ (2 * (2 + α) / p) *
          ∫ w in ball (0 : ℂ) 1, ‖K w‖ ∂normalizedWeightedDiskAreaMeasure α :=
        mul_le_mul_of_nonneg_right hpow
          (setIntegral_nonneg measurableSet_ball fun _ _ ↦ norm_nonneg _)

private lemma norm_approxHausdorffOpWeightedBergman_sub_le (p α : ℝ)
    [Fact (1 ≤ p)] [Fact (-1 < α)] (K : ℂ → ℂ)
    (hK : IntegrableOn K (ball (0 : ℂ) 1) (normalizedWeightedDiskAreaMeasure α))
    (hK_one : ∫ w in ball (0 : ℂ) 1, K w ∂normalizedWeightedDiskAreaMeasure α = 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (f : Lp ℂ (ENNReal.ofReal p) (normalizedWeightedDiskAreaMeasure α)) :
    ‖approxHausdorffOpWeightedBergman p α K hK ε hε0 hε1 f - f‖ ≤
      ∫ w in ball (0 : ℂ) 1,
        ‖K w‖ * ‖approxCompOpWeightedBergmanExt p α hε0 hε1 f w - f‖
        ∂normalizedWeightedDiskAreaMeasure α := by
  let m := normalizedWeightedDiskAreaMeasure α
  have hf_int :
      IntegrableOn (fun w : ℂ ↦ K w • f) (ball (0 : ℂ) 1) m := hK.smul_const f
  have hsub_eq :
      approxHausdorffOpWeightedBergman p α K hK ε hε0 hε1 f - f =
        ∫ w in ball (0 : ℂ) 1,
          (approxWeightedBergmanIntegrand p α K hε0 hε1 f w - K w • f) ∂m := by
    have hconst : ∫ w in ball (0 : ℂ) 1, K w • f ∂m = f := by
      rw [integral_smul_const, hK_one, one_smul]
    calc
      approxHausdorffOpWeightedBergman p α K hK ε hε0 hε1 f - f
        = (∫ w in ball (0 : ℂ) 1, approxWeightedBergmanIntegrand p α K hε0 hε1 f w ∂m) -
            (∫ w in ball (0 : ℂ) 1, K w • f ∂m) := by
          rw [hconst]
          rfl
      _ = _ :=
          (integral_sub (integrableOn_approxWeightedBergmanIntegrand p α hK hε0 hε1 f) hf_int).symm
  rw [hsub_eq]
  calc
    ‖∫ w in ball (0 : ℂ) 1, (approxWeightedBergmanIntegrand p α K hε0 hε1 f w - K w • f) ∂m‖
      ≤ ∫ w in ball (0 : ℂ) 1,
          ‖approxWeightedBergmanIntegrand p α K hε0 hε1 f w - K w • f‖ ∂m :=
        norm_integral_le_integral_norm _
    _ = ∫ w in ball (0 : ℂ) 1,
          ‖K w‖ * ‖approxCompOpWeightedBergmanExt p α hε0 hε1 f w - f‖ ∂m := by
        refine setIntegral_congr_fun measurableSet_ball fun w _ ↦ ?_
        rw [approxWeightedBergmanIntegrand, ← smul_sub, norm_smul]

private lemma tendsto_approxCompOpWeightedBergman_bcf (p α : ℝ)
    [Fact (1 ≤ p)] [Fact (-1 < α)]
    [IsProbabilityMeasure (normalizedWeightedDiskAreaMeasure α)]
    (g : BoundedContinuousFunction ℂ ℂ)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    Tendsto
      (fun ε : ℝ ↦
        if hε : 0 < ε ∧ ε < 1 then
          ‖approxCompOpWeightedBergman p α hε.1 hε.2 hw
              (BoundedContinuousFunction.toLp (ENNReal.ofReal p)
                (normalizedWeightedDiskAreaMeasure α) ℂ g) -
            BoundedContinuousFunction.toLp (ENNReal.ofReal p)
              (normalizedWeightedDiskAreaMeasure α) ℂ g‖
        else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let m := normalizedWeightedDiskAreaMeasure α
  let gLp : Lp ℂ (ENNReal.ofReal p) m :=
    BoundedContinuousFunction.toLp (ENNReal.ofReal p) m ℂ g
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one Fact.out
  let d : ℝ → Lp ℂ (ENNReal.ofReal p) m := fun ε ↦
    if hε : 0 < ε ∧ ε < 1 then approxCompOpWeightedBergman p α hε.1 hε.2 hw gLp - gLp else 0
  have hpow_lim :
      Tendsto (fun ε : ℝ ↦ ‖d ε‖ ^ p) (𝓝[>] (0 : ℝ)) (𝓝 (∫ _z : ℂ, (0 : ℝ) ∂m)) := by
    have hcongr :
        (fun ε : ℝ ↦ ‖d ε‖ ^ p) =ᶠ[𝓝[>] (0 : ℝ)]
          fun ε : ℝ ↦ ∫ z : ℂ, ‖g (diskInvolutiveMobius ((ε : ℂ) * w) (-z)) - g z‖ ^ p ∂m := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε0, hε1⟩
      have hd_eq : d ε = approxCompOpWeightedBergman p α hε0 hε1 hw gLp - gLp := by
        dsimp only [d]
        split_ifs with hε'
        · rfl
        · exact absurd ⟨hε0, hε1⟩ hε'
      rw [hd_eq]
      have hqmp := quasiMeasurePreserving_diskInvolutiveMobius_neg α
        (smul_mem_ball_of_mem_Ioo hε0 hε1 hw)
      have hg_ae := BoundedContinuousFunction.coeFn_toLp (p := ENNReal.ofReal p) (μ := m) (𝕜 := ℂ) g
      have huv :
          ((approxCompOpWeightedBergman p α hε0 hε1 hw gLp - gLp :
              Lp ℂ (ENNReal.ofReal p) m) : ℂ → ℂ) =ᵐ[m]
            fun z ↦ g (diskInvolutiveMobius ((ε : ℂ) * w) (-z)) - g z := by
        filter_upwards [Lp.coeFn_sub (approxCompOpWeightedBergman p α hε0 hε1 hw gLp) gLp,
          approxCompOpWeightedBergman_apply_ae p α hε0 hε1 hw gLp,
          hqmp.tendsto_ae.eventually hg_ae, hg_ae] with z h1 h2 h3 h4
        rw [h1, Pi.sub_apply, h2, h3, h4]
      have hint :
          Integrable (fun z ↦ ‖g (diskInvolutiveMobius ((ε : ℂ) * w) (-z)) - g z‖ ^ p) m := by
        have hmeas :
            Measurable (fun z ↦ ‖g (diskInvolutiveMobius ((ε : ℂ) * w) (-z)) - g z‖ ^ p) :=
          (((g.continuous.measurable.comp (measurable_diskInvolutiveMobius_neg_left
            ((ε : ℂ) * w))).sub g.continuous.measurable).norm).pow_const p
        refine (integrable_const ((2 * ‖g‖) ^ p)).mono' hmeas.aestronglyMeasurable
          (Eventually.of_forall fun z ↦ ?_)
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp0.le
        calc
          ‖g (diskInvolutiveMobius ((ε : ℂ) * w) (-z)) - g z‖
            ≤ ‖g (diskInvolutiveMobius ((ε : ℂ) * w) (-z))‖ + ‖g z‖ := norm_sub_le _ _
          _ ≤ ‖g‖ + ‖g‖ := add_le_add (g.norm_coe_le_norm _) (g.norm_coe_le_norm _)
          _ = 2 * ‖g‖ := by ring
      exact norm_lp_rpow_eq_integral _ huv hint
    refine Tendsto.congr' (hcongr.mono fun _ h ↦ h.symm) ?_
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (2 * ‖g‖) ^ p)
      (Eventually.of_forall fun ε ↦ ?_) ?_ (integrable_const _) ?_
    · have hmeas :
          Measurable (fun z ↦ ‖g (diskInvolutiveMobius ((ε : ℂ) * w) (-z)) - g z‖ ^ p) :=
        (((g.continuous.measurable.comp (measurable_diskInvolutiveMobius_neg_left
          ((ε : ℂ) * w))).sub g.continuous.measurable).norm).pow_const p
      exact hmeas.aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε _
      refine Eventually.of_forall fun z ↦ ?_
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp0.le
      calc
        ‖g (diskInvolutiveMobius ((ε : ℂ) * w) (-z)) - g z‖
          ≤ ‖g (diskInvolutiveMobius ((ε : ℂ) * w) (-z))‖ + ‖g z‖ := norm_sub_le _ _
        _ ≤ ‖g‖ + ‖g‖ := add_le_add (g.norm_coe_le_norm _) (g.norm_coe_le_norm _)
        _ = 2 * ‖g‖ := by ring
    · filter_upwards [ae_mem_ball_normalizedWeightedDiskAreaMeasure α] with z _
      have h0 : Tendsto (fun ε : ℝ ↦ (ε : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) :=
        Complex.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
      have hmul_lim : Tendsto (fun ε : ℝ ↦ (ε : ℂ) * w) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
        simpa using h0.mul (tendsto_const_nhds (x := w))
      have harg_lim :
          Tendsto (fun ε : ℝ ↦ diskInvolutiveMobius ((ε : ℂ) * w) (-z)) (𝓝[>] (0 : ℝ)) (𝓝 z) :=
        (tendsto_diskInvolutiveMobius_neg_left z).comp hmul_lim
      have hg_cont : ContinuousAt (fun u : ℂ ↦ ‖g u - g z‖ ^ p) z :=
        (((g.continuous.continuousAt).sub continuousAt_const).norm).rpow_const (Or.inr hp0.le)
      have h0 : ‖g z - g z‖ ^ p = 0 := by simp [Real.zero_rpow hp0.ne']
      have hc := hg_cont.tendsto.comp harg_lim
      rw [Function.comp_def, h0] at hc
      exact hc
  rw [integral_zero] at hpow_lim
  have hnorm_lim := tendsto_norm_zero_of_rpow hp0 hpow_lim
  refine hnorm_lim.congr fun ε ↦ ?_
  dsimp only [d]
  by_cases hε : 0 < ε ∧ ε < 1 <;> simp [hε, gLp, m]

private lemma tendsto_approxHausdorffOpWeightedBergman_of_bcf (p α : ℝ)
    [Fact (1 ≤ p)] [Fact (-1 < α)]
    [IsProbabilityMeasure (normalizedWeightedDiskAreaMeasure α)]
    (K : ℂ → ℂ)
    (hK : IntegrableOn K (ball (0 : ℂ) 1) (normalizedWeightedDiskAreaMeasure α))
    (hK_one : ∫ w in ball (0 : ℂ) 1, K w ∂normalizedWeightedDiskAreaMeasure α = 1)
    (g : BoundedContinuousFunction ℂ ℂ) :
    Tendsto
      (fun ε : ℝ ↦
        if hε : 0 < ε ∧ ε < 1 then
          ‖approxHausdorffOpWeightedBergman p α K hK ε hε.1 hε.2
              (BoundedContinuousFunction.toLp (ENNReal.ofReal p)
                (normalizedWeightedDiskAreaMeasure α) ℂ g) -
            BoundedContinuousFunction.toLp (ENNReal.ofReal p)
              (normalizedWeightedDiskAreaMeasure α) ℂ g‖
        else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let m := normalizedWeightedDiskAreaMeasure α
  let gLp : Lp ℂ (ENNReal.ofReal p) m :=
    BoundedContinuousFunction.toLp (ENNReal.ofReal p) m ℂ g
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one Fact.out
  have hα2 : 0 < 2 + α := by linarith [Fact.out (p := -1 < α)]
  let C : ℝ := ((2 : ℝ) ^ (2 * (2 + α) / p) + 1) * ‖gLp‖
  have hC0 : 0 ≤ C := by positivity
  let bound : ℂ → ℝ := fun w ↦ ‖K w‖ * C
  have hbound_int : IntegrableOn bound (ball (0 : ℂ) 1) m := hK.norm.mul_const C
  let F : ℝ → ℂ → ℝ := fun ε w ↦
    if hε : 0 < ε ∧ ε < 1 then
      ‖K w‖ * ‖approxCompOpWeightedBergmanExt p α hε.1 hε.2 gLp w - gLp‖
    else 0
  have hF_meas :
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F ε) (m.restrict (ball (0 : ℂ) 1)) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε ⟨hε0, hεhalf⟩
    have hε1 : ε < 1 := by linarith
    have hcond : 0 < ε ∧ ε < 1 := ⟨hε0, hε1⟩
    have hrew :
        F ε = fun w ↦ ‖K w‖ * ‖approxCompOpWeightedBergmanExt p α hε0 hε1 gLp w - gLp‖ := by
      ext w
      simp [F, hcond]
    rw [hrew]
    exact hK.1.norm.mul
      (((continuousOn_approxCompOpWeightedBergman p α hε0 hε1 gLp).sub
        continuousOn_const).norm.aestronglyMeasurable measurableSet_ball)
  have hF_bound :
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ w ∂m.restrict (ball (0 : ℂ) 1), ‖F ε w‖ ≤ bound w := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε ⟨hε0, hεhalf⟩
    have hε1 : ε < 1 := by linarith
    filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
    have hcond : 0 < ε ∧ ε < 1 := ⟨hε0, hε1⟩
    have hF_nonneg : 0 ≤ F ε w := by dsimp only [F]; split_ifs; positivity
    rw [Real.norm_of_nonneg hF_nonneg]
    dsimp only [F, bound]
    rw [dite_eq_left_of_eq_true (eq_true hcond),
      approxCompOpWeightedBergmanExt_of_mem p α hε0 hε1 gLp hw]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc
      ‖approxCompOpWeightedBergman p α hε0 hε1 hw gLp - gLp‖
        ≤ ‖approxCompOpWeightedBergman p α hε0 hε1 hw gLp‖ + ‖gLp‖ := norm_sub_le _ _
      _ ≤ ‖approxCompOpWeightedBergman p α hε0 hε1 hw‖ * ‖gLp‖ + ‖gLp‖ := by
          gcongr
          exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ (2 : ℝ) ^ (2 * (2 + α) / p) * ‖gLp‖ + ‖gLp‖ := by
          gcongr
          exact norm_approxCompOpWeightedBergman_le_of_lt_half p α hε0 hεhalf hw
      _ = C := by dsimp only [C]; ring
  have hF_lim :
      ∀ᵐ w ∂m.restrict (ball (0 : ℂ) 1), Tendsto (fun ε ↦ F ε w) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
    have h0 := (tendsto_approxCompOpWeightedBergman_bcf p α g hw).const_mul ‖K w‖
    rw [mul_zero] at h0
    refine h0.congr fun ε ↦ ?_
    dsimp only [F]
    split_ifs with hε
    · rw [approxCompOpWeightedBergmanExt_of_mem p α hε.1 hε.2 gLp hw]
    · simp
  have hint_lim := tendsto_integral_filter_of_dominated_convergence bound hF_meas hF_bound
    hbound_int hF_lim
  rw [integral_zero] at hint_lim
  refine squeeze_zero' ?_ ?_ hint_lim
  · exact Eventually.of_forall fun ε ↦ by split_ifs <;> positivity
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε ⟨hε0, hεhalf⟩
    have hε1 : ε < 1 := by linarith
    have hcond : 0 < ε ∧ ε < 1 := ⟨hε0, hε1⟩
    rw [dite_eq_left_of_eq_true (eq_true hcond)]
    have hle := norm_approxHausdorffOpWeightedBergman_sub_le p α K hK hK_one hε0 hε1 gLp
    refine hle.trans_eq ?_
    refine setIntegral_congr_fun measurableSet_ball fun w _ ↦ ?_
    dsimp only [F]
    rw [dite_eq_left_of_eq_true (eq_true hcond)]

/-- **Theorem 4** (`main.tex:500-504`, eq. (14)): under $\int_{\mathbb{D}} K\, dA_\alpha = 1$ with
$K \in L^1(\mathbb{D}, dA_\alpha)$, the approximating Hausdorff operators $\mathcal{H}_\varepsilon$
converge strongly to the identity on $L^p(\mathbb{D}, dA_\alpha)$ ($1 \le p < \infty$,
$\alpha > -1$) as $\varepsilon \to 0^+$. -/
theorem tendsto_approxHausdorffOpWeightedBergman (p α : ℝ)
    [Fact (1 ≤ p)] [Fact (-1 < α)] (K : ℂ → ℂ)
    (hK : IntegrableOn K (ball (0 : ℂ) 1) (normalizedWeightedDiskAreaMeasure α))
    (hK_one : ∫ w in ball (0 : ℂ) 1, K w ∂normalizedWeightedDiskAreaMeasure α = 1)
    (f : Lp ℂ (ENNReal.ofReal p) (normalizedWeightedDiskAreaMeasure α)) :
    Tendsto
      (fun ε : ℝ ↦
        if hε : 0 < ε ∧ ε < 1 then
          ‖approxHausdorffOpWeightedBergman p α K hK ε hε.1 hε.2 f - f‖
        else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let m := normalizedWeightedDiskAreaMeasure α
  have : IsProbabilityMeasure m := isProbabilityMeasure_normalizedWeightedDiskAreaMeasure α
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one Fact.out
  have hα2 : 0 < 2 + α := by linarith [Fact.out (p := -1 < α)]
  let I_K : ℝ := ∫ w in ball (0 : ℂ) 1, ‖K w‖ ∂m
  have hIK0 : 0 ≤ I_K := setIntegral_nonneg measurableSet_ball fun _ _ ↦ norm_nonneg _
  let M : ℝ := (2 : ℝ) ^ (2 * (2 + α) / p) * I_K + 1
  have hM_pos : 0 < M := by positivity
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr Fact.out⟩
  have hdense :
      DenseRange (BoundedContinuousFunction.toLp (ENNReal.ofReal p) m ℂ :
        BoundedContinuousFunction ℂ ℂ →L[ℂ] Lp ℂ (ENNReal.ofReal p) m) :=
    BoundedContinuousFunction.toLp_denseRange ℂ m ℂ ENNReal.ofReal_ne_top
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨g, hg_dist⟩ := Metric.denseRange_iff.mp hdense f (η / (3 * M)) (by positivity)
  let gLp : Lp ℂ (ENNReal.ofReal p) m := BoundedContinuousFunction.toLp (ENNReal.ofReal p) m ℂ g
  have hfg_lt : ‖gLp - f‖ < η / (3 * M) := by
    simpa [gLp, dist_eq_norm, norm_sub_rev] using hg_dist
  have hg_lim := Metric.tendsto_nhds.mp
    (tendsto_approxHausdorffOpWeightedBergman_of_bcf p α K hK hK_one g) (η / 3) (by linarith)
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2), hg_lim] with ε ⟨hε0, hεhalf⟩ hgε
  have hε1 : ε < 1 := by linarith
  have hcond : 0 < ε ∧ ε < 1 := ⟨hε0, hε1⟩
  have hgε_lt : ‖approxHausdorffOpWeightedBergman p α K hK ε hε0 hε1 gLp - gLp‖ < η / 3 := by
    simpa [Real.dist_eq, hcond, abs_of_nonneg (norm_nonneg _)] using hgε
  have hnorm_bound :
      ‖approxHausdorffOpWeightedBergman p α K hK ε hε0 hε1‖ + 1 ≤ M := by
    have h := norm_approxHausdorffOpWeightedBergman_le_of_lt_half p α K hK hε0 hεhalf
    linarith
  have hsplit :
      approxHausdorffOpWeightedBergman p α K hK ε hε0 hε1 f - f =
        approxHausdorffOpWeightedBergman p α K hK ε hε0 hε1 (f - gLp) +
          (approxHausdorffOpWeightedBergman p α K hK ε hε0 hε1 gLp - gLp) + (gLp - f) := by
    simp only [map_sub]
    abel
  rw [Real.dist_eq, sub_zero, dite_eq_left_of_eq_true (eq_true hcond),
    abs_of_nonneg (norm_nonneg _)]
  calc
    ‖approxHausdorffOpWeightedBergman p α K hK ε hε0 hε1 f - f‖
      ≤ ‖approxHausdorffOpWeightedBergman p α K hK ε hε0 hε1 (f - gLp)‖ +
          ‖approxHausdorffOpWeightedBergman p α K hK ε hε0 hε1 gLp - gLp‖ +
          ‖gLp - f‖ := by
        rw [hsplit]
        exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ ‖approxHausdorffOpWeightedBergman p α K hK ε hε0 hε1‖ * ‖f - gLp‖ +
          ‖approxHausdorffOpWeightedBergman p α K hK ε hε0 hε1 gLp - gLp‖ + ‖gLp - f‖ := by
        gcongr
        exact ContinuousLinearMap.le_opNorm _ _
    _ = (‖approxHausdorffOpWeightedBergman p α K hK ε hε0 hε1‖ + 1) * ‖gLp - f‖ +
          ‖approxHausdorffOpWeightedBergman p α K hK ε hε0 hε1 gLp - gLp‖ := by
        rw [norm_sub_rev f gLp]
        ring
    _ ≤ M * ‖gLp - f‖ + ‖approxHausdorffOpWeightedBergman p α K hK ε hε0 hε1 gLp - gLp‖ := by
        gcongr
    _ < M * (η / (3 * M)) + η / 3 := by
        have h1 : M * ‖gLp - f‖ < M * (η / (3 * M)) := mul_lt_mul_of_pos_left hfg_lt hM_pos
        linarith
    _ = 2 * η / 3 := by field_simp [hM_pos.ne']; ring
    _ < η := by linarith

end Papers.arxiv_2101_05227

