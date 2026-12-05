module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Herdegen, Johannes Muhle-Karbe,
   Florian Stebegg, "Liquidity Provision with Adverse Selection and Inventory Costs",
   arXiv:2107.12094 (v1), https://arxiv.org/abs/2107.12094. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Papers.arxiv_2107_12094.ConditionalExamples
public import Papers.arxiv_2107_12094.Defs
public import Papers.arxiv_2107_12094.GaussianRatios
public import Papers.arxiv_2107_12094.Monopolist
public import Papers.arxiv_2107_12094.OligopolyEquilibrium

import PaperLib.Probability.GaussianTail.LogConcavity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2107_12094.MonopolistOptimality
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Smooth

/-!
# Gaussian Specializations (`arXiv:2107.12094`, Remarks 2.13 and 2.20)

Formalizes the Gaussian specialization criteria for both monopolistic convexity and
oligopolistic Nash equilibrium existence at `γd = 0`, together with centered joint non-vacuity
witnesses:

- **Remark 2.13 (`\label{rem:normal2}`, `\label{eq:rem:mon:beta est}`)**: exact `↔`
  characterizations `rem_normal2_gaussian_iff` and `rem_normal2_gaussian_strictConvex_iff` for
  Gaussian `(M, S)` with `γd = 0`, plus the centered Back–Baruch specialization
  `rem_normal2_gaussian_centered_iff` (`μM = 0`).
- **Remark 2.20 (`\label{rem:normaoli}`, `\label{eq:rem:dealer:oli:norm:est}`, repaired)**:
  automatic derivation of `c^2 < π / 2` (`rem_normaoli_lt_pi_div_two`), verification of `AssFOli`
  (`rem_normaoli_assFOli`), and existence/uniqueness of symmetric Nash equilibrium
  (`rem_normaoli_equilibrium`) using the variance-normalized Glosten barrier comparison from
  `Papers/arxiv-2107.12094/GaussianRatios.lean` (`July26.tex:1281-1343`, repaired with
  `vY = vS + γc^2 * vM`).
- **Centered Gaussian specialization and joint non-vacuity**: `rem_normaoli_centered_assFOli`
  and `rem_normaoli_centered_equilibrium` for `μM = 0`, `β ≥ 1/2` (including the boundary
  `β = 1/2` directly), instantiated at `β = 1/2` (`vS = vM = 1`) and `β = 3/5` (`vS = 3/2, vM = 1`).
-/

public section

namespace Papers.arxiv_2107_12094

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff NNReal Topology

section Remark213Gaussian

/-- Monopolist Gaussian threshold root `z_mon(β)` (`July26.tex:346, 851`). -/
noncomputable def zMon (γc μM σY β : ℝ) : ℝ :=
  γc / (2 * (1 - β)) * (|μM| / σY) -
    Real.sqrt (γc ^ 2 * μM ^ 2 / (4 * (1 - β) ^ 2 * σY ^ 2) + 1)

/-- Defining formula for `zMon`. -/
theorem zMon_def (γc μM σY β : ℝ) :
    zMon γc μM σY β =
      γc / (2 * (1 - β)) * (|μM| / σY) -
        Real.sqrt (γc ^ 2 * μM ^ 2 / (4 * (1 - β) ^ 2 * σY ^ 2) + 1) := by
  rfl

/-- Centered specialization `zMon γc 0 σY β = -1` (`July26.tex:348`). -/
@[simp]
theorem zMon_centered (γc σY β : ℝ) : zMon γc 0 σY β = -1 := by
  simp [zMon_def]

private lemma zMon_quadratic_neg {b z : ℝ} (hz : z < 0) :
    let r₁ := b / 2 - Real.sqrt (b ^ 2 / 4 + 1)
    z ^ 2 - b * z - 1 ≤ 0 ↔ r₁ ≤ z := by
  intro r₁
  let r₂ := b / 2 + Real.sqrt (b ^ 2 / 4 + 1)
  have hsq : Real.sqrt (b ^ 2 / 4 + 1) ^ 2 = b ^ 2 / 4 + 1 := Real.sq_sqrt (by positivity)
  have hfac : z ^ 2 - b * z - 1 = (z - r₁) * (z - r₂) := by
    dsimp only [r₁, r₂]
    linear_combination hsq
  have hr₂_pos : 0 < r₂ := by
    have h2 : |b / 2| < Real.sqrt (b ^ 2 / 4 + 1) :=
      Real.sqrt_sq_eq_abs (b / 2) ▸ Real.sqrt_lt_sqrt (sq_nonneg _) (by
        linarith [show (b / 2) ^ 2 = b ^ 2 / 4 by ring])
    dsimp only [r₂]
    linarith [neg_abs_le (b / 2)]
  have hzr₂_neg : z - r₂ < 0 := by linarith
  rw [hfac]
  constructor
  · intro h
    by_contra! hlt
    have hpos : 0 < (z - r₁) * (z - r₂) := mul_pos_of_neg_of_neg (sub_neg.mpr hlt) hzr₂_neg
    linarith
  · intro h
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) hzr₂_neg.le

/-- **Remark 2.13 (`\label{rem:normal2}`, `\label{eq:rem:mon:beta est}`, `July26.tex:339-347`)**:
under Gaussian primitives with `γd = 0`, the monopolist's optimal price schedule `monSchedule` is
convex on `ℝ` if and only if `γc^2 * μM^2 / (vS + γc^2 * vM) < π / 2` and
`β ≥ 1 + z_mon(β) * (Φ / φ)(z_mon(β))`. -/
theorem rem_normal2_gaussian_iff {γc : ℝ} (hγc : 0 < γc) (μM μS : ℝ) {vM vS : ℝ≥0}
    (hvM : vM ≠ 0) (hvS : vS ≠ 0) :
    let f := effDensity (gaussianPDFReal μM vM) (gaussianPDFReal μS vS) γc
    let g := condMean (gaussianPDFReal μM vM) (gaussianPDFReal μS vS) γc
    let σY := Real.sqrt ((vS : ℝ) + γc ^ 2 * (vM : ℝ))
    let β := (vS : ℝ) / ((vS : ℝ) + γc ^ 2 * (vM : ℝ))
    ConvexOn ℝ Set.univ (monSchedule γc 0 f g) ↔
      γc ^ 2 * μM ^ 2 / ((vS : ℝ) + γc ^ 2 * (vM : ℝ)) < Real.pi / 2 ∧
        1 + zMon γc μM σY β * millsRatio (-zMon γc μM σY β) ≤ β := by
  intro f g σY β
  let vY : ℝ≥0 := vS + ⟨γc ^ 2, sq_nonneg γc⟩ * vM
  have hvY : vY ≠ 0 := effVariance_gaussian_ne_zero hvS γc
  have hvY_coe : (vY : ℝ) = (vS : ℝ) + γc ^ 2 * (vM : ℝ) := rfl
  have hvY_pos : (0 : ℝ) < (vY : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvY)
  have hσY_pos : 0 < σY := Real.sqrt_pos.mpr (hvY_coe ▸ hvY_pos)
  have hσY_eq : Real.sqrt (vY : ℝ) = σY := rfl
  have hβ := condMean_gaussian_slope_mem_Ioo hvM hvS hγc.ne'
  change 0 < β ∧ β < 1 at hβ
  have h1β : 0 < 1 - β := sub_pos.mpr hβ.2
  let μY := μS - γc * μM
  have hf_eq : f = gaussianPDFReal μY vY :=
    funext (effDensity_gaussian μM μS hvM hvS γc)
  have hg_eq : g = fun y ↦ (1 - β) * μY + γc * μM + β * y :=
    funext (condMean_gaussian_eq_proj μM μS hvM hvS γc)
  have hg_cont : Continuous g := by
    rw [hg_eq]; exact continuous_const.add (continuous_const.mul continuous_id)
  have hgd : ∀ y : ℝ, deriv g y = β := deriv_condMean_gaussian μM μS hvM hvS
  obtain ⟨ε, S, M, μ, _, _, _, _, _, _, _, _, _, hAss⟩ :=
    exists_assType_gaussian_witness μM μS hvM hvS
  have hGOli : AssGOli g := assGOli_condMean_gaussian μM μS hvM hvS hγc.ne'
  have hG : AssG g := assG_of_assType hAss hγc
  have hMon : AssMon f g := assMon_of_assType_assGOli hAss hγc hGOli
  have hf_cd : ContDiff ℝ 1 f := hf_eq ▸ TauCeti.Probability.contDiff_gaussianPDFReal μY vY
  let yM := sInf {u : ℝ | effCDF f u / f u + u - g u = 0}
  let yP := sSup {u : ℝ | -(effSurvival f u / f u) + u - g u = 0}
  have hyM_root : effCDF f yM / f yM + yM - g yM = 0 := assMon_yMinus_eq_zero hMon hg_cont
  have hyP_root : -(effSurvival f yP / f yP) + yP - g yP = 0 := assMon_yPlus_eq_zero hMon hg_cont
  let zM := (yM - μY) / σY
  let zP := (yP - μY) / σY
  let zMax := max zM (-zP)
  have hconv_iff : ConvexOn ℝ Set.univ (monSchedule γc 0 f g) ↔
      deriv gaussianRatioPhi zMax ≤ β := by
    rw [monSchedule_convex_iff hγc le_rfl hG hMon hf_cd, zero_div]
    change (∀ y < yM, deriv (fun u ↦ effCDF f u / f u) y - deriv g y ≤ 0) ∧
      (∀ y > yP, deriv (fun u ↦ -(effSurvival f u / f u)) y - deriv g y ≤ 0) ↔
        deriv gaussianRatioPhi zMax ≤ β
    have hL_iff : (∀ y < yM, deriv (fun u ↦ effCDF f u / f u) y - deriv g y ≤ 0) ↔
        deriv gaussianRatioPhi zM ≤ β := by
      have hc := continuous_deriv_effCDF_div_gaussianPDFReal μY hvY
      have hdeq (u : ℝ) : deriv (fun t ↦ effCDF f t / f t) u =
          deriv gaussianRatioPhi ((u - μY) / σY) := by
        rw [hf_eq]; exact deriv_effCDF_div_gaussianPDFReal_eq μY hvY u
      constructor
      · intro h
        rw [← hdeq yM, hf_eq]
        refine le_of_tendsto (hc.continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds (s := Iio yM))) ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        have := h y hy
        rw [hgd y, hf_eq] at this
        linarith
      · intro h y hy
        rw [hdeq y, hgd y]
        have hlt := strictMono_deriv_gaussianRatioPhi
          ((div_lt_div_iff_of_pos_right hσY_pos).mpr (sub_lt_sub_right hy μY))
        dsimp only [zM] at h
        linarith
    have hR_iff : (∀ y > yP, deriv (fun u ↦ -(effSurvival f u / f u)) y - deriv g y ≤ 0) ↔
        deriv gaussianRatioPhi (-zP) ≤ β := by
      have hc := continuous_deriv_neg_effSurvival_div_gaussianPDFReal μY hvY
      have hdeq (u : ℝ) : deriv (fun t ↦ -(effSurvival f t / f t)) u =
          deriv gaussianRatioPhi (-((u - μY) / σY)) := by
        rw [hf_eq]; exact deriv_neg_effSurvival_div_gaussianPDFReal_eq μY hvY u
      constructor
      · intro h
        rw [← hdeq yP, hf_eq]
        refine le_of_tendsto (hc.continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi yP))) ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        have := h y hy
        rw [hgd y, hf_eq] at this
        linarith
      · intro h y hy
        rw [hdeq y, hgd y]
        have hlt := strictMono_deriv_gaussianRatioPhi
          (neg_lt_neg ((div_lt_div_iff_of_pos_right hσY_pos).mpr (sub_lt_sub_right hy μY)))
        dsimp only [zP] at h
        linarith
    rw [hL_iff, hR_iff, ← max_le_iff, ← strictMono_deriv_gaussianRatioPhi.monotone.map_max]
  rw [hconv_iff]
  let ψ : ℝ → ℝ := fun t ↦ millsRatio (-t) + (1 - β) * t
  have hψ_sm : StrictMono ψ := by
    refine strictMono_of_hasDerivAt_pos (f' := fun t ↦ deriv gaussianRatioPhi t + (1 - β))
      (fun t ↦ ?_) (fun t ↦ ?_)
    · rw [show ψ = fun u ↦ gaussianRatioPhi u + (1 - β) * u from
        funext fun u ↦ by simp [ψ]]
      exact ((hasDerivAt_gaussianRatioPhi t).congr_deriv (by
        rw [deriv_gaussianRatioPhi, gaussianRatioPhi_eq_millsRatio])).add
        ((hasDerivAt_id t).const_mul (1 - β) |>.congr_deriv (by ring))
    · linarith [deriv_gaussianRatioPhi_pos t]
  have hy_sub (y : ℝ) : y - g y = (1 - β) * (y - μY) - γc * μM := by
    rw [hg_eq]; ring
  have hzM_eq : ψ zM = γc * μM / σY := by
    have h1 : effCDF f yM / f yM + yM - g yM =
        σY * (ψ zM - γc * μM / σY) := by
      rw [hf_eq, effCDF_div_gaussianPDFReal μY hvY yM, hσY_eq, add_sub_assoc, hy_sub yM]
      dsimp only [ψ, zM]
      field_simp [hσY_pos.ne']
      ring
    rw [hyM_root] at h1
    linarith [(mul_eq_zero.mp h1.symm).resolve_left hσY_pos.ne']
  have hzP_eq : ψ (-zP) = -(γc * μM / σY) := by
    have h1 : -(effSurvival f yP / f yP) + yP - g yP =
        -σY * (ψ (-zP) + γc * μM / σY) := by
      rw [hf_eq, effSurvival_div_gaussianPDFReal μY hvY yP, hσY_eq, add_sub_assoc, hy_sub yP]
      dsimp only [ψ, zP]
      rw [neg_neg]
      field_simp [hσY_pos.ne']
      ring
    rw [hyP_root] at h1
    linarith [(mul_eq_zero.mp h1.symm).resolve_left (neg_ne_zero.mpr hσY_pos.ne')]
  let c := γc * |μM| / σY
  have hc_nn : 0 ≤ c := by positivity
  have hc_abs : c = |γc * μM / σY| := by
    dsimp only [c]
    rw [abs_div, abs_mul, abs_of_pos hγc, abs_of_pos hσY_pos]
  have hzMax_eq : ψ zMax = c := by
    dsimp only [zMax]
    rw [hψ_sm.monotone.map_max, hzM_eq, hzP_eq, hc_abs, abs_eq_max_neg]
  have hc_sq : c ^ 2 = γc ^ 2 * μM ^ 2 / ((vS : ℝ) + γc ^ 2 * (vM : ℝ)) := by
    dsimp only [c]
    rw [div_pow, mul_pow, sq_abs, Real.sq_sqrt (hvY_coe ▸ hvY_pos.le)]
  have hpi_iff : c < Real.sqrt (Real.pi / 2) ↔
      γc ^ 2 * μM ^ 2 / ((vS : ℝ) + γc ^ 2 * (vM : ℝ)) < Real.pi / 2 := by
    rw [← hc_sq]
    constructor
    · intro h
      have hsq := pow_lt_pow_left₀ h hc_nn two_ne_zero
      rwa [Real.sq_sqrt (by positivity)] at hsq
    · intro h
      exact Real.lt_sqrt_of_sq_lt h
  have hψ0 : ψ 0 = Real.sqrt (Real.pi / 2) := by
    simp [ψ]
  obtain ⟨zStar, hzStar_neg, hzStar_eq⟩ : ∃ z < 0, deriv gaussianRatioPhi z = β := by
    obtain ⟨M₀, hM₀_lt⟩ := (tendsto_deriv_gaussianRatioPhi_atBot.eventually
      (eventually_lt_nhds hβ.1)).exists
    have hM₀_neg : M₀ < 0 := by
      by_contra! hge
      have := strictMono_deriv_gaussianRatioPhi.monotone hge
      rw [deriv_gaussianRatioPhi_zero] at this
      linarith
    obtain ⟨z, hz_mem, hz⟩ := intermediate_value_Icc hM₀_neg.le
      continuous_deriv_gaussianRatioPhi.continuousOn
      ⟨hM₀_lt.le, deriv_gaussianRatioPhi_zero ▸ hβ.2.le⟩
    have hz_ne : z ≠ 0 := by
      intro rfl
      rw [deriv_gaussianRatioPhi_zero] at hz
      linarith
    exact ⟨z, lt_of_le_of_ne hz_mem.2 hz_ne, hz⟩
  let b := c / (1 - β)
  have hzMon_eq : zMon γc μM σY β = b / 2 - Real.sqrt (b ^ 2 / 4 + 1) := by
    rw [zMon_def]
    dsimp only [b, c]
    have hrad : γc ^ 2 * μM ^ 2 / (4 * (1 - β) ^ 2 * σY ^ 2) + 1 =
        (γc * |μM| / σY / (1 - β)) ^ 2 / 4 + 1 := by
      rw [← sq_abs μM]
      field_simp [h1β.ne', hσY_pos.ne']
    rw [hrad]
    congr 1
    field_simp [h1β.ne', hσY_pos.ne']
  have hzStar_mills : millsRatio (-zStar) = -(1 - β) / zStar := by
    have h1 := hzStar_eq
    rw [deriv_gaussianRatioPhi] at h1
    rw [eq_div_iff hzStar_neg.ne]
    linarith
  have hψ_zStar : ψ zStar - c = ((1 - β) / (-zStar)) * (-(zStar ^ 2 - b * zStar - 1)) := by
    dsimp only [ψ]
    rw [hzStar_mills]
    dsimp only [b]
    field_simp [hzStar_neg.ne, h1β.ne']
    ring
  have hneg_pos : 0 < (1 - β) / (-zStar) := div_pos h1β (neg_pos.mpr hzStar_neg)
  constructor
  · intro h
    have hzMax_neg : zMax < 0 := by
      by_contra! hge
      have := strictMono_deriv_gaussianRatioPhi.monotone hge
      rw [deriv_gaussianRatioPhi_zero] at this
      linarith
    have hc_lt : c < Real.sqrt (Real.pi / 2) := by
      rw [← hzMax_eq, ← hψ0]
      exact hψ_sm hzMax_neg
    refine ⟨hpi_iff.mp hc_lt, ?_⟩
    have hzMax_le : zMax ≤ zStar :=
      strictMono_deriv_gaussianRatioPhi.le_iff_le.mp (h.trans hzStar_eq.symm.le)
    have hψ_le : c ≤ ψ zStar := hzMax_eq ▸ hψ_sm.monotone hzMax_le
    have hquad_le : zStar ^ 2 - b * zStar - 1 ≤ 0 := by
      have h0 : 0 ≤ ((1 - β) / (-zStar)) * (-(zStar ^ 2 - b * zStar - 1)) := by
        linarith [hψ_zStar]
      linarith [nonneg_of_mul_nonneg_right h0 hneg_pos]
    have hzMon_le : zMon γc μM σY β ≤ zStar :=
      hzMon_eq ▸ (zMon_quadratic_neg hzStar_neg).mp hquad_le
    have hdm := (strictMono_deriv_gaussianRatioPhi.monotone hzMon_le).trans hzStar_eq.le
    rwa [deriv_gaussianRatioPhi] at hdm
  · rintro ⟨_, hmon⟩
    rw [← deriv_gaussianRatioPhi] at hmon
    have hzMon_le : zMon γc μM σY β ≤ zStar :=
      strictMono_deriv_gaussianRatioPhi.le_iff_le.mp (hmon.trans hzStar_eq.symm.le)
    have hquad_le : zStar ^ 2 - b * zStar - 1 ≤ 0 :=
      (zMon_quadratic_neg hzStar_neg).mpr (hzMon_eq ▸ hzMon_le)
    have hψ_le : c ≤ ψ zStar := by
      have h0 : 0 ≤ ((1 - β) / (-zStar)) * (-(zStar ^ 2 - b * zStar - 1)) :=
        mul_nonneg hneg_pos.le (by linarith)
      linarith [hψ_zStar]
    have hzMax_le : zMax ≤ zStar := hψ_sm.le_iff_le.mp (hzMax_eq ▸ hψ_le)
    exact (strictMono_deriv_gaussianRatioPhi.monotone hzMax_le).trans hzStar_eq.le

/-- **Remark 2.13 (`\label{rem:normal2}`, strict convexity, `July26.tex:816`)**:
for Gaussian primitives with `γd = 0`, convexity of `monSchedule` is equivalent to strict
convexity and to `\eqref{eq:rem:mon:beta est}`. -/
theorem rem_normal2_gaussian_strictConvex_iff {γc : ℝ} (hγc : 0 < γc) (μM μS : ℝ) {vM vS : ℝ≥0}
    (hvM : vM ≠ 0) (hvS : vS ≠ 0) :
    let f := effDensity (gaussianPDFReal μM vM) (gaussianPDFReal μS vS) γc
    let g := condMean (gaussianPDFReal μM vM) (gaussianPDFReal μS vS) γc
    let σY := Real.sqrt ((vS : ℝ) + γc ^ 2 * (vM : ℝ))
    let β := (vS : ℝ) / ((vS : ℝ) + γc ^ 2 * (vM : ℝ))
    StrictConvexOn ℝ Set.univ (monSchedule γc 0 f g) ↔
      γc ^ 2 * μM ^ 2 / ((vS : ℝ) + γc ^ 2 * (vM : ℝ)) < Real.pi / 2 ∧
        1 + zMon γc μM σY β * millsRatio (-zMon γc μM σY β) ≤ β := by
  intro f g σY β
  constructor
  · intro h
    exact (rem_normal2_gaussian_iff hγc μM μS hvM hvS).mp h.convexOn
  · intro hrhs
    have hconv := (rem_normal2_gaussian_iff hγc μM μS hvM hvS).mpr hrhs
    let vY : ℝ≥0 := vS + ⟨γc ^ 2, sq_nonneg γc⟩ * vM
    have hvY : vY ≠ 0 := effVariance_gaussian_ne_zero hvS γc
    have hσY_pos : 0 < σY :=
      Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvY))
    have hσY_eq : Real.sqrt (vY : ℝ) = σY := rfl
    let μY := μS - γc * μM
    have hf_eq : f = gaussianPDFReal μY vY := funext (effDensity_gaussian μM μS hvM hvS γc)
    have hgd : ∀ y : ℝ, deriv g y = β := deriv_condMean_gaussian μM μS hvM hvS
    obtain ⟨ε, S, M, μ, _, _, _, _, _, _, _, _, _, hAss⟩ :=
      exists_assType_gaussian_witness μM μS hvM hvS
    have hGOli : AssGOli g := assGOli_condMean_gaussian μM μS hvM hvS hγc.ne'
    have hG : AssG g := assG_of_assType hAss hγc
    have hMon : AssMon f g := assMon_of_assType_assGOli hAss hγc hGOli
    have hf_cd : ContDiff ℝ 1 f := hf_eq ▸ TauCeti.Probability.contDiff_gaussianPDFReal μY vY
    obtain ⟨hL, hR⟩ := (monSchedule_convex_iff hγc le_rfl hG hMon hf_cd).mp hconv
    refine monSchedule_strictConvex_of_lt hγc le_rfl hG hMon hf_cd (fun y hy ↦ ?_) (fun y hy ↦ ?_)
    · let m := (y + sInf {u : ℝ | effCDF f u / f u + u - g u = 0}) / 2
      have hym : y < m := by dsimp [m]; linarith
      have hm_lt : m < sInf {u : ℝ | effCDF f u / f u + u - g u = 0} := by
        dsimp [m]; linarith
      have hdm := hL m hm_lt
      have hinc : deriv (fun u ↦ effCDF f u / f u) y < deriv (fun u ↦ effCDF f u / f u) m := by
        rw [hf_eq, deriv_effCDF_div_gaussianPDFReal_eq μY hvY y,
          deriv_effCDF_div_gaussianPDFReal_eq μY hvY m, hσY_eq]
        exact strictMono_deriv_gaussianRatioPhi
          ((div_lt_div_iff_of_pos_right hσY_pos).mpr (sub_lt_sub_right hym μY))
      rw [hgd m] at hdm
      rw [hgd y]
      linarith [zero_div γc]
    · let m := (sSup {u : ℝ | -(effSurvival f u / f u) + u - g u = 0} + y) / 2
      have hmy : m < y := by dsimp [m]; linarith
      have hm_gt : sSup {u : ℝ | -(effSurvival f u / f u) + u - g u = 0} < m := by
        dsimp [m]; linarith
      have hdm := hR m hm_gt
      have hinc : deriv (fun u ↦ -(effSurvival f u / f u)) y <
          deriv (fun u ↦ -(effSurvival f u / f u)) m := by
        rw [hf_eq, deriv_neg_effSurvival_div_gaussianPDFReal_eq μY hvY y,
          deriv_neg_effSurvival_div_gaussianPDFReal_eq μY hvY m, hσY_eq]
        exact strictMono_deriv_gaussianRatioPhi
          (neg_lt_neg ((div_lt_div_iff_of_pos_right hσY_pos).mpr (sub_lt_sub_right hmy μY)))
      rw [hgd m] at hdm
      rw [hgd y]
      linarith [zero_div γc]

/-- **Remark 2.13, centered Back–Baruch specialization (`μM = 0`, `July26.tex:348-351`)**:
for centered Gaussian inventories (`μM = 0`) and `γd = 0`, `monSchedule` is convex on `ℝ` iff
`β ≥ 1 - millsRatio 1` (since `millsRatio 1 = (Φ / φ)(-1)`). -/
theorem rem_normal2_gaussian_centered_iff {γc : ℝ} (hγc : 0 < γc) (μS : ℝ) {vM vS : ℝ≥0}
    (hvM : vM ≠ 0) (hvS : vS ≠ 0) :
    let f := effDensity (gaussianPDFReal 0 vM) (gaussianPDFReal μS vS) γc
    let g := condMean (gaussianPDFReal 0 vM) (gaussianPDFReal μS vS) γc
    let β := (vS : ℝ) / ((vS : ℝ) + γc ^ 2 * (vM : ℝ))
    ConvexOn ℝ Set.univ (monSchedule γc 0 f g) ↔ 1 - millsRatio 1 ≤ β := by
  intro f g β
  have h := rem_normal2_gaussian_iff hγc 0 μS hvM hvS
  dsimp only at h
  rw [h]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
    zMon_centered, neg_neg, neg_mul, one_mul, half_pos Real.pi_pos, true_and]
  rw [sub_eq_add_neg]

end Remark213Gaussian

section Remark220Main

/-- Threshold point `z_oli(β) = -((1 - β) / (2β - 1)) * (γc * |μM| / σY)` from Remark 2.20
(`July26.tex:456`). -/
noncomputable def zOli (γc μM σY β : ℝ) : ℝ :=
  -((1 - β) / (2 * β - 1)) * (γc * |μM| / σY)

/-- Defining formula for `zOli`. -/
theorem zOli_def (γc μM σY β : ℝ) :
    zOli γc μM σY β = -((1 - β) / (2 * β - 1)) * (γc * |μM| / σY) := by
  rfl

/-- Centered specialization `zOli γc 0 σY β = 0` (`July26.tex:458`). -/
@[simp]
theorem zOli_centered (γc σY β : ℝ) : zOli γc 0 σY β = 0 := by
  simp [zOli_def]

private lemma oliGauss_zOli_bound {β c z : ℝ} (hβ_half : 1 / 2 < β) (hβ_lt : β < 1)
    (hc_nn : 0 ≤ c)
    (hbeta : 1 / 2 + 1 / 2 * millsRatio ((1 - β) / (2 * β - 1) * c) * c ≤ β)
    (hroot : β / millsRatio (-z) + z ≤ c) :
    z ≤ -((1 - β) / (2 * β - 1)) * c ∧ 1 + z * millsRatio (-z) ≤ β := by
  let z₀ := -((1 - β) / (2 * β - 1)) * c
  have h2β : 0 < 2 * β - 1 := by linarith
  have h1β : 0 < 1 - β := sub_pos.mpr hβ_lt
  have hβ_pos : 0 < β := by linarith
  have hz₀_eq : -z₀ = (1 - β) / (2 * β - 1) * c := by dsimp only [z₀]; ring
  have hz₀_np : z₀ ≤ 0 := by
    dsimp only [z₀]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg h1β.le h2β.le)) hc_nn
  have hfrac : (1 - β) / (2 * β - 1) + 1 = β / (2 * β - 1) := by
    rw [div_add_one h2β.ne']
    congr 1; ring
  have hcz₀ : c - z₀ = β / (2 * β - 1) * c := by
    dsimp only [z₀]
    calc
      c - -((1 - β) / (2 * β - 1)) * c = ((1 - β) / (2 * β - 1) + 1) * c := by ring
      _ = β / (2 * β - 1) * c := by rw [hfrac]
  let η : ℝ → ℝ := fun w ↦ β / millsRatio (-w) + w
  have hη_sm : StrictMono η := by
    refine strictMono_of_hasDerivAt_pos (f' := fun w ↦ 1 + β * logGaussianQSecondDeriv (-w))
      (fun w ↦ ?_) (fun w ↦ ?_)
    · have heq : η = fun u ↦ β * (-logGaussianQDeriv (-u)) + u := funext fun u ↦ by
        simp only [η, logGaussianQDeriv_eq_neg_inv_millsRatio, neg_neg, div_eq_mul_inv]
      rw [heq]
      exact ((((hasDerivAt_logGaussianQDeriv (-w)).comp w (hasDerivAt_id w).neg).fun_neg.const_mul
        β).add (hasDerivAt_id w)).congr_deriv (by ring)
    · have hq := neg_one_lt_logGaussianQSecondDeriv (-w)
      nlinarith
  have hc_le_η : c ≤ η z₀ := by
    dsimp only [η]
    rw [← sub_le_iff_le_add]
    have hm_pos := millsRatio_pos (-z₀)
    rw [le_div_iff₀ hm_pos]
    rcases eq_or_lt_of_le hc_nn with rfl | hc_pos
    · simp only [sub_zero, z₀, mul_zero, neg_zero, zero_mul]
      exact hβ_pos.le
    · rw [hcz₀, hz₀_eq]
      have hm_mul : millsRatio ((1 - β) / (2 * β - 1) * c) * c ≤ 2 * β - 1 := by linarith
      calc
        β / (2 * β - 1) * c * millsRatio ((1 - β) / (2 * β - 1) * c)
            = β / (2 * β - 1) * (millsRatio ((1 - β) / (2 * β - 1) * c) * c) := by ring
        _ ≤ β / (2 * β - 1) * (2 * β - 1) :=
            mul_le_mul_of_nonneg_left hm_mul (div_nonneg hβ_pos.le h2β.le)
        _ = β := div_mul_cancel₀ β h2β.ne'
  have hz_le : z ≤ z₀ := hη_sm.le_iff_le.mp (hroot.trans hc_le_η)
  refine ⟨hz_le, ?_⟩
  have hz_np : z ≤ 0 := hz_le.trans hz₀_np
  have hm_pos := millsRatio_pos (-z)
  have hcz_pos : 0 < c - z := by
    have := div_pos hβ_pos hm_pos
    linarith
  have hm_ge : β / (c - z) ≤ millsRatio (-z) := by
    rw [div_le_iff₀ hcz_pos]
    have h1 := (div_le_iff₀ hm_pos).mp (show β / millsRatio (-z) ≤ c - z by linarith)
    linarith
  have hmul_le : z * millsRatio (-z) ≤ β * z / (c - z) := by
    have := mul_le_mul_of_nonpos_left hm_ge hz_np
    linarith [show z * (β / (c - z)) = β * z / (c - z) by ring]
  have hid : 1 + β * z / (c - z) = 1 - β + β * c / (c - z) := by
    field_simp [hcz_pos.ne']; ring
  have hfin : 1 - β + β * c / (c - z) ≤ β := by
    rcases eq_or_lt_of_le hc_nn with rfl | hc_pos
    · simp; linarith
    · have hcz₀_pos : 0 < c - z₀ := by
        rw [hcz₀]
        positivity
      have hdiv_le : β * c / (c - z) ≤ β * c / (c - z₀) :=
        div_le_div_of_nonneg_left (by positivity) hcz₀_pos (by linarith)
      have hval : 1 - β + β * c / (c - z₀) = β := by
        rw [hcz₀]
        have hquo : β * c / (β / (2 * β - 1) * c) = 2 * β - 1 := by
          rw [div_eq_iff (mul_pos (div_pos hβ_pos h2β) hc_pos).ne']
          calc
            β * c = (2 * β - 1) * (β / (2 * β - 1)) * c := by rw [mul_div_cancel₀ _ h2β.ne']
            _ = (2 * β - 1) * (β / (2 * β - 1) * c) := by ring
        linarith
      linarith
  linarith

/-- The Remark 2.20 slope condition (`\eqref{eq:rem:dealer:oli:norm:est}`) automatically implies
the first condition `γc^2 * μM^2 / (vS + γc^2 * vM) < π / 2` (`c < 1`). -/
theorem rem_normaoli_lt_pi_div_two {γc : ℝ} (hγc : 0 < γc) (μM : ℝ) {vM vS : ℝ≥0}
    (hvM : vM ≠ 0) (hvS : vS ≠ 0)
    (hhalf : (1 / 2 : ℝ) < (vS : ℝ) / ((vS : ℝ) + γc ^ 2 * (vM : ℝ)))
    (hbeta :
      let σY := Real.sqrt ((vS : ℝ) + γc ^ 2 * (vM : ℝ))
      let β := (vS : ℝ) / ((vS : ℝ) + γc ^ 2 * (vM : ℝ))
      1 / 2 + 1 / 2 * millsRatio (-zOli γc μM σY β) * (γc * |μM| / σY) ≤ β) :
    γc ^ 2 * μM ^ 2 / ((vS : ℝ) + γc ^ 2 * (vM : ℝ)) < Real.pi / 2 := by
  let vY := (vS : ℝ) + γc ^ 2 * (vM : ℝ)
  let σY := Real.sqrt vY
  let β := (vS : ℝ) / vY
  let c := γc * |μM| / σY
  have hvY_pos : 0 < vY :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (effVariance_gaussian_ne_zero hvS γc))
  have hσY_pos : 0 < σY := Real.sqrt_pos.mpr hvY_pos
  have hc_nn : 0 ≤ c := by positivity
  have hc_lt_one : c < 1 := by
    rcases eq_or_lt_of_le hc_nn with h0 | hc_pos
    · linarith
    · have hβ := condMean_gaussian_slope_mem_Ioo hvM hvS hγc.ne'
      change 0 < β ∧ β < 1 at hβ
      have h2β : 0 < 2 * β - 1 := by linarith
      let t := ((1 - β) / (2 * β - 1)) * c
      have ht_pos : 0 < t := mul_pos (div_pos (sub_pos.mpr hβ.2) h2β) hc_pos
      have hz_eq : -zOli γc μM σY β = t := by
        rw [zOli_def]; dsimp only [t, c]; ring
      change 1 / 2 + 1 / 2 * millsRatio (-zOli γc μM σY β) * c ≤ β at hbeta
      rw [hz_eq] at hbeta
      have hcm : c * millsRatio t ≤ 2 * β - 1 := by linarith
      have htm : t * millsRatio t ≤ 1 - β := by
        have h1 := mul_le_mul_of_nonneg_left hcm (div_pos (sub_pos.mpr hβ.2) h2β).le
        rw [show ((1 - β) / (2 * β - 1)) * (c * millsRatio t) = t * millsRatio t by ring,
          div_mul_cancel₀ (1 - β) h2β.ne'] at h1
        exact h1
      have hsum_le : (c + 2 * t) * millsRatio t ≤ 1 := by linarith
      have hsqrt_le : Real.sqrt (t ^ 2 + 4) ≤ t + 2 :=
        Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
      have hbirn : 1 / (t + 1) < millsRatio t := by
        have h1 : 1 / (t + 1) ≤ 2 / (Real.sqrt (t ^ 2 + 4) + t) := by
          rw [div_le_div_iff₀ (by linarith) (by positivity)]
          linarith
        exact h1.trans_lt (two_div_sqrt_add_lt_millsRatio t)
      have hct_lt : (c + 2 * t) / (t + 1) < 1 := by
        rw [div_eq_mul_one_div]
        exact (mul_lt_mul_of_pos_left hbirn (by positivity)).trans_le hsum_le
      have hlt : c + 2 * t < t + 1 := (div_lt_one (by linarith)).mp hct_lt
      linarith
  have hpi_gt : 1 < Real.pi / 2 := by
    have h0 := two_div_sqrt_add_lt_millsRatio 0
    rw [millsRatio_zero, zero_pow two_ne_zero, zero_add, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq zero_le_two, add_zero, div_self two_ne_zero] at h0
    have hsq := pow_lt_pow_left₀ h0 zero_le_one two_ne_zero
    rwa [one_pow, Real.sq_sqrt (by positivity)] at hsq
  have hcsq : c ^ 2 = γc ^ 2 * μM ^ 2 / vY := by
    dsimp only [c, σY]
    rw [div_pow, mul_pow, sq_abs, Real.sq_sqrt hvY_pos.le]
  rw [← hcsq]
  have h1 : c ^ 2 < 1 := by nlinarith
  exact h1.trans hpi_gt

/-- **Remark 2.20 (`\label{rem:normaoli}`, `\label{eq:rem:dealer:oli:norm:est}`, repaired)**:
under Gaussian primitives with `γd = 0`, `β > 1/2`, and
`β ≥ 1/2 + 1/2 * (Φ/φ)(z_oli(β)) * (γc * |μM| / σY)`, every solution `p` to the oligopoly ODE
satisfies Assumption `\ref{ass:f:oli}` (`AssFOli`). -/
theorem rem_normaoli_assFOli {K : ℕ} (hK : 2 ≤ K) {γc : ℝ} (hγc : 0 < γc) (μM μS : ℝ)
    {vM vS : ℝ≥0} (hvM : vM ≠ 0) (hvS : vS ≠ 0)
    (hhalf : (1 / 2 : ℝ) < (vS : ℝ) / ((vS : ℝ) + γc ^ 2 * (vM : ℝ)))
    (hbeta :
      let σY := Real.sqrt ((vS : ℝ) + γc ^ 2 * (vM : ℝ))
      let β := (vS : ℝ) / ((vS : ℝ) + γc ^ 2 * (vM : ℝ))
      1 / 2 + 1 / 2 * millsRatio (-zOli γc μM σY β) * (γc * |μM| / σY) ≤ β)
    {p : ℝ → ℝ}
    (hp : IsOligopolyODESol K γc 0 (effDensity (gaussianPDFReal μM vM) (gaussianPDFReal μS vS) γc)
      (condMean (gaussianPDFReal μM vM) (gaussianPDFReal μS vS) γc) p) :
    AssFOli γc 0 (effDensity (gaussianPDFReal μM vM) (gaussianPDFReal μS vS) γc)
      (condMean (gaussianPDFReal μM vM) (gaussianPDFReal μS vS) γc) p := by
  let f := effDensity (gaussianPDFReal μM vM) (gaussianPDFReal μS vS) γc
  let g := condMean (gaussianPDFReal μM vM) (gaussianPDFReal μS vS) γc
  let vY' : ℝ≥0 := vS + ⟨γc ^ 2, sq_nonneg γc⟩ * vM
  have hvY' : vY' ≠ 0 := effVariance_gaussian_ne_zero hvS γc
  let vY : ℝ := (vS : ℝ) + γc ^ 2 * (vM : ℝ)
  let σY : ℝ := Real.sqrt vY
  let β : ℝ := (vS : ℝ) / vY
  let μY : ℝ := μS - γc * μM
  have hσY_pos : 0 < σY :=
    Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvY'))
  have hσY_eq : Real.sqrt (vY' : ℝ) = σY := rfl
  have hβ := condMean_gaussian_slope_mem_Ioo hvM hvS hγc.ne'
  change 0 < β ∧ β < 1 at hβ
  have hf_eq : f = gaussianPDFReal μY vY' := funext (effDensity_gaussian μM μS hvM hvS γc)
  have hgd : ∀ y : ℝ, deriv g y = β := deriv_condMean_gaussian μM μS hvM hvS
  obtain ⟨p0M, p0P, hp0M, hp0P, hp0M_le, hp0P_ge⟩ :=
    oliGauss_odeSol_bounds hK hγc μM μS hvM hvS hp
  let yM := Function.invFun (oliGaussAuxMinus γc μM μS vM vS) 0
  let yP := Function.invFun (oliGaussAuxPlus γc μM μS vM vS) 0
  have hyM_root : oliGaussAuxMinus γc μM μS vM vS yM = 0 :=
    oliGaussAuxMinus_zero_invFun hγc μM μS hvM hvS
  have hyP_root : oliGaussAuxPlus γc μM μS vM vS yP = 0 :=
    (oliGaussAuxPlus_zero_invFun hγc μM μS hvM hvS).1
  let c := γc * |μM| / σY
  have hc_nn : 0 ≤ c := by positivity
  have hbeta' : 1 / 2 + 1 / 2 * millsRatio ((1 - β) / (2 * β - 1) * c) * c ≤ β := by
    dsimp only [c, σY, β, vY] at hbeta ⊢
    rw [zOli_def] at hbeta
    simpa only [neg_mul, neg_neg] using hbeta
  let zM := (yM - μY) / σY
  let zP := (yP - μY) / σY
  have hzM_root : β / millsRatio (-zM) + zM ≤ c := by
    have h1 := oliGaussAuxMinus_eq_scaled (γc := γc) μM μS hvM hvS yM
    rw [hyM_root] at h1
    have h2 : β / millsRatio (-zM) + zM - γc * μM / σY = 0 :=
      (mul_eq_zero.mp h1.symm).resolve_left hσY_pos.ne'
    have hle : γc * μM / σY ≤ c := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_abs_self μM) hγc.le) hσY_pos.le
    linarith
  have hzP_root : β / millsRatio (-(-zP)) + (-zP) ≤ c := by
    have h1 := oliGaussAuxPlus_eq_scaled (γc := γc) μM μS hvM hvS yP
    rw [hyP_root] at h1
    have h2 : -β / millsRatio zP + zP - γc * μM / σY = 0 :=
      (mul_eq_zero.mp h1.symm).resolve_left hσY_pos.ne'
    rw [neg_div] at h2
    have hle : -(γc * μM / σY) ≤ c := by
      rw [← neg_div, ← mul_neg]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (neg_le_abs μM) hγc.le) hσY_pos.le
    rw [neg_neg]
    linarith
  have hzM_hd : deriv gaussianRatioPhi zM ≤ β := by
    rw [deriv_gaussianRatioPhi]
    exact (oliGauss_zOli_bound hhalf hβ.2 hc_nn hbeta' hzM_root).2
  have hzP_hd : deriv gaussianRatioPhi (-zP) ≤ β := by
    rw [deriv_gaussianRatioPhi, neg_neg]
    simpa only [neg_neg] using (oliGauss_zOli_bound hhalf hβ.2 hc_nn hbeta' hzP_root).2
  rw [assFOli_def, hp0M.limUnder_eq, hp0P.limUnder_eq, zero_div]
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · change deriv (fun u ↦ effCDF f u / f u) y - deriv g y ≤ 0
    rw [hf_eq, deriv_effCDF_div_gaussianPDFReal_eq μY hvY' y, hgd y, hσY_eq]
    have hzy : (y - μY) / σY ≤ zM :=
      div_le_div_of_nonneg_right (sub_le_sub_right (hy.trans hp0M_le) μY) hσY_pos.le
    have hdm := strictMono_deriv_gaussianRatioPhi.monotone hzy
    linarith
  · change deriv (fun u ↦ -(effSurvival f u / f u)) y - deriv g y ≤ 0
    rw [hf_eq, deriv_neg_effSurvival_div_gaussianPDFReal_eq μY hvY' y, hgd y, hσY_eq]
    have hzy : -((y - μY) / σY) ≤ -zP :=
      neg_le_neg (div_le_div_of_nonneg_right (sub_le_sub_right (hp0P_ge.trans hy) μY) hσY_pos.le)
    have hdm := strictMono_deriv_gaussianRatioPhi.monotone hzy
    linarith

/-- **Remark 2.20 (`\label{rem:normaoli}`, equilibrium existence and uniqueness, repaired)**:
under Gaussian primitives (`AssType`) with `K ≥ 2`, `γd = 0`, `β > 1/2`, and
`β ≥ 1/2 + 1/2 * (Φ/φ)(z_oli(β)) * (γc * |μM| / σY)`, there exists a unique symmetric Nash
equilibrium `P_*(n) = ∫_0^n p(x) dx`. -/
theorem rem_normaoli_equilibrium {Ω : Type*} [MeasurableSpace Ω] {ε S M : Ω → ℝ}
    {μ : Measure Ω} {K : ℕ} (hK : 2 ≤ K) {γc : ℝ} (hγc : 0 < γc) (μM μS : ℝ)
    {vM vS : ℝ≥0} (hvM : vM ≠ 0) (hvS : vS ≠ 0)
    (htype : AssType (gaussianPDFReal μM vM) (gaussianPDFReal μS vS) ε S M μ)
    (hhalf : (1 / 2 : ℝ) < (vS : ℝ) / ((vS : ℝ) + γc ^ 2 * (vM : ℝ)))
    (hbeta :
      let σY := Real.sqrt ((vS : ℝ) + γc ^ 2 * (vM : ℝ))
      let β := (vS : ℝ) / ((vS : ℝ) + γc ^ 2 * (vM : ℝ))
      1 / 2 + 1 / 2 * millsRatio (-zOli γc μM σY β) * (γc * |μM| / σY) ≤ β) :
    let f := effDensity (gaussianPDFReal μM vM) (gaussianPDFReal μS vS) γc
    let g := condMean (gaussianPDFReal μM vM) (gaussianPDFReal μS vS) γc
    ∃ p : ℝ → ℝ, IsOligopolyODESol K γc 0 f g p ∧
      (∀ q : ℝ → ℝ, IsOligopolyODESol K γc 0 f g q → Set.EqOn q p ({0}ᶜ)) ∧
      AssFOli γc 0 f g p ∧
      let Pstar : ℝ → ℝ := fun n ↦ ∫ x in (0 : ℝ)..n, p x
      IsSymmetricNashEquilibrium K γc 0 f g Pstar ∧
        (∀ Q : ℝ → ℝ, IsSymmetricNashEquilibrium K γc 0 f g Q → Q = Pstar) ∧
        ∀ n ≠ 0, deriv Pstar n = p n := by
  have hGOli := assGOli_condMean_gaussian μM μS hvM hvS hγc.ne'
  obtain ⟨p, hp_sol, hp_uniq, hNE, huniq, hd⟩ :=
    thm_oli_ex_of_assType hK hγc le_rfl htype hGOli fun _ hp ↦
      rem_normaoli_assFOli hK hγc μM μS hvM hvS hhalf hbeta hp
  exact ⟨p, hp_sol, hp_uniq, rem_normaoli_assFOli hK hγc μM μS hvM hvS hhalf hbeta hp_sol,
    hNE, huniq, hd⟩

end Remark220Main

section CenteredNonVacuity

/-- **Remark 2.20, centered Gaussian specialization (`μM = 0`, `β ≥ 1/2`, `July26.tex:458`)**:
for centered Gaussian inventories (`μM = 0`), `γd = 0`, and `β ≥ 1/2` (including the boundary
`β = 1/2` directly without a limiting argument), every oligopoly ODE solution satisfies
`AssFOli`. -/
theorem rem_normaoli_centered_assFOli {K : ℕ} (hK : 2 ≤ K) {γc : ℝ} (hγc : 0 < γc) (μS : ℝ)
    {vM vS : ℝ≥0} (hvM : vM ≠ 0) (hvS : vS ≠ 0)
    (hhalf : (1 / 2 : ℝ) ≤ (vS : ℝ) / ((vS : ℝ) + γc ^ 2 * (vM : ℝ)))
    {p : ℝ → ℝ}
    (hp : IsOligopolyODESol K γc 0 (effDensity (gaussianPDFReal 0 vM) (gaussianPDFReal μS vS) γc)
      (condMean (gaussianPDFReal 0 vM) (gaussianPDFReal μS vS) γc) p) :
    AssFOli γc 0 (effDensity (gaussianPDFReal 0 vM) (gaussianPDFReal μS vS) γc)
      (condMean (gaussianPDFReal 0 vM) (gaussianPDFReal μS vS) γc) p := by
  let f := effDensity (gaussianPDFReal 0 vM) (gaussianPDFReal μS vS) γc
  let g := condMean (gaussianPDFReal 0 vM) (gaussianPDFReal μS vS) γc
  let vY' : ℝ≥0 := vS + ⟨γc ^ 2, sq_nonneg γc⟩ * vM
  have hvY' : vY' ≠ 0 := effVariance_gaussian_ne_zero hvS γc
  let vY : ℝ := (vS : ℝ) + γc ^ 2 * (vM : ℝ)
  let σY : ℝ := Real.sqrt vY
  let β : ℝ := (vS : ℝ) / vY
  have hσY_pos : 0 < σY := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvY'))
  have hσY_eq : Real.sqrt (vY' : ℝ) = σY := rfl
  have hβ := condMean_gaussian_slope_mem_Ioo hvM hvS hγc.ne'
  change 0 < β ∧ β < 1 at hβ
  have hf_eq : f = gaussianPDFReal μS vY' := by
    simpa only [mul_zero, sub_zero] using funext (effDensity_gaussian 0 μS hvM hvS γc)
  have hgd : ∀ y : ℝ, deriv g y = β := deriv_condMean_gaussian 0 μS hvM hvS
  obtain ⟨p0M, p0P, hp0M, hp0P, hp0M_le, hp0P_ge⟩ :=
    oliGauss_odeSol_bounds hK hγc 0 μS hvM hvS hp
  let yM := Function.invFun (oliGaussAuxMinus γc 0 μS vM vS) 0
  let yP := Function.invFun (oliGaussAuxPlus γc 0 μS vM vS) 0
  have hyM_root : oliGaussAuxMinus γc 0 μS vM vS yM = 0 :=
    oliGaussAuxMinus_zero_invFun hγc 0 μS hvM hvS
  have hyP_root : oliGaussAuxPlus γc 0 μS vM vS yP = 0 :=
    (oliGaussAuxPlus_zero_invFun hγc 0 μS hvM hvS).1
  let zM := (yM - μS) / σY
  let zP := (yP - μS) / σY
  have hzM_val : 1 + zM * millsRatio (-zM) = 1 - β := by
    have h1 := oliGaussAuxMinus_eq_scaled (γc := γc) 0 μS hvM hvS yM
    dsimp only at h1
    rw [hyM_root, mul_zero, sub_zero, zero_div, sub_zero] at h1
    have h2 : β / millsRatio (-zM) + zM = 0 := (mul_eq_zero.mp h1.symm).resolve_left hσY_pos.ne'
    have hm_ne : millsRatio (-zM) ≠ 0 := millsRatio_ne_zero (-zM)
    have h3 : zM * millsRatio (-zM) = -β := by
      rw [add_eq_zero_iff_eq_neg] at h2
      field_simp [hm_ne] at h2 ⊢
      linarith
    linarith
  have hzP_val : 1 + (-zP) * millsRatio zP = 1 - β := by
    have h1 := oliGaussAuxPlus_eq_scaled (γc := γc) 0 μS hvM hvS yP
    dsimp only at h1
    rw [hyP_root, mul_zero, sub_zero, zero_div, sub_zero] at h1
    have h2 : -β / millsRatio zP + zP = 0 := (mul_eq_zero.mp h1.symm).resolve_left hσY_pos.ne'
    have hm_ne : millsRatio zP ≠ 0 := millsRatio_ne_zero zP
    have h3 : (-zP) * millsRatio zP = -β := by
      rw [add_eq_zero_iff_eq_neg] at h2
      field_simp [hm_ne] at h2 ⊢
      linarith
    linarith
  have hzM_hd : deriv gaussianRatioPhi zM ≤ β := by
    rw [deriv_gaussianRatioPhi, hzM_val]
    linarith
  have hzP_hd : deriv gaussianRatioPhi (-zP) ≤ β := by
    rw [deriv_gaussianRatioPhi, neg_neg, hzP_val]
    linarith
  rw [assFOli_def, hp0M.limUnder_eq, hp0P.limUnder_eq, zero_div]
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · change deriv (fun u ↦ effCDF f u / f u) y - deriv g y ≤ 0
    rw [hf_eq, deriv_effCDF_div_gaussianPDFReal_eq μS hvY' y, hgd y, hσY_eq]
    have hzy : (y - μS) / σY ≤ zM :=
      div_le_div_of_nonneg_right (sub_le_sub_right (hy.trans hp0M_le) μS) hσY_pos.le
    have hdm := strictMono_deriv_gaussianRatioPhi.monotone hzy
    linarith
  · change deriv (fun u ↦ -(effSurvival f u / f u)) y - deriv g y ≤ 0
    rw [hf_eq, deriv_neg_effSurvival_div_gaussianPDFReal_eq μS hvY' y, hgd y, hσY_eq]
    have hzy : -((y - μS) / σY) ≤ -zP :=
      neg_le_neg (div_le_div_of_nonneg_right (sub_le_sub_right (hp0P_ge.trans hy) μS) hσY_pos.le)
    have hdm := strictMono_deriv_gaussianRatioPhi.monotone hzy
    linarith

/-- **Remark 2.20, centered equilibrium theorem (`μM = 0`, `β ≥ 1/2`, `July26.tex:458`)**:
for centered Gaussian inventories, `γd = 0`, and `β ≥ 1/2` (including `β = 1/2`), there exists a
unique symmetric Nash equilibrium `P_*(n) = ∫_0^n p(x) dx`. -/
theorem rem_normaoli_centered_equilibrium {Ω : Type*} [MeasurableSpace Ω] {ε S M : Ω → ℝ}
    {μ : Measure Ω} {K : ℕ} (hK : 2 ≤ K) {γc : ℝ} (hγc : 0 < γc) (μS : ℝ)
    {vM vS : ℝ≥0} (hvM : vM ≠ 0) (hvS : vS ≠ 0)
    (htype : AssType (gaussianPDFReal 0 vM) (gaussianPDFReal μS vS) ε S M μ)
    (hhalf : (1 / 2 : ℝ) ≤ (vS : ℝ) / ((vS : ℝ) + γc ^ 2 * (vM : ℝ))) :
    let f := effDensity (gaussianPDFReal 0 vM) (gaussianPDFReal μS vS) γc
    let g := condMean (gaussianPDFReal 0 vM) (gaussianPDFReal μS vS) γc
    ∃ p : ℝ → ℝ, IsOligopolyODESol K γc 0 f g p ∧
      (∀ q : ℝ → ℝ, IsOligopolyODESol K γc 0 f g q → Set.EqOn q p ({0}ᶜ)) ∧
      AssFOli γc 0 f g p ∧
      let Pstar : ℝ → ℝ := fun n ↦ ∫ x in (0 : ℝ)..n, p x
      IsSymmetricNashEquilibrium K γc 0 f g Pstar ∧
        (∀ Q : ℝ → ℝ, IsSymmetricNashEquilibrium K γc 0 f g Q → Q = Pstar) ∧
        ∀ n ≠ 0, deriv Pstar n = p n := by
  have hGOli := assGOli_condMean_gaussian 0 μS hvM hvS hγc.ne'
  obtain ⟨p, hp_sol, hp_uniq, hNE, huniq, hd⟩ :=
    thm_oli_ex_of_assType hK hγc le_rfl htype hGOli fun _ hp ↦
      rem_normaoli_centered_assFOli hK hγc μS hvM hvS hhalf hp
  exact ⟨p, hp_sol, hp_uniq, rem_normaoli_centered_assFOli hK hγc μS hvM hvS hhalf hp_sol,
    hNE, huniq, hd⟩

private lemma isOligopolyODESol_congr_eqOn {K : ℕ} {γc γd : ℝ} {f g p₁ p₂ : ℝ → ℝ}
    (heq : Set.EqOn p₁ p₂ ({0}ᶜ)) (hp : IsOligopolyODESol K γc γd f g p₁) :
    IsOligopolyODESol K γc γd f g p₂ := by
  rcases isOligopolyODESol_iff.mp hp with ⟨hsm, hcd, hM, hP⟩
  refine isOligopolyODESol_iff.mpr ⟨hsm.congr heq, hcd.congr heq.symm, fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · have hdeq : deriv p₁ n = deriv p₂ n :=
      Filter.EventuallyEq.deriv_eq (eventually_of_mem (Iio_mem_nhds hn) fun _ hx ↦ heq hx.ne)
    simpa only [hdeq, heq hn.ne] using hM n hn
  · have hdeq : deriv p₁ n = deriv p₂ n :=
      Filter.EventuallyEq.deriv_eq (eventually_of_mem (Ioi_mem_nhds hn) fun _ hx ↦ heq hx.ne')
    simpa only [hdeq, heq hn.ne'] using hP n hn

/-- **Centered Gaussian Joint Non-Vacuity (`β = 1/2`, `γd = 0`)**: standard normal
`S, M, ε ~ N(0, 1)` (`vS = vM = 1`, `γc = 1`, `γd = 0`, `β = 1/2`) jointly satisfies
`AssType ∧ AssGOli ∧ AssFOli`, yielding a unique symmetric Nash equilibrium `P_*` for all `K ≥ 2`
(`July26.tex:458, 467`). -/
theorem exists_symmetricNashEquilibrium_gaussian_zero_gammaD_half {K : ℕ} (hK : 2 ≤ K) :
    let f₀ := gaussianPDFReal 0 (1 : ℝ≥0)
    let f := effDensity f₀ f₀ 1
    let g := condMean f₀ f₀ 1
    ∃ (ε S M : ℝ × ℝ × ℝ → ℝ) (μ : Measure (ℝ × ℝ × ℝ)) (Pstar : ℝ → ℝ),
      AssType f₀ f₀ ε S M μ ∧ AssGOli g ∧
      IsOligopolyODESol K 1 0 f g (deriv Pstar) ∧
      AssFOli 1 0 f g (deriv Pstar) ∧
      IsSymmetricNashEquilibrium K 1 0 f g Pstar ∧
      ∀ Q : ℝ → ℝ, IsSymmetricNashEquilibrium K 1 0 f g Q → Q = Pstar := by
  intro f₀ f g
  obtain ⟨ε, S, M, μ, _, _, _, _, _, _, _, _, _, hAss⟩ :=
    exists_assType_gaussian_witness 0 0 one_ne_zero one_ne_zero
  have hGOli : AssGOli g := assGOli_condMean_gaussian 0 0 one_ne_zero one_ne_zero one_ne_zero
  have hhalf : (1 / 2 : ℝ) ≤ ((1 : ℝ≥0) : ℝ) / (((1 : ℝ≥0) : ℝ) + 1 ^ 2 * ((1 : ℝ≥0) : ℝ)) := by
    norm_num
  obtain ⟨p, hp_sol, _, hFOli, hNE, huniq, hdp⟩ :=
    rem_normaoli_centered_equilibrium hK one_pos 0 one_ne_zero one_ne_zero hAss hhalf
  let Pstar : ℝ → ℝ := fun n ↦ ∫ x in (0 : ℝ)..n, p x
  have heq : Set.EqOn (deriv Pstar) p ({0}ᶜ) := fun n hn ↦ hdp n hn
  exact ⟨ε, S, M, μ, Pstar, hAss, hGOli, isOligopolyODESol_congr_eqOn heq.symm hp_sol,
    (assFOli_congr_eqOn heq).mpr hFOli, hNE, huniq⟩

/-- **Centered Gaussian Joint Non-Vacuity (`β = 3/5`, `γd = 0`)**: centered Gaussian
`S ~ N(0, 3/2)`, `M ~ N(0, 1)`, `ε ~ N(0, 1)` (`γc = 1`, `γd = 0`, `β = 3/5`) jointly satisfies
`AssType ∧ AssGOli ∧ AssFOli`, yielding a unique symmetric Nash equilibrium `P_*` for all `K ≥ 2`
(`July26.tex:443, 458`). -/
theorem exists_symmetricNashEquilibrium_gaussian_zero_gammaD_three_fifths {K : ℕ} (hK : 2 ≤ K) :
    let fM := gaussianPDFReal 0 (1 : ℝ≥0)
    let fS := gaussianPDFReal 0 (3 / 2 : ℝ≥0)
    let f := effDensity fM fS 1
    let g := condMean fM fS 1
    ∃ (ε S M : ℝ × ℝ × ℝ → ℝ) (μ : Measure (ℝ × ℝ × ℝ)) (Pstar : ℝ → ℝ),
      AssType fM fS ε S M μ ∧ AssGOli g ∧
      IsOligopolyODESol K 1 0 f g (deriv Pstar) ∧
      AssFOli 1 0 f g (deriv Pstar) ∧
      IsSymmetricNashEquilibrium K 1 0 f g Pstar ∧
      ∀ Q : ℝ → ℝ, IsSymmetricNashEquilibrium K 1 0 f g Q → Q = Pstar := by
  intro fM fS f g
  have hvS : (3 / 2 : ℝ≥0) ≠ 0 := by norm_num
  obtain ⟨ε, S, M, μ, _, _, _, _, _, _, _, _, _, hAss⟩ :=
    exists_assType_gaussian_witness 0 0 one_ne_zero hvS
  have hGOli : AssGOli g := assGOli_condMean_gaussian 0 0 one_ne_zero hvS one_ne_zero
  have hhalf : (1 / 2 : ℝ) ≤
      ((3 / 2 : ℝ≥0) : ℝ) / (((3 / 2 : ℝ≥0) : ℝ) + 1 ^ 2 * ((1 : ℝ≥0) : ℝ)) := by
    norm_num
  obtain ⟨p, hp_sol, _, hFOli, hNE, huniq, hdp⟩ :=
    rem_normaoli_centered_equilibrium hK one_pos 0 one_ne_zero hvS hAss hhalf
  let Pstar : ℝ → ℝ := fun n ↦ ∫ x in (0 : ℝ)..n, p x
  have heq : Set.EqOn (deriv Pstar) p ({0}ᶜ) := fun n hn ↦ hdp n hn
  exact ⟨ε, S, M, μ, Pstar, hAss, hGOli, isOligopolyODESol_congr_eqOn heq.symm hp_sol,
    (assFOli_congr_eqOn heq).mpr hFOli, hNE, huniq⟩

end CenteredNonVacuity

end Papers.arxiv_2107_12094
