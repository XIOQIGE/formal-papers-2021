module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Marzban, Ahmed El Shafie, Naofal
   Al-Dhahir, "Novel Secret-Key-Assisted Schemes for Secure MISOME-OFDM Systems",
   arXiv:2110.08707 (v1), https://arxiv.org/abs/2110.08707. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_08707.IncompleteFoxH
public import Papers.arxiv_2110_08707.SystemModel
public import TauCeti.Probability.Distributions.ChiSquared.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Single-Subchannel SISO Secrecy Outage and Chi-Squared Fading Bridge

This module formalizes Section III.B ($\chi^2_2$ fading density bridge) and Section V.A
(Eqs. (30)--(32)) of `arXiv:2110.08707v1` (*Novel Secret-Key-Assisted Schemes for Secure
MISOME-OFDM Systems* by M. Marzban, A. El Shafie, and N. Al-Dhahir), while re-exporting
`Papers.arxiv_2110_08707.IncompleteFoxH`.

## Main declarations

* `two_mul_chiSquaredPDFReal_two_eq_exponentialPDFReal`: exact bridge from the 2-d.o.f.
  chi-squared channel power density to `ProbabilityTheory.exponentialPDFReal 1`.
* `singleEveSecrecyRate_eq_logb_div`: single-Eve instantaneous secrecy rate log-ratio sum
  identity (Eq. (29)).
* `approxEveSopEvent_iff`: large-antenna Alice--Bob secrecy outage event equivalence in terms
  of Eve's maximum log-product rate (Section III.B, Eq. (15)).
* `singleSubchannelSisoSop`, `printedSingleSubchannelSisoSop`: repaired Eq. (30) SISO Rayleigh
  SOP formula with $\Gamma_{\mathrm{BA}}$ in the denominator vs. the printed expression omitting
  $\Gamma_{\mathrm{BA}}$.
* `prod_expMeasure_ratio_lt`, `singleSubchannelSisoSop_withGap_eq`, `singleSubchannelSisoSop_eq`:
  exact closed-form integration over `(expMeasure 1).prod (expMeasure 1)` proving repaired
  Eq. (30).
* `tendsto_singleSubchannelSisoSop_highSnr`, `singleSubchannelSisoSop_highSnr_approx_bound`,
  `singleSubchannelSisoSop_highSnr_approx_bound_pos`: repaired high-SNR asymptotic limit
  (Eq. (31)) and the $\mathcal{R}_{\mathrm{key}} = 2$, $N \ge 32$ high-SOP regime exceeding
  $1 - 2^{-64}$ for $1 \le \Gamma_{\mathrm{BA}}$ and $1 - (1 + \Gamma_{\mathrm{BA}} 2^{64})^{-1}$
  for general $0 < \Gamma_{\mathrm{BA}}$ (Eq. (32)).

## Source correspondence

* `main.tex`: Section III.B (`main.tex:775`) and Section V.A
  (Eqs. (29)--(32), `main.tex:936--958`).

## Formalization notes

See `## Formalization Notes` in `Papers/arxiv_2110_08707/README.md` for the omitted SNR-gap factor
$\Gamma_{\mathrm{BA}}$ in the denominator of Eq. (30) and Eq. (31) (`main.tex:943, 949`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2110_08707

/-! ### Exponential / Chi-squared (2 d.o.f.) fading bridge (Section III.B) -/

/-- Exact bridge: a $\chi^2_2$ random variable scaled by $1/2$ equals the unit-rate exponential
density `ProbabilityTheory.exponentialPDFReal 1` (Section III.B):
$$2 \cdot \chi^2_2(2 x) = \mathrm{Exp}(1)(x).$$ -/
theorem two_mul_chiSquaredPDFReal_two_eq_exponentialPDFReal (x : ℝ) :
    2 * TauCeti.Probability.chiSquaredPDFReal 2 (2 * x) =
      ProbabilityTheory.exponentialPDFReal 1 x := by
  rw [TauCeti.Probability.chiSquaredPDFReal_eq_gammaPDFReal,
    ProbabilityTheory.exponentialPDFReal, ProbabilityTheory.gammaPDFReal,
    ProbabilityTheory.gammaPDFReal]
  norm_num [Real.Gamma_one]
  by_cases hx : 0 ≤ x <;> simp [hx]

/-- Single-Eve instantaneous secrecy rate log-ratio sum identity (Section V.A, Eq. (29),
`main.tex:936`):
$$\min_{m \in \{0\}} \left[\sum_{k \in U} R_{\mathrm{BA}}^k -
\sum_{k \in U} R_{\mathrm{BE}, m}^k\right]^+ =
\frac{1}{N + N_{\mathrm{cp}}} \left[\sum_{k \in U}
\log_2\!\left(\frac{1 + \gamma_{\mathrm{B}} g_{\mathrm{BA}, k} / \Gamma_{\mathrm{BA}}}
{1 + \gamma_{\mathrm{B}} g_{\mathrm{BE}, k}}\right)\right]^+.$$ -/
theorem singleEveSecrecyRate_eq_logb_div {N : ℕ} (blockLen : ℕ) (U : Finset (Fin N))
    {snrB gapBA : ℝ} (hsnr : 0 < snrB) (hgap : 0 < gapBA)
    {gainBA gainBE : Fin N → ℝ} (hBA : ∀ k ∈ U, 0 ≤ gainBA k) (hBE : ∀ k ∈ U, 0 ≤ gainBE k) :
    instantaneousSecrecyRate U (fun k ↦ subchannelRate blockLen snrB (gainBA k) gapBA)
      (fun (_ : Fin 1) k ↦ subchannelRate blockLen snrB (gainBE k) 1) =
      (1 / (blockLen : ℝ)) *
        max 0 (∑ k ∈ U, Real.logb 2 ((1 + snrB * gainBA k / gapBA) / (1 + snrB * gainBE k))) := by
  have h1 : (0 : ℕ) < 1 := Nat.zero_lt_one
  have huniv1 : (Finset.univ : Finset (Fin 1)) = {0} := by
    ext i
    fin_cases i
    simp
  rw [instantaneousSecrecyRate_def, dite_eq_left h1]
  have hinf :
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h1⟩⟩)
        (fun m : Fin 1 ↦
          max 0 ((∑ k ∈ U, subchannelRate blockLen snrB (gainBA k) gapBA) -
            (∑ k ∈ U, subchannelRate blockLen snrB (gainBE k) 1))) =
      max 0 ((∑ k ∈ U, subchannelRate blockLen snrB (gainBA k) gapBA) -
        (∑ k ∈ U, subchannelRate blockLen snrB (gainBE k) 1)) := by
    simp only [huniv1, Finset.inf'_singleton]
  rw [hinf]
  have hsum :
      (∑ k ∈ U, subchannelRate blockLen snrB (gainBA k) gapBA) -
        (∑ k ∈ U, subchannelRate blockLen snrB (gainBE k) 1) =
      (1 / (blockLen : ℝ)) *
        ∑ k ∈ U, Real.logb 2 ((1 + snrB * gainBA k / gapBA) / (1 + snrB * gainBE k)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hnum : 0 < 1 + snrB * gainBA k / gapBA := by
      have : 0 ≤ snrB * gainBA k / gapBA := div_nonneg (mul_nonneg hsnr.le (hBA k hk)) hgap.le
      linarith
    have hden : 0 < 1 + snrB * gainBE k := by
      have : 0 ≤ snrB * gainBE k := mul_nonneg hsnr.le (hBE k hk)
      linarith
    rw [subchannelRate_def, subchannelRate_def, div_one, ← mul_sub,
      Real.logb_div hnum.ne' hden.ne']
  rw [hsum]
  have hc : 0 ≤ 1 / (blockLen : ℝ) := by positivity
  rcases le_total 0
      (∑ k ∈ U, Real.logb 2 ((1 + snrB * gainBA k / gapBA) / (1 + snrB * gainBE k))) with
    hpos | hneg
  · rw [max_eq_right (mul_nonneg hc hpos), max_eq_right hpos]
  · rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos hc hneg), max_eq_left hneg, mul_zero]

/-- Large-$N_{\mathrm{A}}$ Alice--Bob secrecy outage event equivalence in terms of Eve's maximum
log-product rate over $M$ non-colluding eavesdroppers (Section III.B, Eq. (15), `main.tex:771`):
$$R_{\mathrm{s,AB}} < \mathcal{R}_{\mathrm{data}} \iff
\frac{N_{\mathrm{data}}}{N + N_{\mathrm{cp}}} \log_2\!\left(1 + \gamma_{\mathrm{A}}
\frac{N_{\mathrm{A}}}{\Gamma_{\mathrm{AB}}}\right) - \mathcal{R}_{\mathrm{data}} <
\frac{1}{N + N_{\mathrm{cp}}} \max_{m \in \mathrm{Fin}\,M} \log_2 \prod_{d \in U}
(1 + \gamma_{\mathrm{A}}^d g_{\mathrm{AE}_m}^d).$$ -/
theorem approxEveSopEvent_iff {N M : ℕ} (hM : 0 < M) (U : Finset (Fin N))
    {blockLen : ℕ} (hb : 0 < blockLen) (numAntennas : ℕ) (snrA gapAB : ℝ)
    {rData : ℝ} (hr : 0 < rData) (snrA_d : Fin N → ℝ) (gainAE : Fin M → Fin N → ℝ)
    (hpos : ∀ m d, d ∈ U → 0 < 1 + snrA_d d * gainAE m d) :
    instantaneousSecrecyRate U
      (fun _ ↦ subchannelRate blockLen snrA (numAntennas : ℝ) gapAB)
      (fun m d ↦ subchannelRate blockLen (snrA_d d) (gainAE m d) 1) < rData ↔
      approxDataSumRate blockLen U.card numAntennas snrA gapAB - rData <
        (1 / (blockLen : ℝ)) *
          Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩)
            (fun m : Fin M ↦ Real.logb 2 (∏ d ∈ U, (1 + snrA_d d * gainAE m d))) := by
  let hne : (Finset.univ : Finset (Fin M)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩
  rw [instantaneousSecrecyRate_lt_iff hM U _ _ hr, sum_subchannelRate_eq_approxDataSumRate]
  have heve :
      (fun m : Fin M ↦ ∑ d ∈ U, subchannelRate blockLen (snrA_d d) (gainAE m d) 1) =
        fun m : Fin M ↦
          (1 / (blockLen : ℝ)) * Real.logb 2 (∏ d ∈ U, (1 + snrA_d d * gainAE m d)) := by
    ext m
    exact sum_eveSubchannelRate_eq U blockLen snrA_d (gainAE m) (hpos m)
  have hb0 : 0 ≤ 1 / (blockLen : ℝ) := (one_div_pos.mpr (Nat.cast_pos.mpr hb)).le
  have hsup :
      Finset.univ.sup' hne
          (fun m : Fin M ↦
            (1 / (blockLen : ℝ)) * Real.logb 2 (∏ d ∈ U, (1 + snrA_d d * gainAE m d))) =
        (1 / (blockLen : ℝ)) *
          Finset.univ.sup' hne
            (fun m : Fin M ↦ Real.logb 2 (∏ d ∈ U, (1 + snrA_d d * gainAE m d))) := by
    refine le_antisymm ?_ ?_
    · rw [Finset.sup'_le_iff hne]
      intro m _
      exact mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun j : Fin M ↦ Real.logb 2 (∏ d ∈ U, (1 + snrA_d d * gainAE j d)))
          (Finset.mem_univ m)) hb0
    · obtain ⟨m₀, _, hm₀⟩ :=
        Finset.exists_mem_eq_sup' hne
          (fun j : Fin M ↦ Real.logb 2 (∏ d ∈ U, (1 + snrA_d d * gainAE j d)))
      rw [hm₀]
      exact Finset.le_sup'
        (fun j : Fin M ↦
          (1 / (blockLen : ℝ)) * Real.logb 2 (∏ d ∈ U, (1 + snrA_d d * gainAE j d)))
        (Finset.mem_univ m₀)
  rw [heve, hsup]
  exact sub_lt_comm

/-! ### Exact single-subchannel, single-Eve SISO Rayleigh SOP (Section V.A, Eqs. (30)--(32)) -/

/-- Exact repaired single-subchannel, single-Eve SISO Rayleigh secrecy outage probability (Eq. (30)
with the SNR-gap factor $\Gamma_{\mathrm{BA}}$ properly restored in the prefactor denominator):
$$P_{\mathrm{BA}}^{\mathrm{SOP}} =
1 - \frac{1}{1 + \Gamma_{\mathrm{BA}} 2^{\mathcal{R}_{\mathrm{key}}(N + N_{\mathrm{cp}})}}
\exp\!\left(-\frac{2^{\mathcal{R}_{\mathrm{key}}(N + N_{\mathrm{cp}})} - 1}
{\gamma_{\mathrm{B}} / \Gamma_{\mathrm{BA}}}\right).$$ -/
def singleSubchannelSisoSop (rKey : ℝ) (blockLen : ℕ) (snrB gapBA : ℝ) : ℝ :=
  1 - (1 / (1 + gapBA * (2 : ℝ) ^ (rKey * (blockLen : ℝ)))) *
    Real.exp (-(((2 : ℝ) ^ (rKey * (blockLen : ℝ)) - 1) / (snrB / gapBA)))

/-- Definitional unfolding for `singleSubchannelSisoSop`. -/
theorem singleSubchannelSisoSop_def (rKey : ℝ) (blockLen : ℕ) (snrB gapBA : ℝ) :
    singleSubchannelSisoSop rKey blockLen snrB gapBA =
      1 - (1 / (1 + gapBA * (2 : ℝ) ^ (rKey * (blockLen : ℝ)))) *
        Real.exp (-(((2 : ℝ) ^ (rKey * (blockLen : ℝ)) - 1) / (snrB / gapBA))) :=
  rfl

/-- Printed Eq. (30) expression (`main.tex:943`) omitting the multiplicative factor
$\Gamma_{\mathrm{BA}}$ in the prefactor denominator $1 + 2^{\mathcal{R}_{\mathrm{key}}(N +
  N_{\mathrm{cp}})}$. -/
def printedSingleSubchannelSisoSop (rKey : ℝ) (blockLen : ℕ) (snrB gapBA : ℝ) : ℝ :=
  1 - (1 / (1 + (2 : ℝ) ^ (rKey * (blockLen : ℝ)))) *
    Real.exp (-(((2 : ℝ) ^ (rKey * (blockLen : ℝ)) - 1) / (snrB / gapBA)))

/-- Definitional unfolding for `printedSingleSubchannelSisoSop`. -/
theorem printedSingleSubchannelSisoSop_def (rKey : ℝ) (blockLen : ℕ) (snrB gapBA : ℝ) :
    printedSingleSubchannelSisoSop rKey blockLen snrB gapBA =
      1 - (1 / (1 + (2 : ℝ) ^ (rKey * (blockLen : ℝ)))) *
        Real.exp (-(((2 : ℝ) ^ (rKey * (blockLen : ℝ)) - 1) / (snrB / gapBA))) :=
  rfl

private lemma ae_nonneg_expMeasure_one :
    ∀ᵐ x : ℝ ∂(ProbabilityTheory.expMeasure 1), 0 ≤ x := by
  have hIio0 : ProbabilityTheory.expMeasure 1 (Set.Iio 0) = 0 := by
    change ProbabilityTheory.gammaMeasure 1 1 (Set.Iio 0) = 0
    rw [ProbabilityTheory.gammaMeasure, MeasureTheory.withDensity_apply _ measurableSet_Iio]
    simp [ProbabilityTheory.lintegral_gammaPDF_of_nonpos le_rfl]
  rw [ae_iff, show {x : ℝ | ¬ (0 ≤ x)} = Set.Iio 0 by ext x; simp]
  exact hIio0

private lemma ae_nonneg_prod_expMeasure_one :
    ∀ᵐ p : ℝ × ℝ ∂((ProbabilityTheory.expMeasure 1).prod (ProbabilityTheory.expMeasure 1)),
      0 ≤ p.1 ∧ 0 ≤ p.2 := by
  let μ := ProbabilityTheory.expMeasure 1
  have : IsProbabilityMeasure μ := isProbabilityMeasure_expMeasure zero_lt_one
  have hnonneg := ae_nonneg_expMeasure_one
  have h1 : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), 0 ≤ p.1 :=
    Measure.quasiMeasurePreserving_fst.ae hnonneg
  have h2 : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), 0 ≤ p.2 :=
    Measure.quasiMeasurePreserving_snd.ae hnonneg
  exact h1.and h2

/-- Exact closed-form integral identity over independent $\mathrm{Exp}(1)$ fading gains
$X, Y \sim \mathrm{Exp}(1)$ for arbitrary $\alpha, \beta > 0$ and $C \ge 1$:
$$\mathbb{P}_{(X, Y) \sim \mathrm{Exp}(1) \otimes \mathrm{Exp}(1)}\!\left(
\frac{1 + \alpha X}{1 + \beta Y} < C\right) = 1 - \frac{\alpha}{\alpha + C \beta}
\exp\!\left(-\frac{C - 1}{\alpha}\right).$$ -/
theorem prod_expMeasure_ratio_lt {α β C : ℝ} (hα : 0 < α) (hβ : 0 < β) (hC : 1 ≤ C) :
    ((ProbabilityTheory.expMeasure 1).prod (ProbabilityTheory.expMeasure 1)).real
      {p : ℝ × ℝ | (1 + α * p.1) / (1 + β * p.2) < C} =
      1 - (α / (α + C * β)) * Real.exp (-((C - 1) / α)) := by
  let μ := ProbabilityTheory.expMeasure 1
  have : IsProbabilityMeasure μ := isProbabilityMeasure_expMeasure zero_lt_one
  have : IsProbabilityMeasure (μ.prod μ) := inferInstance
  let A : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ C ≤ (1 + α * p.1) / (1 + β * p.2)}
  let B : Set (ℝ × ℝ) := {p : ℝ × ℝ | (1 + α * p.1) / (1 + β * p.2) < C}
  have hnonneg_ae : ∀ᵐ x ∂μ, 0 ≤ x := ae_nonneg_expMeasure_one
  have hB_meas : MeasurableSet B := by
    refine measurableSet_lt ?_ measurable_const
    exact ((measurable_const.add (measurable_const.mul measurable_fst)).div
      (measurable_const.add (measurable_const.mul measurable_snd)))
  have hA_meas : MeasurableSet A := by
    have h1 : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.1} :=
      measurableSet_le measurable_const measurable_fst
    have h2 : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.2} :=
      measurableSet_le measurable_const measurable_snd
    have h3 : MeasurableSet {p : ℝ × ℝ | C ≤ (1 + α * p.1) / (1 + β * p.2)} :=
      measurableSet_le measurable_const
        ((measurable_const.add (measurable_const.mul measurable_fst)).div
          (measurable_const.add (measurable_const.mul measurable_snd)))
    exact h1.inter (h2.inter h3)
  have hcompl_ae : Bᶜ =ᵐ[μ.prod μ] A := by
    filter_upwards [ae_nonneg_prod_expMeasure_one] with p ⟨hp1, hp2⟩
    simp only [A, B, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
    exact ⟨fun h ↦ ⟨hp1, hp2, h⟩, fun h ↦ h.2.2⟩
  have hreal_B : (μ.prod μ).real B = 1 - (μ.prod μ).real A := by
    have hAeq : (μ.prod μ) Bᶜ = (μ.prod μ) A := measure_congr hcompl_ae
    have hA_lt : (μ.prod μ) A < ⊤ := measure_lt_top _ _
    have h1 : (μ.prod μ) B + (μ.prod μ) Bᶜ = 1 := by
      rw [measure_add_measure_compl hB_meas, measure_univ]
    rw [hAeq] at h1
    have h2 := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_add (measure_ne_top _ _) hA_lt.ne, ENNReal.toReal_one] at h2
    simp only [Measure.real_def]
    linarith
  have hA_eq :
      (μ.prod μ).real A = (α / (α + C * β)) * Real.exp (-((C - 1) / α)) := by
    have htonelli : (μ.prod μ) A =
        ∫⁻ y : ℝ, μ {x : ℝ | (x, y) ∈ A} ∂μ :=
      Measure.prod_apply_symm hA_meas
    have hsec :
        (fun y : ℝ ↦ μ {x : ℝ | (x, y) ∈ A}) =ᵐ[μ]
          fun y : ℝ ↦ ENNReal.ofReal (Real.exp (-((C - 1 + C * β * y) / α))) := by
      filter_upwards [hnonneg_ae] with y (hy : 0 ≤ y)
      have hset_x :
          {x : ℝ | (x, y) ∈ A} = {x : ℝ | (C - 1 + C * β * y) / α ≤ x} := by
        ext x
        simp only [A, Set.mem_ofPred_eq, hy, true_and]
        have hden : 0 < 1 + β * y := by positivity
        rw [le_div_iff₀ hden, div_le_iff₀ hα]
        constructor
        · rintro ⟨_, hx⟩
          linarith
        · intro hx
          have hx0 : 0 ≤ x := by
            have hnum : 0 ≤ C - 1 + C * β * y := by
              have hC0 : 0 ≤ C - 1 := sub_nonneg.mpr hC
              have hC1 : 0 ≤ C * β * y := by positivity
              linarith
            nlinarith
          exact ⟨hx0, by linarith⟩
      rw [hset_x]
      have ht := expMeasure_one_shifted_tail_le (γ := 1) (t := 1 + (C - 1 + C * β * y) / α)
        zero_lt_one
      have hset' :
          {x : ℝ | 1 + (C - 1 + C * β * y) / α ≤ 1 + 1 * x} =
            {x : ℝ | (C - 1 + C * β * y) / α ≤ x} := by
        ext x
        simp only [Set.mem_ofPred_eq, one_mul, add_le_add_iff_left]
      rw [hset'] at ht
      have hnonneg_num : 0 ≤ 1 + (C - 1 + C * β * y) / α - 1 := by
        have : 0 ≤ (C - 1 + C * β * y) / α := div_nonneg (by positivity [sub_nonneg.mpr hC]) hα.le
        linarith
      rw [max_eq_left hnonneg_num, div_one] at ht
      simp only [add_sub_cancel_left] at ht
      rw [Measure.real_def] at ht
      have hfin : μ {x : ℝ | (C - 1 + C * β * y) / α ≤ x} ≠ ⊤ := measure_ne_top _ _
      rw [← ENNReal.ofReal_toReal hfin, ht]
    have hlint :
        (μ.prod μ) A =
          ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-((C - 1 + C * β * y) / α))) ∂μ := by
      rw [htonelli]
      exact lintegral_congr_ae hsec
    have hlhs :
        (μ.prod μ).real A =
          ∫ y : ℝ, Real.exp (-((C - 1 + C * β * y) / α)) ∂μ := by
      let g : ℝ → ℝ := fun y ↦ if 0 ≤ y then Real.exp (-((C - 1 + C * β * y) / α)) else 0
      have hg_nonneg : ∀ y : ℝ, 0 ≤ g y := fun y ↦ by
        dsimp only [g]
        split_ifs
        · exact (Real.exp_pos _).le
        · exact le_rfl
      have hg_le1 : ∀ y : ℝ, g y ≤ 1 := fun y ↦ by
        dsimp only [g]
        split_ifs with hy
        · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
            (div_nonneg (by positivity [sub_nonneg.mpr hC]) hα.le))
        · exact zero_le_one
      have hg_int : Integrable g μ := by
        refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun y ↦ ?_)
        · exact (Measurable.ite measurableSet_Ici (by fun_prop)
            measurable_const).aestronglyMeasurable
        · rw [Real.norm_of_nonneg (hg_nonneg y)]
          exact hg_le1 y
      have hlint_g : (μ.prod μ) A = ∫⁻ y : ℝ, ENNReal.ofReal (g y) ∂μ := by
        rw [hlint]
        refine lintegral_congr_ae ?_
        filter_upwards [hnonneg_ae] with y hy
        simp [g, hy]
      rw [Measure.real_def, hlint_g,
        ← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg_nonneg)
          hg_int.aestronglyMeasurable]
      refine integral_congr_ae ?_
      filter_upwards [hnonneg_ae] with y hy
      simp [g, hy]
    have hdens :
        ∫ y : ℝ, Real.exp (-((C - 1 + C * β * y) / α)) ∂μ =
          ∫ y in Set.Ici (0 : ℝ),
            Real.exp (-((C - 1) / α)) * Real.exp (-((1 + C * β / α) * y)) := by
      have hμ_def : μ = volume.withDensity (ProbabilityTheory.exponentialPDF 1) := by
        change ProbabilityTheory.gammaMeasure 1 1 =
          volume.withDensity (ProbabilityTheory.exponentialPDF 1)
        rw [ProbabilityTheory.gammaMeasure]
        rfl
      have hexp_eq :
          ∫ y : ℝ, Real.exp (-((C - 1 + C * β * y) / α)) ∂μ =
            ∫ y : ℝ, ProbabilityTheory.exponentialPDFReal 1 y *
              Real.exp (-((C - 1 + C * β * y) / α)) := by
        rw [hμ_def, integral_withDensity_eq_integral_toReal_smul]
        · refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          dsimp only
          have he : ProbabilityTheory.exponentialPDF 1 y =
              ENNReal.ofReal (ProbabilityTheory.exponentialPDFReal 1 y) := rfl
          rw [he, smul_eq_mul, ENNReal.toReal_ofReal
            (ProbabilityTheory.exponentialPDFReal_nonneg zero_lt_one y)]
        · exact (ProbabilityTheory.measurable_exponentialPDFReal 1).ennreal_ofReal
        · exact Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
      rw [hexp_eq]
      have hIio_zero :
          ∫ y in Set.Iio (0 : ℝ), ProbabilityTheory.exponentialPDFReal 1 y *
            Real.exp (-((C - 1 + C * β * y) / α)) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun y (hy : y < 0) ↦ ?_
        have hpdf : ProbabilityTheory.exponentialPDFReal 1 y = 0 := by
          rw [ProbabilityTheory.exponentialPDFReal, ProbabilityTheory.gammaPDFReal,
            ite_eq_right (not_le.mpr hy)]
        rw [hpdf, zero_mul]
      have hint_full :
          Integrable (fun y : ℝ ↦ ProbabilityTheory.exponentialPDFReal 1 y *
            Real.exp (-((C - 1 + C * β * y) / α))) := by
        have hdom : Integrable (fun y : ℝ ↦ ProbabilityTheory.exponentialPDFReal 1 y) := by
          have hl : (∫⁻ y : ℝ, ProbabilityTheory.exponentialPDF 1 y) ≠ ⊤ := by
            rw [ProbabilityTheory.lintegral_exponentialPDF_eq_one zero_lt_one]
            exact ENNReal.one_ne_top
          have hm : AEMeasurable (fun y : ℝ ↦ ProbabilityTheory.exponentialPDF 1 y) volume :=
            (ProbabilityTheory.measurable_exponentialPDFReal 1).ennreal_ofReal.aemeasurable
          exact (MeasureTheory.integrable_toReal_of_lintegral_ne_top hm hl).congr
            (Eventually.of_forall fun y ↦ by
              exact ENNReal.toReal_ofReal
                (ProbabilityTheory.exponentialPDFReal_nonneg zero_lt_one y))
        refine hdom.mono' (by fun_prop) ?_
        filter_upwards with y
        by_cases hy : 0 ≤ y
        · have hle1 : Real.exp (-((C - 1 + C * β * y) / α)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (neg_nonpos.mpr
              (div_nonneg (by positivity [sub_nonneg.mpr hC]) hα.le))
          rw [norm_mul,
            Real.norm_of_nonneg (ProbabilityTheory.exponentialPDFReal_nonneg zero_lt_one y),
            Real.norm_of_nonneg (Real.exp_pos _).le]
          exact mul_le_of_le_one_right (ProbabilityTheory.exponentialPDFReal_nonneg zero_lt_one y)
            hle1
        · have hpdf : ProbabilityTheory.exponentialPDFReal 1 y = 0 := by
            rw [ProbabilityTheory.exponentialPDFReal, ProbabilityTheory.gammaPDFReal,
              ite_eq_right hy]
          simp [hpdf]
      rw [← integral_add_compl measurableSet_Ici hint_full, Set.compl_Ici, hIio_zero, add_zero]
      refine setIntegral_congr_fun measurableSet_Ici fun y (hy : 0 ≤ y) ↦ ?_
      have hpdf : ProbabilityTheory.exponentialPDFReal 1 y = Real.exp (-y) := by
        rw [ProbabilityTheory.exponentialPDFReal, ProbabilityTheory.gammaPDFReal,
          ite_eq_left hy]
        norm_num [Real.Gamma_one]
      rw [hpdf, ← Real.exp_add, ← Real.exp_add]
      congr 1
      field_simp [hα.ne']
      ring
    have hrhs_int :
        ∫ y in Set.Ici (0 : ℝ),
          Real.exp (-((C - 1) / α)) * Real.exp (-((1 + C * β / α) * y)) =
          (α / (α + C * β)) * Real.exp (-((C - 1) / α)) := by
      have hk : 0 < 1 + C * β / α := by positivity
      have hexp_eval :
          ∫ y in Set.Ioi (0 : ℝ), Real.exp (-((1 + C * β / α) * y)) =
            (1 + C * β / α)⁻¹ := by
        have hg := Real.integral_Ioi_zero_rpow_mul_exp_neg_mul one_pos hk
        simp only [sub_self, Real.rpow_zero, one_mul, Real.rpow_neg_one, Real.Gamma_one,
          mul_one] at hg
        exact hg
      rw [integral_const_mul, integral_Ici_eq_integral_Ioi, hexp_eval, mul_comm (Real.exp _)]
      congr 1
      field_simp [hα.ne']
    rw [hlhs, hdens, hrhs_int]
  rw [hreal_B, hA_eq]

/-- Exact SNR-gap single-subchannel, single-Eve SISO Rayleigh SOP formula (repaired Eq. (30)):
$$\mathbb{P}\!\left(\frac{\log_2(1 + \gamma_{\mathrm{B}} X / \Gamma_{\mathrm{BA}}) -
\log_2(1 + \gamma_{\mathrm{B}} Y)}{N + N_{\mathrm{cp}}} < \mathcal{R}_{\mathrm{key}}\right) =
\mathrm{singleSubchannelSisoSop}\;\mathcal{R}_{\mathrm{key}}\;(N+N_{\mathrm{cp}})\;
\gamma_{\mathrm{B}}\;\Gamma_{\mathrm{BA}}.$$ -/
theorem singleSubchannelSisoSop_withGap_eq {rKey snrB gapBA : ℝ} {blockLen : ℕ}
    (hr : 0 < rKey) (hb : 0 < blockLen) (hsnr : 0 < snrB) (hgap : 0 < gapBA) :
    ((ProbabilityTheory.expMeasure 1).prod (ProbabilityTheory.expMeasure 1)).real
      {p : ℝ × ℝ |
        subchannelRate blockLen snrB p.1 gapBA - subchannelRate blockLen snrB p.2 1 < rKey ∧
          0 ≤ p.1 ∧ 0 ≤ p.2} =
      singleSubchannelSisoSop rKey blockLen snrB gapBA := by
  let μ := ProbabilityTheory.expMeasure 1
  have : IsProbabilityMeasure μ := isProbabilityMeasure_expMeasure zero_lt_one
  have : IsProbabilityMeasure (μ.prod μ) := inferInstance
  let C : ℝ := (2 : ℝ) ^ (rKey * (blockLen : ℝ))
  have hC : 1 ≤ C := one_le_rpow (by norm_num) (mul_nonneg hr.le (Nat.cast_nonneg _))
  have heq_set :
      {p : ℝ × ℝ |
        subchannelRate blockLen snrB p.1 gapBA - subchannelRate blockLen snrB p.2 1 < rKey ∧
          0 ≤ p.1 ∧ 0 ≤ p.2} =ᵐ[μ.prod μ]
      {p : ℝ × ℝ | (1 + (snrB / gapBA) * p.1) / (1 + snrB * p.2) < C} := by
    filter_upwards [ae_nonneg_prod_expMeasure_one] with p ⟨hp1, hp2⟩
    simp only [hp1, hp2, and_true]
    have hnum : 0 < 1 + (snrB / gapBA) * p.1 := by positivity
    have hden : 0 < 1 + snrB * p.2 := by positivity
    have hb' : (0 : ℝ) < blockLen := Nat.cast_pos.mpr hb
    have hrew : 1 + snrB * p.1 / gapBA = 1 + snrB / gapBA * p.1 := by ring
    rw [subchannelRate_def, subchannelRate_def, div_one, hrew, ← mul_sub,
      ← Real.logb_div hnum.ne' hden.ne', one_div, inv_mul_lt_iff₀' hb',
      Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) (div_pos hnum hden), mul_comm]
  rw [Measure.real_def, measure_congr heq_set, ← Measure.real_def,
    prod_expMeasure_ratio_lt (div_pos hsnr hgap) hsnr hC, singleSubchannelSisoSop_def]
  congr 2
  dsimp only [C]
  field_simp [hsnr.ne', hgap.ne']

/-- Unit-gap specialization (`gapBA = 1`) where `singleSubchannelSisoSop` coincides with
`printedSingleSubchannelSisoSop`. -/
theorem singleSubchannelSisoSop_eq {rKey snrB : ℝ} {blockLen : ℕ}
    (hr : 0 < rKey) (hb : 0 < blockLen) (hsnr : 0 < snrB) :
    ((ProbabilityTheory.expMeasure 1).prod (ProbabilityTheory.expMeasure 1)).real
      {p : ℝ × ℝ |
        subchannelRate blockLen snrB p.1 1 - subchannelRate blockLen snrB p.2 1 < rKey ∧
          0 ≤ p.1 ∧ 0 ≤ p.2} =
      singleSubchannelSisoSop rKey blockLen snrB 1 :=
  singleSubchannelSisoSop_withGap_eq hr hb hsnr one_pos

/-- High-SNR asymptotic limit of `singleSubchannelSisoSop` (repaired Eq. (31)):
$$\lim_{\gamma_{\mathrm{B}} \to \infty} P_{\mathrm{BA}}^{\mathrm{SOP}}(\mathcal{R}_{\mathrm{key}},
N + N_{\mathrm{cp}}, \gamma_{\mathrm{B}}, \Gamma_{\mathrm{BA}}) =
1 - \frac{1}{1 + \Gamma_{\mathrm{BA}} 2^{\mathcal{R}_{\mathrm{key}}(N + N_{\mathrm{cp}})}}.$$ -/
theorem tendsto_singleSubchannelSisoSop_highSnr (rKey : ℝ) (blockLen : ℕ) {gapBA : ℝ}
    (hgap : 0 < gapBA) :
    Tendsto (fun snrB : ℝ ↦ singleSubchannelSisoSop rKey blockLen snrB gapBA) atTop
      (𝓝 (1 - 1 / (1 + gapBA * (2 : ℝ) ^ (rKey * (blockLen : ℝ))))) := by
  let C : ℝ := (2 : ℝ) ^ (rKey * (blockLen : ℝ))
  have h1 :
      Tendsto (fun snrB : ℝ ↦ -((C - 1) / (snrB / gapBA))) atTop (𝓝 0) := by
    have hrew : (fun snrB : ℝ ↦ -((C - 1) / (snrB / gapBA))) =
        fun snrB : ℝ ↦ (-(C - 1) * gapBA) * snrB⁻¹ := by
      ext snrB
      field_simp [hgap.ne']
    rw [hrew]
    simpa using tendsto_inv_atTop_zero.const_mul (-(C - 1) * gapBA)
  have hexp :
      Tendsto (fun snrB : ℝ ↦ Real.exp (-((C - 1) / (snrB / gapBA)))) atTop (𝓝 1) := by
    have hcomp : Tendsto (Real.exp ∘ fun snrB : ℝ ↦ -((C - 1) / (snrB / gapBA))) atTop
        (𝓝 (Real.exp 0)) := Real.continuous_exp.continuousAt.tendsto.comp h1
    rw [Real.exp_zero] at hcomp
    exact hcomp
  have hmul := hexp.const_mul (1 / (1 + gapBA * C))
  rw [mul_one] at hmul
  exact (tendsto_const_nhds (x := (1 : ℝ))).sub hmul

/-- When $\mathcal{R}_{\mathrm{key}} = 2$, $N \ge 32$, and $1 \le \Gamma_{\mathrm{BA}}$, the
repaired high-SNR SOP limit exceeds $1 - 2^{-64}$ (Eq. (32)). -/
theorem singleSubchannelSisoSop_highSnr_approx_bound {N Ncp : ℕ} (hN : 32 ≤ N)
    {gapBA : ℝ} (hgap : 1 ≤ gapBA) :
    1 - (2 : ℝ) ^ (-64 : ℤ) <
      1 - 1 / (1 + gapBA * (2 : ℝ) ^ ((2 : ℝ) * ((N + Ncp : ℕ) : ℝ))) := by
  have hpow_ge : (2 : ℝ) ^ (64 : ℕ) ≤ (2 : ℝ) ^ ((2 : ℝ) * ((N + Ncp : ℕ) : ℝ)) := by
    have hexp : (64 : ℝ) ≤ (2 : ℝ) * ((N + Ncp : ℕ) : ℝ) := by
      have : (32 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have : (0 : ℝ) ≤ (Ncp : ℝ) := Nat.cast_nonneg _
      push_cast
      linarith
    calc (2 : ℝ) ^ (64 : ℕ) = (2 : ℝ) ^ (64 : ℝ) := by norm_cast
      _ ≤ (2 : ℝ) ^ ((2 : ℝ) * ((N + Ncp : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  have hmul : (2 : ℝ) ^ (64 : ℕ) ≤ gapBA * (2 : ℝ) ^ ((2 : ℝ) * ((N + Ncp : ℕ) : ℝ)) :=
    le_trans hpow_ge (le_mul_of_one_le_left (by positivity) hgap)
  have hden : (2 : ℝ) ^ (64 : ℕ) < 1 + gapBA * (2 : ℝ) ^ ((2 : ℝ) * ((N + Ncp : ℕ) : ℝ)) := by
    linarith
  have hinv :
      1 / (1 + gapBA * (2 : ℝ) ^ ((2 : ℝ) * ((N + Ncp : ℕ) : ℝ))) < 1 / ((2 : ℝ) ^ (64 : ℕ)) :=
    one_div_lt_one_div_of_lt (by positivity) hden
  have hzpow : 1 / ((2 : ℝ) ^ (64 : ℕ)) = (2 : ℝ) ^ (-64 : ℤ) := by
    have h64 : (2 : ℝ) ^ (-64 : ℤ) = 1 / ((2 : ℝ) ^ (64 : ℕ)) := by norm_num
    exact h64.symm
  linarith [hzpow ▸ hinv]

/-- For general positive SNR gap $0 < \Gamma_{\mathrm{BA}}$, when $\mathcal{R}_{\mathrm{key}} = 2$
and $N \ge 32$, the repaired high-SNR SOP limit is at least
$1 - (1 + \Gamma_{\mathrm{BA}} 2^{64})^{-1}$ (Eq. (32)). -/
theorem singleSubchannelSisoSop_highSnr_approx_bound_pos {N Ncp : ℕ} (hN : 32 ≤ N)
    {gapBA : ℝ} (hgap : 0 < gapBA) :
    1 - 1 / (1 + gapBA * (2 : ℝ) ^ 64) ≤
      1 - 1 / (1 + gapBA * (2 : ℝ) ^ ((2 : ℝ) * ((N + Ncp : ℕ) : ℝ))) := by
  have hpow_ge : (2 : ℝ) ^ 64 ≤ (2 : ℝ) ^ ((2 : ℝ) * ((N + Ncp : ℕ) : ℝ)) := by
    have hexp : (64 : ℝ) ≤ (2 : ℝ) * ((N + Ncp : ℕ) : ℝ) := by
      have : (32 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have : (0 : ℝ) ≤ (Ncp : ℝ) := Nat.cast_nonneg _
      push_cast
      linarith
    calc (2 : ℝ) ^ 64 = (2 : ℝ) ^ (64 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ ((2 : ℝ) * ((N + Ncp : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  have hden :
      1 + gapBA * (2 : ℝ) ^ 64 ≤
        1 + gapBA * (2 : ℝ) ^ ((2 : ℝ) * ((N + Ncp : ℕ) : ℝ)) := by
    linarith [mul_le_mul_of_nonneg_left hpow_ge hgap.le]
  have hinv :
      1 / (1 + gapBA * (2 : ℝ) ^ ((2 : ℝ) * ((N + Ncp : ℕ) : ℝ))) ≤
        1 / (1 + gapBA * (2 : ℝ) ^ 64) :=
    one_div_le_one_div_of_le (by positivity) hden
  linarith

end Papers.arxiv_2110_08707
