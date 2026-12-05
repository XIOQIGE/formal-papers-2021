module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gennaro Auricchio and Marco Veneroni, "On the Structure of Optimal Transportation Plans between
Discrete Measures", arXiv:2104.13106 (v1), https://arxiv.org/abs/2104.13106. Original paper
copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2104_13106.InfEstimates

/-!
# Power Invariance, Discrete $W^{(\infty)}$–$W_p$ Estimates, and Sharpness

This module formalizes the second half of Section 4 of Auricchio and Veneroni
(`arXiv:2104.13106v1`): power invariance of supremal transport cost, the discrete
$W^{(\infty)}_c$–$W_{c_p}$ estimate and its uniform marginal-gap Euclidean form, a compiling
counterexample illustrating the missing `1 / p` exponent on $W_{c_p}$ in the source statement of
Theorem 5, and the Dirac sharpness witness.

All declarations live in `namespace Papers.arxiv_2104_13106`.

## Main declarations

- **Power invariance of `supTransportCost` (`W^{(∞)}_{c^p} = (W^{(∞)}_c)^p`)**:
  - `Papers.arxiv_2104_13106.supTransportCost_rpow`,
    `Papers.arxiv_2104_13106.supTransportCost_ofReal_rpow`,
    `Papers.arxiv_2104_13106.supTransportCost_edist_rpow`,
    `Papers.arxiv_2104_13106.supTransportCost_edist_rpow_eq_wassersteinEDist_top`.
- **Discrete $W^{(\infty)}_c$–$W_{c_p}$ and uniform-`α` estimates**:
  `Papers.arxiv_2104_13106.IsTrimPlan.minDiffusiveWeight_rpow_mul_supTransportCost_le`,
  `Papers.arxiv_2104_13106.IsTrimPlan.supTransportCost_le_transportCost_rpow_div`,
  `Papers.arxiv_2104_13106.IsTrimPlan.supTransportCost_toReal_le_realTransportCost_rpow_div`,
  `Papers.arxiv_2104_13106.minMarginalGap_rpow_mul_supTransportCost_le`,
  `Papers.arxiv_2104_13106.supTransportCost_le_transportCost_rpow_div_minMarginalGap`,
  `Papers.arxiv_2104_13106.supTransportCost_toReal_le_realTransportCost_rpow_div_minMarginalGap`,
  `Papers.arxiv_2104_13106.minMarginalGap_rpow_mul_wassersteinEDist_top_le`,
  `Papers.arxiv_2104_13106.wassersteinEDist_top_le_div_minMarginalGap`,
  `Papers.arxiv_2104_13106.wassersteinEDist_top_le_div_minMarginalGap_euclidean`.
- **Counterexample for missing `1 / p` exponent on `W_{c_p}`**:
  - `Papers.arxiv_2104_13106.muThm5Err`, `Papers.arxiv_2104_13106.muThm5Err_def`,
    `Papers.arxiv_2104_13106.nuThm5Err`, `Papers.arxiv_2104_13106.nuThm5Err_def`,
    `Papers.arxiv_2104_13106.piThm5Err`, `Papers.arxiv_2104_13106.piThm5Err_def`,
    `Papers.arxiv_2104_13106.mudThm5Err`, `Papers.arxiv_2104_13106.mucThm5Err`,
    `Papers.arxiv_2104_13106.nudThm5Err`, `Papers.arxiv_2104_13106.nucThm5Err`,
    `Papers.arxiv_2104_13106.h1Thm5Err`, `Papers.arxiv_2104_13106.h2Thm5Err`,
    `Papers.arxiv_2104_13106.isProbabilityMeasure_muThm5Err`,
    `Papers.arxiv_2104_13106.isProbabilityMeasure_nuThm5Err`,
    `Papers.arxiv_2104_13106.isTrimPlan_piThm5Err`,
    `Papers.arxiv_2104_13106.isDiffusiveDecomposition_thm5Err`,
    `Papers.arxiv_2104_13106.minDiffusiveWeight_thm5Err_eq`,
    `Papers.arxiv_2104_13106.minMarginalGap_thm5Err_eq`,
    `Papers.arxiv_2104_13106.transportCost_c2_thm5Err_eq`,
    `Papers.arxiv_2104_13106.supTransportCost_c_thm5Err_eq`,
    `Papers.arxiv_2104_13106.thm5Err_literal_bound_false`,
    `Papers.arxiv_2104_13106.thm5Err_literal_realTransportCost_bound_false`,
    `Papers.arxiv_2104_13106.thm5Err_literal_bound_false_of_le_minDiffusiveWeight`.
- **Dirac sharpness witness**:
  - `Papers.arxiv_2104_13106.isTrimPlan_dirac_dirac`,
    `Papers.arxiv_2104_13106.isDiffusiveDecomposition_dirac_dirac`,
    `Papers.arxiv_2104_13106.remark4_euclidean_sharpness`.

## Source correspondence

- `corpeofpaper.tex` (`arXiv:2104.13106v1`, Section 4,
  lines 441–510):
  - Lemma 4 (``, `lines 441–459`):
    `Papers.arxiv_2104_13106.supTransportCost_rpow`,
    `Papers.arxiv_2104_13106.supTransportCost_ofReal_rpow`.
  - Theorem 5 (``, `lines 463–486`) and unnumbered remark
    (`lines 489–498`):
    `Papers.arxiv_2104_13106.IsTrimPlan.supTransportCost_le_transportCost_rpow_div`,
    `Papers.arxiv_2104_13106.IsTrimPlan.supTransportCost_toReal_le_realTransportCost_rpow_div`,
    `Papers.arxiv_2104_13106.supTransportCost_le_transportCost_rpow_div_minMarginalGap`,
    `Papers.arxiv_2104_13106.wassersteinEDist_top_le_div_minMarginalGap`,
    `Papers.arxiv_2104_13106.wassersteinEDist_top_le_div_minMarginalGap_euclidean`.
  - Remark 4 (`lines 500–510`): `Papers.arxiv_2104_13106.remark4_euclidean_sharpness`.

## Formalization Notes

1. **Theorem 5 (``, `line 468`, and `line 491`)**: Using the source's
   definition `W_{c_p}(μ, ν) = inf_π ∫ c^p dπ` (`basicnotions.tex` line 54), the right-hand side
   omits the `1 / p` exponent on `W_{c_p}(μ, ν)` (compare `line 480`, which writes `W_{c_p}^p`).
   For `c(x, y) = ‖x - y‖` on `ℝ`, `p = 2`, `μ = 1/3 δ_0 + 2/3 δ_{1/2}`, and
   `ν = 2/3 δ_0 + 1/3 δ_{1/2}`, `W_c^{(∞)} = 1/2`, `W_{c_2} = 1/12`, and `α_2 = 1/3`, giving
   `W_{c_2} / α_2^{1/2} = √3 / 12 < 1/2 = W_c^{(∞)}` (`thm5Err_literal_bound_false`,
   `thm5Err_literal_realTransportCost_bound_false`, and
   `thm5Err_literal_bound_false_of_le_minDiffusiveWeight`). The repaired estimate reads
   `W_c^{(∞)}(μ, ν) ≤ (W_{c_p}(μ, ν))^{1/p} / α_p^{1/p}`. -/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2104_13106

/-! ### 1. Power invariance of `supTransportCost` -/

/-- **Power invariance of `supTransportCost`.** Raising a nonnegative `ℝ≥0∞`-valued cost to any
positive real power `p > 0` raises the supremal transport cost to the `p`-th power. -/
theorem supTransportCost_rpow {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (c : X × Y → ℝ≥0∞) (μ : Measure X) (ν : Measure Y) {p : ℝ} (hp : 0 < p) :
    supTransportCost (fun z ↦ c z ^ p) μ ν = (supTransportCost c μ ν) ^ p := by
  simp only [supTransportCost_def]
  have hstep : ∀ π : Measure (X × Y),
      essSup (fun z ↦ c z ^ p) π = (essSup c π) ^ p := fun π ↦
    ((ENNReal.orderIsoRpow p hp).essSup_apply c π).symm
  simp_rw [hstep, ← ENNReal.iInf_rpow_of_pos hp]

section Lemma4Real

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- **Power invariance for nonnegative real costs.** For `c : X × Y → ℝ` with `∀ z, 0 ≤ c z` and
`p > 0`,
`supTransportCost (ENNReal.ofReal ∘ c^p) μ ν = (supTransportCost (ENNReal.ofReal ∘ c) μ ν)^p`. -/
theorem supTransportCost_ofReal_rpow {c : X × Y → ℝ} (hc : ∀ z, 0 ≤ c z)
    (μ : Measure X) (ν : Measure Y) {p : ℝ} (hp : 0 < p) :
    supTransportCost (fun z ↦ ENNReal.ofReal (c z ^ p)) μ ν =
      (supTransportCost (fun z ↦ ENNReal.ofReal (c z)) μ ν) ^ p := by
  have heq : (fun z ↦ ENNReal.ofReal (c z ^ p)) = fun z ↦ ENNReal.ofReal (c z) ^ p :=
    funext fun z ↦ (ENNReal.ofReal_rpow_of_nonneg (hc z) hp.le).symm
  rw [heq]
  exact supTransportCost_rpow (fun z ↦ ENNReal.ofReal (c z)) μ ν hp

end Lemma4Real

section Lemma4Metric

/-- **Power invariance for `edist` costs.** For `0 < p` on a space with `PseudoEMetricSpace`,
`supTransportCost (edist^p) μ ν = (supTransportCost edist μ ν)^p`. -/
theorem supTransportCost_edist_rpow {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (ν : Measure X) {p : ℝ} (hp : 0 < p) :
    supTransportCost (fun z : X × X ↦ edist z.1 z.2 ^ p) μ ν =
      (supTransportCost (fun z : X × X ↦ edist z.1 z.2) μ ν) ^ p :=
  supTransportCost_rpow (fun z : X × X ↦ edist z.1 z.2) μ ν hp

/-- **`W_∞` power identity.** When `edist` is jointly measurable,
`supTransportCost (edist^p) μ ν = (TauCeti.wassersteinEDist ∞ μ ν)^p`. -/
theorem supTransportCost_edist_rpow_eq_wassersteinEDist_top
    {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    (μ ν : Measure X) {p : ℝ} (hp : 0 < p) :
    supTransportCost (fun z : X × X ↦ edist z.1 z.2 ^ p) μ ν =
      (TauCeti.wassersteinEDist ∞ μ ν) ^ p := by
  rw [supTransportCost_edist_rpow μ ν hp, supTransportCost_eq_wassersteinEDist_top hd]

end Lemma4Metric

/-! ### 2. Discrete $W^{(\infty)}_c$–$W_{c_p}$ and uniform-`α` estimates -/

section Theorem5

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSingletonClass X] [MeasurableSingletonClass Y]

private lemma rpow_inv_mul_le_of_mul_rpow_le {α W T : ℝ≥0∞} {p : ℝ} (hp : 0 < p)
    (h : α * W ^ p ≤ T) :
    α ^ (1 / p) * W ≤ T ^ (1 / p) := by
  have hp' : 0 ≤ 1 / p := by positivity
  calc
    α ^ (1 / p) * W = α ^ (1 / p) * (W ^ p) ^ (1 / p) := by
      rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]
    _ = (α * W ^ p) ^ (1 / p) := (ENNReal.mul_rpow_of_nonneg α (W ^ p) hp').symm
    _ ≤ T ^ (1 / p) := ENNReal.rpow_le_rpow h hp'

/-- **Discrete $W_c^{(\infty)}$–$W_{c^p}$ estimate (product form).** Given a nonnegative cost
`c : X × Y → ℝ`, `p > 0`, a `c^p`-trim plan `π`, and a diffusive decomposition of `π`,
`(minDiffusiveWeight μd νd)^(1/p) * W_c^{(∞)}(μ, ν) ≤ (W_{c^p}(μ, ν))^(1/p)`. -/
theorem IsTrimPlan.minDiffusiveWeight_rpow_mul_supTransportCost_le
    {c : X × Y → ℝ} (hc : ∀ z, 0 ≤ c z) {p : ℝ} (hp : 0 < p)
    {π : Measure (X × Y)} {μ μd μc : Measure X} {ν νd νc : Measure Y}
    {h₁ : X → Y} {h₂ : Y → X}
    (hπ : IsTrimPlan (fun z ↦ c z ^ p) π μ ν)
    (hdec : IsDiffusiveDecomposition π μ μd μc ν νd νc h₁ h₂)
    (hμ : IsFinitelySupported μ) (hν : IsFinitelySupported ν) :
    minDiffusiveWeight μd νd ^ (1 / p) *
        supTransportCost (fun z ↦ ENNReal.ofReal (c z)) μ ν ≤
      TauCeti.transportCost (fun z ↦ ENNReal.ofReal (c z ^ p)) μ ν ^ (1 / p) := by
  have hc_pow : ∀ z, 0 ≤ c z ^ p := fun z ↦ Real.rpow_nonneg (hc z) p
  have hcor1 := hπ.minDiffusiveWeight_mul_sup_le_transportCost hc_pow hdec hμ hν
  rw [supTransportCost_ofReal_rpow hc μ ν hp] at hcor1
  exact rpow_inv_mul_le_of_mul_rpow_le hp hcor1

/-- **Discrete $W_c^{(\infty)}$–$W_{c^p}$ estimate (division form).** For `c ≥ 0`, `p > 0`, and
nonzero finitely supported `μ, ν`, `W_c^{(∞)}(μ, ν) ≤ (W_{c^p}(μ, ν))^(1/p) / α_p^(1/p)`. -/
theorem IsTrimPlan.supTransportCost_le_transportCost_rpow_div
    {c : X × Y → ℝ} (hc : ∀ z, 0 ≤ c z) {p : ℝ} (hp : 0 < p)
    {π : Measure (X × Y)} {μ μd μc : Measure X} {ν νd νc : Measure Y}
    {h₁ : X → Y} {h₂ : Y → X}
    (hπ : IsTrimPlan (fun z ↦ c z ^ p) π μ ν)
    (hdec : IsDiffusiveDecomposition π μ μd μc ν νd νc h₁ h₂)
    (hμ : IsFinitelySupported μ) (hν : IsFinitelySupported ν) (hμ₀ : μ ≠ 0) :
    supTransportCost (fun z ↦ ENNReal.ofReal (c z)) μ ν ≤
      TauCeti.transportCost (fun z ↦ ENNReal.ofReal (c z ^ p)) μ ν ^ (1 / p) /
        minDiffusiveWeight μd νd ^ (1 / p) := by
  have hμd := hμ.of_le hdec.left_diffusive_le
  have hνd := hν.of_le hdec.right_diffusive_le
  have hne := hdec.ne_zero_or_ne_zero hπ.isCoupling hμ₀
  have hpos : minDiffusiveWeight μd νd ^ (1 / p) ≠ 0 :=
    (ENNReal.rpow_pos (hμd.minDiffusiveWeight_pos hνd hne)
      (hμd.minDiffusiveWeight_ne_top hνd hne)).ne'
  have htop : minDiffusiveWeight μd νd ^ (1 / p) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (hμd.minDiffusiveWeight_ne_top hνd hne)
  rw [ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl htop), mul_comm]
  exact hπ.minDiffusiveWeight_rpow_mul_supTransportCost_le hc hp hdec hμ hν

/-- **Discrete $W_c^{(\infty)}$–$W_{c^p}$ estimate (`realTransportCost` form).** For `c ≥ 0`,
`p > 0`, and nonzero finitely supported equal-mass `μ, ν`,
`W_c^{(∞)}(μ, ν).toReal ≤ (realTransportCost (c^p) μ ν)^(1/p) / α_p.toReal^(1/p)`. -/
theorem IsTrimPlan.supTransportCost_toReal_le_realTransportCost_rpow_div
    {c : X × Y → ℝ} (hc : ∀ z, 0 ≤ c z) {p : ℝ} (hp : 0 < p)
    {π : Measure (X × Y)} {μ μd μc : Measure X} {ν νd νc : Measure Y}
    {h₁ : X → Y} {h₂ : Y → X}
    (hπ : IsTrimPlan (fun z ↦ c z ^ p) π μ ν)
    (hdec : IsDiffusiveDecomposition π μ μd μc ν νd νc h₁ h₂)
    (hμ : IsFinitelySupported μ) (hν : IsFinitelySupported ν) (hμ₀ : μ ≠ 0) :
    (supTransportCost (fun z ↦ ENNReal.ofReal (c z)) μ ν).toReal ≤
      realTransportCost (fun z ↦ c z ^ p) μ ν ^ (1 / p) /
        (minDiffusiveWeight μd νd).toReal ^ (1 / p) := by
  have hμd := hμ.of_le hdec.left_diffusive_le
  have hνd := hν.of_le hdec.right_diffusive_le
  have hne := hdec.ne_zero_or_ne_zero hπ.isCoupling hμ₀
  have hα_top : minDiffusiveWeight μd νd ≠ ⊤ := hμd.minDiffusiveWeight_ne_top hνd hne
  have hc_pow : ∀ z, 0 ≤ c z ^ p := fun z ↦ Real.rpow_nonneg (hc z) p
  have htc_top : TauCeti.transportCost (fun z ↦ ENNReal.ofReal (c z ^ p)) μ ν ≠ ⊤ := by
    rw [hμ.transportCost_ofReal_eq hc_pow hν hπ.isCoupling.measure_univ_eq]
    exact ENNReal.ofReal_ne_top
  have hdiv_top :
      TauCeti.transportCost (fun z ↦ ENNReal.ofReal (c z ^ p)) μ ν ^ (1 / p) /
          minDiffusiveWeight μd νd ^ (1 / p) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) htc_top)
      (ENNReal.rpow_pos (hμd.minDiffusiveWeight_pos hνd hne) hα_top).ne'
  have hle := ENNReal.toReal_mono hdiv_top
    (hπ.supTransportCost_le_transportCost_rpow_div hc hp hdec hμ hν hμ₀)
  simp_rw [ENNReal.toReal_div, ← ENNReal.toReal_rpow] at hle
  rwa [← hμ.realTransportCost_eq_toReal_transportCost hc_pow hν] at hle

/-- **Uniform marginal-gap estimate (product form).** Using `α = minMarginalGap μ ν`,
`(minMarginalGap μ ν)^(1/p) * W_c^{(∞)}(μ, ν) ≤ (W_{c^p}(μ, ν))^(1/p)` for all `p > 0`. -/
theorem minMarginalGap_rpow_mul_supTransportCost_le
    {c : X × Y → ℝ} (hc : ∀ z, 0 ≤ c z) {p : ℝ} (hp : 0 < p)
    {μ : Measure X} {ν : Measure Y}
    (hμ : IsFinitelySupported μ) (hν : IsFinitelySupported ν) (hμ₀ : μ ≠ 0)
    (hmass : μ Set.univ = ν Set.univ) :
    minMarginalGap μ ν ^ (1 / p) *
        supTransportCost (fun z ↦ ENNReal.ofReal (c z)) μ ν ≤
      TauCeti.transportCost (fun z ↦ ENNReal.ofReal (c z ^ p)) μ ν ^ (1 / p) := by
  obtain ⟨π, hπ⟩ := exists_isTrimPlan (fun z ↦ c z ^ p) hμ hν hmass
  obtain ⟨μd, μc, νd, νc, h₁, h₂, -, -, hdec, hgap⟩ :=
    hπ.exists_diffusiveDecomposition_minDiffusiveWeight_ge hμ hν hμ₀
  have hpow : minMarginalGap μ ν ^ (1 / p) ≤ minDiffusiveWeight μd νd ^ (1 / p) :=
    ENNReal.rpow_le_rpow hgap (by positivity)
  have hmul :
      minMarginalGap μ ν ^ (1 / p) * supTransportCost (fun z ↦ ENNReal.ofReal (c z)) μ ν ≤
        minDiffusiveWeight μd νd ^ (1 / p) *
          supTransportCost (fun z ↦ ENNReal.ofReal (c z)) μ ν := by gcongr
  exact hmul.trans (hπ.minDiffusiveWeight_rpow_mul_supTransportCost_le hc hp hdec hμ hν)

/-- **Uniform marginal-gap estimate (division form).** For `c ≥ 0` and `p > 0`,
`W_c^{(∞)}(μ, ν) ≤ (W_{c^p}(μ, ν))^(1/p) / (minMarginalGap μ ν)^(1/p)`. -/
theorem supTransportCost_le_transportCost_rpow_div_minMarginalGap
    {c : X × Y → ℝ} (hc : ∀ z, 0 ≤ c z) {p : ℝ} (hp : 0 < p)
    {μ : Measure X} {ν : Measure Y}
    (hμ : IsFinitelySupported μ) (hν : IsFinitelySupported ν) (hμ₀ : μ ≠ 0)
    (hmass : μ Set.univ = ν Set.univ) :
    supTransportCost (fun z ↦ ENNReal.ofReal (c z)) μ ν ≤
      TauCeti.transportCost (fun z ↦ ENNReal.ofReal (c z ^ p)) μ ν ^ (1 / p) /
        minMarginalGap μ ν ^ (1 / p) := by
  have hpos : minMarginalGap μ ν ^ (1 / p) ≠ 0 :=
    (ENNReal.rpow_pos (hμ.minMarginalGap_pos hν hμ₀) (hμ.minMarginalGap_ne_top hν hμ₀)).ne'
  have htop : minMarginalGap μ ν ^ (1 / p) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (hμ.minMarginalGap_ne_top hν hμ₀)
  rw [ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl htop), mul_comm]
  exact minMarginalGap_rpow_mul_supTransportCost_le hc hp hμ hν hμ₀ hmass

/-- **Uniform marginal-gap estimate (`realTransportCost` form).** For `c ≥ 0` and `p > 0`,
`(W_c^{(∞)}(μ, ν)).toReal ≤ (realTransportCost (c^p) μ ν)^(1/p) / α_*.toReal^(1/p)`. -/
theorem supTransportCost_toReal_le_realTransportCost_rpow_div_minMarginalGap
    {c : X × Y → ℝ} (hc : ∀ z, 0 ≤ c z) {p : ℝ} (hp : 0 < p)
    {μ : Measure X} {ν : Measure Y}
    (hμ : IsFinitelySupported μ) (hν : IsFinitelySupported ν) (hμ₀ : μ ≠ 0)
    (hmass : μ Set.univ = ν Set.univ) :
    (supTransportCost (fun z ↦ ENNReal.ofReal (c z)) μ ν).toReal ≤
      realTransportCost (fun z ↦ c z ^ p) μ ν ^ (1 / p) /
        (minMarginalGap μ ν).toReal ^ (1 / p) := by
  have hc_pow : ∀ z, 0 ≤ c z ^ p := fun z ↦ Real.rpow_nonneg (hc z) p
  have htc_top : TauCeti.transportCost (fun z ↦ ENNReal.ofReal (c z ^ p)) μ ν ≠ ⊤ := by
    rw [hμ.transportCost_ofReal_eq hc_pow hν hmass]
    exact ENNReal.ofReal_ne_top
  have hdiv_top :
      TauCeti.transportCost (fun z ↦ ENNReal.ofReal (c z ^ p)) μ ν ^ (1 / p) /
          minMarginalGap μ ν ^ (1 / p) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) htc_top)
      (ENNReal.rpow_pos (hμ.minMarginalGap_pos hν hμ₀) (hμ.minMarginalGap_ne_top hν hμ₀)).ne'
  have hle := ENNReal.toReal_mono hdiv_top
    (supTransportCost_le_transportCost_rpow_div_minMarginalGap hc hp hμ hν hμ₀ hmass)
  simp_rw [ENNReal.toReal_div, ← ENNReal.toReal_rpow] at hle
  rwa [← hμ.realTransportCost_eq_toReal_transportCost hc_pow hν] at hle

end Theorem5

section MetricTheorem5

/-- **Discrete Bouchitté–Jimenez–Mahadevan estimate in `TauCeti.wassersteinEDist` (product form).**
On a pseudometric space with measurable singletons and jointly measurable `edist`, for finitely
supported equal-mass measures `μ, ν` (`μ ≠ 0`) and `0 < p < ∞`,
`(minMarginalGap μ ν)^(1/p) * W_∞(μ, ν) ≤ W_p(μ, ν)`. -/
theorem minMarginalGap_rpow_mul_wassersteinEDist_top_le
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    {μ ν : Measure X} (hμ : IsFinitelySupported μ) (hν : IsFinitelySupported ν)
    (hμ₀ : μ ≠ 0) (hmass : μ Set.univ = ν Set.univ) :
    minMarginalGap μ ν ^ (1 / p.toReal) * TauCeti.wassersteinEDist ∞ μ ν ≤
      TauCeti.wassersteinEDist p μ ν := by
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have h := minMarginalGap_rpow_mul_supTransportCost_le
    (c := fun z : X × X ↦ dist z.1 z.2) (fun _ ↦ dist_nonneg) hr hμ hν hμ₀ hmass
  have hsup : supTransportCost (fun z : X × X ↦ ENNReal.ofReal (dist z.1 z.2)) μ ν =
      TauCeti.wassersteinEDist ∞ μ ν := by
    have heq : (fun z : X × X ↦ ENNReal.ofReal (dist z.1 z.2)) = fun z ↦ edist z.1 z.2 :=
      funext fun z ↦ (edist_dist z.1 z.2).symm
    rw [heq]
    exact hμ.supTransportCost_edist_eq_wassersteinEDist_top hν
  have htc : TauCeti.transportCost (fun z : X × X ↦ ENNReal.ofReal (dist z.1 z.2 ^ p.toReal)) μ ν ^
      (1 / p.toReal) = TauCeti.wassersteinEDist p μ ν := by
    have heq : (fun z : X × X ↦ ENNReal.ofReal (dist z.1 z.2 ^ p.toReal)) =
        fun z ↦ edist z.1 z.2 ^ p.toReal :=
      funext fun z ↦ by rw [← ENNReal.ofReal_rpow_of_nonneg dist_nonneg hr.le, edist_dist]
    rw [heq]
    exact (TauCeti.wassersteinEDist_eq_transportCost_rpow hd hp0 hp μ ν).symm
  rwa [hsup, htc] at h

/-- **Discrete Bouchitté–Jimenez–Mahadevan estimate in `TauCeti.wassersteinEDist` (division form).**
`W_∞(μ, ν) ≤ W_p(μ, ν) / (minMarginalGap μ ν)^(1/p)`. -/
theorem wassersteinEDist_top_le_div_minMarginalGap
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    {μ ν : Measure X} (hμ : IsFinitelySupported μ) (hν : IsFinitelySupported ν)
    (hμ₀ : μ ≠ 0) (hmass : μ Set.univ = ν Set.univ) :
    TauCeti.wassersteinEDist ∞ μ ν ≤
      TauCeti.wassersteinEDist p μ ν / minMarginalGap μ ν ^ (1 / p.toReal) := by
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hpos : minMarginalGap μ ν ^ (1 / p.toReal) ≠ 0 :=
    (ENNReal.rpow_pos (hμ.minMarginalGap_pos hν hμ₀) (hμ.minMarginalGap_ne_top hν hμ₀)).ne'
  have htop : minMarginalGap μ ν ^ (1 / p.toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (hμ.minMarginalGap_ne_top hν hμ₀)
  rw [ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl htop), mul_comm]
  exact minMarginalGap_rpow_mul_wassersteinEDist_top_le hd hp0 hp hμ hν hμ₀ hmass

/-- **Euclidean specialization of the discrete $W_\infty$–$W_p$ estimate.** On
`EuclideanSpace ℝ (Fin d)` for `1 ≤ p < ∞`,
`W_∞(μ, ν) ≤ W_p(μ, ν) / (minMarginalGap μ ν)^(1/p)`. -/
theorem wassersteinEDist_top_le_div_minMarginalGap_euclidean
    {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsFinitelySupported μ) (hν : IsFinitelySupported ν)
    (hμ₀ : μ ≠ 0) (hmass : μ Set.univ = ν Set.univ) :
    TauCeti.wassersteinEDist ∞ μ ν ≤
      TauCeti.wassersteinEDist p μ ν / minMarginalGap μ ν ^ (1 / p.toReal) :=
  wassersteinEDist_top_le_div_minMarginalGap measurable_edist (zero_lt_one.trans_le hp).ne'
    hp_top hμ hν hμ₀ hmass

end MetricTheorem5

/-! ### 3. Counterexample for missing `1 / p` exponent on `W_{c_p}` -/

section Thm5Erratum

private abbrev thm5A0 : EuclideanSpace ℝ (Fin 1) := !₂[0]
private abbrev thm5A1 : EuclideanSpace ℝ (Fin 1) := !₂[1 / 2]

private lemma thm5A_ne : thm5A0 ≠ thm5A1 := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
  dsimp only [thm5A0, thm5A1] at h0
  simp at h0

private lemma thm5_norm_sq : ‖thm5A0 - thm5A1‖ ^ 2 = (1 / 4 : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
  dsimp only [thm5A0, thm5A1]
  simp
  norm_num

private lemma thm5_norm : ‖thm5A0 - thm5A1‖ = (1 / 2 : ℝ) := by
  have hsq : ‖thm5A0 - thm5A1‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
    rw [thm5_norm_sq]; norm_num
  nlinarith [norm_nonneg (thm5A0 - thm5A1)]

/-- Source probability measure `1/3 δ_0 + 2/3 δ_{1/2}` on `EuclideanSpace ℝ (Fin 1)`. -/
@[expose] def muThm5Err : Measure (EuclideanSpace ℝ (Fin 1)) :=
  (1 / 3 : ℝ≥0∞) • Measure.dirac (!₂[0] : EuclideanSpace ℝ (Fin 1)) +
    (2 / 3 : ℝ≥0∞) • Measure.dirac !₂[1 / 2]

/-- Definitional equation for `muThm5Err`. -/
theorem muThm5Err_def :
    muThm5Err = (1 / 3 : ℝ≥0∞) • Measure.dirac (!₂[0] : EuclideanSpace ℝ (Fin 1)) +
      (2 / 3 : ℝ≥0∞) • Measure.dirac !₂[1 / 2] := rfl

/-- Target probability measure `2/3 δ_0 + 1/3 δ_{1/2}` on `EuclideanSpace ℝ (Fin 1)`. -/
@[expose] def nuThm5Err : Measure (EuclideanSpace ℝ (Fin 1)) :=
  (2 / 3 : ℝ≥0∞) • Measure.dirac (!₂[0] : EuclideanSpace ℝ (Fin 1)) +
    (1 / 3 : ℝ≥0∞) • Measure.dirac !₂[1 / 2]

/-- Definitional equation for `nuThm5Err`. -/
theorem nuThm5Err_def :
    nuThm5Err = (2 / 3 : ℝ≥0∞) • Measure.dirac (!₂[0] : EuclideanSpace ℝ (Fin 1)) +
      (1 / 3 : ℝ≥0∞) • Measure.dirac !₂[1 / 2] := rfl

/-- Trim optimal plan `1/3 δ_{(0,0)} + 1/3 δ_{(1/2,1/2)} + 1/3 δ_{(1/2,0)}` for quadratic cost. -/
@[expose] def piThm5Err : Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
  (1 / 3 : ℝ≥0∞) • Measure.dirac ((!₂[0] : EuclideanSpace ℝ (Fin 1)), !₂[0]) +
    (1 / 3 : ℝ≥0∞) • Measure.dirac (!₂[1 / 2], !₂[1 / 2]) +
    (1 / 3 : ℝ≥0∞) • Measure.dirac (!₂[1 / 2], !₂[0])

/-- Definitional equation for `piThm5Err`. -/
theorem piThm5Err_def :
    piThm5Err = (1 / 3 : ℝ≥0∞) • Measure.dirac ((!₂[0] : EuclideanSpace ℝ (Fin 1)), !₂[0]) +
      (1 / 3 : ℝ≥0∞) • Measure.dirac (!₂[1 / 2], !₂[1 / 2]) +
      (1 / 3 : ℝ≥0∞) • Measure.dirac (!₂[1 / 2], !₂[0]) := rfl

/-- Left diffusive part `1/3 δ_0 + 1/3 δ_{1/2}` for `piThm5Err`. -/
@[expose] def mudThm5Err : Measure (EuclideanSpace ℝ (Fin 1)) :=
  (1 / 3 : ℝ≥0∞) • Measure.dirac (!₂[0] : EuclideanSpace ℝ (Fin 1)) +
    (1 / 3 : ℝ≥0∞) • Measure.dirac !₂[1 / 2]

/-- Left concentrating part `1/3 δ_{1/2}` for `piThm5Err`. -/
@[expose] def mucThm5Err : Measure (EuclideanSpace ℝ (Fin 1)) :=
  (1 / 3 : ℝ≥0∞) • Measure.dirac !₂[1 / 2]

/-- Right diffusive part `1/3 δ_0` for `piThm5Err`. -/
@[expose] def nudThm5Err : Measure (EuclideanSpace ℝ (Fin 1)) :=
  (1 / 3 : ℝ≥0∞) • Measure.dirac !₂[0]

/-- Right concentrating part `1/3 δ_0 + 1/3 δ_{1/2}` for `piThm5Err`. -/
@[expose] def nucThm5Err : Measure (EuclideanSpace ℝ (Fin 1)) :=
  (1 / 3 : ℝ≥0∞) • Measure.dirac (!₂[0] : EuclideanSpace ℝ (Fin 1)) +
    (1 / 3 : ℝ≥0∞) • Measure.dirac !₂[1 / 2]

/-- Forward diffusive map `id` for `piThm5Err`. -/
@[expose] def h1Thm5Err : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id

/-- Backward diffusive map `fun _ ↦ !₂[1/2]` for `piThm5Err`. -/
@[expose] def h2Thm5Err : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ !₂[1 / 2]

private lemma ennreal_third_add_third : (1 / 3 : ℝ≥0∞) + 1 / 3 = 2 / 3 := by
  have h1 : (1 / 3 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by simp) (by norm_num)
  have h2 : (2 / 3 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top ENNReal.ofNat_ne_top (by norm_num)
  refine (ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.2 ⟨h1, h1⟩) h2).1 ?_
  rw [ENNReal.toReal_add h1 h1, ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_ofNat, ENNReal.toReal_ofNat]
  norm_num

private lemma ennreal_third_add_two_thirds' : (1 / 3 : ℝ≥0∞) + 2 / 3 = 1 := by
  have h1 : (1 / 3 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by simp) (by norm_num)
  have h2 : (2 / 3 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top ENNReal.ofNat_ne_top (by norm_num)
  refine (ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.2 ⟨h1, h2⟩) (by simp)).1 ?_
  rw [ENNReal.toReal_add h1 h2, ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_ofNat, ENNReal.toReal_ofNat]
  norm_num

private lemma ennreal_third_add_eq_two_thirds {x : ℝ≥0∞} (hx : x ≠ ⊤) (h : 1 / 3 + x = 2 / 3) :
    x = 1 / 3 := by
  have h1 : (1 / 3 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by simp) (by norm_num)
  have h2 : (2 / 3 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top ENNReal.ofNat_ne_top (by norm_num)
  have hto := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add h1 hx, ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_ofNat, ENNReal.toReal_ofNat] at hto
  refine (ENNReal.toReal_eq_toReal_iff' hx h1).1 ?_
  rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  linarith

/-- `muThm5Err` is a probability measure. -/
theorem isProbabilityMeasure_muThm5Err : IsProbabilityMeasure muThm5Err := by
  refine ⟨?_⟩
  simp only [muThm5Err_def, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact ennreal_third_add_two_thirds'

/-- `nuThm5Err` is a probability measure. -/
theorem isProbabilityMeasure_nuThm5Err : IsProbabilityMeasure nuThm5Err := by
  refine ⟨?_⟩
  simp only [nuThm5Err_def, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one, add_comm]
  exact ennreal_third_add_two_thirds'

private lemma isFinitelySupported_muThm5Err : IsFinitelySupported muThm5Err := by
  rw [muThm5Err_def]
  exact IsFinitelySupported.add
    ((isFinitelySupported_dirac thm5A0).smul (ENNReal.div_ne_top (by simp) (by norm_num)))
    ((isFinitelySupported_dirac thm5A1).smul
      (ENNReal.div_ne_top ENNReal.ofNat_ne_top (by norm_num)))

private lemma isFinitelySupported_nuThm5Err : IsFinitelySupported nuThm5Err := by
  rw [nuThm5Err_def]
  exact IsFinitelySupported.add
    ((isFinitelySupported_dirac thm5A0).smul
      (ENNReal.div_ne_top ENNReal.ofNat_ne_top (by norm_num)))
    ((isFinitelySupported_dirac thm5A1).smul (ENNReal.div_ne_top (by simp) (by norm_num)))

private lemma isCoupling_piThm5Err : TauCeti.IsCoupling piThm5Err muThm5Err nuThm5Err := by
  have hm : ∀ p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
      AEMeasurable Prod.fst (Measure.dirac p) := fun _ ↦ measurable_fst.aemeasurable
  have hs : ∀ p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
      AEMeasurable Prod.snd (Measure.dirac p) := fun _ ↦ measurable_snd.aemeasurable
  constructor
  · rw [piThm5Err_def, muThm5Err_def, Measure.fst, Measure.map_add _ _ measurable_fst,
      Measure.map_add _ _ measurable_fst, Measure.map_smul _ (hm _), Measure.map_smul _ (hm _),
      Measure.map_smul _ (hm _), Measure.map_dirac' measurable_fst,
      Measure.map_dirac' measurable_fst, Measure.map_dirac' measurable_fst, add_assoc, ← add_smul,
      ennreal_third_add_third]
  · rw [piThm5Err_def, nuThm5Err_def, Measure.snd, Measure.map_add _ _ measurable_snd,
      Measure.map_add _ _ measurable_snd, Measure.map_smul _ (hs _), Measure.map_smul _ (hs _),
      Measure.map_smul _ (hs _), Measure.map_dirac' measurable_snd,
      Measure.map_dirac' measurable_snd, Measure.map_dirac' measurable_snd, add_right_comm,
      ← add_smul, ennreal_third_add_third, add_comm]

private lemma thm5_dirac_ne {a b : EuclideanSpace ℝ (Fin 1)} (h : a ≠ b) :
    Measure.dirac a {b} = 0 := by
  rw [Measure.dirac_apply' _ (measurableSet_singleton b),
    Set.indicator_of_notMem (by simpa [eq_comm] using h)]

private lemma thm5_coupling_subset
    {σ : Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))}
    (hσ : TauCeti.IsCoupling σ muThm5Err nuThm5Err) :
    atomSupport σ ⊆ (({thm5A0, thm5A1} ×ˢ {thm5A0, thm5A1} : Finset _) : Set _) := by
  intro z hz
  have hp := atomSupport_subset_prod_of_isCoupling hσ hz
  rw [Set.mem_prod] at hp
  have h1 : z.1 = thm5A0 ∨ z.1 = thm5A1 := by
    by_contra hna; push Not at hna
    exact mem_atomSupport_iff.1 hp.1 (by
      rw [muThm5Err_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        thm5_dirac_ne hna.1.symm, thm5_dirac_ne hna.2.symm, mul_zero, mul_zero, zero_add])
  have h2 : z.2 = thm5A0 ∨ z.2 = thm5A1 := by
    by_contra hnb; push Not at hnb
    exact mem_atomSupport_iff.1 hp.2 (by
      rw [nuThm5Err_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        thm5_dirac_ne hnb.1.symm, thm5_dirac_ne hnb.2.symm, mul_zero, mul_zero, zero_add])
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]

private lemma thm5_coupling_marginals
    {σ : Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))}
    (hσ : TauCeti.IsCoupling σ muThm5Err nuThm5Err) :
    σ {(thm5A0, thm5A0)} + σ {(thm5A0, thm5A1)} = 1 / 3 ∧
      σ {(thm5A0, thm5A0)} + σ {(thm5A1, thm5A0)} = 2 / 3 ∧
      σ {(thm5A1, thm5A0)} + σ {(thm5A1, thm5A1)} = 2 / 3 := by
  have hσfin := isFinitelySupported_muThm5Err.isFinitelySupported_coupling
    isFinitelySupported_nuThm5Err hσ
  have hσeq := hσfin.eq_sum_dirac_of_subset (thm5_coupling_subset hσ)
  have hμ0 : muThm5Err {thm5A0} = 1 / 3 := by
    rw [muThm5Err_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_singleton _), thm5_dirac_ne thm5A_ne.symm, mul_one,
      mul_zero, add_zero]
  have hμ1 : muThm5Err {thm5A1} = 2 / 3 := by
    rw [muThm5Err_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      thm5_dirac_ne thm5A_ne, Measure.dirac_apply_of_mem (Set.mem_singleton _), mul_zero,
      mul_one, zero_add]
  have hν0 : nuThm5Err {thm5A0} = 2 / 3 := by
    rw [nuThm5Err_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_singleton _), thm5_dirac_ne thm5A_ne.symm, mul_one,
      mul_zero, add_zero]
  have heval_fst : ∀ a,
      (∑ z ∈ {thm5A0, thm5A1} ×ˢ {thm5A0, thm5A1}, σ {z} • Measure.dirac z) ({a} ×ˢ Set.univ) =
        (if thm5A0 = a then σ {(thm5A0, thm5A0)} + σ {(thm5A0, thm5A1)} else 0) +
          (if thm5A1 = a then σ {(thm5A1, thm5A0)} + σ {(thm5A1, thm5A1)} else 0) := fun a ↦ by
    simp only [sum_apply, smul_apply, smul_eq_mul, Finset.sum_product,
      Measure.dirac_apply' _ ((measurableSet_singleton a).prod MeasurableSet.univ),
      Set.indicator_apply, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true]
    rw [Finset.sum_pair thm5A_ne, Finset.sum_pair thm5A_ne, Finset.sum_pair thm5A_ne]
    by_cases h0 : thm5A0 = a <;> by_cases h1 : thm5A1 = a <;> simp [h0, h1]
  refine ⟨?_, ?_, ?_⟩
  · have ha := congrArg (fun η : Measure _ ↦ η ({thm5A0} ×ˢ Set.univ)) hσeq
    rw [hσ.measure_prod_univ (measurableSet_singleton thm5A0), hμ0, heval_fst] at ha
    simpa [thm5A_ne.symm] using ha.symm
  · have hb := congrArg (fun η : Measure _ ↦ η (Set.univ ×ˢ {thm5A0})) hσeq
    rw [hσ.measure_univ_prod (measurableSet_singleton thm5A0), hν0] at hb
    simp only [sum_apply, smul_apply, smul_eq_mul, Finset.sum_product,
      Measure.dirac_apply' _ (MeasurableSet.univ.prod (measurableSet_singleton thm5A0)),
      Set.indicator_apply, Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and] at hb
    rw [Finset.sum_pair thm5A_ne, Finset.sum_pair thm5A_ne, Finset.sum_pair thm5A_ne] at hb
    simpa [thm5A_ne.symm] using hb.symm
  · have ha := congrArg (fun η : Measure _ ↦ η ({thm5A1} ×ˢ Set.univ)) hσeq
    rw [hσ.measure_prod_univ (measurableSet_singleton thm5A1), hμ1, heval_fst] at ha
    simpa [thm5A_ne] using ha.symm

private lemma thm5_coupling_cost_eq
    {σ : Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))}
    (hσ : TauCeti.IsCoupling σ muThm5Err nuThm5Err) :
    ∫ z, ‖z.1 - z.2‖ ^ (2 : ℝ) ∂σ =
      1 / 12 + (σ {(thm5A0, thm5A1)}).toReal / 2 := by
  have hσfin := isFinitelySupported_muThm5Err.isFinitelySupported_coupling
    isFinitelySupported_nuThm5Err hσ
  have hfinσ : IsFiniteMeasure σ := hσfin.isFiniteMeasure
  have hint : ∫ z, ‖z.1 - z.2‖ ^ (2 : ℝ) ∂σ =
      ((σ {(thm5A0, thm5A1)}).toReal + (σ {(thm5A1, thm5A0)}).toReal) * (1 / 4 : ℝ) := by
    rw [hσfin.integral_eq_sum_of_subset (thm5_coupling_subset hσ)]
    simp only [smul_eq_mul, Finset.sum_product, Real.rpow_two]
    rw [Finset.sum_pair thm5A_ne, Finset.sum_pair thm5A_ne, Finset.sum_pair thm5A_ne]
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_add, add_zero]
    rw [norm_sub_rev thm5A1 thm5A0, thm5_norm_sq]
    ring
  obtain ⟨hm0, hm1, -⟩ := thm5_coupling_marginals hσ
  have hto0 := congrArg ENNReal.toReal hm0
  have hto1 := congrArg ENNReal.toReal hm1
  rw [ENNReal.toReal_add (measure_ne_top σ _) (measure_ne_top σ _), ENNReal.toReal_div,
    ENNReal.toReal_one, ENNReal.toReal_ofNat] at hto0
  rw [ENNReal.toReal_add (measure_ne_top σ _) (measure_ne_top σ _), ENNReal.toReal_div,
    ENNReal.toReal_ofNat, ENNReal.toReal_ofNat] at hto1
  rw [hint, show (σ {(thm5A1, thm5A0)}).toReal = 1 / 3 + (σ {(thm5A0, thm5A1)}).toReal by linarith]
  ring

private lemma thm5_pi_apply_a0_a1 : piThm5Err {(thm5A0, thm5A1)} = 0 := by
  have hne1 : (thm5A0, thm5A0) ≠ (thm5A0, thm5A1) := fun h ↦ thm5A_ne (Prod.ext_iff.1 h).2
  have hne2 : (thm5A1, thm5A1) ≠ (thm5A0, thm5A1) := fun h ↦ thm5A_ne.symm (Prod.ext_iff.1 h).1
  have hne3 : (thm5A1, thm5A0) ≠ (thm5A0, thm5A1) := fun h ↦ thm5A_ne.symm (Prod.ext_iff.1 h).1
  rw [piThm5Err_def, add_apply, add_apply, smul_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton _),
    Measure.dirac_apply' _ (measurableSet_singleton _),
    Measure.dirac_apply' _ (measurableSet_singleton _),
    Set.indicator_of_notMem (by simp [hne1]),
    Set.indicator_of_notMem (by simp [thm5A1]),
    Set.indicator_of_notMem (by simp [thm5A0, thm5A1])]
  simp

/-- `piThm5Err` is a trim optimal plan for `c₂(x, y) = ‖x - y‖^2`. -/
theorem isTrimPlan_piThm5Err :
    IsTrimPlan (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      ‖z.1 - z.2‖ ^ (2 : ℝ)) piThm5Err muThm5Err nuThm5Err := by
  have hopt : IsRealOptimalCoupling (fun z ↦ ‖z.1 - z.2‖ ^ (2 : ℝ))
      piThm5Err muThm5Err nuThm5Err := by
    rw [isRealOptimalCoupling_iff]
    refine ⟨isCoupling_piThm5Err, fun σ hσ ↦ ?_⟩
    rw [thm5_coupling_cost_eq isCoupling_piThm5Err, thm5_coupling_cost_eq hσ,
      thm5_pi_apply_a0_a1, ENNReal.toReal_zero, zero_div, add_zero]
    exact le_add_of_nonneg_right (div_nonneg ENNReal.toReal_nonneg (by norm_num))
  rw [isTrimPlan_iff]
  refine ⟨hopt, fun σ hσ ↦ ?_⟩
  have hσfin := isFinitelySupported_muThm5Err.isFinitelySupported_coupling
    isFinitelySupported_nuThm5Err hσ.isCoupling
  have hfinσ : IsFiniteMeasure σ := hσfin.isFiniteMeasure
  have hcost := hσ.integral_le isCoupling_piThm5Err
  rw [thm5_coupling_cost_eq isCoupling_piThm5Err, thm5_coupling_cost_eq hσ.isCoupling,
    thm5_pi_apply_a0_a1, ENNReal.toReal_zero, zero_div, add_zero] at hcost
  have h0_real : (σ {(thm5A0, thm5A1)}).toReal = 0 := by
    have hnn : 0 ≤ (σ {(thm5A0, thm5A1)}).toReal := ENNReal.toReal_nonneg
    linarith
  have h0 : σ {(thm5A0, thm5A1)} = 0 :=
    ((ENNReal.toReal_eq_zero_iff _).1 h0_real).resolve_right (measure_ne_top σ _)
  obtain ⟨hm0, hm1, hm2⟩ := thm5_coupling_marginals hσ.isCoupling
  rw [h0, add_zero] at hm0
  rw [hm0] at hm1
  have hm1' : σ {(thm5A1, thm5A0)} = 1 / 3 :=
    ennreal_third_add_eq_two_thirds (measure_ne_top σ _) hm1
  rw [hm1'] at hm2
  have hm2' : σ {(thm5A1, thm5A1)} = 1 / 3 :=
    ennreal_third_add_eq_two_thirds (measure_ne_top σ _) hm2
  have hsub : atomSupport piThm5Err ⊆ atomSupport σ := by
    intro z hz
    have hπsub : atomSupport piThm5Err ⊆
        ({(thm5A0, thm5A0), (thm5A1, thm5A1), (thm5A1, thm5A0)} : Set _) := by
      intro w hw
      rw [mem_atomSupport_iff, piThm5Err_def, add_apply, add_apply, smul_apply, smul_apply,
        smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hw
      by_contra hnw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnw
      have hne1 : w ≠ (thm5A0, thm5A0) := hnw.1
      have hne2 : w ≠ (thm5A1, thm5A1) := hnw.2.1
      have hne3 : w ≠ (thm5A1, thm5A0) := hnw.2.2
      exact hw (by
        rw [Measure.dirac_apply' _ (measurableSet_singleton _),
          Measure.dirac_apply' _ (measurableSet_singleton _),
          Measure.dirac_apply' _ (measurableSet_singleton _),
          Set.indicator_of_notMem (by simpa [thm5A0] using hne1.symm),
          Set.indicator_of_notMem (by simpa [thm5A1] using hne2.symm),
          Set.indicator_of_notMem (by simpa [thm5A0, thm5A1] using hne3.symm)]
        simp)
    rcases hπsub hz with rfl | rfl | rfl
    · rw [mem_atomSupport_iff, hm0]; simp
    · rw [mem_atomSupport_iff, hm2']; simp
    · rw [mem_atomSupport_iff, hm1']; simp
  exact Set.ncard_le_ncard hsub hσfin.finite_atomSupport

/-- Explicit canonical diffusive decomposition of `piThm5Err`. -/
theorem isDiffusiveDecomposition_thm5Err :
    IsDiffusiveDecomposition piThm5Err muThm5Err mudThm5Err mucThm5Err
      nuThm5Err nudThm5Err nucThm5Err h1Thm5Err h2Thm5Err := by
  rw [isDiffusiveDecomposition_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [muThm5Err_def, mudThm5Err, mucThm5Err, add_assoc, ← add_smul, ennreal_third_add_third]
  · rw [nuThm5Err_def, nudThm5Err, nucThm5Err, ← add_assoc, ← add_smul, ennreal_third_add_third]
  · have hm1 : Measurable fun x : EuclideanSpace ℝ (Fin 1) ↦ (x, h1Thm5Err x) :=
      measurable_id.prodMk measurable_id
    have hm2 : Measurable fun y : EuclideanSpace ℝ (Fin 1) ↦ (h2Thm5Err y, y) :=
      measurable_const.prodMk measurable_id
    rw [piThm5Err_def, mudThm5Err, nudThm5Err, Measure.map_add _ _ hm1,
      Measure.map_smul _ hm1.aemeasurable, Measure.map_smul _ hm1.aemeasurable,
      Measure.map_smul _ hm2.aemeasurable, Measure.map_dirac' hm1, Measure.map_dirac' hm1,
      Measure.map_dirac' hm2, h1Thm5Err, h2Thm5Err]
    rfl

/-- The minimal diffusive weight of the `thm5Err` decomposition is `1 / 3`. -/
theorem minDiffusiveWeight_thm5Err_eq :
    minDiffusiveWeight mudThm5Err nudThm5Err = 1 / 3 := by
  refine le_antisymm ?_ (le_minDiffusiveWeight ?_ ?_)
  · have h0 : thm5A0 ∈ atomSupport nudThm5Err := by
      simp [mem_atomSupport_iff, nudThm5Err]
    simpa [nudThm5Err] using minDiffusiveWeight_le_right mudThm5Err h0
  · intro a ha
    have ha' : a = thm5A0 ∨ a = thm5A1 := by
      by_contra hna; push Not at hna
      exact mem_atomSupport_iff.1 ha (by
        rw [mudThm5Err, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
          thm5_dirac_ne hna.1.symm, thm5_dirac_ne hna.2.symm, mul_zero, zero_add])
    rcases ha' with rfl | rfl
    · rw [mudThm5Err, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        Measure.dirac_apply_of_mem (Set.mem_singleton _), thm5_dirac_ne thm5A_ne.symm, mul_one,
        mul_zero, add_zero]
    · rw [mudThm5Err, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        thm5_dirac_ne thm5A_ne, Measure.dirac_apply_of_mem (Set.mem_singleton _), mul_zero,
        mul_one, zero_add]
  · intro b hb
    have hb' : b = thm5A0 := by
      by_contra hnb
      exact mem_atomSupport_iff.1 hb (by
        rw [nudThm5Err, smul_apply, smul_eq_mul, thm5_dirac_ne (Ne.symm hnb), mul_zero])
    subst hb'
    simp [nudThm5Err]

private lemma thm5_dirac_set_eval (a : EuclideanSpace ℝ (Fin 1))
    (S : Finset (EuclideanSpace ℝ (Fin 1))) :
    Measure.dirac a (S : Set _) = if a ∈ S then 1 else 0 := by
  rw [Measure.dirac_apply' _ S.measurableSet, Set.indicator_apply]
  by_cases ha : a ∈ S
  · simp [ha]
  · simp [ha]

private lemma muThm5Err_finset_mem (S : Finset (EuclideanSpace ℝ (Fin 1))) :
    muThm5Err (S : Set _) = 0 ∨ muThm5Err (S : Set _) = 1 / 3 ∨
      muThm5Err (S : Set _) = 2 / 3 ∨ muThm5Err (S : Set _) = 1 := by
  rw [muThm5Err_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    thm5_dirac_set_eval, thm5_dirac_set_eval]
  by_cases h0 : thm5A0 ∈ S <;> by_cases h1 : thm5A1 ∈ S <;> simp only [h0, h1, ↓reduceIte]
  · right; right; right; rw [mul_one, mul_one]; exact ennreal_third_add_two_thirds'
  · right; left; simp
  · right; right; left; simp
  · left; simp

private lemma nuThm5Err_finset_mem (S : Finset (EuclideanSpace ℝ (Fin 1))) :
    nuThm5Err (S : Set _) = 0 ∨ nuThm5Err (S : Set _) = 1 / 3 ∨
      nuThm5Err (S : Set _) = 2 / 3 ∨ nuThm5Err (S : Set _) = 1 := by
  rw [nuThm5Err_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    thm5_dirac_set_eval, thm5_dirac_set_eval]
  by_cases h0 : thm5A0 ∈ S <;> by_cases h1 : thm5A1 ∈ S <;> simp only [h0, h1, ↓reduceIte]
  · right; right; right; rw [mul_one, mul_one, add_comm]; exact ennreal_third_add_two_thirds'
  · right; right; left; simp
  · right; left; simp
  · left; simp

private lemma third_le_max_sub_of_mem {a b : ℝ≥0∞} (hne : a ≠ b)
    (ha : a = 0 ∨ a = 1 / 3 ∨ a = 2 / 3 ∨ a = 1)
    (hb : b = 0 ∨ b = 1 / 3 ∨ b = 2 / 3 ∨ b = 1) :
    (1 / 3 : ℝ≥0∞) ≤ max (a - b) (b - a) := by
  have h13 : (1 / 3 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by simp) (by norm_num)
  have h23 : (2 / 3 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top ENNReal.ofNat_ne_top (by norm_num)
  have hfin : ∀ x : ℝ≥0∞, (x = 0 ∨ x = 1 / 3 ∨ x = 2 / 3 ∨ x = 1) → x ≠ ⊤ := by
    rintro x (rfl | rfl | rfl | rfl) <;> simp [h23]
  have ha_top := hfin a ha
  have hb_top := hfin b hb
  have hmax_top : max (a - b) (b - a) ≠ ⊤ :=
    max_ne_top (ENNReal.sub_ne_top ha_top) (ENNReal.sub_ne_top hb_top)
  rw [← ENNReal.toReal_le_toReal h13 hmax_top]
  have hto : (max (a - b) (b - a)).toReal = |a.toReal - b.toReal| := by
    rcases le_total a b with hle | hle
    · rw [tsub_eq_zero_of_le hle, max_eq_right zero_le,
        abs_of_nonpos (sub_nonpos.2 (ENNReal.toReal_mono hb_top hle)), neg_sub,
        ENNReal.toReal_sub_of_le hle hb_top]
    · rw [tsub_eq_zero_of_le hle, max_eq_left zero_le,
        abs_of_nonneg (sub_nonneg.2 (ENNReal.toReal_mono ha_top hle)),
        ENNReal.toReal_sub_of_le hle ha_top]
  rw [hto]
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    simp only [ne_eq, not_true_eq_false] at hne <;>
    simp only [ENNReal.toReal_zero, ENNReal.toReal_one, ENNReal.toReal_div,
      ENNReal.toReal_ofNat] <;>
    norm_num

/-- The uniform marginal gap `minMarginalGap muThm5Err nuThm5Err` is `1 / 3`. -/
theorem minMarginalGap_thm5Err_eq :
    minMarginalGap muThm5Err nuThm5Err = 1 / 3 := by
  refine le_antisymm ?_ ?_
  · have h0 : muThm5Err (({thm5A0} : Finset (EuclideanSpace ℝ (Fin 1))) : Set _) = 1 / 3 := by
      rw [Finset.coe_singleton, muThm5Err_def, add_apply, smul_apply, smul_apply, smul_eq_mul,
        smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_singleton _), thm5_dirac_ne thm5A_ne.symm,
        mul_one, mul_zero, add_zero]
    have h1 : nuThm5Err ((∅ : Finset (EuclideanSpace ℝ (Fin 1))) : Set _) = 0 := by simp
    have hne : muThm5Err (({thm5A0} : Finset (EuclideanSpace ℝ (Fin 1))) : Set _) ≠
        nuThm5Err ((∅ : Finset (EuclideanSpace ℝ (Fin 1))) : Set _) := by
      rw [h0, h1]; simp
    have hle := minMarginalGap_le hne
    rw [h0, h1] at hle
    simpa using hle
  · exact le_minMarginalGap fun A B hne ↦
      third_le_max_sub_of_mem hne (muThm5Err_finset_mem A) (nuThm5Err_finset_mem B)

/-- The quadratic transport cost `W_{c_2}(muThm5Err, nuThm5Err)` equals `1 / 12`. -/
theorem transportCost_c2_thm5Err_eq :
    TauCeti.transportCost (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      ENNReal.ofReal (‖z.1 - z.2‖ ^ (2 : ℝ))) muThm5Err nuThm5Err = 1 / 12 := by
  have hopt := (isRealOptimalCoupling_iff_isOptimalCoupling
    isFinitelySupported_muThm5Err isFinitelySupported_nuThm5Err (fun _ ↦ by positivity)).1
    isTrimPlan_piThm5Err.isRealOptimalCoupling
  have hπfin := isFinitelySupported_muThm5Err.isFinitelySupported_coupling
    isFinitelySupported_nuThm5Err isCoupling_piThm5Err
  rw [← hopt.lintegral_eq, hπfin.lintegral_ofReal_eq (fun _ ↦ by positivity),
    thm5_coupling_cost_eq isCoupling_piThm5Err, thm5_pi_apply_a0_a1, ENNReal.toReal_zero,
    zero_div, add_zero]
  refine (ENNReal.toReal_eq_toReal_iff' ENNReal.ofReal_ne_top
    (ENNReal.div_ne_top (by simp) (by norm_num))).1 ?_
  rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_ofNat]

/-- The supremal Euclidean transport cost `W_c^{(∞)}(muThm5Err, nuThm5Err)` equals `1 / 2`. -/
theorem supTransportCost_c_thm5Err_eq :
    supTransportCost (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      ENNReal.ofReal ‖z.1 - z.2‖) muThm5Err nuThm5Err = 1 / 2 := by
  refine le_antisymm ?_ (le_supTransportCost fun σ hσ ↦ ?_)
  · refine (supTransportCost_le_essSup isCoupling_piThm5Err _).trans ?_
    refine essSup_le_of_ae_le (1 / 2 : ℝ≥0∞) ?_
    have hπfin := isFinitelySupported_muThm5Err.isFinitelySupported_coupling
      isFinitelySupported_nuThm5Err isCoupling_piThm5Err
    filter_upwards [mem_ae_iff.2 hπfin.measure_compl_atomSupport_eq_zero] with z hz
    rcases z with ⟨x, y⟩
    have hz_sub := thm5_coupling_subset isCoupling_piThm5Err hz
    simp only [Finset.coe_product, Finset.coe_insert, Finset.coe_singleton, Set.mem_prod,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hz_sub
    rcases hz_sub with ⟨rfl | rfl, rfl | rfl⟩
    · simp
    · rw [thm5_norm, ENNReal.ofReal_div_of_pos (by norm_num)]; simp
    · rw [norm_sub_rev, thm5_norm, ENNReal.ofReal_div_of_pos (by norm_num)]; simp
    · simp
  · obtain ⟨hm0, hm1, -⟩ := thm5_coupling_marginals hσ
    have hfinσ := (isFinitelySupported_muThm5Err.isFinitelySupported_coupling
      isFinitelySupported_nuThm5Err hσ).isFiniteMeasure
    have hpos : σ {(thm5A1, thm5A0)} ≠ 0 := by
      intro h0
      rw [h0, add_zero] at hm1
      have hle : σ {(thm5A0, thm5A0)} ≤ 1 / 3 := hm0 ▸ le_self_add
      have hbad : (2 / 3 : ℝ≥0∞) ≤ 1 / 3 := hm1 ▸ hle
      have hto := ENNReal.toReal_mono (ENNReal.div_ne_top (by simp) (by norm_num)) hbad
      rw [ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
        ENNReal.toReal_ofNat] at hto
      norm_num at hto
    have hle := le_essSup_of_mem_atomSupport (mem_atomSupport_iff.2 hpos)
      (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ ENNReal.ofReal ‖z.1 - z.2‖)
    rw [norm_sub_rev, thm5_norm, ENNReal.ofReal_div_of_pos (by norm_num)] at hle
    simpa using hle

/-- **Negative-exponent counterexample.** When the `1 / p` exponent on `W_{c_p}` is omitted,
`W_{c_2}(μ, ν) / α_2^(1/2) < W_c^{(∞)}(μ, ν)`. -/
theorem thm5Err_literal_bound_false :
    TauCeti.transportCost (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        ENNReal.ofReal (‖z.1 - z.2‖ ^ (2 : ℝ))) muThm5Err nuThm5Err /
        minDiffusiveWeight mudThm5Err nudThm5Err ^ (1 / 2 : ℝ) <
      supTransportCost (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        ENNReal.ofReal ‖z.1 - z.2‖) muThm5Err nuThm5Err := by
  rw [transportCost_c2_thm5Err_eq, minDiffusiveWeight_thm5Err_eq, supTransportCost_c_thm5Err_eq]
  have h13 : (1 / 3 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by simp) (by norm_num)
  have hne : (1 / 3 : ℝ≥0∞) ^ (1 / 2 : ℝ) ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.div_pos (by simp) (by norm_num)) h13).ne'
  rw [ENNReal.div_lt_iff (Or.inl hne) (Or.inr (by simp)),
    ← ENNReal.rpow_lt_rpow_iff (by norm_num : (0 : ℝ) < 2),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
    one_div_mul_cancel (by norm_num), ENNReal.rpow_one]
  have htop1 : (1 / 12 : ℝ≥0∞) ^ (2 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.div_ne_top (by simp) (by norm_num))
  have htop2 : (1 / 2 : ℝ≥0∞) ^ (2 : ℝ) * (1 / 3 : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by simp)) h13
  rw [← ENNReal.toReal_lt_toReal htop1 htop2, ← ENNReal.toReal_rpow, ENNReal.toReal_mul,
    ← ENNReal.toReal_rpow]
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  norm_num

/-- **Real-transport counterexample without `1 / p` exponent.** Without the `1 / p` exponent on
`W_{c_p}`, `realTransportCost c₂ μ ν / α₂^(1/2) < (W_c^{(∞)}(μ, ν)).toReal`. -/
theorem thm5Err_literal_realTransportCost_bound_false :
    realTransportCost (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        ‖z.1 - z.2‖ ^ (2 : ℝ)) muThm5Err nuThm5Err /
        (minDiffusiveWeight mudThm5Err nudThm5Err).toReal ^ (1 / 2 : ℝ) <
      (supTransportCost (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        ENNReal.ofReal ‖z.1 - z.2‖) muThm5Err nuThm5Err).toReal := by
  have hsup_top :
      supTransportCost (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        ENNReal.ofReal ‖z.1 - z.2‖) muThm5Err nuThm5Err ≠ ⊤ := by
    rw [supTransportCost_c_thm5Err_eq]; simp
  have hlt := ENNReal.toReal_strict_mono hsup_top thm5Err_literal_bound_false
  rw [ENNReal.toReal_div, ← ENNReal.toReal_rpow,
    ← isFinitelySupported_muThm5Err.realTransportCost_eq_toReal_transportCost
      (fun _ ↦ by positivity) isFinitelySupported_nuThm5Err] at hlt
  exact hlt

/-- **Uniform-gap counterexample without `1 / p` exponent.** For every `α ≥ minMarginalGap`,
the unscaled ratio `W_{c_2}(μ, ν) / α^(1/2)` stays strictly below `W_c^{(∞)}(μ, ν)`. -/
theorem thm5Err_literal_bound_false_of_le_minDiffusiveWeight
    {α : ℝ≥0∞} (hα : minMarginalGap muThm5Err nuThm5Err ≤ α) :
    TauCeti.transportCost (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        ENNReal.ofReal (‖z.1 - z.2‖ ^ (2 : ℝ))) muThm5Err nuThm5Err /
        α ^ (1 / 2 : ℝ) <
      supTransportCost (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        ENNReal.ofReal ‖z.1 - z.2‖) muThm5Err nuThm5Err := by
  have hle : minMarginalGap muThm5Err nuThm5Err ^ (1 / 2 : ℝ) ≤ α ^ (1 / 2 : ℝ) :=
    ENNReal.rpow_le_rpow hα (by norm_num)
  have hdiv :
      TauCeti.transportCost (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          ENNReal.ofReal (‖z.1 - z.2‖ ^ (2 : ℝ))) muThm5Err nuThm5Err / α ^ (1 / 2 : ℝ) ≤
        TauCeti.transportCost (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          ENNReal.ofReal (‖z.1 - z.2‖ ^ (2 : ℝ))) muThm5Err nuThm5Err /
          minMarginalGap muThm5Err nuThm5Err ^ (1 / 2 : ℝ) :=
    ENNReal.div_le_div_left hle _
  rw [minMarginalGap_thm5Err_eq, ← minDiffusiveWeight_thm5Err_eq] at hdiv
  exact hdiv.trans_lt thm5Err_literal_bound_false

end Thm5Erratum

/-! ### 4. Dirac sharpness witness -/

section Remark4

/-- Every two Dirac measures admit `δ_{(a, b)}` as a trim optimal plan for any real-valued cost. -/
theorem isTrimPlan_dirac_dirac {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (c : X × Y → ℝ) (a : X) (b : Y) :
    IsTrimPlan c (Measure.dirac (a, b)) (Measure.dirac a) (Measure.dirac b) := by
  rw [isTrimPlan_iff, isRealOptimalCoupling_iff]
  refine ⟨⟨TauCeti.isCoupling_dirac_dirac a b, fun σ hσ ↦ ?_⟩, fun σ hσ ↦ ?_⟩
  · rw [hσ.eq_dirac]
  · rw [hσ.isCoupling.eq_dirac]

/-- Canonical diffusive decomposition of `δ_{(a, b)}` with `μd = δ_a`, `νd = 0`. -/
theorem isDiffusiveDecomposition_dirac_dirac {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (a : X) (b : Y) :
    IsDiffusiveDecomposition (Measure.dirac (a, b)) (Measure.dirac a) (Measure.dirac a) 0
      (Measure.dirac b) 0 (Measure.dirac b) (fun _ ↦ b) (fun _ ↦ a) := by
  rw [isDiffusiveDecomposition_iff]
  refine ⟨by simp, by simp, ?_⟩
  have hm : Measurable (fun x : X ↦ (x, b)) := measurable_id.prodMk measurable_const
  rw [Measure.map_zero, add_zero, Measure.map_dirac' hm]

/-- **Sharpness on `EuclideanSpace ℝ (Fin d)` for Dirac marginals.** For `μ = δ_a`, `ν = δ_b` in
`EuclideanSpace ℝ (Fin d)` and `p ≥ 1`, `α = 1`, `minMarginalGap μ ν = 1`, and
`W_∞(δ_a, δ_b) = ‖a - b‖ₑ = W_p(δ_a, δ_b)`, achieving equality in the discrete $L^\infty$–$L^p$
transport estimate. -/
theorem remark4_euclidean_sharpness {d : ℕ} (a b : EuclideanSpace ℝ (Fin d))
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    minDiffusiveWeight (Measure.dirac a) (0 : Measure (EuclideanSpace ℝ (Fin d))) = 1 ∧
      minMarginalGap (Measure.dirac a) (Measure.dirac b) = 1 ∧
      TauCeti.wassersteinEDist ∞ (Measure.dirac a) (Measure.dirac b) = ‖a - b‖ₑ ∧
      TauCeti.wassersteinEDist p (Measure.dirac a) (Measure.dirac b) = ‖a - b‖ₑ ∧
      TauCeti.wassersteinEDist ∞ (Measure.dirac a) (Measure.dirac b) =
        TauCeti.wassersteinEDist p (Measure.dirac a) (Measure.dirac b) /
          minMarginalGap (Measure.dirac a) (Measure.dirac b) ^ (1 / p.toReal) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  refine ⟨minDiffusiveWeight_dirac_zero a, minMarginalGap_dirac_dirac a b, ?_, ?_, ?_⟩
  · rw [TauCeti.wassersteinEDist_dirac_dirac ENNReal.top_ne_zero a b, eDist_eq_eNorm_sub]
  · rw [TauCeti.wassersteinEDist_dirac_dirac hp0 a b, eDist_eq_eNorm_sub]
  · rw [minMarginalGap_dirac_dirac, ENNReal.one_rpow, div_one,
      TauCeti.wassersteinEDist_dirac_dirac ENNReal.top_ne_zero,
      TauCeti.wassersteinEDist_dirac_dirac hp0]

end Remark4

end Papers.arxiv_2104_13106
