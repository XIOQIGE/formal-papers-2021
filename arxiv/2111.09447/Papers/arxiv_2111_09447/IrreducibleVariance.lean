module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia L. Oliveira, Jing Lei, Ryan J.
   Tibshirani, "Unbiased Risk Estimation in the Normal Means Problem via Coupled Bootstrap
   Techniques", arXiv:2111.09447 (v3), https://arxiv.org/abs/2111.09447. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Trace
public import Papers.arxiv_2111_09447.Basic
public import Papers.arxiv_2111_09447.NoiselessLimit
public import Papers.arxiv_2111_09447.RiskDecomposition
public import Papers.arxiv_2111_09447.SURE
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import PaperLib.Analysis.VariableLebesgue.Basic
import PaperLib.Analysis.VariableLebesgue.Defs
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Papers.arxiv_2111_09447.Bias
import Papers.arxiv_2111_09447.GaussianApprox
import Papers.arxiv_2111_09447.SingleDrawAsymptotics
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Irreducible Variance of Coupled Bootstrap and Breiman–Ye Estimators

Section 4.3 (`sec:ivar`), Proposition 5 (`prop:cb_ivar`), Remarks 11–12 (`eq:by_ivar`,
`rem:cb_ivar_wd`), and Appendix E.3, F.3 for `cbEstimator` and `byEstimator`, under standard Lean
axioms:
- Three-part decompositions & `L²` membership (`cbIVar₁`, `cbIVar₂`, `cbCov₁₂`, `byIVar₁`,
  `byIVar₂`, `byCov₁₂`, `irreducibleVariance_{cb,by}Estimator_eq*`).
- Proposition 5 (`prop:cb_ivar`): `tendsto_integral_sq_cbTrainTerm_sub`,
  `tendsto_integral_sq_cbSteinTerm_sub`, `tendsto_variance_of_tendsto_integral_sq`,
  `tendsto_irreducibleVariance_cbEstimator`, `tendsto_irreducibleVariance_byEstimator`.
- Weak-differentiability remark (`rem:cb_ivar_wd`) via the Hardy–Littlewood `L²` maximal bound
  (`PaperLib.Analysis.VariableLebesgue`): `exists_dominating_cbSteinTerm_of_weak`,
  `tendsto_irreducibleVariance_{cbEstimator,cbEstimator_trace,byEstimator}_of_weak`.
- Joint non-vacuity witness (`joint_irreducibleVariance_nonvacuous_witness`).

Source: `arXiv:2111.09447v3` (`paper_toarxiv.tex`).
Errata: `\eqref{eq:by_ivar}` (line 1184) wraps `\|Y - g(Y)\|_2^2` in `\E`
(`byEstimator_ivar_formula_erratum`); `rem:cb_ivar_wd` (line 1207) omits factor `2` in
`σ^2 (∇·g)(y)` (`rem_cb_ivar_wd_missing_two_ne`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix WithLp Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2111_09447

/-! ### 1. Exact `eq:cb_ivar` and Appendix F.3 three-part decompositions -/

section Decompositions

/-- Variance term $\mathrm{IVar}_1 = \mathrm{Var}(\mathrm{cbTrainTerm})$ (Appendix F.3). -/
def cbIVar₁ {n : ℕ} (θ : Euc n) (σ α : ℝ) (g : Euc n → Euc n) : ℝ :=
  Var[cbTrainTerm σ α g; normalMeansLaw θ σ]

/-- Definitional unfolding of `cbIVar₁`. -/
theorem cbIVar₁_def {n : ℕ} (θ : Euc n) (σ α : ℝ) :
    cbIVar₁ θ σ α = fun g ↦ Var[cbTrainTerm σ α g; normalMeansLaw θ σ] := by rfl

/-- Evaluation of `cbIVar₁`. -/
@[grind =]
theorem cbIVar₁_apply {n : ℕ} (θ : Euc n) (σ α : ℝ) (g : Euc n → Euc n) :
    cbIVar₁ θ σ α g = Var[cbTrainTerm σ α g; normalMeansLaw θ σ] := by rfl

/-- Variance term $\mathrm{IVar}_2 = \mathrm{Var}(\mathrm{cbSteinTerm})$ (Appendix F.3). -/
def cbIVar₂ {n : ℕ} (θ : Euc n) (σ α : ℝ) (g : Euc n → Euc n) : ℝ :=
  Var[cbSteinTerm σ α g; normalMeansLaw θ σ]

/-- Definitional unfolding of `cbIVar₂`. -/
theorem cbIVar₂_def {n : ℕ} (θ : Euc n) (σ α : ℝ) :
    cbIVar₂ θ σ α = fun g ↦ Var[cbSteinTerm σ α g; normalMeansLaw θ σ] := by rfl

/-- Evaluation of `cbIVar₂`. -/
@[grind =]
theorem cbIVar₂_apply {n : ℕ} (θ : Euc n) (σ α : ℝ) (g : Euc n → Euc n) :
    cbIVar₂ θ σ α g = Var[cbSteinTerm σ α g; normalMeansLaw θ σ] := by rfl

/-- Cross-covariance $\mathrm{Cov}_{1,2}$ for `cbEstimator` (Appendix F.3). -/
def cbCov₁₂ {n : ℕ} (θ : Euc n) (σ α : ℝ) (g : Euc n → Euc n) : ℝ :=
  2 * cov[cbTrainTerm σ α g, cbSteinTerm σ α g; normalMeansLaw θ σ]

/-- Definitional unfolding of `cbCov₁₂`. -/
theorem cbCov₁₂_def {n : ℕ} (θ : Euc n) (σ α : ℝ) :
    cbCov₁₂ θ σ α = fun g ↦
      2 * cov[cbTrainTerm σ α g, cbSteinTerm σ α g; normalMeansLaw θ σ] := by rfl

/-- Evaluation of `cbCov₁₂`. -/
@[grind =]
theorem cbCov₁₂_apply {n : ℕ} (θ : Euc n) (σ α : ℝ) (g : Euc n → Euc n) :
    cbCov₁₂ θ σ α g = 2 * cov[cbTrainTerm σ α g, cbSteinTerm σ α g; normalMeansLaw θ σ] := by
  rfl

/-- First variance component $\mathrm{IVar}_1 = \mathrm{Var}(\|Y - g(Y)\|_2^2)$ (Appendix F.3). -/
def byIVar₁ {n : ℕ} (θ : Euc n) (σ : ℝ) (g : Euc n → Euc n) : ℝ :=
  Var[fun y : Euc n ↦ ‖y - g y‖ ^ 2; normalMeansLaw θ σ]

/-- Definitional unfolding of `byIVar₁`. -/
theorem byIVar₁_def {n : ℕ} (θ : Euc n) (σ : ℝ) :
    byIVar₁ θ σ = fun g ↦ Var[fun y : Euc n ↦ ‖y - g y‖ ^ 2; normalMeansLaw θ σ] := by rfl

/-- Evaluation of `byIVar₁`. -/
@[grind =]
theorem byIVar₁_apply {n : ℕ} (θ : Euc n) (σ : ℝ) (g : Euc n → Euc n) :
    byIVar₁ θ σ g = Var[fun y : Euc n ↦ ‖y - g y‖ ^ 2; normalMeansLaw θ σ] := by rfl

/-- Second variance component $\mathrm{IVar}_2 = \mathrm{Var}(\mathrm{cbSteinTerm})$ for BY. -/
def byIVar₂ {n : ℕ} (θ : Euc n) (σ α : ℝ) (g : Euc n → Euc n) : ℝ :=
  Var[cbSteinTerm σ α g; normalMeansLaw θ σ]

/-- Definitional unfolding of `byIVar₂`. -/
theorem byIVar₂_def {n : ℕ} (θ : Euc n) (σ α : ℝ) :
    byIVar₂ θ σ α = fun g ↦ Var[cbSteinTerm σ α g; normalMeansLaw θ σ] := by rfl

/-- Evaluation of `byIVar₂`. -/
@[grind =]
theorem byIVar₂_apply {n : ℕ} (θ : Euc n) (σ α : ℝ) (g : Euc n → Euc n) :
    byIVar₂ θ σ α g = Var[cbSteinTerm σ α g; normalMeansLaw θ σ] := by rfl

/-- Cross-covariance $\mathrm{Cov}_{1,2}$ for `byEstimator` (Appendix F.3). -/
def byCov₁₂ {n : ℕ} (θ : Euc n) (σ α : ℝ) (g : Euc n → Euc n) : ℝ :=
  2 * cov[fun y : Euc n ↦ ‖y - g y‖ ^ 2, cbSteinTerm σ α g; normalMeansLaw θ σ]

/-- Definitional unfolding of `byCov₁₂`. -/
theorem byCov₁₂_def {n : ℕ} (θ : Euc n) (σ α : ℝ) :
    byCov₁₂ θ σ α = fun g ↦
      2 * cov[fun y : Euc n ↦ ‖y - g y‖ ^ 2, cbSteinTerm σ α g; normalMeansLaw θ σ] := by rfl

/-- Evaluation of `byCov₁₂`. -/
@[grind =]
theorem byCov₁₂_apply {n : ℕ} (θ : Euc n) (σ α : ℝ) (g : Euc n → Euc n) :
    byCov₁₂ θ σ α g =
      2 * cov[fun y : Euc n ↦ ‖y - g y‖ ^ 2, cbSteinTerm σ α g; normalMeansLaw θ σ] := by rfl

/-- The second irreducible-variance component is identical for CB and BY (Appendix F.3). -/
theorem cbIVar₂_eq_byIVar₂ {n : ℕ} (θ : Euc n) (σ α : ℝ) (g : Euc n → Euc n) :
    cbIVar₂ θ σ α g = byIVar₂ θ σ α g := by rfl

private lemma memLp_two_norm_sq_of_memLp_four {Ω F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup F] {P : Measure Ω} {Z : Ω → F} (hZ : MemLp Z 4 P) :
    MemLp (fun x ↦ ‖Z x‖ ^ 2) 2 P :=
  (memLp_two_iff_integrable_sq (hZ.aestronglyMeasurable.norm.pow 2)).mpr
    (by simpa only [Pi.pow_apply, ← pow_mul] using hZ.integrable_norm_pow (p := 4) (by norm_num))

private lemma measurable_inner_euc {X : Type*} [MeasurableSpace X] {n : ℕ}
    {f g : X → Euc n} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x ↦ ⟪f x, g x⟫) :=
  continuous_inner.measurable.comp (hf.prodMk hg)

private lemma memLp_nm4_of_elev {n : ℕ} {θ : Euc n} {σ β : ℝ} (hβ : 0 ≤ β)
    {g : Euc n → Euc n} (hg4 : MemLp g 4 (elevatedNormalLaw θ σ β)) :
    MemLp g 4 (normalMeansLaw θ σ) := by
  rw [← elevatedNormalLaw_zero θ σ]
  exact memLp_elevatedNormalLaw_of_le (by norm_num) (by simp) (by norm_num) hβ hg4

private lemma memLp_shift_two_of_elevated {n : ℕ} (θ y : Euc n) (σ : ℝ) {α β : ℝ}
    (hα : 0 < α) (hαβ : α ≤ β) {g : Euc n → Euc n} (hg_meas : Measurable g)
    (hg2 : MemLp g 2 (elevatedNormalLaw θ σ β)) :
    MemLp (fun z : Euc n ↦ g (y + Real.sqrt α • z)) 2 (normalMeansLaw 0 σ) := by
  rcases eq_or_ne σ 0 with rfl | hσ
  · rw [normalMeansLaw_eq_dirac_zero]; exact memLp_dirac eNorm_lt_top
  have ht_pos : 0 < Real.sqrt α * |σ| := mul_pos (Real.sqrt_pos.mpr hα) (abs_pos.mpr hσ)
  have hlt : (Real.sqrt α * |σ|) ^ 2 < (1 + β) * σ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hα.le, sq_abs]; nlinarith [sq_pos_of_ne_zero hσ]
  have hL2 : MemLp g 2 (normalMeansLaw y (Real.sqrt α * |σ|)) :=
    (memLp_two_iff_integrable_sq_norm (hg_meas.aestronglyMeasurable.mono_ac
      (normalMeansLaw_eq_volume_withDensity y ht_pos.ne' ▸
        withDensity_absolutelyContinuous _ _))).mpr
      (integrable_normalMeansLaw_of_var_lt θ y (by linarith) hlt hg2.norm.integrable_sq)
  exact (hasLaw_add_sqrt_smul_normalMeans y σ hα).memLp_fun_comp hL2

private lemma sq_integral_snd_ae_le {n : ℕ} {θ : Euc n} {σ : ℝ} {F : Euc n × Euc n → ℝ}
    (hF_meas : Measurable F)
    (hF_L2 : MemLp F 2 ((normalMeansLaw θ σ).prod (normalMeansLaw 0 σ))) :
    ∀ᵐ y ∂normalMeansLaw θ σ,
      (∫ z, F (y, z) ∂normalMeansLaw 0 σ) ^ 2 ≤ ∫ z, (F (y, z)) ^ 2 ∂normalMeansLaw 0 σ := by
  let μ0 := normalMeansLaw (n := n) 0 σ
  filter_upwards [hF_L2.integrable_sq.prod_right_ae] with y hy2
  have hmem : MemLp (fun z ↦ F (y, z)) 2 μ0 := (memLp_two_iff_integrable_sq
    (hF_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr hy2
  have hvar := variance_nonneg (fun z ↦ F (y, z)) μ0
  rw [variance_eq_sub hmem] at hvar
  simpa only [Pi.pow_apply] using sub_nonneg.mp hvar

private lemma memLp_two_integral_snd {n : ℕ} {θ : Euc n} {σ : ℝ} {F : Euc n × Euc n → ℝ}
    (hF_meas : Measurable F)
    (hF_L2 : MemLp F 2 ((normalMeansLaw θ σ).prod (normalMeansLaw 0 σ))) :
    MemLp (fun y ↦ ∫ z, F (y, z) ∂normalMeansLaw 0 σ) 2 (normalMeansLaw θ σ) := by
  let μY := normalMeansLaw θ σ; let μ0 := normalMeansLaw (n := n) 0 σ
  have hm_sm : StronglyMeasurable (fun y ↦ ∫ z, F (y, z) ∂μ0) :=
    hF_meas.stronglyMeasurable.integral_prod_right'
  have hg2_int : Integrable (fun y ↦ ∫ z, (F (y, z)) ^ 2 ∂μ0) μY :=
    hF_L2.integrable_sq.integral_prod_left
  refine (memLp_two_iff_integrable_sq hm_sm.aestronglyMeasurable).mpr
    (hg2_int.mono' (hm_sm.pow 2).aestronglyMeasurable ?_)
  filter_upwards [sq_integral_snd_ae_le hF_meas hF_L2] with y hy
  rwa [Real.norm_of_nonneg (sq_nonneg _)]

/-- Square-integrability of `cbTrainTerm σ α g` under `normalMeansLaw θ σ` when
`g ∈ L⁴(elevatedNormalLaw θ σ α)`. -/
theorem memLp_two_cbTrainTerm {n : ℕ} {θ : Euc n} {σ α : ℝ} (hα : 0 < α)
    {g : Euc n → Euc n} (hg_meas : Measurable g)
    (hg4 : MemLp g 4 (elevatedNormalLaw θ σ α)) :
    MemLp (cbTrainTerm σ α g) 2 (normalMeansLaw θ σ) := by
  let Q := (normalMeansLaw θ σ).prod (normalMeansLaw (n := n) 0 σ)
  have hF_meas : Measurable (fun p : Euc n × Euc n ↦ ‖p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 2) :=
    (measurable_fst.sub (hg_meas.comp (measurable_fst.add
      ((measurable_const_smul _).comp measurable_snd)))).norm.pow_const 2
  have hd4 : MemLp (fun p : Euc n × Euc n ↦ p.1 - g (p.1 + Real.sqrt α • p.2)) 4 Q :=
    (memLp_fst_prod_nm θ σ).sub ((hasLaw_prod_bootstrap_local θ σ hα.le).memLp_fun_comp hg4)
  simpa only [cbTrainTerm_def] using
    memLp_two_integral_snd hF_meas (memLp_two_norm_sq_of_memLp_four hd4)

/-- Square-integrability of `cbSteinTerm σ α g` under `normalMeansLaw θ σ` when `0 < α` and
`g ∈ L⁴(elevatedNormalLaw θ σ α)`. -/
theorem memLp_two_cbSteinTerm {n : ℕ} {θ : Euc n} {σ α : ℝ} (hα : 0 < α)
    {g : Euc n → Euc n} (hg_meas : Measurable g)
    (hg4 : MemLp g 4 (elevatedNormalLaw θ σ α)) :
    MemLp (cbSteinTerm σ α g) 2 (normalMeansLaw θ σ) := by
  let Q := (normalMeansLaw θ σ).prod (normalMeansLaw (n := n) 0 σ)
  have hG_meas : Measurable (fun p : Euc n × Euc n ↦ ⟪p.2, g (p.1 + Real.sqrt α • p.2)⟫) :=
    measurable_inner_euc measurable_snd
      (hg_meas.comp (measurable_fst.add ((measurable_const_smul _).comp measurable_snd)))
  have hG_L2 : MemLp (fun p : Euc n × Euc n ↦ ⟪p.2, g (p.1 + Real.sqrt α • p.2)⟫) 2 Q :=
    memLp_inner_snd_of_memLp_four ((hasLaw_prod_bootstrap_local θ σ hα.le).memLp_fun_comp hg4)
  simpa only [cbSteinTerm_def] using (memLp_two_integral_snd hG_meas hG_L2).const_mul _

private lemma stronglyMeasurable_cbSteinTerm {n : ℕ} (σ α : ℝ) {g : Euc n → Euc n}
    (hg_meas : Measurable g) : StronglyMeasurable (cbSteinTerm σ α g) := by
  rw [cbSteinTerm_def]
  have hm : Measurable (fun p : Euc n × Euc n ↦ ⟪p.2, g (p.1 + Real.sqrt α • p.2)⟫) :=
    measurable_inner_euc measurable_snd
      (hg_meas.comp (measurable_fst.add ((measurable_const_smul _).comp measurable_snd)))
  exact hm.stronglyMeasurable.integral_prod_right'.const_mul _

private lemma stronglyMeasurable_cbTrainTerm {n : ℕ} (σ α : ℝ) {g : Euc n → Euc n}
    (hg_meas : Measurable g) : StronglyMeasurable (cbTrainTerm σ α g) := by
  rw [cbTrainTerm_def]
  exact ((measurable_fst.sub (hg_meas.comp (measurable_fst.add
    ((measurable_const_smul _).comp measurable_snd)))).norm.pow_const
    2).stronglyMeasurable.integral_prod_right'

/-- Exact representation `\eqref{eq:cb_ivar}` of the irreducible variance of `cbEstimator`. -/
theorem irreducibleVariance_cbEstimator_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n B : ℕ} {θ : Euc n} {σ α : ℝ} (hB : 0 < B) (hα : 0 < α)
    {Y : Ω → Euc n} {ω : Fin B → Ω → Euc n} {g : Euc n → Euc n}
    (hY_meas : Measurable Y) (hω_meas : ∀ b, Measurable (ω b))
    (hY : HasLaw Y (normalMeansLaw θ σ) P) (hω : ∀ b, HasLaw (ω b) (normalMeansLaw 0 σ) P)
    (hYω : IndepFun Y (fun x b ↦ ω b x) P) (hω_indep : iIndepFun ω P)
    (hg_meas : Measurable g) (hg4 : MemLp g 4 (elevatedNormalLaw θ σ α)) :
    irreducibleVariance P Y (cbEstimator σ α Y ω g) =
      Var[fun y ↦ cbTrainTerm σ α g y + cbSteinTerm σ α g y; normalMeansLaw θ σ] := by
  have hg2 : MemLp g 2 (elevatedNormalLaw θ σ α) := hg4.mono_exponent (by norm_num)
  have hce := condExpGiven_cbEstimator_ae_eq hB hα hY_meas hω_meas hY hω hYω hω_indep hg_meas hg2
  have hsm_inf : StronglyMeasurable (cbInfEstimator σ α g) := by
    rw [cbInfEstimator_def]
    have hm : Measurable (fun p : Euc n × Euc n ↦
        ‖p.1 - (Real.sqrt α)⁻¹ • p.2 - g (p.1 + Real.sqrt α • p.2)‖ ^ 2 - ‖p.2‖ ^ 2 / α) :=
      (((measurable_fst.sub (measurable_snd.const_smul (Real.sqrt α)⁻¹)).sub
        (hg_meas.comp (measurable_fst.add
          ((measurable_const_smul _).comp measurable_snd)))).norm.pow_const 2).sub
        ((continuous_norm.pow 2).measurable.comp measurable_snd |>.div_const α)
    exact hm.stronglyMeasurable.integral_prod_right'.sub stronglyMeasurable_const
  have hmap : Var[fun x ↦ cbInfEstimator σ α g (Y x); P] =
      Var[cbInfEstimator σ α g; normalMeansLaw θ σ] := by
    rw [← hY.map_eq]; exact (variance_map (hY.map_eq ▸ hsm_inf.aemeasurable) hY.aemeasurable).symm
  have hexp : cbInfEstimator σ α g =
      fun y ↦ (cbTrainTerm σ α g y + cbSteinTerm σ α g y) - (n : ℝ) * σ ^ 2 := funext fun y ↦
    cbInfEstimator_eq_expanded σ hα hg_meas
      (memLp_shift_two_of_elevated θ y σ hα le_rfl hg_meas hg2)
  have hsm_sum : AEStronglyMeasurable (fun y ↦ cbTrainTerm σ α g y + cbSteinTerm σ α g y)
      (normalMeansLaw θ σ) := ((stronglyMeasurable_cbTrainTerm σ α hg_meas).add
    (stronglyMeasurable_cbSteinTerm σ α hg_meas)).aestronglyMeasurable
  rw [irreducibleVariance_apply, variance_congr hce, hmap, hexp,
    variance_sub_const hsm_sum ((n : ℝ) * σ ^ 2)]

/-- Appendix F.3 three-part decomposition of `irreducibleVariance` for `cbEstimator`:
`cbIVar₁ + cbIVar₂ + cbCov₁₂`. -/
theorem irreducibleVariance_cbEstimator_eq_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n B : ℕ} {θ : Euc n} {σ α : ℝ} (hB : 0 < B) (hα : 0 < α)
    {Y : Ω → Euc n} {ω : Fin B → Ω → Euc n} {g : Euc n → Euc n}
    (hY_meas : Measurable Y) (hω_meas : ∀ b, Measurable (ω b))
    (hY : HasLaw Y (normalMeansLaw θ σ) P) (hω : ∀ b, HasLaw (ω b) (normalMeansLaw 0 σ) P)
    (hYω : IndepFun Y (fun x b ↦ ω b x) P) (hω_indep : iIndepFun ω P)
    (hg_meas : Measurable g) (hg4 : MemLp g 4 (elevatedNormalLaw θ σ α)) :
    irreducibleVariance P Y (cbEstimator σ α Y ω g) =
      cbIVar₁ θ σ α g + cbIVar₂ θ σ α g + cbCov₁₂ θ σ α g := by
  rw [irreducibleVariance_cbEstimator_eq hB hα hY_meas hω_meas hY hω hYω hω_indep hg_meas hg4,
    variance_fun_add (memLp_two_cbTrainTerm hα hg_meas hg4)
      (memLp_two_cbSteinTerm hα hg_meas hg4), cbIVar₁_apply, cbIVar₂_apply, cbCov₁₂_apply]
  ring

/-- Corrected irreducible-variance representation for `byEstimator` (replacing the misplaced
expectation in `\eqref{eq:by_ivar}` by `‖y - g y‖ ^ 2`). -/
theorem irreducibleVariance_byEstimator_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n B : ℕ} {θ : Euc n} {σ α : ℝ} (hB : 2 ≤ B) (hα : 0 < α)
    {Y : Ω → Euc n} {ω : Fin B → Ω → Euc n} {g : Euc n → Euc n}
    (hY_meas : Measurable Y) (hω_meas : ∀ b, Measurable (ω b))
    (hY : HasLaw Y (normalMeansLaw θ σ) P) (hω : ∀ b, HasLaw (ω b) (normalMeansLaw 0 σ) P)
    (hYω : IndepFun Y (fun x b ↦ ω b x) P) (hω_indep : iIndepFun ω P)
    (hg_meas : Measurable g) (hg4 : MemLp g 4 (elevatedNormalLaw θ σ α)) :
    irreducibleVariance P Y (byEstimator σ α Y ω g) =
      Var[fun y : Euc n ↦ ‖y - g y‖ ^ 2 + cbSteinTerm σ α g y; normalMeansLaw θ σ] := by
  have hg2_elev : MemLp g 2 (elevatedNormalLaw θ σ α) := hg4.mono_exponent (by norm_num)
  have hg2_norm : MemLp g 2 (normalMeansLaw θ σ) :=
    (memLp_nm4_of_elev hα.le hg4).mono_exponent (by norm_num)
  have hce := condExpGiven_byEstimator_ae_eq hB hα hY_meas hω_meas hY hω hYω hω_indep hg_meas
    hg2_elev hg2_norm
  have hsum_sm : StronglyMeasurable (fun y : Euc n ↦ ‖y - g y‖ ^ 2 + cbSteinTerm σ α g y) :=
    ((continuous_norm.pow 2).measurable.comp (measurable_id.sub hg_meas)).stronglyMeasurable.add
      (stronglyMeasurable_cbSteinTerm σ α hg_meas)
  have hby_sm : StronglyMeasurable (byInfEstimator σ α g) := by
    rw [byInfEstimator_def]; exact hsum_sm.sub stronglyMeasurable_const
  have hmap : Var[fun x ↦ byInfEstimator σ α g (Y x); P] =
      Var[byInfEstimator σ α g; normalMeansLaw θ σ] := by
    rw [← hY.map_eq]; exact (variance_map (hY.map_eq ▸ hby_sm.aemeasurable) hY.aemeasurable).symm
  rw [irreducibleVariance_apply, variance_congr hce, hmap, byInfEstimator_def]
  exact variance_sub_const hsum_sm.aestronglyMeasurable ((n : ℝ) * σ ^ 2)

/-- Appendix F.3 three-part decomposition of `irreducibleVariance` for `byEstimator`:
`byIVar₁ + byIVar₂ + byCov₁₂`. -/
theorem irreducibleVariance_byEstimator_eq_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n B : ℕ} {θ : Euc n} {σ α : ℝ} (hB : 2 ≤ B) (hα : 0 < α)
    {Y : Ω → Euc n} {ω : Fin B → Ω → Euc n} {g : Euc n → Euc n}
    (hY_meas : Measurable Y) (hω_meas : ∀ b, Measurable (ω b))
    (hY : HasLaw Y (normalMeansLaw θ σ) P) (hω : ∀ b, HasLaw (ω b) (normalMeansLaw 0 σ) P)
    (hYω : IndepFun Y (fun x b ↦ ω b x) P) (hω_indep : iIndepFun ω P)
    (hg_meas : Measurable g) (hg4 : MemLp g 4 (elevatedNormalLaw θ σ α)) :
    irreducibleVariance P Y (byEstimator σ α Y ω g) =
      byIVar₁ θ σ g + byIVar₂ θ σ α g + byCov₁₂ θ σ α g := by
  have hg4_0 : MemLp g 4 (normalMeansLaw θ σ) := memLp_nm4_of_elev hα.le hg4
  have htrain_L2 : MemLp (fun y : Euc n ↦ ‖y - g y‖ ^ 2) 2 (normalMeansLaw θ σ) :=
    memLp_two_norm_sq_of_memLp_four ((IsGaussian.memLp_id _ (4 : ℕ) (by simp)).sub hg4_0)
  rw [irreducibleVariance_byEstimator_eq hB hα hY_meas hω_meas hY hω hYω hω_indep hg_meas hg4,
    variance_fun_add htrain_L2 (memLp_two_cbSteinTerm hα hg_meas hg4),
    byIVar₁_apply, byIVar₂_apply, byCov₁₂_apply]
  ring

end Decompositions

/-! ### 2. Source discrepancy witnesses for `eq:by_ivar` and `rem:cb_ivar_wd` -/

section Errata

/-- Erratum witness for `\eqref{eq:by_ivar}` (line 1184): for `n = 1`, `θ = 0`, `σ = 1`,
`B = 2`, `α = 1`, `g = 0`, the expression written in `\eqref{eq:by_ivar}` wraps `‖Y - g(Y)‖^2` in
an outer expectation and therefore evaluates to `0`, whereas the true irreducible variance of
`byEstimator` equals `2`. -/
theorem byEstimator_ivar_formula_erratum :
    let P := canonicalMeasure (0 : Euc 1) 1 2
    let Y : CanonicalSpace 1 2 → Euc 1 := canonicalY
    let ω : Fin 2 → CanonicalSpace 1 2 → Euc 1 := canonicalNoise
    let g : Euc 1 → Euc 1 := 0
    Var[fun y : Euc 1 ↦
        (∫ u : Euc 1, ‖u - g u‖ ^ 2 ∂normalMeansLaw 0 1) + cbSteinTerm 1 1 g y;
        normalMeansLaw 0 1] = 0 ∧
      irreducibleVariance P Y (byEstimator 1 1 Y ω g) = 2 ∧
      Var[fun y : Euc 1 ↦
          (∫ u : Euc 1, ‖u - g u‖ ^ 2 ∂normalMeansLaw 0 1) + cbSteinTerm 1 1 g y;
          normalMeansLaw 0 1] ≠
        irreducibleVariance P Y (byEstimator 1 1 Y ω g) := by
  intro P Y ω g
  have hstein : cbSteinTerm 1 1 g = 0 := by ext y; simp [cbSteinTerm_apply, g]
  have hconst : Var[fun y : Euc 1 ↦
      (∫ u : Euc 1, ‖u - g u‖ ^ 2 ∂normalMeansLaw 0 1) + cbSteinTerm 1 1 g y;
      normalMeansLaw 0 1] = 0 := by
    simp only [hstein, Pi.zero_apply, add_zero]
    rw [variance_eq_integral aemeasurable_const]; simp
  have htrue : irreducibleVariance P Y (byEstimator 1 1 Y ω g) = 2 := by
    have hirr : irreducibleVariance P Y (byEstimator 1 1 Y ω g) =
        Var[fun y : Euc 1 ↦ ‖y - g y‖ ^ 2 + cbSteinTerm 1 1 g y; normalMeansLaw 0 1] :=
      irreducibleVariance_byEstimator_eq (n := 1) (B := 2) (θ := 0) (σ := 1) (α := 1)
        le_rfl one_pos measurable_fst (fun b ↦ (measurable_pi_apply b).comp measurable_snd)
        (hasLaw_canonicalY 0 1 2) (hasLaw_canonicalNoise 0 1)
        (indepFun_canonicalY_canonicalNoise_pi 0 1 2) (iIndepFun_canonicalNoise 0 1 2)
        measurable_zero MemLp.zero
    rw [hirr]; simp only [hstein, Pi.zero_apply, add_zero, g, sub_zero]
    rw [variance_norm_sq_normalMeansLaw_zero (n := 1) 1]; norm_num
  exact ⟨hconst, htrue, by rw [hconst, htrue]; norm_num⟩

/-- Erratum witness for `rem:cb_ivar_wd` (line 1207): for `n = 1`, `σ = 1`, `g = id`, the
middle formula `σ^2 (∇·g)(y)` equals `1` whereas `2 σ^2 ∑ ∇_i g_i(y)` equals `2`. -/
theorem rem_cb_ivar_wd_missing_two_ne (y : Euc 1) :
    let σ : ℝ := 1
    let Dg : Euc 1 → Euc 1 →L[ℝ] Euc 1 := fun _ ↦ ContinuousLinearMap.id ℝ (Euc 1)
    σ ^ 2 * LinearMap.trace ℝ (Euc 1) (Dg y).toLinearMap = 1 ∧
      2 * σ ^ 2 * ∑ i : Fin 1, Dg y (EuclideanSpace.single i 1) i = 2 ∧
      σ ^ 2 * LinearMap.trace ℝ (Euc 1) (Dg y).toLinearMap ≠
        2 * σ ^ 2 * ∑ i : Fin 1, Dg y (EuclideanSpace.single i 1) i := by
  intro σ Dg
  have h1 : σ ^ 2 * LinearMap.trace ℝ (Euc 1) (Dg y).toLinearMap = 1 := by
    rw [← sum_apply_single_eq_trace (Dg y)]; simp [Dg, σ]
  have h2 : 2 * σ ^ 2 * ∑ i : Fin 1, Dg y (EuclideanSpace.single i 1) i = 2 := by simp [Dg, σ]
  exact ⟨h1, h2, by rw [h1, h2]; norm_num⟩

end Errata

/-! ### 3. Proposition 5 (`prop:cb_ivar`): CB and BY irreducible-variance limits -/

section Proposition5

/-- Unconditional `L²` convergence of `cbTrainTerm σ α g` to `‖y - g y‖ ^ 2` as `α → 0⁺`
under `MemLp g 4 (elevatedNormalLaw θ σ β)`. -/
theorem tendsto_integral_sq_cbTrainTerm_sub {n : ℕ} {θ : Euc n} {σ β : ℝ} (hβ : 0 < β)
    {g : Euc n → Euc n} (hg_meas : Measurable g)
    (hg4 : MemLp g 4 (elevatedNormalLaw θ σ β)) :
    Tendsto (fun α : ℝ ↦ ∫ y, (cbTrainTerm σ α g y - ‖y - g y‖ ^ 2) ^ 2 ∂normalMeansLaw θ σ)
      (𝓝[>] 0) (𝓝 0) := by
  let μY := normalMeansLaw θ σ; let μ0 := normalMeansLaw (n := n) 0 σ; let Q := μY.prod μ0
  have hg4_0 : MemLp g 4 μY := memLp_nm4_of_elev hβ.le hg4
  have hdiff0_4 : MemLp (fun y : Euc n ↦ y - g y) 4 μY :=
    (IsGaussian.memLp_id _ (4 : ℕ) (by simp)).sub hg4_0
  have hdiff0_Q4 : MemLp (fun p : Euc n × Euc n ↦ p.1 - g p.1) 4 Q :=
    (hasLaw_fst_prod_nm θ σ).memLp_fun_comp hdiff0_4
  let M0 : ℝ := ∫ p : Euc n × Euc n, ‖p.1 - g p.1‖ ^ 4 ∂Q
  obtain ⟨M, _, hM⟩ := exists_uniform_fourthMoment_bound hβ hg4
  let D4 : ℝ → ℝ := fun α ↦ ∫ p : Euc n × Euc n, ‖g p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 4 ∂Q
  have hD4_lim : Tendsto D4 (𝓝[>] 0) (𝓝 0) := tendsto_integral_norm_sub_pow_four_zero hβ hg4
  refine squeeze_zero' (.of_forall fun α ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_ (by
    simpa only [Real.sqrt_zero, mul_zero, zero_mul] using
      ((tendsto_const_nhds (x := 2)).mul hD4_lim.sqrt).mul
        (tendsto_const_nhds (x := Real.sqrt (2 * (M + M0)))))
  filter_upwards [Ioo_mem_nhdsGT (half_pos hβ)] with α hα_Ioo
  have hα0 : 0 < α := hα_Ioo.1; have hαβ : α ≤ β := by linarith [hα_Ioo.2]
  have hgα : MemLp g 4 (elevatedNormalLaw θ σ α) :=
    memLp_elevatedNormalLaw_of_le (by norm_num) (by simp) (by linarith) hαβ hg4
  have hgQ4 : MemLp (fun p : Euc n × Euc n ↦ g (p.1 + Real.sqrt α • p.2)) 4 Q :=
    (hasLaw_prod_bootstrap_local θ σ hα0.le).memLp_fun_comp hgα
  have hdiffα_Q4 : MemLp (fun p : Euc n × Euc n ↦ p.1 - g (p.1 + Real.sqrt α • p.2)) 4 Q :=
    (memLp_fst_prod_nm θ σ).sub hgQ4
  let F : Euc n × Euc n → ℝ := fun p ↦ ‖p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 2 - ‖p.1 - g p.1‖ ^ 2
  have hF_meas : Measurable F :=
    ((measurable_fst.sub (hg_meas.comp (measurable_fst.add
      ((measurable_const_smul _).comp measurable_snd)))).norm.pow_const 2).sub
      ((measurable_fst.sub (hg_meas.comp measurable_fst)).norm.pow_const 2)
  have hF_L2 : MemLp F 2 Q :=
    (memLp_two_norm_sq_of_memLp_four hdiffα_Q4).sub (memLp_two_norm_sq_of_memLp_four hdiff0_Q4)
  have htrain_L2 : MemLp (fun y ↦ cbTrainTerm σ α g y - ‖y - g y‖ ^ 2) 2 μY :=
    (memLp_two_cbTrainTerm hα0 hg_meas hgα).sub (memLp_two_norm_sq_of_memLp_four hdiff0_4)
  have hpt_sub (y : Euc n) : cbTrainTerm σ α g y - ‖y - g y‖ ^ 2 = ∫ z, F (y, z) ∂μ0 := by
    have hshift2 := memLp_shift_two_of_elevated θ y σ hα0 hαβ hg_meas
      (hg4.mono_exponent (by norm_num))
    have h1 : Integrable (fun z : Euc n ↦ ‖y - g (y + Real.sqrt α • z)‖ ^ 2) μ0 :=
      ((memLp_const y).sub hshift2).norm.integrable_sq
    rw [cbTrainTerm_apply, show ‖y - g y‖ ^ 2 = ∫ _ : Euc n, ‖y - g y‖ ^ 2 ∂μ0 by simp,
      ← integral_sub h1 (integrable_const _)]
  have hstep1 : ∫ y, (cbTrainTerm σ α g y - ‖y - g y‖ ^ 2) ^ 2 ∂μY ≤ ∫ p, (F p) ^ 2 ∂Q := by
    rw [integral_prod (fun p : Euc n × Euc n ↦ (F p) ^ 2) hF_L2.integrable_sq]
    refine integral_mono_ae htrain_L2.integrable_sq hF_L2.integrable_sq.integral_prod_left ?_
    filter_upwards [sq_integral_snd_ae_le hF_meas hF_L2] with y hy
    simpa only [Pi.pow_apply, hpt_sub y] using hy
  let U : Euc n × Euc n → ℝ := fun p ↦ ‖g p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 2
  let V : Euc n × Euc n → ℝ :=
    fun p ↦ ‖p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 2 + ‖p.1 - g p.1‖ ^ 2
  have hU_L2 : MemLp U 2 Q :=
    memLp_two_norm_sq_of_memLp_four ((hasLaw_fst_prod_nm θ σ).memLp_fun_comp hg4_0 |>.sub hgQ4)
  have hV_L2 : MemLp V 2 Q :=
    (memLp_two_norm_sq_of_memLp_four hdiffα_Q4).add (memLp_two_norm_sq_of_memLp_four hdiff0_Q4)
  have hF_sq_le (p : Euc n × Euc n) : (F p) ^ 2 ≤ 2 * (U p * V p) := by
    let a := p.1 - g (p.1 + Real.sqrt α • p.2); let b := p.1 - g p.1
    have hsub : a - b = g p.1 - g (p.1 + Real.sqrt α • p.2) := by simp [a, b]
    have hdiff : (‖a‖ - ‖b‖) ^ 2 ≤ ‖a - b‖ ^ 2 := sq_le_sq.mpr
      ((abs_norm_sub_norm_le a b).trans_eq (abs_of_nonneg (norm_nonneg _)).symm)
    have hsum : (‖a‖ + ‖b‖) ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
    have hmul := mul_le_mul hdiff hsum (sq_nonneg _) (sq_nonneg _)
    dsimp only [F, U, V]
    rw [← hsub, show (‖a‖ ^ 2 - ‖b‖ ^ 2) ^ 2 = (‖a‖ - ‖b‖) ^ 2 * (‖a‖ + ‖b‖) ^ 2 by ring]
    exact hmul.trans_eq (by ring)
  have hcs := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (by simpa using hU_L2) (by simpa using hV_L2)
  have hU_int : ∫ p : Euc n × Euc n, ‖U p‖ ^ (2 : ℝ) ∂Q = D4 α :=
    integral_congr_ae (.of_forall fun p ↦ by
      dsimp only [U]; rw [Real.norm_of_nonneg (sq_nonneg _), Real.rpow_two, ← pow_mul])
  have hV_int : ∫ p : Euc n × Euc n, ‖V p‖ ^ (2 : ℝ) ∂Q ≤ 2 * (M + M0) := by
    have hpt (p : Euc n × Euc n) :
        ‖V p‖ ^ 2 ≤ 2 * (‖p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 4 + ‖p.1 - g p.1‖ ^ 4) := by
      dsimp only [V]; rw [Real.norm_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
      nlinarith [sq_nonneg (‖p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 2 - ‖p.1 - g p.1‖ ^ 2)]
    have h1 := hdiffα_Q4.integrable_norm_pow (p := 4) (by norm_num)
    have h2 := hdiff0_Q4.integrable_norm_pow (p := 4) (by norm_num)
    have h12 : Integrable (fun p : Euc n × Euc n ↦
        ‖p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 4 + ‖p.1 - g p.1‖ ^ 4) Q := h1.add h2
    have hmono := integral_mono_ae (hV_L2.integrable_norm_pow (p := 2) (by norm_num))
      (h12.const_mul 2) (.of_forall fun p ↦ hpt p)
    rw [integral_const_mul, integral_add h1 h2] at hmono
    have hMα := hM α ⟨hα0.le, hα_Ioo.2.le⟩
    change ∫ p : Euc n × Euc n, ‖V p‖ ^ 2 ∂Q ≤ _ at hmono
    dsimp only [M0] at *; simp_rw [Real.rpow_two]; linarith
  rw [hU_int, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hcs
  have hstep2 : ∫ p, (F p) ^ 2 ∂Q ≤ 2 * (Real.sqrt (D4 α) * Real.sqrt (2 * (M + M0))) := by
    have hle := integral_mono_ae hF_L2.integrable_sq ((hU_L2.integrable_mul hV_L2).const_mul 2)
      (.of_forall hF_sq_le)
    rw [integral_const_mul] at hle; dsimp only [Pi.mul_apply] at hle
    have hUV : (fun p ↦ U p * V p) = fun p ↦ ‖U p‖ * ‖V p‖ := funext fun p ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _),
        Real.norm_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    rw [hUV] at hle
    have hprod := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hV_int) (Real.sqrt_nonneg (D4 α))
    linarith
  linarith

private lemma memLp_two_of_ae_tendsto_cbSteinTerm {n : ℕ} {θ : Euc n} {σ β : ℝ} (hβ : 0 < β)
    {g : Euc n → Euc n} {h H : Euc n → ℝ} (hg_meas : Measurable g)
    (hlim : ∀ᵐ y : Euc n ∂normalMeansLaw θ σ,
      Tendsto (fun α : ℝ ↦ cbSteinTerm σ α g y) (𝓝[>] 0) (𝓝 (h y)))
    (hH_int : Integrable H (normalMeansLaw θ σ))
    (hdom : ∀ α ∈ Set.Ioc 0 β, ∀ᵐ y : Euc n ∂normalMeansLaw θ σ,
      (cbSteinTerm σ α g y) ^ 2 ≤ H y) :
    MemLp h 2 (normalMeansLaw θ σ) ∧
      ∀ᵐ y : Euc n ∂normalMeansLaw θ σ, (h y) ^ 2 ≤ H y := by
  let μY := normalMeansLaw θ σ; let αs : ℕ → ℝ := fun k ↦ min β (1 / ((k : ℝ) + 1))
  have hαs_mem (k : ℕ) : αs k ∈ Set.Ioc 0 β := ⟨lt_min hβ (by positivity), min_le_left _ _⟩
  have hαs_tend : Tendsto αs atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (.of_forall fun k ↦ (hαs_mem k).1)
    have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [αs, min_eq_right hβ.le] using (tendsto_const_nhds (x := β)).min h1
  have hsm (k : ℕ) : AEStronglyMeasurable (cbSteinTerm σ (αs k) g) μY :=
    (stronglyMeasurable_cbSteinTerm σ (αs k) hg_meas).aestronglyMeasurable
  have hae_lim : ∀ᵐ y ∂μY, Tendsto (fun k ↦ cbSteinTerm σ (αs k) g y) atTop (𝓝 (h y)) :=
    hlim.mono fun y hy ↦ hy.comp hαs_tend
  have haesm : AEStronglyMeasurable h μY := aestronglyMeasurable_of_tendsto_ae atTop hsm hae_lim
  have hsq_le : ∀ᵐ y ∂μY, (h y) ^ 2 ≤ H y := by
    filter_upwards [hae_lim, ae_all_iff.mpr fun k ↦ hdom (αs k) (hαs_mem k)] with y hy hbd
    exact le_of_tendsto (hy.pow 2) (.of_forall hbd)
  have hh2 : Integrable (fun y ↦ (h y) ^ 2) μY := hH_int.mono' (haesm.pow 2)
    (hsq_le.mono fun y hy ↦ by rwa [Real.norm_of_nonneg (sq_nonneg _)])
  exact ⟨(memLp_two_iff_integrable_sq haesm).mpr hh2, hsq_le⟩

/-- Dominated `L²` convergence of `cbSteinTerm σ α g` to `h` as `α → 0⁺` under
`\eqref{eq:h_limit}` and `\eqref{eq:h_dominate}` (`prop:cb_ivar`). -/
theorem tendsto_integral_sq_cbSteinTerm_sub {n : ℕ} {θ : Euc n} {σ β : ℝ} (hβ : 0 < β)
    {g : Euc n → Euc n} {h H : Euc n → ℝ} (hg_meas : Measurable g)
    (hlim : ∀ᵐ y : Euc n ∂normalMeansLaw θ σ,
      Tendsto (fun α : ℝ ↦ cbSteinTerm σ α g y) (𝓝[>] 0) (𝓝 (h y)))
    (hH_int : Integrable H (normalMeansLaw θ σ))
    (hdom : ∀ α ∈ Set.Ioc 0 β, ∀ᵐ y : Euc n ∂normalMeansLaw θ σ,
      (cbSteinTerm σ α g y) ^ 2 ≤ H y) :
    Tendsto (fun α : ℝ ↦ ∫ y, (cbSteinTerm σ α g y - h y) ^ 2 ∂normalMeansLaw θ σ)
      (𝓝[>] 0) (𝓝 0) := by
  let μY := normalMeansLaw θ σ
  obtain ⟨hh_L2, hh_sq_le⟩ := memLp_two_of_ae_tendsto_cbSteinTerm hβ hg_meas hlim hH_int hdom
  rw [Filter.tendsto_iff_seq_tendsto]; intro α hα_tend
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hα_tend (Ioc_mem_nhdsGT hβ))
  rw [← tendsto_add_atTop_iff_nat N, show (0 : ℝ) = ∫ _ : Euc n, (0 : ℝ) ∂μY by simp]
  refine tendsto_integral_of_dominated_convergence (fun y ↦ 4 * H y)
    (fun k ↦ ((stronglyMeasurable_cbSteinTerm σ (α (k + N)) hg_meas).aestronglyMeasurable.sub
      hh_L2.aestronglyMeasurable).pow 2) (hH_int.const_mul 4) ?_ ?_
  · intro k
    filter_upwards [hdom (α (k + N)) (hN (k + N) (Nat.le_add_left N k)), hh_sq_le] with y h1 h2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (cbSteinTerm σ (α (k + N)) g y + h y)]
  · filter_upwards [hlim] with y hy
    simpa only [Function.comp_def, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] using ((hy.comp (hα_tend.comp (tendsto_add_atTop_nat N))).sub_const (h y)).pow 2

/-- General `L² → Var` convergence under a probability measure: if `X₀ ∈ L²(μ)`, eventually
`X a ∈ L²(μ)`, and `∫ (X a - X₀)^2 ∂μ → 0`, then `Var[X a; μ] → Var[X₀; μ]`. -/
theorem tendsto_variance_of_tendsto_integral_sq {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {l : Filter ι}
    {X : ι → Ω → ℝ} {X₀ : Ω → ℝ} (hX₀ : MemLp X₀ 2 μ)
    (hX : ∀ᶠ a in l, MemLp (X a) 2 μ)
    (htend : Tendsto (fun a ↦ ∫ ω, (X a ω - X₀ ω) ^ 2 ∂μ) l (𝓝 0)) :
    Tendsto (fun a ↦ Var[X a; μ]) l (𝓝 Var[X₀; μ]) := by
  let V0 : ℝ := Var[X₀; μ]
  let err : ι → ℝ := fun a ↦ 2 * Real.sqrt V0 * Real.sqrt (∫ ω, (X a ω - X₀ ω) ^ 2 ∂μ) +
    ∫ ω, (X a ω - X₀ ω) ^ 2 ∂μ
  have herr_lim : Tendsto err l (𝓝 0) := by
    simpa [err] using ((tendsto_const_nhds (x := 2 * Real.sqrt V0)).mul htend.sqrt).add htend
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ herr_lim
  filter_upwards [hX] with a hXa
  let D : Ω → ℝ := fun ω ↦ X a ω - X₀ ω
  have hD : MemLp D 2 μ := hXa.sub hX₀
  have hvar_add : Var[X a; μ] = V0 + 2 * cov[X₀, D; μ] + Var[D; μ] := by
    rw [show X a = fun ω ↦ X₀ ω + D ω from funext fun ω ↦ by simp [D]]
    exact variance_fun_add hX₀ hD
  have hD_var_nn : 0 ≤ Var[D; μ] := variance_nonneg D μ
  have hD_var_le : Var[D; μ] ≤ ∫ ω, (D ω) ^ 2 ∂μ :=
    variance_le_expectation_sq hD.aestronglyMeasurable
  have hcov_le : |cov[X₀, D; μ]| ≤ Real.sqrt V0 * Real.sqrt (∫ ω, (D ω) ^ 2 ∂μ) :=
    (abs_covariance_le_sqrt_variance_mul hX₀ hD).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hD_var_le) (Real.sqrt_nonneg V0))
  rw [Real.norm_eq_abs, hvar_add, show V0 + 2 * cov[X₀, D; μ] + Var[D; μ] - V0 =
    2 * cov[X₀, D; μ] + Var[D; μ] by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg zero_le_two, abs_of_nonneg hD_var_nn]; dsimp only [err, D]; linarith

/-- Proposition 5 (`\label{prop:cb_ivar}`, `\eqref{eq:cb_ivar_bd}`) for `cbEstimator`:
under `\eqref{eq:h_limit}`, `\eqref{eq:h_dominate}`, and `MemLp g 4 (elevatedNormalLaw θ σ β)`,
`irreducibleVariance P Y (cbEstimator σ α Y ω g) → Var[‖Y - g(Y)‖^2 + h(Y)]` as `α → 0⁺`. -/
theorem tendsto_irreducibleVariance_cbEstimator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n B : ℕ} {θ : Euc n} {σ β : ℝ} (hB : 0 < B) (hβ : 0 < β)
    {Y : Ω → Euc n} {ω : Fin B → Ω → Euc n} {g : Euc n → Euc n} {h H : Euc n → ℝ}
    (hY_meas : Measurable Y) (hω_meas : ∀ b, Measurable (ω b))
    (hY : HasLaw Y (normalMeansLaw θ σ) P) (hω : ∀ b, HasLaw (ω b) (normalMeansLaw 0 σ) P)
    (hYω : IndepFun Y (fun x b ↦ ω b x) P) (hω_indep : iIndepFun ω P)
    (hg_meas : Measurable g)
    (hlim : ∀ᵐ y : Euc n ∂normalMeansLaw θ σ,
      Tendsto (fun α : ℝ ↦ cbSteinTerm σ α g y) (𝓝[>] 0) (𝓝 (h y)))
    (hH_int : Integrable H (normalMeansLaw θ σ))
    (hdom : ∀ α ∈ Set.Ioc 0 β, ∀ᵐ y : Euc n ∂normalMeansLaw θ σ, (cbSteinTerm σ α g y) ^ 2 ≤ H y)
    (hg4 : MemLp g 4 (elevatedNormalLaw θ σ β)) :
    Tendsto (fun α ↦ irreducibleVariance P Y (cbEstimator σ α Y ω g)) (𝓝[>] 0)
      (𝓝 Var[fun y : Euc n ↦ ‖y - g y‖ ^ 2 + h y; normalMeansLaw θ σ]) := by
  let μY := normalMeansLaw θ σ
  let X₀ : Euc n → ℝ := fun y ↦ ‖y - g y‖ ^ 2 + h y
  let X : ℝ → Euc n → ℝ := fun α y ↦ cbTrainTerm σ α g y + cbSteinTerm σ α g y
  have hg4_0 : MemLp g 4 μY := memLp_nm4_of_elev hβ.le hg4
  have htrain0_L2 : MemLp (fun y : Euc n ↦ ‖y - g y‖ ^ 2) 2 μY :=
    memLp_two_norm_sq_of_memLp_four ((IsGaussian.memLp_id _ (4 : ℕ) (by simp)).sub hg4_0)
  obtain ⟨hh_L2, _⟩ := memLp_two_of_ae_tendsto_cbSteinTerm hβ hg_meas hlim hH_int hdom
  have hX₀ : MemLp X₀ 2 μY := htrain0_L2.add hh_L2
  have hgα_of : ∀ α ∈ Set.Ioc 0 β, MemLp g 4 (elevatedNormalLaw θ σ α) := fun α hα ↦
    memLp_elevatedNormalLaw_of_le (by norm_num) (by simp) (by linarith [hα.1]) hα.2 hg4
  have hX_L2 : ∀ᶠ α in 𝓝[>] 0, MemLp (X α) 2 μY := by
    filter_upwards [Ioc_mem_nhdsGT hβ] with α hα
    exact (memLp_two_cbTrainTerm hα.1 hg_meas (hgα_of α hα)).add
      (memLp_two_cbSteinTerm hα.1 hg_meas (hgα_of α hα))
  have h_train_lim := tendsto_integral_sq_cbTrainTerm_sub hβ hg_meas hg4
  have h_stein_lim := tendsto_integral_sq_cbSteinTerm_sub hβ hg_meas hlim hH_int hdom
  have hL2_lim : Tendsto (fun α ↦ ∫ y, (X α y - X₀ y) ^ 2 ∂μY) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun α ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_
      (by simpa only [mul_zero, add_zero] using
        (h_train_lim.const_mul 2).add (h_stein_lim.const_mul 2))
    filter_upwards [Ioc_mem_nhdsGT hβ] with α hα
    have hgα := hgα_of α hα
    have hXα : MemLp (X α) 2 μY :=
      (memLp_two_cbTrainTerm hα.1 hg_meas hgα).add (memLp_two_cbSteinTerm hα.1 hg_meas hgα)
    have ht_diff : MemLp (fun y ↦ cbTrainTerm σ α g y - ‖y - g y‖ ^ 2) 2 μY :=
      (memLp_two_cbTrainTerm hα.1 hg_meas hgα).sub htrain0_L2
    have hs_diff : MemLp (fun y ↦ cbSteinTerm σ α g y - h y) 2 μY :=
      (memLp_two_cbSteinTerm hα.1 hg_meas hgα).sub hh_L2
    have h2_int : Integrable (fun y ↦
        2 * (cbTrainTerm σ α g y - ‖y - g y‖ ^ 2) ^ 2 +
          2 * (cbSteinTerm σ α g y - h y) ^ 2) μY :=
      (ht_diff.integrable_sq.const_mul 2).add (hs_diff.integrable_sq.const_mul 2)
    have hmono := integral_mono_ae (hXα.sub hX₀).integrable_sq h2_int (.of_forall fun y ↦ by
      dsimp only [Pi.sub_apply, X, X₀]
      nlinarith [sq_nonneg ((cbTrainTerm σ α g y - ‖y - g y‖ ^ 2) - (cbSteinTerm σ α g y - h y))])
    rw [integral_add (ht_diff.integrable_sq.const_mul 2) (hs_diff.integrable_sq.const_mul 2),
      integral_const_mul, integral_const_mul] at hmono
    change ∫ y, (X α y - X₀ y) ^ 2 ∂μY ≤ _ at hmono; exact hmono
  refine (tendsto_variance_of_tendsto_integral_sq hX₀ hX_L2 hL2_lim).congr' ?_
  filter_upwards [Ioc_mem_nhdsGT hβ] with α hα
  exact (irreducibleVariance_cbEstimator_eq hB hα.1 hY_meas hω_meas hY hω hYω hω_indep
    hg_meas (hgα_of α hα)).symm

/-- Proposition 5 (`\label{prop:cb_ivar}`, `\eqref{eq:cb_ivar_bd}`) for `byEstimator`:
under the same hypotheses (`2 ≤ B`),
`irreducibleVariance P Y (byEstimator σ α Y ω g) → Var[‖Y - g(Y)‖^2 + h(Y)]` as `α → 0⁺`. -/
theorem tendsto_irreducibleVariance_byEstimator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n B : ℕ} {θ : Euc n} {σ β : ℝ} (hB : 2 ≤ B) (hβ : 0 < β)
    {Y : Ω → Euc n} {ω : Fin B → Ω → Euc n} {g : Euc n → Euc n} {h H : Euc n → ℝ}
    (hY_meas : Measurable Y) (hω_meas : ∀ b, Measurable (ω b))
    (hY : HasLaw Y (normalMeansLaw θ σ) P) (hω : ∀ b, HasLaw (ω b) (normalMeansLaw 0 σ) P)
    (hYω : IndepFun Y (fun x b ↦ ω b x) P) (hω_indep : iIndepFun ω P)
    (hg_meas : Measurable g)
    (hlim : ∀ᵐ y : Euc n ∂normalMeansLaw θ σ,
      Tendsto (fun α : ℝ ↦ cbSteinTerm σ α g y) (𝓝[>] 0) (𝓝 (h y)))
    (hH_int : Integrable H (normalMeansLaw θ σ))
    (hdom : ∀ α ∈ Set.Ioc 0 β, ∀ᵐ y : Euc n ∂normalMeansLaw θ σ,
      (cbSteinTerm σ α g y) ^ 2 ≤ H y)
    (hg4 : MemLp g 4 (elevatedNormalLaw θ σ β)) :
    Tendsto (fun α ↦ irreducibleVariance P Y (byEstimator σ α Y ω g)) (𝓝[>] 0)
      (𝓝 Var[fun y : Euc n ↦ ‖y - g y‖ ^ 2 + h y; normalMeansLaw θ σ]) := by
  let μY := normalMeansLaw θ σ
  let X₀ : Euc n → ℝ := fun y ↦ ‖y - g y‖ ^ 2 + h y
  let X : ℝ → Euc n → ℝ := fun α y ↦ ‖y - g y‖ ^ 2 + cbSteinTerm σ α g y
  have hg4_0 : MemLp g 4 μY := memLp_nm4_of_elev hβ.le hg4
  have htrain0_L2 : MemLp (fun y : Euc n ↦ ‖y - g y‖ ^ 2) 2 μY :=
    memLp_two_norm_sq_of_memLp_four ((IsGaussian.memLp_id _ (4 : ℕ) (by simp)).sub hg4_0)
  obtain ⟨hh_L2, _⟩ := memLp_two_of_ae_tendsto_cbSteinTerm hβ hg_meas hlim hH_int hdom
  have hX₀ : MemLp X₀ 2 μY := htrain0_L2.add hh_L2
  have hgα_of : ∀ α ∈ Set.Ioc 0 β, MemLp g 4 (elevatedNormalLaw θ σ α) := fun α hα ↦
    memLp_elevatedNormalLaw_of_le (by norm_num) (by simp) (by linarith [hα.1]) hα.2 hg4
  have hX_L2 : ∀ᶠ α in 𝓝[>] 0, MemLp (X α) 2 μY := by
    filter_upwards [Ioc_mem_nhdsGT hβ] with α hα
    exact htrain0_L2.add (memLp_two_cbSteinTerm hα.1 hg_meas (hgα_of α hα))
  have hL2_lim : Tendsto (fun α ↦ ∫ y, (X α y - X₀ y) ^ 2 ∂μY) (𝓝[>] 0) (𝓝 0) := by
    simpa only [X, X₀, add_sub_add_left_eq_sub] using
      tendsto_integral_sq_cbSteinTerm_sub hβ hg_meas hlim hH_int hdom
  refine (tendsto_variance_of_tendsto_integral_sq hX₀ hX_L2 hL2_lim).congr' ?_
  filter_upwards [Ioc_mem_nhdsGT hβ] with α hα
  exact (irreducibleVariance_byEstimator_eq hB hα.1 hY_meas hω_meas hY hω hYω hω_indep
    hg_meas (hgα_of α hα)).symm

end Proposition5

/-! ### 4. Weak differentiability remark (`rem:cb_ivar_wd`) via Hardy–Littlewood maximal bound -/

section WeakDifferentiabilityRemark

open MeasureTheory.VariableLebesgue

private lemma isotropicGaussianPDFReal_eq_iv {n : ℕ} (θ : Euc n) {c : ℝ} (hc : 0 < c)
    (y : Euc n) :
    TauCeti.Probability.multivariateGaussianPDFReal θ (c • (1 : Matrix (Fin n) (Fin n) ℝ)) y =
      (2 * Real.pi * c) ^ (-(n : ℝ) / 2) * Real.exp (-‖y - θ‖ ^ 2 / (2 * c)) := by
  have hinv : (c • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) :=
    Matrix.inv_eq_left_inv (by rw [smul_mul_smul_comm, one_mul, inv_mul_cancel₀ hc.ne', one_smul])
  have hone (v : Euc n) : (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin v = v := by
    ext i; simp [Matrix.toEuclideanLin]
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  simp only [Fintype.card_fin, Matrix.det_smul, Matrix.det_one, mul_one, hinv, map_smul,
    LinearMap.smul_apply, hone, inner_smul_right, real_inner_self_eq_norm_sq]
  have hpow : (2 * Real.pi) ^ (-(n : ℝ) / 2) * (c ^ n) ^ (-(1 : ℝ) / 2) =
      (2 * Real.pi * c) ^ (-(n : ℝ) / 2) := by
    rw [Real.mul_rpow (by positivity) hc.le, ← Real.rpow_natCast c n, ← Real.rpow_mul hc.le]
    congr 2; ring
  rw [hpow, show -(c⁻¹ * ‖y - θ‖ ^ 2) / 2 = -‖y - θ‖ ^ 2 / (2 * c) by field_simp [hc.ne']]

private lemma isotropicGaussianPDFReal_sq_eq_kernel {n : ℕ} (y : Euc n) {s : ℝ} (hs : 0 < s)
    (x : Euc n) :
    TauCeti.Probability.multivariateGaussianPDFReal y
      ((s ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) x = stdGaussianKernel n s (y - x) := by
  rw [isotropicGaussianPDFReal_eq_iv y (sq_pos_of_pos hs) x, stdGaussianKernel_eq_exp hs (y - x),
    norm_sub_rev x y, Real.mul_rpow (by positivity) (sq_nonneg s), ← Real.rpow_two s,
    ← Real.rpow_mul hs.le, show (2 : ℝ) * (-(n : ℝ) / 2) = -(n : ℝ) by ring,
    Real.rpow_neg hs.le, Real.rpow_natCast]

private lemma exp_shift_bound {n : ℕ} {σ α β : ℝ} (hσ : σ ≠ 0) (hα : 0 < α) (hαβ : α ≤ β)
    (θ y x : Euc n) :
    let s : ℝ := Real.sqrt α * |σ|
    let η : ℝ := (4 * (1 + β) * σ ^ 2)⁻¹
    Real.exp (η * ‖x - θ‖ ^ 2) * stdGaussianKernel n s (y - x) ≤
      (Real.sqrt 2) ^ n * Real.exp (‖y - θ‖ ^ 2 / (4 * σ ^ 2)) *
        stdGaussianKernel n (Real.sqrt 2 * s) (y - x) := by
  intro s η
  have hs : 0 < s := mul_pos (Real.sqrt_pos.mpr hα) (abs_pos.mpr hσ)
  have hts : 0 < Real.sqrt 2 * s := mul_pos (Real.sqrt_pos.mpr zero_lt_two) hs
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ; have hβ0 : 0 < β := hα.trans_le hαβ
  have hs2 : s ^ 2 = α * σ ^ 2 := by dsimp [s]; rw [mul_pow, Real.sq_sqrt hα.le, sq_abs]
  have hts2 : (Real.sqrt 2 * s) ^ 2 = 2 * s ^ 2 := by rw [mul_pow, Real.sq_sqrt zero_le_two]
  have htri : ‖x - θ‖ ^ 2 ≤ (1 + β⁻¹) * ‖y - x‖ ^ 2 + (1 + β) * ‖y - θ‖ ^ 2 := by
    have hnorm : ‖x - θ‖ ≤ ‖y - x‖ + ‖y - θ‖ :=
      (norm_sub_rev y x) ▸ norm_sub_le_norm_sub_add_norm_sub x y θ
    have hsq : ‖x - θ‖ ^ 2 ≤ (‖y - x‖ + ‖y - θ‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hdiff : β⁻¹ * ‖y - x‖ ^ 2 + β * ‖y - θ‖ ^ 2 - 2 * ‖y - x‖ * ‖y - θ‖ =
        ((Real.sqrt β)⁻¹ * ‖y - x‖ - Real.sqrt β * ‖y - θ‖) ^ 2 := by
      rw [sub_sq, mul_pow, mul_pow, inv_pow, Real.sq_sqrt hβ0.le,
        show 2 * ((Real.sqrt β)⁻¹ * ‖y - x‖) * (Real.sqrt β * ‖y - θ‖) =
          2 * ((Real.sqrt β)⁻¹ * Real.sqrt β) * ‖y - x‖ * ‖y - θ‖ by ring,
        inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hβ0)]; ring
    linarith [sq_nonneg ((Real.sqrt β)⁻¹ * ‖y - x‖ - Real.sqrt β * ‖y - θ‖)]
  have hη_nn : 0 ≤ η := by dsimp [η]; positivity
  have h1 : η * (1 + β⁻¹) = (4 * β * σ ^ 2)⁻¹ := by
    dsimp [η]; field_simp [hβ0.ne', hσ2.ne', (show 1 + β ≠ 0 by linarith)]; ring
  have h2 : η * (1 + β) = (4 * σ ^ 2)⁻¹ := by
    dsimp [η]; field_simp [hσ2.ne', (show 1 + β ≠ 0 by linarith)]
  have h3 : (4 * β * σ ^ 2)⁻¹ ≤ (4 * s ^ 2)⁻¹ := by
    rw [hs2]; exact inv_anti₀ (by positivity) (by nlinarith)
  have hexp_arg : η * ‖x - θ‖ ^ 2 + (-‖y - x‖ ^ 2 / (2 * s ^ 2)) ≤
      ‖y - θ‖ ^ 2 / (4 * σ ^ 2) + (-‖y - x‖ ^ 2 / (2 * (Real.sqrt 2 * s) ^ 2)) := by
    have hmul := mul_le_mul_of_nonneg_left htri hη_nn
    rw [mul_add, ← mul_assoc, ← mul_assoc, h1, h2] at hmul
    have hterm : (4 * β * σ ^ 2)⁻¹ * ‖y - x‖ ^ 2 ≤ ‖y - x‖ ^ 2 / (4 * s ^ 2) := by
      rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
    rw [hts2]
    have hsplit : -‖y - x‖ ^ 2 / (2 * s ^ 2) + ‖y - x‖ ^ 2 / (4 * s ^ 2) =
        -‖y - x‖ ^ 2 / (2 * (2 * s ^ 2)) := by ring
    have hdiv2 : (4 * σ ^ 2)⁻¹ * ‖y - θ‖ ^ 2 = ‖y - θ‖ ^ 2 / (4 * σ ^ 2) := by ring
    linarith
  rw [stdGaussianKernel_eq_exp hs (y - x), stdGaussianKernel_eq_exp hts (y - x)]
  have hmul_pow : (Real.sqrt 2 * s) ^ n = (Real.sqrt 2) ^ n * s ^ n := mul_pow _ _ _
  have hpref : (2 * Real.pi) ^ (-(n : ℝ) / 2) * (s ^ n)⁻¹ =
      (Real.sqrt 2) ^ n * ((2 * Real.pi) ^ (-(n : ℝ) / 2) * ((Real.sqrt 2 * s) ^ n)⁻¹) := by
    rw [hmul_pow, mul_inv, mul_left_comm ((2 * Real.pi) ^ (-(n : ℝ) / 2)),
      ← mul_assoc ((Real.sqrt 2) ^ n),
      mul_inv_cancel₀ (pow_ne_zero n (Real.sqrt_ne_zero'.mpr zero_lt_two)), one_mul]
  calc Real.exp (η * ‖x - θ‖ ^ 2) *
        ((2 * Real.pi) ^ (-(n : ℝ) / 2) * (s ^ n)⁻¹ * Real.exp (-‖y - x‖ ^ 2 / (2 * s ^ 2)))
      = ((2 * Real.pi) ^ (-(n : ℝ) / 2) * (s ^ n)⁻¹) *
          Real.exp (η * ‖x - θ‖ ^ 2 + (-‖y - x‖ ^ 2 / (2 * s ^ 2))) := by rw [Real.exp_add]; ring
    _ ≤ ((2 * Real.pi) ^ (-(n : ℝ) / 2) * (s ^ n)⁻¹) *
          Real.exp (‖y - θ‖ ^ 2 / (4 * σ ^ 2) + (-‖y - x‖ ^ 2 / (2 * (Real.sqrt 2 * s) ^ 2))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) (by positivity)
    _ = (Real.sqrt 2) ^ n * Real.exp (‖y - θ‖ ^ 2 / (4 * σ ^ 2)) *
          ((2 * Real.pi) ^ (-(n : ℝ) / 2) * ((Real.sqrt 2 * s) ^ n)⁻¹ *
            Real.exp (-‖y - x‖ ^ 2 / (2 * (Real.sqrt 2 * s) ^ 2))) := by
        rw [Real.exp_add, hpref]; ring

private noncomputable def hlKernelConst (n : ℕ) : ℝ :=
  (2 * Real.pi) ^ (-(n : ℝ) / 2) * (2 : ℝ) ^ n +
    2 * ((2 * Real.pi) ^ (-(n : ℝ) / 2) * (8 : ℝ) ^ n * (n.factorial : ℝ))

private lemma hlKernelConst_nonneg (n : ℕ) : 0 ≤ hlKernelConst n := by
  dsimp only [hlKernelConst]; positivity

private lemma integral_mul_stdGaussianKernel_le_maximal {n : ℕ} (hn : 0 < n)
    {F : Euc n → ℝ} (hF_nn : ∀ x, 0 ≤ F x) (y : Euc n) {t : ℝ} (ht : 0 < t)
    (hFt_int : Integrable (fun x ↦ F x * stdGaussianKernel n t (y - x)) volume)
    (hM_lt : hardyLittlewoodMaximalENNReal (fun x ↦ ENNReal.ofReal (F x)) y < ⊤) :
    ∫ x, F x * stdGaussianKernel n t (y - x) ∂volume ≤
      hlKernelConst n *
        (hardyLittlewoodMaximalENNReal (fun x ↦ ENNReal.ofReal (F x)) y).toReal := by
  let M_y : ℝ≥0∞ := hardyLittlewoodMaximalENNReal (fun x ↦ ENNReal.ofReal (F x)) y
  let Q : ℕ → AxisCube n := fun k ↦ ⟨y, (2 : ℝ) ^ (k + 1) * t, by positivity⟩
  let A : ℕ → Set (Euc n) := fun k ↦ match k with
    | 0 => (Q 0).toSet
    | m + 1 => (Q (m + 1)).toSet \ (Q m).toSet
  have hA_sub (k : ℕ) : A k ⊆ (Q k).toSet := by
    cases k <;> [exact Subset.rfl; exact Set.sdiff_subset]
  have hcov : (⋃ k : ℕ, A k) = Set.univ := by
    ext x; simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (‖x - y‖ / t) (by norm_num : (1 : ℝ) < 2)
    have hmem_k : x ∈ (Q k).toSet := fun i ↦ by
      have hcoord : |x i - y i| ≤ ‖x - y‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i
      have hlt : ‖x - y‖ < (2 : ℝ) ^ k * t := (div_lt_iff₀ ht).mp hk
      change |x i - y i| ≤ (2 : ℝ) ^ (k + 1) * t / 2; rw [pow_succ]; linarith
    classical
    let hEx : ∃ m, x ∈ (Q m).toSet := ⟨k, hmem_k⟩
    let k₀ : ℕ := Nat.find hEx; have hk₀ : x ∈ (Q k₀).toSet := Nat.find_spec hEx
    cases hk_eq : k₀ with
    | zero => exact ⟨0, by simpa [A, hk_eq] using hk₀⟩
    | succ m => exact ⟨m + 1, hk_eq ▸ hk₀, Nat.find_min hEx (by change m < k₀; omega)⟩
  let c₀ : ℝ := (2 * Real.pi) ^ (-(n : ℝ) / 2) * (2 : ℝ) ^ n
  let c₁ : ℝ := (2 * Real.pi) ^ (-(n : ℝ) / 2) * (8 : ℝ) ^ n * (n.factorial : ℝ)
  have hc₀_nn : 0 ≤ c₀ := by dsimp [c₀]; positivity
  have hc₁_nn : 0 ≤ c₁ := by dsimp [c₁]; positivity
  have hvol_Q (k : ℕ) : (Q k).volume = (2 : ℝ) ^ ((k + 1) * n) * t ^ n := by
    rw [AxisCube.volume_def]; simp only [Q, mul_pow, ← pow_mul]
  have hkern_0 {x : Euc n} (_hx : x ∈ A 0) :
      stdGaussianKernel n t (y - x) ≤ c₀ * (Q 0).volume⁻¹ := by
    rw [stdGaussianKernel_eq_exp ht (y - x),
      show (Q 0).volume = (2 : ℝ) ^ n * t ^ n by simpa using hvol_Q 0, mul_inv]
    have hexp : Real.exp (-‖y - x‖ ^ 2 / (2 * t ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    refine (mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq ?_
    dsimp [c₀]; field_simp [pow_ne_zero n (two_ne_zero : (2 : ℝ) ≠ 0)]
  have hkern_succ (m : ℕ) {x : Euc n} (hx : x ∈ A (m + 1)) :
      stdGaussianKernel n t (y - x) ≤ c₁ * (1 / 2 : ℝ) ^ m * (Q (m + 1)).volume⁻¹ := by
    have hnot : x ∉ (Q m).toSet := hx.2
    simp only [AxisCube.mem_toSet, not_forall, not_le, Q] at hnot
    obtain ⟨i, hi⟩ := hnot
    have hnorm_gt : (2 : ℝ) ^ m * t < ‖y - x‖ := by
      have hi_lt : (2 : ℝ) ^ m * t < |x i - y i| := by rw [pow_succ] at hi; linarith
      exact hi_lt.trans_le (by
        rw [norm_sub_rev]; simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i)
    have hexp_le : Real.exp (-‖y - x‖ ^ 2 / (2 * t ^ 2)) ≤ Real.exp (-(4 : ℝ) ^ m / 2) := by
      refine Real.exp_le_exp.mpr ?_
      have h4 : ((2 : ℝ) ^ m * t) ^ 2 / (2 * t ^ 2) = (4 : ℝ) ^ m / 2 := by
        rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
        field_simp [ht.ne']
      rw [neg_div, neg_div, neg_le_neg_iff, ← h4]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hnorm_gt.le 2)
        (by positivity)
    have hfac := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))).mp
      (Real.pow_div_factorial_le_exp ((4 : ℝ) ^ m / 2) (by positivity) n)
    have hexp_pow : Real.exp (-(4 : ℝ) ^ m / 2) ≤
        (n.factorial : ℝ) * (2 : ℝ) ^ n / ((4 : ℝ) ^ m) ^ n := by
      rw [show -(4 : ℝ) ^ m / 2 = -((4 : ℝ) ^ m / 2) by ring, Real.exp_neg, inv_eq_one_div,
        div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
      rw [div_pow, div_le_iff₀ (by positivity)] at hfac; linarith
    have h4m_eq : ((4 : ℝ) ^ m) ^ n = ((2 : ℝ) ^ n) ^ m * ((2 : ℝ) ^ n) ^ m := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
      congr 1; ring
    have hinv_le : ((2 : ℝ) ^ n : ℝ)⁻¹ ^ m ≤ (1 / 2 : ℝ) ^ m :=
      pow_le_pow_left₀ (by positivity) (inv_anti₀ zero_lt_two
        (by simpa using pow_le_pow_right₀ one_le_two hn) |>.trans_eq (by norm_num)) m
    have hpow_exp : (2 : ℝ) ^ ((m + 2) * n) * Real.exp (-(4 : ℝ) ^ m / 2) ≤
        (8 : ℝ) ^ n * (n.factorial : ℝ) * (1 / 2 : ℝ) ^ m := by
      have h2split : (2 : ℝ) ^ ((m + 2) * n) = (4 : ℝ) ^ n * ((2 : ℝ) ^ n) ^ m := by
        rw [add_mul, pow_add, pow_mul, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]; ring
      calc (2 : ℝ) ^ ((m + 2) * n) * Real.exp (-(4 : ℝ) ^ m / 2)
          ≤ (2 : ℝ) ^ ((m + 2) * n) * ((n.factorial : ℝ) * (2 : ℝ) ^ n / ((4 : ℝ) ^ m) ^ n) :=
            mul_le_mul_of_nonneg_left hexp_pow (by positivity)
        _ = (8 : ℝ) ^ n * (n.factorial : ℝ) * (((2 : ℝ) ^ n)⁻¹ ^ m) := by
            rw [h2split, h4m_eq, inv_pow]; field_simp; rw [← mul_pow]; norm_num
        _ ≤ (8 : ℝ) ^ n * (n.factorial : ℝ) * (1 / 2 : ℝ) ^ m :=
            mul_le_mul_of_nonneg_left hinv_le (by positivity)
    rw [stdGaussianKernel_eq_exp ht (y - x), hvol_Q (m + 1), mul_inv,
      show m + 1 + 1 = m + 2 by ring]
    calc (2 * Real.pi) ^ (-(n : ℝ) / 2) * (t ^ n)⁻¹ * Real.exp (-‖y - x‖ ^ 2 / (2 * t ^ 2))
        ≤ (2 * Real.pi) ^ (-(n : ℝ) / 2) * (t ^ n)⁻¹ * Real.exp (-(4 : ℝ) ^ m / 2) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = (2 * Real.pi) ^ (-(n : ℝ) / 2) * ((2 : ℝ) ^ ((m + 2) * n) *
            Real.exp (-(4 : ℝ) ^ m / 2)) * (((2 : ℝ) ^ ((m + 2) * n))⁻¹ * (t ^ n)⁻¹) := by
          field_simp [pow_ne_zero ((m + 2) * n) (two_ne_zero : (2 : ℝ) ≠ 0), pow_ne_zero n ht.ne']
      _ ≤ (2 * Real.pi) ^ (-(n : ℝ) / 2) * ((8 : ℝ) ^ n * (n.factorial : ℝ) * (1 / 2 : ℝ) ^ m) *
            (((2 : ℝ) ^ ((m + 2) * n))⁻¹ * (t ^ n)⁻¹) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_exp (by positivity))
            (by positivity)
      _ = c₁ * (1 / 2 : ℝ) ^ m * (((2 : ℝ) ^ ((m + 2) * n))⁻¹ * (t ^ n)⁻¹) := by
          dsimp [c₁]; ring
  have havg_le (k : ℕ) :
      ∫⁻ x in A k, ENNReal.ofReal (F x * (Q k).volume⁻¹) ∂volume ≤ M_y := by
    have hvol_pos := (Q k).volume_pos
    calc ∫⁻ x in A k, ENNReal.ofReal (F x * (Q k).volume⁻¹) ∂volume
        ≤ ∫⁻ x in (Q k).toSet, ENNReal.ofReal (F x * (Q k).volume⁻¹) ∂volume :=
          lintegral_mono' (Measure.restrict_mono (hA_sub k) le_rfl) le_rfl
      _ = (ENNReal.ofReal (Q k).volume)⁻¹ *
            ∫⁻ x in (Q k).toSet, ENNReal.ofReal (F x) ∂volume := by
          rw [setLIntegral_congr_fun (Q k).measurableSet_toSet fun x _ ↦ by
            rw [ENNReal.ofReal_mul (hF_nn x), ENNReal.ofReal_inv_of_pos hvol_pos],
            lintegral_mul_const' _ _
              (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hvol_pos).ne'), mul_comm]
      _ = cubeAverageENNReal (Q k) (fun x ↦ ENNReal.ofReal (F x)) :=
          (cubeAverageENNReal_def (Q k) _).symm
      _ ≤ M_y := cubeAverageENNReal_le_hardyLittlewoodMaximalENNReal (Q k)
          (AxisCube.center_mem_toSet (Q k))
  have hA_bound (k : ℕ) {c : ℝ} (hc : 0 ≤ c) (hAm : MeasurableSet (A k))
      (hk : ∀ x ∈ A k, stdGaussianKernel n t (y - x) ≤ c * (Q k).volume⁻¹) :
      ∫⁻ x in A k, ENNReal.ofReal (F x * stdGaussianKernel n t (y - x)) ∂volume ≤
        ENNReal.ofReal c * M_y := by
    calc ∫⁻ x in A k, ENNReal.ofReal (F x * stdGaussianKernel n t (y - x)) ∂volume
        ≤ ∫⁻ x in A k, ENNReal.ofReal c * ENNReal.ofReal (F x * (Q k).volume⁻¹) ∂volume := by
          refine lintegral_mono_ae (ae_restrict_of_forall_mem hAm fun x hx ↦ ?_)
          rw [← ENNReal.ofReal_mul hc]
          exact ENNReal.ofReal_le_ofReal (by
            have := mul_le_mul_of_nonneg_left (hk x hx) (hF_nn x); linarith)
      _ = ENNReal.ofReal c * ∫⁻ x in A k, ENNReal.ofReal (F x * (Q k).volume⁻¹) ∂volume :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal c * M_y := mul_le_mul_right (havg_le k) _
  have hA0_le := hA_bound 0 hc₀_nn (Q 0).measurableSet_toSet fun _ hx ↦ hkern_0 hx
  have hAm_le (m : ℕ) :
      ∫⁻ x in A (m + 1), ENNReal.ofReal (F x * stdGaussianKernel n t (y - x)) ∂volume ≤
        (ENNReal.ofReal c₁ * M_y) * (2⁻¹ : ℝ≥0∞) ^ m := by
    refine (hA_bound (m + 1) (mul_nonneg hc₁_nn (by positivity))
      ((Q (m + 1)).measurableSet_toSet.diff (Q m).measurableSet_toSet)
      fun _ hx ↦ hkern_succ m hx).trans_eq ?_
    rw [ENNReal.ofReal_mul hc₁_nn, ENNReal.ofReal_pow (by positivity),
      show ENNReal.ofReal (1 / 2 : ℝ) = (2⁻¹ : ℝ≥0∞) by
        rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]]
    ring
  have hsum_le :
      ∫⁻ x, ENNReal.ofReal (F x * stdGaussianKernel n t (y - x)) ∂volume ≤
        ENNReal.ofReal (hlKernelConst n) * M_y := by
    calc ∫⁻ x, ENNReal.ofReal (F x * stdGaussianKernel n t (y - x)) ∂volume
        = ∫⁻ x in (⋃ k : ℕ, A k),
            ENNReal.ofReal (F x * stdGaussianKernel n t (y - x)) ∂volume := by
          rw [hcov, Measure.restrict_univ]
      _ ≤ ∑' k : ℕ, ∫⁻ x in A k, ENNReal.ofReal (F x * stdGaussianKernel n t (y - x)) ∂volume :=
          lintegral_iUnion_le A _
      _ = ⨆ N : ℕ, ∑ k ∈ Finset.range N,
            ∫⁻ x in A k, ENNReal.ofReal (F x * stdGaussianKernel n t (y - x)) ∂volume :=
          ENNReal.tsum_eq_iSup_nat
      _ ≤ ENNReal.ofReal (hlKernelConst n) * M_y := by
          refine iSup_le fun N ↦ ?_
          cases N with
          | zero => simp
          | succ N =>
            rw [Finset.sum_range_succ']
            have htail : (∑ m ∈ Finset.range N, ∫⁻ x in A (m + 1),
                  ENNReal.ofReal (F x * stdGaussianKernel n t (y - x)) ∂volume) ≤
                (ENNReal.ofReal c₁ * M_y) * 2 := by
              calc _ ≤ ∑ m ∈ Finset.range N, (ENNReal.ofReal c₁ * M_y) * (2⁻¹ : ℝ≥0∞) ^ m :=
                    Finset.sum_le_sum fun m _ ↦ hAm_le m
                _ ≤ ∑' m : ℕ, (ENNReal.ofReal c₁ * M_y) * (2⁻¹ : ℝ≥0∞) ^ m := sum_le_tsum _
                _ = (ENNReal.ofReal c₁ * M_y) * 2 := by
                    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
            rw [add_comm]
            refine (add_le_add hA0_le htail).trans_eq ?_
            dsimp only [hlKernelConst, c₀, c₁]
            rw [ENNReal.ofReal_add hc₀_nn (mul_nonneg zero_le_two hc₁_nn),
              ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
            ring
  change ∫⁻ x, ENNReal.ofReal (F x * stdGaussianKernel n t (y - x)) ∂volume ≤
    ENNReal.ofReal (hlKernelConst n) *
      hardyLittlewoodMaximalENNReal (fun x ↦ ENNReal.ofReal (F x)) y at hsum_le
  rw [← ofReal_integral_eq_lintegral_ofReal hFt_int
      (.of_forall fun x ↦ mul_nonneg (hF_nn x) (stdGaussianKernel_pos ht (y - x)).le),
    ← ENNReal.ofReal_toReal hM_lt.ne, ← ENNReal.ofReal_mul (hlKernelConst_nonneg n)] at hsum_le
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (hlKernelConst_nonneg n)
    ENNReal.toReal_nonneg)).mp hsum_le

private lemma memLp_two_stdGaussianKernel_sub {n : ℕ} (y : Euc n) {t : ℝ} (ht : 0 < t) :
    MemLp (fun x ↦ stdGaussianKernel n t (y - x)) 2 volume := by
  have hcont : Continuous (fun x ↦ stdGaussianKernel n t (y - x)) :=
    (continuous_stdGaussianKernel t).comp (continuous_const.sub continuous_id)
  have hint1 : Integrable (fun x ↦ stdGaussianKernel n t (y - x)) volume :=
    ((Measure.measurePreserving_sub_left volume y).integrable_comp_emb
      (Homeomorph.subLeft y).measurableEmbedding (g := stdGaussianKernel n t)).mpr
      (((integrable_normalMeansLaw_iff_volume (0 : Euc n) ht.ne' (fun _ ↦ (1 : ℝ))).mp
        (integrable_const 1)).congr (.of_forall fun u ↦ by
          dsimp only; rw [one_mul, ← stdGaussianKernel_eq_pdf ht]))
  let K_t : ℝ := (2 * Real.pi) ^ (-(n : ℝ) / 2) * (t ^ n)⁻¹
  refine (memLp_two_iff_integrable_sq hcont.aestronglyMeasurable).mpr
    ((hint1.const_mul K_t).mono' (hcont.pow 2).aestronglyMeasurable (.of_forall fun x ↦ ?_))
  have hbd : stdGaussianKernel n t (y - x) ≤ K_t := by
    rw [stdGaussianKernel_eq_exp ht (y - x)]
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right hbd (stdGaussianKernel_pos ht (y - x)).le

/-- Weak-differentiability dominating condition: if `0 < β`, `g` has
diagonal weak partials `dgDiag` integrable under `elevatedNormalLaw θ σ β`, `g ∈ L²`, and the
divergence `∑ i, dgDiag i` is square-integrable under `elevatedNormalLaw θ σ β`, then there
exists `H ∈ L¹(normalMeansLaw θ σ)` such that `(cbSteinTerm σ α g y)^2 ≤ H y` for a.e. `y` and
all `α ∈ Ioc 0 β`. -/
theorem exists_dominating_cbSteinTerm_of_weak {n : ℕ} (θ : Euc n) (σ : ℝ) {β : ℝ} (hβ : 0 < β)
    {g : Euc n → Euc n} {dgDiag : Fin n → Euc n → ℝ}
    (hg_weak : HasDiagWeakPartials g dgDiag)
    (hg2 : MemLp g 2 (elevatedNormalLaw θ σ β))
    (hdg1 : ∀ i : Fin n, Integrable (dgDiag i) (elevatedNormalLaw θ σ β))
    (hdiv2 : MemLp (fun x ↦ ∑ i : Fin n, dgDiag i x) 2 (elevatedNormalLaw θ σ β)) :
    ∃ H : Euc n → ℝ, Integrable H (normalMeansLaw θ σ) ∧
      ∀ᵐ y : Euc n ∂normalMeansLaw θ σ, ∀ α ∈ Set.Ioc 0 β,
        (cbSteinTerm σ α g y) ^ 2 ≤ H y := by
  rcases eq_or_ne σ 0 with rfl | hσ
  · refine ⟨0, integrable_zero _ _ _, .of_forall fun y α _ ↦ ?_⟩
    simp [cbSteinTerm_apply, normalMeansLaw_eq_dirac_zero]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, integrable_zero _ _ _, .of_forall fun y α _ ↦ ?_⟩
    have h0 : ∀ z : Euc 0, z = 0 := fun z ↦ Subsingleton.elim z 0
    simp [cbSteinTerm_apply, h0]
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ; have h1β : 0 < 1 + β := by linarith
  let cβ : ℝ := (1 + β) * σ ^ 2; have hcβ : 0 < cβ := mul_pos h1β hσ2
  let η : ℝ := (4 * (1 + β) * σ ^ 2)⁻¹
  let D : Euc n → ℝ := fun x ↦ ∑ i : Fin n, dgDiag i x
  let F : Euc n → ℝ := fun x ↦ |D x| * Real.exp (-η * ‖x - θ‖ ^ 2)
  have hD2 : MemLp D 2 (elevatedNormalLaw θ σ β) := hdiv2
  have hD_aesm : AEStronglyMeasurable D volume :=
    hD2.aestronglyMeasurable.mono_ac
      (volume_absolutelyContinuous_elevatedNormalLaw θ hσ (by linarith))
  have hF_aesm : AEStronglyMeasurable F volume :=
    (continuous_abs.comp_aestronglyMeasurable hD_aesm).mul ((Real.continuous_exp.comp
      (continuous_const.mul ((continuous_norm.comp
        (continuous_id.sub continuous_const)).pow 2))).aestronglyMeasurable)
  have hF_nn (x : Euc n) : 0 ≤ F x := mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)
  have hD_sq_int : Integrable (fun x ↦ (D x) ^ 2 *
      TauCeti.Probability.multivariateGaussianPDFReal θ (cβ • (1 : Matrix (Fin n) (Fin n) ℝ)) x)
      volume := by
    have hD2' : Integrable (fun x ↦ (D x) ^ 2) (normalMeansLaw θ (Real.sqrt (1 + β) * σ)) := by
      rw [← elevatedNormalLaw_eq_normalMeansLaw_sqrt θ σ h1β.le]; exact hD2.integrable_sq
    have hs_ne : Real.sqrt (1 + β) * σ ≠ 0 := mul_ne_zero (Real.sqrt_ne_zero'.mpr h1β) hσ
    have hc_eq : (Real.sqrt (1 + β) * σ) ^ 2 = cβ := by
      dsimp [cβ]; rw [mul_pow, Real.sq_sqrt h1β.le]
    simpa only [hc_eq] using
      (integrable_normalMeansLaw_iff_volume θ hs_ne (fun x ↦ (D x) ^ 2)).mp hD2'
  have hF_sq_int : Integrable (fun x ↦ (F x) ^ 2) volume := by
    refine (hD_sq_int.const_mul ((2 * Real.pi * cβ) ^ ((n : ℝ) / 2))).congr
      (.of_forall fun x ↦ ?_)
    dsimp only; rw [isotropicGaussianPDFReal_eq_iv θ hcβ x]
    have harg : -2 * η * ‖x - θ‖ ^ 2 = -‖x - θ‖ ^ 2 / (2 * cβ) := by
      dsimp [η, cβ]; field_simp [h1β.ne', hσ2.ne']; ring
    have hpi : (2 * Real.pi * cβ) ^ ((n : ℝ) / 2) * (2 * Real.pi * cβ) ^ (-(n : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add (by positivity), show (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 by ring,
        Real.rpow_zero]
    dsimp only [F]
    rw [mul_pow, sq_abs, pow_two (Real.exp _), ← Real.exp_add,
      show -η * ‖x - θ‖ ^ 2 + -η * ‖x - θ‖ ^ 2 = -2 * η * ‖x - θ‖ ^ 2 by ring, harg,
      show (2 * Real.pi * cβ) ^ ((n : ℝ) / 2) * ((D x) ^ 2 *
        ((2 * Real.pi * cβ) ^ (-(n : ℝ) / 2) * Real.exp (-‖x - θ‖ ^ 2 / (2 * cβ)))) =
        ((2 * Real.pi * cβ) ^ ((n : ℝ) / 2) * (2 * Real.pi * cβ) ^ (-(n : ℝ) / 2)) *
          ((D x) ^ 2 * Real.exp (-‖x - θ‖ ^ 2 / (2 * cβ))) by ring, hpi, one_mul]
  have hF_L2 : MemLp F 2 volume := (memLp_two_iff_integrable_sq hF_aesm).mpr hF_sq_int
  let M_hl : Euc n → ℝ≥0∞ := hardyLittlewoodMaximalENNReal (fun x ↦ ENNReal.ofReal (F x))
  obtain ⟨_, _, hM_strong⟩ :=
    lintegral_hardyLittlewoodMaximalENNReal_rpow_le (n := n) (s := 2) one_lt_two
  have hF_lint : ∫⁻ x, (ENNReal.ofReal (F x)) ^ (2 : ℝ) ∂volume < ⊤ := by
    rw [show (fun x ↦ (ENNReal.ofReal (F x)) ^ (2 : ℝ)) = fun x ↦ ENNReal.ofReal ((F x) ^ 2)
        from funext fun x ↦ by rw [ENNReal.rpow_two, ENNReal.ofReal_pow (hF_nn x)],
      ← ofReal_integral_eq_lintegral_ofReal hF_sq_int (.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_lt_top
  have hM_lint : ∫⁻ y, (M_hl y) ^ (2 : ℝ) ∂volume < ⊤ :=
    (hM_strong _).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF_lint)
  have hM_meas : Measurable M_hl := measurable_hardyLittlewoodMaximalENNReal _
  have hM_lt_ae : ∀ᵐ y : Euc n ∂volume, M_hl y < ⊤ := by
    refine (ae_lt_top (hM_meas.pow_const (2 : ℝ)) hM_lint.ne).mono fun y hy ↦
      lt_of_not_ge fun hge ↦ ?_
    rw [top_le_iff.mp hge, ENNReal.top_rpow_of_pos zero_lt_two] at hy; exact lt_irrefl ⊤ hy
  have hM_nm_ae : ∀ᵐ y : Euc n ∂normalMeansLaw θ σ, M_hl y < ⊤ :=
    normalMeansLaw_eq_volume_withDensity θ hσ ▸
      (withDensity_absolutelyContinuous _ _).ae_le hM_lt_ae
  have hM_sq_int : Integrable (fun y ↦ (M_hl y).toReal ^ 2) volume := by
    refine ⟨(hM_meas.ennreal_toReal.pow_const 2).aestronglyMeasurable,
      (lintegral_mono fun y ↦ ?_).trans_lt hM_lint⟩
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _), ENNReal.ofReal_pow
      ENNReal.toReal_nonneg, ← ENNReal.rpow_two]
    exact ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le zero_le_two
  let C_tot : ℝ := (2 * σ ^ 2 * (Real.sqrt 2) ^ n * hlKernelConst n) ^ 2
  let H : Euc n → ℝ := fun y ↦ C_tot * Real.exp (‖y - θ‖ ^ 2 / (2 * σ ^ 2)) * (M_hl y).toReal ^ 2
  have hH_int : Integrable H (normalMeansLaw θ σ) := by
    rw [integrable_normalMeansLaw_iff_volume θ hσ]
    refine (hM_sq_int.const_mul (C_tot * (2 * Real.pi * σ ^ 2) ^ (-(n : ℝ) / 2))).congr
      (.of_forall fun y ↦ ?_)
    dsimp only; rw [isotropicGaussianPDFReal_eq_iv θ hσ2 y]; dsimp only [H]
    have hexp :
        Real.exp (‖y - θ‖ ^ 2 / (2 * σ ^ 2)) * Real.exp (-‖y - θ‖ ^ 2 / (2 * σ ^ 2)) = 1 := by
      rw [← Real.exp_add,
        show ‖y - θ‖ ^ 2 / (2 * σ ^ 2) + -‖y - θ‖ ^ 2 / (2 * σ ^ 2) = 0 by ring, Real.exp_zero]
    rw [show C_tot * (2 * Real.pi * σ ^ 2) ^ (-(n : ℝ) / 2) * (M_hl y).toReal ^ 2 =
        C_tot * (2 * Real.pi * σ ^ 2) ^ (-(n : ℝ) / 2) *
          (Real.exp (‖y - θ‖ ^ 2 / (2 * σ ^ 2)) * Real.exp (-‖y - θ‖ ^ 2 / (2 * σ ^ 2))) *
          (M_hl y).toReal ^ 2 by rw [hexp, mul_one]]
    ring
  refine ⟨H, hH_int, ?_⟩
  filter_upwards [hM_nm_ae] with y hyM α hα
  have hα0 : 0 < α := hα.1; have hαβ : α ≤ β := hα.2
  let s : ℝ := Real.sqrt α * |σ|
  have hs : 0 < s := mul_pos (Real.sqrt_pos.mpr hα0) (abs_pos.mpr hσ)
  let t : ℝ := Real.sqrt 2 * s; have ht : 0 < t := mul_pos (Real.sqrt_pos.mpr zero_lt_two) hs
  have hlt : s ^ 2 < (1 + β) * σ ^ 2 := by
    dsimp [s]; rw [mul_pow, Real.sq_sqrt hα0.le, sq_abs]; nlinarith [sq_pos_of_ne_zero hσ]
  have hlaw := hasLaw_add_sqrt_smul_normalMeans y σ hα0
  have hD_ys : Integrable D (normalMeansLaw y s) :=
    integrable_normalMeansLaw_of_var_lt θ y (by linarith) hlt
      (integrable_finsetSum Finset.univ fun i _ ↦ hdg1 i)
  have hdg_ys (i : Fin n) : Integrable (dgDiag i) (normalMeansLaw y s) :=
    integrable_normalMeansLaw_of_var_lt θ y (by linarith) hlt (hdg1 i)
  have hstein_eq : cbSteinTerm σ α g y =
      2 * σ ^ 2 * ∫ x, D x * stdGaussianKernel n s (y - x) ∂volume := by
    rw [cbSteinTerm_eq_two_mul_sq_sum_conv θ σ hα0 hαβ hg_weak hg2 hdg1 y]; congr 1
    have hsum_eq : (∑ i : Fin n, ∫ z, dgDiag i (y + Real.sqrt α • z) ∂normalMeansLaw 0 σ) =
        ∫ u, D u ∂normalMeansLaw y s := by
      have hcomp (i : Fin n) : ∫ z, dgDiag i (y + Real.sqrt α • z) ∂normalMeansLaw 0 σ =
          ∫ u, dgDiag i u ∂normalMeansLaw y s :=
        hlaw.integral_comp (hdg_ys i).aestronglyMeasurable
      simp_rw [hcomp]; exact (integral_finsetSum Finset.univ fun i _ ↦ hdg_ys i).symm
    rw [hsum_eq, integral_normalMeansLaw_eq_volume y hs.ne']
    exact integral_congr_ae (.of_forall fun x ↦ by
      dsimp only; rw [isotropicGaussianPDFReal_sq_eq_kernel y hs x])
  have hFt_int : Integrable (fun x ↦ F x * stdGaussianKernel n t (y - x)) volume :=
    hF_L2.integrable_mul (memLp_two_stdGaussianKernel_sub y ht)
  have hDs_int : Integrable (fun x ↦ |D x| * stdGaussianKernel n s (y - x)) volume :=
    ((integrable_normalMeansLaw_iff_volume y hs.ne' (fun x ↦ |D x|)).mp hD_ys.abs).congr
      (.of_forall fun x ↦ by dsimp only; rw [isotropicGaussianPDFReal_sq_eq_kernel y hs x])
  have habs_le : |cbSteinTerm σ α g y| ≤
      2 * σ ^ 2 * (Real.sqrt 2) ^ n * Real.exp (‖y - θ‖ ^ 2 / (4 * σ ^ 2)) *
        (hlKernelConst n * (M_hl y).toReal) := by
    rw [hstein_eq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * σ ^ 2)]
    have h1 : |∫ x, D x * stdGaussianKernel n s (y - x) ∂volume| ≤
        ∫ x, |D x| * stdGaussianKernel n s (y - x) ∂volume :=
      abs_integral_le_integral_abs.trans_eq (integral_congr_ae (.of_forall fun x ↦ by
        dsimp only; rw [abs_mul, abs_of_pos (stdGaussianKernel_pos hs (y - x))]))
    have h2 : ∫ x, |D x| * stdGaussianKernel n s (y - x) ∂volume ≤
        (Real.sqrt 2) ^ n * Real.exp (‖y - θ‖ ^ 2 / (4 * σ ^ 2)) *
          ∫ x, F x * stdGaussianKernel n t (y - x) ∂volume := by
      rw [← integral_const_mul]
      refine integral_mono hDs_int (hFt_int.const_mul _) fun x ↦ ?_
      calc |D x| * stdGaussianKernel n s (y - x)
          = |D x| * Real.exp (-η * ‖x - θ‖ ^ 2) *
              (Real.exp (η * ‖x - θ‖ ^ 2) * stdGaussianKernel n s (y - x)) := by
            rw [mul_assoc, ← mul_assoc (Real.exp (-η * ‖x - θ‖ ^ 2)), ← Real.exp_add,
              neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
        _ ≤ F x * ((Real.sqrt 2) ^ n * Real.exp (‖y - θ‖ ^ 2 / (4 * σ ^ 2)) *
              stdGaussianKernel n t (y - x)) :=
            mul_le_mul_of_nonneg_left (exp_shift_bound hσ hα0 hαβ θ y x) (hF_nn x)
        _ = _ := by ring
    have h3 := integral_mul_stdGaussianKernel_le_maximal hn hF_nn y ht hFt_int hyM
    linarith [mul_le_mul_of_nonneg_left
      (h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))))
      (by positivity : 0 ≤ 2 * σ ^ 2)]
  have hsq := pow_le_pow_left₀ (abs_nonneg (cbSteinTerm σ α g y)) habs_le 2
  rw [sq_abs] at hsq; refine hsq.trans_eq ?_; dsimp only [H, C_tot]
  rw [mul_pow, mul_pow, mul_pow, sq (Real.exp _), ← Real.exp_add,
    show ‖y - θ‖ ^ 2 / (4 * σ ^ 2) + ‖y - θ‖ ^ 2 / (4 * σ ^ 2) =
      ‖y - θ‖ ^ 2 / (2 * σ ^ 2) by ring]; ring

private lemma cbSteinTerm_weak_setup {n : ℕ} (θ : Euc n) (σ : ℝ) {β : ℝ} (hβ : 0 < β)
    {g : Euc n → Euc n} {dgDiag : Fin n → Euc n → ℝ} (hg_meas : Measurable g)
    (hg_weak : HasDiagWeakPartials g dgDiag) (hg4 : MemLp g 4 (elevatedNormalLaw θ σ β))
    (hdg1 : ∀ i : Fin n, Integrable (dgDiag i) (elevatedNormalLaw θ σ β))
    (hdiv2 : MemLp (fun y ↦ ∑ i : Fin n, dgDiag i y) 2 (elevatedNormalLaw θ σ β)) :
    ∃ H : Euc n → ℝ, Integrable H (normalMeansLaw θ σ) ∧
      (∀ᵐ y : Euc n ∂normalMeansLaw θ σ, Tendsto (fun α : ℝ ↦ cbSteinTerm σ α g y)
        (𝓝[>] 0) (𝓝 (2 * σ ^ 2 * ∑ i : Fin n, dgDiag i y))) ∧
      (∀ α ∈ Set.Ioc 0 β, ∀ᵐ y : Euc n ∂normalMeansLaw θ σ, (cbSteinTerm σ α g y) ^ 2 ≤ H y) ∧
      AEStronglyMeasurable
        (fun y : Euc n ↦ ‖y - g y‖ ^ 2 + 2 * σ ^ 2 * ∑ i : Fin n, dgDiag i y)
        (normalMeansLaw θ σ) := by
  have hg2 : MemLp g 2 (elevatedNormalLaw θ σ β) := hg4.mono_exponent (by norm_num)
  obtain ⟨H, hH_int, hdom_ae⟩ :=
    exists_dominating_cbSteinTerm_of_weak θ σ hβ hg_weak hg2 hdg1 hdiv2
  have hlim : ∀ᵐ y : Euc n ∂normalMeansLaw θ σ,
      Tendsto (fun α : ℝ ↦ cbSteinTerm σ α g y) (𝓝[>] 0)
        (𝓝 (2 * σ ^ 2 * ∑ i : Fin n, dgDiag i y)) := by
    filter_upwards [ae_all_iff.mpr fun i : Fin n ↦
        ae_tendsto_integral_add_sqrt_smul θ σ (by linarith) (hdg1 i)] with y hy_lim
    refine ((tendsto_finsetSum Finset.univ fun i _ ↦ hy_lim i).const_mul (2 * σ ^ 2)).congr' ?_
    filter_upwards [Ioc_mem_nhdsGT hβ] with α hα
    exact (cbSteinTerm_eq_two_mul_sq_sum_conv θ σ hα.1 hα.2 hg_weak hg2 hdg1 y).symm
  have h2 : AEStronglyMeasurable (fun y : Euc n ↦ ∑ i : Fin n, dgDiag i y)
      (normalMeansLaw θ σ) := by
    rw [← elevatedNormalLaw_zero θ σ]
    exact (memLp_elevatedNormalLaw_of_le (by norm_num) (by simp) (by norm_num) hβ.le
      hdiv2).aestronglyMeasurable
  exact ⟨H, hH_int, hlim, fun α hα ↦ hdom_ae.mono fun y hy ↦ hy α hα,
    ((continuous_norm.pow 2).measurable.comp (measurable_id.sub hg_meas)).aestronglyMeasurable.add
      (h2.const_mul _)⟩

/-- Weak-differentiability specialization of Proposition 5 for
`cbEstimator`: if `g ∈ L⁴(elevatedNormalLaw θ σ β)` has integrable diagonal weak partials `dgDiag`
and square-integrable divergence `∑ i, dgDiag i ∈ L²(elevatedNormalLaw θ σ β)`, then
`irreducibleVariance P Y (cbEstimator σ α Y ω g) → Var[sureEstimator ...]`. -/
theorem tendsto_irreducibleVariance_cbEstimator_of_weak {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n B : ℕ} {θ : Euc n} {σ β : ℝ} (hB : 0 < B)
    (hβ : 0 < β) {Y : Ω → Euc n} {ω : Fin B → Ω → Euc n} {g : Euc n → Euc n}
    {dgDiag : Fin n → Euc n → ℝ} (hY_meas : Measurable Y) (hω_meas : ∀ b, Measurable (ω b))
    (hY : HasLaw Y (normalMeansLaw θ σ) P) (hω : ∀ b, HasLaw (ω b) (normalMeansLaw 0 σ) P)
    (hYω : IndepFun Y (fun x b ↦ ω b x) P) (hω_indep : iIndepFun ω P)
    (hg_meas : Measurable g) (hg_weak : HasDiagWeakPartials g dgDiag)
    (hg4 : MemLp g 4 (elevatedNormalLaw θ σ β))
    (hdg1 : ∀ i : Fin n, Integrable (dgDiag i) (elevatedNormalLaw θ σ β))
    (hdiv2 : MemLp (fun y ↦ ∑ i : Fin n, dgDiag i y) 2 (elevatedNormalLaw θ σ β)) :
    Tendsto (fun α ↦ irreducibleVariance P Y (cbEstimator σ α Y ω g)) (𝓝[>] 0)
      (𝓝 Var[sureEstimator σ g (fun u ↦ ∑ i : Fin n, dgDiag i u); normalMeansLaw θ σ]) := by
  obtain ⟨H, hH_int, hlim, hdom, hsum_sm⟩ :=
    cbSteinTerm_weak_setup θ σ hβ hg_meas hg_weak hg4 hdg1 hdiv2
  have htend := tendsto_irreducibleVariance_cbEstimator hB hβ hY_meas hω_meas hY hω hYω hω_indep
    hg_meas hlim hH_int hdom hg4
  rwa [sureEstimator_def, variance_sub_const hsum_sm ((n : ℝ) * σ ^ 2)]

/-- Weak-Fréchet-derivative specialization of `rem:cb_ivar_wd` using `LinearMap.trace` of `Dg`. -/
theorem tendsto_irreducibleVariance_cbEstimator_trace_of_weak {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n B : ℕ} {θ : Euc n} {σ β : ℝ} (hB : 0 < B)
    (hβ : 0 < β) {Y : Ω → Euc n} {ω : Fin B → Ω → Euc n} {g : Euc n → Euc n}
    {Dg : Euc n → Euc n →L[ℝ] Euc n} (hY_meas : Measurable Y)
    (hω_meas : ∀ b, Measurable (ω b)) (hY : HasLaw Y (normalMeansLaw θ σ) P)
    (hω : ∀ b, HasLaw (ω b) (normalMeansLaw 0 σ) P) (hYω : IndepFun Y (fun x b ↦ ω b x) P)
    (hω_indep : iIndepFun ω P) (hg_meas : Measurable g)
    (hg_weak : TauCeti.HasWeakFDerivOn (volume : Measure (Euc n)) ⊤ g Dg)
    (hg4 : MemLp g 4 (elevatedNormalLaw θ σ β))
    (hDg1 : ∀ i : Fin n,
      Integrable (fun y ↦ Dg y (EuclideanSpace.single i 1) i) (elevatedNormalLaw θ σ β))
    (hdiv2 : MemLp (fun y ↦ LinearMap.trace ℝ (Euc n) (Dg y).toLinearMap) 2
      (elevatedNormalLaw θ σ β)) :
    Tendsto (fun α ↦ irreducibleVariance P Y (cbEstimator σ α Y ω g)) (𝓝[>] 0)
      (𝓝 Var[sureEstimator σ g (fun u ↦ LinearMap.trace ℝ (Euc n) (Dg u).toLinearMap);
        normalMeansLaw θ σ]) := by
  have htr_eq : (fun u ↦ LinearMap.trace ℝ (Euc n) (Dg u).toLinearMap) =
      fun u ↦ ∑ i : Fin n, Dg u (EuclideanSpace.single i 1) i :=
    funext fun u ↦ (sum_apply_single_eq_trace (Dg u)).symm
  rw [htr_eq] at hdiv2 ⊢
  exact tendsto_irreducibleVariance_cbEstimator_of_weak hB hβ hY_meas hω_meas hY hω hYω hω_indep
    hg_meas (HasWeakFDerivOn.hasDiagWeakPartials hg_weak) hg4 hDg1 hdiv2

/-- Weak-differentiability specialization of Proposition 5 for
`byEstimator` (`2 ≤ B`). -/
theorem tendsto_irreducibleVariance_byEstimator_of_weak {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n B : ℕ} {θ : Euc n} {σ β : ℝ} (hB : 2 ≤ B)
    (hβ : 0 < β) {Y : Ω → Euc n} {ω : Fin B → Ω → Euc n} {g : Euc n → Euc n}
    {dgDiag : Fin n → Euc n → ℝ} (hY_meas : Measurable Y) (hω_meas : ∀ b, Measurable (ω b))
    (hY : HasLaw Y (normalMeansLaw θ σ) P) (hω : ∀ b, HasLaw (ω b) (normalMeansLaw 0 σ) P)
    (hYω : IndepFun Y (fun x b ↦ ω b x) P) (hω_indep : iIndepFun ω P)
    (hg_meas : Measurable g) (hg_weak : HasDiagWeakPartials g dgDiag)
    (hg4 : MemLp g 4 (elevatedNormalLaw θ σ β))
    (hdg1 : ∀ i : Fin n, Integrable (dgDiag i) (elevatedNormalLaw θ σ β))
    (hdiv2 : MemLp (fun y ↦ ∑ i : Fin n, dgDiag i y) 2 (elevatedNormalLaw θ σ β)) :
    Tendsto (fun α ↦ irreducibleVariance P Y (byEstimator σ α Y ω g)) (𝓝[>] 0)
      (𝓝 Var[sureEstimator σ g (fun u ↦ ∑ i : Fin n, dgDiag i u); normalMeansLaw θ σ]) := by
  obtain ⟨H, hH_int, hlim, hdom, hsum_sm⟩ :=
    cbSteinTerm_weak_setup θ σ hβ hg_meas hg_weak hg4 hdg1 hdiv2
  have htend := tendsto_irreducibleVariance_byEstimator hB hβ hY_meas hω_meas hY hω hYω hω_indep
    hg_meas hlim hH_int hdom hg4
  rwa [sureEstimator_def, variance_sub_const hsum_sm ((n : ℝ) * σ ^ 2)]

end WeakDifferentiabilityRemark

/-! ### 5. Joint non-vacuity witness -/

section NonVacuity

private lemma variance_norm_sq_normalMeansLaw_eq {n : ℕ} (θ : Euc n) :
    Var[fun y : Euc n ↦ ‖y‖ ^ 2; normalMeansLaw θ 1] = 4 * ‖θ‖ ^ 2 + 2 * (n : ℝ) := by
  let μ0 := normalMeansLaw (n := n) 0 1
  have hmap : μ0.map (fun z : Euc n ↦ θ + z) = normalMeansLaw θ 1 := by
    have h0 := TauCeti.Probability.map_add_smul_multivariateGaussian (0 : Euc n)
      (Matrix.PosSemidef.one.smul (sq_nonneg (1 : ℝ))) θ 1
    simp only [smul_zero, add_zero] at h0; dsimp only [μ0]
    rw [normalMeansLaw_def, normalMeansLaw_def]; simpa only [one_smul, one_pow] using h0
  have hvm := variance_map (μ := μ0) (X := fun y : Euc n ↦ ‖y‖ ^ 2) (Y := fun z : Euc n ↦ θ + z)
    (continuous_norm.pow 2).measurable.aemeasurable
    (measurable_const.add measurable_id).aemeasurable
  rw [← hmap, hvm]
  have hpt : (fun y : Euc n ↦ ‖y‖ ^ 2) ∘ (fun z : Euc n ↦ θ + z) =
      fun z ↦ ‖θ‖ ^ 2 + ((fun w : Euc n ↦ 2 * ⟪w, θ⟫) + fun w : Euc n ↦ ‖w‖ ^ 2) z := by
    ext z; simp only [Function.comp_apply, Pi.add_apply, norm_add_sq_real, real_inner_comm θ z]
    ring
  have hlin : MemLp (fun z : Euc n ↦ 2 * ⟪z, θ⟫) 2 μ0 :=
    (((innerSL ℝ θ).comp_memLp' (IsGaussian.memLp_two_id (μ := μ0))).const_mul 2).ae_eq
      (.of_forall fun z ↦ by simp [real_inner_comm])
  have hsq : MemLp (fun z : Euc n ↦ ‖z‖ ^ 2) 2 μ0 :=
    memLp_two_norm_sq_of_memLp_four (IsGaussian.memLp_id _ (4 : ℕ) (by simp))
  rw [hpt, variance_const_add (hlin.aestronglyMeasurable.add hsq.aestronglyMeasurable),
    variance_add hlin hsq, variance_const_mul, variance_inner_normalMeansLaw_zero,
    covariance_const_mul_left, covariance_comm, cov_norm_sq_inner_normalMeans_zero,
    variance_norm_sq_normalMeansLaw_zero]
  ring

private lemma integral_id_nm_zero (n : ℕ) : ∫ z : Euc n, z ∂normalMeansLaw 0 1 = 0 := by
  rw [normalMeansLaw_def, integral_id_multivariateGaussian]

private lemma integral_inner_nm_zero {n : ℕ} (y : Euc n) :
    ∫ z : Euc n, ⟪y, z⟫ ∂normalMeansLaw 0 1 = 0 := by
  have hz2 : MemLp (fun z : Euc n ↦ z) 2 (normalMeansLaw 0 1) := IsGaussian.memLp_two_id
  rw [show (fun z : Euc n ↦ ⟪y, z⟫) = fun z ↦ innerSL ℝ y z from funext fun _ ↦ rfl,
    (innerSL ℝ y).integral_comp_comm (hz2.integrable one_le_two), integral_id_nm_zero, map_zero]

private lemma integral_norm_sq_nm_zero (n : ℕ) :
    ∫ z : Euc n, ‖z‖ ^ 2 ∂normalMeansLaw 0 1 = n := by
  have hz2 : MemLp (fun z : Euc n ↦ z) 2 (normalMeansLaw 0 1) := IsGaussian.memLp_two_id
  have hvar := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
    (normalMeansLaw 0 1) hz2 0
  simp only [sub_zero, integral_id_nm_zero, norm_zero, sq (0 : ℝ), zero_mul, zero_add] at hvar
  rw [normalMeansLaw_def, TauCeti.Probability.covMatrix_multivariateGaussian 0
    (Matrix.PosSemidef.one.smul (sq_nonneg (1 : ℝ)))] at hvar
  simp only [one_pow, one_smul, Matrix.trace_one, Fintype.card_fin] at hvar
  rw [normalMeansLaw_def]; simp only [one_pow, one_smul]; exact hvar

/-- Joint non-vacuity witness on `n = 2`, `θ = ![1, -2]`, `σ = 1`, `β = 1`, `B = 2`,
`g(y) = (1/2) y`: simultaneously satisfies all hypotheses of
`tendsto_irreducibleVariance_cbEstimator`, `tendsto_irreducibleVariance_byEstimator`, and
`tendsto_irreducibleVariance_cbEstimator_trace_of_weak`, with strictly positive `cbIVar₁` and
strictly positive limiting variance `Var[(1/4)‖Y‖^2] > 0`. -/
theorem joint_irreducibleVariance_nonvacuous_witness :
    let θ : Euc 2 := WithLp.toLp 2 ![1, -2]
    let P := canonicalMeasure θ 1 2
    let Y : CanonicalSpace 2 2 → Euc 2 := canonicalY
    let ω : Fin 2 → CanonicalSpace 2 2 → Euc 2 := canonicalNoise
    let g : Euc 2 → Euc 2 := fun y ↦ ((1 : ℝ) / 2) • y
    let Dg : Euc 2 → Euc 2 →L[ℝ] Euc 2 := fun _ ↦ ((1 : ℝ) / 2) • ContinuousLinearMap.id ℝ (Euc 2)
    let h : Euc 2 → ℝ := fun _ ↦ 2
    let H : Euc 2 → ℝ := fun _ ↦ 4
    TauCeti.HasWeakFDerivOn (volume : Measure (Euc 2)) ⊤ g Dg ∧
      MemLp g 4 (elevatedNormalLaw θ 1 1) ∧
      (∀ i : Fin 2, Integrable (fun y ↦ Dg y (EuclideanSpace.single i 1) i)
        (elevatedNormalLaw θ 1 1)) ∧
      MemLp (fun y ↦ LinearMap.trace ℝ (Euc 2) (Dg y).toLinearMap) 2
        (elevatedNormalLaw θ 1 1) ∧
      (∀ᵐ y : Euc 2 ∂normalMeansLaw θ 1,
        Tendsto (fun α : ℝ ↦ cbSteinTerm 1 α g y) (𝓝[>] 0) (𝓝 (h y))) ∧
      Integrable H (normalMeansLaw θ 1) ∧
      (∀ α ∈ Set.Ioc 0 1, ∀ᵐ y : Euc 2 ∂normalMeansLaw θ 1, (cbSteinTerm 1 α g y) ^ 2 ≤ H y) ∧
      0 < cbIVar₁ θ 1 1 g ∧
      0 < Var[fun y : Euc 2 ↦ (1 / 4 : ℝ) * ‖y‖ ^ 2; normalMeansLaw θ 1] ∧
      Var[fun y : Euc 2 ↦ ‖y - g y‖ ^ 2 + h y; normalMeansLaw θ 1] =
        Var[fun y : Euc 2 ↦ (1 / 4 : ℝ) * ‖y‖ ^ 2; normalMeansLaw θ 1] ∧
      Var[sureEstimator 1 g (fun u ↦ LinearMap.trace ℝ (Euc 2) (Dg u).toLinearMap);
          normalMeansLaw θ 1] =
        Var[fun y : Euc 2 ↦ (1 / 4 : ℝ) * ‖y‖ ^ 2; normalMeansLaw θ 1] ∧
      Tendsto (fun α ↦ irreducibleVariance P Y (cbEstimator 1 α Y ω g)) (𝓝[>] 0)
        (𝓝 Var[fun y : Euc 2 ↦ (1 / 4 : ℝ) * ‖y‖ ^ 2; normalMeansLaw θ 1]) ∧
      Tendsto (fun α ↦ irreducibleVariance P Y (byEstimator 1 α Y ω g)) (𝓝[>] 0)
        (𝓝 Var[fun y : Euc 2 ↦ (1 / 4 : ℝ) * ‖y‖ ^ 2; normalMeansLaw θ 1]) := by
  intro θ P Y ω g Dg h H
  have hY_meas : Measurable Y := measurable_fst
  have hω_meas : ∀ b : Fin 2, Measurable (ω b) := fun b ↦
    (measurable_pi_apply b).comp measurable_snd
  have hg_meas : Measurable g := (continuous_const_smul ((1 : ℝ) / 2)).measurable
  have hg_weak : TauCeti.HasWeakFDerivOn (volume : Measure (Euc 2)) ⊤ g Dg := by
    have hfderiv : fderiv ℝ g = Dg :=
      funext fun x ↦ ((hasFDerivAt_id x).const_smul ((1 : ℝ) / 2)).fderiv
    have hg_weak0 : TauCeti.HasWeakFDerivOn (volume : Measure (Euc 2)) ⊤ g (fderiv ℝ g) :=
      TauCeti.hasWeakFDerivOn_of_differentiableOn
        (hfderiv ▸ continuous_const.locallyIntegrable.locallyIntegrableOn _)
        fun x _ ↦ ((hasFDerivAt_id x).const_smul ((1 : ℝ) / 2)).differentiableAt
    rwa [hfderiv] at hg_weak0
  have hg4 : MemLp g 4 (elevatedNormalLaw θ 1 1) :=
    (((1 : ℝ) / 2) • ContinuousLinearMap.id ℝ (Euc 2)).comp_memLp'
      (IsGaussian.memLp_id _ (4 : ℕ) (by simp))
  have hDg1 : ∀ i : Fin 2, Integrable (fun y ↦ Dg y (EuclideanSpace.single i 1) i)
      (elevatedNormalLaw θ 1 1) := fun _ ↦ integrable_const _
  have hdiv2 : MemLp (fun y ↦ LinearMap.trace ℝ (Euc 2) (Dg y).toLinearMap) 2
      (elevatedNormalLaw θ 1 1) := by dsimp only [Dg]; exact memLp_const _
  let μ0 := normalMeansLaw (n := 2) 0 1
  have hz2 : MemLp (fun z : Euc 2 ↦ z) 2 μ0 := IsGaussian.memLp_two_id
  have hint_in (y : Euc 2) : Integrable (fun z : Euc 2 ↦ ⟪y, z⟫) μ0 :=
    ((innerSL ℝ y).integrable_comp (hz2.integrable one_le_two)).congr (.of_forall fun _ ↦ rfl)
  have hstein_eq {α : ℝ} (hα : 0 < α) (y : Euc 2) : cbSteinTerm 1 α g y = 2 := by
    have hpt (z : Euc 2) : ⟪z, g (y + Real.sqrt α • z)⟫ =
        (1 / 2 : ℝ) * ⟪y, z⟫ + ((1 / 2 : ℝ) * Real.sqrt α) * ‖z‖ ^ 2 := by
      dsimp only [g]; rw [inner_smul_right, inner_add_right, inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_comm z y]; ring
    rw [cbSteinTerm_apply, integral_congr_ae (.of_forall hpt),
      integral_add ((hint_in y).const_mul _) (hz2.norm.integrable_sq.const_mul _),
      integral_const_mul, integral_const_mul]
    dsimp only [μ0]; rw [integral_inner_nm_zero y, integral_norm_sq_nm_zero 2]
    have hsq : Real.sqrt α ≠ 0 := Real.sqrt_ne_zero'.mpr hα
    push_cast; field_simp [hsq]; ring
  have hlim : ∀ᵐ y : Euc 2 ∂normalMeansLaw θ 1,
      Tendsto (fun α : ℝ ↦ cbSteinTerm 1 α g y) (𝓝[>] 0) (𝓝 (h y)) :=
    .of_forall fun y ↦ tendsto_const_nhds.congr'
      (eventually_nhdsWithin_of_forall fun α hα ↦ (hstein_eq hα y).symm)
  have hH_int : Integrable H (normalMeansLaw θ 1) := integrable_const 4
  have hdom : ∀ α ∈ Set.Ioc 0 1, ∀ᵐ y : Euc 2 ∂normalMeansLaw θ 1,
      (cbSteinTerm 1 α g y) ^ 2 ≤ H y := fun α hα ↦ .of_forall fun y ↦ by
    rw [hstein_eq hα.1 y]; dsimp only [H]; norm_num
  have htrain_eq (y : Euc 2) : ‖y - g y‖ ^ 2 = (1 / 4 : ℝ) * ‖y‖ ^ 2 := by
    have hy : y - g y = ((1 / 2 : ℝ) • y) := by dsimp [g]; module
    rw [hy, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]; norm_num
  have hcbTrain1 (y : Euc 2) : cbTrainTerm 1 1 g y = (1 / 4 : ℝ) * ‖y‖ ^ 2 + 1 / 2 := by
    have hpt (z : Euc 2) : ‖y - g (y + Real.sqrt 1 • z)‖ ^ 2 =
        ((1 / 4 : ℝ) * ‖y‖ ^ 2 - (1 / 2 : ℝ) * ⟪y, z⟫) + (1 / 4 : ℝ) * ‖z‖ ^ 2 := by
      have hs : y - g (y + Real.sqrt 1 • z) = (1 / 2 : ℝ) • y - (1 / 2 : ℝ) • z := by
        dsimp [g]; simp only [Real.sqrt_one, one_smul]; module
      rw [hs, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num),
        inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial, mul_pow, mul_pow]
      norm_num; ring
    have hc : Integrable (fun _ : Euc 2 ↦ (1 / 4 : ℝ) * ‖y‖ ^ 2) μ0 := integrable_const _
    have hint1 : Integrable (fun z : Euc 2 ↦ (1 / 2 : ℝ) * ⟪y, z⟫) μ0 := (hint_in y).const_mul _
    have h12 : Integrable (fun z : Euc 2 ↦ (1 / 4 : ℝ) * ‖y‖ ^ 2 - (1 / 2 : ℝ) * ⟪y, z⟫) μ0 :=
      hc.sub hint1
    have hint2 : Integrable (fun z : Euc 2 ↦ (1 / 4 : ℝ) * ‖z‖ ^ 2) μ0 :=
      hz2.norm.integrable_sq.const_mul _
    rw [cbTrainTerm_apply, integral_congr_ae (.of_forall hpt), integral_add h12 hint2,
      integral_sub hc hint1, integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_const_mul]
    dsimp only [μ0]; rw [integral_inner_nm_zero y, integral_norm_sq_nm_zero 2]; norm_num
  have hvar_pos : 0 < Var[fun y : Euc 2 ↦ (1 / 4 : ℝ) * ‖y‖ ^ 2; normalMeansLaw θ 1] := by
    rw [variance_const_mul, variance_norm_sq_normalMeansLaw_eq θ]; positivity
  have hsm_q : AEStronglyMeasurable (fun y : Euc 2 ↦ (1 / 4 : ℝ) * ‖y‖ ^ 2)
      (normalMeansLaw θ 1) :=
    (continuous_const.mul (continuous_norm.pow 2)).measurable.aestronglyMeasurable
  have hcb1_pos : 0 < cbIVar₁ θ 1 1 g := by
    rw [cbIVar₁_apply, show cbTrainTerm 1 1 g = fun y ↦ (1 / 4 : ℝ) * ‖y‖ ^ 2 + 1 / 2 from
      funext hcbTrain1, variance_add_const hsm_q (1 / 2 : ℝ)]
    exact hvar_pos
  have hlim_var1 : Var[fun y : Euc 2 ↦ ‖y - g y‖ ^ 2 + h y; normalMeansLaw θ 1] =
      Var[fun y : Euc 2 ↦ (1 / 4 : ℝ) * ‖y‖ ^ 2; normalMeansLaw θ 1] := by
    simp_rw [htrain_eq]; exact variance_add_const hsm_q 2
  have hsure_eq : sureEstimator 1 g (fun v ↦ LinearMap.trace ℝ (Euc 2) (Dg v).toLinearMap) =
      fun y ↦ (1 / 4 : ℝ) * ‖y‖ ^ 2 := by
    ext u; rw [sureEstimator_apply, htrain_eq u,
      show LinearMap.trace ℝ (Euc 2) (Dg u).toLinearMap = 1 by
        rw [← sum_apply_single_eq_trace (Dg u)]; simp [Dg]]
    ring
  have hlim_var2 :
      Var[sureEstimator 1 g (fun u ↦ LinearMap.trace ℝ (Euc 2) (Dg u).toLinearMap);
          normalMeansLaw θ 1] =
        Var[fun y : Euc 2 ↦ (1 / 4 : ℝ) * ‖y‖ ^ 2; normalMeansLaw θ 1] := by rw [hsure_eq]
  have htend_cb := hlim_var2 ▸ tendsto_irreducibleVariance_cbEstimator_trace_of_weak
    (n := 2) (B := 2) (θ := θ) (σ := 1) (β := 1) (by norm_num) one_pos hY_meas hω_meas
    (hasLaw_canonicalY θ 1 2) (hasLaw_canonicalNoise θ 1)
    (indepFun_canonicalY_canonicalNoise_pi θ 1 2) (iIndepFun_canonicalNoise θ 1 2)
    hg_meas hg_weak hg4 hDg1 hdiv2
  have htend_by := hlim_var1 ▸ tendsto_irreducibleVariance_byEstimator
    (n := 2) (B := 2) (θ := θ) (σ := 1) (β := 1) le_rfl one_pos hY_meas hω_meas
    (hasLaw_canonicalY θ 1 2) (hasLaw_canonicalNoise θ 1)
    (indepFun_canonicalY_canonicalNoise_pi θ 1 2) (iIndepFun_canonicalNoise θ 1 2)
    hg_meas hlim hH_int hdom hg4
  exact ⟨hg_weak, hg4, hDg1, hdiv2, hlim, hH_int, hdom, hcb1_pos, hvar_pos, hlim_var1, hlim_var2,
    htend_cb, htend_by⟩

end NonVacuity

end Papers.arxiv_2111_09447
