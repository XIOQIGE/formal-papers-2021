module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashok Kumar Pathak, Mohd. Arshad, Qazi J.
   Azhad, Mukti Khetan, Arvind Pandey, "A Novel Bivariate Generalized Weibull Distribution with
   Properties and Applications", arXiv:2107.11998 (v1), https://arxiv.org/abs/2107.11998, DOI:
   https://doi.org/10.1080/01966324.2023.2239963. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Statistics.Dependence.Concordance.CaperaaGenest
public import PaperLib.Statistics.Dependence.CopulaFunctionals
public import Papers.arxiv_2107_11998.TailRegression

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.ZetaValues
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Bivariate Generalized Weibull Distribution: PQD Ordering and Independence Limits

Formalizes the positive dependence and $\theta \to 1^-$ independence limit properties illustrated
in Figure 2 (`\label{copulameasure1}`, `GBWDist.tex:593–598`) of Pathak, Arshad, Azhad, Khetan,
and Pandey, *"A Novel Bivariate Generalized Weibull Distribution with Properties and Applications"*
(`arXiv:2107.11998v1`) under standard Lean axioms:

* **Copula PQD ordering, nonnegativity, and $\theta = 1$ vanishing**:
  `indep_le_bgwCopula` proves $C_\perp \le C_\theta$ for all $0 < \theta \le 1$, yielding
  nonnegativity (`0 \le \phi`, `0 \le B`), strict interior positivity (`0 < \phi`, `0 < B` on
  $(0, 1)$), and $\theta = 1$ vanishing (`= 0`) for Spearman's footrule and Blest's measure.
* **Independence limits as $\theta \to 1^-$**:
  pointwise convergence `tendsto_bgwCopula_one` to `Copula.indep` and convergence to $0$ as
  $\theta \to 1$ within $(0, 1]$ for all five concordance and dependence functionals in Section 5:
  Spearman's $\rho$ (`tendsto_spearmanRho_bgwCopula_one`), Spearman's footrule $\phi$
  (`tendsto_spearmanFootrule_bgwCopula_one`), Blest's measure $B$
  (`tendsto_blestMeasure_bgwCopula_one`), Kendall's $\tau$ (`tendsto_kendallTau_bgwMeasure_one`),
  and Dette--Siburg--Stoimenov regression dependence $r$ (`tendsto_detteRegDep_bgwCopula_one`).
-/

public section

noncomputable section

namespace Papers.arxiv_2107_11998

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Topology

/-! ### 1. Copula PQD Ordering and Nonnegativity of Footrule and Blest's Measure -/

private lemma unitInterval_measure_pos_of_open {S : Set unitInterval} (hS : IsOpen S)
    {u : unitInterval} (hu : u ∈ S) (huIoo : (u : ℝ) ∈ Set.Ioo 0 1) :
    0 < (volume : Measure unitInterval) S := by
  rw [isOpen_induced_iff] at hS
  rcases hS with ⟨U, hU, rfl⟩
  have hU_open : IsOpen (U ∩ Set.Ioo (0 : ℝ) 1) := hU.inter isOpen_Ioo
  have hU_pos : 0 < (volume : Measure ℝ) (U ∩ Set.Ioo (0 : ℝ) 1) :=
    hU_open.measure_pos volume ⟨(u : ℝ), hu, huIoo⟩
  rw [unitInterval.measurePreserving_coe.measure_preimage hU.measurableSet.nullMeasurableSet,
    Measure.restrict_apply hU.measurableSet]
  refine hU_pos.trans_le (measure_mono ?_)
  exact fun x ⟨hxU, hxIoo⟩ ↦ ⟨hxU, Set.Ioo_subset_Icc_self hxIoo⟩

private lemma unitInterval_prod_measure_pos_of_open {S : Set (unitInterval × unitInterval)}
    (hS : IsOpen S) {u v : unitInterval} (huv : (u, v) ∈ S)
    (hu : (u : ℝ) ∈ Set.Ioo 0 1) (hv : (v : ℝ) ∈ Set.Ioo 0 1) :
    0 < (volume : Measure (unitInterval × unitInterval)) S := by
  rcases isOpen_prod_iff.mp hS u v huv with ⟨U, V, hUo, hVo, huU, hvV, hsub⟩
  have hU_pos : 0 < (volume : Measure unitInterval) U :=
    unitInterval_measure_pos_of_open hUo huU hu
  have hV_pos : 0 < (volume : Measure unitInterval) V :=
    unitInterval_measure_pos_of_open hVo hvV hv
  refine (ENNReal.mul_pos hU_pos.ne' hV_pos.ne').trans_le ?_
  rw [← Measure.prod_prod, ← Measure.volume_eq_prod unitInterval unitInterval]
  exact measure_mono hsub

private lemma integral_unitInterval_sq_eq :
    (∫ u : unitInterval, (u : ℝ) ^ 2) = 1 / 3 := by
  rw [unitInterval.measurePreserving_coe.integral_comp unitInterval.measurableEmbedding_coe
      (fun x : ℝ ↦ x ^ 2),
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3) (x ^ 2) x :=
    fun x _ ↦ (((hasDerivAt_id' x).pow 3).div_const 3).congr_deriv (by simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_id.pow 2).intervalIntegrable 0 1)]
  norm_num

private lemma half_rpow_diag_pos {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    let u₀ : unitInterval := ⟨(1 / 2 : ℝ) ^ θ,
      Real.rpow_nonneg (by norm_num) θ,
      (Real.rpow_lt_one (by norm_num) (by norm_num) hθ0).le⟩
    (u₀ : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      0 < (bgwCopula θ hθ0 hθ1.le u₀ u₀ : ℝ) - (u₀ : ℝ) * u₀ := by
  intro u₀
  have hu_mem : (u₀ : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos (by norm_num) _, Real.rpow_lt_one (by norm_num) (by norm_num) hθ0⟩
  refine ⟨hu_mem, ?_⟩
  have hconc := (Real.strictConcaveOn_rpow hθ0 hθ1).2
    (by norm_num : (1 / 4 : ℝ) ∈ Set.Ici 0) (by norm_num : (3 / 4 : ℝ) ∈ Set.Ici 0)
    (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconc
  have hmid : (1 / 2 : ℝ) * (1 / 4) + 1 / 2 * (3 / 4) = 1 / 2 := by norm_num
  rw [hmid] at hconc
  have hu_inv : (u₀ : ℝ) ^ (1 / θ) = 1 / 2 := by
    change ((1 / 2 : ℝ) ^ θ) ^ (1 / θ) = 1 / 2
    rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel hθ0.ne', Real.rpow_one]
  have hsq : (u₀ : ℝ) * u₀ = (1 / 4 : ℝ) ^ θ := by
    change (1 / 2 : ℝ) ^ θ * (1 / 2 : ℝ) ^ θ = (1 / 4 : ℝ) ^ θ
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  have hCval : (bgwCopula θ hθ0 hθ1.le u₀ u₀ : ℝ) = 2 * (1 / 2 : ℝ) ^ θ - (3 / 4 : ℝ) ^ θ := by
    have hu_val : (u₀ : ℝ) = (1 / 2 : ℝ) ^ θ := rfl
    rw [bgwCopula_apply, hu_inv, hu_val]
    have hnum : (1 - (1 - (1 / 2 : ℝ)) * (1 - 1 / 2)) = 3 / 4 := by norm_num
    rw [hnum]
    ring
  rw [hCval, hsq]
  linarith

/-- Copula-level positive quadrant dominance `Copula.indep ≤ bgwCopula θ hθ0 hθ1` for all
$0 < \theta \le 1$. -/
theorem indep_le_bgwCopula {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    Copula.indep ≤ bgwCopula θ hθ0 hθ1 := by
  let _ : IsProbabilityMeasure (bgwMeasure 1 1 1 θ) :=
    isProbabilityMeasure_bgwMeasure one_pos one_pos one_pos hθ0 hθ1
  rw [← sklarCopula_bgwMeasure one_pos one_pos one_pos hθ0 hθ1]
  exact Copula.indep_le_of_isLeftTailDecreasing
    (isLeftTailDecreasing_sklarCopula
      (isLeftTailDecreasing_bgwMeasure one_pos one_pos one_pos hθ0 hθ1))

/-- Nonnegativity of Spearman's footrule for `bgwCopula` on $0 < \theta \le 1$. -/
theorem spearmanFootrule_bgwCopula_nonneg {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    0 ≤ (bgwCopula θ hθ0 hθ1).spearmanFootrule := by
  rw [← Copula.spearmanFootrule_indep]
  exact Copula.spearmanFootrule_mono (indep_le_bgwCopula hθ0 hθ1)

/-- Vanishing of Spearman's footrule of `bgwCopula` at $\theta = 1$. -/
theorem spearmanFootrule_bgwCopula_one :
    (bgwCopula 1 one_pos le_rfl).spearmanFootrule = 0 := by
  rw [bgwCopula_one, Copula.spearmanFootrule_indep]

/-- Strict positivity $0 < \phi(C_\theta)$ of Spearman's footrule for $0 < \theta < 1$. -/
theorem spearmanFootrule_bgwCopula_pos {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    0 < (bgwCopula θ hθ0 hθ1.le).spearmanFootrule := by
  let C : Copula := bgwCopula θ hθ0 hθ1.le
  let f : unitInterval → ℝ := fun u ↦ C u u - (u : ℝ) ^ 2
  have hf_nn : ∀ u : unitInterval, 0 ≤ f u := fun u ↦ by
    dsimp only [f]
    simpa only [sq, Copula.indep_apply] using
      sub_nonneg.mpr (indep_le_bgwCopula hθ0 hθ1.le u u)
  have hf_cont : Continuous f :=
    (C.continuous_uncurry.comp (continuous_id.prodMk continuous_id)).sub
      (continuous_subtype_val.pow 2)
  have hf_int : Integrable f volume :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  let u₀ : unitInterval := ⟨(1 / 2 : ℝ) ^ θ,
    Real.rpow_nonneg (by norm_num) θ,
    (Real.rpow_lt_one (by norm_num) (by norm_num) hθ0).le⟩
  obtain ⟨hu₀_mem, hu₀_diff⟩ := half_rpow_diag_pos hθ0 hθ1
  have hu₀_pos : 0 < f u₀ := by
    dsimp only [f]
    rwa [sq]
  have hsup : 0 < (volume : Measure unitInterval) (Function.support f) :=
    unitInterval_measure_pos_of_open hf_cont.isOpen_support hu₀_pos.ne' hu₀_mem
  have hint_pos : 0 < ∫ u : unitInterval, f u :=
    (MeasureTheory.integral_pos_iff_support_of_nonneg hf_nn hf_int).mpr hsup
  have hint_sq : Integrable (fun u : unitInterval ↦ (u : ℝ) ^ 2) volume :=
    (continuous_subtype_val.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_C : Integrable (fun u : unitInterval ↦ C u u) volume :=
    (C.continuous_uncurry.comp (continuous_id.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [show f = fun u : unitInterval ↦ C u u - (u : ℝ) ^ 2 from rfl,
    integral_sub hint_C hint_sq, integral_unitInterval_sq_eq] at hint_pos
  rw [Copula.spearmanFootrule_def]
  change 0 < 6 * (∫ u : unitInterval, C u u) - 2
  linarith

/-- Nonnegativity of Blest's measure for `bgwCopula` on $0 < \theta \le 1$. -/
theorem blestMeasure_bgwCopula_nonneg {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    0 ≤ (bgwCopula θ hθ0 hθ1).blestMeasure := by
  rw [← Copula.blestMeasure_indep]
  exact Copula.blestMeasure_mono (indep_le_bgwCopula hθ0 hθ1)

/-- Vanishing of Blest's measure of `bgwCopula` at $\theta = 1$. -/
theorem blestMeasure_bgwCopula_one :
    (bgwCopula 1 one_pos le_rfl).blestMeasure = 0 := by
  rw [bgwCopula_one, Copula.blestMeasure_indep]

/-- Strict positivity $0 < B(C_\theta)$ of Blest's measure for $0 < \theta < 1$. -/
theorem blestMeasure_bgwCopula_pos {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    0 < (bgwCopula θ hθ0 hθ1.le).blestMeasure := by
  let C : Copula := bgwCopula θ hθ0 hθ1.le
  let g : unitInterval × unitInterval → ℝ := fun p ↦
    (1 - (p.1 : ℝ)) * (C p.1 p.2 - (p.1 : ℝ) * p.2)
  have hg_nn : ∀ p : unitInterval × unitInterval, 0 ≤ g p := fun p ↦
    mul_nonneg (unitInterval.one_sub_nonneg p.1)
      (sub_nonneg.mpr (by simpa only [Copula.indep_apply] using
        indep_le_bgwCopula hθ0 hθ1.le p.1 p.2))
  have hg_cont : Continuous g :=
    (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (C.continuous_uncurry.sub
        ((continuous_subtype_val.comp continuous_fst).mul
          (continuous_subtype_val.comp continuous_snd)))
  have hg_int : Integrable g volume :=
    hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  let u₀ : unitInterval := ⟨(1 / 2 : ℝ) ^ θ,
    Real.rpow_nonneg (by norm_num) θ,
    (Real.rpow_lt_one (by norm_num) (by norm_num) hθ0).le⟩
  obtain ⟨hu₀_mem, hu₀_diff⟩ := half_rpow_diag_pos hθ0 hθ1
  have hg_pos : 0 < g (u₀, u₀) := mul_pos (sub_pos.mpr hu₀_mem.2) hu₀_diff
  have hsup : 0 < (volume : Measure (unitInterval × unitInterval)) (Function.support g) :=
    unitInterval_prod_measure_pos_of_open hg_cont.isOpen_support hg_pos.ne' hu₀_mem hu₀_mem
  have hint_pos : 0 < ∫ p : unitInterval × unitInterval, g p :=
    (MeasureTheory.integral_pos_iff_support_of_nonneg hg_nn hg_int).mpr hsup
  rw [Copula.blestMeasure_def]
  exact mul_pos (by norm_num) hint_pos

/-! ### 2. Independence Limits as $\theta \to 1^-$ -/

/-- Pointwise convergence of `bgwCopula` to the independence copula `Copula.indep` as
$\theta \to 1$ within $(0, 1]$. -/
theorem tendsto_bgwCopula_one (s t : unitInterval) :
    Tendsto (fun θ : Set.Ioc (0 : ℝ) 1 ↦ (bgwCopula θ.1 θ.2.1 θ.2.2 s t : ℝ))
      (𝓝 ⟨1, zero_lt_one, le_rfl⟩) (𝓝 (Copula.indep s t : ℝ)) := by
  rw [Copula.indep_apply]
  rcases (unitInterval.nonneg s).eq_or_lt with hs0 | hs_pos
  · have hconst : (fun θ : Set.Ioc (0 : ℝ) 1 ↦ (bgwCopula θ.1 θ.2.1 θ.2.2 s t : ℝ)) =
        fun _ ↦ (s : ℝ) * t := by
      ext θ
      have hs_eq : s = 0 := Subtype.ext hs0.symm
      rw [hs_eq, Copula.zero_left, Icc.coe_zero, zero_mul]
    rw [hconst]
    exact tendsto_const_nhds
  rcases (unitInterval.nonneg t).eq_or_lt with ht0 | ht_pos
  · have hconst : (fun θ : Set.Ioc (0 : ℝ) 1 ↦ (bgwCopula θ.1 θ.2.1 θ.2.2 s t : ℝ)) =
        fun _ ↦ (s : ℝ) * t := by
      ext θ
      have ht_eq : t = 0 := Subtype.ext ht0.symm
      rw [ht_eq, Copula.zero_right, Icc.coe_zero, mul_zero]
    rw [hconst]
    exact tendsto_const_nhds
  let F : ℝ → ℝ := fun θ ↦
    (s : ℝ) + (t : ℝ) - (1 - (1 - (s : ℝ) ^ (1 / θ)) * (1 - (t : ℝ) ^ (1 / θ))) ^ θ
  have hs_pow : ContinuousAt (fun θ : ℝ ↦ (s : ℝ) ^ (1 / θ)) 1 :=
    continuousAt_const.rpow (continuousAt_const.div continuousAt_id one_ne_zero)
      (Or.inl hs_pos.ne')
  have ht_pow : ContinuousAt (fun θ : ℝ ↦ (t : ℝ) ^ (1 / θ)) 1 :=
    continuousAt_const.rpow (continuousAt_const.div continuousAt_id one_ne_zero)
      (Or.inl ht_pos.ne')
  have hbase_cont : ContinuousAt
      (fun θ : ℝ ↦ 1 - (1 - (s : ℝ) ^ (1 / θ)) * (1 - (t : ℝ) ^ (1 / θ))) 1 :=
    continuousAt_const.sub ((continuousAt_const.sub hs_pow).mul (continuousAt_const.sub ht_pow))
  have hbase_pos : 0 < 1 - (1 - (s : ℝ) ^ (1 / (1 : ℝ))) * (1 - (t : ℝ) ^ (1 / (1 : ℝ))) := by
    rw [div_one, Real.rpow_one, Real.rpow_one]
    have hprod_lt : (1 - (s : ℝ)) * (1 - (t : ℝ)) < 1 := by
      nlinarith [unitInterval.le_one s, unitInterval.le_one t]
    linarith
  have hF_cont : ContinuousAt F 1 :=
    continuousAt_const.sub (hbase_cont.rpow continuousAt_id (Or.inl hbase_pos.ne'))
  have hF_val : F 1 = (s : ℝ) * t := by
    dsimp only [F]
    rw [div_one, Real.rpow_one, Real.rpow_one, Real.rpow_one]
    ring
  have hsub : (fun θ : Set.Ioc (0 : ℝ) 1 ↦ (bgwCopula θ.1 θ.2.1 θ.2.2 s t : ℝ)) =
      fun θ : Set.Ioc (0 : ℝ) 1 ↦ F θ.1 := by
    ext θ; exact bgwCopula_apply θ.1 θ.2.1 θ.2.2 s t
  rw [hsub, ← hF_val]
  exact hF_cont.tendsto.comp continuous_subtype_val.continuousAt

/-- As $\theta \to 1$ within $(0, 1]$, Spearman's $\rho$ of `bgwCopula` converges to $0$. -/
theorem tendsto_spearmanRho_bgwCopula_one :
    Tendsto (fun θ : Set.Ioc (0 : ℝ) 1 ↦ (bgwCopula θ.1 θ.2.1 θ.2.2).spearmanRho)
      (𝓝 ⟨1, zero_lt_one, le_rfl⟩) (𝓝 0) := by
  let F : Set.Ioc (0 : ℝ) 1 → unitInterval × unitInterval → ℝ := fun θ p ↦
    (bgwCopula θ.1 θ.2.1 θ.2.2 p.1 p.2 : ℝ) - (p.1 : ℝ) * p.2
  have hlim : Tendsto (fun θ : Set.Ioc (0 : ℝ) 1 ↦ ∫ p : unitInterval × unitInterval, F θ p)
      (𝓝 ⟨1, zero_lt_one, le_rfl⟩) (𝓝 (∫ _ : unitInterval × unitInterval, (0 : ℝ))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (2 : ℝ))
      (Filter.Eventually.of_forall fun θ ↦
        (bgwCopula θ.1 θ.2.1 θ.2.2).continuous_uncurry.sub
          ((continuous_subtype_val.comp continuous_fst).mul
            (continuous_subtype_val.comp continuous_snd))
          |>.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun θ ↦ Filter.Eventually.of_forall fun p ↦ by
        dsimp only [F]
        rw [Real.norm_eq_abs]
        have h1_nn : 0 ≤ (bgwCopula θ.1 θ.2.1 θ.2.2 p.1 p.2 : ℝ) :=
          (bgwCopula θ.1 θ.2.1 θ.2.2).nonneg p.1 p.2
        have h1_le : (bgwCopula θ.1 θ.2.1 θ.2.2 p.1 p.2 : ℝ) ≤ 1 :=
          (bgwCopula θ.1 θ.2.1 θ.2.2).le_one p.1 p.2
        have h2_nn : 0 ≤ (p.1 : ℝ) * p.2 := mul_nonneg p.1.2.1 p.2.2.1
        have h2_le : (p.1 : ℝ) * p.2 ≤ 1 := by nlinarith [p.1.2.1, p.1.2.2, p.2.2.1, p.2.2.2]
        exact abs_le.mpr ⟨by linarith, by linarith⟩)
      (integrable_const (2 : ℝ))
      (Filter.Eventually.of_forall fun p ↦ by
        have h := (tendsto_bgwCopula_one p.1 p.2).sub_const ((p.1 : ℝ) * p.2)
        simpa [F, Copula.indep_apply] using h)
  have hscaled := hlim.const_mul 12
  simp only [integral_zero, mul_zero] at hscaled
  refine hscaled.congr fun θ ↦ ?_
  dsimp only [F]
  exact ((bgwCopula θ.1 θ.2.1 θ.2.2).spearmanRho_eq_integral_sub).symm

/-- As $\theta \to 1$ within $(0, 1]$, Spearman's footrule $\phi$ of `bgwCopula` converges to
$0$. -/
theorem tendsto_spearmanFootrule_bgwCopula_one :
    Tendsto (fun θ : Set.Ioc (0 : ℝ) 1 ↦ (bgwCopula θ.1 θ.2.1 θ.2.2).spearmanFootrule)
      (𝓝 ⟨1, zero_lt_one, le_rfl⟩) (𝓝 0) := by
  let F : Set.Ioc (0 : ℝ) 1 → unitInterval → ℝ := fun θ u ↦
    (bgwCopula θ.1 θ.2.1 θ.2.2 u u : ℝ)
  have hlim : Tendsto (fun θ : Set.Ioc (0 : ℝ) 1 ↦ ∫ u : unitInterval, F θ u)
      (𝓝 ⟨1, zero_lt_one, le_rfl⟩)
      (𝓝 (∫ u : unitInterval, (Copula.indep u u : ℝ))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (Filter.Eventually.of_forall fun θ ↦
        ((bgwCopula θ.1 θ.2.1 θ.2.2).continuous_uncurry.comp
          (continuous_id.prodMk continuous_id)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun θ ↦ Filter.Eventually.of_forall fun u ↦ by
        dsimp only [F]
        have hu_nn : 0 ≤ (bgwCopula θ.1 θ.2.1 θ.2.2 u u : ℝ) :=
          (bgwCopula θ.1 θ.2.1 θ.2.2).nonneg u u
        have hu_le : (bgwCopula θ.1 θ.2.1 θ.2.2 u u : ℝ) ≤ 1 :=
          (bgwCopula θ.1 θ.2.1 θ.2.2).le_one u u
        rw [Real.norm_of_nonneg hu_nn]
        exact hu_le)
      (integrable_const (1 : ℝ))
      (Filter.Eventually.of_forall fun u ↦ tendsto_bgwCopula_one u u)
  have hscaled := (hlim.const_mul 6).sub_const 2
  rw [← Copula.spearmanFootrule_def, Copula.spearmanFootrule_indep] at hscaled
  refine hscaled.congr fun θ ↦ ?_
  dsimp only [F]
  exact ((bgwCopula θ.1 θ.2.1 θ.2.2).spearmanFootrule_def).symm

/-- As $\theta \to 1$ within $(0, 1]$, Blest's measure $B$ of `bgwCopula` converges to $0$. -/
theorem tendsto_blestMeasure_bgwCopula_one :
    Tendsto (fun θ : Set.Ioc (0 : ℝ) 1 ↦ (bgwCopula θ.1 θ.2.1 θ.2.2).blestMeasure)
      (𝓝 ⟨1, zero_lt_one, le_rfl⟩) (𝓝 0) := by
  let F : Set.Ioc (0 : ℝ) 1 → unitInterval × unitInterval → ℝ := fun θ p ↦
    (1 - (p.1 : ℝ)) * ((bgwCopula θ.1 θ.2.1 θ.2.2 p.1 p.2 : ℝ) - (p.1 : ℝ) * p.2)
  have hlim : Tendsto (fun θ : Set.Ioc (0 : ℝ) 1 ↦ ∫ p : unitInterval × unitInterval, F θ p)
      (𝓝 ⟨1, zero_lt_one, le_rfl⟩) (𝓝 (∫ _ : unitInterval × unitInterval, (0 : ℝ))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (2 : ℝ))
      (Filter.Eventually.of_forall fun θ ↦
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          ((bgwCopula θ.1 θ.2.1 θ.2.2).continuous_uncurry.sub
            ((continuous_subtype_val.comp continuous_fst).mul
              (continuous_subtype_val.comp continuous_snd)))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun θ ↦ Filter.Eventually.of_forall fun p ↦ by
        dsimp only [F]
        rw [Real.norm_eq_abs, abs_mul]
        have h1 : |1 - (p.1 : ℝ)| ≤ 1 :=
          abs_le.mpr ⟨by linarith [p.1.2.2], by linarith [p.1.2.1]⟩
        have hC_nn : 0 ≤ (bgwCopula θ.1 θ.2.1 θ.2.2 p.1 p.2 : ℝ) :=
          (bgwCopula θ.1 θ.2.1 θ.2.2).nonneg p.1 p.2
        have hC_le : (bgwCopula θ.1 θ.2.1 θ.2.2 p.1 p.2 : ℝ) ≤ 1 :=
          (bgwCopula θ.1 θ.2.1 θ.2.2).le_one p.1 p.2
        have hP_nn : 0 ≤ (p.1 : ℝ) * p.2 := mul_nonneg p.1.2.1 p.2.2.1
        have hP_le : (p.1 : ℝ) * p.2 ≤ 1 := by nlinarith [p.1.2.1, p.1.2.2, p.2.2.1, p.2.2.2]
        have h2 : |(bgwCopula θ.1 θ.2.1 θ.2.2 p.1 p.2 : ℝ) - (p.1 : ℝ) * p.2| ≤ 2 :=
          abs_le.mpr ⟨by linarith, by linarith⟩
        calc |1 - (p.1 : ℝ)| * |(bgwCopula θ.1 θ.2.1 θ.2.2 p.1 p.2 : ℝ) - (p.1 : ℝ) * p.2|
            ≤ 1 * 2 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
          _ = 2 := one_mul 2)
      (integrable_const (2 : ℝ))
      (Filter.Eventually.of_forall fun p ↦ by
        have h := ((tendsto_bgwCopula_one p.1 p.2).sub_const ((p.1 : ℝ) * p.2)).const_mul
          (1 - (p.1 : ℝ))
        simpa [F, Copula.indep_apply] using h)
  have hscaled := hlim.const_mul 24
  simp only [integral_zero, mul_zero] at hscaled
  refine hscaled.congr fun θ ↦ ?_
  dsimp only [F]
  exact ((bgwCopula θ.1 θ.2.1 θ.2.2).blestMeasure_def).symm

private lemma ring_choose_succ_real (α : ℝ) (j : ℕ) :
    Ring.choose α (j + 1) = Ring.choose α j * (α - j) / (j + 1 : ℝ) := by
  have hfac : (Nat.factorial j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have hj1 : (j + 1 : ℝ) ≠ 0 := by positivity
  rw [Ring.choose_eq_smul, Ring.choose_eq_smul, smul_eq_mul, smul_eq_mul,
    descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
    Polynomial.smeval_X, Polynomial.smeval_natCast, npow_one, npow_zero, nsmul_one,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  field_simp [hfac, hj1]

private lemma ring_choose_abs_le_one_of_neg_one_le_nonpos {α : ℝ} (h0 : -1 ≤ α) (h1 : α ≤ 0)
    (j : ℕ) : 0 ≤ (-1 : ℝ) ^ j * Ring.choose α j ∧ (-1 : ℝ) ^ j * Ring.choose α j ≤ 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hrew : (-1 : ℝ) ^ (j + 1) * Ring.choose α (j + 1) =
        ((-1 : ℝ) ^ j * Ring.choose α j) * (((j : ℝ) - α) / ((j : ℝ) + 1)) := by
      rw [pow_succ (-1 : ℝ), ring_choose_succ_real]; ring
    have hfac_nn : 0 ≤ ((j : ℝ) - α) / ((j : ℝ) + 1) :=
      div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by positivity)
    have hfac_le : ((j : ℝ) - α) / ((j : ℝ) + 1) ≤ 1 :=
      (div_le_one (by positivity : (0 : ℝ) < (j : ℝ) + 1)).mpr (by linarith)
    rw [hrew]
    exact ⟨mul_nonneg ih.1 hfac_nn,
      (mul_le_mul ih.2 hfac_le hfac_nn zero_le_one).trans_eq (one_mul 1)⟩

private lemma continuous_ring_choose_real (j : ℕ) :
    Continuous (fun α : ℝ ↦ Ring.choose α j) := by
  induction j with
  | zero => simpa using continuous_const
  | succ j ih =>
    have heq : (fun α : ℝ ↦ Ring.choose α (j + 1)) =
        fun α : ℝ ↦ Ring.choose α j * (α - j) / (j + 1 : ℝ) :=
      funext fun α ↦ ring_choose_succ_real α j
    rw [heq]
    exact (ih.mul (continuous_id.sub continuous_const)).div_const _

/-- As $\theta \to 1$ within $(0, 1]$, Kendall's $\tau$ of `bgwMeasure a b₁ b₂ θ` converges to
$0$. -/
theorem tendsto_kendallTau_bgwMeasure_one {a b₁ b₂ : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) :
    Tendsto (fun θ : ℝ ↦ kendallTau (bgwMeasure a b₁ b₂ θ))
      (𝓝[Set.Ioc (0 : ℝ) 1] 1) (𝓝 0) := by
  let g : ℝ → ℕ → ℝ := fun θ j ↦
    (-1 : ℝ) ^ j * Ring.choose (2 * θ - 2) j / ((j + 2 : ℝ) ^ 2)
  let gLim : ℕ → ℝ := fun j ↦
    (-1 : ℝ) ^ j * Ring.choose (0 : ℝ) j / ((j + 2 : ℝ) ^ 2)
  have hbound_sum : Summable (fun j : ℕ ↦ 1 / ((j + 2 : ℝ) ^ 2)) := by
    have hs := (hasSum_nat_add_iff' 2).mpr hasSum_zeta_two
    exact hs.summable.congr fun j ↦ by push_cast; rfl
  have hev_mem : Set.Ioc (1 / 2 : ℝ) 1 ∈ 𝓝[Set.Ioc (0 : ℝ) 1] 1 :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Set.Ioi (1 / 2 : ℝ), isOpen_Ioi.mem_nhds (by norm_num),
        fun _ ⟨hx1, hx2⟩ ↦ ⟨hx1, hx2.2⟩⟩
  have htsum_lim :
      Tendsto (fun θ : ℝ ↦ ∑' j : ℕ, g θ j) (𝓝[Set.Ioc (0 : ℝ) 1] 1) (𝓝 (∑' j : ℕ, gLim j)) := by
    refine tendsto_tsum_of_dominated_convergence hbound_sum
      (fun j ↦ ?_) ?_
    · have hcont : Continuous (fun θ : ℝ ↦ g θ j) :=
        ((continuous_const.mul ((continuous_ring_choose_real j).comp
          ((continuous_const.mul continuous_id).sub continuous_const))).div_const _)
      have hval : g 1 j = gLim j := by simp only [g, gLim]; norm_num
      rw [← hval]
      exact hcont.continuousWithinAt.tendsto
    · filter_upwards [hev_mem] with θ ⟨hθ_half, hθ1⟩
      intro j
      dsimp only [g]
      have hα0 : -1 ≤ 2 * θ - 2 := by linarith
      have hα1 : 2 * θ - 2 ≤ 0 := by linarith
      obtain ⟨hc0, hc1⟩ := ring_choose_abs_le_one_of_neg_one_le_nonpos hα0 hα1 j
      rw [Real.norm_of_nonneg (div_nonneg hc0 (sq_nonneg _))]
      exact div_le_div_of_nonneg_right hc1 (sq_nonneg _)
  have hgLim_val : ∑' j : ℕ, gLim j = 1 / 4 := by
    have hzero : ∀ j : ℕ, gLim (j + 1) = 0 := fun j ↦ by
      simp [gLim, Ring.choose_zero_succ]
    rw [tsum_eq_single 0 (fun j hj ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
      exact hzero k)]
    simp [gLim]; norm_num
  have hformula :
      (fun θ : ℝ ↦ kendallTau (bgwMeasure a b₁ b₂ θ)) =ᶠ[𝓝[Set.Ioc (0 : ℝ) 1] 1]
        fun θ : ℝ ↦ 1 - 4 * θ ^ 2 * ∑' j : ℕ, g θ j := by
    filter_upwards [self_mem_nhdsWithin] with θ ⟨hθ0, hθ1⟩
    exact kendallTau_bgwMeasure_eq_tsum ha hb₁ hb₂ hθ0 hθ1
  rw [hgLim_val] at htsum_lim
  have hlim_rhs : Tendsto (fun θ : ℝ ↦ 1 - 4 * θ ^ 2 * ∑' j : ℕ, g θ j)
      (𝓝[Set.Ioc (0 : ℝ) 1] 1) (𝓝 (1 - 4 * (1 : ℝ) ^ 2 * (1 / 4))) :=
    tendsto_const_nhds.sub
      (((tendsto_nhdsWithin_of_tendsto_nhds continuousAt_id.tendsto).pow 2 |>.const_mul 4).mul
        htsum_lim)
  rw [show 1 - 4 * (1 : ℝ) ^ 2 * (1 / 4) = 0 by norm_num] at hlim_rhs
  exact hlim_rhs.congr' hformula.symm

/-- Subtype form of `tendsto_kendallTau_bgwMeasure_one` over `Set.Ioc (0 : ℝ) 1`. -/
theorem tendsto_kendallTau_bgwMeasure_one_subtype {a b₁ b₂ : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) :
    Tendsto (fun θ : Set.Ioc (0 : ℝ) 1 ↦ kendallTau (bgwMeasure a b₁ b₂ θ.1))
      (𝓝 ⟨1, zero_lt_one, le_rfl⟩) (𝓝 0) :=
  (tendsto_kendallTau_bgwMeasure_one ha hb₁ hb₂).comp
    (tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousAt,
      Filter.Eventually.of_forall fun θ ↦ θ.2⟩)

private lemma ae_mem_Ioo_unitInterval :
    ∀ᵐ u : unitInterval ∂volume, (u : ℝ) ∈ Set.Ioo 0 1 := by
  rw [ae_iff]
  refine measure_mono_null (fun u (hu : u ∈ {u : unitInterval | (u : ℝ) ∉ Set.Ioo 0 1}) ↦ by
    simp only [mem_Ioo, not_and, not_lt] at hu
    rcases eq_or_lt_of_le u.2.1 with h0 | h0
    · exact Or.inl (Subtype.ext h0.symm)
    · exact Or.inr (Subtype.ext (le_antisymm u.2.2 (hu h0))) :
    {u : unitInterval | (u : ℝ) ∉ Set.Ioo 0 1} ⊆ ({0, 1} : Set unitInterval))
    (measure_union_null (measure_singleton (0 : unitInterval))
      (measure_singleton (1 : unitInterval)))

private lemma ae_prod_mem_Ioo_unitInterval :
    ∀ᵐ p : unitInterval × unitInterval ∂volume,
      (p.1 : ℝ) ∈ Set.Ioo 0 1 ∧ (p.2 : ℝ) ∈ Set.Ioo 0 1 := by
  rw [Measure.volume_eq_prod unitInterval unitInterval]
  exact (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst ae_mem_Ioo_unitInterval).and
    (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd ae_mem_Ioo_unitInterval)

private lemma deriv_bgwCopula_cdf_left_abs_le_one (θ : Set.Ioc (0 : ℝ) 1)
    (p : unitInterval × unitInterval) :
    |deriv (fun s : ℝ ↦ (bgwCopula θ.1 θ.2.1 θ.2.2).cdf s (p.2 : ℝ)) (p.1 : ℝ)| ≤ 1 := by
  let C : Copula := bgwCopula θ.1 θ.2.1 θ.2.2
  by_cases hd : DifferentiableAt ℝ (fun s : ℝ ↦ C.cdf s (p.2 : ℝ)) (p.1 : ℝ)
  · refine abs_le.mpr ?_
    have hm : deriv (fun s : ℝ ↦ C.cdf s (p.2 : ℝ)) (p.1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by
      refine isClosed_Icc.mem_of_tendsto (hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt) ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [mem_compl_singleton_iff] at ht
      rw [slope_def_field]
      refine abs_le.mp ?_
      rw [abs_div]
      have hlip := C.abs_sub_cdf_le (p.1 : ℝ) t p.2 p.2
      simp only [sub_self, abs_zero, add_zero] at hlip
      exact (div_le_one (abs_pos.mpr (sub_ne_zero.mpr ht))).mpr hlip
    exact ⟨hm.1, hm.2⟩
  · rw [deriv_zero_of_not_differentiableAt hd, abs_zero]
    exact zero_le_one

private lemma measurable_deriv_bgwCopula_cdf_left (θ : Set.Ioc (0 : ℝ) 1) :
    Measurable (fun p : unitInterval × unitInterval ↦
      deriv (fun s : ℝ ↦ (bgwCopula θ.1 θ.2.1 θ.2.2).cdf s (p.2 : ℝ)) (p.1 : ℝ)) := by
  let C : Copula := bgwCopula θ.1 θ.2.1 θ.2.2
  have hcont : Continuous (Function.uncurry fun v s : ℝ ↦ C.cdf s v) :=
    C.continuous_uncurry_cdf.comp (continuous_snd.prodMk continuous_fst)
  simpa only [Function.comp_def] using
    (measurable_deriv_with_param (𝕜 := ℝ) hcont).comp
      ((continuous_subtype_val.comp continuous_snd).prodMk
        (continuous_subtype_val.comp continuous_fst)).measurable

/-- As $\theta \to 1$ within $(0, 1]$, Dette--Siburg--Stoimenov's regression dependence measure $r$
of `bgwCopula` converges to $0$. -/
theorem tendsto_detteRegDep_bgwCopula_one :
    Tendsto (fun θ : Set.Ioc (0 : ℝ) 1 ↦ (bgwCopula θ.1 θ.2.1 θ.2.2).detteRegDep)
      (𝓝 ⟨1, zero_lt_one, le_rfl⟩) (𝓝 0) := by
  let F : Set.Ioc (0 : ℝ) 1 → unitInterval × unitInterval → ℝ := fun θ p ↦
    (deriv (fun s : ℝ ↦ (bgwCopula θ.1 θ.2.1 θ.2.2).cdf s (p.2 : ℝ)) (p.1 : ℝ)) ^ 2
  have hlim : Tendsto (fun θ : Set.Ioc (0 : ℝ) 1 ↦ ∫ p : unitInterval × unitInterval, F θ p)
      (𝓝 ⟨1, zero_lt_one, le_rfl⟩)
      (𝓝 (∫ p : unitInterval × unitInterval, (p.2 : ℝ) ^ 2)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (Filter.Eventually.of_forall fun θ ↦
        ((measurable_deriv_bgwCopula_cdf_left θ).pow_const 2).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun θ ↦ Filter.Eventually.of_forall fun p ↦ by
        dsimp only [F]
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        have hab := deriv_bgwCopula_cdf_left_abs_le_one θ p
        nlinarith [abs_nonneg (deriv (fun s : ℝ ↦
          (bgwCopula θ.1 θ.2.1 θ.2.2).cdf s (p.2 : ℝ)) (p.1 : ℝ))])
      (integrable_const (1 : ℝ))
      ?_
    filter_upwards [ae_prod_mem_Ioo_unitInterval] with ⟨u, v⟩ ⟨hu, hv⟩
    have hpow_u : ContinuousAt (fun t : ℝ ↦ (u : ℝ) ^ (1 / t - 1)) 1 :=
      continuousAt_const.rpow
        ((continuousAt_const.div continuousAt_id one_ne_zero).sub continuousAt_const)
        (Or.inl hu.1.ne')
    have hpow_u' : ContinuousAt (fun t : ℝ ↦ (u : ℝ) ^ (1 / t)) 1 :=
      continuousAt_const.rpow (continuousAt_const.div continuousAt_id one_ne_zero)
        (Or.inl hu.1.ne')
    have hpow_v' : ContinuousAt (fun t : ℝ ↦ (v : ℝ) ^ (1 / t)) 1 :=
      continuousAt_const.rpow (continuousAt_const.div continuousAt_id one_ne_zero)
        (Or.inl hv.1.ne')
    have hbase : ContinuousAt
        (fun t : ℝ ↦ 1 - (1 - (u : ℝ) ^ (1 / t)) * (1 - (v : ℝ) ^ (1 / t))) 1 :=
      continuousAt_const.sub ((continuousAt_const.sub hpow_u').mul (continuousAt_const.sub hpow_v'))
    have hbase_pos : 0 < 1 - (1 - (u : ℝ) ^ (1 / (1 : ℝ))) * (1 - (v : ℝ) ^ (1 / (1 : ℝ))) := by
      rw [div_one, Real.rpow_one, Real.rpow_one]
      have hprod_lt : (1 - (u : ℝ)) * (1 - (v : ℝ)) < 1 := by nlinarith [hu.1, hu.2, hv.1, hv.2]
      linarith
    have hpow_base : ContinuousAt
        (fun t : ℝ ↦ (1 - (1 - (u : ℝ) ^ (1 / t)) * (1 - (v : ℝ) ^ (1 / t))) ^ (t - 1)) 1 :=
      hbase.rpow (continuousAt_id.sub continuousAt_const) (Or.inl hbase_pos.ne')
    let g : ℝ → ℝ := fun t ↦
      1 - (u : ℝ) ^ (1 / t - 1) * (1 - (v : ℝ) ^ (1 / t)) *
        (1 - (1 - (u : ℝ) ^ (1 / t)) * (1 - (v : ℝ) ^ (1 / t))) ^ (t - 1)
    have hg_cont : ContinuousAt (fun t : ℝ ↦ (g t) ^ 2) 1 :=
      (continuousAt_const.sub ((hpow_u.mul (continuousAt_const.sub hpow_v')).mul hpow_base)).pow 2
    have hg1 : (g 1) ^ 2 = (v : ℝ) ^ 2 := by
      dsimp only [g]
      rw [div_one, sub_self, Real.rpow_zero, Real.rpow_zero]
      simp [Real.rpow_one]
    have hlim_g : Tendsto (fun θ : Set.Ioc (0 : ℝ) 1 ↦ (g θ.1) ^ 2)
        (𝓝 ⟨1, zero_lt_one, le_rfl⟩) (𝓝 ((v : ℝ) ^ 2)) := by
      rw [← hg1]
      exact hg_cont.tendsto.comp continuous_subtype_val.continuousAt
    refine hlim_g.congr fun θ ↦ ?_
    dsimp only [F, g]
    rw [deriv_bgwCopula_cdf_left θ.2.1 θ.2.2 hu hv]
  have hlim_val : (∫ p : unitInterval × unitInterval, (p.2 : ℝ) ^ 2) = 1 / 3 := by
    rw [show (fun p : unitInterval × unitInterval ↦ (p.2 : ℝ) ^ 2) =
        fun p ↦ (1 : ℝ) * (p.2 : ℝ) ^ 2 from funext fun _ ↦ (one_mul _).symm,
      Measure.volume_eq_prod unitInterval unitInterval,
      integral_prod_mul (fun _ : unitInterval ↦ (1 : ℝ)) (fun v : unitInterval ↦ (v : ℝ) ^ 2),
      integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, mul_one,
      one_mul, integral_unitInterval_sq_eq]
  have hscaled := (hlim.const_mul 6).sub_const 2
  rw [hlim_val] at hscaled
  norm_num at hscaled
  refine hscaled.congr fun θ ↦ ?_
  dsimp only [F]
  exact ((bgwCopula θ.1 θ.2.1 θ.2.2).detteRegDep_def).symm

/-- Intended-domain witness consolidating nonnegativity, strict interior positivity at
$\theta = 1 / 2$, $\theta = 1$ vanishing, and $\theta \to 1^-$ independence limits across all
five Section 5 dependence functionals. -/
theorem concordanceLimits_bgw_witness :
    let h0 : (0 : ℝ) < 1 / 2 := by norm_num
    let h1 : (1 / 2 : ℝ) < 1 := by norm_num
    0 < (bgwCopula (1 / 2) h0 h1.le).spearmanFootrule ∧
      0 < (bgwCopula (1 / 2) h0 h1.le).blestMeasure ∧
      (bgwCopula 1 one_pos le_rfl).spearmanFootrule = 0 ∧
      (bgwCopula 1 one_pos le_rfl).blestMeasure = 0 ∧
      Tendsto (fun θ : Set.Ioc (0 : ℝ) 1 ↦ (bgwCopula θ.1 θ.2.1 θ.2.2).spearmanRho)
        (𝓝 ⟨1, zero_lt_one, le_rfl⟩) (𝓝 0) ∧
      Tendsto (fun θ : Set.Ioc (0 : ℝ) 1 ↦ (bgwCopula θ.1 θ.2.1 θ.2.2).spearmanFootrule)
        (𝓝 ⟨1, zero_lt_one, le_rfl⟩) (𝓝 0) ∧
      Tendsto (fun θ : Set.Ioc (0 : ℝ) 1 ↦ (bgwCopula θ.1 θ.2.1 θ.2.2).blestMeasure)
        (𝓝 ⟨1, zero_lt_one, le_rfl⟩) (𝓝 0) ∧
      Tendsto (fun θ : ℝ ↦ kendallTau (bgwMeasure 2 1 (3 / 2) θ))
        (𝓝[Set.Ioc (0 : ℝ) 1] 1) (𝓝 0) ∧
      Tendsto (fun θ : Set.Ioc (0 : ℝ) 1 ↦ (bgwCopula θ.1 θ.2.1 θ.2.2).detteRegDep)
        (𝓝 ⟨1, zero_lt_one, le_rfl⟩) (𝓝 0) :=
  ⟨spearmanFootrule_bgwCopula_pos (by norm_num) (by norm_num),
    blestMeasure_bgwCopula_pos (by norm_num) (by norm_num),
    spearmanFootrule_bgwCopula_one,
    blestMeasure_bgwCopula_one,
    tendsto_spearmanRho_bgwCopula_one,
    tendsto_spearmanFootrule_bgwCopula_one,
    tendsto_blestMeasure_bgwCopula_one,
    tendsto_kendallTau_bgwMeasure_one two_pos one_pos (by norm_num),
    tendsto_detteRegDep_bgwCopula_one⟩

end Papers.arxiv_2107_11998

end
