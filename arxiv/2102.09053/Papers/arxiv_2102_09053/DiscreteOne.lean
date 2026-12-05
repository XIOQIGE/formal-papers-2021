module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: X. Jessie Jeng, "Estimating The Proportion
   of Signal Variables Under Arbitrary Covariance Dependence", arXiv:2102.09053 (v1),
   https://arxiv.org/abs/2102.09053. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2102_09053.Defs
public import Papers.arxiv_2102_09053.GaussianVariance

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-! # Discretized Estimator Analysis in the Power-Tail Regime `θ ∈ (1 / 2, 1]`
Formalizes Theorem 3 (`thm:discrete_1`) of X. Jessie Jeng (*Estimating The Proportion of Signal
Variables Under Arbitrary Covariance Dependence*, `arXiv:2102.09053v1`), covering
`discreteOneConst`, `discreteOneBound`, `discreteOneBound_eq_O`, properties (a)–(b),
`discreteOne_lower_bound`, `discreteOne_lower_bound_jointNormal`, `discreteOne_upper_bound` (with
grid reachability deduced automatically from `θ > 1 / 2 > 2 / 5` and `1 / p ≤ π`), and
`discreteOne_upper_bound_poly`. All theorems hold under standard Lean axioms.
## Source correspondence
* `Proportion.tex` (`arXiv:2102.09053v1`, lines 220–223,
  281–290, 782–802).
## Formalization Notes
None. -/

public section
noncomputable section

open MeasureTheory Filter ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2102_09053

/-! ### 1. Bounding Sequence -/

/-- Explicit constant factor `10 / α` for `θ ∈ (1/2, 1]`. -/
def discreteOneConst (α : ℝ) : ℝ := 10 / α
/-- Defining formula for `discreteOneConst`. -/
theorem discreteOneConst_def (α : ℝ) : discreteOneConst α = 10 / α := by rfl
/-- `discreteOneConst α` is strictly positive whenever `0 < α`. -/
@[simp] theorem discreteOneConst_pos {α : ℝ} (hα : 0 < α) : 0 < discreteOneConst α := by
  rw [discreteOneConst_def]; positivity

/-- Explicit bounding sequence `c*_{p, δ} = (10 / α) √(log p)`, independent of `S`. -/
def discreteOneBound (p : ℕ) (α : ℝ) : ℝ := discreteOneConst α * Real.sqrt (Real.log p)
/-- Defining formula for `discreteOneBound`. -/
theorem discreteOneBound_def (p : ℕ) (α : ℝ) : discreteOneBound p α =
    discreteOneConst α * Real.sqrt (Real.log p) := by rfl
/-- `discreteOneBound p α` is nonnegative when `0 ≤ α`. -/
theorem discreteOneBound_nonneg (p : ℕ) {α : ℝ} (hα : 0 ≤ α) : 0 ≤ discreteOneBound p α := by
  rw [discreteOneBound_def, discreteOneConst_def]; positivity
/-- `discreteOneBound p α` is strictly positive when `2 ≤ p` and `0 < α`. -/
theorem discreteOneBound_pos {p : ℕ} (hp : 2 ≤ p) {α : ℝ} (hα : 0 < α) :
    0 < discreteOneBound p α := (discreteOneBound_def p α).symm ▸ mul_pos
  (discreteOneConst_pos hα) (Real.sqrt_pos.mpr (Real.log_pos (by exact_mod_cast hp)))
/-- Uniform `O(√(log p))` bound for `discreteOneBound`, independent of `S`. -/
theorem discreteOneBound_eq_O {α : ℝ} (hα : 0 < α) : ∃ C > 0, ∀ p : ℕ,
    discreteOneBound p α ≤ C * Real.sqrt (Real.log p) :=
  ⟨discreteOneConst α, discreteOneConst_pos hα, fun p ↦ (discreteOneBound_def p α).le⟩

/-! ### 2. Private Helpers for Expectation and Tail Estimates -/

private lemma hasLaw_eval_gaussianReal {p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : EuclideanSpace ℝ (Fin p)} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    (hdiag : ∀ i, S i i = 1) {W : Ω → EuclideanSpace ℝ (Fin p)}
    (hW : HasLaw W (multivariateGaussian μ S) P) (j : Fin p) :
    HasLaw (fun ω ↦ W ω j) (gaussianReal (μ j) 1) P := by
  simpa [hdiag j] using
    (measurePreserving_eval_multivariateGaussian (μ := μ) hS (i := j)).fun_comp_hasLaw hW

private lemma aemeasurable_finset_sup' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Finset ι} (hs : s.Nonempty) {f : ι → α → ℝ} (hf : ∀ i ∈ s, AEMeasurable (f i) μ) :
    AEMeasurable (fun x ↦ s.sup' hs (fun i ↦ f i x)) μ := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp_rw [Finset.sup'_singleton]; exact hf a (Finset.mem_singleton_self a)
  | cons a s _ hs ih => simp_rw [Finset.sup'_cons (H := hs)]; exact (hf a
      (Finset.mem_cons_self a s)).max (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma integrable_empTailProp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {m : ℕ} {Y : Ω → Fin m → ℝ}
    (hY : ∀ j, AEMeasurable (fun ω ↦ Y ω j) P) (t : ℝ) :
    Integrable (fun ω ↦ empTailProp (Y ω) t) P :=
  .of_bound (by simp_rw [empTailProp_def]; exact ((Finset.aemeasurable_fun_sum _ fun j _ ↦
    (Measurable.ite (measurableSet_lt measurable_const continuous_abs.measurable) measurable_const
      measurable_const).comp_aemeasurable (hY j)).const_mul _).aestronglyMeasurable) 1
    (ae_of_all P fun ω ↦ by
      rw [Real.norm_of_nonneg (empTailProp_nonneg _ _)]; exact empTailProp_le_one _ _)

private lemma integral_empTailProp_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} (hm : 0 < m) {Y : Ω → Fin m → ℝ} {μ : ℝ}
    (hY : ∀ j, HasLaw (fun ω ↦ Y ω j) (gaussianReal μ 1) P) (t : ℝ) :
    ∫ ω, empTailProp (Y ω) t ∂P = (gaussianReal μ 1).real {y : ℝ | t < |y|} := by
  let s : Set ℝ := {y : ℝ | t < |y|}
  have hs : MeasurableSet s := measurableSet_lt measurable_const continuous_abs.measurable
  have hint (j : Fin m) : Integrable (fun ω ↦ s.indicator (1 : ℝ → ℝ) (Y ω j)) P := .of_bound
    ((measurable_one.indicator hs).comp_aemeasurable (hY j).aemeasurable).aestronglyMeasurable 1
    (ae_of_all P fun ω ↦ by by_cases h : t < |Y ω j| <;> simp [s, h])
  have hterm (j : Fin m) : ∫ ω, s.indicator (1 : ℝ → ℝ) (Y ω j) ∂P =
      (gaussianReal μ 1).real s := ((hY j).integral_comp
    (measurable_one.indicator hs).aestronglyMeasurable).trans (integral_indicator_one hs)
  rw [show (fun ω ↦ empTailProp (Y ω) t) = fun ω ↦ (m : ℝ)⁻¹ * ∑ j : Fin m,
      s.indicator (1 : ℝ → ℝ) (Y ω j) from by ext ω; simp [empTailProp_def, s, Set.indicator],
    integral_const_mul, integral_finsetSum _ fun j _ ↦ hint j]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, s]
  field_simp [Nat.cast_ne_zero.mpr hm.ne']

private lemma gaussian_abs_gt {t : ℝ} (ht : 0 ≤ t) :
    (gaussianReal 0 1).real {y : ℝ | t < |y|} = 2 * stdGaussianSurv t := by
  let s : Set ℝ := {y : ℝ | t < |y|}
  have hs : MeasurableSet s := measurableSet_lt measurable_const continuous_abs.measurable
  have hcc : (gaussianReal 0 1).real (Set.Icc (-t) t) =
      cdf (gaussianReal 0 1) t - cdf (gaussianReal 0 1) (-t) := by
    simpa using measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero (l := -t) (r := t)
      (by linarith) Set.Ioo_subset_Icc_self Subset.rfl
  rw [show (gaussianReal 0 1).real s = 1 - (gaussianReal 0 1).real sᶜ by
      rw [measureReal_compl hs]; simp [measureReal_def],
    show sᶜ = Set.Icc (-t) t from by ext x; simp [s, not_lt, abs_le],
    hcc, ← stdGaussianSurv_eq_cdf_neg, stdGaussianSurv_def]; ring

private lemma stdGaussianSurv_le_thetaBoundingFun {θ : ℝ} (hθ : θ ≤ 1) (t : ℝ) :
    stdGaussianSurv t ≤ thetaBoundingFun θ t := by
  rw [thetaBoundingFun_def]; nth_rw 1 [← Real.rpow_one (stdGaussianSurv t)]
  exact Real.rpow_le_rpow_of_exponent_ge (stdGaussianSurv_pos t) (stdGaussianSurv_lt_one t).le hθ

private lemma discreteNullStat_grid_prob_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p m : ℕ} (hp2 : 2 ≤ p) (hm : 0 < m) {Y : Ω → Fin m → ℝ}
    (hY : ∀ j, HasLaw (fun ω ↦ Y ω j) (gaussianReal 0 1) P)
    {θ α : ℝ} (hθ : θ ∈ Set.Ioc (1 / 2) 1) (hα : 0 < α) :
    P.real {ω | discreteOneBound p α < (discreteGrid p).sup' (discreteGrid_nonempty hp2)
      (fun k ↦ |empTailProp (Y ω) k - 2 * stdGaussianSurv k| / thetaBoundingFun θ k)} < α := by
  let g : ℕ → Ω → ℝ := fun k ω ↦
    |empTailProp (Y ω) k - 2 * stdGaussianSurv k| / thetaBoundingFun θ k
  have hne := discreteGrid_nonempty hp2
  let V : Ω → ℝ := fun ω ↦ (discreteGrid p).sup' hne (fun k ↦ g k ω)
  have hint_g (k : ℕ) : Integrable (g k) P := (((integrable_empTailProp (fun j ↦
    (hY j).aemeasurable) k).sub (integrable_const _)).abs).div_const _
  have hV_le (ω : Ω) : V ω ≤ ∑ k ∈ discreteGrid p, g k ω := Finset.sup'_le hne _ fun k hk ↦
    Finset.single_le_sum (f := fun j ↦ g j ω)
      (fun j _ ↦ div_nonneg (abs_nonneg _) (thetaBoundingFun_pos θ j).le) hk
  have hV_nn (ω : Ω) : 0 ≤ V ω := (div_nonneg (abs_nonneg _) (thetaBoundingFun_pos θ
    hne.choose).le).trans (Finset.le_sup' (fun j ↦ g j ω) hne.choose_spec)
  have hint_V : Integrable V P := (integrable_finsetSum _ fun k _ ↦ hint_g k).mono'
    (aemeasurable_finset_sup' hne fun k _ ↦ (hint_g k).1.aemeasurable).aestronglyMeasurable
    (ae_of_all P fun ω ↦ by rw [Real.norm_of_nonneg (hV_nn ω)]; exact hV_le ω)
  have hEg : ∀ k ∈ discreteGrid p, ∫ ω, g k ω ∂P ≤ 4 := fun k _ ↦ by
    have hint_k := integrable_empTailProp (fun j ↦ (hY j).aemeasurable) k
    have hrhs : Integrable (fun ω ↦ empTailProp (Y ω) k + 2 * stdGaussianSurv k) P :=
      hint_k.add (integrable_const _)
    have h1 := integral_mono (hint_g k) (hrhs.div_const (thetaBoundingFun θ k)) fun ω ↦
      div_le_div_of_nonneg_right ((abs_sub _ _).trans_eq (by rw [abs_of_nonneg
        (empTailProp_nonneg _ _), abs_of_nonneg (mul_nonneg zero_le_two
          (stdGaussianSurv_nonneg _))])) (thetaBoundingFun_pos θ k).le
    simp_rw [integral_div] at h1; rw [integral_add hint_k (integrable_const _),
      integral_empTailProp_eq hm hY k, gaussian_abs_gt (Nat.cast_nonneg k), integral_const,
      smul_eq_mul, probReal_univ, one_mul] at h1
    exact h1.trans ((div_le_iff₀ (thetaBoundingFun_pos θ k)).mpr
      (by nlinarith [stdGaussianSurv_le_thetaBoundingFun hθ.2 k]))
  have hEV : ∫ ω, V ω ∂P ≤ 4 * Real.sqrt (5 * Real.log p) := ((integral_mono hint_V
    (integrable_finsetSum _ fun k _ ↦ hint_g k) hV_le).trans_eq (integral_finsetSum _ fun k _ ↦
    hint_g k)).trans ((Finset.sum_le_sum hEg).trans_eq (by simp [mul_comm]) |>.trans
    (mul_le_mul_of_nonneg_left (card_discreteGrid_le p) (by norm_num)))
  have hstrict : 4 * Real.sqrt (5 * Real.log p) < 10 * Real.sqrt (Real.log p) := by
    have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
    rw [Real.sqrt_mul (by norm_num), ← mul_assoc]
    exact mul_lt_mul_of_pos_right (by nlinarith [Real.sqrt_nonneg 5])
      (Real.sqrt_pos.mpr (Real.log_pos (by exact_mod_cast hp2)))
  have hbd := discreteOneBound_pos hp2 hα
  have hmk := (mul_le_mul_of_nonneg_left (measureReal_mono (show {ω | discreteOneBound p α <
    V ω} ⊆ {ω | discreteOneBound p α ≤ V ω} from fun _ h ↦ le_of_lt (Set.mem_ofPred_eq.mp h)))
    hbd.le).trans (mul_meas_ge_le_integral_of_nonneg (ae_of_all P hV_nn) hint_V _)
  exact lt_of_mul_lt_mul_left ((hmk.trans_lt (hEV.trans_lt hstrict)).trans_eq (by
    rw [discreteOneBound_def, discreteOneConst_def]; field_simp [hα.ne'])) hbd.le

/-! ### 3. Properties (a) and (b) and Finite-Sample Lower Bound -/

/-- Property (a) for `discreteOneBound` (`thm:discrete_1`): `p₀ c*_{p₀, δ} < p c*_{p, δ}`. -/
theorem discreteOne_property_a {p : ℕ} (hp : 0 < p) {I₁ : Finset (Fin p)} (hI1 : I₁.Nonempty)
    (hI0 : (I₁ᶜ : Finset (Fin p)).Nonempty) {α : ℝ} (hα : 0 < α) :
    ((I₁ᶜ : Finset (Fin p)).card : ℝ) * discreteOneBound (I₁ᶜ : Finset (Fin p)).card α <
      (p : ℝ) * discreteOneBound p α := by
  have hp0 := hI0.card_pos; have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hπ_pos : 0 < signalProp p I₁ := by
    rw [signalProp_def]; exact div_pos (Nat.cast_pos.mpr hI1.card_pos) hpR
  have hltR : ((I₁ᶜ : Finset (Fin p)).card : ℝ) < (p : ℝ) :=
    (div_lt_one hpR).mp (by rw [← one_sub_signalProp hp I₁]; linarith)
  have hp2 : 2 ≤ p := by have : (I₁ᶜ : Finset (Fin p)).card < p := Nat.cast_lt.mp hltR; omega
  have hbd_lt : discreteOneBound (I₁ᶜ : Finset (Fin p)).card α < discreteOneBound p α := by
    rw [discreteOneBound_def, discreteOneBound_def]; exact mul_lt_mul_of_pos_left
      (Real.sqrt_lt_sqrt (Real.log_nonneg (by exact_mod_cast hp0))
        (Real.log_lt_log (Nat.cast_pos.mpr hp0) hltR)) (discreteOneConst_pos hα)
  exact (mul_le_mul_of_nonneg_left hbd_lt.le (Nat.cast_nonneg _)).trans_lt
    (mul_lt_mul_of_pos_right hltR (discreteOneBound_pos hp2 hα))

/-- Property (b) for `discreteOneBound` (`thm:discrete_1`): `P(V*_{p, δ} > c*_{p, δ}) < α`. -/
theorem discreteOne_property_b {p : ℕ} (hp : 1 ≤ p) {θ α : ℝ} (hθ : θ ∈ Set.Ioc (1 / 2) 1)
    (hα : 0 < α) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) (hdiag : ∀ i, S i i = 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : Ω → EuclideanSpace ℝ (Fin p)}
    (hW : HasLaw W (multivariateGaussian 0 S) P) : P.real {ω | discreteOneBound p α <
      discreteNullStat (fun i ↦ W ω i) (thetaBoundingFun θ)} < α := by
  have := hW.isProbabilityMeasure; rcases eq_or_lt_of_le hp with rfl | hp2
  · simp [discreteNullStat_def, discreteGrid_one, discreteOneBound_def, hα]
  · simpa only [discreteNullStat_def, discreteGrid_nonempty hp2, ↓reduceDIte] using
      discreteNullStat_grid_prob_lt hp2 hp
        (fun j ↦ by simpa using hasLaw_eval_gaussianReal hS hdiag hW j) hθ hα

/-- Finite-sample lower-bound guarantee (`thm:discrete_1`):
`P(π̂*_δ < π) ≥ 1 - α` under arbitrary covariance dependence for `θ ∈ (1/2, 1]`. -/
theorem discreteOne_lower_bound {p : ℕ} {I₁ : Finset (Fin p)} (hI1 : I₁.Nonempty)
    (hI0 : (I₁ᶜ : Finset (Fin p)).Nonempty) {θ α : ℝ} (hθ : θ ∈ Set.Ioc (1 / 2) 1) (hα : 0 < α)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) (hdiag : ∀ i, S i i = 1) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {Z W : Ω → EuclideanSpace ℝ (Fin p)}
    (hW : HasLaw W (multivariateGaussian 0 S) P) (hmatch : P.map (fun ω (j : (I₁ᶜ : Finset
      (Fin p))) ↦ Z ω j.1) = P.map (fun ω (j : (I₁ᶜ : Finset (Fin p))) ↦ W ω j.1)) :
    1 - α ≤ P.real {ω | discretePiHat (fun i ↦ Z ω i) (thetaBoundingFun θ)
      (discreteOneBound p α) < signalProp p I₁} := by
  have hprob := hW.isProbabilityMeasure; let I₀ : Finset (Fin p) := I₁ᶜ
  have hp0_pos : 0 < I₀.card := hI0.card_pos; have hI1_pos : 0 < I₁.card := hI1.card_pos
  have hsum : I₀.card + I₁.card = p := (Finset.card_compl_add_card I₁).trans (Fintype.card_fin p)
  have hp_ge2 : 2 ≤ p := by omega
  have hW_coord (j : Fin p) : HasLaw (fun ω ↦ W ω j) (gaussianReal 0 1) P := by
    simpa using hasLaw_eval_gaussianReal hS hdiag hW j
  have hW0_ae : AEMeasurable (fun ω (j : I₀) ↦ W ω j.1) P := AEMeasurable.of_eval fun j ↦
    (PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) j.1).measurable.comp_aemeasurable hW.aemeasurable
  have hZ0_ae : AEMeasurable (fun ω (j : I₀) ↦ Z ω j.1) P := by
    by_contra hna; rcases hI0 with ⟨j₀, hj₀⟩; let proj : (I₀ → ℝ) → ℝ := fun f ↦ f ⟨j₀, hj₀⟩
    let x₀ := proj Classical.ofNonempty; have hproj : Measurable proj := measurable_pi_apply _
    have heq : Measure.dirac x₀ = gaussianReal 0 1 := by
      rw [← Measure.map_dirac' hproj Classical.ofNonempty,
        ← Measure.map_of_not_aemeasurable_of_ne_zero hna (IsProbabilityMeasure.ne_zero P),
        hmatch, hproj.aemeasurable.map_map_of_aemeasurable hW0_ae]; exact (hW_coord j₀).map_eq
    have h0 : (gaussianReal 0 1).real {x₀} = 0 := by
      simpa using measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero (l := x₀) (r := x₀)
        le_rfl (by simp) Set.Subset.rfl
    have := congrArg (fun m : Measure ℝ ↦ m.real {x₀}) heq; rw [Measure.real,
      Measure.dirac_apply_of_mem (Set.mem_singleton _), ENNReal.toReal_one] at this; linarith
  let Z₀ : Ω → Fin I₀.card → ℝ := fun ω i ↦ Z ω (subsetEnum I₀ i)
  have hZ0_law (i : Fin I₀.card) : HasLaw (fun ω ↦ Z₀ ω i) (gaussianReal 0 1) P := by
    let proj : (I₀ → ℝ) → ℝ := fun f ↦ f ⟨subsetEnum I₀ i, subsetEnum_mem I₀ i⟩
    have hproj : Measurable proj := measurable_pi_apply _
    refine ⟨hproj.aemeasurable.comp_aemeasurable hZ0_ae, ?_⟩
    rw [show P.map (fun ω ↦ Z₀ ω i) = (P.map (fun ω (j : I₀) ↦ Z ω j.1)).map proj from by
        rw [hproj.aemeasurable.map_map_of_aemeasurable hZ0_ae]; rfl,
      hmatch, hproj.aemeasurable.map_map_of_aemeasurable hW0_ae]; exact (hW_coord _).map_eq
  have hne := discreteGrid_nonempty hp_ge2; let V₀ : Ω → ℝ := fun ω ↦ (discreteGrid p).sup' hne
    (fun k ↦ |empTailProp (Z₀ ω) k - 2 * stdGaussianSurv k| / thetaBoundingFun θ k)
  have hV₀_ae : AEMeasurable V₀ P := aemeasurable_finset_sup' hne fun k _ ↦
    (continuous_abs.measurable.comp_aemeasurable (((integrable_empTailProp
      (fun i ↦ (hZ0_law i).aemeasurable) k).1.aemeasurable).sub aemeasurable_const)).div_const _
  have hcompl : 1 - α ≤ P.real {ω | V₀ ω ≤ discreteOneBound p α} := by
    rw [show {ω | V₀ ω ≤ discreteOneBound p α} = (V₀ ⁻¹' Set.Ioi (discreteOneBound p α))ᶜ by
        ext ω; simp, probReal_compl_eq_one_sub₀ (hV₀_ae.nullMeasurable measurableSet_Ioi)]
    change 1 - α ≤ 1 - P.real {ω | discreteOneBound p α < V₀ ω}
    linarith [discreteNullStat_grid_prob_lt hp_ge2 hp0_pos hZ0_law hθ hα]
  refine hcompl.trans (measureReal_mono fun ω hω ↦ ?_)
  rw [Set.mem_ofPred_eq] at hω ⊢; rw [discretePiHat_lt_iff hp_ge2]; intro k hk
  have hk_abs : empTailProp (Z₀ ω) k - 2 * stdGaussianSurv k ≤ discreteOneBound p α *
      thetaBoundingFun θ k := (le_abs_self _).trans ((div_le_iff₀ (thetaBoundingFun_pos θ k)).mp
    ((Finset.le_sup' (fun j : ℕ ↦ |empTailProp (Z₀ ω) j - 2 * stdGaussianSurv j| /
      thetaBoundingFun θ j) hk).trans (by simpa only [V₀] using hω)))
  have := empTailProp_le_null_add_signalProp (by omega : 0 < p) (fun i ↦ Z ω i) I₁ k
  have hπ_pos : 0 < signalProp p I₁ := by
    rw [signalProp_def]; exact div_pos (Nat.cast_pos.mpr hI1_pos) (Nat.cast_pos.mpr (by omega))
  have := mul_pos hπ_pos (mul_pos (discreteOneBound_pos hp_ge2 hα) (thetaBoundingFun_pos θ k))
  have := mul_le_mul_of_nonneg_left hk_abs (sub_nonneg.mpr (signalProp_le_one p I₁))
  exact (div_lt_iff₀ (one_sub_two_mul_stdGaussianSurv_pos (Nat.cast_pos.mpr
    (mem_discreteGrid_iff.mp hk).1))).mpr (by linarith)

/-- Finite-sample lower-bound guarantee (`thm:discrete_1`) directly under `model:joint_normal`
`Z ~ N_p(signalMean I₁ A, S)`: `P(π̂*_δ < π) ≥ 1 - α` for `θ ∈ (1/2, 1]`. -/
theorem discreteOne_lower_bound_jointNormal {p : ℕ} {I₁ : Finset (Fin p)} (hI1 : I₁.Nonempty)
    (hI0 : (I₁ᶜ : Finset (Fin p)).Nonempty) {θ α A : ℝ} (hθ : θ ∈ Set.Ioc (1 / 2) 1)
    (hα : 0 < α) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) (hdiag : ∀ i, S i i = 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → EuclideanSpace ℝ (Fin p)}
    (hZ : HasLaw Z (multivariateGaussian (signalMean I₁ A) S) P) :
    1 - α ≤ P.real {ω | discretePiHat (fun i ↦ Z ω i) (thetaBoundingFun θ)
      (discreteOneBound p α) < signalProp p I₁} := by
  refine discreteOne_lower_bound hI1 hI0 hθ hα hS hdiag (hasLaw_sub_signalMean hS hZ) ?_
  exact congrArg P.map (funext fun ω ↦ funext fun ⟨j, hj⟩ ↦ by
    simp [signalMean_apply, Finset.mem_compl.mp hj])

/-! ### 4. Asymptotic Consistency for `θ ∈ (1/2, 1]` and Polynomial Sparsity Corollary -/

private lemma card_pos_of_signalProp_Ioo {p : ℕ} {I₁ : Finset (Fin p)}
    (hπ : signalProp p I₁ ∈ Set.Ioo 0 1) : 0 < I₁.card ∧ 0 < p ∧ 2 ≤ p := by
  have h1 : 0 < I₁.card := Nat.pos_of_ne_zero fun h ↦ by simpa [signalProp_def, h] using hπ.1
  have hp : 0 < p := Fin.pos (Finset.card_pos.mp h1).choose
  have := Nat.cast_lt.mp ((div_lt_one (Nat.cast_pos.mpr hp)).mp
    (by simpa only [signalProp_def] using hπ.2)); exact ⟨h1, hp, by omega⟩

private lemma rpow_div_log_props {θ : ℝ} (hθ : 0 < θ) {p : ℕ → ℕ} {q : ℕ → ℝ}
    (hq_mem : ∀ᶠ n in atTop, q n ∈ Set.Ioo 0 1) (hq_tend : Tendsto q atTop (𝓝 0))
    (hlog_ge : ∀ᶠ n in atTop, 1 ≤ Real.log (p n)) :
    (∀ᶠ n in atTop, q n ^ (1 / θ) / (Real.log (p n)) ^ (1 / (2 * θ)) ∈ Set.Ioo 0 1) ∧
      Tendsto (fun n ↦ q n ^ (1 / θ) / (Real.log (p n)) ^ (1 / (2 * θ))) atTop (𝓝 0) := by
  have hle : ∀ᶠ n in atTop, 0 < q n ^ (1 / θ) / (Real.log (p n)) ^ (1 / (2 * θ)) ∧
      q n ^ (1 / θ) / (Real.log (p n)) ^ (1 / (2 * θ)) ≤ q n ^ (1 / θ) ∧ q n ^ (1 / θ) < 1 :=
    (hq_mem.and hlog_ge).mono fun _ ⟨hqn, hlog⟩ ↦ ⟨div_pos (Real.rpow_pos_of_pos hqn.1 _)
      (Real.rpow_pos_of_pos (by linarith) _), div_le_self (Real.rpow_nonneg hqn.1.le _)
      (Real.one_le_rpow hlog (by positivity)), Real.rpow_lt_one hqn.1.le hqn.2 (by positivity)⟩
  refine ⟨hle.mono fun _ h ↦ ⟨h.1, h.2.1.trans_lt h.2.2⟩, squeeze_zero' (hle.mono fun _ h ↦
    h.1.le) (hle.mono fun _ h ↦ h.2.1) (Real.zero_rpow (by positivity : (1 / θ : ℝ) ≠ 0) ▸
    (Real.continuousAt_rpow_const 0 (1 / θ) (Or.inr (by positivity))).tendsto.comp hq_tend)⟩

private lemma tendsto_survInv_zero {u : ℕ → ℝ}
    (hu_mem : ∀ᶠ n in atTop, u n ∈ Set.Ioo 0 1) (hu_tend : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun n ↦ stdGaussianSurvInv (u n)) atTop atTop := tendsto_atTop.mpr fun T ↦
  (hu_mem.and (hu_tend.eventually (gt_mem_nhds (stdGaussianSurv_pos T)))).mono fun _ ⟨hn, h⟩ ↦
    ((lt_stdGaussianSurvInv_iff hn).mpr h).le

private lemma survInv_mul_sub_le {u : ℕ → ℝ} {c₀ : ℝ} (hc₀ : c₀ ∈ Set.Ioo 0 1)
    (hu_mem : ∀ᶠ n in atTop, u n ∈ Set.Ioo 0 1) (hu_tend : Tendsto u atTop (𝓝 0)) :
    ∀ᶠ n in atTop, stdGaussianSurvInv (c₀ * u n) - stdGaussianSurvInv (u n) ≤
      Real.log (2 / c₀) := by
  have hcu_mem : ∀ᶠ n in atTop, c₀ * u n ∈ Set.Ioo 0 1 := hu_mem.mono fun _ hn ↦
    ⟨mul_pos hc₀.1 hn.1, by nlinarith [hc₀.2, hn.1, hn.2]⟩
  filter_upwards [hu_mem, hcu_mem, (tendsto_survInv_zero hu_mem hu_tend).eventually
    (eventually_ge_atTop (1 : ℝ))] with n hun hcun ha1
  let a := stdGaussianSurvInv (u n); let b := stdGaussianSurvInv (c₀ * u n)
  have hab : a ≤ b := strictAntiOn_stdGaussianSurvInv.antitoneOn hcun hun
    (by nlinarith [hc₀.2, hun.1]); have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha1
  have hratio := stdGaussianSurv_div_le_of_le ha_pos hab
  rw [stdGaussianSurv_stdGaussianSurvInv hcun, stdGaussianSurv_stdGaussianSurvInv hun,
    mul_div_cancel_right₀ _ hun.1.ne'] at hratio
  have hpref : (a ^ 2 + 1) / (a * b) ≤ 2 :=
    (div_le_iff₀ (mul_pos ha_pos (ha_pos.trans_le hab))).mpr (by nlinarith [ha1, hab])
  have hexp_le : Real.exp (-(b ^ 2 - a ^ 2) / 2) ≤ Real.exp (-(b - a)) := Real.exp_le_exp.mpr
    (by have := sub_nonneg.mpr hab; nlinarith [show b ^ 2 - a ^ 2 = (b - a) * (b + a) by ring])
  exact (Real.le_log_iff_exp_le (div_pos two_pos hc₀.1)).mpr ((le_div_iff₀' hc₀.1).mpr
    ((le_div_iff₀ (Real.exp_pos (b - a))).mp ((hratio.trans (mul_le_mul hpref hexp_le
      (Real.exp_pos _).le zero_le_two)).trans_eq (by rw [Real.exp_neg, ← div_eq_mul_inv]))))

private lemma signal_tail_markov_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℕ} {I₁ : Finset (Fin p)} (hI1 : 0 < I₁.card) {A : ℝ}
    {Z : Ω → EuclideanSpace ℝ (Fin p)} (hZ1 : ∀ i : Fin I₁.card, HasLaw (fun ω ↦ Z ω
      (subsetEnum I₁ i)) (gaussianReal A 1) P) (k : ℕ) {η : ℝ} (hη : 0 < η) :
    1 - stdGaussianSurv (A - k) / η ≤ P.real {ω | 1 - empTailProp
      (fun i : Fin I₁.card ↦ Z ω (subsetEnum I₁ i)) k < η} := by
  let Z₁ : Ω → Fin I₁.card → ℝ := fun ω i ↦ Z ω (subsetEnum I₁ i)
  let S₁ : Ω → ℝ := fun ω ↦ 1 - empTailProp (Z₁ ω) k; have hS1_int : Integrable S₁ P :=
    (integrable_const (1 : ℝ)).sub (integrable_empTailProp (fun i ↦ (hZ1 i).aemeasurable) k)
  have hE_S1 : ∫ ω, S₁ ω ∂P ≤ stdGaussianSurv (A - k) := by
    rw [integral_sub (integrable_const 1) (integrable_empTailProp (fun i ↦ (hZ1 i).aemeasurable)
      k), integral_empTailProp_eq hI1 hZ1 k, integral_const, smul_eq_mul, probReal_univ, one_mul]
    have hmono : 1 - stdGaussianSurv (A - k) ≤ (gaussianReal A 1).real {y : ℝ | k < |y|} := by
      rw [show 1 - stdGaussianSurv (A - k) = (gaussianReal A 1).real (Set.Ioi (k : ℝ)) from by
        rw [measureReal_Ioi_gaussianReal_eq_cdf A one_ne_zero k, stdGaussianSurv_def]; simp]
      exact measureReal_mono fun y hy ↦ (Set.mem_Ioi.mp hy).trans_le (le_abs_self y)
    linarith
  have := (le_div_iff₀' hη).mpr ((mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun ω ↦
    sub_nonneg.mpr (empTailProp_le_one _ _)) hS1_int η).trans hE_S1)
  rw [show {ω | 1 - empTailProp (Z₁ ω) k < η} = (S₁ ⁻¹' Set.Ici η)ᶜ from by ext ω; simp [S₁],
    probReal_compl_eq_one_sub₀ (hS1_int.1.aemeasurable.nullMeasurable measurableSet_Ici)]
  change 1 - stdGaussianSurv (A - k) / η ≤ 1 - P.real {ω | η ≤ S₁ ω}; linarith

/-- Asymptotic upper-bound consistency (`thm:discrete_1`): `P(π̂*_δ > (1 - ε) π_n) → 1` under
`0 < π_n < 1`, `π_n → 0`, and `cond:theta_1`, with grid reachability deduced automatically from
`θ > 1 / 2 > 2 / 5` and `1 / p_n ≤ π_n`. -/
theorem discreteOne_upper_bound {θ α : ℝ} (hθ : θ ∈ Set.Ioc (1 / 2) 1) (hα : 0 < α) {p : ℕ → ℕ}
    {I₁ : ∀ n, Finset (Fin (p n))} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {S : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ} {A : ℕ → ℝ}
    {Z : ∀ n, Ω n → EuclideanSpace ℝ (Fin (p n))} (hS_psd : ∀ n, (S n).PosSemidef)
    (hS_diag : ∀ n i, S n i i = 1)
    (hZ : ∀ n, HasLaw (Z n) (multivariateGaussian (signalMean (I₁ n) (A n)) (S n)) (P n))
    (hπ_mem : ∀ᶠ n in atTop, signalProp (p n) (I₁ n) ∈ Set.Ioo 0 1)
    (hπ_tend : Tendsto (fun n ↦ signalProp (p n) (I₁ n)) atTop (𝓝 0))
    (hA : Tendsto (fun n ↦ A n - stdGaussianSurvInv ((signalProp (p n) (I₁ n)) ^ (1 / θ) /
      (Real.log (p n)) ^ (1 / (2 * θ)))) atTop atTop) : ∀ ε > 0, Tendsto (fun n ↦ (P n).real
      {ω | (1 - ε) * signalProp (p n) (I₁ n) < discretePiHat (fun i ↦ Z n ω i)
        (thetaBoundingFun θ) (discreteOneBound (p n) α)}) atTop (𝓝 1) := by
  intro ε hε; have hp_top := tendsto_p_atTop_of_signalProp_tendsto hπ_mem hπ_tend
  have hθ_pos : 0 < θ := lt_trans (by norm_num) hθ.1
  have hgrid : Tendsto (fun n ↦ discreteOneBound (p n) α * (stdGaussianSurv (Nat.floor
      (Real.sqrt (5 * Real.log (p n))))) ^ θ / signalProp (p n) (I₁ n)) atTop (𝓝 0) :=
    discreteGrid_reachability_of_gt_two_fifths (by linarith [hθ.1])
      (Eventually.of_forall fun n ↦ discreteOneBound_nonneg (p n) hα.le)
      (discreteOneConst_pos hα).le
      (Eventually.of_forall fun n ↦ by rw [discreteOneBound_def, Real.sqrt_eq_rpow])
      hπ_mem hπ_tend
  have hlog_top : Tendsto (fun n ↦ Real.log (p n)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hp_top)
  have hlog_ge := hlog_top.eventually (eventually_ge_atTop 1)
  let u : ℕ → ℝ := fun n ↦ (signalProp (p n) (I₁ n)) ^ (1 / θ) / (Real.log (p n)) ^ (1 / (2 * θ))
  let B : ℕ → ℝ := fun n ↦ stdGaussianSurvInv (u n); let τ : ℕ → ℝ := fun n ↦ (A n + B n) / 2
  let M : ℕ → ℕ := fun n ↦ Nat.floor (Real.sqrt (5 * Real.log (p n)))
  let k : ℕ → ℕ := fun n ↦ min (M n) (Nat.floor (τ n))
  rcases rpow_div_log_props hθ_pos hπ_mem hπ_tend hlog_ge with ⟨hu_mem, hu_tend⟩
  have hA2 := hA.atTop_div_const zero_lt_two
  have hτ_top : Tendsto τ atTop atTop := ((hA.atTop_add_atTop ((tendsto_survInv_zero hu_mem
    hu_tend).const_mul_atTop zero_lt_two)).atTop_div_const zero_lt_two).congr fun n ↦ by
    dsimp [τ, B, u]; ring
  have hk_mem : ∀ᶠ n in atTop, k n ∈ discreteGrid (p n) := ((hp_top.eventually
    (eventually_ge_atTop 2)).and (hτ_top.eventually (eventually_ge_atTop (1 : ℝ)))).mono
    fun n ⟨hp2, hτ1⟩ ↦ by
      rcases discreteGrid_nonempty hp2 with ⟨g, hg⟩; rw [mem_discreteGrid_iff] at hg ⊢
      exact ⟨le_min (hg.1.trans hg.2) (Nat.le_floor (by simpa using hτ1)), min_le_left _ _⟩
  have hk_top : Tendsto (fun n ↦ (k n : ℝ)) atTop atTop := tendsto_atTop.mpr fun C ↦
    (((tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp
      (Real.tendsto_sqrt_atTop.comp (hlog_top.const_mul_atTop (by norm_num : (0 : ℝ) < 5))))
      ).eventually (eventually_ge_atTop C)).and ((tendsto_natCast_atTop_atTop.comp
      (tendsto_nat_floor_atTop.comp hτ_top)).eventually (eventually_ge_atTop C))).mono
      fun n ⟨h1, h2⟩ ↦ by dsimp [k]; rw [Nat.cast_min]; exact le_min h1 h2
  have hA_sub_k : Tendsto (fun n ↦ A n - k n) atTop atTop := tendsto_atTop_mono' atTop
    ((hτ_top.eventually (eventually_ge_atTop (0 : ℝ))).mono fun n hτ0 ↦ by
      have := (Nat.cast_le.mpr (min_le_right (M n) ⌊τ n⌋₊)).trans (Nat.floor_le hτ0)
      dsimp [τ, B, u, k] at *; linarith) hA2
  have hgrid_k : Tendsto (fun n ↦ discreteOneBound (p n) α * thetaBoundingFun θ (k n) /
      signalProp (p n) (I₁ n)) atTop (𝓝 0) := by
    have hbranch2 : Tendsto (fun n ↦ discreteOneBound (p n) α *
        thetaBoundingFun θ (Nat.floor (τ n)) / signalProp (p n) (I₁ n)) atTop (𝓝 0) := by
      have hpow : Tendsto (fun n ↦ discreteOneConst α * (stdGaussianSurv (τ n - 1) /
          stdGaussianSurv (B n)) ^ θ) atTop (𝓝 0) := by
        rw [← mul_zero (discreteOneConst α), ← Real.zero_rpow hθ_pos.ne']
        exact ((Real.continuousAt_rpow_const 0 θ (Or.inr hθ_pos.le)).tendsto.comp
          (tendsto_stdGaussianSurv_div_atTop (hτ_top.atTop_add (tendsto_const_nhds
            (x := (-1 : ℝ)))) ((hA2.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))).congr
            fun n ↦ by dsimp [τ, B, u]; ring))).const_mul _
      refine squeeze_zero' (hπ_mem.mono fun _ h ↦ div_nonneg (mul_nonneg
        (discreteOneBound_nonneg _ hα.le) (thetaBoundingFun_pos θ _).le) h.1.le) ?_ hpow
      filter_upwards [hπ_mem, hlog_ge, hu_mem] with n hπn hlog hun
      have hu_pow : (u n) ^ θ = signalProp (p n) (I₁ n) / Real.sqrt (Real.log (p n)) := by
        dsimp [u]; rw [Real.div_rpow (Real.rpow_nonneg hπn.1.le _) (Real.rpow_nonneg
          (zero_le_one.trans hlog) _), ← Real.rpow_mul hπn.1.le, ← Real.rpow_mul
          (zero_le_one.trans hlog), one_div_mul_cancel hθ_pos.ne', Real.rpow_one,
          show (1 / (2 * θ)) * θ = 1 / 2 by field_simp [hθ_pos.ne'], Real.sqrt_eq_rpow]
      refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (antitone_thetaBoundingFun
        hθ_pos.le (Nat.sub_one_lt_floor (τ n)).le) (discreteOneBound_nonneg _ hα.le))
        hπn.1.le).trans_eq ?_
      rw [thetaBoundingFun_def, Real.div_rpow (stdGaussianSurv_nonneg _)
        (stdGaussianSurv_pos _).le, stdGaussianSurv_stdGaussianSurvInv hun, hu_pow,
        discreteOneBound_def]
      field_simp [hπn.1.ne', (Real.sqrt_pos.mpr (zero_lt_one.trans_le hlog)).ne']
    refine squeeze_zero' (hπ_mem.mono fun _ h ↦ div_nonneg (mul_nonneg
      (discreteOneBound_nonneg _ hα.le) (thetaBoundingFun_pos θ _).le) h.1.le)
      (Eventually.of_forall fun n ↦ ?_) (by simpa only [max_self] using hgrid.max hbranch2)
    dsimp [k]; rcases le_total (M n) ⌊τ n⌋₊ with h | h
    · rw [min_eq_left h, thetaBoundingFun_def]; exact le_max_left _ _
    · rw [min_eq_right h]; exact le_max_right _ _
  have hsurv_k : Tendsto (fun n ↦ stdGaussianSurv (k n) / signalProp (p n) (I₁ n)) atTop (𝓝 0) :=
    squeeze_zero' (hπ_mem.mono fun _ h ↦ div_nonneg (stdGaussianSurv_nonneg _) h.1.le)
      ((hπ_mem.and (((Real.tendsto_sqrt_atTop.comp hlog_top).const_mul_atTop
        (discreteOneConst_pos hα)).eventually (eventually_ge_atTop (1 : ℝ)))).mono fun _
        ⟨hπn, hbd1⟩ ↦ div_le_div_of_nonneg_right ((stdGaussianSurv_le_thetaBoundingFun hθ.2
          _).trans (le_mul_of_one_le_left (thetaBoundingFun_pos θ _).le hbd1)) hπn.1.le) hgrid_k
  have htail_err : Tendsto (fun n ↦ (2 * stdGaussianSurv (k n) + discreteOneBound (p n) α *
      thetaBoundingFun θ (k n)) / signalProp (p n) (I₁ n)) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using ((hsurv_k.const_mul 2).add hgrid_k).congr fun _ ↦ by
      ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by
    simpa only [Function.comp_apply, zero_div, sub_zero] using tendsto_const_nhds.sub
      ((tendsto_stdGaussianSurv_atTop.comp hA_sub_k).div_const (ε / 4))) tendsto_const_nhds ?_
    (Eventually.of_forall fun n ↦ have := (hZ n).isProbabilityMeasure; measureReal_le_one)
  filter_upwards [hk_mem, hπ_mem, (tendsto_const_nhds.sub ((tendsto_stdGaussianSurv_atTop.comp
    hk_top).const_mul 2)).eventually (le_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1 - 2 * 0)),
    htail_err.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 4))] with
      n hk_n hπn hden herr
  have := (hZ n).isProbabilityMeasure
  change 1 / 2 ≤ 1 - 2 * stdGaussianSurv (k n) at hden
  obtain ⟨hpos_I1, hpos_p, _⟩ := card_pos_of_signalProp_Ioo hπn
  refine (signal_tail_markov_le hpos_I1 (fun i ↦ by
    simpa [signalMean_apply, subsetEnum_mem (I₁ n) i] using hasLaw_eval_gaussianReal
      (hS_psd n) (hS_diag n) (hZ n) (subsetEnum (I₁ n) i)) (k n) (by linarith)).trans
    (measureReal_mono fun ω hω ↦ ?_); rw [Set.mem_ofPred_eq] at hω ⊢
  let Z₁ := fun i : Fin (I₁ n).card ↦ Z n ω (subsetEnum (I₁ n) i)
  let Z₀ := fun i : Fin ((I₁ n)ᶜ : Finset (Fin (p n))).card ↦ Z n ω (subsetEnum ((I₁ n)ᶜ) i)
  have := empTailProp_split hpos_p (fun i ↦ Z n ω i) (I₁ n) (k n)
  have := mul_nonneg (sub_nonneg.mpr hπn.2.le) (empTailProp_nonneg Z₀ (k n))
  have := mul_lt_mul_of_pos_left (by linarith : 1 - ε / 4 < empTailProp Z₁ (k n)) hπn.1
  have := ((div_lt_iff₀ hπn.1).mp herr).trans_eq (mul_comm _ _)
  have := mul_le_mul_of_nonneg_left (show (1 - ε) * (1 - 2 * stdGaussianSurv (k n)) ≤ 1 - ε / 2
    from by have := stdGaussianSurv_nonneg (k n : ℝ); nlinarith) hπn.1.le
  exact ((lt_div_iff₀ (one_sub_two_mul_stdGaussianSurv_pos (Nat.cast_pos.mpr
    (mem_discreteGrid_iff.mp hk_n).1))).mpr (by linarith)).trans_le (le_discretePiHat _ _ _ hk_n)

/-- Polynomial-sparsity specialization of `discreteOne_upper_bound`:
consistency holds for `π_n ~ p_n^(-γ)` across the entire sparsity range `γ ∈ (0, 1)`. -/
theorem discreteOne_upper_bound_poly {θ α γ : ℝ} (hθ : θ ∈ Set.Ioc (1 / 2) 1) (hα : 0 < α)
    (hγ : γ ∈ Set.Ioo 0 1) {p : ℕ → ℕ} {I₁ : ∀ n, Finset (Fin (p n))} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {S : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ} {A : ℕ → ℝ}
    {Z : ∀ n, Ω n → EuclideanSpace ℝ (Fin (p n))} (hS_psd : ∀ n, (S n).PosSemidef)
    (hS_diag : ∀ n i, S n i i = 1)
    (hZ : ∀ n, HasLaw (Z n) (multivariateGaussian (signalMean (I₁ n) (A n)) (S n)) (P n))
    (hp : Tendsto p atTop atTop)
    (hπ : Tendsto (fun n ↦ signalProp (p n) (I₁ n) / (p n : ℝ) ^ (-γ)) atTop (𝓝 1))
    (hA : Tendsto (fun n ↦ A n - stdGaussianSurvInv (((p n : ℝ) ^ (-γ)) ^ (1 / θ) /
      (Real.log (p n)) ^ (1 / (2 * θ)))) atTop atTop) : ∀ ε > 0, Tendsto (fun n ↦ (P n).real
      {ω | (1 - ε) * signalProp (p n) (I₁ n) < discretePiHat (fun i ↦ Z n ω i)
        (thetaBoundingFun θ) (discreteOneBound (p n) α)}) atTop (𝓝 1) := by
  let r : ℕ → ℝ := fun n ↦ (p n : ℝ) ^ (-γ); have hp_ge3 := hp.eventually (eventually_ge_atTop 3)
  have hlog_ge : ∀ᶠ n in atTop, 1 ≤ Real.log (p n) := hp_ge3.mono fun n hn ↦
    (Real.le_log_iff_exp_le (by positivity)).mpr
      ((Real.exp_one_lt_d9.trans (by norm_num : _ < (3 : ℝ))).le.trans (by exact_mod_cast hn))
  have hr_pos : ∀ᶠ n in atTop, 0 < r n :=
    hp_ge3.mono fun n hn ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) (-γ)
  have hpow_tend : Tendsto r atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hγ.1).comp (tendsto_natCast_atTop_atTop.comp hp)
  have hπ_tend : Tendsto (fun n ↦ signalProp (p n) (I₁ n)) atTop (𝓝 0) :=
    (one_mul (0 : ℝ) ▸ (hπ.mul hpow_tend)).congr'
      (hr_pos.mono fun n hrn ↦ div_mul_cancel₀ _ hrn.ne')
  have hπ_ratio := hπ.eventually (le_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hπ_mem : ∀ᶠ n in atTop, signalProp (p n) (I₁ n) ∈ Set.Ioo 0 1 :=
    (hr_pos.and (hπ_ratio.and (hπ_tend.eventually (gt_mem_nhds one_pos)))).mono fun _
      ⟨hrn, hr, h1⟩ ↦ ⟨lt_of_lt_of_le (by positivity) ((le_div_iff₀ hrn).mp hr), h1⟩
  have hθ_pos : 0 < θ := lt_trans (by norm_num) hθ.1
  rcases rpow_div_log_props hθ_pos (hr_pos.and (hpow_tend.eventually (gt_mem_nhds one_pos)))
    hpow_tend hlog_ge with ⟨hu₀_mem, hu₀_tend⟩
  rcases rpow_div_log_props hθ_pos hπ_mem hπ_tend hlog_ge with ⟨hu₁_mem, _⟩
  let u₀ : ℕ → ℝ := fun n ↦ (r n) ^ (1 / θ) / (Real.log (p n)) ^ (1 / (2 * θ))
  let c₀ : ℝ := (1 / 2 : ℝ) ^ (1 / θ)
  have hc₀ : c₀ ∈ Set.Ioo 0 1 := ⟨Real.rpow_pos_of_pos (by norm_num) _,
    Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)⟩
  have hcu_mem : ∀ᶠ n in atTop, c₀ * u₀ n ∈ Set.Ioo 0 1 :=
    hu₀_mem.mono fun _ hn ↦ ⟨mul_pos hc₀.1 hn.1, by nlinarith [hc₀.2, hn.1, hn.2]⟩
  refine discreteOne_upper_bound hθ hα hS_psd hS_diag hZ hπ_mem hπ_tend
    (tendsto_atTop_mono' atTop ?_ (hA.atTop_add (tendsto_const_nhds (x := -Real.log (2 / c₀)))))
  filter_upwards [hr_pos, hlog_ge, hπ_ratio, hu₀_mem, hu₁_mem, hcu_mem,
    survInv_mul_sub_le hc₀ hu₀_mem hu₀_tend] with n hrn hlog hr hu₀ hu₁ hcu hs
  have h1 : c₀ * (r n) ^ (1 / θ) ≤ (signalProp (p n) (I₁ n)) ^ (1 / θ) := by
    dsimp [c₀]; rw [← Real.mul_rpow (by norm_num) hrn.le]
    exact Real.rpow_le_rpow (by positivity) ((le_div_iff₀ hrn).mp hr) (by positivity)
  have hpow_ge : c₀ * u₀ n ≤
      (signalProp (p n) (I₁ n)) ^ (1 / θ) / (Real.log (p n)) ^ (1 / (2 * θ)) := by
    simpa [u₀, mul_div_assoc] using
      div_le_div_of_nonneg_right h1 (Real.rpow_nonneg (zero_le_one.trans hlog) _)
  linarith [strictAntiOn_stdGaussianSurvInv.antitoneOn hcu hu₁ hpow_ge]

end Papers.arxiv_2102_09053
