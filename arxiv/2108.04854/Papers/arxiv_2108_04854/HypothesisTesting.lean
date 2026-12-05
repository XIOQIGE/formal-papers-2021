module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jackson P. Lautier, Vladimir Pozdnyakov, and Jun Yan, "Estimating a discrete distribution
subject to random left-truncation with an application to structured finance" (published as
"Estimating a distribution function for discrete data subject to random truncation with an
application to structured finance", https://doi.org/10.1016/j.ecosta.2023.05.005),
arXiv:2108.04854, https://arxiv.org/abs/2108.04854. Original paper copyright (c) 2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Probability.Cdf.QuantileConvergence
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2108_04854.AtRiskAsymptotics
public import Papers.arxiv_2108_04854.ConditionalLaw
public import Papers.arxiv_2108_04854.Covariance
public import Papers.arxiv_2108_04854.Defs
public import Papers.arxiv_2108_04854.Estimators
public import Papers.arxiv_2108_04854.HazardAsymptotics
public import Papers.arxiv_2108_04854.Recovery
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.ChiSquared.Quantile
import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Statistics.Asymptotic.SalicruTest
import Papers.arxiv_2108_04854.MaximumLikelihood
import Papers.arxiv_2108_04854.SurvivalAsymptotics
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Discrete Random Left-Truncation: Chi-Squared Goodness-of-Fit Testing and Confidence Intervals

Chi-squared goodness-of-fit limit theorems for known and discrete-uniform left-truncation laws,
two-sided quantile rejection calibration, a genuine-carrier counterexample showing failure
without interior support positivity, asymptotic log-scale empirical hazard confidence interval
coverage, and joint non-vacuity on the benchmark simulation model, proved under standard Lean
axioms.

## Source correspondence & errata

- `arXiv:2108.04854`, Section 3.3 (``, ``), Appendix
  B.8–B.9: `truncTestStat_eq_sum_sq`, `tendstoInDistribution_truncTestStat`,
  `tendsto_prob_truncTestStat_gt_quantile`, `tendstoInDistribution_unifTruncTestStat`,
  `tendsto_prob_unifTruncTestStat_twoSided_reject`.
- `arXiv:2108.04854`, Section 4 (``, ``, ``):
  `empLogHazardSE`, `empHazardConfInterval`, `tendstoInDistribution_empLogHazardPivot`,
  `tendsto_prob_mem_empHazardConfInterval`, `section4_benchmark_joint_nonvacuity`.
- Theorem 3.5 requires `0 < pmfY μY y` on `yTestSupport Δ m`
  (`counterexample_thm_hypo_gen_without_interior_pos`; see `README.md#formalization-notes`).
-/

public section

open scoped ENNReal NNReal RealInnerProductSpace
open Filter MeasureTheory ProbabilityTheory Set Topology
open TauCeti.Probability (chiSquaredMeasure isProbabilityMeasure_chiSquaredMeasure
  nullSingletonClass_chiSquaredMeasure ae_pos_chiSquaredMeasure mgf_id_chiSquaredMeasure
  mgf_mul_sq_gaussianReal)

namespace Papers.arxiv_2108_04854

/-! ### Private quadratic-form, Gaussian coordinate, and convergence helpers -/

private lemma quadForm_diagonal_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v d : ι → ℝ) (hd : ∀ i, d i ≠ 0) :
    v ⬝ᵥ (Matrix.diagonal d)⁻¹.mulVec v = ∑ i : ι, v i ^ 2 / d i := by
  have hinv : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) :=
    Matrix.inv_eq_right_inv (by
      rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one using 2; ext i; exact mul_inv_cancel₀ (hd i))
  rw [hinv, dotProduct]; exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.mulVec_diagonal]; ring

private lemma revHazardTestCovMatrix_eq_diagonal (Δ m : ℕ) (μX μY : Measure ℕ) :
    revHazardTestCovMatrix Δ m μX μY =
      Matrix.diagonal (fun y ↦ revHazardTestCovMatrix Δ m μX μY y y) := by
  ext x y; by_cases hxy : x = y <;> simp [revHazardTestCovMatrix_apply, hxy]

private lemma hasLaw_coord_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (y : ι) :
    HasLaw (fun z : EuclideanSpace ℝ ι ↦ z y)
      (gaussianReal 0 (Real.toNNReal (S y y))) (multivariateGaussian 0 S) := by
  let u : EuclideanSpace ℝ ι := WithLp.toLp 2 fun k ↦ if k = y then (1 : ℝ) else 0
  have hproj := hasLaw_inner_right_multivariateGaussian hS
    (⟨aemeasurable_id, Measure.map_id⟩ : HasLaw id _ (multivariateGaussian 0 S)) u
  have hinner : (fun z : EuclideanSpace ℝ ι ↦ ⟪id z, u⟫) = fun z ↦ z y := by
    ext z; simp [u, PiLp.inner_apply]
  have hquad : u.ofLp ⬝ᵥ S.mulVec u.ofLp = S y y := by
    rw [dotProduct, Finset.sum_eq_single y (fun k _ hk ↦ by simp [u, hk]) (by simp),
      Matrix.mulVec, dotProduct, Finset.sum_eq_single y (fun k _ hk ↦ by simp [u, hk]) (by simp)]
    simp [u]
  have hnn : 0 ≤ S y y := hquad ▸ hS.dotProduct_mulVec_nonneg u.ofLp
  have hv_eq : (⟨u.ofLp ⬝ᵥ S.mulVec u.ofLp, hS.dotProduct_mulVec_nonneg u.ofLp⟩ : ℝ≥0) =
      Real.toNNReal (S y y) := Subtype.ext (hquad.trans (Real.coe_toNNReal _ hnn).symm)
  rwa [hinner, inner_zero_left, hv_eq] at hproj

private lemma tendstoInDistribution_congr_target {E Ω Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω₁] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    [MeasurableSpace Ω₂] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {X : ℕ → Ω → E} {Z₁ : Ω₁ → E} {Z₂ : Ω₂ → E}
    (hX : TendstoInDistribution X atTop Z₁ (fun _ ↦ P) P₁) (hZ₂ : AEMeasurable Z₂ P₂)
    (hmap : P₁.map Z₁ = P₂.map Z₂) : TendstoInDistribution X atTop Z₂ (fun _ ↦ P) P₂ :=
  ⟨hX.forall_aemeasurable, hZ₂, (ProbabilityMeasure.toMeasure_injective hmap :
    (⟨P₁.map Z₁, inferInstance⟩ : ProbabilityMeasure E) =
      ⟨P₂.map Z₂, inferInstance⟩) ▸ hX.tendsto⟩

private lemma tendstoInDistribution_congr_ae_eventually_eq {E Ω Ω' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {X Y : ℕ → Ω → E} {Z : Ω' → E}
    (hXZ : TendstoInDistribution X atTop Z (fun _ ↦ P) P') (hY : ∀ n, AEMeasurable (Y n) P)
    (heq : ∀ᵐ s ∂P, ∀ᶠ n : ℕ in atTop, Y n s = X n s) :
    TendstoInDistribution Y atTop Z (fun _ ↦ P) P' :=
  tendstoInDistribution_of_tendstoInMeasure_sub Y Z hXZ (tendstoInMeasure_of_tendsto_ae
    (fun n ↦ ((hY n).sub (hXZ.forall_aemeasurable n)).aestronglyMeasurable) (by
      filter_upwards [heq] with s hs
      exact tendsto_const_nhds.congr' (by
        filter_upwards [hs] with n hn; simp [Pi.sub_apply, hn]))) hY

private lemma tendsto_measureReal_abs_sub_ge_of_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : ℕ → Ω → ℝ} {c : ℝ}
    (hf : ∀ n, AEMeasurable (f n) P) (hae : ∀ᵐ s ∂P, Tendsto (fun n ↦ f n s) atTop (𝓝 c))
    {ε : ℝ} (hε : 0 < ε) : Tendsto (fun n ↦ P.real {s | ε ≤ |f n s - c|}) atTop (𝓝 0) := by
  have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp <|
    tendstoInMeasure_of_tendsto_ae (fun n ↦ (hf n).aestronglyMeasurable) hae
      (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
  simp only [Function.comp_def, ENNReal.toReal_zero] at ht
  refine ht.congr fun n ↦ congrArg P.real (Set.ext fun s ↦ ?_)
  simp only [Set.mem_ofPred_eq, edist_dist, Real.dist_eq]
  exact ENNReal.ofReal_le_ofReal_iff (abs_nonneg (f n s - c))

private lemma tendsto_measureReal_singleton_zero_of_tendstoInDistribution {Ω Ω' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ} (hXZ : TendstoInDistribution X atTop Z (fun _ ↦ P) P')
    [NullSingletonClass (P'.map Z)] (c : ℝ) :
    Tendsto (fun n ↦ (P.map (X n)).real {c}) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  let μ_lim : ProbabilityMeasure ℝ :=
    ⟨P'.map Z, (Measure.isProbabilityMeasure_map_iff hXZ.aemeasurable_limit).mpr inferInstance⟩
  have _ : NullSingletonClass (μ_lim : Measure ℝ) := by
    change NullSingletonClass (P'.map Z); infer_instance
  obtain ⟨η, _, hev⟩ :=
    ProbabilityMeasure.eventually_forall_measureReal_Icc_lt_of_tendsto (μ := μ_lim) hXZ.tendsto hε
  filter_upwards [hev] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact (measureReal_mono fun x hx ↦ by
    rw [Set.mem_singleton_iff.mp hx]; exact ⟨by linarith, by linarith⟩).trans_lt (hn c)

private lemma revHazardTestCovMatrix_diag_pos {Δ m ω : ℕ} {μX μY : Measure ℕ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] (h : IsLeftTruncSupport Δ m ω μX μY)
    (hY_pos : ∀ y ∈ yTestSupport Δ m, 0 < pmfY μY y) (y : yTestSupport Δ m) :
    0 < revHazardTestCovMatrix Δ m μX μY y y := by
  have hpd := posDef_revHazardTestCovMatrix h hY_pos
  rw [revHazardTestCovMatrix_def, Matrix.posDef_diagonal_iff] at hpd
  simpa [revHazardTestCovMatrix_apply] using hpd y

private lemma hasLaw_quadForm_revHazardTestCovMatrix {Δ m ω : ℕ} {μX μY : Measure ℕ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] (h : IsLeftTruncSupport Δ m ω μX μY)
    (hY_pos : ∀ y ∈ yTestSupport Δ m, 0 < pmfY μY y) :
    HasLaw (fun z : EuclideanSpace ℝ (yTestSupport Δ m) ↦
        z.ofLp ⬝ᵥ (revHazardTestCovMatrix Δ m μX μY)⁻¹.mulVec z.ofLp)
      (chiSquaredMeasure ((yTestSupport Δ m).card : ℝ))
      (multivariateGaussian 0 (revHazardTestCovMatrix Δ m μX μY)) := by
  let S := revHazardTestCovMatrix Δ m μX μY
  let P₀ : Measure (EuclideanSpace ℝ (yTestSupport Δ m)) := multivariateGaussian 0 S
  have hZ₀ : HasLaw (id : EuclideanSpace ℝ (yTestSupport Δ m) →
      EuclideanSpace ℝ (yTestSupport Δ m)) (multivariateGaussian 0 S) P₀ :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hd_pos : ∀ y : yTestSupport Δ m, 0 < S y y := revHazardTestCovMatrix_diag_pos h hY_pos
  let X : yTestSupport Δ m → EuclideanSpace ℝ (yTestSupport Δ m) → ℝ := fun y z ↦ z y / √(S y y)
  have hX_indep : iIndepFun X P₀ := (iIndepFun_coord_revHazardTestCovMatrix Δ m μX μY hZ₀).comp
    (fun y t ↦ t / √(S y y)) (fun y ↦ measurable_id.div_const _)
  have hX_law : ∀ y : yTestSupport Δ m, HasLaw (X y) (gaussianReal 0 1) P₀ := fun y ↦ by
    have hproj :=
      hasLaw_coord_multivariateGaussian (posSemidef_revHazardTestCovMatrix Δ m μX μY) y
    let c : ℝ := √(S y y); let vc : ℝ≥0 := NNReal.mk (c ^ 2) (sq_nonneg c)
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (hd_pos y)
    have hv_eq : Real.toNNReal (S y y) = vc :=
      Subtype.ext ((Real.coe_toNNReal _ (hd_pos y).le).trans (Real.sq_sqrt (hd_pos y).le).symm)
    rw [hv_eq] at hproj
    have hvc_ne : vc ≠ 0 := fun h0 ↦ (sq_pos_of_pos hc_pos).ne' (congrArg NNReal.toReal h0)
    have hdiv := gaussianReal_div_const hproj c; rwa [zero_div, div_self hvc_ne] at hdiv
  have hsum_law := TauCeti.Probability.iIndepFun.hasLaw_sum_sq_gaussian hX_indep hX_law
  rw [Fintype.card_coe] at hsum_law
  have hfun_eq : (fun z : EuclideanSpace ℝ (yTestSupport Δ m) ↦ ∑ y, X y z ^ 2) =
      fun z ↦ z.ofLp ⬝ᵥ S⁻¹.mulVec z.ofLp := by
    ext z; rw [show S = _ from revHazardTestCovMatrix_eq_diagonal Δ m μX μY,
      quadForm_diagonal_inv z.ofLp (fun y ↦ S y y) (fun y ↦ (hd_pos y).ne')]
    exact Finset.sum_congr rfl fun y _ ↦ by dsimp [X]; rw [div_pow, Real.sq_sqrt (hd_pos y).le]
  rwa [← hfun_eq]

/-! ### Goodness-of-fit chi-squared limit (``) -/

section KnownTruncationGoodnessOfFit

variable {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {Δ m ω : ℕ} {μX μY : Measure ℕ} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
  {S : ℕ → Ω → ℕ × ℕ}

/-- Diagonal sum-of-squares representation of `truncTestStat` when `μY` assigns strictly positive
mass to every point of `yTestSupport Δ m`. -/
theorem truncTestStat_eq_sum_sq {n : ℕ} (h : IsLeftTruncSupport Δ m ω μX μY)
    (hY_pos : ∀ y ∈ yTestSupport Δ m, 0 < pmfY μY y) (obs : Fin n → ℕ × ℕ) :
    truncTestStat Δ m μX μY obs = ∑ y : yTestSupport Δ m,
      (√(n : ℝ) * (empRevHazard obs y.1 - revHazardRate μY y.1) /
        √(revHazardTestCovMatrix Δ m μX μY y y)) ^ 2 := by
  let d : yTestSupport Δ m → ℝ := fun y ↦ revHazardTestCovMatrix Δ m μX μY y y
  have hd_pos : ∀ y : yTestSupport Δ m, 0 < d y := revHazardTestCovMatrix_diag_pos h hY_pos
  rw [truncTestStat_def, congrArg Inv.inv (revHazardTestCovMatrix_eq_diagonal Δ m μX μY),
    quadForm_diagonal_inv _ d (fun y ↦ (hd_pos y).ne')]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [div_pow, Real.sq_sqrt (hd_pos y).le]; simp [d, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]

/-- Asymptotic chi-squared distribution `\mathbb{Q}_G \xrightarrow{\mathcal{L}} \chi^2_q` of the
reverse-hazard goodness-of-fit statistic for a known left-truncation distribution `μY` with
strictly positive mass on `yTestSupport Δ m`. -/
theorem tendstoInDistribution_truncTestStat {Q : Ω' → ℝ}
    (h : IsLeftTruncSupport Δ m ω μX μY) (hY_pos : ∀ y ∈ yTestSupport Δ m, 0 < pmfY μY y)
    (hindep : iIndepFun S P) (hlaw : ∀ i, HasLaw (S i) (leftTruncLaw μX μY) P)
    (hQ : HasLaw Q (chiSquaredMeasure ((yTestSupport Δ m).card : ℝ)) P') :
    TendstoInDistribution
      (fun (n : ℕ) s ↦ truncTestStat Δ m μX μY (samplePrefix S n s)) atTop Q (fun _ ↦ P) P' := by
  let Sstar := revHazardTestCovMatrix Δ m μX μY
  let φ : EuclideanSpace ℝ (yTestSupport Δ m) → ℝ := fun v ↦ v.ofLp ⬝ᵥ Sstar⁻¹.mulVec v.ofLp
  have hcomp := (tendstoInDistribution_empRevHazardTestVec h hindep hlaw
    (⟨aemeasurable_id, Measure.map_id⟩ : HasLaw id (multivariateGaussian 0 Sstar)
      (multivariateGaussian 0 Sstar))).continuous_comp (g := φ) (by fun_prop)
  have hseq : (fun (n : ℕ) ↦ φ ∘ fun s ↦
      √(n : ℝ) • (empRevHazardTestVec Δ m (samplePrefix S n s) - revHazardTestVec Δ m μY)) =
      fun (n : ℕ) s ↦ truncTestStat Δ m μX μY (samplePrefix S n s) := by
    ext n s; simp [φ, Sstar, truncTestStat_def]
  rw [hseq] at hcomp
  exact tendstoInDistribution_congr_target hcomp hQ.aemeasurable
    ((hasLaw_quadForm_revHazardTestCovMatrix h hY_pos).map_eq.trans hQ.map_eq.symm)

/-- Asymptotic level-`α` upper-tail rejection calibration for `truncTestStat` when `1 < m`. -/
theorem tendsto_prob_truncTestStat_gt_quantile
    (h : IsLeftTruncSupport Δ m ω μX μY) (hm : 1 < m)
    (hY_pos : ∀ y ∈ yTestSupport Δ m, 0 < pmfY μY y) (hindep : iIndepFun S P)
    (hlaw : ∀ i, HasLaw (S i) (leftTruncLaw μX μY) P) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    Tendsto (fun (n : ℕ) ↦ P.real
      {s | (chiSquaredMeasure ((yTestSupport Δ m).card : ℝ)).quantile (1 - α) <
        truncTestStat Δ m μX μY (samplePrefix S n s)}) atTop (𝓝 α) := by
  have hq : 0 < ((yTestSupport Δ m).card : ℝ) := by
    rw [card_yTestSupport]; exact Nat.cast_pos.mpr (by omega)
  let ν := chiSquaredMeasure ((yTestSupport Δ m).card : ℝ)
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_chiSquaredMeasure hq.le
  have hQ₀ : HasLaw (id : ℝ → ℝ) ν ν := ⟨aemeasurable_id, Measure.map_id⟩
  exact tendsto_measureReal_gt_chiSquaredQuantile hq hα₀ hα₁
    (tendstoInDistribution_truncTestStat h hY_pos hindep hlaw hQ₀) hQ₀

end KnownTruncationGoodnessOfFit

/-! ### Discrete-uniform goodness-of-fit corollary (``) -/

section UniformTruncationGoodnessOfFit

variable {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {Δ m ω : ℕ} {μX : Measure ℕ} [IsProbabilityMeasure μX] {S : ℕ → Ω → ℕ × ℕ}

private lemma unifTestConst_pos (Δ m : ℕ) (y : yTestSupport Δ m) :
    0 < (((y.1 : ℝ) - (Δ : ℝ))⁻¹) ^ 2 * (1 - ((y.1 : ℝ) - (Δ : ℝ))⁻¹) := by
  have hge2 : (2 : ℝ) ≤ (y.1 : ℝ) - (Δ : ℝ) := by
    have : (Δ : ℝ) + 2 ≤ (y.1 : ℝ) := by exact_mod_cast (mem_yTestSupport.mp y.2).1
    linarith
  exact mul_pos (sq_pos_of_pos (inv_pos.mpr (by linarith)))
    (by linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 2) hge2])

/-- Asymptotic chi-squared distribution `\mathbb{Q}_U \xrightarrow{\mathcal{L}} \chi^2_q` of the
plug-in goodness-of-fit test statistic under the discrete-uniform left-truncation null
hypothesis. -/
theorem tendstoInDistribution_unifTruncTestStat {Q : Ω' → ℝ}
    (h : IsLeftTruncSupport Δ m ω μX (discreteUnifMeasure Δ m)) (hindep : iIndepFun S P)
    (hlaw : ∀ i, HasLaw (S i) (leftTruncLaw μX (discreteUnifMeasure Δ m)) P)
    (hQ : HasLaw Q (chiSquaredMeasure ((yTestSupport Δ m).card : ℝ)) P') :
    TendstoInDistribution
      (fun (n : ℕ) s ↦ unifTruncTestStat Δ m (samplePrefix S n s)) atTop Q (fun _ ↦ P) P' := by
  let μU := discreteUnifMeasure Δ m
  let _ : IsProbabilityMeasure μU := isProbabilityMeasure_discreteUnifMeasure h.hm_pos
  have hU_pos : ∀ y ∈ yTestSupport Δ m, 0 < pmfY μU y := fun y hy ↦ by
    rw [pmfY_discreteUnifMeasure,
      ite_eq_left_iff.mpr fun hnot ↦ absurd (yTestSupport_subset_ySupport Δ m hy) hnot]
    exact inv_pos.mpr (Nat.cast_pos.mpr h.hm_pos)
  let Sstar := revHazardTestCovMatrix Δ m μX μU
  let P₀ : Measure (EuclideanSpace ℝ (yTestSupport Δ m)) := multivariateGaussian 0 Sstar
  let c : yTestSupport Δ m → ℝ :=
    fun y ↦ (((y.1 : ℝ) - (Δ : ℝ))⁻¹) ^ 2 * (1 - ((y.1 : ℝ) - (Δ : ℝ))⁻¹)
  have hc_pos : ∀ y, 0 < c y := unifTestConst_pos Δ m
  have hS_diag : ∀ y : yTestSupport Δ m, Sstar y y = c y / margYCondPmf μX μU y.1 := fun y ↦ by
    rw [show Sstar y y = revHazardTestCovMatrix Δ m μX μU y y from rfl,
      revHazardTestCovMatrix_diag_eq_alt h y,
      revHazardRate_discreteUnifMeasure (yTestSupport_subset_ySupport Δ m y.2)]
  let D : ℕ → Ω → EuclideanSpace ℝ (yTestSupport Δ m) :=
    fun n s ↦ √(n : ℝ) • (empRevHazardTestVec Δ m (samplePrefix S n s) - unifRevHazardTestVec Δ m)
  have hD_clt : TendstoInDistribution D atTop id (fun _ ↦ P) P₀ := by
    simpa only [D, revHazardTestVec_discreteUnifMeasure] using
      tendstoInDistribution_empRevHazardTestVec h hindep hlaw ⟨aemeasurable_id, Measure.map_id⟩
  let Ghat : ℕ → Ω → yTestSupport Δ m → ℝ := fun n s y ↦ empGStar (samplePrefix S n s) y.1
  let Gpop : yTestSupport Δ m → ℝ := fun y ↦ margYCondPmf μX μU y.1
  have hG_meas (n : ℕ) : AEMeasurable (Ghat n) P :=
    AEMeasurable.of_eval fun y ↦ aemeasurable_empGStar (fun i ↦ (hlaw i).aemeasurable) n y.1
  have hG_ae_coord : ∀ᵐ s ∂P, ∀ y : yTestSupport Δ m,
      Tendsto (fun n ↦ empGStar (samplePrefix S n s) y.1) atTop (𝓝 (margYCondPmf μX μU y.1)) :=
    ae_all_iff.mpr fun y ↦ ae_tendsto_empGStar hindep hlaw y.1
  have hG_ae : ∀ᵐ s ∂P, Tendsto (fun n ↦ Ghat n s) atTop (𝓝 Gpop) := by
    filter_upwards [hG_ae_coord] with s hs; exact tendsto_pi_nhds.mpr hs
  let g : EuclideanSpace ℝ (yTestSupport Δ m) × (yTestSupport Δ m → ℝ) → ℝ :=
    fun q ↦ ∑ y : yTestSupport Δ m, (q.1 y) ^ 2 * (q.2 y / c y)
  have hslut := hD_clt.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := g) (by dsimp only [g]; fun_prop)
    (tendstoInMeasure_of_tendsto_ae (fun n ↦ (hG_meas n).aestronglyMeasurable) hG_ae) hG_meas
  have hlim_eq : (fun z : EuclideanSpace ℝ (yTestSupport Δ m) ↦ g (id z, Gpop)) =
      fun z ↦ z.ofLp ⬝ᵥ Sstar⁻¹.mulVec z.ofLp := by
    ext z; have hd_pos := revHazardTestCovMatrix_diag_pos h hU_pos
    rw [show Sstar = _ from revHazardTestCovMatrix_eq_diagonal Δ m μX μU,
      quadForm_diagonal_inv z.ofLp (fun y ↦ Sstar y y) (fun y ↦ (hd_pos y).ne')]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hg0 := ((margYCondPmf_pos_iff h (yTestSupport_subset_ySupport Δ m y.2)).mpr
      (hU_pos y.1 y.2)).ne'
    have hc0 : c y ≠ 0 := (hc_pos y).ne'
    dsimp [g, Gpop]; rw [hS_diag y]; field_simp [hc0, hg0]
  have hsurr := tendstoInDistribution_congr_target hslut hQ.aemeasurable
    ((congrArg (Measure.map · P₀) hlim_eq).trans
      ((hasLaw_quadForm_revHazardTestCovMatrix h hU_pos).map_eq.trans hQ.map_eq.symm))
  refine tendstoInDistribution_congr_ae_eventually_eq hsurr
    (fun n ↦ aemeasurable_unifTruncTestStat (fun i ↦ (hlaw i).aemeasurable) Δ m n) ?_
  filter_upwards [hG_ae_coord] with s hs
  have hpos_all : ∀ y : yTestSupport Δ m, 0 < margYCondPmf μX μU y.1 := fun y ↦
    (margYCondPmf_pos_iff h (yTestSupport_subset_ySupport Δ m y.2)).mpr (hU_pos y.1 y.2)
  filter_upwards [eventually_all.mpr fun y ↦ (hs y).eventually (lt_mem_nhds (hpos_all y))]
    with n hpos
  rw [unifTruncTestStat_def, empUnifRevHazardTestCovMatrix_def]
  change (D n s).ofLp ⬝ᵥ (Matrix.diagonal fun y : yTestSupport Δ m ↦
    c y / empGStar (samplePrefix S n s) y.1)⁻¹.mulVec (D n s).ofLp = g (D n s, Ghat n s)
  rw [quadForm_diagonal_inv (D n s).ofLp _ fun y ↦ div_ne_zero (hc_pos y).ne' (hpos y).ne']
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hc0 : c y ≠ 0 := (hc_pos y).ne'; have hgh0 := (hpos y).ne'
  dsimp [g, Ghat]; field_simp [hc0, hgh0]

/-- Asymptotic level-`α` two-sided quantile rejection calibration for `unifTruncTestStat` when
`1 < m`. -/
theorem tendsto_prob_unifTruncTestStat_twoSided_reject
    (h : IsLeftTruncSupport Δ m ω μX (discreteUnifMeasure Δ m)) (hm : 1 < m)
    (hindep : iIndepFun S P)
    (hlaw : ∀ i, HasLaw (S i) (leftTruncLaw μX (discreteUnifMeasure Δ m)) P)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    Tendsto (fun (n : ℕ) ↦ P.real
      {s | unifTruncTestStat Δ m (samplePrefix S n s) ≤
          (chiSquaredMeasure ((yTestSupport Δ m).card : ℝ)).quantile (α / 2) ∨
        (chiSquaredMeasure ((yTestSupport Δ m).card : ℝ)).quantile (1 - α / 2) ≤
          unifTruncTestStat Δ m (samplePrefix S n s)}) atTop (𝓝 α) := by
  have hq : 0 < ((yTestSupport Δ m).card : ℝ) := by
    rw [card_yTestSupport]; exact Nat.cast_pos.mpr (by omega)
  let ν := chiSquaredMeasure ((yTestSupport Δ m).card : ℝ)
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_chiSquaredMeasure hq.le
  let _ : NullSingletonClass ν := nullSingletonClass_chiSquaredMeasure hq
  have hQ₀ : HasLaw (id : ℝ → ℝ) ν ν := ⟨aemeasurable_id, Measure.map_id⟩
  let U : ℕ → Ω → ℝ := fun n s ↦ unifTruncTestStat Δ m (samplePrefix S n s)
  have hU_dist := tendstoInDistribution_unifTruncTestStat h hindep hlaw hQ₀
  let q_lo : ℝ := ν.quantile (α / 2); let q_hi : ℝ := ν.quantile (1 - α / 2)
  have hq_lt : q_lo < q_hi := by
    by_contra! hle
    have hcdf_lo : cdf ν q_lo = α / 2 := by
      have heq : α / 2 = 1 - (1 - α / 2) := by ring
      rw [show q_lo = ν.quantile (α / 2) from rfl, heq,
        cdf_chiSquaredMeasure_quantile hq (by linarith) (by linarith)]
    linarith [monotone_cdf ν hle, hcdf_lo,
      cdf_chiSquaredMeasure_quantile (k := (yTestSupport Δ m).card) (α := α / 2) hq
        (by linarith) (by linarith)]
  have hlo : Tendsto (fun n ↦ P.real {s | U n s ≤ q_lo}) atTop (𝓝 (α / 2)) := by
    have heq : α / 2 = 1 - (1 - α / 2) := by ring
    simpa only [q_lo, ← heq] using tendsto_measureReal_le_chiSquaredQuantile
      hq (α := 1 - α / 2) (by linarith) (by linarith) hU_dist hQ₀
  have hgt := tendsto_measureReal_gt_chiSquaredQuantile
    hq (α := α / 2) (by linarith) (by linarith) hU_dist hQ₀
  have _ : NullSingletonClass (ν.map id) := by rwa [Measure.map_id]
  have hsing := tendsto_measureReal_singleton_zero_of_tendstoInDistribution hU_dist q_hi
  refine ((by ring : α / 2 + (α / 2 + 0) = α) ▸ hlo.add (hgt.add hsing)).congr fun n ↦ ?_
  have hm (B : Set ℝ) (hB : MeasurableSet B) : (P.map (U n)).real B = P.real (U n ⁻¹' B) := by
    rw [measureReal_def, Measure.map_apply_of_aemeasurable (hU_dist.forall_aemeasurable n) hB,
      ← measureReal_def]
  have hIci_eq : Set.Ici q_hi = Set.Ioi q_hi ∪ {q_hi} := by
    ext x; simp [Set.mem_Ici, le_iff_lt_or_eq, eq_comm]
  have hdisj₁ : Disjoint (Set.Iic q_lo) (Set.Ici q_hi) :=
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ not_le_of_gt (hq_lt.trans_le hx₂) hx₁
  have hdisj₂ : Disjoint (Set.Ioi q_hi) ({q_hi} : Set ℝ) :=
    Set.disjoint_singleton_right.mpr fun hx ↦ (Set.mem_Ioi.mp hx).ne' rfl
  rw [← show U n ⁻¹' (Set.Iic q_lo ∪ Set.Ici q_hi) = {s | U n s ≤ q_lo ∨ q_hi ≤ U n s} from rfl,
    ← hm _ (measurableSet_Iic.union measurableSet_Ici),
    measureReal_union hdisj₁ measurableSet_Ici, hIci_eq,
    measureReal_union hdisj₂ (measurableSet_singleton q_hi),
    hm _ measurableSet_Iic, hm _ measurableSet_Ioi]; rfl

end UniformTruncationGoodnessOfFit

/-! ### Genuine-carrier counterexample without interior support positivity -/

private lemma map_mul_sq_gaussianReal_ne_chiSquaredMeasure_two (w : ℝ) :
    (gaussianReal 0 1).map (fun u : ℝ ↦ w * u ^ 2) ≠ chiSquaredMeasure 2 := by
  intro heq; have hfun_meas : Measurable (fun u : ℝ ↦ w * u ^ 2) := by fun_prop
  rcases le_or_gt w 0 with hw | hw
  · have hpre : (fun u : ℝ ↦ w * u ^ 2) ⁻¹' Set.Ioi (0 : ℝ) = ∅ := by
      ext u; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_empty_iff_false, iff_false, not_lt]
      exact mul_nonpos_of_nonpos_of_nonneg hw (sq_nonneg u)
    have hlhs : ((gaussianReal 0 1).map (fun u : ℝ ↦ w * u ^ 2)) (Set.Ioi 0) = 0 := by
      rw [Measure.map_apply hfun_meas measurableSet_Ioi, hpre, measure_empty]
    have _ : IsProbabilityMeasure (chiSquaredMeasure 2) :=
      isProbabilityMeasure_chiSquaredMeasure (by norm_num)
    have hae := ae_pos_chiSquaredMeasure (k := 2) (by norm_num)
    have hrhs : chiSquaredMeasure 2 (Set.Ioi 0) = 1 :=
      (prob_compl_eq_zero_iff measurableSet_Ioi).mp (by rwa [ae_iff] at hae)
    rw [heq, hrhs] at hlhs; exact one_ne_zero hlhs
  · have hinv_of_mgf (t : ℝ) (htw : 2 * t * w < 1) (ht : t < 2⁻¹) :
        (1 - 2 * t * w)⁻¹ = ((1 - 2 * t) ^ (2 : ℕ))⁻¹ := by
      have hm : mgf (fun u : ℝ ↦ w * u ^ 2) (gaussianReal 0 1) t =
          mgf id (chiSquaredMeasure 2) t := by rw [← mgf_id_map hfun_meas.aemeasurable, heq]
      rw [mgf_mul_sq_gaussianReal htw, mgf_id_chiSquaredMeasure (by norm_num) ht] at hm
      have hpos1 : 0 ≤ 1 - 2 * t * w := by linarith
      have hpos2 : 0 ≤ 1 - 2 * t := by linarith
      simpa only [← Real.rpow_natCast, ← Real.rpow_mul hpos1, ← Real.rpow_mul hpos2,
        show (-1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num,
        show -(2 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -2 by norm_num, Real.rpow_neg_one,
        show (1 - 2 * t) ^ (-2 : ℝ) = ((1 - 2 * t) ^ (2 : ℕ))⁻¹ by
          rw [show (-2 : ℝ) = -(((2 : ℕ) : ℝ)) by norm_num, Real.rpow_neg hpos2,
            Real.rpow_natCast]] using congrArg (· ^ (2 : ℕ)) hm
    have hw4 : w = 4 := by linarith [inv_inj.mp (hinv_of_mgf (-1) (by linarith) (by norm_num))]
    have h2 := hinv_of_mgf (-2) (by linarith) (by norm_num); rw [hw4] at h2; norm_num at h2

/-- Genuine-carrier counterexample on `Δ = 0, m = 3, ω = 3` satisfying all standing endpoint and
support assumptions (`IsLeftTruncSupport 0 3 3`), where `pmfY μY 2 = 0` on the interior point
`2 ∈ yTestSupport 0 3 = {2, 3}`, `revHazardTestCovMatrix` has zero determinant, and for every
matrix `A` (including any generalized inverse), the quadratic form of
`√n (empRevHazardTestVec - revHazardTestVec)` fails to converge in distribution to `χ²₂`. -/
theorem counterexample_thm_hypo_gen_without_interior_pos.{u, v} :
    let μX : Measure ℕ := discreteUnifMeasure 0 3
    let μY : Measure ℕ := (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 3
    IsProbabilityMeasure μX ∧ IsProbabilityMeasure μY ∧ IsLeftTruncSupport 0 3 3 μX μY ∧
    (yTestSupport 0 3).card = 2 ∧ pmfY μY 2 = 0 ∧
    revHazardTestCovMatrix 0 3 μX μY ⟨2, mem_yTestSupport.mpr ⟨by omega, by omega⟩⟩
      ⟨2, mem_yTestSupport.mpr ⟨by omega, by omega⟩⟩ = 0 ∧
    (revHazardTestCovMatrix 0 3 μX μY).det = 0 ∧ ¬ IsUnit (revHazardTestCovMatrix 0 3 μX μY) ∧
    ∀ {Ω : Type u} {Ω' : Type v} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P'] (S : ℕ → Ω → ℕ × ℕ),
      iIndepFun S P → (∀ i, HasLaw (S i) (leftTruncLaw μX μY) P) →
      ∀ (A : Matrix (yTestSupport 0 3) (yTestSupport 0 3) ℝ) (Q : Ω' → ℝ),
        HasLaw Q (chiSquaredMeasure ((yTestSupport 0 3).card : ℝ)) P' →
        ¬ TendstoInDistribution (fun (n : ℕ) s ↦
          (√(n : ℝ) • (empRevHazardTestVec 0 3 (samplePrefix S n s) -
              revHazardTestVec 0 3 μY)).ofLp ⬝ᵥ A.mulVec
            (√(n : ℝ) • (empRevHazardTestVec 0 3 (samplePrefix S n s) -
                revHazardTestVec 0 3 μY)).ofLp) atTop Q (fun _ ↦ P) P' := by
  let μX : Measure ℕ := discreteUnifMeasure 0 3
  let μY : Measure ℕ := (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 3
  have hprobX : IsProbabilityMeasure μX := isProbabilityMeasure_discreteUnifMeasure (by omega)
  have hprobY : IsProbabilityMeasure μY := ⟨by simp [μY, smul_apply, ENNReal.inv_two_add_inv_two]⟩
  have hY_1 : μY.real {1} = 2⁻¹ := by
    simp [μY, Measure.real, smul_apply, Measure.dirac_apply' _ .of_discrete]
  have hY_2 : pmfY μY 2 = 0 := by
    simp [pmfY_def, μY, Measure.real, smul_apply, Measure.dirac_apply' _ .of_discrete]
  have hY_3 : μY.real {3} = 2⁻¹ := by
    simp [μY, Measure.real, smul_apply, Measure.dirac_apply' _ .of_discrete]
  have hsupp : IsLeftTruncSupport 0 3 3 μX μY := by
    have hxy : xSupport 0 3 = ySupport 0 3 := by ext u; simp [mem_xSupport, mem_ySupport]
    rw [isLeftTruncSupport_iff]
    refine ⟨by omega, by omega, hxy ▸ discreteUnifMeasure_compl_eq_zero 0 3,
      by simp [μY, smul_apply, Measure.dirac_apply' _ .of_discrete, mem_ySupport],
      ?_, ?_, by norm_num [hY_1], by norm_num [hY_3]⟩ <;>
      (rw [← pmfY_def, pmfY_discreteUnifMeasure]; simp [mem_ySupport])
  have hcard : (yTestSupport 0 3).card = 2 := by simp
  let y₂ : yTestSupport 0 3 := ⟨2, mem_yTestSupport.mpr ⟨by omega, by omega⟩⟩
  let y₃ : yTestSupport 0 3 := ⟨3, mem_yTestSupport.mpr ⟨by omega, by omega⟩⟩
  have hcov2 : revHazardTestCovMatrix 0 3 μX μY y₂ y₂ = 0 := by
    rw [revHazardTestCovMatrix_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      margYCondPmf_eq, hY_2, zero_mul, zero_div, zero_mul, zero_div]
  have hdet : (revHazardTestCovMatrix 0 3 μX μY).det = 0 := by
    rw [revHazardTestCovMatrix_def, Matrix.det_diagonal]
    exact Finset.prod_eq_zero (Finset.mem_univ y₂)
      (by simpa [revHazardTestCovMatrix_apply] using hcov2)
  refine ⟨hprobX, hprobY, hsupp, hcard, hY_2, hcov2, hdet,
    by rw [Matrix.isUnit_iff_isUnit_det, hdet]; exact not_isUnit_zero, ?_⟩
  intro Ω Ω' _ P _ _ P' _ S hindep hlaw A Q hQ h_bad
  let Sstar := revHazardTestCovMatrix 0 3 μX μY
  let P₀ : Measure (EuclideanSpace ℝ (yTestSupport 0 3)) := multivariateGaussian 0 Sstar
  have hZ₀ : HasLaw (id : EuclideanSpace ℝ (yTestSupport 0 3) →
      EuclideanSpace ℝ (yTestSupport 0 3)) (multivariateGaussian 0 Sstar) P₀ :=
    ⟨aemeasurable_id, Measure.map_id⟩
  let φA : EuclideanSpace ℝ (yTestSupport 0 3) → ℝ := fun z ↦ z.ofLp ⬝ᵥ A.mulVec z.ofLp
  have hcomp := (tendstoInDistribution_empRevHazardTestVec hsupp hindep hlaw hZ₀).continuous_comp
    (g := φA) (by fun_prop)
  have hmap_eq : P₀.map φA = chiSquaredMeasure 2 := by
    have h1 : P₀.map (φA ∘ id) = P'.map Q :=
      congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hcomp.tendsto h_bad.tendsto)
    rwa [Function.comp_id, hQ.map_eq, hcard] at h1
  have hy_cases : ∀ y : yTestSupport 0 3, y = y₂ ∨ y = y₃ := by
    rintro ⟨v, hv⟩; have := mem_yTestSupport.mp hv
    rcases (by omega : v = 2 ∨ v = 3) with rfl | rfl <;> simp [y₂, y₃]
  have hproj₂ := hasLaw_coord_multivariateGaussian
    (posSemidef_revHazardTestCovMatrix 0 3 μX μY) y₂
  rw [hcov2, Real.toNNReal_zero, gaussianReal_zero_var] at hproj₂
  have hae₂ : ∀ᵐ z ∂P₀, z y₂ = 0 := by
    rw [ae_iff, show {z : EuclideanSpace ℝ (yTestSupport 0 3) | z y₂ ≠ 0} =
        (fun z : EuclideanSpace ℝ (yTestSupport 0 3) ↦ z y₂) ⁻¹' ({0} : Set ℝ)ᶜ from rfl,
      ← Measure.map_apply_of_aemeasurable hproj₂.aemeasurable (measurableSet_singleton 0).compl,
      hproj₂.map_eq]; simp
  have hφA_ae : φA =ᵐ[P₀] fun z : EuclideanSpace ℝ (yTestSupport 0 3) ↦ A y₃ y₃ * (z y₃) ^ 2 := by
    filter_upwards [hae₂] with z hz₂
    have hk0 (k : yTestSupport 0 3) (hk : k ≠ y₃) : z.ofLp k = 0 :=
      (hy_cases k).elim (fun h ↦ h ▸ hz₂) (fun h ↦ absurd h hk)
    change z.ofLp ⬝ᵥ A.mulVec z.ofLp = A y₃ y₃ * (z y₃) ^ 2
    rw [dotProduct, Finset.sum_eq_single y₃ (fun k _ hk ↦ by rw [hk0 k hk, zero_mul]) (by simp),
      Matrix.mulVec, dotProduct,
      Finset.sum_eq_single y₃ (fun k _ hk ↦ by rw [hk0 k hk, mul_zero]) (by simp)]
    change z.ofLp y₃ * (A y₃ y₃ * z.ofLp y₃) = A y₃ y₃ * z.ofLp y₃ ^ 2; ring
  have hproj₃ := hasLaw_coord_multivariateGaussian
    (posSemidef_revHazardTestCovMatrix 0 3 μX μY) y₃
  let v₃ : ℝ≥0 := Real.toNNReal (Sstar y₃ y₃)
  have hscale : (gaussianReal 0 1).map (fun u : ℝ ↦ √(v₃ : ℝ) * u) = gaussianReal 0 v₃ := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]; congr 1; ext
    exact Real.sq_sqrt v₃.coe_nonneg
  have hm3 : Measurable (fun z : EuclideanSpace ℝ (yTestSupport 0 3) ↦ z y₃) :=
    ((continuous_apply y₃).comp (PiLp.continuous_ofLp 2 _)).measurable
  have hmap_reduced : P₀.map φA =
      (gaussianReal 0 1).map (fun u : ℝ ↦ (A y₃ y₃ * (v₃ : ℝ)) * u ^ 2) := by
    rw [Measure.map_congr hφA_ae,
      show (fun z : EuclideanSpace ℝ (yTestSupport 0 3) ↦ A y₃ y₃ * (z y₃) ^ 2) =
        (fun t : ℝ ↦ A y₃ y₃ * t ^ 2) ∘ fun z ↦ z y₃ from rfl,
      ← Measure.map_map (by fun_prop) hm3, hproj₃.map_eq, ← hscale,
      Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1; ext u; simp only [Function.comp_apply, mul_pow, Real.sq_sqrt v₃.coe_nonneg]; ring
  exact map_mul_sq_gaussianReal_ne_chiSquaredMeasure_two (A y₃ y₃ * (v₃ : ℝ))
    (hmap_reduced.symm.trans hmap_eq)

/-! ### Empirical log-scale hazard CIs (``, ``) -/

/-- Plug-in log-hazard standard error `\sqrt{(1 - \hat{\lambda}_n(x)) / (\hat{f}_{*,n}(x) n)}`. -/
noncomputable def empLogHazardSE {n : ℕ} (obs : Fin n → ℕ × ℕ) (x : ℕ) : ℝ :=
  √((1 - empHazard obs x) / (empFStar obs x * (n : ℝ)))

/-- Empirical log-scale confidence interval
`[\exp(\ln \hat{\lambda}_n(x) - z \cdot \mathrm{SE}),
  \exp(\ln \hat{\lambda}_n(x) + z \cdot \mathrm{SE})]` for `\lambda(x)`. -/
noncomputable def empHazardConfInterval {n : ℕ} (obs : Fin n → ℕ × ℕ) (x : ℕ) (z : ℝ) : Set ℝ :=
  Set.Icc (Real.exp (Real.log (empHazard obs x) - z * empLogHazardSE obs x))
    (Real.exp (Real.log (empHazard obs x) + z * empLogHazardSE obs x))

lemma empLogHazardSE_def {n : ℕ} (obs : Fin n → ℕ × ℕ) (x : ℕ) :
    empLogHazardSE obs x = √((1 - empHazard obs x) / (empFStar obs x * (n : ℝ))) := by rfl

lemma empHazardConfInterval_def {n : ℕ} (obs : Fin n → ℕ × ℕ) (x : ℕ) (z : ℝ) :
    empHazardConfInterval obs x z =
      Set.Icc (Real.exp (Real.log (empHazard obs x) - z * empLogHazardSE obs x))
        (Real.exp (Real.log (empHazard obs x) + z * empLogHazardSE obs x)) := by rfl

@[simp, grind =]
lemma mem_empHazardConfInterval {n : ℕ} {obs : Fin n → ℕ × ℕ} {x : ℕ} {z t : ℝ} :
    t ∈ empHazardConfInterval obs x z ↔
      Real.exp (Real.log (empHazard obs x) - z * empLogHazardSE obs x) ≤ t ∧
        t ≤ Real.exp (Real.log (empHazard obs x) + z * empLogHazardSE obs x) :=
  Iff.rfl

private noncomputable def empLogHazardScale {n : ℕ} (obs : Fin n → ℕ × ℕ) (x : ℕ) : ℝ :=
  √((1 - empHazard obs x) / empFStar obs x)

private lemma empLogHazardSE_eq_scale_div_sqrt {n : ℕ} (obs : Fin n → ℕ × ℕ) (x : ℕ) :
    empLogHazardSE obs x = empLogHazardScale obs x / √(n : ℝ) := by
  rw [empLogHazardSE_def, ← div_div, Real.sqrt_div' _ (Nat.cast_nonneg n)]; rfl

private lemma aemeasurable_empLogHazardScale {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : ℕ → Ω → ℕ × ℕ} (hS : ∀ i, AEMeasurable (S i) P) (n x : ℕ) :
    AEMeasurable (fun s ↦ empLogHazardScale (samplePrefix S n s) x) P :=
  Real.continuous_sqrt.measurable.comp_aemeasurable
    ((aemeasurable_const.sub (aemeasurable_empHazard hS n x)).div (aemeasurable_empFStar hS n x))

section LogHazardConfidenceInterval

variable {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {Δ m ω : ℕ} {μX μY : Measure ℕ} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
  {S : ℕ → Ω → ℕ × ℕ}

private lemma ae_tendsto_empLogHazardScale
    (h : IsLeftTruncSupport Δ m ω μX μY) (hindep : iIndepFun S P)
    (hlaw : ∀ i, HasLaw (S i) (leftTruncLaw μX μY) P)
    (x : xSupport Δ ω) (hpmf : 0 < pmfX μX x.1) :
    ∀ᵐ s ∂P, Tendsto (fun n ↦ empLogHazardScale (samplePrefix S n s) x.1) atTop
      (𝓝 √((1 - hazardRate μX x.1) / margXCondPmf μX μY x.1)) := by
  have hf_pos : 0 < margXCondPmf μX μY x.1 := (margXCondPmf_pos_iff h x.2).mpr hpmf
  filter_upwards [ae_tendsto_empHazard h hindep hlaw x.2,
    ae_tendsto_empFStar hindep hlaw x.1] with s hlam hf
  exact (Real.continuous_sqrt.tendsto _).comp ((tendsto_const_nhds.sub hlam).div hf hf_pos.ne')

/-- Asymptotic standard normality of the studentized log-hazard pivot at interior points `x < ω`
with `0 < pmfX μX x`. -/
theorem tendstoInDistribution_empLogHazardPivot
    (h : IsLeftTruncSupport Δ m ω μX μY) (hindep : iIndepFun S P)
    (hlaw : ∀ i, HasLaw (S i) (leftTruncLaw μX μY) P)
    (x : xSupport Δ ω) (hx : x.1 < ω) (hpmf : 0 < pmfX μX x.1)
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution (fun (n : ℕ) s ↦
      (Real.log (empHazard (samplePrefix S n s) x.1) - Real.log (hazardRate μX x.1)) /
        empLogHazardSE (samplePrefix S n s) x.1) atTop Z (fun _ ↦ P) P' := by
  have hv_pos := log_empHazard_var_pos h x hx hpmf
  let c : ℝ := √((1 - hazardRate μX x.1) / margXCondPmf μX μY x.1)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hv_pos
  let v₀ : ℝ≥0 := NNReal.mk (c ^ 2) (sq_nonneg c)
  have hW₀ : HasLaw (id : ℝ → ℝ) (gaussianReal 0 ⟨c ^ 2, sq_nonneg c⟩) (gaussianReal 0 v₀) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hW₀_alt : HasLaw (id : ℝ → ℝ)
      (gaussianReal 0 ⟨(1 - hazardRate μX x.1) / margXCondPmf μX μY x.1, hv_pos.le⟩)
      (gaussianReal 0 v₀) := by
    have hv_eq : (⟨c ^ 2, sq_nonneg c⟩ : ℝ≥0) =
        ⟨(1 - hazardRate μX x.1) / margXCondPmf μX μY x.1, hv_pos.le⟩ :=
      Subtype.ext (Real.sq_sqrt hv_pos.le)
    rwa [← hv_eq]
  have hshat_meas (n : ℕ) :=
    aemeasurable_empLogHazardScale (fun i ↦ (hlaw i).aemeasurable) n x.1
  have hstd := tendstoInDistribution_div_gaussianReal_std hc_pos
    (tendstoInDistribution_log_empHazard h hindep hlaw x hpmf hW₀_alt) hW₀ hZ hshat_meas
    fun ε hε ↦ tendsto_measureReal_abs_sub_ge_of_ae hshat_meas
      (ae_tendsto_empLogHazardScale h hindep hlaw x hpmf) hε
  have hpivot_meas (n : ℕ) : AEMeasurable
      (fun s ↦ (Real.log (empHazard (samplePrefix S n s) x.1) - Real.log (hazardRate μX x.1)) /
        empLogHazardSE (samplePrefix S n s) x.1) P := by
    simp_rw [empLogHazardSE_eq_scale_div_sqrt]
    exact ((Real.measurable_log.comp_aemeasurable
      (aemeasurable_empHazard (fun i ↦ (hlaw i).aemeasurable) n x.1)).sub_const _).div
      ((hshat_meas n).div_const _)
  refine tendstoInDistribution_congr_ae_eventually_eq hstd hpivot_meas
    (Eventually.of_forall fun s ↦ ?_)
  filter_upwards [eventually_ge_atTop 1] with n _
  rw [empLogHazardSE_eq_scale_div_sqrt, div_div_eq_mul_div, mul_comm]

/-- Asymptotic `(1 - α)` coverage of the plug-in log-scale hazard confidence interval
`empHazardConfInterval` at interior support points `x < ω` with `0 < pmfX μX x`. -/
theorem tendsto_prob_mem_empHazardConfInterval
    (h : IsLeftTruncSupport Δ m ω μX μY) (hindep : iIndepFun S P)
    (hlaw : ∀ i, HasLaw (S i) (leftTruncLaw μX μY) P)
    (x : xSupport Δ ω) (hx : x.1 < ω) (hpmf : 0 < pmfX μX x.1)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    Tendsto (fun (n : ℕ) ↦ P.real
      {s | hazardRate μX x.1 ∈
        empHazardConfInterval (samplePrefix S n s) x.1 (stdNormalUpperQuantile (α / 2))})
      atTop (𝓝 (1 - α)) := by
  let z : ℝ := stdNormalUpperQuantile (α / 2)
  let ν : Measure ℝ := gaussianReal 0 1
  have hZ₀ : HasLaw (id : ℝ → ℝ) ν ν := ⟨aemeasurable_id, Measure.map_id⟩
  let T : ℕ → Ω → ℝ := fun n s ↦
    (Real.log (empHazard (samplePrefix S n s) x.1) - Real.log (hazardRate μX x.1)) /
      empLogHazardSE (samplePrefix S n s) x.1
  have hT_dist := tendstoInDistribution_empLogHazardPivot h hindep hlaw x hx hpmf hZ₀
  have hT_meas (n : ℕ) : AEMeasurable (T n) P := hT_dist.forall_aemeasurable n
  have _ : NullSingletonClass ν := nullSingletonClass_gaussianReal one_ne_zero
  have _ : NullSingletonClass (ν.map id) := by rwa [Measure.map_id]
  have hks := (tendstoInDistribution_iff_tendsto_sSup_abs_cdf_gaussianReal_sub
    one_ne_zero hT_meas hZ₀).mp hT_dist
  have hcdf_pt (r : ℝ) :
      Tendsto (fun n ↦ (P.map (T n)).real (Set.Iic r)) atTop (𝓝 (cdf ν r)) := by
    have hbdd (n : ℕ) := bddAbove_range_abs_sub_of_Icc
      (F := fun u ↦ P.real {s | T n s ≤ u}) (G := cdf (gaussianReal 0 1))
      (fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩)
      (fun u ↦ ⟨cdf_nonneg _ u, cdf_le_one _ u⟩)
    have hsub : Tendsto (fun n ↦ P.real {s | T n s ≤ r} - cdf ν r) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ Real.norm_eq_abs _ ▸ le_csSup (hbdd n) ⟨r, rfl⟩) hks
    have hadd := hsub.add_const (cdf ν r); rw [zero_add] at hadd
    refine hadd.congr fun n ↦ ?_
    rw [sub_add_cancel]; change (P {s | T n s ≤ r}).toReal = ((P.map (T n)) (Set.Iic r)).toReal
    rw [Measure.map_apply_of_aemeasurable (hT_meas n) measurableSet_Iic]; rfl
  have hcdf_hi : cdf ν z = 1 - α / 2 :=
    cdf_gaussianReal_stdNormalUpperQuantile (by linarith) (by linarith)
  have hcdf_lo : cdf ν (-z) = α / 2 := by
    rw [show -z = stdNormalQuantile (α / 2) by
      dsimp [z]; rw [stdNormalUpperQuantile_apply,
        stdNormalQuantile_one_sub (by linarith) (by linarith), neg_neg]]
    exact cdf_gaussianReal_stdNormalQuantile (by linarith) (by linarith)
  have hsing := tendsto_measureReal_singleton_zero_of_tendstoInDistribution hT_dist (-z)
  let B : ℕ → Set Ω := fun n ↦ {s | -z ≤ T n s ∧ T n s ≤ z}
  have hB_tendsto : Tendsto (fun n ↦ P.real (B n)) atTop (𝓝 (1 - α)) := by
    refine ((by ring : (1 - α / 2) - α / 2 + 0 = 1 - α) ▸
      ((hcdf_hi ▸ hcdf_pt z).sub (hcdf_lo ▸ hcdf_pt (-z))).add hsing).congr fun n ↦ ?_
    have hm (S₀ : Set ℝ) (hS₀ : MeasurableSet S₀) :
        (P.map (T n)).real S₀ = P.real (T n ⁻¹' S₀) := by
      rw [measureReal_def, Measure.map_apply_of_aemeasurable (hT_meas n) hS₀, ← measureReal_def]
    have h1 : Set.Iic z = Set.Iio (-z) ∪ Set.Icc (-z) z := by
      have hz_pos : 0 ≤ z := by
        rw [show (0 : ℝ) = stdNormalQuantile (1 / 2) from stdNormalQuantile_one_half.symm,
          show z = stdNormalQuantile (1 - α / 2) from stdNormalUpperQuantile_apply (α / 2)]
        exact (strictMonoOn_stdNormalQuantile
          ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ (by linarith)).le
      ext u; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Iio, Set.mem_Icc]
      exact ⟨fun hu ↦ (lt_or_ge u (-z)).imp id fun hge ↦ ⟨hge, hu⟩,
        by rintro (hlt | ⟨_, hu⟩) <;> linarith⟩
    have h2 : Set.Iic (-z) = Set.Iio (-z) ∪ {-z} := by ext u; simp [Set.mem_Iic, le_iff_lt_or_eq]
    have hdisj₁ : Disjoint (Set.Iio (-z)) (Set.Icc (-z) z) :=
      Set.disjoint_left.mpr fun _ h₁ h₂ ↦ not_le_of_gt (Set.mem_Iio.mp h₁) h₂.1
    have hdisj₂ : Disjoint (Set.Iio (-z)) ({-z} : Set ℝ) :=
      Set.disjoint_singleton_right.mpr fun h₁ ↦ (Set.mem_Iio.mp h₁).ne rfl
    have hu1 := measureReal_union (μ := P.map (T n)) hdisj₁ measurableSet_Icc
    have hu2 := measureReal_union (μ := P.map (T n)) hdisj₂ (measurableSet_singleton (-z))
    rw [← h1] at hu1; rw [← h2] at hu2
    rw [← show T n ⁻¹' Set.Icc (-z) z = B n from rfl, ← hm _ measurableSet_Icc]; linarith
  let c : ℝ := √((1 - hazardRate μX x.1) / margXCondPmf μX μY x.1)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (log_empHazard_var_pos h x hx hpmf)
  have hlam_pos : 0 < hazardRate μX x.1 := by
    rw [hazardRate_eq_margXCondPmf_div_atRiskProb h x.2]
    exact div_pos ((margXCondPmf_pos_iff h x.2).mpr hpmf) (atRiskProb_pos h x.2)
  let F : ℕ → Set Ω := fun n ↦ {s | c / 2 ≤ |empLogHazardScale (samplePrefix S n s) x.1 - c|}
  have hF_zero := tendsto_measureReal_abs_sub_ge_of_ae
    (fun n ↦ aemeasurable_empLogHazardScale (fun i ↦ (hlaw i).aemeasurable) n x.1)
    (ae_tendsto_empLogHazardScale h hindep hlaw x hpmf) (half_pos hc_pos)
  let A : ℕ → Set Ω := fun n ↦
    {s | hazardRate μX x.1 ∈ empHazardConfInterval (samplePrefix S n s) x.1 z}
  have hAB_outside_F {n : ℕ} (hn1 : 1 ≤ n) {s : Ω} (hs : s ∉ F n) : s ∈ A n ↔ s ∈ B n := by
    have hlt : |empLogHazardScale (samplePrefix S n s) x.1 - c| < c / 2 := not_le.mp hs
    have hse_pos : 0 < empLogHazardSE (samplePrefix S n s) x.1 := by
      rw [empLogHazardSE_eq_scale_div_sqrt]
      exact div_pos (by linarith [(abs_lt.mp hlt).1]) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1))
    have hlam_exp := (Real.exp_log hlam_pos).symm
    change hazardRate μX x.1 ∈ empHazardConfInterval (samplePrefix S n s) x.1 z ↔
      -z ≤ T n s ∧ T n s ≤ z
    rw [mem_empHazardConfInterval]; nth_rw 1 [hlam_exp]; nth_rw 2 [hlam_exp]
    rw [Real.exp_le_exp, Real.exp_le_exp]; dsimp only [T]
    rw [le_div_iff₀ hse_pos, div_le_iff₀ hse_pos]
    constructor <;> (rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩)
  have hdiff_zero : Tendsto (fun n ↦ P.real (A n) - P.real (B n)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hF_zero
    filter_upwards [eventually_ge_atTop 1] with n hn1; rw [Real.norm_eq_abs, abs_le]
    have hsub1 : A n ⊆ B n ∪ F n := fun s hs ↦
      if hsF : s ∈ F n then Or.inr hsF else Or.inl ((hAB_outside_F hn1 hsF).mp hs)
    have hsub2 : B n ⊆ A n ∪ F n := fun s hs ↦
      if hsF : s ∈ F n then Or.inr hsF else Or.inl ((hAB_outside_F hn1 hsF).mpr hs)
    have hle1 := (measureReal_mono (μ := P) hsub1).trans (measureReal_union_le (B n) (F n))
    have hle2 := (measureReal_mono (μ := P) hsub2).trans (measureReal_union_le (A n) (F n))
    exact ⟨by linarith, by linarith⟩
  simpa only [add_zero] using
    (hB_tendsto.add hdiff_zero).congr fun n ↦ add_sub_cancel (P.real (B n)) (P.real (A n))

end LogHazardConfidenceInterval

/-! ### Concrete joint non-vacuity on the benchmark model (``) -/

/-- Joint non-vacuity on the concrete infinite product sample space
`Measure.infinitePi (fun _ : ℕ ↦ leftTruncLaw (truncGeomMeasure 0 24 (1 / 5))
  (discreteUnifMeasure 0 10))`: all standing distributional assumptions, full interior support
positivity, almost-sure eventual finite-sample maximum likelihood hypotheses and optimal
empirical measures, and the at-risk, hazard, reverse-hazard, survival, truncation-cdf, chi-squared
goodness-of-fit, two-sided rejection-rate, and `95%` log-hazard confidence interval limit theorems
hold simultaneously. -/
theorem section4_benchmark_joint_nonvacuity :
    let μX : Measure ℕ := truncGeomMeasure 0 24 (1 / 5)
    let μY : Measure ℕ := discreteUnifMeasure 0 10
    let P₀ : Measure (ℕ → ℕ × ℕ) := Measure.infinitePi (fun _ : ℕ ↦ leftTruncLaw μX μY)
    let S₀ : ℕ → (ℕ → ℕ × ℕ) → ℕ × ℕ := fun i s ↦ s i
    ∃ (_ : IsProbabilityMeasure μX) (_ : IsProbabilityMeasure μY) (_ : IsProbabilityMeasure P₀)
      (_ : IsProbabilityMeasure (chiSquaredMeasure 9)),
      IsLeftTruncSupport 0 10 24 μX μY ∧ iIndepFun S₀ P₀ ∧
      (∀ i : ℕ, HasLaw (S₀ i) (leftTruncLaw μX μY) P₀) ∧
      (∀ x ∈ xSupport 0 24, 0 < pmfX μX x) ∧ (∀ y ∈ ySupport 0 10, 0 < pmfY μY y) ∧
      (∀ᵐ s ∂P₀, ∀ᶠ n : ℕ in atTop,
        (∀ i : Fin n, samplePrefix S₀ n s i ∈ trapezoid 0 10 24) ∧
        (∀ u ∈ xSupport 0 24, 0 < empFStar (samplePrefix S₀ n s) u) ∧
        (∀ v ∈ ySupport 0 10, 0 < empGStar (samplePrefix S₀ n s) v) ∧
        (∀ k ∈ Finset.Ico 1 24, 0 < empJointAtRisk (samplePrefix S₀ n s) k (k + 1)) ∧
        (∃ (μXh μYh : Measure ℕ) (_ : IsProbabilityMeasure μXh) (_ : IsProbabilityMeasure μYh),
          IsLeftTruncSupport 0 10 24 μXh μYh ∧
          hazardVec 0 24 μXh = empHazardVec 0 24 (samplePrefix S₀ n s) ∧
          revHazardVec 0 10 μYh = empRevHazardVec 0 10 (samplePrefix S₀ n s) ∧
          ∀ (νX νY : Measure ℕ) [IsProbabilityMeasure νX] [IsProbabilityMeasure νY],
            IsLeftTruncSupport 0 10 24 νX νY →
              ∏ i : Fin n, jointCondPmf νX νY (samplePrefix S₀ n s i).1 (samplePrefix S₀ n s i).2 ≤
                ∏ i : Fin n,
                  jointCondPmf μXh μYh (samplePrefix S₀ n s i).1 (samplePrefix S₀ n s i).2)) ∧
      TendstoInDistribution
        (fun (n : ℕ) s ↦
          √(n : ℝ) • (empAtRiskVec 0 24 (samplePrefix S₀ n s) - atRiskVec 0 24 μX μY))
        atTop (id : EuclideanSpace ℝ (xSupport 0 24) → EuclideanSpace ℝ (xSupport 0 24))
        (fun _ ↦ P₀) (multivariateGaussian 0 (atRiskCovMatrix 0 24 μX μY)) ∧
      TendstoInDistribution
        (fun (n : ℕ) s ↦ √(n : ℝ) • (empHazardVec 0 24 (samplePrefix S₀ n s) - hazardVec 0 24 μX))
        atTop (id : EuclideanSpace ℝ (xSupport 0 24) → EuclideanSpace ℝ (xSupport 0 24))
        (fun _ ↦ P₀) (multivariateGaussian 0 (hazardCovMatrix 0 24 μX μY)) ∧
      TendstoInDistribution
        (fun (n : ℕ) s ↦
          √(n : ℝ) • (empRevHazardVec 0 10 (samplePrefix S₀ n s) - revHazardVec 0 10 μY))
        atTop (id : EuclideanSpace ℝ (ySupport 0 10) → EuclideanSpace ℝ (ySupport 0 10))
        (fun _ ↦ P₀) (multivariateGaussian 0 (revHazardCovMatrix 0 10 μX μY)) ∧
      TendstoInDistribution
        (fun (n : ℕ) s ↦
          √(n : ℝ) • (empSurvivalVec 0 24 (samplePrefix S₀ n s) - survVec 0 24 μX))
        atTop (id : EuclideanSpace ℝ (xSupport 0 24) → EuclideanSpace ℝ (xSupport 0 24))
        (fun _ ↦ P₀) (multivariateGaussian 0 (survCovMatrix 0 24 μX μY)) ∧
      TendstoInDistribution
        (fun (n : ℕ) s ↦
          √(n : ℝ) • (empCdfGVec 0 10 (samplePrefix S₀ n s) - cdfGVec 0 10 μY))
        atTop (id : EuclideanSpace ℝ (ySupport 0 10) → EuclideanSpace ℝ (ySupport 0 10))
        (fun _ ↦ P₀) (multivariateGaussian 0 (cdfGCovMatrix 0 10 μX μY)) ∧
      TendstoInDistribution (fun (n : ℕ) s ↦ truncTestStat 0 10 μX μY (samplePrefix S₀ n s))
        atTop (id : ℝ → ℝ) (fun _ ↦ P₀) (chiSquaredMeasure 9) ∧
      TendstoInDistribution (fun (n : ℕ) s ↦ unifTruncTestStat 0 10 (samplePrefix S₀ n s))
        atTop (id : ℝ → ℝ) (fun _ ↦ P₀) (chiSquaredMeasure 9) ∧
      Tendsto (fun (n : ℕ) ↦ P₀.real
        {s | unifTruncTestStat 0 10 (samplePrefix S₀ n s) ≤
            (chiSquaredMeasure 9).quantile ((1 / 20 : ℝ) / 2) ∨
          (chiSquaredMeasure 9).quantile (1 - (1 / 20 : ℝ) / 2) ≤
            unifTruncTestStat 0 10 (samplePrefix S₀ n s)}) atTop (𝓝 (1 / 20)) ∧
      (∀ x : xSupport 0 24, x.1 < 24 → Tendsto (fun (n : ℕ) ↦ P₀.real
        {s | hazardRate μX x.1 ∈ empHazardConfInterval (samplePrefix S₀ n s) x.1
          (stdNormalUpperQuantile ((1 / 20 : ℝ) / 2))}) atTop (𝓝 (19 / 20))) := by
  let μX : Measure ℕ := truncGeomMeasure 0 24 (1 / 5)
  let μY : Measure ℕ := discreteUnifMeasure 0 10
  let instX : IsProbabilityMeasure μX :=
    isProbabilityMeasure_truncGeomMeasure (by omega) (by norm_num) (by norm_num)
  let instY : IsProbabilityMeasure μY := isProbabilityMeasure_discreteUnifMeasure (by omega)
  let instChi : IsProbabilityMeasure (chiSquaredMeasure 9) :=
    isProbabilityMeasure_chiSquaredMeasure (by norm_num)
  have hsupp : IsLeftTruncSupport 0 10 24 μX μY :=
    isLeftTruncSupport_truncGeom_discreteUnif (by omega) (by omega) (by norm_num) (by norm_num)
  let _ : IsProbabilityMeasure (leftTruncLaw μX μY) := isProbabilityMeasure_leftTruncLaw hsupp
  let P₀ : Measure (ℕ → ℕ × ℕ) := Measure.infinitePi (fun _ : ℕ ↦ leftTruncLaw μX μY)
  let S₀ : ℕ → (ℕ → ℕ × ℕ) → ℕ × ℕ := fun i s ↦ s i
  have hindep : iIndepFun S₀ P₀ := iIndepFun_infinitePi (fun _ : ℕ ↦ measurable_id)
  have hlaw : ∀ i : ℕ, HasLaw (S₀ i) (leftTruncLaw μX μY) P₀ := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable,
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ leftTruncLaw μX μY) i⟩
  have hpmfX : ∀ x ∈ xSupport 0 24, 0 < pmfX μX x := fun x hx ↦ by
    rw [pmfX_truncGeomMeasure (by norm_num) (by norm_num),
      ite_eq_left_iff.mpr fun hnot ↦ absurd hx hnot]
    split_ifs <;> positivity
  have hpmfY : ∀ y ∈ ySupport 0 10, 0 < pmfY μY y := fun y hy ↦ by
    rw [pmfY_discreteUnifMeasure, ite_eq_left_iff.mpr fun hnot ↦ absurd hy hnot]; norm_num
  have h_ev_mle : ∀ᵐ s ∂P₀, ∀ᶠ n : ℕ in atTop,
      (∀ i : Fin n, samplePrefix S₀ n s i ∈ trapezoid 0 10 24) ∧
      (∀ u ∈ xSupport 0 24, 0 < empFStar (samplePrefix S₀ n s) u) ∧
      (∀ v ∈ ySupport 0 10, 0 < empGStar (samplePrefix S₀ n s) v) ∧
      (∀ k ∈ Finset.Ico 1 24, 0 < empJointAtRisk (samplePrefix S₀ n s) k (k + 1)) ∧
      (∃ (μXh μYh : Measure ℕ) (_ : IsProbabilityMeasure μXh) (_ : IsProbabilityMeasure μYh),
        IsLeftTruncSupport 0 10 24 μXh μYh ∧
        hazardVec 0 24 μXh = empHazardVec 0 24 (samplePrefix S₀ n s) ∧
        revHazardVec 0 10 μYh = empRevHazardVec 0 10 (samplePrefix S₀ n s) ∧
        ∀ (νX νY : Measure ℕ) [IsProbabilityMeasure νX] [IsProbabilityMeasure νY],
          IsLeftTruncSupport 0 10 24 νX νY →
            ∏ i : Fin n, jointCondPmf νX νY (samplePrefix S₀ n s i).1 (samplePrefix S₀ n s i).2 ≤
              ∏ i : Fin n,
                jointCondPmf μXh μYh (samplePrefix S₀ n s i).1 (samplePrefix S₀ n s i).2) := by
    filter_upwards [ae_eventually_mem_trapezoid_samplePrefix hsupp hlaw,
      ae_all_iff.mpr fun u : xSupport 0 24 ↦ ae_tendsto_empFStar hindep hlaw u.1,
      ae_all_iff.mpr fun v : ySupport 0 10 ↦ ae_tendsto_empGStar hindep hlaw v.1,
      ae_all_iff.mpr fun k : Finset.Ico 1 24 ↦
        ae_tendsto_empJointAtRisk hindep hlaw k.1 (k.1 + 1)] with s hs_trap hs_f hs_g hs_c
    filter_upwards [
      eventually_all.mpr fun u ↦ (hs_f u).eventually
        (lt_mem_nhds ((margXCondPmf_pos_iff hsupp u.2).mpr (hpmfX u.1 u.2))),
      eventually_all.mpr fun v ↦ (hs_g v).eventually
        (lt_mem_nhds ((margYCondPmf_pos_iff hsupp v.2).mpr (hpmfY v.1 v.2))),
      eventually_all.mpr fun k : Finset.Ico 1 24 ↦ by
        have hk := Finset.mem_Ico.mp k.2
        exact (hs_c k).eventually (lt_mem_nhds (jointAtRiskProb_succ_pos hsupp
          (mem_xSupport.mpr ⟨by omega, hk.2.le⟩) hk.2))] with n hn_f hn_g hn_c
    have hobs_n : ∀ i : Fin n, samplePrefix S₀ n s i ∈ trapezoid 0 10 24 :=
      fun i ↦ by rw [samplePrefix_apply]; exact hs_trap i.1
    have hf_n : ∀ u ∈ xSupport 0 24, 0 < empFStar (samplePrefix S₀ n s) u := fun u hu ↦ hn_f ⟨u, hu⟩
    have hg_n : ∀ v ∈ ySupport 0 10, 0 < empGStar (samplePrefix S₀ n s) v := fun v hv ↦ hn_g ⟨v, hv⟩
    have hov_n : ∀ k ∈ Finset.Ico 1 24, 0 < empJointAtRisk (samplePrefix S₀ n s) k (k + 1) :=
      fun k hk ↦ hn_c ⟨k, hk⟩
    rcases thm_mle_hazard_revHazard (by omega) (by omega) hobs_n hf_n hg_n hov_n with
      ⟨⟨hPXh, hPYh, hsupp_h, hhaz_h, hrev_h⟩, hmax⟩
    exact ⟨hobs_n, hf_n, hg_n, hov_n,
      empMeasureX 0 24 (samplePrefix S₀ n s), empMeasureY 0 10 (samplePrefix S₀ n s),
      hPXh, hPYh, hsupp_h, hhaz_h, hrev_h, fun νX νY _ _ hν ↦ (hmax νX νY hν).1⟩
  have h9 : ((yTestSupport 0 10).card : ℝ) = 9 := by simp
  have hchi : HasLaw (id : ℝ → ℝ) (chiSquaredMeasure ((yTestSupport 0 10).card : ℝ))
      (chiSquaredMeasure 9) := h9 ▸ ⟨aemeasurable_id, Measure.map_id⟩
  refine ⟨instX, instY, inferInstance, instChi, hsupp, hindep, hlaw, hpmfX, hpmfY, h_ev_mle,
    tendstoInDistribution_empAtRiskVec 0 24 hindep hlaw ⟨aemeasurable_id, Measure.map_id⟩,
    tendstoInDistribution_empHazardVec hsupp hindep hlaw ⟨aemeasurable_id, Measure.map_id⟩,
    tendstoInDistribution_empRevHazardVec hsupp hindep hlaw ⟨aemeasurable_id, Measure.map_id⟩,
    tendstoInDistribution_empSurvivalVec hsupp hindep hlaw ⟨aemeasurable_id, Measure.map_id⟩,
    tendstoInDistribution_empCdfGVec hsupp hindep hlaw ⟨aemeasurable_id, Measure.map_id⟩,
    tendstoInDistribution_truncTestStat hsupp
      (fun y hy ↦ hpmfY y (yTestSupport_subset_ySupport 0 10 hy)) hindep hlaw hchi,
    tendstoInDistribution_unifTruncTestStat hsupp hindep hlaw hchi,
    by simpa only [h9] using tendsto_prob_unifTruncTestStat_twoSided_reject hsupp (by omega)
        hindep hlaw (α := 1 / 20) (by norm_num) (by norm_num), fun x hx ↦ ?_⟩
  simpa only [show (1 : ℝ) - 1 / 20 = 19 / 20 by norm_num] using
    tendsto_prob_mem_empHazardConfInterval hsupp hindep hlaw x hx (hpmfX x.1 x.2)
      (α := 1 / 20) (by norm_num) (by norm_num)

end Papers.arxiv_2108_04854
