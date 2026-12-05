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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2108_04854.Covariance
public import Papers.arxiv_2108_04854.Defs
public import Papers.arxiv_2108_04854.Estimators
import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Probability.Distributions.Gaussian.Real
import Papers.arxiv_2108_04854.AtRiskAsymptotics
import Papers.arxiv_2108_04854.ConditionalLaw
import Papers.arxiv_2108_04854.HazardAsymptotics
import Papers.arxiv_2108_04854.Recovery

/-!
# Discrete Random Left-Truncation: Survival and Truncation CDF Asymptotic Normality

Strong and weak consistency, log-survival delta-method linearization, and asymptotic multivariate
normality of the product-limit survival estimator `\hat{\mathbf{S}}_n` and truncation distribution
estimator `\hat{\mathbf{G}}_n` under discrete random left-truncation, together with a concrete
genuine-carrier counterexample refuting the inclusive diagonal printed in the log-reverse-hazard
Jacobian matrix, proved under standard Lean axioms.

## Main declarations

- **Consistency and log-survival linearization**: `ae_tendsto_empSurvival`, `ae_tendsto_empCdfF`,
  `ae_tendsto_empSurvivalVec`, `tendstoInMeasure_empSurvivalVec`, `ae_tendsto_empCdfG`,
  `ae_tendsto_empCdfGVec`, `tendstoInMeasure_empCdfGVec`, `log_empSurvival_sub_log_survX`,
  `tendstoInMeasure_sqrt_log_empSurvival_linear_rem`.
- **Asymptotic multivariate normality**: `tendstoInDistribution_empSurvivalVec`,
  `tendstoInDistribution_empCdfGVec`.
- **Inclusive-diagonal counterexample**: `inclusiveCdfGLogJacobian`, `inclusiveCdfGCovMatrix`,
  `not_tendstoInDistribution_empCdfGVec_inclusive_unif`,
  `counterexample_thm_Gn_inclusive_diagonal`.

## Source correspondence

- `arXiv:2108.04854`, Section 3.2 (``, ``, ``):
  asymptotic multivariate normality of `\hat{\mathbf{S}}_n` (Theorem 3.3) and `\hat{\mathbf{G}}_n`
  (Theorem 3.4).
- `arXiv:2108.04854`, Appendix B.6 (``) and Appendix B.7: log-survival
  algebraic decomposition, stochastic linearization remainder `o_p(1)`, and multivariate delta
  method proofs of Theorems 3.3 and 3.4.

## Formalization Notes

In `arXiv:2108.04854`, Theorem 3.4 (``, `main.tex:1150-1155`), the matrix
`\mathbf{M}` is printed with nonzero diagonal entries `-[1 - \beta(y)]⁻¹` (`y \le k`) instead of
strict upper-triangular entries (`y < k`). Because `\hat{G}_n(\Delta + m) = 1 = G(\Delta + m)`
identically for every sample, the top coordinate of `\sqrt{n}(\hat{\mathbf{G}}_n - \mathbf{G})` is
identically zero, whereas the inclusive matrix gives strictly positive `(2, 2)` variance on
`discreteUnifMeasure 0 2`; see `counterexample_thm_Gn_inclusive_diagonal` and
`README.md#formalization-notes`.
-/

public section

open scoped ENNReal NNReal RealInnerProductSpace
open Filter MeasureTheory ProbabilityTheory Set Topology

namespace Papers.arxiv_2108_04854

/-! ### Private Euclidean product-map and index-bijection helpers -/

private noncomputable def coordCLM {ι : Type*} (k : ι) : EuclideanSpace ℝ ι →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) k).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).toContinuousLinearMap

private lemma coordCLM_apply {ι : Type*} (k : ι) (v : EuclideanSpace ℝ ι) :
    coordCLM k v = v k := rfl

private lemma ae_tendsto_toLp {ι Ω : Type*} [Countable ι] [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ι → ℝ} {g : ι → ℝ}
    (h : ∀ i, ∀ᵐ s ∂P, Tendsto (fun n ↦ f n s i) atTop (𝓝 (g i))) :
    ∀ᵐ s ∂P, Tendsto (fun n ↦ WithLp.toLp 2 (f n s)) atTop (𝓝 (WithLp.toLp 2 g)) := by
  filter_upwards [ae_all_iff.mpr h] with s hs
  exact ((PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).tendsto _).comp (tendsto_pi_nhds.mpr hs)

private lemma tendsto_prod_finset {α β : Type*} (s : Finset α) {f : α → β → ℝ} {g : α → ℝ}
    {l : Filter β} (h : ∀ a ∈ s, Tendsto (f a) l (𝓝 (g a))) :
    Tendsto (fun b ↦ ∏ a ∈ s, f a b) l (𝓝 (∏ a ∈ s, g a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih fun k hk ↦ h k (Finset.mem_insert_of_mem hk))

private lemma continuous_prod_finset {α X : Type*} [TopologicalSpace X] (s : Finset α)
    {f : α → X → ℝ} (h : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun x ↦ ∏ a ∈ s, f a x) :=
  continuous_iff_continuousAt.mpr fun _ ↦
    tendsto_prod_finset s fun a ha ↦ (h a ha).continuousAt

private lemma tendstoInMeasure_add_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f₁ f₂ : ℕ → Ω → ℝ} (h₁ : TendstoInMeasure P f₁ atTop 0)
    (h₂ : TendstoInMeasure P f₂ atTop 0) :
    TendstoInMeasure P (fun n s ↦ f₁ n s + f₂ n s) atTop 0 := by
  rw [tendstoInMeasure_iff_norm] at h₁ h₂ ⊢
  intro ε hε
  have hsub (n : ℕ) :
      {s | ε ≤ ‖(f₁ n s + f₂ n s) - (0 : Ω → ℝ) s‖} ⊆
        {s | ε / 2 ≤ ‖f₁ n s - (0 : Ω → ℝ) s‖} ∪ {s | ε / 2 ≤ ‖f₂ n s - (0 : Ω → ℝ) s‖} := by
    intro s hs
    simp only [Pi.zero_apply, sub_zero, Set.mem_ofPred_eq, Set.mem_union] at hs ⊢
    by_contra! hlt; linarith [norm_add_le (f₁ n s) (f₂ n s), hlt.1, hlt.2]
  have hsum : Tendsto
      (fun n ↦ P {s | ε / 2 ≤ ‖f₁ n s - (0 : Ω → ℝ) s‖} +
        P {s | ε / 2 ≤ ‖f₂ n s - (0 : Ω → ℝ) s‖}) atTop (𝓝 0) := by
    simpa using (h₁ (ε / 2) (half_pos hε)).add (h₂ (ε / 2) (half_pos hε))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ bot_le)
    fun n ↦ (measure_mono (hsub n)).trans (measure_union_le _ _)

private lemma image_val_xSupport_le {Δ ω : ℕ} (x : xSupport Δ ω) :
    ((Finset.univ : Finset (xSupport Δ ω)).filter (fun k ↦ k.1 ≤ x.1)).image Subtype.val =
      Finset.Icc (Δ + 1) x.1 := by
  ext z
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc]
  refine ⟨fun ⟨k, hk, hkz⟩ ↦ ⟨hkz ▸ (mem_xSupport.mp k.2).1, hkz ▸ hk⟩, fun ⟨hz₁, hz₂⟩ ↦ ?_⟩
  exact ⟨⟨z, mem_xSupport.mpr ⟨hz₁, hz₂.trans (mem_xSupport.mp x.2).2⟩⟩, hz₂, rfl⟩

private lemma prod_xSupport_le_eq_prod_Icc {Δ ω : ℕ} (x : xSupport Δ ω) (f : ℕ → ℝ) :
    (∏ k ∈ (Finset.univ : Finset (xSupport Δ ω)).filter (fun k ↦ k.1 ≤ x.1), f k.1) =
      ∏ k ∈ Finset.Icc (Δ + 1) x.1, f k := by
  rw [← image_val_xSupport_le x, Finset.prod_image fun _ _ _ _ hEq ↦ Subtype.ext hEq]

private lemma sum_xSupport_le_eq_sum_Icc {Δ ω : ℕ} (x : xSupport Δ ω) (f : ℕ → ℝ) :
    (∑ k ∈ (Finset.univ : Finset (xSupport Δ ω)).filter (fun k ↦ k.1 ≤ x.1), f k.1) =
      ∑ k ∈ Finset.Icc (Δ + 1) x.1, f k := by
  rw [← image_val_xSupport_le x, Finset.sum_image fun _ _ _ _ hEq ↦ Subtype.ext hEq]

private lemma prod_ySupport_gt_eq_prod_Ioc {Δ m : ℕ} (y : ySupport Δ m) (f : ℕ → ℝ) :
    (∏ k ∈ (Finset.univ : Finset (ySupport Δ m)).filter (fun k ↦ y.1 < k.1), f k.1) =
      ∏ k ∈ Finset.Ioc y.1 (Δ + m), f k := by
  refine Finset.prod_bij (fun k _ ↦ k.1) (fun k hk ↦ ?_) (fun _ _ _ _ hEq ↦ Subtype.ext hEq)
    (fun z hz ↦ ?_) (fun _ _ ↦ rfl)
  · exact Finset.mem_Ioc.mpr ⟨(Finset.mem_filter.mp hk).2, (mem_ySupport.mp k.2).2⟩
  · rcases Finset.mem_Ioc.mp hz with ⟨hz₁, hz₂⟩
    have hy₁ := (mem_ySupport.mp y.2).1
    exact ⟨⟨z, mem_ySupport.mpr ⟨by omega, hz₂⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz₁⟩, rfl⟩

private noncomputable def finsetProdMap {ι : Type*} (A : ι → Finset ι)
    (v : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i : ι ↦ ∏ k ∈ A i, (1 - v k)

private noncomputable def finsetProdJacobian {ι : Type*} [DecidableEq ι]
    (A : ι → Finset ι) (θ : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  Matrix.of fun i k ↦ if k ∈ A i then -(∏ j ∈ (A i).erase k, (1 - θ j)) else 0

private lemma continuous_finsetProdMap {ι : Type*} (A : ι → Finset ι) :
    Continuous (finsetProdMap A) := by
  refine (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  exact continuous_prod_finset (A i) fun k _ ↦
    continuous_const.sub ((continuous_apply k).comp (PiLp.continuous_ofLp 2 _))

private lemma hasFDerivAt_finsetProdMap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → Finset ι) (θ : EuclideanSpace ℝ ι) :
    HasFDerivAt (finsetProdMap A)
      (LinearMap.toContinuousLinearMap (finsetProdJacobian A θ).toEuclideanLin) θ := by
  have hcoord (i : ι) :
      HasFDerivAt (fun v : EuclideanSpace ℝ ι ↦ ∏ k ∈ A i, (1 - v k))
        (∑ k ∈ A i, (∏ j ∈ (A i).erase k, (1 - θ j)) • (-coordCLM k)) θ := by
    refine HasFDerivAt.finsetProd fun k _ ↦ ?_
    have h1 := (hasFDerivAt_const (1 : ℝ) θ).sub (coordCLM k).hasFDerivAt
    rwa [zero_sub] at h1
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)
  have hcomp := e.symm.toContinuousLinearMap.hasFDerivAt.comp θ (hasFDerivAt_pi.mpr hcoord)
  have heq :
      e.symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i ↦
          ∑ k ∈ A i, (∏ j ∈ (A i).erase k, (1 - θ j)) • (-coordCLM k)) =
        LinearMap.toContinuousLinearMap (finsetProdJacobian A θ).toEuclideanLin := by
    ext v i
    simp only [smul_neg, Finset.sum_neg_distrib, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_pi', neg_apply, sum_apply, smul_apply, smul_eq_mul,
      ContinuousLinearEquiv.coe_coe, e, PiLp.continuousLinearEquiv_symm_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
      Matrix.mulVec, dotProduct, finsetProdJacobian, Matrix.of_apply]
    simp_rw [coordCLM_apply, ← Finset.sum_neg_distrib, ← neg_mul, ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k; simp
  rwa [heq] at hcomp

/-! ### Strong and weak consistency and log-survival linearization (``) -/

section ConsistencyAndLogSurvival

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Δ m ω : ℕ} {μX μY : Measure ℕ} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
  {S : ℕ → Ω → ℕ × ℕ}

/-- Almost-sure convergence of `\hat{S}_n(x)` to `S(x)` for `x \le \omega`. -/
theorem ae_tendsto_empSurvival (h : IsLeftTruncSupport Δ m ω μX μY)
    (hindep : iIndepFun S P) (hlaw : ∀ i, HasLaw (S i) (leftTruncLaw μX μY) P)
    {x : ℕ} (hx : x ≤ ω) :
    ∀ᵐ s ∂P, Tendsto (fun n ↦ empSurvival Δ (samplePrefix S n s) x) atTop (𝓝 (survX μX x)) := by
  have hall : ∀ᵐ s ∂P, ∀ k ∈ Finset.Icc (Δ + 1) x,
      Tendsto (fun n ↦ empHazard (samplePrefix S n s) k) atTop (𝓝 (hazardRate μX k)) := by
    rw [Finset.eventually_all]; intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk₁, hk₂⟩
    exact ae_tendsto_empHazard h hindep hlaw (mem_xSupport.mpr ⟨hk₁, hk₂.trans hx⟩)
  filter_upwards [hall] with s hs
  rw [survX_eq_prod_one_sub_hazardRate h hx]; simp_rw [empSurvival_def]
  exact tendsto_prod_finset (Finset.Icc (Δ + 1) x) fun k hk ↦ tendsto_const_nhds.sub (hs k hk)

/-- Almost-sure convergence of `\hat{F}_n(x)` to `F(x)` for `x \le \omega`. -/
theorem ae_tendsto_empCdfF (h : IsLeftTruncSupport Δ m ω μX μY)
    (hindep : iIndepFun S P) (hlaw : ∀ i, HasLaw (S i) (leftTruncLaw μX μY) P)
    {x : ℕ} (hx : x ≤ ω) :
    ∀ᵐ s ∂P, Tendsto (fun n ↦ empCdfF Δ (samplePrefix S n s) x) atTop (𝓝 (cdfX μX x)) := by
  filter_upwards [ae_tendsto_empSurvival h hindep hlaw hx] with s hs
  rw [cdfX_eq_one_sub_survX μX x]; simp_rw [empCdfF_def]
  exact tendsto_const_nhds.sub hs

/-- Almost-sure convergence of `\hat{\mathbf{S}}_n` to `\mathbf{S}`. -/
theorem ae_tendsto_empSurvivalVec (h : IsLeftTruncSupport Δ m ω μX μY)
    (hindep : iIndepFun S P) (hlaw : ∀ i, HasLaw (S i) (leftTruncLaw μX μY) P) :
    ∀ᵐ s ∂P, Tendsto (fun n ↦ empSurvivalVec Δ ω (samplePrefix S n s))
      atTop (𝓝 (survVec Δ ω μX)) := by
  simp_rw [empSurvivalVec_def, survVec_def]
  exact ae_tendsto_toLp fun x ↦ ae_tendsto_empSurvival h hindep hlaw (mem_xSupport.mp x.2).2

/-- Convergence in probability `\hat{\mathbf{S}}_n \xrightarrow{\mathcal{P}} \mathbf{S}`. -/
theorem tendstoInMeasure_empSurvivalVec (h : IsLeftTruncSupport Δ m ω μX μY)
    (hindep : iIndepFun S P) (hlaw : ∀ i, HasLaw (S i) (leftTruncLaw μX μY) P) :
    TendstoInMeasure P (fun n s ↦ empSurvivalVec Δ ω (samplePrefix S n s))
      atTop (fun _ ↦ survVec Δ ω μX) :=
  tendstoInMeasure_of_tendsto_ae
    (fun n ↦
      (aemeasurable_empSurvivalVec (fun i ↦ (hlaw i).aemeasurable) Δ ω n).aestronglyMeasurable)
    (ae_tendsto_empSurvivalVec h hindep hlaw)

/-- Almost-sure convergence of `\hat{G}_n(y)` to `G(y)` on `{\Delta + 1, ..., \Delta + m}`. -/
theorem ae_tendsto_empCdfG (h : IsLeftTruncSupport Δ m ω μX μY)
    (hindep : iIndepFun S P) (hlaw : ∀ i, HasLaw (S i) (leftTruncLaw μX μY) P)
    {y : ℕ} (hy₁ : Δ + 1 ≤ y) (hy₂ : y ≤ Δ + m) :
    ∀ᵐ s ∂P, Tendsto (fun n ↦ empCdfG Δ m (samplePrefix S n s) y) atTop (𝓝 (cdfY μY y)) := by
  have hall : ∀ᵐ s ∂P, ∀ k ∈ Finset.Ioc y (Δ + m),
      Tendsto (fun n ↦ empRevHazard (samplePrefix S n s) k) atTop (𝓝 (revHazardRate μY k)) := by
    rw [Finset.eventually_all]; intro k hk
    rcases Finset.mem_Ioc.mp hk with ⟨hk₁, hk₂⟩
    exact ae_tendsto_empRevHazard h hindep hlaw (mem_ySupport.mpr ⟨by omega, hk₂⟩)
  filter_upwards [hall] with s hs
  rw [cdfY_eq_prod_one_sub_revHazardRate h hy₁ hy₂]; simp_rw [empCdfG_def]
  exact tendsto_prod_finset (Finset.Ioc y (Δ + m)) fun k hk ↦ tendsto_const_nhds.sub (hs k hk)

/-- Almost-sure convergence of `\hat{\mathbf{G}}_n` to `\mathbf{G}`. -/
theorem ae_tendsto_empCdfGVec (h : IsLeftTruncSupport Δ m ω μX μY)
    (hindep : iIndepFun S P) (hlaw : ∀ i, HasLaw (S i) (leftTruncLaw μX μY) P) :
    ∀ᵐ s ∂P, Tendsto (fun n ↦ empCdfGVec Δ m (samplePrefix S n s))
      atTop (𝓝 (cdfGVec Δ m μY)) := by
  simp_rw [empCdfGVec_def, cdfGVec_def]
  exact ae_tendsto_toLp fun y ↦
    ae_tendsto_empCdfG h hindep hlaw (mem_ySupport.mp y.2).1 (mem_ySupport.mp y.2).2

/-- Convergence in probability `\hat{\mathbf{G}}_n \xrightarrow{\mathcal{P}} \mathbf{G}`. -/
theorem tendstoInMeasure_empCdfGVec (h : IsLeftTruncSupport Δ m ω μX μY)
    (hindep : iIndepFun S P) (hlaw : ∀ i, HasLaw (S i) (leftTruncLaw μX μY) P) :
    TendstoInMeasure P (fun n s ↦ empCdfGVec Δ m (samplePrefix S n s))
      atTop (fun _ ↦ cdfGVec Δ m μY) :=
  tendstoInMeasure_of_tendsto_ae
    (fun n ↦
      (aemeasurable_empCdfGVec (fun i ↦ (hlaw i).aemeasurable) Δ m n).aestronglyMeasurable)
    (ae_tendsto_empCdfGVec h hindep hlaw)

omit [IsProbabilityMeasure μY] in
/-- Exact finite-sample log-survival difference identity `\ln \hat{S}_n(x) - \ln S(x) =
\sum_{k = \Delta + 1}^x \ln(1 - (\hat{\lambda}_n(k) - \lambda(k)) / (1 - \lambda(k)))` whenever
`x < \omega` and `\hat{\lambda}_n(k) < 1` on `{\Delta + 1, ..., x}`. -/
theorem log_empSurvival_sub_log_survX (h : IsLeftTruncSupport Δ m ω μX μY)
    {n x : ℕ} {obs : Fin n → ℕ × ℕ} (hx : x < ω)
    (hobs : ∀ k ∈ Finset.Icc (Δ + 1) x, empHazard obs k < 1) :
    Real.log (empSurvival Δ obs x) - Real.log (survX μX x) =
      ∑ k ∈ Finset.Icc (Δ + 1) x,
        Real.log (1 - (empHazard obs k - hazardRate μX k) / (1 - hazardRate μX k)) := by
  rw [empSurvival_def, survX_eq_prod_one_sub_hazardRate h hx.le,
    Real.log_prod (fun k hk ↦ (sub_pos.mpr (hobs k hk)).ne'),
    Real.log_prod (fun k hk ↦
      (one_sub_hazardRate_pos h ((Finset.mem_Icc.mp hk).2.trans_lt hx)).ne'),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have h1 : 0 < 1 - empHazard obs k := sub_pos.mpr (hobs k hk)
  have h2 : 0 < 1 - hazardRate μX k :=
    one_sub_hazardRate_pos h ((Finset.mem_Icc.mp hk).2.trans_lt hx)
  rw [← Real.log_div h1.ne' h2.ne']
  congr 1; field_simp [h2.ne']; ring

/-- Convergence in probability to `0` of the log-survival Taylor remainder
`\sqrt{n}(\ln \hat{S}_n(x) - \ln S(x)) - \sqrt{n}(- \sum_{k = \Delta + 1}^x
(\hat{\lambda}_n(k) - \lambda(k)) / (1 - \lambda(k)))` for `x < \omega`. -/
theorem tendstoInMeasure_sqrt_log_empSurvival_linear_rem (h : IsLeftTruncSupport Δ m ω μX μY)
    (hindep : iIndepFun S P) (hlaw : ∀ i, HasLaw (S i) (leftTruncLaw μX μY) P)
    (x : xSupport Δ ω) (hx : x.1 < ω) :
    TendstoInMeasure P
      (fun (n : ℕ) s ↦
        √(n : ℝ) * (Real.log (empSurvival Δ (samplePrefix S n s) x.1) - Real.log (survX μX x.1)) -
          √(n : ℝ) *
            (-∑ k ∈ Finset.Icc (Δ + 1) x.1,
              (empHazard (samplePrefix S n s) k - hazardRate μX k) / (1 - hazardRate μX k)))
      atTop 0 := by
  let A : Finset (xSupport Δ ω) := Finset.univ.filter fun k ↦ k.1 ≤ x.1
  let g : EuclideanSpace ℝ (xSupport Δ ω) → ℝ := fun v ↦ ∑ k ∈ A, Real.log (1 - v k)
  let g' : EuclideanSpace ℝ (xSupport Δ ω) →L[ℝ] ℝ :=
    ∑ k ∈ A, (-(1 - hazardRate μX k.1)⁻¹) • coordCLM k
  have hg_fderiv : HasFDerivAt g g' (hazardVec Δ ω μX) := by
    rw [show g = ∑ k ∈ A, fun v : EuclideanSpace ℝ (xSupport Δ ω) ↦ Real.log (1 - v k)
      by ext v; simp [g]]
    refine HasFDerivAt.sum fun k hk ↦ ?_
    have hk_lt : k.1 < ω := (Finset.mem_filter.mp hk).2.trans_lt hx
    have hlog : HasDerivAt Real.log (1 - hazardRate μX k.1)⁻¹ (1 - (hazardVec Δ ω μX) k) := by
      simpa using Real.hasDerivAt_log (one_sub_hazardRate_pos h hk_lt).ne'
    have hsub : HasFDerivAt (fun v : EuclideanSpace ℝ (xSupport Δ ω) ↦ 1 - v k)
        (-coordCLM k) (hazardVec Δ ω μX) := by
      have h1 := (hasFDerivAt_const (1 : ℝ) (hazardVec Δ ω μX)).sub (coordCLM k).hasFDerivAt
      rwa [zero_sub] at h1
    have hcomp := hlog.comp_hasFDerivAt (hazardVec Δ ω μX) hsub
    rwa [smul_neg, ← neg_smul] at hcomp
  let P₀ : Measure (EuclideanSpace ℝ (xSupport Δ ω)) :=
    multivariateGaussian 0 (hazardCovMatrix Δ ω μX μY)
  have hZ₀ :
      HasLaw (id : EuclideanSpace ℝ (xSupport Δ ω) → EuclideanSpace ℝ (xSupport Δ ω))
        (multivariateGaussian 0 (hazardCovMatrix Δ ω μX μY)) P₀ :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hraw := tendstoInDistribution_rawEmpHazardVec h hindep hlaw hZ₀
  let rem₁ : ℕ → Ω → ℝ := fun n s ↦
    √(n : ℝ) * (g (rawEmpHazardVec Δ ω (samplePrefix S n s)) - g (hazardVec Δ ω μX)) -
      g' (√(n : ℝ) • (rawEmpHazardVec Δ ω (samplePrefix S n s) - hazardVec Δ ω μX))
  have hrem₁ : TendstoInMeasure P rem₁ atTop 0 := by
    rw [tendstoInMeasure_iff_norm]; intro ε hε
    have hreal := tendsto_measureReal_norm_smul_sub_fderiv_ge
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) hraw hg_fderiv hε
    have heq (n : ℕ) :
        P {s | ε ≤ ‖rem₁ n s - (0 : Ω → ℝ) s‖} =
          ENNReal.ofReal (P.real
            {s | ε ≤ ‖√(n : ℝ) •
              (g (rawEmpHazardVec Δ ω (samplePrefix S n s)) - g (hazardVec Δ ω μX)) -
                g' (√(n : ℝ) •
                  (rawEmpHazardVec Δ ω (samplePrefix S n s) - hazardVec Δ ω μX))‖}) := by
      rw [ofReal_measureReal]; congr 1; ext s; simp [rem₁]
    simp_rw [heq]; rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp hreal
  let rem₂ : ℕ → Ω → ℝ := fun n s ↦
    (√(n : ℝ) * (Real.log (empSurvival Δ (samplePrefix S n s) x.1) - Real.log (survX μX x.1)) -
      √(n : ℝ) *
        (-∑ k ∈ Finset.Icc (Δ + 1) x.1,
          (empHazard (samplePrefix S n s) k - hazardRate μX k) / (1 - hazardRate μX k))) -
      rem₁ n s
  have hS_meas : ∀ i, AEMeasurable (S i) P := fun i ↦ (hlaw i).aemeasurable
  have hrem₂_meas (n : ℕ) : AEStronglyMeasurable (rem₂ n) P := by
    have h1 := ((Real.measurable_log.comp_aemeasurable
      (aemeasurable_empSurvival hS_meas Δ n x.1)).sub_const (Real.log (survX μX x.1))).const_mul
        (√(n : ℝ))
    have h2 := (Finset.aemeasurable_fun_sum (Finset.Icc (Δ + 1) x.1) fun k _ ↦
      ((aemeasurable_empHazard hS_meas n k).sub_const (hazardRate μX k)).div_const
        (1 - hazardRate μX k)).neg.const_mul (√(n : ℝ))
    have h3 : AEMeasurable (rem₁ n) P := by
      refine (((Finset.aemeasurable_fun_sum A fun k _ ↦ ?_).sub_const _).const_mul _).sub ?_
      · simp_rw [rawEmpHazardVec_apply]
        exact Real.measurable_log.comp_aemeasurable
          (aemeasurable_const.sub (aemeasurable_empHazard hS_meas n k.1))
      · exact g'.measurable.comp_aemeasurable
          ((measurable_const_smul (√(n : ℝ))).comp_aemeasurable
            ((aemeasurable_rawEmpHazardVec hS_meas Δ ω n).sub_const _))
    exact ((h1.sub h2).sub h3).aestronglyMeasurable
  have hrem₂_ae : ∀ᵐ s ∂P, Tendsto (fun n ↦ rem₂ n s) atTop (𝓝 0) := by
    have hall : ∀ᵐ s ∂P, ∀ k ∈ Finset.Icc (Δ + 1) x.1,
        Tendsto (fun n ↦ empHazard (samplePrefix S n s) k) atTop (𝓝 (hazardRate μX k)) := by
      rw [Finset.eventually_all]; intro k hk
      rcases Finset.mem_Icc.mp hk with ⟨hk₁, hk₂⟩
      exact ae_tendsto_empHazard h hindep hlaw
        (mem_xSupport.mpr ⟨hk₁, hk₂.trans (mem_xSupport.mp x.2).2⟩)
    filter_upwards [hall] with s hs
    have hev : ∀ᶠ n in atTop, ∀ k ∈ Finset.Icc (Δ + 1) x.1,
        empHazard (samplePrefix S n s) k < 1 := by
      rw [Finset.eventually_all]; intro k hk
      exact (hs k hk).eventually
        (gt_mem_nhds (hazardRate_lt_one h ((Finset.mem_Icc.mp hk).2.trans_lt hx)))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with n hn
    have hg_emp : g (rawEmpHazardVec Δ ω (samplePrefix S n s)) =
        Real.log (empSurvival Δ (samplePrefix S n s) x.1) := by
      dsimp [g, A]
      rw [empSurvival_def, Real.log_prod (fun k hk ↦ (sub_pos.mpr (hn k hk)).ne')]
      simpa using sum_xSupport_le_eq_sum_Icc x
        (fun k ↦ Real.log (1 - empHazard (samplePrefix S n s) k))
    have hg_pop : g (hazardVec Δ ω μX) = Real.log (survX μX x.1) := by
      dsimp [g, A]
      rw [survX_eq_prod_one_sub_hazardRate h hx.le, Real.log_prod (fun k hk ↦
        (one_sub_hazardRate_pos h ((Finset.mem_Icc.mp hk).2.trans_lt hx)).ne')]
      simpa using sum_xSupport_le_eq_sum_Icc x (fun k ↦ Real.log (1 - hazardRate μX k))
    have hg_lin :
        g' (√(n : ℝ) • (rawEmpHazardVec Δ ω (samplePrefix S n s) - hazardVec Δ ω μX)) =
          √(n : ℝ) *
            (-∑ k ∈ Finset.Icc (Δ + 1) x.1,
              (empHazard (samplePrefix S n s) k - hazardRate μX k) / (1 - hazardRate μX k)) := by
      rw [map_smul, smul_eq_mul]; congr 1
      simp only [g', sum_apply, smul_apply, smul_eq_mul, coordCLM_apply]
      have hsub_apply (k : xSupport Δ ω) :
          (rawEmpHazardVec Δ ω (samplePrefix S n s) - hazardVec Δ ω μX) k =
            empHazard (samplePrefix S n s) k.1 - hazardRate μX k.1 := by simp
      simp_rw [hsub_apply, neg_mul, Finset.sum_neg_distrib]; congr 1
      rw [← sum_xSupport_le_eq_sum_Icc x (fun k ↦
        (empHazard (samplePrefix S n s) k - hazardRate μX k) / (1 - hazardRate μX k))]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    dsimp [rem₂, rem₁]; rw [hg_emp, hg_pop, hg_lin]; ring
  simpa only [rem₂, sub_add_cancel] using
    tendstoInMeasure_add_zero (tendstoInMeasure_of_tendsto_ae hrem₂_meas hrem₂_ae) hrem₁

end ConsistencyAndLogSurvival

/-! ### Asymptotic normality of `\hat{\mathbf{S}}_n` (Theorem 3.3, ``) -/

section SurvivalAsymptoticNormality

variable {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {Δ m ω : ℕ} {μX μY : Measure ℕ} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
  {S : ℕ → Ω → ℕ × ℕ}

omit [IsProbabilityMeasure μY] in
private lemma survJacobian_eq_off_top (h : IsLeftTruncSupport Δ m ω μX μY)
    (x k : xSupport Δ ω) (hk : k.1 < ω) :
    finsetProdJacobian (fun z : xSupport Δ ω ↦ Finset.univ.filter fun j ↦ j.1 ≤ z.1)
        (hazardVec Δ ω μX) x k =
      (survDiagMatrix Δ ω μX * survLogJacobian Δ ω μX) x k := by
  let A : xSupport Δ ω → Finset (xSupport Δ ω) := fun z ↦ Finset.univ.filter fun j ↦ j.1 ≤ z.1
  have hdiag : (survDiagMatrix Δ ω μX * survLogJacobian Δ ω μX) x k =
      survX μX x.1 * survLogJacobian Δ ω μX x k := by
    rw [Matrix.mul_apply, Finset.sum_eq_single x
      (fun j _ hjx ↦ by simp [survDiagMatrix_apply, hjx.symm]) (by simp)]
    simp [survDiagMatrix_apply]
  rw [hdiag, survLogJacobian_apply]
  change (if k ∈ A x then -(∏ j ∈ (A x).erase k, (1 - hazardVec Δ ω μX j)) else 0) = _
  split_ifs with h1 h2 h3
  · by_cases hxω : x.1 = ω
    · have htop_mem : (⟨ω, mem_xSupport.mpr ⟨h.add_one_le_omega, le_rfl⟩⟩ : xSupport Δ ω) ∈
          (A x).erase k := by
        refine Finset.mem_erase.mpr ⟨fun hEq ↦ hk.ne (congrArg Subtype.val hEq).symm, ?_⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hxω]⟩
      have hzero : ∏ j ∈ (A x).erase k, (1 - hazardVec Δ ω μX j) = 0 :=
        Finset.prod_eq_zero htop_mem (by simp [hazardRate_top h])
      rw [hzero, hxω, survX_top h, neg_zero, zero_mul]
    · have hx_lt : x.1 < ω := lt_of_le_of_ne (mem_xSupport.mp x.2).2 hxω
      have hmul := Finset.mul_prod_erase (A x) (fun j ↦ 1 - hazardVec Δ ω μX j) h1
      have hprod : ∏ j ∈ A x, (1 - hazardVec Δ ω μX j) = survX μX x.1 := by
        rw [survX_eq_prod_one_sub_hazardRate h hx_lt.le]
        simpa [A] using prod_xSupport_le_eq_prod_Icc x (fun j ↦ 1 - hazardRate μX j)
      rw [hprod, hazardVec_apply] at hmul
      have hpos : 1 - hazardRate μX k.1 ≠ 0 := (one_sub_hazardRate_pos h hk).ne'
      have herase : ∏ j ∈ (A x).erase k, (1 - hazardVec Δ ω μX j) =
          survX μX x.1 * (1 - hazardRate μX k.1)⁻¹ := by field_simp [hpos]; linarith
      rw [herase]; ring
  · exact absurd ⟨(Finset.mem_filter.mp h1).2, hk⟩ h2
  · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h3.1⟩) h1
  · ring

omit [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] in
private lemma cov_eq_survCovMatrix_of_eq_off_top {D : Matrix (xSupport Δ ω) (xSupport Δ ω) ℝ}
    (hD : ∀ x k : xSupport Δ ω, k.1 < ω →
      D x k = (survDiagMatrix Δ ω μX * survLogJacobian Δ ω μX) x k) :
    D * hazardCovMatrix Δ ω μX μY * D.transpose = survCovMatrix Δ ω μX μY := by
  have hmul : D * hazardCovMatrix Δ ω μX μY =
      (survDiagMatrix Δ ω μX * survLogJacobian Δ ω μX) * hazardCovMatrix Δ ω μX μY := by
    ext x k; rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hjk : j = k
    · subst hjk
      by_cases hjω : j.1 = ω
      · simp [hazardCovMatrix_apply, hjω]
      · rw [hD x j (lt_of_le_of_ne (mem_xSupport.mp j.2).2 hjω)]
    · simp [hazardCovMatrix_apply, hjk]
  ext x y; rw [survCovMatrix_def, Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [congr_fun (congr_fun hmul x) k]
  by_cases hkω : k.1 = ω
  · have hzero : ((survDiagMatrix Δ ω μX * survLogJacobian Δ ω μX) *
        hazardCovMatrix Δ ω μX μY) x k = 0 := by
      rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hjk : j = k <;> simp_all [hazardCovMatrix_apply]
    rw [hzero, zero_mul, zero_mul]
  · rw [Matrix.transpose_apply, Matrix.transpose_apply,
      hD y k (lt_of_le_of_ne (mem_xSupport.mp k.2).2 hkω)]

/-- Asymptotic multivariate normality `\sqrt{n}(\hat{\mathbf{S}}_n - \mathbf{S})
\xrightarrow{\mathcal{L}} N(\mathbf{0},
\mathbf{R}\mathbf{K}\bm{\Sigma}_f[\mathbf{R}\mathbf{K}]^\top)` of the product-limit survival
estimator vector. -/
theorem tendstoInDistribution_empSurvivalVec (h : IsLeftTruncSupport Δ m ω μX μY)
    {W : Ω' → EuclideanSpace ℝ (xSupport Δ ω)}
    (hindep : iIndepFun S P) (hlaw : ∀ i, HasLaw (S i) (leftTruncLaw μX μY) P)
    (hW : HasLaw W (multivariateGaussian 0 (survCovMatrix Δ ω μX μY)) P') :
    TendstoInDistribution
      (fun (n : ℕ) s ↦ √(n : ℝ) • (empSurvivalVec Δ ω (samplePrefix S n s) - survVec Δ ω μX))
      atTop W (fun _ ↦ P) P' := by
  let A : xSupport Δ ω → Finset (xSupport Δ ω) := fun x ↦ Finset.univ.filter fun k ↦ k.1 ≤ x.1
  let P₀ : Measure (EuclideanSpace ℝ (xSupport Δ ω)) :=
    multivariateGaussian 0 (hazardCovMatrix Δ ω μX μY)
  have hZ₀ : HasLaw (id : EuclideanSpace ℝ (xSupport Δ ω) → EuclideanSpace ℝ (xSupport Δ ω))
      P₀ P₀ := ⟨aemeasurable_id, Measure.map_id⟩
  have hr : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hg_emp (n : ℕ) (s : Ω) :
      finsetProdMap A (rawEmpHazardVec Δ ω (samplePrefix S n s)) =
        empSurvivalVec Δ ω (samplePrefix S n s) := by
    ext x; simp only [finsetProdMap, rawEmpHazardVec_apply, empSurvivalVec_apply, empSurvival_def]
    exact prod_xSupport_le_eq_prod_Icc x fun k ↦ 1 - empHazard (samplePrefix S n s) k
  have hg_pop : finsetProdMap A (hazardVec Δ ω μX) = survVec Δ ω μX := by
    ext x; simp only [finsetProdMap, hazardVec_apply, survVec_apply]
    rw [survX_eq_prod_one_sub_hazardRate h (mem_xSupport.mp x.2).2]
    exact prod_xSupport_le_eq_prod_Icc x fun k ↦ 1 - hazardRate μX k
  have hg_meas (n : ℕ) :
      AEMeasurable (fun s ↦ finsetProdMap A (rawEmpHazardVec Δ ω (samplePrefix S n s))) P :=
    (continuous_finsetProdMap A).measurable.comp_aemeasurable
      (aemeasurable_rawEmpHazardVec (fun i ↦ (hlaw i).aemeasurable) Δ ω n)
  have hW' : HasLaw W (multivariateGaussian 0
      (finsetProdJacobian A (hazardVec Δ ω μX) * hazardCovMatrix Δ ω μX μY *
        (finsetProdJacobian A (hazardVec Δ ω μX)).transpose)) P' := by
    rwa [cov_eq_survCovMatrix_of_eq_off_top (survJacobian_eq_off_top h)]
  simpa only [hg_emp, hg_pop] using
    tendstoInDistribution_smul_sub_multivariateGaussian_toEuclideanLin
      (posSemidef_hazardCovMatrix Δ ω μX μY) hr
      (tendstoInDistribution_rawEmpHazardVec h hindep hlaw hZ₀) hZ₀ hg_meas
      (hasFDerivAt_finsetProdMap A (hazardVec Δ ω μX)) hW'

/-! ### Asymptotic normality of `\hat{\mathbf{G}}_n` (Theorem 3.4, ``) -/

omit [IsProbabilityMeasure μX] in
private lemma cdfGJacobian_eq (h : IsLeftTruncSupport Δ m ω μX μY) :
    finsetProdJacobian (fun y : ySupport Δ m ↦ Finset.univ.filter fun k ↦ y.1 < k.1)
        (revHazardVec Δ m μY) =
      cdfGDiagMatrix Δ m μY * cdfGLogJacobian Δ m μY := by
  let A : ySupport Δ m → Finset (ySupport Δ m) := fun y ↦ Finset.univ.filter fun k ↦ y.1 < k.1
  ext y k
  have hdiag : (cdfGDiagMatrix Δ m μY * cdfGLogJacobian Δ m μY) y k =
      cdfY μY y.1 * cdfGLogJacobian Δ m μY y k := by
    rw [Matrix.mul_apply, Finset.sum_eq_single y
      (fun j _ hjy ↦ by simp [cdfGDiagMatrix_apply, hjy.symm]) (by simp)]
    simp [cdfGDiagMatrix_apply]
  rw [hdiag, cdfGLogJacobian_apply]
  change (if k ∈ A y then -(∏ j ∈ (A y).erase k, (1 - revHazardVec Δ m μY j)) else 0) = _
  split_ifs with h1 h2 h3
  · have hy_mem := mem_ySupport.mp y.2
    have hk_test : k.1 ∈ yTestSupport Δ m :=
      mem_yTestSupport.mpr ⟨by omega, (mem_ySupport.mp k.2).2⟩
    have hpos : 1 - revHazardRate μY k.1 ≠ 0 := (one_sub_revHazardRate_pos h hk_test).ne'
    have hmul := Finset.mul_prod_erase (A y) (fun j ↦ 1 - revHazardVec Δ m μY j) h1
    have hprod : ∏ j ∈ A y, (1 - revHazardVec Δ m μY j) = cdfY μY y.1 := by
      rw [cdfY_eq_prod_one_sub_revHazardRate h hy_mem.1 hy_mem.2]
      simpa [A] using prod_ySupport_gt_eq_prod_Ioc y (fun j ↦ 1 - revHazardRate μY j)
    rw [hprod, revHazardVec_apply] at hmul
    have herase : ∏ j ∈ (A y).erase k, (1 - revHazardVec Δ m μY j) =
        cdfY μY y.1 * (1 - revHazardRate μY k.1)⁻¹ := by field_simp [hpos]; linarith
    rw [herase]; ring
  · exact absurd (Finset.mem_filter.mp h1).2 h2
  · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h3⟩) h1
  · ring

/-- Asymptotic multivariate normality `\sqrt{n}(\hat{\mathbf{G}}_n - \mathbf{G})
\xrightarrow{\mathcal{L}} N(\mathbf{0},
\mathbf{W}\mathbf{M}\bm{\Sigma}_g[\mathbf{W}\mathbf{M}]^\top)` of the product-limit truncation cdf
estimator vector. -/
theorem tendstoInDistribution_empCdfGVec (h : IsLeftTruncSupport Δ m ω μX μY)
    {W : Ω' → EuclideanSpace ℝ (ySupport Δ m)}
    (hindep : iIndepFun S P) (hlaw : ∀ i, HasLaw (S i) (leftTruncLaw μX μY) P)
    (hW : HasLaw W (multivariateGaussian 0 (cdfGCovMatrix Δ m μX μY)) P') :
    TendstoInDistribution
      (fun (n : ℕ) s ↦ √(n : ℝ) • (empCdfGVec Δ m (samplePrefix S n s) - cdfGVec Δ m μY))
      atTop W (fun _ ↦ P) P' := by
  let A : ySupport Δ m → Finset (ySupport Δ m) := fun y ↦ Finset.univ.filter fun k ↦ y.1 < k.1
  let P₀ : Measure (EuclideanSpace ℝ (ySupport Δ m)) :=
    multivariateGaussian 0 (revHazardCovMatrix Δ m μX μY)
  have hZ₀ : HasLaw (id : EuclideanSpace ℝ (ySupport Δ m) → EuclideanSpace ℝ (ySupport Δ m))
      P₀ P₀ := ⟨aemeasurable_id, Measure.map_id⟩
  have hr : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hg_emp (n : ℕ) (s : Ω) : finsetProdMap A (rawEmpRevHazardVec Δ m (samplePrefix S n s)) =
      empCdfGVec Δ m (samplePrefix S n s) := by
    ext y; simp only [finsetProdMap, rawEmpRevHazardVec_apply, empCdfGVec_apply, empCdfG_def]
    exact prod_ySupport_gt_eq_prod_Ioc y fun k ↦ 1 - empRevHazard (samplePrefix S n s) k
  have hg_pop : finsetProdMap A (revHazardVec Δ m μY) = cdfGVec Δ m μY := by
    ext y; simp only [finsetProdMap, revHazardVec_apply, cdfGVec_apply]
    rw [cdfY_eq_prod_one_sub_revHazardRate h (mem_ySupport.mp y.2).1 (mem_ySupport.mp y.2).2]
    exact prod_ySupport_gt_eq_prod_Ioc y fun k ↦ 1 - revHazardRate μY k
  have hg_meas (n : ℕ) :
      AEMeasurable (fun s ↦ finsetProdMap A (rawEmpRevHazardVec Δ m (samplePrefix S n s))) P :=
    (continuous_finsetProdMap A).measurable.comp_aemeasurable
      (aemeasurable_rawEmpRevHazardVec (fun i ↦ (hlaw i).aemeasurable) Δ m n)
  have hW' : HasLaw W (multivariateGaussian 0
      (finsetProdJacobian A (revHazardVec Δ m μY) * revHazardCovMatrix Δ m μX μY *
        (finsetProdJacobian A (revHazardVec Δ m μY)).transpose)) P' := by
    rwa [cdfGJacobian_eq h, ← cdfGCovMatrix_def]
  simpa only [hg_emp, hg_pop] using
    tendstoInDistribution_smul_sub_multivariateGaussian_toEuclideanLin
      (posSemidef_revHazardCovMatrix Δ m μX μY) hr
      (tendstoInDistribution_rawEmpRevHazardVec h hindep hlaw hZ₀) hZ₀ hg_meas
      (hasFDerivAt_finsetProdMap A (revHazardVec Δ m μY)) hW'

end SurvivalAsymptoticNormality

/-! ### Genuine-carrier counterexample to the inclusive diagonal in Theorem 3.4 -/

/-- Inclusive upper-triangular reverse-hazard log-Jacobian matrix on `ySupport Δ m`, including
the diagonal entries `-(1 - \beta(k))⁻¹` for `y \le k` alongside the strict upper triangle. -/
noncomputable def inclusiveCdfGLogJacobian (Δ m : ℕ) (μY : Measure ℕ) :
    Matrix (ySupport Δ m) (ySupport Δ m) ℝ :=
  Matrix.of fun y k ↦ if y.1 ≤ k.1 then -(1 - revHazardRate μY k.1)⁻¹ else 0

/-- Asymptotic covariance matrix formed using `inclusiveCdfGLogJacobian` in place of the strict
upper-triangular `cdfGLogJacobian`. -/
noncomputable def inclusiveCdfGCovMatrix (Δ m : ℕ) (μX μY : Measure ℕ) :
    Matrix (ySupport Δ m) (ySupport Δ m) ℝ :=
  (cdfGDiagMatrix Δ m μY * inclusiveCdfGLogJacobian Δ m μY) * revHazardCovMatrix Δ m μX μY *
    (cdfGDiagMatrix Δ m μY * inclusiveCdfGLogJacobian Δ m μY).transpose

lemma inclusiveCdfGLogJacobian_def (Δ m : ℕ) (μY : Measure ℕ) :
    inclusiveCdfGLogJacobian Δ m μY =
      Matrix.of fun y k ↦ if y.1 ≤ k.1 then -(1 - revHazardRate μY k.1)⁻¹ else 0 := by rfl

lemma inclusiveCdfGCovMatrix_def (Δ m : ℕ) (μX μY : Measure ℕ) :
    inclusiveCdfGCovMatrix Δ m μX μY =
      (cdfGDiagMatrix Δ m μY * inclusiveCdfGLogJacobian Δ m μY) * revHazardCovMatrix Δ m μX μY *
        (cdfGDiagMatrix Δ m μY * inclusiveCdfGLogJacobian Δ m μY).transpose := by rfl

@[simp, grind =]
lemma inclusiveCdfGLogJacobian_apply (Δ m : ℕ) (μY : Measure ℕ) (y k : ySupport Δ m) :
    inclusiveCdfGLogJacobian Δ m μY y k =
      if y.1 ≤ k.1 then -(1 - revHazardRate μY k.1)⁻¹ else 0 := by rfl

private lemma posSemidef_inclusiveCdfGCovMatrix (Δ m : ℕ) (μX μY : Measure ℕ) :
    (inclusiveCdfGCovMatrix Δ m μX μY).PosSemidef := by
  rw [inclusiveCdfGCovMatrix_def]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (posSemidef_revHazardCovMatrix Δ m μX μY).mul_mul_conjTranspose_same
      (cdfGDiagMatrix Δ m μY * inclusiveCdfGLogJacobian Δ m μY)

private lemma isLeftTruncSupport_discreteUnif_pair :
    IsLeftTruncSupport 0 2 2 (discreteUnifMeasure 0 2) (discreteUnifMeasure 0 2) := by
  have hxy : xSupport 0 2 = ySupport 0 2 := by ext z; simp
  refine isLeftTruncSupport_discreteUnifMeasure (by decide) (by decide)
    (hxy ▸ discreteUnifMeasure_compl_eq_zero 0 2) ?_ ?_ <;>
    · rw [← pmfY_def, pmfY_discreteUnifMeasure]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (by simp) h]; norm_num

private lemma one_sub_revHazardRate_discreteUnif_two :
    1 - revHazardRate (discreteUnifMeasure 0 2) 2 = 1 / 2 := by
  rw [revHazardRate_discreteUnifMeasure (Δ := 0) (m := 2) (y := 2) (by simp)]; norm_num

private lemma inclusiveCdfGCovMatrix_two_two_pos :
    0 < inclusiveCdfGCovMatrix 0 2 (discreteUnifMeasure 0 2) (discreteUnifMeasure 0 2)
      ⟨2, by simp⟩ ⟨2, by simp⟩ := by
  have hprob := isProbabilityMeasure_discreteUnifMeasure (Δ := 0) (by decide : 0 < 2)
  have hsupp := isLeftTruncSupport_discreteUnif_pair
  let y₂ : ySupport 0 2 := ⟨2, by simp⟩
  have hWM : (cdfGDiagMatrix 0 2 (discreteUnifMeasure 0 2) *
      inclusiveCdfGLogJacobian 0 2 (discreteUnifMeasure 0 2)) y₂ y₂ = -2 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single y₂
      (fun j _ hjy ↦ by simp [cdfGDiagMatrix_apply, hjy.symm]) (by simp)]
    simp only [cdfGDiagMatrix_apply, ↓reduceIte, inclusiveCdfGLogJacobian_apply, y₂, le_refl]
    rw [cdfY_top hsupp, one_sub_revHazardRate_discreteUnif_two]; norm_num
  have hrev_pos :
      0 < revHazardCovMatrix 0 2 (discreteUnifMeasure 0 2) (discreteUnifMeasure 0 2) y₂ y₂ := by
    rw [revHazardCovMatrix_diag_eq_alt hsupp y₂, show y₂.1 = 2 from rfl,
      revHazardRate_discreteUnifMeasure (Δ := 0) (m := 2) (y := 2) (by simp)]
    have hg := margYCondPmf_top_pos hsupp
    positivity
  rw [inclusiveCdfGCovMatrix_def, Matrix.mul_apply, Finset.sum_eq_single y₂]
  · rw [Matrix.mul_apply, Finset.sum_eq_single y₂
      (fun j _ hj ↦ by simp [revHazardCovMatrix_apply, hj]) (by simp),
      Matrix.transpose_apply, hWM]; nlinarith
  · intro k _ hky
    have hk_mem := mem_ySupport.mp k.2
    have hk_ne : k.1 ≠ 2 := fun hEq ↦ hky (Subtype.ext hEq)
    have hk1 : k.1 = 0 + 1 := by omega
    rw [Matrix.mul_apply, Finset.sum_eq_single k
      (fun j _ hjk ↦ by simp [revHazardCovMatrix_apply, hjk]) (by simp)]
    simp [revHazardCovMatrix_apply, hk1]
  · simp

/-- Refutation of asymptotic normality of `\hat{\mathbf{G}}_n` against the covariance matrix built
from the inclusive diagonal `inclusiveCdfGLogJacobian` on `discreteUnifMeasure 0 2`. -/
theorem not_tendstoInDistribution_empCdfGVec_inclusive_unif
    {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    (S : ℕ → Ω → ℕ × ℕ) {W : Ω' → EuclideanSpace ℝ (ySupport 0 2)}
    (hW : HasLaw W
      (multivariateGaussian 0
        (inclusiveCdfGCovMatrix 0 2 (discreteUnifMeasure 0 2) (discreteUnifMeasure 0 2))) P') :
    ¬ TendstoInDistribution
      (fun (n : ℕ) s ↦
        √(n : ℝ) •
          (empCdfGVec 0 2 (samplePrefix S n s) - cdfGVec 0 2 (discreteUnifMeasure 0 2)))
      atTop W (fun _ ↦ P) P' := by
  intro hconv
  have hprob := isProbabilityMeasure_discreteUnifMeasure (Δ := 0) (by decide : 0 < 2)
  have hsupp := isLeftTruncSupport_discreteUnif_pair
  let y₂ : ySupport 0 2 := ⟨2, by simp⟩
  let u : EuclideanSpace ℝ (ySupport 0 2) :=
    WithLp.toLp 2 fun y : ySupport 0 2 ↦ if y = y₂ then 1 else 0
  have hproj := hconv.continuous_comp (innerSL ℝ u).continuous
  have hzero (n : ℕ) :
      ((innerSL ℝ u : EuclideanSpace ℝ (ySupport 0 2) → ℝ) ∘
        fun s ↦ √(n : ℝ) •
          (empCdfGVec 0 2 (samplePrefix S n s) - cdfGVec 0 2 (discreteUnifMeasure 0 2))) =
        fun _ : Ω ↦ (0 : ℝ) := by
    ext s
    have hemp : empCdfG 0 2 (samplePrefix S n s) 2 = 1 := by simp [empCdfG_def]
    simp [Function.comp_apply, u, PiLp.inner_apply, y₂, hemp, cdfY_top hsupp]
  have hS := posSemidef_inclusiveCdfGCovMatrix 0 2
    (discreteUnifMeasure 0 2) (discreteUnifMeasure 0 2)
  have hWu := hasLaw_inner_right_multivariateGaussian hS hW u
  rw [inner_zero_left] at hWu
  have hWu_comm : ((innerSL ℝ u : EuclideanSpace ℝ (ySupport 0 2) → ℝ) ∘ W) =
      fun ω' ↦ ⟪W ω', u⟫ := by ext ω'; exact real_inner_comm (W ω') u
  let S_incl := inclusiveCdfGCovMatrix 0 2 (discreteUnifMeasure 0 2) (discreteUnifMeasure 0 2)
  have hquad : u.ofLp ⬝ᵥ S_incl.mulVec u.ofLp = S_incl y₂ y₂ := by
    rw [dotProduct, Finset.sum_eq_single y₂ (fun y _ hy ↦ by simp [u, hy]) (by simp),
      Matrix.mulVec, dotProduct,
      Finset.sum_eq_single y₂ (fun y _ hy ↦ by simp [u, hy]) (by simp)]
    simp [u]
  let v : ℝ≥0 := ⟨u.ofLp ⬝ᵥ S_incl.mulVec u.ofLp, hS.dotProduct_mulVec_nonneg u.ofLp⟩
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hv_val : u.ofLp ⬝ᵥ S_incl.mulVec u.ofLp = 0 := congrArg NNReal.toReal hv0
    linarith [hv_val, hquad, inclusiveCdfGCovMatrix_two_two_pos]
  have hconst := hproj.tendsto.congr fun n ↦
    ProbabilityMeasure.toMeasure_injective (a₂ := ⟨Measure.dirac 0, inferInstance⟩)
      (by
        change P.map _ = Measure.dirac 0
        rw [hzero n, Measure.map_const, measure_univ, one_smul])
  have heq_meas : (Measure.dirac (0 : ℝ)) =
      P'.map ((innerSL ℝ u : EuclideanSpace ℝ (ySupport 0 2) → ℝ) ∘ W) :=
    congrArg ProbabilityMeasure.toMeasure (tendsto_const_nhds_iff.mp hconst)
  rw [hWu_comm, hWu.map_eq] at heq_meas
  have h1 : (Measure.dirac (0 : ℝ)) {(0 : ℝ)} = 1 := by simp
  have h0 : (gaussianReal 0 v) {(0 : ℝ)} = 0 :=
    @measure_singleton _ _ _ (nullSingletonClass_gaussianReal hv_ne) 0
  rw [heq_meas, h0] at h1
  exact zero_ne_one h1

/-- Complete genuine-carrier counterexample package on `discreteUnifMeasure 0 2` (`\Delta = 0`,
`m = 2`, `\omega = 2`): both underlying laws are probability measures satisfying
`IsLeftTruncSupport 0 2 2`, `1 - \beta(2) = 1 / 2 \ne 0` (so no division by zero occurs at the top
support point), `inclusiveCdfGCovMatrix` is positive semidefinite with strictly positive `(2, 2)`
variance, yet the top coordinate of `\hat{\mathbf{G}}_n` and `\mathbf{G}` is identically `1` on
every sample, refuting convergence in distribution to `N(0, inclusiveCdfGCovMatrix)`. -/
theorem counterexample_thm_Gn_inclusive_diagonal :
    let μ₀ := discreteUnifMeasure 0 2
    let y₂ : ySupport 0 2 := ⟨2, by simp⟩
    IsProbabilityMeasure μ₀ ∧
      IsLeftTruncSupport 0 2 2 μ₀ μ₀ ∧
      1 - revHazardRate μ₀ y₂.1 = 1 / 2 ∧
      (inclusiveCdfGCovMatrix 0 2 μ₀ μ₀).PosSemidef ∧
      0 < inclusiveCdfGCovMatrix 0 2 μ₀ μ₀ y₂ y₂ ∧
      (∀ (n : ℕ) (obs : Fin n → ℕ × ℕ),
        empCdfGVec 0 2 obs y₂ = 1 ∧ cdfGVec 0 2 μ₀ y₂ = 1) ∧
      ∀ {Ω Ω' : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
        (S : ℕ → Ω → ℕ × ℕ) (W : Ω' → EuclideanSpace ℝ (ySupport 0 2)),
        iIndepFun S P →
        (∀ i, HasLaw (S i) (leftTruncLaw μ₀ μ₀) P) →
        HasLaw W (multivariateGaussian 0 (inclusiveCdfGCovMatrix 0 2 μ₀ μ₀)) P' →
        ¬ TendstoInDistribution
          (fun (n : ℕ) s ↦
            √(n : ℝ) • (empCdfGVec 0 2 (samplePrefix S n s) - cdfGVec 0 2 μ₀))
          atTop W (fun _ ↦ P) P' := by
  have hprob := isProbabilityMeasure_discreteUnifMeasure (Δ := 0) (by decide : 0 < 2)
  have hsupp := isLeftTruncSupport_discreteUnif_pair
  refine ⟨hprob, hsupp, one_sub_revHazardRate_discreteUnif_two,
    posSemidef_inclusiveCdfGCovMatrix 0 2 _ _, inclusiveCdfGCovMatrix_two_two_pos, ?_, ?_⟩
  · intro n obs
    exact ⟨by simp [empCdfGVec_apply, empCdfG_def],
      by simpa [cdfGVec_apply] using cdfY_top hsupp⟩
  · intro Ω Ω' _ P _ _ P' _ S W _ _ hW
    exact not_tendstoInDistribution_empCdfGVec_inclusive_unif S hW

end Papers.arxiv_2108_04854
