module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siegfried Hörmann, Thomas Kuenzer, Gregory
   Rice, "Estimating the conditional distribution in functional regression problems",
   arXiv:2105.01412 (v1), https://arxiv.org/abs/2105.01412. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.PositiveSpectralGap
public import PaperLib.Probability.FunctionalLimit.HilbertTightness
public import PaperLib.Probability.FunctionalLimit.PathConvergence
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.CondDistrib

import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.Probability.Independence.InfinitePi

/-!
# Functional Regression Model, Algorithms (`boot`, `Gauss`), and Consistency Assumptions

Formalizes the core setup of Hörmann, Kuenzer, and Rice (Sections 1–2):
* Functional linear regression model (`RegressionModel`) and error-independence assumption
  (`IsErrorIndep`, matching Assumption `a:errorind`), plus `SampleEstimator`.
* Conditional response distribution `condProb` via `ProbabilityTheory.condDistrib` and the
  independence factorization `condDistrib_add_ae_eq`.
* Algorithm 1 (`boot`): estimated residuals `hatEps` and empirical bootstrap estimator `hatPB`.
* Algorithm 2 (`Gauss`): residual covariance `hatGammaNuclear`, Karhunen–Loève representation
  `exists_karhunenLoeve_gaussNoiseLawHilbert`, and Gaussian predictor `hatPGaussHilbert` in `H₂`,
  plus sample covariance kernel `hatGammaC`, variance increment `varDiffHatGammaC`, and
  path-space Gaussian law `gaussNoiseLawC` / `hatPGaussC` in `C[0,1]`.
* Consistency assumptions `OutOfSampleConsistent`, `InSampleConsistent`, `PredictionConsistency`,
  `HilbertGaussConsistency`, and `ContinuousGaussConsistency` (with the `≤` repair in
  Assumption `a:consist2C`(b)).
-/

namespace Papers.arxiv_2105_01412

open MeasureTheory ProbabilityTheory Filter Topology InnerProductSpace
open scoped ENNReal NNReal RealInnerProductSpace

public section

section Model

/-- **Functional linear regression model (``).** Stationary covariate process
`X : ℤ → Ω → H₁`, i.i.d. error process `ε : ℤ → Ω → H₂`, regression map `ρ : H₁ → H₂`, and a
fresh independent test pair `(Xstar, εstar)` distributed marginally as `(X k, ε k)`. -/
structure RegressionModel
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
    [MeasurableSpace H₁] [BorelSpace H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]
    [MeasurableSpace H₂] [BorelSpace H₂]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) where
  /-- Regression operator `ρ : H₁ → H₂`. -/
  ρ : H₁ → H₂
  /-- Stationary covariate sequence `(X_k)_{k ∈ ℤ}`. -/
  X : ℤ → Ω → H₁
  /-- Error sequence `(ε_k)_{k ∈ ℤ}`. -/
  ε : ℤ → Ω → H₂
  /-- Generic independent covariate `X` distributed as `X_k`. -/
  Xstar : Ω → H₁
  /-- Generic error `ε` distributed as `ε_k` and independent of `Xstar`. -/
  εstar : Ω → H₂
  /-- Measurability of `ρ`. -/
  measurable_ρ : Measurable ρ
  /-- Measurability of `X k`. -/
  measurable_X : ∀ k : ℤ, Measurable (X k)
  /-- Measurability of `ε k`. -/
  measurable_ε : ∀ k : ℤ, Measurable (ε k)
  /-- Measurability of `Xstar`. -/
  measurable_Xstar : Measurable Xstar
  /-- Measurability of `εstar`. -/
  measurable_εstar : Measurable εstar
  /-- Stationarity of covariate marginals `X_k =^d X`. -/
  stationary_X : ∀ k : ℤ, IdentDistrib (X k) Xstar P P
  /-- Mutual independence of the error sequence `(ε_k)_{k ∈ ℤ}`. -/
  iid_ε : iIndepFun ε P
  /-- Common distribution `ε_k =^d ε`. -/
  identDistrib_ε : ∀ k : ℤ, IdentDistrib (ε k) εstar P P
  /-- Independence of the generic covariate and noise `(Xstar, εstar)`. -/
  indep_Xstar_εstar : IndepFun Xstar εstar P
  /-- Independence of the fresh test covariate `Xstar` from the noise process `ε`. -/
  indep_Xstar_ε : IndepFun Xstar (fun ω (k : ℤ) ↦ ε k ω) P

/-- Response sequence `Y_k = ρ(X_k) + ε_k` in model `(1)`. -/
def RegressionModel.Y
    {H₁ H₂ Ω : Type*} [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
    [MeasurableSpace H₁] [BorelSpace H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]
    [MeasurableSpace H₂] [BorelSpace H₂]
    [MeasurableSpace Ω] {P : Measure Ω}
    (M : RegressionModel P (H₁ := H₁) (H₂ := H₂)) (k : ℤ) (ω : Ω) : H₂ :=
  M.ρ (M.X k ω) + M.ε k ω

@[simp]
theorem RegressionModel.Y_apply
    {H₁ H₂ Ω : Type*} [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
    [MeasurableSpace H₁] [BorelSpace H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]
    [MeasurableSpace H₂] [BorelSpace H₂]
    [MeasurableSpace Ω] {P : Measure Ω}
    (M : RegressionModel P (H₁ := H₁) (H₂ := H₂)) (k : ℤ) (ω : Ω) :
    M.Y k ω = M.ρ (M.X k ω) + M.ε k ω := by rfl

/-- Generic test response `Y = ρ(X) + ε`. -/
def RegressionModel.Ystar
    {H₁ H₂ Ω : Type*} [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
    [MeasurableSpace H₁] [BorelSpace H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]
    [MeasurableSpace H₂] [BorelSpace H₂]
    [MeasurableSpace Ω] {P : Measure Ω}
    (M : RegressionModel P (H₁ := H₁) (H₂ := H₂)) (ω : Ω) : H₂ :=
  M.ρ (M.Xstar ω) + M.εstar ω

@[simp]
theorem RegressionModel.Ystar_apply
    {H₁ H₂ Ω : Type*} [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
    [MeasurableSpace H₁] [BorelSpace H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]
    [MeasurableSpace H₂] [BorelSpace H₂]
    [MeasurableSpace Ω] {P : Measure Ω}
    (M : RegressionModel P (H₁ := H₁) (H₂ := H₂)) (ω : Ω) :
    M.Ystar ω = M.ρ (M.Xstar ω) + M.εstar ω := by rfl

theorem RegressionModel.measurable_Y
    {H₁ H₂ Ω : Type*} [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
    [MeasurableSpace H₁] [BorelSpace H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]
    [MeasurableSpace H₂] [BorelSpace H₂] [SecondCountableTopology H₂]
    [MeasurableSpace Ω] {P : Measure Ω}
    (M : RegressionModel P (H₁ := H₁) (H₂ := H₂)) (k : ℤ) :
    Measurable (M.Y k) :=
  (M.measurable_ρ.comp (M.measurable_X k)).add (M.measurable_ε k)

theorem RegressionModel.measurable_Ystar
    {H₁ H₂ Ω : Type*} [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
    [MeasurableSpace H₁] [BorelSpace H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]
    [MeasurableSpace H₂] [BorelSpace H₂] [SecondCountableTopology H₂]
    [MeasurableSpace Ω] {P : Measure Ω}
    (M : RegressionModel P (H₁ := H₁) (H₂ := H₂)) :
    Measurable M.Ystar :=
  (M.measurable_ρ.comp M.measurable_Xstar).add M.measurable_εstar

/-- **Assumption `a:errorind` (causal noise refinement matching `p:main2`/`p:mainc1`):** zero-mean
errors `E ε_k = 0` and independence of `ε_k` jointly from the past/current covariates
`(X_j)_{j ≤ k}` and past errors `(ε_i)_{i < k}` for all `k ∈ ℤ`. -/
def IsErrorIndep
    {H₁ H₂ Ω : Type*} [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
    [MeasurableSpace H₁] [BorelSpace H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [CompleteSpace H₂]
    [MeasurableSpace H₂] [BorelSpace H₂]
    [MeasurableSpace Ω] {P : Measure Ω}
    (M : RegressionModel P (H₁ := H₁) (H₂ := H₂)) : Prop :=
  (∀ k : ℤ, ∃ hk : Integrable (M.ε k) P, MeasureTheory.L1.integral (hk.toL1 (M.ε k)) = 0) ∧
  (∀ k : ℤ, IndepFun (M.ε k)
    (fun ω ↦ (fun j : {j : ℤ // j ≤ k} ↦ M.X j ω,
      fun i : {i : ℤ // i < k} ↦ M.ε i ω)) P)

theorem isErrorIndep_iff
    {H₁ H₂ Ω : Type*} [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
    [MeasurableSpace H₁] [BorelSpace H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [CompleteSpace H₂]
    [MeasurableSpace H₂] [BorelSpace H₂]
    [MeasurableSpace Ω] {P : Measure Ω}
    (M : RegressionModel P (H₁ := H₁) (H₂ := H₂)) :
    IsErrorIndep M ↔
      (∀ k : ℤ, Integrable (M.ε k) P ∧ ∫ ω, M.ε k ω ∂P = 0) ∧
      (∀ k : ℤ, IndepFun (M.ε k)
        (fun ω ↦ (fun j : {j : ℤ // j ≤ k} ↦ M.X j ω,
          fun i : {i : ℤ // i < k} ↦ M.ε i ω)) P) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun k ↦ ?_, h2⟩
    rcases h1 k with ⟨hk, h0⟩
    exact ⟨hk, (MeasureTheory.integral_eq (M.ε k) hk).trans h0⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun k ↦ ?_, h2⟩
    rcases h1 k with ⟨hk, h0⟩
    exact ⟨hk, (MeasureTheory.integral_eq (M.ε k) hk).symm.trans h0⟩

theorem IsErrorIndep.indep_ε_pastX
    {H₁ H₂ Ω : Type*} [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
    [MeasurableSpace H₁] [BorelSpace H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [CompleteSpace H₂]
    [MeasurableSpace H₂] [BorelSpace H₂]
    [MeasurableSpace Ω] {P : Measure Ω}
    {M : RegressionModel P (H₁ := H₁) (H₂ := H₂)}
    (h : IsErrorIndep M) (k : ℤ) :
    IndepFun (M.ε k) (fun ω (j : {j : ℤ // j ≤ k}) ↦ M.X j ω) P :=
  (h.2 k).comp measurable_id measurable_fst

theorem IsErrorIndep.indep_ε_X
    {H₁ H₂ Ω : Type*} [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
    [MeasurableSpace H₁] [BorelSpace H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [CompleteSpace H₂]
    [MeasurableSpace H₂] [BorelSpace H₂]
    [MeasurableSpace Ω] {P : Measure Ω}
    {M : RegressionModel P (H₁ := H₁) (H₂ := H₂)}
    (h : IsErrorIndep M) (k : ℤ) :
    IndepFun (M.ε k) (M.X k) P := by
  have hmeas : Measurable (fun f : {j : ℤ // j ≤ k} → H₁ ↦ f ⟨k, le_rfl⟩) :=
    measurable_pi_apply (⟨k, le_rfl⟩ : {j : ℤ // j ≤ k})
  exact (h.indep_ε_pastX k).comp measurable_id hmeas

theorem IsErrorIndep.indep_ε_gt_pair
    {H₁ H₂ Ω : Type*} [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
    [MeasurableSpace H₁] [BorelSpace H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [CompleteSpace H₂]
    [MeasurableSpace H₂] [BorelSpace H₂]
    [MeasurableSpace Ω] {P : Measure Ω}
    {M : RegressionModel P (H₁ := H₁) (H₂ := H₂)}
    (h : IsErrorIndep M) {k l : ℤ} (hkl : k < l) :
    IndepFun (M.ε l) (fun ω ↦ (M.X k ω, M.X l ω, M.ε k ω)) P := by
  have hmeas : Measurable (fun p : ({j : ℤ // j ≤ l} → H₁) × ({i : ℤ // i < l} → H₂) ↦
      (p.1 ⟨k, hkl.le⟩, p.1 ⟨l, le_rfl⟩, p.2 ⟨k, hkl⟩)) :=
    ((measurable_pi_apply (⟨k, hkl.le⟩ : {j : ℤ // j ≤ l})).comp measurable_fst).prodMk
      (((measurable_pi_apply (⟨l, le_rfl⟩ : {j : ℤ // j ≤ l})).comp measurable_fst).prodMk
        ((measurable_pi_apply (⟨k, hkl⟩ : {i : ℤ // i < l})).comp measurable_snd))
  exact (h.2 l).comp measurable_id hmeas

theorem IsErrorIndep.identDistrib_Y
    {H₁ H₂ Ω : Type*} [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
    [MeasurableSpace H₁] [BorelSpace H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [CompleteSpace H₂]
    [MeasurableSpace H₂] [BorelSpace H₂] [SecondCountableTopology H₂]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M : RegressionModel P (H₁ := H₁) (H₂ := H₂)}
    (h : IsErrorIndep M) (k : ℤ) :
    IdentDistrib (M.Y k) M.Ystar P P := by
  have hX := M.stationary_X k
  have hε := M.identDistrib_ε k
  have hindk : IndepFun (M.X k) (M.ε k) P := (h.indep_ε_X k).symm
  have hpair : IdentDistrib (fun ω ↦ (M.X k ω, M.ε k ω))
      (fun ω ↦ (M.Xstar ω, M.εstar ω)) P P := by
    refine ⟨((M.measurable_X k).prodMk (M.measurable_ε k)).aemeasurable,
      (M.measurable_Xstar.prodMk M.measurable_εstar).aemeasurable, ?_⟩
    rw [(indepFun_iff_map_prod_eq_prod_map_map (M.measurable_X k).aemeasurable
      (M.measurable_ε k).aemeasurable).mp hindk,
      (indepFun_iff_map_prod_eq_prod_map_map M.measurable_Xstar.aemeasurable
      M.measurable_εstar.aemeasurable).mp M.indep_Xstar_εstar,
      hX.map_eq, hε.map_eq]
  have hf : Measurable (fun p : H₁ × H₂ ↦ M.ρ p.1 + p.2) :=
    (M.measurable_ρ.comp measurable_fst).add measurable_snd
  exact hpair.comp hf

/-- Sample-filtration interface bundling a random regression estimator `ρHat n` measurable on a
sample σ-algebra `sampleSigma n` independent of the fresh evaluation pair `(Xstar, εstar)`. -/
structure SampleEstimator
    {H₁ H₂ Ω : Type*} [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
    [MeasurableSpace H₁] [BorelSpace H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]
    [MeasurableSpace H₂] [BorelSpace H₂]
    [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (M : RegressionModel P (H₁ := H₁) (H₂ := H₂)) where
  /-- Sample σ-algebra at sample size `n`. -/
  sampleSigma : ℕ → MeasurableSpace Ω
  /-- Each sample σ-algebra is a sub-σ-algebra of the ambient space. -/
  sampleSigma_le : ∀ n : ℕ, sampleSigma n ≤ mΩ
  /-- Sequence of regression operator estimators `ρ̂ₙ`. -/
  ρHat : ℕ → Ω → H₁ → H₂
  /-- Joint measurability of `(ω, x) ↦ ρ̂ₙ(ω)(x)` with respect to `sampleSigma n ⊗ ℬ(H₁)`. -/
  measurable_ρHat_uncurry :
    ∀ n : ℕ,
      @Measurable (Ω × H₁) H₂ (@Prod.instMeasurableSpace Ω H₁ (sampleSigma n) _) _
        (Function.uncurry (ρHat n))
  /-- Training covariates `(X k)_{k < n}` are `sampleSigma n`-measurable. -/
  measurable_X_sample : ∀ n k : ℕ, k < n → Measurable[sampleSigma n] (M.X (k : ℤ))
  /-- Training errors `(ε k)_{k < n}` are `sampleSigma n`-measurable. -/
  measurable_ε_sample : ∀ n k : ℕ, k < n → Measurable[sampleSigma n] (M.ε (k : ℤ))
  /-- Sample σ-algebra is independent of the fresh covariate `Xstar`. -/
  indep_sample_Xstar :
    ∀ n : ℕ, Indep (sampleSigma n) (MeasurableSpace.comap M.Xstar inferInstance) P
  /-- Sample σ-algebra is independent of the fresh error `εstar`. -/
  indep_sample_εstar :
    ∀ n : ℕ, Indep (sampleSigma n) (MeasurableSpace.comap M.εstar inferInstance) P

theorem SampleEstimator.measurable_ρHat_apply
    {H₁ H₂ Ω : Type*} [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
    [MeasurableSpace H₁] [BorelSpace H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]
    [MeasurableSpace H₂] [BorelSpace H₂]
    [MeasurableSpace Ω] {P : Measure Ω}
    {M : RegressionModel P (H₁ := H₁) (H₂ := H₂)}
    (E : SampleEstimator P M) (n : ℕ) (x : H₁) :
    Measurable[E.sampleSigma n] (fun ω ↦ E.ρHat n ω x) :=
  @Measurable.comp Ω (Ω × H₁) H₂ (E.sampleSigma n)
    (@Prod.instMeasurableSpace Ω H₁ (E.sampleSigma n) _) _
    (Function.uncurry (E.ρHat n)) (fun ω ↦ (ω, x))
    (E.measurable_ρHat_uncurry n)
    ((@measurable_id Ω (E.sampleSigma n)).prodMk
      (@measurable_const H₁ Ω _ (E.sampleSigma n) x))

theorem SampleEstimator.measurable_ρHat_Xstar
    {H₁ H₂ Ω : Type*} [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
    [MeasurableSpace H₁] [BorelSpace H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]
    [MeasurableSpace H₂] [BorelSpace H₂]
    [MeasurableSpace Ω] {P : Measure Ω}
    {M : RegressionModel P (H₁ := H₁) (H₂ := H₂)}
    (E : SampleEstimator P M) (n : ℕ) :
    Measurable (fun ω ↦ E.ρHat n ω (M.Xstar ω)) := by
  have hm1 : Measurable (Function.uncurry (E.ρHat n)) :=
    (E.measurable_ρHat_uncurry n).mono
      (MeasurableSpace.prod_mono (E.sampleSigma_le n) le_rfl) le_rfl
  exact hm1.comp (measurable_id.prodMk M.measurable_Xstar)

end Model

section ConditionalProbability

/-- **Regular conditional probability `P(Y ∈ A | X = x)`.** -/
noncomputable def condProb
    {H₁ H₂ Ω : Type*} [MeasurableSpace H₁] [MeasurableSpace H₂]
    [StandardBorelSpace H₂] [Nonempty H₂]
    [MeasurableSpace Ω] (Y : Ω → H₂) (X : Ω → H₁) (P : Measure Ω) [IsFiniteMeasure P]
    (A : Set H₂) (x : H₁) : ℝ :=
  (ProbabilityTheory.condDistrib Y X P x).real A

@[simp]
theorem condProb_def
    {H₁ H₂ Ω : Type*} [MeasurableSpace H₁] [MeasurableSpace H₂]
    [StandardBorelSpace H₂] [Nonempty H₂]
    [MeasurableSpace Ω] (Y : Ω → H₂) (X : Ω → H₁) (P : Measure Ω) [IsFiniteMeasure P]
    (A : Set H₂) (x : H₁) :
    condProb Y X P A x = (ProbabilityTheory.condDistrib Y X P x).real A := by rfl

/-- Direct pushforward formula `P(ρ(x) + ε ∈ A)` for independent additive noise `ε ~ νε`. -/
noncomputable def trueCondProb
    {H₁ H₂ : Type*} [Add H₂] [MeasurableSpace H₂]
    (ρ : H₁ → H₂) (νε : Measure H₂) (A : Set H₂) (x : H₁) : ℝ :=
  (νε.map (fun e ↦ ρ x + e)).real A

@[simp]
theorem trueCondProb_def
    {H₁ H₂ : Type*} [Add H₂] [MeasurableSpace H₂]
    (ρ : H₁ → H₂) (νε : Measure H₂) (A : Set H₂) (x : H₁) :
    trueCondProb ρ νε A x = (νε.map (fun e ↦ ρ x + e)).real A := by rfl

theorem trueCondProb_eq_measureReal_preimage
    {H₁ H₂ : Type*} [NormedAddCommGroup H₂] [MeasurableSpace H₂] [BorelSpace H₂]
    (ρ : H₁ → H₂) (νε : Measure H₂) {A : Set H₂} (hA : MeasurableSet A) (x : H₁) :
    trueCondProb ρ νε A x = νε.real {e : H₂ | ρ x + e ∈ A} := by
  rw [trueCondProb_def, Measure.real_def,
    Measure.map_apply (continuous_const_add (ρ x)).measurable hA]
  rfl

/-- **Conditional distribution under additive independent noise:**
`condDistrib (ρ ∘ X + ε) X P =ᵐ[P.map X] fun x ↦ (P.map ε).map (ρ x + ·)`. -/
theorem condDistrib_add_ae_eq
    {H₁ H₂ Ω : Type*}
    [MeasurableSpace H₁]
    [NormedAddCommGroup H₂] [MeasurableSpace H₂] [BorelSpace H₂] [SecondCountableTopology H₂]
    [StandardBorelSpace H₂] [Nonempty H₂]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ρ : H₁ → H₂} (hρ : Measurable ρ)
    {X : Ω → H₁} (hX : Measurable X)
    {ε : Ω → H₂} (hε : Measurable ε)
    (hind : IndepFun X ε P) :
    ProbabilityTheory.condDistrib (fun ω ↦ ρ (X ω) + ε ω) X P =ᵐ[P.map X]
      fun x ↦ (P.map ε).map (fun e ↦ ρ x + e) := by
  let νε : Measure H₂ := P.map ε
  have : IsProbabilityMeasure νε := inferInstance
  have hadd : Measurable (fun p : H₁ × H₂ ↦ ρ p.1 + p.2) :=
    (hρ.comp measurable_fst).add measurable_snd
  let κ : ProbabilityTheory.Kernel H₁ H₂ :=
    { toFun := fun x ↦ νε.map (fun e ↦ ρ x + e)
      measurable' := by
        refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
        have hm : MeasurableSet ((fun p : H₁ × H₂ ↦ ρ p.1 + p.2) ⁻¹' s) := hadd hs
        have hl : ∀ x : H₁,
            (νε.map (fun e ↦ ρ x + e)) s =
              ∫⁻ e, Set.indicator ((fun p : H₁ × H₂ ↦ ρ p.1 + p.2) ⁻¹' s) (fun _ ↦ 1) (x, e)
                ∂νε := by
          intro x
          rw [Measure.map_apply (continuous_const_add (ρ x)).measurable hs,
            ← lintegral_indicator_one (hs.preimage (continuous_const_add (ρ x)).measurable)]
          rfl
        simp_rw [hl]
        exact (measurable_const.indicator hm).lintegral_prod_right' }
  have hprob : ∀ x : H₁, IsProbabilityMeasure (κ x) := fun x ↦
    (Measure.isProbabilityMeasure_map_iff (continuous_const_add (ρ x)).measurable.aemeasurable).mpr
      inferInstance
  have : ProbabilityTheory.IsMarkovKernel κ := ⟨hprob⟩
  have hY : Measurable (fun ω ↦ ρ (X ω) + ε ω) := (hρ.comp hX).add hε
  have hcomp : P.map (fun ω ↦ (X ω, ρ (X ω) + ε ω)) = (P.map X) ⊗ₘ κ := by
    have hfm : Measurable (fun p : H₁ × H₂ ↦ (p.1, ρ p.1 + p.2)) :=
      measurable_fst.prodMk hadd
    have hmap : P.map (fun ω ↦ (X ω, ρ (X ω) + ε ω)) =
        ((P.map X).prod (P.map ε)).map (fun p : H₁ × H₂ ↦ (p.1, ρ p.1 + p.2)) := by
      have hp1 : (fun ω ↦ (X ω, ρ (X ω) + ε ω)) =
          (fun p : H₁ × H₂ ↦ (p.1, ρ p.1 + p.2)) ∘ (fun ω ↦ (X ω, ε ω)) := rfl
      rw [hp1, ← Measure.map_map hfm (hX.prodMk hε),
        (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hε.aemeasurable).mp hind]
    rw [hmap]
    ext s hs
    rw [Measure.map_apply hfm hs, Measure.prod_apply (hfm hs), Measure.compProd_apply hs]
    refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hsx : MeasurableSet (Prod.mk x ⁻¹' s) := hs.preimage measurable_prodMk_left
    dsimp only
    rw [show κ x (Prod.mk x ⁻¹' s) = νε ((fun e ↦ ρ x + e) ⁻¹' (Prod.mk x ⁻¹' s)) from
      Measure.map_apply (continuous_const_add (ρ x)).measurable hsx]
    rfl
  exact ProbabilityTheory.condDistrib_ae_eq_of_measure_eq_compProd hX.aemeasurable hY.aemeasurable
    hcomp

theorem condProb_model_ae_eq
    {H₁ H₂ Ω : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [MeasurableSpace H₁] [BorelSpace H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [MeasurableSpace H₂] [BorelSpace H₂]
    [SecondCountableTopology H₂] [StandardBorelSpace H₂] [Nonempty H₂]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : RegressionModel P (H₁ := H₁) (H₂ := H₂)) (A : Set H₂) :
    (fun ω ↦ condProb M.Ystar M.Xstar P A (M.Xstar ω)) =ᵐ[P]
      fun ω ↦ trueCondProb M.ρ (P.map M.εstar) A (M.Xstar ω) := by
  have hae := condDistrib_add_ae_eq M.measurable_ρ M.measurable_Xstar M.measurable_εstar
    M.indep_Xstar_εstar
  have hae' : ∀ᵐ ω ∂P,
      ProbabilityTheory.condDistrib M.Ystar M.Xstar P (M.Xstar ω) =
        (P.map M.εstar).map (fun e ↦ M.ρ (M.Xstar ω) + e) :=
    ae_of_ae_map M.measurable_Xstar.aemeasurable hae
  filter_upwards [hae'] with ω hω
  simp only [condProb_def, trueCondProb_def]
  rw [hω]

end ConditionalProbability

section AlgorithmBoot

/-- **Estimated residuals** `ε̂_{k,n} = Y_k - ρ̂ₙ(X_k)` (Algorithms 1 & 2). -/
def hatEps
    {H₁ H₂ Ω : Type*} [Sub H₂]
    (ρHat : ℕ → Ω → H₁ → H₂) (X : ℤ → Ω → H₁) (Y : ℤ → Ω → H₂)
    (n k : ℕ) (ω : Ω) : H₂ :=
  Y (k : ℤ) ω - ρHat n ω (X (k : ℤ) ω)

@[simp]
theorem hatEps_apply
    {H₁ H₂ Ω : Type*} [Sub H₂]
    (ρHat : ℕ → Ω → H₁ → H₂) (X : ℤ → Ω → H₁) (Y : ℤ → Ω → H₂)
    (n k : ℕ) (ω : Ω) :
    hatEps ρHat X Y n k ω = Y (k : ℤ) ω - ρHat n ω (X (k : ℤ) ω) := by rfl

/-- **Algorithm 1 (`boot`):** residual bootstrap estimator
`P̂ₙ^B(Y ∈ A | X = x) = n⁻¹ ∑_{k=0}^{n-1} 1{ρ̂ₙ(x) + ε̂_{k,n} ∈ A}`. -/
noncomputable def hatPB
    {H₁ H₂ Ω : Type*} [Add H₂] [Sub H₂]
    (ρHat : ℕ → Ω → H₁ → H₂) (X : ℤ → Ω → H₁) (Y : ℤ → Ω → H₂)
    (n : ℕ) (ω : Ω) (A : Set H₂) (x : H₁) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
    Set.indicator A (fun _ ↦ (1 : ℝ)) (ρHat n ω x + hatEps ρHat X Y n k ω)

theorem hatPB_def
    {H₁ H₂ Ω : Type*} [Add H₂] [Sub H₂]
    (ρHat : ℕ → Ω → H₁ → H₂) (X : ℤ → Ω → H₁) (Y : ℤ → Ω → H₂)
    (n : ℕ) (ω : Ω) (A : Set H₂) (x : H₁) :
    hatPB ρHat X Y n ω A x = (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
      Set.indicator A (fun _ ↦ (1 : ℝ)) (ρHat n ω x + hatEps ρHat X Y n k ω) := by rfl

theorem hatPB_nonneg
    {H₁ H₂ Ω : Type*} [Add H₂] [Sub H₂]
    (ρHat : ℕ → Ω → H₁ → H₂) (X : ℤ → Ω → H₁) (Y : ℤ → Ω → H₂)
    (n : ℕ) (ω : Ω) (A : Set H₂) (x : H₁) :
    0 ≤ hatPB ρHat X Y n ω A x := by
  rw [hatPB_def]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) ?_
  exact Finset.sum_nonneg fun k _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _

theorem hatPB_le_one
    {H₁ H₂ Ω : Type*} [Add H₂] [Sub H₂]
    (ρHat : ℕ → Ω → H₁ → H₂) (X : ℤ → Ω → H₁) (Y : ℤ → Ω → H₂)
    (n : ℕ) (ω : Ω) (A : Set H₂) (x : H₁) :
    hatPB ρHat X Y n ω A x ≤ 1 := by
  rw [hatPB_def]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hsum : ∑ k ∈ Finset.range n,
      Set.indicator A (fun _ ↦ (1 : ℝ)) (ρHat n ω x + hatEps ρHat X Y n k ω) ≤ n := by
    calc ∑ k ∈ Finset.range n,
          Set.indicator A (fun _ ↦ (1 : ℝ)) (ρHat n ω x + hatEps ρHat X Y n k ω)
        ≤ ∑ _k ∈ Finset.range n, (1 : ℝ) :=
          Finset.sum_le_sum fun k _ ↦
            Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) _
      _ = (n : ℝ) := by simp
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  calc (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
        Set.indicator A (fun _ ↦ (1 : ℝ)) (ρHat n ω x + hatEps ρHat X Y n k ω)
      ≤ (n : ℝ)⁻¹ * (n : ℝ) := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)
    _ = 1 := inv_mul_cancel₀ hn_pos.ne'

theorem hatPB_mono
    {H₁ H₂ Ω : Type*} [Add H₂] [Sub H₂]
    (ρHat : ℕ → Ω → H₁ → H₂) (X : ℤ → Ω → H₁) (Y : ℤ → Ω → H₂)
    (n : ℕ) (ω : Ω) {A B : Set H₂} (hAB : A ⊆ B) (x : H₁) :
    hatPB ρHat X Y n ω A x ≤ hatPB ρHat X Y n ω B x := by
  rw [hatPB_def, hatPB_def]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))
  exact Finset.sum_le_sum fun k _ ↦ Set.indicator_le_indicator_of_subset hAB (fun _ ↦ zero_le_one) _

end AlgorithmBoot

section AlgorithmGaussHilbert

/-- **Empirical centered covariance operator of estimated residuals (``)** in
nuclear space `TauCeti.NuclearOperator ℝ H₂ H₂`. -/
noncomputable def hatGammaNuclear
    {H₁ H₂ Ω : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (ρHat : ℕ → Ω → H₁ → H₂) (X : ℤ → Ω → H₁) (Y : ℤ → Ω → H₂) (n : ℕ) (ω : Ω) :
    TauCeti.NuclearOperator ℝ H₂ H₂ :=
  empiricalCovarianceNuclear (fun k ω' ↦ hatEps ρHat X Y n k ω') n ω

theorem hatGammaNuclear_def
    {H₁ H₂ Ω : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (ρHat : ℕ → Ω → H₁ → H₂) (X : ℤ → Ω → H₁) (Y : ℤ → Ω → H₂) (n : ℕ) (ω : Ω) :
    hatGammaNuclear ρHat X Y n ω =
      empiricalCovarianceNuclear (fun k ω' ↦ hatEps ρHat X Y n k ω') n ω := by rfl

/-- Bounded linear operator underlying `hatGammaNuclear`. -/
noncomputable def hatGammaCLM
    {H₁ H₂ Ω : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (ρHat : ℕ → Ω → H₁ → H₂) (X : ℤ → Ω → H₁) (Y : ℤ → Ω → H₂) (n : ℕ) (ω : Ω) :
    H₂ →L[ℝ] H₂ :=
  (hatGammaNuclear ρHat X Y n ω).toContinuousLinearMap

theorem hatGammaCLM_def
    {H₁ H₂ Ω : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (ρHat : ℕ → Ω → H₁ → H₂) (X : ℤ → Ω → H₁) (Y : ℤ → Ω → H₂) (n : ℕ) (ω : Ω) :
    hatGammaCLM ρHat X Y n ω = (hatGammaNuclear ρHat X Y n ω).toContinuousLinearMap := by rfl

theorem hatGammaCLM_apply
    {H₁ H₂ Ω : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (ρHat : ℕ → Ω → H₁ → H₂) (X : ℤ → Ω → H₁) (Y : ℤ → Ω → H₂) (n : ℕ) (ω : Ω) (v : H₂) :
    hatGammaCLM ρHat X Y n ω v =
      (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n,
        ⟪hatEps ρHat X Y n k ω - (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, hatEps ρHat X Y n j ω, v⟫_ℝ •
          (hatEps ρHat X Y n k ω - (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, hatEps ρHat X Y n j ω) :=
  toContinuousLinearMap_empiricalCovarianceNuclear_apply _ n ω v

theorem isPositive_hatGammaCLM
    {H₁ H₂ Ω : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (ρHat : ℕ → Ω → H₁ → H₂) (X : ℤ → Ω → H₁) (Y : ℤ → Ω → H₂) (n : ℕ) (ω : Ω) :
    (hatGammaCLM ρHat X Y n ω).IsPositive := by
  have hsymm : ((hatGammaCLM ρHat X Y n ω : H₂ →L[ℝ] H₂) : H₂ →ₗ[ℝ] H₂).IsSymmetric := by
    intro u v
    simp only [ContinuousLinearMap.coe_coe, hatGammaCLM_apply, inner_smul_left, inner_smul_right,
      sum_inner, inner_sum, Finset.mul_sum, RCLike.conj_to_real]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [real_inner_comm u, mul_comm (⟪_, v⟫_ℝ)]
  refine ⟨hsymm, fun u ↦ ?_⟩
  change 0 ≤ ⟪hatGammaCLM ρHat X Y n ω u, u⟫_ℝ
  simp only [hatGammaCLM_apply, inner_smul_left, RCLike.conj_to_real, sum_inner]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) ?_
  refine Finset.sum_nonneg fun k _ ↦ ?_
  exact mul_self_nonneg _

/-- Conditional Gaussian noise distribution `ε^{(n)} | sample` in a separable Hilbert space. -/
noncomputable def gaussNoiseLawHilbert
    {H₁ H₂ Ω : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [SecondCountableTopology H₂] [MeasurableSpace H₂] [BorelSpace H₂]
    (ρHat : ℕ → Ω → H₁ → H₂) (X : ℤ → Ω → H₁) (Y : ℤ → Ω → H₂) (n : ℕ) (ω : Ω) :
    Measure H₂ :=
  ProbabilityTheory.hilbertGaussian 0 (hatGammaCLM ρHat X Y n ω)

theorem gaussNoiseLawHilbert_def
    {H₁ H₂ Ω : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [SecondCountableTopology H₂] [MeasurableSpace H₂] [BorelSpace H₂]
    (ρHat : ℕ → Ω → H₁ → H₂) (X : ℤ → Ω → H₁) (Y : ℤ → Ω → H₂) (n : ℕ) (ω : Ω) :
    gaussNoiseLawHilbert ρHat X Y n ω =
      ProbabilityTheory.hilbertGaussian 0 (hatGammaCLM ρHat X Y n ω) := by rfl

/-- Conditional Gaussian predictive distribution `ρ̂ₙ(x) + ε^{(n)} | (sample, x)` in Hilbert
space `H₂`. -/
noncomputable def gaussPredLawHilbert
    {H₁ H₂ Ω : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [SecondCountableTopology H₂] [MeasurableSpace H₂] [BorelSpace H₂]
    (ρHat : ℕ → Ω → H₁ → H₂) (X : ℤ → Ω → H₁) (Y : ℤ → Ω → H₂)
    (n : ℕ) (ω : Ω) (x : H₁) : Measure H₂ :=
  ProbabilityTheory.hilbertGaussian (ρHat n ω x) (hatGammaCLM ρHat X Y n ω)

theorem gaussPredLawHilbert_def
    {H₁ H₂ Ω : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [SecondCountableTopology H₂] [MeasurableSpace H₂] [BorelSpace H₂]
    (ρHat : ℕ → Ω → H₁ → H₂) (X : ℤ → Ω → H₁) (Y : ℤ → Ω → H₂)
    (n : ℕ) (ω : Ω) (x : H₁) :
    gaussPredLawHilbert ρHat X Y n ω x =
      ProbabilityTheory.hilbertGaussian (ρHat n ω x) (hatGammaCLM ρHat X Y n ω) := by rfl

/-- **Algorithm 2 (`Gauss`, Hilbert `H₂`):**
`P̂ₙ^G(Y ∈ A | X = x) = P(ρ̂ₙ(x) + ε^{(n)} ∈ A | sample, X = x)`. -/
noncomputable def hatPGaussHilbert
    {H₁ H₂ Ω : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [SecondCountableTopology H₂] [MeasurableSpace H₂] [BorelSpace H₂]
    (ρHat : ℕ → Ω → H₁ → H₂) (X : ℤ → Ω → H₁) (Y : ℤ → Ω → H₂)
    (n : ℕ) (ω : Ω) (A : Set H₂) (x : H₁) : ℝ :=
  (gaussPredLawHilbert ρHat X Y n ω x).real A

theorem hatPGaussHilbert_def
    {H₁ H₂ Ω : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [SecondCountableTopology H₂] [MeasurableSpace H₂] [BorelSpace H₂]
    (ρHat : ℕ → Ω → H₁ → H₂) (X : ℤ → Ω → H₁) (Y : ℤ → Ω → H₂)
    (n : ℕ) (ω : Ω) (A : Set H₂) (x : H₁) :
    hatPGaussHilbert ρHat X Y n ω A x = (gaussPredLawHilbert ρHat X Y n ω x).real A := by rfl

scoped instance isProbabilityMeasure_gaussNoiseLawHilbert
    {H₁ H₂ Ω : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [SecondCountableTopology H₂] [MeasurableSpace H₂] [BorelSpace H₂]
    (ρHat : ℕ → Ω → H₁ → H₂) (X : ℤ → Ω → H₁) (Y : ℤ → Ω → H₂) (n : ℕ) (ω : Ω) :
    IsProbabilityMeasure (gaussNoiseLawHilbert ρHat X Y n ω) := by
  dsimp only [gaussNoiseLawHilbert]
  infer_instance

scoped instance isProbabilityMeasure_gaussPredLawHilbert
    {H₁ H₂ Ω : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [SecondCountableTopology H₂] [MeasurableSpace H₂] [BorelSpace H₂]
    (ρHat : ℕ → Ω → H₁ → H₂) (X : ℤ → Ω → H₁) (Y : ℤ → Ω → H₂)
    (n : ℕ) (ω : Ω) (x : H₁) :
    IsProbabilityMeasure (gaussPredLawHilbert ρHat X Y n ω x) := by
  dsimp only [gaussPredLawHilbert]
  infer_instance

theorem gaussPredLawHilbert_eq_map_add
    {H₁ H₂ Ω : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [SecondCountableTopology H₂] [MeasurableSpace H₂] [BorelSpace H₂]
    (ρHat : ℕ → Ω → H₁ → H₂) (X : ℤ → Ω → H₁) (Y : ℤ → Ω → H₂)
    (n : ℕ) (ω : Ω) (x : H₁) :
    gaussPredLawHilbert ρHat X Y n ω x =
      (gaussNoiseLawHilbert ρHat X Y n ω).map (fun e ↦ ρHat n ω x + e) := by
  let C : H₂ →L[ℝ] H₂ := hatGammaCLM ρHat X Y n ω
  have hpos : C.IsPositive := isPositive_hatGammaCLM ρHat X Y n ω
  have htc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H₂ H₂).finiteSubmodule :=
    (TauCeti.mem_nuclearOperators_iff_mem_traceClass (𝕜 := ℝ) (E := H₂) (F := H₂)).1
      (hatGammaNuclear ρHat X Y n ω).toContinuousLinearMap_mem
  have hp : IsProbabilityMeasure
      ((gaussNoiseLawHilbert ρHat X Y n ω).map (fun e ↦ ρHat n ω x + e)) :=
    (Measure.isProbabilityMeasure_map_iff
      (continuous_const_add _).measurable.aemeasurable).mpr inferInstance
  refine Measure.ext_of_charFun ?_
  ext t
  dsimp only [gaussPredLawHilbert, gaussNoiseLawHilbert]
  rw [charFun_map_const_add, charFun_hilbertGaussian (ρHat n ω x) hpos htc t,
    charFun_hilbertGaussian 0 hpos htc t, inner_zero_right, Complex.ofReal_zero, zero_mul,
    zero_sub, ← Complex.exp_add]
  congr 1
  rw [real_inner_comm t (ρHat n ω x)]
  ring

theorem hatPGaussHilbert_nonneg
    {H₁ H₂ Ω : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [SecondCountableTopology H₂] [MeasurableSpace H₂] [BorelSpace H₂]
    (ρHat : ℕ → Ω → H₁ → H₂) (X : ℤ → Ω → H₁) (Y : ℤ → Ω → H₂)
    (n : ℕ) (ω : Ω) (A : Set H₂) (x : H₁) :
    0 ≤ hatPGaussHilbert ρHat X Y n ω A x :=
  measureReal_nonneg

theorem hatPGaussHilbert_le_one
    {H₁ H₂ Ω : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [SecondCountableTopology H₂] [MeasurableSpace H₂] [BorelSpace H₂]
    (ρHat : ℕ → Ω → H₁ → H₂) (X : ℤ → Ω → H₁) (Y : ℤ → Ω → H₂)
    (n : ℕ) (ω : Ω) (A : Set H₂) (x : H₁) :
    hatPGaussHilbert ρHat X Y n ω A x ≤ 1 :=
  measureReal_le_one

theorem hatPGaussHilbert_mono
    {H₁ H₂ Ω : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [SecondCountableTopology H₂] [MeasurableSpace H₂] [BorelSpace H₂]
    (ρHat : ℕ → Ω → H₁ → H₂) (X : ℤ → Ω → H₁) (Y : ℤ → Ω → H₂)
    (n : ℕ) (ω : Ω) {A B : Set H₂} (hAB : A ⊆ B) (x : H₁) :
    hatPGaussHilbert ρHat X Y n ω A x ≤ hatPGaussHilbert ρHat X Y n ω B x :=
  measureReal_mono hAB

end AlgorithmGaussHilbert

section AlgorithmGaussContinuous

/-- Sample mean curve `r̄ₙ = n⁻¹ ∑_{k < n} r_k` in `C(unitInterval, ℝ)`. -/
noncomputable def hatMeanEpsC (r : ℕ → C(unitInterval, ℝ)) (n : ℕ) : C(unitInterval, ℝ) :=
  (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, r k

theorem hatMeanEpsC_def (r : ℕ → C(unitInterval, ℝ)) (n : ℕ) :
    hatMeanEpsC r n = (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, r k := by rfl

theorem hatMeanEpsC_apply (r : ℕ → C(unitInterval, ℝ)) (n : ℕ) (t : unitInterval) :
    hatMeanEpsC r n t = (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, r k t := by
  simp [hatMeanEpsC, smul_eq_mul]

/-- Empirical residual covariance kernel
`Γ̂(t, s) = n⁻¹ ∑_{k=0}^{n-1} (r_k(t) - r̄ₙ(t)) (r_k(s) - r̄ₙ(s))` on `C(unitInterval, ℝ)`. -/
noncomputable def hatGammaC (r : ℕ → C(unitInterval, ℝ)) (n : ℕ) (t s : unitInterval) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (r k t - hatMeanEpsC r n t) * (r k s - hatMeanEpsC r n s)

theorem hatGammaC_def (r : ℕ → C(unitInterval, ℝ)) (n : ℕ) (t s : unitInterval) :
    hatGammaC r n t s =
      (n : ℝ)⁻¹ *
        ∑ k ∈ Finset.range n, (r k t - hatMeanEpsC r n t) * (r k s - hatMeanEpsC r n s) := by
  rfl

/-- Conditional increment variance
`Vₙ²(t, s) = Γ̂(t, t) - 2 Γ̂(t, s) + Γ̂(s, s)` (Assumption `a:consist2C`(b)). -/
noncomputable def varDiffHatGammaC (r : ℕ → C(unitInterval, ℝ)) (n : ℕ) (t s : unitInterval) : ℝ :=
  hatGammaC r n t t - 2 * hatGammaC r n t s + hatGammaC r n s s

theorem varDiffHatGammaC_def (r : ℕ → C(unitInterval, ℝ)) (n : ℕ) (t s : unitInterval) :
    varDiffHatGammaC r n t s =
      hatGammaC r n t t - 2 * hatGammaC r n t s + hatGammaC r n s s := by rfl

theorem varDiffHatGammaC_eq (r : ℕ → C(unitInterval, ℝ)) (n : ℕ) (t s : unitInterval) :
    varDiffHatGammaC r n t s =
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
        ((r k t - hatMeanEpsC r n t) - (r k s - hatMeanEpsC r n s)) ^ 2 := by
  simp only [varDiffHatGammaC, hatGammaC_def, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

theorem varDiffHatGammaC_nonneg (r : ℕ → C(unitInterval, ℝ)) (n : ℕ) (t s : unitInterval) :
    0 ≤ varDiffHatGammaC r n t s := by
  rw [varDiffHatGammaC_eq]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)

/-- Product of `n` i.i.d. standard normal random variables on `Fin n → ℝ`. -/
noncomputable def stdNormalFinMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ ProbabilityTheory.gaussianReal 0 1

scoped instance isProbabilityMeasure_stdNormalFinMeasure (n : ℕ) :
    IsProbabilityMeasure (stdNormalFinMeasure n) := by
  dsimp only [stdNormalFinMeasure]
  infer_instance

/-- Distribution of a weighted sum of `n` i.i.d. standard normals. -/
private lemma map_sum_mul_stdNormalFinMeasure (n : ℕ) (a : Fin n → ℝ) :
    (stdNormalFinMeasure n).map (fun z : Fin n → ℝ ↦ ∑ k : Fin n, a k * z k) =
      ProbabilityTheory.gaussianReal 0
        (NNReal.mk (∑ k : Fin n, a k ^ 2) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) := by
  have hind : iIndepFun (fun k (z : Fin n → ℝ) ↦ z k) (stdNormalFinMeasure n) :=
    ProbabilityTheory.iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hlaw : ∀ k : Fin n, HasLaw (fun z : Fin n → ℝ ↦ z k)
      (ProbabilityTheory.gaussianReal 0 1) (stdNormalFinMeasure n) := fun k ↦
    ⟨(measurable_pi_apply k).aemeasurable,
      (measurePreserving_eval (fun _ : Fin n ↦ ProbabilityTheory.gaussianReal 0 1) k).map_eq⟩
  have hscaled : ∀ k : Fin n, HasLaw (fun z : Fin n → ℝ ↦ a k * z k)
      (ProbabilityTheory.gaussianReal 0 (NNReal.mk (a k ^ 2) (sq_nonneg _)))
      (stdNormalFinMeasure n) := by
    intro k
    have hmul := ProbabilityTheory.gaussianReal_const_mul (hlaw k) (a k)
    refine ⟨hmul.aemeasurable, ?_⟩
    rw [hmul.map_eq, mul_zero, mul_one]
  have hind_scaled : iIndepFun (fun k (z : Fin n → ℝ) ↦ a k * z k) (stdNormalFinMeasure n) :=
    hind.comp (fun k x ↦ a k * x) (fun k ↦ measurable_const.mul measurable_id)
  have hgauss : ∀ k : Fin n, HasGaussianLaw (fun z : Fin n → ℝ ↦ a k * z k)
      (stdNormalFinMeasure n) := fun k ↦ (hscaled k).hasGaussianLaw
  have hsum := hind_scaled.hasGaussianLaw_fun_sum hgauss
  have hmean : ∫ z, (∑ k : Fin n, a k * z k) ∂stdNormalFinMeasure n = 0 := by
    rw [integral_finsetSum _ fun k _ ↦ (hscaled k).hasGaussianLaw.integrable]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hi : ∫ x, x ∂((stdNormalFinMeasure n).map fun z ↦ a k * z k) =
        ∫ z, a k * z k ∂stdNormalFinMeasure n :=
      integral_map (measurable_const.mul (measurable_pi_apply k)).aemeasurable
        aestronglyMeasurable_id
    rw [← hi, (hscaled k).map_eq, integral_id_gaussianReal]
  have hvar_eq : Var[fun z : Fin n → ℝ ↦ ∑ k : Fin n, a k * z k; stdNormalFinMeasure n] =
      ∑ k : Fin n, a k ^ 2 := by
    rw [← Finset.sum_fn Finset.univ (fun k (z : Fin n → ℝ) ↦ a k * z k),
      IndepFun.variance_sum]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hv : Var[fun z : Fin n → ℝ ↦ a k * z k; stdNormalFinMeasure n] =
          Var[id; (stdNormalFinMeasure n).map fun z ↦ a k * z k] := by
        rw [variance_map aemeasurable_id
          (measurable_const.mul (measurable_pi_apply k)).aemeasurable]
        rfl
      rw [hv, (hscaled k).map_eq, variance_id_gaussianReal]
      rfl
    · intro k _; exact (hscaled k).hasGaussianLaw.memLp_two
    · intro j _ k _ hjk; exact hind_scaled.indepFun hjk
  rw [hsum.map_eq_gaussianReal, hmean, hvar_eq]
  congr 1
  exact NNReal.coe_injective (Real.coe_toNNReal _ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Exact continuous-path realization of the centered Gaussian residual process:
`z ↦ n^{-1/2} ∑_{k=0}^{n-1} z_k (r_k - r̄ₙ)` in `C(unitInterval, ℝ)`. -/
noncomputable def gaussResidualNoiseMapC
    (r : ℕ → C(unitInterval, ℝ)) (n : ℕ) (z : Fin n → ℝ) : C(unitInterval, ℝ) :=
  (Real.sqrt (n : ℝ))⁻¹ • ∑ k : Fin n, z k • (r k.1 - hatMeanEpsC r n)

theorem gaussResidualNoiseMapC_def
    (r : ℕ → C(unitInterval, ℝ)) (n : ℕ) (z : Fin n → ℝ) :
    gaussResidualNoiseMapC r n z =
      (Real.sqrt (n : ℝ))⁻¹ • ∑ k : Fin n, z k • (r k.1 - hatMeanEpsC r n) := by rfl

theorem gaussResidualNoiseMapC_apply
    (r : ℕ → C(unitInterval, ℝ)) (n : ℕ) (z : Fin n → ℝ) (t : unitInterval) :
    gaussResidualNoiseMapC r n z t =
      (Real.sqrt (n : ℝ))⁻¹ * ∑ k : Fin n, z k * (r k.1 t - hatMeanEpsC r n t) := by
  simp [gaussResidualNoiseMapC, smul_eq_mul]

theorem continuous_gaussResidualNoiseMapC (r : ℕ → C(unitInterval, ℝ)) (n : ℕ) :
    Continuous (gaussResidualNoiseMapC r n) := by
  refine continuous_const_smul _ |>.comp ?_
  exact continuous_finsetSum Finset.univ fun k _ ↦ (continuous_apply k).smul continuous_const

theorem measurable_gaussResidualNoiseMapC (r : ℕ → C(unitInterval, ℝ)) (n : ℕ) :
    Measurable (gaussResidualNoiseMapC r n) :=
  (continuous_gaussResidualNoiseMapC r n).measurable

/-- Conditional Gaussian noise law on `C(unitInterval, ℝ)` generated from residuals `r`. -/
noncomputable def gaussNoiseLawC (r : ℕ → C(unitInterval, ℝ)) (n : ℕ) :
    Measure C(unitInterval, ℝ) :=
  (stdNormalFinMeasure n).map (gaussResidualNoiseMapC r n)

theorem gaussNoiseLawC_def (r : ℕ → C(unitInterval, ℝ)) (n : ℕ) :
    gaussNoiseLawC r n = (stdNormalFinMeasure n).map (gaussResidualNoiseMapC r n) := by rfl

scoped instance isProbabilityMeasure_gaussNoiseLawC (r : ℕ → C(unitInterval, ℝ)) (n : ℕ) :
    IsProbabilityMeasure (gaussNoiseLawC r n) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_gaussResidualNoiseMapC r n).aemeasurable).mpr
    inferInstance

/-- Conditional Gaussian predictive law on `C(unitInterval, ℝ)`. -/
noncomputable def gaussPredLawC
    {H₁ Ω : Type*}
    (ρHat : ℕ → Ω → H₁ → C(unitInterval, ℝ))
    (X : ℤ → Ω → H₁) (Y : ℤ → Ω → C(unitInterval, ℝ))
    (n : ℕ) (ω : Ω) (x : H₁) : Measure C(unitInterval, ℝ) :=
  (gaussNoiseLawC (fun k ↦ hatEps ρHat X Y n k ω) n).map (fun e ↦ ρHat n ω x + e)

theorem gaussPredLawC_def
    {H₁ Ω : Type*}
    (ρHat : ℕ → Ω → H₁ → C(unitInterval, ℝ))
    (X : ℤ → Ω → H₁) (Y : ℤ → Ω → C(unitInterval, ℝ))
    (n : ℕ) (ω : Ω) (x : H₁) :
    gaussPredLawC ρHat X Y n ω x =
      (gaussNoiseLawC (fun k ↦ hatEps ρHat X Y n k ω) n).map (fun e ↦ ρHat n ω x + e) := by
  rfl

scoped instance isProbabilityMeasure_gaussPredLawC
    {H₁ Ω : Type*}
    (ρHat : ℕ → Ω → H₁ → C(unitInterval, ℝ))
    (X : ℤ → Ω → H₁) (Y : ℤ → Ω → C(unitInterval, ℝ))
    (n : ℕ) (ω : Ω) (x : H₁) :
    IsProbabilityMeasure (gaussPredLawC ρHat X Y n ω x) :=
  (Measure.isProbabilityMeasure_map_iff
    (continuous_const_add (ρHat n ω x)).measurable.aemeasurable).mpr inferInstance

/-- **Algorithm 2 (`Gauss`, `C[0,1]`):**
`P̂ₙ^G(Y ∈ A | X = x) = P(ρ̂ₙ(x) + ε^{(n)} ∈ A | sample, X = x)`. -/
noncomputable def hatPGaussC
    {H₁ Ω : Type*}
    (ρHat : ℕ → Ω → H₁ → C(unitInterval, ℝ))
    (X : ℤ → Ω → H₁) (Y : ℤ → Ω → C(unitInterval, ℝ))
    (n : ℕ) (ω : Ω) (A : Set C(unitInterval, ℝ)) (x : H₁) : ℝ :=
  (gaussPredLawC ρHat X Y n ω x).real A

theorem hatPGaussC_def
    {H₁ Ω : Type*}
    (ρHat : ℕ → Ω → H₁ → C(unitInterval, ℝ))
    (X : ℤ → Ω → H₁) (Y : ℤ → Ω → C(unitInterval, ℝ))
    (n : ℕ) (ω : Ω) (A : Set C(unitInterval, ℝ)) (x : H₁) :
    hatPGaussC ρHat X Y n ω A x = (gaussPredLawC ρHat X Y n ω x).real A := by rfl

theorem hatPGaussC_nonneg
    {H₁ Ω : Type*}
    (ρHat : ℕ → Ω → H₁ → C(unitInterval, ℝ))
    (X : ℤ → Ω → H₁) (Y : ℤ → Ω → C(unitInterval, ℝ))
    (n : ℕ) (ω : Ω) (A : Set C(unitInterval, ℝ)) (x : H₁) :
    0 ≤ hatPGaussC ρHat X Y n ω A x :=
  measureReal_nonneg

theorem hatPGaussC_le_one
    {H₁ Ω : Type*}
    (ρHat : ℕ → Ω → H₁ → C(unitInterval, ℝ))
    (X : ℤ → Ω → H₁) (Y : ℤ → Ω → C(unitInterval, ℝ))
    (n : ℕ) (ω : Ω) (A : Set C(unitInterval, ℝ)) (x : H₁) :
    hatPGaussC ρHat X Y n ω A x ≤ 1 :=
  measureReal_le_one

theorem hatPGaussC_mono
    {H₁ Ω : Type*}
    (ρHat : ℕ → Ω → H₁ → C(unitInterval, ℝ))
    (X : ℤ → Ω → H₁) (Y : ℤ → Ω → C(unitInterval, ℝ))
    (n : ℕ) (ω : Ω) {A B : Set C(unitInterval, ℝ)} (hAB : A ⊆ B) (x : H₁) :
    hatPGaussC ρHat X Y n ω A x ≤ hatPGaussC ρHat X Y n ω B x :=
  measureReal_mono hAB

/-- Under `gaussNoiseLawC r n`, every finite increment `γ(t) - γ(s)` is centered Gaussian with
variance `varDiffHatGammaC r n t s`. -/
theorem map_sub_eval_gaussNoiseLawC
    (r : ℕ → C(unitInterval, ℝ)) (n : ℕ) (t s : unitInterval) :
    (gaussNoiseLawC r n).map (fun γ : C(unitInterval, ℝ) ↦ γ t - γ s) =
      ProbabilityTheory.gaussianReal 0 ⟨varDiffHatGammaC r n t s,
        varDiffHatGammaC_nonneg r n t s⟩ := by
  have hm_diff : Measurable (fun γ : C(unitInterval, ℝ) ↦ γ t - γ s) := by fun_prop
  rw [gaussNoiseLawC, Measure.map_map hm_diff (measurable_gaussResidualNoiseMapC r n)]
  let a : Fin n → ℝ := fun k ↦
    (Real.sqrt (n : ℝ))⁻¹ * ((r k.1 t - hatMeanEpsC r n t) - (r k.1 s - hatMeanEpsC r n s))
  have hcomp : (fun γ : C(unitInterval, ℝ) ↦ γ t - γ s) ∘ gaussResidualNoiseMapC r n =
      fun z : Fin n → ℝ ↦ ∑ k : Fin n, a k * z k := by
    ext z
    simp only [Function.comp_apply, gaussResidualNoiseMapC_apply, ← mul_sub,
      ← Finset.sum_sub_distrib, Finset.mul_sum, a]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hvar : ∑ k : Fin n, a k ^ 2 = varDiffHatGammaC r n t s := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [varDiffHatGammaC, hatGammaC]
    have hsq : ∀ k : Fin n, a k ^ 2 =
        (n : ℝ)⁻¹ * ((r k.1 t - hatMeanEpsC r n t) - (r k.1 s - hatMeanEpsC r n s)) ^ 2 := by
      intro k
      simp only [a, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    simp_rw [hsq, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j ↦
      ((r j t - hatMeanEpsC r n t) - (r j s - hatMeanEpsC r n s)) ^ 2) n]
    exact (varDiffHatGammaC_eq r n t s).symm
  rw [hcomp, map_sum_mul_stdNormalFinMeasure n a]
  congr 1; exact NNReal.coe_injective hvar

/-- Under `ContinuousMap.toLp 2 μ ℝ`, `gaussNoiseLawC r n` pushes forward to the Hilbert
Gaussian measure `hilbertGaussian 0 hatGamma_{L²}` in `Lp ℝ 2 μ`. -/
theorem map_toLp_gaussNoiseLawC_eq_hilbertGaussian
    (μ : Measure unitInterval) [IsFiniteMeasure μ]
    [MeasurableSpace (MeasureTheory.Lp ℝ 2 μ)]
    [BorelSpace (MeasureTheory.Lp ℝ 2 μ)]
    [SecondCountableTopology (MeasureTheory.Lp ℝ 2 μ)]
    (r : ℕ → C(unitInterval, ℝ)) (n : ℕ) :
    (gaussNoiseLawC r n).map (ContinuousMap.toLp 2 μ ℝ) =
      ProbabilityTheory.hilbertGaussian 0
        (empiricalCovarianceNuclear
          (fun k (_ : Unit) ↦ ContinuousMap.toLp 2 μ ℝ (r k))
          n ()).toContinuousLinearMap := by
  let L : C(unitInterval, ℝ) →L[ℝ] MeasureTheory.Lp ℝ 2 μ :=
    ContinuousMap.toLp 2 μ ℝ
  let C : MeasureTheory.Lp ℝ 2 μ →L[ℝ] MeasureTheory.Lp ℝ 2 μ :=
    (empiricalCovarianceNuclear (fun k (_ : Unit) ↦ L (r k)) n ()).toContinuousLinearMap
  have hpos : C.IsPositive := by
    refine ⟨fun u v ↦ ?_, fun u ↦ ?_⟩
    · simp only [C, ContinuousLinearMap.coe_coe,
        toContinuousLinearMap_empiricalCovarianceNuclear_apply, inner_smul_left, inner_smul_right,
        sum_inner, inner_sum, Finset.mul_sum, RCLike.conj_to_real]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [real_inner_comm u, mul_comm (⟪_, v⟫_ℝ)]
    · change 0 ≤ ⟪C u, u⟫_ℝ
      simp only [C, toContinuousLinearMap_empiricalCovarianceNuclear_apply, inner_smul_left,
        RCLike.conj_to_real, sum_inner]
      refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) ?_
      refine Finset.sum_nonneg fun k _ ↦ ?_
      exact mul_self_nonneg _
  have htc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge
      (MeasureTheory.Lp ℝ 2 μ) (MeasureTheory.Lp ℝ 2 μ)).finiteSubmodule :=
    (TauCeti.mem_nuclearOperators_iff_mem_traceClass (𝕜 := ℝ)
      (E := MeasureTheory.Lp ℝ 2 μ) (F := MeasureTheory.Lp ℝ 2 μ)).1
      (empiricalCovarianceNuclear (fun k (_ : Unit) ↦ L (r k)) n ()).toContinuousLinearMap_mem
  have hp : IsProbabilityMeasure ((gaussNoiseLawC r n).map L) :=
    (Measure.isProbabilityMeasure_map_iff L.continuous.measurable.aemeasurable).mpr inferInstance
  refine Measure.ext_of_charFun ?_
  ext t
  rw [charFun_hilbertGaussian 0 hpos htc t, inner_zero_right, Complex.ofReal_zero, zero_mul,
    zero_sub, gaussNoiseLawC, Measure.map_map L.continuous.measurable
      (measurable_gaussResidualNoiseMapC r n)]
  let rBar : C(unitInterval, ℝ) := hatMeanEpsC r n
  have hLr : ∀ k : Fin n,
      L (r k.1 - rBar) = L (r k.1) - (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, L (r j) := by
    intro k
    rw [map_sub, show L rBar = (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, L (r j) by
      simp [rBar, hatMeanEpsC, map_smul, map_sum]]
  let b : Fin n → ℝ := fun k ↦ (Real.sqrt (n : ℝ))⁻¹ * ⟪L (r k.1 - rBar), t⟫_ℝ
  have hmap_inner : ∀ z : Fin n → ℝ,
      ⟪L (gaussResidualNoiseMapC r n z), t⟫_ℝ = ∑ k : Fin n, b k * z k := by
    intro z
    simp only [gaussResidualNoiseMapC, map_smul, map_sum, inner_smul_left, sum_inner,
      RCLike.conj_to_real, Finset.mul_sum, b]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hinner_eq : (∑ k : Fin n, b k ^ 2) = ⟪C t, t⟫_ℝ := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [C, toContinuousLinearMap_empiricalCovarianceNuclear_apply, b]
    have hsq : ∀ k : Fin n, b k ^ 2 = (n : ℝ)⁻¹ * ⟪L (r k.1 - rBar), t⟫_ℝ ^ 2 := by
      intro k
      simp only [b, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    simp_rw [hsq, hLr, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j ↦
      ⟪L (r j) - (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, L (r i), t⟫_ℝ ^ 2) n]
    simp only [C, toContinuousLinearMap_empiricalCovarianceNuclear_apply, inner_smul_left,
      sum_inner, RCLike.conj_to_real]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sq, real_inner_comm t]
  have hcomp_meas : Measurable (L ∘ gaussResidualNoiseMapC r n) :=
    L.continuous.measurable.comp (measurable_gaussResidualNoiseMapC r n)
  rw [charFun_map_eq_charFun_map_inner_one hcomp_meas.aemeasurable t,
    show (fun x ↦ ⟪(L ∘ gaussResidualNoiseMapC r n) x, t⟫_ℝ) =
      fun z : Fin n → ℝ ↦ ∑ k : Fin n, b k * z k from funext hmap_inner,
    map_sum_mul_stdNormalFinMeasure n b, charFun_gaussianReal]
  simp only [Complex.ofReal_zero, NNReal.coe_mk, hinner_eq, Complex.ofReal_one, one_pow, one_mul]
  ring_nf

end AlgorithmGaussContinuous

section ConsistencyAssumptions

/-- Uniform index measure on `{0, ..., n - 1}` (totalized at `n = 0` to `dirac 0`). -/
noncomputable def uniformIndexMeasure (n : ℕ) : Measure ℕ :=
  if n = 0 then Measure.dirac 0 else (n : ℝ≥0∞)⁻¹ • ∑ k ∈ Finset.range n, Measure.dirac k

theorem uniformIndexMeasure_def (n : ℕ) :
    uniformIndexMeasure n =
      if n = 0 then Measure.dirac 0
      else (n : ℝ≥0∞)⁻¹ • ∑ k ∈ Finset.range n, Measure.dirac k := by rfl

scoped instance isProbabilityMeasure_uniformIndexMeasure (n : ℕ) :
    IsProbabilityMeasure (uniformIndexMeasure n) := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨?_⟩
    simp only [uniformIndexMeasure, ↓reduceIte, measure_univ]
  · refine ⟨?_⟩
    simp only [uniformIndexMeasure, hn, ↓reduceIte, smul_apply, smul_eq_mul]
    have hsum : (∑ k ∈ Finset.range n, Measure.dirac k) Set.univ = (n : ℝ≥0∞) := by
      have h : ∀ m : ℕ, (∑ k ∈ Finset.range m, (Measure.dirac k : Measure ℕ)) Set.univ = m := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, add_apply, ih, measure_univ]
          push_cast; rfl
      exact h n
    rw [hsum]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hn) (ENNReal.natCast_ne_top n)

/-- **Assumption `a:consist` (a):** out-of-sample prediction consistency
`‖ρ̂ₙ(X) - ρ(X)‖ →^P 0` as `n → ∞`. -/
def OutOfSampleConsistent
    {H₁ H₂ Ω : Type*} [NormedAddCommGroup H₂] [MeasurableSpace Ω]
    (P : Measure Ω) (ρ : H₁ → H₂) (ρHat : ℕ → Ω → H₁ → H₂) (Xstar : Ω → H₁) : Prop :=
  TendstoInMeasure P (fun n ω ↦ ρHat n ω (Xstar ω)) atTop (fun ω ↦ ρ (Xstar ω))

theorem outOfSampleConsistent_def
    {H₁ H₂ Ω : Type*} [NormedAddCommGroup H₂] [MeasurableSpace Ω]
    (P : Measure Ω) (ρ : H₁ → H₂) (ρHat : ℕ → Ω → H₁ → H₂) (Xstar : Ω → H₁) :
    OutOfSampleConsistent P ρ ρHat Xstar =
      TendstoInMeasure P (fun n ω ↦ ρHat n ω (Xstar ω)) atTop (fun ω ↦ ρ (Xstar ω)) := by rfl

theorem outOfSampleConsistent_iff
    {H₁ H₂ Ω : Type*} [NormedAddCommGroup H₂] [MeasurableSpace Ω]
    (P : Measure Ω) (ρ : H₁ → H₂) (ρHat : ℕ → Ω → H₁ → H₂) (Xstar : Ω → H₁) :
    OutOfSampleConsistent P ρ ρHat Xstar ↔
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {ω | ε ≤ ‖ρHat n ω (Xstar ω) - ρ (Xstar ω)‖})
        atTop (𝓝 0) := by
  rw [OutOfSampleConsistent, tendstoInMeasure_iff_norm]

/-- **Assumption `a:consist` (b):** in-sample prediction consistency
`‖ρ̂ₙ(X_{K_n}) - ρ(X_{K_n})‖ →^P 0` for an independent `K_n ~ Unif{0, ..., n - 1}`. -/
def InSampleConsistent
    {H₁ H₂ Ω : Type*} [NormedAddCommGroup H₂] [MeasurableSpace Ω]
    (P : Measure Ω) (ρ : H₁ → H₂) (ρHat : ℕ → Ω → H₁ → H₂) (X : ℤ → Ω → H₁) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n ↦ (P.prod (uniformIndexMeasure n))
      {p : Ω × ℕ | ε ≤ ‖ρHat n p.1 (X (p.2 : ℤ) p.1) - ρ (X (p.2 : ℤ) p.1)‖})
      atTop (𝓝 0)

theorem inSampleConsistent_iff
    {H₁ H₂ Ω : Type*} [NormedAddCommGroup H₂] [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P]
    (ρ : H₁ → H₂) (ρHat : ℕ → Ω → H₁ → H₂) (X : ℤ → Ω → H₁) :
    InSampleConsistent P ρ ρHat X ↔
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n ↦ (P.prod (uniformIndexMeasure n)).real
          {p : Ω × ℕ | ε ≤ ‖ρHat n p.1 (X (p.2 : ℤ) p.1) - ρ (X (p.2 : ℤ) p.1)‖})
          atTop (𝓝 0) := by
  simp_rw [InSampleConsistent, Measure.real_def]
  exact forall₂_congr fun _ _ ↦
    (ENNReal.tendsto_toReal_zero_iff (fun _ ↦ measure_ne_top _ _)).symm

theorem inSampleConsistent_iff_avg
    {H₁ H₂ Ω : Type*} [NormedAddCommGroup H₂] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ρ : H₁ → H₂} {ρHat : ℕ → Ω → H₁ → H₂} {X : ℤ → Ω → H₁}
    (hm : ∀ n k : ℕ, Measurable (fun ω ↦ ‖ρHat n ω (X (k : ℤ) ω) - ρ (X (k : ℤ) ω)‖)) :
    InSampleConsistent P ρ ρHat X ↔
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
          P.real {ω | ε ≤ ‖ρHat n ω (X (k : ℤ) ω) - ρ (X (k : ℤ) ω)‖}) atTop (𝓝 0) := by
  rw [inSampleConsistent_iff]
  have hmeas_prod : ∀ n ε, MeasurableSet
      {p : Ω × ℕ | ε ≤ ‖ρHat n p.1 (X (p.2 : ℤ) p.1) - ρ (X (p.2 : ℤ) p.1)‖} := by
    intro n ε
    let f : Ω × ℕ → ℝ := fun p ↦ ‖ρHat n p.1 (X (p.2 : ℤ) p.1) - ρ (X (p.2 : ℤ) p.1)‖
    have hf : Measurable f := measurable_from_prod_countable_left (fun k ↦ hm n k)
    exact hf measurableSet_Ici
  have hprod_eq : ∀ n (hn : n ≠ 0) ε,
      (P.prod (uniformIndexMeasure n)).real
        {p : Ω × ℕ | ε ≤ ‖ρHat n p.1 (X (p.2 : ℤ) p.1) - ρ (X (p.2 : ℤ) p.1)‖} =
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
          P.real {ω | ε ≤ ‖ρHat n ω (X (k : ℤ) ω) - ρ (X (k : ℤ) ω)‖} := by
    intro n hn ε
    rw [Measure.real_def, Measure.prod_apply_symm (hmeas_prod n ε)]
    have hs : ∀ a : ℕ, (Prod.mk · a) ⁻¹'
        {p : Ω × ℕ | ε ≤ ‖ρHat n p.1 (X (p.2 : ℤ) p.1) - ρ (X (p.2 : ℤ) p.1)‖} =
        {ω : Ω | ε ≤ ‖ρHat n ω (X (a : ℤ) ω) - ρ (X (a : ℤ) ω)‖} := fun _ ↦ rfl
    have hunif : uniformIndexMeasure n =
        (n : ℝ≥0∞)⁻¹ • ∑ k ∈ Finset.range n, Measure.dirac k := by
      rw [uniformIndexMeasure, ite_eq_right_of_eq_false _ _ (eq_false hn)]
    have hsum_lint : ∀ (m : ℕ) (g : ℕ → ℝ≥0∞),
        ∫⁻ a, g a ∂(∑ k ∈ Finset.range m, Measure.dirac k) = ∑ k ∈ Finset.range m, g k := by
      intro m g
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, lintegral_add_measure, ih, lintegral_dirac,
          Finset.sum_range_succ]
    simp_rw [hs, hunif, lintegral_smul_measure, hsum_lint, smul_eq_mul]
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_sum]
    · simp [Measure.real_def]
    · intro k _; exact measure_ne_top P _
  constructor <;> intro h ε hε
  · refine Tendsto.congr' ?_ (h ε hε)
    filter_upwards [eventually_ne_atTop 0] with n hn
    exact hprod_eq n hn ε
  · refine Tendsto.congr' ?_ (h ε hε)
    filter_upwards [eventually_ne_atTop 0] with n hn
    exact (hprod_eq n hn ε).symm

/-- **Assumption `a:consist`:** combined out-of-sample and in-sample consistency. -/
def PredictionConsistency
    {H₁ H₂ Ω : Type*} [NormedAddCommGroup H₂] [MeasurableSpace Ω]
    (P : Measure Ω) (ρ : H₁ → H₂) (ρHat : ℕ → Ω → H₁ → H₂)
    (X : ℤ → Ω → H₁) (Xstar : Ω → H₁) : Prop :=
  OutOfSampleConsistent P ρ ρHat Xstar ∧ InSampleConsistent P ρ ρHat X

theorem predictionConsistency_iff
    {H₁ H₂ Ω : Type*} [NormedAddCommGroup H₂] [MeasurableSpace Ω]
    (P : Measure Ω) (ρ : H₁ → H₂) (ρHat : ℕ → Ω → H₁ → H₂)
    (X : ℤ → Ω → H₁) (Xstar : Ω → H₁) :
    PredictionConsistency P ρ ρHat X Xstar ↔
      OutOfSampleConsistent P ρ ρHat Xstar ∧ InSampleConsistent P ρ ρHat X := by
  exact Iff.rfl

theorem PredictionConsistency.outOfSample
    {H₁ H₂ Ω : Type*} [NormedAddCommGroup H₂] [MeasurableSpace Ω]
    {P : Measure Ω} {ρ : H₁ → H₂} {ρHat : ℕ → Ω → H₁ → H₂}
    {X : ℤ → Ω → H₁} {Xstar : Ω → H₁}
    (h : PredictionConsistency P ρ ρHat X Xstar) :
    OutOfSampleConsistent P ρ ρHat Xstar :=
  h.1

theorem PredictionConsistency.inSample
    {H₁ H₂ Ω : Type*} [NormedAddCommGroup H₂] [MeasurableSpace Ω]
    {P : Measure Ω} {ρ : H₁ → H₂} {ρHat : ℕ → Ω → H₁ → H₂}
    {X : ℤ → Ω → H₁} {Xstar : Ω → H₁}
    (h : PredictionConsistency P ρ ρHat X Xstar) :
    InSampleConsistent P ρ ρHat X :=
  h.2

/-- Empirical prediction-error nuclear operator
`n⁻¹ ∑_{k=0}^{n-1} (ρ̂ₙ(X_k) - ρ(X_k)) ⊗ (ρ̂ₙ(X_k) - ρ(X_k))` in `TauCeti.NuclearOperator`. -/
noncomputable def empiricalPredErrNuclear
    {H₁ H₂ Ω : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (ρ : H₁ → H₂) (ρHat : ℕ → Ω → H₁ → H₂) (X : ℤ → Ω → H₁) (n : ℕ) (ω : Ω) :
    TauCeti.NuclearOperator ℝ H₂ H₂ :=
  (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n,
    TauCeti.NuclearOperator.smulRight
      (innerSL ℝ (ρHat n ω (X (k : ℤ) ω) - ρ (X (k : ℤ) ω)))
      (ρHat n ω (X (k : ℤ) ω) - ρ (X (k : ℤ) ω))

theorem empiricalPredErrNuclear_def
    {H₁ H₂ Ω : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (ρ : H₁ → H₂) (ρHat : ℕ → Ω → H₁ → H₂) (X : ℤ → Ω → H₁) (n : ℕ) (ω : Ω) :
    empiricalPredErrNuclear ρ ρHat X n ω =
      (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n,
        TauCeti.NuclearOperator.smulRight
          (innerSL ℝ (ρHat n ω (X (k : ℤ) ω) - ρ (X (k : ℤ) ω)))
          (ρHat n ω (X (k : ℤ) ω) - ρ (X (k : ℤ) ω)) := by rfl

theorem toContinuousLinearMap_empiricalPredErrNuclear_clm
    {H₁ H₂ Ω : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (ρ : H₁ →L[ℝ] H₂) (ρHat : ℕ → Ω → H₁ →L[ℝ] H₂) (X : ℤ → Ω → H₁) (n : ℕ) (ω : Ω) :
    (empiricalPredErrNuclear ρ (fun m ω' x ↦ ρHat m ω' x) X n ω).toContinuousLinearMap =
      (ρHat n ω - ρ) ∘L
        ((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n,
          InnerProductSpace.rankOne ℝ (X (k : ℤ) ω) (X (k : ℤ) ω)) ∘L
        ContinuousLinearMap.adjoint (ρHat n ω - ρ) := by
  let L := TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL (TauCeti.nuclearGauge ℝ H₂ H₂)
  rw [← TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply]
  ext v
  rw [empiricalPredErrNuclear, map_smul, map_sum, smul_apply, sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, smul_apply, sum_apply,
    map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply,
    TauCeti.NuclearOperator.toContinuousLinearMap_smulRight,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    InnerProductSpace.rankOne_apply, ← sub_apply,
    ContinuousLinearMap.adjoint_inner_right, real_inner_comm v]
  rw [map_smul]

/-- **Assumption `a:consist2`:** nuclear-norm convergence of the in-sample prediction error
covariance operator in separable Hilbert space `H₂`:
`E ‖ n⁻¹ ∑_{k=0}^{n-1} (ρ̂ₙ - ρ) X_k ⊗ X_k (ρ̂ₙ - ρ)* ‖₁ → 0`. -/
def HilbertGaussConsistency
    {H₁ H₂ Ω : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [MeasurableSpace Ω] (P : Measure Ω)
    (ρ : H₁ → H₂) (ρHat : ℕ → Ω → H₁ → H₂) (X : ℤ → Ω → H₁) : Prop :=
  (∀ᶠ n in atTop, Integrable (fun ω ↦ ‖empiricalPredErrNuclear ρ ρHat X n ω‖) P) ∧
    Tendsto (fun n ↦ ∫ ω, ‖empiricalPredErrNuclear ρ ρHat X n ω‖ ∂P) atTop (𝓝 0)

theorem hilbertGaussConsistency_iff
    {H₁ H₂ Ω : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [MeasurableSpace Ω] (P : Measure Ω)
    (ρ : H₁ → H₂) (ρHat : ℕ → Ω → H₁ → H₂) (X : ℤ → Ω → H₁) :
    HilbertGaussConsistency P ρ ρHat X ↔
      (∀ᶠ n in atTop, Integrable (fun ω ↦ ‖empiricalPredErrNuclear ρ ρHat X n ω‖) P) ∧
        Tendsto (fun n ↦ ∫ ω, ‖empiricalPredErrNuclear ρ ρHat X n ω‖ ∂P) atTop (𝓝 0) := by
  exact Iff.rfl

/-- Empirical prediction-error covariance kernel on `[0,1] × [0,1]` as an element of
`C(unitInterval × unitInterval, ℝ)` (Assumption `a:consist2C`(a)). -/
noncomputable def empiricalPredErrKernelC
    {H₁ Ω : Type*}
    (ρ : H₁ → C(unitInterval, ℝ)) (ρHat : ℕ → Ω → H₁ → C(unitInterval, ℝ))
    (X : ℤ → Ω → H₁) (n : ℕ) (ω : Ω) :
    C(unitInterval × unitInterval, ℝ) where
  toFun p := (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
    (ρHat n ω (X (k : ℤ) ω) p.1 - ρ (X (k : ℤ) ω) p.1) *
      (ρHat n ω (X (k : ℤ) ω) p.2 - ρ (X (k : ℤ) ω) p.2)
  continuous_toFun := by
    refine continuous_const.mul (continuous_finsetSum _ fun k _ ↦ ?_)
    have h1 : Continuous (fun p : unitInterval × unitInterval ↦
        ρHat n ω (X (k : ℤ) ω) p.1 - ρ (X (k : ℤ) ω) p.1) :=
      ((ρHat n ω (X (k : ℤ) ω)).continuous.comp continuous_fst).sub
        ((ρ (X (k : ℤ) ω)).continuous.comp continuous_fst)
    have h2 : Continuous (fun p : unitInterval × unitInterval ↦
        ρHat n ω (X (k : ℤ) ω) p.2 - ρ (X (k : ℤ) ω) p.2) :=
      ((ρHat n ω (X (k : ℤ) ω)).continuous.comp continuous_snd).sub
        ((ρ (X (k : ℤ) ω)).continuous.comp continuous_snd)
    exact h1.mul h2

theorem empiricalPredErrKernelC_apply
    {H₁ Ω : Type*}
    (ρ : H₁ → C(unitInterval, ℝ)) (ρHat : ℕ → Ω → H₁ → C(unitInterval, ℝ))
    (X : ℤ → Ω → H₁) (n : ℕ) (ω : Ω) (t s : unitInterval) :
    empiricalPredErrKernelC ρ ρHat X n ω (t, s) =
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
        (ρHat n ω (X (k : ℤ) ω) t - ρ (X (k : ℤ) ω) t) *
          (ρHat n ω (X (k : ℤ) ω) s - ρ (X (k : ℤ) ω) s) := by rfl

/-- **Assumption `a:consist2C` (with `≤` repair in (b)):**
(a) uniform convergence in probability of `empiricalPredErrKernelC`, and
(b) Hölder increment bound `Vₙ²(t, s) ≤ M_{V,n}² |t - s|^{2α}` for some `0 < α ≤ 1` and
positive integrable `M_{V,n}` uniformly bounded in `L¹` (matching `l:noiseconvDcont`, where
`M_V` is `σ(Γ̂_{ε,n})`-measurable with a uniform bound `supₙ E M_{V,n} ≤ C`). -/
def ContinuousGaussConsistency
    {H₁ Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ρ : H₁ → C(unitInterval, ℝ)) (ρHat : ℕ → Ω → H₁ → C(unitInterval, ℝ))
    (X : ℤ → Ω → H₁) (Y : ℤ → Ω → C(unitInterval, ℝ)) : Prop :=
  TendstoInMeasure P (fun n ω ↦ ‖empiricalPredErrKernelC ρ ρHat X n ω‖) atTop 0 ∧
  ∃ (α : ℝ) (M_V : ℕ → Ω → ℝ) (C : ℝ), 0 < α ∧ α ≤ 1 ∧
    (∀ n ω, 0 < M_V n ω) ∧ (∀ n, Integrable (M_V n) P) ∧ (∀ n, ∫ ω, M_V n ω ∂P ≤ C) ∧
    ∀ n : ℕ, ∀ᵐ ω ∂P, ∀ t s : unitInterval,
      varDiffHatGammaC (fun k ↦ hatEps ρHat X Y n k ω) n t s ≤
        M_V n ω ^ 2 * |(t : ℝ) - (s : ℝ)| ^ (2 * α)

theorem continuousGaussConsistency_iff
    {H₁ Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ρ : H₁ → C(unitInterval, ℝ)) (ρHat : ℕ → Ω → H₁ → C(unitInterval, ℝ))
    (X : ℤ → Ω → H₁) (Y : ℤ → Ω → C(unitInterval, ℝ)) :
    ContinuousGaussConsistency P ρ ρHat X Y ↔
      TendstoInMeasure P (fun n ω ↦ ‖empiricalPredErrKernelC ρ ρHat X n ω‖) atTop 0 ∧
      ∃ (α : ℝ) (M_V : ℕ → Ω → ℝ) (C : ℝ), 0 < α ∧ α ≤ 1 ∧
        (∀ n ω, 0 < M_V n ω) ∧ (∀ n, Integrable (M_V n) P) ∧ (∀ n, ∫ ω, M_V n ω ∂P ≤ C) ∧
        ∀ n : ℕ, ∀ᵐ ω ∂P, ∀ t s : unitInterval,
          varDiffHatGammaC (fun k ↦ hatEps ρHat X Y n k ω) n t s ≤
            M_V n ω ^ 2 * |(t : ℝ) - (s : ℝ)| ^ (2 * α) := by
  exact Iff.rfl

end ConsistencyAssumptions

end

end Papers.arxiv_2105_01412
