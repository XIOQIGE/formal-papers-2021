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
public import Papers.arxiv_2108_04854.AtRiskAsymptotics
public import Papers.arxiv_2108_04854.ConditionalLaw
public import Papers.arxiv_2108_04854.Covariance
public import Papers.arxiv_2108_04854.Defs
public import Papers.arxiv_2108_04854.Estimators
public import Papers.arxiv_2108_04854.Recovery
import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Discrete Random Left-Truncation: Hazard and Reverse Hazard Asymptotic Normality

Strong consistency and asymptotic multivariate normality of the Woodroofe-type discrete hazard and
reverse-hazard estimators, coordinate mutual independence of the limiting Gaussian laws,
restriction to the non-degenerate test support, and the log-scale delta method for hazard
confidence intervals, proved under standard Lean axioms.

## Main declarations

- **Hazard CLT, independence, consistency, and log-hazard CI**:
  `tendstoInDistribution_rawEmpHazardVec`, `tendstoInDistribution_empHazardVec`,
  `iIndepFun_coord_hazardCovMatrix`, `ae_tendsto_empHazard`, `ae_tendsto_rawEmpHazardVec`,
  `ae_tendsto_empHazardVec`, `tendstoInMeasure_empHazardVec`, `log_empHazard_var_pos`,
  `tendstoInDistribution_log_empHazard`.
- **Reverse-hazard CLT, independence, test restriction, and consistency**:
  `tendstoInDistribution_rawEmpRevHazardVec`, `tendstoInDistribution_empRevHazardVec`,
  `iIndepFun_coord_revHazardCovMatrix`, `iIndepFun_coord_revHazardTestCovMatrix`,
  `tendstoInDistribution_empRevHazardTestVec`, `ae_tendsto_empRevHazard`,
  `ae_tendsto_rawEmpRevHazardVec`, `ae_tendsto_empRevHazardVec`,
  `tendstoInMeasure_empRevHazardVec`.

## Source correspondence

- `arXiv:2108.04854`, Section 3.1 (``, ``, ``),
  Section 4 (``), and Appendix B.4–B.5.

## Formalization Notes

None.
-/

public section

open scoped ENNReal NNReal InnerProductSpace
open Filter MeasureTheory ProbabilityTheory Set Topology

namespace Papers.arxiv_2108_04854

/-! ### Private indicator, expectation, and i.i.d. helpers -/

private lemma sqrt_mul_inv_eq_inv_sqrt (n : ℕ) : √(n : ℝ) * (n : ℝ)⁻¹ = (√(n : ℝ))⁻¹ := by
  by_cases hn : n = 0
  · simp [hn]
  · have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hpos.le
    have hsqrt_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp; linarith

private lemma identDistrib_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure (ℕ × ℕ)} {S : ℕ → Ω → ℕ × ℕ} (hlaw : ∀ i, HasLaw (S i) μ P) (i : ℕ) :
    IdentDistrib (S i) (S 0) P P :=
  ⟨(hlaw i).aemeasurable, (hlaw 0).aemeasurable, (hlaw i).map_eq.trans (hlaw 0).map_eq.symm⟩

private lemma isProbabilityMeasure_of_hasLaw {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure α} {X : Ω → α} (hX : HasLaw X μ P) :
    IsProbabilityMeasure μ :=
  ⟨by rw [← hX.map_eq, Measure.map_apply_of_aemeasurable hX.aemeasurable .univ]; simp⟩

private lemma integral_ite_one_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure (ℕ × ℕ)} {X : Ω → ℕ × ℕ} (hX : HasLaw X μ P)
    (q : ℕ × ℕ → Prop) [DecidablePred q] :
    ∫ s, (if q (X s) then (1 : ℝ) else 0) ∂P = μ.real {p | q p} := by
  let f : ℕ × ℕ → ℝ := fun p ↦ if q p then (1 : ℝ) else 0
  have heq : f = ({p | q p}).indicator 1 := by ext p; by_cases hq : q p <;> simp [f, hq]
  have hmap : ∫ p, f p ∂(P.map X) = ∫ s, f (X s) ∂P :=
    integral_map hX.aemeasurable Measurable.of_discrete.aestronglyMeasurable
  rw [show (∫ s, (if q (X s) then (1 : ℝ) else 0) ∂P) = ∫ p, f p ∂(P.map X) from hmap.symm,
    hX.map_eq, heq]
  exact integral_indicator_one .of_discrete

private lemma integrable_const_mul_ite {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℕ × ℕ} (hX : AEMeasurable X P) (c : ℝ)
    (q : ℕ × ℕ → Prop) [DecidablePred q] :
    Integrable (fun s ↦ c * if q (X s) then (1 : ℝ) else 0) P :=
  (Integrable.of_bound ((Measurable.of_discrete (f := fun p : ℕ × ℕ ↦
    if q p then (1 : ℝ) else 0)).comp_aemeasurable hX).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun _ ↦ by dsimp; split_ifs <;> norm_num)).const_mul c

private lemma integral_mul_sub_ite {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {μ : Measure (ℕ × ℕ)} {X : Ω → ℕ × ℕ}
    (hX : HasLaw X μ P) (a₁ b₁ a₂ b₂ : ℝ) (p₁ q₁ p₂ q₂ : ℕ × ℕ → Prop)
    [DecidablePred p₁] [DecidablePred q₁] [DecidablePred p₂] [DecidablePred q₂] :
    ∫ s, (((if p₁ (X s) then (1 : ℝ) else 0) * a₁ - (if q₁ (X s) then (1 : ℝ) else 0) * b₁) *
        ((if p₂ (X s) then (1 : ℝ) else 0) * a₂ - (if q₂ (X s) then (1 : ℝ) else 0) * b₂)) ∂P =
      a₁ * a₂ * μ.real {z | p₁ z ∧ p₂ z} - a₁ * b₂ * μ.real {z | p₁ z ∧ q₂ z} -
        b₁ * a₂ * μ.real {z | p₂ z ∧ q₁ z} + b₁ * b₂ * μ.real {z | q₁ z ∧ q₂ z} := by
  have hi1 := integrable_const_mul_ite hX.aemeasurable (a₁ * a₂) (fun z ↦ p₁ z ∧ p₂ z)
  have hi2 := integrable_const_mul_ite hX.aemeasurable (a₁ * b₂) (fun z ↦ p₁ z ∧ q₂ z)
  have hi3 := integrable_const_mul_ite hX.aemeasurable (b₁ * a₂) (fun z ↦ p₂ z ∧ q₁ z)
  have hi4 := integrable_const_mul_ite hX.aemeasurable (b₁ * b₂) (fun z ↦ q₁ z ∧ q₂ z)
  have h12 : Integrable (fun s ↦ (a₁ * a₂ * if p₁ (X s) ∧ p₂ (X s) then (1 : ℝ) else 0) -
      (a₁ * b₂ * if p₁ (X s) ∧ q₂ (X s) then (1 : ℝ) else 0)) P := hi1.sub hi2
  have h123 : Integrable (fun s ↦ ((a₁ * a₂ * if p₁ (X s) ∧ p₂ (X s) then (1 : ℝ) else 0) -
      (a₁ * b₂ * if p₁ (X s) ∧ q₂ (X s) then (1 : ℝ) else 0)) -
      (b₁ * a₂ * if p₂ (X s) ∧ q₁ (X s) then (1 : ℝ) else 0)) P := h12.sub hi3
  have hpt (s : Ω) :
      ((if p₁ (X s) then (1 : ℝ) else 0) * a₁ - (if q₁ (X s) then (1 : ℝ) else 0) * b₁) *
        ((if p₂ (X s) then (1 : ℝ) else 0) * a₂ - (if q₂ (X s) then (1 : ℝ) else 0) * b₂) =
      (((a₁ * a₂ * if p₁ (X s) ∧ p₂ (X s) then (1 : ℝ) else 0) -
          (a₁ * b₂ * if p₁ (X s) ∧ q₂ (X s) then (1 : ℝ) else 0)) -
        (b₁ * a₂ * if p₂ (X s) ∧ q₁ (X s) then (1 : ℝ) else 0)) +
      (b₁ * b₂ * if q₁ (X s) ∧ q₂ (X s) then (1 : ℝ) else 0) := by
    by_cases h1 : p₁ (X s) <;> by_cases h2 : p₂ (X s) <;>
      by_cases h3 : q₁ (X s) <;> by_cases h4 : q₂ (X s) <;> simp [h1, h2, h3, h4] <;> ring
  simp_rw [hpt]
  rw [integral_add h123 hi4, integral_sub h12 hi3, integral_sub hi1 hi2, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_ite_one_zero hX (fun z ↦ p₁ z ∧ p₂ z),
    integral_ite_one_zero hX (fun z ↦ p₁ z ∧ q₂ z),
    integral_ite_one_zero hX (fun z ↦ p₂ z ∧ q₁ z),
    integral_ite_one_zero hX (fun z ↦ q₁ z ∧ q₂ z)]

private lemma ae_tendsto_toLp {ι Ω : Type*} [Countable ι] [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ι → ℝ} {g : ι → ℝ}
    (h : ∀ i, ∀ᵐ s ∂P, Tendsto (fun n ↦ f n s i) atTop (𝓝 (g i))) :
    ∀ᵐ s ∂P, Tendsto (fun n ↦ WithLp.toLp 2 (f n s)) atTop (𝓝 (WithLp.toLp 2 g)) := by
  filter_upwards [ae_all_iff.mpr h] with s hs
  exact ((PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).tendsto _).comp (tendsto_pi_nhds.mpr hs)

private lemma memLp_toLp_of_coord_le {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℕ × ℕ} (hX : AEMeasurable X P)
    (g : ℕ × ℕ → ι → ℝ) {B : ι → ℝ} (hB : ∀ p i, ‖g p i‖ ≤ B i) :
    MemLp ((fun p ↦ WithLp.toLp 2 (g p)) ∘ X) 2 P := by
  refine MemLp.of_bound
    ((Measurable.of_discrete (f := fun p ↦ WithLp.toLp 2 (g p))).comp_aemeasurable
      hX).aestronglyMeasurable
    (√(∑ i : ι, B i ^ 2)) (Filter.Eventually.of_forall fun s ↦ ?_)
  rw [Function.comp_apply, EuclideanSpace.norm_eq]
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦
    pow_le_pow_left₀ (norm_nonneg _) (hB (X s) i) 2)

private lemma integral_euclidean_apply {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} {f : Ω → EuclideanSpace ℝ ι} (hf : Integrable f P) (i : ι) :
    (∫ s, f s ∂P) i = ∫ s, (f s i : ℝ) ∂P :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hf).symm

private lemma covariance_euclidean_eq_sub {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → EuclideanSpace ℝ ι}
    (hf : MemLp f 2 P) (i j : ι) :
    cov[fun s ↦ (f s i : ℝ), fun s ↦ (f s j : ℝ); P] =
      (∫ s, (f s i : ℝ) * (f s j : ℝ) ∂P) - (∫ s, (f s i : ℝ) ∂P) * ∫ s, (f s j : ℝ) ∂P :=
  covariance_eq_sub ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hf)
    ((EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' hf)

private lemma covMatrix_eq_diagonal_of_lt_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {supp : Finset ℕ} {f : Ω → EuclideanSpace ℝ supp}
    (hf : MemLp f 2 P) {d : supp → ℝ}
    (hlt : ∀ {i j : supp}, i.1 < j.1 → cov[fun s ↦ (f s i : ℝ), fun s ↦ (f s j : ℝ); P] = 0)
    (hdiag : ∀ i : supp, cov[fun s ↦ (f s i : ℝ), fun s ↦ (f s i : ℝ); P] = d i) :
    TauCeti.covMatrix (P.map f) = Matrix.diagonal d := by
  ext i j; rw [covMatrix_map_apply hf i j]
  rcases lt_trichotomy i.1 j.1 with h | h | h
  · rw [Matrix.diagonal_apply_ne _ fun e ↦ h.ne (congrArg Subtype.val e), hlt h]
  · obtain rfl : i = j := Subtype.ext h; rw [Matrix.diagonal_apply_eq, hdiag i]
  · rw [Matrix.diagonal_apply_ne _ fun e ↦ h.ne' (congrArg Subtype.val e), covariance_comm, hlt h]

/-! ### Private Slutsky, ratio-score CLT, and diagonal Gaussian independence helpers -/

private lemma tendstoInDistribution_congr_target {E Ω Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω₁] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    [MeasurableSpace Ω₂] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {X : ℕ → Ω → E} {Z₁ : Ω₁ → E} {Z₂ : Ω₂ → E}
    (hX : TendstoInDistribution X atTop Z₁ (fun _ ↦ P) P₁) (hZ₂ : AEMeasurable Z₂ P₂)
    (hmap : P₁.map Z₁ = P₂.map Z₂) :
    TendstoInDistribution X atTop Z₂ (fun _ ↦ P) P₂ :=
  ⟨hX.forall_aemeasurable, hZ₂,
    (ProbabilityMeasure.toMeasure_injective hmap :
      (⟨P₁.map Z₁, inferInstance⟩ : ProbabilityMeasure E) = ⟨P₂.map Z₂, inferInstance⟩) ▸
      hX.tendsto⟩

private lemma tendstoInDistribution_congr_ae_eventually_eq {E Ω Ω' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {X Y : ℕ → Ω → E} {Z : Ω' → E}
    (hXZ : TendstoInDistribution X atTop Z (fun _ ↦ P) P') (hY : ∀ n, AEMeasurable (Y n) P)
    (heq : ∀ᵐ s ∂P, ∀ᶠ n : ℕ in atTop, Y n s = X n s) :
    TendstoInDistribution Y atTop Z (fun _ ↦ P) P' := by
  have hsub_ae : ∀ᵐ s ∂P, Tendsto (fun n ↦ (Y - X) n s) atTop (𝓝 (0 : E)) := by
    filter_upwards [heq] with s hs
    exact tendsto_const_nhds.congr' (by filter_upwards [hs] with n hn; simp [Pi.sub_apply, hn])
  exact tendstoInDistribution_of_tendstoInMeasure_sub Y Z hXZ
    (tendstoInMeasure_of_tendsto_ae
      (fun n ↦ ((hY n).sub (hXZ.forall_aemeasurable n)).aestronglyMeasurable) hsub_ae) hY

private lemma iIndepFun_coord_of_hasLaw_multivariateGaussian_diagonal
    {ι Ω' : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω'] {P' : Measure Ω'}
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (hdiag : ∀ i j : ι, i ≠ j → S i j = 0)
    {Z : Ω' → EuclideanSpace ℝ ι} (hZ : HasLaw Z (multivariateGaussian 0 S) P') :
    iIndepFun (fun (i : ι) ω' ↦ Z ω' i) P' := by
  have hgauss : HasGaussianLaw Z P' := hZ.hasGaussianLaw
  have hprob : IsProbabilityMeasure P' := hgauss.isProbabilityMeasure
  refine (hgauss.map_equiv_fun
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ))).iIndepFun_of_covariance_eq_zero
    fun i j hij ↦ ?_
  have hcov := covMatrix_map_apply hgauss.memLp_two i j
  rw [hZ.map_eq, TauCeti.Probability.covMatrix_multivariateGaussian 0 hS] at hcov
  exact hcov.symm.trans (hdiag i j hij)

private noncomputable def ratioScoreVec (supp : Finset ℕ) (E : ℕ → ℕ × ℕ → Prop)
    [∀ k, DecidablePred (E k)] (μX μY : Measure ℕ) (p : ℕ × ℕ) : EuclideanSpace ℝ supp :=
  WithLp.toLp 2 fun k : supp ↦
    (if E k.1 p then (1 : ℝ) else 0) * atRiskProb μX μY k.1 -
      (if p.2 ≤ k.1 ∧ k.1 ≤ p.1 then (1 : ℝ) else 0) * (leftTruncLaw μX μY).real {q | E k.1 q}

section RatioScoreHelpers

variable {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {μX μY : Measure ℕ} {X : Ω → ℕ × ℕ} {S : ℕ → Ω → ℕ × ℕ}

private lemma memLp_ratioScoreVec (hX : AEMeasurable X P) (supp : Finset ℕ)
    (E : ℕ → ℕ × ℕ → Prop) [∀ k, DecidablePred (E k)] (μX μY : Measure ℕ) :
    MemLp (ratioScoreVec supp E μX μY ∘ X) 2 P :=
  memLp_toLp_of_coord_le hX _
    (B := fun k ↦ ‖atRiskProb μX μY k.1‖ + ‖(leftTruncLaw μX μY).real {q | E k.1 q}‖)
    fun _ _ ↦ (norm_sub_le _ _).trans (add_le_add (by split_ifs <;> simp) (by split_ifs <;> simp))

private lemma integral_ratioScoreVec (hX : HasLaw X (leftTruncLaw μX μY) P)
    (supp : Finset ℕ) (E : ℕ → ℕ × ℕ → Prop) [∀ k, DecidablePred (E k)] :
    ∫ s, ratioScoreVec supp E μX μY (X s) ∂P = 0 := by
  have hprob : IsProbabilityMeasure (leftTruncLaw μX μY) := isProbabilityMeasure_of_hasLaw hX
  have hint : Integrable (fun s ↦ ratioScoreVec supp E μX μY (X s)) P :=
    (memLp_ratioScoreVec hX.aemeasurable supp E μX μY).integrable one_le_two
  ext k; rw [integral_euclidean_apply hint, PiLp.zero_apply]
  have hpt (s : Ω) : (ratioScoreVec supp E μX μY (X s) k : ℝ) =
      (atRiskProb μX μY k.1 * if E k.1 (X s) then (1 : ℝ) else 0) -
        ((leftTruncLaw μX μY).real {q | E k.1 q} *
          if (X s).2 ≤ k.1 ∧ k.1 ≤ (X s).1 then (1 : ℝ) else 0) := by
    dsimp [ratioScoreVec]; ring
  simp_rw [hpt]
  rw [integral_sub (integrable_const_mul_ite hX.aemeasurable _ (E k.1))
      (integrable_const_mul_ite hX.aemeasurable _ (fun p ↦ p.2 ≤ k.1 ∧ k.1 ≤ p.1)),
    integral_const_mul, integral_const_mul, integral_ite_one_zero hX (E k.1),
    integral_ite_one_zero hX (fun p ↦ p.2 ≤ k.1 ∧ k.1 ≤ p.1), ← atRiskProb_def]
  ring

private lemma cov_ratioScoreVec_apply (hX : HasLaw X (leftTruncLaw μX μY) P)
    (supp : Finset ℕ) (E : ℕ → ℕ × ℕ → Prop) [∀ k, DecidablePred (E k)] (k k' : supp) :
    cov[fun s : Ω ↦ ((ratioScoreVec supp E μX μY ∘ X) s k : ℝ),
        fun s : Ω ↦ ((ratioScoreVec supp E μX μY ∘ X) s k' : ℝ); P] =
      atRiskProb μX μY k.1 * atRiskProb μX μY k'.1 *
        (leftTruncLaw μX μY).real {p | E k.1 p ∧ E k'.1 p} -
      atRiskProb μX μY k.1 * (leftTruncLaw μX μY).real {q | E k'.1 q} *
        (leftTruncLaw μX μY).real {p | E k.1 p ∧ p.2 ≤ k'.1 ∧ k'.1 ≤ p.1} -
      (leftTruncLaw μX μY).real {q | E k.1 q} * atRiskProb μX μY k'.1 *
        (leftTruncLaw μX μY).real {p | E k'.1 p ∧ p.2 ≤ k.1 ∧ k.1 ≤ p.1} +
      (leftTruncLaw μX μY).real {q | E k.1 q} * (leftTruncLaw μX μY).real {q | E k'.1 q} *
        jointAtRiskProb μX μY k.1 k'.1 := by
  have hprob : IsProbabilityMeasure (leftTruncLaw μX μY) := isProbabilityMeasure_of_hasLaw hX
  have hLp := memLp_ratioScoreVec hX.aemeasurable supp E μX μY
  have hmean0 := integral_ratioScoreVec hX supp E
  have hcoord_mean (j : supp) : ∫ s : Ω, ((ratioScoreVec supp E μX μY ∘ X) s j : ℝ) ∂P = 0 := by
    rw [← integral_euclidean_apply (hLp.integrable one_le_two) j]
    exact congrArg (fun v : EuclideanSpace ℝ supp ↦ (v j : ℝ)) hmean0
  rw [covariance_euclidean_eq_sub hLp k k', hcoord_mean k, hcoord_mean k', mul_zero, sub_zero,
    jointAtRiskProb_def]
  simpa only [Function.comp_apply, ratioScoreVec, PiLp.toLp_apply, and_assoc] using
    integral_mul_sub_ite hX (atRiskProb μX μY k.1) ((leftTruncLaw μX μY).real {q | E k.1 q})
      (atRiskProb μX μY k'.1) ((leftTruncLaw μX μY).real {q | E k'.1 q})
      (E k.1) (fun p ↦ p.2 ≤ k.1 ∧ k.1 ≤ p.1) (E k'.1) (fun p ↦ p.2 ≤ k'.1 ∧ k'.1 ≤ p.1)

private lemma tendstoInDistribution_ratio_vec (hindep : iIndepFun S P)
    (hlaw : ∀ i, HasLaw (S i) (leftTruncLaw μX μY) P)
    (supp : Finset ℕ) (E : ℕ → ℕ × ℕ → Prop) [∀ k, DecidablePred (E k)]
    {rawVec : ℕ → Ω → EuclideanSpace ℝ supp} {popVec : EuclideanSpace ℝ supp}
    {D S₀ : Matrix supp supp ℝ} {Z : Ω' → EuclideanSpace ℝ supp}
    (hcovD : TauCeti.covMatrix (P.map (ratioScoreVec supp E μX μY ∘ S 0)) = D)
    (hC_pos : ∀ k : supp, 0 < atRiskProb μX μY k.1)
    (hVDV : Matrix.diagonal (fun k : supp ↦ ((atRiskProb μX μY k.1) ^ 2)⁻¹) * D *
      (Matrix.diagonal (fun k : supp ↦ ((atRiskProb μX μY k.1) ^ 2)⁻¹)).transpose = S₀)
    (hraw_meas : ∀ n, AEMeasurable (rawVec n) P)
    (hraw_eq : ∀ n s (k : supp), rawVec n s k =
      ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, if E k.1 (S i s) then (1 : ℝ) else 0) /
        empAtRisk (samplePrefix S n s) k.1)
    (hpop_eq : ∀ k : supp,
      popVec k = (leftTruncLaw μX μY).real {q | E k.1 q} / atRiskProb μX μY k.1)
    (hZ : HasLaw Z (multivariateGaussian 0 S₀) P') :
    TendstoInDistribution (fun (n : ℕ) s ↦ √(n : ℝ) • (rawVec n s - popVec))
      atTop Z (fun _ ↦ P) P' := by
  let score := ratioScoreVec supp E μX μY
  let Y : ℕ → Ω → EuclideanSpace ℝ supp := fun i ↦ score ∘ S i
  have hY_Lp : MemLp (Y 0) 2 P := memLp_ratioScoreVec (hlaw 0).aemeasurable supp E μX μY
  have hD_psd : D.PosSemidef := hcovD ▸ posSemidef_covMatrix_map hY_Lp
  let P₀ : Measure (EuclideanSpace ℝ supp) := multivariateGaussian 0 D
  have hZ₀ : HasLaw (id : EuclideanSpace ℝ supp → EuclideanSpace ℝ supp)
      (multivariateGaussian 0 (TauCeti.covMatrix (P.map (Y 0)))) P₀ := by
    rw [hcovD]; exact ⟨aemeasurable_id, Measure.map_id⟩
  have hclt := tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
    (hindep.comp (fun _ ↦ score) fun _ ↦ .of_discrete)
    (fun i ↦ (identDistrib_of_hasLaw hlaw i).comp (Measurable.of_discrete (f := score)))
    hY_Lp hZ₀
  rw [show (∫ s, Y 0 s ∂P) = 0 from integral_ratioScoreVec (hlaw 0) supp E] at hclt
  simp only [smul_zero, sub_zero] at hclt
  let a : ℕ → Ω → EuclideanSpace ℝ supp := fun n s ↦
    WithLp.toLp 2 fun k ↦ (empAtRisk (samplePrefix S n s) k.1 * atRiskProb μX μY k.1)⁻¹
  let a₀ : EuclideanSpace ℝ supp := WithLp.toLp 2 fun k ↦ ((atRiskProb μX μY k.1) ^ 2)⁻¹
  have ha_meas (n : ℕ) : AEMeasurable (a n) P :=
    (WithLp.measurable_toLp 2 (supp → ℝ)).comp_aemeasurable (AEMeasurable.of_eval fun k ↦
      ((aemeasurable_empAtRisk (fun i ↦ (hlaw i).aemeasurable) n k.1).mul_const _).inv)
  have hC_ae : ∀ᵐ s ∂P, ∀ k : supp,
      Tendsto (fun n ↦ empAtRisk (samplePrefix S n s) k.1) atTop (𝓝 (atRiskProb μX μY k.1)) :=
    ae_all_iff.mpr fun k ↦ ae_tendsto_empAtRisk hindep hlaw k.1
  have ha_ae : ∀ᵐ s ∂P, Tendsto (fun n ↦ a n s) atTop (𝓝 a₀) := by
    filter_upwards [hC_ae] with s hs
    refine ((PiLp.continuous_toLp 2 (fun _ : supp ↦ ℝ)).tendsto _).comp
      (tendsto_pi_nhds.mpr fun k ↦ ?_)
    have hC0 : atRiskProb μX μY k.1 ≠ 0 := (hC_pos k).ne'
    simpa [sq] using ((hs k).mul_const (atRiskProb μX μY k.1)).inv₀ (mul_ne_zero hC0 hC0)
  let g : EuclideanSpace ℝ supp × EuclideanSpace ℝ supp → EuclideanSpace ℝ supp :=
    fun q ↦ WithLp.toLp 2 fun k ↦ q.2 k * q.1 k
  have hg : Continuous g :=
    (PiLp.continuous_toLp 2 (fun _ : supp ↦ ℝ)).comp (continuous_pi fun k ↦
      (((continuous_apply k).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)).mul
        ((continuous_apply k).comp ((PiLp.continuous_ofLp 2 _).comp continuous_fst))))
  have hslut := hclt.continuous_comp_prodMk_of_tendstoInMeasure_const hg
    (tendstoInMeasure_of_tendsto_ae (fun n ↦ (ha_meas n).aestronglyMeasurable) ha_ae) ha_meas
  let L : Matrix supp supp ℝ := Matrix.diagonal a₀.ofLp
  have hL_eq : (fun ω' ↦ g (id ω', a₀)) = fun x ↦ L.toEuclideanLin x + 0 := by
    ext ω' k; simp [g, L, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  have hmap : P₀.map (fun ω' ↦ g (id ω', a₀)) = multivariateGaussian 0 S₀ := by
    change (multivariateGaussian 0 D).map (fun ω' ↦ g (id ω', a₀)) = _
    rw [hL_eq, TauCeti.Probability.map_affine_multivariateGaussian 0 hD_psd L 0, map_zero,
      add_zero, hVDV]
  have hscaled := tendstoInDistribution_congr_target hslut hZ.aemeasurable
    (hmap.trans hZ.map_eq.symm)
  refine tendstoInDistribution_congr_ae_eventually_eq hscaled
    (fun n ↦ (measurable_const_smul (√(n : ℝ))).comp_aemeasurable ((hraw_meas n).sub_const _)) ?_
  filter_upwards [hC_ae] with s hs
  filter_upwards [(eventually_ge_atTop 1).and
    (eventually_all.mpr fun k ↦ (hs k).eventually (lt_mem_nhds (hC_pos k)))] with n ⟨hn1, hpos⟩
  ext k
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hChat0 : empAtRisk (samplePrefix S n s) k.1 ≠ 0 := (hpos k).ne'
  have hC0 : atRiskProb μX μY k.1 ≠ 0 := (hC_pos k).ne'
  have hsum : (∑ i ∈ Finset.range n, Y i s) k =
      (n : ℝ) * (((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, if E k.1 (S i s) then (1 : ℝ) else 0) *
          atRiskProb μX μY k.1 -
        empAtRisk (samplePrefix S n s) k.1 * (leftTruncLaw μX μY).real {q | E k.1 q}) := by
    have hproj : (∑ i ∈ Finset.range n, Y i s) k = ∑ i ∈ Finset.range n, (Y i s k : ℝ) := by simp
    rw [hproj, empAtRisk_samplePrefix_eq_range]
    dsimp [Y, score, ratioScoreVec]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul]; field_simp [hn0]
  simp only [g, a, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hraw_eq n s k, hpop_eq k]
  change √(n : ℝ) * (((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, if E k.1 (S i s) then (1 : ℝ) else 0) /
      empAtRisk (samplePrefix S n s) k.1 -
      (leftTruncLaw μX μY).real {q | E k.1 q} / atRiskProb μX μY k.1) =
    (empAtRisk (samplePrefix S n s) k.1 * atRiskProb μX μY k.1)⁻¹ *
      ((√(n : ℝ))⁻¹ * (∑ i ∈ Finset.range n, Y i s) k)
  rw [hsum, ← sqrt_mul_inv_eq_inv_sqrt]; field_simp [hn0, hChat0, hC0]

private lemma covMatrix_hazardScoreVec {Δ ω : ℕ} [IsFiniteMeasure μX] [SFinite μY]
    (hX : HasLaw X (leftTruncLaw μX μY) P) :
    TauCeti.covMatrix (P.map (ratioScoreVec (xSupport Δ ω) (fun k p ↦ p.1 = k) μX μY ∘ X)) =
      Matrix.diagonal fun k : xSupport Δ ω ↦
        margXCondPmf μX μY k.1 * atRiskProb μX μY k.1 * jointAtRiskProb μX μY k.1 (k.1 + 1) := by
  refine covMatrix_eq_diagonal_of_lt_zero
    (memLp_ratioScoreVec hX.aemeasurable (xSupport Δ ω) (fun k p ↦ p.1 = k) μX μY)
    (fun {k k'} hlt ↦ ?_) (fun k ↦ ?_)
  · rw [cov_ratioScoreVec_apply hX (xSupport Δ ω) (fun k p ↦ p.1 = k) k k']
    have he1 : {p : ℕ × ℕ | p.1 = k.1 ∧ p.1 = k'.1} = ∅ := by ext p; simp; omega
    have he2 : {p : ℕ × ℕ | p.1 = k.1 ∧ p.2 ≤ k'.1 ∧ k'.1 ≤ p.1} = ∅ := by ext p; simp; omega
    have he3 : {p : ℕ × ℕ | p.1 = k'.1 ∧ p.2 ≤ k.1 ∧ k.1 ≤ p.1} =
        {p : ℕ × ℕ | p.1 = max k.1 k'.1 ∧ p.2 ≤ min k.1 k'.1} := by
      ext p; simp [Nat.max_eq_right hlt.le, Nat.min_eq_left hlt.le]; omega
    rw [he1, he2, he3, measureReal_empty, ← crossHazardProb_def, ← margXCondPmf_def,
      ← margXCondPmf_def]
    have horth := margXCondPmf_max_mul_jointAtRiskProb (μX := μX) (μY := μY) k.1 k'.1
    rw [Nat.max_eq_right hlt.le] at horth
    linear_combination margXCondPmf μX μY k.1 * horth
  · rw [cov_ratioScoreVec_apply hX (xSupport Δ ω) (fun k p ↦ p.1 = k) k k]
    have he1 : {p : ℕ × ℕ | p.1 = k.1 ∧ p.1 = k.1} = {p : ℕ × ℕ | p.1 = k.1} := by ext p; simp
    have he2 : (leftTruncLaw μX μY).real {p | p.1 = k.1 ∧ p.2 ≤ k.1 ∧ k.1 ≤ p.1} =
        margXCondPmf μX μY k.1 := by
      rw [leftTruncLaw_apply_real, margXCondPmf_def, leftTruncLaw_apply_real]
      congr 2; ext p; simp only [Set.mem_inter_iff, mem_truncEvent, Set.mem_ofPred_eq]; omega
    rw [he1, ← margXCondPmf_def, he2, jointAtRiskProb_self, ← atRiskProb_sub_margXCondPmf k.1]
    ring

private lemma covMatrix_revHazardScoreVec {Δ m ω : ℕ} [IsFiniteMeasure μY]
    (h : IsLeftTruncSupport Δ m ω μX μY) (hX : HasLaw X (leftTruncLaw μX μY) P) :
    TauCeti.covMatrix (P.map (ratioScoreVec (ySupport Δ m) (fun y p ↦ p.2 = y) μX μY ∘ X)) =
      Matrix.diagonal fun y : ySupport Δ m ↦
        if y.1 = Δ + 1 then 0
        else
          margYCondPmf μX μY y.1 * atRiskProb μX μY y.1 * jointAtRiskProb μX μY (y.1 - 1) y.1 := by
  refine covMatrix_eq_diagonal_of_lt_zero
    (memLp_ratioScoreVec hX.aemeasurable (ySupport Δ m) (fun y p ↦ p.2 = y) μX μY)
    (fun {y y'} hlt ↦ ?_) (fun y ↦ ?_)
  · rw [cov_ratioScoreVec_apply hX (ySupport Δ m) (fun y p ↦ p.2 = y) y y']
    have he1 : {p : ℕ × ℕ | p.2 = y.1 ∧ p.2 = y'.1} = ∅ := by ext p; simp; omega
    have he2 : {p : ℕ × ℕ | p.2 = y.1 ∧ p.2 ≤ y'.1 ∧ y'.1 ≤ p.1} =
        {p : ℕ × ℕ | p.2 = min y.1 y'.1 ∧ max y.1 y'.1 ≤ p.1} := by
      ext p; simp [Nat.min_eq_left hlt.le, Nat.max_eq_right hlt.le]; omega
    have he3 : {p : ℕ × ℕ | p.2 = y'.1 ∧ p.2 ≤ y.1 ∧ y.1 ≤ p.1} = ∅ := by ext p; simp; omega
    rw [he1, he2, he3, measureReal_empty, ← crossRevHazardProb_def, ← margYCondPmf_def,
      ← margYCondPmf_def]
    have horth := margYCondPmf_min_mul_jointAtRiskProb (μX := μX) (μY := μY) y.1 y'.1
    rw [Nat.min_eq_left hlt.le] at horth
    linear_combination margYCondPmf μX μY y'.1 * horth
  · rw [cov_ratioScoreVec_apply hX (ySupport Δ m) (fun y p ↦ p.2 = y) y y]
    have he1 : {p : ℕ × ℕ | p.2 = y.1 ∧ p.2 = y.1} = {p : ℕ × ℕ | p.2 = y.1} := by ext p; simp
    have he2 : (leftTruncLaw μX μY).real {p | p.2 = y.1 ∧ p.2 ≤ y.1 ∧ y.1 ≤ p.1} =
        margYCondPmf μX μY y.1 := by
      rw [leftTruncLaw_apply_real, margYCondPmf_def, leftTruncLaw_apply_real]
      congr 2; ext p; simp only [Set.mem_inter_iff, mem_truncEvent, Set.mem_ofPred_eq]; omega
    rw [he1, ← margYCondPmf_def, he2, jointAtRiskProb_self]
    by_cases hy0 : y.1 = Δ + 1
    · simp only [hy0, ↓reduceIte, atRiskProb_bot_eq_margYCondPmf h]; ring
    · have hy1 : 1 ≤ y.1 := by have := (mem_ySupport.mp y.2).1; omega
      simp only [hy0, ↓reduceIte, ← atRiskProb_sub_margYCondPmf hy1]; ring

end RatioScoreHelpers

/-! ### Hazard and reverse-hazard asymptotic normality, independence, and consistency -/

/-- Mutual independence of coordinates under
`multivariateGaussian 0 (hazardCovMatrix Δ ω μX μY)`. -/
theorem iIndepFun_coord_hazardCovMatrix {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    (Δ ω : ℕ) (μX μY : Measure ℕ) {Z : Ω' → EuclideanSpace ℝ (xSupport Δ ω)}
    (hZ : HasLaw Z (multivariateGaussian 0 (hazardCovMatrix Δ ω μX μY)) P') :
    iIndepFun (fun (k : xSupport Δ ω) ω' ↦ Z ω' k) P' :=
  iIndepFun_coord_of_hasLaw_multivariateGaussian_diagonal
    (posSemidef_hazardCovMatrix Δ ω μX μY) (fun i j hij ↦ by simp [hazardCovMatrix_apply, hij]) hZ

/-- Mutual independence of coordinates under
`multivariateGaussian 0 (revHazardCovMatrix Δ m μX μY)`. -/
theorem iIndepFun_coord_revHazardCovMatrix {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    (Δ m : ℕ) (μX μY : Measure ℕ) {Z : Ω' → EuclideanSpace ℝ (ySupport Δ m)}
    (hZ : HasLaw Z (multivariateGaussian 0 (revHazardCovMatrix Δ m μX μY)) P') :
    iIndepFun (fun (y : ySupport Δ m) ω' ↦ Z ω' y) P' :=
  iIndepFun_coord_of_hasLaw_multivariateGaussian_diagonal
    (posSemidef_revHazardCovMatrix Δ m μX μY)
    (fun i j hij ↦ by simp [revHazardCovMatrix_apply, hij]) hZ

/-- Mutual independence of coordinates under
`multivariateGaussian 0 (revHazardTestCovMatrix Δ m μX μY)`. -/
theorem iIndepFun_coord_revHazardTestCovMatrix {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    (Δ m : ℕ) (μX μY : Measure ℕ) {Z : Ω' → EuclideanSpace ℝ (yTestSupport Δ m)}
    (hZ : HasLaw Z (multivariateGaussian 0 (revHazardTestCovMatrix Δ m μX μY)) P') :
    iIndepFun (fun (y : yTestSupport Δ m) ω' ↦ Z ω' y) P' :=
  iIndepFun_coord_of_hasLaw_multivariateGaussian_diagonal
    (posSemidef_revHazardTestCovMatrix Δ m μX μY)
    (fun i j hij ↦ by simp [revHazardTestCovMatrix_apply, hij]) hZ

section HazardAndRevHazardResults

variable {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {Δ m ω : ℕ} {μX μY : Measure ℕ} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
  {S : ℕ → Ω → ℕ × ℕ}

/-- Asymptotic multivariate normality of `rawEmpHazardVec`. -/
theorem tendstoInDistribution_rawEmpHazardVec (h : IsLeftTruncSupport Δ m ω μX μY)
    {Z : Ω' → EuclideanSpace ℝ (xSupport Δ ω)}
    (hindep : iIndepFun S P) (hlaw : ∀ i, HasLaw (S i) (leftTruncLaw μX μY) P)
    (hZ : HasLaw Z (multivariateGaussian 0 (hazardCovMatrix Δ ω μX μY)) P') :
    TendstoInDistribution
      (fun (n : ℕ) s ↦ √(n : ℝ) • (rawEmpHazardVec Δ ω (samplePrefix S n s) - hazardVec Δ ω μX))
      atTop Z (fun _ ↦ P) P' := by
  refine tendstoInDistribution_ratio_vec hindep hlaw (xSupport Δ ω) (fun k p ↦ p.1 = k)
    (covMatrix_hazardScoreVec (hlaw 0)) (fun k ↦ atRiskProb_pos h k.2) ?_
    (fun n ↦ aemeasurable_rawEmpHazardVec (fun i ↦ (hlaw i).aemeasurable) Δ ω n)
    (fun n s k ↦ by rw [rawEmpHazardVec_apply, empHazard_def, empFStar_samplePrefix_eq_range])
    (fun k ↦ by rw [hazardVec_apply, hazardRate_eq_margXCondPmf_div_atRiskProb h k.2,
      margXCondPmf_def]) hZ
  rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
    hazardCovMatrix_def]
  congr 1; ext k
  by_cases hkω : k.1 = ω
  · simp [hkω, jointAtRiskProb_top_succ h]
  · have hC0 : atRiskProb μX μY k.1 ≠ 0 := (atRiskProb_pos h k.2).ne'
    simp only [hkω, ↓reduceIte]; field_simp [hC0]

/-- Asymptotic multivariate normality `\sqrt{n}(\hat{\bm{\Lambda}}_n - \bm{\Lambda})
\xrightarrow{\mathcal{L}} N(\mathbf{0}, \bm{\Sigma}_f)`. -/
theorem tendstoInDistribution_empHazardVec (h : IsLeftTruncSupport Δ m ω μX μY)
    {Z : Ω' → EuclideanSpace ℝ (xSupport Δ ω)}
    (hindep : iIndepFun S P) (hlaw : ∀ i, HasLaw (S i) (leftTruncLaw μX μY) P)
    (hZ : HasLaw Z (multivariateGaussian 0 (hazardCovMatrix Δ ω μX μY)) P') :
    TendstoInDistribution
      (fun (n : ℕ) s ↦ √(n : ℝ) • (empHazardVec Δ ω (samplePrefix S n s) - hazardVec Δ ω μX))
      atTop Z (fun _ ↦ P) P' := by
  refine tendstoInDistribution_congr_ae_eventually_eq
    (tendstoInDistribution_rawEmpHazardVec h hindep hlaw hZ)
    (fun n ↦ (measurable_const_smul (√(n : ℝ))).comp_aemeasurable
      ((aemeasurable_empHazardVec (fun i ↦ (hlaw i).aemeasurable) Δ ω n).sub_const _)) ?_
  have hω_mem : ω ∈ xSupport Δ ω := mem_xSupport.mpr ⟨h.add_one_le_omega, le_rfl⟩
  filter_upwards [ae_eventually_mem_trapezoid_samplePrefix h hlaw,
    ae_tendsto_empAtRisk hindep hlaw ω] with s htrap_s hCtop_s
  filter_upwards [hCtop_s.eventually (lt_mem_nhds (atRiskProb_pos h hω_mem))] with n hpos
  congr 2; ext k; rw [empHazardVec_apply, rawEmpHazardVec_apply]
  split_ifs with hkω
  · have htop_eq : empAtRisk (samplePrefix S n s) ω = empFStar (samplePrefix S n s) ω :=
      empAtRisk_top_eq_empFStar (Δ := Δ) (m := m) (ω := ω)
        (fun j ↦ by rw [samplePrefix_apply]; exact htrap_s j.1)
    rw [hkω, empHazard_def, ← htop_eq, div_self hpos.ne']
  · rfl

/-- Almost-sure convergence of `\hat{\lambda}_n(x)` to `\lambda(x)` on `xSupport Δ ω`. -/
theorem ae_tendsto_empHazard (h : IsLeftTruncSupport Δ m ω μX μY)
    (hindep : iIndepFun S P) (hlaw : ∀ i, HasLaw (S i) (leftTruncLaw μX μY) P)
    {x : ℕ} (hx : x ∈ xSupport Δ ω) :
    ∀ᵐ s ∂P, Tendsto (fun n ↦ empHazard (samplePrefix S n s) x) atTop (𝓝 (hazardRate μX x)) := by
  filter_upwards [ae_tendsto_empFStar hindep hlaw x, ae_tendsto_empAtRisk hindep hlaw x]
    with s hf hC
  rw [hazardRate_eq_margXCondPmf_div_atRiskProb h hx]; simp_rw [empHazard_def]
  exact Filter.Tendsto.div hf hC (atRiskProb_pos h hx).ne'

/-- Almost-sure convergence of `rawEmpHazardVec` to `hazardVec`. -/
theorem ae_tendsto_rawEmpHazardVec (h : IsLeftTruncSupport Δ m ω μX μY)
    (hindep : iIndepFun S P) (hlaw : ∀ i, HasLaw (S i) (leftTruncLaw μX μY) P) :
    ∀ᵐ s ∂P, Tendsto (fun n ↦ rawEmpHazardVec Δ ω (samplePrefix S n s))
      atTop (𝓝 (hazardVec Δ ω μX)) := by
  simp_rw [rawEmpHazardVec_def, hazardVec_def]
  exact ae_tendsto_toLp fun x ↦ ae_tendsto_empHazard h hindep hlaw x.2

/-- Almost-sure convergence of `\hat{\bm{\Lambda}}_n` to `\bm{\Lambda}`. -/
theorem ae_tendsto_empHazardVec (h : IsLeftTruncSupport Δ m ω μX μY)
    (hindep : iIndepFun S P) (hlaw : ∀ i, HasLaw (S i) (leftTruncLaw μX μY) P) :
    ∀ᵐ s ∂P, Tendsto (fun n ↦ empHazardVec Δ ω (samplePrefix S n s))
      atTop (𝓝 (hazardVec Δ ω μX)) := by
  simp_rw [empHazardVec_def, hazardVec_def]
  refine ae_tendsto_toLp fun x ↦ ?_
  by_cases hxω : x.1 = ω
  · simp [hxω, hazardRate_top h]
  · simpa [hxω] using ae_tendsto_empHazard h hindep hlaw x.2

/-- Convergence in probability `\hat{\bm{\Lambda}}_n \xrightarrow{\mathcal{P}} \bm{\Lambda}`. -/
theorem tendstoInMeasure_empHazardVec (h : IsLeftTruncSupport Δ m ω μX μY)
    (hindep : iIndepFun S P) (hlaw : ∀ i, HasLaw (S i) (leftTruncLaw μX μY) P) :
    TendstoInMeasure P (fun n s ↦ empHazardVec Δ ω (samplePrefix S n s))
      atTop (fun _ ↦ hazardVec Δ ω μX) :=
  tendstoInMeasure_of_tendsto_ae
    (fun n ↦
      (aemeasurable_empHazardVec (fun i ↦ (hlaw i).aemeasurable) Δ ω n).aestronglyMeasurable)
    (ae_tendsto_empHazardVec h hindep hlaw)

/-- Strict positivity of `(1 - \lambda(x)) / f_*(x)` when `x.1 < ω` and `pmfX μX x.1 > 0`. -/
lemma log_empHazard_var_pos (h : IsLeftTruncSupport Δ m ω μX μY) (x : xSupport Δ ω)
    (hx : x.1 < ω) (hpmf : 0 < pmfX μX x.1) :
    0 < (1 - hazardRate μX x.1) / margXCondPmf μX μY x.1 :=
  div_pos (one_sub_hazardRate_pos h hx) ((margXCondPmf_pos_iff h x.2).mpr hpmf)

/-- Log-scale delta-method asymptotic normality `\sqrt{n}(\log \hat{\lambda}_n(x) - \log \lambda(x))
\xrightarrow{\mathcal{L}} N(0, (1 - \lambda(x)) / f_*(x))` when `0 < pmfX μX x.1`. -/
theorem tendstoInDistribution_log_empHazard (h : IsLeftTruncSupport Δ m ω μX μY)
    (hindep : iIndepFun S P) (hlaw : ∀ i, HasLaw (S i) (leftTruncLaw μX μY) P)
    (x : xSupport Δ ω) (hpmf : 0 < pmfX μX x.1) {W : Ω' → ℝ}
    (hW : HasLaw W (gaussianReal 0
      ⟨(1 - hazardRate μX x.1) / margXCondPmf μX μY x.1,
        div_nonneg (sub_nonneg.mpr (hazardRate_le_one μX x.1))
          (by rw [margXCondPmf_def]; exact measureReal_nonneg)⟩) P') :
    TendstoInDistribution
      (fun (n : ℕ) s ↦
        √(n : ℝ) * (Real.log (empHazard (samplePrefix S n s) x.1) - Real.log (hazardRate μX x.1)))
      atTop W (fun _ ↦ P) P' := by
  have hlam_pos : 0 < hazardRate μX x.1 := by
    rw [hazardRate_eq_margXCondPmf_div_atRiskProb h x.2]
    exact div_pos ((margXCondPmf_pos_iff h x.2).mpr hpmf) (atRiskProb_pos h x.2)
  let P₀ : Measure (EuclideanSpace ℝ (xSupport Δ ω)) :=
    multivariateGaussian 0 (hazardCovMatrix Δ ω μX μY)
  have hZ₀ : HasLaw (id : EuclideanSpace ℝ (xSupport Δ ω) → EuclideanSpace ℝ (xSupport Δ ω))
      (multivariateGaussian 0 (hazardCovMatrix Δ ω μX μY)) P₀ := ⟨aemeasurable_id, Measure.map_id⟩
  have hraw := tendstoInDistribution_rawEmpHazardVec h hindep hlaw hZ₀
  let g : EuclideanSpace ℝ (xSupport Δ ω) → ℝ := fun v ↦ Real.log (v x)
  let grad : EuclideanSpace ℝ (xSupport Δ ω) :=
    WithLp.toLp 2 fun k ↦ if k = x then (hazardRate μX x.1)⁻¹ else 0
  have hlog_deriv :
      HasDerivAt Real.log (hazardRate μX x.1)⁻¹
        (EuclideanSpace.proj (𝕜 := ℝ) x (hazardVec Δ ω μX)) := by
    simpa using Real.hasDerivAt_log hlam_pos.ne'
  have hg_fderiv : HasFDerivAt g (innerSL ℝ grad) (hazardVec Δ ω μX) := by
    have hlin : (hazardRate μX x.1)⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) x = innerSL ℝ grad := by
      ext v; simp [grad, PiLp.inner_apply, mul_comm]
    have hg_eq : g = Real.log ∘ EuclideanSpace.proj (𝕜 := ℝ) x := by ext v; simp [g]
    rw [hg_eq, ← hlin]
    exact hlog_deriv.comp_hasFDerivAt (hazardVec Δ ω μX)
      (EuclideanSpace.proj (𝕜 := ℝ) x).hasFDerivAt
  have hg_meas (n : ℕ) :
      AEMeasurable (fun s ↦ g (rawEmpHazardVec Δ ω (samplePrefix S n s))) P := by
    simp_rw [g, rawEmpHazardVec_apply]
    exact Real.measurable_log.comp_aemeasurable
      (aemeasurable_empHazard (fun i ↦ (hlaw i).aemeasurable) n x.1)
  have hquad : grad.ofLp ⬝ᵥ (hazardCovMatrix Δ ω μX μY).mulVec grad.ofLp =
      (1 - hazardRate μX x.1) / margXCondPmf μX μY x.1 := by
    rw [dotProduct, Finset.sum_eq_single x (fun k _ hkx ↦ by simp [grad, hkx]) (by simp),
      Matrix.mulVec, dotProduct,
      Finset.sum_eq_single x (fun k _ hkx ↦ by simp [grad, hkx]) (by simp)]
    simp only [grad, ↓reduceIte, hazardCovMatrix_diag_eq_alt h x]
    have hlam0 : hazardRate μX x.1 ≠ 0 := hlam_pos.ne'
    field_simp [hlam0]
  have hS := posSemidef_hazardCovMatrix Δ ω μX μY
  have hnn : (⟨grad.ofLp ⬝ᵥ (hazardCovMatrix Δ ω μX μY).mulVec grad.ofLp,
      hS.dotProduct_mulVec_nonneg grad.ofLp⟩ : ℝ≥0) =
    ⟨(1 - hazardRate μX x.1) / margXCondPmf μX μY x.1,
      div_nonneg (sub_nonneg.mpr (hazardRate_le_one μX x.1))
        (by rw [margXCondPmf_def]; exact measureReal_nonneg)⟩ := Subtype.ext hquad
  have hW' : HasLaw W (gaussianReal 0
      ⟨grad.ofLp ⬝ᵥ (hazardCovMatrix Δ ω μX μY).mulVec grad.ofLp,
        hS.dotProduct_mulVec_nonneg grad.ofLp⟩) P' := by rwa [hnn]
  have hr : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  simpa only [g, rawEmpHazardVec_apply, hazardVec_apply] using
    tendstoInDistribution_smul_sub_gaussianReal_of_hasFDerivAt hS hr hraw hZ₀ hg_meas hg_fderiv hW'

/-- Asymptotic multivariate normality of `rawEmpRevHazardVec`. -/
theorem tendstoInDistribution_rawEmpRevHazardVec (h : IsLeftTruncSupport Δ m ω μX μY)
    {Z : Ω' → EuclideanSpace ℝ (ySupport Δ m)}
    (hindep : iIndepFun S P) (hlaw : ∀ i, HasLaw (S i) (leftTruncLaw μX μY) P)
    (hZ : HasLaw Z (multivariateGaussian 0 (revHazardCovMatrix Δ m μX μY)) P') :
    TendstoInDistribution
      (fun (n : ℕ) s ↦
        √(n : ℝ) • (rawEmpRevHazardVec Δ m (samplePrefix S n s) - revHazardVec Δ m μY))
      atTop Z (fun _ ↦ P) P' := by
  refine tendstoInDistribution_ratio_vec hindep hlaw (ySupport Δ m) (fun y p ↦ p.2 = y)
    (covMatrix_revHazardScoreVec h (hlaw 0))
    (fun y ↦ atRiskProb_pos h (ySupport_subset_xSupport h.hm_le y.2)) ?_
    (fun n ↦ aemeasurable_rawEmpRevHazardVec (fun i ↦ (hlaw i).aemeasurable) Δ m n)
    (fun n s y ↦ by rw [rawEmpRevHazardVec_apply, empRevHazard_def, empGStar_samplePrefix_eq_range])
    (fun y ↦ by rw [revHazardVec_apply, revHazardRate_eq_margYCondPmf_div_atRiskProb h y.2,
      margYCondPmf_def]) hZ
  rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
    revHazardCovMatrix_def]
  congr 1; ext y
  by_cases hy0 : y.1 = Δ + 1
  · simp [hy0]
  · have hC0 : atRiskProb μX μY y.1 ≠ 0 :=
      (atRiskProb_pos h (ySupport_subset_xSupport h.hm_le y.2)).ne'
    simp only [hy0, ↓reduceIte]; field_simp [hC0]

/-- Asymptotic multivariate normality `\sqrt{n}(\hat{\mathbf{B}}_n - \mathbf{B})
\xrightarrow{\mathcal{L}} N(\mathbf{0}, \bm{\Sigma}_g)`. -/
theorem tendstoInDistribution_empRevHazardVec (h : IsLeftTruncSupport Δ m ω μX μY)
    {Z : Ω' → EuclideanSpace ℝ (ySupport Δ m)}
    (hindep : iIndepFun S P) (hlaw : ∀ i, HasLaw (S i) (leftTruncLaw μX μY) P)
    (hZ : HasLaw Z (multivariateGaussian 0 (revHazardCovMatrix Δ m μX μY)) P') :
    TendstoInDistribution
      (fun (n : ℕ) s ↦ √(n : ℝ) • (empRevHazardVec Δ m (samplePrefix S n s) - revHazardVec Δ m μY))
      atTop Z (fun _ ↦ P) P' := by
  refine tendstoInDistribution_congr_ae_eventually_eq
    (tendstoInDistribution_rawEmpRevHazardVec h hindep hlaw hZ)
    (fun n ↦ (measurable_const_smul (√(n : ℝ))).comp_aemeasurable
      ((aemeasurable_empRevHazardVec (fun i ↦ (hlaw i).aemeasurable) Δ m n).sub_const _)) ?_
  have hbot_mem : Δ + 1 ∈ xSupport Δ ω := mem_xSupport.mpr ⟨le_rfl, h.add_one_le_omega⟩
  filter_upwards [ae_eventually_mem_trapezoid_samplePrefix h hlaw,
    ae_tendsto_empAtRisk hindep hlaw (Δ + 1)] with s htrap_s hCbot_s
  filter_upwards [hCbot_s.eventually (lt_mem_nhds (atRiskProb_pos h hbot_mem))] with n hpos
  congr 2; ext y; rw [empRevHazardVec_apply, rawEmpRevHazardVec_apply]
  split_ifs with hy0
  · have hbot_eq : empAtRisk (samplePrefix S n s) (Δ + 1) =
        empGStar (samplePrefix S n s) (Δ + 1) :=
      empAtRisk_bot_eq_empGStar (Δ := Δ) (m := m) (ω := ω)
        (fun j ↦ by rw [samplePrefix_apply]; exact htrap_s j.1)
    rw [hy0, empRevHazard_def, ← hbot_eq, div_self hpos.ne']
  · rfl

/-- Asymptotic multivariate normality `\sqrt{n}(\hat{\mathbf{B}}_n^* - \mathbf{B}^*)
\xrightarrow{\mathcal{L}} N(\mathbf{0}, \bm{\Sigma}_g^*)` on `yTestSupport Δ m`. -/
theorem tendstoInDistribution_empRevHazardTestVec (h : IsLeftTruncSupport Δ m ω μX μY)
    {Z : Ω' → EuclideanSpace ℝ (yTestSupport Δ m)}
    (hindep : iIndepFun S P) (hlaw : ∀ i, HasLaw (S i) (leftTruncLaw μX μY) P)
    (hZ : HasLaw Z (multivariateGaussian 0 (revHazardTestCovMatrix Δ m μX μY)) P') :
    TendstoInDistribution
      (fun (n : ℕ) s ↦
        √(n : ℝ) • (empRevHazardTestVec Δ m (samplePrefix S n s) - revHazardTestVec Δ m μY))
      atTop Z (fun _ ↦ P) P' := by
  let P₀ : Measure (EuclideanSpace ℝ (ySupport Δ m)) :=
    multivariateGaussian 0 (revHazardCovMatrix Δ m μX μY)
  have hZ₀ : HasLaw (id : EuclideanSpace ℝ (ySupport Δ m) → EuclideanSpace ℝ (ySupport Δ m))
      (multivariateGaussian 0 (revHazardCovMatrix Δ m μX μY)) P₀ :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hraw := tendstoInDistribution_rawEmpRevHazardVec h hindep hlaw hZ₀
  let ι : yTestSupport Δ m → ySupport Δ m := fun y ↦ ⟨y.1, yTestSupport_subset_ySupport Δ m y.2⟩
  let proj : EuclideanSpace ℝ (ySupport Δ m) → EuclideanSpace ℝ (yTestSupport Δ m) :=
    fun v ↦ WithLp.toLp 2 fun y ↦ v (ι y)
  have hproj_cont : Continuous proj :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun y ↦
      (continuous_apply (ι y)).comp (PiLp.continuous_ofLp 2 _))
  have hcomp := hraw.continuous_comp hproj_cont
  have hsub : (revHazardCovMatrix Δ m μX μY).submatrix ι ι = revHazardTestCovMatrix Δ m μX μY := by
    ext y y'
    by_cases hyy : y = y'
    · subst hyy
      have hne : y.1 ≠ Δ + 1 := by have := (mem_yTestSupport.mp y.2).1; omega
      simp [ι, revHazardCovMatrix_apply, revHazardTestCovMatrix_apply, hne]
    · have hι : ι y ≠ ι y' :=
        fun hEq ↦ hyy (Subtype.ext (by simpa [ι] using congrArg Subtype.val hEq))
      simp [Matrix.submatrix_apply, revHazardCovMatrix_apply, revHazardTestCovMatrix_apply,
        hyy, hι]
  have hmap : P₀.map (proj ∘ id) = multivariateGaussian 0 (revHazardTestCovMatrix Δ m μX μY) := by
    change (multivariateGaussian 0 (revHazardCovMatrix Δ m μX μY)).map proj = _
    rw [TauCeti.Probability.map_comp_multivariateGaussian 0
      (posSemidef_revHazardCovMatrix Δ m μX μY) ι, hsub]
    exact congrArg (fun m₀ ↦ multivariateGaussian m₀ (revHazardTestCovMatrix Δ m μX μY))
      (by ext; simp)
  have hseq : (fun (n : ℕ) ↦ proj ∘ fun s ↦
      √(n : ℝ) • (rawEmpRevHazardVec Δ m (samplePrefix S n s) - revHazardVec Δ m μY)) =
      fun (n : ℕ) s ↦
        √(n : ℝ) • (empRevHazardTestVec Δ m (samplePrefix S n s) - revHazardTestVec Δ m μY) := by
    ext n s y; simp [proj, ι]
  rw [hseq] at hcomp
  exact tendstoInDistribution_congr_target hcomp hZ.aemeasurable (hmap.trans hZ.map_eq.symm)

/-- Almost-sure convergence of `\hat{\beta}_n(y)` to `\beta(y)` on `ySupport Δ m`. -/
theorem ae_tendsto_empRevHazard (h : IsLeftTruncSupport Δ m ω μX μY)
    (hindep : iIndepFun S P) (hlaw : ∀ i, HasLaw (S i) (leftTruncLaw μX μY) P)
    {y : ℕ} (hy : y ∈ ySupport Δ m) :
    ∀ᵐ s ∂P, Tendsto (fun n ↦ empRevHazard (samplePrefix S n s) y)
      atTop (𝓝 (revHazardRate μY y)) := by
  filter_upwards [ae_tendsto_empGStar hindep hlaw y, ae_tendsto_empAtRisk hindep hlaw y]
    with s hg hC
  rw [revHazardRate_eq_margYCondPmf_div_atRiskProb h hy]; simp_rw [empRevHazard_def]
  exact Filter.Tendsto.div hg hC (atRiskProb_pos h (ySupport_subset_xSupport h.hm_le hy)).ne'

/-- Almost-sure convergence of `rawEmpRevHazardVec` to `revHazardVec`. -/
theorem ae_tendsto_rawEmpRevHazardVec (h : IsLeftTruncSupport Δ m ω μX μY)
    (hindep : iIndepFun S P) (hlaw : ∀ i, HasLaw (S i) (leftTruncLaw μX μY) P) :
    ∀ᵐ s ∂P, Tendsto (fun n ↦ rawEmpRevHazardVec Δ m (samplePrefix S n s))
      atTop (𝓝 (revHazardVec Δ m μY)) := by
  simp_rw [rawEmpRevHazardVec_def, revHazardVec_def]
  exact ae_tendsto_toLp fun y ↦ ae_tendsto_empRevHazard h hindep hlaw y.2

/-- Almost-sure convergence of `\hat{\mathbf{B}}_n` to `\mathbf{B}`. -/
theorem ae_tendsto_empRevHazardVec (h : IsLeftTruncSupport Δ m ω μX μY)
    (hindep : iIndepFun S P) (hlaw : ∀ i, HasLaw (S i) (leftTruncLaw μX μY) P) :
    ∀ᵐ s ∂P, Tendsto (fun n ↦ empRevHazardVec Δ m (samplePrefix S n s))
      atTop (𝓝 (revHazardVec Δ m μY)) := by
  simp_rw [empRevHazardVec_def, revHazardVec_def]
  refine ae_tendsto_toLp fun y ↦ ?_
  by_cases hy0 : y.1 = Δ + 1
  · simp [hy0, revHazardRate_bot h]
  · simpa [hy0] using ae_tendsto_empRevHazard h hindep hlaw y.2

/-- Convergence in probability `\hat{\mathbf{B}}_n \xrightarrow{\mathcal{P}} \mathbf{B}`. -/
theorem tendstoInMeasure_empRevHazardVec (h : IsLeftTruncSupport Δ m ω μX μY)
    (hindep : iIndepFun S P) (hlaw : ∀ i, HasLaw (S i) (leftTruncLaw μX μY) P) :
    TendstoInMeasure P (fun n s ↦ empRevHazardVec Δ m (samplePrefix S n s))
      atTop (fun _ ↦ revHazardVec Δ m μY) :=
  tendstoInMeasure_of_tendsto_ae
    (fun n ↦
      (aemeasurable_empRevHazardVec (fun i ↦ (hlaw i).aemeasurable) Δ m n).aestronglyMeasurable)
    (ae_tendsto_empRevHazardVec h hindep hlaw)

end HazardAndRevHazardResults

end Papers.arxiv_2108_04854
