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

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2108_04854.Covariance
public import Papers.arxiv_2108_04854.Defs
public import Papers.arxiv_2108_04854.Estimators
import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import Mathlib.Probability.StrongLaw

/-!
# Discrete Random Left-Truncation: Strong Consistency and At-Risk Asymptotic Normality

Strong law of large numbers, convergence in probability, and multivariate central limit theorem
for the empirical conditional marginals and empirical at-risk vector under random left-truncation,
proved under standard Lean axioms.

## Main declarations

- **Trapezoid support and strong consistency**: `ae_eventually_mem_trapezoid_samplePrefix`,
  `ae_tendsto_empFStar`, `ae_tendsto_empGStar`, `ae_tendsto_empAtRisk`,
  `ae_tendsto_empJointAtRisk`, `ae_tendsto_empAtRiskVec`.
- **Convergence in probability**: `tendstoInMeasure_empFStar`, `tendstoInMeasure_empGStar`,
  `tendstoInMeasure_empAtRiskVec`.
- **At-risk covariance and multivariate CLT**: `posSemidef_atRiskCovMatrix`,
  `tendstoInDistribution_empAtRiskVec`.

## Source correspondence

- `arXiv:2108.04854`, Section 3.1 (``, ``) and Appendix B.2–B.3
  (``, ``).

## Formalization Notes

None.
-/

public section

open scoped ENNReal NNReal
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

private lemma ae_tendsto_avg_ite {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure (ℕ × ℕ)} {S : ℕ → Ω → ℕ × ℕ}
    (hindep : iIndepFun S P) (hlaw : ∀ i, HasLaw (S i) μ P)
    (q : ℕ × ℕ → Prop) [DecidablePred q] :
    ∀ᵐ s ∂P,
      Tendsto (fun (n : ℕ) ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, if q (S i s) then (1 : ℝ) else 0)
        atTop (𝓝 (μ.real {p | q p})) := by
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_of_hasLaw (hlaw 0)
  let g : ℕ × ℕ → ℝ := fun p ↦ if q p then (1 : ℝ) else 0
  let Y : ℕ → Ω → ℝ := fun i ↦ g ∘ S i
  have hY_int : Integrable (Y 0) P :=
    Integrable.of_bound
      ((Measurable.of_discrete (f := g)).comp_aemeasurable
        (hlaw 0).aemeasurable).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun s ↦ by dsimp [Y, g]; split_ifs <;> norm_num)
  rw [← integral_ite_one_zero (hlaw 0) q]
  simpa only [Y, g, Function.comp_apply, smul_eq_mul] using strong_law_ae Y hY_int
    (fun _ _ hij ↦ (hindep.comp (fun _ ↦ g) fun _ ↦ .of_discrete).indepFun hij)
    (fun i ↦ (identDistrib_of_hasLaw hlaw i).comp (Measurable.of_discrete (f := g)))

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

/-! ### Strong law, consistency, and at-risk asymptotic normality -/

/-- Under the standing support assumptions, an i.i.d. sample sequence from `leftTruncLaw μX μY`
lies in `trapezoid Δ m ω` at every sample index almost surely. -/
theorem ae_eventually_mem_trapezoid_samplePrefix {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Δ m ω : ℕ} {μX μY : Measure ℕ} [SFinite μY] (h : IsLeftTruncSupport Δ m ω μX μY)
    {S : ℕ → Ω → ℕ × ℕ} (hlaw : ∀ i, HasLaw (S i) (leftTruncLaw μX μY) P) :
    ∀ᵐ s ∂P, ∀ i : ℕ, S i s ∈ trapezoid Δ m ω := by
  rw [ae_all_iff]; intro i
  rw [ae_iff, show {s : Ω | S i s ∉ trapezoid Δ m ω} = (S i) ⁻¹' (trapezoid Δ m ω : Set (ℕ × ℕ))ᶜ
    from rfl, ← Measure.map_apply_of_aemeasurable (hlaw i).aemeasurable .of_discrete,
    (hlaw i).map_eq]
  exact leftTruncLaw_trapezoid_compl_eq_zero h

private noncomputable def atRiskIndVec (Δ ω : ℕ) (p : ℕ × ℕ) : EuclideanSpace ℝ (xSupport Δ ω) :=
  WithLp.toLp 2 fun k : xSupport Δ ω ↦ if p.2 ≤ k.1 ∧ k.1 ≤ p.1 then (1 : ℝ) else 0

private lemma memLp_atRiskIndVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℕ × ℕ} (hX : AEMeasurable X P) (Δ ω : ℕ) :
    MemLp (atRiskIndVec Δ ω ∘ X) 2 P :=
  memLp_toLp_of_coord_le hX _ (B := fun _ ↦ 1) fun _ _ ↦ by split_ifs <;> norm_num

section AtRiskAsymptotics

variable {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {μX μY : Measure ℕ} {S : ℕ → Ω → ℕ × ℕ}

/-- Strong law of large numbers for `\hat{f}_{*,n}(x)`. -/
theorem ae_tendsto_empFStar (hindep : iIndepFun S P)
    (hlaw : ∀ i, HasLaw (S i) (leftTruncLaw μX μY) P) (x : ℕ) :
    ∀ᵐ s ∂P, Tendsto (fun n ↦ empFStar (samplePrefix S n s) x)
      atTop (𝓝 (margXCondPmf μX μY x)) := by
  simpa only [empFStar_samplePrefix_eq_range, margXCondPmf_def] using
    ae_tendsto_avg_ite hindep hlaw (fun p ↦ p.1 = x)

/-- Strong law of large numbers for `\hat{g}_{*,n}(y)`. -/
theorem ae_tendsto_empGStar (hindep : iIndepFun S P)
    (hlaw : ∀ i, HasLaw (S i) (leftTruncLaw μX μY) P) (y : ℕ) :
    ∀ᵐ s ∂P, Tendsto (fun n ↦ empGStar (samplePrefix S n s) y)
      atTop (𝓝 (margYCondPmf μX μY y)) := by
  simpa only [empGStar_samplePrefix_eq_range, margYCondPmf_def] using
    ae_tendsto_avg_ite hindep hlaw (fun p ↦ p.2 = y)

/-- Strong law of large numbers for `\hat{C}_n(x)`. -/
theorem ae_tendsto_empAtRisk (hindep : iIndepFun S P)
    (hlaw : ∀ i, HasLaw (S i) (leftTruncLaw μX μY) P) (x : ℕ) :
    ∀ᵐ s ∂P, Tendsto (fun n ↦ empAtRisk (samplePrefix S n s) x) atTop (𝓝 (atRiskProb μX μY x)) := by
  simpa only [empAtRisk_samplePrefix_eq_range, atRiskProb_def] using
    ae_tendsto_avg_ite hindep hlaw (fun p ↦ p.2 ≤ x ∧ x ≤ p.1)

/-- Strong law of large numbers for `\hat{c}_n(u, v)`. -/
theorem ae_tendsto_empJointAtRisk (hindep : iIndepFun S P)
    (hlaw : ∀ i, HasLaw (S i) (leftTruncLaw μX μY) P) (u v : ℕ) :
    ∀ᵐ s ∂P, Tendsto (fun n ↦ empJointAtRisk (samplePrefix S n s) u v)
      atTop (𝓝 (jointAtRiskProb μX μY u v)) := by
  have heq_set : {p : ℕ × ℕ | p.2 ≤ min u v ∧ max u v ≤ p.1} =
      {p : ℕ × ℕ | p.2 ≤ u ∧ u ≤ p.1 ∧ p.2 ≤ v ∧ v ≤ p.1} := by
    ext p; simp only [Set.mem_ofPred_eq, le_min_iff, max_le_iff]; tauto
  simpa only [empJointAtRisk_samplePrefix_eq_range, jointAtRiskProb_def, heq_set] using
    ae_tendsto_avg_ite hindep hlaw (fun p ↦ p.2 ≤ min u v ∧ max u v ≤ p.1)

/-- Strong law of large numbers for `\hat{\mathbf{C}}_n`. -/
theorem ae_tendsto_empAtRiskVec (Δ ω : ℕ) (hindep : iIndepFun S P)
    (hlaw : ∀ i, HasLaw (S i) (leftTruncLaw μX μY) P) :
    ∀ᵐ s ∂P, Tendsto (fun n ↦ empAtRiskVec Δ ω (samplePrefix S n s))
      atTop (𝓝 (atRiskVec Δ ω μX μY)) := by
  simp_rw [empAtRiskVec_def, atRiskVec_def]
  exact ae_tendsto_toLp fun x ↦ ae_tendsto_empAtRisk hindep hlaw x.1

/-- Convergence in probability of `\hat{f}_{*,n}(x)` to `f_*(x)`. -/
theorem tendstoInMeasure_empFStar (hindep : iIndepFun S P)
    (hlaw : ∀ i, HasLaw (S i) (leftTruncLaw μX μY) P) (x : ℕ) :
    TendstoInMeasure P (fun n s ↦ empFStar (samplePrefix S n s) x)
      atTop (fun _ ↦ margXCondPmf μX μY x) :=
  tendstoInMeasure_of_tendsto_ae
    (fun n ↦ (aemeasurable_empFStar (fun i ↦ (hlaw i).aemeasurable) n x).aestronglyMeasurable)
    (ae_tendsto_empFStar hindep hlaw x)

/-- Convergence in probability of `\hat{g}_{*,n}(y)` to `g_*(y)`. -/
theorem tendstoInMeasure_empGStar (hindep : iIndepFun S P)
    (hlaw : ∀ i, HasLaw (S i) (leftTruncLaw μX μY) P) (y : ℕ) :
    TendstoInMeasure P (fun n s ↦ empGStar (samplePrefix S n s) y)
      atTop (fun _ ↦ margYCondPmf μX μY y) :=
  tendstoInMeasure_of_tendsto_ae
    (fun n ↦ (aemeasurable_empGStar (fun i ↦ (hlaw i).aemeasurable) n y).aestronglyMeasurable)
    (ae_tendsto_empGStar hindep hlaw y)

/-- Convergence in probability `\hat{\mathbf{C}}_n \xrightarrow{\mathcal{P}} \mathbf{C}`. -/
theorem tendstoInMeasure_empAtRiskVec (Δ ω : ℕ) (hindep : iIndepFun S P)
    (hlaw : ∀ i, HasLaw (S i) (leftTruncLaw μX μY) P) :
    TendstoInMeasure P (fun n s ↦ empAtRiskVec Δ ω (samplePrefix S n s))
      atTop (fun _ ↦ atRiskVec Δ ω μX μY) :=
  tendstoInMeasure_of_tendsto_ae
    (fun n ↦
      (aemeasurable_empAtRiskVec (fun i ↦ (hlaw i).aemeasurable) Δ ω n).aestronglyMeasurable)
    (ae_tendsto_empAtRiskVec Δ ω hindep hlaw)

private lemma integral_atRiskIndVec {X : Ω → ℕ × ℕ}
    (hX : HasLaw X (leftTruncLaw μX μY) P) (Δ ω : ℕ) :
    ∫ s, atRiskIndVec Δ ω (X s) ∂P = atRiskVec Δ ω μX μY := by
  have hprob : IsProbabilityMeasure (leftTruncLaw μX μY) := isProbabilityMeasure_of_hasLaw hX
  have hint : Integrable (fun s ↦ atRiskIndVec Δ ω (X s)) P :=
    (memLp_atRiskIndVec hX.aemeasurable Δ ω).integrable one_le_two
  ext k; rw [integral_euclidean_apply hint, atRiskVec_apply, atRiskProb_def]
  exact integral_ite_one_zero hX (fun p ↦ p.2 ≤ k.1 ∧ k.1 ≤ p.1)

private lemma covMatrix_atRiskIndVec {X : Ω → ℕ × ℕ}
    (hX : HasLaw X (leftTruncLaw μX μY) P) (Δ ω : ℕ) :
    TauCeti.covMatrix (P.map (atRiskIndVec Δ ω ∘ X)) = atRiskCovMatrix Δ ω μX μY := by
  have hprob : IsProbabilityMeasure (leftTruncLaw μX μY) := isProbabilityMeasure_of_hasLaw hX
  have hLp := memLp_atRiskIndVec hX.aemeasurable Δ ω
  have hm (j : xSupport Δ ω) :
      ∫ s : Ω, ((atRiskIndVec Δ ω ∘ X) s j : ℝ) ∂P = atRiskProb μX μY j.1 := by
    rw [atRiskProb_def]; exact integral_ite_one_zero hX (fun p ↦ p.2 ≤ j.1 ∧ j.1 ≤ p.1)
  ext k' k
  rw [covMatrix_map_apply hLp k' k, atRiskCovMatrix_apply, covariance_euclidean_eq_sub hLp k' k]
  have hprod (s : Ω) :
      ((atRiskIndVec Δ ω ∘ X) s k' : ℝ) * ((atRiskIndVec Δ ω ∘ X) s k : ℝ) =
        if (X s).2 ≤ k'.1 ∧ k'.1 ≤ (X s).1 ∧ (X s).2 ≤ k.1 ∧ k.1 ≤ (X s).1 then 1 else 0 := by
    dsimp [atRiskIndVec]
    by_cases h1 : (X s).2 ≤ k'.1 ∧ k'.1 ≤ (X s).1 <;>
      by_cases h2 : (X s).2 ≤ k.1 ∧ k.1 ≤ (X s).1 <;> simp [h1, h2]
  simp_rw [hprod]
  rw [integral_ite_one_zero hX (fun p ↦ p.2 ≤ k'.1 ∧ k'.1 ≤ p.1 ∧ p.2 ≤ k.1 ∧ k.1 ≤ p.1),
    ← jointAtRiskProb_def, hm k', hm k]

/-- Asymptotic multivariate normality `\sqrt{n}(\hat{\mathbf{C}}_n - \mathbf{C})
\xrightarrow{\mathcal{L}} N(\mathbf{0}, \bm{\Sigma}_c)`. -/
theorem tendstoInDistribution_empAtRiskVec (Δ ω : ℕ) {Z : Ω' → EuclideanSpace ℝ (xSupport Δ ω)}
    (hindep : iIndepFun S P) (hlaw : ∀ i, HasLaw (S i) (leftTruncLaw μX μY) P)
    (hZ : HasLaw Z (multivariateGaussian 0 (atRiskCovMatrix Δ ω μX μY)) P') :
    TendstoInDistribution
      (fun (n : ℕ) s ↦ √(n : ℝ) • (empAtRiskVec Δ ω (samplePrefix S n s) - atRiskVec Δ ω μX μY))
      atTop Z (fun _ ↦ P) P' := by
  let Y : ℕ → Ω → EuclideanSpace ℝ (xSupport Δ ω) := fun i ↦ atRiskIndVec Δ ω ∘ S i
  have hZ' : HasLaw Z (multivariateGaussian 0 (TauCeti.covMatrix (P.map (Y 0)))) P' := by
    rwa [covMatrix_atRiskIndVec (hlaw 0) Δ ω]
  have hclt := tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
    (hindep.comp (fun _ ↦ atRiskIndVec Δ ω) fun _ ↦ .of_discrete)
    (fun i ↦ (identDistrib_of_hasLaw hlaw i).comp (Measurable.of_discrete (f := atRiskIndVec Δ ω)))
    (memLp_atRiskIndVec (hlaw 0).aemeasurable Δ ω) hZ'
  rw [show (∫ s, Y 0 s ∂P) = atRiskVec Δ ω μX μY from integral_atRiskIndVec (hlaw 0) Δ ω] at hclt
  have heq :
      (fun (n : ℕ) s ↦ √(n : ℝ) • (empAtRiskVec Δ ω (samplePrefix S n s) - atRiskVec Δ ω μX μY)) =
      fun (n : ℕ) s ↦
        (√(n : ℝ))⁻¹ • (∑ i ∈ Finset.range n, Y i s - (n : ℝ) • atRiskVec Δ ω μX μY) := by
    ext n s k
    by_cases hn : n = 0
    · subst hn; simp
    · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      have hsum : (∑ i ∈ Finset.range n, Y i s) k =
          ∑ i ∈ Finset.range n, if (S i s).2 ≤ k.1 ∧ k.1 ≤ (S i s).1 then (1 : ℝ) else 0 := by
        simp [Y, atRiskIndVec]
      simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, empAtRiskVec_apply,
        empAtRisk_samplePrefix_eq_range, hsum, ← sqrt_mul_inv_eq_inv_sqrt]
      field_simp [hn0]
  rwa [heq]

end AtRiskAsymptotics

/-- Positive semidefiniteness of `atRiskCovMatrix Δ ω μX μY`. -/
theorem posSemidef_atRiskCovMatrix (Δ ω : ℕ) (μX μY : Measure ℕ) :
    (atRiskCovMatrix Δ ω μX μY).PosSemidef := by
  let c := (μX.prod μY) truncEvent
  by_cases hc : c = 0 ∨ c = ⊤
  · have hzero : leftTruncLaw μX μY = 0 := by
      rw [leftTruncLaw_def, ProbabilityTheory.cond]; rcases hc with hc0 | hctop <;> simp_all [c]
    have hmat : atRiskCovMatrix Δ ω μX μY = 0 := by
      ext x y; simp [atRiskCovMatrix_apply, jointAtRiskProb_def, atRiskProb_def, hzero]
    exact hmat ▸ Matrix.PosSemidef.zero
  · push Not at hc
    have hprob : IsProbabilityMeasure (leftTruncLaw μX μY) :=
      ⟨by rw [leftTruncLaw_def, ProbabilityTheory.cond_apply .of_discrete, Set.inter_univ]
          exact ENNReal.inv_mul_cancel hc.1 hc.2⟩
    have hid : HasLaw (id : ℕ × ℕ → ℕ × ℕ) (leftTruncLaw μX μY) (leftTruncLaw μX μY) :=
      ⟨aemeasurable_id, Measure.map_id⟩
    rw [← covMatrix_atRiskIndVec hid Δ ω]
    exact posSemidef_covMatrix_map (memLp_atRiskIndVec aemeasurable_id Δ ω)

end Papers.arxiv_2108_04854
