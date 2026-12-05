module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alicja Dembczak-Kołodziejczyk and Anna Lytova,
"On the empirical spectral distribution for certain models related to sample covariance matrices
with different correlations", arXiv:2103.03204 (v1), https://arxiv.org/abs/2103.03204. Original
paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Papers.arxiv_2103_03204.Defs
public import Papers.arxiv_2103_03204.StieltjesEquation

import Mathlib.Topology.UrysohnsBounded
import TauCeti.Analysis.Complex.Conformal.Vitali
import TauCeti.MeasureTheory.Measure.ResolventTransform.WeakConvergence

/-!
# Weak Spectral Convergence in Probability and Signed-Weight Moment Bridges

This module develops the probabilistic weak-convergence, Vitali Stieltjes-transform, and
signed-measure moment-bridge infrastructure for `arXiv:2103.03204v1`:

1. **Weak convergence in probability of random probability measures on `ℝ`**: neighborhood
   definition `Papers.«arxiv-2103.03204».TendstoWeaklyInProb`, equivalence with convergence in
   probability in the Lévy–Prokhorov metric
   (`Papers.«arxiv-2103.03204».tendstoWeaklyInProb_iff_levyProkhorovDist`), convergence in
   probability of bounded continuous test integrals
   (`Papers.«arxiv-2103.03204».TendstoWeaklyInProb.tendsto_integral_bcf_inProb`), and equivalence
   with pointwise convergence in probability of resolvent transforms on `{Im z > 0}`
   (`Papers.«arxiv-2103.03204».tendstoWeaklyInProb_iff_tendsto_resolventTransform_inProb`).
2. **Empirical spectral resolvents and Vitali high-strip reduction**: normalized resolvent-trace
   identity for real Hermitian matrices
   (`Papers.«arxiv-2103.03204».resolventTransform_spectralMeasure_real`), holomorphic Vitali
   extension of mean spectral resolvent convergence from an upper half-plane strip `{z : ℂ | η₁ <
   z.im}` to all `z.im ≠ 0`
   (`Papers.«arxiv-2103.03204».tendsto_integral_resolventTransform_spectralMeasure_of_high_im`),
   and upgrade with vanishing upper-half-plane variance to `L²`, in-probability, and
   weak-in-probability spectral convergence
   (`Papers.«arxiv-2103.03204».tendstoWeaklyInProb_spectralMeasure_of_high_im_and_var`).
3. **Unconditional signed-weight to second-moment bridge**: automatic sign consistency and
   total-variation moments `p ∈ {1, 2, 3}` for signed weak limits under Assumption 2
   (`Papers.«arxiv-2103.03204».HasSignedWeightLimit.isSignedWeightLimitMeasure`), and
   unconditional upgrade from `Papers.«arxiv-2103.03204».HasSignedWeightLimit` to
   `Papers.«arxiv-2103.03204».HasSecondMomentWeightLimit`
   (`Papers.«arxiv-2103.03204».HasSignedWeightLimit.toHasSecondMomentWeightLimit`).

## Main declarations

* `Papers.«arxiv-2103.03204».TendstoWeaklyInProb`,
  `Papers.«arxiv-2103.03204».tendstoWeaklyInProb_def`,
  `Papers.«arxiv-2103.03204».tendstoWeaklyInProb_iff`,
  `Papers.«arxiv-2103.03204».tendstoWeaklyInProb_iff_levyProkhorovDist`,
  `Papers.«arxiv-2103.03204».TendstoWeaklyInProb.tendsto_integral_bcf_inProb`,
  `Papers.«arxiv-2103.03204».tendstoWeaklyInProb_iff_tendsto_resolventTransform_inProb`.
* `Papers.«arxiv-2103.03204».resolventTransform_spectralMeasure_real`,
  `Papers.«arxiv-2103.03204».tendsto_integral_resolventTransform_spectralMeasure_of_high_im`,
  `Papers.«arxiv-2103.03204».tendstoWeaklyInProb_spectralMeasure_of_high_im_and_var`.
* `Papers.«arxiv-2103.03204».HasSignedWeightLimit.isSignedWeightLimitMeasure`,
  `Papers.«arxiv-2103.03204».HasSignedWeightLimit.toHasSecondMomentWeightLimit`.

## Source correspondence

* `main.tex` (`arXiv:2103.03204v1`): Assumption 2, `Section 2`, `Lemma 2.1`, `Lemma 2.2`, and
  `Lemma 2.3`.

## Formalization notes

None.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ComplexConjugate ENNReal Matrix NNReal

namespace Papers.arxiv_2103_03204


/-! ### 1. Weak convergence in probability of random probability measures on `ℝ` -/

section WeakConvergenceInProbability

/-- Weak convergence in probability of random Borel probability measures `μs n` on `ℝ` to a
deterministic Borel probability measure `μ`: for every weak neighborhood `U ∈ 𝓝 μ`, the outer
measure `(P n).real {ω | μs n ω ∉ U}` tends to `0` as `n → ∞`. -/
def TendstoWeaklyInProb {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (μs : ∀ n, Ω n → ProbabilityMeasure ℝ)
    (μ : ProbabilityMeasure ℝ) : Prop :=
  ∀ U ∈ 𝓝 μ, Tendsto (fun n ↦ (P n).real {ω | μs n ω ∉ U}) atTop (𝓝 0)

/-- Definitional expansion of `TendstoWeaklyInProb`. -/
theorem tendstoWeaklyInProb_def {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (μs : ∀ n, Ω n → ProbabilityMeasure ℝ)
    (μ : ProbabilityMeasure ℝ) :
    TendstoWeaklyInProb P μs μ =
      ∀ U ∈ 𝓝 μ, Tendsto (fun n ↦ (P n).real {ω | μs n ω ∉ U}) atTop (𝓝 0) := by rfl

@[simp, grind =]
theorem tendstoWeaklyInProb_iff {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {μs : ∀ n, Ω n → ProbabilityMeasure ℝ}
    {μ : ProbabilityMeasure ℝ} :
    TendstoWeaklyInProb P μs μ ↔
      ∀ U ∈ 𝓝 μ, Tendsto (fun n ↦ (P n).real {ω | μs n ω ∉ U}) atTop (𝓝 0) := by rfl

/-- On finite measure spaces, `TendstoWeaklyInProb` is equivalent to convergence to `0` in outer
measure of the Lévy–Prokhorov distance `levyProkhorovDist (μs n ω) μ`. -/
theorem tendstoWeaklyInProb_iff_levyProkhorovDist
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsFiniteMeasure (P n)] {μs : ∀ n, Ω n → ProbabilityMeasure ℝ}
    {μ : ProbabilityMeasure ℝ} :
    TendstoWeaklyInProb P μs μ ↔
      ∀ ε > 0, Tendsto
        (fun n ↦ (P n).real {ω | ε ≤ levyProkhorovDist (μs n ω : Measure ℝ) (μ : Measure ℝ)})
        atTop (𝓝 0) := by
  let e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := ℝ)
  rw [tendstoWeaklyInProb_iff]
  refine ⟨fun h ε hε ↦ ?_, fun h U hU ↦ ?_⟩
  · let U : Set (ProbabilityMeasure ℝ) := e ⁻¹' Metric.ball (e μ) ε
    have hset (n : ℕ) : {ω | ε ≤ levyProkhorovDist (μs n ω : Measure ℝ) (μ : Measure ℝ)} =
        {ω | μs n ω ∉ U} := by
      ext ω; simp only [U, mem_ofPred_eq, mem_preimage, Metric.mem_ball, not_lt]; rfl
    simp_rw [hset]; exact h U (e.continuous.continuousAt (Metric.ball_mem_nhds (e μ) hε))
  · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
      (e.symm.continuous.continuousAt (by simpa using hU : U ∈ 𝓝 (e.symm (e μ))))
    refine squeeze_zero (fun _ ↦ measureReal_nonneg)
      (fun n ↦ measureReal_mono ?_ (measure_ne_top (P n) _)) (h ε hε)
    intro ω hω; change μs n ω ∉ U at hω; change ε ≤ dist (e (μs n ω)) (e μ)
    by_contra hlt; push Not at hlt
    exact hω (by simpa using hball (Metric.mem_ball.mpr hlt))

/-- Weak convergence in probability implies convergence in probability of bounded continuous test
integrals `∫ x, φ x ∂(μs n ω)` to `∫ x, φ x ∂μ`. -/
theorem TendstoWeaklyInProb.tendsto_integral_bcf_inProb
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {μs : ∀ n, Ω n → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (h : TendstoWeaklyInProb P μs μ) (φ : BoundedContinuousFunction ℝ ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real
      {ω | ε ≤ |∫ x, φ x ∂(μs n ω : Measure ℝ) - ∫ x, φ x ∂(μ : Measure ℝ)|}) atTop (𝓝 0) := by
  let F : ProbabilityMeasure ℝ → ℝ := fun ν ↦ ∫ x, φ x ∂(ν : Measure ℝ)
  have hF : Continuous F := ProbabilityMeasure.continuous_integral_boundedContinuousFunction φ
  let U : Set (ProbabilityMeasure ℝ) := F ⁻¹' Metric.ball (F μ) ε
  have hset (n : ℕ) :
      {ω | ε ≤ |∫ x, φ x ∂(μs n ω : Measure ℝ) - ∫ x, φ x ∂(μ : Measure ℝ)|} =
        {ω | μs n ω ∉ U} := by ext ω; simp [U, F, Real.dist_eq]
  simp_rw [hset]; exact h U (hF.continuousAt (Metric.ball_mem_nhds (F μ) hε))

/-- On probability spaces, weak convergence in probability of random probability measures on `ℝ` is
equivalent to pointwise convergence in probability of their resolvent transforms on `{Im z > 0}`. -/
theorem tendstoWeaklyInProb_iff_tendsto_resolventTransform_inProb
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {μs : ∀ n, Ω n → ProbabilityMeasure ℝ}
    {μ : ProbabilityMeasure ℝ} :
    TendstoWeaklyInProb P μs μ ↔
      ∀ z : ℂ, 0 < z.im → ∀ ε > 0, Tendsto (fun n ↦ (P n).real
        {ω | ε ≤ ‖resolventTransform (μs n ω : Measure ℝ) z -
          resolventTransform (μ : Measure ℝ) z‖}) atTop (𝓝 0) := by
  rw [tendstoWeaklyInProb_iff]
  refine ⟨fun h z hz ε hε ↦ ?_, fun h U hU ↦ ?_⟩
  · let F : ProbabilityMeasure ℝ → ℂ := fun ν ↦ resolventTransform (ν : Measure ℝ) z
    have hF : Continuous F := SeqContinuous.continuous fun _ _ hν ↦
      ProbabilityMeasure.tendsto_resolventTransform_of_tendsto hν hz.ne'
    let V : Set (ProbabilityMeasure ℝ) := F ⁻¹' Metric.ball (F μ) ε
    have hset (n : ℕ) :
        {ω | ε ≤ ‖resolventTransform (μs n ω : Measure ℝ) z -
            resolventTransform (μ : Measure ℝ) z‖} = {ω | μs n ω ∉ V} := by
      ext ω; simp [V, F, dist_eq_norm]
    simp_rw [hset]; exact h V (hF.continuousAt (Metric.ball_mem_nhds (F μ) hε))
  · have : Nonempty {z : ℂ // 0 < z.im} := ⟨⟨Complex.I, by simp⟩⟩
    let z_seq : ℕ → {z : ℂ // 0 < z.im} := TopologicalSpace.denseSeq {z : ℂ // 0 < z.im}
    let D : Set ℂ := Set.range fun k ↦ (z_seq k).1
    have hD : {z : ℂ | 0 < z.im} ⊆ closure D := fun z hz ↦ by
      have hw := TopologicalSpace.denseRange_denseSeq {w : ℂ // 0 < w.im} ⟨z, hz⟩
      have himg := image_closure_subset_closure_image continuous_subtype_val
        (mem_image_of_mem Subtype.val hw)
      rwa [← range_comp] at himg
    have hfin_cover : ∃ (K : ℕ) (δ : ℝ), 0 < δ ∧ ∀ ν : ProbabilityMeasure ℝ,
        (∀ k < K, ‖resolventTransform (ν : Measure ℝ) (z_seq k).1 -
          resolventTransform (μ : Measure ℝ) (z_seq k).1‖ < δ) → ν ∈ U := by
      by_contra! hbad
      have hex (m : ℕ) := hbad m ((m : ℝ) + 1)⁻¹ (by positivity)
      let ν_seq : ℕ → ProbabilityMeasure ℝ := fun m ↦ Classical.choose (hex m)
      have hν_spec (m : ℕ) := Classical.choose_spec (hex m)
      have hconv_D : ∀ w ∈ D, Tendsto (fun m ↦ resolventTransform (ν_seq m : Measure ℝ) w)
          atTop (𝓝 (resolventTransform (μ : Measure ℝ) w)) := by
        rintro _ ⟨k, rfl⟩; rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (g := fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) ?_
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        filter_upwards [eventually_gt_atTop k] with m hm using ((hν_spec m).1 k hm).le
      obtain ⟨m, hm⟩ := ((ProbabilityMeasure.tendsto_of_tendsto_resolventTransform_of_subset_closure
        hD hconv_D).eventually hU).exists
      exact (hν_spec m).2 hm
    obtain ⟨K, δ, hδ, hcover⟩ := hfin_cover
    have hsub (n : ℕ) : {ω | μs n ω ∉ U} ⊆ ⋃ k ∈ Finset.range K,
        {ω | δ ≤ ‖resolventTransform (μs n ω : Measure ℝ) (z_seq k).1 -
          resolventTransform (μ : Measure ℝ) (z_seq k).1‖} := fun ω hω ↦ by
      change μs n ω ∉ U at hω; by_contra hnot
      simp only [mem_iUnion, Finset.mem_range, mem_ofPred_eq, not_exists, not_le] at hnot
      exact hω (hcover (μs n ω) hnot)
    exact squeeze_zero (fun _ ↦ measureReal_nonneg)
      (fun n ↦ (measureReal_mono (hsub n) (measure_ne_top (P n) _)).trans
        (measureReal_biUnion_finset_le _ _))
      (by simpa using tendsto_finsetSum (Finset.range K) fun k _ ↦ h (z_seq k).1 (z_seq k).2 δ hδ)

end WeakConvergenceInProbability

/-! ### 2. Real-matrix spectral resolvents and Vitali high-strip reduction -/

section SpectralMeasureConvergence

/-- Off `ℝ`, the resolvent transform of the empirical spectral measure of a real Hermitian matrix
`A` equals the normalized trace of `(A.map Complex.ofReal - z • 1)⁻¹`. -/
theorem resolventTransform_spectralMeasure_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) :
    resolventTransform (A.spectralMeasure hA : Measure ℝ) z =
      ((Fintype.card ι : ℕ) : ℂ)⁻¹ * ((A.map Complex.ofReal - z • 1)⁻¹).trace := by
  have hz_spec : z ∉ spectrum ℂ (A.map Complex.ofReal) := by
    rw [spectrum.mem_iff, not_not, Algebra.algebraMap_eq_smul_one, ← neg_sub]
    exact (hA.map_ofReal.isUnit_sub_smul_one_of_im_ne_zero hz).neg
  rw [← Matrix.spectralMeasure_map_ofReal A hA.map_ofReal,
    Matrix.resolventTransform_spectralMeasure (A.map Complex.ofReal) hA.map_ofReal hz_spec]

private lemma exists_averaged_spectral_probMeasure
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Ω → Matrix ι ι ℝ} (hM : ∀ ω, (M ω).IsHermitian)
    (hmeas : ∀ i j, AEMeasurable (fun ω ↦ M ω i j) P) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
      (∀ z : ℂ, z.im ≠ 0 → AEStronglyMeasurable
        (fun ω ↦ resolventTransform ((M ω).spectralMeasure (hM ω) : Measure ℝ) z) P) ∧
      (∀ z : ℂ, z.im ≠ 0 → resolventTransform ν z =
        ∫ ω, resolventTransform ((M ω).spectralMeasure (hM ω) : Measure ℝ) z ∂P) := by
  let B : Ω → Matrix ι ι ℝ := fun ω i j ↦ (hmeas i j).mk (fun ω' ↦ M ω' i j) ω
  let M' : Ω → Matrix ι ι ℝ := fun ω ↦ (1 / 2 : ℝ) • (B ω + (B ω)ᵀ)
  have hM'_meas : Measurable M' :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
      (((hmeas i j).measurable_mk).add ((hmeas j i).measurable_mk)).const_mul (1 / 2 : ℝ)
  have hM'_herm (ω : Ω) : (M' ω).IsHermitian := by
    ext i j; simp only [M', Matrix.conjTranspose_apply, star_trivial, Matrix.smul_apply,
      Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]; ring
  have hM'_ae : M' =ᵐ[P] M := by
    filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ (hmeas i j).ae_eq_mk.symm]
      with ω hω
    have hBM : B ω = M ω := by ext i j; exact hω i j
    have hMT : (M ω)ᵀ = M ω := by
      ext i j; simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (hM ω).eq i) j
    ext i j; simp only [M', hBM, hMT, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
  let d := Fintype.card ι
  have hd_ne : (d : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos (α := ι)).ne'
  let eigFn (k : Fin d) : Ω → ℝ :=
    (fun A : {A : Matrix ι ι ℝ // A.IsHermitian} ↦ A.2.eigenvalues₀ k) ∘
      fun ω ↦ ⟨M' ω, hM'_herm ω⟩
  have heig_meas (k : Fin d) : Measurable (eigFn k) :=
    ((measurable_pi_apply k).comp Matrix.measurable_eigenvalues₀).comp hM'_meas.subtype_mk
  let ν : Measure ℝ := (d : ℝ≥0∞)⁻¹ • ∑ k : Fin d, P.map (eigFn k)
  have hmap_prob (k : Fin d) : IsProbabilityMeasure (P.map (eigFn k)) :=
    ⟨by rw [Measure.map_apply (heig_meas k) MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    have hsum_univ : (∑ k : Fin d, P.map (eigFn k)) univ = (d : ℝ≥0∞) := by simp
    rw [smul_apply, hsum_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hd_ne (ENNReal.natCast_ne_top d)⟩
  have hspec_ae (z : ℂ) :
      (fun ω ↦ resolventTransform ((M' ω).spectralMeasure (hM'_herm ω) : Measure ℝ) z) =ᵐ[P]
        fun ω ↦ resolventTransform ((M ω).spectralMeasure (hM ω) : Measure ℝ) z := by
    filter_upwards [hM'_ae] with ω hω
    exact congrArg (fun ρ : ProbabilityMeasure ℝ ↦ resolventTransform (ρ : Measure ℝ) z)
      (Matrix.spectralMeasure_eq_of_charpoly_eq (hM'_herm ω) (hM ω) (congrArg Matrix.charpoly hω))
  refine ⟨ν, hν_prob, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have h_eq_sum :
        (fun ω ↦ resolventTransform ((M' ω).spectralMeasure (hM'_herm ω) : Measure ℝ) z) =
          fun ω ↦ (d : ℝ)⁻¹ • ∑ k : Fin d, resolvent (R := ℝ) z (eigFn k ω) := funext fun ω ↦ by
      rw [resolventTransform_apply,
        Matrix.integral_spectralMeasure_eq_sum_eigenvalues₀ (M' ω) (hM'_herm ω)]; rfl
    refine (?_ : Measurable _).aestronglyMeasurable.congr (hspec_ae z)
    rw [h_eq_sum]
    exact (Finset.measurable_sum Finset.univ fun k _ ↦
      (Complex.continuous_resolvent_real hz).measurable.comp (heig_meas k)).const_smul (d : ℝ)⁻¹
  · rw [resolventTransform_apply, integral_smul_measure,
      integral_finsetSum_measure fun k _ ↦ integrable_resolvent_of_im_ne_zero hz]
    have hterm (k : Fin d) : ∫ x, resolvent (R := ℝ) z x ∂(P.map (eigFn k)) =
        ∫ ω, resolvent (R := ℝ) z (eigFn k ω) ∂P :=
      integral_map (heig_meas k).aemeasurable
        (Complex.continuous_resolvent_real hz).aestronglyMeasurable
    have hint_k (k : Fin d) : Integrable (fun ω ↦ resolvent (R := ℝ) z (eigFn k ω)) P :=
      Integrable.of_bound
        ((Complex.continuous_resolvent_real hz).measurable.comp (heig_meas k)).aestronglyMeasurable
        |z.im|⁻¹ (ae_of_all _ fun _ ↦ Complex.norm_resolvent_real_le z _ hz)
    simp_rw [hterm]
    rw [← integral_finsetSum Finset.univ fun k _ ↦ hint_k k,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, ← integral_smul]
    refine (integral_congr_ae (ae_of_all _ fun ω ↦ ?_)).trans (integral_congr_ae (hspec_ae z))
    rw [resolventTransform_apply,
      Matrix.integral_spectralMeasure_eq_sum_eigenvalues₀ (M' ω) (hM'_herm ω)]; rfl

private lemma differentiableOn_resolventTransform_im_pos (ν : Measure ℝ) [IsFiniteMeasure ν] :
    DifferentiableOn ℂ (resolventTransform ν) {z : ℂ | 0 < z.im} := fun z hz ↦ by
  have hz_pos : 0 < z.im := hz
  exact (hasDerivAt_resolventTransform z fun ⟨x, _, hx⟩ ↦ by simp [← hx] at hz_pos)
    |>.differentiableAt.differentiableWithinAt

/-- **Vitali high-strip extension for expected spectral resolvents**: if the expected resolvent
transforms of empirical spectral measures of real Hermitian random matrices converge on an upper
half-plane strip `{z : ℂ | η₁ < z.im}` (`η₁ > 0`) to `resolventTransform μ z` for a probability
measure `μ`, then convergence holds at every `z : ℂ` with `z.im ≠ 0`. -/
theorem tendsto_integral_resolventTransform_spectralMeasure_of_high_im
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    [∀ n, DecidableEq (ι n)] [∀ n, Nonempty (ι n)]
    {M : ∀ n, Ω n → Matrix (ι n) (ι n) ℝ} (hM : ∀ n ω, (M n ω).IsHermitian)
    (hmeas : ∀ n i j, AEMeasurable (fun ω ↦ M n ω i j) (P n))
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hhigh : ∃ η₁ > 0, ∀ z : ℂ, η₁ < z.im → Tendsto
      (fun n ↦ ∫ ω, resolventTransform ((M n ω).spectralMeasure (hM n ω) : Measure ℝ) z ∂(P n))
      atTop (𝓝 (resolventTransform μ z)))
    {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto
      (fun n ↦ ∫ ω, resolventTransform ((M n ω).spectralMeasure (hM n ω) : Measure ℝ) z ∂(P n))
      atTop (𝓝 (resolventTransform μ z)) := by
  have hex (n : ℕ) := exists_averaged_spectral_probMeasure (hM n) (hmeas n)
  let ν : ℕ → Measure ℝ := fun n ↦ Classical.choose (hex n)
  have hν_prob (n : ℕ) : IsProbabilityMeasure (ν n) := (Classical.choose_spec (hex n)).1
  have hν_eq (n : ℕ) {w : ℂ} (hw : w.im ≠ 0) : resolventTransform (ν n) w =
      ∫ ω, resolventTransform ((M n ω).spectralMeasure (hM n ω) : Measure ℝ) w ∂(P n) :=
    (Classical.choose_spec (hex n)).2.2 w hw
  obtain ⟨η₁, hη₁, hstrip⟩ := hhigh
  let U_pos : Set ℂ := {w : ℂ | 0 < w.im}
  have hU_open : IsOpen U_pos := isOpen_lt continuous_const Complex.continuous_im
  have hU_conn : IsPreconnected U_pos := (convex_halfSpace_im_gt 0).isPreconnected
  let F : ℕ → ℂ → ℂ := fun n w ↦ resolventTransform (ν n) w
  have hF_bdd : TauCeti.IsLocallyBoundedOn F U_pos := by
    rw [TauCeti.isLocallyBoundedOn_def]; intro K hKΩ hK
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := fun w : ℂ ↦ (w.im)⁻¹)
      (Complex.continuous_im.continuousOn.inv₀ fun w hw ↦ (hKΩ hw).ne')
    refine ⟨C, fun n w hw ↦ ?_⟩; have hw_pos : 0 < w.im := hKΩ hw
    have hb := norm_resolventTransform_le (μ := ν n) hw_pos.ne'
    rw [probReal_univ, mul_one, abs_of_pos hw_pos] at hb
    have hc := hC w hw; simp only [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos)] at hc
    exact hb.trans hc
  let A : Set ℂ := {w : ℂ | η₁ < w.im}
  have hA_open : IsOpen A := isOpen_lt continuous_const Complex.continuous_im
  have hAΩ : A ⊆ U_pos := fun _ hw ↦ hη₁.trans hw
  let z₀ : ℂ := ((η₁ + 1 : ℝ) : ℂ) * Complex.I
  have hz₀A : z₀ ∈ A := by simp [A, z₀]
  have hacc : AccPt z₀ (𝓟 A) := accPt_iff_frequently_nhdsNE.mpr <|
    Filter.Eventually.frequently <| nhdsWithin_le_nhds <| hA_open.mem_nhds hz₀A
  obtain ⟨q, hq_diff, hq_eqA, hq_unif⟩ := TauCeti.vitali_of_tendsto hU_open hU_conn
    (fun n ↦ differentiableOn_resolventTransform_im_pos (ν n)) hF_bdd hAΩ (hAΩ hz₀A) hacc
    fun w hw ↦ (hstrip w hw).congr fun n ↦ (hν_eq n (hη₁.trans hw).ne').symm
  have hq_eq : U_pos.EqOn q (resolventTransform μ) :=
    (hq_diff.analyticOnNhd hU_open).eqOn_of_preconnected_of_eventuallyEq
      ((differentiableOn_resolventTransform_im_pos μ).analyticOnNhd hU_open)
      hU_conn (hAΩ hz₀A) (Filter.eventuallyEq_of_mem (hA_open.mem_nhds hz₀A) hq_eqA)
  have hupper (w : ℂ) (hw : 0 < w.im) : Tendsto
      (fun n ↦ ∫ ω, resolventTransform ((M n ω).spectralMeasure (hM n ω) : Measure ℝ) w ∂(P n))
      atTop (𝓝 (resolventTransform μ w)) := by
    have ht := hq_unif.tendsto_at hw; rw [hq_eq hw] at ht
    exact ht.congr fun n ↦ hν_eq n hw.ne'
  rcases hz.lt_or_gt with hlt | hgt
  · have ht := Complex.continuous_conj.continuousAt.tendsto.comp
      (hupper (conj z) (by simp [hlt]))
    rw [Measure.resolventTransform_conj, conj_conj] at ht
    refine ht.congr fun n ↦ ?_
    dsimp only [Function.comp_apply]; rw [← integral_conj]
    exact integral_congr_ae <| ae_of_all _ fun ω ↦ by
      dsimp only; rw [Measure.resolventTransform_conj, conj_conj]
  · exact hupper z hgt

/-- **Master spectral convergence upgrade from high-strip expectation and variance bounds**: if the
expected spectral resolvents converge on `{z : ℂ | η₁ < z.im}` (`η₁ > 0`) to `resolventTransform μ`
and their `L²` variances vanish at every `z` with `0 < z.im`, then off `ℝ` the expected resolvents,
`L²` errors, and tail probabilities converge, and the empirical spectral measures converge weakly in
probability to `μ`. -/
theorem tendstoWeaklyInProb_spectralMeasure_of_high_im_and_var
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    [∀ n, DecidableEq (ι n)] [∀ n, Nonempty (ι n)]
    {M : ∀ n, Ω n → Matrix (ι n) (ι n) ℝ} (hM : ∀ n ω, (M n ω).IsHermitian)
    (hmeas : ∀ n i j, AEMeasurable (fun ω ↦ M n ω i j) (P n))
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hhigh : ∃ η₁ > 0, ∀ z : ℂ, η₁ < z.im → Tendsto
      (fun n ↦ ∫ ω, resolventTransform ((M n ω).spectralMeasure (hM n ω) : Measure ℝ) z ∂(P n))
      atTop (𝓝 (resolventTransform μ z)))
    (hvar : ∀ z : ℂ, 0 < z.im → Tendsto (fun n ↦ ∫ ω,
      ‖resolventTransform ((M n ω).spectralMeasure (hM n ω) : Measure ℝ) z -
        ∫ ω', resolventTransform ((M n ω').spectralMeasure (hM n ω') : Measure ℝ) z ∂(P n)‖ ^ 2
        ∂(P n)) atTop (𝓝 0)) :
    (∀ z : ℂ, z.im ≠ 0 → Tendsto
      (fun n ↦ ∫ ω, resolventTransform ((M n ω).spectralMeasure (hM n ω) : Measure ℝ) z ∂(P n))
      atTop (𝓝 (resolventTransform μ z))) ∧
    (∀ z : ℂ, z.im ≠ 0 → Tendsto (fun n ↦ ∫ ω,
      ‖resolventTransform ((M n ω).spectralMeasure (hM n ω) : Measure ℝ) z -
        resolventTransform μ z‖ ^ 2 ∂(P n)) atTop (𝓝 0)) ∧
    (∀ z : ℂ, z.im ≠ 0 → ∀ ε > 0, Tendsto (fun n ↦ (P n).real
      {ω | ε ≤ ‖resolventTransform ((M n ω).spectralMeasure (hM n ω) : Measure ℝ) z -
        resolventTransform μ z‖}) atTop (𝓝 0)) ∧
    TendstoWeaklyInProb P (fun n ω ↦ (M n ω).spectralMeasure (hM n ω)) ⟨μ, inferInstance⟩ := by
  have h1 := fun (z : ℂ) (hz : z.im ≠ 0) ↦
    tendsto_integral_resolventTransform_spectralMeasure_of_high_im hM hmeas hhigh hz
  have haesm (n : ℕ) {z : ℂ} (hz : z.im ≠ 0) : AEStronglyMeasurable
      (fun ω ↦ resolventTransform ((M n ω).spectralMeasure (hM n ω) : Measure ℝ) z) (P n) :=
    (Classical.choose_spec (exists_averaged_spectral_probMeasure (hM n) (hmeas n))).2.1 z hz
  have hvar_all (z : ℂ) (hz : z.im ≠ 0) : Tendsto (fun n ↦ ∫ ω,
      ‖resolventTransform ((M n ω).spectralMeasure (hM n ω) : Measure ℝ) z -
        ∫ ω', resolventTransform ((M n ω').spectralMeasure (hM n ω') : Measure ℝ) z ∂(P n)‖ ^ 2
        ∂(P n)) atTop (𝓝 0) := by
    rcases hz.lt_or_gt with hlt | hgt
    · refine (hvar (conj z) (by simp [hlt])).congr fun n ↦
        integral_congr_ae <| ae_of_all _ fun ω ↦ ?_
      dsimp only
      have hmean :
          ∫ ω', resolventTransform
              ((M n ω').spectralMeasure (hM n ω') : Measure ℝ) (conj z) ∂(P n) =
            conj (∫ ω', resolventTransform ((M n ω').spectralMeasure (hM n ω') : Measure ℝ) z
              ∂(P n)) := by
        rw [← integral_conj]
        exact integral_congr_ae <| ae_of_all _ fun _ ↦ Measure.resolventTransform_conj _ z
      rw [Measure.resolventTransform_conj, hmean, ← map_sub, Complex.norm_conj]
    · exact hvar z hgt
  have hint_sub_sq (n : ℕ) {z : ℂ} (hz : z.im ≠ 0) (c : ℂ) : Integrable
      (fun ω ↦ ‖resolventTransform ((M n ω).spectralMeasure (hM n ω) : Measure ℝ) z - c‖ ^ 2)
      (P n) := by
    refine Integrable.of_bound
      (((haesm n hz).sub aestronglyMeasurable_const).norm.pow 2) ((|z.im|⁻¹ + ‖c‖) ^ 2)
      (ae_of_all _ fun ω ↦ ?_)
    set s := resolventTransform ((M n ω).spectralMeasure (hM n ω) : Measure ℝ) z
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hb : ‖s‖ ≤ |z.im|⁻¹ := by
      have h0 := norm_resolventTransform_le
        (μ := ((M n ω).spectralMeasure (hM n ω) : Measure ℝ)) hz
      rwa [probReal_univ, mul_one] at h0
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le s c).trans (add_le_add_left hb ‖c‖)) 2
  have h2 (z : ℂ) (hz : z.im ≠ 0) : Tendsto (fun n ↦ ∫ ω,
      ‖resolventTransform ((M n ω).spectralMeasure (hM n ω) : Measure ℝ) z -
        resolventTransform μ z‖ ^ 2 ∂(P n)) atTop (𝓝 0) := by
    let m_n (n : ℕ) : ℂ :=
      ∫ ω', resolventTransform ((M n ω').spectralMeasure (hM n ω') : Measure ℝ) z ∂(P n)
    have hbias : Tendsto (fun n ↦ 2 * ‖m_n n - resolventTransform μ z‖ ^ 2) atTop (𝓝 0) := by
      simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp (h1 z hz)).pow 2).const_mul 2
    have hupper_tend : Tendsto (fun n ↦ 2 * (∫ ω,
        ‖resolventTransform ((M n ω).spectralMeasure (hM n ω) : Measure ℝ) z - m_n n‖ ^ 2 ∂(P n)) +
          2 * ‖m_n n - resolventTransform μ z‖ ^ 2) atTop (𝓝 0) := by
      simpa using ((hvar_all z hz).const_mul 2).add hbias
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hupper_tend
    have hpt (ω : Ω n) :
        ‖resolventTransform ((M n ω).spectralMeasure (hM n ω) : Measure ℝ) z -
            resolventTransform μ z‖ ^ 2 ≤
          2 * ‖resolventTransform ((M n ω).spectralMeasure (hM n ω) : Measure ℝ) z - m_n n‖ ^ 2 +
            2 * ‖m_n n - resolventTransform μ z‖ ^ 2 := by
      set a := ‖resolventTransform ((M n ω).spectralMeasure (hM n ω) : Measure ℝ) z - m_n n‖
      set b := ‖m_n n - resolventTransform μ z‖
      have htri : ‖resolventTransform ((M n ω).spectralMeasure (hM n ω) : Measure ℝ) z -
          resolventTransform μ z‖ ≤ a + b := by
        simpa [a, b] using norm_sub_le_norm_sub_add_norm_sub
          (resolventTransform ((M n ω).spectralMeasure (hM n ω) : Measure ℝ) z)
          (m_n n) (resolventTransform μ z)
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2, sq_nonneg (a - b)]
    simpa [integral_add ((hint_sub_sq n hz (m_n n)).const_mul 2) (integrable_const _),
      integral_const_mul] using integral_mono (hint_sub_sq n hz (resolventTransform μ z))
        (((hint_sub_sq n hz (m_n n)).const_mul 2).add (integrable_const _)) hpt
  have h3 (z : ℂ) (hz : z.im ≠ 0) (ε : ℝ) (hε : 0 < ε) : Tendsto (fun n ↦ (P n).real
      {ω | ε ≤ ‖resolventTransform ((M n ω).spectralMeasure (hM n ω) : Measure ℝ) z -
        resolventTransform μ z‖}) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
      (by simpa using (h2 z hz).const_mul (ε ^ 2)⁻¹)
    have hset :
        {ω | ε ≤ ‖resolventTransform ((M n ω).spectralMeasure (hM n ω) : Measure ℝ) z -
            resolventTransform μ z‖} =
          {ω | ε ^ 2 ≤ ‖resolventTransform ((M n ω).spectralMeasure (hM n ω) : Measure ℝ) z -
            resolventTransform μ z‖ ^ 2} := by
      ext ω; exact ⟨fun h ↦ pow_le_pow_left₀ hε.le h 2,
        fun h ↦ (sq_le_sq₀ hε.le (norm_nonneg _)).mp h⟩
    rw [hset]
    exact (le_inv_mul_iff₀ (sq_pos_of_pos hε)).mpr <|
      mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
        (hint_sub_sq n hz (resolventTransform μ z)) (ε ^ 2)
  exact ⟨h1, h2, h3, tendstoWeaklyInProb_iff_tendsto_resolventTransform_inProb.mpr
    fun z hz ε hε ↦ h3 z hz.ne' ε hε⟩

end SpectralMeasureConvergence

/-! ### 3. Unconditional signed-weight to second-moment bridge -/

section SignedWeightBridge

private lemma measure_open_eq_zero_of_sign
    {μ₁ μ₂ : Measure ℝ} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {S O : Set ℝ} (hS : MeasurableSet S) (hO : IsOpen O) (h₁ : μ₁ S = 0) (h₂ : μ₂ Sᶜ = 0)
    (hlim : ∀ φ : BoundedContinuousFunction ℝ ℝ, (∀ x ∉ O, φ x = 0) →
      (∀ x, φ x ∈ Icc (0 : ℝ) 1) → ∫ x, φ x ∂μ₂ ≤ ∫ x, φ x ∂μ₁) :
    μ₂ O = 0 := by
  have hSO : μ₂ (S ∩ O) = 0 := by
    by_contra hne
    obtain ⟨K, hK_sub, hK_comp, hK_pos⟩ :=
      (hS.inter hO.measurableSet).exists_lt_isCompact (pos_iff_ne_zero.mpr hne)
    obtain ⟨V, hKV, hV_open, hμ₁_V⟩ := Set.exists_isOpen_lt_of_lt K (μ₂ K)
      (by rw [measure_mono_null (hK_sub.trans inter_subset_left) h₁]; exact hK_pos)
    let U : Set ℝ := V ∩ O
    have hU_open : IsOpen U := hV_open.inter hO
    obtain ⟨φ, hφ_zero, hφ_one, hφ_Icc⟩ := exists_bounded_zero_one_of_closed hU_open.isClosed_compl
      hK_comp.isClosed (disjoint_compl_left_iff_subset.mpr
        (subset_inter hKV (hK_sub.trans inter_subset_right)))
    have hineq := hlim φ (fun x hx ↦ hφ_zero fun hxU ↦ hx hxU.2) hφ_Icc
    have hlow : μ₂.real K ≤ ∫ x, φ x ∂μ₂ := by
      rw [← mul_one (μ₂.real K), ← smul_eq_mul, ← setIntegral_const,
        ← integral_indicator hK_comp.isClosed.measurableSet]
      refine integral_mono ((integrable_const (1 : ℝ)).indicator hK_comp.isClosed.measurableSet)
        (φ.integrable μ₂) fun x ↦ ?_
      by_cases hx : x ∈ K
      · have h1 : φ x = 1 := hφ_one hx; simp [hx, h1]
      · simp [hx, (hφ_Icc x).1]
    have hhigh_int : ∫ x, φ x ∂μ₁ ≤ μ₁.real U := by
      rw [← mul_one (μ₁.real U), ← smul_eq_mul, ← setIntegral_const,
        ← integral_indicator hU_open.measurableSet]
      refine integral_mono (φ.integrable μ₁)
        ((integrable_const (1 : ℝ)).indicator hU_open.measurableSet) fun x ↦ ?_
      by_cases hx : x ∈ U
      · simp [hx, (hφ_Icc x).2]
      · have hz : φ x = 0 := hφ_zero hx; simp [hx, hz]
    have hstrict : μ₁.real U < μ₂.real K :=
      ENNReal.toReal_strict_mono (measure_ne_top μ₂ K)
        ((measure_mono inter_subset_left).trans_lt hμ₁_V)
    linarith
  rw [← inter_union_compl O S, inter_comm O S, inter_comm O Sᶜ]
  exact measure_union_null hSO (measure_mono_null inter_subset_left h₂)

private def oddClampPowBCF (K : ℕ) {p : ℕ} (hp : 1 ≤ p) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : ℝ ↦ max (-(K : ℝ)) (min (K : ℝ) x) * |max (-(K : ℝ)) (min (K : ℝ) x)| ^ (p - 1))
    (by fun_prop) ((K : ℝ) ^ p) fun x ↦ by
      have hclamp : |max (-(K : ℝ)) (min (K : ℝ) x)| ≤ (K : ℝ) :=
        abs_le.mpr ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) K])
          (min_le_left _ _)⟩
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_abs, ← pow_succ', Nat.sub_add_cancel hp]
      exact pow_le_pow_left₀ (abs_nonneg _) hclamp p

private lemma oddClampPowBCF_props {K p : ℕ} (hp : 1 ≤ p) (x : ℝ) :
    (0 ≤ oddClampPowBCF K hp x * x ∧ oddClampPowBCF K hp x * x ≤ |x| ^ (p + 1)) ∧
    (0 ≤ x → oddClampPowBCF K hp x = (min (K : ℝ) |x|) ^ p) ∧
    (x ≤ 0 → oddClampPowBCF K hp x = -(min (K : ℝ) |x|) ^ p) := by
  have hclamp_abs : |max (-(K : ℝ)) (min (K : ℝ) x)| = min (K : ℝ) |x| := by
    rcases le_total 0 x with hx | hx
    · have hmin_nn : 0 ≤ min (K : ℝ) x := le_min (Nat.cast_nonneg K) hx
      rw [max_eq_right (le_trans (neg_nonpos.mpr (Nat.cast_nonneg K)) hmin_nn),
        abs_of_nonneg hmin_nn, abs_of_nonneg hx]
    · have hmin_eq : min (K : ℝ) x = x := min_eq_right (hx.trans (Nat.cast_nonneg K))
      rw [hmin_eq, abs_of_nonpos (max_le (neg_nonpos.mpr (Nat.cast_nonneg K)) hx), abs_of_nonpos hx]
      rcases le_total (-(K : ℝ)) x with hKx | hKx
      · rw [max_eq_right hKx, min_eq_right (neg_le.mp hKx)]
      · rw [max_eq_left hKx, neg_neg, min_eq_left (le_neg.mp hKx)]
  have hpos_form (hx : 0 ≤ x) : oddClampPowBCF K hp x = (min (K : ℝ) |x|) ^ p := by
    dsimp only [oddClampPowBCF, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
    have hmin_nn : 0 ≤ min (K : ℝ) x := le_min (Nat.cast_nonneg K) hx
    rw [hclamp_abs, max_eq_right (le_trans (neg_nonpos.mpr (Nat.cast_nonneg K)) hmin_nn),
      abs_of_nonneg hx, ← pow_succ', Nat.sub_add_cancel hp]
  have hneg_form (hx : x ≤ 0) : oddClampPowBCF K hp x = -(min (K : ℝ) |x|) ^ p := by
    dsimp only [oddClampPowBCF, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
    have hmax_np : max (-(K : ℝ)) (min (K : ℝ) x) ≤ 0 := by
      rw [min_eq_right (hx.trans (Nat.cast_nonneg K))]
      exact max_le (neg_nonpos.mpr (Nat.cast_nonneg K)) hx
    have hm : max (-(K : ℝ)) (min (K : ℝ) x) = -min (K : ℝ) |x| := by
      have habs := hclamp_abs; rw [abs_of_nonpos hmax_np] at habs; linarith
    rw [hclamp_abs, hm, neg_mul, ← pow_succ', Nat.sub_add_cancel hp]
  refine ⟨?_, hpos_form, hneg_form⟩
  have hmin_nn : 0 ≤ min (K : ℝ) |x| := le_min (Nat.cast_nonneg K) (abs_nonneg x)
  have hpow_le : (min (K : ℝ) |x|) ^ p ≤ |x| ^ p := pow_le_pow_left₀ hmin_nn (min_le_right _ _) p
  have hprod : oddClampPowBCF K hp x * x = (min (K : ℝ) |x|) ^ p * |x| := by
    rcases le_total 0 x with hx | hx
    · rw [hpos_form hx, abs_of_nonneg hx]
    · rw [hneg_form hx, abs_of_nonpos hx]; ring
  rw [hprod]
  exact ⟨mul_nonneg (pow_nonneg hmin_nn p) (abs_nonneg x),
    (mul_le_mul_of_nonneg_right hpow_le (abs_nonneg x)).trans_eq (pow_succ |x| p).symm⟩

/-- **Unconditional sign-consistency and moment bridge**: every signed measure `ws` arising as a
weak limit under `HasSignedWeightLimit` satisfies `IsSignedWeightLimitMeasure ws`. -/
theorem HasSignedWeightLimit.isSignedWeightLimitMeasure
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {m : ℕ → ℕ}
    {ξ : ∀ n, Fin (m n) → Ω n → ℝ} {ξ₀ : ∀ n, Ω n → ℝ} {ws : SignedMeasure ℝ}
    (h : HasSignedWeightLimit P m ξ ξ₀ ws) :
    IsSignedWeightLimitMeasure ws := by
  obtain ⟨_, _, hLp4, hw, M, hmom⟩ := (hasSignedWeightLimit_def P m ξ ξ₀ ws).mp h
  let r (n : ℕ) : ℝ := (m n : ℝ) / (n + 1 : ℝ)
  have hr (n : ℕ) : 0 ≤ r n := by positivity
  have hLp2 (n : ℕ) : MemLp (ξ₀ n) 2 (P n) := (hLp4 n).mono_exponent (by norm_num)
  have hw_lim (φ : BoundedContinuousFunction ℝ ℝ) :
      Tendsto (fun n ↦ r n * ∫ ω, φ (ξ₀ n ω) * ξ₀ n ω ∂(P n)) atTop
        (𝓝 (SignedMeasure.realIntegral ws φ)) :=
    ((tendstoSignedMeasureWeakly_def _ ws).mp hw φ).congr fun n ↦
      realIntegral_tiltedWeightSignedMeasure (hr n) (hLp2 n) φ
  obtain ⟨S, hS, _, _, hP_S, hM_Sc⟩ := ws.toJordanDecomposition.exists_compl_positive_negative
  let μP := ws.toJordanDecomposition.posPart
  let μN := ws.toJordanDecomposition.negPart
  have hN_Ioi : μN (Ioi 0) = 0 := by
    refine measure_open_eq_zero_of_sign hS isOpen_Ioi hP_S hM_Sc fun φ hφ_off hφ_Icc ↦ ?_
    have hnn : 0 ≤ SignedMeasure.realIntegral ws φ :=
      ge_of_tendsto (hw_lim φ) (Eventually.of_forall fun n ↦ mul_nonneg (hr n) <|
        integral_nonneg fun ω ↦ by
          change 0 ≤ φ (ξ₀ n ω) * ξ₀ n ω
          by_cases hx : ξ₀ n ω ∈ Ioi (0 : ℝ)
          · exact mul_nonneg (hφ_Icc _).1 (le_of_lt hx)
          · rw [hφ_off _ hx, zero_mul])
    rw [SignedMeasure.realIntegral_def] at hnn; linarith
  have hP_Iio : μP (Iio 0) = 0 := by
    refine measure_open_eq_zero_of_sign hS.compl isOpen_Iio hM_Sc
      (by rwa [compl_compl]) fun φ hφ_off hφ_Icc ↦ ?_
    have hnp : SignedMeasure.realIntegral ws φ ≤ 0 :=
      le_of_tendsto (hw_lim φ) (Eventually.of_forall fun n ↦
        mul_nonpos_of_nonneg_of_nonpos (hr n) <| integral_nonpos fun ω ↦ by
          change φ (ξ₀ n ω) * ξ₀ n ω ≤ 0
          by_cases hx : ξ₀ n ω ∈ Iio (0 : ℝ)
          · exact mul_nonpos_of_nonneg_of_nonpos (hφ_Icc _).1 (le_of_lt hx)
          · rw [hφ_off _ hx, zero_mul])
    rw [SignedMeasure.realIntegral_def] at hnp; linarith
  rw [isSignedWeightLimitMeasure_iff]
  refine ⟨fun E hE hsub ↦ ?_, fun E hE hsub ↦ ?_, fun p hp ↦ ?_⟩
  · rw [ws.apply_eq_posPart_real_sub_negPart_real hE, measureReal_def (μ := μN),
      measure_mono_null hsub hN_Ioi, ENNReal.toReal_zero, sub_zero]
    exact measureReal_nonneg
  · rw [ws.apply_eq_posPart_real_sub_negPart_real hE, measureReal_def (μ := μP),
      measure_mono_null hsub hP_Iio, ENNReal.toReal_zero, zero_sub]
    exact neg_nonpos.mpr measureReal_nonneg
  · have hp_cases : p = 1 ∨ p = 2 ∨ p = 3 := by simpa using hp
    have hp1 : 1 ≤ p := by rcases hp_cases with rfl | rfl | rfl <;> norm_num
    have hp_le4 : ((p + 1 : ℕ) : ℝ≥0∞) ≤ 4 := by
      rcases hp_cases with rfl | rfl | rfl <;> norm_num
    have hae_P : ∀ᵐ x ∂μP, 0 ≤ x := by
      rw [ae_iff, show {x : ℝ | ¬ 0 ≤ x} = Iio 0 by ext x; simp]; exact hP_Iio
    have hae_N : ∀ᵐ x ∂μN, x ≤ 0 := by
      rw [ae_iff, show {x : ℝ | ¬ x ≤ 0} = Ioi 0 by ext x; simp]; exact hN_Ioi
    have hint_K_var (K : ℕ) : Integrable (fun x : ℝ ↦ (min (K : ℝ) |x|) ^ p) (μP + μN) :=
      Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable ((K : ℝ) ^ p)
        (ae_of_all _ fun x ↦ by
          have hnn : 0 ≤ min (K : ℝ) |x| := le_min (Nat.cast_nonneg K) (abs_nonneg x)
          rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hnn p)]
          exact pow_le_pow_left₀ hnn (min_le_left _ _) p)
    have hK_le (K : ℕ) : ∫ x, (min (K : ℝ) |x|) ^ p ∂ws.totalVariation ≤ max M 0 := by
      have hlim_le : SignedMeasure.realIntegral ws (oddClampPowBCF K hp1) ≤ M := by
        refine le_of_tendsto (hw_lim (oddClampPowBCF K hp1)) (Eventually.of_forall fun n ↦ ?_)
        have hint_pow : Integrable (fun ω ↦ |ξ₀ n ω| ^ (p + 1)) (P n) := by
          simpa [Real.norm_eq_abs] using
            ((hLp4 n).mono_exponent hp_le4).integrable_norm_pow (Nat.succ_ne_zero p)
        have hint_lhs : Integrable (fun ω ↦ oddClampPowBCF K hp1 (ξ₀ n ω) * ξ₀ n ω) (P n) :=
          hint_pow.mono'
            (((oddClampPowBCF K hp1).continuous.mul continuous_id).measurable.comp_aemeasurable
              (hLp4 n).aemeasurable).aestronglyMeasurable
            (ae_of_all _ fun ω ↦ by
              have hb := (oddClampPowBCF_props (K := K) hp1 (ξ₀ n ω)).1
              rw [Real.norm_eq_abs, abs_of_nonneg hb.1]; exact hb.2)
        exact (mul_le_mul_of_nonneg_left (integral_mono hint_lhs hint_pow fun ω ↦
          (oddClampPowBCF_props (K := K) hp1 (ξ₀ n ω)).1.2) (hr n)).trans (hmom n p hp)
      have hIP : ∫ x, oddClampPowBCF K hp1 x ∂μP = ∫ x, (min (K : ℝ) |x|) ^ p ∂μP :=
        integral_congr_ae <| hae_P.mono fun x hx ↦ (oddClampPowBCF_props (K := K) hp1 x).2.1 hx
      have hIN : ∫ x, oddClampPowBCF K hp1 x ∂μN = -∫ x, (min (K : ℝ) |x|) ^ p ∂μN := by
        rw [← integral_neg]; exact integral_congr_ae <| hae_N.mono fun x hx ↦
          (oddClampPowBCF_props (K := K) hp1 x).2.2 hx
      rw [← show SignedMeasure.realIntegral ws (oddClampPowBCF K hp1) =
          ∫ x, (min (K : ℝ) |x|) ^ p ∂ws.totalVariation by
        rw [SignedMeasure.realIntegral_def, hIP, hIN, sub_neg_eq_add,
          ← integral_add_measure (hint_K_var K).left_of_add_measure
            (hint_K_var K).right_of_add_measure, ← SignedMeasure.totalVariation]]
      exact hlim_le.trans (le_max_left M 0)
    have hlint_le : ∫⁻ x, ENNReal.ofReal (|x| ^ p) ∂ws.totalVariation ≤
        ENNReal.ofReal (max M 0) := by
      have hsup_pt (x : ℝ) :
          (⨆ K : ℕ, ENNReal.ofReal ((min (K : ℝ) |x|) ^ p)) = ENNReal.ofReal (|x| ^ p) :=
        le_antisymm (iSup_le fun K ↦ ENNReal.ofReal_le_ofReal <|
          pow_le_pow_left₀ (le_min (Nat.cast_nonneg K) (abs_nonneg x)) (min_le_right _ _) p)
          (le_iSup_of_le ⌈|x|⌉₊ (by rw [min_eq_right (Nat.le_ceil |x|)]))
      simp_rw [← hsup_pt]
      rw [lintegral_iSup (fun K ↦ by fun_prop) fun K₁ K₂ hle x ↦ ENNReal.ofReal_le_ofReal <|
        pow_le_pow_left₀ (le_min (Nat.cast_nonneg K₁) (abs_nonneg x))
          (min_le_min_right |x| (Nat.cast_le.mpr hle)) p]
      refine iSup_le fun K ↦ ?_
      have hint_K : Integrable (fun x : ℝ ↦ (min (K : ℝ) |x|) ^ p) ws.totalVariation := by
        rw [SignedMeasure.totalVariation]; exact hint_K_var K
      rw [← ofReal_integral_eq_lintegral_ofReal hint_K
        (ae_of_all _ fun x ↦ pow_nonneg (le_min (Nat.cast_nonneg K) (abs_nonneg x)) p)]
      exact ENNReal.ofReal_le_ofReal (hK_le K)
    refine ⟨(by fun_prop : Continuous fun x : ℝ ↦ |x| ^ p).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    refine (lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans_lt
      (hlint_le.trans_lt ENNReal.ofReal_lt_top)
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg x) p)]

private def cutoffMulBCF (R : ℝ) (φ : BoundedContinuousFunction ℝ ℝ) :
    BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : ℝ ↦ x * max 0 (min 1 (R + 1 - |x|)) * φ x)
    (by fun_prop) ((max R 0 + 1) * ‖φ‖) fun x ↦ by
      let χ := max 0 (min 1 (R + 1 - |x|))
      have hχ0 : 0 ≤ χ := le_max_left 0 _
      have hχ1 : χ ≤ 1 := max_le zero_le_one (min_le_left 1 _)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hχ0]
      by_cases hx : |x| ≤ R + 1
      · have hx' : |x| ≤ max R 0 + 1 := by linarith [le_max_left R 0]
        exact (mul_le_mul (mul_le_mul hx' hχ1 hχ0 (by positivity))
          (φ.norm_coe_le_norm x) (abs_nonneg _) (by positivity)).trans_eq (by ring)
      · push Not at hx
        have hχ_zero : χ = 0 := max_eq_left ((min_le_right 1 _).trans (by linarith))
        rw [hχ_zero, mul_zero, zero_mul]; positivity

private lemma cutoff_tail_bounds {R : ℝ} (hR : 0 < R) (x : ℝ) :
    0 ≤ 1 - max 0 (min 1 (R + 1 - |x|)) ∧
    x ^ 2 * (1 - max 0 (min 1 (R + 1 - |x|))) ≤ |x| ^ 3 / R ∧
    |x| * (1 - max 0 (min 1 (R + 1 - |x|))) ≤ |x| ^ 2 / R := by
  have hχ0 : 0 ≤ max 0 (min 1 (R + 1 - |x|)) := le_max_left 0 _
  have hχ1 : max 0 (min 1 (R + 1 - |x|)) ≤ 1 := max_le zero_le_one (min_le_left 1 _)
  refine ⟨sub_nonneg.mpr hχ1, ?_, ?_⟩ <;> by_cases hx : |x| ≤ R
  · rw [min_eq_left (by linarith), max_eq_right zero_le_one, sub_self, mul_zero]; positivity
  · push Not at hx
    have hdiv := (sub_le_self 1 hχ0).trans ((one_le_div hR).mpr hx.le)
    exact (by rw [sq_abs] : x ^ 2 * _ = |x| ^ 2 * _).trans_le
      ((mul_le_mul_of_nonneg_left hdiv (sq_nonneg |x|)).trans_eq (by ring))
  · rw [min_eq_left (by linarith), max_eq_right zero_le_one, sub_self, mul_zero]; positivity
  · push Not at hx
    exact (mul_le_mul_of_nonneg_left ((sub_le_self 1 hχ0).trans ((one_le_div hR).mpr hx.le))
      (abs_nonneg x)).trans_eq (by ring)

private lemma ae_nonneg_posPart_and_nonpos_negPart {ws : SignedMeasure ℝ}
    (hws : IsSignedWeightLimitMeasure ws) :
    (∀ᵐ x ∂ws.toJordanDecomposition.posPart, 0 ≤ x) ∧
      (∀ᵐ x ∂ws.toJordanDecomposition.negPart, x ≤ 0) := by
  obtain ⟨S, hS, _, _, hP_S, hM_Sc⟩ := ws.toJordanDecomposition.exists_compl_positive_negative
  refine ⟨?_, ?_⟩
  · rw [ae_iff, show {x : ℝ | ¬ 0 ≤ x} = Iio 0 by ext x; simp]
    have hnp := (isSignedWeightLimitMeasure_iff.mp hws).2.1 (Sᶜ ∩ Iio 0)
      (hS.compl.inter measurableSet_Iio) inter_subset_right
    rw [ws.apply_eq_posPart_real_sub_negPart_real (hS.compl.inter measurableSet_Iio),
      measureReal_def (μ := ws.toJordanDecomposition.negPart),
      measure_mono_null inter_subset_left hM_Sc, ENNReal.toReal_zero, sub_zero] at hnp
    have hP_Sc := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
      (le_antisymm hnp measureReal_nonneg)
    rw [← inter_union_compl (Iio 0) S, inter_comm (Iio 0) S, inter_comm (Iio 0) Sᶜ]
    exact measure_union_null (measure_mono_null inter_subset_left hP_S) hP_Sc
  · rw [ae_iff, show {x : ℝ | ¬ x ≤ 0} = Ioi 0 by ext x; simp]
    have hnn := (isSignedWeightLimitMeasure_iff.mp hws).1 (S ∩ Ioi 0)
      (hS.inter measurableSet_Ioi) inter_subset_right
    rw [ws.apply_eq_posPart_real_sub_negPart_real (hS.inter measurableSet_Ioi),
      measureReal_def (μ := ws.toJordanDecomposition.posPart),
      measure_mono_null inter_subset_left hP_S, ENNReal.toReal_zero, zero_sub] at hnn
    have hM_S := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
      (le_antisymm (by linarith) measureReal_nonneg)
    rw [← inter_union_compl (Ioi 0) S, inter_comm (Ioi 0) S, inter_comm (Ioi 0) Sᶜ]
    exact measure_union_null hM_S (measure_mono_null inter_subset_left hM_Sc)

private lemma integrable_abs_mul_of_bdd {μ : Measure ℝ}
    (hi1 : Integrable (fun x : ℝ ↦ |x|) μ) {g : ℝ → ℝ} (hg : Continuous g) {C : ℝ}
    (hC : ∀ x, |g x| ≤ C) : Integrable (fun x : ℝ ↦ |x| * g x) μ :=
  (hi1.mul_const C).mono' (by fun_prop : Continuous _).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_abs]
      exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg x))

private lemma abs_secondMoment_cutoff_errors
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {r M' R : ℝ} (hr : 0 ≤ r) (hR : 0 < R) {ξ₀ : Ω → ℝ} (hLp4 : MemLp ξ₀ 4 P)
    (hm2 : r * ∫ ω, |ξ₀ ω| ^ 3 ∂P ≤ M') {ws : SignedMeasure ℝ}
    (hi1 : Integrable (fun x : ℝ ↦ |x|) ws.totalVariation)
    (hi2 : Integrable (fun x : ℝ ↦ |x| ^ 2) ws.totalVariation)
    (φ : BoundedContinuousFunction ℝ ℝ) :
    let χ : ℝ → ℝ := fun x ↦ max 0 (min 1 (R + 1 - |x|))
    |r * ∫ ω, ξ₀ ω ^ 2 * φ (ξ₀ ω) ∂P - r * ∫ ω, ξ₀ ω ^ 2 * χ (ξ₀ ω) * φ (ξ₀ ω) ∂P| ≤
      ‖φ‖ * M' / R ∧
    |∫ x, |x| * χ x * φ x ∂ws.totalVariation - ∫ x, |x| * φ x ∂ws.totalVariation| ≤
      ‖φ‖ * (∫ x, |x| ^ 2 ∂ws.totalVariation) / R := by
  intro χ
  have hLp2 : MemLp ξ₀ 2 P := hLp4.mono_exponent (by norm_num)
  have hint_sq : Integrable (fun ω ↦ ξ₀ ω ^ 2) P :=
    (memLp_two_iff_integrable_sq hLp2.aestronglyMeasurable).mp hLp2
  have hint_P {g : ℝ → ℝ} (hg : Continuous g) (hC : ∀ x, |g x| ≤ ‖φ‖) :
      Integrable (fun ω ↦ ξ₀ ω ^ 2 * g (ξ₀ ω)) P :=
    (hint_sq.mul_const ‖φ‖).mono'
      (((by fun_prop : Continuous fun x : ℝ ↦ x ^ 2 * g x).measurable.comp_aemeasurable
        hLp2.aemeasurable).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_left (hC _) (sq_nonneg _))
  have hχ_bdd (x : ℝ) : |χ x * φ x| ≤ ‖φ‖ := by
    rw [abs_mul, abs_of_nonneg (le_max_left 0 _)]
    exact (mul_le_mul (max_le zero_le_one (min_le_left 1 _)) (φ.norm_coe_le_norm x)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hint3 : Integrable (fun ω ↦ |ξ₀ ω| ^ 3) P := by
    simpa [Real.norm_eq_abs] using
      (hLp4.mono_exponent (by norm_num : (3 : ℝ≥0∞) ≤ 4)).integrable_norm_pow (by norm_num)
  refine ⟨?_, ?_⟩
  · have hint2 : Integrable (fun ω ↦ ξ₀ ω ^ 2 * χ (ξ₀ ω) * φ (ξ₀ ω)) P :=
      (hint_P (g := fun x ↦ χ x * φ x) (by fun_prop) hχ_bdd).congr
        (ae_of_all _ fun _ ↦ by ring)
    rw [← mul_sub, ← integral_sub (hint_P φ.continuous φ.norm_coe_le_norm) hint2, abs_mul,
      abs_of_nonneg hr]
    have hnorm_int :
        |∫ ω, ξ₀ ω ^ 2 * φ (ξ₀ ω) - ξ₀ ω ^ 2 * χ (ξ₀ ω) * φ (ξ₀ ω) ∂P| ≤
          (‖φ‖ / R) * ∫ ω, |ξ₀ ω| ^ 3 ∂P := by
      change ‖∫ ω, ξ₀ ω ^ 2 * φ (ξ₀ ω) - ξ₀ ω ^ 2 * χ (ξ₀ ω) * φ (ξ₀ ω) ∂P‖ ≤ _
      rw [← integral_const_mul]
      refine norm_integral_le_of_norm_le (hint3.const_mul (‖φ‖ / R)) (ae_of_all _ fun ω ↦ ?_)
      have htb := cutoff_tail_bounds hR (ξ₀ ω)
      rw [Real.norm_eq_abs, show ξ₀ ω ^ 2 * φ (ξ₀ ω) - ξ₀ ω ^ 2 * χ (ξ₀ ω) * φ (ξ₀ ω) =
        (ξ₀ ω ^ 2 * (1 - χ (ξ₀ ω))) * φ (ξ₀ ω) by ring, abs_mul,
        abs_of_nonneg (mul_nonneg (sq_nonneg _) htb.1)]
      exact (mul_le_mul htb.2.1 (φ.norm_coe_le_norm _) (abs_nonneg _) (by positivity)).trans_eq
        (by ring)
    calc
      r * |∫ ω, ξ₀ ω ^ 2 * φ (ξ₀ ω) - ξ₀ ω ^ 2 * χ (ξ₀ ω) * φ (ξ₀ ω) ∂P|
          ≤ r * ((‖φ‖ / R) * ∫ ω, |ξ₀ ω| ^ 3 ∂P) := mul_le_mul_of_nonneg_left hnorm_int hr
      _ = (‖φ‖ / R) * (r * ∫ ω, |ξ₀ ω| ^ 3 ∂P) := by ring
      _ ≤ (‖φ‖ / R) * M' := mul_le_mul_of_nonneg_left hm2 (by positivity)
      _ = ‖φ‖ * M' / R := by ring
  · have hL1 : Integrable (fun x : ℝ ↦ |x| * χ x * φ x) ws.totalVariation :=
      (integrable_abs_mul_of_bdd (g := fun x ↦ χ x * φ x) hi1 (by fun_prop) hχ_bdd).congr
        (ae_of_all _ fun _ ↦ by ring)
    rw [← integral_sub hL1 (integrable_abs_mul_of_bdd hi1 φ.continuous φ.norm_coe_le_norm)]
    change ‖∫ x, |x| * χ x * φ x - |x| * φ x ∂ws.totalVariation‖ ≤ _
    rw [show ‖φ‖ * (∫ x, |x| ^ 2 ∂ws.totalVariation) / R =
      (‖φ‖ / R) * ∫ x, |x| ^ 2 ∂ws.totalVariation by ring, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hi2.const_mul (‖φ‖ / R)) (ae_of_all _ fun x ↦ ?_)
    have htb := cutoff_tail_bounds hR x
    rw [Real.norm_eq_abs, show |x| * χ x * φ x - |x| * φ x = -((|x| * (1 - χ x)) * φ x) by ring,
      abs_neg, abs_mul, abs_of_nonneg (mul_nonneg (abs_nonneg x) htb.1)]
    exact (mul_le_mul htb.2.2 (φ.norm_coe_le_norm x) (abs_nonneg _) (by positivity)).trans_eq
      (by ring)

/-- **Unconditional signed-weight to second-moment upgrade**: every ensemble satisfying
`HasSignedWeightLimit P m ξ ξ₀ ws` unconditionally satisfies
`HasSecondMomentWeightLimit P m ξ ξ₀ (ws Set.univ) (ws.totalVariation.withDensity (|·|))`. -/
theorem HasSignedWeightLimit.toHasSecondMomentWeightLimit
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {m : ℕ → ℕ}
    {ξ : ∀ n, Fin (m n) → Ω n → ℝ} {ξ₀ : ∀ n, Ω n → ℝ} {ws : SignedMeasure ℝ}
    (h : HasSignedWeightLimit P m ξ ξ₀ ws) :
    HasSecondMomentWeightLimit P m ξ ξ₀ (ws Set.univ)
      (ws.totalVariation.withDensity (fun x ↦ ENNReal.ofReal |x|)) := by
  have hws := h.isSignedWeightLimitMeasure
  have hi1 : Integrable (fun x : ℝ ↦ |x|) ws.totalVariation := by
    simpa using (isSignedWeightLimitMeasure_iff.mp hws).2.2 1 (by simp)
  have hi2 : Integrable (fun x : ℝ ↦ |x| ^ 2) ws.totalVariation :=
    (isSignedWeightLimitMeasure_iff.mp hws).2.2 2 (by simp)
  have hfin : ∫⁻ x, ENNReal.ofReal |x| ∂ws.totalVariation ≠ ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi1 (ae_of_all _ fun _ ↦ abs_nonneg _)]
    exact ENNReal.ofReal_ne_top
  refine h.hasSecondMomentWeightLimit hfin fun φ ↦ ?_
  obtain ⟨_, _, hLp4, hw, M, hmom⟩ := (hasSignedWeightLimit_def P m ξ ξ₀ ws).mp h
  obtain ⟨hae_P, hae_N⟩ := ae_nonneg_posPart_and_nonpos_negPart hws
  let r (n : ℕ) : ℝ := (m n : ℝ) / (n + 1 : ℝ)
  have hr (n : ℕ) : 0 ≤ r n := by positivity
  have hLp2 (n : ℕ) : MemLp (ξ₀ n) 2 (P n) := (hLp4 n).mono_exponent (by norm_num)
  have hν_eq (n : ℕ) : ∫ x, φ x ∂tiltedSecondMomentMeasure (r n) (P n) (ξ₀ n) =
      r n * ∫ ω, ξ₀ n ω ^ 2 * φ (ξ₀ n ω) ∂(P n) := by
    rw [tiltedSecondMomentMeasure_def,
      integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have h1 : ∫ x, (ENNReal.ofReal (r n * x ^ 2)).toReal • φ x ∂((P n).map (ξ₀ n)) =
        ∫ x, r n * (x ^ 2 * φ x) ∂((P n).map (ξ₀ n)) :=
      integral_congr_ae <| ae_of_all _ fun x ↦ by
        dsimp only
        rw [ENNReal.toReal_ofReal (mul_nonneg (hr n) (sq_nonneg x)), smul_eq_mul, mul_assoc]
    rw [h1, integral_const_mul, integral_map (hLp2 n).aemeasurable (by fun_prop)]
  have hμ_eq : ∫ x, φ x ∂ws.totalVariation.withDensity (fun x ↦ ENNReal.ofReal |x|) =
      ∫ x, |x| * φ x ∂ws.totalVariation := by
    rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae <| ae_of_all _ fun x ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal (abs_nonneg x), smul_eq_mul]
  let M' : ℝ := max M 0
  let C₂ : ℝ := ∫ x, |x| ^ 2 ∂ws.totalVariation
  have hC₂_nn : 0 ≤ C₂ := integral_nonneg fun _ ↦ sq_nonneg _
  rw [Metric.tendsto_atTop]; intro ε hε
  let K_num : ℝ := ‖φ‖ * M' + ‖φ‖ * C₂ + 1
  have hK_pos : 0 < K_num := by positivity
  let R : ℝ := max 1 (3 * K_num / ε)
  have hR_pos : 0 < R := zero_lt_one.trans_le (le_max_left 1 _)
  have hR_small : K_num / R ≤ ε / 3 := by
    rw [div_le_iff₀ hR_pos]
    have hm := mul_le_mul_of_nonneg_left (le_max_right 1 (3 * K_num / ε))
      (by positivity : 0 ≤ ε / 3)
    have hsimp : ε / 3 * (3 * K_num / ε) = K_num := by field_simp [hε.ne']
    linarith
  let χ : ℝ → ℝ := fun x ↦ max 0 (min 1 (R + 1 - |x|))
  have hint_cut_tot : Integrable (fun x : ℝ ↦ |x| * χ x * φ x)
      (ws.toJordanDecomposition.posPart + ws.toJordanDecomposition.negPart) := by
    rw [← SignedMeasure.totalVariation]
    exact (integrable_abs_mul_of_bdd (g := fun x ↦ χ x * φ x) hi1 (by fun_prop) fun x ↦ by
      rw [abs_mul, abs_of_nonneg (le_max_left 0 _)]
      exact (mul_le_mul (max_le zero_le_one (min_le_left 1 _)) (φ.norm_coe_le_norm x)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _)).congr (ae_of_all _ fun _ ↦ by ring)
  have hcut_tend : Tendsto (fun n ↦ r n * ∫ ω, ξ₀ n ω ^ 2 * χ (ξ₀ n ω) * φ (ξ₀ n ω) ∂(P n)) atTop
      (𝓝 (∫ x, |x| * χ x * φ x ∂ws.totalVariation)) := by
    have hw_cut := (tendstoSignedMeasureWeakly_def _ ws).mp hw (cutoffMulBCF R φ)
    have hIP : ∫ x, cutoffMulBCF R φ x ∂ws.toJordanDecomposition.posPart =
        ∫ x, |x| * χ x * φ x ∂ws.toJordanDecomposition.posPart :=
      integral_congr_ae <| hae_P.mono fun x hx ↦ by
        dsimp only [cutoffMulBCF, BoundedContinuousFunction.coe_ofNormedAddCommGroup, χ]
        rw [abs_of_nonneg hx]
    have hIN : ∫ x, cutoffMulBCF R φ x ∂ws.toJordanDecomposition.negPart =
        -∫ x, |x| * χ x * φ x ∂ws.toJordanDecomposition.negPart := by
      rw [← integral_neg]; exact integral_congr_ae <| hae_N.mono fun x hx ↦ by
        dsimp only [cutoffMulBCF, BoundedContinuousFunction.coe_ofNormedAddCommGroup, χ]
        rw [abs_of_nonpos hx]; ring
    rw [show SignedMeasure.realIntegral ws (cutoffMulBCF R φ) =
        ∫ x, |x| * χ x * φ x ∂ws.totalVariation by
      rw [SignedMeasure.realIntegral_def, hIP, hIN, sub_neg_eq_add,
        ← integral_add_measure hint_cut_tot.left_of_add_measure hint_cut_tot.right_of_add_measure,
        ← SignedMeasure.totalVariation]] at hw_cut
    refine hw_cut.congr fun n ↦ ?_
    rw [realIntegral_tiltedWeightSignedMeasure (hr n) (hLp2 n)]
    congr 1; exact integral_congr_ae <| ae_of_all _ fun _ ↦ by
      dsimp only [cutoffMulBCF, BoundedContinuousFunction.coe_ofNormedAddCommGroup, χ]; ring
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hcut_tend) (ε / 3) (by linarith)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hmid := hN n hn
  rw [Real.dist_eq] at hmid ⊢
  rw [hν_eq n, hμ_eq]
  obtain ⟨htail_n, htail_lim⟩ := abs_secondMoment_cutoff_errors (hr n) hR_pos (hLp4 n)
    ((hmom n 2 (by simp)).trans (le_max_left M 0)) hi1 hi2 φ
  have hsum_tails : ‖φ‖ * M' / R + ‖φ‖ * C₂ / R < ε / 3 := by
    have hlt_num : ‖φ‖ * M' + ‖φ‖ * C₂ < K_num := by dsimp only [K_num]; linarith
    have hdiv_lt : (‖φ‖ * M' + ‖φ‖ * C₂) / R < K_num / R := div_lt_div_of_pos_right hlt_num hR_pos
    linarith [show ‖φ‖ * M' / R + ‖φ‖ * C₂ / R = (‖φ‖ * M' + ‖φ‖ * C₂) / R by ring]
  set A_n := r n * ∫ ω, ξ₀ n ω ^ 2 * φ (ξ₀ n ω) ∂(P n)
  set B_n := r n * ∫ ω, ξ₀ n ω ^ 2 * χ (ξ₀ n ω) * φ (ξ₀ n ω) ∂(P n)
  set B_lim := ∫ x, |x| * χ x * φ x ∂ws.totalVariation
  set A_lim := ∫ x, |x| * φ x ∂ws.totalVariation
  have htri1 := abs_sub_le A_n B_n A_lim
  have htri2 := abs_sub_le B_n B_lim A_lim
  linarith

end SignedWeightBridge


end Papers.arxiv_2103_03204
