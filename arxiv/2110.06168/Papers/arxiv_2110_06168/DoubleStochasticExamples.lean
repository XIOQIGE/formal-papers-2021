module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Karanasos, A. Paraskevopoulos,
   T. Magdalinos, and A. Canepa, "A unified theory for ARMA models with varying coefficients:
   One solution fits all", arXiv:2110.06168 (v1), https://arxiv.org/abs/2110.06168. Original
   paper copyright (c) 2021 M. Karanasos, A. Paraskevopoulos, T. Magdalinos, and A. Canepa,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md. -/

public import Papers.arxiv_2110_06168.DoubleStochasticMoments

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# DS-AR($1$) Example, Literal-Formula Counterexamples, and Joint Non-Vacuity Witness

Constructs a stationary, causally feedback-coupled double stochastic AR(1) model ($\beta_1 = 1/64$,
$\phi_0 = 1$) on `(Bool × ℤ) → Bool` under `Measure.infinitePi`, proving:
1. `prop_dsar_variance_literal_v1_counterexample`: refutes the literal v1 Proposition 9 variance
   formula (which omits pairwise Green-function covariances when $\phi_0 \ne 0$).
2. `prop_dsar_cond_variance_literal_v1_counterexample`: refutes the literal v1 Proposition 10
   conditional variance formula (which omits cross-covariances between $\xi(t, r)$ and
   $\xi^{(m)}(t, s) y_{s+1-m}$ when $\phi_0 \ne 0$).
3. `dsar_joint_nonvacuity_witness`: jointly witnesses `SolvesDSARCoeffs`, `theorem_dsar_wold_repr`,
   `theorem_dsar_stationary_wold`, `prop_dsar_unconditional_moments`, `prop_dsar_cond_pred_obs`,
   and `tendsto_dsar_opt_pred_and_cond_mse_atBot` (including $L^1$ conditional variance random
   variable convergence via Kolmogorov 0-1 remote-past triviality) on the same genuinely
   autocorrelated DS-AR(1) process `dsarExPhi` ($\beta_1 = 1/64 \ne 0$).
-/

public section

namespace Papers.arxiv_2110_06168

open MeasureTheory Filter ProbabilityTheory
open scoped BigOperators Topology ProbabilityTheory ENNReal InnerProductSpace

/-! ### 1. Base Product Probability Space and Causal DS-AR(1) Machinery -/

section BaseSpace

private lemma coeFn_finset_sum_Lp_ex {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (s : Finset ι) (f : ι → Lp ℝ 2 μ) :
    ((∑ i ∈ s, f i : Lp ℝ 2 μ) : Ω → ℝ) =ᵐ[μ] fun ω ↦ ∑ i ∈ s, (f i : Ω → ℝ) ω := by
  classical
  induction s using Finset.induction with
  | empty => filter_upwards [Lp.coeFn_zero ℝ 2 μ] with ω hω; simpa using hω
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with ω h1 h2
    rw [h1, Pi.add_apply, h2, Finset.sum_insert ha]

private lemma toLpOrZero_sub_ex {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    toLpOrZero μ (fun ω ↦ f ω - g ω) = toLpOrZero μ f - toLpOrZero μ g := by
  have hfg : MemLp (fun ω ↦ f ω - g ω) 2 μ := hf.sub hg
  refine Lp.ext ?_
  filter_upwards [coeFn_toLpOrZero_of_memLp hfg,
    Lp.coeFn_sub (toLpOrZero μ f) (toLpOrZero μ g), coeFn_toLpOrZero_of_memLp hf,
    coeFn_toLpOrZero_of_memLp hg] with _ h1 hs hf' hg'
  rw [h1, hs, Pi.sub_apply, hf', hg']

private lemma memLp_fun_finsetSum_ex {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 μ := by
  convert memLp_finsetSum' s hf using 1; ext ω; simp only [Finset.sum_apply]

private lemma measurable_principalDet_of_mem_ex {α : Type*} {mα : MeasurableSpace α} {p : ℕ}
    {φ : ℕ → ℤ → α → ℝ} {t s : ℤ}
    (hφ : ∀ m ∈ Finset.Icc 1 p, ∀ r ∈ Finset.Icc (s + 1) t, Measurable[mα] (φ m r)) :
    Measurable[mα] (fun a ↦ principalDet p (fun m r ↦ φ m r a) t s) := by
  simp_rw [principalDet_def]; by_cases hlt : t < s
  · simp [hlt]
  · simp only [hlt, ↓reduceIte]; simp_rw [Matrix.det_apply]
    refine Finset.measurable_sum Finset.univ fun σ _ ↦
      (Finset.measurable_prod Finset.univ fun i _ ↦ ?_).const_smul _
    simp_rw [principalMatrix_apply]; split_ifs with h1 h2
    · exact measurable_const
    · exact hφ _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) _
        (Finset.mem_Icc.mpr ⟨by omega, by have := (σ i).isLt; omega⟩)
    · exact measurable_const

private lemma measurable_fundamentalSol_of_mem_ex {α : Type*} {mα : MeasurableSpace α} {p m : ℕ}
    {φ : ℕ → ℤ → α → ℝ} (hm : m ∈ Finset.Icc 1 p) {t s : ℤ}
    (hφ : ∀ j ∈ Finset.Icc 1 p, ∀ r ∈ Finset.Icc (s + 1) t, Measurable[mα] (φ j r)) :
    Measurable[mα] (fun a ↦ fundamentalSol p (fun j r ↦ φ j r a) m t s) := by
  simp_rw [fundamentalSol_def]; by_cases hle : t ≤ s
  · simp [hle]
  · simp only [hle, ↓reduceIte]; obtain ⟨hm1, hmp⟩ := Finset.mem_Icc.mp hm
    refine Finset.measurable_sum _ fun r hr ↦ ?_; obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.mp hr
    by_cases hst : s + (r : ℤ) ≤ t
    · exact (hφ _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) _
          (Finset.mem_Icc.mpr ⟨by omega, hst⟩)).mul
        (measurable_principalDet_of_mem_ex fun j hj u hu ↦ hφ j hj u
          (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hu).1; omega,
            (Finset.mem_Icc.mp hu).2⟩))
    · simp only [principalDet_of_lt _ _ (not_le.mp hst), mul_zero]; exact measurable_const

private abbrev dsarSampleSpace : Type := (Bool × ℤ) → Bool

private noncomputable def fairCoinMeasure : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)

private instance instIsProbabilityMeasureFairCoinMeasure :
    IsProbabilityMeasure fairCoinMeasure := by
  refine ⟨?_⟩
  simp only [fairCoinMeasure, smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma integral_fairCoinMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂fairCoinMeasure = (f true + f false) / 2 := by
  rw [fairCoinMeasure, integral_smul_measure,
    integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_dirac, integral_dirac, ENNReal.toReal_inv]
  simp only [ENNReal.toReal_ofNat, smul_eq_mul]; ring

private noncomputable abbrev dsarProbMeasure : Measure dsarSampleSpace :=
  Measure.infinitePi (fun _ : Bool × ℤ ↦ fairCoinMeasure)

private abbrev dsarCoordSigma (i : Bool × ℤ) : MeasurableSpace dsarSampleSpace :=
  MeasurableSpace.comap (fun ω ↦ ω i) inferInstance

private lemma dsarCoordSigma_le (i : Bool × ℤ) :
    dsarCoordSigma i ≤ (inferInstance : MeasurableSpace dsarSampleSpace) :=
  (measurable_pi_apply i).comap_le

private lemma iIndep_dsarCoordSigma : iIndep dsarCoordSigma dsarProbMeasure :=
  iIndepFun_infinitePi (P := fun _ : Bool × ℤ ↦ fairCoinMeasure) (fun _ ↦ measurable_id)

private lemma indep_biSup_dsarCoordSigma {S T : Set (Bool × ℤ)} (hST : Disjoint S T) :
    Indep (⨆ i ∈ S, dsarCoordSigma i) (⨆ i ∈ T, dsarCoordSigma i) dsarProbMeasure :=
  indep_iSup_of_disjoint dsarCoordSigma_le iIndep_dsarCoordSigma hST

private lemma biSup_dsarCoordSigma_le (S : Set (Bool × ℤ)) :
    (⨆ i ∈ S, dsarCoordSigma i) ≤ (inferInstance : MeasurableSpace dsarSampleSpace) :=
  iSup₂_le fun i _ ↦ dsarCoordSigma_le i

private lemma measurable_eval_pi {α δ : Type*} {X : δ → Type*} {mα : MeasurableSpace α}
    [∀ a, MeasurableSpace (X a)] {f : α → ∀ a, X a}
    (hf : ∀ a, Measurable[mα] (fun ω ↦ f ω a)) : Measurable[mα] f :=
  @Measurable.of_eval α δ X mα _ f hf

private lemma measurable_coord_of_mem {S : Set (Bool × ℤ)} {i : Bool × ℤ} (hi : i ∈ S) :
    Measurable[⨆ j ∈ S, dsarCoordSigma j] (fun ω : dsarSampleSpace ↦ ω i) :=
  (comap_measurable (fun ω : dsarSampleSpace ↦ ω i)).mono (le_biSup dsarCoordSigma hi) le_rfl

private lemma integral_eval_dsarProbMeasure (i : Bool × ℤ) (f : Bool → ℝ) :
    ∫ ω, f (ω i) ∂dsarProbMeasure = (f true + f false) / 2 := by
  have hmap := Measure.infinitePi_map_eval (fun _ : Bool × ℤ ↦ fairCoinMeasure) i
  rw [← integral_fairCoinMeasure f, ← hmap, integral_map (measurable_pi_apply i).aemeasurable
    (Measurable.of_discrete.stronglyMeasurable.aestronglyMeasurable)]

private def dsarShift (d : ℤ) (ω : dsarSampleSpace) (i : Bool × ℤ) : Bool := ω (i.1, i.2 + d)

private lemma measurable_dsarShift (d : ℤ) : Measurable (dsarShift d) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply (i.1, i.2 + d)

private lemma map_dsarShift (d : ℤ) :
    Measure.map (dsarShift d) dsarProbMeasure = dsarProbMeasure :=
  Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Bool × ℤ ↦ fairCoinMeasure)
    (f := fun i : Bool × ℤ ↦ (i.1, i.2 + d)) fun ⟨b₁, r₁⟩ ⟨b₂, r₂⟩ h ↦ by
      simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (by omega)

private noncomputable def dsarScaledRademacher (c : ℝ) (b : Bool) (r : ℤ)
    (ω : dsarSampleSpace) : ℝ :=
  if ω (b, r) then c else -c

private lemma measurable_dsarScaledRademacher_of_mem {S : Set (Bool × ℤ)} (c : ℝ) {b : Bool}
    {r : ℤ} (hr : (b, r) ∈ S) :
    Measurable[⨆ i ∈ S, dsarCoordSigma i] (dsarScaledRademacher c b r) :=
  (Measurable.of_discrete (f := fun x : Bool ↦ if x then c else -c)).comp
    (measurable_coord_of_mem hr)

private lemma measurable_dsarScaledRademacher (c : ℝ) (b : Bool) (r : ℤ) :
    Measurable (dsarScaledRademacher c b r) :=
  (Measurable.of_discrete (f := fun x : Bool ↦ if x then c else -c)).comp
    (measurable_pi_apply (b, r))

private lemma abs_dsarScaledRademacher {c : ℝ} (hc : 0 ≤ c) (b : Bool) (r : ℤ)
    (ω : dsarSampleSpace) : |dsarScaledRademacher c b r ω| = c := by
  simp only [dsarScaledRademacher]; split_ifs <;> simp [abs_of_nonneg hc]

private lemma isInnovationProcess_dsarScaledRademacher {c : ℝ} (hc : 0 < c) (b : Bool) :
    IsInnovationProcess (dsarScaledRademacher c b) (fun _ ↦ c ^ 2) dsarProbMeasure := by
  have hmem : ∀ t : ℤ, MemLp (dsarScaledRademacher c b t) 2 dsarProbMeasure := fun t ↦
    MemLp.of_bound (measurable_dsarScaledRademacher c b t).stronglyMeasurable.aestronglyMeasurable
      c (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs, abs_dsarScaledRademacher hc.le])
  have hmean : ∀ t : ℤ, ∫ ω, dsarScaledRademacher c b t ω ∂dsarProbMeasure = 0 := fun t ↦ by
    simpa only [dsarScaledRademacher] using
      (integral_eval_dsarProbMeasure (b, t) (fun x : Bool ↦ if x then c else -c)).trans
        (by simp)
  have hsq : ∀ t : ℤ, ∫ ω, (dsarScaledRademacher c b t ω) ^ 2 ∂dsarProbMeasure = c ^ 2 := fun t ↦ by
    simpa only [dsarScaledRademacher] using
      (integral_eval_dsarProbMeasure (b, t) (fun x : Bool ↦ (if x then c else -c) ^ 2)).trans
        (by simp)
  refine ⟨hmem, hmean, fun t ↦ ?_, fun t s hts ↦ ?_, c ^ 2, sq_pos_of_pos hc,
    fun _ ↦ ⟨sq_pos_of_pos hc, le_rfl⟩⟩
  · rw [variance_eq_sub (hmem t), hmean t]
    simp only [Pi.pow_apply]; rw [hsq t]; ring
  · have hind : IndepFun (dsarScaledRademacher c b t) (dsarScaledRademacher c b s)
        dsarProbMeasure := by
      rw [IndepFun_iff_Indep]
      have hij : (b, t) ≠ (b, s) := fun h ↦ hts (Prod.mk.inj h).2
      exact indep_of_indep_of_le (iIndep_dsarCoordSigma.indep hij)
        ((Measurable.of_discrete (f := fun x : Bool ↦ if x then c else -c)).comp
          (comap_measurable (fun ω : dsarSampleSpace ↦ ω (b, t)))).comap_le
        ((Measurable.of_discrete (f := fun x : Bool ↦ if x then c else -c)).comp
          (comap_measurable (fun ω : dsarSampleSpace ↦ ω (b, s)))).comap_le
    exact hind.covariance_eq_zero (hmem t) (hmem s)

private noncomputable def dsarEps : ℤ → dsarSampleSpace → ℝ := dsarScaledRademacher 1 true

private lemma dsarEps_props :
    IsInnovationProcess dsarEps (fun _ ↦ 1) dsarProbMeasure ∧ ∀ r : ℤ, Measurable (dsarEps r) :=
  ⟨by simpa [dsarEps] using isInnovationProcess_dsarScaledRademacher zero_lt_one true,
    fun r ↦ measurable_dsarScaledRademacher 1 true r⟩

private lemma norm_toLpOrZero_le_of_bound {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ ω, |f ω| ≤ B) : MemLp f 2 μ ∧ ‖toLpOrZero μ f‖ ≤ B := by
  have hm : MemLp f 2 μ := MemLp.of_bound hf B
    (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using hb ω)
  have hsq : ∫ ω, (f ω) ^ 2 ∂μ ≤ B ^ 2 := (integral_mono_ae hm.integrable_sq
    (integrable_const (B ^ 2)) (ae_of_all _ fun ω ↦ by
      dsimp only; rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hb ω) 2)).trans_eq (by simp)
  have hrt := Real.sqrt_le_sqrt hsq
  rw [← norm_sq_toLpOrZero_eq_integral_sq hm, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hB] at hrt
  exact ⟨hm, hrt⟩

private lemma geom_bounded_series_props {Ω : Type*} {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : ℕ → Ω → ℝ} {C ρ : ℝ}
    (hC : 0 ≤ C) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hf_meas : ∀ n : ℕ, Measurable[m] (f n)) (hf_bound : ∀ n : ℕ, ∀ ω : Ω, |f n ω| ≤ C * ρ ^ n) :
    (∀ ω : Ω, Summable (fun n : ℕ ↦ f n ω)) ∧ Measurable[m] (fun ω ↦ ∑' n : ℕ, f n ω) ∧
    (∀ ω : Ω, |∑' n : ℕ, f n ω| ≤ C / (1 - ρ)) ∧ MemLp (fun ω ↦ ∑' n : ℕ, f n ω) 2 μ ∧
    HasSum (fun n : ℕ ↦ toLpOrZero μ (f n)) (toLpOrZero μ (fun ω ↦ ∑' n : ℕ, f n ω)) := by
  have hg : Summable (fun n : ℕ ↦ C * ρ ^ n) := (summable_geometric_of_lt_one hρ0 hρ1).mul_left C
  have hsum : ∀ ω : Ω, Summable (fun n : ℕ ↦ f n ω) := fun ω ↦
    Summable.of_norm_bounded hg fun n ↦ by simpa only [Real.norm_eq_abs] using hf_bound n ω
  have hbnd : ∀ ω : Ω, |∑' n : ℕ, f n ω| ≤ C / (1 - ρ) := fun ω ↦ by
    rw [show C / (1 - ρ) = ∑' n : ℕ, C * ρ ^ n from by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1, div_eq_mul_inv], ← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm (hsum ω).norm).trans (Summable.tsum_le_tsum
      (fun n ↦ by rw [Real.norm_eq_abs]; exact hf_bound n ω) (hsum ω).norm hg)
  have hm_sum : Measurable[m] (fun ω ↦ ∑' n : ℕ, f n ω) :=
    @measurable_of_tendsto_metrizable Ω ℝ m _ _ _ _ (fun N ω ↦ ∑ n ∈ Finset.range N, f n ω) _
      (fun N ↦ Finset.measurable_sum (Finset.range N) fun n _ ↦ hf_meas n)
      (tendsto_pi_nhds.mpr fun ω ↦ (hsum ω).hasSum.tendsto_sum_nat)
  have hm_mΩ : Measurable[mΩ] (fun ω ↦ ∑' n : ℕ, f n ω) := hm_sum.mono hm le_rfl
  have hmem : MemLp (fun ω ↦ ∑' n : ℕ, f n ω) 2 μ :=
    (norm_toLpOrZero_le_of_bound hm_mΩ.stronglyMeasurable.aestronglyMeasurable
      (div_nonneg hC (sub_nonneg.mpr hρ1.le)) hbnd).1
  have hfn_mem : ∀ n : ℕ, MemLp (f n) 2 μ := fun n ↦
    (norm_toLpOrZero_le_of_bound
      ((hf_meas n).mono hm le_rfl).stronglyMeasurable.aestronglyMeasurable
      (mul_nonneg hC (pow_nonneg hρ0 n)) (hf_bound n)).1
  refine ⟨hsum, hm_sum, hbnd, hmem, (hasSum_iff_tendsto_nat_of_summable_norm ?_).mpr ?_⟩
  · exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦
      (norm_toLpOrZero_le_of_bound
        ((hf_meas n).mono hm le_rfl).stronglyMeasurable.aestronglyMeasurable
        (mul_nonneg hC (pow_nonneg hρ0 n)) (hf_bound n)).2) hg
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' (Eventually.of_forall fun N ↦ ?_) (by
      simpa only [mul_zero, zero_div] using
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul C).div_const (1 - ρ))
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_sub_rev]
    have hfin_eq : (∑ n ∈ Finset.range N, toLpOrZero μ (f n)) =
        toLpOrZero μ (fun ω ↦ ∑ n ∈ Finset.range N, f n ω) := Lp.ext <| by
      filter_upwards [coeFn_finset_sum_Lp_ex (Finset.range N) (fun n ↦ toLpOrZero μ (f n)),
        coeFn_toLpOrZero_of_memLp
          (memLp_fun_finsetSum_ex (Finset.range N) f fun n _ ↦ hfn_mem n),
        (ae_ball_iff (Finset.countable_toSet (Finset.range N))).mpr fun n _ ↦
          coeFn_toLpOrZero_of_memLp (hfn_mem n)] with ω h1 h2 h3
      rw [h1, h2]; exact Finset.sum_congr rfl fun n hn ↦ h3 n hn
    rw [hfin_eq, ← toLpOrZero_sub_ex hmem
      (memLp_fun_finsetSum_ex (Finset.range N) f fun n _ ↦ hfn_mem n)]
    refine (norm_toLpOrZero_le_of_bound
      (hmem.sub (memLp_fun_finsetSum_ex (Finset.range N) f
        fun n _ ↦ hfn_mem n)).aestronglyMeasurable
      (div_nonneg (mul_nonneg hC (pow_nonneg hρ0 N)) (sub_nonneg.mpr hρ1.le)) fun ω ↦ ?_).2
    have htail : (∑' n : ℕ, f n ω) - ∑ n ∈ Finset.range N, f n ω = ∑' k : ℕ, f (k + N) ω := by
      linarith [(hsum ω).sum_add_tsum_nat_add N]
    simp only [Pi.sub_apply]
    have hshift_eq : (fun k : ℕ ↦ C * ρ ^ (k + N)) = fun k : ℕ ↦ (C * ρ ^ N) * ρ ^ k :=
      funext fun k ↦ by rw [pow_add]; ring
    rw [htail, show C * ρ ^ N / (1 - ρ) = ∑' k : ℕ, C * ρ ^ (k + N) from by
      rw [hshift_eq, tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1, div_eq_mul_inv],
      ← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm ((summable_nat_add_iff N).mpr (hsum ω)).norm).trans
      (Summable.tsum_le_tsum (fun k ↦ by rw [Real.norm_eq_abs]; exact hf_bound (k + N) ω)
        ((summable_nat_add_iff N).mpr (hsum ω)).norm ((summable_nat_add_iff N).mpr hg))

private lemma abs_fundamentalSol_arOne_le_one {φ : ℕ → ℤ → dsarSampleSpace → ℝ} {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hbnd : ∀ r : ℤ, ∀ ω, |φ 1 r ω| ≤ ρ)
    (t s : ℤ) (ω : dsarSampleSpace) :
    |fundamentalSol 1 (fun j u ↦ φ j u ω) 1 t s| ≤ 1 := by
  rw [fundamentalSol_def]; split_ifs with hle
  · simp
  · simp
  · rw [show 1 + 1 - 1 = 1 from rfl, Finset.Icc_self, Finset.sum_singleton,
      Nat.sub_self, zero_add, Nat.cast_one]
    by_cases hst1 : s + 1 ≤ t
    · rw [abs_mul, principalDet_arOne _ hst1, Finset.abs_prod]
      have hp : (∏ r ∈ Finset.Icc (s + 1 + 1) t, |φ 1 r ω|) ≤ 1 :=
        (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
          fun r _ ↦ (hbnd r ω).trans hρ1).trans_eq Finset.prod_const_one
      exact ((mul_le_mul (hbnd (s + 1) ω) hp
        (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) hρ0).trans_eq (mul_one _)).trans hρ1
    · rw [principalDet_of_lt _ _ (not_le.mp hst1), mul_zero, abs_zero]; exact zero_le_one

private noncomputable def arOnePointwiseWold (φ : ℕ → ℤ → dsarSampleSpace → ℝ) (φ₀ : ℝ)
    (t : ℤ) (ω : dsarSampleSpace) : ℝ :=
  ∑' n : ℕ, principalDet 1 (fun m r ↦ φ m r ω) t (t - (n : ℤ)) * (φ₀ + dsarEps (t - (n : ℤ)) ω)

private lemma causal_arOne_props {φ : ℕ → ℤ → dsarSampleSpace → ℝ} {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hcausal : ∀ r : ℤ,
      Measurable[⨆ i ∈ {j : Bool × ℤ | j.1 = false ∧ j.2 ≤ r}, dsarCoordSigma i] (φ 1 r))
    (hshift : ∀ d r : ℤ, ∀ ω, φ 1 (r + d) ω = φ 1 r (dsarShift d ω))
    (hbnd : ∀ r : ℤ, ∀ ω, |φ 1 r ω| ≤ ρ) :
    (∀ m ∈ Finset.Icc 1 1, ∀ r : ℤ, Measurable (φ m r)) ∧
    (∀ m ∈ Finset.Icc 1 1, ∀ r : ℤ,
      MemLp (φ m r) 2 dsarProbMeasure ∧ ‖toLpOrZero dsarProbMeasure (φ m r)‖ ≤ ρ) ∧
    (∀ u v : ℤ, MemLp (fun ω ↦ principalDet 1 (fun m r ↦ φ m r ω) u v) 2 dsarProbMeasure) ∧
    HasL2AbsSummableStochGreen 1 φ dsarProbMeasure ∧
    IndepFun (fun ω (m : Fin 1) (r : ℤ) ↦ φ ((m : ℕ) + 1) r ω)
      (fun ω (r : ℤ) ↦ dsarEps r ω) dsarProbMeasure ∧
    IsStrictlyStationaryPair 1 φ dsarEps dsarProbMeasure ∧
    (∀ (φ₀ : ℝ) (s : ℤ),
      dsArWoldProcess 1 φ φ₀ dsarEps dsarProbMeasure s =ᵐ[dsarProbMeasure]
        arOnePointwiseWold φ φ₀ s ∧
      Measurable[⨆ i ∈ {j : Bool × ℤ | j.2 ≤ s}, dsarCoordSigma i]
        (arOnePointwiseWold φ φ₀ s) ∧
      ‖dsArWoldLp 1 φ φ₀ dsarEps dsarProbMeasure s‖ ≤ (|φ₀| + 1) / (1 - ρ) ∧
      (∀ t : ℤ, ∀ m ∈ Finset.Icc 1 1, MemLp (fun ω ↦ fundamentalSol 1 (fun j u ↦ φ j u ω) m t s *
        dsArWoldProcess 1 φ φ₀ dsarEps dsarProbMeasure (s + 1 - (m : ℤ)) ω) 2 dsarProbMeasure) ∧
      Indep (futureEpsSigmaAlgebra dsarEps s)
        (dsarObsSigmaAlgebra 1 (fun _ ↦ 1) (dsArWoldProcess 1 φ φ₀ dsarEps dsarProbMeasure) φ s ⊔
          coeffSigmaAlgebra 1 φ) dsarProbMeasure) := by
  have hφ1m : ∀ r : ℤ, Measurable (φ 1 r) :=
    fun r ↦ (hcausal r).mono (biSup_dsarCoordSigma_le _) le_rfl
  have hφm : ∀ m ∈ Finset.Icc 1 1, ∀ r : ℤ, Measurable (φ m r) := fun m hm r ↦ by
    obtain rfl : m = 1 := by simp only [Finset.mem_Icc] at hm; omega
    exact hφ1m r
  have hφL2 : ∀ m ∈ Finset.Icc 1 1, ∀ r : ℤ,
      MemLp (φ m r) 2 dsarProbMeasure ∧ ‖toLpOrZero dsarProbMeasure (φ m r)‖ ≤ ρ := fun m hm r ↦ by
    obtain rfl : m = 1 := by simp only [Finset.mem_Icc] at hm; omega
    exact norm_toLpOrZero_le_of_bound (hφ1m r).stronglyMeasurable.aestronglyMeasurable hρ0 (hbnd r)
  obtain ⟨hξL2, hL2⟩ := hasL2AbsSummableStochGreen_arOne_of_ae_bound (μ := dsarProbMeasure) hρ0 hρ1
    (fun r ↦ (hφ1m r).stronglyMeasurable.aestronglyMeasurable)
    (fun r ↦ ae_of_all _ (hbnd r))
  have hφ_coeff : ∀ r : ℤ,
      Measurable[⨆ i ∈ {j : Bool × ℤ | j.1 = false}, dsarCoordSigma i] (φ 1 r) :=
    fun r ↦ (hcausal r).mono (biSup_mono fun j hj ↦ hj.1) le_rfl
  have hind : IndepFun (fun ω (m : Fin 1) (r : ℤ) ↦ φ ((m : ℕ) + 1) r ω)
      (fun ω (r : ℤ) ↦ dsarEps r ω) dsarProbMeasure := by
    rw [IndepFun_iff_Indep]
    refine indep_of_indep_of_le (indep_biSup_dsarCoordSigma (S := {j : Bool × ℤ | j.1 = false})
      (T := {j : Bool × ℤ | j.1 = true})
      (Set.disjoint_left.mpr fun j (h1 : j.1 = false) (h2 : j.1 = true) ↦ by simp [h1] at h2))
      ?_ ?_
    · have hm : Measurable[⨆ i ∈ {j : Bool × ℤ | j.1 = false}, dsarCoordSigma i]
          (fun ω (m : Fin 1) (r : ℤ) ↦ φ ((m : ℕ) + 1) r ω) :=
        measurable_eval_pi fun m ↦ measurable_eval_pi fun r ↦ by
          obtain rfl := Subsingleton.elim m 0; exact hφ_coeff r
      exact hm.comap_le
    · have hm : Measurable[⨆ i ∈ {j : Bool × ℤ | j.1 = true}, dsarCoordSigma i]
          (fun ω (r : ℤ) ↦ dsarEps r ω) :=
        measurable_eval_pi fun r ↦
          measurable_dsarScaledRademacher_of_mem 1 (Set.mem_ofPred_eq.mpr rfl)
      exact hm.comap_le
  have hstat : IsStrictlyStationaryPair 1 φ dsarEps dsarProbMeasure := fun d ↦ by
    have hm0 : Measurable (fun ω : dsarSampleSpace ↦
        (fun (m : Fin 1) (r : ℤ) ↦ φ ((m : ℕ) + 1) r ω, fun r : ℤ ↦ dsarEps r ω)) :=
      (Measurable.of_eval fun m ↦ Measurable.of_eval fun r ↦ by
        obtain rfl := Subsingleton.elim m 0; exact hφ1m r).prodMk
        (Measurable.of_eval fun r ↦ measurable_dsarScaledRademacher 1 true r)
    have hcomp : (fun ω : dsarSampleSpace ↦
        (fun (m : Fin 1) (r : ℤ) ↦ φ ((m : ℕ) + 1) (r + d) ω, fun r : ℤ ↦ dsarEps (r + d) ω)) =
        (fun ω ↦ (fun (m : Fin 1) (r : ℤ) ↦ φ ((m : ℕ) + 1) r ω,
          fun r : ℤ ↦ dsarEps r ω)) ∘ dsarShift d := by
      ext ω m r
      · obtain rfl := Subsingleton.elim m 0; exact hshift d r ω
      · rfl
    rw [hcomp, ← Measure.map_map hm0 (measurable_dsarShift d), map_dsarShift d]
  refine ⟨hφm, hφL2, hξL2, hL2, hind, hstat, fun φ₀ s ↦ ?_⟩
  have hε : IsInnovationProcess dsarEps (fun _ ↦ 1) dsarProbMeasure := dsarEps_props.1
  have hξ_bnd : ∀ (u : ℤ) (n : ℕ) (ω : dsarSampleSpace),
      |principalDet 1 (fun m r ↦ φ m r ω) u (u - (n : ℤ))| ≤ ρ ^ n := fun u n ω ↦ by
    rw [principalDet_arOne _ (by omega), Finset.abs_prod]
    exact ((Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun r _ ↦ hbnd r ω).trans_eq
      (Finset.prod_const ρ)).trans_eq (by rw [Int.card_Icc]; congr 1; omega)
  have hwold_pt : ∀ u : ℤ, dsArWoldProcess 1 φ φ₀ dsarEps dsarProbMeasure u =ᵐ[dsarProbMeasure]
      arOnePointwiseWold φ φ₀ u ∧
      Measurable[⨆ i ∈ {j : Bool × ℤ | j.2 ≤ u}, dsarCoordSigma i] (arOnePointwiseWold φ φ₀ u) ∧
      (∀ ω, |arOnePointwiseWold φ φ₀ u ω| ≤ (|φ₀| + 1) / (1 - ρ)) ∧
      dsArWoldLp 1 φ φ₀ dsarEps dsarProbMeasure u =
        toLpOrZero dsarProbMeasure (arOnePointwiseWold φ φ₀ u) := fun u ↦ by
    obtain ⟨_, hm_u, hb_u, hmem_u, hhas_u⟩ := geom_bounded_series_props
      (m := ⨆ i ∈ {j : Bool × ℤ | j.2 ≤ u}, dsarCoordSigma i) (biSup_dsarCoordSigma_le _)
      (μ := dsarProbMeasure) (C := |φ₀| + 1) (ρ := ρ) (by positivity) hρ0 hρ1
      (f := fun n ω ↦ principalDet 1 (fun m r ↦ φ m r ω) u (u - (n : ℤ)) *
        (φ₀ + dsarEps (u - (n : ℤ)) ω))
      (fun n ↦ (measurable_principalDet_of_mem_ex (p := 1) (φ := φ) (t := u) (s := u - (n : ℤ))
        fun m hm r hr ↦ by
          obtain rfl : m = 1 := by simp only [Finset.mem_Icc] at hm; omega
          exact (hcausal r).mono (biSup_mono fun j hj ↦
            hj.2.trans (Finset.mem_Icc.mp hr).2) le_rfl).mul
        (measurable_const.add (measurable_dsarScaledRademacher_of_mem 1
          (Set.mem_ofPred_eq.mpr (by omega)))))
      (fun n ω ↦ by
        rw [abs_mul, mul_comm (|φ₀| + 1)]
        exact mul_le_mul (hξ_bnd u n ω) ((abs_add_le _ _).trans
          (by rw [dsarEps, abs_dsarScaledRademacher zero_le_one]))
          (abs_nonneg _) (pow_nonneg hρ0 n))
    have hLp_eq : dsArWoldLp 1 φ φ₀ dsarEps dsarProbMeasure u =
        toLpOrZero dsarProbMeasure (arOnePointwiseWold φ φ₀ u) := by
      rw [dsArWoldLp_eq_tsum hξL2 hε hind hL2 φ₀ u]; exact hhas_u.tsum_eq
    exact ⟨by rw [dsArWoldProcess_eq, hLp_eq]; exact coeFn_toLpOrZero_of_memLp hmem_u,
      hm_u, hb_u, hLp_eq⟩
  obtain ⟨hae_s, hm_s, hb_s, hLp_s⟩ := hwold_pt s
  have hnorm_s : ‖dsArWoldLp 1 φ φ₀ dsarEps dsarProbMeasure s‖ ≤ (|φ₀| + 1) / (1 - ρ) := by
    rw [hLp_s]
    exact (norm_toLpOrZero_le_of_bound
      ((hm_s.mono (biSup_dsarCoordSigma_le _) le_rfl).stronglyMeasurable.aestronglyMeasurable)
      (div_nonneg (by positivity) (sub_nonneg.mpr hρ1.le)) hb_s).2
  have hHy_L2 : ∀ t : ℤ, ∀ m ∈ Finset.Icc 1 1, MemLp (fun ω ↦
      fundamentalSol 1 (fun j u ↦ φ j u ω) m t s *
        dsArWoldProcess 1 φ φ₀ dsarEps dsarProbMeasure (s + 1 - (m : ℤ)) ω) 2 dsarProbMeasure := by
    intro t m hm; obtain rfl : m = 1 := by simp only [Finset.mem_Icc] at hm; omega
    simp only [Nat.cast_one, add_sub_cancel_right]
    have hf_m : Measurable (fun ω ↦ fundamentalSol 1 (fun j u ↦ φ j u ω) 1 t s) :=
      measurable_fundamentalSol_of_mem_ex (φ := φ) (t := t) (s := s) (by simp)
        fun j hj u _ ↦ hφm j hj u
    exact (MemLp.of_bound (hf_m.mul (hm_s.mono (biSup_dsarCoordSigma_le _) le_rfl)
      ).stronglyMeasurable.aestronglyMeasurable ((|φ₀| + 1) / (1 - ρ)) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
        exact (mul_le_mul (abs_fundamentalSol_arOne_le_one hρ0 hρ1.le hbnd t s ω) (hb_s ω)
          (abs_nonneg _) zero_le_one).trans_eq (one_mul _))).ae_eq (EventuallyEq.rfl.mul hae_s.symm)
  refine ⟨hae_s, hm_s, hnorm_s, hHy_L2, ?_⟩
  let E_fut (ω : dsarSampleSpace) (r : {r : ℤ // s < r}) : ℝ := dsarEps r.1 ω
  let Φ_lag (ω : dsarSampleSpace) (m : Fin 1) (l : Fin 1) : ℝ := φ ((m : ℕ) + 1) (s - (l : ℤ)) ω
  let Φ_all (ω : dsarSampleSpace) (m : Fin 1) (r : ℤ) : ℝ := φ ((m : ℕ) + 1) r ω
  let Y_obs (ω : dsarSampleSpace) (m : Fin 1) : ℝ :=
    dsArWoldProcess 1 φ φ₀ dsarEps dsarProbMeasure (s + 1 - ((m : ℕ) + 1 : ℤ)) ω
  let Y_pt (ω : dsarSampleSpace) (m : Fin 1) : ℝ :=
    arOnePointwiseWold φ φ₀ (s + 1 - ((m : ℕ) + 1 : ℤ)) ω
  rw [dsarObsSigmaAlgebra_def, futureEpsSigmaAlgebra_def, coeffSigmaAlgebra_def,
    ← MeasurableSpace.comap_prodMk Y_obs Φ_lag,
    ← MeasurableSpace.comap_prodMk (fun ω ↦ (Y_obs ω, Φ_lag ω)) Φ_all, ← IndepFun_iff_Indep]
  have hif_pt : IndepFun E_fut (fun ω ↦ ((Y_pt ω, Φ_lag ω), Φ_all ω)) dsarProbMeasure := by
    rw [IndepFun_iff_Indep]
    let S1 : Set (Bool × ℤ) := {j | j.1 = true ∧ s < j.2}
    let S2 : Set (Bool × ℤ) := {j | j.1 = false ∨ j.2 ≤ s}
    let m1 := ⨆ i ∈ S1, dsarCoordSigma i
    let m2 := ⨆ i ∈ S2, dsarCoordSigma i
    refine indep_of_indep_of_le (indep_biSup_dsarCoordSigma (S := S1) (T := S2)
      (Set.disjoint_left.mpr fun ⟨b, r⟩ ⟨hb, hsr⟩ h2 ↦ by
        rcases h2 with h2 | h2
        · rw [hb] at h2; cases h2
        · omega)) ?_ ?_
    · have hm : Measurable[m1] E_fut :=
        measurable_eval_pi fun r : {r : ℤ // s < r} ↦
          measurable_dsarScaledRademacher_of_mem 1 (S := S1) ⟨rfl, r.2⟩
      exact hm.comap_le
    · have hmY : Measurable[m2] Y_pt :=
        measurable_eval_pi fun m : Fin 1 ↦ by
          obtain rfl := Subsingleton.elim m 0
          simpa [Y_pt] using hm_s.mono (biSup_mono fun j hj ↦ Or.inr hj) le_rfl
      have hmL : Measurable[m2] Φ_lag :=
        measurable_eval_pi fun m : Fin 1 ↦ measurable_eval_pi fun l : Fin 1 ↦ by
          obtain rfl := Subsingleton.elim m 0
          simpa [Φ_lag] using (hφ_coeff _).mono (biSup_mono fun j hj ↦ Or.inl hj) le_rfl
      have hmA : Measurable[m2] Φ_all :=
        measurable_eval_pi fun m : Fin 1 ↦ measurable_eval_pi fun r : ℤ ↦ by
          obtain rfl := Subsingleton.elim m 0
          simpa [Φ_all] using (hφ_coeff r).mono (biSup_mono fun j hj ↦ Or.inl hj) le_rfl
      exact ((hmY.prodMk hmL).prodMk hmA).comap_le
  exact hif_pt.congr EventuallyEq.rfl (hae_s.symm.mono fun ω hω ↦ by
    have hY : Y_pt ω = Y_obs ω := by
      ext m; obtain rfl := Subsingleton.elim m 0
      simpa [Y_pt, Y_obs] using hω
    exact congrArg (fun x ↦ ((x, Φ_lag ω), Φ_all ω)) hY)

end BaseSpace

/-! ### 2. Concrete Stationary DS-AR(1) Coefficient Constructions -/

section ConcreteModels

private noncomputable def dsarExShock : ℤ → dsarSampleSpace → ℝ :=
  dsarScaledRademacher (1 / 64) false

private lemma isInnovationProcess_dsarExShock :
    IsInnovationProcess dsarExShock (fun _ ↦ (1 / 64 : ℝ) ^ 2) dsarProbMeasure :=
  isInnovationProcess_dsarScaledRademacher (by norm_num) false

private lemma dsarExShock_sq (r : ℤ) (ω : dsarSampleSpace) :
    (dsarExShock r ω) ^ 2 = 1 / 4096 := by
  dsimp [dsarExShock, dsarScaledRademacher]; split_ifs <;> norm_num

private noncomputable def dsarExPhi (m : ℕ) (t : ℤ) (ω : dsarSampleSpace) : ℝ :=
  if m = 1 then ∑' k : ℕ, (1 / 64 : ℝ) ^ k * (1 / 64 + dsarExShock (t - (k : ℤ)) ω) else 0

private lemma dsarExPhi_one_eq (t : ℤ) (ω : dsarSampleSpace) :
    dsarExPhi 1 t ω = ∑' k : ℕ, (1 / 64 : ℝ) ^ k * (1 / 64 + dsarExShock (t - (k : ℤ)) ω) :=
  rfl

private lemma dsarExPhi_props :
    (∀ t : ℤ, Measurable[⨆ i ∈ {j : Bool × ℤ | j.1 = false ∧ j.2 ≤ t}, dsarCoordSigma i]
      (dsarExPhi 1 t)) ∧
    (∀ d r : ℤ, ∀ ω, dsarExPhi 1 (r + d) ω = dsarExPhi 1 r (dsarShift d ω)) ∧
    (∀ r : ℤ, ∀ ω, 0 ≤ dsarExPhi 1 r ω ∧ dsarExPhi 1 r ω ≤ 2 / 63) ∧
    (∀ r : ℤ, ∀ ω, |dsarExPhi 1 r ω| ≤ 2 / 63) ∧
    (∀ t : ℤ, ∀ ω, dsarExPhi 1 t ω =
      1 / 64 + (1 / 64) * dsarExPhi 1 (t - 1) ω + dsarExShock t ω) := by
  have hterm_bnd : ∀ (r : ℤ) (ω : dsarSampleSpace),
      0 ≤ 1 / 64 + dsarExShock r ω ∧ 1 / 64 + dsarExShock r ω ≤ 1 / 32 := fun r ω ↦ by
    dsimp [dsarExShock, dsarScaledRademacher]; split_ifs <;> norm_num
  have hseries : ∀ t : ℤ,
      (∀ ω, Summable (fun k : ℕ ↦
        (1 / 64 : ℝ) ^ k * (1 / 64 + dsarExShock (t - (k : ℤ)) ω))) ∧
      Measurable[⨆ i ∈ {j : Bool × ℤ | j.1 = false ∧ j.2 ≤ t}, dsarCoordSigma i]
        (dsarExPhi 1 t) ∧
      (∀ ω, |dsarExPhi 1 t ω| ≤ 2 / 63) := fun t ↦ by
    have hg := geom_bounded_series_props
      (m := ⨆ i ∈ {j : Bool × ℤ | j.1 = false ∧ j.2 ≤ t}, dsarCoordSigma i)
      (biSup_dsarCoordSigma_le _) (μ := dsarProbMeasure) (C := 1 / 32) (ρ := 1 / 64)
      (by norm_num) (by norm_num) (by norm_num)
      (f := fun k ω ↦ (1 / 64 : ℝ) ^ k * (1 / 64 + dsarExShock (t - (k : ℤ)) ω))
      (fun k ↦ measurable_const.mul (measurable_const.add
        (measurable_dsarScaledRademacher_of_mem (1 / 64)
          (Set.mem_ofPred_eq.mpr ⟨rfl, by omega⟩))))
      (fun k ω ↦ by
        rw [abs_mul, abs_of_nonneg (by positivity),
          abs_of_nonneg (hterm_bnd (t - (k : ℤ)) ω).1, mul_comm]
        exact mul_le_mul_of_nonneg_right (hterm_bnd (t - (k : ℤ)) ω).2 (by positivity))
    refine ⟨hg.1, hg.2.1, fun ω ↦ (hg.2.2.1 ω).trans_eq (by norm_num)⟩
  refine ⟨fun t ↦ (hseries t).2.1, fun d r ω ↦ ?_, fun r ω ↦ ?_, fun r ↦ (hseries r).2.2,
    fun t ω ↦ ?_⟩
  · simp only [dsarExPhi_one_eq]; congr 1; ext k; congr 2
    dsimp only [dsarExShock, dsarScaledRademacher, dsarShift]
    rw [show r + d - (k : ℤ) = r - (k : ℤ) + d by ring]; rfl
  · refine ⟨tsum_nonneg fun k ↦ mul_nonneg (by positivity) (hterm_bnd _ ω).1, ?_⟩
    exact (le_abs_self _).trans ((hseries r).2.2 ω)
  · rw [dsarExPhi_one_eq, ((hseries t).1 ω).tsum_eq_zero_add, pow_zero, one_mul, Nat.cast_zero,
      sub_zero]
    have hsh : (∑' k : ℕ,
        (1 / 64 : ℝ) ^ (k + 1) * (1 / 64 + dsarExShock (t - ((k + 1 : ℕ) : ℤ)) ω)) =
        (1 / 64) * dsarExPhi 1 (t - 1) ω := by
      rw [dsarExPhi_one_eq, ← tsum_mul_left]; congr 1; ext k
      rw [pow_succ', show t - ((k + 1 : ℕ) : ℤ) = (t - 1) - (k : ℤ) by push_cast; ring, mul_assoc]
    rw [hsh]; ring

end ConcreteModels

/-! ### 3. Shared Helpers for Counterexamples and Joint Non-Vacuity Witness -/

section CounterexampleHelpers

private lemma toLpOrZero_add_ex {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    toLpOrZero μ (fun ω ↦ f ω + g ω) = toLpOrZero μ f + toLpOrZero μ g := by
  have hfg : MemLp (fun ω ↦ f ω + g ω) 2 μ := hf.add hg
  refine Lp.ext ?_
  filter_upwards [coeFn_toLpOrZero_of_memLp hfg,
    Lp.coeFn_add (toLpOrZero μ f) (toLpOrZero μ g), coeFn_toLpOrZero_of_memLp hf,
    coeFn_toLpOrZero_of_memLp hg] with _ h1 ha hf' hg'
  rw [h1, ha, Pi.add_apply, hf', hg']

private lemma abs_cov_le_norm_mul_norm {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |cov[f, g; μ]| ≤ ‖toLpOrZero μ f‖ * ‖toLpOrZero μ g‖ := by
  have hcs := abs_condCov_ae_le_sqrt_condVar_mul (m := ⊥) hf hg
  rw [condCov_bot, condVar_bot hf.aemeasurable, condVar_bot hg.aemeasurable] at hcs
  obtain ⟨_, hω⟩ := hcs.exists
  have hle : ∀ {h : Ω → ℝ}, MemLp h 2 μ → √(Var[h; μ]) ≤ ‖toLpOrZero μ h‖ := fun {h} hh ↦ by
    rw [variance_eq_sub hh]; simp only [Pi.pow_apply]
    rw [← norm_sq_toLpOrZero_eq_integral_sq hh]
    exact (Real.sqrt_le_sqrt (sub_le_self _ (sq_nonneg _))).trans_eq
      (Real.sqrt_sq (norm_nonneg _))
  exact hω.trans (mul_le_mul (hle hf) (hle hg) (Real.sqrt_nonneg _) (norm_nonneg _))

private lemma variance_le_norm_sq {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    Var[f; μ] ≤ ‖toLpOrZero μ f‖ ^ 2 := by
  rw [variance_eq_sub hf]; simp only [Pi.pow_apply]
  rw [← norm_sq_toLpOrZero_eq_integral_sq hf]
  exact sub_le_self _ (sq_nonneg _)

private lemma condVar_mul_aestronglyMeasurable_right_ex {Ω : Type*} {mΩ mFs : MeasurableSpace Ω}
    {μ : Measure[mΩ] Ω} [IsProbabilityMeasure μ] {X Z : Ω → ℝ} (hX : MemLp X 2 μ)
    (hXZ : MemLp (fun ω ↦ X ω * Z ω) 2 μ) (hZm : AEStronglyMeasurable[mFs] Z μ) :
    Var[fun ω ↦ X ω * Z ω; μ | mFs] =ᵐ[μ] fun ω ↦ Var[X; μ | mFs] ω * (Z ω) ^ 2 := by
  have hsq_eq : ((X * Z) - μ[X * Z | mFs]) ^ 2 =ᵐ[μ]
      (fun ω ↦ (X ω - μ[X | mFs] ω) ^ 2) * (Z * Z) := by
    filter_upwards [condExp_mul_of_aestronglyMeasurable_right hZm (hXZ.integrable one_le_two)
      (hX.integrable one_le_two)] with _ hω
    simp only [Pi.pow_apply, Pi.sub_apply, Pi.mul_apply] at hω ⊢; rw [hω]; ring
  rw [show (fun ω ↦ X ω * Z ω) = X * Z from rfl, condVar,
    show (fun ω ↦ Var[X; μ | mFs] ω * (Z ω) ^ 2) = Var[X; μ | mFs] * (Z * Z) from
      funext fun _ ↦ by simp only [Pi.mul_apply, sq]]
  exact (condExp_congr_ae hsq_eq).trans (condExp_mul_of_aestronglyMeasurable_right (hZm.mul hZm)
    (((hXZ.sub (hXZ.condExp one_le_two)).integrable_sq).congr hsq_eq)
    ((hX.sub (hX.condExp one_le_two)).integrable_sq))

private lemma condCov_mul_aestronglyMeasurable_right_ex {Ω : Type*} {mΩ mFs : MeasurableSpace Ω}
    (hmFs : mFs ≤ mΩ) {μ : Measure[mΩ] Ω} [IsProbabilityMeasure μ] {X Y Z : Ω → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hYZ : MemLp (fun ω ↦ Y ω * Z ω) 2 μ)
    (hZm : AEStronglyMeasurable[mFs] Z μ) :
    cov[X, fun ω ↦ Y ω * Z ω; μ | mFs] =ᵐ[μ] fun ω ↦ cov[X, Y; μ | mFs] ω * Z ω := by
  have hYZ' : MemLp (Y * Z) 2 μ := hYZ
  have hXYZ_int : Integrable ((X * Y) * Z) μ := by
    convert hX.integrable_mul hYZ' using 1; ext ω; simp only [Pi.mul_apply]; ring
  rw [show (fun ω ↦ Y ω * Z ω) = Y * Z from rfl]
  filter_upwards [condCov_ae_eq_condExp_mul_sub_mul_condExp hmFs hX hYZ',
    condCov_ae_eq_condExp_mul_sub_mul_condExp hmFs hX hY,
    condExp_congr_ae (m := mFs) (show X * (Y * Z) = (X * Y) * Z from by
      ext ω; simp only [Pi.mul_apply]; ring).eventuallyEq,
    condExp_mul_of_aestronglyMeasurable_right hZm hXYZ_int (hX.integrable_mul hY),
    condExp_mul_of_aestronglyMeasurable_right hZm (hYZ'.integrable one_le_two)
      (hY.integrable one_le_two)] with _ h1 h2 h3 h4 h5
  simp only [Pi.sub_apply, Pi.mul_apply] at h1 h2 h3 h4 h5 ⊢; rw [h1, h2, h3, h4, h5]; ring

private lemma integrable_fundamentalSol_arOne_of_bound {φ : ℕ → ℤ → dsarSampleSpace → ℝ}
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hφm : ∀ r : ℤ, Measurable (φ 1 r))
    (hbnd : ∀ r : ℤ, ∀ ω, |φ 1 r ω| ≤ ρ) (t s : ℤ) :
    Integrable (fun ω ↦ fundamentalSol 1 (fun j u ↦ φ j u ω) 1 t s) dsarProbMeasure := by
  have hm : Measurable (fun ω ↦ fundamentalSol 1 (fun j u ↦ φ j u ω) 1 t s) :=
    measurable_fundamentalSol_of_mem_ex (φ := φ) (t := t) (s := s) (by simp)
      fun j hj u _ ↦ by
        obtain rfl : j = 1 := by simp only [Finset.mem_Icc] at hj; omega
        exact hφm u
  refine Integrable.of_bound hm.stronglyMeasurable.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs]; exact abs_fundamentalSol_arOne_le_one hρ0 hρ1 hbnd t s ω

private lemma solvesDSARCoeffs_arOne {φ : ℕ → ℤ → dsarSampleSpace → ℝ} {β₀ β₁ : ℝ}
    {e : ℤ → dsarSampleSpace → ℝ} (h : ∀ t ω, φ 1 t ω = β₀ + β₁ * φ 1 (t - 1) ω + e t ω) :
    SolvesDSARCoeffs 1 (fun _ ↦ 1) (fun _ ↦ β₀) (fun _ _ ↦ β₁) (fun _ ↦ e) φ dsarProbMeasure :=
  fun m t ↦ by
    obtain rfl := Subsingleton.elim m 0
    exact ae_of_all _ fun ω ↦ by simp [Finset.Icc_self, h t ω]

end CounterexampleHelpers

/-! ### 4. Refutations of Literal v1 Variance Formulas and Joint Non-Vacuity Witness -/

/-- Counterexample refuting the literal v1 Proposition 9 variance formula (`TimeVarying_Sept21.tex`
line 1250), which omits pairwise Green-function covariances when $\phi_0 \ne 0$. -/
theorem prop_dsar_variance_literal_v1_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (p : ℕ) (pm : Fin p → ℕ) (β₀ : Fin p → ℝ) (β : Fin p → ℕ → ℝ)
      (e : Fin p → ℤ → Ω → ℝ) (φ : ℕ → ℤ → Ω → ℝ) (ε : ℤ → Ω → ℝ) (φ₀ σSq : ℝ) (t : ℤ),
      (∀ m ∈ Finset.Icc 1 p, ∀ r : ℤ, Measurable (φ m r) ∧ MemLp (φ m r) 2 μ) ∧
      (∀ u v : ℤ, MemLp (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) u v) 2 μ) ∧
      IsInnovationProcess ε (fun _ ↦ σSq) μ ∧
      IndepFun (fun ω (m : Fin p) (r : ℤ) ↦ φ ((m : ℕ) + 1) r ω) (fun ω (r : ℤ) ↦ ε r ω) μ ∧
      SolvesDSARCoeffs p pm β₀ β e φ μ ∧
      HasL2AbsSummableStochGreen p φ μ ∧
      φ₀ ≠ 0 ∧
      Var[dsArWoldProcess p φ φ₀ ε μ t; μ] ≠
        φ₀ ^ 2 *
          (∑' n : ℕ, Var[fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ)); μ]) +
          σSq * ∑' n : ℕ, ∫ ω, (principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ))) ^ 2 ∂μ := by
  obtain ⟨hφm, hφL2, hξL2, hL2, hind, _, _⟩ := causal_arOne_props (φ := dsarExPhi)
    (ρ := 2 / 63) (by norm_num) (by norm_num) dsarExPhi_props.1 dsarExPhi_props.2.1
    dsarExPhi_props.2.2.2.1
  refine ⟨dsarSampleSpace, inferInstance, dsarProbMeasure, inferInstance, 1, fun _ ↦ 1,
    fun _ ↦ 1 / 64, fun _ _ ↦ 1 / 64, fun _ ↦ dsarExShock, dsarExPhi, dsarEps, 1, 1, 0,
    fun m hm r ↦ ⟨hφm m hm r, (hφL2 m hm r).1⟩, hξL2, dsarEps_props.1, hind,
    solvesDSARCoeffs_arOne dsarExPhi_props.2.2.2.2, hL2, one_ne_zero, ?_⟩
  intro hcontra
  rw [prop_dsar_variance hξL2 dsarEps_props.1 hind hL2 1 0] at hcontra
  let μ := dsarProbMeasure
  let ξ (n : ℕ) (ω : dsarSampleSpace) : ℝ :=
    principalDet 1 (fun m r ↦ dsarExPhi m r ω) 0 (0 - (n : ℤ))
  let X (n : ℕ) : Lp ℝ 2 μ := toLpOrZero μ (ξ n)
  have heq : Var[(dsArDetUnitLp 1 dsarExPhi μ 0 : dsarSampleSpace → ℝ); μ] =
      ∑' n : ℕ, Var[ξ n; μ] := by linarith
  have hξ_bnd : ∀ (n : ℕ) (ω : dsarSampleSpace), |ξ n ω| ≤ (2 / 63 : ℝ) ^ n := fun n ω ↦ by
    dsimp only [ξ]; rw [principalDet_arOne _ (by omega), Finset.abs_prod]
    exact ((Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun r _ ↦
      dsarExPhi_props.2.2.2.1 r ω).trans_eq (Finset.prod_const (2 / 63 : ℝ))).trans_eq
      (by rw [Int.card_Icc]; congr 1; omega)
  have hX_norm : ∀ n : ℕ, ‖X n‖ ≤ (2 / 63 : ℝ) ^ n := fun n ↦
    (norm_toLpOrZero_le_of_bound (hξL2 0 _).aestronglyMeasurable (by positivity) (hξ_bnd n)).2
  have hVar_bnd : ∀ n : ℕ, Var[ξ n; μ] ≤ (4 / 3969 : ℝ) ^ n := fun n ↦
    (variance_le_norm_sq (hξL2 0 _)).trans <|
      (pow_le_pow_left₀ (norm_nonneg _) (hX_norm n) 2).trans_eq <| by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hunit : Summable X := Summable.of_norm (hL2.2 0)
  let T : Lp ℝ 2 μ := ∑' k : ℕ, X (k + 3)
  have hsplit : dsArDetUnitLp 1 dsarExPhi μ 0 = X 0 + (X 1 + X 2) + T := by
    rw [dsArDetUnitLp_def, ← hunit.sum_add_tsum_nat_add 3]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]; abel
  have hξ0 : ξ 0 = fun _ ↦ 1 := funext fun ω ↦ by simp [ξ, principalDet_self]
  have hX_ae : ∀ n : ℕ, (X n : dsarSampleSpace → ℝ) =ᵐ[μ] ξ n := fun n ↦
    coeFn_toLpOrZero_of_memLp (hξL2 0 _)
  have hunit_ae : (dsArDetUnitLp 1 dsarExPhi μ 0 : dsarSampleSpace → ℝ) =ᵐ[μ]
      fun ω ↦ 1 + ((fun ω ↦ ξ 1 ω + ξ 2 ω) + (T : dsarSampleSpace → ℝ)) ω := by
    rw [hsplit]
    filter_upwards [Lp.coeFn_add (X 0 + (X 1 + X 2)) T, Lp.coeFn_add (X 0) (X 1 + X 2),
      hX_ae 0, Lp.coeFn_add (X 1) (X 2), hX_ae 1, hX_ae 2] with ω ha1 ha2 hX0 hX12 hX1 hX2
    simp only [Pi.add_apply] at ha1 ha2 hX12 ⊢
    rw [ha1, ha2, hX0, congrFun hξ0 ω, hX12, hX1, hX2]; ring
  have h12_L2 : MemLp (fun ω ↦ ξ 1 ω + ξ 2 ω) 2 μ := (hξL2 0 _).add (hξL2 0 _)
  have hLHS : Var[(dsArDetUnitLp 1 dsarExPhi μ 0 : dsarSampleSpace → ℝ); μ] =
      Var[ξ 1; μ] + 2 * cov[ξ 1, ξ 2; μ] + Var[ξ 2; μ] +
        2 * cov[fun ω ↦ ξ 1 ω + ξ 2 ω, (T : dsarSampleSpace → ℝ); μ] +
        Var[(T : dsarSampleSpace → ℝ); μ] := by
    rw [variance_congr hunit_ae,
      variance_const_add (h12_L2.add (Lp.memLp T)).aestronglyMeasurable,
      variance_add h12_L2 (Lp.memLp T), show (fun ω ↦ ξ 1 ω + ξ 2 ω) = ξ 1 + ξ 2 from rfl,
      variance_add (hξL2 0 _) (hξL2 0 _)]
  have hsum_var : Summable (fun n : ℕ ↦ Var[ξ n; μ]) :=
    Summable.of_nonneg_of_le (fun _ ↦ variance_nonneg _ _) hVar_bnd
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  have hRHS : ∑' n : ℕ, Var[ξ n; μ] =
      Var[ξ 1; μ] + Var[ξ 2; μ] + ∑' k : ℕ, Var[ξ (k + 3); μ] := by
    rw [← hsum_var.sum_add_tsum_nat_add 3]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have hv0 : Var[ξ 0; μ] = 0 := by rw [hξ0, variance_eq_sub (memLp_const 1)]; simp
    rw [hv0, zero_add]
  have hineq : 2 * cov[ξ 1, ξ 2; μ] ≤ (∑' k : ℕ, Var[ξ (k + 3); μ]) +
      2 * |cov[fun ω ↦ ξ 1 ω + ξ 2 ω, (T : dsarSampleSpace → ℝ); μ]| := by
    have hvt : 0 ≤ Var[(T : dsarSampleSpace → ℝ); μ] := variance_nonneg _ _
    have hc : -cov[fun ω ↦ ξ 1 ω + ξ 2 ω, (T : dsarSampleSpace → ℝ); μ] ≤
        |cov[fun ω ↦ ξ 1 ω + ξ 2 ω, (T : dsarSampleSpace → ℝ); μ]| := neg_le_abs _
    linarith
  have htail_var : (∑' k : ℕ, Var[ξ (k + 3); μ]) ≤ 64 / (63 ^ 4 * 3965) := by
    have hs : Summable (fun k : ℕ ↦ (4 / 3969 : ℝ) ^ 3 * (4 / 3969 : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    refine (Summable.tsum_le_tsum (fun k ↦ (hVar_bnd (k + 3)).trans_eq (by rw [pow_add]; ring))
      ((summable_nat_add_iff 3).mpr hsum_var) hs).trans_eq ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have hT_norm : ‖T‖ ≤ 8 / 242109 := by
    have hsX : Summable (fun k : ℕ ↦ ‖X (k + 3)‖) := (summable_nat_add_iff 3).mpr (hL2.2 0)
    have hsg : Summable (fun k : ℕ ↦ (2 / 63 : ℝ) ^ 3 * (2 / 63 : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    refine (norm_tsum_le_tsum_norm hsX).trans <| (Summable.tsum_le_tsum (fun k ↦
      (hX_norm (k + 3)).trans_eq (by rw [pow_add]; ring)) hsX hsg).trans_eq ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have hcov_tail : |cov[fun ω ↦ ξ 1 ω + ξ 2 ω, (T : dsarSampleSpace → ℝ); μ]| ≤
      (130 / 3969) * (8 / 242109) := by
    have h12_norm : ‖toLpOrZero μ (fun ω ↦ ξ 1 ω + ξ 2 ω)‖ ≤ 130 / 3969 := by
      rw [toLpOrZero_add_ex (hξL2 0 _) (hξL2 0 _)]
      exact (norm_add_le _ _).trans ((add_le_add (hX_norm 1) (hX_norm 2)).trans_eq (by norm_num))
    have hTn : ‖toLpOrZero μ (T : dsarSampleSpace → ℝ)‖ = ‖T‖ := congrArg norm <| Lp.ext <|
      coeFn_toLpOrZero_of_memLp (Lp.memLp T)
    exact (abs_cov_le_norm_mul_norm h12_L2 (Lp.memLp T)).trans <|
      mul_le_mul h12_norm (hTn ▸ hT_norm) (norm_nonneg _) (by norm_num)
  have hξ1_eq : ξ 1 = dsarExPhi 1 0 := funext fun ω ↦ by
    dsimp only [ξ]; rw [principalDet_arOne _ (by omega)]; simp
  have hξ2_eq : ξ 2 = fun ω ↦ dsarExPhi 1 (-1) ω * dsarExPhi 1 0 ω := funext fun ω ↦ by
    dsimp only [ξ]; rw [principalDet_arOne _ (by omega)]
    rw [show Finset.Icc (0 - ((2 : ℕ) : ℤ) + 1) 0 = ({-1, 0} : Finset ℤ) by decide,
      Finset.prod_pair (by decide)]
  have hmean_m1 : ∫ ω, dsarExPhi 1 (-1) ω ∂μ = 1 / 63 := by
    have hsh : dsarExPhi 1 (-1) = fun ω ↦ dsarExPhi 1 0 (dsarShift (-1) ω) := funext fun ω ↦ by
      simpa using dsarExPhi_props.2.1 (-1) 0 ω
    have hstat_phi : ∫ ω, dsarExPhi 1 (-1) ω ∂μ = ∫ ω, dsarExPhi 1 0 ω ∂μ := by
      rw [hsh, ← integral_map (measurable_dsarShift (-1)).aemeasurable
        (hφm 1 (by simp) 0).stronglyMeasurable.aestronglyMeasurable, map_dsarShift]
    have hm1_int : Integrable (dsarExPhi 1 (-1)) μ :=
      (hφL2 1 (by simp) (-1)).1.integrable one_le_two
    have hrec : ∫ ω, dsarExPhi 1 0 ω ∂μ = 1 / 64 + (1 / 64) * ∫ ω, dsarExPhi 1 (-1) ω ∂μ := by
      have h0 : dsarExPhi 1 0 = fun ω ↦
          (1 / 64 + (1 / 64) * dsarExPhi 1 (-1) ω) + dsarExShock 0 ω := funext fun ω ↦ by
        simpa only [show (0 - 1 : ℤ) = -1 from rfl] using dsarExPhi_props.2.2.2.2 0 ω
      have h01 : Integrable (fun ω ↦ 1 / 64 + (1 / 64) * dsarExPhi 1 (-1) ω) μ :=
        (integrable_const _).add (hm1_int.const_mul _)
      rw [h0, integral_add h01 ((isInnovationProcess_dsarExShock.memLp 0).integrable one_le_two),
        integral_add (integrable_const _) (hm1_int.const_mul _),
        isInnovationProcess_dsarExShock.integral_eq_zero 0, integral_const_mul,
        integral_const, probReal_univ, smul_eq_mul, one_mul, add_zero]
    linarith
  let δ (ω : dsarSampleSpace) : ℝ := dsarExPhi 1 (-1) ω - 1 / 63
  let B (ω : dsarSampleSpace) : ℝ := dsarExShock 0 ω
  let Z (ω : dsarSampleSpace) : ℝ := (1 / 64) * δ ω + B ω
  have hδ_meas : Measurable[⨆ i ∈ {j : Bool × ℤ | j.1 = false ∧ j.2 ≤ -1}, dsarCoordSigma i] δ :=
    (dsarExPhi_props.1 (-1)).sub measurable_const
  have hδ_bnd : ∀ ω, |δ ω| ≤ 1 / 63 := fun ω ↦ by
    obtain ⟨h0, h2⟩ := dsarExPhi_props.2.2.1 (-1) ω
    dsimp only [δ]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hδ_L2 : MemLp δ 2 μ :=
    (norm_toLpOrZero_le_of_bound ((hφm 1 (by simp) (-1)).sub measurable_const
      ).stronglyMeasurable.aestronglyMeasurable (by norm_num) hδ_bnd).1
  have hB_L2 : MemLp B 2 μ := isInnovationProcess_dsarExShock.memLp 0
  have hZ_L2 : MemLp Z 2 μ := (hδ_L2.const_mul _).add hB_L2
  have hδ_int : ∫ ω, δ ω ∂μ = 0 := by
    rw [integral_sub ((hφL2 1 (by simp) (-1)).1.integrable one_le_two) (integrable_const _),
      hmean_m1, integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
  have hB_int : ∫ ω, B ω ∂μ = 0 := isInnovationProcess_dsarExShock.integral_eq_zero 0
  have hZ_int : ∫ ω, Z ω ∂μ = 0 := by
    rw [integral_add ((hδ_L2.integrable one_le_two).const_mul _) (hB_L2.integrable one_le_two),
      integral_const_mul, hδ_int, hB_int, mul_zero, add_zero]
  have hBZ_indep : IndepFun B δ μ := by
    rw [IndepFun_iff_Indep]
    refine indep_of_indep_of_le (indep_biSup_dsarCoordSigma
      (S := {(false, 0)}) (T := {j : Bool × ℤ | j.1 = false ∧ j.2 ≤ -1})
      (Set.disjoint_left.mpr fun j hj1 hj2 ↦ by
        simp only [Set.mem_singleton_iff] at hj1
        have := hj2.2; rw [hj1] at this; omega)) ?_ hδ_meas.comap_le
    exact (measurable_dsarScaledRademacher_of_mem (1 / 64)
      (Set.mem_singleton (false, (0 : ℤ)))).comap_le
  have hξ1_Z : ξ 1 = fun ω ↦ 1 / 63 + Z ω := funext fun ω ↦ by
    rw [hξ1_eq, dsarExPhi_props.2.2.2.2 0 ω, show (0 - 1 : ℤ) = -1 from rfl]
    dsimp only [Z, δ, B]; ring
  have hcov_Z : cov[ξ 1, ξ 2; μ] = ∫ ω, Z ω * ξ 2 ω ∂μ := by
    rw [hξ1_Z, show (fun ω ↦ 1 / 63 + Z ω) = (fun _ ↦ (1 / 63 : ℝ)) + Z from rfl,
      covariance_add_left (memLp_const _) hZ_L2 (hξL2 0 _), covariance_const_left, zero_add,
      covariance_eq_sub hZ_L2 (hξL2 0 _), hZ_int, zero_mul, sub_zero]; rfl
  let Q (d : ℝ) : ℝ := (1 / 63 + d) * (1 / 63 + (1 / 64) * d) + (1 / 64) * d * (1 / 63 + d)
  have hprod_eq : ∀ ω, Z ω * ξ 2 ω =
      ((1 / 64 * (1 / 63) ^ 2 + 1 / 4096) * δ ω + (65 / (4096 * 63)) * δ ω ^ 2 +
        (1 / 4096) * δ ω ^ 3) + B ω * Q (δ ω) + (1 / (4096 * 63)) := fun ω ↦ by
    rw [hξ2_eq]; dsimp only; rw [dsarExPhi_props.2.2.2.2 0 ω, show (0 - 1 : ℤ) = -1 from rfl]
    have hBsq : B ω ^ 2 = 1 / 4096 := dsarExShock_sq 0 ω
    dsimp only [Z, δ, B, Q]
    linear_combination (1 / 63 + dsarExPhi 1 (-1) ω - 1 / 63) * hBsq
  have hδ2_int : Integrable (fun ω ↦ δ ω ^ 2) μ := hδ_L2.integrable_sq
  have hδ3_int : Integrable (fun ω ↦ δ ω ^ 3) μ :=
    Integrable.of_bound ((hφm 1 (by simp) (-1)).sub measurable_const |>.pow_const 3
      ).stronglyMeasurable.aestronglyMeasurable ((1 / 63) ^ 3) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hδ_bnd ω) 3)
  have hQm : Measurable Q := by fun_prop
  have hQ_m : Measurable (fun ω ↦ Q (δ ω)) :=
    hQm.comp (hδ_meas.mono (biSup_dsarCoordSigma_le _) le_rfl)
  have hBQ_int : Integrable (fun ω ↦ B ω * Q (δ ω)) μ :=
    hB_L2.integrable_mul (norm_toLpOrZero_le_of_bound
      hQ_m.stronglyMeasurable.aestronglyMeasurable zero_le_one fun ω ↦ by
        obtain ⟨ha, hb⟩ := abs_le.mp (hδ_bnd ω)
        dsimp only [Q]; rw [abs_le]; constructor <;> nlinarith).1
  have hBQ_zero : ∫ ω, B ω * Q (δ ω) ∂μ = 0 := by
    rw [show (fun ω ↦ B ω * Q (δ ω)) = fun ω ↦ (id ∘ B) ω * (Q ∘ δ) ω from rfl,
      (hBZ_indep.comp measurable_id hQm).integral_fun_mul_eq_mul_integral
        hB_L2.aestronglyMeasurable hQ_m.stronglyMeasurable.aestronglyMeasurable,
      show ∫ ω, (id ∘ B) ω ∂μ = 0 from hB_int, zero_mul]
  have hcov_lb : (1 / 4096) * (1 / 63) - (1 / 4096) * (1 / 63) ^ 3 ≤ cov[ξ 1, ξ 2; μ] := by
    rw [hcov_Z]; simp_rw [hprod_eq]
    have h12_int : Integrable (fun ω ↦ (1 / 64 * (1 / 63) ^ 2 + 1 / 4096) * δ ω +
        (65 / (4096 * 63)) * δ ω ^ 2) μ :=
      ((hδ_L2.integrable one_le_two).const_mul _).add (hδ2_int.const_mul _)
    have h1_int : Integrable (fun ω ↦ ((1 / 64 * (1 / 63) ^ 2 + 1 / 4096) * δ ω +
        (65 / (4096 * 63)) * δ ω ^ 2) + (1 / 4096) * δ ω ^ 3) μ :=
      h12_int.add (hδ3_int.const_mul (1 / 4096 : ℝ))
    have h1BQ_int : Integrable (fun ω ↦ (((1 / 64 * (1 / 63) ^ 2 + 1 / 4096) * δ ω +
        (65 / (4096 * 63)) * δ ω ^ 2) + (1 / 4096) * δ ω ^ 3) + B ω * Q (δ ω)) μ :=
      h1_int.add hBQ_int
    rw [integral_add h1BQ_int (integrable_const _), integral_add h1_int hBQ_int,
      integral_add h12_int (hδ3_int.const_mul _),
      integral_add ((hδ_L2.integrable one_le_two).const_mul _) (hδ2_int.const_mul _),
      integral_const_mul, hδ_int, mul_zero, zero_add, hBQ_zero, add_zero,
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul, integral_const_mul]
    have hsq_nn : 0 ≤ (65 / (4096 * 63) : ℝ) * ∫ ω, δ ω ^ 2 ∂μ :=
      mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _)
    have hcub_lb : -(1 / 63 : ℝ) ^ 3 ≤ ∫ ω, δ ω ^ 3 ∂μ := by
      calc -(1 / 63 : ℝ) ^ 3
          = ∫ _ : dsarSampleSpace, -(1 / 63 : ℝ) ^ 3 ∂μ := by
              rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
        _ ≤ ∫ ω, δ ω ^ 3 ∂μ := integral_mono (integrable_const _) hδ3_int fun ω ↦
            (abs_le.mp <| by
              rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hδ_bnd ω) 3).1
    nlinarith
  have hnum : (64 / (63 ^ 4 * 3965) : ℝ) + 2 * ((130 / 3969) * (8 / 242109)) <
      2 * ((1 / 4096) * (1 / 63) - (1 / 4096) * (1 / 63) ^ 3) := by norm_num
  linarith

/-- Counterexample refuting the literal v1 Proposition 10 conditional variance formula
(`TimeVarying_Sept21.tex` line 1286), which omits cross-covariances between $\xi(t, r)$ and
$\xi^{(m)}(t, s)\,y_{s+1-m}$ when $\phi_0 \ne 0$. -/
theorem prop_dsar_cond_variance_literal_v1_counterexample :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (p : ℕ) (pm : Fin p → ℕ) (β₀ : Fin p → ℝ) (β : Fin p → ℕ → ℝ)
      (e : Fin p → ℤ → Ω → ℝ) (φ : ℕ → ℤ → Ω → ℝ) (ε y : ℤ → Ω → ℝ)
      (φ₀ σSq : ℝ) (s t : ℤ),
      s < t ∧
      (∀ m ∈ Finset.Icc 1 p, ∀ r : ℤ, Measurable[mΩ] (φ m r)) ∧
      (∀ r : ℤ, Measurable[mΩ] (ε r)) ∧
      (∀ m ∈ Finset.Icc 1 p, Measurable[mΩ] (y (s + 1 - (m : ℤ)))) ∧
      (∀ u v : ℤ, MemLp (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) u v) 2 μ) ∧
      IsInnovationProcess ε (fun _ ↦ σSq) μ ∧
      SolvesDSARCoeffs p pm β₀ β e φ μ ∧
      SolvesTVARMA p 0 φ (fun _ _ _ ↦ 0) (fun _ _ ↦ φ₀) ε y μ ∧
      (∀ m ∈ Finset.Icc 1 p,
        Integrable (fun ω ↦ fundamentalSol p (fun j u ↦ φ j u ω) m t s) μ) ∧
      (∀ m ∈ Finset.Icc 1 p, MemLp
        (fun ω ↦ fundamentalSol p (fun j u ↦ φ j u ω) m t s * y (s + 1 - (m : ℤ)) ω) 2 μ) ∧
      Indep (futureEpsSigmaAlgebra ε s)
        (dsarObsSigmaAlgebra p pm y φ s ⊔ coeffSigmaAlgebra p φ) μ ∧
      φ₀ ≠ 0 ∧
      ¬ (Var[y t; μ | dsarObsSigmaAlgebra p pm y φ s] =ᵐ[μ] fun ω ↦
        let mKs := dsarObsSigmaAlgebra p pm y φ s
        φ₀ ^ 2 * ∑ r ∈ Finset.Icc (s + 1) t,
          Var[fun ω' ↦ principalDet p (fun j u ↦ φ j u ω') t r; μ | mKs] ω +
        σSq * ∑ r ∈ Finset.Icc (s + 1) t,
          μ[fun ω' ↦ (principalDet p (fun j u ↦ φ j u ω') t r) ^ 2 | mKs] ω +
        ∑ m ∈ Finset.Icc 1 p,
          Var[fun ω' ↦ fundamentalSol p (fun j u ↦ φ j u ω') m t s; μ | mKs] ω *
            (y (s + 1 - (m : ℤ)) ω) ^ 2) := by
  obtain ⟨hε, hεm⟩ := dsarEps_props
  obtain ⟨hφm, hφL2, hξL2, hL2, hind, _, hprops⟩ := causal_arOne_props (φ := dsarExPhi)
    (ρ := 2 / 63) (by norm_num) (by norm_num) dsarExPhi_props.1 dsarExPhi_props.2.1
    dsarExPhi_props.2.2.2.1
  have hsol := solvesDSARCoeffs_arOne dsarExPhi_props.2.2.2.2
  let μ := dsarProbMeasure
  let y : ℤ → dsarSampleSpace → ℝ := dsArWoldProcess 1 dsarExPhi 1 dsarEps μ
  have hy_sol : SolvesTVARMA 1 0 dsarExPhi (fun _ _ _ ↦ 0) (fun _ _ ↦ 1) dsarEps y μ :=
    theorem_dsar_wold_repr hξL2 hε hind (fun m hm r ↦ (hφL2 m hm r).1) hL2 1
  have hym : ∀ r : ℤ, Measurable (y r) := fun r ↦
    (Lp.stronglyMeasurable (dsArWoldLp 1 dsarExPhi 1 dsarEps μ r)).measurable
  have hfund_int : ∀ m ∈ Finset.Icc 1 1,
      Integrable (fun ω ↦ fundamentalSol 1 (fun j u ↦ dsarExPhi j u ω) m 2 0) μ := fun m hm ↦ by
    obtain rfl : m = 1 := by simp only [Finset.mem_Icc] at hm; omega
    exact integrable_fundamentalSol_arOne_of_bound (by norm_num) (by norm_num)
      (hφm 1 (by simp)) dsarExPhi_props.2.2.2.1 2 0
  obtain ⟨hy0_ae, hy0_m, _, hHy_L2, hindFut⟩ := hprops 1 0
  refine ⟨dsarSampleSpace, inferInstance, μ, inferInstance, 1, fun _ ↦ 1, fun _ ↦ 1 / 64,
    fun _ _ ↦ 1 / 64, fun _ ↦ dsarExShock, dsarExPhi, dsarEps, y, 1, 1, 0, 2, by omega,
    hφm, hεm, fun _ _ ↦ hym _, hξL2, hε, hsol, hy_sol, hfund_int, hHy_L2 2, hindFut,
    one_ne_zero, ?_⟩
  intro hcontra
  have hcond := (prop_dsar_cond_pred_obs (pm := fun _ ↦ 1) (φ := dsarExPhi) (φ₀ := 1)
    (ε := dsarEps) (y := y) (σSq := 1) (s := 0) (t := 2) (by omega)
    hφm hεm (fun _ _ ↦ hym _) hξL2 hε hy_sol hfund_int (hHy_L2 2) hindFut).2.2.2
  let mKs := dsarObsSigmaAlgebra 1 (fun _ ↦ 1) y dsarExPhi 0
  have hmKs : mKs ≤ (MeasurableSpace.pi : MeasurableSpace dsarSampleSpace) :=
    dsarObsSigmaAlgebra_le (fun _ _ ↦ hym _) hφm
  let A₁ : dsarSampleSpace → ℝ := dsarExPhi 1 2
  let A₂ (ω : dsarSampleSpace) : ℝ := dsarExPhi 1 2 ω * dsarExPhi 1 1 ω
  have hIcc12 : Finset.Icc ((0 : ℤ) + 1) 2 = ({1, 2} : Finset ℤ) := by decide
  have hξ21 : ∀ ω, principalDet 1 (fun j u ↦ dsarExPhi j u ω) 2 1 = A₁ ω := fun ω ↦ by
    rw [principalDet_arOne _ (by omega)]; simp [A₁]
  have hξ22 : ∀ ω, principalDet 1 (fun j u ↦ dsarExPhi j u ω) 2 2 = 1 := fun ω ↦
    principalDet_self 1 _ 2
  have hfund20 : ∀ ω, fundamentalSol 1 (fun j u ↦ dsarExPhi j u ω) 1 2 0 = A₂ ω := fun ω ↦ by
    simp only [fundamentalSol_def, show ¬ (2 : ℤ) ≤ 0 by omega, ↓reduceIte,
      show 1 + 1 - 1 = 1 from rfl, Finset.Icc_self, Finset.sum_singleton,
      Nat.sub_self, zero_add, Nat.cast_one, hξ21 ω]
    dsimp only [A₁, A₂]; ring
  have hA1_L2 : MemLp A₁ 2 μ := (hφL2 1 (by simp) 2).1
  have hA2_L2 : MemLp A₂ 2 μ := (hξL2 2 0).ae_eq <| ae_of_all _ fun ω ↦ by
    rw [principalDet_arOne _ (by omega),
      show Finset.Icc ((0 : ℤ) + 1) 2 = ({1, 2} : Finset ℤ) by decide,
      Finset.prod_pair (by decide)]
    dsimp only [A₂]; ring
  have hy0m : Measurable[mKs] (y 0) := by
    simpa only [Nat.cast_one, add_sub_cancel_right] using
      measurable_obs_y (p := 1) (pm := fun _ ↦ 1) (y := y) (φ := dsarExPhi) (s := 0) (m := 1)
        (by simp)
  have hy0_mKs : AEStronglyMeasurable[mKs] (y 0) μ := hy0m.stronglyMeasurable.aestronglyMeasurable
  have hA2y_L2 : MemLp (fun ω ↦ A₂ ω * y 0 ω) 2 μ :=
    (hHy_L2 2 1 (by simp)).ae_eq <| ae_of_all _ fun ω ↦ by
      simp only [Nat.cast_one, add_sub_cancel_right, hfund20 ω]; rfl
  have hlin : (fun ω' ↦ 1 * ∑ r ∈ Finset.Icc ((0 : ℤ) + 1) 2,
        principalDet 1 (fun j u ↦ dsarExPhi j u ω') 2 r +
      ∑ m ∈ Finset.Icc 1 1, fundamentalSol 1 (fun j u ↦ dsarExPhi j u ω') m 2 0 *
        y (0 + 1 - (m : ℤ)) ω') = (fun _ ↦ (1 : ℝ)) + (A₁ + (fun ω' ↦ A₂ ω' * y 0 ω')) := by
    ext ω'
    rw [hIcc12, Finset.sum_pair (by decide), hξ21 ω', hξ22 ω', Finset.Icc_self,
      Finset.sum_singleton, hfund20 ω', Nat.cast_one, add_sub_cancel_right]
    simp only [Pi.add_apply]; ring
  have hsum_v1 : ∀ ω, (∑ r ∈ Finset.Icc ((0 : ℤ) + 1) 2,
      Var[fun ω' ↦ principalDet 1 (fun j u ↦ dsarExPhi j u ω') 2 r; μ | mKs] ω) =
      Var[A₁; μ | mKs] ω := fun ω ↦ by
    rw [hIcc12, Finset.sum_pair (by decide),
      show (fun ω' ↦ principalDet 1 (fun j u ↦ dsarExPhi j u ω') 2 1) = A₁ from funext hξ21,
      show (fun ω' ↦ principalDet 1 (fun j u ↦ dsarExPhi j u ω') 2 2) = fun _ ↦ (1 : ℝ) from
        funext hξ22, condVar_const hmKs, Pi.zero_apply, add_zero]
  have hsum_fund : ∀ ω, (∑ m ∈ Finset.Icc 1 1,
      Var[fun ω' ↦ fundamentalSol 1 (fun j u ↦ dsarExPhi j u ω') m 2 0; μ | mKs] ω *
        (y (0 + 1 - (m : ℤ)) ω) ^ 2) = Var[A₂; μ | mKs] ω * (y 0 ω) ^ 2 := fun ω ↦ by
    rw [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, add_sub_cancel_right,
      show (fun ω' ↦ fundamentalSol 1 (fun j u ↦ dsarExPhi j u ω') 1 2 0) = A₂ from
        funext hfund20]
  have hzero : (fun ω ↦ cov[A₁, A₂; μ | mKs] ω * y 0 ω) =ᵐ[μ] 0 := by
    dsimp only at hcond hcontra; rw [hlin] at hcond
    filter_upwards [hcond, hcontra,
      condVar_add_ae (m := mKs) (memLp_const (1 : ℝ)) (hA1_L2.add hA2y_L2),
      condVar_add_ae (m := mKs) hA1_L2 hA2y_L2,
      condVar_mul_aestronglyMeasurable_right_ex (mΩ := MeasurableSpace.pi) (mFs := mKs) hA2_L2
        hA2y_L2 hy0_mKs,
      condCov_mul_aestronglyMeasurable_right_ex (mΩ := MeasurableSpace.pi) hmKs hA1_L2 hA2_L2
        hA2y_L2 hy0_mKs] with ω hc1 hc2 hv1 hv2 hvm hcm
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, condVar_const hmKs,
      condCov_const_left hmKs, Pi.zero_apply, zero_add, mul_zero] at hv1 hv2 ⊢
    change _ = _ at hc2
    rw [hsum_v1 ω, hsum_fund ω, hc1, hv1, hv2, hvm, hcm] at hc2
    linarith
  let c₁ (ω : dsarSampleSpace) : ℝ := 1 / 64 + (1 / 64) * dsarExPhi 1 0 ω
  let c₂ (ω : dsarSampleSpace) : ℝ := 1 / 64 + (1 / 64) * c₁ ω
  let V (ω : dsarSampleSpace) : ℝ := dsarExShock 1 ω
  let W (ω : dsarSampleSpace) : ℝ := dsarExShock 2 ω
  let U (ω : dsarSampleSpace) : ℝ := (1 / 64) * V ω + W ω
  have hφ0_mKs : Measurable[mKs] (dsarExPhi 1 0) := by
    simpa only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, zero_add, Nat.cast_zero, sub_zero] using
      measurable_obs_phi (p := 1) (pm := fun _ ↦ 1) (y := y) (φ := dsarExPhi) 0 0 0
  have hc1_mKs : Measurable[mKs] c₁ := measurable_const.add (hφ0_mKs.const_mul _)
  have hc2_mKs : Measurable[mKs] c₂ := measurable_const.add (hc1_mKs.const_mul _)
  have hc1_bnd : ∀ ω, 1 / 64 ≤ c₁ ω ∧ c₁ ω ≤ 1 := fun ω ↦ by
    obtain ⟨h0, h2⟩ := dsarExPhi_props.2.2.1 0 ω
    dsimp only [c₁]; constructor <;> linarith
  have hc2_bnd : ∀ ω, 1 / 64 ≤ c₂ ω ∧ c₂ ω ≤ 1 := fun ω ↦ by
    obtain ⟨h0, h2⟩ := hc1_bnd ω
    dsimp only [c₂]; constructor <;> linarith
  have hc1_L2 : MemLp c₁ 2 μ :=
    (norm_toLpOrZero_le_of_bound (hc1_mKs.mono hmKs le_rfl).stronglyMeasurable.aestronglyMeasurable
      zero_le_one fun ω ↦ abs_le.mpr ⟨by linarith [(hc1_bnd ω).1], (hc1_bnd ω).2⟩).1
  have hc2_L2 : MemLp c₂ 2 μ :=
    (norm_toLpOrZero_le_of_bound (hc2_mKs.mono hmKs le_rfl).stronglyMeasurable.aestronglyMeasurable
      zero_le_one fun ω ↦ abs_le.mpr ⟨by linarith [(hc2_bnd ω).1], (hc2_bnd ω).2⟩).1
  have hV_L2 : MemLp V 2 μ := isInnovationProcess_dsarExShock.memLp 1
  have hW_L2 : MemLp W 2 μ := isInnovationProcess_dsarExShock.memLp 2
  have hU_L2 : MemLp U 2 μ := (hV_L2.const_mul _).add hW_L2
  have hφ1_eq : ∀ ω, dsarExPhi 1 1 ω = c₁ ω + V ω := fun ω ↦ by
    rw [dsarExPhi_props.2.2.2.2 1 ω]; rfl
  have hA1_eq : ∀ ω, A₁ ω = c₂ ω + U ω := fun ω ↦ by
    dsimp only [A₁]
    rw [dsarExPhi_props.2.2.2.2 2 ω, show (2 - 1 : ℤ) = 1 from rfl, hφ1_eq ω]
    dsimp only [c₂, U, V, W]; ring
  let g_fut (ω : dsarSampleSpace) : Bool × Bool := (ω (false, 1), ω (false, 2))
  let mFut : MeasurableSpace dsarSampleSpace := MeasurableSpace.comap g_fut inferInstance
  have hmFut : mFut ≤ (MeasurableSpace.pi : MeasurableSpace dsarSampleSpace) :=
    ((measurable_pi_apply (false, (1 : ℤ))).prodMk
      (measurable_pi_apply (false, (2 : ℤ)))).comap_le
  have hindFutKs : Indep mFut mKs μ := by
    let Y_obs (ω : dsarSampleSpace) (m : Fin 1) : ℝ := y (0 + 1 - ((m : ℕ) + 1 : ℤ)) ω
    let Y_pt (ω : dsarSampleSpace) (m : Fin 1) : ℝ :=
      arOnePointwiseWold dsarExPhi 1 (0 + 1 - ((m : ℕ) + 1 : ℤ)) ω
    let Φ_lag (ω : dsarSampleSpace) (m : Fin 1) (l : Fin 1) : ℝ :=
      dsarExPhi ((m : ℕ) + 1) (0 - (l : ℤ)) ω
    change Indep mFut (MeasurableSpace.comap Y_obs inferInstance ⊔
      MeasurableSpace.comap Φ_lag inferInstance) μ
    rw [← MeasurableSpace.comap_prodMk Y_obs Φ_lag, ← IndepFun_iff_Indep]
    have hif_pt : IndepFun g_fut (fun ω ↦ (Y_pt ω, Φ_lag ω)) μ := by
      rw [IndepFun_iff_Indep]
      let S1 : Set (Bool × ℤ) := {(false, 1), (false, 2)}
      let S2 : Set (Bool × ℤ) := {j | j.2 ≤ 0}
      refine indep_of_indep_of_le (indep_biSup_dsarCoordSigma (S := S1) (T := S2)
        (Set.disjoint_left.mpr fun j hj1 hj2 ↦ by
          rcases hj1 with rfl | rfl <;> (simp only [S2, Set.mem_ofPred_eq] at hj2; omega))) ?_ ?_
      · exact ((measurable_coord_of_mem (S := S1) (by simp [S1])).prodMk
          (measurable_coord_of_mem (S := S1) (by simp [S1]))).comap_le
      · exact ((measurable_eval_pi fun m : Fin 1 ↦ by
            obtain rfl := Subsingleton.elim m 0; simpa [Y_pt, S2] using hy0_m).prodMk
          (measurable_eval_pi fun m : Fin 1 ↦ measurable_eval_pi fun l : Fin 1 ↦ by
            obtain rfl := Subsingleton.elim m 0; obtain rfl := Subsingleton.elim l 0
            simpa [Φ_lag] using (dsarExPhi_props.1 0).mono
              (biSup_mono fun j hj ↦ hj.2) le_rfl)).comap_le
    exact hif_pt.congr EventuallyEq.rfl (hy0_ae.symm.mono fun ω hω ↦ congrArg (·, Φ_lag ω)
      (by ext m; obtain rfl := Subsingleton.elim m 0; simpa [Y_pt, Y_obs] using hω))
  have hmFut_comp : ∀ F : Bool × Bool → ℝ, StronglyMeasurable[mFut] (F ∘ g_fut) := fun F ↦
    ((Measurable.of_discrete (f := F)).comp (comap_measurable g_fut)).stronglyMeasurable
  let v_fn (b : Bool × Bool) : ℝ := if b.1 then 1 / 64 else -(1 / 64)
  let w_fn (b : Bool × Bool) : ℝ := if b.2 then 1 / 64 else -(1 / 64)
  let u_fn (b : Bool × Bool) : ℝ := (1 / 64) * v_fn b + w_fn b
  have hU_comp : U = u_fn ∘ g_fut := rfl
  have hUV_comp : (fun ω ↦ U ω * V ω) = (fun b ↦ u_fn b * v_fn b) ∘ g_fut := rfl
  have hU2_comp : (fun ω ↦ U ω ^ 2) = (fun b ↦ u_fn b ^ 2) ∘ g_fut := rfl
  have hU2V_comp : (fun ω ↦ U ω ^ 2 * V ω) = (fun b ↦ u_fn b ^ 2 * v_fn b) ∘ g_fut := rfl
  have hV_int : ∫ ω, V ω ∂μ = 0 := isInnovationProcess_dsarExShock.integral_eq_zero 1
  have hW_int : ∫ ω, W ω ∂μ = 0 := isInnovationProcess_dsarExShock.integral_eq_zero 2
  have hVW_indep : IndepFun V W μ := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le (iIndep_dsarCoordSigma.indep (by decide : (false, (1 : ℤ)) ≠
      (false, (2 : ℤ))))
      ((Measurable.of_discrete (f := fun x : Bool ↦ if x then (1 / 64 : ℝ) else -(1 / 64))).comp
        (comap_measurable (fun ω : dsarSampleSpace ↦ ω (false, (1 : ℤ))))).comap_le
      ((Measurable.of_discrete (f := fun x : Bool ↦ if x then (1 / 64 : ℝ) else -(1 / 64))).comp
        (comap_measurable (fun ω : dsarSampleSpace ↦ ω (false, (2 : ℤ))))).comap_le
  have hVW_int : ∫ ω, V ω * W ω ∂μ = 0 := by
    rw [hVW_indep.integral_fun_mul_eq_mul_integral hV_L2.aestronglyMeasurable
      hW_L2.aestronglyMeasurable, hV_int, zero_mul]
  have hU_int : ∫ ω, U ω ∂μ = 0 := by
    dsimp only [U]
    rw [integral_add ((hV_L2.integrable one_le_two).const_mul _) (hW_L2.integrable one_le_two),
      integral_const_mul, hV_int, hW_int, mul_zero, add_zero]
  have hUV_int : ∫ ω, U ω * V ω ∂μ = 1 / (64 * 4096) := by
    simp_rw [show ∀ ω, U ω * V ω = (1 / (64 * 4096) : ℝ) + V ω * W ω from fun ω ↦ by
      have hV2 := dsarExShock_sq 1 ω; dsimp only [U]; linear_combination (1 / 64 : ℝ) * hV2]
    have hVW_int' : Integrable (fun ω ↦ V ω * W ω) μ := hV_L2.integrable_mul hW_L2
    rw [integral_add (integrable_const _) hVW_int',
      integral_const, probReal_univ, smul_eq_mul, one_mul, hVW_int, add_zero]
  have hU2_int : ∫ ω, U ω ^ 2 ∂μ = ((1 / 64 : ℝ) ^ 2 + 1) / 4096 := by
    simp_rw [show ∀ ω, U ω ^ 2 = ((1 / 64 : ℝ) ^ 2 + 1) / 4096 + (1 / 32) * (V ω * W ω) from
      fun ω ↦ by
        have hV2 := dsarExShock_sq 1 ω; have hW2 := dsarExShock_sq 2 ω
        dsimp only [U]; linear_combination (1 / 64 : ℝ) ^ 2 * hV2 + hW2]
    have hVW_int' : Integrable (fun ω ↦ (1 / 32 : ℝ) * (V ω * W ω)) μ :=
      (hV_L2.integrable_mul hW_L2).const_mul _
    rw [integral_add (integrable_const _) hVW_int',
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul, hVW_int]; ring
  have hU2V_int : ∫ ω, U ω ^ 2 * V ω ∂μ = 0 := by
    simp_rw [show ∀ ω, U ω ^ 2 * V ω =
        ((1 / 64 : ℝ) ^ 2 / 4096 + 1 / 4096) * V ω + (1 / 32 / 4096) * W ω from fun ω ↦ by
      have hV2 := dsarExShock_sq 1 ω; have hW2 := dsarExShock_sq 2 ω; dsimp only [U]
      linear_combination ((1 / 64 : ℝ) ^ 2 * V ω + (1 / 32) * W ω) * hV2 + V ω * hW2]
    rw [integral_add ((hV_L2.integrable one_le_two).const_mul _)
        ((hW_L2.integrable one_le_two).const_mul _),
      integral_const_mul, integral_const_mul, hV_int, hW_int]; ring
  have hU_ce : μ[U | mKs] =ᵐ[μ] 0 :=
    (condExp_indep_eq hmFut hmKs (hU_comp.symm ▸ hmFut_comp u_fn) hindFutKs).mono
      fun _ hω ↦ hω.trans hU_int
  have hUV_ce : μ[fun ω ↦ U ω * V ω | mKs] =ᵐ[μ] fun _ ↦ 1 / (64 * 4096) :=
    (condExp_indep_eq hmFut hmKs (hUV_comp.symm ▸ hmFut_comp (fun b ↦ u_fn b * v_fn b))
      hindFutKs).mono fun _ hω ↦ hω.trans hUV_int
  have hU2_ce : μ[fun ω ↦ U ω ^ 2 | mKs] =ᵐ[μ] fun _ ↦ ((1 / 64 : ℝ) ^ 2 + 1) / 4096 :=
    (condExp_indep_eq hmFut hmKs (hU2_comp.symm ▸ hmFut_comp (fun b ↦ u_fn b ^ 2))
      hindFutKs).mono fun _ hω ↦ hω.trans hU2_int
  have hU2V_ce : μ[fun ω ↦ U ω ^ 2 * V ω | mKs] =ᵐ[μ] 0 :=
    (condExp_indep_eq hmFut hmKs (hU2V_comp.symm ▸ hmFut_comp (fun b ↦ u_fn b ^ 2 * v_fn b))
      hindFutKs).mono fun _ hω ↦ hω.trans hU2V_int
  have hcov_U : cov[A₁, A₂; μ | mKs] =ᵐ[μ] μ[U * A₂ | mKs] := by
    have hA1_add : A₁ = U + c₂ := funext fun ω ↦ (hA1_eq ω).trans (add_comm _ _)
    have h1 : cov[U + c₂, A₂; μ | mKs] =ᵐ[μ] cov[U, A₂; μ | mKs] :=
      condCov_add_stronglyMeasurable_left (hm := hmKs) (hU_L2.integrable one_le_two)
        hc2_mKs.stronglyMeasurable (hc2_L2.integrable one_le_two)
    filter_upwards [h1, condCov_ae_eq_condExp_mul_sub_mul_condExp hmKs hU_L2 hA2_L2, hU_ce]
      with ω hc hce hu
    rw [hA1_add]; simp only [Pi.sub_apply, Pi.mul_apply, Pi.zero_apply] at hc hce hu ⊢
    rw [hc, hce, hu, zero_mul, sub_zero]
  have hUA2_eq : U * A₂ =
      (fun ω ↦ (c₂ ω * c₁ ω) * U ω) + (fun ω ↦ c₂ ω * (U ω * V ω)) +
      (fun ω ↦ c₁ ω * (U ω ^ 2)) + (fun ω ↦ U ω ^ 2 * V ω) := by
    ext ω; dsimp only [Pi.mul_apply, Pi.add_apply]
    rw [show A₂ ω = A₁ ω * dsarExPhi 1 1 ω from rfl, hA1_eq ω, hφ1_eq ω]; ring
  have hU_bnd : ∀ ω, |U ω| ≤ 1 := fun ω ↦
    (abs_add_le ((1 / 64 : ℝ) * V ω) (W ω)).trans (by
      dsimp only [V, W, dsarExShock]
      rw [abs_mul, abs_of_nonneg (by norm_num),
        abs_dsarScaledRademacher (by norm_num) false 1 ω,
        abs_dsarScaledRademacher (by norm_num) false 2 ω]
      norm_num)
  have hUV_L2 : MemLp (fun ω ↦ U ω * V ω) 2 μ :=
    MemLp.of_bound (hU_L2.aestronglyMeasurable.mul hV_L2.aestronglyMeasurable) 1
      (ae_of_all _ fun ω ↦ by
        dsimp only [V, dsarExShock]
        rw [Real.norm_eq_abs, abs_mul, abs_dsarScaledRademacher (by norm_num) false 1 ω]
        nlinarith [hU_bnd ω, abs_nonneg (U ω)])
  have hU2_L2 : MemLp (fun ω ↦ U ω ^ 2) 2 μ :=
    MemLp.of_bound (hU_L2.aestronglyMeasurable.pow 2) 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_pow]; nlinarith [hU_bnd ω, abs_nonneg (U ω)])
  have hU2V_int' : Integrable (fun ω ↦ U ω ^ 2 * V ω) μ := hU2_L2.integrable_mul hV_L2
  have hc21_int : Integrable (fun ω ↦ c₂ ω * c₁ ω * U ω) μ :=
    (MemLp.of_bound (p := 2) (hc2_L2.aestronglyMeasurable.mul hc1_L2.aestronglyMeasurable) 1
      (ae_of_all _ fun ω ↦ by
        obtain ⟨h1a, h1b⟩ := hc1_bnd ω; obtain ⟨h2a, h2b⟩ := hc2_bnd ω
        rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul, abs_of_nonneg (by linarith),
          abs_of_nonneg (by linarith)]
        nlinarith)).integrable_mul hU_L2
  have hc2UV_int : Integrable (fun ω ↦ c₂ ω * (U ω * V ω)) μ := hc2_L2.integrable_mul hUV_L2
  have hc1U2_int : Integrable (fun ω ↦ c₁ ω * (U ω ^ 2)) μ := hc1_L2.integrable_mul hU2_L2
  have hcov_lb : ∀ᵐ ω ∂μ, (1 / (64 * 64 * 4096) : ℝ) ≤ cov[A₁, A₂; μ | mKs] ω := by
    filter_upwards [hcov_U,
      condExp_congr_ae (m := mKs) (ae_of_all _ (congrFun hUA2_eq)),
      condExp_add ((hc21_int.add hc2UV_int).add hc1U2_int) hU2V_int' mKs,
      condExp_add (hc21_int.add hc2UV_int) hc1U2_int mKs,
      condExp_add hc21_int hc2UV_int mKs,
      condExp_mul_of_stronglyMeasurable_left (hc2_mKs.mul hc1_mKs).stronglyMeasurable hc21_int
        (hU_L2.integrable one_le_two),
      condExp_mul_of_stronglyMeasurable_left hc2_mKs.stronglyMeasurable hc2UV_int
        (hUV_L2.integrable one_le_two),
      condExp_mul_of_stronglyMeasurable_left hc1_mKs.stronglyMeasurable hc1U2_int
        (hU2_L2.integrable one_le_two),
      hU_ce, hUV_ce, hU2_ce, hU2V_ce]
      with ω hc hca ha1 ha2 ha3 hm1 hm2 hm3 hu huv hu2 hu2v
    simp only [Pi.add_apply, Pi.mul_apply] at hc hca ha1 ha2 ha3 hm1 hm2 hm3
    simp only [Pi.zero_apply] at hu huv hu2 hu2v ⊢
    change μ[fun ω' ↦ c₂ ω' * c₁ ω' * U ω' | mKs] ω = _ at hm1
    change μ[fun ω' ↦ c₂ ω' * (U ω' * V ω') | mKs] ω = _ at hm2
    change μ[fun ω' ↦ c₁ ω' * U ω' ^ 2 | mKs] ω = _ at hm3
    rw [hc, hca, ha1, ha2, ha3, hm1, hm2, hm3, hu, huv, hu2, hu2v]
    nlinarith [(hc1_bnd ω).1, (hc2_bnd ω).1]
  let E : Set dsarSampleSpace := {ω | ω (true, (0 : ℤ)) = true}
  have hE_pos : μ E ≠ 0 := by
    have hm_eval : Measurable[MeasurableSpace.pi]
        (fun ω : dsarSampleSpace ↦ ω (true, (0 : ℤ))) :=
      measurable_pi_apply (true, (0 : ℤ))
    have hE_eq : μ E = fairCoinMeasure {true} := by
      rw [← Measure.infinitePi_map_eval (fun _ : Bool × ℤ ↦ fairCoinMeasure) (true, (0 : ℤ)),
        Measure.map_apply hm_eval (MeasurableSet.singleton true)]; rfl
    rw [hE_eq, fairCoinMeasure, smul_apply, add_apply,
      Measure.dirac_apply' _ (MeasurableSet.singleton true),
      Measure.dirac_apply' _ (MeasurableSet.singleton true)]; norm_num
  have hwold_lb : ∀ ω ∈ E, (118 / 61 : ℝ) ≤ arOnePointwiseWold dsarExPhi 1 0 ω := fun ω hω ↦ by
    let f (n : ℕ) : ℝ :=
      principalDet 1 (fun m r ↦ dsarExPhi m r ω) 0 (0 - (n : ℤ)) * (1 + dsarEps (0 - (n : ℤ)) ω)
    have hf_bnd : ∀ n : ℕ, |f n| ≤ 2 * (2 / 63 : ℝ) ^ n := fun n ↦ by
      dsimp only [f]; rw [abs_mul, mul_comm (2 : ℝ)]
      have hξn : |principalDet 1 (fun m r ↦ dsarExPhi m r ω) 0 (0 - (n : ℤ))| ≤
          (2 / 63 : ℝ) ^ n := by
        rw [principalDet_arOne _ (by omega), Finset.abs_prod]
        exact ((Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun r _ ↦
          dsarExPhi_props.2.2.2.1 r ω).trans_eq (Finset.prod_const (2 / 63 : ℝ))).trans_eq
          (by rw [Int.card_Icc]; congr 1; omega)
      have hεn : |1 + dsarEps (0 - (n : ℤ)) ω| ≤ 2 :=
        (abs_add_le _ _).trans (by
          rw [abs_one, dsarEps, abs_dsarScaledRademacher zero_le_one]; norm_num)
      exact mul_le_mul hξn hεn (abs_nonneg _) (by positivity)
    have hsum : Summable f := Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (r := (2 / 63 : ℝ)) (by norm_num) (by norm_num)).mul_left 2)
      fun n ↦ by simpa only [Real.norm_eq_abs, mul_comm (2 : ℝ)] using hf_bnd n
    have hf0 : f 0 = 2 := by
      have hbt : ω (true, (0 : ℤ)) = true := hω
      simp [f, principalDet_self, dsarEps, dsarScaledRademacher, hbt]; norm_num
    have htail : |∑' k : ℕ, f (k + 1)| ≤ 4 / 61 := by
      have hg : Summable (fun k : ℕ ↦ (4 / 63 : ℝ) * (2 / 63 : ℝ) ^ k) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      rw [← Real.norm_eq_abs]
      refine (norm_tsum_le_tsum_norm ((summable_nat_add_iff 1).mpr hsum).norm).trans
        ((Summable.tsum_le_tsum (fun k ↦ by
          rw [Real.norm_eq_abs]
          exact (hf_bnd (k + 1)).trans_eq (by rw [pow_succ']; ring))
          ((summable_nat_add_iff 1).mpr hsum).norm hg).trans_eq ?_)
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    have hsplit_w : arOnePointwiseWold dsarExPhi 1 0 ω = 2 + ∑' k : ℕ, f (k + 1) := by
      dsimp only [arOnePointwiseWold]; rw [hsum.tsum_eq_zero_add, hf0]
    linarith [(abs_le.mp htail).1]
  have hnotE : ∀ᵐ ω ∂μ, ω ∉ E :=
    (hcov_lb.and (hzero.and hy0_ae)).mono fun ω ⟨h1, h2, h3⟩ hωE ↦ by
      have h4 := hwold_lb ω hωE; simp only [Pi.zero_apply] at h2
      dsimp only [y, μ] at h2; rw [h3] at h2; nlinarith
  exact hE_pos (by convert ae_iff.mp hnotE using 2; ext ω; simp)

private lemma dsarExPhi_var_pos (r : ℤ) : 0 < Var[dsarExPhi 1 r; dsarProbMeasure] := by
  let μ := dsarProbMeasure
  let f (ω : dsarSampleSpace) : ℝ := 1 / 64 + (1 / 64) * dsarExPhi 1 (r - 1) ω
  have hfg : IndepFun f (dsarExShock r) μ := by
    rw [IndepFun_iff_Indep]
    refine indep_of_indep_of_le (indep_biSup_dsarCoordSigma
      (S := {j : Bool × ℤ | j.1 = false ∧ j.2 ≤ r - 1}) (T := {(false, r)})
      (Set.disjoint_right.mpr fun j hj1 hj2 ↦ by
        simp only [Set.mem_singleton_iff] at hj1; subst hj1
        simp only [Set.mem_ofPred_eq] at hj2; omega))
      (measurable_const.add ((dsarExPhi_props.1 (r - 1)).const_mul _)).comap_le
      (measurable_dsarScaledRademacher_of_mem (1 / 64) (Set.mem_singleton (false, r))).comap_le
  have hm_prev : Measurable (dsarExPhi 1 (r - 1)) :=
    (dsarExPhi_props.1 (r - 1)).mono (biSup_dsarCoordSigma_le _) le_rfl
  have hfL2 : MemLp f 2 μ :=
    (memLp_const (1 / 64 : ℝ)).add ((norm_toLpOrZero_le_of_bound
      hm_prev.stronglyMeasurable.aestronglyMeasurable (by norm_num)
      (dsarExPhi_props.2.2.2.1 (r - 1))).1.const_mul _)
  have heL2 : MemLp (dsarExShock r) 2 μ := isInnovationProcess_dsarExShock.memLp r
  rw [show dsarExPhi 1 r = f + dsarExShock r from funext fun ω ↦ dsarExPhi_props.2.2.2.2 r ω,
    hfg.variance_add hfL2 heL2,
    show Var[dsarExShock r; μ] = (1 / 64 : ℝ) ^ 2 from
      isInnovationProcess_dsarExShock.variance_eq r]
  linarith [variance_nonneg f μ]

private lemma dsarRawHist_tail_trivial :
    let mRaw := fun s : ℤ ↦ ⨆ i ∈ {j : Bool × ℤ | j.2 ≤ s}, dsarCoordSigma i
    ∀ E : Set dsarSampleSpace, MeasurableSet[⨅ s : ℤ, mRaw s] E →
      dsarProbMeasure E = 0 ∨ dsarProbMeasure Eᶜ = 0 := by
  intro mRaw E hE
  let mTail : MeasurableSpace dsarSampleSpace := ⨅ s : ℤ, mRaw s
  let mFut : ℕ → MeasurableSpace dsarSampleSpace :=
    fun n ↦ ⨆ i ∈ {j : Bool × ℤ | -(n : ℤ) < j.2}, dsarCoordSigma i
  have hmTail_le : mTail ≤ MeasurableSpace.pi :=
    (iInf_le mRaw 0).trans (biSup_dsarCoordSigma_le _)
  have hind_n : ∀ n : ℕ, Indep (mFut n) mTail dsarProbMeasure := fun n ↦
    indep_of_indep_of_le
      (indep_biSup_dsarCoordSigma
        (S := {j : Bool × ℤ | -(n : ℤ) < j.2}) (T := {j : Bool × ℤ | j.2 ≤ -(n : ℤ)})
        (Set.disjoint_left.mpr fun j hj1 hj2 ↦ by
          simp only [Set.mem_ofPred_eq] at hj1 hj2; omega))
      le_rfl (iInf_le mRaw (-(n : ℤ)))
  have hmFut_mono : Monotone mFut := fun i j hij ↦ biSup_mono fun x hx ↦ by
    simp only [Set.mem_ofPred_eq] at hx ⊢; omega
  have hind_sup : Indep (⨆ n : ℕ, mFut n) mTail dsarProbMeasure :=
    indep_iSup_of_monotone hind_n (fun _ ↦ biSup_dsarCoordSigma_le _) hmTail_le hmFut_mono
  have hsup_eq : (⨆ n : ℕ, mFut n) = MeasurableSpace.pi := by
    refine le_antisymm (iSup_le fun _ ↦ biSup_dsarCoordSigma_le _) ?_
    change (⨆ i : Bool × ℤ, dsarCoordSigma i) ≤ ⨆ n : ℕ, mFut n
    refine iSup_le fun i ↦ ?_
    let n : ℕ := (-i.2 + 1).toNat
    have hi : i ∈ {j : Bool × ℤ | -(n : ℤ) < j.2} := by
      simp only [Set.mem_ofPred_eq, n]; omega
    exact (le_biSup dsarCoordSigma hi).trans (le_iSup mFut n)
  have hind_self : Indep mTail mTail dsarProbMeasure := by
    rw [hsup_eq] at hind_sup
    exact indep_of_indep_of_le hind_sup hmTail_le le_rfl
  have hmul : dsarProbMeasure E = dsarProbMeasure E * dsarProbMeasure E := by
    simpa only [Set.inter_self] using (Indep_iff _ _ _).mp hind_self E E hE hE
  have hne_top : dsarProbMeasure E ≠ ⊤ := measure_ne_top dsarProbMeasure E
  have hreal : (dsarProbMeasure E).toReal = (dsarProbMeasure E).toReal *
      (dsarProbMeasure E).toReal := by
    conv_lhs => rw [hmul]
    rw [ENNReal.toReal_mul]
  rcases mul_eq_zero.mp (by linarith :
      (dsarProbMeasure E).toReal * ((dsarProbMeasure E).toReal - 1) = 0) with h0 | h1
  · exact Or.inl ((ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right hne_top)
  · have he1 : dsarProbMeasure E = 1 := by
      rw [← ENNReal.ofReal_toReal hne_top, show (dsarProbMeasure E).toReal = 1 by linarith,
        ENNReal.ofReal_one]
    exact Or.inr ((prob_compl_eq_zero_iff (hmTail_le E hE)).mpr he1)

/-- Joint non-vacuity witness on `dsarSampleSpace` under `dsarProbMeasure` with `φ₀ = 1`, `σSq = 1`,
`p = 1`, `s = 0`, `t = 2`: the single genuinely autocorrelated DS-AR(1) process `dsarExPhi`
(`β₁ = 1/64 ≠ 0`) simultaneously satisfies all hypotheses and conclusions of `SolvesDSARCoeffs`,
`theorem_dsar_wold_repr`, `theorem_dsar_stationary_wold`, `prop_dsar_unconditional_moments`,
`prop_dsar_cond_pred_obs`, and `tendsto_dsar_opt_pred_and_cond_mse_atBot` (including $L^1$
conditional variance random variable convergence via Kolmogorov 0-1 remote-past triviality). -/
theorem dsar_joint_nonvacuity_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (p : ℕ) (pm : Fin p → ℕ) (β₀ : Fin p → ℝ) (β : Fin p → ℕ → ℝ)
      (e : Fin p → ℤ → Ω → ℝ) (φ : ℕ → ℤ → Ω → ℝ)
      (ε : ℤ → Ω → ℝ) (φ₀ σSq : ℝ) (s t : ℤ) (mHist : ℤ → MeasurableSpace Ω),
      let y := dsArWoldProcess p φ φ₀ ε μ
      let mKs := dsarObsSigmaAlgebra p pm y φ s
      let mFs := fun u : ℤ ↦ dsarObsSigmaAlgebra p pm y φ u
      s < t ∧ φ₀ ≠ 0 ∧ 0 < p ∧ (∀ m : Fin p, β m 1 ≠ 0) ∧
      IsInnovationProcess ε (fun _ ↦ σSq) μ ∧ (∀ r : ℤ, Measurable[mΩ] (ε r)) ∧
      (∀ r : ℤ, 0 < Var[φ 1 r; μ]) ∧ SolvesDSARCoeffs p pm β₀ β e φ μ ∧
      (∀ m ∈ Finset.Icc 1 p, ∀ r : ℤ, Measurable[mΩ] (φ m r) ∧ MemLp (φ m r) 2 μ) ∧
      (∀ u v : ℤ, MemLp (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) u v) 2 μ) ∧
      IndepFun (fun ω (m : Fin p) (r : ℤ) ↦ φ ((m : ℕ) + 1) r ω) (fun ω (r : ℤ) ↦ ε r ω) μ ∧
      HasL2AbsSummableStochGreen p φ μ ∧ IsStrictlyStationaryPair p φ ε μ ∧
      Summable (fun k : ℕ ↦ ‖toLpOrZero μ
        (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) ((k : ℤ) + 1) 1)‖) ∧
      (∀ m ∈ Finset.Icc 1 p, Measurable[mΩ] (y (s + 1 - (m : ℤ)))) ∧
      (∀ m ∈ Finset.Icc 1 p, Integrable (fun ω ↦ fundamentalSol p (fun j u ↦ φ j u ω) m t s) μ) ∧
      (∀ m ∈ Finset.Icc 1 p,
        MemLp (fun ω ↦ fundamentalSol p (fun j u ↦ φ j u ω) m t s * y (s + 1 - (m : ℤ)) ω) 2 μ) ∧
      Indep (futureEpsSigmaAlgebra ε s) (mKs ⊔ coeffSigmaAlgebra p φ) μ ∧
      Monotone mHist ∧ (∀ u : ℤ, mHist u ≤ mΩ) ∧ (∀ u : ℤ, mFs u ≤ mHist u) ∧
      (∀ E : Set Ω, MeasurableSet[⨅ u : ℤ, mHist u] E → μ E = 0 ∨ μ Eᶜ = 0) ∧
      (∀ u : ℤ, HasSum (fun n : ℕ ↦ toLpOrZero μ (fun ω ↦ principalDet p
        (fun m r ↦ φ m r ω) u (u - (n : ℤ)) * (φ₀ + ε (u - (n : ℤ)) ω)))
        (dsArWoldLp p φ φ₀ ε μ u)) ∧
      SolvesTVARMA p 0 φ (fun _ _ _ ↦ 0) (fun _ _ ↦ φ₀) ε y μ ∧
      IsStrictlyStationaryProcess y μ ∧
      Summable (fun k : ℕ ↦ ∫ ω, (principalDet p (fun m r ↦ φ m r ω) ((k : ℤ) + 1) 1) ^ 2 ∂μ) ∧
      Summable (fun k : ℕ ↦ |∫ ω, principalDet p (fun m r ↦ φ m r ω) ((k : ℤ) + 1) 1 ∂μ|) ∧
      (∫ ω, y t ω ∂μ =
        φ₀ * ∑' n : ℕ, ∫ ω, principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ)) ∂μ) ∧
      Tendsto (fun u : ℤ ↦ ∫ ω, principalDet p (fun m r ↦ φ m r ω) t u ∂μ) atBot (nhds 0) ∧
      (Var[y t; μ] = φ₀ ^ 2 * Var[(dsArDetUnitLp p φ μ t : Ω → ℝ); μ] +
        σSq * ∑' n : ℕ, ∫ ω, (principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ))) ^ 2 ∂μ) ∧
      0 < Var[y t; μ] ∧
      Tendsto (fun u : ℤ ↦ ∫ ω, (principalDet p (fun m r ↦ φ m r ω) t u) ^ 2 ∂μ) atBot (nhds 0) ∧
      μ[y t | mKs] =ᵐ[μ] (fun ω ↦
        (∑ m ∈ Finset.Icc 1 p,
          μ[fun ω' ↦ fundamentalSol p (fun j u ↦ φ j u ω') m t s | mKs] ω *
            y (s + 1 - (m : ℤ)) ω) +
        φ₀ * ∑ r ∈ Finset.Icc (s + 1) t,
          μ[fun ω' ↦ principalDet p (fun j u ↦ φ j u ω') t r | mKs] ω) ∧
      (fun ω ↦ y t ω - μ[y t | mKs] ω) =ᵐ[μ] (fun ω ↦
        φ₀ * (∑ r ∈ Finset.Icc (s + 1) t, (principalDet p (fun j u ↦ φ j u ω) t r -
          μ[fun ω' ↦ principalDet p (fun j u ↦ φ j u ω') t r | mKs] ω)) +
        (∑ r ∈ Finset.Icc (s + 1) t, principalDet p (fun j u ↦ φ j u ω) t r * ε r ω) +
        (∑ m ∈ Finset.Icc 1 p, (fundamentalSol p (fun j u ↦ φ j u ω) m t s -
          μ[fun ω' ↦ fundamentalSol p (fun j u ↦ φ j u ω') m t s | mKs] ω) *
            y (s + 1 - (m : ℤ)) ω)) ∧
      ∫ ω, (y t ω - μ[y t | mKs] ω) ∂μ = 0 ∧
      Var[y t; μ | mKs] =ᵐ[μ] (fun ω ↦
        Var[fun ω' ↦ φ₀ * (∑ r ∈ Finset.Icc (s + 1) t,
          principalDet p (fun j u ↦ φ j u ω') t r) + (∑ m ∈ Finset.Icc 1 p,
            fundamentalSol p (fun j u ↦ φ j u ω') m t s * y (s + 1 - (m : ℤ)) ω'); μ | mKs] ω +
        σSq * ∑ r ∈ Finset.Icc (s + 1) t,
          μ[fun ω' ↦ (principalDet p (fun j u ↦ φ j u ω') t r) ^ 2 | mKs] ω) ∧
      Tendsto (fun u : ℤ ↦ toLpOrZero μ (μ[y t | mFs u])) atBot
        (nhds (toLpOrZero μ (fun _ ↦ ∫ ω, y t ω ∂μ))) ∧
      Tendsto (fun u : ℤ ↦ ∫ ω, |Var[y t; μ | mFs u] ω - Var[y t; μ]| ∂μ) atBot (nhds 0) ∧
      Tendsto (fun u : ℤ ↦ ∫ ω, Var[y t; μ | mFs u] ω ∂μ) atBot (nhds Var[y t; μ]) := by
  let μ := dsarProbMeasure
  obtain ⟨hε, hεm⟩ := dsarEps_props
  obtain ⟨hφm, hφL2, hξL2, hL2, hind, hstat, hprops⟩ := causal_arOne_props (φ := dsarExPhi)
    (ρ := 2 / 63) (by norm_num) (by norm_num) dsarExPhi_props.1 dsarExPhi_props.2.1
    dsarExPhi_props.2.2.2.1
  let y := dsArWoldProcess 1 dsarExPhi 1 dsarEps μ
  let mRaw : ℤ → MeasurableSpace dsarSampleSpace :=
    fun u ↦ ⨆ i ∈ {j : Bool × ℤ | j.2 ≤ u}, dsarCoordSigma i
  let mHist : ℤ → MeasurableSpace dsarSampleSpace := fun u ↦ aeCompleteSigma (mRaw u) μ
  let mFs : ℤ → MeasurableSpace dsarSampleSpace :=
    fun u ↦ dsarObsSigmaAlgebra 1 (fun _ ↦ 1) y dsarExPhi u
  have hmRaw_mono : Monotone mRaw := fun a b hab ↦ biSup_mono fun _ hj ↦ hj.trans hab
  have hmRaw_le : ∀ u : ℤ, mRaw u ≤ MeasurableSpace.pi := fun u ↦ biSup_dsarCoordSigma_le _
  have hmHist_mono : Monotone mHist := fun _ _ hab ↦ aeCompleteSigma_mono (hmRaw_mono hab)
  have hmHist_le : ∀ u : ℤ, mHist u ≤ MeasurableSpace.pi := fun u ↦ aeCompleteSigma_le (mRaw u)
  have hym : ∀ r : ℤ, Measurable (y r) := fun r ↦
    (Lp.stronglyMeasurable (dsArWoldLp 1 dsarExPhi 1 dsarEps μ r)).measurable
  have hmFs_le : ∀ u : ℤ, mFs u ≤ mHist u := fun u ↦ by
    obtain ⟨hae_u, hm_u, _, _, _⟩ := hprops 1 u
    have hyu_m : Measurable[mHist u] (y u) :=
      measurable_aeCompleteSigma_of_ae_eq (hym u) hm_u hae_u
    have hφu_m : Measurable[mHist u] (dsarExPhi 1 u) :=
      (dsarExPhi_props.1 u).mono
        ((biSup_mono fun _ hj ↦ hj.2).trans (le_aeCompleteSigma (hmRaw_le u))) le_rfl
    rw [show mFs u = dsarObsSigmaAlgebra 1 (fun _ ↦ 1) y dsarExPhi u from rfl,
      dsarObsSigmaAlgebra_def]
    refine sup_le ?_ ?_
    · exact (measurable_eval_pi fun m : Fin 1 ↦ by
        obtain rfl := Subsingleton.elim m 0
        simpa using hyu_m).comap_le
    · exact (measurable_eval_pi fun m : Fin 1 ↦ measurable_eval_pi fun l : Fin 1 ↦ by
        obtain rfl := Subsingleton.elim m 0
        obtain rfl := Subsingleton.elim l 0
        simpa using hφu_m).comap_le
  have htriv : ∀ E : Set dsarSampleSpace, MeasurableSet[⨅ u : ℤ, mHist u] E →
      μ E = 0 ∨ μ Eᶜ = 0 :=
    trivial_iInf_aeCompleteSigma hmRaw_mono hmRaw_le dsarRawHist_tail_trivial
  have hfund_int : ∀ m ∈ Finset.Icc 1 1,
      Integrable (fun ω ↦ fundamentalSol 1 (fun j u ↦ dsarExPhi j u ω) m 2 0) μ := fun m hm ↦ by
    obtain rfl : m = 1 := by simp only [Finset.mem_Icc] at hm; omega
    exact integrable_fundamentalSol_arOne_of_bound (by norm_num) (by norm_num)
      (hφm 1 (by simp)) dsarExPhi_props.2.2.2.1 2 0
  obtain ⟨_, _, _, hHy_L2, hindFut⟩ := hprops 1 0
  have hbase : Summable (fun k : ℕ ↦ ‖toLpOrZero μ
      (fun ω ↦ principalDet 1 (fun m r ↦ dsarExPhi m r ω) ((k : ℤ) + 1) 1)‖) :=
    (hasL2AbsSummableStochGreen_iff_basepoint hφm (hstat.coeffs hφm hεm) hξL2).mp hL2
  have hstat_thm := theorem_dsar_stationary_wold hφm hεm hξL2 hε hind hstat
    (fun m hm r ↦ (hφL2 m hm r).1) 1
  obtain ⟨hhas, hwold, hstat_y⟩ := hstat_thm.1 hbase
  obtain ⟨hsq_base, habs_base⟩ := hstat_thm.2 (fun u ↦ (hhas u).summable)
  obtain ⟨hu_mean, hu_t1, hu_var, hu_pos, hu_t2⟩ :=
    prop_dsar_unconditional_moments hξL2 hε hind hL2 1 2
  obtain ⟨hc_pred, hc_err, hc_unb, hc_var⟩ := prop_dsar_cond_pred_obs (fun _ ↦ 1)
    (by omega : (0 : ℤ) < 2) hφm hεm (fun _ _ ↦ hym _) hξL2 hε hwold hfund_int (hHy_L2 2) hindFut
  obtain ⟨htend_pred, _, htend_condVarL1, htend_mse, _⟩ :=
    tendsto_dsar_opt_pred_and_cond_mse_atBot (μ := μ) (φ := dsarExPhi) (φ₀ := 1) (ε := dsarEps)
      mFs mHist hmHist_mono hmHist_le hmFs_le htriv hξL2 hε hind hL2 2
  refine ⟨dsarSampleSpace, inferInstance, μ, inferInstance, 1, fun _ ↦ 1, fun _ ↦ 1 / 64,
    fun _ _ ↦ 1 / 64, fun _ ↦ dsarExShock, dsarExPhi, dsarEps, 1, 1, 0, 2, mHist, ?_⟩
  dsimp only
  exact ⟨by omega, one_ne_zero, zero_lt_one, fun _ ↦ by norm_num, hε, hεm, dsarExPhi_var_pos,
    solvesDSARCoeffs_arOne dsarExPhi_props.2.2.2.2, fun m hm r ↦ ⟨hφm m hm r, (hφL2 m hm r).1⟩,
    hξL2, hind, hL2, hstat, hbase, fun _ _ ↦ hym _, hfund_int, hHy_L2 2, hindFut, hmHist_mono,
    hmHist_le, hmFs_le, htriv, hhas, hwold, hstat_y, hsq_base, habs_base one_ne_zero, hu_mean,
    hu_t1, hu_var, hu_pos, hu_t2, hc_pred, hc_err, hc_unb, hc_var, htend_pred, htend_condVarL1,
    htend_mse⟩

end Papers.arxiv_2110_06168
