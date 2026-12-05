module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lancelot F. James, Juho Lee, and Abhinav Pandey, "Posterior distributions for Hierarchical Spike
and Slab Indian Buffet processes", arXiv:2103.11407 (v1), https://arxiv.org/abs/2103.11407.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2103_11407.JointRepresentations
public import Papers.arxiv_2103_11407.JumpPosteriors
public import Papers.arxiv_2103_11407.SubclusterDefs

/-!
# Multi-Group Marginal ECPFs and Base-Cluster Disintegrations

Formalizes active base-cluster disintegrations, real-density jump posterior bridges, multi-group
marginal exchangeable cluster probability function (ECPF) identities, Corollary 3.2(ii)
(`propMulti1`), and product disintegrations of subcluster and base-jump pairs under standard Lean
axioms.

## Main declarations

- Active base-cluster disintegration and real-density bridges: `piPoissonKernel`,
  `activeBaseClusterJoint`, `fst_smul_activeBaseClusterJoint`, `fst_activeBaseClusterJoint`,
  `baseJumpMoment_lt_top_of_mtpTotalRate_lt_top`, `smul_activeBaseClusterJoint_singleton_prod`,
  `smul_activeBaseClusterJoint_eq_compProd`, `baseJumpPosteriorMeasure_pushRealToNNReal`,
  `baseJumpPosteriorMeasure_ggLevyMeasureNNReal`, `posteriorBaseCRMLaw_ggLevyMeasureNNReal`,
  `tiltedLevyMeasure_sbpLevyMeasureNNReal`, `baseJumpPosteriorMeasure_sbpLevyMeasureNNReal`,
  `posteriorBaseCRMLaw_sbpLevyMeasureNNReal`.
- Multi-group marginal ECPF laws and disintegrations: `ordered_cluster_mtp_eq_ecpf`,
  `marginalSlabHIBP_ordered_eq_ecpf`, `marginalSlabHIBP_sum_perm_eq_ecpf`,
  `marginalSlabHIBP_coeff_eq_unnormalizedMarkLikelihood`,
  `marginalSlabHIBP_coeff_ggLevyDensity`, `multiGroupECPF_eq_mul_ordered_cluster`,
  `pi_activeMarkJumpJoint_singleton_prod`, `pi_activeBaseClusterJoint_singleton_prod`.

## Source correspondence

Formalizes Section 3.2 (Proposition 3.2 ``, Equations `(3.7)`–`(3.10)`
``, ``, ``, ``, Corollary 3.1
``, Equation `(3.11)` ``, Section 3.2.1 Equation `(3.12)`
``, Section 3.2.2 Corollary 3.2(ii) ``, Equation `(3.13)`
``) and the GG/sBP base-jump formulas of Sections 3.3.1–3.3.2 (Equation
`(3.16)` ``) of `arXiv:2103.11407v1` (`HIBPslabposteriorSubmit.tex`) under standard
Lean axioms.

## Formalization notes

Section 3.2.1 Equation `(3.12)` (``) omits the factor `(κ + ζ) ^ (r * α)`;
`marginalSlabHIBP_coeff_ggLevyDensity` incorporates the repaired identity from `JumpPosteriors`.
-/

public section
noncomputable section
open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology
namespace Papers.arxiv_2103_11407

attribute [local fun_prop] ENNReal.measurable_expNeg measurable_fixedAtomMeasureENNReal
  TauCeti.Probability.measurable_poissonMeasure
/-! ### Active Base-Cluster Disintegration and Real-Density Bridges -/

/-- Product Poisson Markov kernel sending `lam : ℝ≥0` to `⨂ i : ι, Po(w i * lam)`. -/
def piPoissonKernel {ι : Type*} [Fintype ι] (w : ι → ℝ≥0) : Kernel ℝ≥0 (ι → ℕ) where
  toFun lam := Measure.pi fun i ↦ poissonMeasure (w i * lam)
  measurable' := TauCeti.Probability.measurable_pi_poissonMeasure.comp
    (Measurable.of_eval fun _ ↦ measurable_const.mul measurable_id)

/-- Evaluation of `piPoissonKernel`. -/
@[simp, grind =] theorem piPoissonKernel_apply {ι : Type*} [Fintype ι] (w : ι → ℝ≥0) (lam : ℝ≥0) :
    piPoissonKernel w lam = Measure.pi fun i ↦ poissonMeasure (w i * lam) := (rfl)

/-- `piPoissonKernel w` is a Markov kernel. -/
instance isMarkovKernel_piPoissonKernel {ι : Type*} [Fintype ι] (w : ι → ℝ≥0) :
    IsMarkovKernel (piPoissonKernel w) := ⟨fun lam ↦ by rw [piPoissonKernel_apply]; infer_instance⟩

/-- Unnormalized joint `(count-vector, base-jump)` measure on `(ι → ℕ) × ℝ≥0` restricted to
nonzero total counts `0 < ∑ i, n i`. -/
def activeBaseClusterJoint {ι : Type*} [Fintype ι] (τ₀ : Measure ℝ≥0)
    (w : ι → ℝ≥0) : Measure ((ι → ℕ) × ℝ≥0) :=
  ((τ₀ ⊗ₘ piPoissonKernel w).restrict (Set.univ ×ˢ {n | 0 < ∑ i, n i})).map Prod.swap

/-- Defining equation for `activeBaseClusterJoint`. -/
theorem activeBaseClusterJoint_def {ι : Type*} [Fintype ι] (τ₀ : Measure ℝ≥0)
    (w : ι → ℝ≥0) : activeBaseClusterJoint τ₀ w =
      ((τ₀ ⊗ₘ piPoissonKernel w).restrict (Set.univ ×ˢ {n | 0 < ∑ i, n i})).map Prod.swap := (rfl)

private lemma piPoissonKernel_singleton_zero {ι : Type*} [Fintype ι] (w : ι → ℝ≥0) (lam : ℝ≥0) :
    piPoissonKernel w lam {0} =
      (ENNReal.expNeg (((∑ i, w i : ℝ≥0) : ℝ≥0∞) * (lam : ℝ≥0∞)) : ℝ≥0∞) := by
  rw [piPoissonKernel_apply, Measure.pi_singleton]; simp only [Pi.zero_apply]
  have hpt (i : ι) : poissonMeasure (w i * lam) {(0 : ℕ)} =
      (ENNReal.expNeg ((w i : ℝ≥0∞) * (lam : ℝ≥0∞)) : ℝ≥0∞) := by
    rw [poissonMeasure_singleton, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one,
      ← ENNReal.coe_mul, ENNReal.expNeg_coe, ENNReal.ofNNReal_toNNReal, NNReal.coe_mul]
  simp_rw [hpt, ← ENNReal.ofNNReal_finsetProd, ← ENNReal.expNeg_sum, ← Finset.sum_mul]
  push_cast; rfl

private lemma fst_activeBaseClusterJoint_raw {ι : Type*} [Fintype ι]
    (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀] (w : ι → ℝ≥0) :
    (activeBaseClusterJoint τ₀ w).fst =
      (τ₀.bind fun lam ↦ Measure.pi fun i ↦ poissonMeasure (w i * lam)).restrict
        {n | 0 < ∑ i, n i} := by
  ext A hA; simp_rw [← piPoissonKernel_apply w]
  rw [Measure.fst_apply hA, activeBaseClusterJoint_def,
    Measure.map_apply measurable_swap (measurable_fst hA),
    Measure.restrict_apply (measurable_swap (measurable_fst hA)), Measure.restrict_apply hA,
    Measure.bind_apply (hA.inter .of_discrete) (piPoissonKernel w).measurable.aemeasurable,
    Measure.compProd_apply ((measurable_swap (measurable_fst hA)).inter
      (MeasurableSet.univ.prod .of_discrete))]
  exact lintegral_congr fun _ ↦ by congr 1; ext n; simp [and_comm]

/-- Total mass of `activeBaseClusterJoint τ₀ w` equals `mtpTotalRate τ₀ (∑ i, w i)`. -/
theorem activeBaseClusterJoint_univ {ι : Type*} [Fintype ι]
    (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀] (w : ι → ℝ≥0) :
    activeBaseClusterJoint τ₀ w Set.univ = mtpTotalRate τ₀ (∑ i, w i) := by
  rw [← Measure.fst_univ, fst_activeBaseClusterJoint_raw, Measure.restrict_apply_univ]
  simp_rw [← piPoissonKernel_apply w]
  rw [Measure.bind_apply .of_discrete (piPoissonKernel w).measurable.aemeasurable, mtpTotalRate_def]
  refine lintegral_congr fun lam ↦ ?_
  rw [← compl_compl {n : ι → ℕ | 0 < ∑ i, n i}, measure_compl .of_discrete (measure_ne_top _ _),
    measure_univ, show ({n : ι → ℕ | 0 < ∑ i, n i})ᶜ = {0} by
      ext n; simp [funext_iff, Finset.sum_eq_zero_iff], piPoissonKernel_singleton_zero]

/-- Normalizing `activeBaseClusterJoint τ₀ w` yields a probability measure when the rate is
positive and finite. -/
theorem isProbabilityMeasure_smul_activeBaseClusterJoint {ι : Type*} [Fintype ι]
    (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀] (w : ι → ℝ≥0)
    (h0 : mtpTotalRate τ₀ (∑ i, w i) ≠ 0) (htop : mtpTotalRate τ₀ (∑ i, w i) < ∞) :
    IsProbabilityMeasure ((mtpTotalRate τ₀ (∑ i, w i))⁻¹ • activeBaseClusterJoint τ₀ w) :=
  ⟨by rw [smul_apply, smul_eq_mul, activeBaseClusterJoint_univ, ENNReal.inv_mul_cancel h0 htop.ne]⟩

/-- First marginal of the normalized active `(count-vector, base-jump)` measure equals
`mtpMeasureNNReal τ₀ w`. -/
theorem fst_smul_activeBaseClusterJoint {ι : Type*} [Fintype ι]
    (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀] (w : ι → ℝ≥0) :
    ((mtpTotalRate τ₀ (∑ i, w i))⁻¹ • activeBaseClusterJoint τ₀ w).fst = mtpMeasureNNReal τ₀ w := by
  ext A hA; rw [Measure.fst_apply hA, smul_apply, ← Measure.fst_apply hA,
    fst_activeBaseClusterJoint_raw, mtpMeasureNNReal_def, smul_apply]

/-- First marginal of `activeBaseClusterJoint τ₀ w` equals
`mtpTotalRate τ₀ (∑ i, w i) • mtpMeasureNNReal τ₀ w` whenever `mtpTotalRate τ₀ (∑ i, w i) < ∞`. -/
theorem fst_activeBaseClusterJoint {ι : Type*} [Fintype ι]
    (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀] (w : ι → ℝ≥0) (htop : mtpTotalRate τ₀ (∑ i, w i) < ∞) :
    (activeBaseClusterJoint τ₀ w).fst = mtpTotalRate τ₀ (∑ i, w i) • mtpMeasureNNReal τ₀ w := by
  by_cases h0 : mtpTotalRate τ₀ (∑ i, w i) = 0
  · rw [h0, zero_smul, ← Measure.measure_univ_eq_zero, Measure.fst_univ,
      activeBaseClusterJoint_univ, h0]
  · ext A hA; rw [smul_apply, smul_eq_mul, ← fst_smul_activeBaseClusterJoint, Measure.fst_apply hA,
      Measure.fst_apply hA, smul_apply, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel h0 htop.ne, one_mul]

private lemma poisson_prod_singleton_eq {ι : Type*} [Fintype ι]
    (w : ι → ℝ≥0) (lam : ℝ≥0) (n : ι → ℕ) :
    (∏ i : ι, poissonMeasure (w i * lam) {n i}) =
      (∏ i : ι, ((w i : ℝ≥0∞) ^ n i / ((n i).factorial : ℝ≥0∞))) *
        ((lam : ℝ≥0∞) ^ (∑ i, n i) *
          (ENNReal.expNeg (((∑ i, w i : ℝ≥0) : ℝ≥0∞) * (lam : ℝ≥0∞)) : ℝ≥0∞)) := by
  have hpt (i : ι) : poissonMeasure (w i * lam) {n i} =
      ((w i : ℝ≥0∞) ^ n i / ((n i).factorial : ℝ≥0∞)) *
        ((lam : ℝ≥0∞) ^ n i * (ENNReal.expNeg ((w i : ℝ≥0∞) * (lam : ℝ≥0∞)) : ℝ≥0∞)) := by
    rw [poissonMeasure_singleton, ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_mul (Real.exp_nonneg _), ENNReal.ofReal_natCast, NNReal.coe_mul, mul_pow,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (NNReal.coe_nonneg _),
      ENNReal.ofReal_pow (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_coe_nnreal, show ENNReal.ofReal (Real.exp (-((w i : ℝ) * (lam : ℝ)))) =
        (ENNReal.expNeg ((w i : ℝ≥0∞) * (lam : ℝ≥0∞)) : ℝ≥0∞) by
          rw [← ENNReal.coe_mul, ENNReal.expNeg_coe, ENNReal.ofNNReal_toNNReal, NNReal.coe_mul],
      div_eq_mul_inv, div_eq_mul_inv]; ring
  simp_rw [hpt, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← ENNReal.ofNNReal_finsetProd,
    ← ENNReal.expNeg_sum, ← Finset.sum_mul, ENNReal.ofNNReal_finsetSum]

private lemma measurable_pow_expNeg (κ : ℝ≥0) (m : ℕ) :
    Measurable fun t : ℝ≥0 ↦
      (t : ℝ≥0∞) ^ m * (ENNReal.expNeg ((κ : ℝ≥0∞) * (t : ℝ≥0∞)) : ℝ≥0∞) :=
  by fun_prop

/-- Positive-order tilted jump moments `baseJumpMoment τ₀ κ m` are finite whenever
`mtpTotalRate τ₀ κ < ∞`. -/
theorem baseJumpMoment_lt_top_of_mtpTotalRate_lt_top {τ₀ : Measure ℝ≥0} {κ : ℝ≥0} {m : ℕ}
    (hκ : 0 < κ) (hm : 1 ≤ m) (htop : mtpTotalRate τ₀ κ < ∞) :
    baseJumpMoment τ₀ κ m < ∞ := by
  let c : ℝ≥0∞ := (κ : ℝ≥0∞) ^ m / (m.factorial : ℝ≥0∞)
  have hc0 : c ≠ 0 := ENNReal.div_ne_zero.mpr
    ⟨pow_ne_zero m (ENNReal.coe_ne_zero.mpr hκ.ne'), ENNReal.natCast_ne_top _⟩
  have hpt (s : ℝ≥0) :
      c * ((s : ℝ≥0∞) ^ m * (ENNReal.expNeg ((κ : ℝ≥0∞) * (s : ℝ≥0∞)) : ℝ≥0∞)) ≤
        1 - (ENNReal.expNeg ((κ : ℝ≥0∞) * (s : ℝ≥0∞)) : ℝ≥0∞) := by
    rw [show c * ((s : ℝ≥0∞) ^ m * (ENNReal.expNeg ((κ : ℝ≥0∞) * (s : ℝ≥0∞)) : ℝ≥0∞)) =
        poissonMeasure (κ * s) {m} by
          simpa [c] using (poisson_prod_singleton_eq (ι := Unit) (fun _ ↦ κ) s (fun _ ↦ m)).symm,
      show 1 - (ENNReal.expNeg ((κ : ℝ≥0∞) * (s : ℝ≥0∞)) : ℝ≥0∞) =
        poissonMeasure (κ * s) ({0}ᶜ) by
          rw [measure_compl (measurableSet_singleton 0) (measure_ne_top _ _), measure_univ,
            poissonMeasure_singleton, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one,
            ← ENNReal.coe_mul, ENNReal.expNeg_coe, ENNReal.ofNNReal_toNNReal]]
    exact measure_mono (singleton_subset_iff.mpr (Nat.ne_of_gt hm))
  have hle : c * baseJumpMoment τ₀ κ m ≤ mtpTotalRate τ₀ κ := by
    rw [baseJumpMoment_def, mtpTotalRate_def, ← lintegral_const_mul c (measurable_pow_expNeg κ m)]
    exact lintegral_mono hpt
  by_contra hinf; rw [top_unique (not_lt.mp hinf), ENNReal.mul_top hc0] at hle
  exact not_top_lt (hle.trans_lt htop)

/-- Singleton disintegration of the active `(count-vector, base-jump)` measure through `∑ i, n i`
and `∑ i, w i`. -/
theorem smul_activeBaseClusterJoint_singleton_prod {ι : Type*} [Fintype ι]
    (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀] (w : ι → ℝ≥0) {n : ι → ℕ} (hn : 0 < ∑ i, n i)
    (hmom : baseJumpMoment τ₀ (∑ i, w i) (∑ i, n i) < ∞) {B : Set ℝ≥0} (hB : MeasurableSet B) :
    (mtpTotalRate τ₀ (∑ i, w i))⁻¹ * activeBaseClusterJoint τ₀ w ({n} ×ˢ B) =
      mtpMeasureNNReal τ₀ w {n} * baseJumpPosteriorMeasure τ₀ (∑ i, w i) (∑ i, n i) B := by
  have hjoint : activeBaseClusterJoint τ₀ w ({n} ×ˢ B) =
      (∏ i : ι, ((w i : ℝ≥0∞) ^ n i / ((n i).factorial : ℝ≥0∞))) *
        ∫⁻ lam in B, (lam : ℝ≥0∞) ^ (∑ i, n i) *
          (ENNReal.expNeg (((∑ i, w i : ℝ≥0) : ℝ≥0∞) * (lam : ℝ≥0∞)) : ℝ≥0∞) ∂τ₀ := by
    rw [activeBaseClusterJoint_def,
      Measure.map_apply measurable_swap ((measurableSet_singleton n).prod hB),
      Measure.restrict_apply (measurable_swap ((measurableSet_singleton n).prod hB)),
      Measure.compProd_apply ((measurable_swap ((measurableSet_singleton n).prod hB)).inter
        (MeasurableSet.univ.prod .of_discrete))]
    have hsec (lam : ℝ≥0) : piPoissonKernel w lam
        (Prod.mk lam ⁻¹' (Prod.swap ⁻¹' ({n} ×ˢ B) ∩ Set.univ ×ˢ {k : ι → ℕ | 0 < ∑ i, k i})) =
        B.indicator (fun t : ℝ≥0 ↦ ∏ i : ι, poissonMeasure (w i * t) {n i}) lam := by
      by_cases hlam : lam ∈ B
      · rw [indicator_of_mem hlam, piPoissonKernel_apply, ← Measure.pi_singleton]
        congr 1; ext k; simp only [mem_preimage, mem_inter_iff, Prod.swap_prod_mk, mem_prod,
          mem_singleton_iff, hlam, and_true, mem_univ, true_and, mem_ofPred_eq]
        exact ⟨fun h ↦ h.1, fun hk ↦ ⟨hk, hk.symm ▸ hn⟩⟩
      · rw [indicator_of_notMem hlam, show Prod.mk lam ⁻¹' _ = ∅ by ext; simp [hlam], measure_empty]
    simp_rw [hsec]; rw [lintegral_indicator hB]; simp_rw [poisson_prod_singleton_eq w _ n]
    exact lintegral_const_mul _ (measurable_pow_expNeg _ _)
  have hmtp : mtpMeasureNNReal τ₀ w {n} = (mtpTotalRate τ₀ (∑ i, w i))⁻¹ *
      ((∏ i : ι, ((w i : ℝ≥0∞) ^ n i / ((n i).factorial : ℝ≥0∞))) *
        baseJumpMoment τ₀ (∑ i, w i) (∑ i, n i)) := by
    rw [mtpMeasureNNReal_singleton_of_pos τ₀ w hn, baseJumpMoment_def]; congr 1
    simp_rw [poisson_prod_singleton_eq w _ n]
    exact lintegral_const_mul _ (measurable_pow_expNeg _ _)
  rw [hjoint, hmtp, baseJumpPosteriorMeasure_def, smul_apply, smul_eq_mul, withDensity_apply _ hB]
  set M := baseJumpMoment τ₀ (∑ i, w i) (∑ i, n i)
  set I := ∫⁻ t in B, (t : ℝ≥0∞) ^ (∑ i, n i) *
    (ENNReal.expNeg (((∑ i, w i : ℝ≥0) : ℝ≥0∞) * (t : ℝ≥0∞)) : ℝ≥0∞) ∂τ₀
  by_cases hM0 : M = 0
  · have hI : I ≤ M := by dsimp [I, M]; rw [baseJumpMoment_def]; exact setLIntegral_le_lintegral B _
    simp [hM0, nonpos_iff_eq_zero.mp (hI.trans_eq hM0)]
  · symm; calc ((mtpTotalRate τ₀ (∑ i, w i))⁻¹ *
          ((∏ i, (w i : ℝ≥0∞) ^ n i / ((n i).factorial : ℝ≥0∞)) * M)) * (M⁻¹ * I)
        = (mtpTotalRate τ₀ (∑ i, w i))⁻¹ *
            ((∏ i, (w i : ℝ≥0∞) ^ n i / ((n i).factorial : ℝ≥0∞)) * ((M * M⁻¹) * I)) := by ring
      _ = _ := by rw [ENNReal.mul_inv_cancel hM0 hmom.ne, one_mul]

/-- Full composition-product disintegration of the normalized active `(count-vector, base-jump)`
measure into `mtpMeasureNNReal τ₀ w` and the total-count base-jump posterior kernel. -/
theorem smul_activeBaseClusterJoint_eq_compProd {ι : Type*} [Fintype ι]
    (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀] (w : ι → ℝ≥0)
    (hmom : ∀ m : ℕ, 1 ≤ m → baseJumpMoment τ₀ (∑ i, w i) m < ∞) :
    (mtpTotalRate τ₀ (∑ i, w i))⁻¹ • activeBaseClusterJoint τ₀ w =
      mtpMeasureNNReal τ₀ w ⊗ₘ Kernel.ofFunOfCountable (fun n : ι → ℕ ↦
        if 0 < ∑ i, n i ∧ 0 < baseJumpMoment τ₀ (∑ i, w i) (∑ i, n i) then
          baseJumpPosteriorMeasure τ₀ (∑ i, w i) (∑ i, n i) else Measure.dirac 0) := by
  classical
  let K : Kernel (ι → ℕ) ℝ≥0 := Kernel.ofFunOfCountable fun n : ι → ℕ ↦
    if 0 < ∑ i, n i ∧ 0 < baseJumpMoment τ₀ (∑ i, w i) (∑ i, n i) then
      baseJumpPosteriorMeasure τ₀ (∑ i, w i) (∑ i, n i) else Measure.dirac 0
  let _ : IsMarkovKernel K := ⟨fun n ↦ by
    change IsProbabilityMeasure (if _ then _ else _); split_ifs with h
    · exact isProbabilityMeasure_baseJumpPosteriorMeasure h.2.ne' (hmom _ h.1)
    · infer_instance⟩
  have hrect (n : ι → ℕ) {B : Set ℝ≥0} (hB : MeasurableSet B) :
      ((mtpTotalRate τ₀ (∑ i, w i))⁻¹ • activeBaseClusterJoint τ₀ w) ({n} ×ˢ B) =
        (mtpMeasureNNReal τ₀ w ⊗ₘ K) ({n} ×ˢ B) := by
    rw [Measure.compProd_apply_prod (measurableSet_singleton n) hB,
      ← lintegral_indicator (measurableSet_singleton n),
      show ({n} : Set (ι → ℕ)).indicator (fun x ↦ K x B) =
        ({n} : Set (ι → ℕ)).indicator (fun _ ↦ K n B) by ext x; by_cases hx : x = n <;> simp [hx],
      lintegral_indicator_const (measurableSet_singleton n), mul_comm (K n B)]
    change (mtpTotalRate τ₀ (∑ i, w i))⁻¹ * activeBaseClusterJoint τ₀ w ({n} ×ˢ B) = _
    by_cases hn : 0 < ∑ i, n i
    · rw [smul_activeBaseClusterJoint_singleton_prod τ₀ w hn (hmom _ hn) hB]
      by_cases hM : 0 < baseJumpMoment τ₀ (∑ i, w i) (∑ i, n i)
      · rw [show K n = baseJumpPosteriorMeasure τ₀ (∑ i, w i) (∑ i, n i) from ite_eq_left ⟨hn, hM⟩]
      · have hmtp0 : mtpMeasureNNReal τ₀ w {n} = 0 := by
          rw [mtpMeasureNNReal_singleton_of_pos τ₀ w hn]; simp_rw [poisson_prod_singleton_eq w _ n]
          rw [lintegral_const_mul _ (measurable_pow_expNeg _ _), ← baseJumpMoment_def,
            nonpos_iff_eq_zero.mp (le_of_not_gt hM)]; simp
        simp [hmtp0]
    · have hn0 : n = 0 := by
        ext i; exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i)).trans (Nat.eq_zero_of_not_pos hn).le)
      subst hn0; rw [mtpMeasureNNReal_singleton_zero, zero_mul, activeBaseClusterJoint_def,
        Measure.map_apply measurable_swap ((measurableSet_singleton 0).prod hB),
        Measure.restrict_apply (measurable_swap ((measurableSet_singleton 0).prod hB)),
        show Prod.swap ⁻¹' ({(0 : ι → ℕ)} ×ˢ B) ∩ _ = ∅ by
          ext ⟨_, k⟩; simp [funext_iff, Finset.sum_eq_zero_iff], measure_empty, mul_zero]
  ext S hS
  have hpart : S = ⋃ n : ι → ℕ, {n} ×ˢ (Prod.mk n ⁻¹' S) := by ext ⟨n, t⟩; simp
  have hdisj : Pairwise (Disjoint on fun n : ι → ℕ ↦ ({n} : Set (ι → ℕ)) ×ˢ (Prod.mk n ⁻¹' S)) :=
    fun _ _ hne ↦ Set.disjoint_left.mpr fun ⟨_, _⟩ hk₁ hk₂ ↦ hne (hk₁.1.symm.trans hk₂.1)
  have hm_slice (n : ι → ℕ) : MeasurableSet (({n} : Set (ι → ℕ)) ×ˢ (Prod.mk n ⁻¹' S)) :=
    (measurableSet_singleton n).prod (measurable_prodMk_left hS)
  rw [hpart, measure_iUnion hdisj hm_slice, measure_iUnion hdisj hm_slice]
  exact tsum_congr fun n ↦ hrect n (measurable_prodMk_left hS)

private lemma lintegral_pow_expNeg_pushRealToNNReal {τ : ℝ → ℝ} (hτ_m : Measurable τ)
    (hτ_zero : ∀ x ≤ 0, τ x = 0) (hτ_nn : ∀ x > 0, 0 ≤ τ x)
    (κ : ℝ≥0) (m : ℕ) {B : Set ℝ≥0} (hB : MeasurableSet B) :
    ∫⁻ t in B, (t : ℝ≥0∞) ^ m * (ENNReal.expNeg ((κ : ℝ≥0∞) * (t : ℝ≥0∞)) : ℝ≥0∞)
        ∂((volume.withDensity fun x ↦ ENNReal.ofReal (τ x)).map Real.toNNReal) =
      ∫⁻ v in Real.toNNReal ⁻¹' B ∩ Ioi (0 : ℝ),
        ENNReal.ofReal (v ^ m * Real.exp (-v * (κ : ℝ)) * τ v) := by
  let μ : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (τ x)
  have hae_pos : ∀ᵐ x ∂μ, 0 < x := by
    rw [ae_iff, show {x : ℝ | ¬0 < x} = Iic 0 by ext; simp, withDensity_apply _ measurableSet_Iic]
    exact setLIntegral_eq_zero measurableSet_Iic fun x hx ↦ by simp [hτ_zero x hx]
  rw [setLIntegral_map hB (measurable_pow_expNeg κ m) measurable_real_toNNReal,
    show μ.restrict (Real.toNNReal ⁻¹' B) = μ.restrict (Real.toNNReal ⁻¹' B ∩ Ioi 0) by
      rw [inter_comm, ← Measure.restrict_restrict measurableSet_Ioi,
        Measure.restrict_eq_self_of_ae_mem (ae_restrict_of_ae hae_pos)]]
  have hPre : MeasurableSet (Real.toNNReal ⁻¹' B ∩ Ioi (0 : ℝ)) :=
    (measurable_real_toNNReal hB).inter measurableSet_Ioi
  rw [setLIntegral_congr_fun hPre (fun x hx ↦ by
      rw [show ((x.toNNReal : ℝ≥0) : ℝ≥0∞) ^ m = ENNReal.ofReal (x ^ m) by
          rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal x hx.2.le,
            ← ENNReal.ofReal_pow hx.2.le],
        show (ENNReal.expNeg ((κ : ℝ≥0∞) * ((x.toNNReal : ℝ≥0) : ℝ≥0∞)) : ℝ≥0∞) =
          ENNReal.ofReal (Real.exp (-x * (κ : ℝ))) by
          rw [← ENNReal.coe_mul, ENNReal.expNeg_coe, ENNReal.ofNNReal_toNNReal, NNReal.coe_mul,
            Real.coe_toNNReal x hx.2.le]; congr 2; ring,
        ← ENNReal.ofReal_mul (pow_nonneg hx.2.le m)]),
    show μ = volume.withDensity (fun x ↦ ENNReal.ofReal (τ x)) from rfl,
    setLIntegral_withDensity_eq_setLIntegral_mul _ hτ_m.ennreal_ofReal (by fun_prop) hPre]
  exact setLIntegral_congr_fun hPre fun v hv ↦ by
    simp only [Pi.mul_apply]; rw [← ENNReal.ofReal_mul (hτ_nn v hv.2), mul_comm]

/-- Real-density bridge for `baseJumpPosteriorMeasure`: pushing `τ` on `(0, ∞)` to `ℝ≥0` and
forming `baseJumpPosteriorMeasure · κ m` agrees with `(jumpPosteriorMeasure τ κ m).map toNNReal`. -/
theorem baseJumpPosteriorMeasure_pushRealToNNReal {τ : ℝ → ℝ} (hτ_m : Measurable τ)
    (hτ_zero : ∀ x ≤ 0, τ x = 0) (hτ_nn : ∀ x > 0, 0 ≤ τ x) (κ : ℝ≥0) (m : ℕ)
    (hint : IntegrableOn (fun v ↦ v ^ m * Real.exp (-v * (κ : ℝ)) * τ v) (Ioi 0))
    (hpos : 0 < ∫ v in Ioi (0 : ℝ), v ^ m * Real.exp (-v * (κ : ℝ)) * τ v) :
    baseJumpPosteriorMeasure
        ((volume.withDensity fun x ↦ ENNReal.ofReal (τ x)).map Real.toNNReal) κ m =
      (jumpPosteriorMeasure τ (κ : ℝ) m).map Real.toNNReal := by
  have huniv := lintegral_pow_expNeg_pushRealToNNReal hτ_m hτ_zero hτ_nn κ m MeasurableSet.univ
  rw [setLIntegral_univ, preimage_univ, univ_inter] at huniv
  have hmom : baseJumpMoment
      ((volume.withDensity fun x ↦ ENNReal.ofReal (τ x)).map Real.toNNReal) κ m =
      ENNReal.ofReal (∫ v in Ioi (0 : ℝ), v ^ m * Real.exp (-v * (κ : ℝ)) * τ v) := by
    rw [baseJumpMoment_def, huniv, ← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun v hv ↦
        mul_nonneg (mul_nonneg (pow_nonneg hv.out.le m) (Real.exp_nonneg _)) (hτ_nn v hv)))]
  ext B hB
  rw [baseJumpPosteriorMeasure_def, hmom, smul_apply, smul_eq_mul, withDensity_apply _ hB,
    lintegral_pow_expNeg_pushRealToNNReal hτ_m hτ_zero hτ_nn κ m hB,
    Measure.map_apply measurable_real_toNNReal hB, jumpPosteriorMeasure_def,
    withDensity_apply _ (measurable_real_toNNReal hB)]
  have hrhs : ∫⁻ v in Real.toNNReal ⁻¹' B, ENNReal.ofReal (jumpPosteriorDensity τ (κ : ℝ) m v) =
      ∫⁻ v in Real.toNNReal ⁻¹' B ∩ Ioi (0 : ℝ),
        ENNReal.ofReal (jumpPosteriorDensity τ (κ : ℝ) m v) := by
    conv_lhs => rw [(inter_union_compl (Real.toNNReal ⁻¹' B) (Ioi (0 : ℝ))).symm]
    rw [lintegral_union ((measurable_real_toNNReal hB).inter measurableSet_Ioi.compl)
      (Disjoint.mono inter_subset_right inter_subset_right disjoint_compl_right),
      setLIntegral_eq_zero ((measurable_real_toNNReal hB).inter measurableSet_Ioi.compl)
        fun v hv ↦ by simp [jumpPosteriorDensity_of_nonpos τ (κ : ℝ) m (not_lt.mp hv.2)], add_zero]
  rw [hrhs, ← lintegral_const_mul _ (by fun_prop)]
  refine setLIntegral_congr_fun ((measurable_real_toNNReal hB).inter measurableSet_Ioi)
    fun v hv ↦ ?_
  rw [jumpPosteriorDensity_of_pos τ (κ : ℝ) m hv.2, ENNReal.ofReal_div_of_pos hpos,
    div_eq_mul_inv, mul_comm]

/-- Generalized Gamma conjugacy for `baseJumpPosteriorMeasure`. -/
theorem baseJumpPosteriorMeasure_ggLevyMeasureNNReal {α ζ θ₀ : ℝ} {κ : ℝ≥0} {m : ℕ}
    (hα : α < 1) (hκ : 0 < κ) (hζ : 0 ≤ ζ) (hθ₀ : 0 < θ₀) (hm : 1 ≤ m) :
    baseJumpPosteriorMeasure (ggLevyMeasureNNReal α ζ θ₀) κ m =
      (gammaMeasure ((m : ℝ) - α) (ζ + (κ : ℝ))).map Real.toNNReal := by
  have hκR : (0 : ℝ) < (κ : ℝ) := by exact_mod_cast hκ
  have hrate : 0 < (κ : ℝ) + ζ := add_pos_of_pos_of_nonneg hκR hζ
  have hpos : 0 < ∫ v in Ioi (0 : ℝ),
      v ^ m * Real.exp (-v * (κ : ℝ)) * ggLevyDensity α ζ θ₀ v := by
    rw [integral_pow_exp_mul_ggLevyDensity hα hm hrate]
    exact mul_pos (mul_pos (div_pos hθ₀ (Real.Gamma_pos_of_pos (by linarith)))
      (Real.rpow_pos_of_pos hrate _))
      (Real.Gamma_pos_of_pos (by linarith [(by exact_mod_cast hm : (1 : ℝ) ≤ m)]))
  rw [ggLevyMeasureNNReal_def, baseJumpPosteriorMeasure_pushRealToNNReal
    (measurable_ggLevyDensity α ζ θ₀) (fun _ hx ↦ ggLevyDensity_of_nonpos α ζ θ₀ hx)
    (fun _ _ ↦ ggLevyDensity_nonneg hα hθ₀.le _) κ m
    (integrableOn_pow_exp_mul_ggLevyDensity hα hm hrate) hpos,
    jumpPosteriorMeasure_ggLevyDensity_eq_gammaMeasure hα hκR hζ hθ₀ hm]

/-- Generalized Gamma posterior representation of `posteriorBaseCRMLaw`. -/
theorem posteriorBaseCRMLaw_ggLevyMeasureNNReal {X : Type*} [MeasurableSpace X] {r : ℕ}
    (G₀ : Measure X) [SigmaFinite G₀] {α ζ θ₀ : ℝ} {κ : ℝ≥0}
    (hα : α < 1) (hκ : 0 < κ) (hζ : 0 ≤ ζ) (hθ₀ : 0 < θ₀)
    (Y : Fin r → X) {counts : Fin r → ℕ} (hcounts : ∀ k, 1 ≤ counts k) :
    posteriorBaseCRMLaw G₀ (ggLevyMeasureNNReal α ζ θ₀) κ Y counts =
      ((crmLaw (ggLevyMeasureNNReal α (ζ + (κ : ℝ)) θ₀) G₀).prod
        (Measure.pi fun k : Fin r ↦
          (gammaMeasure ((counts k : ℝ) - α) (ζ + (κ : ℝ))).map Real.toNNReal)).map
        fun p ↦ p.1 + ∑ k : Fin r, (p.2 k : ℝ≥0∞) • Measure.dirac (Y k) := by
  rw [posteriorBaseCRMLaw_def]
  simp_rw [tiltedLevyMeasure_ggLevyMeasureNNReal hα hθ₀.le κ,
    baseJumpPosteriorMeasure_ggLevyMeasureNNReal hα hκ hζ hθ₀ (hcounts _)]

/-- Exponentially tilting `sbpLevyMeasureNNReal α β θ₀` by `κ` multiplies `sbpLevyDensity α β θ₀`
by `exp (-p * κ)`. -/
theorem tiltedLevyMeasure_sbpLevyMeasureNNReal {α β θ₀ : ℝ} (hθ₀ : 0 ≤ θ₀) (κ : ℝ≥0) :
    tiltedLevyMeasure (sbpLevyMeasureNNReal α β θ₀) κ =
      (volume.withDensity fun p ↦
        ENNReal.ofReal (Real.exp (-p * (κ : ℝ)) * sbpLevyDensity α β θ₀ p)).map Real.toNNReal :=
  sbpLevyMeasureNNReal_def α β θ₀ ▸
    tiltedLevyMeasure_pushRealToNNReal (measurable_sbpLevyDensity α β θ₀)
      (fun _ hx ↦ sbpLevyDensity_of_notMem α β θ₀ fun h ↦ not_lt_of_ge hx h.1)
      (fun _ _ ↦ sbpLevyDensity_nonneg hθ₀ _) κ

/-- Stable-Beta posterior base jump law as the `ℝ≥0` pushforward of the exponentially tilted Beta
measure `jumpPosteriorMeasure (sbpLevyDensity α β θ₀) (κ : ℝ) m`. -/
theorem baseJumpPosteriorMeasure_sbpLevyMeasureNNReal {α β θ₀ : ℝ} {κ : ℝ≥0} {m : ℕ}
    (hα : α < 1) (hβα : 0 < β + α) (hθ₀ : 0 < θ₀) (hm : 1 ≤ m) :
    baseJumpPosteriorMeasure (sbpLevyMeasureNNReal α β θ₀) κ m =
      (jumpPosteriorMeasure (sbpLevyDensity α β θ₀) (κ : ℝ) m).map Real.toNNReal := by
  have hint_base : IntegrableOn (fun v ↦ v ^ m * sbpLevyDensity α β θ₀ v) (Ioo 0 1) := by
    simpa using integrableOn_pow_mul_one_sub_pow_mul_sbpLevyDensity (θ := θ₀) hα hβα hm le_rfl
  have hint_Ioo : IntegrableOn
      (fun v ↦ v ^ m * Real.exp (-v * (κ : ℝ)) * sbpLevyDensity α β θ₀ v) (Ioo 0 1) := by
    refine Integrable.mono' hint_base (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hv.1.le m) (Real.exp_nonneg _))
      (sbpLevyDensity_nonneg hθ₀.le v)),
      show v ^ m * Real.exp (-v * (κ : ℝ)) * sbpLevyDensity α β θ₀ v =
        Real.exp (-v * (κ : ℝ)) * (v ^ m * sbpLevyDensity α β θ₀ v) by ring]
    simpa using mul_le_mul_of_nonneg_right
      (Real.exp_le_one_iff.mpr (by nlinarith [hv.1, NNReal.coe_nonneg κ]))
      (mul_nonneg (pow_nonneg hv.1.le m) (sbpLevyDensity_nonneg hθ₀.le v))
  have hint_all : IntegrableOn
      (fun v ↦ v ^ m * Real.exp (-v * (κ : ℝ)) * sbpLevyDensity α β θ₀ v) (Ioi 0) := by
    rw [← Ioo_union_Ici_eq_Ioi zero_lt_one, integrableOn_union]
    exact ⟨hint_Ioo, integrableOn_zero.congr_fun
      (fun v hv ↦ by rw [sbpLevyDensity_of_notMem _ _ _ (fun h ↦ not_lt_of_ge hv h.2), mul_zero])
      measurableSet_Ici⟩
  have hgam := integral_pow_mul_one_sub_pow_mul_sbpLevyDensity_eq_gamma (θ := θ₀) hα hβα hm le_rfl
  simp only [tsub_self, pow_zero, mul_one, sub_self, zero_add] at hgam
  have hbase_pos : 0 < ∫ v in Ioo (0 : ℝ) 1, v ^ m * sbpLevyDensity α β θ₀ v := by
    rw [hgam]; have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
    exact mul_pos hθ₀ (div_pos (mul_pos (Real.Gamma_pos_of_pos (by linarith))
      (Real.Gamma_pos_of_pos hβα)) (Real.Gamma_pos_of_pos (by linarith)))
  have hpos : 0 < ∫ v in Ioi (0 : ℝ),
      v ^ m * Real.exp (-v * (κ : ℝ)) * sbpLevyDensity α β θ₀ v :=
    calc (0 : ℝ) < Real.exp (-(κ : ℝ)) * ∫ v in Ioo (0 : ℝ) 1, v ^ m * sbpLevyDensity α β θ₀ v :=
          mul_pos (Real.exp_pos _) hbase_pos
      _ = ∫ v in Ioo (0 : ℝ) 1, Real.exp (-(κ : ℝ)) * (v ^ m * sbpLevyDensity α β θ₀ v) :=
          (integral_const_mul _ _).symm
      _ ≤ ∫ v in Ioo (0 : ℝ) 1, v ^ m * Real.exp (-v * (κ : ℝ)) * sbpLevyDensity α β θ₀ v :=
          setIntegral_mono_on (hint_base.const_mul _) hint_Ioo measurableSet_Ioo fun v hv ↦ by
            rw [show v ^ m * Real.exp (-v * (κ : ℝ)) * sbpLevyDensity α β θ₀ v =
              Real.exp (-v * (κ : ℝ)) * (v ^ m * sbpLevyDensity α β θ₀ v) by ring]
            exact mul_le_mul_of_nonneg_right
              (Real.exp_le_exp.mpr (by nlinarith [hv.2, NNReal.coe_nonneg κ]))
              (mul_nonneg (pow_nonneg hv.1.le m) (sbpLevyDensity_nonneg hθ₀.le v))
      _ ≤ ∫ v in Ioi (0 : ℝ), v ^ m * Real.exp (-v * (κ : ℝ)) * sbpLevyDensity α β θ₀ v :=
          setIntegral_mono_set hint_all ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _
            fun v hv ↦ mul_nonneg (mul_nonneg (pow_nonneg hv.out.le m) (Real.exp_nonneg _))
              (sbpLevyDensity_nonneg hθ₀.le v))) Ioo_subset_Ioi_self.eventuallySubset
  rw [sbpLevyMeasureNNReal_def]
  exact baseJumpPosteriorMeasure_pushRealToNNReal (measurable_sbpLevyDensity α β θ₀)
    (fun _ hx ↦ sbpLevyDensity_of_notMem α β θ₀ fun h ↦ not_lt_of_ge hx h.1)
    (fun _ _ ↦ sbpLevyDensity_nonneg hθ₀.le _) κ m hint_all hpos

/-- Stable-Beta posterior representation of `posteriorBaseCRMLaw`. -/
theorem posteriorBaseCRMLaw_sbpLevyMeasureNNReal {X : Type*} [MeasurableSpace X] {r : ℕ}
    (G₀ : Measure X) [SigmaFinite G₀] {α β θ₀ : ℝ} {κ : ℝ≥0}
    (hα : α < 1) (hβα : 0 < β + α) (hθ₀ : 0 < θ₀)
    (Y : Fin r → X) {counts : Fin r → ℕ} (hcounts : ∀ k, 1 ≤ counts k) :
    posteriorBaseCRMLaw G₀ (sbpLevyMeasureNNReal α β θ₀) κ Y counts =
      ((crmLaw (tiltedLevyMeasure (sbpLevyMeasureNNReal α β θ₀) κ) G₀).prod
        (Measure.pi fun k : Fin r ↦
          (jumpPosteriorMeasure (sbpLevyDensity α β θ₀) (κ : ℝ) (counts k)).map
            Real.toNNReal)).map
        fun p ↦ p.1 + ∑ k : Fin r, (p.2 k : ℝ≥0∞) • Measure.dirac (Y k) := by
  rw [posteriorBaseCRMLaw_def]; congr 3; funext k
  exact baseJumpPosteriorMeasure_sbpLevyMeasureNNReal hα hβα hθ₀ (hcounts k)

/-! ### Multi-Group Marginal ECPFs and Subcluster/Base-Jump Disintegrations -/

/-- Ordered active-cluster probability factorization into `(r!)⁻¹` times the multi-group ECPF. -/
theorem ordered_cluster_mtp_eq_ecpf {J r : ℕ} (n : Fin J → Fin r → ℕ)
    (hcounts : ∀ k, 1 ≤ ∑ j, n j k) {τ : ℝ → ℝ} (hτ_m : Measurable τ)
    (hτ_nn : ∀ x > 0, 0 ≤ τ x) (ψ : Fin J → ℝ≥0) (hψ : ∑ j, ψ j ≠ 0)
    (hint_mom : ∀ k, IntegrableOn
      (fun x ↦ x ^ (∑ j, n j k) * Real.exp (-x * ∑ j, (ψ j : ℝ)) * τ x) (Ioi 0))
    (hpos : 0 < ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-x * ∑ j, (ψ j : ℝ))) * τ x)
    {γ₀ : ℝ} (hγ₀ : 0 ≤ γ₀) :
    let κ : ℝ := ∑ j, (ψ j : ℝ)
    let rate : ℝ≥0 := (γ₀ * ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-x * κ)) * τ x).toNNReal
    poissonMeasure rate {r} *
        (∏ k : Fin r, mtpMultivariateMeasure τ ψ (normalizedSimplex ψ hψ) {fun j ↦ n j k}) =
      (r.factorial : ℝ≥0∞)⁻¹ * ENNReal.ofReal
        (((∑ k, ∑ j, n j k).factorial : ℝ) *
          (∏ j : Fin J, ((ψ j : ℝ) / κ) ^ (∑ k, n j k) / ∏ k : Fin r, ((n j k).factorial : ℝ)) *
          ecpf (fun k ↦ ∑ j, n j k) γ₀ τ κ) := by
  intro κ rate
  set counts : Fin r → ℕ := fun k ↦ ∑ j, n j k
  set d : Fin J → ℕ := fun j ↦ ∑ k, n j k
  set N : ℕ := ∑ k, counts k
  set wt : Fin J → ℝ := fun j ↦ (ψ j : ℝ) / κ
  have hψ_pos : 0 < ∑ j, ψ j := pos_iff_ne_zero.mpr hψ
  have hκ_pos : 0 < κ := by dsimp [κ]; exact_mod_cast hψ_pos
  set Iψ := ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-x * κ)) * τ x
  have hterm (k : Fin r) : mtpMultivariateMeasure τ ψ (normalizedSimplex ψ hψ) {fun j ↦ n j k} =
      ENNReal.ofReal ((∏ j : Fin J, wt j ^ n j k / ((n j k).factorial : ℝ)) *
        (ecpfWeight τ κ (counts k) / Iψ)) := by
    rw [mtpMultivariateMeasure_singleton_of_pos (normalizedSimplex ψ hψ) hψ_pos (hcounts k)
      hτ_m hτ_nn (hint_mom k) hpos]; congr 1
    have hmtp : ((counts k).factorial : ℝ) * mtpUnivariatePMF τ κ (counts k) =
        ecpfWeight τ κ (counts k) / Iψ := (eq_div_iff hpos.ne').mpr (by
      linarith [ecpfWeight_eq_factorial_mul_psi_mul_mtp τ κ (hcounts k) hpos.ne'])
    rw [multinomialWeightReal_def, multinomial_coe_eq_div, show
      (∏ j : Fin J, ((normalizedSimplex ψ hψ).weights j : ℝ) ^ n j k) = ∏ j, wt j ^ n j k from
      Finset.prod_congr rfl fun j _ ↦ by
        simp only [normalizedSimplex_weights_apply, NNReal.coe_div, NNReal.coe_sum, wt, κ]]
    calc ((counts k).factorial : ℝ) / (∏ j, ((n j k).factorial : ℝ)) * (∏ j, wt j ^ n j k) *
            mtpUnivariatePMF τ κ (counts k)
        = ((∏ j, wt j ^ n j k) / ∏ j, ((n j k).factorial : ℝ)) *
            (((counts k).factorial : ℝ) * mtpUnivariatePMF τ κ (counts k)) := by ring
      _ = (∏ j, wt j ^ n j k / ((n j k).factorial : ℝ)) * (ecpfWeight τ κ (counts k) / Iψ) := by
          rw [hmtp, Finset.prod_div_distrib]
  have hterm_nn (k : Fin r) : 0 ≤ (∏ j : Fin J, wt j ^ n j k / ((n j k).factorial : ℝ)) *
      (ecpfWeight τ κ (counts k) / Iψ) := by
    have hew_nn : 0 ≤ ecpfWeight τ κ (counts k) := by
      rw [ecpfWeight_def]; exact setIntegral_nonneg measurableSet_Ioi fun x hx ↦
        mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hκ_pos.le _) (pow_nonneg hx.out.le _))
          (Real.exp_nonneg _)) (hτ_nn x hx)
    exact mul_nonneg (Finset.prod_nonneg fun j _ ↦ div_nonneg
      (pow_nonneg (div_nonneg (NNReal.coe_nonneg _) hκ_pos.le) _) (by positivity))
      (div_nonneg hew_nn hpos.le)
  simp_rw [hterm]
  rw [← ENNReal.ofReal_prod_of_nonneg fun k _ ↦ hterm_nn k, poissonMeasure_singleton,
    Real.coe_toNNReal _ (mul_nonneg hγ₀ hpos.le),
    ← ENNReal.ofReal_mul (div_nonneg (mul_nonneg (Real.exp_nonneg _)
      (pow_nonneg (mul_nonneg hγ₀ hpos.le) r)) (by positivity)),
    show (r.factorial : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((r.factorial : ℝ)⁻¹) by
      rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast],
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hprod_split : (∏ k : Fin r, (∏ j : Fin J, wt j ^ n j k / ((n j k).factorial : ℝ)) *
        (ecpfWeight τ κ (counts k) / Iψ)) =
      (∏ j : Fin J, wt j ^ d j / ∏ k : Fin r, ((n j k).factorial : ℝ)) *
        ((∏ k : Fin r, ecpfWeight τ κ (counts k)) / Iψ ^ r) := by
    rw [Finset.prod_mul_distrib, Finset.prod_comm]
    congr 1
    · exact Finset.prod_congr rfl fun j _ ↦ by
        rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
    · rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hNfac : (N.factorial : ℝ) ≠ 0 := by positivity
  have hI_pow : Iψ ^ r ≠ 0 := pow_ne_zero r hpos.ne'
  rw [hprod_split, ecpf_def, show ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-x * κ)) * τ x = Iψ from rfl,
    show ∑ k, counts k = N from rfl, show -(γ₀ * Iψ) = -γ₀ * Iψ by ring, mul_pow]
  field_simp [hNfac, hI_pow]; dsimp only [wt, d, counts]; ring

/-- Ordered marginal measure of `r` active clusters in the spike-and-slab HIBP equals `(r!)⁻¹`
times the multi-group ECPF measure. -/
theorem marginalSlabHIBP_ordered_eq_ecpf {X : Type*} [MeasurableSpace X] {J r : ℕ}
    (G₀ : Measure X) [IsFiniteMeasure G₀] (hG₀ : G₀ Set.univ ≠ 0)
    (ν : Fin J → Measure ℝ≥0) (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)]
    (M : Fin J → ℕ) (n : Fin J → Fin r → ℕ) (hcounts : ∀ k, 1 ≤ ∑ j, n j k)
    (a : ∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → Fin (M j) → ℝ≥0)
    {τ : ℝ → ℝ} (hτ_m : Measurable τ) (hτ_nn : ∀ x > 0, 0 ≤ τ x)
    (ψ : Fin J → ℝ≥0) (hψ : ∑ j, ψ j ≠ 0)
    (hint_mom : ∀ k, IntegrableOn
      (fun x ↦ x ^ (∑ j, n j k) * Real.exp (-x * ∑ j, (ψ j : ℝ)) * τ x) (Ioi 0))
    (hpos : 0 < ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-x * ∑ j, (ψ j : ℝ))) * τ x) :
    let κ : ℝ := ∑ j, (ψ j : ℝ); let γ₀ : ℝ := (G₀ Set.univ).toReal
    let G0_bar : Measure X := (G₀ Set.univ)⁻¹ • G₀
    let rate : ℝ≥0 := (γ₀ * ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-x * κ)) * τ x).toNNReal
    (poissonMeasure rate {r} *
      (∏ k : Fin r, mtpMultivariateMeasure τ ψ (normalizedSimplex ψ hψ) {fun j ↦ n j k}) *
        subclusterMarkLikelihood ν G M n a) • Measure.pi (fun _ : Fin r ↦ G0_bar) =
      (r.factorial : ℝ≥0∞)⁻¹ •
        ((subclusterMarkLikelihood ν G M n a * ENNReal.ofReal
          (((∑ k, ∑ j, n j k).factorial : ℝ) *
            (∏ j : Fin J, ((ψ j : ℝ) / κ) ^ (∑ k, n j k) / ∏ k : Fin r, ((n j k).factorial : ℝ)) *
            ecpf (fun k ↦ ∑ j, n j k) γ₀ τ κ)) • Measure.pi (fun _ : Fin r ↦ G0_bar)) := by
  intro κ γ₀ G0_bar rate
  let _ : IsProbabilityMeasure G0_bar :=
    ⟨by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hG₀ (measure_ne_top G₀ Set.univ)]⟩
  rw [ordered_cluster_mtp_eq_ecpf n hcounts hτ_m hτ_nn ψ hψ hint_mom hpos ENNReal.toReal_nonneg,
    smul_smul]; congr 1; ring

/-- Summing the ordered cluster marginal measure over all `r!` permutations `σ : Equiv.Perm (Fin r)`
of the cluster labels cancels `(r!)⁻¹` and yields the unordered multi-group ECPF marginal law. -/
theorem marginalSlabHIBP_sum_perm_eq_ecpf {X : Type*} [MeasurableSpace X] {J r : ℕ}
    (G₀ : Measure X) [IsFiniteMeasure G₀] (hG₀ : G₀ Set.univ ≠ 0)
    (ν : Fin J → Measure ℝ≥0) (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)]
    (M : Fin J → ℕ) (n : Fin J → Fin r → ℕ) (hcounts : ∀ k, 1 ≤ ∑ j, n j k)
    (a : ∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → Fin (M j) → ℝ≥0)
    {τ : ℝ → ℝ} (hτ_m : Measurable τ) (hτ_nn : ∀ x > 0, 0 ≤ τ x)
    (ψ : Fin J → ℝ≥0) (hψ : ∑ j, ψ j ≠ 0)
    (hint_mom : ∀ k, IntegrableOn
      (fun x ↦ x ^ (∑ j, n j k) * Real.exp (-x * ∑ j, (ψ j : ℝ)) * τ x) (Ioi 0))
    (hpos : 0 < ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-x * ∑ j, (ψ j : ℝ))) * τ x) :
    let κ : ℝ := ∑ j, (ψ j : ℝ); let γ₀ : ℝ := (G₀ Set.univ).toReal
    let G0_bar : Measure X := (G₀ Set.univ)⁻¹ • G₀
    let rate : ℝ≥0 := (γ₀ * ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-x * κ)) * τ x).toNNReal
    (∑ σ : Equiv.Perm (Fin r),
      (poissonMeasure rate {r} *
        (∏ k : Fin r,
          mtpMultivariateMeasure τ ψ (normalizedSimplex ψ hψ) {fun j ↦ n j (σ k)}) *
        subclusterMarkLikelihood ν G M (fun j k ↦ n j (σ k)) (fun j k ↦ a j (σ k))) •
        (Measure.pi fun _ : Fin r ↦ G0_bar).map (fun Y k ↦ Y (σ k))) =
      (subclusterMarkLikelihood ν G M n a * ENNReal.ofReal
        (((∑ k, ∑ j, n j k).factorial : ℝ) *
          (∏ j : Fin J, ((ψ j : ℝ) / κ) ^ (∑ k, n j k) / ∏ k : Fin r, ((n j k).factorial : ℝ)) *
          ecpf (fun k ↦ ∑ j, n j k) γ₀ τ κ)) • Measure.pi (fun _ : Fin r ↦ G0_bar) := by
  intro κ γ₀ G0_bar rate
  let _ : IsProbabilityMeasure G0_bar :=
    ⟨by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hG₀ (measure_ne_top G₀ Set.univ)]⟩
  have hterm (σ : Equiv.Perm (Fin r)) :
      (poissonMeasure rate {r} *
        (∏ k : Fin r,
          mtpMultivariateMeasure τ ψ (normalizedSimplex ψ hψ) {fun j ↦ n j (σ k)}) *
        subclusterMarkLikelihood ν G M (fun j k ↦ n j (σ k)) (fun j k ↦ a j (σ k))) •
        (Measure.pi fun _ : Fin r ↦ G0_bar).map (fun Y k ↦ Y (σ k)) =
      (r.factorial : ℝ≥0∞)⁻¹ •
        ((subclusterMarkLikelihood ν G M n a * ENNReal.ofReal
          (((∑ k, ∑ j, n j k).factorial : ℝ) *
            (∏ j : Fin J, ((ψ j : ℝ) / κ) ^ (∑ k, n j k) / ∏ k : Fin r, ((n j k).factorial : ℝ)) *
            ecpf (fun k ↦ ∑ j, n j k) γ₀ τ κ)) • Measure.pi (fun _ : Fin r ↦ G0_bar)) := by
    have hpi : (Measure.pi fun _ : Fin r ↦ G0_bar).map (fun Y k ↦ Y (σ k)) =
        Measure.pi (fun _ : Fin r ↦ G0_bar) := by
      refine (Measure.pi_eq fun B hB ↦ ?_).symm
      rw [Measure.map_apply (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (σ k)) (.univ_pi hB),
        show (fun (Y : Fin r → X) k ↦ Y (σ k)) ⁻¹' Set.pi Set.univ B =
          Set.pi Set.univ (fun k ↦ B (σ.symm k)) by
          ext Y; simp only [mem_preimage, mem_univ_pi]
          exact ⟨fun h k ↦ by simpa using h (σ.symm k), fun h k ↦ by simpa using h (σ k)⟩,
        Measure.pi_pi]; exact Equiv.prod_comp σ.symm (fun k ↦ G0_bar (B k))
    rw [hpi, Equiv.prod_comp σ fun k ↦
        mtpMultivariateMeasure τ ψ (normalizedSimplex ψ hψ) {fun j ↦ n j k},
      show subclusterMarkLikelihood ν G M (fun j k ↦ n j (σ k)) (fun j k ↦ a j (σ k)) =
        subclusterMarkLikelihood ν G M n a by
        rw [subclusterMarkLikelihood_def, subclusterMarkLikelihood_def]
        exact Finset.prod_congr rfl fun j _ ↦ Equiv.prod_comp σ
          fun k ↦ ∏ l : Fin (n j k), jointTruncMarkMeasure (ν j) (G j) (M j) {a j k l}]
    exact marginalSlabHIBP_ordered_eq_ecpf G₀ hG₀ ν G M n hcounts a hτ_m hτ_nn ψ hψ hint_mom hpos
  simp_rw [hterm]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  ext A hA; rw [smul_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))
      (ENNReal.natCast_ne_top _), one_mul]

/-- Unnormalized mark-likelihood (`Δ(a)`) equivalence for the multi-group ECPF marginal coefficient
cancelling `ψ j ^ d j`. -/
theorem marginalSlabHIBP_coeff_eq_unnormalizedMarkLikelihood {J r : ℕ}
    (ν : Fin J → Measure ℝ≥0) (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)]
    (M : Fin J → ℕ) (n : Fin J → Fin r → ℕ)
    (a : ∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → Fin (M j) → ℝ≥0)
    (ha : ∀ j k l, a j k l ∈ activeMarkEvent (M j))
    (hψ : ∀ j, ibpRate (ν j) (G j) (M j) ≠ 0 ∧ ibpRate (ν j) (G j) (M j) < ∞)
    (hκ : ∑ j : Fin J, (ibpRate (ν j) (G j) (M j)).toNNReal ≠ 0) (γ₀ : ℝ) (τ : ℝ → ℝ) :
    let ψ : Fin J → ℝ≥0 := fun j ↦ (ibpRate (ν j) (G j) (M j)).toNNReal
    let κ : ℝ := ∑ j, (ψ j : ℝ); let N : ℕ := ∑ k, ∑ j, n j k
    subclusterMarkLikelihood ν G M n a * ENNReal.ofReal
        ((N.factorial : ℝ) *
          (∏ j : Fin J, ((ψ j : ℝ) / κ) ^ (∑ k, n j k) / ∏ k : Fin r, ((n j k).factorial : ℝ)) *
          ecpf (fun k ↦ ∑ j, n j k) γ₀ τ κ) =
      unnormalizedMarkLikelihood ν G M n a * ENNReal.ofReal
        ((N.factorial : ℝ) * ecpf (fun k ↦ ∑ j, n j k) γ₀ τ κ /
          (κ ^ N * ∏ j : Fin J, ∏ k : Fin r, ((n j k).factorial : ℝ))) := by
  intro ψ κ N
  set counts : Fin r → ℕ := fun k ↦ ∑ j, n j k
  set d : Fin J → ℕ := fun j ↦ ∑ k, n j k
  set wt : Fin J → ℝ := fun j ↦ (ψ j : ℝ) / κ
  have hκ_pos : 0 < κ := by dsimp [κ]; exact_mod_cast (pos_iff_ne_zero.mpr hκ)
  have hψ_pos (j : Fin J) : 0 < (ψ j : ℝ) := by
    exact_mod_cast (pos_iff_ne_zero.mpr (ENNReal.toNNReal_ne_zero.mpr ⟨(hψ j).1, (hψ j).2.ne⟩))
  have hlik : subclusterMarkLikelihood ν G M n a =
      (∏ j : Fin J, ((ψ j : ℝ≥0∞) ^ d j)⁻¹) * unnormalizedMarkLikelihood ν G M n a := by
    rw [subclusterMarkLikelihood_def, unnormalizedMarkLikelihood_def, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hcoe : ibpRate (ν j) (G j) (M j) = (ψ j : ℝ≥0∞) := (ENNReal.coe_toNNReal (hψ j).2.ne).symm
    have h_k (k : Fin r) : (∏ l : Fin (n j k), jointTruncMarkMeasure (ν j) (G j) (M j) {a j k l}) =
        ((ψ j : ℝ≥0∞)⁻¹) ^ n j k *
          ∏ l : Fin (n j k), markSingletonIntegral (ν j) (G j) (a j k l) := by
      simp_rw [jointTruncMarkMeasure_singleton_of_mem _ _ (ha j k _), hcoe,
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp_rw [h_k, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← ENNReal.inv_pow]; rfl
  have hcancel : (∏ j : Fin J, ((ψ j : ℝ≥0∞) ^ d j)⁻¹) *
      ENNReal.ofReal (∏ j : Fin J, wt j ^ d j / ∏ k : Fin r, ((n j k).factorial : ℝ)) =
      ENNReal.ofReal (1 / (κ ^ N * ∏ j : Fin J, ∏ k : Fin r, ((n j k).factorial : ℝ))) := by
    rw [ENNReal.ofReal_prod_of_nonneg fun j _ ↦
      div_nonneg (pow_nonneg (div_nonneg (hψ_pos j).le hκ_pos.le) _) (by positivity),
      ← Finset.prod_mul_distrib]
    have hpt (j : Fin J) : ((ψ j : ℝ≥0∞) ^ d j)⁻¹ *
        ENNReal.ofReal (wt j ^ d j / ∏ k : Fin r, ((n j k).factorial : ℝ)) =
        ENNReal.ofReal ((κ ^ d j)⁻¹ / ∏ k : Fin r, ((n j k).factorial : ℝ)) := by
      rw [show ((ψ j : ℝ≥0∞) ^ d j)⁻¹ = ENNReal.ofReal (((ψ j : ℝ) ^ d j)⁻¹) by
          rw [ENNReal.ofReal_inv_of_pos (pow_pos (hψ_pos j) _),
            ENNReal.ofReal_pow (hψ_pos j).le, ENNReal.ofReal_coe_nnreal],
        ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg (hψ_pos j).le _))]
      congr 1; dsimp [wt]; rw [div_pow]
      have hne : (ψ j : ℝ) ^ d j ≠ 0 := pow_ne_zero _ (hψ_pos j).ne'
      field_simp [hne]
    refine (Finset.prod_congr rfl fun j _ ↦ hpt j).trans ?_
    rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦
      div_nonneg (inv_nonneg.mpr (pow_nonneg hκ_pos.le _)) (by positivity)]
    congr 1; rw [Finset.prod_div_distrib, Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum,
      show ∑ j, d j = N from Finset.sum_comm, inv_eq_one_div, div_div]
  rw [hlik, show ENNReal.ofReal ((N.factorial : ℝ) *
        (∏ j, wt j ^ d j / ∏ k, ((n j k).factorial : ℝ)) * ecpf counts γ₀ τ κ) =
      ENNReal.ofReal (∏ j, wt j ^ d j / ∏ k, ((n j k).factorial : ℝ)) *
        ENNReal.ofReal ((N.factorial : ℝ) * ecpf counts γ₀ τ κ) by
      rw [← ENNReal.ofReal_mul (Finset.prod_nonneg fun j _ ↦
        div_nonneg (pow_nonneg (div_nonneg (hψ_pos j).le hκ_pos.le) _) (by positivity))]
      congr 1; ring,
    show ENNReal.ofReal ((N.factorial : ℝ) * ecpf counts γ₀ τ κ /
        (κ ^ N * ∏ j, ∏ k, ((n j k).factorial : ℝ))) =
      ENNReal.ofReal (1 / (κ ^ N * ∏ j, ∏ k, ((n j k).factorial : ℝ))) *
        ENNReal.ofReal ((N.factorial : ℝ) * ecpf counts γ₀ τ κ) by
      rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring]
  calc ((∏ j, ((ψ j : ℝ≥0∞) ^ d j)⁻¹) * unnormalizedMarkLikelihood ν G M n a) *
        (ENNReal.ofReal (∏ j, wt j ^ d j / ∏ k, ((n j k).factorial : ℝ)) *
          ENNReal.ofReal ((N.factorial : ℝ) * ecpf counts γ₀ τ κ))
      = unnormalizedMarkLikelihood ν G M n a *
          (((∏ j, ((ψ j : ℝ≥0∞) ^ d j)⁻¹) *
            ENNReal.ofReal (∏ j, wt j ^ d j / ∏ k, ((n j k).factorial : ℝ))) *
            ENNReal.ofReal ((N.factorial : ℝ) * ecpf counts γ₀ τ κ)) := by ring
    _ = _ := by rw [hcancel]

/-- Generalized Gamma specialization of the unnormalized mark-likelihood marginal coefficient,
incorporating the repaired `(κ + ζ) ^ (r * α)` factor. -/
theorem marginalSlabHIBP_coeff_ggLevyDensity {J r : ℕ}
    (ν : Fin J → Measure ℝ≥0) (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)]
    (M : Fin J → ℕ) (n : Fin J → Fin r → ℕ) (hcounts : ∀ k, 1 ≤ ∑ j, n j k)
    (a : ∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → Fin (M j) → ℝ≥0)
    (ha : ∀ j k l, a j k l ∈ activeMarkEvent (M j))
    (hψ : ∀ j, ibpRate (ν j) (G j) (M j) ≠ 0 ∧ ibpRate (ν j) (G j) (M j) < ∞)
    (hκ : ∑ j : Fin J, (ibpRate (ν j) (G j) (M j)).toNNReal ≠ 0)
    {α ζ θ₀ : ℝ} (hα1 : α < 1) (hζ : 0 ≤ ζ) (hζ_pos : α ≤ 0 → 0 < ζ) (γ₀ : ℝ) :
    let ψ : Fin J → ℝ≥0 := fun j ↦ (ibpRate (ν j) (G j) (M j)).toNNReal
    let κ : ℝ := ∑ j, (ψ j : ℝ); let N : ℕ := ∑ k, ∑ j, n j k
    subclusterMarkLikelihood ν G M n a * ENNReal.ofReal
        ((N.factorial : ℝ) *
          (∏ j : Fin J, ((ψ j : ℝ) / κ) ^ (∑ k, n j k) / ∏ k : Fin r, ((n j k).factorial : ℝ)) *
          ecpf (fun k ↦ ∑ j, n j k) γ₀ (ggLevyDensity α ζ θ₀) κ) =
      unnormalizedMarkLikelihood ν G M n a * ENNReal.ofReal
        ((Real.exp (-θ₀ * γ₀ * ggLaplaceExponent α ζ κ) * θ₀ ^ r * γ₀ ^ r *
          (κ + ζ) ^ ((r : ℝ) * α - (N : ℝ)) *
          ∏ k : Fin r, Real.Gamma ((∑ j, n j k : ℕ) - α) / Real.Gamma (1 - α)) /
          ∏ j : Fin J, ∏ k : Fin r, ((n j k).factorial : ℝ)) := by
  intro ψ κ N
  have hκ_pos : 0 < κ := by dsimp [κ]; exact_mod_cast (pos_iff_ne_zero.mpr hκ)
  have hrate : 0 < κ + ζ := add_pos_of_pos_of_nonneg hκ_pos hζ
  rw [marginalSlabHIBP_coeff_eq_unnormalizedMarkLikelihood ν G M n a ha hψ hκ γ₀
    (ggLevyDensity α ζ θ₀)]; congr 2
  rw [factorial_mul_ecpf_ggLevyDensity hcounts (α := α) (ζ := ζ) (κ := κ)
      (θ₀ := θ₀) (γ₀ := γ₀) hα1 hκ_pos hζ hζ_pos,
    div_pow, Real.rpow_sub hrate, Real.rpow_natCast]
  have hκN : κ ^ N ≠ 0 := pow_ne_zero N hκ_pos.ne'
  have hrN : (κ + ζ) ^ N ≠ 0 := pow_ne_zero N hrate.ne'
  dsimp only [ψ, κ, N] at *; field_simp [hκN, hrN]

/-- Multi-group ECPF atom-partition law equals `(r! * ∏ k, ∏ j, n_{j,k}!) / ∏ j, d_j!` times the
ordered `(ξ(rate) = r, X_{j,k} = n j k, Ỹ_k)` joint cluster distribution. -/
theorem multiGroupECPF_eq_mul_ordered_cluster {X : Type*} [MeasurableSpace X] {J r : ℕ}
    (G₀ : Measure X) [IsFiniteMeasure G₀] (hG₀ : G₀ Set.univ ≠ 0)
    (n : Fin J → Fin r → ℕ) (hcounts : ∀ k, 1 ≤ ∑ j, n j k)
    {τ : ℝ → ℝ} (hτ_m : Measurable τ) (hτ_nn : ∀ x > 0, 0 ≤ τ x)
    (ψ : Fin J → ℝ≥0) (hψ : ∑ j, ψ j ≠ 0)
    (hint_mom : ∀ k, IntegrableOn
      (fun x ↦ x ^ (∑ j, n j k) * Real.exp (-x * ∑ j, (ψ j : ℝ)) * τ x) (Ioi 0))
    (hpos : 0 < ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-x * ∑ j, (ψ j : ℝ))) * τ x) :
    let κ : ℝ := ∑ j, (ψ j : ℝ); let γ₀ : ℝ := (G₀ Set.univ).toReal
    let G0_bar : Measure X := (G₀ Set.univ)⁻¹ • G₀
    let rate : ℝ≥0 := (γ₀ * ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-x * κ)) * τ x).toNNReal
    ENNReal.ofReal ((((∑ k, ∑ j, n j k).factorial : ℝ) *
        ∏ j : Fin J, (((ψ j : ℝ) / κ) ^ (∑ k, n j k) / ((∑ k, n j k).factorial : ℝ))) *
        ecpf (fun k ↦ ∑ j, n j k) γ₀ τ κ) • Measure.pi (fun _ : Fin r ↦ G0_bar) =
      ENNReal.ofReal (((r.factorial : ℝ) * ∏ k : Fin r, ∏ j : Fin J, ((n j k).factorial : ℝ)) /
        ∏ j : Fin J, ((∑ k, n j k).factorial : ℝ)) •
        ((poissonMeasure rate {r} *
          ∏ k : Fin r, mtpMultivariateMeasure τ ψ (normalizedSimplex ψ hψ) {fun j ↦ n j k}) •
          Measure.pi (fun _ : Fin r ↦ G0_bar)) := by
  intro κ γ₀ G0_bar rate
  let _ : IsProbabilityMeasure G0_bar :=
    ⟨by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hG₀ (measure_ne_top G₀ Set.univ)]⟩
  rw [ordered_cluster_mtp_eq_ecpf n hcounts hτ_m hτ_nn ψ hψ hint_mom hpos ENNReal.toReal_nonneg,
    smul_smul, show (r.factorial : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((r.factorial : ℝ)⁻¹) by
      rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast],
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  have hrfac : (r.factorial : ℝ) ≠ 0 := by positivity
  have hnfac : (∏ j : Fin J, ∏ k : Fin r, ((n j k).factorial : ℝ)) ≠ 0 := by positivity
  have hdfac : (∏ j : Fin J, ((∑ k, n j k).factorial : ℝ)) ≠ 0 := by positivity
  rw [show (∏ k : Fin r, ∏ j : Fin J, ((n j k).factorial : ℝ)) =
      ∏ j : Fin J, ∏ k : Fin r, ((n j k).factorial : ℝ) from Finset.prod_comm,
    Finset.prod_div_distrib, Finset.prod_div_distrib]
  field_simp [hrfac, hnfac, hdfac]; rfl

/-- Product disintegration of subcluster `(mark, jump)` pairs across `(j, k, l)`. -/
theorem pi_activeMarkJumpJoint_singleton_prod {J r : ℕ}
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)]
    (M : Fin J → ℕ) (hψ : ∀ j, ibpRate (ν j) (G j) (M j) ≠ 0 ∧ ibpRate (ν j) (G j) (M j) < ∞)
    (n : Fin J → Fin r → ℕ) (a : ∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → Fin (M j) → ℝ≥0)
    (S : ∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → Set ℝ≥0)
    (hS : ∀ j k l, MeasurableSet (S j k l)) :
    (Measure.pi fun idx : Σ j : Fin J, Σ k : Fin r, Fin (n j k) ↦
        (ibpRate (ν idx.1) (G idx.1) (M idx.1))⁻¹ •
          activeMarkJumpJoint (ν idx.1) (G idx.1) (M idx.1))
      (Set.pi Set.univ fun idx ↦
        ({a idx.1 idx.2.1 idx.2.2} : Set (Fin (M idx.1) → ℝ≥0)) ×ˢ S idx.1 idx.2.1 idx.2.2) =
      subclusterMarkLikelihood ν G M n a * ∏ j : Fin J, ∏ k : Fin r, ∏ l : Fin (n j k),
        groupJumpPosteriorKernel (ν j) (G j) (M j) (a j k l) (S j k l) := by
  let I := Σ j : Fin J, Σ k : Fin r, Fin (n j k)
  let _ (j : Fin J) : IsProbabilityMeasure (jointTruncMarkMeasure (ν j) (G j) (M j)) :=
    isProbabilityMeasure_jointTruncMarkMeasure (hψ j).1 (hψ j).2
  let _ (idx : I) : IsProbabilityMeasure ((ibpRate (ν idx.1) (G idx.1) (M idx.1))⁻¹ •
      activeMarkJumpJoint (ν idx.1) (G idx.1) (M idx.1)) := by
    rw [← compProd_jointTruncMarkMeasure_groupJumpPosteriorKernel _ _ (hψ idx.1).2]; infer_instance
  rw [Measure.pi_pi]
  have hpt (idx : I) : ((ibpRate (ν idx.1) (G idx.1) (M idx.1))⁻¹ •
      activeMarkJumpJoint (ν idx.1) (G idx.1) (M idx.1))
        (({a idx.1 idx.2.1 idx.2.2} : Set _) ×ˢ S idx.1 idx.2.1 idx.2.2) =
      jointTruncMarkMeasure (ν idx.1) (G idx.1) (M idx.1) {a idx.1 idx.2.1 idx.2.2} *
        groupJumpPosteriorKernel (ν idx.1) (G idx.1) (M idx.1)
          (a idx.1 idx.2.1 idx.2.2) (S idx.1 idx.2.1 idx.2.2) := by
    rw [← compProd_jointTruncMarkMeasure_groupJumpPosteriorKernel _ _ (hψ idx.1).2,
      Measure.compProd_apply_prod (measurableSet_singleton _) (hS _ _ _),
      ← lintegral_indicator (measurableSet_singleton _),
      show ({a idx.1 idx.2.1 idx.2.2} : Set _).indicator
          (fun b ↦ groupJumpPosteriorKernel (ν idx.1) (G idx.1) (M idx.1) b
            (S idx.1 idx.2.1 idx.2.2)) =
        ({a idx.1 idx.2.1 idx.2.2} : Set _).indicator
          (fun _ ↦ groupJumpPosteriorKernel (ν idx.1) (G idx.1) (M idx.1)
            (a idx.1 idx.2.1 idx.2.2) (S idx.1 idx.2.1 idx.2.2)) by
        ext b; by_cases hb : b = a idx.1 idx.2.1 idx.2.2 <;> simp [hb],
      lintegral_indicator_const (measurableSet_singleton _), mul_comm]
  simp_rw [hpt, Finset.prod_mul_distrib, subclusterMarkLikelihood_def]
  congr 1 <;> simp [Fintype.prod_sigma]

/-- Product disintegration of active `(count-vector, base-jump)` pairs across `k : Fin r`. -/
theorem pi_activeBaseClusterJoint_singleton_prod {J r : ℕ}
    (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀] (ψ : Fin J → ℝ≥0)
    (h0 : mtpTotalRate τ₀ (∑ j, ψ j) ≠ 0) (htop : mtpTotalRate τ₀ (∑ j, ψ j) < ∞)
    (n : Fin J → Fin r → ℕ) (hn : ∀ k, 0 < ∑ j, n j k)
    (hmom0 : ∀ k, baseJumpMoment τ₀ (∑ j, ψ j) (∑ j, n j k) ≠ 0)
    (B : Fin r → Set ℝ≥0) (hB : ∀ k, MeasurableSet (B k)) :
    (Measure.pi fun _ : Fin r ↦ (mtpTotalRate τ₀ (∑ j, ψ j))⁻¹ • activeBaseClusterJoint τ₀ ψ)
        (Set.pi Set.univ fun k ↦ ({fun j ↦ n j k} : Set (Fin J → ℕ)) ×ˢ B k) =
      (∏ k : Fin r, mtpMeasureNNReal τ₀ ψ {fun j ↦ n j k}) *
        (Measure.pi fun k : Fin r ↦
          baseJumpPosteriorMeasure τ₀ (∑ j, ψ j) (∑ j, n j k)) (Set.pi Set.univ B) := by
  have hκ : 0 < ∑ j, ψ j := pos_iff_ne_zero.mpr fun hz ↦ h0 (by simp [hz])
  let _ : IsProbabilityMeasure ((mtpTotalRate τ₀ (∑ j, ψ j))⁻¹ • activeBaseClusterJoint τ₀ ψ) :=
    isProbabilityMeasure_smul_activeBaseClusterJoint τ₀ ψ h0 htop
  let _ (k : Fin r) : IsProbabilityMeasure
      (baseJumpPosteriorMeasure τ₀ (∑ j, ψ j) (∑ j, n j k)) :=
    isProbabilityMeasure_baseJumpPosteriorMeasure (hmom0 k)
      (baseJumpMoment_lt_top_of_mtpTotalRate_lt_top hκ (hn k) htop)
  rw [Measure.pi_pi, Measure.pi_pi]
  simp_rw [smul_apply, smul_eq_mul,
    smul_activeBaseClusterJoint_singleton_prod τ₀ ψ (hn _)
      (baseJumpMoment_lt_top_of_mtpTotalRate_lt_top hκ (hn _) htop) (hB _),
    Finset.prod_mul_distrib]


end Papers.arxiv_2103_11407
