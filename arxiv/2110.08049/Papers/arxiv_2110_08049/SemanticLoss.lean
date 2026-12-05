module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohamed Sana and Emilio Calvanese Strinati, "Learning Semantics: An Opportunity for Effective 6G
Communications", arXiv:2110.08049 (v1), https://arxiv.org/abs/2110.08049. Original paper
copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2110_08049.SemanticChannel

import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Semantic Representation Learning Loss and Cross-Entropy Decomposition

Formalization of the true encoder posterior, expected Kullback–Leibler distortion, cross-entropy
loss decomposition, semantic representation learning objective, repaired loss decompositions and
upper bounds, and concrete counterexamples to statement discrepancies in Mohamed Sana and Emilio
Calvanese Strinati, *Learning Semantics: An Opportunity for Effective 6G Communications*
(`main.tex`, `arXiv:2110.08049v1`, Sections II.B and II.D), proved
under standard Lean axioms.

## Main declarations (in `namespace Papers.arxiv_2110_08049`)

- **True encoder posterior & expected KL divergence (`Section II.B`, Eqs. (5)–(6))**:
  `truePosterior`, `truePosterior_def`, `truePosterior_apply_of_ne_zero`,
  `truePosterior_apply_of_eq_zero`, `channelOutputPMF_mul_truePosterior`,
  `toReal_truePosterior_apply`, `expectedKLEnn`, `expectedKLEnn_def`, `expectedKL`,
  `expectedKL_def`, `expectedKLEnn_eq_klDiv_joint`, `expectedKL_nonneg`, `expectedKLEnn_ne_top`,
  `expectedKL_eq_sum`, `expectedKL_eq_joint_sum`, `expectedKL_eq_zero_iff`,
  `isMinOn_expectedKL_of_eq_truePosterior`.
- **Cross-entropy loss, conditional channel mutual information, and semantic loss
  (`Section II.D`, Eqs. (8)–(9))**: `crossEntropyLoss`, `crossEntropyLoss_def`,
  `crossEntropyLoss_eq_condEntropy_add_expectedKL`, `condEntropy_le_crossEntropyLoss`,
  `crossEntropyLoss_nonneg`, `crossEntropyLoss_eq_entropy_sub_mutualInfo_add_expectedKL`,
  `semanticRedundancy_eq_sum`, `condChannelMutualInfo`, `condChannelMutualInfo_def`,
  `condChannelMutualInfo_nonneg`, `condChannelMutualInfo_le_semanticRedundancy`,
  `condChannelMutualInfo_eq_zero_of_redundancy_zero`, `condChannelMutualInfo_det_eq_zero`,
  `channelMutualInfoNat_sub_endToEnd_eq_condChannelMutualInfo`, `semanticRepresentationLoss`,
  `semanticRepresentationLoss_def`.
- **Repaired cross-entropy decomposition, surrogate upper bound, and optimality (`Section II.D`)**:
  `crossEntropyLoss_eq_general`, `crossEntropyLoss_det_eq`, `crossEntropyLoss_det_eq_paper_iff`,
  `crossEntropyLoss_det_eq_paper_iff_injOn`, `semanticRepresentationLoss_gap_eq`,
  `semanticRepresentationLoss_le_ce_sub_mul_mi`, `semanticRepresentationLoss_eq_ce_sub_mul_mi_iff`,
  `semanticRepresentationLoss_det_eq_ce_sub_mul_mi_iff`,
  `semanticRepresentationLoss_le_of_upperBound_min`,
  `isMinOn_semanticRepresentationLoss_of_gap_zero`.
- **Counterexamples to source statement discrepancies**:
  `erratum_eq5_inverted_log_sign_counterexample`,
  `erratum_lemma2_missing_ambiguity_counterexample`,
  `erratum_lemma3_equality_and_proof_counterexample`.

## Source correspondence

All references are to `main.tex` (`arXiv:2110.08049v1`):
- Section II.B, Eq. (5) (``, lines 176–179): `truePosterior`,
  `expectedKLEnn`, `expectedKL`, `expectedKLEnn_eq_klDiv_joint`, `expectedKL_eq_sum`,
  `expectedKL_eq_joint_sum`, `expectedKL_eq_zero_iff`.
- Section II.B, Eq. (6) (``, lines 181–183):
  `isMinOn_expectedKL_of_eq_truePosterior`.
- Section II.D, Eq. (8) (``, lines 199–201): `semanticRepresentationLoss`.
- Section II.D, Eq. (9) (``, lines 203–205): `crossEntropyLoss`,
  `crossEntropyLoss_eq_condEntropy_add_expectedKL`, `condEntropy_le_crossEntropyLoss`,
  `crossEntropyLoss_nonneg`, `crossEntropyLoss_eq_entropy_sub_mutualInfo_add_expectedKL`.
- Section II.D, Lemma 2 (``, Eq. (10), ``, lines 208–217):
  `crossEntropyLoss_eq_general`, `crossEntropyLoss_det_eq`, `crossEntropyLoss_det_eq_paper_iff`,
  `crossEntropyLoss_det_eq_paper_iff_injOn`.
- Section II.D, Lemma 3 (``, Eq. (11), lines 220–229):
  `semanticRepresentationLoss_gap_eq`, `semanticRepresentationLoss_le_ce_sub_mul_mi`,
  `semanticRepresentationLoss_eq_ce_sub_mul_mi_iff`,
  `semanticRepresentationLoss_det_eq_ce_sub_mul_mi_iff`.
- Section II.D, Remark 1 (lines 233–236): `semanticRepresentationLoss_le_of_upperBound_min`,
  `isMinOn_semanticRepresentationLoss_of_gap_zero`.

## Formalization notes

- **Eq. (5) (``, `main.tex:178`)**: The expanded integral writes
  $\log(q_\vartheta(m \mid y) / p_\theta(m \mid y))$ with inverted log-ratio in place of
  $\log(p_\theta(m \mid y) / q_\vartheta(m \mid y))$. Consequently, the written sum evaluates to
  $-\mathrm{EKL}_{\theta, \vartheta} < 0 < \mathrm{EKL}_{\theta, \vartheta}$ whenever the decoder
  posterior differs from the true posterior on a supported output
  (`erratum_eq5_inverted_log_sign_counterexample`).
- **Lemma 2 (``, Eq. (10), ``, `main.tex:208-217`)**: Even for a
  deterministic encoder $x = f_\theta(m)$, the exact decomposition is
  $\mathcal{L}_{\theta, \vartheta}^{\mathrm{CE}} = H_\theta(X) + H_\theta(M \mid X) -
  I_\theta(X; Y) + \mathrm{EKL}_{\theta, \vartheta}$, omitting the semantic ambiguity term
  $H_\theta(M \mid X)$ (and for a general stochastic encoder adding
  $I_\theta(X; Y \mid M) - H_\theta(X \mid M)$). The stated identity holds for deterministic
  encoders if and only if $H_\theta(M \mid X) = 0$, i.e. $f_\theta$ is injective on
  $\mathrm{supp}(p_M)$ (`erratum_lemma2_missing_ambiguity_counterexample`).
- **Lemma 3 (``, Eq. (11), `main.tex:220-229`) and Remark 1 (`main.tex:233-236`)**:
  The upper bound $\mathcal{L}_{\theta, \vartheta}^{\alpha, \beta} \le
  \mathcal{L}_{\theta, \vartheta}^{\mathrm{CE}} - \alpha I_\theta(X; Y)$ remains valid for all
  $\beta \le 1$, with exact nonnegative gap
  $H_\theta(M \mid X) + I_\theta(X; Y \mid M) + (1 - \beta)\mathrm{EKL}_{\theta, \vartheta}$.
  However, equality holds if and only if $H_\theta(M \mid X) = 0$, $I_\theta(X; Y \mid M) = 0$, and
  $(1 - \beta)\mathrm{EKL}_{\theta, \vartheta} = 0$ (rather than $\beta = 1$ and
  $H_\theta(X \mid M) = 0$), and the proof identity should read
  $\mathcal{L}_{\theta, \vartheta}^{0, 1} = \mathcal{L}_{\theta, \vartheta}^{\mathrm{CE}} -
  H_\theta(M \mid X) - I_\theta(X; Y \mid M)$ rather than
  $\mathcal{L}_{\theta, \vartheta}^{\mathrm{CE}} - H_\theta(X \mid M)$
  (`erratum_lemma3_equality_and_proof_counterexample`). In Remark 1, minimizing the upper bound
  guarantees $\mathcal{L}_{\theta, \vartheta}^{\alpha, \beta}(\theta_0, \vartheta_0) \le
  \mathcal{L}_{\theta, \vartheta}^{\mathrm{CE}} - \alpha I_\theta(X; Y)$ across the feasible set
  and achieves global optimality of $\mathcal{L}_{\theta, \vartheta}^{\alpha, \beta}$ when the gap
  vanishes at $(\theta_0, \vartheta_0)$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2110_08049

open scoped BigOperators ENNReal NNReal
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

/-! ### Measure-kernel and finite KL helpers -/

section Helpers

private def pmfKernel {α β : Type*} [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] (W : DiscreteChannel α β) : Kernel α β :=
  ⟨fun a ↦ (W a).toMeasure, measurable_of_countable _⟩

private instance instIsMarkovKernelPmfKernel {α β : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (W : DiscreteChannel α β) :
    IsMarkovKernel (pmfKernel W) where
  isProbabilityMeasure a := by change IsProbabilityMeasure (W a).toMeasure; infer_instance

private lemma lintegral_pmf_fintype {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (f : α → ℝ≥0∞) :
    ∫⁻ x, f x ∂p.toMeasure = ∑ x : α, p x * f x := by
  rw [lintegral_fintype]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [p.toMeasure_apply_singleton x (measurableSet_singleton x), mul_comm]

private lemma toMeasure_compProd_pmfKernel {α β : Type*} [Finite α] [Finite β] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β]
    (p : PMF α) (W : DiscreteChannel α β) :
    p.toMeasure ⊗ₘ pmfKernel W = (channelJointPMF p W).toMeasure := by
  let _ : Fintype α := Fintype.ofFinite α; let _ : Fintype β := Fintype.ofFinite β
  ext s hs
  rw [Measure.compProd_apply hs, lintegral_pmf_fintype,
    (channelJointPMF p W).toMeasure_apply hs, tsum_fintype, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  change p a * (W a).toMeasure (Prod.mk a ⁻¹' s) = ∑ b : β, s.indicator (channelJointPMF p W) (a, b)
  rw [(W a).toMeasure_apply (measurable_prodMk_left hs), tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hab : (a, b) ∈ s
  · have hb : b ∈ Prod.mk a ⁻¹' s := hab; simp [hab, hb, channelJointPMF_apply]
  · have hb : b ∉ Prod.mk a ⁻¹' s := hab; simp [hab, hb]

private lemma pmf_ac_iff_support_subset {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (p q : PMF α) :
    p.toMeasure ≪ q.toMeasure ↔ p.support ⊆ q.support := by
  refine ⟨fun hac x hx ↦ ?_, fun hsub ↦ Measure.AbsolutelyContinuous.mk fun s hs hqs ↦ ?_⟩
  · rw [PMF.mem_support_iff] at hx ⊢
    intro hqx; apply hx
    have hq0 : q.toMeasure {x} = 0 := by
      rw [q.toMeasure_apply_singleton x (measurableSet_singleton x), hqx]
    have hp0 := hac hq0; rwa [p.toMeasure_apply_singleton x (measurableSet_singleton x)] at hp0
  · rw [p.toMeasure_apply hs]
    rw [q.toMeasure_apply hs, tsum_eq_zero_iff] at hqs
    refine tsum_eq_zero_iff.mpr fun x ↦ ?_
    by_cases hxs : x ∈ s
    · have hqx : q x = 0 := by simpa [hxs] using hqs x
      have hpx : p x = 0 := by by_contra hne; exact (hsub ((p.mem_support_iff x).2 hne)) hqx
      simp [hxs, hpx]
    · simp [hxs]

private lemma toReal_klDiv_pmf_eq_sum {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {r q : PMF α} (hsub : r.support ⊆ q.support) :
    (klDiv r.toMeasure q.toMeasure).toReal =
      ∑ x : α, (r x).toReal * Real.log ((r x).toReal / (q x).toReal) := by
  rw [toReal_klDiv_of_measure_eq ((pmf_ac_iff_support_subset r q).2 hsub) (by simp),
    integral_fintype (f := llr r.toMeasure q.toMeasure) (μ := r.toMeasure) Integrable.of_finite]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [smul_eq_mul, Measure.real,
    r.toMeasure_apply_singleton x (measurableSet_singleton x)]
  by_cases hrx : r x = 0
  · simp [hrx]
  · have hq_meas : q.toMeasure {x} ≠ 0 := by
      rw [q.toMeasure_apply_singleton x (measurableSet_singleton x)]
      exact hsub ((r.mem_support_iff x).2 hrx)
    rw [Measure.llr_eq_log_real_div_real_singleton _ _ x hq_meas (measure_ne_top _ _),
      Measure.real, Measure.real, r.toMeasure_apply_singleton x (measurableSet_singleton x),
      q.toMeasure_apply_singleton x (measurableSet_singleton x)]

private lemma channelOutputPMF_ne_zero_of_mul_ne_zero {M Y : Type*} [Finite M] (pM : PMF M)
    (We2e : DiscreteChannel M Y) {m : M} {y : Y} (h : pM m * We2e m y ≠ 0) :
    channelOutputPMF pM We2e y ≠ 0 := by
  let _ : Fintype M := Fintype.ofFinite M
  intro hy
  apply h
  have hle : pM m * We2e m y ≤ channelOutputPMF pM We2e y := by
    rw [channelOutputPMF_apply_fintype]
    exact Finset.single_le_sum (f := fun m' : M ↦ pM m' * We2e m' y)
      (fun _ _ ↦ zero_le) (Finset.mem_univ m)
  exact le_antisymm (hle.trans_eq hy) zero_le

private lemma klDiv_map_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : α ≃ᵐ β) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

end Helpers

/-! ### True encoder posterior and expected Kullback–Leibler divergence -/

section TruePosteriorAndExpectedKL

variable {M Y : Type*}

/-- True Bayesian encoder posterior $p_\theta(m \mid y) = p_M(m) W_{\mathrm{e2e}}(y \mid m) /
p_\theta(y)$ on supported outputs $y$, defaulting to the prior `pM` when $p_\theta(y) = 0$. -/
def truePosterior [Fintype M] (pM : PMF M) (We2e : DiscreteChannel M Y) : DiscreteChannel Y M :=
  fun y ↦ @dite (PMF M) (channelOutputPMF pM We2e y = 0) (Classical.propDecidable _)
    (fun _ ↦ pM)
    (fun hy ↦ PMF.ofFintype (fun m ↦ (pM m * We2e m y) / channelOutputPMF pM We2e y) (by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← channelOutputPMF_apply_fintype,
        ENNReal.mul_inv_cancel hy ((channelOutputPMF pM We2e).apply_ne_top y)]))

lemma truePosterior_def [Fintype M] (pM : PMF M) (We2e : DiscreteChannel M Y) :
    truePosterior pM We2e =
      fun y ↦ @dite (PMF M) (channelOutputPMF pM We2e y = 0) (Classical.propDecidable _)
        (fun _ ↦ pM)
        (fun hy ↦ PMF.ofFintype (fun m ↦ (pM m * We2e m y) / channelOutputPMF pM We2e y) (by
          simp_rw [div_eq_mul_inv]
          rw [← Finset.sum_mul, ← channelOutputPMF_apply_fintype,
            ENNReal.mul_inv_cancel hy ((channelOutputPMF pM We2e).apply_ne_top y)])) := rfl

/-- When the marginal output probability vanishes at `y`, `truePosterior pM We2e y` equals `pM`. -/
theorem truePosterior_apply_of_eq_zero [Fintype M] (pM : PMF M) (We2e : DiscreteChannel M Y)
    {y : Y} (hy : channelOutputPMF pM We2e y = 0) :
    truePosterior pM We2e y = pM := by
  rw [truePosterior_def]; dsimp only; exact dite_eq_left hy

/-- On any supported output `y` (`channelOutputPMF pM We2e y ≠ 0`), `truePosterior pM We2e y m`
equals `(pM m * We2e m y) / channelOutputPMF pM We2e y`. -/
theorem truePosterior_apply_of_ne_zero [Fintype M] (pM : PMF M) (We2e : DiscreteChannel M Y)
    {y : Y} (hy : channelOutputPMF pM We2e y ≠ 0) (m : M) :
    truePosterior pM We2e y m = (pM m * We2e m y) / channelOutputPMF pM We2e y := by
  rw [truePosterior_def]; dsimp only; rw [dite_eq_right hy, PMF.ofFintype_apply]

/-- Bayes' product identity
`channelOutputPMF pM We2e y * truePosterior pM We2e y m = pM m * We2e m y` for all `m, y`. -/
theorem channelOutputPMF_mul_truePosterior [Fintype M] (pM : PMF M) (We2e : DiscreteChannel M Y)
    (m : M) (y : Y) :
    channelOutputPMF pM We2e y * truePosterior pM We2e y m = pM m * We2e m y := by
  by_cases hy : channelOutputPMF pM We2e y = 0
  · rw [hy, zero_mul]
    by_contra hne
    exact channelOutputPMF_ne_zero_of_mul_ne_zero pM We2e (Ne.symm hne) hy
  · rw [truePosterior_apply_of_ne_zero pM We2e hy m,
      ENNReal.mul_div_cancel hy ((channelOutputPMF pM We2e).apply_ne_top y)]

/-- Real-valued pointwise formula for `(truePosterior pM We2e y m).toReal` on supported outputs. -/
theorem toReal_truePosterior_apply [Fintype M] (pM : PMF M) (We2e : DiscreteChannel M Y)
    {y : Y} (hy : channelOutputPMF pM We2e y ≠ 0) (m : M) :
    (truePosterior pM We2e y m).toReal =
      ((pM m).toReal * (We2e m y).toReal) / (channelOutputPMF pM We2e y).toReal := by
  rw [truePosterior_apply_of_ne_zero pM We2e hy m, ENNReal.toReal_div, ENNReal.toReal_mul]

/-- Extended-nonnegative expected Kullback–Leibler distortion
$\mathbb{E}_y[\mathrm{KL}(p_\theta(\cdot \mid y) \Vert q_\vartheta(\cdot \mid y))]$
in $[0, \infty]$. -/
def expectedKLEnn [Fintype M] [MeasurableSpace M] [MeasurableSpace Y]
    (pM : PMF M) (We2e : DiscreteChannel M Y) (qDec : DiscreteChannel Y M) : ℝ≥0∞ :=
  ∫⁻ y, klDiv (truePosterior pM We2e y).toMeasure (qDec y).toMeasure
    ∂(channelOutputPMF pM We2e).toMeasure

lemma expectedKLEnn_def [Fintype M] [MeasurableSpace M] [MeasurableSpace Y]
    (pM : PMF M) (We2e : DiscreteChannel M Y) (qDec : DiscreteChannel Y M) :
    expectedKLEnn pM We2e qDec =
      ∫⁻ y, klDiv (truePosterior pM We2e y).toMeasure (qDec y).toMeasure
        ∂(channelOutputPMF pM We2e).toMeasure := rfl

/-- Real-valued expected Kullback–Leibler distortion $\mathrm{EKL}_{\theta, \vartheta}$. -/
def expectedKL [Fintype M] [MeasurableSpace M] [MeasurableSpace Y]
    (pM : PMF M) (We2e : DiscreteChannel M Y) (qDec : DiscreteChannel Y M) : ℝ :=
  (expectedKLEnn pM We2e qDec).toReal

lemma expectedKL_def [Fintype M] [MeasurableSpace M] [MeasurableSpace Y]
    (pM : PMF M) (We2e : DiscreteChannel M Y) (qDec : DiscreteChannel Y M) :
    expectedKL pM We2e qDec = (expectedKLEnn pM We2e qDec).toReal := rfl

/-- Joint-measure KL representation of `expectedKLEnn`: expected posterior KL equals the KL
divergence between the true joint law $P(M, Y)$ and the decoder-induced joint law
$P(Y) Q(M \mid Y)$. -/
theorem expectedKLEnn_eq_klDiv_joint [Fintype M] [Finite Y] [MeasurableSpace M]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (pM : PMF M) (We2e : DiscreteChannel M Y) (qDec : DiscreteChannel Y M) :
    expectedKLEnn pM We2e qDec =
      klDiv (channelJointPMF pM We2e).toMeasure
        ((channelJointPMF (channelOutputPMF pM We2e) qDec).map Prod.swap).toMeasure := by
  let _ : Fintype Y := Fintype.ofFinite Y
  have hcomp : expectedKLEnn pM We2e qDec =
      klDiv (channelJointPMF (channelOutputPMF pM We2e) (truePosterior pM We2e)).toMeasure
        (channelJointPMF (channelOutputPMF pM We2e) qDec).toMeasure := by
    rw [expectedKLEnn_def,
      ← toMeasure_compProd_pmfKernel (channelOutputPMF pM We2e) (truePosterior pM We2e),
      ← toMeasure_compProd_pmfKernel (channelOutputPMF pM We2e) qDec,
      TauCeti.klDiv_compProd_right]
    rfl
  have hswap : channelJointPMF (channelOutputPMF pM We2e) (truePosterior pM We2e) =
      (channelJointPMF pM We2e).map Prod.swap := by
    classical
    ext ⟨y, m⟩
    rw [channelJointPMF_apply, channelOutputPMF_mul_truePosterior, PMF.map_apply,
      tsum_eq_single (m, y)]
    · simp [channelJointPMF_apply]
    · rintro ⟨m', y'⟩ hne
      have hne' : (y, m) ≠ (y', m') := fun h ↦
        hne (Prod.ext (Prod.mk.inj h).2.symm (Prod.mk.inj h).1.symm)
      simp [hne']
  rw [hcomp, hswap, ← klDiv_map_measurableEquiv _ _ MeasurableEquiv.prodComm,
    PMF.toMeasure_map _ _ MeasurableEquiv.prodComm.measurable,
    PMF.toMeasure_map _ _ MeasurableEquiv.prodComm.measurable, PMF.map_comp]
  have hid : ((MeasurableEquiv.prodComm : Y × M ≃ᵐ M × Y) ∘ Prod.swap) = id := by
    ext ⟨m, y⟩ <;> rfl
  rw [hid, PMF.map_id]; rfl

/-- Expected Kullback–Leibler distortion is unconditionally nonnegative. -/
theorem expectedKL_nonneg [Fintype M] [MeasurableSpace M] [MeasurableSpace Y]
    (pM : PMF M) (We2e : DiscreteChannel M Y) (qDec : DiscreteChannel Y M) :
    0 ≤ expectedKL pM We2e qDec := by
  rw [expectedKL_def]; exact ENNReal.toReal_nonneg

private lemma truePosterior_support_subset [Fintype M] (pM : PMF M) (We2e : DiscreteChannel M Y)
    (qDec : DiscreteChannel Y M) (hsupp : ∀ m y, pM m ≠ 0 → We2e m y ≠ 0 → qDec y m ≠ 0)
    {y : Y} (hy : channelOutputPMF pM We2e y ≠ 0) :
    (truePosterior pM We2e y).support ⊆ (qDec y).support := by
  intro m hm
  rw [PMF.mem_support_iff, truePosterior_apply_of_ne_zero pM We2e hy m] at hm
  have hmul : pM m * We2e m y ≠ 0 := fun h0 ↦ hm (by simp [h0])
  rw [PMF.mem_support_iff]
  exact hsupp m y (left_ne_zero_of_mul hmul) (right_ne_zero_of_mul hmul)

private lemma channelOutput_mul_klDiv_ne_top [Fintype M] [MeasurableSpace M]
    [MeasurableSingletonClass M] (pM : PMF M) (We2e : DiscreteChannel M Y)
    (qDec : DiscreteChannel Y M) (hsupp : ∀ m y, pM m ≠ 0 → We2e m y ≠ 0 → qDec y m ≠ 0)
    (y : Y) :
    channelOutputPMF pM We2e y *
      klDiv (truePosterior pM We2e y).toMeasure (qDec y).toMeasure ≠ ∞ := by
  by_cases hy : channelOutputPMF pM We2e y = 0
  · simp [hy]
  · exact ENNReal.mul_ne_top ((channelOutputPMF pM We2e).apply_ne_top y)
      (klDiv_ne_top
        ((pmf_ac_iff_support_subset _ _).2 (truePosterior_support_subset pM We2e qDec hsupp hy))
        Integrable.of_finite)

/-- Under the support condition `hsupp`, `expectedKLEnn pM We2e qDec` is finite (`≠ ∞`). -/
theorem expectedKLEnn_ne_top [Fintype M] [Finite Y] [MeasurableSpace M]
    [MeasurableSingletonClass M] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (pM : PMF M) (We2e : DiscreteChannel M Y) (qDec : DiscreteChannel Y M)
    (hsupp : ∀ m y, pM m ≠ 0 → We2e m y ≠ 0 → qDec y m ≠ 0) :
    expectedKLEnn pM We2e qDec ≠ ∞ := by
  let _ : Fintype Y := Fintype.ofFinite Y
  rw [expectedKLEnn_def, lintegral_pmf_fintype, ENNReal.sum_ne_top]
  exact fun y _ ↦ channelOutput_mul_klDiv_ne_top pM We2e qDec hsupp y

/-- Under `hsupp`, `expectedKL` expands as the output-weighted finite sum of posterior KL
divergences. -/
theorem expectedKL_eq_sum [Fintype M] [Fintype Y] [MeasurableSpace M]
    [MeasurableSingletonClass M] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (pM : PMF M) (We2e : DiscreteChannel M Y) (qDec : DiscreteChannel Y M)
    (hsupp : ∀ m y, pM m ≠ 0 → We2e m y ≠ 0 → qDec y m ≠ 0) :
    expectedKL pM We2e qDec =
      ∑ y : Y, (channelOutputPMF pM We2e y).toReal *
        ∑ m : M, (truePosterior pM We2e y m).toReal *
          Real.log ((truePosterior pM We2e y m).toReal / (qDec y m).toReal) := by
  rw [expectedKL_def, expectedKLEnn_def, lintegral_pmf_fintype,
    ENNReal.toReal_sum fun y _ ↦ channelOutput_mul_klDiv_ne_top pM We2e qDec hsupp y]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : channelOutputPMF pM We2e y = 0
  · simp [hy]
  · rw [ENNReal.toReal_mul,
      toReal_klDiv_pmf_eq_sum (truePosterior_support_subset pM We2e qDec hsupp hy)]

/-- Under `hsupp`, `expectedKL` equals the joint-weighted finite double sum over `M` and `Y`. -/
theorem expectedKL_eq_joint_sum [Fintype M] [Fintype Y] [MeasurableSpace M]
    [MeasurableSingletonClass M] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (pM : PMF M) (We2e : DiscreteChannel M Y) (qDec : DiscreteChannel Y M)
    (hsupp : ∀ m y, pM m ≠ 0 → We2e m y ≠ 0 → qDec y m ≠ 0) :
    expectedKL pM We2e qDec =
      ∑ m : M, ∑ y : Y, (pM m * We2e m y).toReal *
        Real.log ((truePosterior pM We2e y m).toReal / (qDec y m).toReal) := by
  rw [expectedKL_eq_sum pM We2e qDec hsupp]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← mul_assoc, ← ENNReal.toReal_mul, channelOutputPMF_mul_truePosterior]

/-- Under `hsupp`, `expectedKL pM We2e qDec` vanishes if and only if the decoder posterior agrees
with `truePosterior pM We2e` on every supported channel output `y`. -/
theorem expectedKL_eq_zero_iff [Fintype M] [Finite Y] [MeasurableSpace M]
    [MeasurableSingletonClass M] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (pM : PMF M) (We2e : DiscreteChannel M Y) (qDec : DiscreteChannel Y M)
    (hsupp : ∀ m y, pM m ≠ 0 → We2e m y ≠ 0 → qDec y m ≠ 0) :
    expectedKL pM We2e qDec = 0 ↔
      ∀ y : Y, channelOutputPMF pM We2e y ≠ 0 → qDec y = truePosterior pM We2e y := by
  let _ : Fintype Y := Fintype.ofFinite Y
  rw [expectedKL_def, ENNReal.toReal_eq_zero_iff,
    or_iff_left (expectedKLEnn_ne_top pM We2e qDec hsupp), expectedKLEnn_def,
    lintegral_pmf_fintype, Finset.sum_eq_zero_iff]
  refine ⟨fun h y hy ↦ ?_, fun h y _ ↦ ?_⟩
  · have h0 := h y (Finset.mem_univ y)
    rw [mul_eq_zero, or_iff_right hy, klDiv_eq_zero_iff, PMF.toMeasure_inj] at h0
    exact h0.symm
  · by_cases hy : channelOutputPMF pM We2e y = 0
    · simp [hy]
    · rw [h y hy, klDiv_self, mul_zero]

/-- Global optimality of matching the true encoder posterior: any parameter pair `(θ₀, ϑ₀)` whose
decoder agrees with `truePosterior pM (We2e θ₀)` on supported outputs minimizes `expectedKL` on
any constraint set `S`. -/
theorem isMinOn_expectedKL_of_eq_truePosterior {Θ Ψ : Type*} [Fintype M] [Finite Y]
    [MeasurableSpace M] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (pM : PMF M) (We2e : Θ → DiscreteChannel M Y) (qDec : Ψ → DiscreteChannel Y M)
    (S : Set (Θ × Ψ)) {θ₀ : Θ} {ϑ₀ : Ψ}
    (hpost : ∀ y : Y, channelOutputPMF pM (We2e θ₀) y ≠ 0 →
      qDec ϑ₀ y = truePosterior pM (We2e θ₀) y) :
    IsMinOn (fun p : Θ × Ψ ↦ expectedKL pM (We2e p.1) (qDec p.2)) S (θ₀, ϑ₀) := by
  let _ : Fintype Y := Fintype.ofFinite Y
  intro p _
  change expectedKL pM (We2e θ₀) (qDec ϑ₀) ≤ expectedKL pM (We2e p.1) (qDec p.2)
  have hzero : expectedKL pM (We2e θ₀) (qDec ϑ₀) = 0 := by
    rw [expectedKL_def, expectedKLEnn_def, lintegral_pmf_fintype]
    have hsum : (∑ y : Y, channelOutputPMF pM (We2e θ₀) y *
        klDiv (truePosterior pM (We2e θ₀) y).toMeasure (qDec ϑ₀ y).toMeasure) = 0 := by
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      by_cases hy : channelOutputPMF pM (We2e θ₀) y = 0
      · simp [hy]
      · rw [hpost y hy, klDiv_self, mul_zero]
    rw [hsum, ENNReal.toReal_zero]
  rw [hzero]
  exact expectedKL_nonneg pM (We2e p.1) (qDec p.2)

end TruePosteriorAndExpectedKL

/-! ### Cross-entropy loss, conditional channel mutual information, and semantic loss -/

section CrossEntropyAndSemanticLoss

variable {M X Y : Type*}

/-- End-to-end cross-entropy loss
$\mathcal{L}_{\theta, \vartheta}^{\mathrm{CE}} =
-\sum_{m \in M} \sum_{y \in Y} p_M(m) W_{\mathrm{e2e}}(y \mid m) \log q_{\mathrm{dec}}(m \mid y)$.
-/
def crossEntropyLoss [Fintype M] [Fintype Y] (pM : PMF M) (We2e : DiscreteChannel M Y)
    (qDec : DiscreteChannel Y M) : ℝ :=
  - ∑ m : M, ∑ y : Y, (pM m * We2e m y).toReal * Real.log (qDec y m).toReal

lemma crossEntropyLoss_def [Fintype M] [Fintype Y] (pM : PMF M) (We2e : DiscreteChannel M Y)
    (qDec : DiscreteChannel Y M) :
    crossEntropyLoss pM We2e qDec =
      - ∑ m : M, ∑ y : Y, (pM m * We2e m y).toReal * Real.log (qDec y m).toReal := rfl

/-- Cross-entropy loss is unconditionally nonnegative. -/
theorem crossEntropyLoss_nonneg [Fintype M] [Fintype Y] (pM : PMF M) (We2e : DiscreteChannel M Y)
    (qDec : DiscreteChannel Y M) :
    0 ≤ crossEntropyLoss pM We2e qDec := by
  rw [crossEntropyLoss_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_nonneg fun m _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_nonneg fun y _ ↦ neg_nonneg.2 ?_
  exact mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg
    (Real.log_nonpos ENNReal.toReal_nonneg
      (ENNReal.toReal_mono ENNReal.one_ne_top ((qDec y).coe_le_one m)))

/-- Under `hsupp`, cross-entropy loss decomposes as conditional source entropy given the channel
output plus expected posterior KL distortion:
$\mathcal{L}^{\mathrm{CE}} = H(M \mid Y) + \mathrm{EKL}$. -/
theorem crossEntropyLoss_eq_condEntropy_add_expectedKL [Fintype M] [Fintype Y]
    [MeasurableSpace M] [MeasurableSingletonClass M] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (pM : PMF M) (We2e : DiscreteChannel M Y)
    (qDec : DiscreteChannel Y M) (hsupp : ∀ m y, pM m ≠ 0 → We2e m y ≠ 0 → qDec y m ≠ 0) :
    crossEntropyLoss pM We2e qDec =
      condEntropyReal (channelJointPMF pM We2e).toMeasure + expectedKL pM We2e qDec := by
  let ρ : Measure (M × Y) := (channelJointPMF pM We2e).toMeasure
  have hsnd : ρ.snd = (channelOutputPMF pM We2e).toMeasure := by
    rw [Measure.snd, PMF.toMeasure_map _ _ measurable_snd, map_snd_channelJointPMF]
  have hcond : condEntropyReal ρ =
      ∑ m : M, ∑ y : Y, (pM m * We2e m y).toReal *
        Real.log ((channelOutputPMF pM We2e y).toReal / (pM m * We2e m y).toReal) := by
    rw [condEntropyReal_def, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hsnd, Measure.real, Measure.real,
      (channelJointPMF pM We2e).toMeasure_apply_singleton _ (measurableSet_singleton _),
      (channelOutputPMF pM We2e).toMeasure_apply_singleton _ (measurableSet_singleton _),
      channelJointPMF_apply]
  rw [crossEntropyLoss_def, hcond, expectedKL_eq_joint_sum pM We2e qDec hsupp,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hmy : pM m * We2e m y = 0
  · simp [hmy]
  · have hy : channelOutputPMF pM We2e y ≠ 0 :=
      channelOutputPMF_ne_zero_of_mul_ne_zero pM We2e hmy
    have hq : qDec y m ≠ 0 := hsupp m y (left_ne_zero_of_mul hmy) (right_ne_zero_of_mul hmy)
    have ha_pos : 0 < (pM m * We2e m y).toReal :=
      ENNReal.toReal_pos hmy (ENNReal.mul_ne_top (pM.apply_ne_top m) ((We2e m).apply_ne_top y))
    have hb_pos : 0 < (channelOutputPMF pM We2e y).toReal :=
      ENNReal.toReal_pos hy ((channelOutputPMF pM We2e).apply_ne_top y)
    have hd_pos : 0 < (qDec y m).toReal := ENNReal.toReal_pos hq ((qDec y).apply_ne_top m)
    have hc_eq : (truePosterior pM We2e y m).toReal =
        (pM m * We2e m y).toReal / (channelOutputPMF pM We2e y).toReal := by
      rw [toReal_truePosterior_apply pM We2e hy m, ENNReal.toReal_mul]
    rw [hc_eq, Real.log_div hb_pos.ne' ha_pos.ne',
      Real.log_div (div_pos ha_pos hb_pos).ne' hd_pos.ne',
      Real.log_div ha_pos.ne' hb_pos.ne']
    ring

/-- Under `hsupp`, conditional source entropy $H(M \mid Y)$ is a lower bound on
`crossEntropyLoss`. -/
theorem condEntropy_le_crossEntropyLoss [Fintype M] [Fintype Y]
    [MeasurableSpace M] [MeasurableSingletonClass M] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (pM : PMF M) (We2e : DiscreteChannel M Y)
    (qDec : DiscreteChannel Y M) (hsupp : ∀ m y, pM m ≠ 0 → We2e m y ≠ 0 → qDec y m ≠ 0) :
    condEntropyReal (channelJointPMF pM We2e).toMeasure ≤ crossEntropyLoss pM We2e qDec := by
  linarith [crossEntropyLoss_eq_condEntropy_add_expectedKL pM We2e qDec hsupp,
    expectedKL_nonneg pM We2e qDec]

/-- Under `hsupp`, cross-entropy loss decomposes as source entropy minus end-to-end mutual
information plus expected posterior KL distortion:
$\mathcal{L}^{\mathrm{CE}} = H(M) - I(M; Y) + \mathrm{EKL}$. -/
theorem crossEntropyLoss_eq_entropy_sub_mutualInfo_add_expectedKL [Fintype M] [Fintype Y]
    [MeasurableSpace M] [MeasurableSingletonClass M] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (pM : PMF M) (We2e : DiscreteChannel M Y)
    (qDec : DiscreteChannel Y M) (hsupp : ∀ m y, pM m ≠ 0 → We2e m y ≠ 0 → qDec y m ≠ 0) :
    crossEntropyLoss pM We2e qDec =
      pmfShannonEntropyReal pM - channelMutualInfoNat pM We2e + expectedKL pM We2e qDec := by
  let ρ : Measure (M × Y) := (channelJointPMF pM We2e).toMeasure
  have hfst : ρ.fst = pM.toMeasure := by
    rw [Measure.fst, PMF.toMeasure_map _ _ measurable_fst, map_fst_channelJointPMF]
  have hmi : channelMutualInfoNat pM We2e = pmfShannonEntropyReal pM - condEntropyReal ρ := by
    rw [channelMutualInfoNat_def]
    have h1 := toReal_mutualInfo_eq ρ
    have h2 := shannonEntropyReal_eq_snd_add_condEntropyReal ρ
    rw [hfst, shannonEntropyReal_toMeasure] at h1
    linarith
  rw [crossEntropyLoss_eq_condEntropy_add_expectedKL pM We2e qDec hsupp]
  linarith

/-- Explicit conditional-entropy expectation formula for semantic redundancy:
$H_\theta(X \mid M) = \sum_{m \in M} p_M(m) H(W_{\mathrm{enc}}(\cdot \mid m))$. -/
theorem semanticRedundancy_eq_sum [Fintype M] [Fintype X] [MeasurableSpace M]
    [MeasurableSingletonClass M] [MeasurableSpace X] [MeasurableSingletonClass X]
    (pM : PMF M) (Wenc : DiscreteChannel M X) :
    semanticRedundancy pM Wenc = ∑ m : M, (pM m).toReal * pmfShannonEntropyReal (Wenc m) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 := encoderMutualInfo_eq_sub_semanticRedundancy pM Wenc
  have h2 := encoderMutualInfoBits_eq_channelMutualInfo pM Wenc
  rw [encoderMutualInfoBits_def, div_eq_iff hlog.ne', channelMutualInfo_def,
    div_mul_cancel₀ _ hlog.ne', ← stochasticSymbolPMF_def] at h2
  linarith

/-- Conditional channel mutual information $I_\theta(X; Y \mid M)$ in natural units (nats):
$\sum_{m \in M} p_M(m)\, I(W_{\mathrm{enc}}(\cdot \mid m), W_{\mathrm{ch}}) \log 2$. -/
def condChannelMutualInfo [Fintype M] [Fintype X] [Fintype Y]
    (pM : PMF M) (Wenc : DiscreteChannel M X) (Wch : DiscreteChannel X Y) : ℝ :=
  ∑ m : M, (pM m).toReal * (channelMutualInfo (Wenc m) Wch * Real.log 2)

lemma condChannelMutualInfo_def [Fintype M] [Fintype X] [Fintype Y]
    (pM : PMF M) (Wenc : DiscreteChannel M X) (Wch : DiscreteChannel X Y) :
    condChannelMutualInfo pM Wenc Wch =
      ∑ m : M, (pM m).toReal * (channelMutualInfo (Wenc m) Wch * Real.log 2) := rfl

/-- Conditional channel mutual information $I_\theta(X; Y \mid M)$ is nonnegative. -/
theorem condChannelMutualInfo_nonneg [Fintype M] [Fintype X] [Fintype Y]
    (pM : PMF M) (Wenc : DiscreteChannel M X) (Wch : DiscreteChannel X Y) :
    0 ≤ condChannelMutualInfo pM Wenc Wch := by
  rw [condChannelMutualInfo_def]
  exact Finset.sum_nonneg fun m _ ↦
    mul_nonneg ENNReal.toReal_nonneg
      (mul_nonneg (channelMutualInfo_nonneg _ _) (Real.log_pos (by norm_num)).le)

/-- Conditional channel mutual information never exceeds semantic redundancy:
$I_\theta(X; Y \mid M) \le H_\theta(X \mid M)$. -/
theorem condChannelMutualInfo_le_semanticRedundancy [Fintype M] [Fintype X] [Fintype Y]
    [MeasurableSpace M] [MeasurableSingletonClass M] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (pM : PMF M) (Wenc : DiscreteChannel M X) (Wch : DiscreteChannel X Y) :
    condChannelMutualInfo pM Wenc Wch ≤ semanticRedundancy pM Wenc := by
  rw [condChannelMutualInfo_def, semanticRedundancy_eq_sum]
  refine Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  rw [← channelMutualInfoNat_eq_channelMutualInfo_mul_log]
  exact channelMutualInfoNat_le_entropy_X (Wenc m) Wch

/-- When semantic redundancy vanishes ($H_\theta(X \mid M) = 0$), conditional channel mutual
information also vanishes: $I_\theta(X; Y \mid M) = 0$. -/
theorem condChannelMutualInfo_eq_zero_of_redundancy_zero [Fintype M] [Fintype X] [Fintype Y]
    [MeasurableSpace M] [MeasurableSingletonClass M] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (pM : PMF M) (Wenc : DiscreteChannel M X) (Wch : DiscreteChannel X Y)
    (hred : semanticRedundancy pM Wenc = 0) :
    condChannelMutualInfo pM Wenc Wch = 0 :=
  le_antisymm ((condChannelMutualInfo_le_semanticRedundancy pM Wenc Wch).trans_eq hred)
    (condChannelMutualInfo_nonneg pM Wenc Wch)

/-- For any deterministic encoder $x = f(m)$, conditional channel mutual information vanishes:
$I_\theta(X; Y \mid M) = 0$. -/
theorem condChannelMutualInfo_det_eq_zero [Fintype M] [Fintype X] [Fintype Y]
    (pM : PMF M) (f : M → X) (Wch : DiscreteChannel X Y) :
    condChannelMutualInfo pM (fun m ↦ PMF.pure (f m)) Wch = 0 := by
  rw [condChannelMutualInfo_def]
  exact Finset.sum_eq_zero fun m _ ↦ by simp [channelMutualInfo_pure]

/-- Markov-chain mutual information identity for $M \to X \to Y$:
$I_\theta(X; Y) - I(M; Y) = I_\theta(X; Y \mid M)$. -/
theorem channelMutualInfoNat_sub_endToEnd_eq_condChannelMutualInfo [Fintype M] [Fintype X]
    [Fintype Y] [MeasurableSpace M] [MeasurableSingletonClass M] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (pM : PMF M) (Wenc : DiscreteChannel M X) (Wch : DiscreteChannel X Y) :
    channelMutualInfoNat (stochasticSymbolPMF pM Wenc) Wch -
        channelMutualInfoNat pM (fun m ↦ (Wenc m).bind Wch) =
      condChannelMutualInfo pM Wenc Wch := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let We2e : DiscreteChannel M Y := fun m ↦ (Wenc m).bind Wch
  let pX : PMF X := stochasticSymbolPMF pM Wenc
  have hout : channelOutputPMF pM We2e = channelOutputPMF pX Wch := by
    change pM.bind (fun m ↦ (Wenc m).bind Wch) = (pM.bind Wenc).bind Wch
    exact (PMF.bind_bind pM Wenc Wch).symm
  rw [channelMutualInfoNat_eq_channelMutualInfo_mul_log,
    channelMutualInfoNat_eq_channelMutualInfo_mul_log, ← sub_mul,
    channelMutualInfo_def, channelMutualInfo_def, hout, ← sub_div,
    div_mul_cancel₀ _ hlog.ne', condChannelMutualInfo_def]
  have hsplit : (∑ x : X, (pX x).toReal * pmfShannonEntropyReal (Wch x)) =
      ∑ m : M, (pM m).toReal * ∑ x : X, (Wenc m x).toReal * pmfShannonEntropyReal (Wch x) := by
    simp_rw [pX, stochasticSymbolPMF_def, toReal_channelOutputPMF_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hsplit, sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [channelMutualInfo_def, div_mul_cancel₀ _ hlog.ne']
  change (pM m).toReal * pmfShannonEntropyReal (channelOutputPMF (Wenc m) Wch) - _ = _
  ring

/-- Semantic representation learning loss objective
$\mathcal{L}_{\theta, \vartheta}^{\alpha, \beta} = I_\theta(X; M) - (1 + \alpha) I_\theta(X; Y) +
\beta \mathrm{EKL}_{\theta, \vartheta}$. -/
def semanticRepresentationLoss [Fintype M] [MeasurableSpace M] [MeasurableSpace X]
    [MeasurableSpace Y] (pM : PMF M) (Wenc : DiscreteChannel M X) (Wch : DiscreteChannel X Y)
    (qDec : DiscreteChannel Y M) (α β : ℝ) : ℝ :=
  encoderMutualInfo pM Wenc - (1 + α) * channelMutualInfoNat (stochasticSymbolPMF pM Wenc) Wch +
    β * expectedKL pM (fun m ↦ (Wenc m).bind Wch) qDec

lemma semanticRepresentationLoss_def [Fintype M] [MeasurableSpace M] [MeasurableSpace X]
    [MeasurableSpace Y] (pM : PMF M) (Wenc : DiscreteChannel M X) (Wch : DiscreteChannel X Y)
    (qDec : DiscreteChannel Y M) (α β : ℝ) :
    semanticRepresentationLoss pM Wenc Wch qDec α β =
      encoderMutualInfo pM Wenc - (1 + α) * channelMutualInfoNat (stochasticSymbolPMF pM Wenc) Wch +
        β * expectedKL pM (fun m ↦ (Wenc m).bind Wch) qDec := rfl

end CrossEntropyAndSemanticLoss

/-! ### Repaired cross-entropy decomposition, surrogate upper bound, and optimality -/

section LossDecompositionsAndBounds

variable {M X Y : Type*}

/-- **General cross-entropy decomposition**: for an arbitrary stochastic semantic encoder `Wenc`,
channel `Wch`, and decoder `qDec` satisfying `hsupp`,
$\mathcal{L}^{\mathrm{CE}} = H_\theta(X) - H_\theta(X \mid M) + H_\theta(M \mid X) -
I_\theta(X; Y) + I_\theta(X; Y \mid M) + \mathrm{EKL}_{\theta, \vartheta}$. -/
theorem crossEntropyLoss_eq_general [Fintype M] [Fintype X] [Fintype Y]
    [MeasurableSpace M] [MeasurableSingletonClass M] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (pM : PMF M) (Wenc : DiscreteChannel M X) (Wch : DiscreteChannel X Y)
    (qDec : DiscreteChannel Y M)
    (hsupp : ∀ m y, pM m ≠ 0 → (Wenc m).bind Wch y ≠ 0 → qDec y m ≠ 0) :
    crossEntropyLoss pM (fun m ↦ (Wenc m).bind Wch) qDec =
      pmfShannonEntropyReal (stochasticSymbolPMF pM Wenc) - semanticRedundancy pM Wenc +
        semanticAmbiguity pM Wenc - channelMutualInfoNat (stochasticSymbolPMF pM Wenc) Wch +
        condChannelMutualInfo pM Wenc Wch + expectedKL pM (fun m ↦ (Wenc m).bind Wch) qDec := by
  have hce := crossEntropyLoss_eq_entropy_sub_mutualInfo_add_expectedKL
    pM (fun m ↦ (Wenc m).bind Wch) qDec hsupp
  have hred := encoderMutualInfo_eq_sub_semanticRedundancy pM Wenc
  have hamb := encoderMutualInfo_eq_sub_semanticAmbiguity pM Wenc
  have hmi := channelMutualInfoNat_sub_endToEnd_eq_condChannelMutualInfo pM Wenc Wch
  linarith

/-- **Repaired deterministic cross-entropy decomposition**: for a deterministic semantic encoder
$x = f(m)$, channel `Wch`, and decoder `qDec` satisfying `hsupp`,
$\mathcal{L}^{\mathrm{CE}} = H_\theta(X) + H_\theta(M \mid X) - I_\theta(X; Y) +
\mathrm{EKL}_{\theta, \vartheta}$. -/
theorem crossEntropyLoss_det_eq [Fintype M] [Fintype X] [Fintype Y]
    [MeasurableSpace M] [MeasurableSingletonClass M] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (pM : PMF M) (f : M → X) (Wch : DiscreteChannel X Y) (qDec : DiscreteChannel Y M)
    (hsupp : ∀ m y, pM m ≠ 0 → Wch (f m) y ≠ 0 → qDec y m ≠ 0) :
    crossEntropyLoss pM (fun m ↦ Wch (f m)) qDec =
      pmfShannonEntropyReal (encoderSymbolPMF pM f) +
        semanticAmbiguity pM (fun m ↦ PMF.pure (f m)) -
        channelMutualInfoNat (encoderSymbolPMF pM f) Wch +
        expectedKL pM (fun m ↦ Wch (f m)) qDec := by
  have hbind : (fun m : M ↦ (PMF.pure (f m)).bind Wch) = fun m ↦ Wch (f m) :=
    funext fun m ↦ PMF.pure_bind (f m) Wch
  have hsupp' : ∀ m y, pM m ≠ 0 → (PMF.pure (f m)).bind Wch y ≠ 0 → qDec y m ≠ 0 := by
    intro m y hm hw; rw [PMF.pure_bind] at hw; exact hsupp m y hm hw
  have hgen := crossEntropyLoss_eq_general pM (fun m ↦ PMF.pure (f m)) Wch qDec hsupp'
  rw [hbind, stochasticSymbolPMF_pure_eq pM f, semanticRedundancy_det_eq_zero pM f,
    condChannelMutualInfo_det_eq_zero pM f Wch] at hgen
  linarith

/-- Exact criterion for the simplified deterministic formula
$\mathcal{L}^{\mathrm{CE}} = H_\theta(X) - I_\theta(X; Y) + \mathrm{EKL}_{\theta, \vartheta}$:
it holds if and only if semantic ambiguity $H_\theta(M \mid X)$ vanishes. -/
theorem crossEntropyLoss_det_eq_paper_iff [Fintype M] [Fintype X] [Fintype Y]
    [MeasurableSpace M] [MeasurableSingletonClass M] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (pM : PMF M) (f : M → X) (Wch : DiscreteChannel X Y) (qDec : DiscreteChannel Y M)
    (hsupp : ∀ m y, pM m ≠ 0 → Wch (f m) y ≠ 0 → qDec y m ≠ 0) :
    (crossEntropyLoss pM (fun m ↦ Wch (f m)) qDec =
      pmfShannonEntropyReal (encoderSymbolPMF pM f) -
        channelMutualInfoNat (encoderSymbolPMF pM f) Wch +
        expectedKL pM (fun m ↦ Wch (f m)) qDec) ↔
      semanticAmbiguity pM (fun m ↦ PMF.pure (f m)) = 0 := by
  rw [crossEntropyLoss_det_eq pM f Wch qDec hsupp]
  constructor <;> intro h <;> linarith

/-- Support-injectivity characterization of the simplified deterministic cross-entropy formula:
it holds if and only if `f` is injective on `pM.support`. -/
theorem crossEntropyLoss_det_eq_paper_iff_injOn [Fintype M] [Fintype X] [Fintype Y]
    [MeasurableSpace M] [MeasurableSingletonClass M] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (pM : PMF M) (f : M → X) (Wch : DiscreteChannel X Y) (qDec : DiscreteChannel Y M)
    (hsupp : ∀ m y, pM m ≠ 0 → Wch (f m) y ≠ 0 → qDec y m ≠ 0) :
    (crossEntropyLoss pM (fun m ↦ Wch (f m)) qDec =
      pmfShannonEntropyReal (encoderSymbolPMF pM f) -
        channelMutualInfoNat (encoderSymbolPMF pM f) Wch +
        expectedKL pM (fun m ↦ Wch (f m)) qDec) ↔
      Set.InjOn f pM.support :=
  (crossEntropyLoss_det_eq_paper_iff pM f Wch qDec hsupp).trans
    (semanticAmbiguity_det_eq_zero_iff pM f)

/-- Exact gap identity between the cross-entropy surrogate upper bound and the semantic
representation loss:
$(\mathcal{L}^{\mathrm{CE}} - \alpha I_\theta(X; Y)) - \mathcal{L}^{\alpha, \beta} =
H_\theta(M \mid X) + I_\theta(X; Y \mid M) + (1 - \beta)\mathrm{EKL}_{\theta, \vartheta}$. -/
theorem semanticRepresentationLoss_gap_eq [Fintype M] [Fintype X] [Fintype Y]
    [MeasurableSpace M] [MeasurableSingletonClass M] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (pM : PMF M) (Wenc : DiscreteChannel M X) (Wch : DiscreteChannel X Y)
    (qDec : DiscreteChannel Y M) (α β : ℝ)
    (hsupp : ∀ m y, pM m ≠ 0 → (Wenc m).bind Wch y ≠ 0 → qDec y m ≠ 0) :
    (crossEntropyLoss pM (fun m ↦ (Wenc m).bind Wch) qDec -
        α * channelMutualInfoNat (stochasticSymbolPMF pM Wenc) Wch) -
      semanticRepresentationLoss pM Wenc Wch qDec α β =
      semanticAmbiguity pM Wenc + condChannelMutualInfo pM Wenc Wch +
        (1 - β) * expectedKL pM (fun m ↦ (Wenc m).bind Wch) qDec := by
  have hce := crossEntropyLoss_eq_entropy_sub_mutualInfo_add_expectedKL
    pM (fun m ↦ (Wenc m).bind Wch) qDec hsupp
  have hamb := encoderMutualInfo_eq_sub_semanticAmbiguity pM Wenc
  have hmi := channelMutualInfoNat_sub_endToEnd_eq_condChannelMutualInfo pM Wenc Wch
  rw [semanticRepresentationLoss_def]
  linarith

/-- **Repaired surrogate upper bound**: for any $\beta \le 1$ (covering $\alpha \ge 0$ and
$0 \le \beta \le 1$) and any encoder-decoder pair satisfying `hsupp`,
$\mathcal{L}_{\theta, \vartheta}^{\alpha, \beta} \le
\mathcal{L}_{\theta, \vartheta}^{\mathrm{CE}} - \alpha I_\theta(X; Y)$. -/
theorem semanticRepresentationLoss_le_ce_sub_mul_mi [Fintype M] [Finite X] [Fintype Y]
    [MeasurableSpace M] [MeasurableSingletonClass M] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (pM : PMF M) (Wenc : DiscreteChannel M X) (Wch : DiscreteChannel X Y)
    (qDec : DiscreteChannel Y M) (α : ℝ) {β : ℝ} (hβ : β ≤ 1)
    (hsupp : ∀ m y, pM m ≠ 0 → (Wenc m).bind Wch y ≠ 0 → qDec y m ≠ 0) :
    semanticRepresentationLoss pM Wenc Wch qDec α β ≤
      crossEntropyLoss pM (fun m ↦ (Wenc m).bind Wch) qDec -
        α * channelMutualInfoNat (stochasticSymbolPMF pM Wenc) Wch := by
  let _ : Fintype X := Fintype.ofFinite X
  have hgap := semanticRepresentationLoss_gap_eq pM Wenc Wch qDec α β hsupp
  have hamb := semanticAmbiguity_nonneg pM Wenc
  have hcond := condChannelMutualInfo_nonneg pM Wenc Wch
  have hekl := mul_nonneg (sub_nonneg.2 hβ)
    (expectedKL_nonneg pM (fun m ↦ (Wenc m).bind Wch) qDec)
  linarith

/-- **Repaired equality characterization** for the surrogate upper bound when $\beta \le 1$:
equality holds if and only if $H_\theta(M \mid X) = 0$, $I_\theta(X; Y \mid M) = 0$, and
$(1 - \beta)\mathrm{EKL}_{\theta, \vartheta} = 0$. -/
theorem semanticRepresentationLoss_eq_ce_sub_mul_mi_iff [Fintype M] [Fintype X] [Fintype Y]
    [MeasurableSpace M] [MeasurableSingletonClass M] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (pM : PMF M) (Wenc : DiscreteChannel M X) (Wch : DiscreteChannel X Y)
    (qDec : DiscreteChannel Y M) (α : ℝ) {β : ℝ} (hβ : β ≤ 1)
    (hsupp : ∀ m y, pM m ≠ 0 → (Wenc m).bind Wch y ≠ 0 → qDec y m ≠ 0) :
    (semanticRepresentationLoss pM Wenc Wch qDec α β =
      crossEntropyLoss pM (fun m ↦ (Wenc m).bind Wch) qDec -
        α * channelMutualInfoNat (stochasticSymbolPMF pM Wenc) Wch) ↔
      semanticAmbiguity pM Wenc = 0 ∧
        condChannelMutualInfo pM Wenc Wch = 0 ∧
        (1 - β) * expectedKL pM (fun m ↦ (Wenc m).bind Wch) qDec = 0 := by
  have hgap := semanticRepresentationLoss_gap_eq pM Wenc Wch qDec α β hsupp
  have hamb := semanticAmbiguity_nonneg pM Wenc
  have hcond := condChannelMutualInfo_nonneg pM Wenc Wch
  have hekl := mul_nonneg (sub_nonneg.2 hβ)
    (expectedKL_nonneg pM (fun m ↦ (Wenc m).bind Wch) qDec)
  constructor
  · intro heq
    have hsum0 : semanticAmbiguity pM Wenc + condChannelMutualInfo pM Wenc Wch +
        (1 - β) * expectedKL pM (fun m ↦ (Wenc m).bind Wch) qDec = 0 := by linarith
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩; linarith

/-- Deterministic $\beta = 1$ specialization of the surrogate equality criterion: for a
deterministic encoder $x = f(m)$ and $\beta = 1$, equality holds if and only if `f` is injective on
`pM.support` (i.e. $H_\theta(M \mid X) = 0$). -/
theorem semanticRepresentationLoss_det_eq_ce_sub_mul_mi_iff [Fintype M] [Finite X] [Fintype Y]
    [MeasurableSpace M] [MeasurableSingletonClass M] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (pM : PMF M) (f : M → X) (Wch : DiscreteChannel X Y) (qDec : DiscreteChannel Y M) (α : ℝ)
    (hsupp : ∀ m y, pM m ≠ 0 → Wch (f m) y ≠ 0 → qDec y m ≠ 0) :
    (semanticRepresentationLoss pM (fun m ↦ PMF.pure (f m)) Wch qDec α 1 =
      crossEntropyLoss pM (fun m ↦ Wch (f m)) qDec -
        α * channelMutualInfoNat (encoderSymbolPMF pM f) Wch) ↔
      Set.InjOn f pM.support := by
  let _ : Fintype X := Fintype.ofFinite X
  have hbind : (fun m : M ↦ (PMF.pure (f m)).bind Wch) = fun m ↦ Wch (f m) :=
    funext fun m ↦ PMF.pure_bind (f m) Wch
  have hsupp' : ∀ m y, pM m ≠ 0 → (PMF.pure (f m)).bind Wch y ≠ 0 → qDec y m ≠ 0 := by
    intro m y hm hw; rw [PMF.pure_bind] at hw; exact hsupp m y hm hw
  rw [← hbind, ← stochasticSymbolPMF_pure_eq pM f,
    semanticRepresentationLoss_eq_ce_sub_mul_mi_iff pM (fun m ↦ PMF.pure (f m)) Wch qDec α
      le_rfl hsupp',
    condChannelMutualInfo_det_eq_zero pM f Wch, sub_self, zero_mul,
    semanticAmbiguity_det_eq_zero_iff pM f]
  simp

/-- **Surrogate minimization bound**: if `(θ₀, ϑ₀) ∈ S` minimizes the cross-entropy surrogate
$U(\theta, \vartheta) = \mathcal{L}_{\theta, \vartheta}^{\mathrm{CE}} - \alpha I_\theta(X; Y)$
on `S`, $\beta \le 1$, and every pair in `S` satisfies the full-support condition `hsupp`, then
$\mathcal{L}_{\theta_0, \vartheta_0}^{\alpha, \beta} \le U(\theta, \vartheta)$ for all
$(\theta, \vartheta) \in S$. -/
theorem semanticRepresentationLoss_le_of_upperBound_min {Θ Ψ : Type*} [Fintype M] [Finite X]
    [Fintype Y] [MeasurableSpace M] [MeasurableSingletonClass M] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (pM : PMF M) (Wenc : Θ → DiscreteChannel M X) (Wch : DiscreteChannel X Y)
    (qDec : Ψ → DiscreteChannel Y M) (α : ℝ) {β : ℝ} (hβ : β ≤ 1)
    (S : Set (Θ × Ψ)) {θ₀ : Θ} {ϑ₀ : Ψ} (hmem₀ : (θ₀, ϑ₀) ∈ S)
    (hsupp : ∀ p ∈ S, ∀ m y, pM m ≠ 0 → (Wenc p.1 m).bind Wch y ≠ 0 → qDec p.2 y m ≠ 0)
    (hmin : IsMinOn (fun p : Θ × Ψ ↦
      crossEntropyLoss pM (fun m ↦ (Wenc p.1 m).bind Wch) (qDec p.2) -
        α * channelMutualInfoNat (stochasticSymbolPMF pM (Wenc p.1)) Wch) S (θ₀, ϑ₀))
    {θ : Θ} {ϑ : Ψ} (hmem : (θ, ϑ) ∈ S) :
    semanticRepresentationLoss pM (Wenc θ₀) Wch (qDec ϑ₀) α β ≤
      crossEntropyLoss pM (fun m ↦ (Wenc θ m).bind Wch) (qDec ϑ) -
        α * channelMutualInfoNat (stochasticSymbolPMF pM (Wenc θ)) Wch := by
  have h1 := semanticRepresentationLoss_le_ce_sub_mul_mi pM (Wenc θ₀) Wch (qDec ϑ₀) α hβ
    (hsupp (θ₀, ϑ₀) hmem₀)
  have h2 := hmin hmem
  rw [Set.mem_ofPred_eq] at h2
  dsimp only at h2
  linarith

/-- When `(θ₀, ϑ₀)` minimizes the surrogate upper bound on `S` and the gap vanishes across `S`
($H_\theta(M \mid X) = 0$, $I_\theta(X; Y \mid M) = 0$, and
$(1 - \beta)\mathrm{EKL}_{\theta, \vartheta} = 0$ for all $(\theta, \vartheta) \in S$),
`(θ₀, ϑ₀)` is a global minimizer of $\mathcal{L}_{\theta, \vartheta}^{\alpha, \beta}$ on `S`. -/
theorem isMinOn_semanticRepresentationLoss_of_gap_zero {Θ Ψ : Type*} [Fintype M] [Fintype X]
    [Fintype Y] [MeasurableSpace M] [MeasurableSingletonClass M] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (pM : PMF M) (Wenc : Θ → DiscreteChannel M X) (Wch : DiscreteChannel X Y)
    (qDec : Ψ → DiscreteChannel Y M) (α : ℝ) {β : ℝ} (hβ : β ≤ 1)
    (S : Set (Θ × Ψ)) {θ₀ : Θ} {ϑ₀ : Ψ} (hmem₀ : (θ₀, ϑ₀) ∈ S)
    (hsupp : ∀ p ∈ S, ∀ m y, pM m ≠ 0 → (Wenc p.1 m).bind Wch y ≠ 0 → qDec p.2 y m ≠ 0)
    (hmin : IsMinOn (fun p : Θ × Ψ ↦
      crossEntropyLoss pM (fun m ↦ (Wenc p.1 m).bind Wch) (qDec p.2) -
        α * channelMutualInfoNat (stochasticSymbolPMF pM (Wenc p.1)) Wch) S (θ₀, ϑ₀))
    (hgap : ∀ p ∈ S, semanticAmbiguity pM (Wenc p.1) = 0 ∧
      condChannelMutualInfo pM (Wenc p.1) Wch = 0 ∧
      (1 - β) * expectedKL pM (fun m ↦ (Wenc p.1 m).bind Wch) (qDec p.2) = 0) :
    IsMinOn (fun p : Θ × Ψ ↦ semanticRepresentationLoss pM (Wenc p.1) Wch (qDec p.2) α β)
      S (θ₀, ϑ₀) := by
  intro p hp
  change semanticRepresentationLoss pM (Wenc θ₀) Wch (qDec ϑ₀) α β ≤
    semanticRepresentationLoss pM (Wenc p.1) Wch (qDec p.2) α β
  have heq₀ : semanticRepresentationLoss pM (Wenc θ₀) Wch (qDec ϑ₀) α β =
      crossEntropyLoss pM (fun m ↦ (Wenc θ₀ m).bind Wch) (qDec ϑ₀) -
        α * channelMutualInfoNat (stochasticSymbolPMF pM (Wenc θ₀)) Wch :=
    (semanticRepresentationLoss_eq_ce_sub_mul_mi_iff pM (Wenc θ₀) Wch (qDec ϑ₀) α hβ
      (hsupp (θ₀, ϑ₀) hmem₀)).2 (hgap (θ₀, ϑ₀) hmem₀)
  have heq : semanticRepresentationLoss pM (Wenc p.1) Wch (qDec p.2) α β =
      crossEntropyLoss pM (fun m ↦ (Wenc p.1 m).bind Wch) (qDec p.2) -
        α * channelMutualInfoNat (stochasticSymbolPMF pM (Wenc p.1)) Wch :=
    (semanticRepresentationLoss_eq_ce_sub_mul_mi_iff pM (Wenc p.1) Wch (qDec p.2) α hβ
      (hsupp p hp)).2 (hgap p hp)
  have hle_u := hmin hp
  rw [Set.mem_ofPred_eq] at hle_u
  dsimp only at hle_u
  linarith

end LossDecompositionsAndBounds

/-! ### Counterexamples to source statement discrepancies -/

section ErrataCounterexamples

/-- **Counterexample to Eq. (5) (``, `main.tex:178`)**: on `Bool` with uniform
source prior `PMF.uniformFintype Bool`, noiseless channel `fun b ↦ PMF.pure b`, and full-support
decoder `qDec` assigning probabilities `3 / 4` to `false` and `1 / 4` to `true`, the inverted
log-ratio $\log(q_\vartheta(m \mid y) / p_\theta(m \mid y))$ evaluates to
$-\mathrm{EKL}_{\theta, \vartheta} < 0 < \mathrm{EKL}_{\theta, \vartheta}$. -/
theorem erratum_eq5_inverted_log_sign_counterexample :
    let pM : PMF Bool := PMF.uniformFintype Bool
    let We2e : DiscreteChannel Bool Bool := fun b ↦ PMF.pure b
    ∃ qDec : DiscreteChannel Bool Bool,
      (∀ y : Bool, (qDec y false).toReal = 3 / 4 ∧ (qDec y true).toReal = 1 / 4) ∧
      (∀ m y : Bool, pM m ≠ 0 → We2e m y ≠ 0 → qDec y m ≠ 0) ∧
      (∑ m : Bool, ∑ y : Bool,
        (pM m * We2e m y).toReal *
          Real.log ((qDec y m).toReal / (truePosterior pM We2e y m).toReal)) =
        - expectedKL pM We2e qDec ∧
      (∑ m : Bool, ∑ y : Bool,
        (pM m * We2e m y).toReal *
          Real.log ((qDec y m).toReal / (truePosterior pM We2e y m).toReal)) < 0 ∧
      0 < expectedKL pM We2e qDec := by
  let pM : PMF Bool := PMF.uniformFintype Bool
  let We2e : DiscreteChannel Bool Bool := fun b ↦ PMF.pure b
  let w : Bool → ℝ := fun b ↦ if b then 1 / 4 else 3 / 4
  have hw_nn : ∀ b : Bool, 0 ≤ w b := fun b ↦ by cases b <;> norm_num [w]
  have hw_sum : ∑ b : Bool, ENNReal.ofReal (w b) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun b _ ↦ hw_nn b, Fintype.sum_bool]
    norm_num [w]
  let q34 : PMF Bool := PMF.ofFintype (fun b ↦ ENNReal.ofReal (w b)) hw_sum
  let qDec : DiscreteChannel Bool Bool := fun _ ↦ q34
  have hq_vals : ∀ y : Bool, (qDec y false).toReal = 3 / 4 ∧ (qDec y true).toReal = 1 / 4 := by
    intro y
    constructor
    · simp only [qDec, q34, PMF.ofFintype_apply, w, Bool.false_eq_true, ↓reduceIte]
      rw [ENNReal.toReal_ofReal (by norm_num)]
    · simp only [qDec, q34, PMF.ofFintype_apply, w, ↓reduceIte]
      rw [ENNReal.toReal_ofReal (by norm_num)]
  have hq_ne : ∀ y m : Bool, qDec y m ≠ 0 := by
    intro y m h0
    have htr : (qDec y m).toReal = 0 := by simp [h0]
    cases m
    · linarith [(hq_vals y).1]
    · linarith [(hq_vals y).2]
  have hsupp : ∀ m y : Bool, pM m ≠ 0 → We2e m y ≠ 0 → qDec y m ≠ 0 :=
    fun _ y _ _ ↦ hq_ne y _
  have hsign : (∑ m : Bool, ∑ y : Bool,
      (pM m * We2e m y).toReal *
        Real.log ((qDec y m).toReal / (truePosterior pM We2e y m).toReal)) =
      - expectedKL pM We2e qDec := by
    rw [expectedKL_eq_joint_sum pM We2e qDec hsupp, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← mul_neg, ← Real.log_inv, inv_div]
  have hkl_pos : 0 < expectedKL pM We2e qDec := by
    refine lt_of_le_of_ne (expectedKL_nonneg pM We2e qDec) (Ne.symm fun h0 ↦ ?_)
    have hout_false : channelOutputPMF pM We2e false = pM false := by
      rw [channelOutputPMF_apply_fintype, Fintype.sum_bool]
      simp [We2e, PMF.pure_apply]
    have hne_false : channelOutputPMF pM We2e false ≠ 0 := by
      rw [hout_false]
      simp [pM]
    have hpost_eq := (expectedKL_eq_zero_iff pM We2e qDec hsupp).1 h0 false hne_false
    have hval := congrArg (fun r : PMF Bool ↦ (r false).toReal) hpost_eq
    rw [truePosterior_apply_of_ne_zero pM We2e hne_false false, hout_false] at hval
    have hp_ne : pM false ≠ 0 := by simp [pM]
    have hdiv1 : (pM false * We2e false false) / pM false = 1 := by
      simp only [We2e, PMF.pure_apply_self, mul_one]
      exact ENNReal.div_self hp_ne (pM.apply_ne_top false)
    rw [hdiv1, ENNReal.toReal_one, (hq_vals false).1] at hval
    linarith
  exact ⟨qDec, hq_vals, hsupp, hsign, by linarith, hkl_pos⟩

private lemma bool_const_encoder_values :
    let pM : PMF Bool := PMF.uniformFintype Bool
    let f : Bool → Bool := fun _ ↦ false
    let Wenc : DiscreteChannel Bool Bool := fun m ↦ PMF.pure (f m)
    let Wch : DiscreteChannel Bool Bool := fun x ↦ PMF.pure x
    let qDec : DiscreteChannel Bool Bool := fun _ ↦ PMF.uniformFintype Bool
    (∀ m y : Bool, pM m ≠ 0 → Wch (f m) y ≠ 0 → qDec y m ≠ 0) ∧
      encoderSymbolPMF pM f = PMF.pure false ∧
      semanticAmbiguity pM Wenc = Real.log 2 ∧
      expectedKL pM (fun m ↦ Wch (f m)) qDec = 0 ∧
      crossEntropyLoss pM (fun m ↦ Wch (f m)) qDec = Real.log 2 ∧
      semanticRepresentationLoss pM Wenc Wch qDec 0 1 = 0 := by
  let pM : PMF Bool := PMF.uniformFintype Bool
  let f : Bool → Bool := fun _ ↦ false
  let Wenc : DiscreteChannel Bool Bool := fun m ↦ PMF.pure (f m)
  let Wch : DiscreteChannel Bool Bool := fun x ↦ PMF.pure x
  let qDec : DiscreteChannel Bool Bool := fun _ ↦ PMF.uniformFintype Bool
  have hsupp : ∀ m y : Bool, pM m ≠ 0 → Wch (f m) y ≠ 0 → qDec y m ≠ 0 :=
    fun _ _ _ _ ↦ by simp [qDec]
  have hsym : encoderSymbolPMF pM f = PMF.pure false := by
    rw [encoderSymbolPMF_def]; exact PMF.map_const pM false
  have hamb : semanticAmbiguity pM Wenc = Real.log 2 := by
    rw [semanticAmbiguity_det_eq_sub pM f, hsym, pmfShannonEntropyReal_pure, sub_zero,
      (pmfShannonEntropyReal_eq_log_card_iff pM).2 rfl, Fintype.card_bool]
    norm_num
  have hout : channelOutputPMF pM (fun m ↦ Wch (f m)) = PMF.pure false := by
    rw [channelOutputPMF_def]
    ext b
    rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
    cases b <;> simp [Wch, f, pM, PMF.pure_apply, ENNReal.inv_two_add_inv_two]
  have hekl : expectedKL pM (fun m ↦ Wch (f m)) qDec = 0 := by
    rw [expectedKL_eq_zero_iff pM (fun m ↦ Wch (f m)) qDec hsupp]
    intro y hy
    cases y
    · have h1 : channelOutputPMF pM (fun m ↦ Wch (f m)) false = 1 := by
        rw [hout, PMF.pure_apply_self]
      ext m
      rw [truePosterior_apply_of_ne_zero pM (fun m ↦ Wch (f m)) hy m, h1, div_one]
      simp [Wch, f, qDec, pM]
    · rw [hout, PMF.pure_apply] at hy
      simp at hy
  have hce : crossEntropyLoss pM (fun m ↦ Wch (f m)) qDec = Real.log 2 := by
    rw [crossEntropyLoss_det_eq pM f Wch qDec hsupp, hsym, pmfShannonEntropyReal_pure, hamb,
      channelMutualInfoNat_eq_channelMutualInfo_mul_log, channelMutualInfo_pure, zero_mul, hekl]
    ring
  have hsloss : semanticRepresentationLoss pM Wenc Wch qDec 0 1 = 0 := by
    have hbind : (fun m : Bool ↦ (Wenc m).bind Wch) = fun m ↦ Wch (f m) :=
      funext fun m ↦ PMF.pure_bind (f m) Wch
    rw [semanticRepresentationLoss_def, hbind, encoderMutualInfo_det_eq_entropy pM f,
      stochasticSymbolPMF_pure_eq pM f, hsym, pmfShannonEntropyReal_pure,
      channelMutualInfoNat_eq_channelMutualInfo_mul_log, channelMutualInfo_pure, zero_mul, hekl]
    ring
  exact ⟨hsupp, hsym, hamb, hekl, hce, hsloss⟩

/-- **Counterexample to Lemma 2 (``, Eq. (10), ``, `main.tex:211`)**:
for a constant deterministic encoder $f(m) = \mathrm{false}$ on `PMF.uniformFintype Bool` with
noiseless channel and uniform full-support decoder, the true cross-entropy loss is
$\log 2 > 0$, whereas the paper's formula $H_\theta(X) - I_\theta(X; Y) + \mathrm{EKL}$
evaluates to $0$ because it omits $H_\theta(M \mid X) = \log 2$. -/
theorem erratum_lemma2_missing_ambiguity_counterexample :
    let pM : PMF Bool := PMF.uniformFintype Bool
    let f : Bool → Bool := fun _ ↦ false
    let Wch : DiscreteChannel Bool Bool := fun x ↦ PMF.pure x
    let qDec : DiscreteChannel Bool Bool := fun _ ↦ PMF.uniformFintype Bool
    crossEntropyLoss pM (fun m ↦ Wch (f m)) qDec = Real.log 2 ∧
      pmfShannonEntropyReal (encoderSymbolPMF pM f) -
        channelMutualInfoNat (encoderSymbolPMF pM f) Wch +
        expectedKL pM (fun m ↦ Wch (f m)) qDec = 0 ∧
      crossEntropyLoss pM (fun m ↦ Wch (f m)) qDec ≠
        pmfShannonEntropyReal (encoderSymbolPMF pM f) -
          channelMutualInfoNat (encoderSymbolPMF pM f) Wch +
          expectedKL pM (fun m ↦ Wch (f m)) qDec := by
  let pM : PMF Bool := PMF.uniformFintype Bool
  let f : Bool → Bool := fun _ ↦ false
  let Wch : DiscreteChannel Bool Bool := fun x ↦ PMF.pure x
  let qDec : DiscreteChannel Bool Bool := fun _ ↦ PMF.uniformFintype Bool
  obtain ⟨_, hsym, _, hekl, hce, _⟩ := bool_const_encoder_values
  have hrhs : pmfShannonEntropyReal (encoderSymbolPMF pM f) -
      channelMutualInfoNat (encoderSymbolPMF pM f) Wch +
      expectedKL pM (fun m ↦ Wch (f m)) qDec = 0 := by
    rw [hsym, pmfShannonEntropyReal_pure, channelMutualInfoNat_eq_channelMutualInfo_mul_log,
      channelMutualInfo_pure, zero_mul, hekl]
    ring
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact ⟨hce, hrhs, by linarith⟩

/-- **Counterexample to Lemma 3 (``, Eq. (11), `main.tex:225, 227`)**: on the same
setup with $\alpha = 0$ and $\beta = 1$, semantic redundancy vanishes
($H_\theta(X \mid M) = 0$), yet
$\mathcal{L}_{\theta, \vartheta}^{0, 1} = 0 < \log 2 =
\mathcal{L}_{\theta, \vartheta}^{\mathrm{CE}} - 0 \cdot I_\theta(X; Y)$ (refuting the equality
condition in `main.tex:225`), and
$\mathcal{L}_{\theta, \vartheta}^{0, 1} = 0 \ne \log 2 =
\mathcal{L}_{\theta, \vartheta}^{\mathrm{CE}} - H_\theta(X \mid M)$ (refuting the proof identity
in `main.tex:227`). -/
theorem erratum_lemma3_equality_and_proof_counterexample :
    let pM : PMF Bool := PMF.uniformFintype Bool
    let f : Bool → Bool := fun _ ↦ false
    let Wenc : DiscreteChannel Bool Bool := fun m ↦ PMF.pure (f m)
    let Wch : DiscreteChannel Bool Bool := fun x ↦ PMF.pure x
    let qDec : DiscreteChannel Bool Bool := fun _ ↦ PMF.uniformFintype Bool
    semanticRedundancy pM Wenc = 0 ∧
      semanticRepresentationLoss pM Wenc Wch qDec 0 1 <
        crossEntropyLoss pM (fun m ↦ (Wenc m).bind Wch) qDec -
          0 * channelMutualInfoNat (stochasticSymbolPMF pM Wenc) Wch ∧
      semanticRepresentationLoss pM Wenc Wch qDec 0 1 ≠
        crossEntropyLoss pM (fun m ↦ (Wenc m).bind Wch) qDec - semanticRedundancy pM Wenc := by
  let pM : PMF Bool := PMF.uniformFintype Bool
  let f : Bool → Bool := fun _ ↦ false
  let Wenc : DiscreteChannel Bool Bool := fun m ↦ PMF.pure (f m)
  let Wch : DiscreteChannel Bool Bool := fun x ↦ PMF.pure x
  let qDec : DiscreteChannel Bool Bool := fun _ ↦ PMF.uniformFintype Bool
  obtain ⟨_, _, _, _, hce, hsloss⟩ := bool_const_encoder_values
  have hred : semanticRedundancy pM Wenc = 0 := semanticRedundancy_det_eq_zero pM f
  have hbind : (fun m : Bool ↦ (Wenc m).bind Wch) = fun m ↦ Wch (f m) :=
    funext fun m ↦ PMF.pure_bind (f m) Wch
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨hred, ?_, ?_⟩
  · rw [hsloss, hbind, hce]; linarith
  · rw [hsloss, hbind, hce, hred]; linarith

end ErrataCounterexamples

end Papers.arxiv_2110_08049

end
