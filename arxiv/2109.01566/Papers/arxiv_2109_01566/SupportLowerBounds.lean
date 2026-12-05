module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Barletta, Alex Dytso, "Scalar Gaussian
   Wiretap Channel: Properties of the Support Size of the Secrecy-Capacity-Achieving
   Distribution", arXiv:2109.01566 (v1), https://arxiv.org/abs/2109.01566. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Euclidean
public import PaperLib.InformationTheory.Entropy.Shannon
public import Papers.arxiv_2109_01566.MainTheorem

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Degenerate Noise Regime and Section IV Discrete-Entropy / Entropy-Power Support Lower Bounds

This module formalizes two analytical components of Barletta and Dytso, *Scalar Gaussian Wiretap
Channel: Properties of the Support Size of the Secrecy-Capacity-Achieving Distribution*
(`arXiv:2109.01566v1`), under standard Lean axioms:

1. **Section I degenerate regime (`arxiv.tex`, line 235)**: when $\sigma_1^2 \ge \sigma_2^2 > 0$,
   Gaussian degradation implies $I(X; Y_1) \le I(X; Y_2)$ for every input with finite second
   moment, hence $C_s(\sigma_1, \sigma_2, \mathsf{A}) = 0$ for all $\mathsf{A} \ge 0$.
2. **Section IV support-size lower-bound chain (`arxiv.tex`, lines 676–691)**:
   - **Step 1**: for any probability measure $P_X$ with finite support,
     $I(X; Y_1) \le H(X) \le \log |\mathsf{supp}(P_X)|$ on canonical
     `InformationTheory.shannonEntropy`. Combined with Theorem 1 Part 1 (finiteness of
     $\mathsf{supp}(P_{X^\star})$), any secrecy-capacity-achieving distribution $P_{X^\star}$
     satisfies
     $$C_s(\sigma_1, \sigma_2, \mathsf{A}) \le H(P_{X^\star}) - I(X^\star; Y_2)
       \le \log |\mathsf{supp}(P_{X^\star})| - I(X^\star; Y_2).$$
   - **Counterexample to un-repaired eq. `\label{eq:Step_2}`**: in eq. `\label{eq:Step_2}` (line
     684), subtracting $\frac{1}{2}\log(1 + \mathsf{A}^2 / \sigma_2^2)$ from
     $\frac{1}{2}\log(1 + 2\mathsf{A}^2 / (\pi \mathrm{e} \sigma_1^2))$ was written as
     $\frac{1}{2}\log(1 + \frac{2\mathsf{A}^2 / (\pi \mathrm{e} \sigma_1^2)}{1 +
     \mathsf{A}^2 / \sigma_2^2})$ instead of
     $\frac{1}{2}\log(\frac{1 + 2\mathsf{A}^2 / (\pi \mathrm{e} \sigma_1^2)}{1 +
     \mathsf{A}^2 / \sigma_2^2})$. Whenever $0 < \sigma_1 < \sigma_2$,
     $(\pi \mathrm{e} - 2)\sigma_2^2 < \pi \mathrm{e} \sigma_1^2$, and $\mathsf{A} > 0$ (in
     particular on the capacity-achieving distribution `binaryAntipodalMeasure (1 / 4)` at
     $\sigma_1 = 1, \sigma_2 = 11 / 10$), $C_s \le \bar{C}_s$ is strictly smaller than the formula
     printed in `\label{eq:Step_2}`.
   - **Repaired Step 2 & support-size lower bounds**: evaluating `secrecyRate` on the continuous
     uniform input `uniformIntervalMeasure A` on $[-\mathsf{A}, \mathsf{A}]$ and applying the 1D
     Stam isoperimetric inequality + de Bruijn's identity yields both the repaired Step 2 bound
     (`repairedEpiSecrecyCapacityLowerBound_le_secrecyCapacity`), the sharper variance-$1/3$
     uniform bound (`sharpUniformSecrecyCapacityLowerBound_le_secrecyCapacity`), and the resulting
     support-size lower bounds (`support_ncard_ge_repaired`, `support_ncard_ge_sharp_uniform`, and
     `support_ncard_ge_repaired_unconditional`).

## Main declarations

- `Papers.arxiv_2109_01566.condOutputKL_nonneg`,
  `Papers.arxiv_2109_01566.channelMutualInfoGaussian_nonneg`,
  `Papers.arxiv_2109_01566.channelMutualInfoGaussian_le_of_le`,
  `Papers.arxiv_2109_01566.secrecyRate_nonpos_of_ge`,
  `Papers.arxiv_2109_01566.secrecyCapacity_eq_zero_of_ge`: nonnegativity of mutual information and
  vanishing of secrecy capacity when $0 < \sigma_2 \le \sigma_1$.
- `Papers.arxiv_2109_01566.channelMutualInfoGaussian_le_shannonEntropy`,
  `Papers.arxiv_2109_01566.shannonEntropy_toReal_le_log_support_ncard`,
  `Papers.arxiv_2109_01566.secrecyCapacity_le_shannonEntropy_sub_mutualInfo`,
  `Papers.arxiv_2109_01566.secrecyCapacity_le_log_support_ncard_sub_mutualInfo`: Section IV Step 1
  bounds.
- `Papers.arxiv_2109_01566.epiSecrecyCapacityLowerBound`,
  `Papers.arxiv_2109_01566.secrecyCapacity_lt_epiSecrecyCapacityLowerBound`,
  `not_epiSecrecyCapacityLowerBound_le_secrecyCapacity_on_binaryAntipodalMeasure`,
  `Papers.arxiv_2109_01566.exists_counterexample_epiSecrecyCapacityLowerBound`: counterexample to
  the un-repaired eq. `\label{eq:Step_2}` on a genuine secrecy-capacity-achieving distribution.
- `Papers.arxiv_2109_01566.uniformIntervalMeasure`,
  `Papers.arxiv_2109_01566.repairedEpiSecrecyCapacityLowerBound`,
  `Papers.arxiv_2109_01566.sharpUniformSecrecyCapacityLowerBound`,
  `Papers.arxiv_2109_01566.repairedEpiSecrecyCapacityLowerBound_le_secrecyCapacity`,
  `Papers.arxiv_2109_01566.sharpUniformSecrecyCapacityLowerBound_le_secrecyCapacity`,
  `Papers.arxiv_2109_01566.support_ncard_ge_repaired`,
  `Papers.arxiv_2109_01566.support_ncard_ge_sharp_uniform`,
  `Papers.arxiv_2109_01566.support_ncard_ge_repaired_unconditional`,
  `Papers.arxiv_2109_01566.support_ncard_ge_repaired_unconditional_epi`: repaired Step 2 and
  support-size lower bounds via the continuous uniform distribution on $[-\mathsf{A}, \mathsf{A}]$.

## Source correspondence

- `arxiv.tex`, Section I (line 235): `secrecyRate_nonpos_of_ge`,
  `secrecyCapacity_eq_zero_of_ge`.
- `arxiv.tex`, Section IV (lines 677–691): `secrecyCapacity_le_shannonEntropy_sub_mutualInfo`,
  `secrecyCapacity_le_log_support_ncard_sub_mutualInfo`, `epiSecrecyCapacityLowerBound`,
  `not_epiSecrecyCapacityLowerBound_le_secrecyCapacity_on_binaryAntipodalMeasure`,
  `repairedEpiSecrecyCapacityLowerBound_le_secrecyCapacity`, `support_ncard_ge_repaired`,
  `support_ncard_ge_sharp_uniform`, `support_ncard_ge_repaired_unconditional`,
  `support_ncard_ge_repaired_unconditional_epi`.

## Formalization Notes

In `arxiv.tex`, eq. `\label{eq:Step_2}` (line 684) writes
$1 + \frac{2\mathsf{A}^2 / (\pi \mathrm{e} \sigma_1^2)}{1 + \mathsf{A}^2 / \sigma_2^2}$ inside the
logarithm when subtracting $\frac{1}{2}\log(1 + \mathsf{A}^2 / \sigma_2^2)$ from
$\frac{1}{2}\log(1 + 2\mathsf{A}^2 / (\pi \mathrm{e} \sigma_1^2))$; the quotient of arguments is
$\frac{1 + 2\mathsf{A}^2 / (\pi \mathrm{e} \sigma_1^2)}{1 + \mathsf{A}^2 / \sigma_2^2} =
1 + \frac{2\mathsf{A}^2 / (\pi \mathrm{e} \sigma_1^2) - \mathsf{A}^2 / \sigma_2^2}{1 +
\mathsf{A}^2 / \sigma_2^2}$. We prove both a genuine-carrier counterexample to the un-repaired
inequality (`not_epiSecrecyCapacityLowerBound_le_secrecyCapacity_on_binaryAntipodalMeasure`) and the
repaired bounds (`repairedEpiSecrecyCapacityLowerBound_le_secrecyCapacity`,
`support_ncard_ge_repaired`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Real Topology BigOperators

namespace Papers.arxiv_2109_01566

/-! ### 1. Mutual-Information Nonnegativity and Degenerate Regime $\sigma_1^2 \ge \sigma_2^2$ -/

section DegenerateRegime

private lemma memLp_id_two_dirac (x : ℝ) : MemLp id 2 (Measure.dirac x) :=
  (isAmplitudeConstrained_dirac (A := |x|) ⟨neg_abs_le x, le_abs_self x⟩).memLp_id_two

/-- Identification $\mathsf{D}(f_{Y|X}(\cdot|x) \| f_{Y; P_X}) =
\mathsf{D}(f_{Y; \delta_x} \| f_{Y; P_X})$ for a probability measure $P_X$ with finite second
moment and $\sigma > 0$. -/
theorem condOutputKL_eq_wiretapOutputKL_dirac (P_X : Measure ℝ) [IsProbabilityMeasure P_X]
    (hX : MemLp id 2 P_X) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    condOutputKL P_X σ x = wiretapOutputKL (Measure.dirac x) P_X σ := by
  have h := integral_condOutputKL_eq_channelMutualInfoGaussian_add (Measure.dirac x) P_X
    (memLp_id_two_dirac x) hX hσ
  rwa [integral_dirac, channelMutualInfoGaussian_dirac, zero_add] at h

/-- Pointwise nonnegativity $0 \le \mathsf{D}(f_{Y|X}(\cdot|x) \| f_{Y; P_X})$ of conditional output
relative entropy. -/
theorem condOutputKL_nonneg (P_X : Measure ℝ) [IsProbabilityMeasure P_X]
    (hX : MemLp id 2 P_X) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    0 ≤ condOutputKL P_X σ x := by
  rw [condOutputKL_eq_wiretapOutputKL_dirac P_X hX hσ x]
  exact wiretapOutputKL_nonneg (Measure.dirac x) P_X (memLp_id_two_dirac x) hX hσ

/-- Nonnegativity $0 \le I(X; Y)$ of scalar Gaussian channel mutual information under finite second
moment and $\sigma > 0$. -/
theorem channelMutualInfoGaussian_nonneg (P_X : Measure ℝ) [IsProbabilityMeasure P_X]
    (hX : MemLp id 2 P_X) {σ : ℝ} (hσ : 0 < σ) :
    0 ≤ channelMutualInfoGaussian P_X σ := by
  rw [channelMutualInfoGaussian_def]
  exact integral_nonneg fun x ↦ condOutputKL_nonneg P_X hX hσ x

/-- Data-processing monotonicity of Gaussian channel mutual information in the noise standard
deviation: if $0 < \sigma_2 \le \sigma_1$, then $I(X; Y_1) \le I(X; Y_2)$. -/
theorem channelMutualInfoGaussian_le_of_le (P_X : Measure ℝ) [IsProbabilityMeasure P_X]
    (hX : MemLp id 2 P_X) {σ₁ σ₂ : ℝ} (hσ₂ : 0 < σ₂) (hσ₂₁ : σ₂ ≤ σ₁) :
    channelMutualInfoGaussian P_X σ₁ ≤ channelMutualInfoGaussian P_X σ₂ := by
  rcases eq_or_lt_of_le hσ₂₁ with rfl | hlt
  · exact le_rfl
  · have hσ₁ : 0 < σ₁ := hσ₂.trans hlt
    rw [channelMutualInfoGaussian_def, channelMutualInfoGaussian_def]
    refine integral_mono (integrable_condOutputKL P_X P_X hX hX hσ₁)
      (integrable_condOutputKL P_X P_X hX hX hσ₂) fun x ↦ ?_
    rw [condOutputKL_eq_wiretapOutputKL_dirac P_X hX hσ₁ x,
      condOutputKL_eq_wiretapOutputKL_dirac P_X hX hσ₂ x]
    exact wiretapOutputKL_le_of_lt (Measure.dirac x) P_X (memLp_id_two_dirac x) hX hσ₂ hlt

/-- When $0 < \sigma_2 \le \sigma_1$, the secrecy rate $I(X; Y_1) - I(X; Y_2)$ is nonpositive for
every probability measure $P_X$ with finite second moment. -/
theorem secrecyRate_nonpos_of_ge (P_X : Measure ℝ) [IsProbabilityMeasure P_X]
    (hX : MemLp id 2 P_X) {σ₁ σ₂ : ℝ} (hσ₂ : 0 < σ₂) (hσ₂₁ : σ₂ ≤ σ₁) :
    secrecyRate P_X σ₁ σ₂ ≤ 0 := by
  rw [secrecyRate_def, sub_nonpos]
  exact channelMutualInfoGaussian_le_of_le P_X hX hσ₂ hσ₂₁

/-- **Section I Degenerate Regime (`arxiv.tex`, line 235)**: when $0 < \sigma_2 \le \sigma_1$
(i.e. $\sigma_1^2 \ge \sigma_2^2 > 0$) and $\mathsf{A} \ge 0$, the amplitude-constrained secrecy
capacity equals zero: $C_s(\sigma_1, \sigma_2, \mathsf{A}) = 0$. -/
theorem secrecyCapacity_eq_zero_of_ge {σ₁ σ₂ A : ℝ}
    (hA : 0 ≤ A) (hσ₂ : 0 < σ₂) (hσ₂₁ : σ₂ ≤ σ₁) :
    secrecyCapacity σ₁ σ₂ A = 0 := by
  rw [secrecyCapacity_def]
  refine le_antisymm
    (csSup_le ⟨0, ⟨Measure.dirac 0, isAmplitudeConstrained_dirac_zero hA,
      secrecyRate_dirac 0 σ₁ σ₂⟩⟩ ?_)
    (le_csSup ⟨0, ?_⟩ ⟨Measure.dirac 0, isAmplitudeConstrained_dirac_zero hA,
      secrecyRate_dirac 0 σ₁ σ₂⟩)
  · rintro _ ⟨P_X, hP, rfl⟩
    have := hP.1
    exact secrecyRate_nonpos_of_ge P_X hP.memLp_id_two hσ₂ hσ₂₁
  · rintro _ ⟨P_X, hP, rfl⟩
    have := hP.1
    exact secrecyRate_nonpos_of_ge P_X hP.memLp_id_two hσ₂ hσ₂₁

end DegenerateRegime

/-! ### 2. Section IV Step 1 via Discrete Shannon Entropy -/

section DiscreteEntropyStep1

private lemma measure_singleton_eq_zero_of_notMem_support {P_X : Measure ℝ} {x : ℝ}
    (hx : x ∉ P_X.support) : P_X {x} = 0 := by
  by_contra hne
  refine hx ?_
  rw [support_eq_setOf_forall_isOpen]
  intro U hxU hU
  exact pos_iff_ne_zero.mpr fun h0 ↦ hne (measure_mono_null (Set.singleton_subset_iff.mpr hxU) h0)

private lemma measure_eq_sum_support_toFinset {P_X : Measure ℝ} (hfin : P_X.support.Finite) :
    P_X = ∑ x ∈ hfin.toFinset, P_X {x} • Measure.dirac x := by
  let S := hfin.toFinset
  ext E hE
  have hsum_apply : ∀ T : Finset ℝ,
      (∑ x ∈ T, P_X {x} • Measure.dirac x) E = ∑ x ∈ T, P_X {x} * Measure.dirac x E := by
    intro T; classical
    induction T using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, smul_apply, smul_eq_mul, ih]
  rw [hsum_apply S]
  have hcompl : P_X (E \ (S : Set ℝ)) = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) Measure.measure_compl_support
    rw [Set.mem_compl_iff]
    exact fun hmem ↦ hx.2 ((hfin.mem_toFinset).mpr hmem)
  have hsplit : P_X E = P_X (E ∩ (S : Set ℝ)) := by
    have h1 := measure_inter_add_sdiff E S.measurableSet (μ := P_X)
    rw [hcompl, add_zero] at h1
    exact h1.symm
  have hunion : E ∩ (S : Set ℝ) = ⋃ x ∈ S, E ∩ {x} := by
    ext y; simp [S]
  rw [hsplit, hunion, measure_biUnion_finset]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x ∈ E
    · have hEq : E ∩ {x} = {x} := Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hx)
      simp [hEq, Measure.dirac_apply' x hE, Set.indicator_of_mem hx]
    · have hEq : E ∩ {x} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦
          hx ((Set.mem_singleton_iff.mp hy.2) ▸ hy.1)
      simp [hEq, Measure.dirac_apply' x hE, Set.indicator_of_notMem hx]
  · intro x _ y _ hxy
    exact Set.disjoint_iff.mpr fun z hz ↦
      hxy ((Set.mem_singleton_iff.mp hz.1.2).symm.trans (Set.mem_singleton_iff.mp hz.2.2))
  · intro x _
    exact hE.inter (measurableSet_singleton x)

private lemma integrable_and_integral_finset_sum_smul_dirac {T : Finset ℝ} (w : ℝ → ℝ≥0∞)
    (hw : ∀ x ∈ T, w x ≠ ⊤) (g : ℝ → ℝ) :
    Integrable g (∑ x ∈ T, w x • Measure.dirac x) ∧
      ∫ u, g u ∂(∑ x ∈ T, w x • Measure.dirac x) = ∑ x ∈ T, (w x).toReal * g x := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨h_int_s, h_eq_s⟩ := ih (fun x hx ↦ hw x (Finset.mem_insert_of_mem hx))
    have h_dirac_a : Integrable g (Measure.dirac a) :=
      integrable_dirac (a := a) (by simp [eNorm_lt_top])
    have h_int_a : Integrable g (w a • Measure.dirac a) :=
      h_dirac_a.smul_measure (hw a (Finset.mem_insert_self a s))
    rw [Finset.sum_insert ha]
    refine ⟨h_int_a.add_measure h_int_s, ?_⟩
    rw [integral_add_measure h_int_a h_int_s, integral_smul_measure, integral_dirac,
      smul_eq_mul, h_eq_s, Finset.sum_insert ha]

private lemma integral_eq_sum_support_toFinset {P_X : Measure ℝ} [IsFiniteMeasure P_X]
    (hfin : P_X.support.Finite) (g : ℝ → ℝ) :
    ∫ x, g x ∂P_X = ∑ x ∈ hfin.toFinset, P_X.real {x} * g x := by
  conv_lhs => rw [measure_eq_sum_support_toFinset hfin]
  simpa [Measure.real] using
    (integrable_and_integral_finset_sum_smul_dirac (fun x ↦ P_X {x})
      (fun x _ ↦ measure_ne_top P_X {x}) g).2

private lemma sum_measureReal_support_toFinset {P_X : Measure ℝ} [IsProbabilityMeasure P_X]
    (hfin : P_X.support.Finite) :
    ∑ x ∈ hfin.toFinset, P_X.real {x} = 1 := by
  have h := integral_eq_sum_support_toFinset hfin (fun _ : ℝ ↦ (1 : ℝ))
  simpa [probReal_univ] using h.symm

private lemma memLp_id_two_of_support_finite {P_X : Measure ℝ} [IsProbabilityMeasure P_X]
    (hfin : P_X.support.Finite) : MemLp id 2 P_X := by
  let S := hfin.toFinset
  have hS_ne : S.Nonempty := by
    obtain ⟨x, hx⟩ := Measure.nonempty_support (NeZero.ne P_X)
    exact ⟨x, (hfin.mem_toFinset).mpr hx⟩
  let A : ℝ := S.sup' hS_ne fun x ↦ |x|
  have hA_sub : P_X.support ⊆ Set.Icc (-A) A := fun x hx ↦ by
    have habs : |x| ≤ A := Finset.le_sup' (fun u : ℝ ↦ |u|) ((hfin.mem_toFinset).mpr hx)
    exact abs_le.mp habs
  exact IsAmplitudeConstrained.memLp_id_two ⟨inferInstance, hA_sub⟩

private lemma shannonEntropy_eq_ofReal_sum_support {P_X : Measure ℝ} [IsProbabilityMeasure P_X]
    (hfin : P_X.support.Finite) :
    InformationTheory.shannonEntropy P_X =
      ENNReal.ofReal (∑ x ∈ hfin.toFinset, Real.negMulLog (P_X.real {x})) := by
  let S := hfin.toFinset
  rw [InformationTheory.shannonEntropy_def,
    tsum_eq_sum (s := S) fun x hx ↦ by
      have h0 : P_X {x} = 0 :=
        measure_singleton_eq_zero_of_notMem_support fun hmem ↦ hx ((hfin.mem_toFinset).mpr hmem)
      simp [Measure.real, h0]]
  refine (ENNReal.ofReal_sum_of_nonneg fun x _ ↦ ?_).symm
  exact Real.negMulLog_nonneg measureReal_nonneg
    ((measureReal_mono (Set.subset_univ {x})).trans_eq probReal_univ)

/-- Finiteness of `InformationTheory.shannonEntropy P_X` for any probability measure $P_X$ on
$\mathbb{R}$ with finite topological support. -/
theorem shannonEntropy_lt_top_of_support_finite {P_X : Measure ℝ} [IsProbabilityMeasure P_X]
    (hfin : P_X.support.Finite) : InformationTheory.shannonEntropy P_X < ⊤ := by
  rw [shannonEntropy_eq_ofReal_sum_support hfin]
  exact ENNReal.ofReal_lt_top

/-- Evaluation of `(InformationTheory.shannonEntropy P_X).toReal` as the finite support sum
$\sum_{x \in \mathsf{supp}(P_X)} (-P_X(\{x\}) \log P_X(\{x\}))$. -/
theorem shannonEntropy_toReal_eq_sum_support {P_X : Measure ℝ} [IsProbabilityMeasure P_X]
    (hfin : P_X.support.Finite) :
    (InformationTheory.shannonEntropy P_X).toReal =
      ∑ x ∈ hfin.toFinset, Real.negMulLog (P_X.real {x}) := by
  rw [shannonEntropy_eq_ofReal_sum_support hfin]
  refine ENNReal.toReal_ofReal (Finset.sum_nonneg fun x _ ↦ ?_)
  exact Real.negMulLog_nonneg measureReal_nonneg
    ((measureReal_mono (Set.subset_univ {x})).trans_eq probReal_univ)

/-- For any probability measure $P_X$ on $\mathbb{R}$ with finite support, its discrete Shannon
entropy satisfies $H(P_X) \le \log |\mathsf{supp}(P_X)|$. -/
theorem shannonEntropy_toReal_le_log_support_ncard {P_X : Measure ℝ} [IsProbabilityMeasure P_X]
    (hfin : P_X.support.Finite) :
    (InformationTheory.shannonEntropy P_X).toReal ≤ Real.log (P_X.support.ncard) := by
  let S : Finset ℝ := hfin.toFinset
  have hsum_ennreal : ∑ x : S, P_X {x.1} = 1 := by
    rw [Finset.sum_coe_sort S (fun x ↦ P_X {x})]
    have hsum_real := sum_measureReal_support_toFinset hfin
    have h_ofReal : (∑ x ∈ S, P_X {x}) = ENNReal.ofReal (∑ x ∈ S, P_X.real {x}) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ measureReal_nonneg)]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top P_X {x})]
    rw [h_ofReal, hsum_real, ENNReal.ofReal_one]
  let p : PMF S := ⟨fun x ↦ P_X {x.1}, hsum_ennreal ▸ hasSum_fintype (fun x : S ↦ P_X {x.1})⟩
  have hp_le := InformationTheory.pmfShannonEntropyReal_le_log_card p
  have hp_eq : InformationTheory.pmfShannonEntropyReal p =
      (InformationTheory.shannonEntropy P_X).toReal := by
    rw [InformationTheory.pmfShannonEntropyReal_def, shannonEntropy_toReal_eq_sum_support hfin,
      ← Finset.sum_coe_sort S (fun x ↦ Real.negMulLog (P_X.real {x}))]
    rfl
  have hcard_eq : (Fintype.card S : ℝ) = (P_X.support.ncard : ℝ) := by
    rw [Fintype.card_coe, Set.ncard_eq_toFinset_card _ hfin]
  rwa [hp_eq, hcard_eq] at hp_le

/-- For any probability measure $P_X$ on $\mathbb{R}$ with finite support and $\sigma > 0$, the
Gaussian channel mutual information satisfies $I(X; Y) \le H(P_X)$. -/
theorem channelMutualInfoGaussian_le_shannonEntropy {P_X : Measure ℝ} [IsProbabilityMeasure P_X]
    (hfin : P_X.support.Finite) {σ : ℝ} (hσ : 0 < σ) :
    channelMutualInfoGaussian P_X σ ≤ (InformationTheory.shannonEntropy P_X).toReal := by
  have hX : MemLp id 2 P_X := memLp_id_two_of_support_finite hfin
  rw [channelMutualInfoGaussian_def, integral_eq_sum_support_toFinset hfin,
    shannonEntropy_toReal_eq_sum_support hfin]
  refine Finset.sum_le_sum fun x₀ hx₀ ↦ ?_
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := P_X) (s := {x₀})) with h0 | hpos
  · rw [← h0]; simp [Real.negMulLog]
  · have hx₀_m2 : MemLp id 2 (Measure.dirac x₀) := memLp_id_two_dirac x₀
    have hpdf_ge : ∀ y : ℝ, P_X.real {x₀} * gaussianPDF σ (y - x₀) ≤ wiretapOutputPDF P_X σ y :=
      fun y ↦ by
        rw [wiretapOutputPDF_eq_integral, integral_eq_sum_support_toFinset hfin]
        exact Finset.single_le_sum
          (fun x _ ↦ mul_nonneg measureReal_nonneg (gaussianPDF_nonneg _ _)) hx₀
    have hpt : ∀ y : ℝ,
        gaussianPDF σ (y - x₀) * Real.log (P_X.real {x₀}) +
          gaussianPDF σ (y - x₀) * Real.log (wiretapOutputPDF (Measure.dirac x₀) σ y) ≤
        gaussianPDF σ (y - x₀) * Real.log (wiretapOutputPDF P_X σ y) := fun y ↦ by
      have hφ_pos : 0 < gaussianPDF σ (y - x₀) := by
        rw [← wiretapOutputPDF_dirac x₀ σ y]; exact wiretapOutputPDF_pos (Measure.dirac x₀) hσ y
      have hlog : Real.log (P_X.real {x₀}) + Real.log (gaussianPDF σ (y - x₀)) ≤
          Real.log (wiretapOutputPDF P_X σ y) := by
        rw [← Real.log_mul hpos.ne' hφ_pos.ne']
        exact Real.log_le_log (mul_pos hpos hφ_pos) (hpdf_ge y)
      have hmul := mul_le_mul_of_nonneg_left hlog hφ_pos.le
      rw [mul_add, ← wiretapOutputPDF_dirac x₀ σ y] at hmul
      rw [wiretapOutputPDF_dirac x₀ σ y] at hmul ⊢
      exact hmul
    have hφ_int : Integrable (fun y ↦ gaussianPDF σ (y - x₀) * Real.log (P_X.real {x₀})) volume :=
      ((integrable_wiretapOutputPDF (Measure.dirac x₀) hσ).congr
        (ae_of_all _ fun y ↦ wiretapOutputPDF_dirac x₀ σ y)).mul_const _
    have hint_d := integrable_gaussianPDF_mul_log_wiretapOutputPDF (Measure.dirac x₀) hx₀_m2 hσ x₀
    have hint_p := integrable_gaussianPDF_mul_log_wiretapOutputPDF P_X hX hσ x₀
    have hint_le : ∫ y, (gaussianPDF σ (y - x₀) * Real.log (P_X.real {x₀}) +
        gaussianPDF σ (y - x₀) * Real.log (wiretapOutputPDF (Measure.dirac x₀) σ y)) ≤
        ∫ y, gaussianPDF σ (y - x₀) * Real.log (wiretapOutputPDF P_X σ y) :=
      integral_mono (hφ_int.add hint_d) hint_p hpt
    rw [integral_add hφ_int hint_d, integral_mul_const, integral_gaussianPDF_sub_eq_one hσ x₀,
      one_mul] at hint_le
    have hkl_d := condOutputKL_eq_neg_half_log_sub_integral (Measure.dirac x₀) hx₀_m2 hσ x₀
    rw [condOutputKL_dirac_self] at hkl_d
    have hkl_p := condOutputKL_eq_neg_half_log_sub_integral P_X hX hσ x₀
    have hkl_le : condOutputKL P_X σ x₀ ≤ -Real.log (P_X.real {x₀}) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hkl_le hpos.le
    simpa [Real.negMulLog, mul_neg] using hmul

/-- **Section IV Step 1 (`arxiv.tex`, line 679)**: for any secrecy-capacity-achieving distribution
$P_{X^\star}$ ($0 < \mathsf{A}$, $0 < \sigma_1 < \sigma_2$), its support is finite and
$$C_s(\sigma_1, \sigma_2, \mathsf{A}) \le H(P_{X^\star}) - I(X^\star; Y_2).$$ -/
theorem secrecyCapacity_le_shannonEntropy_sub_mutualInfo {P_X : Measure ℝ} {σ₁ σ₂ A : ℝ}
    (hP : IsSecrecyCapacityAchieving P_X σ₁ σ₂ A) (hA : 0 < A) (hσ₁ : 0 < σ₁)
    (hσ₁₂ : σ₁ < σ₂) :
    secrecyCapacity σ₁ σ₂ A ≤
      (InformationTheory.shannonEntropy P_X).toReal - channelMutualInfoGaussian P_X σ₂ := by
  have := hP.1.1
  have hfin : P_X.support.Finite := (theorem1_part1_implicit_support_upper_bound hP hA hσ₁ hσ₁₂).1
  have hI₁ := channelMutualInfoGaussian_le_shannonEntropy hfin hσ₁
  rw [← hP.secrecyRate_eq_secrecyCapacity, secrecyRate_def]
  linarith

/-- **Section IV Step 1 (`\label{eq:Step_1}`, `arxiv.tex`, line 680)**: for any
secrecy-capacity-achieving distribution $P_{X^\star}$ ($0 < \mathsf{A}$, $0 < \sigma_1 < \sigma_2$),
$$C_s(\sigma_1, \sigma_2, \mathsf{A}) \le \log |\mathsf{supp}(P_{X^\star})| - I(X^\star; Y_2).$$ -/
theorem secrecyCapacity_le_log_support_ncard_sub_mutualInfo {P_X : Measure ℝ} {σ₁ σ₂ A : ℝ}
    (hP : IsSecrecyCapacityAchieving P_X σ₁ σ₂ A) (hA : 0 < A) (hσ₁ : 0 < σ₁)
    (hσ₁₂ : σ₁ < σ₂) :
    secrecyCapacity σ₁ σ₂ A ≤
      Real.log (P_X.support.ncard) - channelMutualInfoGaussian P_X σ₂ := by
  have := hP.1.1
  have hfin : P_X.support.Finite := (theorem1_part1_implicit_support_upper_bound hP hA hσ₁ hσ₁₂).1
  exact (secrecyCapacity_le_shannonEntropy_sub_mutualInfo hP hA hσ₁ hσ₁₂).trans
    (sub_le_sub_right (shannonEntropy_toReal_le_log_support_ncard hfin) _)

end DiscreteEntropyStep1

/-! ### 3. Counterexample to Un-repaired Eq. `\label{eq:Step_2}` (`arxiv.tex`, line 684) -/

section Step2ErratumCounterexample

/-- Formula $\frac{1}{2}\log\left(1 + \frac{2\mathsf{A}^2 / (\pi \mathrm{e} \sigma_1^2)}{1 +
\mathsf{A}^2 / \sigma_2^2}\right)$ printed in eq. `\label{eq:Step_2}` (`arxiv.tex`, line 684). -/
@[expose] noncomputable def epiSecrecyCapacityLowerBound (σ₁ σ₂ A : ℝ) : ℝ :=
  (1 / 2) * Real.log (1 + (2 * A ^ 2 / (Real.pi * Real.exp 1 * σ₁ ^ 2)) / (1 + A ^ 2 / σ₂ ^ 2))

/-- Definitional unfolding of `epiSecrecyCapacityLowerBound`. -/
lemma epiSecrecyCapacityLowerBound_def (σ₁ σ₂ A : ℝ) :
    epiSecrecyCapacityLowerBound σ₁ σ₂ A =
      (1 / 2) * Real.log (1 + (2 * A ^ 2 / (Real.pi * Real.exp 1 * σ₁ ^ 2)) /
        (1 + A ^ 2 / σ₂ ^ 2)) := rfl

/-- Whenever $0 < \sigma_1 < \sigma_2$, $(\pi \mathrm{e} - 2)\sigma_2^2 < \pi \mathrm{e}\sigma_1^2$,
and $\mathsf{A} > 0$, the secrecy capacity $C_s(\sigma_1, \sigma_2, \mathsf{A})$ is strictly smaller
than `epiSecrecyCapacityLowerBound σ₁ σ₂ A` (disproving eq. `\label{eq:Step_2}`). -/
theorem secrecyCapacity_lt_epiSecrecyCapacityLowerBound {σ₁ σ₂ A : ℝ}
    (hA : 0 < A) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂)
    (hreg : (Real.pi * Real.exp 1 - 2) * σ₂ ^ 2 < Real.pi * Real.exp 1 * σ₁ ^ 2) :
    secrecyCapacity σ₁ σ₂ A < epiSecrecyCapacityLowerBound σ₁ σ₂ A := by
  have hσ₂ : 0 < σ₂ := hσ₁.trans hσ₁₂
  have hCs_le := secrecyCapacity_le_avgPowerSecrecyCapacityBound hA.le hσ₁ hσ₁₂.le
  refine hCs_le.trans_lt ?_
  rw [avgPowerSecrecyCapacityBound_def, epiSecrecyCapacityLowerBound_def]
  have hden : 0 < 1 + A ^ 2 / σ₂ ^ 2 := by positivity
  have hnum1 : 0 < 1 + A ^ 2 / σ₁ ^ 2 := by positivity
  have hπe : 0 < Real.pi * Real.exp 1 := by positivity
  refine mul_lt_mul_of_pos_left (Real.log_lt_log (div_pos hnum1 hden) ?_) (by positivity)
  have hid : 1 + (2 * A ^ 2 / (Real.pi * Real.exp 1 * σ₁ ^ 2)) / (1 + A ^ 2 / σ₂ ^ 2) -
      (1 + A ^ 2 / σ₁ ^ 2) / (1 + A ^ 2 / σ₂ ^ 2) =
      A ^ 2 * (Real.pi * Real.exp 1 * σ₁ ^ 2 - (Real.pi * Real.exp 1 - 2) * σ₂ ^ 2) /
        (Real.pi * Real.exp 1 * σ₁ ^ 2 * σ₂ ^ 2 * (1 + A ^ 2 / σ₂ ^ 2)) := by
    field_simp [hσ₁.ne', hσ₂.ne', hπe.ne', hden.ne']; ring
  have hdiff_pos : 0 < 1 + (2 * A ^ 2 / (Real.pi * Real.exp 1 * σ₁ ^ 2)) / (1 + A ^ 2 / σ₂ ^ 2) -
      (1 + A ^ 2 / σ₁ ^ 2) / (1 + A ^ 2 / σ₂ ^ 2) := by
    rw [hid]
    exact div_pos (mul_pos (sq_pos_of_pos hA) (sub_pos.mpr hreg)) (by positivity)
  linarith

/-- On the genuine secrecy-capacity-achieving binary antipodal distribution
`binaryAntipodalMeasure A` ($0 < \sigma_1 < \sigma_2$,
$(\pi \mathrm{e} - 2)\sigma_2^2 < \pi \mathrm{e}\sigma_1^2$, and
$0 < \mathsf{A} \le \sigma_1 \sqrt{1 - \sigma_1^2 / \sigma_2^2}$), the un-repaired bound
`\label{eq:Step_2}` fails while all standing paper hypotheses hold. -/
theorem not_epiSecrecyCapacityLowerBound_le_secrecyCapacity_on_binaryAntipodalMeasure
    {σ₁ σ₂ A : ℝ} (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂)
    (hreg : (Real.pi * Real.exp 1 - 2) * σ₂ ^ 2 < Real.pi * Real.exp 1 * σ₁ ^ 2)
    (hA_pos : 0 < A) (hA_le : A ≤ σ₁ * Real.sqrt (1 - σ₁ ^ 2 / σ₂ ^ 2)) :
    IsSecrecyCapacityAchieving (binaryAntipodalMeasure A) σ₁ σ₂ A ∧
      ¬ (epiSecrecyCapacityLowerBound σ₁ σ₂ A ≤ secrecyCapacity σ₁ σ₂ A) :=
  ⟨isSecrecyCapacityAchieving_binaryAntipodalMeasure hA_pos hσ₁ hσ₁₂ hA_le,
    not_le.mpr (secrecyCapacity_lt_epiSecrecyCapacityLowerBound hA_pos hσ₁ hσ₁₂ hreg)⟩

/-- Concrete parameter witness ($\sigma_1 = 1$, $\sigma_2 = 11 / 10$, $\mathsf{A} = 1 / 4$)
inhabiting the genuine-carrier counterexample to eq. `\label{eq:Step_2}`. -/
theorem exists_counterexample_epiSecrecyCapacityLowerBound :
    ∃ (P_X : Measure ℝ) (σ₁ σ₂ A : ℝ),
      0 < σ₁ ∧ σ₁ < σ₂ ∧ 0 < A ∧
        IsSecrecyCapacityAchieving P_X σ₁ σ₂ A ∧
        ¬ (epiSecrecyCapacityLowerBound σ₁ σ₂ A ≤ secrecyCapacity σ₁ σ₂ A) := by
  refine ⟨binaryAntipodalMeasure (1 / 4), 1, 11 / 10, 1 / 4, by norm_num, by norm_num,
    by norm_num, ?_⟩
  refine not_epiSecrecyCapacityLowerBound_le_secrecyCapacity_on_binaryAntipodalMeasure
    (by norm_num) (by norm_num) ?_ (by norm_num) ?_
  · have hπ : Real.pi < 4 := Real.pi_lt_four
    have he : Real.exp 1 < 3 := Real.exp_one_lt_three
    have hπ_pos : 0 < Real.pi := Real.pi_pos
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hπ3 : Real.pi < 3.15 := Real.pi_lt_d2
    have he3 : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
    nlinarith
  · rw [one_mul]
    have hsq : (1 / 4 : ℝ) ^ 2 ≤ 1 - 1 ^ 2 / (11 / 10 : ℝ) ^ 2 := by norm_num
    exact (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)).symm.le.trans (Real.sqrt_le_sqrt hsq)

end Step2ErratumCounterexample

/-! ### 4. Repaired Step 2 and Support-Size Lower Bounds via Uniform Input -/

section RepairedStep2AndSupportLowerBounds

/-- Continuous uniform input distribution $(2\mathsf{A})^{-1}\,\mathrm{Leb}|_{[-\mathsf{A},
\mathsf{A}]}$ on $[-\mathsf{A}, \mathsf{A}]$. -/
@[expose] noncomputable def uniformIntervalMeasure (A : ℝ) : Measure ℝ :=
  ENNReal.ofReal ((2 * A)⁻¹) • volume.restrict (Set.Icc (-A) A)

/-- Definitional unfolding of `uniformIntervalMeasure`. -/
lemma uniformIntervalMeasure_def (A : ℝ) :
    uniformIntervalMeasure A = ENNReal.ofReal ((2 * A)⁻¹) • volume.restrict (Set.Icc (-A) A) := rfl

/-- Repaired entropy-power secrecy-capacity lower bound
$\frac{1}{2}\log\left(\frac{1 + 2\mathsf{A}^2 / (\pi \mathrm{e} \sigma_1^2)}{1 + \mathsf{A}^2 /
\sigma_2^2}\right) = \frac{1}{2}\log\left(1 + \frac{2\mathsf{A}^2 / (\pi \mathrm{e} \sigma_1^2) -
\mathsf{A}^2 / \sigma_2^2}{1 + \mathsf{A}^2 / \sigma_2^2}\right)$ using $|X| \le \mathsf{A}
\implies \mathbb{E}[X^2] \le \mathsf{A}^2$. -/
@[expose] noncomputable def repairedEpiSecrecyCapacityLowerBound (σ₁ σ₂ A : ℝ) : ℝ :=
  (1 / 2) * Real.log ((1 + 2 * A ^ 2 / (Real.pi * Real.exp 1 * σ₁ ^ 2)) / (1 + A ^ 2 / σ₂ ^ 2))

/-- Definitional unfolding of `repairedEpiSecrecyCapacityLowerBound`. -/
lemma repairedEpiSecrecyCapacityLowerBound_def (σ₁ σ₂ A : ℝ) :
    repairedEpiSecrecyCapacityLowerBound σ₁ σ₂ A =
      (1 / 2) * Real.log ((1 + 2 * A ^ 2 / (Real.pi * Real.exp 1 * σ₁ ^ 2)) /
        (1 + A ^ 2 / σ₂ ^ 2)) := rfl

/-- Equivalent `1 + (u - v) / (1 + v)` representation of `repairedEpiSecrecyCapacityLowerBound`. -/
theorem repairedEpiSecrecyCapacityLowerBound_eq_one_add {σ₁ σ₂ A : ℝ} (hσ₂ : σ₂ ≠ 0) :
    repairedEpiSecrecyCapacityLowerBound σ₁ σ₂ A =
      (1 / 2) * Real.log (1 + (2 * A ^ 2 / (Real.pi * Real.exp 1 * σ₁ ^ 2) - A ^ 2 / σ₂ ^ 2) /
        (1 + A ^ 2 / σ₂ ^ 2)) := by
  have hden : 1 + A ^ 2 / σ₂ ^ 2 ≠ 0 := by positivity
  rw [repairedEpiSecrecyCapacityLowerBound_def]; congr 2; field_simp [hσ₂, hden]; ring

/-- Sharper uniform-input entropy-power secrecy-capacity lower bound
$\frac{1}{2}\log\left(\frac{1 + 2\mathsf{A}^2 / (\pi \mathrm{e} \sigma_1^2)}{1 + \mathsf{A}^2 /
(3\sigma_2^2)}\right)$ exploiting $\mathbb{E}[U^2] = \mathsf{A}^2 / 3$ for
$U \sim \mathrm{Unif}([-\mathsf{A}, \mathsf{A}])$. -/
@[expose] noncomputable def sharpUniformSecrecyCapacityLowerBound (σ₁ σ₂ A : ℝ) : ℝ :=
  (1 / 2) * Real.log ((1 + 2 * A ^ 2 / (Real.pi * Real.exp 1 * σ₁ ^ 2)) /
    (1 + A ^ 2 / (3 * σ₂ ^ 2)))

/-- Definitional unfolding of `sharpUniformSecrecyCapacityLowerBound`. -/
lemma sharpUniformSecrecyCapacityLowerBound_def (σ₁ σ₂ A : ℝ) :
    sharpUniformSecrecyCapacityLowerBound σ₁ σ₂ A =
      (1 / 2) * Real.log ((1 + 2 * A ^ 2 / (Real.pi * Real.exp 1 * σ₁ ^ 2)) /
        (1 + A ^ 2 / (3 * σ₂ ^ 2))) := rfl

/-- For $\mathsf{A} > 0$, `uniformIntervalMeasure A` is an amplitude-constrained probability measure
on $[-\mathsf{A}, \mathsf{A}]$. -/
theorem isAmplitudeConstrained_uniformIntervalMeasure {A : ℝ} (hA : 0 < A) :
    IsAmplitudeConstrained (uniformIntervalMeasure A) A := by
  rw [isAmplitudeConstrained_iff_measure_compl_eq_zero]
  refine ⟨⟨?_⟩, ?_⟩
  · rw [uniformIntervalMeasure_def, smul_apply, Measure.restrict_apply_univ,
      Real.volume_Icc, show A - -A = 2 * A by ring, smul_eq_mul,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (by positivity)),
      inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]
  · rw [uniformIntervalMeasure_def, smul_apply,
      Measure.restrict_apply isClosed_Icc.measurableSet.compl,
      Set.compl_inter_self, measure_empty, smul_zero]

/-- Exact second moment $\int x^2\,\mathrm{d}P_U(x) = \mathsf{A}^2 / 3$ of
`uniformIntervalMeasure A` for $\mathsf{A} > 0$. -/
theorem integral_sq_uniformIntervalMeasure {A : ℝ} (hA : 0 < A) :
    ∫ x, x ^ 2 ∂(uniformIntervalMeasure A) = A ^ 2 / 3 := by
  rw [uniformIntervalMeasure_def, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (by positivity)), smul_eq_mul,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -A ≤ A)]
  have hderiv : ∀ x ∈ Set.uIcc (-A) A, HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3) (x ^ 2) x := fun x _ ↦
    ((hasDerivAt_pow 3 x).div_const (3 : ℝ)).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_pow 2).intervalIntegrable _ _)]
  field_simp [hA.ne']; ring

private lemma gaussianSmoothedPDF_uniformIntervalMeasure_le {A τ : ℝ} (hA : 0 < A) (hτ : 0 < τ)
    (y : ℝ) :
    ProbabilityTheory.gaussianSmoothedPDF (uniformIntervalMeasure A) τ y ≤ (2 * A)⁻¹ := by
  rw [ProbabilityTheory.gaussianSmoothedPDF_def, uniformIntervalMeasure_def,
    integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr (by positivity)), smul_eq_mul]
  have hsymm : ∀ x : ℝ, ProbabilityTheory.gaussianPDFReal x τ.toNNReal y =
      gaussianPDF (Real.sqrt τ) (x - y) := fun x ↦ by
    rw [ProbabilityTheory.gaussianPDFReal_toNNReal_of_pos hτ,
      gaussianPDF_of_pos (Real.sqrt_pos.mpr hτ), Real.sq_sqrt hτ.le]
    ring_nf
  simp_rw [hsymm]
  have hint : Integrable (fun x : ℝ ↦ gaussianPDF (Real.sqrt τ) (x - y)) volume :=
    (integrable_wiretapOutputPDF (Measure.dirac y) (Real.sqrt_pos.mpr hτ)).congr
      (ae_of_all _ fun x ↦ wiretapOutputPDF_dirac y (Real.sqrt τ) x)
  have hint_eq : ∫ x : ℝ, gaussianPDF (Real.sqrt τ) (x - y) = 1 :=
    integral_gaussianPDF_sub_eq_one (Real.sqrt_pos.mpr hτ) y
  have hset_le : ∫ x in Set.Icc (-A) A, gaussianPDF (Real.sqrt τ) (x - y) ≤
      ∫ x : ℝ, gaussianPDF (Real.sqrt τ) (x - y) :=
    setIntegral_le_integral hint (ae_of_all _ fun _ ↦ gaussianPDF_nonneg _ _)
  exact (mul_le_mul_of_nonneg_left (hset_le.trans_eq hint_eq)
    (inv_nonneg.mpr (by positivity))).trans_eq (mul_one _)

private lemma stam_product_gaussianSmoothedPDF (P_X : Measure ℝ) [IsProbabilityMeasure P_X]
    (hX : MemLp id 2 P_X) {s : ℝ} (hs : 0 < s) :
    2 * Real.pi * Real.exp 1 ≤
      Real.exp (-2 * ProbabilityTheory.gaussianSmoothedNegentropy P_X s) *
        ProbabilityTheory.gaussianSmoothedFisherInfo P_X s := by
  let f : ℝ → ℝ := ProbabilityTheory.gaussianSmoothedPDF P_X s
  have hf_diff : Differentiable ℝ f :=
    fun y ↦ (ProbabilityTheory.hasDerivAt_gaussianSmoothedPDF P_X hs y).differentiableAt
  have hf_prob : InformationTheory.IsProbabilityDensity f :=
    InformationTheory.isProbabilityDensity_iff.mpr
      ⟨fun y ↦ (ProbabilityTheory.gaussianSmoothedPDF_pos P_X hs y).le,
        ProbabilityTheory.integrable_gaussianSmoothedPDF P_X hs,
        ProbabilityTheory.integral_gaussianSmoothedPDF_eq_one P_X hs⟩
  have hf_m2 : InformationTheory.HasFiniteSecondMoment f :=
    InformationTheory.hasFiniteSecondMoment_iff.mpr
      ⟨hf_prob, (ProbabilityTheory.integrable_sq_mul_gaussianSmoothedPDF P_X hX hs).congr
        (ae_of_all _ fun y ↦ by dsimp only [f]; rw [Real.norm_eq_abs, sq_abs])⟩
  have hf_log : Integrable (fun y ↦ f y * Real.log (f y)) volume :=
    ProbabilityTheory.integrable_gaussianSmoothedNegentropy P_X hX hs
  have hf_J : Integrable (fun y ↦ (deriv f y) ^ 2 / f y) volume :=
    ProbabilityTheory.integrable_gaussianSmoothedFisherInfo P_X hs
  have hstam := InformationTheory.two_pi_exp_one_le_shannonEntropyPower_mul_fisherInfoQuot_real
    hf_diff hf_m2 hf_log hf_J
  have hN_eq : InformationTheory.shannonEntropyPower f =
      Real.exp (-2 * ProbabilityTheory.gaussianSmoothedNegentropy P_X s) := by
    rw [InformationTheory.shannonEntropyPower_of_finrank_pos (by simp : 0 < Module.finrank ℝ ℝ),
      InformationTheory.shannonDiffEntropy_def, ProbabilityTheory.gaussianSmoothedNegentropy_def]
    dsimp only [f]; congr 1; simp
  have hpos_set : {y : ℝ | 0 < f y} = Set.univ :=
    Set.eq_univ_of_forall fun y ↦ ProbabilityTheory.gaussianSmoothedPDF_pos P_X hs y
  have hJ_eq : InformationTheory.fisherInfoQuot f =
      ProbabilityTheory.gaussianSmoothedFisherInfo P_X s := by
    rw [InformationTheory.fisherInfoQuot_def, hpos_set, Measure.restrict_univ,
      ProbabilityTheory.gaussianSmoothedFisherInfo_def]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only [f]
    rw [← toSpanSingleton_deriv, ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs, sq_abs]
  rwa [hN_eq, hJ_eq] at hstam

/-- Entropy-power inequality for the Gaussian-smoothed uniform distribution on $[-\mathsf{A},
\mathsf{A}]$: for $\mathsf{A} > 0$ and $\tau > 0$,
$$4\mathsf{A}^2 + 2\pi\mathrm{e}\tau \le \exp(-2\,h_{\mathrm{neg}}(P_U, \tau)).$$ -/
theorem four_mul_sq_add_le_exp_neg_two_mul_gaussianSmoothedNegentropy {A τ : ℝ}
    (hA : 0 < A) (hτ : 0 < τ) :
    4 * A ^ 2 + 2 * Real.pi * Real.exp 1 * τ ≤
      Real.exp (-2 * ProbabilityTheory.gaussianSmoothedNegentropy (uniformIntervalMeasure A) τ) :=
  by
  let P_U := uniformIntervalMeasure A
  have hPU : IsAmplitudeConstrained P_U A := isAmplitudeConstrained_uniformIntervalMeasure hA
  have := hPU.1
  have hX : MemLp id 2 P_U := hPU.memLp_id_two
  let N : ℝ → ℝ := fun s ↦ Real.exp (-2 * ProbabilityTheory.gaussianSmoothedNegentropy P_U s)
  have hderiv : ∀ s > 0,
      HasDerivAt N (N s * ProbabilityTheory.gaussianSmoothedFisherInfo P_U s) s := fun s hs ↦ by
    have h1 := ((ProbabilityTheory.hasDerivAt_gaussianSmoothedNegentropy P_U hX hs).const_mul
      (-2 : ℝ)).exp
    exact h1.congr_deriv (by dsimp [N]; ring)
  have hmvt_all := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Ioi (0 : ℝ))
    (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ by
      rw [isOpen_Ioi.interior_eq] at hs
      exact (hderiv s hs).differentiableAt.differentiableWithinAt)
    (C := 2 * Real.pi * Real.exp 1)
    (fun s hs ↦ by
      rw [isOpen_Ioi.interior_eq] at hs
      rw [(hderiv s hs).deriv]
      exact stam_product_gaussianSmoothedPDF P_U hX hs)
  have h_eps : ∀ ε ∈ Set.Ioo 0 τ, 4 * A ^ 2 + 2 * Real.pi * Real.exp 1 * (τ - ε) ≤ N τ :=
    fun ε hε ↦ by
      have hmvt : 2 * Real.pi * Real.exp 1 * (τ - ε) ≤ N τ - N ε :=
        hmvt_all ε hε.1 τ hτ hε.2.le
      have hneg_le : ProbabilityTheory.gaussianSmoothedNegentropy P_U ε ≤ -Real.log (2 * A) := by
        rw [ProbabilityTheory.gaussianSmoothedNegentropy_def]
        have hint1 := ProbabilityTheory.integrable_gaussianSmoothedNegentropy P_U hX hε.1
        have hint2 := (ProbabilityTheory.integrable_gaussianSmoothedPDF P_U hε.1).mul_const
          (-Real.log (2 * A))
        refine (integral_mono hint1 hint2 fun y ↦ ?_).trans_eq ?_
        · have hf_pos := ProbabilityTheory.gaussianSmoothedPDF_pos P_U hε.1 y
          have hf_le := gaussianSmoothedPDF_uniformIntervalMeasure_le hA hε.1 y
          have hlog_le : Real.log (ProbabilityTheory.gaussianSmoothedPDF P_U ε y) ≤
              -Real.log (2 * A) := by
            rw [← Real.log_inv]
            exact Real.log_le_log hf_pos hf_le
          exact mul_le_mul_of_nonneg_left hlog_le hf_pos.le
        · rw [integral_mul_const, ProbabilityTheory.integral_gaussianSmoothedPDF_eq_one P_U hε.1,
            one_mul]
      have hNε_ge : 4 * A ^ 2 ≤ N ε := by
        have h4 : 4 * A ^ 2 = Real.exp (2 * Real.log (2 * A)) := by
          have h2A : 0 < 2 * A := by positivity
          rw [show (2 : ℝ) * Real.log (2 * A) = Real.log ((2 * A) ^ 2) by
            rw [Real.log_pow]; push_cast; ring, Real.exp_log (sq_pos_of_pos h2A)]
          ring
        rw [h4]
        exact Real.exp_le_exp.mpr (by linarith)
      linarith
  by_contra hlt
  have hδ : 0 < 4 * A ^ 2 + 2 * Real.pi * Real.exp 1 * τ - N τ := sub_pos.mpr (not_le.mp hlt)
  have h2πe : 0 < 2 * Real.pi * Real.exp 1 := by positivity
  let ε₀ := min (τ / 2) ((4 * A ^ 2 + 2 * Real.pi * Real.exp 1 * τ - N τ) /
    (4 * Real.pi * Real.exp 1))
  have hε₀_pos : 0 < ε₀ := lt_min (by positivity) (div_pos hδ (by positivity))
  have hε₀_lt : ε₀ < τ := (min_le_left _ _).trans_lt (by linarith)
  have hε₀_small : 2 * Real.pi * Real.exp 1 * ε₀ ≤
      (4 * A ^ 2 + 2 * Real.pi * Real.exp 1 * τ - N τ) / 2 := by
    have hle : ε₀ ≤ (4 * A ^ 2 + 2 * Real.pi * Real.exp 1 * τ - N τ) /
        (4 * Real.pi * Real.exp 1) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_left hle h2πe.le
    have hcancel : 2 * Real.pi * Real.exp 1 *
        ((4 * A ^ 2 + 2 * Real.pi * Real.exp 1 * τ - N τ) / (4 * Real.pi * Real.exp 1)) =
        (4 * A ^ 2 + 2 * Real.pi * Real.exp 1 * τ - N τ) / 2 := by
      field_simp [Real.pi_pos.ne', (Real.exp_pos 1).ne']; ring
    linarith
  linarith [h_eps ε₀ ⟨hε₀_pos, hε₀_lt⟩]

/-- Entropy-power lower bound on $I(U; Y_1)$ for $U \sim \mathrm{Unif}([-\mathsf{A}, \mathsf{A}])$:
$$\frac{1}{2}\log\left(1 + \frac{2\mathsf{A}^2}{\pi \mathrm{e} \sigma_1^2}\right)
  \le I(U; Y_1).$$ -/
theorem half_log_epi_le_channelMutualInfoGaussian_uniform {A σ₁ : ℝ} (hA : 0 < A) (hσ₁ : 0 < σ₁) :
    (1 / 2) * Real.log (1 + 2 * A ^ 2 / (Real.pi * Real.exp 1 * σ₁ ^ 2)) ≤
      channelMutualInfoGaussian (uniformIntervalMeasure A) σ₁ := by
  let P_U := uniformIntervalMeasure A
  have hPU : IsAmplitudeConstrained P_U A := isAmplitudeConstrained_uniformIntervalMeasure hA
  have := hPU.1
  have hepi := four_mul_sq_add_le_exp_neg_two_mul_gaussianSmoothedNegentropy hA (sq_pos_of_pos hσ₁)
  have hpos_lhs : 0 < 4 * A ^ 2 + 2 * Real.pi * Real.exp 1 * σ₁ ^ 2 := by positivity
  have h2πeσ : 0 < 2 * Real.pi * Real.exp 1 * σ₁ ^ 2 := by positivity
  have hlog := Real.log_le_log hpos_lhs hepi
  rw [Real.log_exp] at hlog
  rw [channelMutualInfoGaussian_eq_neg_negentropy_sub P_U hPU.memLp_id_two hσ₁]
  have hid : 1 + 2 * A ^ 2 / (Real.pi * Real.exp 1 * σ₁ ^ 2) =
      (4 * A ^ 2 + 2 * Real.pi * Real.exp 1 * σ₁ ^ 2) / (2 * Real.pi * Real.exp 1 * σ₁ ^ 2) := by
    field_simp [Real.pi_pos.ne', (Real.exp_pos 1).ne', hσ₁.ne']; ring
  rw [hid, Real.log_div hpos_lhs.ne' h2πeσ.ne']
  linarith

/-- Gaussian second-moment upper bound $I(X; Y) \le \frac{1}{2}\log(1 + \mathbb{E}[X^2] / \sigma^2)$
on scalar Gaussian channel mutual information. -/
theorem channelMutualInfoGaussian_le_half_log_second_moment (P_X : Measure ℝ)
    [IsProbabilityMeasure P_X] (hX : MemLp id 2 P_X) {σ : ℝ} (hσ : 0 < σ) :
    channelMutualInfoGaussian P_X σ ≤
      (1 / 2) * Real.log (1 + (∫ x, x ^ 2 ∂P_X) / σ ^ 2) := by
  let f : ℝ → ℝ := ProbabilityTheory.gaussianSmoothedPDF P_X (σ ^ 2)
  have hτ : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hf_prob : InformationTheory.IsProbabilityDensity f :=
    InformationTheory.isProbabilityDensity_iff.mpr
      ⟨fun y ↦ (ProbabilityTheory.gaussianSmoothedPDF_pos P_X hτ y).le,
        ProbabilityTheory.integrable_gaussianSmoothedPDF P_X hτ,
        ProbabilityTheory.integral_gaussianSmoothedPDF_eq_one P_X hτ⟩
  have hf_m2 : InformationTheory.HasFiniteSecondMoment f :=
    InformationTheory.hasFiniteSecondMoment_iff.mpr
      ⟨hf_prob, (ProbabilityTheory.integrable_sq_mul_gaussianSmoothedPDF P_X hX hτ).congr
        (ae_of_all _ fun y ↦ by dsimp only [f]; rw [Real.norm_eq_abs, sq_abs])⟩
  have hf_log : Integrable (fun y ↦ f y * Real.log (f y)) volume :=
    ProbabilityTheory.integrable_gaussianSmoothedNegentropy P_X hX hτ
  have hmax := InformationTheory.shannonDiffEntropy_le_gaussian_of_secondMoment
    (by simp : 0 < Module.finrank ℝ ℝ) hf_m2 hf_log
  have hm2_eq : InformationTheory.densitySecondMoment f = (∫ x, x ^ 2 ∂P_X) + σ ^ 2 := by
    rw [InformationTheory.densitySecondMoment_def]
    simp_rw [Real.norm_eq_abs, sq_abs]
    exact ProbabilityTheory.integral_sq_mul_gaussianSmoothedPDF P_X hX hτ
  have hm2_nn : 0 ≤ ∫ x, x ^ 2 ∂P_X := integral_nonneg fun _ ↦ sq_nonneg _
  have h2πe : 0 < 2 * Real.pi * Real.exp 1 := by positivity
  have hsum_pos : 0 < (∫ x, x ^ 2 ∂P_X) + σ ^ 2 := by linarith
  simp only [Module.finrank_self, Nat.cast_one, div_one] at hmax
  rw [InformationTheory.shannonDiffEntropy_def, hm2_eq] at hmax
  change -ProbabilityTheory.gaussianSmoothedNegentropy P_X (σ ^ 2) ≤ _ at hmax
  rw [channelMutualInfoGaussian_eq_neg_negentropy_sub P_X hX hσ,
    show 1 + (∫ x, x ^ 2 ∂P_X) / σ ^ 2 =
      (2 * Real.pi * Real.exp 1 * ((∫ x, x ^ 2 ∂P_X) + σ ^ 2)) /
        (2 * Real.pi * Real.exp 1 * σ ^ 2) by
      field_simp [h2πe.ne', hσ.ne']; ring,
    Real.log_div (mul_pos h2πe hsum_pos).ne' (mul_pos h2πe hτ).ne']
  linarith

/-- **Sharper Repaired Section IV Step 2**: for $\mathsf{A} > 0$, $\sigma_1 > 0$, and $\sigma_2 >
0$, evaluating `secrecyRate` on `uniformIntervalMeasure A` ($\mathbb{E}[U^2] = \mathsf{A}^2 / 3$)
yields
$$\frac{1}{2}\log\left(\frac{1 + 2\mathsf{A}^2 / (\pi \mathrm{e} \sigma_1^2)}{1 +
  \mathsf{A}^2 / (3\sigma_2^2)}\right) \le C_s(\sigma_1, \sigma_2, \mathsf{A}).$$ -/
theorem sharpUniformSecrecyCapacityLowerBound_le_secrecyCapacity {σ₁ σ₂ A : ℝ}
    (hA : 0 < A) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    sharpUniformSecrecyCapacityLowerBound σ₁ σ₂ A ≤ secrecyCapacity σ₁ σ₂ A := by
  let P_U := uniformIntervalMeasure A
  have hPU : IsAmplitudeConstrained P_U A := isAmplitudeConstrained_uniformIntervalMeasure hA
  have := hPU.1
  have hI₁ := half_log_epi_le_channelMutualInfoGaussian_uniform hA hσ₁
  have hI₂ := channelMutualInfoGaussian_le_half_log_second_moment P_U hPU.memLp_id_two hσ₂
  rw [integral_sq_uniformIntervalMeasure hA,
    show A ^ 2 / 3 / σ₂ ^ 2 = A ^ 2 / (3 * σ₂ ^ 2) by ring] at hI₂
  have hnum_pos : 0 < 1 + 2 * A ^ 2 / (Real.pi * Real.exp 1 * σ₁ ^ 2) := by positivity
  have hden_pos : 0 < 1 + A ^ 2 / (3 * σ₂ ^ 2) := by positivity
  have hrate_ge : sharpUniformSecrecyCapacityLowerBound σ₁ σ₂ A ≤ secrecyRate P_U σ₁ σ₂ := by
    rw [sharpUniformSecrecyCapacityLowerBound_def, Real.log_div hnum_pos.ne' hden_pos.ne',
      secrecyRate_def]
    linarith
  have hbdd : BddAbove ((fun P_X ↦ secrecyRate P_X σ₁ σ₂) ''
      {P_X : Measure ℝ | IsAmplitudeConstrained P_X A}) := by
    rcases le_or_gt σ₁ σ₂ with hle | hgt
    · refine ⟨avgPowerSecrecyCapacityBound σ₁ σ₂ A, ?_⟩
      rintro _ ⟨Q, hQ, rfl⟩
      exact secrecyRate_le_avgPowerSecrecyCapacityBound hQ hσ₁ hle
    · refine ⟨0, ?_⟩
      rintro _ ⟨Q, hQ, rfl⟩
      have := hQ.1
      exact secrecyRate_nonpos_of_ge Q hQ.memLp_id_two hσ₂ hgt.le
  rw [secrecyCapacity_def]
  exact hrate_ge.trans (le_csSup hbdd ⟨P_U, hPU, rfl⟩)

/-- **Repaired Section IV Step 2**: for $\mathsf{A} > 0$, $\sigma_1 > 0$, and
$\sigma_2 > 0$,
$$\frac{1}{2}\log\left(\frac{1 + 2\mathsf{A}^2 / (\pi \mathrm{e} \sigma_1^2)}{1 +
  \mathsf{A}^2 / \sigma_2^2}\right) \le C_s(\sigma_1, \sigma_2, \mathsf{A}).$$ -/
theorem repairedEpiSecrecyCapacityLowerBound_le_secrecyCapacity {σ₁ σ₂ A : ℝ}
    (hA : 0 < A) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    repairedEpiSecrecyCapacityLowerBound σ₁ σ₂ A ≤ secrecyCapacity σ₁ σ₂ A := by
  refine (?_ : repairedEpiSecrecyCapacityLowerBound σ₁ σ₂ A ≤
      sharpUniformSecrecyCapacityLowerBound σ₁ σ₂ A).trans
    (sharpUniformSecrecyCapacityLowerBound_le_secrecyCapacity hA hσ₁ hσ₂)
  rw [repairedEpiSecrecyCapacityLowerBound_def, sharpUniformSecrecyCapacityLowerBound_def]
  have hnum_pos : 0 < 1 + 2 * A ^ 2 / (Real.pi * Real.exp 1 * σ₁ ^ 2) := by positivity
  have hden1 : 0 < 1 + A ^ 2 / σ₂ ^ 2 := by positivity
  have hden3 : 0 < 1 + A ^ 2 / (3 * σ₂ ^ 2) := by positivity
  have hden_le : 1 + A ^ 2 / (3 * σ₂ ^ 2) ≤ 1 + A ^ 2 / σ₂ ^ 2 := by
    have h1 : A ^ 2 / (3 * σ₂ ^ 2) ≤ A ^ 2 / σ₂ ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg A) (sq_pos_of_pos hσ₂) (by nlinarith [sq_pos_of_pos hσ₂])
    linarith
  exact mul_le_mul_of_nonneg_left
    (Real.log_le_log (div_pos hnum_pos hden1) (div_le_div_of_nonneg_left hnum_pos.le hden3 hden_le))
    (by positivity)

/-- **Repaired Section IV Support-Size Lower Bound (eq. (104), lines 687–689)**: for any
secrecy-capacity-achieving distribution $P_{X^\star}$ ($0 < \mathsf{A}$, $0 < \sigma_1 < \sigma_2$),
$$|\mathsf{supp}(P_{X^\star})| \ge
  \sqrt{\frac{1 + 2\mathsf{A}^2 / (\pi \mathrm{e} \sigma_1^2)}{1 + \mathsf{A}^2 / \sigma_2^2}}\,
  \mathrm{e}^{I(X^\star; Y_2)}.$$ -/
theorem support_ncard_ge_repaired {P_X : Measure ℝ} {σ₁ σ₂ A : ℝ}
    (hP : IsSecrecyCapacityAchieving P_X σ₁ σ₂ A) (hA : 0 < A) (hσ₁ : 0 < σ₁)
    (hσ₁₂ : σ₁ < σ₂) :
    Real.sqrt ((1 + 2 * A ^ 2 / (Real.pi * Real.exp 1 * σ₁ ^ 2)) / (1 + A ^ 2 / σ₂ ^ 2)) *
        Real.exp (channelMutualInfoGaussian P_X σ₂) ≤
      (P_X.support.ncard : ℝ) := by
  have := hP.1.1
  have hσ₂ : 0 < σ₂ := hσ₁.trans hσ₁₂
  have hfin : P_X.support.Finite := (theorem1_part1_implicit_support_upper_bound hP hA hσ₁ hσ₁₂).1
  have hncard_pos : (0 : ℝ) < (P_X.support.ncard : ℝ) :=
    Nat.cast_pos.mpr ((Set.ncard_pos hfin).mpr (Measure.nonempty_support (NeZero.ne P_X)))
  have hStep1 := secrecyCapacity_le_log_support_ncard_sub_mutualInfo hP hA hσ₁ hσ₁₂
  have hStep2 := repairedEpiSecrecyCapacityLowerBound_le_secrecyCapacity hA hσ₁ hσ₂
  set U := (1 + 2 * A ^ 2 / (Real.pi * Real.exp 1 * σ₁ ^ 2)) / (1 + A ^ 2 / σ₂ ^ 2)
  have hU_pos : 0 < U := by dsimp [U]; positivity
  have hlog_le : (1 / 2) * Real.log U + channelMutualInfoGaussian P_X σ₂ ≤
      Real.log (P_X.support.ncard) := by
    rw [repairedEpiSecrecyCapacityLowerBound_def] at hStep2; linarith
  have hexp := Real.exp_le_exp.mpr hlog_le
  rw [Real.exp_add, Real.exp_log hncard_pos,
    show (1 / 2 : ℝ) * Real.log U = Real.log (Real.sqrt U) by
      rw [Real.log_sqrt hU_pos.le]; ring,
    Real.exp_log (Real.sqrt_pos.mpr hU_pos)] at hexp
  exact hexp

/-- **Sharper Uniform-Variance Section IV Support-Size Lower Bound**: for any
secrecy-capacity-achieving distribution $P_{X^\star}$ ($0 < \mathsf{A}$, $0 < \sigma_1 < \sigma_2$),
$$|\mathsf{supp}(P_{X^\star})| \ge
  \sqrt{\frac{1 + 2\mathsf{A}^2 / (\pi \mathrm{e} \sigma_1^2)}{1 + \mathsf{A}^2 / (3\sigma_2^2)}}\,
  \mathrm{e}^{I(X^\star; Y_2)}.$$ -/
theorem support_ncard_ge_sharp_uniform {P_X : Measure ℝ} {σ₁ σ₂ A : ℝ}
    (hP : IsSecrecyCapacityAchieving P_X σ₁ σ₂ A) (hA : 0 < A) (hσ₁ : 0 < σ₁)
    (hσ₁₂ : σ₁ < σ₂) :
    Real.sqrt ((1 + 2 * A ^ 2 / (Real.pi * Real.exp 1 * σ₁ ^ 2)) / (1 + A ^ 2 / (3 * σ₂ ^ 2))) *
        Real.exp (channelMutualInfoGaussian P_X σ₂) ≤
      (P_X.support.ncard : ℝ) := by
  have := hP.1.1
  have hσ₂ : 0 < σ₂ := hσ₁.trans hσ₁₂
  have hfin : P_X.support.Finite := (theorem1_part1_implicit_support_upper_bound hP hA hσ₁ hσ₁₂).1
  have hncard_pos : (0 : ℝ) < (P_X.support.ncard : ℝ) :=
    Nat.cast_pos.mpr ((Set.ncard_pos hfin).mpr (Measure.nonempty_support (NeZero.ne P_X)))
  have hStep1 := secrecyCapacity_le_log_support_ncard_sub_mutualInfo hP hA hσ₁ hσ₁₂
  have hStep2 := sharpUniformSecrecyCapacityLowerBound_le_secrecyCapacity hA hσ₁ hσ₂
  set U := (1 + 2 * A ^ 2 / (Real.pi * Real.exp 1 * σ₁ ^ 2)) / (1 + A ^ 2 / (3 * σ₂ ^ 2))
  have hU_pos : 0 < U := by dsimp [U]; positivity
  have hlog_le : (1 / 2) * Real.log U + channelMutualInfoGaussian P_X σ₂ ≤
      Real.log (P_X.support.ncard) := by
    rw [sharpUniformSecrecyCapacityLowerBound_def] at hStep2; linarith
  have hexp := Real.exp_le_exp.mpr hlog_le
  rw [Real.exp_add, Real.exp_log hncard_pos,
    show (1 / 2 : ℝ) * Real.log U = Real.log (Real.sqrt U) by
      rw [Real.log_sqrt hU_pos.le]; ring,
    Real.exp_log (Real.sqrt_pos.mpr hU_pos)] at hexp
  exact hexp

/-- **Distribution-Free Section IV Support-Size Lower Bound (`arxiv.tex`, line 690)**: lower
bounding $I(X^\star; Y_2) \ge 0$ (`channelMutualInfoGaussian_nonneg`) yields
$$|\mathsf{supp}(P_{X^\star})| \ge
  \sqrt{\frac{1 + 2\mathsf{A}^2 / (\pi \mathrm{e} \sigma_1^2)}{1 + \mathsf{A}^2 / (3\sigma_2^2)}}$$
(and hence also $\ge \sqrt{\frac{1 + 2\mathsf{A}^2 / (\pi \mathrm{e} \sigma_1^2)}{1 +
\mathsf{A}^2 / \sigma_2^2}}$). -/
theorem support_ncard_ge_repaired_unconditional {P_X : Measure ℝ} {σ₁ σ₂ A : ℝ}
    (hP : IsSecrecyCapacityAchieving P_X σ₁ σ₂ A) (hA : 0 < A) (hσ₁ : 0 < σ₁)
    (hσ₁₂ : σ₁ < σ₂) :
    Real.sqrt ((1 + 2 * A ^ 2 / (Real.pi * Real.exp 1 * σ₁ ^ 2)) / (1 + A ^ 2 / (3 * σ₂ ^ 2))) ≤
      (P_X.support.ncard : ℝ) := by
  have := hP.1.1
  have hσ₂ : 0 < σ₂ := hσ₁.trans hσ₁₂
  have hI₂_nn := channelMutualInfoGaussian_nonneg P_X hP.1.memLp_id_two hσ₂
  have hexp_ge : 1 ≤ Real.exp (channelMutualInfoGaussian P_X σ₂) := Real.one_le_exp hI₂_nn
  exact (le_mul_of_one_le_right (Real.sqrt_nonneg _) hexp_ge).trans
    (support_ncard_ge_sharp_uniform hP hA hσ₁ hσ₁₂)

/-- **Distribution-Free Repaired Eq. (104) Support-Size Lower Bound (`arxiv.tex`, line 690)**:
lower bounding $I(X^\star; Y_2) \ge 0$ yields
$$|\mathsf{supp}(P_{X^\star})| \ge
  \sqrt{\frac{1 + 2\mathsf{A}^2 / (\pi \mathrm{e} \sigma_1^2)}{1 + \mathsf{A}^2 / \sigma_2^2}}.$$
-/
theorem support_ncard_ge_repaired_unconditional_epi {P_X : Measure ℝ} {σ₁ σ₂ A : ℝ}
    (hP : IsSecrecyCapacityAchieving P_X σ₁ σ₂ A) (hA : 0 < A) (hσ₁ : 0 < σ₁)
    (hσ₁₂ : σ₁ < σ₂) :
    Real.sqrt ((1 + 2 * A ^ 2 / (Real.pi * Real.exp 1 * σ₁ ^ 2)) / (1 + A ^ 2 / σ₂ ^ 2)) ≤
      (P_X.support.ncard : ℝ) := by
  have := hP.1.1
  have hσ₂ : 0 < σ₂ := hσ₁.trans hσ₁₂
  have hI₂_nn := channelMutualInfoGaussian_nonneg P_X hP.1.memLp_id_two hσ₂
  have hexp_ge : 1 ≤ Real.exp (channelMutualInfoGaussian P_X σ₂) := Real.one_le_exp hI₂_nn
  exact (le_mul_of_one_le_right (Real.sqrt_nonneg _) hexp_ge).trans
    (support_ncard_ge_repaired hP hA hσ₁ hσ₁₂)

end RepairedStep2AndSupportLowerBounds

end Papers.arxiv_2109_01566
