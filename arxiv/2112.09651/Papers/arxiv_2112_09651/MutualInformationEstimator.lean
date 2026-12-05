module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qihong Wu, Jinchuan Tang, Shuping Dang,
   Gaojie Chen, "Data Privacy and Utility Trade-Off Based on Mutual Information Neural
   Estimator", arXiv:2112.09651 (v1), https://arxiv.org/abs/2112.09651. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Tilted
public import Papers.arxiv_2112_09651.InferenceMetric
public import TauCeti.Probability.Process.EmpiricalMeasure

import PaperLib.InformationTheory.KullbackLeibler.ExponentialWeights
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Donsker–Varadhan Variational Representation and Mutual Information Neural Estimator (MINE)

This module formalizes Section III-B (Theorem 1 / Eq. 9, Eqs. 10–11, Definition 1 / Eq. 12,
Algorithm 1) and the Appendix (Eqs. 15–17) of Qihong Wu, Jinchuan Tang, Shuping Dang, and Gaojie
Chen, *"Data Privacy and Utility Trade-Off Based on Mutual Information Neural Estimator"*
(`arXiv:2112.09651v1`), under standard Lean axioms.

Empirical sample distributions use the canonical `TauCeti.Probability.empiricalMeasureOfFintype`
carrier rather than a local reimplementation.

## Main declarations

* **Appendix (Eqs. 15–17) — Gibbs tilted-measure proof**:
  `integral_sub_log_integral_exp_eq_integral_llr_tilted`, `dvGap`, `dvGap_eq_toReal_klDiv_tilted`,
  `dvGap_nonneg`, `integral_sub_log_integral_exp_le_toReal_klDiv`,
  `ofReal_integral_sub_log_integral_exp_le_klDiv`,
  `integral_sub_log_integral_exp_eq_toReal_klDiv_iff`.
* **Theorem 1 (Eq. 9, Donsker–Varadhan Representation) & Formalization Note Item 1**:
  `literal_mixedBase_dv_counterexample`, `exists_literal_mixedBase_dv_counterexample_witness`,
  `literal_mixedBase_dv_unbounded`, `klDiv_eq_iSup_dv`, `klDiv_eq_iSup_dv_bounded`,
  `klDivBits_eq_iSup_dv_rpow_two`, `klDivBits_eq_iSup_dv_scaled`,
  `dv_scaled_logb_le_toReal_klDivBits`, `dv_rpow_two_logb_le_toReal_klDivBits`.
* **Eqs. (10)–(11) — Function-family and neural-network lower bounds**:
  `iSup_family_dv_le_klDiv`, `iSup_family_dv_rpow_two_le_klDivBits`, `neuralMutualInfoBound`,
  `neuralMutualInfoBoundBits`, `neuralMutualInfoBound_le_mutualInfo`,
  `neuralMutualInfoBoundBits_le_mutualInfoBits`, `neuralMutualInfoBound_comp_le`.
* **Definition 1 (Eq. 12) & Algorithm 1 — Empirical MINE & Formalization Note Item 2**:
  `mineObjective`, `mineObjectiveBits`, `mineEstimator`, `mineEstimatorBits`,
  `mineObjective_eq_empirical_dv`, `mineObjectiveBits_eq_empirical_dv`,
  `mineEstimator_le_klDiv_empirical`, `mineEstimatorBits_le_klDivBits_empirical`,
  `mineEstimator_le_mutualInfo_empirical`, `mineEstimatorBits_le_mutualInfoBits_empirical`,
  `exists_neuralMutualInfoBound_and_mineEstimator_pos`, `alg1_sameSample_objective_nonpos`,
  `alg1_sameSample_objective_lt_zero`, `alg1_sameSample_objective_rpow_two_nonpos`,
  `alg1_sameSample_objective_rpow_two_lt_zero`, `exists_alg1_sameSample_objective_lt_zero_witness`.

## Source correspondence

* `bare_jrnl.tex` (`arXiv:2112.09651v1`):
  - Section III-B, Theorem 1 (Eq. 9 at lines 649–651, block lines 648–653), Eq. (10)
    (`\label{Eq.11}`, lines 660–663), Eq. (11) (lines 667–669), Definition 1 (`\label{def1}`,
    Eq. 12 at lines 674–676, block lines 671–679), Algorithm 1 (`\label{alg1}`, lines 689–711;
    sampling and evaluation lines 699–705), Algorithm 2 (`\label{alg2}`, lines 738–778; evaluation
    lines 755–757), and Appendix (Eqs. 15–17, lines 999–1028: Eq. 15 at lines 1003–1012, Eq. 16 at
    lines 1014–1022, Eq. 17 at lines 1024–1026).

## Formalization Notes

For full context on base conventions and batch indexing in
`bare_jrnl.tex` (`arXiv:2112.09651v1`), see
`Papers/arxiv_2112_09651/README.md`:

1. **Formalization Note Item 1 (Mixed logarithm/exponential bases)**: Theorem 1 / Eq. (9)
   (`bare_jrnl.tex:649–651`), Eq. (10) (`\label{Eq.11}`, `bare_jrnl.tex:660–663`), Eq. (11)
   (`bare_jrnl.tex:667–669`), Definition 1 / Eq. (12) (`bare_jrnl.tex:674–676`), and Appendix
   Eqs. (15)–(17) (`bare_jrnl.tex:1003–1026`) pair base-$2$ logarithm $\log_2$ with base-$e$
   exponential $e^T$ without scaling $T$, writing $T(x) = \log_2 e^{T(x)}$ at line 1007.
   `literal_mixedBase_dv_counterexample`, `exists_literal_mixedBase_dv_counterexample_witness`, and
   `literal_mixedBase_dv_unbounded` characterize the unscaled literal expression, while
   `klDiv_eq_iSup_dv` (nats) and `klDivBits_eq_iSup_dv_rpow_two` / `klDivBits_eq_iSup_dv_scaled`
   (bits) give the consistent formulations.
2. **Formalization Note Item 2 (Same-sample minibatch indexing)**: Algorithm 1
   (`bare_jrnl.tex:699–705`, evaluation at `bare_jrnl.tex:703–705` after drawing joint samples at
   line 699 and marginal $Y$-samples at line 700) and Algorithm 2 (`bare_jrnl.tex:755–757`) index
   the second batch sum over the same joint minibatch samples $(s^{(i)}, y^{(i)})$ instead of
   marginal samples $\bar{y}^{(i)}$; under any consistent logarithm base, Jensen's inequality
   forces that same-sample expression to be $\le 0$ (`alg1_sameSample_objective_nonpos`,
   `alg1_sameSample_objective_lt_zero`, `alg1_sameSample_objective_rpow_two_nonpos`,
   `alg1_sameSample_objective_rpow_two_lt_zero`,
   `exists_alg1_sameSample_objective_lt_zero_witness`).
-/

public section

noncomputable section

namespace Papers.arxiv_2112_09651

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set TauCeti.Probability

section DonskerVaradhanAndMINE

variable {Ω S Y Θ Θ₁ Θ₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace Y]

private lemma log_two_pos_mine : 0 < Real.log 2 := Real.log_pos one_lt_two

/-! ### Appendix (Eqs. 15–17): Gibbs Tilted-Measure Proof of Donsker–Varadhan -/

/-- **Appendix Eq. (15)** (`bare_jrnl.tex:1003–1012`): for probability measures $P \ll Q$ with
$T \in L^1(P)$ and $e^T \in L^1(Q)$, $\mathbb{E}_P[T] - \log \mathbb{E}_Q[e^T]$ equals the
$P$-expectation of the log-likelihood ratio $\mathrm{llr}(G, Q)$ of the Gibbs tilted distribution
$G = Q.\mathrm{tilted}\,T$ with respect to $Q$. -/
theorem integral_sub_log_integral_exp_eq_integral_llr_tilted {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {T : Ω → ℝ}
    (hPQ : P ≪ Q) (hP : Integrable T P) (hQ : Integrable (fun x ↦ Real.exp (T x)) Q) :
    ∫ x, T x ∂P - Real.log (∫ x, Real.exp (T x) ∂Q) = ∫ x, llr (Q.tilted T) Q x ∂P := by
  have hae : llr (Q.tilted T) Q =ᵐ[P] fun x ↦ T x - Real.log (∫ y, Real.exp (T y) ∂Q) :=
    hPQ.ae_le (log_rnDeriv_tilted_left_self hQ)
  rw [integral_congr_ae hae, integral_sub hP (integrable_const _), integral_const, probReal_univ,
    smul_eq_mul, one_mul]

/-- The Donsker–Varadhan variational gap
$\Delta(P, Q, T) := (D_{\mathrm{KL}}(P \parallel Q))_{\mathbb{R}} -
(\mathbb{E}_P[T] - \log \mathbb{E}_Q[e^T])$ (Appendix Eq. 16, `bare_jrnl.tex:1014–1022`). -/
def dvGap (P Q : Measure Ω) (T : Ω → ℝ) : ℝ :=
  (klDiv P Q).toReal - (∫ x, T x ∂P - Real.log (∫ x, Real.exp (T x) ∂Q))

/-- Definitional unfolding of `dvGap`. -/
lemma dvGap_def (P Q : Measure Ω) (T : Ω → ℝ) :
    dvGap P Q T = (klDiv P Q).toReal - (∫ x, T x ∂P - Real.log (∫ x, Real.exp (T x) ∂Q)) := by rfl

/-- **Appendix Eq. (16)** (`bare_jrnl.tex:1014–1022`): the Donsker–Varadhan variational gap
$\Delta(P, Q, T)$ equals the KL divergence
$(D_{\mathrm{KL}}(P \parallel Q.\mathrm{tilted}\,T))_{\mathbb{R}}$ between $P$ and the Gibbs tilted
measure $G = Q.\mathrm{tilted}\,T$. -/
theorem dvGap_eq_toReal_klDiv_tilted {P Q : Measure Ω} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {T : Ω → ℝ} (hkl : klDiv P Q ≠ ∞) (hP : Integrable T P)
    (hQ : Integrable (fun x ↦ Real.exp (T x)) Q) :
    dvGap P Q T = (klDiv P (Q.tilted T)).toReal := by
  obtain ⟨hPQ, hllr⟩ := klDiv_ne_top_iff.mp hkl
  have : IsProbabilityMeasure (Q.tilted T) := isProbabilityMeasure_tilted hQ
  have hPt : P ≪ Q.tilted T := hPQ.trans (absolutelyContinuous_tilted hQ)
  rw [dvGap_def, toReal_klDiv_of_measure_eq hPt (by simp),
    toReal_klDiv_of_measure_eq hPQ (by simp), integral_llr_tilted_right hPQ hP hQ hllr]; ring

/-- **Appendix Eq. (17) (Non-negativity of the Donsker–Varadhan gap, `bare_jrnl.tex:1024–1026`)**:
$\Delta(P, Q, T) \ge 0$. -/
theorem dvGap_nonneg {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {T : Ω → ℝ} (hkl : klDiv P Q ≠ ∞) (hP : Integrable T P)
    (hQ : Integrable (fun x ↦ Real.exp (T x)) Q) : 0 ≤ dvGap P Q T := by
  rw [dvGap_eq_toReal_klDiv_tilted hkl hP hQ]; exact ENNReal.toReal_nonneg

/-- **Appendix Eq. (17) (Real-valued Donsker–Varadhan lower bound, `bare_jrnl.tex:1024–1026`)**:
for probability measures $P, Q$ with $D_{\mathrm{KL}}(P \parallel Q) < \infty$ and
$T \in L^1(P)$, $e^T \in L^1(Q)$,
$\mathbb{E}_P[T] - \log \mathbb{E}_Q[e^T] \le (D_{\mathrm{KL}}(P \parallel Q))_{\mathbb{R}}$. -/
theorem integral_sub_log_integral_exp_le_toReal_klDiv {P Q : Measure Ω} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {T : Ω → ℝ} (hkl : klDiv P Q ≠ ∞) (hP : Integrable T P)
    (hQ : Integrable (fun x ↦ Real.exp (T x)) Q) :
    ∫ x, T x ∂P - Real.log (∫ x, Real.exp (T x) ∂Q) ≤ (klDiv P Q).toReal := by
  have h := dvGap_nonneg hkl hP hQ; rw [dvGap_def] at h; linarith

/-- **Appendix Eq. (17) (`ℝ≥0∞` Donsker–Varadhan lower bound, `bare_jrnl.tex:1024–1026`)**:
$\mathrm{ofReal}(\mathbb{E}_P[T] - \log \mathbb{E}_Q[e^T]) \le D_{\mathrm{KL}}(P \parallel Q)$. -/
theorem ofReal_integral_sub_log_integral_exp_le_klDiv {P Q : Measure Ω} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {T : Ω → ℝ} (hP : Integrable T P)
    (hQ : Integrable (fun x ↦ Real.exp (T x)) Q) :
    ENNReal.ofReal (∫ x, T x ∂P - Real.log (∫ x, Real.exp (T x) ∂Q)) ≤ klDiv P Q :=
  TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hP hQ

/-- **Appendix Eq. (17) (Gibbs equality characterization, `bare_jrnl.tex:1024–1026`)**: when
$D_{\mathrm{KL}}(P \parallel Q) < \infty$, the Donsker–Varadhan lower bound is attained at $T$ if
and only if $P$ equals the Gibbs tilted measure $Q.\mathrm{tilted}\,T$. -/
theorem integral_sub_log_integral_exp_eq_toReal_klDiv_iff {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {T : Ω → ℝ} (hkl : klDiv P Q ≠ ∞)
    (hP : Integrable T P) (hQ : Integrable (fun x ↦ Real.exp (T x)) Q) :
    ∫ x, T x ∂P - Real.log (∫ x, Real.exp (T x) ∂Q) = (klDiv P Q).toReal ↔ P = Q.tilted T := by
  obtain ⟨hPQ, hllr⟩ := klDiv_ne_top_iff.mp hkl
  have : IsProbabilityMeasure (Q.tilted T) := isProbabilityMeasure_tilted hQ
  have hPt : P ≪ Q.tilted T := hPQ.trans (absolutelyContinuous_tilted hQ)
  have hne : klDiv P (Q.tilted T) ≠ ∞ :=
    klDiv_ne_top hPt (integrable_llr_tilted_right hPQ hP hllr hQ)
  have hgap := dvGap_eq_toReal_klDiv_tilted hkl hP hQ
  rw [dvGap_def] at hgap
  rw [show (∫ x, T x ∂P - Real.log (∫ x, Real.exp (T x) ∂Q) = (klDiv P Q).toReal) ↔
      (klDiv P (Q.tilted T)).toReal = 0 by constructor <;> intro h <;> linarith,
    ENNReal.toReal_eq_zero_iff, or_iff_left hne, klDiv_eq_zero_iff]

/-! ### Theorem 1 (Donsker–Varadhan Variational Representation) & Formalization Note Item 1 -/

/-- **Counterexample to the literal mixed-base formula in Theorem 1 (Formalization Note Item 1,
`bare_jrnl.tex:650`)**: on any probability space $(\Omega, P)$ with $Q = P$ and constant test
function $T \equiv -1$, both $D_{\mathrm{KL}}(P \parallel P) = 0$ and
$D_{\mathrm{KL}}^{(2)}(P \parallel P) = 0$, whereas the literal mixed-base expression
$\mathbb{E}_P[-1] - \log_2 \mathbb{E}_P[e^{-1}] = (\ln 2)^{-1} - 1 > 0$. -/
theorem literal_mixedBase_dv_counterexample (P : Measure Ω) [IsProbabilityMeasure P] :
    klDiv P P = 0 ∧ klDivBits P P = 0 ∧
      0 < ∫ _ : Ω, (-1 : ℝ) ∂P - Real.logb 2 (∫ _ : Ω, Real.exp (-1 : ℝ) ∂P) := by
  refine ⟨by simp, by simp, ?_⟩
  rw [integral_const, integral_const, probReal_univ, smul_eq_mul, smul_eq_mul, one_mul, one_mul]
  dsimp only [Real.logb]; rw [Real.log_exp, neg_div]
  have hlog_lt_one : Real.log 2 < 1 := by
    linarith [Real.log_lt_sub_one_of_pos zero_lt_two (by norm_num : (2 : ℝ) ≠ 1)]
  have hgt : 1 < 1 / Real.log 2 := (one_lt_div log_two_pos_mine).mpr hlog_lt_one
  linarith

/-- **Non-vacuity witness for `literal_mixedBase_dv_counterexample`**: the standing probability
measure hypothesis `[IsProbabilityMeasure P]` is inhabited by `uniformBoolMeasure : Measure Bool`,
yielding a concrete counterexample to the literal mixed-base Donsker–Varadhan expression. -/
theorem exists_literal_mixedBase_dv_counterexample_witness :
    ∃ P : Measure Bool, IsProbabilityMeasure P ∧
      klDiv P P = 0 ∧ klDivBits P P = 0 ∧
      0 < ∫ _ : Bool, (-1 : ℝ) ∂P - Real.logb 2 (∫ _ : Bool, Real.exp (-1 : ℝ) ∂P) :=
  ⟨uniformBoolMeasure, inferInstance, literal_mixedBase_dv_counterexample uniformBoolMeasure⟩

/-- **Unboundedness of the literal mixed-base Theorem 1 supremum (Formalization Note Item 1,
`bare_jrnl.tex:650`)**: for any probability measure $P$ and any threshold $M \in \mathbb{R}$, there
exists a constant (hence bounded, measurable, and integrable) function $T : \Omega \to \mathbb{R}$
whose literal mixed-base functional $\mathbb{E}_P[T] - \log_2 \mathbb{E}_P[e^T]$ strictly exceeds
$M$, even though $D_{\mathrm{KL}}(P \parallel P) = D_{\mathrm{KL}}^{(2)}(P \parallel P) = 0$. -/
theorem literal_mixedBase_dv_unbounded (P : Measure Ω) [IsProbabilityMeasure P] (M : ℝ) :
    ∃ T : Ω → ℝ, Measurable T ∧ Integrable T P ∧ Integrable (fun x ↦ Real.exp (T x)) P ∧
      M < ∫ x, T x ∂P - Real.logb 2 (∫ x, Real.exp (T x) ∂P) := by
  have hlog_lt_one : Real.log 2 < 1 := by
    linarith [Real.log_lt_sub_one_of_pos zero_lt_two (by norm_num : (2 : ℝ) ≠ 1)]
  have hgap : 0 < 1 / Real.log 2 - 1 := by
    have hgt : 1 < 1 / Real.log 2 := (one_lt_div log_two_pos_mine).mpr hlog_lt_one
    linarith
  let c : ℝ := (max M 0 + 1) / (1 / Real.log 2 - 1)
  refine ⟨fun _ ↦ -c, measurable_const, integrable_const _, integrable_const _, ?_⟩
  rw [integral_const, integral_const, probReal_univ, smul_eq_mul, smul_eq_mul, one_mul, one_mul]
  dsimp only [Real.logb]; rw [Real.log_exp]
  have hval : -c - -c / Real.log 2 = c * (1 / Real.log 2 - 1) := by ring
  rw [hval, div_mul_cancel₀ _ hgap.ne']
  linarith [le_max_left M 0]

/-- **Theorem 1 (Donsker–Varadhan Variational Representation, natural base, bounded measurable)**:
$D_{\mathrm{KL}}(P \parallel Q)$ is the supremum over bounded measurable $T : \Omega \to \mathbb{R}$
of $\mathrm{ofReal}(\mathbb{E}_P[T] - \log \mathbb{E}_Q[e^T])$. -/
theorem klDiv_eq_iSup_dv_bounded (P Q : Measure Ω) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    klDiv P Q = ⨆ (T : Ω → ℝ) (_ : Measurable T) (_ : ∃ C, ∀ x, |T x| ≤ C),
      ENNReal.ofReal (∫ x, T x ∂P - Real.log (∫ x, Real.exp (T x) ∂Q)) :=
  TauCeti.klDiv_eq_iSup_integral_sub_log_integral_exp

/-- **Theorem 1 (Donsker–Varadhan Variational Representation, natural base, all integrable $T$)**:
exact supremum over all $T : \Omega \to \mathbb{R}$ with $T \in L^1(P)$ and $e^T \in L^1(Q)$
(matching Theorem 1's domain: "all functions $T$ such that the two expectations are finite"). -/
theorem klDiv_eq_iSup_dv (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    klDiv P Q = ⨆ (T : Ω → ℝ) (_ : Integrable T P) (_ : Integrable (fun x ↦ Real.exp (T x)) Q),
      ENNReal.ofReal (∫ x, T x ∂P - Real.log (∫ x, Real.exp (T x) ∂Q)) := by
  refine le_antisymm ?_ (iSup_le fun T ↦ iSup_le fun hP ↦ iSup_le fun hQ ↦
    ofReal_integral_sub_log_integral_exp_le_klDiv hP hQ)
  rw [klDiv_eq_iSup_dv_bounded P Q]
  refine iSup_le fun T ↦ iSup_le fun hT ↦ iSup_le fun ⟨C, hC⟩ ↦ ?_
  have hP : Integrable T P :=
    Integrable.of_bound hT.aestronglyMeasurable C (ae_of_all _ fun x ↦ by
      simpa [Real.norm_eq_abs] using hC x)
  have hQ : Integrable (fun x ↦ Real.exp (T x)) Q :=
    Integrable.of_bound hT.exp.aestronglyMeasurable (Real.exp C) (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr ((le_abs_self (T x)).trans (hC x)))
  exact le_iSup_of_le T (le_iSup_of_le hP (le_iSup_of_le hQ le_rfl))

/-- **Theorem 1 (Consistent base-2 Donsker–Varadhan variational representation via $2^T$)**:
$D_{\mathrm{KL}}^{(2)}(P \parallel Q)$ is the supremum over all $T : \Omega \to \mathbb{R}$ with
$T \in L^1(P)$ and $2^T \in L^1(Q)$ of
$\mathrm{ofReal}(\mathbb{E}_P[T] - \log_2 \mathbb{E}_Q[2^T])$. -/
theorem klDivBits_eq_iSup_dv_rpow_two (P Q : Measure Ω) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    klDivBits P Q =
      ⨆ (T : Ω → ℝ) (_ : Integrable T P) (_ : Integrable (fun x ↦ (2 : ℝ) ^ (T x)) Q),
        ENNReal.ofReal (∫ x, T x ∂P - Real.logb 2 (∫ x, (2 : ℝ) ^ (T x) ∂Q)) := by
  have hlog2 : 0 < Real.log 2 := log_two_pos_mine
  have hinv_ne : (ENNReal.ofReal (Real.log 2))⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hlog2).ne'
  refine le_antisymm ?_ ?_
  · rw [klDivBits_def, klDiv_eq_iSup_dv P Q, div_eq_mul_inv, ENNReal.iSup_mul]
    refine iSup_le fun S ↦ ?_
    rw [ENNReal.iSup_mul]
    refine iSup_le fun hSP ↦ ?_
    rw [ENNReal.iSup_mul]
    refine iSup_le fun hSQ ↦ ?_
    let T : Ω → ℝ := fun x ↦ S x / Real.log 2
    have hTP : Integrable T P := hSP.div_const (Real.log 2)
    have hrpow : (fun x ↦ (2 : ℝ) ^ (T x)) = fun x ↦ Real.exp (S x) := by
      ext x; dsimp only [T]
      rw [Real.rpow_def_of_pos zero_lt_two, mul_div_cancel₀ _ hlog2.ne']
    have hTQ : Integrable (fun x ↦ (2 : ℝ) ^ (T x)) Q := hrpow.symm ▸ hSQ
    have hval : ENNReal.ofReal (∫ x, S x ∂P - Real.log (∫ x, Real.exp (S x) ∂Q)) *
        (ENNReal.ofReal (Real.log 2))⁻¹ =
        ENNReal.ofReal (∫ x, T x ∂P - Real.logb 2 (∫ x, (2 : ℝ) ^ (T x) ∂Q)) := by
      rw [← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos hlog2, sub_div, ← integral_div]
      simp only [T, Real.logb, hrpow]
    rw [hval]
    exact le_iSup_of_le T (le_iSup_of_le hTP (le_iSup_of_le hTQ le_rfl))
  · refine iSup_le fun T ↦ iSup_le fun hTP ↦ iSup_le fun hTQ ↦ ?_
    have hexp : (fun x ↦ Real.exp (Real.log 2 * T x)) = fun x ↦ (2 : ℝ) ^ (T x) := by
      ext x; rw [Real.rpow_def_of_pos zero_lt_two]
    have hle := ofReal_integral_sub_log_integral_exp_le_klDiv (hTP.const_mul (Real.log 2))
      (hexp.symm ▸ hTQ)
    rw [integral_const_mul, hexp] at hle
    have hdiv := ENNReal.div_le_div_right hle (ENNReal.ofReal (Real.log 2))
    rw [← ENNReal.ofReal_div_of_pos hlog2, sub_div, mul_div_cancel_left₀ _ hlog2.ne',
      ← klDivBits_def] at hdiv
    simpa only [Real.logb] using hdiv

/-- **Theorem 1 (Consistent base-2 Donsker–Varadhan variational representation via scaled $T$)**:
$D_{\mathrm{KL}}^{(2)}(P \parallel Q)$ is the supremum over all $T \in L^1(P)$ with
$e^T \in L^1(Q)$ of $\mathrm{ofReal}(\mathbb{E}_P[T / \ln 2] - \log_2 \mathbb{E}_Q[e^T])$. -/
theorem klDivBits_eq_iSup_dv_scaled (P Q : Measure Ω) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    klDivBits P Q =
      ⨆ (T : Ω → ℝ) (_ : Integrable T P) (_ : Integrable (fun x ↦ Real.exp (T x)) Q),
        ENNReal.ofReal ((∫ x, T x / Real.log 2 ∂P) - Real.logb 2 (∫ x, Real.exp (T x) ∂Q)) := by
  have hlog2 : 0 < Real.log 2 := log_two_pos_mine
  rw [klDivBits_def, klDiv_eq_iSup_dv P Q, div_eq_mul_inv, ENNReal.iSup_mul]
  refine iSup_congr fun T ↦ ?_
  rw [ENNReal.iSup_mul]
  refine iSup_congr fun _ ↦ ?_
  rw [ENNReal.iSup_mul]
  refine iSup_congr fun _ ↦ ?_
  rw [← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos hlog2, sub_div, ← integral_div]
  rfl

/-- **Theorem 1 (Real-valued base-2 Donsker–Varadhan lower bound via scaled test function)**:
for $D_{\mathrm{KL}}(P \parallel Q) < \infty$,
$\mathbb{E}_P[T / \ln 2] - \log_2 \mathbb{E}_Q[e^T] \le (D_{\mathrm{KL}}^{(2)}(P \parallel Q))$. -/
theorem dv_scaled_logb_le_toReal_klDivBits {P Q : Measure Ω} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {T : Ω → ℝ} (hkl : klDiv P Q ≠ ∞) (hP : Integrable T P)
    (hQ : Integrable (fun x ↦ Real.exp (T x)) Q) :
    (∫ x, T x / Real.log 2 ∂P) - Real.logb 2 (∫ x, Real.exp (T x) ∂Q) ≤
      (klDivBits P Q).toReal := by
  dsimp only [Real.logb]; rw [integral_div, ← sub_div, toReal_klDivBits]
  exact div_le_div_of_nonneg_right (integral_sub_log_integral_exp_le_toReal_klDiv hkl hP hQ)
    log_two_pos_mine.le

/-- **Theorem 1 (Real-valued base-2 Donsker–Varadhan lower bound via $2^T$)**:
for $D_{\mathrm{KL}}(P \parallel Q) < \infty$,
$\mathbb{E}_P[T] - \log_2 \mathbb{E}_Q[2^T] \le (D_{\mathrm{KL}}^{(2)}(P \parallel Q))$. -/
theorem dv_rpow_two_logb_le_toReal_klDivBits {P Q : Measure Ω} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {T : Ω → ℝ} (hkl : klDiv P Q ≠ ∞) (hP : Integrable T P)
    (hQ : Integrable (fun x ↦ (2 : ℝ) ^ (T x)) Q) :
    (∫ x, T x ∂P) - Real.logb 2 (∫ x, (2 : ℝ) ^ (T x) ∂Q) ≤ (klDivBits P Q).toReal := by
  have hexp_eq : (fun x ↦ Real.exp (Real.log 2 * T x)) = fun x ↦ (2 : ℝ) ^ (T x) := by
    ext x; rw [Real.rpow_def_of_pos zero_lt_two]
  have hbound := integral_sub_log_integral_exp_le_toReal_klDiv hkl (hP.const_mul (Real.log 2))
    (hexp_eq.symm ▸ hQ)
  rw [integral_const_mul, hexp_eq] at hbound
  have hdiv := div_le_div_of_nonneg_right hbound log_two_pos_mine.le
  dsimp only [Real.logb]
  rw [sub_div, mul_div_cancel_left₀ _ log_two_pos_mine.ne', ← toReal_klDivBits] at hdiv; exact hdiv

/-! ### Eqs. (10)–(11): Function-Family and Neural-Network Lower Bounds -/

/-- **Eq. (10) (`\label{Eq.11}`, nats)**: restricting the Donsker–Varadhan supremum to any family
$\mathcal{F} \subseteq \mathbb{R}^\Omega$ of integrable test functions yields a lower bound on
$D_{\mathrm{KL}}(P \parallel Q)$. -/
theorem iSup_family_dv_le_klDiv {P Q : Measure Ω} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {𝓕 : Set (Ω → ℝ)}
    (hP : ∀ T ∈ 𝓕, Integrable T P) (hQ : ∀ T ∈ 𝓕, Integrable (fun x ↦ Real.exp (T x)) Q) :
    (⨆ T ∈ 𝓕, ENNReal.ofReal (∫ x, T x ∂P - Real.log (∫ x, Real.exp (T x) ∂Q))) ≤ klDiv P Q :=
  iSup₂_le fun T hT ↦ ofReal_integral_sub_log_integral_exp_le_klDiv (hP T hT) (hQ T hT)

/-- **Eq. (10) (`\label{Eq.11}`, base-2 bits via $2^T$)**: restricting the base-2 Donsker–Varadhan
supremum to any integrable family $\mathcal{F}$ yields a lower bound on `klDivBits P Q`. -/
theorem iSup_family_dv_rpow_two_le_klDivBits {P Q : Measure Ω} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {𝓕 : Set (Ω → ℝ)}
    (hP : ∀ T ∈ 𝓕, Integrable T P) (hQ : ∀ T ∈ 𝓕, Integrable (fun x ↦ (2 : ℝ) ^ (T x)) Q) :
    (⨆ T ∈ 𝓕, ENNReal.ofReal (∫ x, T x ∂P - Real.logb 2 (∫ x, (2 : ℝ) ^ (T x) ∂Q))) ≤
      klDivBits P Q := by
  rw [klDivBits_eq_iSup_dv_rpow_two P Q]
  exact iSup₂_le fun T hT ↦
    le_iSup_of_le T (le_iSup_of_le (hP T hT) (le_iSup_of_le (hQ T hT) le_rfl))

/-- Neural-network family mutual information lower bound $I_\Theta(S; Y)$ (in nats) parameterized
by $(T_\theta)_{\theta \in \Theta}$ for a joint measure $\rho$ on $S \times Y$
(Section III-B, Eq. 11). -/
def neuralMutualInfoBound (ρ : Measure (S × Y)) (T : Θ → S × Y → ℝ) : ℝ≥0∞ :=
  ⨆ θ : Θ, ENNReal.ofReal
    (∫ z, T θ z ∂ρ - Real.log (∫ z, Real.exp (T θ z) ∂(ρ.fst.prod ρ.snd)))

/-- Definitional unfolding of `neuralMutualInfoBound`. -/
lemma neuralMutualInfoBound_def (ρ : Measure (S × Y)) (T : Θ → S × Y → ℝ) :
    neuralMutualInfoBound ρ T = ⨆ θ : Θ, ENNReal.ofReal
      (∫ z, T θ z ∂ρ - Real.log (∫ z, Real.exp (T θ z) ∂(ρ.fst.prod ρ.snd))) := by rfl

/-- Base-2 (bits) neural-network family mutual information lower bound $I_\Theta^{(2)}(S; Y)$
using base-2 exponential $2^{T_\theta}$ (Section III-B, Eq. 11). -/
def neuralMutualInfoBoundBits (ρ : Measure (S × Y)) (T : Θ → S × Y → ℝ) : ℝ≥0∞ :=
  ⨆ θ : Θ, ENNReal.ofReal
    (∫ z, T θ z ∂ρ - Real.logb 2 (∫ z, (2 : ℝ) ^ (T θ z) ∂(ρ.fst.prod ρ.snd)))

/-- Definitional unfolding of `neuralMutualInfoBoundBits`. -/
lemma neuralMutualInfoBoundBits_def (ρ : Measure (S × Y)) (T : Θ → S × Y → ℝ) :
    neuralMutualInfoBoundBits ρ T = ⨆ θ : Θ, ENNReal.ofReal
      (∫ z, T θ z ∂ρ - Real.logb 2 (∫ z, (2 : ℝ) ^ (T θ z) ∂(ρ.fst.prod ρ.snd))) := by rfl

/-- **Eq. (11) (nats)**: the neural mutual information bound $I_\Theta(S; Y)$ never exceeds
$I(\rho)$. -/
theorem neuralMutualInfoBound_le_mutualInfo (ρ : Measure (S × Y)) [IsProbabilityMeasure ρ]
    (T : Θ → S × Y → ℝ) (hρ : ∀ θ, Integrable (T θ) ρ)
    (hprod : ∀ θ, Integrable (fun z ↦ Real.exp (T θ z)) (ρ.fst.prod ρ.snd)) :
    neuralMutualInfoBound ρ T ≤ mutualInfo ρ := by
  rw [neuralMutualInfoBound_def, mutualInfo_def]
  exact iSup_le fun θ ↦ ofReal_integral_sub_log_integral_exp_le_klDiv (hρ θ) (hprod θ)

/-- **Eq. (11) (bits)**: the base-2 neural mutual information bound $I_\Theta^{(2)}(S; Y)$ never
exceeds `mutualInfoBits ρ`. -/
theorem neuralMutualInfoBoundBits_le_mutualInfoBits (ρ : Measure (S × Y)) [IsProbabilityMeasure ρ]
    (T : Θ → S × Y → ℝ) (hρ : ∀ θ, Integrable (T θ) ρ)
    (hprod : ∀ θ, Integrable (fun z ↦ (2 : ℝ) ^ (T θ z)) (ρ.fst.prod ρ.snd)) :
    neuralMutualInfoBoundBits ρ T ≤ mutualInfoBits ρ := by
  rw [neuralMutualInfoBoundBits_def, mutualInfoBits_eq_klDivBits, klDivBits_eq_iSup_dv_rpow_two]
  exact iSup_le fun θ ↦ le_iSup_of_le (T θ) (le_iSup_of_le (hρ θ) (le_iSup_of_le (hprod θ) le_rfl))

/-- Reparameterizing a neural family along $g : \Theta_1 \to \Theta_2$ can only decrease
`neuralMutualInfoBound`. -/
theorem neuralMutualInfoBound_comp_le (ρ : Measure (S × Y)) (T : Θ₂ → S × Y → ℝ) (g : Θ₁ → Θ₂) :
    neuralMutualInfoBound ρ (T ∘ g) ≤ neuralMutualInfoBound ρ T := by
  rw [neuralMutualInfoBound_def, neuralMutualInfoBound_def]
  exact iSup_comp_le
    (fun θ ↦ ENNReal.ofReal (∫ z, T θ z ∂ρ - Real.log (∫ z, Real.exp (T θ z) ∂(ρ.fst.prod ρ.snd))))
    g

/-! ### Definition 1 & Algorithm 1: Empirical MINE via `empiricalMeasureOfFintype` -/

private lemma integrable_empiricalMeasureOfFintype {α : Type*} [MeasurableSpace α] {n : ℕ}
    [NeZero n] (samples : Fin n → α) {f : α → ℝ} (hf : Measurable f) :
    Integrable f (empiricalMeasureOfFintype samples : Measure α) := by
  rw [empiricalMeasureOfFintype_toMeasure]
  refine integrable_finsetSum_measure.mpr fun i _ ↦ ?_
  have hdirac : Integrable f (Measure.dirac (samples i)) :=
    (integrable_congr (ae_eq_dirac' hf)).mpr (integrable_const (f (samples i)))
  exact hdirac.smul_measure (ENNReal.inv_ne_top.mpr (by simp [NeZero.ne n]))

private lemma integrable_prod_empiricalMeasureOfFintype {n : ℕ} [NeZero n]
    (sSamples : Fin n → S) (ySamples : Fin n → Y) {f : S × Y → ℝ} (hf : Measurable f) :
    Integrable f ((empiricalMeasureOfFintype sSamples : Measure S).prod
      (empiricalMeasureOfFintype ySamples : Measure Y)) := by
  rw [integrable_prod_iff hf.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun s ↦
      integrable_empiricalMeasureOfFintype ySamples (hf.comp measurable_prodMk_left),
    integrable_empiricalMeasureOfFintype sSamples
      hf.norm.stronglyMeasurable.integral_prod_right'.measurable⟩

private lemma integral_prod_empiricalMeasureOfFintype {n : ℕ} [NeZero n]
    (sSamples : Fin n → S) (ySamples : Fin n → Y) {f : S × Y → ℝ} (hf : Measurable f) :
    ∫ z, f z ∂((empiricalMeasureOfFintype sSamples : Measure S).prod
      (empiricalMeasureOfFintype ySamples : Measure Y)) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (n : ℝ)⁻¹ * ∑ j : Fin n, f (sSamples i, ySamples j) := by
  rw [integral_prod f (integrable_prod_empiricalMeasureOfFintype sSamples ySamples hf),
    integral_empiricalMeasureOfFintype hf.stronglyMeasurable.integral_prod_right']
  simp only [Fintype.card_fin, smul_eq_mul]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrow := integral_empiricalMeasureOfFintype (x := ySamples)
    (f := fun y ↦ f (sSamples i, y)) (hf.comp measurable_prodMk_left).stronglyMeasurable
  simpa only [Fintype.card_fin, smul_eq_mul] using hrow

private lemma map_toMeasure_empiricalMeasureOfFintype {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {n : ℕ} [NeZero n] (samples : Fin n → α) {g : α → β} (hg : Measurable g) :
    (empiricalMeasureOfFintype samples : Measure α).map g =
      (empiricalMeasureOfFintype (g ∘ samples) : Measure β) := by
  rw [empiricalMeasureOfFintype_toMeasure, empiricalMeasureOfFintype_toMeasure,
    Measure.map_finset_sum hg.aemeasurable]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Measure.map_smul _ hg.aemeasurable, Measure.map_dirac' hg, Function.comp_apply]

/-- The $n$-sample empirical MINE objective ($n \ge 1$) evaluated at a test function
$T : S \times Y \to \mathbb{R}$ on $n$ joint samples and $n$ marginal $Y$-samples
(Section III-B, Definition 1). -/
def mineObjective {n : ℕ} (jointSamples : Fin n → S × Y) (marginalYSamples : Fin n → Y)
    (T : S × Y → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * (∑ i : Fin n, T (jointSamples i)) -
    Real.log ((n : ℝ)⁻¹ * ∑ i : Fin n, (n : ℝ)⁻¹ *
      ∑ j : Fin n, Real.exp (T ((jointSamples i).1, marginalYSamples j)))

omit [MeasurableSpace S] [MeasurableSpace Y] in
/-- Definitional unfolding of `mineObjective`. -/
lemma mineObjective_def {n : ℕ} (jointSamples : Fin n → S × Y)
    (marginalYSamples : Fin n → Y) (T : S × Y → ℝ) :
    mineObjective jointSamples marginalYSamples T =
      (n : ℝ)⁻¹ * (∑ i : Fin n, T (jointSamples i)) -
        Real.log ((n : ℝ)⁻¹ * ∑ i : Fin n, (n : ℝ)⁻¹ *
          ∑ j : Fin n, Real.exp (T ((jointSamples i).1, marginalYSamples j))) := by rfl

/-- The $n$-sample base-2 (bits) empirical MINE objective ($n \ge 1$) evaluated at a test function
$T : S \times Y \to \mathbb{R}$ on $n$ joint samples and $n$ marginal $Y$-samples using base-2
exponential $2^T$ (Section III-B, Definition 1, `bare_jrnl.tex:675`). -/
def mineObjectiveBits {n : ℕ} (jointSamples : Fin n → S × Y)
    (marginalYSamples : Fin n → Y) (T : S × Y → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * (∑ i : Fin n, T (jointSamples i)) -
    Real.logb 2 ((n : ℝ)⁻¹ * ∑ i : Fin n, (n : ℝ)⁻¹ *
      ∑ j : Fin n, (2 : ℝ) ^ (T ((jointSamples i).1, marginalYSamples j)))

omit [MeasurableSpace S] [MeasurableSpace Y] in
/-- Definitional unfolding of `mineObjectiveBits`. -/
lemma mineObjectiveBits_def {n : ℕ} (jointSamples : Fin n → S × Y)
    (marginalYSamples : Fin n → Y) (T : S × Y → ℝ) :
    mineObjectiveBits jointSamples marginalYSamples T =
      (n : ℝ)⁻¹ * (∑ i : Fin n, T (jointSamples i)) -
        Real.logb 2 ((n : ℝ)⁻¹ * ∑ i : Fin n, (n : ℝ)⁻¹ *
          ∑ j : Fin n, (2 : ℝ) ^ (T ((jointSamples i).1, marginalYSamples j))) := by rfl

/-- **Definition 1**: the Mutual Information Neural Estimator
$\widehat{I}(S; Y)_n$ ($n \ge 1$) over a parameterized family
$T : \Theta \to S \times Y \to \mathbb{R}$. -/
def mineEstimator {n : ℕ} (jointSamples : Fin n → S × Y) (marginalYSamples : Fin n → Y)
    (T : Θ → S × Y → ℝ) : ℝ≥0∞ :=
  ⨆ θ : Θ, ENNReal.ofReal (mineObjective jointSamples marginalYSamples (T θ))

omit [MeasurableSpace S] [MeasurableSpace Y] in
/-- Definitional unfolding of `mineEstimator`. -/
lemma mineEstimator_def {n : ℕ} (jointSamples : Fin n → S × Y)
    (marginalYSamples : Fin n → Y) (T : Θ → S × Y → ℝ) :
    mineEstimator jointSamples marginalYSamples T =
      ⨆ θ : Θ, ENNReal.ofReal (mineObjective jointSamples marginalYSamples (T θ)) := by rfl

/-- **Definition 1 (`\label{def1}`, base-2 bits)**: the consistent base-2 Mutual Information Neural
Estimator $\widehat{I}^{(2)}(S; Y)_n$ ($n \ge 1$) over a parameterized family
$T : \Theta \to S \times Y \to \mathbb{R}$ (`bare_jrnl.tex:675`). -/
def mineEstimatorBits {n : ℕ} (jointSamples : Fin n → S × Y)
    (marginalYSamples : Fin n → Y) (T : Θ → S × Y → ℝ) : ℝ≥0∞ :=
  ⨆ θ : Θ, ENNReal.ofReal (mineObjectiveBits jointSamples marginalYSamples (T θ))

omit [MeasurableSpace S] [MeasurableSpace Y] in
/-- Definitional unfolding of `mineEstimatorBits`. -/
lemma mineEstimatorBits_def {n : ℕ} (jointSamples : Fin n → S × Y)
    (marginalYSamples : Fin n → Y) (T : Θ → S × Y → ℝ) :
    mineEstimatorBits jointSamples marginalYSamples T =
      ⨆ θ : Θ, ENNReal.ofReal (mineObjectiveBits jointSamples marginalYSamples (T θ)) := by rfl

/-- For any measurable test function $T : S \times Y \to \mathbb{R}$, `mineObjective` equals the
Donsker–Varadhan functional evaluated on the canonical empirical joint measure
`empiricalMeasureOfFintype jointSamples` and the product of empirical marginals
$\hat{P}_S^{(n)} \otimes \hat{P}_Y^{(n)}$. -/
theorem mineObjective_eq_empirical_dv {n : ℕ} [NeZero n] (jointSamples : Fin n → S × Y)
    (marginalYSamples : Fin n → Y) {T : S × Y → ℝ} (hT : Measurable T) :
    mineObjective jointSamples marginalYSamples T =
      ∫ z, T z ∂(empiricalMeasureOfFintype jointSamples : Measure (S × Y)) -
        Real.log (∫ z, Real.exp (T z) ∂((empiricalMeasureOfFintype (Prod.fst ∘ jointSamples) :
          Measure S).prod (empiricalMeasureOfFintype marginalYSamples : Measure Y))) := by
  rw [mineObjective_def, integral_empiricalMeasureOfFintype hT.stronglyMeasurable,
    integral_prod_empiricalMeasureOfFintype (Prod.fst ∘ jointSamples) marginalYSamples hT.exp]
  simp only [Fintype.card_fin, smul_eq_mul, Function.comp_apply]

private lemma measurable_rpow_two {α : Type*} [MeasurableSpace α] {f : α → ℝ}
    (hf : Measurable f) : Measurable (fun x ↦ (2 : ℝ) ^ (f x)) := by
  have heq : (fun x ↦ (2 : ℝ) ^ (f x)) = fun x ↦ Real.exp (Real.log 2 * f x) := by
    ext x; exact Real.rpow_def_of_pos zero_lt_two (f x)
  exact heq ▸ (hf.const_mul (Real.log 2)).exp

/-- For any measurable test function $T : S \times Y \to \mathbb{R}$, `mineObjectiveBits` equals
the base-2 Donsker–Varadhan functional with $2^T$ evaluated on the canonical empirical joint
measure `empiricalMeasureOfFintype jointSamples` and the product of empirical marginals
$\hat{P}_S^{(n)} \otimes \hat{P}_Y^{(n)}$ (`\label{def1}`, `bare_jrnl.tex:675`). -/
theorem mineObjectiveBits_eq_empirical_dv {n : ℕ} [NeZero n] (jointSamples : Fin n → S × Y)
    (marginalYSamples : Fin n → Y) {T : S × Y → ℝ} (hT : Measurable T) :
    mineObjectiveBits jointSamples marginalYSamples T =
      ∫ z, T z ∂(empiricalMeasureOfFintype jointSamples : Measure (S × Y)) -
        Real.logb 2 (∫ z, (2 : ℝ) ^ (T z) ∂((empiricalMeasureOfFintype (Prod.fst ∘ jointSamples) :
          Measure S).prod (empiricalMeasureOfFintype marginalYSamples : Measure Y))) := by
  rw [mineObjectiveBits_def, integral_empiricalMeasureOfFintype hT.stronglyMeasurable,
    integral_prod_empiricalMeasureOfFintype (Prod.fst ∘ jointSamples) marginalYSamples
      (measurable_rpow_two hT)]
  simp only [Fintype.card_fin, smul_eq_mul, Function.comp_apply]

/-- **Empirical Donsker–Varadhan bound for MINE**: for $n \ge 1$ and measurable test functions
$(T_\theta)_{\theta \in \Theta}$, `mineEstimator` is bounded above by the KL divergence between
the canonical empirical joint measure and the product of empirical marginals. -/
theorem mineEstimator_le_klDiv_empirical {n : ℕ} [NeZero n] (jointSamples : Fin n → S × Y)
    (marginalYSamples : Fin n → Y) (T : Θ → S × Y → ℝ) (hT : ∀ θ, Measurable (T θ)) :
    mineEstimator jointSamples marginalYSamples T ≤
      klDiv (empiricalMeasureOfFintype jointSamples : Measure (S × Y))
        ((empiricalMeasureOfFintype (Prod.fst ∘ jointSamples) : Measure S).prod
          (empiricalMeasureOfFintype marginalYSamples : Measure Y)) := by
  rw [mineEstimator_def]
  refine iSup_le fun θ ↦ ?_
  rw [mineObjective_eq_empirical_dv jointSamples marginalYSamples (hT θ)]
  exact ofReal_integral_sub_log_integral_exp_le_klDiv
    (integrable_empiricalMeasureOfFintype jointSamples (hT θ))
    (integrable_prod_empiricalMeasureOfFintype (Prod.fst ∘ jointSamples) marginalYSamples
      (hT θ).exp)

/-- **Empirical Donsker–Varadhan bound for MINE (base-2 bits)**: for $n \ge 1$ and measurable
test functions $(T_\theta)_{\theta \in \Theta}$, `mineEstimatorBits` is bounded above by
`klDivBits` between the canonical empirical joint measure and the product of empirical marginals. -/
theorem mineEstimatorBits_le_klDivBits_empirical {n : ℕ} [NeZero n] (jointSamples : Fin n → S × Y)
    (marginalYSamples : Fin n → Y) (T : Θ → S × Y → ℝ) (hT : ∀ θ, Measurable (T θ)) :
    mineEstimatorBits jointSamples marginalYSamples T ≤
      klDivBits (empiricalMeasureOfFintype jointSamples : Measure (S × Y))
        ((empiricalMeasureOfFintype (Prod.fst ∘ jointSamples) : Measure S).prod
          (empiricalMeasureOfFintype marginalYSamples : Measure Y)) := by
  rw [mineEstimatorBits_def, klDivBits_eq_iSup_dv_rpow_two]
  refine iSup_le fun θ ↦ ?_
  rw [mineObjectiveBits_eq_empirical_dv jointSamples marginalYSamples (hT θ)]
  exact le_iSup_of_le (T θ)
    (le_iSup_of_le (integrable_empiricalMeasureOfFintype jointSamples (hT θ))
      (le_iSup_of_le (integrable_prod_empiricalMeasureOfFintype (Prod.fst ∘ jointSamples)
        marginalYSamples (measurable_rpow_two (hT θ))) le_rfl))

/-- **Empirical mutual information bound for MINE (Definition 1)**: when the marginal $Y$-samples
are the second coordinates of the joint samples (`Prod.snd ∘ jointSamples`), `mineEstimator` is
bounded above by `mutualInfo (empiricalMeasureOfFintype jointSamples : Measure (S × Y))`. -/
theorem mineEstimator_le_mutualInfo_empirical {n : ℕ} [NeZero n] (jointSamples : Fin n → S × Y)
    (T : Θ → S × Y → ℝ) (hT : ∀ θ, Measurable (T θ)) :
    mineEstimator jointSamples (Prod.snd ∘ jointSamples) T ≤
      mutualInfo (empiricalMeasureOfFintype jointSamples : Measure (S × Y)) := by
  have hfst : (empiricalMeasureOfFintype jointSamples : Measure (S × Y)).fst =
      (empiricalMeasureOfFintype (Prod.fst ∘ jointSamples) : Measure S) :=
    map_toMeasure_empiricalMeasureOfFintype jointSamples measurable_fst
  have hsnd : (empiricalMeasureOfFintype jointSamples : Measure (S × Y)).snd =
      (empiricalMeasureOfFintype (Prod.snd ∘ jointSamples) : Measure Y) :=
    map_toMeasure_empiricalMeasureOfFintype jointSamples measurable_snd
  rw [mutualInfo_def, hfst, hsnd]
  exact mineEstimator_le_klDiv_empirical jointSamples (Prod.snd ∘ jointSamples) T hT

/-- **Empirical mutual information bound for MINE (Definition 1, base-2 bits)**: when the marginal
$Y$-samples are the second coordinates of the joint samples (`Prod.snd ∘ jointSamples`),
`mineEstimatorBits` is bounded above by
`mutualInfoBits (empiricalMeasureOfFintype jointSamples : Measure (S × Y))`. -/
theorem mineEstimatorBits_le_mutualInfoBits_empirical {n : ℕ} [NeZero n]
    (jointSamples : Fin n → S × Y) (T : Θ → S × Y → ℝ) (hT : ∀ θ, Measurable (T θ)) :
    mineEstimatorBits jointSamples (Prod.snd ∘ jointSamples) T ≤
      mutualInfoBits (empiricalMeasureOfFintype jointSamples : Measure (S × Y)) := by
  have hfst : (empiricalMeasureOfFintype jointSamples : Measure (S × Y)).fst =
      (empiricalMeasureOfFintype (Prod.fst ∘ jointSamples) : Measure S) :=
    map_toMeasure_empiricalMeasureOfFintype jointSamples measurable_fst
  have hsnd : (empiricalMeasureOfFintype jointSamples : Measure (S × Y)).snd =
      (empiricalMeasureOfFintype (Prod.snd ∘ jointSamples) : Measure Y) :=
    map_toMeasure_empiricalMeasureOfFintype jointSamples measurable_snd
  rw [mutualInfoBits_eq_klDivBits, hfst, hsnd]
  exact mineEstimatorBits_le_klDivBits_empirical jointSamples (Prod.snd ∘ jointSamples) T hT

/-- **Intended-domain non-vacuity for Eq. (11) and Definition 1**: on `Bool × Bool` with the
perfectly correlated uniform sample `![(false, false), (true, true)]` (whose empirical measure is
`diagonalBoolMeasure`) and the explicit 1-parameter family `T θ z = if z.1 = z.2 then θ else 0`,
both `neuralMutualInfoBound` and `mineEstimator` are strictly positive (`> 0`) and bounded above by
`mutualInfo diagonalBoolMeasure = ENNReal.ofReal (Real.log 2)`. -/
theorem exists_neuralMutualInfoBound_and_mineEstimator_pos :
    ∃ (samples : Fin 2 → Bool × Bool) (T : ℝ → Bool × Bool → ℝ),
      (∀ θ, Measurable (T θ)) ∧
      (empiricalMeasureOfFintype samples : Measure (Bool × Bool)) = diagonalBoolMeasure ∧
      0 < mineEstimator samples (Prod.snd ∘ samples) T ∧
      mineEstimator samples (Prod.snd ∘ samples) T ≤ mutualInfo diagonalBoolMeasure ∧
      0 < neuralMutualInfoBound diagonalBoolMeasure T ∧
      neuralMutualInfoBound diagonalBoolMeasure T ≤ mutualInfo diagonalBoolMeasure := by
  let samples : Fin 2 → Bool × Bool := ![(false, false), (true, true)]
  let T : ℝ → Bool × Bool → ℝ := fun θ z ↦ if z.1 = z.2 then θ else 0
  have hT : ∀ θ, Measurable (T θ) := fun _ ↦ measurable_of_finite _
  have hdiag_meas : Measurable (fun b : Bool ↦ (b, b)) := measurable_id.prodMk measurable_id
  have hemp : (empiricalMeasureOfFintype samples : Measure (Bool × Bool)) =
      diagonalBoolMeasure := by
    rw [empiricalMeasureOfFintype_toMeasure, diagonalBoolMeasure_def, uniformBoolMeasure_def,
      Measure.map_add _ _ hdiag_meas, Measure.map_smul _ hdiag_meas.aemeasurable,
      Measure.map_smul _ hdiag_meas.aemeasurable, Measure.map_dirac' hdiag_meas,
      Measure.map_dirac' hdiag_meas, Fin.sum_univ_two]
    ext s hs
    simp [samples, ENNReal.smul_def]
  have hobj_pos : 0 < mineObjective samples (Prod.snd ∘ samples) (T 1) := by
    rw [mineObjective_def]
    simp only [samples, T, Fin.sum_univ_two, Function.comp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
      Real.exp_zero, Nat.cast_ofNat]
    have hsimp : (2 : ℝ)⁻¹ * (1 + 1) -
        Real.log ((2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ * (Real.exp 1 + 1) + (2 : ℝ)⁻¹ * (1 + Real.exp 1))) =
        1 - Real.log ((Real.exp 1 + 1) / 2) := by ring_nf
    rw [hsimp]
    have hexp_gt : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    have hlt : (Real.exp 1 + 1) / 2 < Real.exp 1 := by linarith
    have hlog_lt : Real.log ((Real.exp 1 + 1) / 2) < 1 := by
      calc Real.log ((Real.exp 1 + 1) / 2) < Real.log (Real.exp 1) :=
            Real.log_lt_log (by linarith) hlt
        _ = 1 := Real.log_exp 1
    linarith
  have hmine_pos : 0 < mineEstimator samples (Prod.snd ∘ samples) T := by
    rw [mineEstimator_def]
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hobj_pos)
      (le_iSup (fun θ ↦ ENNReal.ofReal (mineObjective samples (Prod.snd ∘ samples) (T θ))) 1)
  have hmine_le :
      mineEstimator samples (Prod.snd ∘ samples) T ≤ mutualInfo diagonalBoolMeasure := by
    rw [← hemp]
    exact mineEstimator_le_mutualInfo_empirical samples T hT
  have hneural_eq : neuralMutualInfoBound diagonalBoolMeasure T =
      mineEstimator samples (Prod.snd ∘ samples) T := by
    rw [neuralMutualInfoBound_def, mineEstimator_def]
    refine iSup_congr fun θ ↦ congrArg ENNReal.ofReal ?_
    have hfst : diagonalBoolMeasure.fst =
        (empiricalMeasureOfFintype (Prod.fst ∘ samples) : Measure Bool) := by
      rw [← hemp]
      exact map_toMeasure_empiricalMeasureOfFintype samples measurable_fst
    have hsnd : diagonalBoolMeasure.snd =
        (empiricalMeasureOfFintype (Prod.snd ∘ samples) : Measure Bool) := by
      rw [← hemp]
      exact map_toMeasure_empiricalMeasureOfFintype samples measurable_snd
    rw [hfst, hsnd, ← hemp, mineObjective_eq_empirical_dv samples (Prod.snd ∘ samples) (hT θ)]
  exact ⟨samples, T, hT, hemp, hmine_pos, hmine_le, hneural_eq ▸ hmine_pos, hneural_eq ▸ hmine_le⟩

/-! ### Algorithm 1 (line 704) & Algorithm 2 (line 756): Same-Sample Discrepancy -/

omit [MeasurableSpace S] [MeasurableSpace Y] in
/-- **Algorithm 1 (`bare_jrnl.tex:704`) & Algorithm 2 (`bare_jrnl.tex:756`) Same-Sample Discrepancy
(natural base, Formalization Note Item 2)**: if the second sum of the batch objective is evaluated
on the same joint minibatch samples $(s^{(i)}, y^{(i)})$ instead of marginal samples
$\bar{y}^{(i)}$,
Jensen's inequality forces the objective to be non-positive ($\le 0$) for every test function $T$.
-/
theorem alg1_sameSample_objective_nonpos {k : ℕ} [NeZero k] (samples : Fin k → S × Y)
    (T : S × Y → ℝ) :
    (k : ℝ)⁻¹ * (∑ i : Fin k, T (samples i)) -
      Real.log ((k : ℝ)⁻¹ * ∑ i : Fin k, Real.exp (T (samples i))) ≤ 0 := by
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
  have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (NeZero.pos k))
  set Z : ℝ := (k : ℝ)⁻¹ * ∑ i : Fin k, Real.exp (T (samples i))
  have hZ_pos : 0 < Z := mul_pos (inv_pos.mpr hk_pos)
    (Finset.sum_pos (fun i _ ↦ Real.exp_pos _) hne)
  have hpt : ∀ i ∈ (Finset.univ : Finset (Fin k)),
      T (samples i) - Real.log Z + 1 ≤ Real.exp (T (samples i)) / Z := fun i _ ↦ by
    have h1 := Real.add_one_le_exp (T (samples i) - Real.log Z)
    rwa [Real.exp_sub, Real.exp_log hZ_pos] at h1
  have hsum_le := Finset.sum_le_sum hpt
  have hlhs : (∑ i : Fin k, (T (samples i) - Real.log Z + 1)) =
      (∑ i : Fin k, T (samples i)) - (k : ℝ) * Real.log Z + (k : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, mul_one]
  have hrhs : (∑ i : Fin k, Real.exp (T (samples i)) / Z) = (k : ℝ) := by
    rw [← Finset.sum_div, show ∑ i : Fin k, Real.exp (T (samples i)) = (k : ℝ) * Z by
      dsimp only [Z]; rw [← mul_assoc, mul_inv_cancel₀ hk_pos.ne', one_mul],
      mul_div_cancel_right₀ _ hZ_pos.ne']
  rw [hlhs, hrhs] at hsum_le
  have hmul := mul_le_mul_of_nonneg_left (by linarith : ∑ i : Fin k, T (samples i) ≤
    (k : ℝ) * Real.log Z) (inv_pos.mpr hk_pos).le
  rw [← mul_assoc, inv_mul_cancel₀ hk_pos.ne', one_mul] at hmul; linarith

omit [MeasurableSpace S] [MeasurableSpace Y] in
/-- **Strict negativity of the Algorithm 1 / Algorithm 2 same-sample objective (natural base,
Formalization Note Item 2)**: whenever $T$ takes at least two distinct values on the minibatch
`samples`, the same-sample objective is strictly negative ($< 0$). -/
theorem alg1_sameSample_objective_lt_zero {k : ℕ} [NeZero k] (samples : Fin k → S × Y)
    (T : S × Y → ℝ) {i₁ i₂ : Fin k} (hne : T (samples i₁) ≠ T (samples i₂)) :
    (k : ℝ)⁻¹ * (∑ i : Fin k, T (samples i)) -
      Real.log ((k : ℝ)⁻¹ * ∑ i : Fin k, Real.exp (T (samples i))) < 0 := by
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
  have huniv : (Finset.univ : Finset (Fin k)).Nonempty := ⟨i₁, Finset.mem_univ i₁⟩
  set Z : ℝ := (k : ℝ)⁻¹ * ∑ i : Fin k, Real.exp (T (samples i))
  have hZ_pos : 0 < Z := mul_pos (inv_pos.mpr hk_pos)
    (Finset.sum_pos (fun i _ ↦ Real.exp_pos _) huniv)
  have hex : ∃ i₀ ∈ (Finset.univ : Finset (Fin k)), T (samples i₀) - Real.log Z ≠ 0 := by
    by_cases h1 : T (samples i₁) - Real.log Z = 0
    · refine ⟨i₂, Finset.mem_univ i₂, fun h2 ↦ hne (by linarith)⟩
    · exact ⟨i₁, Finset.mem_univ i₁, h1⟩
  have hpt_le : ∀ i ∈ (Finset.univ : Finset (Fin k)),
      T (samples i) - Real.log Z + 1 ≤ Real.exp (T (samples i)) / Z := fun i _ ↦ by
    have h1 := Real.add_one_le_exp (T (samples i) - Real.log Z)
    rwa [Real.exp_sub, Real.exp_log hZ_pos] at h1
  obtain ⟨i₀, hi₀, hne₀⟩ := hex
  have hpt_lt : T (samples i₀) - Real.log Z + 1 < Real.exp (T (samples i₀)) / Z := by
    have h1 := Real.add_one_lt_exp hne₀
    rwa [Real.exp_sub, Real.exp_log hZ_pos] at h1
  have hsum_lt := Finset.sum_lt_sum hpt_le ⟨i₀, hi₀, hpt_lt⟩
  have hlhs : (∑ i : Fin k, (T (samples i) - Real.log Z + 1)) =
      (∑ i : Fin k, T (samples i)) - (k : ℝ) * Real.log Z + (k : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, mul_one]
  have hrhs : (∑ i : Fin k, Real.exp (T (samples i)) / Z) = (k : ℝ) := by
    rw [← Finset.sum_div, show ∑ i : Fin k, Real.exp (T (samples i)) = (k : ℝ) * Z by
      dsimp only [Z]; rw [← mul_assoc, mul_inv_cancel₀ hk_pos.ne', one_mul],
      mul_div_cancel_right₀ _ hZ_pos.ne']
  rw [hlhs, hrhs] at hsum_lt
  have hmul := mul_lt_mul_of_pos_left (by linarith : ∑ i : Fin k, T (samples i) <
    (k : ℝ) * Real.log Z) (inv_pos.mpr hk_pos)
  rw [← mul_assoc, inv_mul_cancel₀ hk_pos.ne', one_mul] at hmul; linarith

omit [MeasurableSpace S] [MeasurableSpace Y] in
/-- **Algorithm 1 / Algorithm 2 Same-Sample Discrepancy (consistent base-2, Formalization Note
Item 2)**: with base-2 logarithm $\log_2$ and base-2 exponential $2^T$, evaluating the second batch
sum on the same joint samples $(s^{(i)}, y^{(i)})$ also forces the objective to be non-positive
($\le 0$). -/
theorem alg1_sameSample_objective_rpow_two_nonpos {k : ℕ} [NeZero k] (samples : Fin k → S × Y)
    (T : S × Y → ℝ) :
    (k : ℝ)⁻¹ * (∑ i : Fin k, T (samples i)) -
      Real.logb 2 ((k : ℝ)⁻¹ * ∑ i : Fin k, (2 : ℝ) ^ (T (samples i))) ≤ 0 := by
  have h := alg1_sameSample_objective_nonpos samples (fun z ↦ Real.log 2 * T z)
  have hexp : ∀ i : Fin k, Real.exp (Real.log 2 * T (samples i)) = (2 : ℝ) ^ (T (samples i)) :=
    fun i ↦ (Real.rpow_def_of_pos zero_lt_two (T (samples i))).symm
  simp_rw [hexp, ← Finset.mul_sum] at h
  have hdiv := div_nonpos_of_nonpos_of_nonneg h log_two_pos_mine.le
  dsimp only [Real.logb]
  rw [sub_div, mul_left_comm, mul_div_cancel_left₀ _ log_two_pos_mine.ne'] at hdiv
  exact hdiv

omit [MeasurableSpace S] [MeasurableSpace Y] in
/-- **Strict negativity of the Algorithm 1 / Algorithm 2 same-sample objective (consistent base-2,
Formalization Note Item 2)**: whenever $T$ takes at least two distinct values on the minibatch
`samples`, the base-2 same-sample objective is strictly negative ($< 0$). -/
theorem alg1_sameSample_objective_rpow_two_lt_zero {k : ℕ} [NeZero k] (samples : Fin k → S × Y)
    (T : S × Y → ℝ) {i₁ i₂ : Fin k} (hne : T (samples i₁) ≠ T (samples i₂)) :
    (k : ℝ)⁻¹ * (∑ i : Fin k, T (samples i)) -
      Real.logb 2 ((k : ℝ)⁻¹ * ∑ i : Fin k, (2 : ℝ) ^ (T (samples i))) < 0 := by
  have hne' : Real.log 2 * T (samples i₁) ≠ Real.log 2 * T (samples i₂) :=
    fun h ↦ hne (mul_left_cancel₀ log_two_pos_mine.ne' h)
  have h := alg1_sameSample_objective_lt_zero samples (fun z ↦ Real.log 2 * T z) hne'
  have hexp : ∀ i : Fin k, Real.exp (Real.log 2 * T (samples i)) = (2 : ℝ) ^ (T (samples i)) :=
    fun i ↦ (Real.rpow_def_of_pos zero_lt_two (T (samples i))).symm
  simp_rw [hexp, ← Finset.mul_sum] at h
  have hdiv := div_neg_of_neg_of_pos h log_two_pos_mine
  dsimp only [Real.logb]
  rw [sub_div, mul_left_comm, mul_div_cancel_left₀ _ log_two_pos_mine.ne'] at hdiv
  exact hdiv

/-- **Non-vacuity witness for `alg1_sameSample_objective_lt_zero` and
`alg1_sameSample_objective_rpow_two_lt_zero`**: on `Fin 2 → Bool × Bool` with correlated samples
`![(false, false), (true, true)]` and test function `T z = if z.1 then 1 else 0`, both the
natural-base and base-2 same-sample objectives are strictly negative ($< 0$). -/
theorem exists_alg1_sameSample_objective_lt_zero_witness :
    ∃ (samples : Fin 2 → Bool × Bool) (T : Bool × Bool → ℝ),
      ((2 : ℝ)⁻¹ * (∑ i : Fin 2, T (samples i)) -
        Real.log ((2 : ℝ)⁻¹ * ∑ i : Fin 2, Real.exp (T (samples i))) < 0) ∧
      ((2 : ℝ)⁻¹ * (∑ i : Fin 2, T (samples i)) -
        Real.logb 2 ((2 : ℝ)⁻¹ * ∑ i : Fin 2, (2 : ℝ) ^ (T (samples i))) < 0) := by
  let samples : Fin 2 → Bool × Bool := ![(false, false), (true, true)]
  let T : Bool × Bool → ℝ := fun z ↦ if z.1 then 1 else 0
  have hne : T (samples 0) ≠ T (samples 1) := by
    simp [samples, T]
  exact ⟨samples, T,
    alg1_sameSample_objective_lt_zero samples T hne,
    alg1_sameSample_objective_rpow_two_lt_zero samples T hne⟩

end DonskerVaradhanAndMINE

end Papers.arxiv_2112_09651
