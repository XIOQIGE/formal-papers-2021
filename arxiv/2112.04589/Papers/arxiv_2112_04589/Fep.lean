module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gorgui Gning, Aladji Babacar Niang, Modou
   Ngom, Gane Samb Lo, "Moments estimators and omnibus chi-square tests for some usual
   probability laws", arXiv:2112.04589 (v1), https://arxiv.org/abs/2112.04589. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import PaperLib.Probability.Moments.StudentStatistic
public import PaperLib.Statistics.Nonparametric.HigherMoments
public import Mathlib.Probability.Moments.Basic

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky

/-!
# Functional Empirical Process (`fep`) and Sample-Moment Asymptotic Linearizations

This module formalizes Section 1.1–1.2 and the shared sample-moment asymptotic expansions in
Section 4.1 of Gning, Niang, Ngom, and Lo (`arXiv:2112.04589v1`):

## Main declarations

- **Section 1.1 (`\label{ss-fep}`, Lemma 1 `\label{lemma.tool.1}`)**: `MemFepClass`
  ($\mathcal{F}(S)$), eqs. `\label{var}` and `\label{esp}`, linear-space closure, `fep`
  ($\mathbb{G}_n(f)$), `fepCov`, `fepVec`, `fepCovMatrix`, Cramér–Wold covariance-quadratic
  identity, and Lemma 1 (`tendstoInDistribution_fepVec`).
- **Section 1.2**: empirical moments `sampleRawMoment`, `sampleMean`,
  `sampleSecondMoment`, `sampleCenteredMoment`, and unbiased sample variance `sampleVariance`
  backed by `ProbabilityTheory.finsetSampleMean`, `ProbabilityTheory.sampleCentralMoment`, and
  `ProbabilityTheory.besselSampleVariance` (with population moments using
  `ProbabilityTheory.moment` and `ProbabilityTheory.centralMoment`).
- **Section 4.1 (eqs. `\label{gamma_01}`–`\label{gamma_05}`)**: monomials `h1`, `h2`, exact FEP
  decompositions (`sampleMean_eq_add_fep`, `sampleSecondMoment_eq_add_fep`), algebraic variance
  identity (`sampleVariance_eq_div_sub`), and reusable Fréchet-derivative FEP linearizations in
  probability (`tendsto_fep_linearization_of_sampleMomentVec`,
  `tendsto_measureReal_sampleMean_sq_sub_fep`, `tendsto_measureReal_sampleVariance_sub_fep`,
  `tendsto_fep_linearization_of_sampleMeanVarVec`).

## Source correspondence

From `2021_11_21_moment_estimator_gningNiang_Lo.tex`:

- §1.1 (`\label{ss-fep}`, lines 129–156): `MemFepClass`,
  `memFepClass_iff_measurable_and_integrable_sq_sub`,
  `MemFepClass.integrable_abs`, `MemFepClass.linearComb`, `fep`, `fep_linearComb`.
- Lemma 1 (`\label{lemma.tool.1}`, lines 159–198): `fepCov`, `fepVec`, `fepCovMatrix`,
  `variance_sum_eq_quadForm_fepCov`, `tendstoInDistribution_fepVec`.
- §1.2 (`\label{omnibus}`, lines 200–217): `sampleRawMoment`, `sampleMean`, `sampleSecondMoment`,
  `sampleCenteredMoment`, `sampleVariance`.
- §4.1 eqs. (4.1)–(4.5) (`\label{gamma_01}`–`\label{gamma_05}`, lines 761–793): `h1`, `h2`,
  `sampleMean_eq_add_fep`, `sampleVariance_eq_div_sub`, `tendsto_measureReal_sampleMean_sq_sub_fep`,
  `sampleSecondMoment_eq_add_fep`, `tendsto_measureReal_sampleVariance_sub_fep`.

## Formalization Notes

- Line 135 writes "defined on $\mathbb{R}$" while line 129 states values in a metric space $(S, d)$;
  `MemFepClass` generalizes directly to any `[MeasurableSpace S]`.
- Line 211 prints $\overline{X}_{k, n} = \overline{X}_n$ omitting $k = 1$; formalized in
  `sampleRawMoment_one`.
- Section 4.1 lines 776 and 792 write remainder $O_p(n^{-1/2})$ in the scaled delta-method
  expansions (and line 786 prints $(1 - 1/n)^{-1} = 1 + O_p(1)$); the formalized asymptotic error is
  $o_p(n^{-1/2})$ (`Tendsto (fun n ↦ P.real {ω | ε ≤ |...|}) atTop (𝓝 0)`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2112_04589

/-! ### 1. Section 1.1: Functional Empirical Process and Lemma 1 -/

section FunctionalEmpiricalProcess

variable {Ω S : Type*} [MeasurableSpace Ω]

/-- The functional empirical process (`fep`) class $\mathcal{F}(S)$ of real-valued measurable
observables `f : S → ℝ` whose composition with `Z₀ : Ω → S` belongs to `L²(P)`
(Section 1.1 `\label{ss-fep}`, eq. (1.1) `\label{var}`, line 149). -/
def MemFepClass [MeasurableSpace S] (P : Measure Ω) (Z₀ : Ω → S) (f : S → ℝ) : Prop :=
  Measurable f ∧ MemLp (fun ω ↦ f (Z₀ ω)) 2 P

theorem memFepClass_def [MeasurableSpace S] (P : Measure Ω) (Z₀ : Ω → S) (f : S → ℝ) :
    MemFepClass P Z₀ f = (Measurable f ∧ MemLp (fun ω ↦ f (Z₀ ω)) 2 P) := by rfl

@[simp, grind =]
theorem memFepClass_iff [MeasurableSpace S] (P : Measure Ω) (Z₀ : Ω → S) (f : S → ℝ) :
    MemFepClass P Z₀ f ↔ Measurable f ∧ MemLp (fun ω ↦ f (Z₀ ω)) 2 P := by exact Iff.rfl

theorem MemFepClass.measurable [MeasurableSpace S] {P : Measure Ω} {Z₀ : Ω → S} {f : S → ℝ}
    (hf : MemFepClass P Z₀ f) : Measurable f := by exact hf.1

theorem MemFepClass.memLp [MeasurableSpace S] {P : Measure Ω} {Z₀ : Ω → S} {f : S → ℝ}
    (hf : MemFepClass P Z₀ f) : MemLp (fun ω ↦ f (Z₀ ω)) 2 P := by exact hf.2

/-- If `Z₀` has law `ν` under `P`, `f` is measurable, and `f ∈ L²(ν)`, then
`f ∈ MemFepClass P Z₀`. -/
theorem memFepClass_of_hasLaw [MeasurableSpace S] {P : Measure Ω} {Z₀ : Ω → S} {ν : Measure S}
    (hZ0 : HasLaw Z₀ ν P) {f : S → ℝ} (hf_meas : Measurable f) (hf : MemLp f 2 ν) :
    MemFepClass P Z₀ f := by
  have hf' : MemLp f 2 (P.map Z₀) := hZ0.map_eq.symm ▸ hf
  exact ⟨hf_meas, (memLp_map_measure_iff hf'.aestronglyMeasurable hZ0.aemeasurable).mp hf'⟩

/-- Equation (1.1): centered square integrability for `f ∈ \mathcal{F}(S)`. -/
theorem MemFepClass.integrable_sq_sub [MeasurableSpace S] {P : Measure Ω} [IsFiniteMeasure P]
    {Z₀ : Ω → S} {f : S → ℝ} (hf : MemFepClass P Z₀ f) :
    Integrable (fun ω ↦ (f (Z₀ ω) - ∫ ω', f (Z₀ ω') ∂P) ^ 2) P :=
  (MeasureTheory.MemLp.sub hf.memLp (memLp_const _)).integrable_sq

/-- Characterization of `MemFepClass` via measurability and eq. (1.1) (`\label{var}`, line 138)
finite centered second moment on any finite measure space when `Z₀` is `AEMeasurable`. -/
theorem memFepClass_iff_measurable_and_integrable_sq_sub [MeasurableSpace S]
    {P : Measure Ω} [IsFiniteMeasure P] {Z₀ : Ω → S} (hZ0 : AEMeasurable Z₀ P) {f : S → ℝ} :
    MemFepClass P Z₀ f ↔
      Measurable f ∧ Integrable (fun ω ↦ (f (Z₀ ω) - ∫ ω', f (Z₀ ω') ∂P) ^ 2) P := by
  refine ⟨fun hf ↦ ⟨hf.measurable, hf.integrable_sq_sub⟩, fun ⟨hf_meas, hsq⟩ ↦ ⟨hf_meas, ?_⟩⟩
  have hae : AEStronglyMeasurable (fun ω ↦ f (Z₀ ω)) P :=
    (hf_meas.comp_aemeasurable hZ0).aestronglyMeasurable
  have hsub : MemLp (fun ω ↦ f (Z₀ ω) - ∫ ω', f (Z₀ ω') ∂P) 2 P :=
    (memLp_two_iff_integrable_sq (hae.sub aestronglyMeasurable_const)).mpr hsq
  have heq : (fun ω ↦ f (Z₀ ω) - ∫ ω', f (Z₀ ω') ∂P) +
      (fun _ ↦ ∫ ω', f (Z₀ ω') ∂P) = fun ω ↦ f (Z₀ ω) := by
    ext ω; exact sub_add_cancel _ _
  exact heq ▸ hsub.add (memLp_const (∫ ω', f (Z₀ ω') ∂P))

/-- For `f ∈ \mathcal{F}(S)` on a finite measure space, `ω ↦ f (Z₀ ω)` is `P`-integrable. -/
theorem MemFepClass.integrable [MeasurableSpace S] {P : Measure Ω} [IsFiniteMeasure P]
    {Z₀ : Ω → S} {f : S → ℝ} (hf : MemFepClass P Z₀ f) : Integrable (fun ω ↦ f (Z₀ ω)) P :=
  MeasureTheory.MemLp.integrable one_le_two hf.memLp

/-- Equation (1.2): absolute-value integrability for `f ∈ \mathcal{F}(S)`. -/
theorem MemFepClass.integrable_abs [MeasurableSpace S] {P : Measure Ω} [IsFiniteMeasure P]
    {Z₀ : Ω → S} {f : S → ℝ} (hf : MemFepClass P Z₀ f) : Integrable (fun ω ↦ |f (Z₀ ω)|) P := by
  simpa only [Real.norm_eq_abs] using hf.integrable.norm

theorem memFepClass_zero [MeasurableSpace S] (P : Measure Ω) (Z₀ : Ω → S) :
    MemFepClass P Z₀ (fun _ ↦ 0) :=
  ⟨measurable_const, MemLp.zero⟩

theorem memFepClass_const [MeasurableSpace S] (P : Measure Ω) [IsFiniteMeasure P]
    (Z₀ : Ω → S) (c : ℝ) : MemFepClass P Z₀ (fun _ ↦ c) :=
  ⟨measurable_const, memLp_const c⟩

theorem MemFepClass.add [MeasurableSpace S] {P : Measure Ω} {Z₀ : Ω → S} {f g : S → ℝ}
    (hf : MemFepClass P Z₀ f) (hg : MemFepClass P Z₀ g) :
    MemFepClass P Z₀ (fun x ↦ f x + g x) :=
  ⟨hf.measurable.add hg.measurable, MeasureTheory.MemLp.add hf.memLp hg.memLp⟩

theorem MemFepClass.neg [MeasurableSpace S] {P : Measure Ω} {Z₀ : Ω → S} {f : S → ℝ}
    (hf : MemFepClass P Z₀ f) : MemFepClass P Z₀ (fun x ↦ -f x) :=
  ⟨hf.measurable.neg, MeasureTheory.MemLp.neg hf.memLp⟩

theorem MemFepClass.sub [MeasurableSpace S] {P : Measure Ω} {Z₀ : Ω → S} {f g : S → ℝ}
    (hf : MemFepClass P Z₀ f) (hg : MemFepClass P Z₀ g) :
    MemFepClass P Z₀ (fun x ↦ f x - g x) :=
  ⟨hf.measurable.sub hg.measurable, MeasureTheory.MemLp.sub hf.memLp hg.memLp⟩

theorem MemFepClass.const_mul [MeasurableSpace S] {P : Measure Ω} {Z₀ : Ω → S} {f : S → ℝ}
    (hf : MemFepClass P Z₀ f) (a : ℝ) : MemFepClass P Z₀ (fun x ↦ a * f x) :=
  ⟨hf.measurable.const_mul a, MeasureTheory.MemLp.const_mul hf.memLp a⟩

theorem MemFepClass.linearComb [MeasurableSpace S] {P : Measure Ω} {Z₀ : Ω → S} {f g : S → ℝ}
    (hf : MemFepClass P Z₀ f) (hg : MemFepClass P Z₀ g) (a b : ℝ) :
    MemFepClass P Z₀ (fun x ↦ a * f x + b * g x) := (hf.const_mul a).add (hg.const_mul b)

/-- The **functional empirical process**
$\mathbb{G}_n(f) = n^{-1/2} \sum_{i < n} (f(Z_i) - \mathbb{E}[f(Z_i)])$
from Section 1.1 (`\label{ss-fep}`, line 132). -/
def fep (P : Measure Ω) (Z : ℕ → Ω → S) (n : ℕ) (f : S → ℝ) (ω : Ω) : ℝ :=
  (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, (f (Z i ω) - ∫ ω', f (Z i ω') ∂P)

theorem fep_def (P : Measure Ω) (Z : ℕ → Ω → S) (n : ℕ) (f : S → ℝ) (ω : Ω) :
    fep P Z n f ω =
      (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, (f (Z i ω) - ∫ ω', f (Z i ω') ∂P) := by rfl

@[simp, grind =]
theorem fep_zero_samples (P : Measure Ω) (Z : ℕ → Ω → S) (f : S → ℝ) (ω : Ω) :
    fep P Z 0 f ω = 0 := by simp [fep_def]

@[simp, grind =]
theorem fep_zero_fun (P : Measure Ω) (Z : ℕ → Ω → S) (n : ℕ) (ω : Ω) :
    fep P Z n (fun _ ↦ 0) ω = 0 := by simp [fep_def]

theorem fep_eq_of_identDistrib [MeasurableSpace S] {P : Measure Ω} {Z : ℕ → Ω → S}
    (hident : ∀ i, IdentDistrib (Z i) (Z 0) P P) {f : S → ℝ} (hf : Measurable f)
    (n : ℕ) (ω : Ω) :
    fep P Z n f ω =
      (√(n : ℝ))⁻¹ * (∑ i ∈ Finset.range n, f (Z i ω) - (n : ℝ) * ∫ ω', f (Z 0 ω') ∂P) := by
  have hint (i : ℕ) : ∫ ω', f (Z i ω') ∂P = ∫ ω', f (Z 0 ω') ∂P := ((hident i).comp hf).integral_eq
  simp only [fep_def, hint, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]

/-- Linearity of the functional empirical process $\mathbb{G}_n$:
$a \mathbb{G}_n(f) + b \mathbb{G}_n(g) = \mathbb{G}_n(a f + b g)$ (Section 1.1, line 154). -/
theorem fep_linearComb {P : Measure Ω} {Z : ℕ → Ω → S} {n : ℕ} {f g : S → ℝ}
    (hf : ∀ i < n, Integrable (fun ω ↦ f (Z i ω)) P)
    (hg : ∀ i < n, Integrable (fun ω ↦ g (Z i ω)) P) (a b : ℝ) (ω : Ω) :
    a * fep P Z n f ω + b * fep P Z n g ω = fep P Z n (fun x ↦ a * f x + b * g x) ω := by
  simp only [fep_def]
  have hsum :
      ∑ i ∈ Finset.range n,
          (a * f (Z i ω) + b * g (Z i ω) - ∫ ω', (a * f (Z i ω') + b * g (Z i ω')) ∂P) =
        a * ∑ i ∈ Finset.range n, (f (Z i ω) - ∫ ω', f (Z i ω') ∂P) +
          b * ∑ i ∈ Finset.range n, (g (Z i ω) - ∫ ω', g (Z i ω') ∂P) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hfi := hf i (Finset.mem_range.mp hi)
    have hgi := hg i (Finset.mem_range.mp hi)
    rw [integral_add (hfi.const_mul a) (hgi.const_mul b), integral_const_mul, integral_const_mul]
    ring
  rw [hsum]; ring

theorem fep_const_mul {P : Measure Ω} {Z : ℕ → Ω → S} (n : ℕ) (f : S → ℝ) (a : ℝ) (ω : Ω) :
    a * fep P Z n f ω = fep P Z n (fun x ↦ a * f x) ω := by
  simp only [fep_def, integral_const_mul]
  have hsum : ∑ i ∈ Finset.range n, (a * f (Z i ω) - a * ∫ ω', f (Z i ω') ∂P) =
      a * ∑ i ∈ Finset.range n, (f (Z i ω) - ∫ ω', f (Z i ω') ∂P) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]; ring

theorem fep_add {P : Measure Ω} {Z : ℕ → Ω → S} {n : ℕ} {f g : S → ℝ}
    (hf : ∀ i < n, Integrable (fun ω ↦ f (Z i ω)) P)
    (hg : ∀ i < n, Integrable (fun ω ↦ g (Z i ω)) P) (ω : Ω) :
    fep P Z n f ω + fep P Z n g ω = fep P Z n (fun x ↦ f x + g x) ω := by
  simpa only [one_mul] using fep_linearComb hf hg 1 1 ω

theorem fep_sub {P : Measure Ω} {Z : ℕ → Ω → S} {n : ℕ} {f g : S → ℝ}
    (hf : ∀ i < n, Integrable (fun ω ↦ f (Z i ω)) P)
    (hg : ∀ i < n, Integrable (fun ω ↦ g (Z i ω)) P) (ω : Ω) :
    fep P Z n f ω - fep P Z n g ω = fep P Z n (fun x ↦ f x - g x) ω := by
  simpa only [one_mul, neg_one_mul, sub_eq_add_neg] using fep_linearComb hf hg 1 (-1) ω

theorem fep_finset_sum {ι : Type*} (s : Finset ι) {P : Measure Ω} {Z : ℕ → Ω → S} {n : ℕ}
    {f : ι → S → ℝ} (hf : ∀ j ∈ s, ∀ i < n, Integrable (fun ω ↦ f j (Z i ω)) P) (ω : Ω) :
    ∑ j ∈ s, fep P Z n (f j) ω = fep P Z n (fun x ↦ ∑ j ∈ s, f j x) ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i < n, Integrable (fun ω ↦ ∑ j ∈ s, f j (Z i ω)) P := fun i hi ↦
      integrable_finsetSum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj) i hi
    rw [Finset.sum_insert ha, ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)), fep_add hfa hfs]
    congr 1; ext x; exact (Finset.sum_insert (f := fun j ↦ f j x) ha).symm

/-- The asymptotic covariance kernel $\Gamma(f, g) = \mathrm{Cov}_P(f(Z_0), g(Z_0))$ from
Lemma 1 (`\label{lemma.tool.1}`, line 169). -/
def fepCov (P : Measure Ω) (Z₀ : Ω → S) (f g : S → ℝ) : ℝ :=
  cov[fun ω ↦ f (Z₀ ω), fun ω ↦ g (Z₀ ω); P]

theorem fepCov_def (P : Measure Ω) (Z₀ : Ω → S) (f g : S → ℝ) :
    fepCov P Z₀ f g = cov[fun ω ↦ f (Z₀ ω), fun ω ↦ g (Z₀ ω); P] := by rfl

theorem fepCov_comm (P : Measure Ω) (Z₀ : Ω → S) (f g : S → ℝ) :
    fepCov P Z₀ f g = fepCov P Z₀ g f := covariance_comm _ _

theorem fepCov_self_eq_variance {P : Measure Ω} {Z₀ : Ω → S} {f : S → ℝ}
    (hf : AEMeasurable (fun ω ↦ f (Z₀ ω)) P) :
    fepCov P Z₀ f f = Var[fun ω ↦ f (Z₀ ω); P] := covariance_self hf

/-- The $k$-dimensional functional empirical process vector
${}^t(\mathbb{G}_n(f_1), \dots, \mathbb{G}_n(f_k)) \in \mathbb{R}^k$ from Lemma 1 (line 163). -/
def fepVec (P : Measure Ω) (Z : ℕ → Ω → S) (n : ℕ) {k : ℕ} (f : Fin k → S → ℝ) (ω : Ω) :
    EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun i : Fin k ↦ fep P Z n (f i) ω)

theorem fepVec_def (P : Measure Ω) (Z : ℕ → Ω → S) (n : ℕ) {k : ℕ} (f : Fin k → S → ℝ) (ω : Ω) :
    fepVec P Z n f ω = WithLp.toLp 2 (fun i : Fin k ↦ fep P Z n (f i) ω) := by rfl

@[simp, grind =]
theorem fepVec_apply (P : Measure Ω) (Z : ℕ → Ω → S) (n : ℕ) {k : ℕ} (f : Fin k → S → ℝ)
    (ω : Ω) (i : Fin k) : fepVec P Z n f ω i = fep P Z n (f i) ω := by rfl

/-- The $k \times k$ covariance matrix $(\Gamma(f_i, f_j))_{1 \le i, j \le k}$ of Lemma 1
(line 164). -/
def fepCovMatrix (P : Measure Ω) (Z₀ : Ω → S) {k : ℕ} (f : Fin k → S → ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j : Fin k ↦ fepCov P Z₀ (f i) (f j)

theorem fepCovMatrix_def (P : Measure Ω) (Z₀ : Ω → S) {k : ℕ} (f : Fin k → S → ℝ) :
    fepCovMatrix P Z₀ f = Matrix.of fun i j : Fin k ↦ fepCov P Z₀ (f i) (f j) := by rfl

@[simp, grind =]
theorem fepCovMatrix_apply (P : Measure Ω) (Z₀ : Ω → S) {k : ℕ} (f : Fin k → S → ℝ)
    (i j : Fin k) : fepCovMatrix P Z₀ f i j = fepCov P Z₀ (f i) (f j) := by rfl

private lemma memLp_toLp_of_forall {ι : Type*} [Fintype ι] {P : Measure Ω} {g : ι → Ω → ℝ}
    (hg : ∀ i, MemLp (g i) 2 P) : MemLp (fun ω ↦ WithLp.toLp 2 (fun i ↦ g i ω)) 2 P := by
  classical
  let e (i : ι) : ℝ →L[ℝ] EuclideanSpace ℝ ι :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (WithLp.toLp 2 (Pi.single i (1 : ℝ)))
  have heq : (fun ω ↦ WithLp.toLp 2 (fun i ↦ g i ω)) = fun ω ↦ ∑ i : ι, e i (g i ω) := by
    ext ω j; simp [e, Pi.single_apply]
  rw [heq]
  exact memLp_finsetSum Finset.univ fun i _ ↦ (e i).comp_memLp' (hg i)

private lemma integral_toLp_apply {ι : Type*} [Fintype ι] {P : Measure Ω} [IsFiniteMeasure P]
    {g : ι → Ω → ℝ} (hg : ∀ i, MemLp (g i) 2 P) (i : ι) :
    (∫ ω, WithLp.toLp 2 (fun j ↦ g j ω) ∂P) i = ∫ ω, g i ω ∂P := by
  classical
  have hLp : MemLp (fun ω ↦ WithLp.toLp 2 (fun j ↦ g j ω)) 2 P := memLp_toLp_of_forall hg
  exact ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (hLp.integrable one_le_two)).symm

theorem fepCovMatrix_eq_covMatrix_map [MeasurableSpace S] {P : Measure Ω} {Z₀ : Ω → S} {k : ℕ}
    {f : Fin k → S → ℝ} (hf : ∀ i, MemFepClass P Z₀ (f i)) :
    fepCovMatrix P Z₀ f =
      TauCeti.covMatrix (P.map (fun ω ↦ WithLp.toLp 2 (fun i : Fin k ↦ f i (Z₀ ω)))) := by
  ext i j; exact (covMatrix_map_apply (memLp_toLp_of_forall fun i ↦ (hf i).memLp) i j).symm

theorem posSemidef_fepCovMatrix [MeasurableSpace S] {P : Measure Ω} [IsFiniteMeasure P]
    {Z₀ : Ω → S} {k : ℕ} {f : Fin k → S → ℝ} (hf : ∀ i, MemFepClass P Z₀ (f i)) :
    (fepCovMatrix P Z₀ f).PosSemidef := by
  rw [fepCovMatrix_eq_covMatrix_map hf]
  exact posSemidef_covMatrix_map (memLp_toLp_of_forall fun i ↦ (hf i).memLp)

theorem inner_fepVec_eq_sum (P : Measure Ω) (Z : ℕ → Ω → S) (n : ℕ) {k : ℕ}
    (f : Fin k → S → ℝ) (a : EuclideanSpace ℝ (Fin k)) (ω : Ω) :
    ⟪a, fepVec P Z n f ω⟫ = ∑ i : Fin k, a i * fep P Z n (f i) ω := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, fepVec_apply, mul_comm]

theorem inner_fepVec_eq_fep_sum {P : Measure Ω} {Z : ℕ → Ω → S} {n : ℕ} {k : ℕ}
    {f : Fin k → S → ℝ} (hf : ∀ j : Fin k, ∀ i < n, Integrable (fun ω ↦ f j (Z i ω)) P)
    (a : EuclideanSpace ℝ (Fin k)) (ω : Ω) :
    ⟪a, fepVec P Z n f ω⟫ = fep P Z n (fun x ↦ ∑ i : Fin k, a i * f i x) ω := by
  rw [inner_fepVec_eq_sum]; simp_rw [fep_const_mul]
  exact fep_finset_sum Finset.univ (fun j _ i hi ↦ (hf j i hi).const_mul (a j)) ω

theorem variance_sum_eq_quadForm_fepCov [MeasurableSpace S] {P : Measure Ω} [IsFiniteMeasure P]
    {Z₀ : Ω → S} {k : ℕ} {f : Fin k → S → ℝ} (hf : ∀ i, MemFepClass P Z₀ (f i))
    (a : EuclideanSpace ℝ (Fin k)) :
    Var[fun ω ↦ ∑ i : Fin k, a i * f i (Z₀ ω); P] =
      ∑ i : Fin k, ∑ j : Fin k, a i * a j * fepCov P Z₀ (f i) (f j) := by
  rw [← covariance_self (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
    ((hf i).memLp.aestronglyMeasurable.aemeasurable).const_mul (a i))]
  rw [covariance_fun_sum_fun_sum
    (fun i ↦ (hf i).memLp.const_mul (a i)) (fun j ↦ (hf j).memLp.const_mul (a j))]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [covariance_const_mul_left, covariance_const_mul_right, ← fepCov_def]; ring

/-- **Lemma 1 (`\label{lemma.tool.1}`, Section 1.1, lines 159–171)**: for i.i.d. `Z : ℕ → Ω → S`
and `f : Fin k → S → ℝ` in `MemFepClass P (Z 0)`, `fepVec P Z n f` converges in
distribution as `n → ∞` to $\mathcal{N}_k(0, (\Gamma(f_i, f_j))_{1 \le i, j \le k})$. -/
theorem tendstoInDistribution_fepVec [MeasurableSpace S] {P : Measure Ω} [IsProbabilityMeasure P]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : ℕ → Ω → S} {k : ℕ} {f : Fin k → S → ℝ} {T : Ω' → EuclideanSpace ℝ (Fin k)}
    (hindep : iIndepFun Z P) (hident : ∀ m, IdentDistrib (Z m) (Z 0) P P)
    (hf : ∀ i, MemFepClass P (Z 0) (f i))
    (hT : HasLaw T (multivariateGaussian 0 (fepCovMatrix P (Z 0) f)) P') :
    TendstoInDistribution (fun n ω ↦ fepVec P Z n f ω) atTop T (fun _ ↦ P) P' := by
  let Φ : S → EuclideanSpace ℝ (Fin k) := fun x ↦ WithLp.toLp 2 (fun i : Fin k ↦ f i x)
  have hΦ_meas : Measurable Φ :=
    (MeasurableEquiv.toLp 2 (Fin k → ℝ)).measurable.comp
      (Measurable.of_eval fun i ↦ (hf i).measurable)
  let Y : ℕ → Ω → EuclideanSpace ℝ (Fin k) := fun m ω ↦ Φ (Z m ω)
  have hY_indep : iIndepFun Y P := hindep.comp (fun _ ↦ Φ) (fun _ ↦ hΦ_meas)
  have hY_ident (m : ℕ) : IdentDistrib (Y m) (Y 0) P P := (hident m).comp hΦ_meas
  have hY_Lp : MemLp (Y 0) 2 P := memLp_toLp_of_forall fun i ↦ (hf i).memLp
  have hT' : HasLaw T (multivariateGaussian 0 (TauCeti.covMatrix (P.map (Y 0)))) P' := by
    rwa [← fepCovMatrix_eq_covMatrix_map hf]
  have hclt := tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
    hY_indep hY_ident hY_Lp hT'
  have hvec_eq :
      (fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ • (∑ m ∈ Finset.range n, Y m ω - (n : ℝ) • ∫ ω', Y 0 ω' ∂P)) =
        fun n ω ↦ fepVec P Z n f ω := by
    ext n ω i
    have hsum_i : (∑ m ∈ Finset.range n, Y m ω) i = ∑ m ∈ Finset.range n, f i (Z m ω) :=
      map_sum (EuclideanSpace.proj (𝕜 := ℝ) i) (fun m ↦ Y m ω) (Finset.range n)
    have hint_i : (∫ ω', Y 0 ω' ∂P) i = ∫ ω', f i (Z 0 ω') ∂P :=
      integral_toLp_apply (fun j ↦ (hf j).memLp) i
    simp only [PiLp.smul_apply, PiLp.sub_apply, hsum_i, hint_i, smul_eq_mul, fepVec_apply,
      fep_eq_of_identDistrib hident (hf i).measurable]
  rwa [hvec_eq] at hclt

end FunctionalEmpiricalProcess

/-! ### 2. Section 1.2 & Section 4.1: Sample Moments and Asymptotic FEP Expansions -/

section SampleMoments

variable {Ω : Type*}

/-- Plug-in empirical raw moment $\overline{X}_{k, n} = \frac{1}{n} \sum_{j < n} X_j^k$
(Section 1.2, line 208), backed by `ProbabilityTheory.finsetSampleMean`. -/
def sampleRawMoment (X : ℕ → Ω → ℝ) (k n : ℕ) (ω : Ω) : ℝ :=
  finsetSampleMean (Finset.range n) (fun j ↦ (X j ω) ^ k)

theorem sampleRawMoment_eq_finsetSampleMean (X : ℕ → Ω → ℝ) (k n : ℕ) (ω : Ω) :
    sampleRawMoment X k n ω = finsetSampleMean (Finset.range n) (fun j ↦ (X j ω) ^ k) := by rfl

theorem sampleRawMoment_def (X : ℕ → Ω → ℝ) (k n : ℕ) (ω : Ω) :
    sampleRawMoment X k n ω = (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, (X j ω) ^ k := by
  simp [sampleRawMoment_eq_finsetSampleMean, div_eq_inv_mul]

/-- The empirical mean $\overline{X}_n = \frac{1}{n} \sum_{j < n} X_j$ (Section 1.2, line 211),
backed by `ProbabilityTheory.finsetSampleMean`. -/
def sampleMean (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  finsetSampleMean (Finset.range n) (fun j ↦ X j ω)

theorem sampleMean_eq_finsetSampleMean (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    sampleMean X n ω = finsetSampleMean (Finset.range n) (fun j ↦ X j ω) := by rfl

theorem sampleMean_def (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    sampleMean X n ω = (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, X j ω := by
  simp [sampleMean_eq_finsetSampleMean, div_eq_inv_mul]

theorem sampleMean_eq_probabilitySampleMean (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    sampleMean X n ω = ProbabilityTheory.sampleMean (fun j : Fin n ↦ X j ω) := by
  rw [ProbabilityTheory.sampleMean_apply, Fin.sum_univ_eq_sum_range (fun j ↦ X j ω) n,
    Fintype.card_fin, sampleMean_def, div_eq_inv_mul, mul_comm]

@[simp, grind =]
theorem sampleRawMoment_one (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    sampleRawMoment X 1 n ω = sampleMean X n ω := by
  simp [sampleRawMoment_def, sampleMean_def]

/-- The empirical second raw moment $\overline{X_n^2} = \frac{1}{n} \sum_{j < n} X_j^2$
(line 780), backed by `sampleRawMoment X 2`. -/
def sampleSecondMoment (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  sampleRawMoment X 2 n ω

theorem sampleSecondMoment_eq_sampleRawMoment (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    sampleSecondMoment X n ω = sampleRawMoment X 2 n ω := by rfl

theorem sampleSecondMoment_def (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    sampleSecondMoment X n ω = (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, (X j ω) ^ 2 :=
  sampleRawMoment_def X 2 n ω

@[simp, grind =]
theorem sampleRawMoment_two (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    sampleRawMoment X 2 n ω = sampleSecondMoment X n ω := by rfl

/-- Plug-in empirical centered moment
$\overline{\mu}_{k, n} = \frac{1}{n} \sum_{j < n} (X_j - \overline{X}_n)^k$ (line 208),
backed by `ProbabilityTheory.sampleCentralMoment`. -/
def sampleCenteredMoment (X : ℕ → Ω → ℝ) (k n : ℕ) (ω : Ω) : ℝ :=
  ProbabilityTheory.sampleCentralMoment k (fun j : Fin n ↦ X j ω)

theorem sampleCenteredMoment_eq_sampleCentralMoment (X : ℕ → Ω → ℝ) (k n : ℕ) (ω : Ω) :
    sampleCenteredMoment X k n ω =
      ProbabilityTheory.sampleCentralMoment k (fun j : Fin n ↦ X j ω) := by rfl

theorem sampleCenteredMoment_def (X : ℕ → Ω → ℝ) (k n : ℕ) (ω : Ω) :
    sampleCenteredMoment X k n ω =
      (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, (X j ω - sampleMean X n ω) ^ k := by
  have hmean : ProbabilityTheory.sampleMean (fun j : Fin n ↦ X j ω) = sampleMean X n ω :=
    (sampleMean_eq_probabilitySampleMean X n ω).symm
  rw [sampleCenteredMoment_eq_sampleCentralMoment, sampleCentralMoment_def,
    Fintype.card_fin, div_eq_inv_mul, hmean,
    Fin.sum_univ_eq_sum_range (fun j ↦ (X j ω - sampleMean X n ω) ^ k) n, mul_comm]

/-- The unbiased sample variance $S_n^2 = \frac{1}{n - 1} \sum_{j < n} (X_j - \overline{X}_n)^2$
(line 214), backed by `ProbabilityTheory.besselSampleVariance`. -/
def sampleVariance (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  besselSampleVariance (Finset.range n) (fun j ↦ X j ω)

theorem sampleVariance_eq_besselSampleVariance (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    sampleVariance X n ω = besselSampleVariance (Finset.range n) (fun j ↦ X j ω) := by rfl

theorem sampleVariance_def (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    sampleVariance X n ω =
      ((n : ℝ) - 1)⁻¹ * ∑ j ∈ Finset.range n, (X j ω - sampleMean X n ω) ^ 2 := by
  simp [sampleVariance_eq_besselSampleVariance, besselSampleVariance_def,
    sampleMean_eq_finsetSampleMean, div_eq_inv_mul]

/-- First-moment monomial test function $h_1(x) = x$ (Section 4.1, line 762). -/
def h1 (x : ℝ) : ℝ := x

@[simp, grind =] theorem h1_apply (x : ℝ) : h1 x = x := by rfl

/-- Second-moment monomial test function $h_2(x) = x^2$ (Section 4.1, line 780). -/
def h2 (x : ℝ) : ℝ := x ^ 2

@[simp, grind =] theorem h2_apply (x : ℝ) : h2 x = x ^ 2 := by rfl

private lemma sum_sub_sampleMean_sq (X : ℕ → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    ∑ j ∈ Finset.range n, (X j ω - sampleMean X n ω) ^ 2 =
      (n : ℝ) * (sampleSecondMoment X n ω - (sampleMean X n ω) ^ 2) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_X : ∑ j ∈ Finset.range n, X j ω = (n : ℝ) * sampleMean X n ω := by
    simp [sampleMean_def, mul_inv_cancel_left₀ hn_ne]
  have hsum_X2 : ∑ j ∈ Finset.range n, (X j ω) ^ 2 = (n : ℝ) * sampleSecondMoment X n ω := by
    simp [sampleSecondMoment_def, mul_inv_cancel_left₀ hn_ne]
  rw [sampleMean_eq_finsetSampleMean, sum_sq_sub_finsetSampleMean, Finset.card_range,
    ← sampleMean_eq_finsetSampleMean, hsum_X, hsum_X2]
  field_simp [hn_ne]

theorem sampleCenteredMoment_two_eq_sub (X : ℕ → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    sampleCenteredMoment X 2 n ω = sampleSecondMoment X n ω - (sampleMean X n ω) ^ 2 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [sampleCenteredMoment_def, sum_sub_sampleMean_sq X hn ω, inv_mul_cancel_left₀ hn_ne]

/-- Equation (4.2) (`\label{gamma_02}`, lines 768–771): for $n \ge 1$,
$S_n^2 = \frac{n}{n - 1} (\overline{X_n^2} - \overline{X}_n^2)$. -/
theorem sampleVariance_eq_div_sub (X : ℕ → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    sampleVariance X n ω =
      ((n : ℝ) / ((n : ℝ) - 1)) * (sampleSecondMoment X n ω - (sampleMean X n ω) ^ 2) := by
  rw [sampleVariance_def, sum_sub_sampleMean_sq X hn ω]; ring

/-- The 2-vector of first and second empirical raw moments $(\overline{X}_n, \overline{X_n^2})$. -/
def sampleMomentVec (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![sampleMean X n ω, sampleSecondMoment X n ω]

theorem sampleMomentVec_def (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    sampleMomentVec X n ω = WithLp.toLp 2 ![sampleMean X n ω, sampleSecondMoment X n ω] := by rfl

@[simp, grind =]
theorem sampleMomentVec_zero (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    sampleMomentVec X n ω 0 = sampleMean X n ω := by rfl

@[simp, grind =]
theorem sampleMomentVec_one (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    sampleMomentVec X n ω 1 = sampleSecondMoment X n ω := by rfl

/-- The 2-vector of empirical mean and unbiased sample variance $(\overline{X}_n, S_n^2)$. -/
def sampleMeanVarVec (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![sampleMean X n ω, sampleVariance X n ω]

theorem sampleMeanVarVec_def (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    sampleMeanVarVec X n ω = WithLp.toLp 2 ![sampleMean X n ω, sampleVariance X n ω] := by rfl

@[simp, grind =]
theorem sampleMeanVarVec_zero (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    sampleMeanVarVec X n ω 0 = sampleMean X n ω := by rfl

@[simp, grind =]
theorem sampleMeanVarVec_one (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    sampleMeanVarVec X n ω 1 = sampleVariance X n ω := by rfl

variable [MeasurableSpace Ω]

theorem aemeasurable_sampleMean {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : ∀ j, AEMeasurable (X j) P) (n : ℕ) : AEMeasurable (sampleMean X n) P := by
  rw [show sampleMean X n = fun ω ↦ (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, X j ω from
    funext (sampleMean_def X n)]
  exact (Finset.aemeasurable_fun_sum _ fun j _ ↦ hX j).const_mul _

theorem aemeasurable_sampleSecondMoment {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : ∀ j, AEMeasurable (X j) P) (n : ℕ) : AEMeasurable (sampleSecondMoment X n) P := by
  rw [show sampleSecondMoment X n = fun ω ↦ (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, (X j ω) ^ 2 from
    funext (sampleSecondMoment_def X n)]
  exact (Finset.aemeasurable_fun_sum _ fun j _ ↦ (hX j).pow_const 2).const_mul _

theorem aemeasurable_sampleVariance {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : ∀ j, AEMeasurable (X j) P) (n : ℕ) : AEMeasurable (sampleVariance X n) P := by
  rw [show sampleVariance X n =
      fun ω ↦ ((n : ℝ) - 1)⁻¹ * ∑ j ∈ Finset.range n, (X j ω - sampleMean X n ω) ^ 2 from
    funext (sampleVariance_def X n)]
  exact (Finset.aemeasurable_fun_sum _ fun j _ ↦
    ((hX j).sub (aemeasurable_sampleMean hX n)).pow_const 2).const_mul _

lemma tendsto_sqrt_natCast_atTop : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
  Filter.tendsto_atTop.mpr fun b ↦ by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (max b 0 ^ 2))] with n hn
    exact (le_max_left b 0).trans ((Real.le_sqrt (le_max_right b 0) (by positivity)).mpr hn)

lemma tendsto_measureReal_of_eventually_subset_union {P : Measure Ω} [IsFiniteMeasure P]
    {s t₁ t₂ : ℕ → Set Ω} (hsub : ∀ᶠ n in atTop, s n ⊆ t₁ n ∪ t₂ n)
    (ht₁ : Tendsto (fun n ↦ P.real (t₁ n)) atTop (𝓝 0))
    (ht₂ : Tendsto (fun n ↦ P.real (t₂ n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ P.real (s n)) atTop (𝓝 0) := by
  have hsum : Tendsto (fun n ↦ P.real (t₁ n) + P.real (t₂ n)) atTop (𝓝 0) := by
    simpa using ht₁.add ht₂
  rw [Metric.tendsto_nhds]
  intro η hη
  filter_upwards [hsub, (Metric.tendsto_nhds.mp hsum) η hη] with n hsub_n hsum_n
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (add_nonneg measureReal_nonneg measureReal_nonneg)]
    at hsum_n
  exact ((measureReal_mono hsub_n).trans (measureReal_union_le _ _)).trans_lt hsum_n

/-- Equation (4.1) (`\label{gamma_01}`, line 762):
$\overline{X}_n = \mathbb{E}[X_0] + n^{-1/2} \mathbb{G}_n(h_1)$ for $n \ge 1$. -/
theorem sampleMean_eq_add_fep {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    sampleMean X n ω = (∫ ω', X 0 ω' ∂P) + (√(n : ℝ))⁻¹ * fep P X n h1 ω := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrt : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  have hm : Measurable h1 := measurable_id
  rw [fep_eq_of_identDistrib hident hm, sampleMean_def]; simp only [h1_apply]
  rw [← mul_assoc, ← mul_inv, hsqrt]; field_simp [hn_pos.ne']; ring

/-- Equation (4.4) (`\label{gamma_04}`, line 780):
$\overline{X_n^2} = \mathbb{E}[X_0^2] + n^{-1/2} \mathbb{G}_n(h_2)$ for $n \ge 1$. -/
theorem sampleSecondMoment_eq_add_fep {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    sampleSecondMoment X n ω = (∫ ω', (X 0 ω') ^ 2 ∂P) + (√(n : ℝ))⁻¹ * fep P X n h2 ω := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrt : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  have hm : Measurable h2 := measurable_id.pow_const 2
  rw [fep_eq_of_identDistrib hident hm, sampleSecondMoment_def]; simp only [h2_apply]
  rw [← mul_assoc, ← mul_inv, hsqrt]; field_simp [hn_pos.ne']; ring

theorem sqrt_smul_sampleMomentVec_sub_eq_fepVec {P : Measure Ω} {X : ℕ → Ω → ℝ} {ν : Measure ℝ}
    (hX0 : HasLaw (X 0) ν P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    √(n : ℝ) • (sampleMomentVec X n ω - WithLp.toLp 2 ![moment id 1 ν, moment id 2 ν]) =
      fepVec P X n ![h1, h2] ω := by
  have hn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hm1 : ∫ ω', X 0 ω' ∂P = moment id 1 ν := by
    have h := integral_map hX0.aemeasurable (f := fun x : ℝ ↦ x ^ 1) (aestronglyMeasurable_id.pow 1)
    rw [hX0.map_eq] at h; rw [moment_def]; simpa only [pow_one, Pi.pow_apply, id_eq] using h.symm
  have hm2 : ∫ ω', (X 0 ω') ^ 2 ∂P = moment id 2 ν := by
    have h := integral_map hX0.aemeasurable (f := fun x : ℝ ↦ x ^ 2) (aestronglyMeasurable_id.pow 2)
    rw [hX0.map_eq] at h; rw [moment_def]; simpa only [Pi.pow_apply, id_eq] using h.symm
  ext i
  fin_cases i
  · simp [sampleMomentVec_def, sampleMean_eq_add_fep hident hn, hm1, hn_pos.ne']
  · simp [sampleMomentVec_def, sampleSecondMoment_eq_add_fep hident hn, hm2, hn_pos.ne']

theorem smul_proj_zero_add_smul_proj_one_eq_innerSL (c₁ c₂ : ℝ) :
    c₁ • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
      c₂ • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) =
    innerSL ℝ (WithLp.toLp 2 ![c₁, c₂]) := by
  ext v; simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- **Section 4.1 reusable Fréchet FEP linearization for functions of
$(\overline{X}_n, \overline{X_n^2})$**. -/
theorem tendsto_fep_linearization_of_sampleMomentVec {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {ν : Measure ℝ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hX0 : HasLaw (X 0) ν P)
    (hLp1 : MemLp id 2 ν) (hLp2 : MemLp h2 2 ν)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} {c₁ c₂ : ℝ}
    (hg : HasFDerivAt g (innerSL ℝ (WithLp.toLp 2 ![c₁, c₂]))
      (WithLp.toLp 2 ![moment id 1 ν, moment id 2 ν]))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤
      |√(n : ℝ) * (g (sampleMomentVec X n ω) -
        g (WithLp.toLp 2 ![moment id 1 ν, moment id 2 ν])) -
        fep P X n (fun x ↦ c₁ * h1 x + c₂ * h2 x) ω|}) atTop (𝓝 0) := by
  have hf_Lp : ∀ i : Fin 2, MemFepClass P (X 0) (![h1, h2] i) := fun i ↦ by
    fin_cases i
    · exact memFepClass_of_hasLaw hX0 measurable_id hLp1
    · exact memFepClass_of_hasLaw hX0 (measurable_id.pow_const 2) hLp2
  have hclt := tendstoInDistribution_fepVec hindep hident hf_Lp
    (HasLaw.id (μ := multivariateGaussian 0 (fepCovMatrix P (X 0) ![h1, h2])))
  let θ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![moment id 1 ν, moment id 2 ν]
  have hX_meas (n : ℕ) : AEMeasurable (fun ω ↦ √(n : ℝ) • (sampleMomentVec X n ω - θ)) P := by
    have hvec : AEMeasurable (sampleMomentVec X n) P := by
      refine (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable.comp_aemeasurable
        (AEMeasurable.of_eval fun i ↦ ?_)
      fin_cases i
      · exact aemeasurable_sampleMean (fun j ↦ (hident j).aemeasurable_fst) n
      · exact aemeasurable_sampleSecondMoment (fun j ↦ (hident j).aemeasurable_fst) n
    exact (measurable_const_smul _).comp_aemeasurable (hvec.sub_const θ)
  have hclt' : TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) • (sampleMomentVec X n ω - θ)) atTop id (fun _ ↦ P)
      (multivariateGaussian 0 (fepCovMatrix P (X 0) ![h1, h2])) := by
    refine tendstoInDistribution_of_tendsto_measure_dist_ge hclt hX_meas fun δ hδ ↦ ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    rw [Set.eq_empty_of_forall_notMem (s := {ω | δ ≤ dist _ _}) fun ω hω ↦ ?_, measureReal_empty]
    simp only [mem_ofPred_eq, θ] at hω
    rw [sqrt_smul_sampleMomentVec_sub_eq_fepVec hX0 hident hn ω, dist_self] at hω
    exact not_le_of_gt hδ hω
  have hlin := tendsto_measureReal_norm_smul_sub_fderiv_ge tendsto_sqrt_natCast_atTop hclt' hg hε
  refine hlin.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  congr 1; ext ω; simp only [mem_ofPred_eq, Real.norm_eq_abs, smul_eq_mul]
  rw [sqrt_smul_sampleMomentVec_sub_eq_fepVec hX0 hident hn ω]
  have hfep_lin :
      (innerSL ℝ (WithLp.toLp 2 ![c₁, c₂])) (fepVec P X n ![h1, h2] ω) =
        fep P X n (fun x ↦ c₁ * h1 x + c₂ * h2 x) ω := by
    simp only [innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, fepVec_apply, mul_comm]
    exact fep_linearComb
      (fun i _ ↦ ((hident i).symm.comp (hf_Lp 0).measurable).integrable_snd (hf_Lp 0).integrable)
      (fun i _ ↦ ((hident i).symm.comp (hf_Lp 1).measurable).integrable_snd (hf_Lp 1).integrable)
      c₁ c₂ ω
  rw [hfep_lin]

/-- Equation (4.3) (`\label{gamma_03}`, line 776): delta-method FEP linearization of
$\overline{X}_n^2$. -/
theorem tendsto_measureReal_sampleMean_sq_sub_fep {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {ν : Measure ℝ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hX0 : HasLaw (X 0) ν P)
    (hLp1 : MemLp id 2 ν) (hLp2 : MemLp h2 2 ν) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤
      |√(n : ℝ) * ((sampleMean X n ω) ^ 2 - (moment id 1 ν) ^ 2) -
        fep P X n (fun x ↦ 2 * moment id 1 ν * h1 x) ω|}) atTop (𝓝 0) := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let θ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![moment id 1 ν, moment id 2 ν]
  have hg : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v 0) ^ 2)
      (innerSL ℝ (WithLp.toLp 2 ![2 * moment id 1 ν, 0])) θ := by
    refine ((p0.hasFDerivAt (x := θ)).pow 2).congr_fderiv ?_
    rw [← smul_proj_zero_add_smul_proj_one_eq_innerSL]; ext v; simp [p0, θ]
  simpa only [sampleMomentVec_def, Matrix.cons_val_zero, zero_mul, add_zero] using
    tendsto_fep_linearization_of_sampleMomentVec hindep hident hX0 hLp1 hLp2 hg hε

private lemma tendsto_measureReal_sub_sampleCenteredMoment_two {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {ν : Measure ℝ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hX0 : HasLaw (X 0) ν P)
    (hLp1 : MemLp id 2 ν) (hLp2 : MemLp h2 2 ν) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤
      |√(n : ℝ) * (sampleVariance X n ω - sampleCenteredMoment X 2 n ω)|}) atTop (𝓝 0) := by
  let μ : ℝ := moment id 1 ν
  let m₂ : ℝ := moment id 2 ν
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let θ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![μ, m₂]
  have hg : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1 - (v 0) ^ 2)
      (innerSL ℝ (WithLp.toLp 2 ![-2 * μ, 1])) θ := by
    refine (p1.hasFDerivAt.sub ((p0.hasFDerivAt (x := θ)).pow 2)).congr_fderiv ?_
    rw [← smul_proj_zero_add_smul_proj_one_eq_innerSL]; ext v; simp [p0, p1, θ]; ring
  have hlin := tendsto_fep_linearization_of_sampleMomentVec hindep hident hX0 hLp1 hLp2 hg one_pos
  have hf_Lp : ∀ i : Fin 2, MemFepClass P (X 0) (![h1, h2] i) := fun i ↦ by
    fin_cases i
    · exact memFepClass_of_hasLaw hX0 measurable_id hLp1
    · exact memFepClass_of_hasLaw hX0 (measurable_id.pow_const 2) hLp2
  have hclt := tendstoInDistribution_fepVec hindep hident hf_Lp
    (HasLaw.id (μ := multivariateGaussian 0 (fepCovMatrix P (X 0) ![h1, h2])))
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-2 * μ, 1]
  have hr : Tendsto (fun n : ℕ ↦ (n : ℝ) - 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hX_meas (n : ℕ) :
      AEMeasurable
        (fun ω ↦ ((n : ℝ) - 1) • (((n : ℝ) - 1)⁻¹ • fepVec P X n ![h1, h2] ω - 0)) P := by
    have h0 : AEMeasurable (fep P X n h1) P :=
      (Finset.aemeasurable_fun_sum _ fun j _ ↦
        (hident j).aemeasurable_fst.sub_const _).const_mul _
    have h1' : AEMeasurable (fep P X n h2) P :=
      (Finset.aemeasurable_fun_sum _ fun j _ ↦
        ((hident j).aemeasurable_fst.pow_const 2).sub_const _).const_mul _
    have hvec : AEMeasurable (fepVec P X n ![h1, h2]) P := by
      refine (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable.comp_aemeasurable
        (AEMeasurable.of_eval fun i ↦ ?_)
      fin_cases i
      · exact h0
      · exact h1'
    exact (measurable_const_smul _).comp_aemeasurable
      (((measurable_const_smul _).comp_aemeasurable hvec).sub_const _)
  have hclt_scaled : TendstoInDistribution
      (fun (n : ℕ) ω ↦ ((n : ℝ) - 1) • (((n : ℝ) - 1)⁻¹ • fepVec P X n ![h1, h2] ω - 0))
      atTop id (fun _ ↦ P) (multivariateGaussian 0 (fepCovMatrix P (X 0) ![h1, h2])) := by
    refine tendstoInDistribution_of_tendsto_measure_dist_ge hclt hX_meas fun δ hδ ↦ ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hne : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; linarith
    rw [Set.eq_empty_of_forall_notMem (s := {ω | δ ≤ dist _ _}) fun ω hω ↦ ?_, measureReal_empty]
    simp only [mem_ofPred_eq, sub_zero, smul_smul, mul_inv_cancel₀ hne, one_smul, dist_self] at hω
    exact not_le_of_gt hδ hω
  have hsmall := tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul hr hclt_scaled
    (by positivity : 0 < ε / (2 * (‖u‖ + 1)))
  have hN : ∀ᶠ n : ℕ in atTop,
      2 ≤ n ∧ ((n : ℝ) - 1)⁻¹ * (1 + √(n : ℝ) * |m₂ - μ ^ 2|) < ε / 2 := by
    have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) - 1)⁻¹ * (1 + √(n : ℝ) * |m₂ - μ ^ 2|))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) - 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hr
      have h2' : Tendsto (fun n : ℕ ↦ ((n : ℝ) - 1)⁻¹ * √(n : ℝ)) atTop (𝓝 0) := by
        have hsq : Tendsto (fun n : ℕ ↦ (√(n : ℝ) - (√(n : ℝ))⁻¹)⁻¹) atTop (𝓝 0) := by
          refine tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop.mpr fun b ↦ ?_)
          filter_upwards [tendsto_sqrt_natCast_atTop.eventually
            (eventually_ge_atTop (max b 0 + 1))] with n hn
          have hinv : (√(n : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [le_max_right b 0])
          linarith [le_max_left b 0]
        refine hsq.congr' ?_
        filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hsqrt_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
        have hmul : (√(n : ℝ) - (√(n : ℝ))⁻¹) * √(n : ℝ) = (n : ℝ) - 1 := by
          rw [sub_mul, Real.mul_self_sqrt hn_pos.le, inv_mul_cancel₀ hsqrt_ne]
        rw [← hmul, mul_inv, mul_assoc, inv_mul_cancel₀ hsqrt_ne, mul_one]
      simpa [mul_add, mul_assoc] using h1.add (h2'.mul_const |m₂ - μ ^ 2|)
    exact (eventually_ge_atTop (2 : ℕ)).and (hlim.eventually (gt_mem_nhds (half_pos hε)))
  refine tendsto_measureReal_of_eventually_subset_union (hN.mono fun n ⟨hn2, hnb⟩ ω hω ↦ ?_)
    hlin hsmall
  simp only [mem_ofPred_eq, Set.mem_union] at hω ⊢
  by_contra! hnot
  obtain ⟨hnot1, hnot2⟩ := hnot
  have hn1 : 1 ≤ n := by omega
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hn2)
  have hdiff :
      √(n : ℝ) * (sampleVariance X n ω - sampleCenteredMoment X 2 n ω) =
        ((n : ℝ) - 1)⁻¹ *
          ((√(n : ℝ) * (sampleMomentVec X n ω 1 - (sampleMomentVec X n ω 0) ^ 2 - (m₂ - μ ^ 2)) -
            fep P X n (fun x ↦ -2 * μ * h1 x + 1 * h2 x) ω) +
            √(n : ℝ) * (m₂ - μ ^ 2)) +
          ((n : ℝ) - 1)⁻¹ * fep P X n (fun x ↦ -2 * μ * h1 x + 1 * h2 x) ω := by
    rw [sampleVariance_eq_div_sub X hn1 ω, sampleCenteredMoment_two_eq_sub X hn1 ω]
    simp only [sampleMomentVec_def, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hn1_pos.ne']; ring
  have hfep_u :
      fep P X n (fun x ↦ -2 * μ * h1 x + 1 * h2 x) ω = ⟪u, fepVec P X n ![h1, h2] ω⟫ := by
    rw [inner_fepVec_eq_fep_sum]
    · congr 1; ext x; simp [u, Fin.sum_univ_two]
    · intro j i _; fin_cases j
      · exact ((hident i).symm.comp (hf_Lp 0).measurable).integrable_snd (hf_Lp 0).integrable
      · exact ((hident i).symm.comp (hf_Lp 1).measurable).integrable_snd (hf_Lp 1).integrable
  have hfep_bound :
      |((n : ℝ) - 1)⁻¹ * fep P X n (fun x ↦ -2 * μ * h1 x + 1 * h2 x) ω| < ε / 2 := by
    rw [hfep_u, ← real_inner_smul_right]
    have hcs := abs_real_inner_le_norm u (((n : ℝ) - 1)⁻¹ • fepVec P X n ![h1, h2] ω)
    rw [sub_zero] at hnot2
    have hpos : 0 < ‖u‖ + 1 := by positivity
    have hlt := mul_lt_mul_of_pos_left hnot2 hpos
    have hdiv : (‖u‖ + 1) * (ε / (2 * (‖u‖ + 1))) = ε / 2 := by field_simp [hpos.ne']
    nlinarith [norm_nonneg (((n : ℝ) - 1)⁻¹ • fepVec P X n ![h1, h2] ω)]
  have hfirst_bound :
      |((n : ℝ) - 1)⁻¹ *
        ((√(n : ℝ) * (sampleMomentVec X n ω 1 - (sampleMomentVec X n ω 0) ^ 2 - (m₂ - μ ^ 2)) -
          fep P X n (fun x ↦ -2 * μ * h1 x + 1 * h2 x) ω) +
          √(n : ℝ) * (m₂ - μ ^ 2))| < ε / 2 := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hn1_pos)]
    have htri := (abs_add_le
      (√(n : ℝ) * (sampleMomentVec X n ω 1 - (sampleMomentVec X n ω 0) ^ 2 - (m₂ - μ ^ 2)) -
        fep P X n (fun x ↦ -2 * μ * h1 x + 1 * h2 x) ω)
      (√(n : ℝ) * (m₂ - μ ^ 2))).trans (add_le_add hnot1.le le_rfl)
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at htri
    exact (mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hn1_pos.le)).trans_lt hnb
  have htot : |√(n : ℝ) * (sampleVariance X n ω - sampleCenteredMoment X 2 n ω)| < ε := by
    rw [hdiff]; exact (abs_add_le _ _).trans_lt (by linarith)
  exact not_le_of_gt htot hω

/-- Equation (4.5) (`\label{gamma_05}`, line 792): asymptotic FEP linearization of the unbiased
sample variance $S_n^2$:
$\sqrt{n}(S_n^2 - \sigma^2) - \mathbb{G}_n(h_2 - 2 \mu h_1) \to 0$ in `P.real`-probability. -/
theorem tendsto_measureReal_sampleVariance_sub_fep {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {ν : Measure ℝ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hX0 : HasLaw (X 0) ν P)
    (hLp1 : MemLp id 2 ν) (hLp2 : MemLp h2 2 ν) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤
      |√(n : ℝ) * (sampleVariance X n ω - Var[id; ν]) -
        fep P X n (fun x ↦ h2 x - 2 * moment id 1 ν * h1 x) ω|}) atTop (𝓝 0) := by
  have : IsProbabilityMeasure ν :=
    hX0.map_eq ▸ (Measure.isProbabilityMeasure_map_iff hX0.aemeasurable).mpr inferInstance
  let μ : ℝ := moment id 1 ν
  let m₂ : ℝ := moment id 2 ν
  have hσ_eq : Var[id; ν] = m₂ - μ ^ 2 := by
    rw [variance_eq_sub hLp1]
    simp [m₂, μ, moment_def]
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let θ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![μ, m₂]
  have hg : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1 - (v 0) ^ 2)
      (innerSL ℝ (WithLp.toLp 2 ![-2 * μ, 1])) θ := by
    refine (p1.hasFDerivAt.sub ((p0.hasFDerivAt (x := θ)).pow 2)).congr_fderiv ?_
    rw [← smul_proj_zero_add_smul_proj_one_eq_innerSL]; ext v; simp [p0, p1, θ]; ring
  refine tendsto_measureReal_of_eventually_subset_union
    ((eventually_ge_atTop (1 : ℕ)).mono fun n hn1 ω hω ↦ ?_)
    (tendsto_measureReal_sub_sampleCenteredMoment_two hindep hident hX0 hLp1 hLp2 (half_pos hε))
    (tendsto_fep_linearization_of_sampleMomentVec hindep hident hX0 hLp1 hLp2 hg (half_pos hε))
  simp only [mem_ofPred_eq, Set.mem_union] at hω ⊢
  by_contra! hnot
  obtain ⟨hnot1, hnot2⟩ := hnot
  have hfun : (fun x ↦ -2 * μ * h1 x + 1 * h2 x) = fun x ↦ h2 x - 2 * μ * h1 x := by
    ext x; ring
  rw [hfun] at hnot2
  have hnot2' :
      |√(n : ℝ) * (sampleCenteredMoment X 2 n ω - Var[id; ν]) -
        fep P X n (fun x ↦ h2 x - 2 * μ * h1 x) ω| < ε / 2 := by
    rw [sampleCenteredMoment_two_eq_sub X hn1 ω, hσ_eq]
    simpa [sampleMomentVec_def, μ, m₂] using hnot2
  have heq :
      √(n : ℝ) * (sampleVariance X n ω - Var[id; ν]) -
        fep P X n (fun x ↦ h2 x - 2 * μ * h1 x) ω =
      √(n : ℝ) * (sampleVariance X n ω - sampleCenteredMoment X 2 n ω) +
        (√(n : ℝ) * (sampleCenteredMoment X 2 n ω - Var[id; ν]) -
          fep P X n (fun x ↦ h2 x - 2 * μ * h1 x) ω) := by ring
  exact not_le_of_gt (heq ▸ (abs_add_le _ _).trans_lt (by linarith)) hω

/-- Joint FEP linearization in probability for the empirical mean and unbiased sample variance
vector `sampleMeanVarVec`. -/
theorem tendsto_measureReal_sampleMeanVarVec_sub_fepVec {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {ν : Measure ℝ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hX0 : HasLaw (X 0) ν P)
    (hLp1 : MemLp id 2 ν) (hLp2 : MemLp h2 2 ν) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤
      ‖√(n : ℝ) • (sampleMeanVarVec X n ω - WithLp.toLp 2 ![moment id 1 ν, Var[id; ν]]) -
        fepVec P X n ![h1, fun x ↦ h2 x - 2 * moment id 1 ν * h1 x] ω‖}) atTop (𝓝 0) := by
  have hvar := tendsto_measureReal_sampleVariance_sub_fep hindep hident hX0 hLp1 hLp2 hε
  refine hvar.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
  congr 1; ext ω; simp only [mem_ofPred_eq]
  have hn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1)
  have hm1 : ∫ ω', X 0 ω' ∂P = moment id 1 ν := by
    have h := integral_map hX0.aemeasurable (f := fun x : ℝ ↦ x ^ 1) (aestronglyMeasurable_id.pow 1)
    rw [hX0.map_eq] at h; rw [moment_def]; simpa only [pow_one, Pi.pow_apply, id_eq] using h.symm
  have h0 :
      (√(n : ℝ) • (sampleMeanVarVec X n ω - WithLp.toLp 2 ![moment id 1 ν, Var[id; ν]]) -
        fepVec P X n ![h1, fun x ↦ h2 x - 2 * moment id 1 ν * h1 x] ω) 0 = 0 := by
    simp [sampleMeanVarVec_def, sampleMean_eq_add_fep hident hn1, hm1, hn_pos.ne']
  have hnorm :
      ‖√(n : ℝ) • (sampleMeanVarVec X n ω - WithLp.toLp 2 ![moment id 1 ν, Var[id; ν]]) -
        fepVec P X n ![h1, fun x ↦ h2 x - 2 * moment id 1 ν * h1 x] ω‖ =
      |√(n : ℝ) * (sampleVariance X n ω - Var[id; ν]) -
        fep P X n (fun x ↦ h2 x - 2 * moment id 1 ν * h1 x) ω| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, h0]
    simp [sampleMeanVarVec_def, Real.sqrt_sq_eq_abs]
  rw [hnorm]

/-- **Section 4.1 reusable Fréchet FEP linearization for functions of
$(\overline{X}_n, S_n^2)$**. -/
theorem tendsto_fep_linearization_of_sampleMeanVarVec {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {ν : Measure ℝ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hX0 : HasLaw (X 0) ν P)
    (hLp1 : MemLp id 2 ν) (hLp2 : MemLp h2 2 ν)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} {α₁ α₂ : ℝ}
    (hg : HasFDerivAt g (innerSL ℝ (WithLp.toLp 2 ![α₁, α₂]))
      (WithLp.toLp 2 ![moment id 1 ν, Var[id; ν]]))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤
      |√(n : ℝ) * (g (sampleMeanVarVec X n ω) -
        g (WithLp.toLp 2 ![moment id 1 ν, Var[id; ν]])) -
        fep P X n (fun x ↦ α₁ * h1 x + α₂ * (h2 x - 2 * moment id 1 ν * h1 x)) ω|})
      atTop (𝓝 0) := by
  let μ : ℝ := moment id 1 ν
  let f : Fin 2 → ℝ → ℝ := ![h1, fun x ↦ h2 x - 2 * μ * h1 x]
  have hf_Lp : ∀ i : Fin 2, MemFepClass P (X 0) (f i) := fun i ↦ by
    fin_cases i
    · exact memFepClass_of_hasLaw hX0 measurable_id hLp1
    · exact (memFepClass_of_hasLaw hX0 (measurable_id.pow_const 2) hLp2).sub
        ((memFepClass_of_hasLaw hX0 measurable_id hLp1).const_mul (2 * μ))
  have hclt := tendstoInDistribution_fepVec hindep hident hf_Lp
    (HasLaw.id (μ := multivariateGaussian 0 (fepCovMatrix P (X 0) f)))
  let θ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![μ, Var[id; ν]]
  have hY_meas (n : ℕ) : AEMeasurable (fun ω ↦ √(n : ℝ) • (sampleMeanVarVec X n ω - θ)) P := by
    have hvec : AEMeasurable (sampleMeanVarVec X n) P := by
      refine (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable.comp_aemeasurable
        (AEMeasurable.of_eval fun i ↦ ?_)
      fin_cases i
      · exact aemeasurable_sampleMean (fun j ↦ (hident j).aemeasurable_fst) n
      · exact aemeasurable_sampleVariance (fun j ↦ (hident j).aemeasurable_fst) n
    exact (measurable_const_smul _).comp_aemeasurable (hvec.sub_const θ)
  have hclt' : TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) • (sampleMeanVarVec X n ω - θ)) atTop id (fun _ ↦ P)
      (multivariateGaussian 0 (fepCovMatrix P (X 0) f)) :=
    tendstoInDistribution_of_tendsto_measure_dist_ge hclt hY_meas fun δ hδ ↦ by
      simpa only [dist_eq_norm] using
        tendsto_measureReal_sampleMeanVarVec_sub_fepVec hindep hident hX0 hLp1 hLp2 hδ
  let grad : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![α₁, α₂]
  refine tendsto_measureReal_of_eventually_subset_union (.of_forall fun n ω hω ↦ ?_)
    (tendsto_measureReal_norm_smul_sub_fderiv_ge tendsto_sqrt_natCast_atTop hclt' hg (half_pos hε))
    (tendsto_measureReal_sampleMeanVarVec_sub_fepVec hindep hident hX0 hLp1 hLp2
      (by positivity : 0 < ε / (2 * (‖grad‖ + 1))))
  simp only [mem_ofPred_eq, Set.mem_union, Real.norm_eq_abs, smul_eq_mul] at hω ⊢
  by_contra! hnot
  obtain ⟨hnot1, hnot2⟩ := hnot
  have hfep_lin :
      (innerSL ℝ grad) (fepVec P X n f ω) =
        fep P X n (fun x ↦ α₁ * h1 x + α₂ * (h2 x - 2 * μ * h1 x)) ω := by
    simp only [innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, fepVec_apply, grad]
    rw [mul_comm (fep P X n (f 0) ω) α₁, mul_comm (fep P X n (f 1) ω) α₂]
    exact fep_linearComb
      (fun i _ ↦ ((hident i).symm.comp (hf_Lp 0).measurable).integrable_snd (hf_Lp 0).integrable)
      (fun i _ ↦ ((hident i).symm.comp (hf_Lp 1).measurable).integrable_snd (hf_Lp 1).integrable)
      α₁ α₂ ω
  have hgrad_diff :
      |(innerSL ℝ grad) (√(n : ℝ) • (sampleMeanVarVec X n ω - θ)) -
        (innerSL ℝ grad) (fepVec P X n f ω)| < ε / 2 := by
    rw [← map_sub, innerSL_apply_apply]
    have hcs := abs_real_inner_le_norm grad
      (√(n : ℝ) • (sampleMeanVarVec X n ω - θ) - fepVec P X n f ω)
    have hpos : 0 < ‖grad‖ + 1 := by positivity
    have hlt := mul_lt_mul_of_pos_left hnot2 hpos
    have hdiv : (‖grad‖ + 1) * (ε / (2 * (‖grad‖ + 1))) = ε / 2 := by field_simp [hpos.ne']
    nlinarith [norm_nonneg (√(n : ℝ) • (sampleMeanVarVec X n ω - θ) - fepVec P X n f ω)]
  rw [← hfep_lin] at hω
  have heq :
      √(n : ℝ) * (g (sampleMeanVarVec X n ω) - g θ) - (innerSL ℝ grad) (fepVec P X n f ω) =
      (√(n : ℝ) * (g (sampleMeanVarVec X n ω) - g θ) -
        (innerSL ℝ grad) (√(n : ℝ) • (sampleMeanVarVec X n ω - θ))) +
      ((innerSL ℝ grad) (√(n : ℝ) • (sampleMeanVarVec X n ω - θ)) -
        (innerSL ℝ grad) (fepVec P X n f ω)) := by ring
  exact not_le_of_gt (heq ▸ (abs_add_le _ _).trans_lt (by linarith)) hω

end SampleMoments

end Papers.arxiv_2112_04589

end
