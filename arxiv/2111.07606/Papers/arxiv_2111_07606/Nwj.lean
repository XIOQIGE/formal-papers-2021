module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nunzio A. Letizia, Andrea M. Tonello,
   "Discriminative Mutual Information Estimation for the Design of Channel Capacity Driven
   Autoencoders", arXiv:2111.07606 (v1), https://arxiv.org/abs/2111.07606. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_07606.MineAndSmile

/-!
# NWJ Variational Bound and Comparison with MINE

This module formalizes the Nguyen–Wainwright–Jordan (NWJ) variational lower bound and its
comparison with MINE from Section III (``, ``) of
`arXiv:2111.07606v1` under standard Lean axioms:

1. **NWJ variational lower bound**: `nwjObj`, `nwjJointObj`, `nwjEstimator`, KL and mutual
   information lower bounds `ofReal_nwjObj_le_klDiv`, `nwjEstimator_le_toReal_mutualInfo`,
   attainment at the shifted log-likelihood ratio `nwjObj_llr_add_one_eq_toReal_klDiv`, and
   supremum characterizations `klDiv_eq_iSup_ofReal_nwjObj` and
   `mutualInfo_eq_iSup_ofReal_nwjJointObj`.
2. **Comparison $I_{\mathrm{NWJ}} \le I_{\mathrm{MINE}}$**: pointwise dominance `nwjObj_le_mineObj`,
   equality characterization `nwjObj_eq_mineObj_iff`, estimator inequality
   `nwjEstimator_le_mineEstimator`, and strict separation `nwjObj_lt_mineObj_uniformBool` at
   $T = 0$ on `uniformBoolMeasure`.

## Main declarations

* `Papers.arxiv_2111_07606.nwjObj`, `Papers.arxiv_2111_07606.nwjJointObj`,
  `Papers.arxiv_2111_07606.nwjEstimator`
* `Papers.arxiv_2111_07606.ofReal_nwjObj_le_klDiv`,
  `Papers.arxiv_2111_07606.nwjEstimator_le_toReal_mutualInfo`,
  `Papers.arxiv_2111_07606.nwjObj_le_mineObj`, `Papers.arxiv_2111_07606.nwjObj_eq_mineObj_iff`,
  `Papers.arxiv_2111_07606.nwjEstimator_le_mineEstimator`
* `Papers.arxiv_2111_07606.nwjObj_llr_add_one_eq_toReal_klDiv`,
  `Papers.arxiv_2111_07606.klDiv_eq_iSup_ofReal_nwjObj`,
  `Papers.arxiv_2111_07606.nwjObj_lt_mineObj_uniformBool`

## Source correspondence

* `Theory.tex`: Section III (``, Eq. (7)
  ``, and discussion of $I_{\mathrm{NWJ}} \le I_{\mathrm{MINE}}$).

## Formalization Notes

None in this module (see `Papers/arxiv_2111_07606/Errata.lean` and `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2111_07606

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

section NWJ

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The **NWJ (Nguyen–Wainwright–Jordan) variational objective** for relative entropy between
measures $\mu$ and $\nu$ evaluated at a test function $T : \alpha \to \mathbb{R}$:
$\int T(x)\,\mathrm{d}\mu(x) - \int e^{T(x) - 1}\,\mathrm{d}\nu(x)$. -/
noncomputable def nwjObj (μ ν : Measure α) (T : α → ℝ) : ℝ :=
  ∫ x, T x ∂μ - ∫ x, Real.exp (T x - 1) ∂ν

/-- Definitional unfolding of `nwjObj`. -/
theorem nwjObj_def (μ ν : Measure α) (T : α → ℝ) :
    nwjObj μ ν T = ∫ x, T x ∂μ - ∫ x, Real.exp (T x - 1) ∂ν := by rfl

/-- At the constant test function $T = 1$, the NWJ objective vanishes for probability measures
$\mu$ and $\nu$. -/
@[simp, grind =]
theorem nwjObj_one (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    nwjObj μ ν (fun _ ↦ 1) = 0 := by simp [nwjObj_def]

/-- The **NWJ joint variational objective** for a joint measure $\rho$ on $\alpha \times \beta$,
defined as `nwjObj` between $\rho$ and the product of its marginals $\rho_1 \otimes \rho_2$. -/
noncomputable def nwjJointObj (ρ : Measure (α × β)) (T : α × β → ℝ) : ℝ :=
  nwjObj ρ (ρ.fst.prod ρ.snd) T

/-- Definitional unfolding of `nwjJointObj`. -/
theorem nwjJointObj_def (ρ : Measure (α × β)) (T : α × β → ℝ) :
    nwjJointObj ρ T = nwjObj ρ (ρ.fst.prod ρ.snd) T := by rfl

/-- At the constant test function $T = 1$, the joint NWJ objective vanishes for any probability
measure $\rho$. -/
@[simp, grind =]
theorem nwjJointObj_one (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] :
    nwjJointObj ρ (fun _ ↦ 1) = 0 := by rw [nwjJointObj_def, nwjObj_one]

/-- The **NWJ mutual information estimator** $I_{\mathrm{NWJ}}(X; Y)$ over a family
$\Theta \subseteq (\alpha \times \beta \to \mathbb{R})$ of test functions:
$\sup_{T \in \Theta} \bigl(\mathbb{E}_\rho[T] -
\mathbb{E}_{\rho_1 \otimes \rho_2}[e^{T - 1}]\bigr)$. -/
noncomputable def nwjEstimator (ρ : Measure (α × β)) (Θ : Set (α × β → ℝ)) : ℝ :=
  sSup (nwjJointObj ρ '' Θ)

/-- Definitional unfolding of `nwjEstimator`. -/
theorem nwjEstimator_def (ρ : Measure (α × β)) (Θ : Set (α × β → ℝ)) :
    nwjEstimator ρ Θ = sSup (nwjJointObj ρ '' Θ) := by rfl

/-- For probability measures $\mu$ and $\nu$, the NWJ objective at $T$ coincides with the
mass-corrected Fenchel–Young variational objective at $f(x) = T(x) - 1$:
$\int T\,\mathrm{d}\mu - \int e^{T - 1}\,\mathrm{d}\nu =
\int (T - 1)\,\mathrm{d}\mu - \int (e^{T - 1} - 1)\,\mathrm{d}\nu$. -/
theorem nwjObj_eq_tauCeti_variational {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {T : α → ℝ}
    (hT : Integrable T μ) (heT : Integrable (fun x ↦ Real.exp (T x - 1)) ν) :
    nwjObj μ ν T = ∫ x, (T x - 1) ∂μ - ∫ x, (Real.exp (T x - 1) - 1) ∂ν := by
  rw [nwjObj_def, integral_sub hT (integrable_const 1), integral_sub heT (integrable_const 1),
    integral_const, integral_const, probReal_univ, probReal_univ, smul_eq_mul, one_mul]
  ring

/-- **NWJ variational lower bound** in `ℝ≥0∞`: for probability measures $\mu$ and $\nu$,
$\mathrm{ofReal}(\mathrm{nwjObj}(\mu, \nu, T)) \le D_{\mathrm{KL}}(\mu \Vert \nu)$. -/
theorem ofReal_nwjObj_le_klDiv {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {T : α → ℝ}
    (hT : Integrable T μ) (heT : Integrable (fun x ↦ Real.exp (T x - 1)) ν) :
    ENNReal.ofReal (nwjObj μ ν T) ≤ klDiv μ ν := by
  rw [nwjObj_eq_tauCeti_variational hT heT]
  exact TauCeti.ofReal_integral_sub_integral_exp_sub_one_le_klDiv
    (hT.sub (integrable_const 1)) heT

/-- **NWJ variational lower bound** in `ℝ`: when $D_{\mathrm{KL}}(\mu \Vert \nu) < \infty$,
$\mathrm{nwjObj}(\mu, \nu, T) \le D_{\mathrm{KL}}(\mu \Vert \nu)$. -/
theorem nwjObj_le_toReal_klDiv {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {T : α → ℝ}
    (hT : Integrable T μ) (heT : Integrable (fun x ↦ Real.exp (T x - 1)) ν) (hkl : klDiv μ ν ≠ ∞) :
    nwjObj μ ν T ≤ (klDiv μ ν).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hkl).1 (ofReal_nwjObj_le_klDiv hT heT)

/-- **NWJ mutual information lower bound** in `ℝ≥0∞`: for a joint probability measure $\rho$ on
$\alpha \times \beta$, $\mathrm{ofReal}(\mathrm{nwjJointObj}(\rho, T)) \le I(\rho)$. -/
theorem ofReal_nwjJointObj_le_mutualInfo {ρ : Measure (α × β)} [IsProbabilityMeasure ρ]
    {T : α × β → ℝ} (hT : Integrable T ρ)
    (heT : Integrable (fun z ↦ Real.exp (T z - 1)) (ρ.fst.prod ρ.snd)) :
    ENNReal.ofReal (nwjJointObj ρ T) ≤ mutualInfo ρ := by
  rw [nwjJointObj_def, mutualInfo_def]
  exact ofReal_nwjObj_le_klDiv hT heT

/-- **NWJ mutual information lower bound** in `ℝ`: when $I(\rho) < \infty$,
$\mathrm{nwjJointObj}(\rho, T) \le I(\rho)$. -/
theorem nwjJointObj_le_toReal_mutualInfo {ρ : Measure (α × β)} [IsProbabilityMeasure ρ]
    {T : α × β → ℝ} (hT : Integrable T ρ)
    (heT : Integrable (fun z ↦ Real.exp (T z - 1)) (ρ.fst.prod ρ.snd)) (hmi : mutualInfo ρ ≠ ∞) :
    nwjJointObj ρ T ≤ (mutualInfo ρ).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hmi).1 (ofReal_nwjJointObj_le_mutualInfo hT heT)

/-- **NWJ estimator lower bound** ($I(X; Y) \ge I_{\mathrm{NWJ}}(X; Y)$): for any joint probability
measure $\rho$ with finite mutual information and any nonempty family $\Theta$ of admissible test
functions, `nwjEstimator ρ Θ ≤ (mutualInfo ρ).toReal`. -/
theorem nwjEstimator_le_toReal_mutualInfo {ρ : Measure (α × β)} [IsProbabilityMeasure ρ]
    {Θ : Set (α × β → ℝ)} (hΘ_ne : Θ.Nonempty)
    (hΘ : ∀ T ∈ Θ, Integrable T ρ ∧ Integrable (fun z ↦ Real.exp (T z - 1)) (ρ.fst.prod ρ.snd))
    (hmi : mutualInfo ρ ≠ ∞) :
    nwjEstimator ρ Θ ≤ (mutualInfo ρ).toReal := by
  rw [nwjEstimator_def]
  refine csSup_le (hΘ_ne.image _) ?_
  rintro _ ⟨T, hTΘ, rfl⟩
  exact nwjJointObj_le_toReal_mutualInfo (hΘ T hTΘ).1 (hΘ T hTΘ).2 hmi

private lemma integral_exp_sub_one_eq_exp_neg_one_mul {ν : Measure α} (T : α → ℝ) :
    ∫ x, Real.exp (T x - 1) ∂ν = Real.exp (-1) * ∫ x, Real.exp (T x) ∂ν := by
  have hfun : (fun x ↦ Real.exp (T x - 1)) = fun x ↦ Real.exp (-1) * Real.exp (T x) := by
    ext x; rw [sub_eq_add_neg, Real.exp_add, mul_comm]
  rw [hfun, integral_const_mul]

private lemma integrable_exp_sub_one_of_integrable_exp {ν : Measure α} {T : α → ℝ}
    (heT : Integrable (fun x ↦ Real.exp (T x)) ν) :
    Integrable (fun x ↦ Real.exp (T x - 1)) ν := by
  have hfun : (fun x ↦ Real.exp (T x - 1)) = fun x ↦ Real.exp (-1) * Real.exp (T x) := by
    ext x; rw [sub_eq_add_neg, Real.exp_add, mul_comm]
  rw [hfun]
  exact heT.const_mul (Real.exp (-1))

/-- **Pointwise dominance of MINE over NWJ**: for any measure $\mu$, any probability measure $\nu$,
and any test function $T$ with $e^T \in L^1(\nu)$,
$\mathrm{nwjObj}(\mu, \nu, T) \le \mathrm{mineObj}(\mu, \nu, T)$. -/
theorem nwjObj_le_mineObj (μ ν : Measure α) [IsProbabilityMeasure ν] {T : α → ℝ}
    (heT : Integrable (fun x ↦ Real.exp (T x)) ν) :
    nwjObj μ ν T ≤ mineObj μ ν T := by
  rw [nwjObj_def, mineObj_def, integral_exp_sub_one_eq_exp_neg_one_mul]
  have hZ : 0 < ∫ x, Real.exp (T x) ∂ν := integral_exp_pos heT
  have hprod_pos : 0 < Real.exp (-1) * ∫ x, Real.exp (T x) ∂ν := mul_pos (Real.exp_pos (-1)) hZ
  have hlog := Real.log_le_sub_one_of_pos hprod_pos
  rw [Real.log_mul (Real.exp_pos (-1)).ne' hZ.ne', Real.log_exp] at hlog
  linarith

/-- **Equality characterization between NWJ and MINE**: for any measure $\mu$, any probability
measure $\nu$, and any test function $T$ with $e^T \in L^1(\nu)$,
$\mathrm{nwjObj}(\mu, \nu, T) = \mathrm{mineObj}(\mu, \nu, T)$ if and only if the partition
integral satisfies $\int e^{T(x) - 1}\,\mathrm{d}\nu(x) = 1$. -/
theorem nwjObj_eq_mineObj_iff (μ ν : Measure α) [IsProbabilityMeasure ν] {T : α → ℝ}
    (heT : Integrable (fun x ↦ Real.exp (T x)) ν) :
    nwjObj μ ν T = mineObj μ ν T ↔ ∫ x, Real.exp (T x - 1) ∂ν = 1 := by
  rw [nwjObj_def, mineObj_def, integral_exp_sub_one_eq_exp_neg_one_mul]
  have hZ : 0 < ∫ x, Real.exp (T x) ∂ν := integral_exp_pos heT
  let u : ℝ := Real.exp (-1) * ∫ x, Real.exp (T x) ∂ν
  have hu_pos : 0 < u := mul_pos (Real.exp_pos (-1)) hZ
  have hlog_u : Real.log (∫ x, Real.exp (T x) ∂ν) = Real.log u + 1 := by
    dsimp [u]; rw [Real.log_mul (Real.exp_pos (-1)).ne' hZ.ne', Real.log_exp]; ring
  rw [hlog_u]
  change (∫ x, T x ∂μ) - u = (∫ x, T x ∂μ) - (Real.log u + 1) ↔ u = 1
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hlog_eq : Real.log u = u - 1 := by linarith
    by_contra hu_ne
    have hlog_ne : Real.log u ≠ 0 := by
      intro h0; apply hu_ne; rw [← Real.exp_log hu_pos, h0, Real.exp_zero]
    have hlt := Real.add_one_lt_exp hlog_ne
    rw [Real.exp_log hu_pos] at hlt
    linarith
  · rw [h, Real.log_one, zero_add]

/-- **Joint objective dominance of MINE over NWJ**: for any joint probability measure $\rho$ on
$\alpha \times \beta$ and any test function $T$ with $e^T \in L^1(\rho_1 \otimes \rho_2)$,
$\mathrm{nwjJointObj}(\rho, T) \le \mathrm{mineJointObj}(\rho, T)$. -/
theorem nwjJointObj_le_mineJointObj (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    {T : α × β → ℝ} (heT : Integrable (fun z ↦ Real.exp (T z)) (ρ.fst.prod ρ.snd)) :
    nwjJointObj ρ T ≤ mineJointObj ρ T := by
  rw [nwjJointObj_def, mineJointObj_def]
  exact nwjObj_le_mineObj ρ (ρ.fst.prod ρ.snd) heT

/-- **Estimator dominance $I_{\mathrm{NWJ}}(X; Y) \le I_{\mathrm{MINE}}(X; Y)$**: for any joint
probability measure $\rho$ with finite mutual information and any nonempty family $\Theta$ of
admissible test functions, `nwjEstimator ρ Θ ≤ mineEstimator ρ Θ`. -/
theorem nwjEstimator_le_mineEstimator {ρ : Measure (α × β)} [IsProbabilityMeasure ρ]
    {Θ : Set (α × β → ℝ)} (hΘ_ne : Θ.Nonempty)
    (hΘ : ∀ T ∈ Θ, Integrable T ρ ∧ Integrable (fun z ↦ Real.exp (T z)) (ρ.fst.prod ρ.snd))
    (hmi : mutualInfo ρ ≠ ∞) :
    nwjEstimator ρ Θ ≤ mineEstimator ρ Θ := by
  rw [nwjEstimator_def, mineEstimator_def]
  have hbdd : BddAbove (mineJointObj ρ '' Θ) := by
    refine ⟨(mutualInfo ρ).toReal, ?_⟩
    rintro _ ⟨T, hTΘ, rfl⟩
    exact mineJointObj_le_toReal_mutualInfo (hΘ T hTΘ).1 (hΘ T hTΘ).2 hmi
  refine csSup_le (hΘ_ne.image _) ?_
  rintro _ ⟨T, hTΘ, rfl⟩
  exact (nwjJointObj_le_mineJointObj ρ (hΘ T hTΘ).2).trans
    (le_csSup hbdd (Set.mem_image_of_mem (mineJointObj ρ) hTΘ))

/-- **Attainment of the NWJ bound at the shifted log-likelihood ratio**: when $\mu \ll \nu$,
$D_{\mathrm{KL}}(\mu \Vert \nu) < \infty$, and $\frac{\mathrm{d}\mu}{\mathrm{d}\nu} > 0$
$\nu$-almost everywhere, evaluating `nwjObj μ ν` at $T^*(x) = \mathrm{llr}(\mu, \nu)(x) + 1$
recovers $(D_{\mathrm{KL}}(\mu \Vert \nu)).\mathrm{toReal}$. -/
theorem nwjObj_llr_add_one_eq_toReal_klDiv {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμν : μ ≪ ν) (hkl : klDiv μ ν ≠ ∞) (hpos : ∀ᵐ x ∂ν, 0 < (μ.rnDeriv ν x).toReal) :
    nwjObj μ ν (fun x ↦ llr μ ν x + 1) = (klDiv μ ν).toReal := by
  have h_int : Integrable (llr μ ν) μ := (klDiv_ne_top_iff.1 hkl).2
  have hint_μ : ∫ x, (llr μ ν x + 1) ∂μ = (∫ x, llr μ ν x ∂μ) + 1 := by
    rw [integral_add h_int (integrable_const 1), integral_const, probReal_univ, smul_eq_mul,
      one_mul]
  have hexp_ae : (fun x ↦ Real.exp (llr μ ν x + 1 - 1)) =ᵐ[ν] fun x ↦ (μ.rnDeriv ν x).toReal := by
    filter_upwards [hpos] with x hx; rw [add_sub_cancel_right, llr_def, Real.exp_log hx]
  have hexp_int : ∫ x, Real.exp (llr μ ν x + 1 - 1) ∂ν = 1 := by
    rw [integral_congr_ae hexp_ae, Measure.integral_toReal_rnDeriv hμν, probReal_univ]
  rw [nwjObj_def, hint_μ, hexp_int, add_sub_cancel_right, toReal_klDiv hμν h_int,
    probReal_univ, probReal_univ, add_sub_cancel_right]

/-- **NWJ variational supremum representation of relative entropy**:
$D_{\mathrm{KL}}(\mu \Vert \nu)$ equals the supremum of `ENNReal.ofReal (nwjObj μ ν T)` over all
bounded measurable test functions $T$. -/
theorem klDiv_eq_iSup_ofReal_nwjObj (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    klDiv μ ν = ⨆ (T : α → ℝ) (_ : Measurable T) (_ : ∃ C, ∀ x, |T x| ≤ C),
      ENNReal.ofReal (nwjObj μ ν T) := by
  refine le_antisymm ?_ (iSup₂_le fun T hT ↦ iSup_le fun ⟨C, hC⟩ ↦ ?_)
  · rw [TauCeti.klDiv_eq_iSup_integral_sub_integral_exp_sub_one]
    refine iSup₂_le fun f hf ↦ iSup_le fun ⟨C, hC⟩ ↦ ?_
    let T : α → ℝ := fun x ↦ f x + 1
    have hT_meas : Measurable T := hf.add measurable_const
    have hT_bdd : ∃ C', ∀ x, |T x| ≤ C' :=
      ⟨C + 1, fun x ↦ (abs_add_le (f x) 1).trans (by rw [abs_one]; linarith [hC x])⟩
    have hf_int : Integrable f μ := .of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)
    have hef_int : Integrable (fun x ↦ Real.exp (f x)) ν :=
      .of_bound hf.exp.aestronglyMeasurable (Real.exp C) (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.2 (le_of_abs_le (hC x)))
    have hT_int : Integrable T μ := hf_int.add (integrable_const 1)
    have heT_int : Integrable (fun x ↦ Real.exp (T x - 1)) ν := by
      simpa only [T, add_sub_cancel_right] using hef_int
    have h_eq : nwjObj μ ν T = ∫ x, f x ∂μ - ∫ x, (Real.exp (f x) - 1) ∂ν := by
      rw [nwjObj_eq_tauCeti_variational hT_int heT_int]
      simp only [T, add_sub_cancel_right]
    rw [← h_eq]
    exact le_iSup₂_of_le T hT_meas (le_iSup_of_le hT_bdd le_rfl)
  · have hT_int : Integrable T μ := .of_bound hT.aestronglyMeasurable C (ae_of_all _ hC)
    have heT_int : Integrable (fun x ↦ Real.exp (T x)) ν :=
      .of_bound hT.exp.aestronglyMeasurable (Real.exp C) (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.2 (le_of_abs_le (hC x)))
    exact ofReal_nwjObj_le_klDiv hT_int (integrable_exp_sub_one_of_integrable_exp heT_int)

/-- **NWJ variational supremum representation of mutual information**:
$I(\rho)$ equals the supremum of `ENNReal.ofReal (nwjJointObj ρ T)` over all bounded measurable
test functions $T : \alpha \times \beta \to \mathbb{R}$. -/
theorem mutualInfo_eq_iSup_ofReal_nwjJointObj (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] :
    mutualInfo ρ = ⨆ (T : α × β → ℝ) (_ : Measurable T) (_ : ∃ C, ∀ z, |T z| ≤ C),
      ENNReal.ofReal (nwjJointObj ρ T) := by
  rw [mutualInfo_def, klDiv_eq_iSup_ofReal_nwjObj]; rfl

/-- At the zero test function $T = 0$, the NWJ objective equals $-e^{-1}$ for any measure $\mu$
and probability measure $\nu$. -/
@[simp, grind =]
theorem nwjObj_zero (μ ν : Measure α) [IsProbabilityMeasure ν] :
    nwjObj μ ν (fun _ ↦ 0) = -Real.exp (-1) := by
  simp [nwjObj_def]

/-- At the zero test function $T = 0$, the NWJ objective is strictly smaller than the MINE
objective for any measure $\mu$ and probability measure $\nu$, since
$\int e^{0 - 1}\,\mathrm{d}\nu = e^{-1} \ne 1$. -/
theorem nwjObj_zero_lt_mineObj_zero (μ ν : Measure α) [IsProbabilityMeasure ν] :
    nwjObj μ ν (fun _ ↦ 0) < mineObj μ ν (fun _ ↦ 0) := by
  rw [nwjObj_zero, mineObj_zero, neg_lt_zero]
  exact Real.exp_pos (-1)

/-- **Concrete strict separation between NWJ and MINE on `uniformBoolMeasure`**: at the zero test
function $T = 0$, `nwjObj` equals $-e^{-1} < 0$ whereas `mineObj` equals $0$. -/
theorem nwjObj_lt_mineObj_uniformBool :
    nwjObj uniformBoolMeasure uniformBoolMeasure (fun _ ↦ 0) = -Real.exp (-1) ∧
      mineObj uniformBoolMeasure uniformBoolMeasure (fun _ ↦ 0) = 0 ∧
      nwjObj uniformBoolMeasure uniformBoolMeasure (fun _ ↦ 0) <
        mineObj uniformBoolMeasure uniformBoolMeasure (fun _ ↦ 0) :=
  ⟨nwjObj_zero _ _, mineObj_zero _ _, nwjObj_zero_lt_mineObj_zero _ _⟩

end NWJ

end Papers.arxiv_2111_07606
