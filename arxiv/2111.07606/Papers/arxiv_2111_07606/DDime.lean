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

public import Papers.arxiv_2111_07606.Nwj

import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# d-DIME Discriminative Mutual Information Estimator

This module formalizes the d-DIME estimator from Section III (``, Eqs. (8)–(10)
``, ``, ``) of
`arXiv:2111.07606v1` under standard Lean axioms:

1. **d-DIME objective and NWJ equivalence**: `dDimeValue`, `dDimeJointValue`, `dDimeBound`,
   `dDimeJointBound`, `dDimeOptDisc`, `dDimeJointOptDisc`, reduction
   `nwjObj_log_add_one_eq_dDimeBound_one` (at $\alpha = 1$) and `dDimeBound_eq_nwjObj`
   (for $\alpha > 0$), variational lower bounds `ofReal_dDimeBound_le_klDiv` and
   `dDimeJointBound_le_toReal_mutualInfo`, exact supremum representations
   `klDiv_eq_iSup_ofReal_dDimeBound` and `mutualInfo_eq_iSup_ofReal_dDimeJointBound`,
   tightness at $D_\alpha^*(x) = \alpha \frac{d\mu}{d\nu}(x)$, and global optimality
   `dDimeValue_le_dDimeValue_optDisc`.
2. **Full-support BSC non-vacuity witness**: `bscQuarterBoolMeasure` on `Bool × Bool` (crossover
   probability $1/4$) jointly inhabiting d-DIME, NWJ, and MINE
   (`exists_fullSupport_bsc_variational_witness`).

## Main declarations

* `Papers.arxiv_2111_07606.dDimeValue`, `Papers.arxiv_2111_07606.dDimeBound`,
  `Papers.arxiv_2111_07606.dDimeOptDisc`
* `Papers.arxiv_2111_07606.nwjObj_log_add_one_eq_dDimeBound_one`,
  `Papers.arxiv_2111_07606.dDimeBound_eq_nwjObj`,
  `Papers.arxiv_2111_07606.ofReal_dDimeBound_le_klDiv`,
  `Papers.arxiv_2111_07606.klDiv_eq_iSup_ofReal_dDimeBound`,
  `Papers.arxiv_2111_07606.dDimeBound_optDisc_eq_toReal_klDiv`,
  `Papers.arxiv_2111_07606.dDimeValue_le_dDimeValue_optDisc`
* `Papers.arxiv_2111_07606.bscQuarterBoolMeasure`,
  `Papers.arxiv_2111_07606.exists_fullSupport_bsc_variational_witness`

## Source correspondence

* `Theory.tex`: Section III (``, Eqs. (8)–(10)
  ``, ``, ``).

## Formalization Notes

None in this module (see `Papers/arxiv_2111_07606/Errata.lean` and `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2111_07606

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

section DDIME

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The **d-DIME discriminator value function** $\mathcal{J}_\alpha(D)$ with scaling parameter
$\alpha > 0$ for measures $\mu, \nu$ and discriminator $D : \alpha \to \mathbb{R}$:
$\alpha \int \log D(x)\,\mathrm{d}\mu(x) + \int (-D(x))\,\mathrm{d}\nu(x)$. -/
noncomputable def dDimeValue (α_param : ℝ) (μ ν : Measure α) (D : α → ℝ) : ℝ :=
  α_param * ∫ x, Real.log (D x) ∂μ + ∫ x, (-D x) ∂ν

/-- Definitional unfolding of `dDimeValue`. -/
theorem dDimeValue_def (α_param : ℝ) (μ ν : Measure α) (D : α → ℝ) :
    dDimeValue α_param μ ν D = α_param * ∫ x, Real.log (D x) ∂μ + ∫ x, (-D x) ∂ν := by rfl

/-- The **joint d-DIME discriminator value function** $\mathcal{J}_\alpha(D)$ for a joint measure
$\rho$ on $\alpha \times \beta$. -/
noncomputable def dDimeJointValue (α_param : ℝ) (ρ : Measure (α × β)) (D : α × β → ℝ) : ℝ :=
  dDimeValue α_param ρ (ρ.fst.prod ρ.snd) D

/-- Definitional unfolding of `dDimeJointValue`. -/
theorem dDimeJointValue_def (α_param : ℝ) (ρ : Measure (α × β)) (D : α × β → ℝ) :
    dDimeJointValue α_param ρ D = dDimeValue α_param ρ (ρ.fst.prod ρ.snd) D := by rfl

/-- The **d-DIME relative-entropy variational lower bound** evaluated at a discriminator
$D : \alpha \to \mathbb{R}$ with scaling parameter $\alpha > 0$:
$\frac{\mathcal{J}_\alpha(D)}{\alpha} + 1 - \log \alpha$. -/
noncomputable def dDimeBound (α_param : ℝ) (μ ν : Measure α) (D : α → ℝ) : ℝ :=
  dDimeValue α_param μ ν D / α_param + 1 - Real.log α_param

/-- Definitional unfolding of `dDimeBound`. -/
theorem dDimeBound_def (α_param : ℝ) (μ ν : Measure α) (D : α → ℝ) :
    dDimeBound α_param μ ν D = dDimeValue α_param μ ν D / α_param + 1 - Real.log α_param := by rfl

/-- The **d-DIME mutual information variational lower bound** $\tilde{I}_{\mathrm{dDIME}}(X; Y)$
for a joint measure $\rho$ on $\alpha \times \beta$. -/
noncomputable def dDimeJointBound (α_param : ℝ) (ρ : Measure (α × β)) (D : α × β → ℝ) : ℝ :=
  dDimeBound α_param ρ (ρ.fst.prod ρ.snd) D

/-- Definitional unfolding of `dDimeJointBound`. -/
theorem dDimeJointBound_def (α_param : ℝ) (ρ : Measure (α × β)) (D : α × β → ℝ) :
    dDimeJointBound α_param ρ D = dDimeBound α_param ρ (ρ.fst.prod ρ.snd) D := by rfl

/-- The **optimal d-DIME discriminator**
$D_\alpha^*(x) = \alpha \frac{\mathrm{d}\mu}{\mathrm{d}\nu}(x)$ with $\alpha > 0$. -/
noncomputable def dDimeOptDisc (α_param : ℝ) (μ ν : Measure α) (x : α) : ℝ :=
  α_param * (μ.rnDeriv ν x).toReal

/-- Definitional unfolding of `dDimeOptDisc`. -/
theorem dDimeOptDisc_def (α_param : ℝ) (μ ν : Measure α) :
    dDimeOptDisc α_param μ ν = fun x ↦ α_param * (μ.rnDeriv ν x).toReal := by rfl

/-- Pointwise evaluation of `dDimeOptDisc`. -/
@[simp, grind =]
theorem dDimeOptDisc_apply (α_param : ℝ) (μ ν : Measure α) (x : α) :
    dDimeOptDisc α_param μ ν x = α_param * (μ.rnDeriv ν x).toReal := by rfl

/-- The **optimal joint d-DIME discriminator**
$D_\alpha^*(x, y) = \alpha \frac{\mathrm{d}\rho}{\mathrm{d}(\rho_1 \otimes \rho_2)}(x, y)$. -/
noncomputable def dDimeJointOptDisc (α_param : ℝ) (ρ : Measure (α × β)) (z : α × β) : ℝ :=
  dDimeOptDisc α_param ρ (ρ.fst.prod ρ.snd) z

/-- Definitional unfolding of `dDimeJointOptDisc`. -/
theorem dDimeJointOptDisc_def (α_param : ℝ) (ρ : Measure (α × β)) :
    dDimeJointOptDisc α_param ρ = dDimeOptDisc α_param ρ (ρ.fst.prod ρ.snd) := by rfl

/-- Pointwise evaluation of `dDimeJointOptDisc`. -/
@[simp, grind =]
theorem dDimeJointOptDisc_apply (α_param : ℝ) (ρ : Measure (α × β)) (z : α × β) :
    dDimeJointOptDisc α_param ρ z = α_param * (ρ.rnDeriv (ρ.fst.prod ρ.snd) z).toReal := by rfl

/-- **Equivalence between NWJ and d-DIME at $\alpha = 1$**: under $T(x) = \log D(x) + 1$ for
($D > 0$ $\nu$-a.e.) with $\log D \in L^1(\mu)$,
$\mathrm{nwjObj}(\mu, \nu, \log D + 1) = \mathcal{J}_1(D) + 1 =
\mathrm{dDimeBound}(1, \mu, \nu, D)$. -/
theorem nwjObj_log_add_one_eq_dDimeBound_one {μ ν : Measure α} [IsProbabilityMeasure μ]
    {D : α → ℝ} (hD_pos : ∀ᵐ x ∂ν, 0 < D x) (hD_log : Integrable (fun x ↦ Real.log (D x)) μ) :
    nwjObj μ ν (fun x ↦ Real.log (D x) + 1) = dDimeBound 1 μ ν D := by
  have hint_μ : ∫ x, (Real.log (D x) + 1) ∂μ = (∫ x, Real.log (D x) ∂μ) + 1 := by
    rw [integral_add hD_log (integrable_const 1), integral_const, probReal_univ, smul_eq_mul,
      one_mul]
  have hexp_ae : (fun x ↦ Real.exp (Real.log (D x) + 1 - 1)) =ᵐ[ν] D := by
    filter_upwards [hD_pos] with x hx; rw [add_sub_cancel_right, Real.exp_log hx]
  rw [nwjObj_def, hint_μ, integral_congr_ae hexp_ae, dDimeBound_def, dDimeValue_def,
    one_mul, div_one, Real.log_one, sub_zero, integral_neg]
  ring

/-- **Reduction of d-DIME with general parameter $\alpha > 0$ to NWJ**: for a discriminator $D$
positive a.e. under $\mu$ and $\nu$ with $\log D \in L^1(\mu)$,
$\mathrm{dDimeBound}(\alpha, \mu, \nu, D) = \mathrm{nwjObj}(\mu, \nu, \log(D / \alpha) + 1)$. -/
theorem dDimeBound_eq_nwjObj {μ ν : Measure α} [IsProbabilityMeasure μ]
    {α_param : ℝ} (hα : 0 < α_param) {D : α → ℝ}
    (hD_μ : ∀ᵐ x ∂μ, 0 < D x) (hD_ν : ∀ᵐ x ∂ν, 0 < D x)
    (hD_log : Integrable (fun x ↦ Real.log (D x)) μ) :
    dDimeBound α_param μ ν D = nwjObj μ ν (fun x ↦ Real.log (D x / α_param) + 1) := by
  have hlog_ae : (fun x ↦ Real.log (D x / α_param) + 1) =ᵐ[μ]
      fun x ↦ Real.log (D x) + (1 - Real.log α_param) := by
    filter_upwards [hD_μ] with x hx; rw [Real.log_div hx.ne' hα.ne']; ring
  have hint_μ : ∫ x, (Real.log (D x / α_param) + 1) ∂μ =
      (∫ x, Real.log (D x) ∂μ) + 1 - Real.log α_param := by
    rw [integral_congr_ae hlog_ae, integral_add hD_log (integrable_const (1 - Real.log α_param)),
      integral_const, probReal_univ, smul_eq_mul, one_mul]
    ring
  have hexp_ae : (fun x ↦ Real.exp (Real.log (D x / α_param) + 1 - 1)) =ᵐ[ν]
      fun x ↦ D x / α_param := by
    filter_upwards [hD_ν] with x hx; rw [add_sub_cancel_right, Real.exp_log (div_pos hx hα)]
  rw [nwjObj_def, hint_μ, integral_congr_ae hexp_ae, integral_div,
    dDimeBound_def, dDimeValue_def, integral_neg, add_div, mul_div_cancel_left₀ _ hα.ne',
    neg_div]
  ring

/-- **d-DIME variational lower bound** in `ℝ≥0∞`: for $\alpha > 0$, probability measures $\mu, \nu$,
and $D > 0$ $\nu$-a.e. with $\log D \in L^1(\mu)$ and $D \in L^1(\nu)$,
$\mathrm{ofReal}(\mathrm{dDimeBound}(\alpha, \mu, \nu, D)) \le D_{\mathrm{KL}}(\mu \Vert \nu)$. -/
theorem ofReal_dDimeBound_le_klDiv {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α_param : ℝ} (hα : 0 < α_param) {D : α → ℝ} (hD_pos : ∀ᵐ x ∂ν, 0 < D x)
    (hD_log : Integrable (fun x ↦ Real.log (D x)) μ) (hD_int : Integrable D ν) :
    ENNReal.ofReal (dDimeBound α_param μ ν D) ≤ klDiv μ ν := by
  by_cases hμν : μ ≪ ν
  · have hD_μ : ∀ᵐ x ∂μ, 0 < D x := hμν.ae_le hD_pos
    rw [dDimeBound_eq_nwjObj hα hD_μ hD_pos hD_log]
    have hlog_ae : (fun x ↦ Real.log (D x) - Real.log α_param + 1) =ᵐ[μ]
        fun x ↦ Real.log (D x / α_param) + 1 := by
      filter_upwards [hD_μ] with x hx; rw [Real.log_div hx.ne' hα.ne']
    have hT_int : Integrable (fun x ↦ Real.log (D x / α_param) + 1) μ :=
      ((hD_log.sub (integrable_const _)).add (integrable_const 1)).congr hlog_ae
    have hexp_ae : (fun x ↦ D x / α_param) =ᵐ[ν]
        fun x ↦ Real.exp (Real.log (D x / α_param) + 1 - 1) := by
      filter_upwards [hD_pos] with x hx; rw [add_sub_cancel_right, Real.exp_log (div_pos hx hα)]
    have heT_int : Integrable (fun x ↦ Real.exp (Real.log (D x / α_param) + 1 - 1)) ν :=
      (hD_int.div_const α_param).congr hexp_ae
    exact ofReal_nwjObj_le_klDiv hT_int heT_int
  · rw [klDiv_of_not_ac hμν]; exact le_top

/-- **d-DIME variational lower bound** in `ℝ` when $D_{\mathrm{KL}}(\mu \Vert \nu) < \infty$. -/
theorem dDimeBound_le_toReal_klDiv {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α_param : ℝ} (hα : 0 < α_param) {D : α → ℝ} (hD_pos : ∀ᵐ x ∂ν, 0 < D x)
    (hD_log : Integrable (fun x ↦ Real.log (D x)) μ) (hD_int : Integrable D ν)
    (hkl : klDiv μ ν ≠ ∞) :
    dDimeBound α_param μ ν D ≤ (klDiv μ ν).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hkl).1 (ofReal_dDimeBound_le_klDiv hα hD_pos hD_log hD_int)

/-- **d-DIME mutual information lower bound** in `ℝ≥0∞`. -/
theorem ofReal_dDimeJointBound_le_mutualInfo {ρ : Measure (α × β)} [IsProbabilityMeasure ρ]
    {α_param : ℝ} (hα : 0 < α_param) {D : α × β → ℝ}
    (hD_pos : ∀ᵐ z ∂(ρ.fst.prod ρ.snd), 0 < D z)
    (hD_log : Integrable (fun z ↦ Real.log (D z)) ρ) (hD_int : Integrable D (ρ.fst.prod ρ.snd)) :
    ENNReal.ofReal (dDimeJointBound α_param ρ D) ≤ mutualInfo ρ := by
  rw [dDimeJointBound_def, mutualInfo_def]
  exact ofReal_dDimeBound_le_klDiv hα hD_pos hD_log hD_int

/-- **d-DIME mutual information lower bound** in `ℝ`
($I(X; Y) \ge \tilde{I}_{\mathrm{dDIME}}(X; Y)$). -/
theorem dDimeJointBound_le_toReal_mutualInfo {ρ : Measure (α × β)} [IsProbabilityMeasure ρ]
    {α_param : ℝ} (hα : 0 < α_param) {D : α × β → ℝ}
    (hD_pos : ∀ᵐ z ∂(ρ.fst.prod ρ.snd), 0 < D z)
    (hD_log : Integrable (fun z ↦ Real.log (D z)) ρ)
    (hD_int : Integrable D (ρ.fst.prod ρ.snd)) (hmi : mutualInfo ρ ≠ ∞) :
    dDimeJointBound α_param ρ D ≤ (mutualInfo ρ).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hmi).1
    (ofReal_dDimeJointBound_le_mutualInfo hα hD_pos hD_log hD_int)

/-- **d-DIME supremum representation of relative entropy**: for every $\alpha > 0$,
$D_{\mathrm{KL}}(\mu \Vert \nu)$ equals the supremum of
$\mathrm{ofReal}(\mathrm{dDimeBound}(\alpha, \mu, \nu, D))$ over measurable discriminators $D$
bounded inside a compact positive interval $[c, C] \subset (0, \infty)$. -/
theorem klDiv_eq_iSup_ofReal_dDimeBound {α_param : ℝ} (hα : 0 < α_param) (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    klDiv μ ν = ⨆ (D : α → ℝ) (_ : Measurable D) (_ : ∃ c C : ℝ, 0 < c ∧ ∀ x, D x ∈ Set.Icc c C),
      ENNReal.ofReal (dDimeBound α_param μ ν D) := by
  refine le_antisymm ?_ (iSup₂_le fun D hD ↦ iSup_le fun ⟨c, C, hc, hIcc⟩ ↦ ?_)
  · rw [klDiv_eq_iSup_ofReal_nwjObj]
    refine iSup₂_le fun T hT ↦ iSup_le fun ⟨C, hC⟩ ↦ ?_
    let D : α → ℝ := fun x ↦ α_param * Real.exp (T x - 1)
    have hD_meas : Measurable D := (hT.sub measurable_const).exp.const_mul α_param
    have hD_pos : ∀ x, 0 < D x := fun x ↦ mul_pos hα (Real.exp_pos _)
    have hD_bdd : ∃ c C' : ℝ, 0 < c ∧ ∀ x, D x ∈ Set.Icc c C' := by
      refine ⟨α_param * Real.exp (-C - 1), α_param * Real.exp (C - 1),
        mul_pos hα (Real.exp_pos _), fun x ↦ ?_⟩
      have hT_bd := abs_le.1 (hC x)
      exact ⟨mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hα.le,
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hα.le⟩
    have hD_log_int : Integrable (fun x ↦ Real.log (D x)) μ := by
      refine .of_bound (hD_meas.log.aestronglyMeasurable) (|Real.log α_param| + C + 1)
        (ae_of_all _ fun x ↦ ?_)
      have hlog : Real.log (D x) = Real.log α_param + (T x - 1) := by
        rw [Real.log_mul hα.ne' (Real.exp_pos _).ne', Real.log_exp]
      rw [Real.norm_eq_abs, hlog]
      calc |Real.log α_param + (T x - 1)|
          ≤ |Real.log α_param| + |T x - 1| := abs_add_le _ _
        _ ≤ |Real.log α_param| + C + 1 := by
            linarith [abs_sub (T x) 1, hC x, (abs_one : |(1 : ℝ)| = 1)]
    have h_eq : dDimeBound α_param μ ν D = nwjObj μ ν T := by
      rw [dDimeBound_eq_nwjObj hα (ae_of_all _ hD_pos) (ae_of_all _ hD_pos) hD_log_int]
      congr 1; ext x; simp only [D, mul_div_cancel_left₀ _ hα.ne', Real.log_exp, sub_add_cancel]
    rw [← h_eq]
    exact le_iSup₂_of_le D hD_meas (le_iSup_of_le hD_bdd le_rfl)
  · have hD_pos : ∀ x, 0 < D x := fun x ↦ lt_of_lt_of_le hc (hIcc x).1
    have hlog_int : Integrable (fun x ↦ Real.log (D x)) μ := by
      refine .of_bound hD.log.aestronglyMeasurable (max |Real.log c| |Real.log C|)
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs]
      exact abs_le.2
        ⟨by linarith [neg_abs_le (Real.log c), le_max_left |Real.log c| |Real.log C|,
            Real.log_le_log hc (hIcc x).1],
         (Real.log_le_log (hD_pos x) (hIcc x).2).trans
           ((le_abs_self _).trans (le_max_right _ _))⟩
    have hD_int : Integrable D ν := .of_bound hD.aestronglyMeasurable |C|
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (hD_pos x)]
        exact (hIcc x).2.trans (le_abs_self C))
    exact ofReal_dDimeBound_le_klDiv hα (ae_of_all _ hD_pos) hlog_int hD_int

/-- **d-DIME supremum representation of mutual information**: for every $\alpha > 0$,
$I(\rho)$ equals the supremum of
$\mathrm{ofReal}(\mathrm{dDimeJointBound}(\alpha, \rho, D))$ over bounded positive
discriminators. -/
theorem mutualInfo_eq_iSup_ofReal_dDimeJointBound {α_param : ℝ} (hα : 0 < α_param)
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] :
    mutualInfo ρ = ⨆ (D : α × β → ℝ) (_ : Measurable D)
      (_ : ∃ c C : ℝ, 0 < c ∧ ∀ z, D z ∈ Set.Icc c C),
      ENNReal.ofReal (dDimeJointBound α_param ρ D) := by
  rw [mutualInfo_def, klDiv_eq_iSup_ofReal_dDimeBound hα]; rfl

private lemma ae_toReal_rnDeriv_pos_of_ac {μ ν : Measure α} [SigmaFinite μ] [SigmaFinite ν]
    (hμν : μ ≪ ν) : ∀ᵐ x ∂μ, 0 < (μ.rnDeriv ν x).toReal := by
  filter_upwards [Measure.rnDeriv_pos hμν, hμν.ae_le (Measure.rnDeriv_lt_top μ ν)]
    with x hx_pos hx_lt using ENNReal.toReal_pos hx_pos.ne' hx_lt.ne

/-- **Exact tightness of the d-DIME bound at $D_\alpha^*$**: when $\alpha > 0$, $\mu \ll \nu$, and
$D_{\mathrm{KL}}(\mu \Vert \nu) < \infty$,
$\mathrm{dDimeBound}(\alpha, \mu, \nu, D_\alpha^*) =
(D_{\mathrm{KL}}(\mu \Vert \nu)).\mathrm{toReal}$. -/
theorem dDimeBound_optDisc_eq_toReal_klDiv {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α_param : ℝ} (hα : 0 < α_param) (hμν : μ ≪ ν) (hkl : klDiv μ ν ≠ ∞) :
    dDimeBound α_param μ ν (dDimeOptDisc α_param μ ν) = (klDiv μ ν).toReal := by
  have h_int : Integrable (llr μ ν) μ := (klDiv_ne_top_iff.1 hkl).2
  have hlog_ae : (fun x ↦ Real.log (dDimeOptDisc α_param μ ν x)) =ᵐ[μ]
      fun x ↦ Real.log α_param + llr μ ν x := by
    filter_upwards [ae_toReal_rnDeriv_pos_of_ac hμν] with x hx
    rw [dDimeOptDisc_apply, Real.log_mul hα.ne' hx.ne', llr_def]
  have hint_μ : ∫ x, Real.log (dDimeOptDisc α_param μ ν x) ∂μ =
      Real.log α_param + (klDiv μ ν).toReal := by
    rw [integral_congr_ae hlog_ae, integral_add (integrable_const (Real.log α_param)) h_int,
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      toReal_klDiv_of_measure_eq hμν (by simp)]
  have hint_ν : ∫ x, -(dDimeOptDisc α_param μ ν x) ∂ν = -α_param := by
    simp_rw [dDimeOptDisc_apply]
    rw [integral_neg, integral_const_mul, Measure.integral_toReal_rnDeriv hμν, probReal_univ,
      mul_one]
  rw [dDimeBound_def, dDimeValue_def, hint_μ, hint_ν]
  field_simp [hα.ne']; ring

/-- **Exact tightness of the joint d-DIME mutual information bound at $D_\alpha^*$**. -/
theorem dDimeJointBound_optDisc_eq_toReal_mutualInfo {ρ : Measure (α × β)}
    [IsProbabilityMeasure ρ]
    {α_param : ℝ} (hα : 0 < α_param) (hρ : ρ ≪ ρ.fst.prod ρ.snd) (hmi : mutualInfo ρ ≠ ∞) :
    dDimeJointBound α_param ρ (dDimeJointOptDisc α_param ρ) = (mutualInfo ρ).toReal := by
  rw [mutualInfo_def] at hmi ⊢
  rw [dDimeJointBound_def, dDimeJointOptDisc_def]
  exact dDimeBound_optDisc_eq_toReal_klDiv hα hρ hmi

/-- **Closed-form maximum value of $\mathcal{J}_\alpha(D_\alpha^*)$**:
$\mathcal{J}_\alpha(D_\alpha^*) =
\alpha \bigl((D_{\mathrm{KL}}(\mu \Vert \nu)).\mathrm{toReal} + \log \alpha - 1\bigr)$. -/
theorem dDimeValue_optDisc_eq {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α_param : ℝ} (hα : 0 < α_param) (hμν : μ ≪ ν) (hkl : klDiv μ ν ≠ ∞) :
    dDimeValue α_param μ ν (dDimeOptDisc α_param μ ν) =
      α_param * ((klDiv μ ν).toReal + Real.log α_param - 1) := by
  have h := dDimeBound_optDisc_eq_toReal_klDiv hα hμν hkl
  rw [dDimeBound_def] at h
  have hdiv : dDimeValue α_param μ ν (dDimeOptDisc α_param μ ν) / α_param =
      (klDiv μ ν).toReal + Real.log α_param - 1 := by linarith
  rw [← hdiv, mul_div_cancel₀ _ hα.ne']

/-- **Optimality of $D_\alpha^* = \arg\max_D \mathcal{J}_\alpha(D)$**. -/
theorem dDimeValue_le_dDimeValue_optDisc {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α_param : ℝ} (hα : 0 < α_param) (hμν : μ ≪ ν) (hkl : klDiv μ ν ≠ ∞)
    {D : α → ℝ} (hD_pos : ∀ᵐ x ∂ν, 0 < D x)
    (hD_log : Integrable (fun x ↦ Real.log (D x)) μ) (hD_int : Integrable D ν) :
    dDimeValue α_param μ ν D ≤ dDimeValue α_param μ ν (dDimeOptDisc α_param μ ν) := by
  have hle : dDimeBound α_param μ ν D ≤ dDimeBound α_param μ ν (dDimeOptDisc α_param μ ν) := by
    rw [dDimeBound_optDisc_eq_toReal_klDiv hα hμν hkl]
    exact dDimeBound_le_toReal_klDiv hα hD_pos hD_log hD_int hkl
  rw [dDimeBound_def, dDimeBound_def] at hle
  have hdiv : dDimeValue α_param μ ν D / α_param ≤
      dDimeValue α_param μ ν (dDimeOptDisc α_param μ ν) / α_param := by linarith
  exact (div_le_div_iff_of_pos_right hα).1 hdiv

/-- **Optimality of the joint d-DIME discriminator $D_\alpha^*$**. -/
theorem dDimeJointValue_le_optDisc {ρ : Measure (α × β)} [IsProbabilityMeasure ρ]
    {α_param : ℝ} (hα : 0 < α_param) (hρ : ρ ≪ ρ.fst.prod ρ.snd) (hmi : mutualInfo ρ ≠ ∞)
    {D : α × β → ℝ} (hD_pos : ∀ᵐ z ∂(ρ.fst.prod ρ.snd), 0 < D z)
    (hD_log : Integrable (fun z ↦ Real.log (D z)) ρ)
    (hD_int : Integrable D (ρ.fst.prod ρ.snd)) :
    dDimeJointValue α_param ρ D ≤ dDimeJointValue α_param ρ (dDimeJointOptDisc α_param ρ) := by
  rw [mutualInfo_def] at hmi
  rw [dDimeJointValue_def, dDimeJointValue_def, dDimeJointOptDisc_def]
  exact dDimeValue_le_dDimeValue_optDisc hα hρ hmi hD_pos hD_log hD_int

/-- At $D \equiv 1$ and $\alpha = 1$, `dDimeBound 1 μ ν` vanishes for probability measure $\nu$. -/
@[simp, grind =]
theorem dDimeBound_one_const_one (μ ν : Measure α) [IsProbabilityMeasure ν] :
    dDimeBound 1 μ ν (fun _ ↦ 1) = 0 := by
  simp [dDimeBound_def, dDimeValue_def]

/-- At $D \equiv 1$ and $\alpha = 1$, `dDimeJointBound 1 ρ` vanishes for probability measure $\rho$.
-/
@[simp, grind =]
theorem dDimeJointBound_one_const_one (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] :
    dDimeJointBound 1 ρ (fun _ ↦ 1) = 0 := by
  rw [dDimeJointBound_def, dDimeBound_one_const_one]

end DDIME

section BscWitness

/-- The **full-support binary symmetric channel coupling** on `Bool × Bool` with uniform input and
crossover probability $1/4$, assigning mass $3/8$ to diagonal pairs and $1/8$ to off-diagonal
pairs. -/
noncomputable def bscQuarterBoolMeasure : Measure (Bool × Bool) :=
  (2⁻¹ : ℝ≥0) • diagonalBoolMeasure +
    (2⁻¹ : ℝ≥0) • (uniformBoolMeasure.prod uniformBoolMeasure)

/-- Definitional unfolding of `bscQuarterBoolMeasure`. -/
theorem bscQuarterBoolMeasure_def :
    bscQuarterBoolMeasure =
      (2⁻¹ : ℝ≥0) • diagonalBoolMeasure +
        (2⁻¹ : ℝ≥0) • (uniformBoolMeasure.prod uniformBoolMeasure) := by rfl

/-- `bscQuarterBoolMeasure` is a probability measure on `Bool × Bool`. -/
instance instIsProbabilityMeasureBscQuarterBoolMeasure :
    IsProbabilityMeasure bscQuarterBoolMeasure where
  measure_univ := by
    have hhalf : (2⁻¹ : ℝ≥0) + (2⁻¹ : ℝ≥0) = 1 := by norm_num
    rw [bscQuarterBoolMeasure_def, add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
      ENNReal.smul_def, smul_eq_mul, mul_one, ← ENNReal.coe_add, hhalf, ENNReal.coe_one]

/-- The first marginal of `bscQuarterBoolMeasure` is `uniformBoolMeasure`. -/
@[simp, grind =]
theorem fst_bscQuarterBoolMeasure : bscQuarterBoolMeasure.fst = uniformBoolMeasure := by
  ext s hs
  rw [Measure.fst_apply hs, bscQuarterBoolMeasure_def, add_apply, smul_apply, smul_apply,
    ← Measure.fst_apply hs, ← Measure.fst_apply hs, fst_diagonalBoolMeasure, Measure.fst_prod,
    ← add_smul]
  norm_num

/-- The second marginal of `bscQuarterBoolMeasure` is `uniformBoolMeasure`. -/
@[simp, grind =]
theorem snd_bscQuarterBoolMeasure : bscQuarterBoolMeasure.snd = uniformBoolMeasure := by
  ext s hs
  rw [Measure.snd_apply hs, bscQuarterBoolMeasure_def, add_apply, smul_apply, smul_apply,
    ← Measure.snd_apply hs, ← Measure.snd_apply hs, snd_diagonalBoolMeasure, Measure.snd_prod,
    ← add_smul]
  norm_num

private lemma uniformBoolMeasure_prod_singleton (p : Bool × Bool) :
    (uniformBoolMeasure.prod uniformBoolMeasure) {p} = (4 : ℝ≥0∞)⁻¹ := by
  rcases p with ⟨b₁, b₂⟩
  rw [← Set.singleton_prod_singleton, Measure.prod_prod,
    uniformBoolMeasure_singleton, uniformBoolMeasure_singleton,
    ← ENNReal.mul_inv (by simp) (by simp)]
  norm_num

/-- `bscQuarterBoolMeasure` assigns mass `3 / 8` to diagonal singletons `{p}` and `8⁻¹` to
off-diagonal singletons. -/
@[simp, grind =]
theorem bscQuarterBoolMeasure_singleton (p : Bool × Bool) :
    bscQuarterBoolMeasure {p} = if p.1 = p.2 then 3 / 8 else (8 : ℝ≥0∞)⁻¹ := by
  have h2 : (2 : ℝ≥0∞)⁻¹ = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) := by simp
  have h4 : (4 : ℝ≥0∞)⁻¹ = ((4⁻¹ : ℝ≥0) : ℝ≥0∞) :=
    (ENNReal.coe_inv (r := 4) (by norm_num)).symm
  have h8 : (8 : ℝ≥0∞)⁻¹ = ((8⁻¹ : ℝ≥0) : ℝ≥0∞) :=
    (ENNReal.coe_inv (r := 8) (by norm_num)).symm
  have h38 : (3 / 8 : ℝ≥0∞) = ((3 / 8 : ℝ≥0) : ℝ≥0∞) :=
    (ENNReal.coe_div (r := 8) (p := 3) (by norm_num)).symm
  rw [bscQuarterBoolMeasure_def, add_apply, smul_apply, smul_apply,
    diagonalBoolMeasure_singleton, uniformBoolMeasure_prod_singleton,
    ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul, h2, h4, h8, h38]
  split_ifs
  · norm_cast; norm_num
  · rw [mul_zero, zero_add]; norm_cast; norm_num

/-- `bscQuarterBoolMeasure` has full support on `Bool × Bool`. -/
theorem bscQuarterBoolMeasure_singleton_ne_zero (p : Bool × Bool) :
    bscQuarterBoolMeasure {p} ≠ 0 := by
  rw [bscQuarterBoolMeasure_singleton]; split_ifs <;> norm_num

/-- `bscQuarterBoolMeasure` is absolutely continuous with respect to its marginal product. -/
theorem bscQuarterBoolMeasure_ac_fst_prod_snd :
    bscQuarterBoolMeasure ≪ bscQuarterBoolMeasure.fst.prod bscQuarterBoolMeasure.snd := by
  rw [fst_bscQuarterBoolMeasure, snd_bscQuarterBoolMeasure]
  exact TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero fun p ↦ by
    rw [uniformBoolMeasure_prod_singleton]; norm_num

/-- Pointwise evaluation of the Radon–Nikodym derivative of `bscQuarterBoolMeasure` with respect to
the product of its marginals: $3/2$ on the diagonal and $1/2$ off the diagonal. -/
theorem toReal_rnDeriv_bscQuarterBoolMeasure (p : Bool × Bool) :
    (bscQuarterBoolMeasure.rnDeriv
      (bscQuarterBoolMeasure.fst.prod bscQuarterBoolMeasure.snd) p).toReal =
      if p.1 = p.2 then 3 / 2 else 1 / 2 := by
  rw [fst_bscQuarterBoolMeasure, snd_bscQuarterBoolMeasure,
    Measure.rnDeriv_eq_measure_singleton_div
      (by rw [uniformBoolMeasure_prod_singleton]; norm_num) (measure_ne_top _ _),
    bscQuarterBoolMeasure_singleton, uniformBoolMeasure_prod_singleton]
  split_ifs <;> norm_num

/-- For $\alpha > 0$, the optimal joint d-DIME discriminator on `bscQuarterBoolMeasure` is strictly
positive everywhere. -/
theorem dDimeJointOptDisc_bscQuarterBoolMeasure_pos {α_param : ℝ} (hα : 0 < α_param)
    (p : Bool × Bool) : 0 < dDimeJointOptDisc α_param bscQuarterBoolMeasure p := by
  rw [dDimeJointOptDisc_apply, toReal_rnDeriv_bscQuarterBoolMeasure]
  refine mul_pos hα ?_; split_ifs <;> norm_num

/-- The mutual information of `bscQuarterBoolMeasure` is finite. -/
theorem mutualInfo_bscQuarterBoolMeasure_ne_top :
    mutualInfo bscQuarterBoolMeasure ≠ ∞ := by
  rw [mutualInfo_def, fst_bscQuarterBoolMeasure, snd_bscQuarterBoolMeasure,
    TauCeti.klDiv_eq_ofReal_sum_log_singleton
      (fun p ↦ by rw [uniformBoolMeasure_prod_singleton]; norm_num)]
  exact ENNReal.ofReal_ne_top

/-- The mutual information of `bscQuarterBoolMeasure` is nonzero. -/
theorem mutualInfo_bscQuarterBoolMeasure_ne_zero :
    mutualInfo bscQuarterBoolMeasure ≠ 0 := by
  rw [ne_eq, mutualInfo_eq_zero_iff, fst_bscQuarterBoolMeasure, snd_bscQuarterBoolMeasure]
  intro h
  have h_ff := congrArg (fun μ : Measure (Bool × Bool) ↦ (μ {(false, false)}).toReal) h
  change (bscQuarterBoolMeasure {(false, false)}).toReal =
    ((uniformBoolMeasure.prod uniformBoolMeasure) {(false, false)}).toReal at h_ff
  rw [bscQuarterBoolMeasure_singleton, uniformBoolMeasure_prod_singleton] at h_ff
  norm_num at h_ff

/-- The real-valued mutual information `(mutualInfo bscQuarterBoolMeasure).toReal` is strictly
positive. -/
theorem toReal_mutualInfo_bscQuarterBoolMeasure_pos :
    0 < (mutualInfo bscQuarterBoolMeasure).toReal :=
  ENNReal.toReal_pos mutualInfo_bscQuarterBoolMeasure_ne_zero
    mutualInfo_bscQuarterBoolMeasure_ne_top

/-- **Full-support non-product channel witness (`bscQuarterBoolMeasure`)** jointly inhabiting the
d-DIME, NWJ, and MINE variational bounds for every $\alpha > 0$. -/
theorem exists_fullSupport_bsc_variational_witness {α_param : ℝ} (hα : 0 < α_param) :
    ∃ (ρ : Measure (Bool × Bool)) (_ : IsProbabilityMeasure ρ),
      (∀ z : Bool × Bool, ρ {z} ≠ 0 ∧ (ρ.fst.prod ρ.snd) {z} ≠ 0) ∧
        0 < (mutualInfo ρ).toReal ∧ mutualInfo ρ ≠ ∞ ∧
        (∀ z : Bool × Bool, 0 < dDimeJointOptDisc α_param ρ z) ∧
        dDimeJointBound α_param ρ (dDimeJointOptDisc α_param ρ) = (mutualInfo ρ).toReal ∧
        dDimeJointBound 1 ρ (fun _ ↦ 1) <
          dDimeJointBound 1 ρ (dDimeJointOptDisc 1 ρ) ∧
        dDimeJointValue 1 ρ (fun _ ↦ 1) <
          dDimeJointValue 1 ρ (dDimeJointOptDisc 1 ρ) ∧
        nwjEstimator ρ Set.univ ≤ mineEstimator ρ Set.univ ∧
        mineEstimator ρ Set.univ ≤ (mutualInfo ρ).toReal := by
  refine ⟨bscQuarterBoolMeasure, inferInstance, ?_, toReal_mutualInfo_bscQuarterBoolMeasure_pos,
    mutualInfo_bscQuarterBoolMeasure_ne_top, dDimeJointOptDisc_bscQuarterBoolMeasure_pos hα,
    dDimeJointBound_optDisc_eq_toReal_mutualInfo hα bscQuarterBoolMeasure_ac_fst_prod_snd
      mutualInfo_bscQuarterBoolMeasure_ne_top, ?_, ?_, ?_, ?_⟩
  · intro z
    refine ⟨bscQuarterBoolMeasure_singleton_ne_zero z, ?_⟩
    rw [fst_bscQuarterBoolMeasure, snd_bscQuarterBoolMeasure, uniformBoolMeasure_prod_singleton]
    norm_num
  · rw [dDimeJointBound_one_const_one, dDimeJointBound_optDisc_eq_toReal_mutualInfo zero_lt_one
        bscQuarterBoolMeasure_ac_fst_prod_snd mutualInfo_bscQuarterBoolMeasure_ne_top]
    exact toReal_mutualInfo_bscQuarterBoolMeasure_pos
  · have hbound_lt : dDimeJointBound 1 bscQuarterBoolMeasure (fun _ ↦ 1) <
        dDimeJointBound 1 bscQuarterBoolMeasure
          (dDimeJointOptDisc 1 bscQuarterBoolMeasure) := by
      rw [dDimeJointBound_one_const_one, dDimeJointBound_optDisc_eq_toReal_mutualInfo zero_lt_one
          bscQuarterBoolMeasure_ac_fst_prod_snd mutualInfo_bscQuarterBoolMeasure_ne_top]
      exact toReal_mutualInfo_bscQuarterBoolMeasure_pos
    rw [dDimeJointBound_def, dDimeJointBound_def, dDimeBound_def, dDimeBound_def,
      ← dDimeJointValue_def, ← dDimeJointValue_def] at hbound_lt
    linarith
  · exact nwjEstimator_le_mineEstimator Set.univ_nonempty
      (fun _ _ ↦ ⟨Integrable.of_finite, Integrable.of_finite⟩)
      mutualInfo_bscQuarterBoolMeasure_ne_top
  · exact mineEstimator_le_toReal_mutualInfo Set.univ_nonempty
      (fun _ _ ↦ ⟨Integrable.of_finite, Integrable.of_finite⟩)
      mutualInfo_bscQuarterBoolMeasure_ne_top

end BscWitness

end Papers.arxiv_2111_07606
