module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ofek Lauber Bonomo, Arnab Pal, Shlomi
   Reuveni, "Mitigating long queues and waiting times with service resetting", arXiv:2111.02097
   (v1), https://arxiv.org/abs/2111.02097, DOI: https://doi.org/10.1093/pnasnexus/pgac070.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02097.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.IdentDistrib

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# General Renewal Restart Equations, Conditioned Moments, and Product Identities

This module formalizes the general renewal framework for service resetting in Section 3 and
Appendix A of Bonomo, Pal, and Reuveni (`arXiv:2111.02097v1`):

1. **Renewal equation under restart (Eq. `\eqref{renewal-1-main}`)**: `IsRestartRenewal` encoding
   $S_R = S$ if $S < R$ and $S_R = R + S_R'$ if $R \le S$, with $(S, R) \perp\!\!\!\perp S_R'$ and
   $S_R' \stackrel{d}{=} S_R$.
2. **Conditioned Laplace transform and first two moments (Eqs. `\eqref{rmin-tmin-defn}`,
   `\eqref{LT-genericR}`, `\eqref{first-mom}`, `\eqref{sec-mom}`, `\eqref{mean SR}`,
   `\eqref{second moment Sr}`)**: `laplace_restart_eq`, `integral_restart_eq`, and
   `integral_sq_restart_eq` expressed via `ProbabilityTheory.cond`.
3. **Independent service and restart product-measure formulas (Eq. `\eqref{Pr S R}`)**:
   `prod_prob_min_le_eq`, `prod_prob_lt_eq_integral`, and `prod_prob_lt_eq_setIntegral_Ioi`.
4. **Canonical renewal-series construction**: `restartCycleCount`, `restartTotalTime`, and
   `isRestartRenewal_of_iid`, constructing an explicit solution to `IsRestartRenewal` from an
   i.i.d. sequence of service-restart pairs.

## Main declarations

* `Papers.arxiv_2111_02097.IsRestartRenewal`: renewal equation under service resetting.
* `Papers.arxiv_2111_02097.laplace_restart_eq`: Laplace transform of $S_R$ in terms of
  conditional Laplace transforms on $\{S < R\}$ and $\{R \le S\}$.
* `Papers.arxiv_2111_02097.integral_restart_eq`: mean restarted service time
  $\langle S_R \rangle = \langle \min(S, R) \rangle / \Pr(S < R)$.
* `Papers.arxiv_2111_02097.integral_sq_restart_eq`: second moment $\langle S_R^2 \rangle$ under
  general resetting.
* `Papers.arxiv_2111_02097.prod_prob_min_le_eq`,
  `Papers.arxiv_2111_02097.prod_prob_lt_eq_integral`,
  `Papers.arxiv_2111_02097.prod_prob_lt_eq_setIntegral_Ioi`,
  `Papers.arxiv_2111_02097.prod_cond_snd_map_eq_withDensity`,
  `Papers.arxiv_2111_02097.prod_cond_fst_map_eq_withDensity`: independent product-measure laws
  and conditioned densities (`\eqref{rmin-tmin-PDF}`, `\eqref{Pr S R}`).
* `Papers.arxiv_2111_02097.restartCycleCount`, `Papers.arxiv_2111_02097.restartTotalTime`,
  `Papers.arxiv_2111_02097.isRestartRenewal_of_iid`: i.i.d. renewal-series realization.

## Source correspondence

Corresponds to Section 3 (``, Eqs. `\eqref{renewal-1-main}`–`\eqref{sec-mom}`) and
Appendix A (``, Eqs. `\eqref{LT-genericR}`–`\eqref{Pr S R}`) of
`arXivSubmission.tex` (`arXiv:2111.02097v1`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2111_02097

/-! ### 1. Renewal Equation Under Restart -/

/-- **Renewal equation under restart (Eq. `\eqref{renewal-1-main}`)**: total service time $S_R$
satisfies $S_R = S$ on $\{S < R\}$ and $S_R = R + S_R'$ on $\{R \le S\}$ almost surely, where
$(S, R)$ is independent of $S_R'$ and $S_R'$ has the same law as $S_R$. -/
structure IsRestartRenewal {Ω : Type*} [MeasurableSpace Ω]
    (S R S_R S_R' : Ω → ℝ) (P : Measure Ω) : Prop where
  ae_eq : (fun ω ↦ S_R ω) =ᵐ[P] fun ω ↦ if S ω < R ω then S ω else R ω + S_R' ω
  indep : IndepFun (fun ω ↦ (S ω, R ω)) S_R' P
  ident : IdentDistrib S_R' S_R P P

private lemma probReal_mul_integral_cond {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (A : Set Ω) (f : Ω → ℝ) :
    P.real A * ∫ ω, f ω ∂(P[| A]) = ∫ ω in A, f ω ∂P := by
  by_cases hA : P.real A = 0
  · have hA0 : P A = 0 := (measureReal_eq_zero_iff).mp hA
    simp [hA, Measure.restrict_eq_zero.mpr hA0]
  · rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
      ← measureReal_def, ← mul_assoc, mul_inv_cancel₀ hA, one_mul]

private lemma compl_setOf_lt_eq {Ω : Type*} (S R : Ω → ℝ) :
    ({ω : Ω | S ω < R ω})ᶜ = {ω : Ω | R ω ≤ S ω} := by
  ext ω; simp

private lemma restart_branch_eq_min_add_indicator {Ω : Type*} (S R S_R' : Ω → ℝ) (ω : Ω) :
    (if S ω < R ω then S ω else R ω + S_R' ω) =
      min (S ω) (R ω) + ({ω | R ω ≤ S ω}).indicator S_R' ω := by
  by_cases h : S ω < R ω
  · simp [h, not_le.mpr h, min_eq_left h.le]
  · simp [h, not_lt.mp h]

private lemma restart_branch_sq_eq {Ω : Type*} (S R S_R' : Ω → ℝ) (ω : Ω) :
    (if S ω < R ω then S ω else R ω + S_R' ω) ^ 2 =
      min (S ω) (R ω) ^ 2 + 2 * ({ω | R ω ≤ S ω}).indicator R ω * S_R' ω +
        ({ω | R ω ≤ S ω}).indicator (fun _ ↦ (1 : ℝ)) ω * S_R' ω ^ 2 := by
  by_cases h : S ω < R ω
  · simp [h, not_le.mpr h, min_eq_left h.le]
  · have hle : R ω ≤ S ω := not_lt.mp h
    have hmem : ω ∈ {ω | R ω ≤ S ω} := hle
    simp only [h, ↓reduceIte, min_eq_right hle, Set.indicator_of_mem hmem]
    ring

private lemma integrable_exp_neg_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} (hX : Measurable X) (hnn : 0 ≤ᵐ[P] X)
    {s : ℝ} (hs : 0 ≤ s) : Integrable (fun ω ↦ Real.exp (-(s * X ω))) P := by
  refine Integrable.of_bound
    (Real.measurable_exp.comp (measurable_const.mul hX).neg).aestronglyMeasurable 1 ?_
  filter_upwards [hnn] with ω hω
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs hω))

private lemma indepFun_indicator_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S R S_R' : Ω → ℝ} (hind : IndepFun (fun ω ↦ (S ω, R ω)) S_R' P)
    {g : ℝ × ℝ → ℝ} (hg : Measurable g) {ψ : ℝ → ℝ} (hψ : Measurable ψ) :
    IndepFun (({ω | S ω < R ω})ᶜ.indicator (fun ω ↦ g (S ω, R ω))) (ψ ∘ S_R') P := by
  let φ : ℝ × ℝ → ℝ := ({p : ℝ × ℝ | p.2 ≤ p.1}).indicator g
  have hcomp : φ ∘ (fun ω ↦ (S ω, R ω)) =
      ({ω | S ω < R ω})ᶜ.indicator (fun ω ↦ g (S ω, R ω)) := by
    ext ω; simp [φ, Set.indicator]
  rw [← hcomp]
  exact hind.comp (hg.indicator (measurableSet_le measurable_snd measurable_fst)) hψ

/-! ### 2. Conditioned Laplace Transform and First Two Moments -/

/-- **Laplace transform under general restart (Eq. `\eqref{LT-genericR}`)**: for $s \ge 0$,
$\tilde{S}_R(s) = \frac{\Pr(S < R)\,\mathbb{E}[e^{-s S} \mid S < R]}
{1 - \Pr(R \le S)\,\mathbb{E}[e^{-s R} \mid R \le S]}$. -/
theorem laplace_restart_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S R S_R S_R' : Ω → ℝ}
    (hren : IsRestartRenewal S R S_R S_R' P)
    (hS_nonneg : 0 ≤ᵐ[P] S) (hR_nonneg : 0 ≤ᵐ[P] R) (hSR_nonneg : 0 ≤ᵐ[P] S_R)
    (hS : Measurable S) (hR : Measurable R) (hSR : Measurable S_R) (hSR' : Measurable S_R')
    (hpos : 0 < P.real {ω | S ω < R ω}) {s : ℝ} (hs : 0 ≤ s) :
    ∫ ω, Real.exp (-(s * S_R ω)) ∂P =
      (P.real {ω | S ω < R ω} * ∫ ω, Real.exp (-(s * S ω)) ∂(P[| {ω | S ω < R ω}])) /
        (1 - P.real {ω | R ω ≤ S ω} * ∫ ω, Real.exp (-(s * R ω)) ∂(P[| {ω | R ω ≤ S ω}])) := by
  set A : Set Ω := {ω | S ω < R ω}
  have hA : MeasurableSet A := measurableSet_lt hS hR
  have hAc : Aᶜ = {ω | R ω ≤ S ω} := compl_setOf_lt_eq S R
  let eS : Ω → ℝ := fun ω ↦ Real.exp (-(s * S ω))
  let eR : Ω → ℝ := fun ω ↦ Real.exp (-(s * R ω))
  let eSR : Ω → ℝ := fun ω ↦ Real.exp (-(s * S_R ω))
  let eSR' : Ω → ℝ := fun ω ↦ Real.exp (-(s * S_R' ω))
  have hm_eR : Measurable eR := Real.measurable_exp.comp (measurable_const.mul hR).neg
  have hm_eSR' : Measurable eSR' := Real.measurable_exp.comp (measurable_const.mul hSR').neg
  have hint_eS : Integrable eS P := integrable_exp_neg_mul hS hS_nonneg hs
  have hint_eR : Integrable eR P := integrable_exp_neg_mul hR hR_nonneg hs
  have hint_eSR : Integrable eSR P := integrable_exp_neg_mul hSR hSR_nonneg hs
  have hident_e : IdentDistrib eSR' eSR P P :=
    hren.ident.comp (Real.measurable_exp.comp (measurable_const.mul measurable_id).neg)
  have hint_eSR' : Integrable eSR' P := hident_e.symm.integrable_snd hint_eSR
  have hindep_e : IndepFun (Aᶜ.indicator eR) eSR' P :=
    indepFun_indicator_le hren.indep
      (Real.measurable_exp.comp (measurable_const.mul measurable_snd).neg)
      (Real.measurable_exp.comp (measurable_const.mul measurable_id).neg)
  have hint_ind_eR : Integrable (Aᶜ.indicator eR) P := hint_eR.indicator hA.compl
  have h_ae_exp : eSR =ᵐ[P] fun ω ↦ A.indicator eS ω + (Aᶜ.indicator eR * eSR') ω := by
    filter_upwards [hren.ae_eq] with ω hω
    by_cases h : ω ∈ A
    · have hlt : S ω < R ω := h
      simp [eSR, eS, hω, hlt, h, Set.notMem_compl_iff.mpr h]
    · have hc : ω ∈ Aᶜ := h
      have hnl : ¬ (S ω < R ω) := h
      simp only [eSR, hω, hnl, ↓reduceIte, mul_add, neg_add, Real.exp_add, Pi.mul_apply,
        Set.indicator_of_notMem h, Set.indicator_of_mem hc, zero_add, eR, eSR']
  have h_eq1 : ∫ ω, eSR ω ∂P =
      (∫ ω in A, eS ω ∂P) + (∫ ω in Aᶜ, eR ω ∂P) * ∫ ω, eSR ω ∂P := by
    calc ∫ ω, eSR ω ∂P
        = ∫ ω, A.indicator eS ω + (Aᶜ.indicator eR * eSR') ω ∂P := integral_congr_ae h_ae_exp
      _ = (∫ ω, A.indicator eS ω ∂P) + ∫ ω, (Aᶜ.indicator eR * eSR') ω ∂P :=
        integral_add (hint_eS.indicator hA) (hindep_e.integrable_mul hint_ind_eR hint_eSR')
      _ = (∫ ω in A, eS ω ∂P) + (∫ ω in Aᶜ, eR ω ∂P) * ∫ ω, eSR ω ∂P := by
        rw [integral_indicator hA,
          hindep_e.integral_mul_eq_mul_integral
            hint_ind_eR.aestronglyMeasurable hm_eSR'.aestronglyMeasurable,
          integral_indicator hA.compl, hident_e.integral_eq]
  rw [← probReal_mul_integral_cond P A eS, ← probReal_mul_integral_cond P Aᶜ eR, hAc] at h_eq1
  have hsum : P.real A + P.real {ω | R ω ≤ S ω} = 1 := by
    rw [← hAc, measureReal_add_measureReal_compl hA, probReal_univ]
  have hLR_le : ∫ ω, eR ω ∂(P[| {ω | R ω ≤ S ω}]) ≤ 1 := by
    have hae1 : ∀ᵐ ω ∂(P[| {ω | R ω ≤ S ω}]), eR ω ≤ 1 := by
      filter_upwards [cond_absolutelyContinuous (s := {ω | R ω ≤ S ω}) hR_nonneg] with ω hω
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs hω))
    have hint_c : Integrable eR (P[| {ω | R ω ≤ S ω}]) := by
      refine Integrable.of_bound hm_eR.aestronglyMeasurable 1 ?_
      filter_upwards [hae1] with ω hω
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hω
    calc ∫ ω, eR ω ∂(P[| {ω | R ω ≤ S ω}])
        ≤ ∫ _, (1 : ℝ) ∂(P[| {ω | R ω ≤ S ω}]) :=
          integral_mono_ae hint_c (integrable_const 1) hae1
      _ = (P[| {ω | R ω ≤ S ω}]).real Set.univ := by simp
      _ ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have hden_pos :
      0 < 1 - P.real {ω | R ω ≤ S ω} * ∫ ω, eR ω ∂(P[| {ω | R ω ≤ S ω}]) := by
    have hmul : P.real {ω | R ω ≤ S ω} * ∫ ω, eR ω ∂(P[| {ω | R ω ≤ S ω}]) ≤
        P.real {ω | R ω ≤ S ω} := mul_le_of_le_one_right measureReal_nonneg hLR_le
    linarith
  have hmul_eq :
      (∫ ω, eSR ω ∂P) *
        (1 - P.real {ω | R ω ≤ S ω} * ∫ ω, eR ω ∂(P[| {ω | R ω ≤ S ω}])) =
      P.real A * ∫ ω, eS ω ∂(P[| A]) := by linarith
  exact eq_div_of_mul_eq hden_pos.ne' hmul_eq

/-- **Mean service time under general restart (Eqs. `\eqref{first-mom}`, `\eqref{mean SR}`)**:
$\langle S_R \rangle = \frac{\langle \min(S, R) \rangle}{\Pr(S < R)}$. -/
theorem integral_restart_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S R S_R S_R' : Ω → ℝ}
    (hren : IsRestartRenewal S R S_R S_R' P)
    (hS : Measurable S) (hR : Measurable R) (hSR : Measurable S_R) (hSR' : Measurable S_R')
    (hint_SR : Integrable S_R P)
    (hint_min : Integrable (fun ω ↦ min (S ω) (R ω)) P)
    (hpos : 0 < P.real {ω | S ω < R ω}) :
    ∫ ω, S_R ω ∂P = (∫ ω, min (S ω) (R ω) ∂P) / P.real {ω | S ω < R ω} := by
  set A : Set Ω := {ω | S ω < R ω}
  have hA : MeasurableSet A := measurableSet_lt hS hR
  have hAc : Aᶜ = {ω | R ω ≤ S ω} := compl_setOf_lt_eq S R
  have hint_SR' : Integrable S_R' P := hren.ident.symm.integrable_snd hint_SR
  let indAc : Ω → ℝ := Aᶜ.indicator (fun _ ↦ (1 : ℝ))
  have hm_ind : Measurable indAc := measurable_const.indicator hA.compl
  have hint_ind : Integrable indAc P := (integrable_const (1 : ℝ)).indicator hA.compl
  have hindep_ind : IndepFun indAc S_R' P :=
    indepFun_indicator_le hren.indep measurable_const measurable_id
  have h_ae : S_R =ᵐ[P] (fun ω ↦ min (S ω) (R ω)) + indAc * S_R' := by
    filter_upwards [hren.ae_eq] with ω hω
    simp only [Pi.add_apply, Pi.mul_apply]
    rw [hω, restart_branch_eq_min_add_indicator, ← hAc]
    by_cases h : ω ∈ Aᶜ <;> simp [indAc, h]
  have hident_int : ∫ ω, S_R' ω ∂P = ∫ ω, S_R ω ∂P := by
    change ∫ ω, id (S_R' ω) ∂P = ∫ ω, id (S_R ω) ∂P
    rw [← integral_map hSR'.aemeasurable aestronglyMeasurable_id, hren.ident.map_eq,
      integral_map hSR.aemeasurable aestronglyMeasurable_id]
  have h_eq1 : ∫ ω, S_R ω ∂P =
      (∫ ω, min (S ω) (R ω) ∂P) + P.real Aᶜ * ∫ ω, S_R ω ∂P := by
    calc ∫ ω, S_R ω ∂P
        = ∫ ω, ((fun ω ↦ min (S ω) (R ω)) + indAc * S_R') ω ∂P := integral_congr_ae h_ae
      _ = (∫ ω, min (S ω) (R ω) ∂P) + ∫ ω, (indAc * S_R') ω ∂P :=
        integral_add hint_min (hindep_ind.integrable_mul hint_ind hint_SR')
      _ = (∫ ω, min (S ω) (R ω) ∂P) + P.real Aᶜ * ∫ ω, S_R ω ∂P := by
        rw [hindep_ind.integral_mul_eq_mul_integral hm_ind.aestronglyMeasurable
            hSR'.aestronglyMeasurable,
          integral_indicator hA.compl, setIntegral_const, smul_eq_mul, mul_one, hident_int]
  have hsum : P.real A + P.real Aᶜ = 1 := by
    rw [measureReal_add_measureReal_compl hA, probReal_univ]
  have hmul : (∫ ω, S_R ω ∂P) * P.real A = ∫ ω, min (S ω) (R ω) ∂P := by
    linear_combination h_eq1 + (∫ ω, S_R ω ∂P) * hsum
  exact eq_div_of_mul_eq hpos.ne' hmul

/-- **Second moment of service time under general restart (Eqs. `\eqref{sec-mom}`,
`\eqref{second moment Sr}`)**:
$\langle S_R^2 \rangle = \frac{\langle \min(S, R)^2 \rangle}{\Pr(S < R)} +
\frac{2\,\Pr(R \le S)\,\langle R \mid R \le S \rangle\,\langle \min(S, R) \rangle}
{\Pr(S < R)^2}$. -/
theorem integral_sq_restart_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S R S_R S_R' : Ω → ℝ}
    (hren : IsRestartRenewal S R S_R S_R' P)
    (hS : Measurable S) (hR : Measurable R) (hSR : Measurable S_R) (hSR' : Measurable S_R')
    (hSR2 : MemLp S_R 2 P)
    (hmin2 : MemLp (fun ω ↦ min (S ω) (R ω)) 2 P)
    (hpos : 0 < P.real {ω | S ω < R ω}) :
    ∫ ω, S_R ω ^ 2 ∂P =
      (∫ ω, min (S ω) (R ω) ^ 2 ∂P) / P.real {ω | S ω < R ω} +
        (2 * P.real {ω | R ω ≤ S ω} * (∫ ω, R ω ∂(P[| {ω | R ω ≤ S ω}])) *
          (∫ ω, min (S ω) (R ω) ∂P)) / (P.real {ω | S ω < R ω}) ^ 2 := by
  set A : Set Ω := {ω | S ω < R ω}
  have hA : MeasurableSet A := measurableSet_lt hS hR
  have hAc : Aᶜ = {ω | R ω ≤ S ω} := compl_setOf_lt_eq S R
  have hint_SR : Integrable S_R P := hSR2.integrable one_le_two
  have hint_min : Integrable (fun ω ↦ min (S ω) (R ω)) P := hmin2.integrable one_le_two
  have hint_SR' : Integrable S_R' P := hren.ident.symm.integrable_snd hint_SR
  have hint_SR'2 : Integrable (fun ω ↦ S_R' ω ^ 2) P :=
    (hren.ident.symm.memLp_snd hSR2).integrable_sq
  let indR : Ω → ℝ := Aᶜ.indicator R
  let ind1 : Ω → ℝ := Aᶜ.indicator (fun _ ↦ (1 : ℝ))
  have hm_indR : Measurable indR := hR.indicator hA.compl
  have hm_ind1 : Measurable ind1 := measurable_const.indicator hA.compl
  have hint_indR : Integrable indR P := by
    have heq : indR = Aᶜ.indicator (fun ω ↦ min (S ω) (R ω)) := by
      ext ω
      by_cases hω : ω ∈ Aᶜ
      · have hle : R ω ≤ S ω := by rwa [hAc] at hω
        simp [indR, hω, min_eq_right hle]
      · simp [indR, hω]
    rw [heq]
    exact hint_min.indicator hA.compl
  have hint_ind1 : Integrable ind1 P := (integrable_const (1 : ℝ)).indicator hA.compl
  have hindep_R : IndepFun indR S_R' P :=
    indepFun_indicator_le hren.indep measurable_snd measurable_id
  have hindep_1 : IndepFun ind1 (fun ω ↦ S_R' ω ^ 2) P :=
    indepFun_indicator_le hren.indep measurable_const (measurable_id.pow_const 2)
  have h_ae : (fun ω ↦ S_R ω ^ 2) =ᵐ[P]
      ((fun ω ↦ min (S ω) (R ω) ^ 2) + (2 : ℝ) • (indR * S_R')) +
        ind1 * (fun ω ↦ S_R' ω ^ 2) := by
    filter_upwards [hren.ae_eq] with ω hω
    simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    rw [hω, restart_branch_sq_eq, ← hAc]; ring
  have h_eq1 : ∫ ω, S_R ω ^ 2 ∂P =
      (∫ ω, min (S ω) (R ω) ^ 2 ∂P) +
        2 * ((∫ ω in Aᶜ, R ω ∂P) * ∫ ω, S_R ω ∂P) +
        P.real Aᶜ * ∫ ω, S_R ω ^ 2 ∂P := by
    calc ∫ ω, S_R ω ^ 2 ∂P
        = ∫ ω, (((fun ω ↦ min (S ω) (R ω) ^ 2) + (2 : ℝ) • (indR * S_R')) +
            ind1 * (fun ω ↦ S_R' ω ^ 2)) ω ∂P := integral_congr_ae h_ae
      _ = (∫ ω, ((fun ω ↦ min (S ω) (R ω) ^ 2) + (2 : ℝ) • (indR * S_R')) ω ∂P) +
            ∫ ω, (ind1 * (fun ω ↦ S_R' ω ^ 2)) ω ∂P :=
        integral_add (hmin2.integrable_sq.add
            ((hindep_R.integrable_mul hint_indR hint_SR').smul (2 : ℝ)))
          (hindep_1.integrable_mul hint_ind1 hint_SR'2)
      _ = (∫ ω, min (S ω) (R ω) ^ 2 ∂P) +
            (∫ ω, (2 : ℝ) * (indR ω * S_R' ω) ∂P) +
            ∫ ω, (ind1 * (fun ω ↦ S_R' ω ^ 2)) ω ∂P := by
        congr 1
        exact integral_add hmin2.integrable_sq
          ((hindep_R.integrable_mul hint_indR hint_SR').smul (2 : ℝ))
      _ = (∫ ω, min (S ω) (R ω) ^ 2 ∂P) +
            2 * ((∫ ω in Aᶜ, R ω ∂P) * ∫ ω, S_R ω ∂P) +
            P.real Aᶜ * ∫ ω, S_R ω ^ 2 ∂P := by
        rw [integral_const_mul]
        change ∫ ω, min (S ω) (R ω) ^ 2 ∂P + 2 * ∫ ω, (indR * S_R') ω ∂P +
            ∫ ω, (ind1 * (fun ω ↦ S_R' ω ^ 2)) ω ∂P = _
        rw [hindep_R.integral_mul_eq_mul_integral hm_indR.aestronglyMeasurable
            hSR'.aestronglyMeasurable,
          integral_indicator hA.compl, hren.ident.integral_eq,
          hindep_1.integral_mul_eq_mul_integral hm_ind1.aestronglyMeasurable
            (hSR'.pow_const 2).aestronglyMeasurable,
          integral_indicator hA.compl, setIntegral_const, smul_eq_mul, mul_one,
          hren.ident.sq.integral_eq]
  rw [← probReal_mul_integral_cond P Aᶜ R, hAc,
    integral_restart_eq hren hS hR hSR hSR' hint_SR hint_min hpos] at h_eq1
  have hsum : P.real A + P.real {ω | R ω ≤ S ω} = 1 := by
    rw [← hAc, measureReal_add_measureReal_compl hA, probReal_univ]
  have hmul : (∫ ω, S_R ω ^ 2 ∂P) * P.real A =
      (∫ ω, min (S ω) (R ω) ^ 2 ∂P) +
        2 * (P.real {ω | R ω ≤ S ω} * ∫ ω, R ω ∂(P[| {ω | R ω ≤ S ω}])) *
          ((∫ ω, min (S ω) (R ω) ∂P) / P.real A) := by
    linear_combination h_eq1 + (∫ ω, S_R ω ^ 2 ∂P) * hsum
  rw [eq_div_of_mul_eq hpos.ne' hmul]
  field_simp [hpos.ne']

/-! ### 3. Independent Service and Restart Product-Measure Formulas -/

/-- **Tail distribution of $\min(S, R)$ under independence**: for independent probability laws
$\mu_S, \mu_R$, $\Pr(\min(S, R) \le t) = 1 - q_S(t)\,q_R(t)$. -/
theorem prod_prob_min_le_eq (μS μR : Measure ℝ)
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μR] (t : ℝ) :
    (μS.prod μR).real {p : ℝ × ℝ | min p.1 p.2 ≤ t} =
      1 - survivalFun μS t * survivalFun μR t := by
  have hm : MeasurableSet {p : ℝ × ℝ | min p.1 p.2 ≤ t} :=
    measurableSet_le (measurable_fst.min measurable_snd) measurable_const
  have hcompl : ({p : ℝ × ℝ | min p.1 p.2 ≤ t})ᶜ = Set.Ioi t ×ˢ Set.Ioi t := by
    ext p; simp [not_le]
  have hadd := measureReal_add_measureReal_compl (μ := μS.prod μR) hm
  rw [probReal_univ, hcompl, measureReal_def (s := Set.Ioi t ×ˢ Set.Ioi t), Measure.prod_prod,
    ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
    ← survivalFun_eq_measureReal_Ioi, ← survivalFun_eq_measureReal_Ioi] at hadd
  linarith

/-- **Completion-before-restart probability (Eq. `\eqref{Pr S R}`)**:
$\Pr(S < R) = \int \Pr(S < t)\,\mu_R(\mathrm{d}t)$. -/
theorem prod_prob_lt_eq_integral (μS μR : Measure ℝ)
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μR] :
    (μS.prod μR).real {p : ℝ × ℝ | p.1 < p.2} = ∫ t, μS.real (Set.Iio t) ∂μR := by
  have hm : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
    measurableSet_lt measurable_fst measurable_snd
  rw [measureReal_def, Measure.prod_apply_symm hm]
  have hpre : ∀ t : ℝ, (fun x : ℝ ↦ (x, t)) ⁻¹' {p : ℝ × ℝ | p.1 < p.2} = Set.Iio t := by
    intro t; ext x; simp
  simp_rw [hpre]
  have hmeas : Measurable (fun t : ℝ ↦ μS.real (Set.Iio t)) :=
    Monotone.measurable fun _ _ hab ↦ measureReal_mono (Set.Iio_subset_Iio hab)
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    hmeas.aestronglyMeasurable]
  congr 1
  exact lintegral_congr fun t ↦ (ENNReal.ofReal_toReal (measure_ne_top μS (Set.Iio t))).symm

/-- **Completion-before-restart probability on $(0, \infty)$ (Eq. `\eqref{Pr S R}`)**: when both
service and restart laws are supported on $[0, \infty)$,
$\Pr(S < R) = \int_{(0, \infty)} \Pr(S < t)\,\mu_R(\mathrm{d}t)$. -/
theorem prod_prob_lt_eq_setIntegral_Ioi {μS μR : Measure ℝ}
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μR]
    (hsuppS : μS (Set.Iio 0) = 0) (hsuppR : μR (Set.Iio 0) = 0) :
    (μS.prod μR).real {p : ℝ × ℝ | p.1 < p.2} =
      ∫ t in Set.Ioi (0 : ℝ), μS.real (Set.Iio t) ∂μR := by
  rw [prod_prob_lt_eq_integral]
  have hmeas : Measurable (fun t : ℝ ↦ μS.real (Set.Iio t)) :=
    Monotone.measurable fun _ _ hab ↦ measureReal_mono (Set.Iio_subset_Iio hab)
  have hint : Integrable (fun t : ℝ ↦ μS.real (Set.Iio t)) μR := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 ?_
    filter_upwards with t
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  rw [← integral_add_compl measurableSet_Ioi hint]
  · have hae0 : ∀ᵐ t ∂(μR.restrict (Set.Iic 0)), μS.real (Set.Iio t) = 0 := by
      rw [ae_restrict_iff' measurableSet_Iic]
      have haeR : ∀ᵐ t ∂μR, t ∉ Set.Iio (0 : ℝ) := by
        rw [ae_iff]; convert hsuppR using 2; ext t; simp
      filter_upwards [haeR] with t ht ht_le
      have ht0 : t = 0 := le_antisymm ht_le (not_lt.mp ht)
      subst ht0
      simp [measureReal_def, hsuppS]
    rw [Set.compl_Ioi, integral_eq_zero_of_ae hae0, add_zero]

/-- **Conditioned restart-time density $f_{R_{\min}}$ (Eq. `\eqref{rmin-tmin-PDF}`, first part)**:
when $\mu_S$ is an atomless probability law and $\mu_R$ has density $f_R$ with respect to Lebesgue
measure, the conditioned law of $R_{\min} = \{R \mid R \le S\}$ under $\mu_S \otimes \mu_R$ has
density $f_{R_{\min}}(t) = \frac{f_R(t)\,q_S(t)}{\Pr(R \le S)}$. -/
theorem prod_cond_snd_map_eq_withDensity {μS μR : Measure ℝ}
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μR] [NullSingletonClass μS]
    {fR : ℝ → ℝ} (hfR_meas : Measurable fR) (hfR_nn : ∀ t, 0 ≤ fR t)
    (hμR : μR = volume.withDensity fun t ↦ ENNReal.ofReal (fR t))
    (hpos : 0 < (μS.prod μR).real {p : ℝ × ℝ | p.2 ≤ p.1}) :
    (((μS.prod μR)[| {p : ℝ × ℝ | p.2 ≤ p.1}]).map Prod.snd) =
      volume.withDensity fun t ↦ ENNReal.ofReal
        (fR t * survivalFun μS t / (μS.prod μR).real {p : ℝ × ℝ | p.2 ≤ p.1}) := by
  let E : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1}
  have hE : MeasurableSet E := measurableSet_le measurable_snd measurable_fst
  change 0 < (μS.prod μR).real E at hpos
  set pE : ℝ := (μS.prod μR).real E
  ext s hs
  rw [Measure.map_apply measurable_snd hs, ProbabilityTheory.cond_apply hE,
    withDensity_apply _ hs]
  have hint_prod :
      (μS.prod μR) (E ∩ Prod.snd ⁻¹' s) =
        ∫⁻ t in s, ENNReal.ofReal (survivalFun μS t) ∂μR := by
    rw [Measure.prod_apply_symm (hE.inter (hs.preimage measurable_snd)),
      ← lintegral_indicator hs]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht : t ∈ s
    · have hpre : (fun x : ℝ ↦ (x, t)) ⁻¹' (E ∩ Prod.snd ⁻¹' s) = Set.Ici t := by
        ext x; simp [E, ht]
      have hIci : Set.Ici t = Set.Ioi t ∪ {t} := by
        ext x; simp [le_iff_lt_or_eq, or_comm]
      have hdisj : Disjoint (Set.Ioi t) {t} := Set.disjoint_singleton_right.mpr (lt_irrefl t)
      rw [hpre, Set.indicator_of_mem ht, hIci, measure_union hdisj (measurableSet_singleton t),
        measure_singleton t, add_zero, survivalFun_eq_measureReal_Ioi, measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top μS _)]
    · have hpre : (fun x : ℝ ↦ (x, t)) ⁻¹' (E ∩ Prod.snd ⁻¹' s) = ∅ := by
        ext x; simp [E, ht]
      rw [hpre, Set.indicator_of_notMem ht, measure_empty]
  have hprob_eq : ((μS.prod μR) E)⁻¹ = ENNReal.ofReal (pE⁻¹) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top (μS.prod μR) E), ← measureReal_def,
      ENNReal.ofReal_inv_of_pos hpos]
  have hdens :
      ∫⁻ t in s, ENNReal.ofReal (survivalFun μS t) ∂μR =
        ∫⁻ t in s, ENNReal.ofReal (fR t) * ENNReal.ofReal (survivalFun μS t) := by
    rw [hμR, setLIntegral_withDensity_eq_setLIntegral_mul volume
      hfR_meas.ennreal_ofReal (measurable_survivalFun μS).ennreal_ofReal hs]
    rfl
  rw [hint_prod, hprob_eq, hdens, ← lintegral_const_mul' _ _ ENNReal.ofReal_lt_top.ne]
  refine setLIntegral_congr_fun hs fun t _ ↦ ?_
  rw [← ENNReal.ofReal_mul (hfR_nn t),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), div_eq_mul_inv, mul_comm (pE⁻¹)]

/-- **Conditioned service-time density $f_{S_{\min}}$ (Eq. `\eqref{rmin-tmin-PDF}`, second part)**:
when $\mu_R$ is a probability law and $\mu_S$ has density $f_S$ with respect to Lebesgue measure,
the conditioned law of $S_{\min} = \{S \mid S < R\}$ under $\mu_S \otimes \mu_R$ has density
$f_{S_{\min}}(t) = \frac{f_S(t)\,q_R(t)}{\Pr(S < R)}$. -/
theorem prod_cond_fst_map_eq_withDensity {μS μR : Measure ℝ}
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μR]
    {fS : ℝ → ℝ} (hfS_meas : Measurable fS) (hfS_nn : ∀ t, 0 ≤ fS t)
    (hμS : μS = volume.withDensity fun t ↦ ENNReal.ofReal (fS t))
    (hpos : 0 < (μS.prod μR).real {p : ℝ × ℝ | p.1 < p.2}) :
    (((μS.prod μR)[| {p : ℝ × ℝ | p.1 < p.2}]).map Prod.fst) =
      volume.withDensity fun t ↦ ENNReal.ofReal
        (fS t * survivalFun μR t / (μS.prod μR).real {p : ℝ × ℝ | p.1 < p.2}) := by
  let E : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < p.2}
  have hE : MeasurableSet E := measurableSet_lt measurable_fst measurable_snd
  change 0 < (μS.prod μR).real E at hpos
  set pE : ℝ := (μS.prod μR).real E
  ext s hs
  rw [Measure.map_apply measurable_fst hs, ProbabilityTheory.cond_apply hE,
    withDensity_apply _ hs]
  have hint_prod :
      (μS.prod μR) (E ∩ Prod.fst ⁻¹' s) =
        ∫⁻ t in s, ENNReal.ofReal (survivalFun μR t) ∂μS := by
    rw [Measure.prod_apply (hE.inter (hs.preimage measurable_fst)),
      ← lintegral_indicator hs]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht : t ∈ s
    · have hpre : (fun y : ℝ ↦ (t, y)) ⁻¹' (E ∩ Prod.fst ⁻¹' s) = Set.Ioi t := by
        ext y; simp [E, ht]
      rw [hpre, Set.indicator_of_mem ht, survivalFun_eq_measureReal_Ioi, measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top μR _)]
    · have hpre : (fun y : ℝ ↦ (t, y)) ⁻¹' (E ∩ Prod.fst ⁻¹' s) = ∅ := by
        ext y; simp [E, ht]
      rw [hpre, Set.indicator_of_notMem ht, measure_empty]
  have hprob_eq : ((μS.prod μR) E)⁻¹ = ENNReal.ofReal (pE⁻¹) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top (μS.prod μR) E), ← measureReal_def,
      ENNReal.ofReal_inv_of_pos hpos]
  have hdens :
      ∫⁻ t in s, ENNReal.ofReal (survivalFun μR t) ∂μS =
        ∫⁻ t in s, ENNReal.ofReal (fS t) * ENNReal.ofReal (survivalFun μR t) := by
    rw [hμS, setLIntegral_withDensity_eq_setLIntegral_mul volume
      hfS_meas.ennreal_ofReal (measurable_survivalFun μR).ennreal_ofReal hs]
    rfl
  rw [hint_prod, hprob_eq, hdens, ← lintegral_const_mul' _ _ ENNReal.ofReal_lt_top.ne]
  refine setLIntegral_congr_fun hs fun t _ ↦ ?_
  rw [← ENNReal.ofReal_mul (hfS_nn t),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), div_eq_mul_inv, mul_comm (pE⁻¹)]

/-! ### 4. Canonical Renewal-Series Construction -/

/-- Index of the first cycle $k \ge 0$ in which service completes before restart ($S_k < R_k$). -/
@[expose] def restartCycleCount {Ω : Type*} (S R : ℕ → Ω → ℝ) (ω : Ω) : ℕ :=
  sInf {k : ℕ | S k ω < R k ω}

/-- Definitional unfolding of `restartCycleCount`. -/
lemma restartCycleCount_def {Ω : Type*} (S R : ℕ → Ω → ℝ) :
    restartCycleCount S R = fun ω ↦ sInf {k : ℕ | S k ω < R k ω} := rfl

/-- Total elapsed time $\sum_{k=0}^{N} \min(S_k, R_k)$ up to and including the first cycle $N$
where service completes before restart. -/
@[expose] def restartTotalTime {Ω : Type*} (S R : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range (restartCycleCount S R ω + 1), min (S k ω) (R k ω)

/-- Definitional unfolding of `restartTotalTime`. -/
lemma restartTotalTime_def {Ω : Type*} (S R : ℕ → Ω → ℝ) :
    restartTotalTime S R =
      fun ω ↦ ∑ k ∈ Finset.range (restartCycleCount S R ω + 1), min (S k ω) (R k ω) := rfl

private def seqCycleCount (y : ℕ → ℝ × ℝ) : ℕ :=
  sInf {k : ℕ | (y k).1 < (y k).2}

private def seqTotalTime (y : ℕ → ℝ × ℝ) : ℝ :=
  ∑ k ∈ Finset.range (seqCycleCount y + 1), min (y k).1 (y k).2

private lemma measurable_seqCycleCount : Measurable seqCycleCount := by
  intro s _
  rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
  refine MeasurableSet.biUnion (Set.to_countable s) fun n _ ↦ ?_
  have h_eval : ∀ k : ℕ, Measurable (fun y : ℕ → ℝ × ℝ ↦ y k) := fun k ↦ measurable_pi_apply k
  have h_lt : ∀ k : ℕ, MeasurableSet {y : ℕ → ℝ × ℝ | (y k).1 < (y k).2} := fun k ↦
    measurableSet_lt (measurable_fst.comp (h_eval k)) (measurable_snd.comp (h_eval k))
  cases n with
  | zero =>
    have heq : seqCycleCount ⁻¹' {0} =
        {y : ℕ → ℝ × ℝ | (y 0).1 < (y 0).2} ∪
          ⋂ k : ℕ, {y : ℕ → ℝ × ℝ | ¬ ((y k).1 < (y k).2)} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff, seqCycleCount, Nat.sInf_eq_zero,
        Set.mem_ofPred_eq, Set.eq_empty_iff_forall_notMem, Set.mem_union, Set.mem_iInter]
    rw [heq]; exact (h_lt 0).union (.iInter fun k ↦ (h_lt k).compl)
  | succ m =>
    have heq : seqCycleCount ⁻¹' {m + 1} =
        (⋂ k ∈ Finset.range (m + 1), {y : ℕ → ℝ × ℝ | ¬ ((y k).1 < (y k).2)}) ∩
          {y : ℕ → ℝ × ℝ | (y (m + 1)).1 < (y (m + 1)).2} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff, seqCycleCount, Set.mem_inter_iff,
        Set.mem_iInter, Finset.mem_range, Set.mem_ofPred_eq]
      refine ⟨fun h ↦ ?_, fun ⟨hprev, hsucc⟩ ↦ le_antisymm (Nat.sInf_le hsucc)
        (le_csInf ⟨m + 1, hsucc⟩ fun k hk ↦ by_contra fun hlt ↦ hprev k (Nat.lt_of_not_ge hlt) hk)⟩
      have hne : {k : ℕ | (y k).1 < (y k).2}.Nonempty :=
        by_contra fun hemp ↦ by rw [Set.not_nonempty_iff_eq_empty] at hemp; simp [hemp] at h
      have hmem : m + 1 ∈ {k : ℕ | (y k).1 < (y k).2} := h ▸ Nat.sInf_mem hne
      refine ⟨fun k hk hlt ↦ ?_, hmem⟩
      have hmemk : k ∈ {k : ℕ | (y k).1 < (y k).2} := hlt
      have hle := Nat.sInf_le hmemk
      omega
    rw [heq]
    exact (Finset.measurableSet_biInter _ fun k _ ↦ (h_lt k).compl).inter (h_lt (m + 1))

private lemma measurable_seqTotalTime : Measurable seqTotalTime := by
  have h_eval : ∀ k : ℕ, Measurable (fun y : ℕ → ℝ × ℝ ↦ y k) := fun k ↦ measurable_pi_apply k
  have hstep : ∀ n : ℕ, Measurable (fun y : ℕ → ℝ × ℝ ↦
      ∑ k ∈ Finset.range (n + 1), min (y k).1 (y k).2) := fun n ↦
    Finset.measurable_fun_sum _ fun k _ ↦
      (measurable_fst.comp (h_eval k)).min (measurable_snd.comp (h_eval k))
  have heq : seqTotalTime = fun y ↦
      ∑' n : ℕ, ({y' | seqCycleCount y' = n}).indicator
        (fun y' ↦ ∑ k ∈ Finset.range (n + 1), min (y' k).1 (y' k).2) y := by
    ext y
    rw [tsum_eq_single (seqCycleCount y)]
    · simp [seqTotalTime]
    · intro n hn; simp [Set.indicator, Ne.symm hn]
  rw [heq]
  exact Measurable.tsum fun n ↦
    (hstep n).indicator (measurable_seqCycleCount (measurableSet_singleton n))

private lemma identDistrib_shift_seq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ × ℝ}
    (hX_meas : ∀ k, Measurable (X k))
    (hX_indep : iIndepFun X P)
    (hX_ident : ∀ k, IdentDistrib (X k) (X 0) P P) :
    IdentDistrib (fun ω k ↦ X (k + 1) ω) (fun ω k ↦ X k ω) P P := by
  let Y : Ω → ℕ → ℝ × ℝ := fun ω k ↦ X k ω
  let Z : Ω → ℕ → ℝ × ℝ := fun ω k ↦ X (k + 1) ω
  have hmY : Measurable Y := Measurable.of_eval hX_meas
  have hmZ : Measurable Z := Measurable.of_eval fun k ↦ hX_meas (k + 1)
  refine ⟨hmZ.aemeasurable, hmY.aemeasurable, ?_⟩
  let C : Set (Set (ℕ → ℝ × ℝ)) :=
    {A | ∃ (s : Finset ℕ) (E : ℕ → Set (ℝ × ℝ)),
      (∀ i ∈ s, MeasurableSet (E i)) ∧ A = (s : Set ℕ).pi E}
  have hpi : IsPiSystem C := by
    rintro _ ⟨s₁, E₁, hE₁, rfl⟩ _ ⟨s₂, E₂, hE₂, rfl⟩ _
    classical
    refine ⟨s₁ ∪ s₂, fun i ↦ (if i ∈ s₁ then E₁ i else Set.univ) ∩
      (if i ∈ s₂ then E₂ i else Set.univ), fun i _ ↦ ?_, ?_⟩
    · refine MeasurableSet.inter ?_ ?_ <;> split_ifs with h1 <;> simp [hE₁, hE₂, h1]
    · ext y
      simp only [Set.mem_inter_iff, Set.mem_pi, Finset.mem_coe, Finset.mem_union]
      refine ⟨fun ⟨hy1, hy2⟩ i _ ↦ ⟨?_, ?_⟩, fun hy ↦ ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩⟩
      · split_ifs with hi <;> simp [hy1, hi]
      · split_ifs with hi <;> simp [hy2, hi]
      · simpa [hi] using (hy i (Or.inl hi)).1
      · simpa [hi] using (hy i (Or.inr hi)).2
  have hgen : (MeasurableSpace.pi : MeasurableSpace (ℕ → ℝ × ℝ)) =
      MeasurableSpace.generateFrom C := by
    refine le_antisymm (iSup_le fun i A ⟨B, hB, hAB⟩ ↦ ?_)
      (MeasurableSpace.generateFrom_le fun _ hx ↦ by
        rcases hx with ⟨s, E, hE, rfl⟩
        exact MeasurableSet.pi s.countable_toSet fun i hi ↦ hE i hi)
    rw [← hAB]
    exact MeasurableSpace.measurableSet_generateFrom ⟨{i}, fun _ ↦ B, fun _ _ ↦ hB, by ext y; simp⟩
  refine MeasureTheory.ext_of_generate_finite C hgen hpi ?_ (by simp)
  rintro _ ⟨s, E, hE, rfl⟩
  rw [Measure.map_apply hmZ (MeasurableSet.pi s.countable_toSet fun i hi ↦ hE i hi),
    Measure.map_apply hmY (MeasurableSet.pi s.countable_toSet fun i hi ↦ hE i hi),
    show Z ⁻¹' ((s : Set ℕ).pi E) = ⋂ i ∈ s, X (i + 1) ⁻¹' E i by ext ω; simp [Z],
    show Y ⁻¹' ((s : Set ℕ).pi E) = ⋂ i ∈ s, X i ⁻¹' E i by ext ω; simp [Y],
    (hX_indep.precomp Nat.succ_injective).meas_biInter fun i hi ↦ ⟨E i, hE i hi, rfl⟩,
    hX_indep.meas_biInter fun i hi ↦ ⟨E i, hE i hi, rfl⟩]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [(hX_ident (i + 1)).measure_mem_eq (hE i hi), (hX_ident i).measure_mem_eq (hE i hi)]

/-- **Canonical renewal-series realization of `IsRestartRenewal`**: for an i.i.d. sequence
$X_k = (S_k, R_k)$ with $\Pr(S_0 < R_0) > 0$, the total service time
$S_R = \sum_{k=0}^{N} \min(S_k, R_k)$ (where $N = \inf\{k \ge 0 : S_k < R_k\}$) and its
one-step shift $S_R'$ satisfy `IsRestartRenewal (S 0) (R 0) S_R S_R' P`. -/
theorem isRestartRenewal_of_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ × ℝ}
    (hX_meas : ∀ k, Measurable (X k))
    (hX_indep : iIndepFun X P)
    (hX_ident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hpos : 0 < P.real {ω | (X 0 ω).1 < (X 0 ω).2}) :
    IsRestartRenewal
      (fun ω ↦ (X 0 ω).1)
      (fun ω ↦ (X 0 ω).2)
      (restartTotalTime (fun k ω ↦ (X k ω).1) (fun k ω ↦ (X k ω).2))
      (restartTotalTime (fun k ω ↦ (X (k + 1) ω).1) (fun k ω ↦ (X (k + 1) ω).2))
      P := by
  let S : ℕ → Ω → ℝ := fun k ω ↦ (X k ω).1
  let R : ℕ → Ω → ℝ := fun k ω ↦ (X k ω).2
  let S_R : Ω → ℝ := restartTotalTime S R
  let S_R' : Ω → ℝ := restartTotalTime (fun k ↦ S (k + 1)) (fun k ↦ R (k + 1))
  change IsRestartRenewal (S 0) (R 0) S_R S_R' P
  have hae_fin : ∀ᵐ ω ∂P, ∃ k : ℕ, S k ω < R k ω := by
    rw [ae_iff]
    let B : ℕ → Set Ω := fun k ↦ {ω | R k ω ≤ S k ω}
    have hB_meas : ∀ k, MeasurableSet (B k) := fun k ↦
      measurableSet_le (measurable_snd.comp (hX_meas k)) (measurable_fst.comp (hX_meas k))
    rw [show {ω | ¬ ∃ k : ℕ, S k ω < R k ω} = ⋂ k : ℕ, B k by ext ω; simp [B]]
    have hB0_lt : P (B 0) < 1 := by
      have hadd_real : P.real (B 0) + P.real (B 0)ᶜ = 1 := by
        rw [measureReal_add_measureReal_compl (hB_meas 0), probReal_univ]
      rw [show (B 0)ᶜ = {ω | (X 0 ω).1 < (X 0 ω).2} by ext ω; simp [B, S, R]] at hadd_real
      exact (ENNReal.toReal_lt_toReal (measure_ne_top P (B 0)) ENNReal.one_ne_top).mp
        (by simpa [measureReal_def] using show P.real (B 0) < 1 by linarith)
    refine le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hB0_lt) (Eventually.of_forall fun n ↦ ?_))
      zero_le
    calc P (⋂ k : ℕ, B k) ≤ P (⋂ k ∈ Finset.range n, B k) :=
          measure_mono (Set.subset_iInter fun k ↦ Set.subset_iInter fun _ ↦ Set.iInter_subset B k)
      _ = ∏ k ∈ Finset.range n, P (B k) := hX_indep.meas_biInter fun k _ ↦
          ⟨{p : ℝ × ℝ | p.2 ≤ p.1}, measurableSet_le measurable_snd measurable_fst, rfl⟩
      _ = ∏ _ ∈ Finset.range n, P (B 0) := Finset.prod_congr rfl fun k _ ↦
          (hX_ident k).measure_mem_eq (measurableSet_le measurable_snd measurable_fst)
      _ = P (B 0) ^ n := by simp
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hae_fin] with ω ⟨k₀, hk₀⟩
    by_cases h0 : S 0 ω < R 0 ω
    · have hmem0 : 0 ∈ {k : ℕ | S k ω < R k ω} := h0
      simp only [S_R, restartTotalTime, restartCycleCount, Nat.sInf_eq_zero.mpr (Or.inl hmem0),
        zero_add, Finset.range_one, Finset.sum_singleton, h0, ↓reduceIte, inf_eq_left]
      exact h0.le
    · obtain ⟨m₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
        (Nat.pos_of_ne_zero fun h ↦ h0 (h ▸ hk₀)).ne'
      have hmem_m0 : m₀ ∈ {m : ℕ | S (m + 1) ω < R (m + 1) ω} := hk₀
      have hmem_m0' : m₀ + 1 ∈ {k : ℕ | S k ω < R k ω} := hk₀
      have hN_succ : restartCycleCount S R ω =
          restartCycleCount (fun k ↦ S (k + 1)) (fun k ↦ R (k + 1)) ω + 1 := by
        refine le_antisymm (Nat.sInf_le (Nat.sInf_mem ⟨m₀, hmem_m0⟩)) ?_
        have hmem := Nat.sInf_mem ⟨m₀ + 1, hmem_m0'⟩
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero
          (Nat.pos_of_ne_zero fun h ↦ h0 (h ▸ hmem)).ne'
        dsimp only [restartCycleCount]
        rw [hm] at hmem ⊢
        exact Nat.succ_le_succ (Nat.sInf_le hmem)
      simp only [h0, ↓reduceIte, S_R, S_R', restartTotalTime, hN_succ]
      rw [Finset.sum_range_succ', min_eq_right (not_lt.mp h0), add_comm]
  · have hind := hX_indep.indepFun_set ({0} : Set ℕ) (Set.Ioi 0) (by simp) hX_meas
    let π0 : (({0} : Set ℕ) → ℝ × ℝ) → ℝ × ℝ := fun g ↦ g ⟨0, rfl⟩
    let π_tail : ((Set.Ioi (0 : ℕ)) → ℝ × ℝ) → (ℕ → ℝ × ℝ) :=
      fun g k ↦ g ⟨k + 1, Nat.succ_pos k⟩
    have hcomp2 : (seqTotalTime ∘ π_tail) ∘ (fun ω (i : Set.Ioi (0 : ℕ)) ↦ X i ω) = S_R' := by
      ext ω; simp [S_R', restartTotalTime, restartCycleCount, seqTotalTime, seqCycleCount, π_tail,
        S, R]
    rw [show (fun ω ↦ (S 0 ω, R 0 ω)) = π0 ∘ (fun ω (i : ({0} : Set ℕ)) ↦ X i ω) from rfl,
      ← hcomp2]
    exact hind.comp (measurable_pi_apply _)
      (measurable_seqTotalTime.comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _))
  · have hcomp1 : seqTotalTime ∘ (fun ω k ↦ X (k + 1) ω) = S_R' := by
      ext ω; simp [S_R', restartTotalTime, restartCycleCount, seqTotalTime, seqCycleCount, S, R]
    have hcomp2 : seqTotalTime ∘ (fun ω k ↦ X k ω) = S_R := by
      ext ω; simp [S_R, restartTotalTime, restartCycleCount, seqTotalTime, seqCycleCount, S, R]
    rw [← hcomp1, ← hcomp2]
    exact (identDistrib_shift_seq hX_meas hX_indep hX_ident).comp measurable_seqTotalTime

end Papers.arxiv_2111_02097
