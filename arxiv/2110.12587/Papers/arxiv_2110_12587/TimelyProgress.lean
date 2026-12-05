module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saswata Paul, Stacy Patterson, Carlos
   Varela, "Formal Guarantees of Timely Progress for Distributed Knowledge Propagation",
   arXiv:2110.12587, https://arxiv.org/abs/2110.12587, DOI: https://doi.org/10.4204/EPTCS.348.5.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import PaperLib.Probability.Queueing.ErlangLeadTime
public import Papers.arxiv_2110_12587.KnowledgeAndTAP
public import Papers.arxiv_2110_12587.MTRDelay
public import Papers.arxiv_2110_12587.MM1Processing

import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
import TauCeti.Probability.Distributions.Gamma.Cdf
import TauCeti.Probability.Distributions.Gamma.Sum

/-!
# Erlang Delay Distributions and Probabilistic Timely Progress Guarantees for TAP

Formalization of Section 3 (``, Eq.~\ref{e0} and Eq.~\ref{en1}–Eq.~\ref{en10},
lines 552–556 and 675–726) of Saswata Paul, Stacy Patterson, and Carlos Varela, *Formal Guarantees
of Timely Progress for Distributed Knowledge Propagation* (`arXiv:2110.12587`, DOI
`10.4204/EPTCS.348.5`):

1. **Worst-case total time and event-bound chain (Eq.~\ref{e0}, Eq.~\ref{en1}–Eq.~\ref{en6})**:
   defines total transmission delay $T_D = \sum_m T_{D_m}$, total processing delay
   $T_P = \sum_m T_{P_m}$, and worst-case propagation time $T_S = T_D + T_P$, proving the
   pointwise implication Eq.~\ref{en2}, probability monotonicity Eq.~\ref{en3}, joint-event lower
   bound Eq.~\ref{en4}, independent product rule Eq.~\ref{en5}, and factored bound Eq.~\ref{en6}.
2. **Erlang distribution and closed-form CDF (Eq.~\ref{en7}–Eq.~\ref{en9})**: defines
   `erlangCDF k r t := cdf (gammaMeasure (k : ℝ) r) t`, connects it to
   `ProbabilityTheory.erlangSurvival` and the explicit finite-sum formula
   $F_{\mathrm{Er}}(t, k, \lambda) = 1 - \sum_{n=0}^{k-1} \frac{1}{n!} e^{-\lambda t}
   (\lambda t)^n$ for $t \ge 0$ (`Eq.~\ref{en7}`), proves that sums of $N_M$ i.i.d. exponential
   random variables follow $\mathrm{Erlang}(N_M, \lambda)$, and establishes Eq.~\ref{en8} and
   Eq.~\ref{en9}.
3. **Timely progress guarantee for TAP (Eq.~\ref{en10})**: proves the probabilistic upper bound
   $$P(T_S \le x + y) \ge F_{\mathrm{Er}}(x, N_M, \lambda_{D_m}) \cdot
     F_{\mathrm{Er}}(y, N_M, \lambda_{P_m})$$
   with $N_M = 4 \times R$, $\lambda_{D_m} = \lambda_{\mathrm{MTR}} M$, and
   $\lambda_{P_m} = \mu_s - \lambda_a$, both directly on i.i.d. exponential message delays and
   end-to-end from the microscopic TAP + MTR + M/M/1 models of Sections 2, 3.1, and 3.2, together
   with asymptotic convergence of the bound to `1` as $x, y \to \infty$.

## Main definitions

- `Papers.arxiv_2110_12587.totalTransmissionDelay`,
  `Papers.arxiv_2110_12587.totalProcessingDelay`,
  `Papers.arxiv_2110_12587.worstCaseProgressTime`: Eq.~\ref{e0} and Eq.~\ref{en1}.
- `Papers.arxiv_2110_12587.erlangCDF`: genuine CDF of $\mathrm{Erlang}(k, \lambda)$.

## Main results

- `Papers.arxiv_2110_12587.eq_en2_sum_le_of_le_and_le`,
  `Papers.arxiv_2110_12587.eq_en3_prob_mono`,
  `Papers.arxiv_2110_12587.eq_en4_prob_sum_le_ge_inter`,
  `Papers.arxiv_2110_12587.eq_en5_prob_inter_eq_mul_of_indepFun`,
  `Papers.arxiv_2110_12587.eq_en6_prob_sum_le_ge_mul`: Eq.~\ref{en2}–Eq.~\ref{en6}.
- `Papers.arxiv_2110_12587.erlangCDF_eq_sum_of_nonneg`: Eq.~\ref{en7}.
- `Papers.arxiv_2110_12587.eq_en8_totalTransmissionDelay_prob_le`,
  `Papers.arxiv_2110_12587.eq_en9_totalProcessingDelay_prob_le`: Eq.~\ref{en8} and Eq.~\ref{en9}.
- `Papers.arxiv_2110_12587.tap_timely_progress_bound`,
  `Papers.arxiv_2110_12587.tap_timely_progress_bound_of_nonneg`,
  `Papers.arxiv_2110_12587.tap_timely_progress_bound_from_microscopic_model`,
  `Papers.arxiv_2110_12587.tap_timely_progress_bound_of_complete_state`: Eq.~\ref{en10}.
-/

public section

noncomputable section

universe u v w

namespace Papers.arxiv_2110_12587

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped Nat Topology

/-! ### 1. Worst-Case Total Time and Probability Bounds (Eq.~\ref{e0}, Eq.~\ref{en1}–\ref{en6}) -/

section EventBounds

/-- **Eq.~\ref{en1} (left, `main.tex`, line 679)**: total worst-case message transmission delay
$T_D = \sum_{m} T_{D_m}$ across a finite message index set `ι`. -/
def totalTransmissionDelay {Ω : Type u} {ι : Type v} [Fintype ι]
    (TD : ι → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ m : ι, TD m ω

/-- **Eq.~\ref{en1} (right, `main.tex`, line 679)**: total worst-case message processing delay
$T_P = \sum_{m} T_{P_m}$ across a finite message index set `ι`. -/
def totalProcessingDelay {Ω : Type u} {ι : Type v} [Fintype ι]
    (TP : ι → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ m : ι, TP m ω

/-- **Eq.~\ref{e0} (`main.tex`, lines 554–556)**: worst-case total time for successful propagation
$T_S = \sum_m T_{D_m} + \sum_m T_{P_m} = T_D + T_P$. -/
def worstCaseProgressTime {Ω : Type u} {ι : Type v} [Fintype ι]
    (TD TP : ι → Ω → ℝ) (ω : Ω) : ℝ :=
  totalTransmissionDelay TD ω + totalProcessingDelay TP ω

/-- **Eq.~\ref{en2} (`main.tex`, lines 682–684)**: for any two real numbers `x` and `y` and any
sample point `ω`,
`(totalTransmissionDelay TD ω ≤ x ∧ totalProcessingDelay TP ω ≤ y) →
worstCaseProgressTime TD TP ω ≤ x + y`. -/
theorem eq_en2_sum_le_of_le_and_le {Ω : Type u} {ι : Type v} [Fintype ι]
    (TD TP : ι → Ω → ℝ) (ω : Ω) {x y : ℝ}
    (h : totalTransmissionDelay TD ω ≤ x ∧ totalProcessingDelay TP ω ≤ y) :
    worstCaseProgressTime TD TP ω ≤ x + y :=
  add_le_add h.1 h.2

/-- **Eq.~\ref{en3} (`main.tex`, lines 686–688)**: monotonicity of real probability under event
implication (`A ⊆ B → P(A) ≤ P(B)`). -/
theorem eq_en3_prob_mono {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {A B : Set Ω} (hAB : A ⊆ B) :
    P.real A ≤ P.real B :=
  measureReal_mono hAB

/-- **Eq.~\ref{en4} (`main.tex`, lines 690–692)**: for any real `x, y`,
$P(T_S \le x + y) \ge P(T_D \le x \land T_P \le y)$. -/
theorem eq_en4_prob_sum_le_ge_inter {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (TD TP : Ω → ℝ) (x y : ℝ) :
    P.real {ω | TD ω ≤ x ∧ TP ω ≤ y} ≤ P.real {ω | TD ω + TP ω ≤ x + y} :=
  eq_en3_prob_mono fun _ h ↦ add_le_add h.1 h.2

/-- **Eq.~\ref{en5} (`main.tex`, lines 694–696)**: product rule for independent total delays `TD`
and `TP`, yielding $P(T_D \le x \land T_P \le y) = P(T_D \le x) \cdot P(T_P \le y)$. -/
theorem eq_en5_prob_inter_eq_mul_of_indepFun {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    {TD TP : Ω → ℝ} (hindep : IndepFun TD TP P) (x y : ℝ) :
    P.real {ω | TD ω ≤ x ∧ TP ω ≤ y} = P.real {ω | TD ω ≤ x} * P.real {ω | TP ω ≤ y} := by
  have hinter : {ω | TD ω ≤ x ∧ TP ω ≤ y} = (TD ⁻¹' Iic x) ∩ (TP ⁻¹' Iic y) := rfl
  rw [hinter, measureReal_def,
    hindep.measure_inter_preimage_eq_mul (Iic x) (Iic y) measurableSet_Iic measurableSet_Iic,
    ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
  rfl

/-- **Eq.~\ref{en6} (`main.tex`, lines 698–700)**: combining Eq.~\ref{en4} and Eq.~\ref{en5},
independent total delays `TD` and `TP` satisfy
$P(T_D + T_P \le x + y) \ge P(T_D \le x) \cdot P(T_P \le y)$ for all real `x, y`. -/
theorem eq_en6_prob_sum_le_ge_mul {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {TD TP : Ω → ℝ} (hindep : IndepFun TD TP P) (x y : ℝ) :
    P.real {ω | TD ω ≤ x} * P.real {ω | TP ω ≤ y} ≤ P.real {ω | TD ω + TP ω ≤ x + y} := by
  rw [← eq_en5_prob_inter_eq_mul_of_indepFun hindep x y]
  exact eq_en4_prob_sum_le_ge_inter TD TP x y

/-- Family-to-sum independence bridge: if the family of transmission delays `(TD m)` is independent
of the family of processing delays `(TP m)`, then their finite sums `totalTransmissionDelay TD`
and `totalProcessingDelay TP` are independent. -/
theorem indepFun_totalDelays_of_indepFun_families {Ω : Type u} {ι : Type v}
    [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} {TD TP : ι → Ω → ℝ}
    (hindep : IndepFun (fun ω m ↦ TD m ω) (fun ω m ↦ TP m ω) P) :
    IndepFun (totalTransmissionDelay TD) (totalProcessingDelay TP) P := by
  have hsum_meas : Measurable (fun f : ι → ℝ ↦ ∑ m : ι, f m) :=
    Finset.measurable_sum Finset.univ fun m _ ↦ measurable_pi_apply m
  exact hindep.comp hsum_meas hsum_meas

end EventBounds

/-! ### 2. Erlang Distribution, Closed-Form CDF, and Sums (Eq.~\ref{en7}–\ref{en9}) -/

section ErlangDistribution

/-- Genuine cumulative distribution function $F_{\mathrm{Er}}(t, k, \lambda)$ of the
$\mathrm{Erlang}(k, \lambda)$ distribution (`gammaMeasure (k : ℝ) r`) on all of $\mathbb{R}$. -/
def erlangCDF (k : ℕ) (r t : ℝ) : ℝ :=
  cdf (gammaMeasure (k : ℝ) r) t

/-- Connection between `erlangCDF` and `ProbabilityTheory.erlangSurvival`:
$F_{\mathrm{Er}}(t, n + 1, r) = 1 - \overline{F}_n(r, t)$. -/
theorem erlangCDF_succ_eq_one_sub_erlangSurvival (n : ℕ) (r t : ℝ) :
    erlangCDF (n + 1) r t = 1 - erlangSurvival n r t := by
  rw [erlangCDF, erlangSurvival_def, Nat.cast_succ, sub_sub_cancel]

/-- For positive integer shape `k > 0` and rate `r > 0`, `erlangCDF k r t` vanishes on
`(-∞, 0]`. -/
theorem erlangCDF_of_nonpos {k : ℕ} {r t : ℝ} (hk : 0 < k) (hr : 0 < r) (ht : t ≤ 0) :
    erlangCDF k r t = 0 := by
  rw [erlangCDF, cdf_gammaMeasure_eq (Nat.cast_pos.mpr hk) hr,
    TauCeti.regularizedGamma_eq_zero_of_nonpos_right _ (mul_nonpos_of_nonneg_of_nonpos hr.le ht)]

/-- **Eq.~\ref{en7} (`main.tex`, lines 704–707)**: for positive shape `k > 0`, positive rate
`r > 0`, and nonnegative threshold `t ≥ 0`, the Erlang CDF equals the finite Poisson-sum formula
$$F_{\mathrm{Er}}(t, k, r) = 1 - \sum_{n=0}^{k-1} \frac{1}{n!} e^{-r t} (r t)^n.$$ -/
theorem erlangCDF_eq_sum_of_nonneg {k : ℕ} {r t : ℝ} (hk : 0 < k) (hr : 0 < r) (ht : 0 ≤ t) :
    erlangCDF k r t =
      1 - ∑ n ∈ Finset.range k, (1 / (n ! : ℝ)) * Real.exp (-(r * t)) * (r * t) ^ n := by
  rw [erlangCDF, cdf_gammaMeasure_eq (Nat.cast_pos.mpr hk) hr,
    TauCeti.regularizedGamma_natCast hk.ne' (mul_nonneg hr.le ht), Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  ring

/-- Strict positivity of `erlangCDF k r t` for `k > 0`, `r > 0`, and `t > 0`. -/
theorem erlangCDF_pos {k : ℕ} {r t : ℝ} (hk : 0 < k) (hr : 0 < r) (ht : 0 < t) :
    0 < erlangCDF k r t := by
  rw [erlangCDF, cdf_gammaMeasure_eq (Nat.cast_pos.mpr hk) hr]
  exact TauCeti.regularizedGamma_pos (Nat.cast_pos.mpr hk) (mul_pos hr ht)

/-- Strict upper bound `erlangCDF k r t < 1` for `k > 0`, `r > 0`, and all `t : ℝ`. -/
theorem erlangCDF_lt_one {k : ℕ} {r : ℝ} (hk : 0 < k) (hr : 0 < r) (t : ℝ) :
    erlangCDF k r t < 1 :=
  cdf_gammaMeasure_lt_one (Nat.cast_pos.mpr hk) hr t

/-- As $t \to +\infty$, `erlangCDF k r t` converges to `1` for every `k > 0` and `r > 0`. -/
theorem tendsto_erlangCDF_atTop {k : ℕ} {r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    Tendsto (erlangCDF k r) atTop (𝓝 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hfun : erlangCDF (n + 1) r = fun t ↦ 1 - erlangSurvival n r t :=
    funext (erlangCDF_succ_eq_one_sub_erlangSurvival n r)
  rw [hfun]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_erlangSurvival_atTop n hr)

/-- **Sum of i.i.d. exponential variables is Erlang (`main.tex`, lines 702–703)**: the sum over
any nonempty finite index set `s` of independent $\mathrm{Exp}(r)$ random variables (`r > 0`)
has law `gammaMeasure (s.card : ℝ) r`. -/
theorem hasLaw_finsetSum_iid_expMeasure {Ω : Type u} {ι : Type v} [MeasurableSpace Ω]
    {P : Measure Ω} {r : ℝ} {X : ι → Ω → ℝ} {s : Finset ι}
    (hr : 0 < r) (hs : s.Nonempty) (hindep : iIndepFun X P)
    (hlaw : ∀ m ∈ s, HasLaw (X m) (expMeasure r) P) :
    HasLaw (fun ω ↦ ∑ m ∈ s, X m ω) (gammaMeasure (s.card : ℝ) r) P := by
  have hgamma := hindep.hasLaw_sum_gammaMeasure (a := fun _ ↦ (1 : ℝ)) hr hs
    (fun _ _ ↦ zero_lt_one) (fun m hm ↦ by simpa only [expMeasure] using hlaw m hm)
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using hgamma

/-- Specialization of `hasLaw_finsetSum_iid_expMeasure` to a full nonempty finite type `ι`. -/
theorem hasLaw_sum_iid_expMeasure {Ω : Type u} {ι : Type v} [MeasurableSpace Ω]
    [Fintype ι] [Nonempty ι] {P : Measure Ω} {r : ℝ} {X : ι → Ω → ℝ}
    (hr : 0 < r) (hindep : iIndepFun X P) (hlaw : ∀ m : ι, HasLaw (X m) (expMeasure r) P) :
    HasLaw (fun ω ↦ ∑ m : ι, X m ω) (gammaMeasure (Fintype.card ι : ℝ) r) P := by
  simpa only [Finset.card_univ] using
    hasLaw_finsetSum_iid_expMeasure hr Finset.univ_nonempty hindep fun m _ ↦ hlaw m

/-- **Eq.~\ref{en8} (`main.tex`, lines 709–711)**: for `N_M = Fintype.card ι` i.i.d.
$\mathrm{Exp}(\lambda_{D_m})$ transmission delays ($\lambda_{D_m} > 0$),
$P(T_D \le x) = F_{\mathrm{Er}}(x, N_M, \lambda_{D_m})$ for every $x \in \mathbb{R}$. -/
theorem eq_en8_totalTransmissionDelay_prob_le {Ω : Type u} {ι : Type v} [MeasurableSpace Ω]
    [Fintype ι] [Nonempty ι] {P : Measure Ω} {lamDm : ℝ} {TD : ι → Ω → ℝ}
    (hlam : 0 < lamDm) (hindep : iIndepFun TD P)
    (hlaw : ∀ m, HasLaw (TD m) (expMeasure lamDm) P) (x : ℝ) :
    P.real {ω | totalTransmissionDelay TD ω ≤ x} = erlangCDF (Fintype.card ι) lamDm x := by
  have hsum : HasLaw (totalTransmissionDelay TD) (gammaMeasure (Fintype.card ι : ℝ) lamDm) P :=
    hasLaw_sum_iid_expMeasure hlam hindep hlaw
  rw [measureReal_le_of_hasLaw_gammaMeasure (Nat.cast_pos.mpr Fintype.card_pos) hlam hsum x,
    erlangCDF, cdf_gammaMeasure_eq (Nat.cast_pos.mpr Fintype.card_pos) hlam x]

/-- Explicit closed-form version of **Eq.~\ref{en8}** for $x \ge 0$. -/
theorem eq_en8_totalTransmissionDelay_prob_le_of_nonneg {Ω : Type u} {ι : Type v}
    [MeasurableSpace Ω] [Fintype ι] [Nonempty ι] {P : Measure Ω} {lamDm : ℝ} {TD : ι → Ω → ℝ}
    (hlam : 0 < lamDm) (hindep : iIndepFun TD P)
    (hlaw : ∀ m, HasLaw (TD m) (expMeasure lamDm) P) {x : ℝ} (hx : 0 ≤ x) :
    P.real {ω | totalTransmissionDelay TD ω ≤ x} =
      1 - ∑ n ∈ Finset.range (Fintype.card ι),
        (1 / (n ! : ℝ)) * Real.exp (-(lamDm * x)) * (lamDm * x) ^ n := by
  rw [eq_en8_totalTransmissionDelay_prob_le hlam hindep hlaw x,
    erlangCDF_eq_sum_of_nonneg Fintype.card_pos hlam hx]

/-- **Eq.~\ref{en9} (`main.tex`, lines 713–715)**: for `N_M = Fintype.card ι` i.i.d.
$\mathrm{Exp}(\lambda_{P_m})$ processing delays ($\lambda_{P_m} > 0$),
$P(T_P \le y) = F_{\mathrm{Er}}(y, N_M, \lambda_{P_m})$ for every $y \in \mathbb{R}$. -/
theorem eq_en9_totalProcessingDelay_prob_le {Ω : Type u} {ι : Type v} [MeasurableSpace Ω]
    [Fintype ι] [Nonempty ι] {P : Measure Ω} {lamPm : ℝ} {TP : ι → Ω → ℝ}
    (hlam : 0 < lamPm) (hindep : iIndepFun TP P)
    (hlaw : ∀ m, HasLaw (TP m) (expMeasure lamPm) P) (y : ℝ) :
    P.real {ω | totalProcessingDelay TP ω ≤ y} = erlangCDF (Fintype.card ι) lamPm y :=
  eq_en8_totalTransmissionDelay_prob_le hlam hindep hlaw y

/-- Explicit closed-form version of **Eq.~\ref{en9}** for $y \ge 0$. -/
theorem eq_en9_totalProcessingDelay_prob_le_of_nonneg {Ω : Type u} {ι : Type v}
    [MeasurableSpace Ω] [Fintype ι] [Nonempty ι] {P : Measure Ω} {lamPm : ℝ} {TP : ι → Ω → ℝ}
    (hlam : 0 < lamPm) (hindep : iIndepFun TP P)
    (hlaw : ∀ m, HasLaw (TP m) (expMeasure lamPm) P) {y : ℝ} (hy : 0 ≤ y) :
    P.real {ω | totalProcessingDelay TP ω ≤ y} =
      1 - ∑ n ∈ Finset.range (Fintype.card ι),
        (1 / (n ! : ℝ)) * Real.exp (-(lamPm * y)) * (lamPm * y) ^ n :=
  eq_en8_totalTransmissionDelay_prob_le_of_nonneg hlam hindep hlaw hy

end ErlangDistribution

/-! ### 3. Main Probabilistic Timely Progress Guarantee for TAP (Eq.~\ref{en10}) -/

section TimelyProgressTheorem

/-- **Main Theorem — Eq.~\ref{en10} (`main.tex`, lines 718–721)**: for the Two-Phase Acknowledge
Protocol with a nonempty finite replica set `Replica` ($R = \mathrm{card}\,\mathrm{Replica}$, so
$N_M = 4 R$ messages in `TAPMessage Replica`), i.i.d. $\mathrm{Exp}(\lambda_{\mathrm{MTR}} M)$
transmission delays `TD`, i.i.d. $\mathrm{Exp}(\mu_s - \lambda_a)$ processing delays `TP`, and
independent total transmission and processing delays, for all real `x, y`:
$$P(T_S \le x + y) \ge F_{\mathrm{Er}}(x, 4 R, \lambda_{\mathrm{MTR}} M) \cdot
  F_{\mathrm{Er}}(y, 4 R, \mu_s - \lambda_a).$$ -/
theorem tap_timely_progress_bound {Ω : Type u} {Replica : Type v} [MeasurableSpace Ω]
    [Fintype Replica] [Nonempty Replica] {P : Measure Ω}
    {M : ℕ} {lamMTR lamA muS : ℝ}
    {TD TP : TAPMessage Replica → Ω → ℝ}
    (hM : 0 < M) (hlamMTR : 0 < lamMTR) (hstab : lamA < muS)
    (hTD_indep : iIndepFun TD P)
    (hTD_law : ∀ m, HasLaw (TD m) (expMeasure (lamMTR * M)) P)
    (hTP_indep : iIndepFun TP P)
    (hTP_law : ∀ m, HasLaw (TP m) (expMeasure (muS - lamA)) P)
    (hDP_indep : IndepFun (totalTransmissionDelay TD) (totalProcessingDelay TP) P)
    (x y : ℝ) :
    erlangCDF (4 * Fintype.card Replica) (lamMTR * M) x *
        erlangCDF (4 * Fintype.card Replica) (muS - lamA) y ≤
      P.real {ω | worstCaseProgressTime TD TP ω ≤ x + y} := by
  have _ : IsProbabilityMeasure P := hTD_indep.isProbabilityMeasure
  have hDm_pos : 0 < lamMTR * (M : ℝ) := mul_pos hlamMTR (Nat.cast_pos.mpr hM)
  have hPm_pos : 0 < muS - lamA := sub_pos.mpr hstab
  have hcard : Fintype.card (TAPMessage Replica) = 4 * Fintype.card Replica :=
    card_tapMessage Replica
  have hD := eq_en8_totalTransmissionDelay_prob_le hDm_pos hTD_indep hTD_law x
  have hP := eq_en9_totalProcessingDelay_prob_le hPm_pos hTP_indep hTP_law y
  rw [hcard] at hD hP
  rw [← hD, ← hP]
  exact eq_en6_prob_sum_le_ge_mul hDP_indep x y

/-- **Explicit closed-form Eq.~\ref{en10} (`main.tex`, lines 706, 718–721)** for nonnegative time
budgets $x \ge 0$ and $y \ge 0$. -/
theorem tap_timely_progress_bound_of_nonneg {Ω : Type u} {Replica : Type v} [MeasurableSpace Ω]
    [Fintype Replica] [Nonempty Replica] {P : Measure Ω}
    {M : ℕ} {lamMTR lamA muS : ℝ}
    {TD TP : TAPMessage Replica → Ω → ℝ}
    (hM : 0 < M) (hlamMTR : 0 < lamMTR) (hstab : lamA < muS)
    (hTD_indep : iIndepFun TD P)
    (hTD_law : ∀ m, HasLaw (TD m) (expMeasure (lamMTR * M)) P)
    (hTP_indep : iIndepFun TP P)
    (hTP_law : ∀ m, HasLaw (TP m) (expMeasure (muS - lamA)) P)
    (hDP_indep : IndepFun (totalTransmissionDelay TD) (totalProcessingDelay TP) P)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (1 - ∑ n ∈ Finset.range (4 * Fintype.card Replica),
        (1 / (n ! : ℝ)) * Real.exp (-((lamMTR * M) * x)) * ((lamMTR * M) * x) ^ n) *
      (1 - ∑ n ∈ Finset.range (4 * Fintype.card Replica),
        (1 / (n ! : ℝ)) * Real.exp (-((muS - lamA) * y)) * ((muS - lamA) * y) ^ n) ≤
      P.real {ω | worstCaseProgressTime TD TP ω ≤ x + y} := by
  have hNM : 0 < 4 * Fintype.card Replica := mul_pos (by norm_num) Fintype.card_pos
  have hDm_pos : 0 < lamMTR * (M : ℝ) := mul_pos hlamMTR (Nat.cast_pos.mpr hM)
  have hPm_pos : 0 < muS - lamA := sub_pos.mpr hstab
  rw [← erlangCDF_eq_sum_of_nonneg hNM hDm_pos hx, ← erlangCDF_eq_sum_of_nonneg hNM hPm_pos hy]
  exact tap_timely_progress_bound hM hlamMTR hstab hTD_indep hTD_law hTP_indep hTP_law hDP_indep x y

/-- **End-to-End Microscopic Timely Progress Guarantee (Sections 2 + 3.1 + 3.2 + 3.3)**: derives
Eq.~\ref{en10} directly from the microscopic MTR inter-meeting times (`expMeasure lamMTR` over
`RelayPath` of cardinality $M$) and stationary M/M/1 waiting and service times
(`mm1WaitingLaw lamA muS` and `expMeasure muS`) across all $4 R$ TAP messages. -/
theorem tap_timely_progress_bound_from_microscopic_model
    {Ω : Type u} {Replica : Type v} {RelayPath : Type w} [MeasurableSpace Ω]
    [Fintype Replica] [Nonempty Replica] [Fintype RelayPath] [Nonempty RelayPath]
    {P : Measure Ω} {lamMTR lamA muS : ℝ}
    (interMeeting : TAPMessage Replica → RelayPath → Ω → ℝ)
    (waitTime serviceTime : TAPMessage Replica → Ω → ℝ)
    (hlamMTR : 0 < lamMTR) (hlamA : 0 ≤ lamA) (hstab : lamA < muS)
    (hMTR_indep : ∀ m, iIndepFun (interMeeting m) P)
    (hMTR_law : ∀ m j, HasLaw (interMeeting m j) (expMeasure lamMTR) P)
    (hTD_indep : iIndepFun (fun m ↦ mtrDeliveryDelay (interMeeting m)) P)
    (hWS_indep : ∀ m, IndepFun (waitTime m) (serviceTime m) P)
    (hW_law : ∀ m, HasLaw (waitTime m) (mm1WaitingLaw lamA muS) P)
    (hS_law : ∀ m, HasLaw (serviceTime m) (expMeasure muS) P)
    (hTP_indep : iIndepFun (fun m ω ↦ waitTime m ω + serviceTime m ω) P)
    (hFamily_indep : IndepFun
      (fun ω m ↦ mtrDeliveryDelay (interMeeting m) ω)
      (fun ω m ↦ waitTime m ω + serviceTime m ω) P)
    (x y : ℝ) :
    erlangCDF (4 * Fintype.card Replica) (lamMTR * Fintype.card RelayPath) x *
        erlangCDF (4 * Fintype.card Replica) (muS - lamA) y ≤
      P.real {ω | worstCaseProgressTime
        (fun m ↦ mtrDeliveryDelay (interMeeting m))
        (fun m ω ↦ waitTime m ω + serviceTime m ω) ω ≤ x + y} := by
  have _ : IsProbabilityMeasure P := hTD_indep.isProbabilityMeasure
  have hTD_law : ∀ m, HasLaw (mtrDeliveryDelay (interMeeting m))
      (expMeasure (lamMTR * Fintype.card RelayPath)) P :=
    fun m ↦ hasLaw_mtrDeliveryDelay_expMeasure hlamMTR (hMTR_indep m) (hMTR_law m)
  have hTP_law : ∀ m, HasLaw (fun ω ↦ waitTime m ω + serviceTime m ω)
      (expMeasure (muS - lamA)) P :=
    fun m ↦ mm1_stationary_sojourn_hasLaw_expMeasure (hWS_indep m) (hW_law m) (hS_law m)
      hlamA hstab
  have hDP_indep := indepFun_totalDelays_of_indepFun_families hFamily_indep
  exact tap_timely_progress_bound Fintype.card_pos hlamMTR hstab hTD_indep hTD_law
    hTP_indep hTP_law hDP_indep x y

/-- **Protocol-state-coupled Timely Progress Theorem**: for any valid completed TAP execution
state `s : TAPState Replica`, the worst-case propagation time summed explicitly over
`s.exchangedMessages` satisfies Eq.~\ref{en10} with shape parameter `4 * Fintype.card Replica`. -/
theorem tap_timely_progress_bound_of_complete_state
    {Ω : Type u} {Replica : Type v} [MeasurableSpace Ω]
    [Fintype Replica] [Nonempty Replica] {P : Measure Ω}
    {s : TAPState Replica} (hv : s.IsValid) (hc : s.IsComplete)
    {M : ℕ} {lamMTR lamA muS : ℝ}
    {TD TP : TAPMessage Replica → Ω → ℝ}
    (hM : 0 < M) (hlamMTR : 0 < lamMTR) (hstab : lamA < muS)
    (hTD_indep : iIndepFun TD P)
    (hTD_law : ∀ m, HasLaw (TD m) (expMeasure (lamMTR * M)) P)
    (hTP_indep : iIndepFun TP P)
    (hTP_law : ∀ m, HasLaw (TP m) (expMeasure (muS - lamA)) P)
    (hDP_indep : IndepFun (totalTransmissionDelay TD) (totalProcessingDelay TP) P)
    (x y : ℝ) :
    erlangCDF (4 * Fintype.card Replica) (lamMTR * M) x *
        erlangCDF (4 * Fintype.card Replica) (muS - lamA) y ≤
      P.real {ω | (∑ m ∈ s.exchangedMessages, TD m ω) +
        (∑ m ∈ s.exchangedMessages, TP m ω) ≤ x + y} := by
  have hfull : s.exchangedMessages = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [hv.card_exchangedMessages_of_complete hc, card_tapMessage]
  simpa only [hfull, worstCaseProgressTime, totalTransmissionDelay, totalProcessingDelay] using
    tap_timely_progress_bound hM hlamMTR hstab hTD_indep hTD_law hTP_indep hTP_law hDP_indep x y

/-- **Asymptotic completeness of the timely progress bound**: as time budgets $x, y \to +\infty$,
the lower bound $F_{\mathrm{Er}}(x, 4 R, \lambda_{\mathrm{MTR}} M) \cdot
F_{\mathrm{Er}}(y, 4 R, \mu_s - \lambda_a)$ approaches `1`. -/
theorem tendsto_tap_timely_progress_bound_one {R M : ℕ} {lamMTR lamA muS : ℝ}
    (hR : 0 < R) (hM : 0 < M) (hlamMTR : 0 < lamMTR) (hstab : lamA < muS) :
    Tendsto
      (fun t : ℝ ↦
        erlangCDF (4 * R) (lamMTR * M) t * erlangCDF (4 * R) (muS - lamA) t)
      atTop (𝓝 1) := by
  have hNM : 0 < 4 * R := mul_pos (by norm_num) hR
  have h1 := tendsto_erlangCDF_atTop hNM (mul_pos hlamMTR (Nat.cast_pos.mpr hM))
  have h2 := tendsto_erlangCDF_atTop hNM (sub_pos.mpr hstab)
  simpa only [mul_one] using h1.mul h2

end TimelyProgressTheorem

end Papers.arxiv_2110_12587

end
