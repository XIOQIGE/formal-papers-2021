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

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Relations

/-!
# Multicopy Two-Hop Relay (MTR) Transmission Delay Model

Formalization of Section 3.1 (``, Eq.~\ref{e9} and Eq.~\ref{e10}, lines 560–606)
and the `cdf-prob-conjecture` theorem from Section 4 (`main.tex`, line 789) of Saswata Paul,
Stacy Patterson, and Carlos Varela, *Formal Guarantees of Timely Progress for Distributed Knowledge
Propagation* (`arXiv:2110.12587`, DOI `10.4204/EPTCS.348.5`):

1. **CDF–probability theorem (`cdf-prob-conjecture`, line 789)**: proves unconditionally under
   standard Lean axioms that `cdf (P.map X) x = P.real {ω | X ω ≤ x}` for any almost everywhere
   measurable real random variable `X`.
2. **MTR delivery delay Eq.~\ref{e9}**: defines the transmission delay
   $T_{D_m} = \min\{T_{sd}, T_{r_1 d}, \dots, T_{r_{M-1} d}\}$ across $M$ i.i.d. delivery paths
   (the direct source-to-destination path plus $M - 1$ relay-to-destination paths).
3. **Closed-form MTR CDF Eq.~\ref{e10}, derivative-PDF verification, and exponential law**:
   proves $P(T_{D_m} \le t) = 1 - (1 - (1 - e^{-\lambda_{\mathrm{MTR}} t}))^M$ for $t \ge 0$
   (and $0$ for $t < 0$), verifies that its derivative equals `exponentialPDFReal (λ_MTR * M) t`
   for $t > 0$ (`main.tex`, line 604), and concludes that $T_{D_m}$ is exponentially distributed
   with rate parameter $\lambda_{D_m} = \lambda_{\mathrm{MTR}} M$ (`main.tex`, line 605).

## Main definitions

- `Papers.arxiv_2110_12587.mtrDeliveryDelay`: minimum inter-meeting time across $M$ paths
  (Eq.~\ref{e9}).

## Main results

- `Papers.arxiv_2110_12587.cdf_eq_prob_le`: proves `cdf-prob-conjecture` (`main.tex`, line 789).
- `Papers.arxiv_2110_12587.mtrDeliveryDelay_prob_le_exp_of_nonneg`: proves Eq.~\ref{e10}
  (`main.tex`, lines 600–602).
- `Papers.arxiv_2110_12587.hasDerivAt_mtrDeliveryDelay_cdf_formula`: verifies that the
  derivative of Eq.~\ref{e10} conforms to the exponential PDF of rate $\lambda_{\mathrm{MTR}} M$
  (`main.tex`, line 604).
- `Papers.arxiv_2110_12587.hasLaw_mtrDeliveryDelay_expMeasure`: proves that $T_{D_m}$ has
  exponential law `expMeasure (λ_MTR * M)` (`main.tex`, line 605).
-/

public section

noncomputable section

universe u v

namespace Papers.arxiv_2110_12587

open MeasureTheory ProbabilityTheory TauCeti.Probability Set

/-- **CDF–probability identity (`cdf-prob-conjecture`, `main.tex`, Section 4, line 789)**: for any
almost everywhere measurable real random variable `X` on a probability space `(Ω, P)`, the CDF of
its pushforward law at `x` equals the probability `P.real {ω | X ω ≤ x}`. -/
theorem cdf_eq_prob_le {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) (x : ℝ) :
    cdf (P.map X) x = P.real {ω | X ω ≤ x} :=
  Measure.cdf_map P X hX x

/-- **Eq.~\ref{e9} (`main.tex`, lines 587–589)**: message transmission delay under the Multicopy
Two-Hop Relay (MTR) protocol with unrestricted TTL and $M$ delivery paths ($1$ direct
source-to-destination path and $M - 1$ relay-to-destination paths), defined as the pointwise
minimum $T_{D_m} = \min\{T_{sd}, T_{r_1 d}, \dots, T_{r_{M-1} d}\}$. -/
def mtrDeliveryDelay {Ω : Type u} {ι : Type v} [Fintype ι] [Nonempty ι]
    (T : ι → Ω → ℝ) (ω : Ω) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i ↦ T i ω

/-- Evaluation of `mtrDeliveryDelay` as the finite minimum of inter-meeting times across all
delivery paths (Eq.~\ref{e9}). -/
theorem mtrDeliveryDelay_eq_inf' {Ω : Type u} {ι : Type v} [Fintype ι] [Nonempty ι]
    (T : ι → Ω → ℝ) (ω : Ω) :
    mtrDeliveryDelay T ω = Finset.univ.inf' Finset.univ_nonempty fun i ↦ T i ω := by
  rfl

/-- General CDF identity for `mtrDeliveryDelay`: if the $M = \mathrm{card}\,\iota$ inter-meeting
times are i.i.d. with common probability law `μ`, then
$P(T_{D_m} \le t) = 1 - (1 - G(t))^M$, where $G = \mathrm{cdf}\,\mu$. -/
theorem mtrDeliveryDelay_prob_le_eq_cdf_formula {Ω : Type u} {ι : Type v} [MeasurableSpace Ω]
    [Fintype ι] [Nonempty ι] {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {T : ι → Ω → ℝ} (hindep : iIndepFun T P) (hlaw : ∀ i, HasLaw (T i) μ P) (t : ℝ) :
    P.real {ω | mtrDeliveryDelay T ω ≤ t} = 1 - (1 - cdf μ t) ^ Fintype.card ι :=
  measureReal_setOf_min_le_iid hindep hlaw t

/-- Full real-line CDF of `mtrDeliveryDelay` when inter-meeting times are i.i.d.
$\mathrm{Exp}(\lambda_{\mathrm{MTR}})$ with $\lambda_{\mathrm{MTR}} > 0$. -/
theorem mtrDeliveryDelay_prob_le_exp {Ω : Type u} {ι : Type v} [MeasurableSpace Ω]
    [Fintype ι] [Nonempty ι] {P : Measure Ω} {lamMTR : ℝ} {T : ι → Ω → ℝ}
    (hlam : 0 < lamMTR) (hindep : iIndepFun T P)
    (hlaw : ∀ i, HasLaw (T i) (expMeasure lamMTR) P) (t : ℝ) :
    P.real {ω | mtrDeliveryDelay T ω ≤ t} =
      if 0 ≤ t then 1 - (1 - (1 - Real.exp (-(lamMTR * t)))) ^ Fintype.card ι else 0 := by
  have _ : IsProbabilityMeasure (expMeasure lamMTR) := isProbabilityMeasure_expMeasure hlam
  rw [mtrDeliveryDelay_prob_le_eq_cdf_formula hindep hlaw t, cdf_expMeasure_eq hlam t]
  split_ifs with ht
  · rfl
  · simp

/-- **Eq.~\ref{e10} (`main.tex`, lines 600–602)**: for $t \ge 0$ and $M = \mathrm{card}\,\iota$
i.i.d. $\mathrm{Exp}(\lambda_{\mathrm{MTR}})$ inter-meeting times ($\lambda_{\mathrm{MTR}} > 0$),
$$P(T_{D_m} \le t) = 1 - \bigl(1 - (1 - e^{-\lambda_{\mathrm{MTR}} t})\bigr)^M
  = 1 - e^{-(\lambda_{\mathrm{MTR}} M) t}.$$ -/
theorem mtrDeliveryDelay_prob_le_exp_of_nonneg {Ω : Type u} {ι : Type v} [MeasurableSpace Ω]
    [Fintype ι] [Nonempty ι] {P : Measure Ω} {lamMTR : ℝ} {T : ι → Ω → ℝ}
    (hlam : 0 < lamMTR) (hindep : iIndepFun T P)
    (hlaw : ∀ i, HasLaw (T i) (expMeasure lamMTR) P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | mtrDeliveryDelay T ω ≤ t} =
        1 - (1 - (1 - Real.exp (-(lamMTR * t)))) ^ Fintype.card ι ∧
      P.real {ω | mtrDeliveryDelay T ω ≤ t} =
        1 - Real.exp (-((lamMTR * Fintype.card ι) * t)) := by
  have h1 : P.real {ω | mtrDeliveryDelay T ω ≤ t} =
      1 - (1 - (1 - Real.exp (-(lamMTR * t)))) ^ Fintype.card ι := by
    rw [mtrDeliveryDelay_prob_le_exp hlam hindep hlaw t, ite_eq_left ht]
  refine ⟨h1, ?_⟩
  rw [h1, sub_sub_cancel, ← Real.exp_nat_mul]
  congr 2
  ring

/-- **Derivative-equals-PDF verification (`main.tex`, line 604)**: the derivative of the closed-form
Eq.~\ref{e10} expression $t \mapsto 1 - (1 - (1 - e^{-\lambda_{\mathrm{MTR}} t}))^M$ at any
$t \ge 0$ equals `exponentialPDFReal (lamMTR * M) t` $= (\lambda_{\mathrm{MTR}} M)
e^{-(\lambda_{\mathrm{MTR}} M) t}$. -/
theorem hasDerivAt_mtrDeliveryDelay_cdf_formula (lamMTR : ℝ) (M : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt
      (fun s ↦ 1 - (1 - (1 - Real.exp (-(lamMTR * s)))) ^ M)
      (exponentialPDFReal (lamMTR * M) t) t := by
  have hfun : (fun s ↦ 1 - (1 - (1 - Real.exp (-(lamMTR * s)))) ^ M) =
      fun s ↦ 1 - Real.exp (-((lamMTR * M) * s)) := by
    ext s
    rw [sub_sub_cancel, ← Real.exp_nat_mul]
    congr 2
    ring
  rw [hfun]
  have hpdf : exponentialPDFReal (lamMTR * M) t =
      (lamMTR * M) * Real.exp (-((lamMTR * M) * t)) := by
    rw [exponentialPDFReal, gammaPDFReal, ite_eq_left ht]
    simp [Real.Gamma_one]
  rw [hpdf]
  have hlin : HasDerivAt (fun s : ℝ ↦ -((lamMTR * M) * s)) (-(lamMTR * M)) t := by
    simpa [neg_mul] using (hasDerivAt_id t).const_mul (-(lamMTR * M))
  have hexp := hlin.exp
  have hsub := (hasDerivAt_const t (1 : ℝ)).sub hexp
  convert hsub using 1
  ring

/-- **Exponential law of MTR delivery delay (`main.tex`, line 605)**: under the MTR assumptions
with $M = \mathrm{card}\,\iota$ i.i.d. $\mathrm{Exp}(\lambda_{\mathrm{MTR}})$ inter-meeting times
($\lambda_{\mathrm{MTR}} > 0$), the delivery delay $T_{D_m}$ is exponentially distributed with rate
parameter $\lambda_{D_m} = \lambda_{\mathrm{MTR}} M$. -/
theorem hasLaw_mtrDeliveryDelay_expMeasure {Ω : Type u} {ι : Type v} [MeasurableSpace Ω]
    [Fintype ι] [Nonempty ι] {P : Measure Ω} {lamMTR : ℝ} {T : ι → Ω → ℝ}
    (hlam : 0 < lamMTR) (hindep : iIndepFun T P)
    (hlaw : ∀ i, HasLaw (T i) (expMeasure lamMTR) P) :
    HasLaw (mtrDeliveryDelay T) (expMeasure (lamMTR * Fintype.card ι)) P := by
  rw [mul_comm lamMTR (Fintype.card ι : ℝ)]
  exact hasLaw_min_iid_expMeasure hlam hindep hlaw

/-- Derivative of the actual CDF of `mtrDeliveryDelay T` on `(0, ∞)` equals the exponential PDF of
rate $\lambda_{\mathrm{MTR}} M$ (`main.tex`, line 604). -/
theorem hasDerivAt_cdf_mtrDeliveryDelay {Ω : Type u} {ι : Type v} [MeasurableSpace Ω]
    [Fintype ι] [Nonempty ι] {P : Measure Ω} {lamMTR : ℝ} {T : ι → Ω → ℝ}
    (hlam : 0 < lamMTR) (hindep : iIndepFun T P)
    (hlaw : ∀ i, HasLaw (T i) (expMeasure lamMTR) P) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (cdf (P.map (mtrDeliveryDelay T)))
      (exponentialPDFReal (lamMTR * Fintype.card ι) t) t := by
  have hMpos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlawD := hasLaw_mtrDeliveryDelay_expMeasure hlam hindep hlaw
  rw [hlawD.map_eq]
  have hev : cdf (expMeasure (lamMTR * Fintype.card ι)) =ᶠ[nhds t]
      fun s ↦ 1 - (1 - (1 - Real.exp (-(lamMTR * s)))) ^ Fintype.card ι := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    rw [cdf_expMeasure_eq (mul_pos hlam hMpos) s, ite_eq_left hs.le, sub_sub_cancel,
      ← Real.exp_nat_mul]
    congr 2
    ring
  have hder := hasDerivAt_mtrDeliveryDelay_cdf_formula lamMTR (Fintype.card ι) ht.le
  exact hder.congr_of_eventuallyEq hev

end Papers.arxiv_2110_12587

end
