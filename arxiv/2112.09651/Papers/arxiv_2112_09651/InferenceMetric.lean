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

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Logarithmic Inference Cost Metric, Entropy Gain, and Base-2 Divergences

This module formalizes Section III-A (Eqs. 1–6) and the base-2 Kullback–Leibler
divergence and mutual information definitions of Section III-B (Eqs. 7–8) from Qihong Wu,
Jinchuan Tang, Shuping Dang, and Gaojie Chen, *"Data Privacy and
Utility Trade-Off Based on Mutual Information Neural Estimator"* (`arXiv:2112.09651v1`), under
standard Lean axioms.

All base-2 extended quantities (`priorExpectedLogLossBits`, `pmfShannonEntropyBits`, `klDivBits`,
`mutualInfoBits`) take values in `ℝ≥0∞` so infinite divergence or zero-probability belief support
mismatches are preserved faithfully rather than collapsed by totalized real arithmetic.

## Main declarations

* **Section III-A (Privacy and Utility Metric, Eqs. 1–6)**:
  `logLoss`, `logLossBits`, `logLoss_apply_eq_zero`, `logLossBits_apply_eq_zero`,
  `priorExpectedLogLoss`, `pmfShannonEntropyBits`, `priorExpectedLogLossBits`,
  `isLeast_priorExpectedLogLoss`, `priorExpectedLogLoss_eq_pmfShannonEntropy_iff`,
  `isLeast_priorExpectedLogLossBits`, `sInf_range_priorExpectedLogLossBits`,
  `priorExpectedLogLossBits_eq_pmfShannonEntropyBits_iff`,
  `priorExpectedLogLossBits_eq_sInf_iff`, `toReal_priorExpectedLogLossBits_eq_sum`,
  `posteriorBelief`, `expectedMinPosteriorLogLoss_eq_condEntropyReal`,
  `expectedMinPosteriorLogLossBits_eq_condEntropyBits`,
  `expectedMinPosteriorLogLossBits_eq_condEntropyBits_of_opt`, `inferenceCostGain`,
  `inferenceCostGainBits`, `inferenceCostGainRV`, `inferenceCostGain_eq_toReal_mutualInfo`,
  `inferenceCostGain_eq_toReal_klDiv`, `inferenceCostGainBits_eq_toReal_mutualInfoBits`,
  `inferenceCostGainBits_eq_toReal_klDivBits`, `inferenceCostGain_eq_zero_iff`,
  `inferenceCostGainBits_nonneg`, `inferenceCostGainBits_eq_zero_iff`,
  `inferenceCostGainBits_toMeasure_eq_sub`, `exists_inferenceCostGainBits_pos_and_zero`,
  `inferenceCostGainRV_eq_zero_iff_indepFun`.
* **Section III-B (KL Divergence and Mutual Information in Bits, Eqs. 7–8)**:
  `klDivBits`, `mutualInfoBits`, `klDivBits_eq_zero_iff`, `toReal_klDivBits_eq_integral_logb`,
  `toReal_klDivBits_withDensity_eq_integral`, `mutualInfoBits_eq_klDivBits`,
  `toReal_mutualInfoBits_eq_integral_logb`, `toReal_mutualInfoBits_withDensity_eq_integral`.

## Source correspondence

* `bare_jrnl.tex` (`arXiv:2112.09651v1`):
  - Section III-A, Eqs. (1)–(6) (`\label{eq_delta}`, lines 582–628): logarithmic loss
    $C(S, q) = -\log_2 q(S)$, optimal prior belief $q_0^* = P_S$, Shannon entropy $H(S)$, optimal
    posterior belief $q_y^* = P_{S \mid Y = y}$, conditional entropy $H(S \mid Y)$, and expected
    inference cost gain $\Delta C = H(S) - H(S \mid Y) = I(S; Y)$.
  - Section III-B, Eqs. (7)–(8) (`\label{Eq.2}`, lines 632–646): base-2 KL
    divergence and mutual information identities.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2112_09651

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos one_lt_two

private lemma ofReal_log_two_ne_zero : ENNReal.ofReal (Real.log 2) ≠ 0 :=
  (ENNReal.ofReal_pos.mpr log_two_pos).ne'

private lemma ofReal_log_two_ne_top : ENNReal.ofReal (Real.log 2) ≠ ∞ :=
  ENNReal.ofReal_ne_top

/-! ### Section III-A: Logarithmic Inference Cost, Optimal Beliefs, and Entropy Gain (Eqs. 1–6) -/

section PrivacyAndUtilityMetric

variable {Ω S Y : Type*}

/-- Pointwise logarithmic inference cost $-\log q(s) \in [0, \infty]$ (in nats) of a belief
distribution $q : \mathrm{PMF}\,S$ at outcome $s \in S$ (Section III-A, Eq. 1). -/
def logLoss (q : PMF S) (s : S) : ℝ≥0∞ := (-ENNReal.log (q s)).toENNReal

/-- Definitional unfolding of `logLoss`. -/
lemma logLoss_def (q : PMF S) (s : S) : logLoss q s = (-ENNReal.log (q s)).toENNReal := by rfl

/-- Pointwise base-2 (bits) logarithmic inference cost
$C(s, q) = -\log_2 q(s) = (-\log q(s)) / \ln 2 \in [0, \infty]$ of a belief distribution
$q : \mathrm{PMF}\,S$ at outcome $s \in S$ (Section III-A, `bare_jrnl.tex:583`). -/
def logLossBits (q : PMF S) (s : S) : ℝ≥0∞ := logLoss q s / ENNReal.ofReal (Real.log 2)

/-- Definitional unfolding of `logLossBits`. -/
lemma logLossBits_def (q : PMF S) (s : S) :
    logLossBits q s = logLoss q s / ENNReal.ofReal (Real.log 2) := by rfl

/-- When $q(s) \ne 0$, the real value of `logLossBits q s` equals $-\log_2 q(s)$. -/
theorem toReal_logLossBits {q : PMF S} {s : S} (hq : q s ≠ 0) :
    (logLossBits q s).toReal = -Real.logb 2 (q s).toReal := by
  have hlog_nonpos : Real.log (q s).toReal ≤ 0 :=
    Real.log_nonpos ENNReal.toReal_nonneg (ENNReal.toReal_mono ENNReal.one_ne_top (q.coe_le_one s))
  rw [logLossBits_def, logLoss_def, ENNReal.toReal_div, ENNReal.log_pos_real hq (q.apply_ne_top s),
    ← EReal.coe_neg]
  change (ENNReal.ofReal (-Real.log (q s).toReal)).toReal /
    (ENNReal.ofReal (Real.log 2)).toReal = -Real.logb 2 (q s).toReal
  rw [ENNReal.toReal_ofReal (neg_nonneg.mpr hlog_nonpos), ENNReal.toReal_ofReal log_two_pos.le]
  dsimp only [Real.logb]; ring

/-- Zero-probability belief outcome $q(s) = 0$ incurs infinite logarithmic inference cost
(in nats), preserving support mismatch without totalization. -/
theorem logLoss_apply_eq_zero {q : PMF S} {s : S} (hq : q s = 0) : logLoss q s = ∞ := by
  rw [logLoss_def, hq, ENNReal.log_zero, EReal.neg_bot, EReal.toENNReal_top]

/-- Zero-probability belief outcome $q(s) = 0$ incurs infinite base-2 logarithmic inference cost
(in bits), preserving support mismatch without totalization. -/
theorem logLossBits_apply_eq_zero {q : PMF S} {s : S} (hq : q s = 0) : logLossBits q s = ∞ := by
  rw [logLossBits_def, logLoss_apply_eq_zero hq]
  exact ENNReal.top_div_of_ne_top ofReal_log_two_ne_top

/-- Prior expected logarithmic inference cost $\mathbb{E}_{s \sim p}[-\log q(s)] \in [0, \infty]$
in nats of an adversary holding belief $q : \mathrm{PMF}\,S$ under true prior $p : \mathrm{PMF}\,S$
(Section III-A, Eq. 1). -/
def priorExpectedLogLoss (p q : PMF S) : ℝ≥0∞ := pmfCrossEntropy p q

/-- Definitional unfolding of `priorExpectedLogLoss` as `pmfCrossEntropy`. -/
lemma priorExpectedLogLoss_def (p q : PMF S) : priorExpectedLogLoss p q = pmfCrossEntropy p q := by
  rfl

/-- Expansion of `priorExpectedLogLoss p q` as the series $\sum_s p(s)\,\mathrm{logLoss}\,q\,s$. -/
theorem priorExpectedLogLoss_eq_tsum (p q : PMF S) :
    priorExpectedLogLoss p q = ∑' s : S, p s * logLoss q s := by
  rw [priorExpectedLogLoss_def, pmfCrossEntropy_def]; rfl

/-- Base-2 (bits) Shannon entropy $H_2(p) = H(p) / \ln 2 \in [0, \infty]$ of a discrete prior
`p : PMF S` (Section III-A, Eq. 2). -/
def pmfShannonEntropyBits (p : PMF S) : ℝ≥0∞ :=
  pmfShannonEntropy p / ENNReal.ofReal (Real.log 2)

/-- Definitional unfolding of `pmfShannonEntropyBits`. -/
lemma pmfShannonEntropyBits_def (p : PMF S) :
    pmfShannonEntropyBits p = pmfShannonEntropy p / ENNReal.ofReal (Real.log 2) := by rfl

/-- Base-2 (bits) prior expected logarithmic inference cost
$\mathbb{E}_{s \sim p}[-\log_2 q(s)] = \mathrm{pmfCrossEntropy}\,p\,q / \ln 2 \in [0, \infty]$
(Section III-A, Eq. 1). Taking values in `ℝ≥0∞` preserves $+\infty$ when `p s ≠ 0` and `q s = 0`.
-/
def priorExpectedLogLossBits (p q : PMF S) : ℝ≥0∞ :=
  pmfCrossEntropy p q / ENNReal.ofReal (Real.log 2)

/-- Definitional unfolding of `priorExpectedLogLossBits`. -/
lemma priorExpectedLogLossBits_def (p q : PMF S) :
    priorExpectedLogLossBits p q = pmfCrossEntropy p q / ENNReal.ofReal (Real.log 2) := by rfl

/-- Expansion of `priorExpectedLogLossBits p q` as the base-2 expected logarithmic loss series
$\sum_s p(s)\,\mathrm{logLossBits}\,q\,s$. -/
theorem priorExpectedLogLossBits_eq_tsum (p q : PMF S) :
    priorExpectedLogLossBits p q = ∑' s : S, p s * logLossBits q s := by
  rw [priorExpectedLogLossBits_def, pmfCrossEntropy_def, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun s ↦ ?_
  rw [logLossBits_def, logLoss_def, div_eq_mul_inv, mul_assoc]

/-- **Eq. (2) (nats)**: evaluating the prior expected logarithmic loss at the true prior
$q_0^* = p$ yields the Shannon entropy $H(S)$. -/
@[simp, grind =]
theorem priorExpectedLogLoss_self (p : PMF S) : priorExpectedLogLoss p p = pmfShannonEntropy p := by
  rw [priorExpectedLogLoss_def, pmfCrossEntropy_self]

/-- **Eq. (2) (bits)**: evaluating the base-2 prior expected logarithmic loss at the true prior
$q_0^* = p$ yields the base-2 Shannon entropy $H_2(S)$. -/
@[simp, grind =]
theorem priorExpectedLogLossBits_self (p : PMF S) :
    priorExpectedLogLossBits p p = pmfShannonEntropyBits p := by
  rw [priorExpectedLogLossBits_def, pmfShannonEntropyBits_def, pmfCrossEntropy_self]

/-- **Eq. (1)–(2) (Optimal prior belief lower bound, nats)**: for every candidate belief $q$, the
prior expected logarithmic loss is bounded below by the Shannon entropy $H(S) = H(p)$. -/
theorem pmfShannonEntropy_le_priorExpectedLogLoss (p q : PMF S) :
    pmfShannonEntropy p ≤ priorExpectedLogLoss p q := by
  rw [priorExpectedLogLoss_def]; exact pmfShannonEntropy_le_pmfCrossEntropy p q

/-- **Eq. (1)–(2) (Optimal prior belief lower bound, bits)**: unconditionally for every candidate
belief $q : \mathrm{PMF}\,S$ (including beliefs with missing support), the base-2 expected
logarithmic loss is at least $H_2(p)$. -/
theorem pmfShannonEntropyBits_le_priorExpectedLogLossBits (p q : PMF S) :
    pmfShannonEntropyBits p ≤ priorExpectedLogLossBits p q := by
  rw [pmfShannonEntropyBits_def, priorExpectedLogLossBits_def]
  exact ENNReal.div_le_div_right (pmfShannonEntropy_le_pmfCrossEntropy p q) _

/-- **Eq. (1)–(2) (Variational attainment of Shannon entropy, nats)**: $H(p)$ is the least element
of the range of `priorExpectedLogLoss p`, attained at the optimal prior belief $q_0^* = p$. -/
theorem isLeast_priorExpectedLogLoss (p : PMF S) :
    IsLeast (Set.range (priorExpectedLogLoss p)) (pmfShannonEntropy p) :=
  ⟨⟨p, priorExpectedLogLoss_self p⟩, by
    rintro _ ⟨q, rfl⟩; exact pmfShannonEntropy_le_priorExpectedLogLoss p q⟩

/-- **Eq. (1)–(2) (Variational attainment of Shannon entropy, bits)**: $H_2(p)$ is the least element
of the range of `priorExpectedLogLossBits p`, attained at the optimal prior belief $q_0^* = p$. -/
theorem isLeast_priorExpectedLogLossBits (p : PMF S) :
    IsLeast (Set.range (priorExpectedLogLossBits p)) (pmfShannonEntropyBits p) :=
  ⟨⟨p, priorExpectedLogLossBits_self p⟩, by
    rintro _ ⟨q, rfl⟩; exact pmfShannonEntropyBits_le_priorExpectedLogLossBits p q⟩

/-- **Eq. (1)–(2) (Infimum characterization of $H_2(p)$)**: the infimum over all beliefs
$q : \mathrm{PMF}\,S$ of the base-2 expected logarithmic loss equals $H_2(p)$. -/
theorem sInf_range_priorExpectedLogLossBits (p : PMF S) :
    sInf (Set.range (priorExpectedLogLossBits p)) = pmfShannonEntropyBits p :=
  (isLeast_priorExpectedLogLossBits p).csInf_eq

/-- **Unique optimality of the true prior belief $q_0^* = p$ (nats)**: when $H(p) < \infty$, a
candidate belief $q$ attains the minimum expected logarithmic loss $H(p)$ if and only if $q = p$.
-/
theorem priorExpectedLogLoss_eq_pmfShannonEntropy_iff {p q : PMF S}
    (hp : pmfShannonEntropy p ≠ ∞) : priorExpectedLogLoss p q = pmfShannonEntropy p ↔ q = p := by
  rw [priorExpectedLogLoss_def, pmfCrossEntropy_eq_pmfShannonEntropy_iff hp, eq_comm]

/-- **Unique optimality of the true prior belief $q_0^* = p$ (bits)**: when $H(p) < \infty$, a
candidate belief $q$ attains the minimum base-2 expected logarithmic loss $H_2(p)$ iff $q = p$. -/
theorem priorExpectedLogLossBits_eq_pmfShannonEntropyBits_iff {p q : PMF S}
    (hp : pmfShannonEntropy p ≠ ∞) :
    priorExpectedLogLossBits p q = pmfShannonEntropyBits p ↔ q = p := by
  have hinv0 : (ENNReal.ofReal (Real.log 2))⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr ofReal_log_two_ne_top
  have hinvT : (ENNReal.ofReal (Real.log 2))⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.mpr ofReal_log_two_ne_zero
  rw [priorExpectedLogLossBits_def, pmfShannonEntropyBits_def, div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.mul_left_inj hinv0 hinvT, pmfCrossEntropy_eq_pmfShannonEntropy_iff hp, eq_comm]

/-- **Eq. (1) ($\arg\min$ characterization)**: when $H(p) < \infty$, a candidate belief $q$
attains the infimum $\inf_{q' \in \mathrm{PMF}\,S} \mathbb{E}_{s \sim p}[-\log_2 q'(s)]$ if and only
if $q = p$. -/
theorem priorExpectedLogLossBits_eq_sInf_iff {p q : PMF S}
    (hp : pmfShannonEntropy p ≠ ∞) :
    priorExpectedLogLossBits p q = sInf (Set.range (priorExpectedLogLossBits p)) ↔ q = p := by
  rw [sInf_range_priorExpectedLogLossBits, priorExpectedLogLossBits_eq_pmfShannonEntropyBits_iff hp]

/-- On a finite alphabet $S$, the prior expected logarithmic loss equals $H(p)$ iff $q = p$. -/
theorem priorExpectedLogLoss_eq_pmfShannonEntropy_iff_of_finite [Finite S] (p q : PMF S) :
    priorExpectedLogLoss p q = pmfShannonEntropy p ↔ q = p := by
  have _ : Fintype S := Fintype.ofFinite S
  exact priorExpectedLogLoss_eq_pmfShannonEntropy_iff
    (pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal p ▸ ENNReal.ofReal_ne_top)

/-- On a finite alphabet $S$, the base-2 prior expected logarithmic loss equals $H_2(p)$ iff
$q = p$. -/
theorem priorExpectedLogLossBits_eq_pmfShannonEntropyBits_iff_of_finite [Finite S] (p q : PMF S) :
    priorExpectedLogLossBits p q = pmfShannonEntropyBits p ↔ q = p := by
  have _ : Fintype S := Fintype.ofFinite S
  exact priorExpectedLogLossBits_eq_pmfShannonEntropyBits_iff
    (pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal p ▸ ENNReal.ofReal_ne_top)

/-- On a finite alphabet $S$, `(pmfShannonEntropyBits p).toReal` equals
`pmfShannonEntropyReal p / Real.log 2`. -/
theorem toReal_pmfShannonEntropyBits [Fintype S] (p : PMF S) :
    (pmfShannonEntropyBits p).toReal = pmfShannonEntropyReal p / Real.log 2 := by
  rw [pmfShannonEntropyBits_def, ENNReal.toReal_div, toReal_pmfShannonEntropy,
    ENNReal.toReal_ofReal log_two_pos.le]

/-- On a finite alphabet $S$ with $\mathrm{supp}(p) \subseteq \mathrm{supp}(q)$,
`(priorExpectedLogLossBits p q).toReal` recovers the finite base-2 sum
$\sum_{s \in S} -p(s) \log_2 q(s)$. -/
theorem toReal_priorExpectedLogLossBits_eq_sum [Fintype S] {p q : PMF S}
    (hsub : p.support ⊆ q.support) :
    (priorExpectedLogLossBits p q).toReal =
      ∑ s : S, -(p s).toReal * Real.logb 2 (q s).toReal := by
  have hsum_nn : 0 ≤ ∑ s : S, -(p s).toReal * Real.log (q s).toReal :=
    Finset.sum_nonneg fun s _ ↦ by
      have hlog : Real.log (q s).toReal ≤ 0 := Real.log_nonpos ENNReal.toReal_nonneg
        (ENNReal.toReal_mono ENNReal.one_ne_top (q.coe_le_one s))
      nlinarith [ENNReal.toReal_nonneg (a := p s)]
  rw [priorExpectedLogLossBits_def, ENNReal.toReal_div, pmfCrossEntropy_fintype hsub,
    ENNReal.toReal_ofReal hsum_nn, ENNReal.toReal_ofReal log_two_pos.le, Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  dsimp only [Real.logb]; ring

/-- Base-2 cross-entropy decomposition on a measurable singleton space $S$:
`priorExpectedLogLossBits p q` equals base-2 Shannon entropy plus base-2 KL divergence. -/
theorem priorExpectedLogLossBits_eq_add_klDiv [MeasurableSpace S]
    [MeasurableSingletonClass S] (p q : PMF S) :
    priorExpectedLogLossBits p q =
      pmfShannonEntropyBits p + klDiv p.toMeasure q.toMeasure / ENNReal.ofReal (Real.log 2) := by
  rw [priorExpectedLogLossBits_def, pmfShannonEntropyBits_def,
    pmfCrossEntropy_eq_pmfShannonEntropy_add_klDiv, ENNReal.add_div]

/-- The true posterior distribution $P_{S \mid Y = y}$ on $S$ given observation $y \in Y$ with
nonzero marginal probability $P_Y(y) \ne 0$ (Section III-A, Eq. 3). -/
def posteriorBelief (p : PMF (S × Y)) (y : Y) (hy : p.map Prod.snd y ≠ 0) : PMF S :=
  (p.fiberCond Prod.snd y hy).map Prod.fst

/-- Definitional unfolding of `posteriorBelief`. -/
lemma posteriorBelief_def (p : PMF (S × Y)) (y : Y) (hy : p.map Prod.snd y ≠ 0) :
    posteriorBelief p y hy = (p.fiberCond Prod.snd y hy).map Prod.fst := by rfl

/-- Pointwise Bayes evaluation of `posteriorBelief`: $P_{S \mid Y = y}(s) = p(s, y) / P_Y(y)$. -/
@[simp, grind =]
theorem posteriorBelief_apply (p : PMF (S × Y)) (y : Y) (hy : p.map Prod.snd y ≠ 0) (s : S) :
    posteriorBelief p y hy s = p (s, y) * (p.map Prod.snd y)⁻¹ := by
  classical
  rw [posteriorBelief_def, PMF.map_apply, tsum_eq_single (s, y)]
  · simp [PMF.fiberCond_apply]
  · rintro ⟨s', y'⟩ hne
    by_cases hs : s = s'
    · subst hs
      have hy' : y' ≠ y := fun h ↦ hne (Prod.ext rfl h)
      simp [PMF.fiberCond_apply, hy']
    · simp [hs]

/-- **Eq. (3) (Optimal posterior belief given $Y = y$, nats)**: for each observation $y \in Y$ with
$P_Y(y) \ne 0$, the conditional expected logarithmic loss is minimized by
$q_y^* = P_{S \mid Y = y}$. -/
theorem pmfShannonEntropy_posteriorBelief_le_priorExpectedLogLoss (p : PMF (S × Y)) (y : Y)
    (hy : p.map Prod.snd y ≠ 0) (q : PMF S) :
    pmfShannonEntropy (posteriorBelief p y hy) ≤
      priorExpectedLogLoss (posteriorBelief p y hy) q :=
  pmfShannonEntropy_le_priorExpectedLogLoss (posteriorBelief p y hy) q

/-- **Eq. (3) (Optimal posterior belief given $Y = y$, bits)**: for each observation $y \in Y$ with
$P_Y(y) \ne 0$, the base-2 conditional expected logarithmic loss is minimized by
$q_y^* = P_{S \mid Y = y}$. -/
theorem isLeast_priorExpectedLogLossBits_posteriorBelief (p : PMF (S × Y)) (y : Y)
    (hy : p.map Prod.snd y ≠ 0) :
    IsLeast (Set.range (priorExpectedLogLossBits (posteriorBelief p y hy)))
      (pmfShannonEntropyBits (posteriorBelief p y hy)) :=
  isLeast_priorExpectedLogLossBits (posteriorBelief p y hy)

/-- **Eq. (3) (Unique optimality of $q_y^* = P_{S \mid Y = y}$)**: on a finite alphabet $S$, a
candidate posterior belief $q$ attains the minimum base-2 conditional expected logarithmic loss iff
$q = P_{S \mid Y = y}$. -/
theorem priorExpectedLogLossBits_posteriorBelief_eq_iff [Finite S] (p : PMF (S × Y)) (y : Y)
    (hy : p.map Prod.snd y ≠ 0) (q : PMF S) :
    priorExpectedLogLossBits (posteriorBelief p y hy) q =
        pmfShannonEntropyBits (posteriorBelief p y hy) ↔ q = posteriorBelief p y hy :=
  priorExpectedLogLossBits_eq_pmfShannonEntropyBits_iff_of_finite (posteriorBelief p y hy) q

private lemma pmfShannonEntropyReal_posteriorBelief [Fintype S] [Fintype Y]
    (p : PMF (S × Y)) (y : Y) (hy : p.map Prod.snd y ≠ 0) :
    pmfShannonEntropyReal (posteriorBelief p y hy) =
      pmfShannonEntropyReal (p.fiberCond Prod.snd y hy) := by
  rw [posteriorBelief_def, pmfShannonEntropyReal_map_eq_iff]
  rintro ⟨s₁, y₁⟩ hz₁ ⟨s₂, y₂⟩ hz₂ hfst
  rw [PMF.support_fiberCond, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff] at hz₁ hz₂
  exact Prod.ext hfst (hz₁.1.trans hz₂.1.symm)

/-- **Eq. (4) (Conditional Shannon entropy as expected minimum posterior logarithmic loss, nats)**:
on finite alphabets $S$ and $Y$, the average over $y \sim P_Y$ of the minimum conditional
logarithmic inference cost $H(P_{S \mid Y = y})$ equals `condEntropyReal p.toMeasure`. -/
theorem expectedMinPosteriorLogLoss_eq_condEntropyReal [Fintype S] [Fintype Y]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (p : PMF (S × Y)) :
    (∑ y : Y, if hy : p.map Prod.snd y ≠ 0 then
        (p.map Prod.snd y).toReal * pmfShannonEntropyReal (posteriorBelief p y hy)
      else 0) = condEntropyReal p.toMeasure := by
  have hfib : (∑ y : Y, if hy : p.map Prod.snd y ≠ 0 then
        (p.map Prod.snd y).toReal * pmfShannonEntropyReal (posteriorBelief p y hy) else 0) =
      ∑ y : Y, if hy : p.map Prod.snd y ≠ 0 then
        (p.map Prod.snd y).toReal * pmfShannonEntropyReal (p.fiberCond Prod.snd y hy) else 0 := by
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs with hy <;> [rw [pmfShannonEntropyReal_posteriorBelief p y hy]; rfl]
  have hjoint : shannonEntropyReal p.toMeasure = pmfShannonEntropyReal p :=
    shannonEntropyReal_toMeasure p
  have hsnd : shannonEntropyReal p.toMeasure.snd = pmfShannonEntropyReal (p.map Prod.snd) := by
    rw [Measure.snd, PMF.toMeasure_map Prod.snd p measurable_snd, shannonEntropyReal_toMeasure]
  linarith [hfib, pmfShannonEntropyReal_grouping p Prod.snd,
    shannonEntropyReal_eq_snd_add_condEntropyReal p.toMeasure]

/-- **Eq. (4) (Conditional Shannon entropy in base-2 bits)**: the average over $y \sim P_Y$ of the
minimum base-2 conditional logarithmic inference cost equals `condEntropyReal p.toMeasure / ln 2`.
-/
theorem expectedMinPosteriorLogLossBits_eq_condEntropyBits [Fintype S] [Fintype Y]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (p : PMF (S × Y)) :
    (∑ y : Y, if hy : p.map Prod.snd y ≠ 0 then
        (p.map Prod.snd y).toReal * (pmfShannonEntropyBits (posteriorBelief p y hy)).toReal
      else 0) = condEntropyReal p.toMeasure / Real.log 2 := by
  rw [← expectedMinPosteriorLogLoss_eq_condEntropyReal p, Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  split_ifs with hy
  · rw [toReal_pmfShannonEntropyBits, mul_div_assoc]
  · simp

/-- **Eq. (4) (Conditional Shannon entropy via explicit optimal posterior belief $q_y^*$)**:
substituting $q_y^* = \mathrm{posteriorBelief}\,p\,y\,hy$ directly into
`priorExpectedLogLossBits (posteriorBelief p y hy) q_y^*` and averaging over $y \sim P_Y$ yields
`condEntropyReal p.toMeasure / Real.log 2`. -/
theorem expectedMinPosteriorLogLossBits_eq_condEntropyBits_of_opt [Fintype S] [Fintype Y]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (p : PMF (S × Y)) :
    (∑ y : Y, if hy : p.map Prod.snd y ≠ 0 then
        (p.map Prod.snd y).toReal *
          (priorExpectedLogLossBits (posteriorBelief p y hy) (posteriorBelief p y hy)).toReal
      else 0) = condEntropyReal p.toMeasure / Real.log 2 := by
  simp only [priorExpectedLogLossBits_self]
  exact expectedMinPosteriorLogLossBits_eq_condEntropyBits p

/-- Expected inference cost gain $\Delta C = H(S) - H(S \mid Y)$ (in nats) of a joint measure
$\rho$ on $S \times Y$ (Section III-A, Eq. 5). -/
def inferenceCostGain [Fintype S] [Fintype Y] [MeasurableSpace S] [MeasurableSpace Y]
    (ρ : Measure (S × Y)) : ℝ := shannonEntropyReal ρ.fst - condEntropyReal ρ

/-- Definitional unfolding of `inferenceCostGain`. -/
lemma inferenceCostGain_def [Fintype S] [Fintype Y] [MeasurableSpace S] [MeasurableSpace Y]
    (ρ : Measure (S × Y)) : inferenceCostGain ρ = shannonEntropyReal ρ.fst - condEntropyReal ρ := by
  rfl

/-- Base-2 (bits) expected inference cost gain $\Delta C^{(2)} = (H(S) - H(S \mid Y)) / \ln 2$
of a joint measure $\rho$ on $S \times Y$ (Section III-A, Eq. 5). -/
def inferenceCostGainBits [Fintype S] [Fintype Y] [MeasurableSpace S] [MeasurableSpace Y]
    (ρ : Measure (S × Y)) : ℝ := inferenceCostGain ρ / Real.log 2

/-- Definitional unfolding of `inferenceCostGainBits`. -/
lemma inferenceCostGainBits_def [Fintype S] [Fintype Y] [MeasurableSpace S] [MeasurableSpace Y]
    (ρ : Measure (S × Y)) : inferenceCostGainBits ρ = inferenceCostGain ρ / Real.log 2 := by rfl

/-- Random-variable expected inference cost gain $\Delta C_P(S; Y) = H_P(S) - H_P(S \mid Y)$ under
a measure $P$ on $\Omega$ (Section III-A, Eq. 5). -/
def inferenceCostGainRV [MeasurableSpace Ω] [Fintype S] [Fintype Y] [MeasurableSpace S]
    [MeasurableSpace Y] (U : Ω → S) (V : Ω → Y) (P : Measure Ω) : ℝ :=
  shannonEntropyRVReal U P - condEntropyRVReal U V P

/-- Definitional unfolding of `inferenceCostGainRV`. -/
lemma inferenceCostGainRV_def [MeasurableSpace Ω] [Fintype S] [Fintype Y] [MeasurableSpace S]
    [MeasurableSpace Y] (U : Ω → S) (V : Ω → Y) (P : Measure Ω) :
    inferenceCostGainRV U V P = shannonEntropyRVReal U P - condEntropyRVReal U V P := by rfl

/-- **Eq. (5)–(6) (`\label{eq_delta}`, nats)**: the expected inference cost gain
$\Delta C = H(S) - H(S \mid Y)$ equals the mutual information $(I(\rho))_{\mathbb{R}}$. -/
theorem inferenceCostGain_eq_toReal_mutualInfo [Fintype S] [Fintype Y] [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (ρ : Measure (S × Y)) [IsProbabilityMeasure ρ] :
    inferenceCostGain ρ = (mutualInfo ρ).toReal := by
  rw [inferenceCostGain_def, toReal_mutualInfo_eq ρ,
    shannonEntropyReal_eq_snd_add_condEntropyReal ρ]; ring

/-- **Eq. (6) (`\label{eq_delta}`, nats)**: the expected inference cost gain equals the KL
divergence $(D_{\mathrm{KL}}(\rho \parallel \rho_S \otimes \rho_Y))_{\mathbb{R}}$. -/
theorem inferenceCostGain_eq_toReal_klDiv [Fintype S] [Fintype Y] [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (ρ : Measure (S × Y)) [IsProbabilityMeasure ρ] :
    inferenceCostGain ρ = (klDiv ρ (ρ.fst.prod ρ.snd)).toReal := by
  rw [inferenceCostGain_eq_toReal_mutualInfo, mutualInfo_def]

/-- Non-negativity of the expected inference cost gain: $\Delta C \ge 0$. -/
theorem inferenceCostGain_nonneg [Fintype S] [Fintype Y] [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (ρ : Measure (S × Y)) [IsProbabilityMeasure ρ] : 0 ≤ inferenceCostGain ρ := by
  rw [inferenceCostGain_eq_toReal_mutualInfo]; exact ENNReal.toReal_nonneg

/-- The expected inference cost gain vanishes ($\Delta C = 0$) if and only if $S$ and $Y$ are
statistically independent ($\rho = \rho_S \otimes \rho_Y$). -/
theorem inferenceCostGain_eq_zero_iff [Fintype S] [Fintype Y] [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (ρ : Measure (S × Y)) [IsProbabilityMeasure ρ] :
    inferenceCostGain ρ = 0 ↔ ρ = ρ.fst.prod ρ.snd := by
  rw [inferenceCostGain_eq_toReal_mutualInfo, ENNReal.toReal_eq_zero_iff,
    or_iff_left (mutualInfo_ne_top_of_fintype ρ), mutualInfo_eq_zero_iff]

/-- **Eq. (5)–(6) for random variables**: $\Delta C_P(S; Y) = (I_P(S; Y))_{\mathbb{R}}$. -/
theorem inferenceCostGainRV_eq_toReal_mutualInfoRV [MeasurableSpace Ω] [Fintype S] [Fintype Y]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {U : Ω → S} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    inferenceCostGainRV U V P = (mutualInfoRV U V P).toReal := by
  rw [inferenceCostGainRV_def]
  exact (toReal_mutualInfoRV_eq_sub_condEntropyRVReal hU hV).symm

/-- Non-negativity of random-variable inference cost gain: $0 \le \Delta C_P(S; Y)$. -/
theorem inferenceCostGainRV_nonneg [MeasurableSpace Ω] [Fintype S] [Fintype Y]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {U : Ω → S} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) : 0 ≤ inferenceCostGainRV U V P := by
  rw [inferenceCostGainRV_eq_toReal_mutualInfoRV hU hV]; exact ENNReal.toReal_nonneg

/-- Random-variable inference cost gain vanishes iff $U$ and $V$ are independent under $P$. -/
theorem inferenceCostGainRV_eq_zero_iff_indepFun [MeasurableSpace Ω] [Fintype S] [Fintype Y]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {U : Ω → S} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    inferenceCostGainRV U V P = 0 ↔ U ⟂ᵢ[P] V := by
  rw [inferenceCostGainRV_eq_toReal_mutualInfoRV hU hV, ENNReal.toReal_eq_zero_iff,
    or_iff_left (mutualInfoRV_ne_top_of_fintype U V P),
    mutualInfoRV_eq_zero_iff_indepFun hU hV]

end PrivacyAndUtilityMetric

/-! ### Section III-B: Base-2 KL Divergence and Mutual Information (Eqs. 7–8) -/

section BaseTwoDivergences

variable {Ω S Y : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace Y]

/-- Extended base-2 (bits) Kullback–Leibler divergence
$D_{\mathrm{KL}}^{(2)}(P \parallel Q) = D_{\mathrm{KL}}(P \parallel Q) / \ln 2 \in [0, \infty]$
(Section III-B, Eq. 7). Taking values in `ℝ≥0∞` preserves $+\infty$ faithfully. -/
def klDivBits (P Q : Measure Ω) : ℝ≥0∞ := klDiv P Q / ENNReal.ofReal (Real.log 2)

/-- Definitional unfolding of `klDivBits`. -/
lemma klDivBits_def (P Q : Measure Ω) :
    klDivBits P Q = klDiv P Q / ENNReal.ofReal (Real.log 2) := by rfl

/-- Extended base-2 (bits) mutual information
$I^{(2)}(\rho) = I(\rho) / \ln 2 \in [0, \infty]$ (Section III-B, Eq. 8). -/
def mutualInfoBits (ρ : Measure (S × Y)) : ℝ≥0∞ := mutualInfo ρ / ENNReal.ofReal (Real.log 2)

/-- Definitional unfolding of `mutualInfoBits`. -/
lemma mutualInfoBits_def (ρ : Measure (S × Y)) :
    mutualInfoBits ρ = mutualInfo ρ / ENNReal.ofReal (Real.log 2) := by rfl

/-- `klDivBits P Q` is finite if and only if `klDiv P Q` is finite. -/
theorem klDivBits_ne_top_iff {P Q : Measure Ω} : klDivBits P Q ≠ ∞ ↔ klDiv P Q ≠ ∞ := by
  have hinv0 : (ENNReal.ofReal (Real.log 2))⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr ofReal_log_two_ne_top
  have hinvT : (ENNReal.ofReal (Real.log 2))⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.mpr ofReal_log_two_ne_zero
  rw [klDivBits_def, div_eq_mul_inv, ne_eq, ENNReal.mul_eq_top]
  simp [hinv0, hinvT]

/-- `mutualInfoBits ρ` is finite if and only if `mutualInfo ρ` is finite. -/
theorem mutualInfoBits_ne_top_iff {ρ : Measure (S × Y)} :
    mutualInfoBits ρ ≠ ∞ ↔ mutualInfo ρ ≠ ∞ := by
  have hinv0 : (ENNReal.ofReal (Real.log 2))⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr ofReal_log_two_ne_top
  have hinvT : (ENNReal.ofReal (Real.log 2))⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.mpr ofReal_log_two_ne_zero
  rw [mutualInfoBits_def, div_eq_mul_inv, ne_eq, ENNReal.mul_eq_top]
  simp [hinv0, hinvT]

/-- Real-valued conversion `(klDivBits P Q).toReal = (klDiv P Q).toReal / Real.log 2`. -/
theorem toReal_klDivBits (P Q : Measure Ω) :
    (klDivBits P Q).toReal = (klDiv P Q).toReal / Real.log 2 := by
  rw [klDivBits_def, ENNReal.toReal_div, ENNReal.toReal_ofReal log_two_pos.le]

/-- Real-valued conversion `(mutualInfoBits ρ).toReal = (mutualInfo ρ).toReal / Real.log 2`. -/
theorem toReal_mutualInfoBits (ρ : Measure (S × Y)) :
    (mutualInfoBits ρ).toReal = (mutualInfo ρ).toReal / Real.log 2 := by
  rw [mutualInfoBits_def, ENNReal.toReal_div, ENNReal.toReal_ofReal log_two_pos.le]

/-- **Eq. (7)**: `klDivBits P P = 0` for every $\sigma$-finite measure `P`. -/
@[simp, grind =]
theorem klDivBits_self (P : Measure Ω) [SigmaFinite P] : klDivBits P P = 0 := by
  rw [klDivBits_def, klDiv_self, ENNReal.zero_div]

/-- **Eq. (7)**: unconditionally for finite measures `P, Q`, base-2 KL divergence
vanishes iff `P = Q`. -/
theorem klDivBits_eq_zero_iff {P Q : Measure Ω} [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    klDivBits P Q = 0 ↔ P = Q := by
  rw [klDivBits_def, ENNReal.div_eq_zero_iff, or_iff_left ofReal_log_two_ne_top, klDiv_eq_zero_iff]

/-- **Eq. (7)**: when $D_{\mathrm{KL}}(P \parallel Q) < \infty$, the real value
of `klDivBits P Q` equals the $P$-expectation of $\log_2(\mathrm{d}P / \mathrm{d}Q)$. -/
theorem toReal_klDivBits_eq_integral_logb {P Q : Measure Ω} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hkl : klDiv P Q ≠ ∞) :
    (klDivBits P Q).toReal = ∫ x, Real.logb 2 (P.rnDeriv Q x).toReal ∂P := by
  obtain ⟨hPQ, _⟩ := klDiv_ne_top_iff.mp hkl
  rw [toReal_klDivBits, toReal_klDiv_of_measure_eq hPQ (by simp), ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only [Real.logb]; rw [llr_def]

/-- **Eq. (7) with densities**: for probability measures $P = p\,\mathrm{d}\mu$
and $Q = q\,\mathrm{d}\mu$ with $D_{\mathrm{KL}}(P \parallel Q) < \infty$ with respect to a
$\sigma$-finite reference measure $\mu$,
$(D_{\mathrm{KL}}^{(2)}(P \parallel Q))_{\mathbb{R}} = \int p(x)\log_2(p(x)/q(x))\,\mathrm{d}\mu$.
-/
theorem toReal_klDivBits_withDensity_eq_integral {μ : Measure Ω} [SigmaFinite μ]
    {p q : Ω → ℝ≥0∞} (hp_meas : Measurable p) (hq_meas : Measurable q)
    (hp_ne : ∀ᵐ x ∂μ, p x ≠ ∞) (hq_ne : ∀ᵐ x ∂μ, q x ≠ ∞)
    [IsProbabilityMeasure (μ.withDensity p)] [IsProbabilityMeasure (μ.withDensity q)]
    (hkl : klDiv (μ.withDensity p) (μ.withDensity q) ≠ ∞) :
    (klDivBits (μ.withDensity p) (μ.withDensity q)).toReal =
      ∫ x, (p x).toReal * Real.logb 2 ((p x).toReal / (q x).toReal) ∂μ := by
  have hPQ : μ.withDensity p ≪ μ.withDensity q := (klDiv_ne_top_iff.mp hkl).1
  have hq0_meas : MeasurableSet (q ⁻¹' {0}) := hq_meas (measurableSet_singleton 0)
  have hsupp : ∀ᵐ x ∂μ, p x ≠ 0 → q x ≠ 0 := by
    have hzero : (μ.withDensity q) (q ⁻¹' {0}) = 0 := by
      rw [withDensity_apply _ hq0_meas]
      exact setLIntegral_eq_zero hq0_meas (fun x hx ↦ hx)
    have hpzero : (μ.withDensity p) (q ⁻¹' {0}) = 0 := hPQ hzero
    rw [withDensity_apply _ hq0_meas, lintegral_eq_zero_iff hp_meas] at hpzero
    filter_upwards [(ae_restrict_iff' hq0_meas).mp hpzero] with x hx hp0 hq0
    exact hp0 (hx hq0)
  have hrn_p : (μ.withDensity p).rnDeriv μ =ᵐ[μ] p := Measure.rnDeriv_withDensity μ hp_meas
  have hrn_q : (μ.withDensity q).rnDeriv μ =ᵐ[μ] q := Measure.rnDeriv_withDensity μ hq_meas
  have h1 := Measure.rnDeriv_mul_rnDeriv
    (μ := μ.withDensity p) (ν := μ.withDensity q) (κ := μ) hPQ
  have hae_on_p : ∀ᵐ x ∂μ, p x ≠ 0 →
      (μ.withDensity p).rnDeriv (μ.withDensity q) x = p x / q x := by
    filter_upwards [hrn_p, hrn_q, hq_ne, hsupp, h1] with x hxp hxq hqn hsup hmul hp0
    have hq0 : q x ≠ 0 := hsup hp0
    have hmul' : q x * (μ.withDensity p).rnDeriv (μ.withDensity q) x = p x := by
      rw [mul_comm]; simpa [Pi.mul_apply, hxp, hxq] using hmul
    exact (ENNReal.eq_div_iff hq0 hqn).mpr hmul'
  rw [toReal_klDivBits_eq_integral_logb hkl,
    integral_withDensity_eq_integral_toReal_smul hp_meas (hp_ne.mono fun _ h ↦ h.lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [hae_on_p, hp_ne, hq_ne] with x hxeq hpn hqn
  by_cases hp0 : p x = 0
  · simp [hp0]
  · rw [smul_eq_mul, hxeq hp0, ENNReal.toReal_div]

/-- **Eq. (8)**: base-2 mutual information equals the base-2 KL divergence
between the joint measure and the product of its marginals. -/
theorem mutualInfoBits_eq_klDivBits (ρ : Measure (S × Y)) :
    mutualInfoBits ρ = klDivBits ρ (ρ.fst.prod ρ.snd) := by
  rw [mutualInfoBits_def, klDivBits_def, mutualInfo_def]

/-- **Eq. (8)**: when $I(\rho) < \infty$, the real value of `mutualInfoBits ρ`
equals $\mathbb{E}_\rho[\log_2(\mathrm{d}\rho / \mathrm{d}(\rho_S \otimes \rho_Y))]$. -/
theorem toReal_mutualInfoBits_eq_integral_logb {ρ : Measure (S × Y)} [IsProbabilityMeasure ρ]
    (hmi : mutualInfo ρ ≠ ∞) :
    (mutualInfoBits ρ).toReal =
      ∫ z, Real.logb 2 (ρ.rnDeriv (ρ.fst.prod ρ.snd) z).toReal ∂ρ := by
  rw [mutualInfoBits_eq_klDivBits]
  exact toReal_klDivBits_eq_integral_logb (by rwa [← mutualInfo_def])

/-- **Eq. (6) & Eq. (8) with densities**: for a joint
probability measure $\rho = (\mu_S \otimes \mu_Y).\mathrm{withDensity}\,p$ with marginals
$\rho_S = \mu_S.\mathrm{withDensity}\,p_S$ and $\rho_Y = \mu_Y.\mathrm{withDensity}\,p_Y$ and
$I(\rho) < \infty$,
$(I^{(2)}(\rho))_{\mathbb{R}} = \int p(s,y)\log_2\frac{p(s,y)}{p_S(s)p_Y(y)}\,\mathrm{d}(\mu_S
\otimes \mu_Y)$.
-/
theorem toReal_mutualInfoBits_withDensity_eq_integral {μS : Measure S} {μY : Measure Y}
    [SigmaFinite μS] [SigmaFinite μY] {ρ : Measure (S × Y)} [IsProbabilityMeasure ρ]
    {p : S × Y → ℝ≥0∞} {pS : S → ℝ≥0∞} {pY : Y → ℝ≥0∞}
    (hp_meas : Measurable p) (hpS_meas : Measurable pS) (hpY_meas : Measurable pY)
    (hp_ne : ∀ᵐ z ∂(μS.prod μY), p z ≠ ∞)
    (hpS_ne : ∀ᵐ s ∂μS, pS s ≠ ∞) (hpY_ne : ∀ᵐ y ∂μY, pY y ≠ ∞)
    (hρ : ρ = (μS.prod μY).withDensity p)
    (hfst : ρ.fst = μS.withDensity pS) (hsnd : ρ.snd = μY.withDensity pY)
    (hmi : mutualInfo ρ ≠ ∞) :
    (mutualInfoBits ρ).toReal =
      ∫ z : S × Y, (p z).toReal * Real.logb 2 ((p z).toReal / ((pS z.1).toReal * (pY z.2).toReal))
        ∂(μS.prod μY) := by
  let q : S × Y → ℝ≥0∞ := fun z ↦ pS z.1 * pY z.2
  have hq_meas : Measurable q := (hpS_meas.comp measurable_fst).mul (hpY_meas.comp measurable_snd)
  have hq_ne : ∀ᵐ z ∂(μS.prod μY), q z ≠ ∞ := by
    have hS0 : (μS.prod μY) ({s | pS s = ∞} ×ˢ univ) = 0 := by
      rw [Measure.prod_prod, show {s | pS s = ∞} = {s | ¬pS s ≠ ∞} by ext; simp,
        ae_iff.mp hpS_ne, zero_mul]
    have hY0 : (μS.prod μY) (univ ×ˢ {y | pY y = ∞}) = 0 := by
      rw [Measure.prod_prod, show {y | pY y = ∞} = {y | ¬pY y ≠ ∞} by ext; simp,
        ae_iff.mp hpY_ne, mul_zero]
    have hS_set : {z : S × Y | ¬pS z.1 ≠ ∞} = {s | pS s = ∞} ×ˢ univ := by ext z; simp
    have hY_set : {z : S × Y | ¬pY z.2 ≠ ∞} = univ ×ˢ {y | pY y = ∞} := by ext z; simp
    have hS_ae : ∀ᵐ z ∂(μS.prod μY), pS z.1 ≠ ∞ := by rw [ae_iff, hS_set]; exact hS0
    have hY_ae : ∀ᵐ z ∂(μS.prod μY), pY z.2 ≠ ∞ := by rw [ae_iff, hY_set]; exact hY0
    filter_upwards [hS_ae, hY_ae] with z h1 h2
    exact ENNReal.mul_ne_top h1 h2
  have hprod : ρ.fst.prod ρ.snd = (μS.prod μY).withDensity q := by
    rw [hfst, hsnd, prod_withDensity hpS_meas hpY_meas]
  have hp_prob : IsProbabilityMeasure ((μS.prod μY).withDensity p) := hρ ▸ inferInstance
  have hq_prob : IsProbabilityMeasure ((μS.prod μY).withDensity q) := hprod ▸ inferInstance
  have hkl : klDiv ((μS.prod μY).withDensity p) ((μS.prod μY).withDensity q) ≠ ∞ := by
    rwa [← hprod, ← hρ, ← mutualInfo_def]
  rw [mutualInfoBits_eq_klDivBits, hprod, hρ,
    toReal_klDivBits_withDensity_eq_integral hp_meas hq_meas hp_ne hq_ne hkl]
  simp only [q, ENNReal.toReal_mul]

/-- **Eq. (5)–(6) (`\label{eq_delta}`, bits)**: on finite alphabets, base-2 expected inference cost
gain equals `(mutualInfoBits ρ).toReal`. -/
theorem inferenceCostGainBits_eq_toReal_mutualInfoBits [Fintype S] [Fintype Y]
    [MeasurableSingletonClass S] [MeasurableSingletonClass Y]
    (ρ : Measure (S × Y)) [IsProbabilityMeasure ρ] :
    inferenceCostGainBits ρ = (mutualInfoBits ρ).toReal := by
  rw [inferenceCostGainBits_def, inferenceCostGain_eq_toReal_mutualInfo, toReal_mutualInfoBits]

/-- **Eq. (6) (`\label{eq_delta}`, bits)**: on finite alphabets, base-2 expected inference cost
gain equals `(klDivBits ρ (ρ.fst.prod ρ.snd)).toReal`. -/
theorem inferenceCostGainBits_eq_toReal_klDivBits [Fintype S] [Fintype Y]
    [MeasurableSingletonClass S] [MeasurableSingletonClass Y]
    (ρ : Measure (S × Y)) [IsProbabilityMeasure ρ] :
    inferenceCostGainBits ρ = (klDivBits ρ (ρ.fst.prod ρ.snd)).toReal := by
  rw [inferenceCostGainBits_eq_toReal_mutualInfoBits, mutualInfoBits_eq_klDivBits]

end BaseTwoDivergences

section BaseTwoPrivacyUtilityBridge

variable {S Y : Type*}

/-- Non-negativity of the base-2 expected inference cost gain: $\Delta C^{(2)} \ge 0$. -/
theorem inferenceCostGainBits_nonneg [Fintype S] [Fintype Y] [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (ρ : Measure (S × Y)) [IsProbabilityMeasure ρ] : 0 ≤ inferenceCostGainBits ρ := by
  rw [inferenceCostGainBits_eq_toReal_mutualInfoBits]
  exact ENNReal.toReal_nonneg

/-- The base-2 expected inference cost gain vanishes ($\Delta C^{(2)} = 0$) if and only if $S$
and $Y$ are statistically independent ($\rho = \rho_S \otimes \rho_Y$). -/
theorem inferenceCostGainBits_eq_zero_iff [Fintype S] [Fintype Y] [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (ρ : Measure (S × Y)) [IsProbabilityMeasure ρ] :
    inferenceCostGainBits ρ = 0 ↔ ρ = ρ.fst.prod ρ.snd := by
  rw [inferenceCostGainBits_def, div_eq_zero_iff, or_iff_left log_two_pos.ne',
    inferenceCostGain_eq_zero_iff]

/-- **Eqs. (1)–(6) unified in base 2**: for any finite-alphabet joint distribution
`p : PMF (S × Y)`, `inferenceCostGainBits p.toMeasure` equals the optimal prior expected base-2
logarithmic loss minus the marginal average of the optimal posterior expected base-2 logarithmic
loss. -/
theorem inferenceCostGainBits_toMeasure_eq_sub [Fintype S] [Fintype Y] [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (p : PMF (S × Y)) :
    inferenceCostGainBits p.toMeasure =
      (priorExpectedLogLossBits (p.map Prod.fst) (p.map Prod.fst)).toReal -
        ∑ y : Y, if hy : p.map Prod.snd y ≠ 0 then
          (p.map Prod.snd y).toReal *
            (priorExpectedLogLossBits (posteriorBelief p y hy) (posteriorBelief p y hy)).toReal
        else 0 := by
  have hfst : shannonEntropyReal p.toMeasure.fst = pmfShannonEntropyReal (p.map Prod.fst) := by
    rw [Measure.fst, PMF.toMeasure_map Prod.fst p measurable_fst, shannonEntropyReal_toMeasure]
  rw [inferenceCostGainBits_def, inferenceCostGain_def, sub_div, hfst,
    ← toReal_pmfShannonEntropyBits, ← priorExpectedLogLossBits_self,
    expectedMinPosteriorLogLossBits_eq_condEntropyBits_of_opt]

/-- Non-vacuity witness for Section III-A on `Bool × Bool`: there exist a joint distribution `p₁`
with exact 1-bit positive inference cost gain (`inferenceCostGainBits p₁.toMeasure = 1`) and a
product distribution `p₂` with zero inference cost gain. -/
theorem exists_inferenceCostGainBits_pos_and_zero :
    ∃ p₁ p₂ : PMF (Bool × Bool),
      inferenceCostGainBits p₁.toMeasure = 1 ∧
        0 < inferenceCostGainBits p₁.toMeasure ∧
        inferenceCostGainBits p₂.toMeasure = 0 := by
  let p₁ : PMF (Bool × Bool) := (PMF.uniformFintype Bool).map (fun b ↦ (b, b))
  let p₂ : PMF (Bool × Bool) := (PMF.uniformFintype Bool).prod (PMF.uniformFintype Bool)
  have hu : (PMF.uniformFintype Bool).toMeasure = uniformBoolMeasure := by
    rw [Measure.ext_iff_singleton]
    intro b
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b),
      PMF.uniformFintype_apply, Fintype.card_bool, uniformBoolMeasure_singleton]
    norm_num
  have h1 : inferenceCostGainBits p₁.toMeasure = 1 := by
    have hdiag : p₁.toMeasure = diagonalBoolMeasure := by
      dsimp only [p₁]
      rw [← PMF.toMeasure_map (fun b ↦ (b, b)) (PMF.uniformFintype Bool)
        (measurable_id.prodMk measurable_id), hu, ← diagonalBoolMeasure_def]
    rw [hdiag, inferenceCostGainBits_eq_toReal_mutualInfoBits, toReal_mutualInfoBits,
      mutualInfo_diagonalBoolMeasure, ENNReal.toReal_ofReal log_two_pos.le,
      div_self log_two_pos.ne']
  have h2 : inferenceCostGainBits p₂.toMeasure = 0 := by
    rw [inferenceCostGainBits_eq_zero_iff]
    have hprod : p₂.toMeasure =
        (PMF.uniformFintype Bool).toMeasure.prod (PMF.uniformFintype Bool).toMeasure := by
      rw [Measure.ext_iff_singleton]
      rintro ⟨b₁, b₂⟩
      dsimp only [p₂]
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton (b₁, b₂)), PMF.prod_apply,
        ← Set.singleton_prod_singleton, Measure.prod_prod,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b₁),
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b₂)]
    rw [hprod, Measure.fst_prod, Measure.snd_prod]
  exact ⟨p₁, p₂, h1, by linarith [h1], h2⟩

end BaseTwoPrivacyUtilityBridge

end Papers.arxiv_2112_09651
