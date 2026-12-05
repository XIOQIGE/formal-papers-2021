module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stelios Louka, Christos Kourtellaris,
   Charalambos D. Charalambous, "Feedback Capacity Formulas of AGN Channels Driven by
   Nonstationary Autoregressive Moving Average Noise", arXiv:2106.04969 (v1),
   https://arxiv.org/abs/2106.04969. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_04969.FiniteHorizon
public import Papers.arxiv_2106_04969.AdmissibleCapacity

import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Nonfeedback Achievable Rates of IID Inputs and Literature Comparisons

Closed-form steady-state Riccati variance and achievable rate of zero-feedback i.i.d. Gaussian
channel inputs $X_t \sim \mathcal{N}(0, \kappa)$, operational achievability in the Cover–Pombra
finite-block model independent of initial noise state $S_0 = s$, zero-innovation degeneracy of
feedback policies with $K_{Z,t} = 0$, and analytical comparison against Butman's polynomial root
bound on unstable $\mathrm{AR}(c)$ channels under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2106_04969.nonFeedbackH`, `Papers.arxiv_2106_04969.nonFeedbackARE`,
  `Papers.arxiv_2106_04969.nonFeedbackRate`: closed-form quadratic Riccati parameter, steady
  error covariance, and i.i.d. nonfeedback achievable rate.
- `Papers.arxiv_2106_04969.zero_kappa_mem_admissibleSetPower`,
  `Papers.arxiv_2106_04969.uniqueStabilizingARE_zero_eq_quadratic`,
  `Papers.arxiv_2106_04969.nonFeedbackRate_eq_tiRate`,
  `Papers.arxiv_2106_04969.nonFeedbackRate_pos`,
  `Papers.arxiv_2106_04969.nonFeedbackRate_le_tiFeedbackCapacity`,
  `Papers.arxiv_2106_04969.thmnf_nonFeedbackRate`: admissibility of $(0, \kappa)$, quadratic
  and degenerate $c = a$ closed forms, $\mathrm{MA}(a)$ and $\mathrm{AR}(c)$ specializations, and
  achievability below `tiFeedbackCapacity`.
- `Papers.arxiv_2106_04969.kfToCPInput_zero_const`, `Papers.arxiv_2106_04969.cpPower_iid`,
  `Papers.arxiv_2106_04969.cpMutualInfo_iid_eq_seqInfo`,
  `Papers.arxiv_2106_04969.cpMutualInfo_iid_div_n_le`,
  `Papers.arxiv_2106_04969.tendsto_cpMutualInfo_iid_div_n`: exact Cover–Pombra embedding of
  `CPInput.iid` and initial-state-independent convergence of normalized finite-block mutual
  information to `nonFeedbackRate`.
- `Papers.arxiv_2106_04969.dreSeq_zero_kZSeq`, `Papers.arxiv_2106_04969.seqInfo_zero_kZSeq`,
  `Papers.arxiv_2106_04969.zero_innov_admissible_trivial`: vanishing mutual information and
  steady-state rate of zero-innovation feedback policies.
- `Papers.arxiv_2106_04969.IsButmanRoot`, `Papers.arxiv_2106_04969.existsUnique_isButmanRoot`,
  `Papers.arxiv_2106_04969.butmanChi`, `Papers.arxiv_2106_04969.butmanLowerBound`,
  `Papers.arxiv_2106_04969.butmanLowerBound_lt_nonFeedbackRate_ar`,
  `Papers.arxiv_2106_04969.tendsto_nonFeedbackRate_sub_butmanLowerBound_atTop`: unique positive
  root of Butman's quartic equation and strict superiority of i.i.d. nonfeedback inputs over
  Butman's rate on unstable $\mathrm{AR}(c)$ noise.

## Source correspondence

- Section 1.1 (`\ref{AR}`, `\ref{MA}`, `\ref{butman_cs_2}`–`\ref{butman_cs_3}`,
  Remark `\ref{rem:zi}`, `\ref{kim_in_2}`–`\ref{kim_in_3}`), Section 1.2 (L510 comparison on
  unstable $\mathrm{AR}(c)$ noise), and Section 2.4 (Theorem `\ref{thmnf}`, `\ref{nf_888}`) of
  `FB_Capacity_AGN_ARMA_Noise_2021-02-02.tex`
  (`arXiv:2106.04969v1`).
-/

@[expose] public section

namespace Papers.arxiv_2106_04969

open scoped Topology

/-! ### 1. Nonfeedback strategy `(0, κ)`, quadratic ARE closed form, and achievable rate -/

section NonFeedbackRiccati

/-- Auxiliary linear-in-$\kappa$ Riccati coefficient
$h = \kappa (1 - c^2) + K_W (1 - a^2)$ for zero-feedback i.i.d. inputs ($\Lambda^\infty = 0$). -/
def nonFeedbackH (a c kW κ : ℝ) : ℝ := κ * (1 - c ^ 2) + kW * (1 - a ^ 2)

/-- Definitional unfolding of `nonFeedbackH`. -/
theorem nonFeedbackH_def (a c kW κ : ℝ) :
    nonFeedbackH a c kW κ = κ * (1 - c ^ 2) + kW * (1 - a ^ 2) := rfl

/-- Evaluation of `nonFeedbackH`. -/
@[simp, grind =]
theorem nonFeedbackH_apply (a c kW κ : ℝ) :
    nonFeedbackH a c kW κ = κ * (1 - c ^ 2) + kW * (1 - a ^ 2) := rfl

/-- Closed-form algebraic Riccati variance $K^\infty$ for zero-feedback i.i.d. inputs
$(\Lambda^\infty, K_Z^\infty) = (0, \kappa)$, given by the positive root of the quadratic ARE when
$c \neq a$ and by the linear fixed point when $c = a$. -/
noncomputable def nonFeedbackARE (a c kW κ : ℝ) : ℝ :=
  if c = a then kW * κ / ((1 - a ^ 2) * (κ + kW))
  else (-nonFeedbackH a c kW κ + √(nonFeedbackH a c kW κ ^ 2 + 4 * (c - a) ^ 2 * kW * κ)) /
    (2 * (c - a) ^ 2)

/-- Definitional unfolding of `nonFeedbackARE`. -/
theorem nonFeedbackARE_def (a c kW κ : ℝ) :
    nonFeedbackARE a c kW κ =
      if c = a then kW * κ / ((1 - a ^ 2) * (κ + kW))
      else (-nonFeedbackH a c kW κ + √(nonFeedbackH a c kW κ ^ 2 + 4 * (c - a) ^ 2 * kW * κ)) /
        (2 * (c - a) ^ 2) := rfl

/-- Evaluation of `nonFeedbackARE`. -/
@[simp, grind =]
theorem nonFeedbackARE_apply (a c kW κ : ℝ) :
    nonFeedbackARE a c kW κ =
      if c = a then kW * κ / ((1 - a ^ 2) * (κ + kW))
      else (-nonFeedbackH a c kW κ + √(nonFeedbackH a c kW κ ^ 2 + 4 * (c - a) ^ 2 * kW * κ)) /
        (2 * (c - a) ^ 2) := rfl

/-- Quadratic closed form of `nonFeedbackARE` when $c \neq a$. -/
theorem nonFeedbackARE_of_ne {a c : ℝ} (kW κ : ℝ) (hc : c ≠ a) :
    nonFeedbackARE a c kW κ =
      (-nonFeedbackH a c kW κ + √(nonFeedbackH a c kW κ ^ 2 + 4 * (c - a) ^ 2 * kW * κ)) /
        (2 * (c - a) ^ 2) := by
  rw [nonFeedbackARE_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hc)]

/-- Degenerate closed form of `nonFeedbackARE` when $c = a$. -/
theorem nonFeedbackARE_self (a kW κ : ℝ) :
    nonFeedbackARE a a kW κ = kW * κ / ((1 - a ^ 2) * (κ + kW)) := by
  simp [nonFeedbackARE_apply]

/-- Steady-state achievable information rate
$C_{LB}^{\infty,\mathrm{nfb}}(\kappa) = \frac{1}{2} \log\bigl(((c - a)^2 K^\infty + \kappa + K_W)
/ K_W\bigr)$ of zero-feedback i.i.d. Gaussian channel inputs $X_t \sim \mathcal{N}(0, \kappa)$. -/
noncomputable def nonFeedbackRate (a c kW κ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (((c - a) ^ 2 * uniqueStabilizingARE a c kW 0 κ + κ + kW) / kW)

/-- Definitional unfolding of `nonFeedbackRate`. -/
theorem nonFeedbackRate_def (a c kW κ : ℝ) :
    nonFeedbackRate a c kW κ =
      (1 / 2 : ℝ) * Real.log (((c - a) ^ 2 * uniqueStabilizingARE a c kW 0 κ + κ + kW) / kW) :=
  rfl

/-- Evaluation of `nonFeedbackRate`. -/
@[simp, grind =]
theorem nonFeedbackRate_apply (a c kW κ : ℝ) :
    nonFeedbackRate a c kW κ =
      (1 / 2 : ℝ) * Real.log (((c - a) ^ 2 * uniqueStabilizingARE a c kW 0 κ + κ + kW) / kW) :=
  rfl

/-- Detectability characterization at zero feedback ($\Lambda = 0$): either $c \neq a$ or
$|c| < 1$. -/
theorem isDetectable_zero_iff (a c : ℝ) : IsDetectable a c 0 ↔ c ≠ a ∨ |c| < 1 := by
  rw [isDetectable_iff, obsMatrixC_apply, zero_add, sub_ne_zero]

/-- Stabilizability characterization at zero feedback ($\Lambda = 0$) when $K_W > 0$ and
$\kappa \ge 0$: either $0 < \kappa$ or $|a| < 1$. -/
theorem isStabilizable_zero_iff {a c kW κ : ℝ} (hkW : 0 < kW) (hκ : 0 ≤ κ) :
    IsStabilizable a c kW 0 κ ↔ 0 < κ ∨ |a| < 1 := by
  rw [isStabilizable_iff hkW hκ, zero_sub, abs_neg]

/-- For $K_W > 0$, $\kappa > 0$, and $c \neq a$ (or $|c| < 1$), the zero-feedback strategy
$(0, \kappa)$ lies in `admissibleSetPower a c kW κ` and achieves exact steady-state power
$\kappa$. -/
theorem zero_kappa_mem_admissibleSetPower {a c kW κ : ℝ} (hkW : 0 < kW) (hκ : 0 < κ)
    (hc : c ≠ a ∨ |c| < 1) :
    (0, κ) ∈ admissibleSetPower a c kW κ ∧
      powerObj 0 κ (uniqueStabilizingARE a c kW 0 κ) = κ := by
  have hdet : IsDetectable a c 0 := (isDetectable_zero_iff a c).mpr hc
  have hstab : IsStabilizable a c kW 0 κ := (isStabilizable_zero_iff hkW hκ.le).mpr (Or.inl hκ)
  have hpow : powerObj 0 κ (uniqueStabilizingARE a c kW 0 κ) = κ := by simp [powerObj_apply]
  exact ⟨⟨⟨hκ.le, hdet, hstab⟩, hpow.le⟩, hpow⟩

/-- Closed-form quadratic evaluation of `uniqueStabilizingARE a c kW 0 κ` when $K_W > 0$,
$\kappa > 0$, and $c \neq a$. -/
theorem uniqueStabilizingARE_zero_eq_quadratic {a c kW κ : ℝ} (hkW : 0 < kW) (hκ : 0 < κ)
    (hc : c ≠ a) :
    uniqueStabilizingARE a c kW 0 κ =
      (-nonFeedbackH a c kW κ + √(nonFeedbackH a c kW κ ^ 2 + 4 * (c - a) ^ 2 * kW * κ)) /
        (2 * (c - a) ^ 2) := by
  set h := nonFeedbackH a c kW κ
  set disc := h ^ 2 + 4 * (c - a) ^ 2 * kW * κ
  set K := (-h + √disc) / (2 * (c - a) ^ 2)
  have hca : c - a ≠ 0 := sub_ne_zero.mpr hc
  have hca2 : 0 < (c - a) ^ 2 := sq_pos_iff.mpr hca
  have h4 : 0 < 4 * (c - a) ^ 2 * kW * κ := by positivity
  have habs : |h| < √disc := by
    rw [← Real.sqrt_sq_eq_abs h]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_right (h ^ 2) h4)
  have hK_pos : 0 < K := div_pos (by linarith [(abs_lt.mp habs).2]) (mul_pos (by norm_num) hca2)
  have hARE : isARESol a c kW 0 κ K := by
    rw [isARESol_iff_poly hkW hκ.le]
    refine ⟨hK_pos.le, ?_⟩
    have hsq : √disc ^ 2 = h ^ 2 + 4 * (c - a) ^ 2 * kW * κ := Real.sq_sqrt (by positivity)
    have hC : obsMatrixC a c 0 = c - a := by simp [obsMatrixC_apply]
    have hb : kW * ((0 - a) ^ 2 - 1) + (c ^ 2 - 1) * κ = -h := by
      simp only [h, nonFeedbackH_apply]; ring
    rw [hC, hb]; dsimp [K]; field_simp [hca]
    nlinarith [hsq]
  have hadm := (zero_kappa_mem_admissibleSetPower hkW hκ (Or.inl hc)).1.1
  exact (uniqueStabilizingARE_unique hkW hκ.le hadm.2.1 hadm.2.2 hARE).symm

/-- Strict positivity of `uniqueStabilizingARE a c kW 0 κ` when $K_W > 0$, $\kappa > 0$, and
$c \neq a$. -/
theorem uniqueStabilizingARE_zero_pos {a c kW κ : ℝ} (hkW : 0 < kW) (hκ : 0 < κ) (hc : c ≠ a) :
    0 < uniqueStabilizingARE a c kW 0 κ := by
  rw [uniqueStabilizingARE_zero_eq_quadratic hkW hκ hc]
  set h := nonFeedbackH a c kW κ
  have hca2 : 0 < (c - a) ^ 2 := sq_pos_iff.mpr (sub_ne_zero.mpr hc)
  have h4 : 0 < 4 * (c - a) ^ 2 * kW * κ := by positivity
  have habs : |h| < √(h ^ 2 + 4 * (c - a) ^ 2 * kW * κ) := by
    rw [← Real.sqrt_sq_eq_abs h]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_right (h ^ 2) h4)
  exact div_pos (by linarith [(abs_lt.mp habs).2]) (mul_pos (by norm_num) hca2)

/-- Closed-form evaluation of `uniqueStabilizingARE a a kW 0 κ` in the degenerate case $c = a$
with $|a| < 1$. -/
theorem uniqueStabilizingARE_zero_self {a kW κ : ℝ} (hkW : 0 < kW) (hκ : 0 ≤ κ) (ha : |a| < 1) :
    uniqueStabilizingARE a a kW 0 κ = kW * κ / ((1 - a ^ 2) * (κ + kW)) := by
  have hasq : a ^ 2 < 1 := by
    simpa [sq_abs] using pow_lt_pow_left₀ ha (abs_nonneg _) (by norm_num : 2 ≠ 0)
  have ha1 : 0 < 1 - a ^ 2 := sub_pos.mpr hasq
  have hR : 0 < κ + kW := by linarith
  set K := kW * κ / ((1 - a ^ 2) * (κ + kW))
  have hARE : isARESol a a kW 0 κ K := by
    rw [isARESol_iff, dreStep_apply, innovVar_apply]
    refine ⟨div_nonneg (mul_nonneg hkW.le hκ) (mul_pos ha1 hR).le, ?_⟩
    have h0 : (0 : ℝ) + a - a = 0 := by ring
    rw [h0]; dsimp [K]; field_simp [ha1.ne', hR.ne']; ring
  have hdet : IsDetectable a a 0 := (isDetectable_zero_iff a a).mpr (Or.inr ha)
  have hstab : IsStabilizable a a kW 0 κ := (isStabilizable_zero_iff hkW hκ).mpr (Or.inr ha)
  exact (uniqueStabilizingARE_unique hkW hκ hdet hstab hARE).symm

/-- Agreement of `uniqueStabilizingARE a c kW 0 κ` with `nonFeedbackARE a c kW κ` across the
entire admissible domain `(0, κ) ∈ admissibleSet a c kW`. -/
theorem uniqueStabilizingARE_zero_eq_nonFeedbackARE {a c kW κ : ℝ} (hkW : 0 < kW)
    (hp : (0, κ) ∈ admissibleSet a c kW) :
    uniqueStabilizingARE a c kW 0 κ = nonFeedbackARE a c kW κ := by
  by_cases hc : c = a
  · subst hc
    have ha : |c| < 1 := ((isDetectable_zero_iff c c).mp hp.2.1).resolve_left (by simp)
    rw [uniqueStabilizingARE_zero_self hkW hp.1 ha, nonFeedbackARE_self]
  · rcases hp.1.eq_or_lt with rfl | hκ_pos
    · have ha : |a| < 1 := ((isStabilizable_zero_iff hkW le_rfl).mp hp.2.2).resolve_left (by simp)
      have hasq : a ^ 2 < 1 := by
        simpa [sq_abs] using pow_lt_pow_left₀ ha (abs_nonneg _) (by norm_num : 2 ≠ 0)
      have hK0 : uniqueStabilizingARE a c kW 0 0 = 0 :=
        (uniqueStabilizingARE_unique hkW le_rfl hp.2.1 hp.2.2 (isARESol_zero_kZ_zero hkW)).symm
      have hh_pos : 0 < nonFeedbackH a c kW 0 := by
        rw [nonFeedbackH_apply, zero_mul, zero_add]; exact mul_pos hkW (sub_pos.mpr hasq)
      rw [hK0, nonFeedbackARE_of_ne kW 0 hc, mul_zero, add_zero, Real.sqrt_sq hh_pos.le,
        neg_add_cancel, zero_div]
    · rw [uniqueStabilizingARE_zero_eq_quadratic hkW hκ_pos hc, nonFeedbackARE_of_ne kW κ hc]

/-- Moving-average $\mathrm{MA}(a)$ specialization ($c = 0$, $a \neq 0$) of the steady-state
nonfeedback Riccati variance and rate. -/
theorem uniqueStabilizingARE_zero_ma {a kW κ : ℝ} (hkW : 0 < kW) (hκ : 0 < κ) (ha : a ≠ 0) :
    uniqueStabilizingARE a 0 kW 0 κ =
        (-(κ + kW * (1 - a ^ 2)) + √((κ + kW * (1 - a ^ 2)) ^ 2 + 4 * a ^ 2 * kW * κ)) /
          (2 * a ^ 2) ∧
      nonFeedbackRate a 0 kW κ =
        (1 / 2 : ℝ) * Real.log ((a ^ 2 * uniqueStabilizingARE a 0 kW 0 κ + κ + kW) / kW) := by
  refine ⟨?_, by rw [nonFeedbackRate_apply, zero_sub, neg_sq]⟩
  rw [uniqueStabilizingARE_zero_eq_quadratic hkW hκ ha.symm]
  simp only [nonFeedbackH_apply]; congr 1 <;> ring_nf

/-- Autoregressive $\mathrm{AR}(c)$ specialization ($a = 0$, $c \neq 0$) of the steady-state
nonfeedback Riccati variance. -/
theorem uniqueStabilizingARE_zero_ar {c kW κ : ℝ} (hkW : 0 < kW) (hκ : 0 < κ) (hc : c ≠ 0) :
    uniqueStabilizingARE 0 c kW 0 κ =
      (-(κ * (1 - c ^ 2) + kW) + √((κ * (1 - c ^ 2) + kW) ^ 2 + 4 * c ^ 2 * kW * κ)) /
        (2 * c ^ 2) := by
  rw [uniqueStabilizingARE_zero_eq_quadratic hkW hκ hc]
  simp only [nonFeedbackH_apply]; congr 1 <;> ring_nf

/-- Autoregressive $\mathrm{AR}(c)$ specialization ($a = 0$) of `nonFeedbackRate`. -/
theorem nonFeedbackRate_ar (c kW κ : ℝ) :
    nonFeedbackRate 0 c kW κ =
      (1 / 2 : ℝ) * Real.log ((c ^ 2 * uniqueStabilizingARE 0 c kW 0 κ + κ + kW) / kW) := by
  rw [nonFeedbackRate_apply, sub_zero]

/-- Identification of `nonFeedbackRate a c kW κ` with `tiRate a c kW (0, κ)`. -/
theorem nonFeedbackRate_eq_tiRate (a c kW κ : ℝ) :
    nonFeedbackRate a c kW κ = tiRate a c kW (0, κ) := by
  rw [nonFeedbackRate_apply, tiRate_apply, infoObj_apply, innovVar_apply, zero_add]

/-- Strict positivity of `nonFeedbackRate` for all $a, c \in \mathbb{R}$, $K_W > 0$, and
$\kappa > 0$. -/
theorem nonFeedbackRate_pos {a c kW κ : ℝ} (hkW : 0 < kW) (hκ : 0 < κ) :
    0 < nonFeedbackRate a c kW κ := by
  have hterm : 0 ≤ (c - a) ^ 2 * uniqueStabilizingARE a c kW 0 κ := by
    by_cases hc : c = a
    · simp [hc]
    · exact mul_nonneg (sq_nonneg _) (uniqueStabilizingARE_zero_pos hkW hκ hc).le
  have hgt1 : 1 < ((c - a) ^ 2 * uniqueStabilizingARE a c kW 0 κ + κ + kW) / kW :=
    (one_lt_div hkW).mpr (by linarith)
  rw [nonFeedbackRate_apply]
  exact mul_pos (by norm_num) (Real.log_pos hgt1)

/-- `nonFeedbackRate` is a lower bound on the time-invariant feedback capacity
`tiFeedbackCapacity` whenever $K_W > 0$, $\kappa > 0$, and $c \neq a$ (or $|c| < 1$). -/
theorem nonFeedbackRate_le_tiFeedbackCapacity {a c kW κ : ℝ} (hkW : 0 < kW) (hκ : 0 < κ)
    (hc : c ≠ a ∨ |c| < 1) :
    nonFeedbackRate a c kW κ ≤ tiFeedbackCapacity a c kW κ := by
  rw [nonFeedbackRate_eq_tiRate]
  exact le_tiFeedbackCapacity hkW hκ.le (zero_kappa_mem_admissibleSetPower hkW hκ hc).1

/-- Main summary theorem for zero-feedback i.i.d. Gaussian inputs on nondegenerate
$\mathrm{ARMA}(a,c)$ channels ($c \neq a$, $K_W > 0$, $\kappa > 0$): $(0, \kappa)$ is admissible,
`uniqueStabilizingARE a c kW 0 κ` is positive, stabilizing, and given by the quadratic closed
form, and `nonFeedbackRate` is positive and bounded above by `tiFeedbackCapacity`. -/
theorem thmnf_nonFeedbackRate {a c kW κ : ℝ} (hkW : 0 < kW) (hκ : 0 < κ) (hc : c ≠ a) :
    (0, κ) ∈ admissibleSetPower a c kW κ ∧
      isStabilizingARE a c kW 0 κ (uniqueStabilizingARE a c kW 0 κ) ∧
      0 < uniqueStabilizingARE a c kW 0 κ ∧
      uniqueStabilizingARE a c kW 0 κ =
        (-nonFeedbackH a c kW κ + √(nonFeedbackH a c kW κ ^ 2 + 4 * (c - a) ^ 2 * kW * κ)) /
          (2 * (c - a) ^ 2) ∧
      0 < nonFeedbackRate a c kW κ ∧
      nonFeedbackRate a c kW κ ≤ tiFeedbackCapacity a c kW κ := by
  have hadm := (zero_kappa_mem_admissibleSetPower hkW hκ (Or.inl hc)).1
  exact ⟨hadm, uniqueStabilizingARE_stabilizing hkW hκ.le hadm.1.2.1 hadm.1.2.2,
    uniqueStabilizingARE_zero_pos hkW hκ hc, uniqueStabilizingARE_zero_eq_quadratic hkW hκ hc,
    nonFeedbackRate_pos hkW hκ, nonFeedbackRate_le_tiFeedbackCapacity hkW hκ (Or.inl hc)⟩

end NonFeedbackRiccati

/-! ### 2. Operational Cover–Pombra achievability of i.i.d. Gaussian inputs -/

section OperationalIIDAchievability

/-- Embedding the zero-feedback sequential policy $(\Lambda_t = 0, K_{Z,t} = \kappa)$ via
`kfToCPInput` produces the canonical Cover–Pombra i.i.d. policy `CPInput.iid n hκ`. -/
theorem kfToCPInput_zero_const (n : ℕ) (a c s kW : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) :
    kfToCPInput n a c s kW (fun _ ↦ 0) (fun _ ↦ κ) = CPInput.iid n hκ := by
  ext t r
  · change (if r.val < t.val then
        (0 : ℝ) * (errWeightW a c kW (fun _ ↦ 0) (fun _ ↦ κ) t.val r.val -
          (c - a) * ∑ j : Fin n,
            if r.val < j.val ∧ j.val < t.val then
              errWeightW a c kW (fun _ ↦ 0) (fun _ ↦ κ) t.val j.val * a ^ (j.val - 1 - r.val)
            else 0)
      else 0) = 0
    simp
  · change -(0 : ℝ) * (c - a) *
      (∑ j : Fin n, if j.val < t.val then
        errWeightW a c kW (fun _ ↦ 0) (fun _ ↦ κ) t.val j.val * a ^ j.val else 0) * s = 0
    ring
  · set A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦
      if i = j then 1 else if j.val < i.val then
        (0 : ℝ) * errWeightZ a c kW (fun _ ↦ 0) (fun _ ↦ κ) i.val j.val else 0
    change (A * Matrix.diagonal (fun _ : Fin n ↦ max 0 κ) * A.transpose) t r =
      (κ • (1 : Matrix (Fin n) (Fin n) ℝ)) t r
    have hA : A = 1 := by ext i j; simp [A, Matrix.one_apply]
    have hD : Matrix.diagonal (fun _ : Fin n ↦ max 0 κ) = κ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply, max_eq_right hκ]
    rw [hA, hD, Matrix.transpose_one, one_mul, mul_one]

/-- Exact average input power $\kappa$ of `CPInput.iid n hκ` on any positive block length $n > 0$
and any initial noise state $s \in \mathbb{R}$. -/
theorem cpPower_iid {n : ℕ} (hn : 0 < n) (a c s : ℝ) {kW κ : ℝ} (hkW : 0 < kW) (hκ : 0 ≤ κ) :
    cpPower n a c s kW (CPInput.iid n hκ) = κ := by
  have h := (seq_le_cp (n := n) (a := a) (c := c) s hkW
    (lamSeq := fun _ ↦ 0) (kZSeq := fun _ ↦ κ) (fun _ ↦ hκ)).1
  rw [kfToCPInput_zero_const n a c s kW hκ] at h
  rw [h, seqPower_apply]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp [hn0]

/-- Exact identity between the Cover–Pombra mutual information of `CPInput.iid n hκ` and the
zero-feedback sequential innovation sum `seqInfo a c kW n (fun _ ↦ 0) (fun _ ↦ κ)` (independent of
initial state $s$). -/
theorem cpMutualInfo_iid_eq_seqInfo (n : ℕ) (a c s : ℝ) {kW κ : ℝ} (hkW : 0 < kW) (hκ : 0 ≤ κ) :
    cpMutualInfo n a c s kW (CPInput.iid n hκ) = seqInfo a c kW n (fun _ ↦ 0) (fun _ ↦ κ) := by
  have h := (seq_le_cp (n := n) (a := a) (c := c) s hkW
    (lamSeq := fun _ ↦ 0) (kZSeq := fun _ ↦ κ) (fun _ ↦ hκ)).2
  rwa [kfToCPInput_zero_const n a c s kW hκ] at h

/-- Normalized finite-block Cover–Pombra and sequential $n$-FTFI capacities are bounded below by
the normalized mutual information of `CPInput.iid n hκ`. -/
theorem cpMutualInfo_iid_div_n_le (n : ℕ) (a c s : ℝ) {kW κ : ℝ} (hkW : 0 < kW) (hκ : 0 ≤ κ) :
    (n : ℝ)⁻¹ * cpMutualInfo n a c s kW (CPInput.iid n hκ) ≤
        (n : ℝ)⁻¹ * coverPombraCapacity n a c s kW κ ∧
      (n : ℝ)⁻¹ * cpMutualInfo n a c s kW (CPInput.iid n hκ) ≤
        (n : ℝ)⁻¹ * nFTFICapacity n a c kW κ := by
  have hpow : cpPower n a c s kW (CPInput.iid n hκ) ≤ κ := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [cpPower_apply, hκ]
    · exact (cpPower_iid hn a c s hkW hκ).le
  have hbdd : BddAbove {I : ℝ | ∃ inp : CPInput n,
      cpPower n a c s kW inp ≤ κ ∧ I = cpMutualInfo n a c s kW inp} := by
    refine ⟨(1 / 2 : ℝ) * ∑ t : Fin n,
      Real.log ((2 * (n : ℝ) * κ + 2 * (c - a) ^ 2 * dreUpperBound c kW t.val + kW) / kW), ?_⟩
    rintro I ⟨inp, hp, rfl⟩
    obtain ⟨lamSeq, kZSeq, hkZ, hpow_le, hent⟩ := cp_le_seq s hkW inp
    rw [cpMutualInfo_def, hent, EReal.toReal_coe]
    exact seqInfo_le_bound hkW hκ hkZ (hpow_le.trans hp)
  have hle : cpMutualInfo n a c s kW (CPInput.iid n hκ) ≤ coverPombraCapacity n a c s kW κ := by
    rw [coverPombraCapacity_def]
    exact le_csSup hbdd ⟨CPInput.iid n hκ, hpow, rfl⟩
  have hn_nonneg : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  refine ⟨mul_le_mul_of_nonneg_left hle hn_nonneg, ?_⟩
  rw [← coverPombraCapacity_eq_nFTFICapacity n a c s hkW hκ]
  exact mul_le_mul_of_nonneg_left hle hn_nonneg

/-- Operational i.i.d. nonfeedback achievability: for $K_W > 0$, $\kappa > 0$, $c \neq a$ (or
$|c| < 1$), and every initial state $s \in \mathbb{R}$, the per-symbol Cover–Pombra mutual
information $\frac{1}{n} I(X^n; Y^n)$ of `CPInput.iid n hκ.le` converges as $n \to \infty$ to
`nonFeedbackRate a c kW κ`. -/
theorem tendsto_cpMutualInfo_iid_div_n {a c kW κ : ℝ} (s : ℝ) (hkW : 0 < kW) (hκ : 0 < κ)
    (hc : c ≠ a ∨ |c| < 1) :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * cpMutualInfo n a c s kW (CPInput.iid n hκ.le))
      Filter.atTop (𝓝 (nonFeedbackRate a c kW κ)) := by
  have hadm := (zero_kappa_mem_admissibleSetPower hkW hκ hc).1.1
  have hcesaro := (thmf_cesaro_convergence (K₀ := 0) hkW le_rfl hadm).2
  rw [← nonFeedbackRate_eq_tiRate] at hcesaro
  refine hcesaro.congr (fun n ↦ ?_)
  rw [cpMutualInfo_iid_eq_seqInfo n a c s hkW hκ.le, seqInfo_apply]
  have hsum : (1 / 2 : ℝ) * ∑ t : Fin n,
        Real.log (innovVar a c kW (dreSeq a c kW 0 (fun _ ↦ 0) (fun _ ↦ κ) t.val) 0 κ / kW) =
      ∑ t ∈ Finset.range n, infoObj a c kW 0 κ (tiDreSeq a c kW 0 0 κ t) := by
    rw [Fin.sum_univ_eq_sum_range (fun t : ℕ ↦
      Real.log (innovVar a c kW (dreSeq a c kW 0 (fun _ ↦ 0) (fun _ ↦ κ) t) 0 κ / kW)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl (fun t _ ↦ ?_)
    rw [infoObj_apply, tiDreSeq_def]
  rw [hsum]

end OperationalIIDAchievability

/-! ### 3. Zero-innovation degeneracy and Butman's polynomial comparison -/

section ZeroInnovationAndButman

/-- When the input innovation variance vanishes at every step ($K_{Z,t} = 0$), the
zero-initialized Kalman error variance `dreSeq` vanishes identically for any `lamSeq`. -/
theorem dreSeq_zero_kZSeq {a c kW : ℝ} (hkW : 0 < kW) (lamSeq : ℕ → ℝ) (t : ℕ) :
    dreSeq a c kW 0 lamSeq (fun _ ↦ 0) t = 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [dreSeq_succ, ih, dreStep_zero_eq (ctrlR_pos hkW le_rfl).ne', mul_zero, zero_div]

/-- Finite-horizon directed information `seqInfo` vanishes identically for every feedback sequence
`lamSeq` when $K_{Z,t} = 0$ for all $t$ and $K_0 = 0$. -/
theorem seqInfo_zero_kZSeq {a c kW : ℝ} (hkW : 0 < kW) (n : ℕ) (lamSeq : ℕ → ℝ) :
    seqInfo a c kW n lamSeq (fun _ ↦ 0) = 0 := by
  rw [seqInfo_apply]
  have hsum : ∑ t : Fin n, Real.log
      (innovVar a c kW (dreSeq a c kW 0 lamSeq (fun _ ↦ 0) t.val) (lamSeq t.val) 0 / kW) = 0 := by
    refine Finset.sum_eq_zero (fun t _ ↦ ?_)
    rw [dreSeq_zero_kZSeq hkW lamSeq, innovVar_apply, mul_zero, zero_add, zero_add,
      div_self hkW.ne', Real.log_one]
  rw [hsum, mul_zero]

/-- Any admissible time-invariant strategy with zero input innovation variance
$(\Lambda^\infty, 0) \in {\cal P}^\infty$ necessarily satisfies $|\Lambda^\infty - a| < 1$,
$K^\infty = 0$, zero steady-state power, and zero information rate. -/
theorem zero_innov_admissible_trivial {a c kW lam : ℝ} (hkW : 0 < kW)
    (hp : (lam, 0) ∈ admissibleSet a c kW) :
    |lam - a| < 1 ∧
      uniqueStabilizingARE a c kW lam 0 = 0 ∧
      powerObj lam 0 (uniqueStabilizingARE a c kW lam 0) = 0 ∧
      tiRate a c kW (lam, 0) = 0 := by
  have hlam : |lam - a| < 1 := ((isStabilizable_iff hkW le_rfl).mp hp.2.2).resolve_left (by simp)
  have hK0 : uniqueStabilizingARE a c kW lam 0 = 0 :=
    (uniqueStabilizingARE_unique hkW le_rfl hp.2.1 hp.2.2 (isARESol_zero_kZ_zero hkW)).symm
  refine ⟨hlam, hK0, by rw [hK0, powerObj_apply, mul_zero, add_zero], ?_⟩
  rw [tiRate_apply, hK0, infoObj_apply, innovVar_apply, mul_zero, zero_add, zero_add,
    div_self hkW.ne', Real.log_one, mul_zero]

/-- Predicate stating that $\chi \in \mathbb{R}$ is a positive root of Butman's quartic equation
$\chi^4 - \chi^2 - (\kappa / K_W) (\chi + |c|)^2 = 0$. -/
def IsButmanRoot (c kW κ χ : ℝ) : Prop :=
  0 < χ ∧ χ ^ 4 - χ ^ 2 - (κ / kW) * (χ + |c|) ^ 2 = 0

/-- Definitional unfolding of `IsButmanRoot`. -/
theorem isButmanRoot_def (c kW κ χ : ℝ) :
    IsButmanRoot c kW κ χ = (0 < χ ∧ χ ^ 4 - χ ^ 2 - (κ / kW) * (χ + |c|) ^ 2 = 0) := rfl

/-- Equivalence unfolding of `IsButmanRoot`. -/
@[simp, grind =]
theorem isButmanRoot_iff (c kW κ χ : ℝ) :
    IsButmanRoot c kW κ χ ↔ 0 < χ ∧ χ ^ 4 - χ ^ 2 - (κ / kW) * (χ + |c|) ^ 2 = 0 := Iff.rfl

/-- Every positive root of Butman's equation with $K_W > 0$ and $\kappa > 0$ satisfies
$1 < \chi$. -/
theorem one_lt_of_isButmanRoot {c kW κ χ : ℝ} (hkW : 0 < kW) (hκ : 0 < κ)
    (h : IsButmanRoot c kW κ χ) : 1 < χ := by
  obtain ⟨hχ, heq⟩ := h
  by_contra hle
  push Not at hle
  have hχ2 : χ ^ 2 ≤ 1 := by nlinarith
  have h1 : χ ^ 4 - χ ^ 2 ≤ 0 := by
    calc χ ^ 4 - χ ^ 2 = χ ^ 2 * (χ ^ 2 - 1) := by ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg χ) (by linarith)
  have hsum : 0 < χ + |c| := add_pos_of_pos_of_nonneg hχ (abs_nonneg c)
  have h2 : 0 < (κ / kW) * (χ + |c|) ^ 2 := mul_pos (div_pos hκ hkW) (sq_pos_iff.mpr hsum.ne')
  linarith

/-- Square-root fixed-point reformulation of `IsButmanRoot` on $(1, \infty)$:
$\sqrt{\chi^2 - 1} = \sqrt{\kappa / K_W} (1 + |c| / \chi)$. -/
theorem isButmanRoot_iff_sqrt_eq {c kW κ χ : ℝ} (hkW : 0 < kW) (hκ : 0 < κ) :
    IsButmanRoot c kW κ χ ↔
      1 < χ ∧ √(χ ^ 2 - 1) = √(κ / kW) * (1 + |c| / χ) := by
  have hsnr : 0 ≤ κ / kW := (div_pos hκ hkW).le
  constructor
  · intro h
    have h1 : 1 < χ := one_lt_of_isButmanRoot hkW hκ h
    have hχ : 0 < χ := lt_trans zero_lt_one h1
    have hχ2 : 0 ≤ χ ^ 2 - 1 := by nlinarith
    have hsq_eq : (χ * √(χ ^ 2 - 1)) ^ 2 = (√(κ / kW) * (χ + |c|)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hχ2, Real.sq_sqrt hsnr]; linarith [h.2]
    have hlhs : 0 ≤ χ * √(χ ^ 2 - 1) := by positivity
    have hrhs : 0 ≤ √(κ / kW) * (χ + |c|) :=
      mul_nonneg (Real.sqrt_nonneg _) (by linarith [abs_nonneg c])
    have hprod_eq : χ * √(χ ^ 2 - 1) = √(κ / kW) * (χ + |c|) := by
      nlinarith [sq_nonneg (χ * √(χ ^ 2 - 1) - √(κ / kW) * (χ + |c|))]
    refine ⟨h1, ?_⟩
    have hdiv : √(κ / kW) * (1 + |c| / χ) = √(κ / kW) * (χ + |c|) / χ := by field_simp [hχ.ne']
    rw [hdiv, eq_div_iff hχ.ne', mul_comm]; exact hprod_eq
  · rintro ⟨h1, hsqrt⟩
    have hχ : 0 < χ := lt_trans zero_lt_one h1
    have hχ2 : 0 ≤ χ ^ 2 - 1 := by nlinarith
    refine ⟨hχ, ?_⟩
    have hprod_eq : χ * √(χ ^ 2 - 1) = √(κ / kW) * (χ + |c|) := by
      have hmul := congrArg (χ * ·) hsqrt
      field_simp [hχ.ne'] at hmul
      linarith
    have hsq := congrArg (· ^ 2) hprod_eq
    rw [mul_pow, mul_pow, Real.sq_sqrt hχ2, Real.sq_sqrt hsnr] at hsq
    linarith

private lemma strictMonoOn_butmanAux (c kW κ : ℝ) :
    StrictMonoOn (fun χ : ℝ ↦ √(χ ^ 2 - 1) - √(κ / kW) * (1 + |c| / χ)) (Set.Ici 1) := by
  intro x hx y _ hxy
  have hx1 : 1 ≤ x := hx
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hsqrt_lt : √(x ^ 2 - 1) < √(y ^ 2 - 1) := Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
  have hdiv_le : |c| / y ≤ |c| / x := div_le_div_of_nonneg_left (abs_nonneg c) hx_pos hxy.le
  have hrhs_le : √(κ / kW) * (1 + |c| / y) ≤ √(κ / kW) * (1 + |c| / x) :=
    mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
  linarith

/-- Existence and uniqueness of the positive root of Butman's polynomial equation for all
$c \in \mathbb{R}$, $K_W > 0$, and $\kappa > 0$. -/
theorem existsUnique_isButmanRoot (c : ℝ) {kW κ : ℝ} (hkW : 0 < kW) (hκ : 0 < κ) :
    ∃! χ : ℝ, IsButmanRoot c kW κ χ := by
  set P : ℝ → ℝ := fun χ ↦ χ ^ 4 - χ ^ 2 - (κ / kW) * (χ + |c|) ^ 2
  set M := √(κ / kW) * (1 + |c|)
  set B := M + 1
  have h1c : 0 < 1 + |c| := by linarith [abs_nonneg c]
  have hM_pos : 0 < M := mul_pos (Real.sqrt_pos.mpr (div_pos hκ hkW)) h1c
  have h1B : 1 ≤ B := by dsimp [B]; linarith
  have hP1 : P 1 ≤ 0 := by
    dsimp [P]
    have hpos : 0 < (κ / kW) * (1 + |c|) ^ 2 := mul_pos (div_pos hκ hkW) (sq_pos_iff.mpr h1c.ne')
    linarith
  have hPB : 0 ≤ P B := by
    have hBc : B + |c| ≤ B * (1 + |c|) := by
      linarith [le_mul_of_one_le_left (abs_nonneg c) h1B]
    have hBc_sq : (B + |c|) ^ 2 ≤ B ^ 2 * (1 + |c|) ^ 2 := by
      calc (B + |c|) ^ 2 ≤ (B * (1 + |c|)) ^ 2 :=
            pow_le_pow_left₀ (by linarith [abs_nonneg c]) hBc 2
        _ = B ^ 2 * (1 + |c|) ^ 2 := by ring
    have hM2 : M ^ 2 = (κ / kW) * (1 + |c|) ^ 2 := by
      dsimp [M]; rw [mul_pow, Real.sq_sqrt (div_pos hκ hkW).le]
    have hB2 : M ^ 2 ≤ B ^ 2 - 1 := by dsimp [B]; nlinarith
    dsimp [P]
    have hstep1 : (κ / kW) * (B + |c|) ^ 2 ≤ B ^ 2 * M ^ 2 := by
      calc (κ / kW) * (B + |c|) ^ 2
          ≤ (κ / kW) * (B ^ 2 * (1 + |c|) ^ 2) :=
            mul_le_mul_of_nonneg_left hBc_sq (div_pos hκ hkW).le
        _ = B ^ 2 * M ^ 2 := by rw [hM2]; ring
    nlinarith
  have hcont : ContinuousOn P (Set.Icc 1 B) := (by fun_prop : Continuous P).continuousOn
  obtain ⟨χ, hχ_mem, hPχ⟩ := intermediate_value_Icc h1B hcont ⟨hP1, hPB⟩
  have hroot : IsButmanRoot c kW κ χ := ⟨lt_of_lt_of_le zero_lt_one hχ_mem.1, hPχ⟩
  refine ⟨χ, hroot, fun y hy ↦ ?_⟩
  obtain ⟨hχ1, hχ_eq⟩ := (isButmanRoot_iff_sqrt_eq hkW hκ).mp hroot
  obtain ⟨hy1, hy_eq⟩ := (isButmanRoot_iff_sqrt_eq hkW hκ).mp hy
  exact (strictMonoOn_butmanAux c kW κ).injOn hy1.le hχ1.le (by linarith)

/-- Canonical positive root $\chi(c, K_W, \kappa)$ of Butman's polynomial equation. -/
noncomputable def butmanChi (c kW κ : ℝ) : ℝ := sSup {χ | IsButmanRoot c kW κ χ}

/-- Definitional unfolding of `butmanChi`. -/
theorem butmanChi_def (c kW κ : ℝ) : butmanChi c kW κ = sSup {χ | IsButmanRoot c kW κ χ} := rfl

/-- `butmanChi c kW κ` satisfies Butman's equation whenever $K_W > 0$ and $\kappa > 0$. -/
theorem isButmanRoot_butmanChi (c : ℝ) {kW κ : ℝ} (hkW : 0 < kW) (hκ : 0 < κ) :
    IsButmanRoot c kW κ (butmanChi c kW κ) := by
  obtain ⟨χ₀, hχ₀, huniq⟩ := existsUnique_isButmanRoot c hkW hκ
  have hset : {χ | IsButmanRoot c kW κ χ} = {χ₀} := by
    ext χ
    exact ⟨fun h ↦ huniq χ h, fun h ↦ (Set.mem_singleton_iff.mp h) ▸ hχ₀⟩
  rw [butmanChi_def, hset, csSup_singleton]
  exact hχ₀

/-- Uniqueness characterization: any positive root of Butman's equation equals `butmanChi`. -/
theorem eq_butmanChi_of_isButmanRoot {c kW κ χ : ℝ} (hkW : 0 < kW) (hκ : 0 < κ)
    (h : IsButmanRoot c kW κ χ) : χ = butmanChi c kW κ := by
  obtain ⟨χ₀, _, huniq⟩ := existsUnique_isButmanRoot c hkW hκ
  exact (huniq χ h).trans (huniq (butmanChi c kW κ) (isButmanRoot_butmanChi c hkW hκ)).symm

/-- `butmanChi c kW κ` is strictly greater than $1$ for all $c \in \mathbb{R}$, $K_W > 0$, and
$\kappa > 0$. -/
theorem one_lt_butmanChi (c : ℝ) {kW κ : ℝ} (hkW : 0 < kW) (hκ : 0 < κ) :
    1 < butmanChi c kW κ :=
  one_lt_of_isButmanRoot hkW hκ (isButmanRoot_butmanChi c hkW hκ)

/-- Butman's feedback rate formula $C^{LB} = \frac{1}{2} \log(\chi^2)$. -/
noncomputable def butmanLowerBound (c kW κ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (butmanChi c kW κ ^ 2)

/-- Definitional unfolding of `butmanLowerBound`. -/
theorem butmanLowerBound_def (c kW κ : ℝ) :
    butmanLowerBound c kW κ = (1 / 2 : ℝ) * Real.log (butmanChi c kW κ ^ 2) := rfl

/-- Evaluation of `butmanLowerBound`. -/
@[simp, grind =]
theorem butmanLowerBound_apply (c kW κ : ℝ) :
    butmanLowerBound c kW κ = (1 / 2 : ℝ) * Real.log (butmanChi c kW κ ^ 2) := rfl

/-- Strict positivity of `butmanLowerBound` for $K_W > 0$ and $\kappa > 0$. -/
theorem butmanLowerBound_pos (c : ℝ) {kW κ : ℝ} (hkW : 0 < kW) (hκ : 0 < κ) :
    0 < butmanLowerBound c kW κ := by
  have h1 : 1 < butmanChi c kW κ := one_lt_butmanChi c hkW hκ
  rw [butmanLowerBound_apply]
  exact mul_pos (by norm_num) (Real.log_pos (by nlinarith))

/-- At $c = 0$ (memoryless AWGN channel), `butmanLowerBound` coincides with `nonFeedbackRate`. -/
theorem butmanLowerBound_zero {kW κ : ℝ} (hkW : 0 < kW) (hκ : 0 < κ) :
    butmanLowerBound 0 kW κ = nonFeedbackRate 0 0 kW κ := by
  have hpos : 0 < (κ + kW) / kW := div_pos (by linarith) hkW
  have hroot : IsButmanRoot 0 kW κ √((κ + kW) / kW) := by
    refine ⟨Real.sqrt_pos.mpr hpos, ?_⟩
    have hsq : √((κ + kW) / kW) ^ 2 = (κ + kW) / kW := Real.sq_sqrt hpos.le
    have h4 : √((κ + kW) / kW) ^ 4 = ((κ + kW) / kW) ^ 2 := by
      calc √((κ + kW) / kW) ^ 4 = (√((κ + kW) / kW) ^ 2) ^ 2 := by ring
        _ = ((κ + kW) / kW) ^ 2 := by rw [hsq]
    rw [abs_zero, add_zero, h4, hsq]; field_simp [hkW.ne']; ring
  rw [butmanLowerBound_apply, ← eq_butmanChi_of_isButmanRoot hkW hκ hroot, Real.sq_sqrt hpos.le,
    nonFeedbackRate_apply, sub_self]
  ring_nf

/-- Global linear-in-$|c|$ upper bound on `butmanChi c kW κ ^ 2`:
$\chi^2 \le 2 \sqrt{\kappa / K_W} |c| + \kappa / K_W + 2$. -/
theorem butmanChi_sq_le (c : ℝ) {kW κ : ℝ} (hkW : 0 < kW) (hκ : 0 < κ) :
    butmanChi c kW κ ^ 2 ≤ 2 * √(κ / kW) * |c| + κ / kW + 2 := by
  set χ := butmanChi c kW κ
  set r := √(κ / kW)
  have hroot := isButmanRoot_butmanChi c hkW hκ
  have h1 : 1 < χ := one_lt_butmanChi c hkW hκ
  have hr_sq : r ^ 2 = κ / kW := Real.sq_sqrt (div_pos hκ hkW).le
  have hsq_le : (χ ^ 2 - 1) ^ 2 ≤ (r * (χ + |c|)) ^ 2 := by
    have heq : χ ^ 4 - χ ^ 2 = (r * (χ + |c|)) ^ 2 := by
      rw [mul_pow, hr_sq]; linarith [hroot.2]
    have hmul : (χ ^ 2 - 1) ^ 2 ≤ χ ^ 2 * (χ ^ 2 - 1) := by
      nlinarith [sq_nonneg χ]
    nlinarith
  have hrc_nonneg : 0 ≤ r * (χ + |c|) :=
    mul_nonneg (Real.sqrt_nonneg _) (by linarith [abs_nonneg c])
  have hlin : χ ^ 2 - 1 ≤ r * (χ + |c|) := by
    have hsqrt := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq (by nlinarith), Real.sqrt_sq hrc_nonneg] at hsqrt
  nlinarith [sq_nonneg (χ - r), hr_sq]

/-- Quadratic-in-$c$ lower bound on the normalized innovation variance of zero-feedback i.i.d.
inputs on unstable or marginally unstable $\mathrm{AR}(c)$ channels ($|c| \ge 1$):
$(\kappa / K_W) c^2 + 1 < (c^2 K^\infty + \kappa + K_W) / K_W$. -/
theorem ar_nonFeedback_innovRatio_gt {c kW κ : ℝ} (hkW : 0 < kW) (hκ : 0 < κ) (hc : 1 ≤ |c|) :
    (κ / kW) * c ^ 2 + 1 < (c ^ 2 * uniqueStabilizingARE 0 c kW 0 κ + κ + kW) / kW := by
  have hc0 : c ≠ 0 := by rintro rfl; norm_num at hc
  have hcsq : 1 ≤ c ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ zero_le_one hc 2
  rw [uniqueStabilizingARE_zero_ar hkW hκ hc0]
  set h := κ * (1 - c ^ 2) + kW
  set A := κ * (c ^ 2 - 1) + kW
  have hA_pos : 0 < A := by
    dsimp [A]
    have hc1 : 0 ≤ c ^ 2 - 1 := sub_nonneg.mpr hcsq
    positivity
  have hdisc_id : h ^ 2 + 4 * c ^ 2 * kW * κ = A ^ 2 + 4 * kW * κ := by dsimp [h, A]; ring
  have hsqrt_gt : A < √(h ^ 2 + 4 * c ^ 2 * kW * κ) := by
    rw [hdisc_id]
    conv_lhs => rw [← Real.sqrt_sq hA_pos.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg A)
      (lt_add_of_pos_right (A ^ 2) (by positivity : 0 < 4 * kW * κ))
  have hcK_gt : κ * (c ^ 2 - 1) <
      c ^ 2 * ((-h + √(h ^ 2 + 4 * c ^ 2 * kW * κ)) / (2 * c ^ 2)) := by
    have hcsq_ne : c ^ 2 ≠ 0 := (sq_pos_iff.mpr hc0).ne'
    have hsimp : c ^ 2 * ((-h + √(h ^ 2 + 4 * c ^ 2 * kW * κ)) / (2 * c ^ 2)) =
        (-h + √(h ^ 2 + 4 * c ^ 2 * kW * κ)) / 2 := by field_simp [hcsq_ne]
    rw [hsimp]; dsimp [h, A] at hsqrt_gt ⊢; linarith
  have hdiv_eq : (κ / kW) * c ^ 2 + 1 = (κ * c ^ 2 + kW) / kW := by field_simp [hkW.ne']
  rw [hdiv_eq]
  exact div_lt_div_of_pos_right (by linarith) hkW

/-- On unstable $\mathrm{AR}(c)$ channels with $|c| \ge 1 + \sqrt{K_W / \kappa}$, even a
zero-feedback i.i.d. Gaussian channel input strictly outperforms Butman's feedback rate formula
$C^{LB}$. -/
theorem butmanLowerBound_lt_nonFeedbackRate_ar {c kW κ : ℝ} (hkW : 0 < kW) (hκ : 0 < κ)
    (hc : 1 + √(kW / κ) ≤ |c|) :
    butmanLowerBound c kW κ < nonFeedbackRate 0 c kW κ := by
  have hsqrt_inv : 0 < √(kW / κ) := Real.sqrt_pos.mpr (div_pos hkW hκ)
  have hc1 : 1 < |c| := by linarith
  set r := √(κ / kW)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos hκ hkW)
  have hr_sq : r ^ 2 = κ / kW := Real.sq_sqrt (div_pos hκ hkW).le
  have hr_inv : r * √(kW / κ) = 1 := by
    have hmul : κ / kW * (kW / κ) = 1 := by field_simp [hkW.ne', hκ.ne']
    dsimp [r]; rw [← Real.sqrt_mul (div_pos hκ hkW).le, hmul, Real.sqrt_one]
  set χ₀ := √((κ / kW) * c ^ 2 + 1)
  have hc0 : c ≠ 0 := by rintro rfl; norm_num at hc1
  have hcsq_pos : 0 < c ^ 2 := sq_pos_iff.mpr hc0
  have hχ₀_sq : χ₀ ^ 2 = (κ / kW) * c ^ 2 + 1 :=
    Real.sq_sqrt (add_pos (mul_pos (div_pos hκ hkW) hcsq_pos) zero_lt_one).le
  have hχ₀_gt1 : 1 < χ₀ := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by linarith [mul_pos (div_pos hκ hkW) hcsq_pos])
  have hrc_pos : 0 < r * |c| := mul_pos hr_pos (lt_trans zero_lt_one hc1)
  have hχ₀_gt_rc : r * |c| < χ₀ := by
    have hrc_sq : (r * |c|) ^ 2 = (κ / kW) * c ^ 2 := by rw [mul_pow, hr_sq, sq_abs]
    rw [← Real.sqrt_sq hrc_pos.le, hrc_sq]
    exact Real.sqrt_lt_sqrt (mul_pos (div_pos hκ hkW) hcsq_pos).le (by linarith)
  have hdiv_lt : |c| / χ₀ < √(kW / κ) := by
    have h1 : |c| / χ₀ < |c| / (r * |c|) :=
      div_lt_div_of_pos_left (lt_trans zero_lt_one hc1) hrc_pos hχ₀_gt_rc
    have h2 : |c| / (r * |c|) = √(kW / κ) := by
      have hc_ne : |c| ≠ 0 := (lt_trans zero_lt_one hc1).ne'
      field_simp [hc_ne, hr_pos.ne']
      exact hr_inv.symm
    linarith
  have hg_χ₀ : 0 < √(χ₀ ^ 2 - 1) - √(κ / kW) * (1 + |c| / χ₀) := by
    have hsub : χ₀ ^ 2 - 1 = (r * |c|) ^ 2 := by rw [hχ₀_sq, mul_pow, hr_sq, sq_abs]; ring
    rw [hsub, Real.sqrt_sq hrc_pos.le]
    have hmul : r * (1 + |c| / χ₀) < r * |c| := mul_lt_mul_of_pos_left (by linarith) hr_pos
    dsimp [r] at hmul ⊢; linarith
  obtain ⟨hχ_gt1, hχ_eq⟩ := (isButmanRoot_iff_sqrt_eq hkW hκ).mp (isButmanRoot_butmanChi c hkW hκ)
  have hχ_lt_χ₀ : butmanChi c kW κ < χ₀ := by
    by_contra hge
    push Not at hge
    rcases hge.eq_or_lt with heq | hgt
    · rw [heq] at hg_χ₀; linarith
    · have hmono := strictMonoOn_butmanAux c kW κ hχ₀_gt1.le hχ_gt1.le hgt
      linarith
  have hchi_sq_lt : butmanChi c kW κ ^ 2 < (κ / kW) * c ^ 2 + 1 := by
    linarith [pow_lt_pow_left₀ hχ_lt_χ₀ (lt_trans zero_lt_one hχ_gt1).le (by norm_num : 2 ≠ 0)]
  have hinnov_gt := ar_nonFeedback_innovRatio_gt hkW hκ hc1.le
  have hchi_pos : 0 < butmanChi c kW κ ^ 2 := sq_pos_iff.mpr (lt_trans zero_lt_one hχ_gt1).ne'
  rw [butmanLowerBound_apply, nonFeedbackRate_ar]
  exact mul_lt_mul_of_pos_left (Real.log_lt_log hchi_pos (lt_trans hchi_sq_lt hinnov_gt))
    (by norm_num)

/-- On unstable $\mathrm{AR}(c)$ channels with $|c| \ge 1 + \sqrt{K_W / \kappa}$, the steady-state
time-invariant feedback capacity `tiFeedbackCapacity 0 c kW κ` strictly exceeds Butman's rate
`butmanLowerBound c kW κ`. -/
theorem butmanLowerBound_lt_tiFeedbackCapacity_ar {c kW κ : ℝ} (hkW : 0 < kW) (hκ : 0 < κ)
    (hc : 1 + √(kW / κ) ≤ |c|) :
    butmanLowerBound c kW κ < tiFeedbackCapacity 0 c kW κ := by
  have hc0 : c ≠ 0 := by
    have hpos : 0 < √(kW / κ) := Real.sqrt_pos.mpr (div_pos hkW hκ)
    rintro rfl; norm_num at hc; linarith
  exact lt_of_lt_of_le (butmanLowerBound_lt_nonFeedbackRate_ar hkW hκ hc)
    (nonFeedbackRate_le_tiFeedbackCapacity hkW hκ (Or.inl hc0))

/-- Asymptotic rate divergence on unstable $\mathrm{AR}(c)$ channels: as $|c| \to \infty$, the gap
`nonFeedbackRate 0 c kW κ - butmanLowerBound c kW κ` diverges to $+\infty$. -/
theorem tendsto_nonFeedbackRate_sub_butmanLowerBound_atTop {kW κ : ℝ} (hkW : 0 < kW)
    (hκ : 0 < κ) :
    Filter.Tendsto (fun c : ℝ ↦ nonFeedbackRate 0 c kW κ - butmanLowerBound c kW κ)
      (Filter.comap abs Filter.atTop) Filter.atTop := by
  set D := 2 * √(κ / kW) + κ / kW + 2
  have hD_pos : 0 < D := by dsimp [D]; positivity
  set α := (κ / kW) / D
  have hα_pos : 0 < α := div_pos (div_pos hκ hkW) hD_pos
  have hlin : Filter.Tendsto (fun x : ℝ ↦ α * x) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hα_pos Filter.tendsto_id
  have hlog : Filter.Tendsto (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.log (α * x))
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
      (Real.tendsto_log_atTop.comp hlin)
  have hcomp : Filter.Tendsto (fun c : ℝ ↦ (1 / 2 : ℝ) * Real.log (α * |c|))
      (Filter.comap abs Filter.atTop) Filter.atTop :=
    hlog.comp Filter.tendsto_comap
  refine Filter.tendsto_atTop_mono' (Filter.comap abs Filter.atTop) ?_ hcomp
  refine ⟨Set.Ici (1 : ℝ), Filter.mem_atTop 1, fun c hc ↦ ?_⟩
  change (1 / 2 : ℝ) * Real.log (α * |c|) ≤ nonFeedbackRate 0 c kW κ - butmanLowerBound c kW κ
  have hc1 : 1 ≤ |c| := hc
  have hc_pos : 0 < |c| := lt_of_lt_of_le zero_lt_one hc1
  have hnum_gt := ar_nonFeedback_innovRatio_gt hkW hκ hc1
  have hden_le : butmanChi c kW κ ^ 2 ≤ D * |c| := by
    have h1 := butmanChi_sq_le c hkW hκ
    have h2 : κ / kW + 2 ≤ (κ / kW + 2) * |c| := le_mul_of_one_le_right (by positivity) hc1
    dsimp [D] at h1 ⊢; linarith
  have hchi_pos : 0 < butmanChi c kW κ ^ 2 :=
    sq_pos_iff.mpr (lt_trans zero_lt_one (one_lt_butmanChi c hkW hκ)).ne'
  have hnum_pos : 0 < (c ^ 2 * uniqueStabilizingARE 0 c kW 0 κ + κ + kW) / kW :=
    lt_trans (by positivity) hnum_gt
  have hquot_ge : α * |c| ≤
      ((c ^ 2 * uniqueStabilizingARE 0 c kW 0 κ + κ + kW) / kW) / butmanChi c kW κ ^ 2 := by
    have h1 : α * |c| = ((κ / kW) * c ^ 2) / (D * |c|) := by
      dsimp [α]
      have hsq : c ^ 2 = |c| * |c| := by rw [← sq, sq_abs]
      rw [hsq]; field_simp [hD_pos.ne', hc_pos.ne']
    have h3 : ((κ / kW) * c ^ 2) / (D * |c|) ≤ ((κ / kW) * c ^ 2 + 1) / (D * |c|) :=
      div_le_div_of_nonneg_right (by linarith) (mul_pos hD_pos hc_pos).le
    have h4 : ((κ / kW) * c ^ 2 + 1) / (D * |c|) ≤
        ((κ / kW) * c ^ 2 + 1) / butmanChi c kW κ ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) hchi_pos hden_le
    have h5 : ((κ / kW) * c ^ 2 + 1) / butmanChi c kW κ ^ 2 ≤
        ((c ^ 2 * uniqueStabilizingARE 0 c kW 0 κ + κ + kW) / kW) / butmanChi c kW κ ^ 2 :=
      div_le_div_of_nonneg_right hnum_gt.le hchi_pos.le
    exact h1.le.trans (h3.trans (h4.trans h5))
  rw [nonFeedbackRate_ar, butmanLowerBound_apply, ← mul_sub,
    ← Real.log_div hnum_pos.ne' hchi_pos.ne']
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (mul_pos hα_pos hc_pos) hquot_ge) (by norm_num)

end ZeroInnovationAndButman

end Papers.arxiv_2106_04969
