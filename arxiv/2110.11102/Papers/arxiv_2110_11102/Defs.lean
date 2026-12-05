module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahla Mohsenifard, "Physical Layer
   Security in Relay Networks with Outdated Relay Selection", arXiv:2110.11102 (v1),
   https://arxiv.org/abs/2110.11102. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Probability.Distributions.Hypoexponential.PDF

/-!
# System Model, Channel Densities, and Secrecy Metrics for `arXiv:2110.11102`

This module formalizes Section II (System Model) and the core definitions of Section III of
Shahla Mohsenifard, *Physical Layer Security in Relay Networks with Outdated Relay Selection*
(`arXiv:2110.11102v1`), including:

- Instantaneous SNR definitions for opportunistic relaying (`gammaOpr`, Eq. (1)) and the passive
  eavesdropper (`gammaOprE`, Eq. (2)), along with harmonic-mean link SNRs (`gammaBarC`,
  `gammaBarCE`) and outdated branch SNRs (`outdatedBranchSNR`).
- Main channel capacity (`mainCapacity`, Eq. (3)), eavesdropper channel capacity
  (`eavesdropperCapacity`, Eq. (4)), and instantaneous secrecy capacity (`secrecyCapacity`,
  Eq. (5)).
- Rayleigh fading probability density functions `pdfGammaOpr` (Eq. (7)) and `pdfGammaOprE`
  (Eq. (8)), their normalization over $(0, \infty)$, and the derivation of `pdfGammaOprE` from
  independent exponential link SNRs via `TauCeti.Probability.hypoexponentialPDFReal`.
- Integral definitions of the non-zero secrecy capacity probability (`probNonZeroSecrecy`, Eq. (6)),
  the secrecy outage probability (`secrecyOutageProb`, Eq. (10)), and the ergodic secrecy capacity
  (`ergodicSecrecyCapacity`, Eq. (12)).

## Main declarations
- `Papers.arxiv_2110_11102.gammaBarC`, `Papers.arxiv_2110_11102.gammaBarCE`,
  `Papers.arxiv_2110_11102.outdatedBranchSNR`
- `Papers.arxiv_2110_11102.gammaOpr`, `Papers.arxiv_2110_11102.gammaOprE`
- `Papers.arxiv_2110_11102.mainCapacity`, `Papers.arxiv_2110_11102.eavesdropperCapacity`,
  `Papers.arxiv_2110_11102.secrecyCapacity`
- `Papers.arxiv_2110_11102.pdfGammaOpr`, `Papers.arxiv_2110_11102.pdfGammaOprE`
- `Papers.arxiv_2110_11102.probNonZeroSecrecy`, `Papers.arxiv_2110_11102.secrecyOutageProb`,
  `Papers.arxiv_2110_11102.ergodicSecrecyCapacity`
-/

@[expose] public section

namespace Papers.arxiv_2110_11102

open MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section

/-- Harmonic-mean average SNR $\bar{\gamma}_c = \frac{\bar{\gamma}_{SR}\bar{\gamma}_{RD}}
{\bar{\gamma}_{SR}+\bar{\gamma}_{RD}}$ of a two-hop $S$-$R_n$-$D$ relay link (Section III.A,
Eq. (7)). -/
def gammaBarC (γBarSR γBarRD : ℝ) : ℝ :=
  (γBarSR * γBarRD) / (γBarSR + γBarRD)

lemma gammaBarC_def :
    gammaBarC = fun γBarSR γBarRD : ℝ ↦ (γBarSR * γBarRD) / (γBarSR + γBarRD) := rfl

@[simp]
lemma gammaBarC_apply (γBarSR γBarRD : ℝ) :
    gammaBarC γBarSR γBarRD = (γBarSR * γBarRD) / (γBarSR + γBarRD) := rfl

lemma gammaBarC_pos {γBarSR γBarRD : ℝ} (hSR : 0 < γBarSR) (hRD : 0 < γBarRD) :
    0 < gammaBarC γBarSR γBarRD :=
  div_pos (mul_pos hSR hRD) (add_pos hSR hRD)

lemma inv_gammaBarC {γBarSR γBarRD : ℝ} (hSR : γBarSR ≠ 0) (hRD : γBarRD ≠ 0) :
    (gammaBarC γBarSR γBarRD)⁻¹ = γBarSR⁻¹ + γBarRD⁻¹ := by
  rw [gammaBarC_apply, inv_div]
  field_simp [hSR, hRD]
  ring

/-- Harmonic-mean average SNR $\bar{\gamma}_{ce} = \frac{\bar{\gamma}_{Sb}\bar{\gamma}_{bE}}
{\bar{\gamma}_{Sb}+\bar{\gamma}_{bE}}$ of the two-hop $S$-$b$-$E$ eavesdropper link
(Section III.A, Eq. (8)). -/
def gammaBarCE (γBarSb γBarbE : ℝ) : ℝ :=
  (γBarSb * γBarbE) / (γBarSb + γBarbE)

lemma gammaBarCE_def :
    gammaBarCE = fun γBarSb γBarbE : ℝ ↦ (γBarSb * γBarbE) / (γBarSb + γBarbE) := rfl

@[simp]
lemma gammaBarCE_apply (γBarSb γBarbE : ℝ) :
    gammaBarCE γBarSb γBarbE = (γBarSb * γBarbE) / (γBarSb + γBarbE) := rfl

lemma gammaBarCE_pos {γBarSb γBarbE : ℝ} (hSb : 0 < γBarSb) (hbE : 0 < γBarbE) :
    0 < gammaBarCE γBarSb γBarbE :=
  div_pos (mul_pos hSb hbE) (add_pos hSb hbE)

lemma inv_gammaBarCE {γBarSb γBarbE : ℝ} (hSb : γBarSb ≠ 0) (hbE : γBarbE ≠ 0) :
    (gammaBarCE γBarSb γBarbE)⁻¹ = γBarSb⁻¹ + γBarbE⁻¹ := by
  rw [gammaBarCE_apply, inv_div]
  field_simp [hSb, hbE]
  ring

/-- Effective branch average SNR $g_n = \bar{\gamma}_c [n(1 - \rho) + \rho] / n$ arising from
outdated relay selection with power correlation coefficient $\rho \in (0, 1)$ (Section III.A,
Eq. (9)). -/
def outdatedBranchSNR (γBarC ρ : ℝ) (n : ℕ) : ℝ :=
  γBarC * ((n : ℝ) * (1 - ρ) + ρ) / (n : ℝ)

lemma outdatedBranchSNR_def :
    outdatedBranchSNR = fun (γBarC ρ : ℝ) (n : ℕ) ↦ γBarC * ((n : ℝ) * (1 - ρ) + ρ) / (n : ℝ) :=
  rfl

@[simp]
lemma outdatedBranchSNR_apply (γBarC ρ : ℝ) (n : ℕ) :
    outdatedBranchSNR γBarC ρ n = γBarC * ((n : ℝ) * (1 - ρ) + ρ) / (n : ℝ) := rfl

lemma outdatedBranchSNR_pos {γBarC ρ : ℝ} {n : ℕ}
    (hC : 0 < γBarC) (hρ1 : ρ < 1) (hn : 1 ≤ n) :
    0 < outdatedBranchSNR γBarC ρ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hfac : 0 < (n : ℝ) * (1 - ρ) + ρ := by nlinarith
  exact div_pos (mul_pos hC hfac) hn_pos

/-- Total instantaneous SNR $\gamma_{opr} = \gamma_{SD} + \max_{n \in \{1,\dots,N\}}
\min\{\gamma_{SR_n}, \gamma_{R_n D}\}$ at the destination (Section II, Eq. (1)). -/
def gammaOpr {N : ℕ} (hN : 0 < N) (γSD : ℝ) (γSR γRD : Fin N → ℝ) : ℝ :=
  γSD + Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩) (fun n ↦ min (γSR n) (γRD n))

lemma gammaOpr_apply {N : ℕ} (hN : 0 < N) (γSD : ℝ) (γSR γRD : Fin N → ℝ) :
    gammaOpr hN γSD γSR γRD =
      γSD + Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩)
        (fun n ↦ min (γSR n) (γRD n)) := rfl

/-- Total instantaneous SNR $\gamma_{opr,e} = \gamma_{SE} + \min\{\gamma_{Sb}, \gamma_{bE}\}$
at the passive eavesdropper (Section II, Eq. (2)). -/
def gammaOprE (γSE γSb γbE : ℝ) : ℝ :=
  γSE + min γSb γbE

lemma gammaOprE_def :
    gammaOprE = fun γSE γSb γbE : ℝ ↦ γSE + min γSb γbE := rfl

@[simp]
lemma gammaOprE_apply (γSE γSb γbE : ℝ) :
    gammaOprE γSE γSb γbE = γSE + min γSb γbE := rfl

/-- Total capacity $C_M = \frac{1}{2}\log_2(1 + \gamma_{opr})$ of the main channel between source
and destination (Section III.A, Eq. (3)). -/
def mainCapacity (γopr : ℝ) : ℝ :=
  (1 / 2) * Real.logb 2 (1 + γopr)

lemma mainCapacity_def :
    mainCapacity = fun γopr : ℝ ↦ (1 / 2) * Real.logb 2 (1 + γopr) := rfl

@[simp]
lemma mainCapacity_apply (γopr : ℝ) :
    mainCapacity γopr = (1 / 2) * Real.logb 2 (1 + γopr) := rfl

/-- Total capacity $C_E = \frac{1}{2}\log_2(1 + \gamma_{opr,e})$ of the eavesdropper channel
(Section III.A, Eq. (4)). -/
def eavesdropperCapacity (γopre : ℝ) : ℝ :=
  (1 / 2) * Real.logb 2 (1 + γopre)

lemma eavesdropperCapacity_def :
    eavesdropperCapacity = fun γopre : ℝ ↦ (1 / 2) * Real.logb 2 (1 + γopre) := rfl

@[simp]
lemma eavesdropperCapacity_apply (γopre : ℝ) :
    eavesdropperCapacity γopre = (1 / 2) * Real.logb 2 (1 + γopre) := rfl

/-- Instantaneous secrecy capacity $C_s$ (Section III.A, Eq. (5)): equals
$\frac{1}{2}(\log_2(1 + \gamma_{opr}) - \log_2(1 + \gamma_{opr,e}))$ when
$\gamma_{opr} > \gamma_{opr,e}$ and $0$ otherwise. -/
def secrecyCapacity (γopr γopre : ℝ) : ℝ :=
  if γopre < γopr then (1 / 2) * (Real.logb 2 (1 + γopr) - Real.logb 2 (1 + γopre)) else 0

lemma secrecyCapacity_def :
    secrecyCapacity = fun γopr γopre : ℝ ↦
      if γopre < γopr then (1 / 2) * (Real.logb 2 (1 + γopr) - Real.logb 2 (1 + γopre)) else 0 :=
  rfl

lemma secrecyCapacity_apply (γopr γopre : ℝ) :
    secrecyCapacity γopr γopre =
      if γopre < γopr then (1 / 2) * (Real.logb 2 (1 + γopr) - Real.logb 2 (1 + γopre)) else 0 :=
  rfl

@[simp]
lemma secrecyCapacity_of_lt {γopr γopre : ℝ} (h : γopre < γopr) :
    secrecyCapacity γopr γopre =
      (1 / 2) * (Real.logb 2 (1 + γopr) - Real.logb 2 (1 + γopre)) := by
  simp [secrecyCapacity, h]

@[simp]
lemma secrecyCapacity_of_le {γopr γopre : ℝ} (h : γopr ≤ γopre) :
    secrecyCapacity γopr γopre = 0 := by
  simp [secrecyCapacity, not_lt.mpr h]

lemma secrecyCapacity_nonneg {γopr γopre : ℝ} (h2 : 0 ≤ γopre) :
    0 ≤ secrecyCapacity γopr γopre := by
  by_cases h : γopre < γopr
  · rw [secrecyCapacity_of_lt h]
    have hlog : Real.logb 2 (1 + γopre) ≤ Real.logb 2 (1 + γopr) :=
      Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
    linarith
  · rw [secrecyCapacity_of_le (not_lt.mp h)]

lemma secrecyCapacity_pos_iff {γopr γopre : ℝ} (h2 : 0 ≤ γopre) :
    0 < secrecyCapacity γopr γopre ↔ γopre < γopr := by
  constructor
  · intro hpos
    by_contra hle
    rw [secrecyCapacity_of_le (not_lt.mp hle)] at hpos
    exact lt_irrefl 0 hpos
  · intro hlt
    rw [secrecyCapacity_of_lt hlt]
    have hlog : Real.logb 2 (1 + γopre) < Real.logb 2 (1 + γopr) :=
      Real.logb_lt_logb (by norm_num) (by linarith) (by linarith)
    linarith

lemma secrecyCapacity_eq_max {γopr γopre : ℝ} (h1 : 0 ≤ γopr) (h2 : 0 ≤ γopre) :
    secrecyCapacity γopr γopre = max (mainCapacity γopr - eavesdropperCapacity γopre) 0 := by
  by_cases h : γopre < γopr
  · rw [secrecyCapacity_of_lt h, mainCapacity_apply, eavesdropperCapacity_apply]
    have hnonneg :
        0 ≤ (1 / 2) * Real.logb 2 (1 + γopr) - (1 / 2) * Real.logb 2 (1 + γopre) := by
      have hlog : Real.logb 2 (1 + γopre) ≤ Real.logb 2 (1 + γopr) :=
        Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
      linarith
    rw [max_eq_left hnonneg]
    ring
  · have hle : γopr ≤ γopre := not_lt.mp h
    rw [secrecyCapacity_of_le hle, mainCapacity_apply, eavesdropperCapacity_apply]
    have hnonpos :
        (1 / 2) * Real.logb 2 (1 + γopr) - (1 / 2) * Real.logb 2 (1 + γopre) ≤ 0 := by
      have hlog : Real.logb 2 (1 + γopr) ≤ Real.logb 2 (1 + γopre) :=
        Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
      linarith
    rw [max_eq_right hnonpos]

/-- Outage condition $C_s < R_s$ in terms of $\gamma_{opr}$ and $\gamma_{opr,e}$ for $R_s > 0$:
since $C_s = \frac{1}{2}(\log_2(1 + \gamma_{opr}) - \log_2(1 + \gamma_{opr,e}))$ for
$\gamma_{opr} > \gamma_{opr,e}$, the threshold is $\gamma_{opr} < 2^{2 R_s}(1 + \gamma_{opr,e}) - 1$
(Section III.B / Appendix B, correcting the missing factor of $1/2$ in Eq. (11)). -/
lemma secrecyCapacity_lt_iff {γopr γopre Rs : ℝ}
    (h2 : 0 ≤ γopre) (hRs : 0 < Rs) :
    secrecyCapacity γopr γopre < Rs ↔ γopr < (2 : ℝ) ^ (2 * Rs) * (1 + γopre) - 1 := by
  by_cases h : γopre < γopr
  · rw [secrecyCapacity_of_lt h]
    have h1pos : 0 < 1 + γopr := by linarith
    have h2pos : 0 < 1 + γopre := by linarith
    have h2ne : (1 + γopre) ≠ 0 := ne_of_gt h2pos
    have h1ne : (1 + γopr) ≠ 0 := ne_of_gt h1pos
    calc
      (1 / 2) * (Real.logb 2 (1 + γopr) - Real.logb 2 (1 + γopre)) < Rs
        ↔ Real.logb 2 (1 + γopr) - Real.logb 2 (1 + γopre) < 2 * Rs := by
          constructor <;> intro H <;> linarith
      _ ↔ Real.logb 2 ((1 + γopr) / (1 + γopre)) < 2 * Rs := by
          rw [Real.logb_div h1ne h2ne]
      _ ↔ (1 + γopr) / (1 + γopre) < (2 : ℝ) ^ (2 * Rs) :=
          Real.logb_lt_iff_lt_rpow (by norm_num) (div_pos h1pos h2pos)
      _ ↔ 1 + γopr < (2 : ℝ) ^ (2 * Rs) * (1 + γopre) :=
          div_lt_iff₀ h2pos
      _ ↔ γopr < (2 : ℝ) ^ (2 * Rs) * (1 + γopre) - 1 := by
          constructor <;> intro H <;> linarith
  · have hle : γopr ≤ γopre := not_lt.mp h
    rw [secrecyCapacity_of_le hle]
    have h2pos : 0 < 1 + γopre := by linarith
    have hpow : (1 : ℝ) < (2 : ℝ) ^ (2 * Rs) :=
      Real.one_lt_rpow (by norm_num) (by linarith)
    have hrhs : γopr < (2 : ℝ) ^ (2 * Rs) * (1 + γopre) - 1 := by nlinarith
    exact ⟨fun _ ↦ hrhs, fun _ ↦ hRs⟩

/-- Probability density function $f_{\gamma_{opr}}(\gamma)$ of the total destination SNR
$\gamma_{opr}$ under outdated relay selection over Rayleigh fading channels (Section III.A,
Eq. (7), supported on $[0, \infty)$). -/
def pdfGammaOpr (N : ℕ) (γBarC γBarSD ρ γ : ℝ) : ℝ :=
  if 0 ≤ γ then
    ∑ n ∈ Finset.Icc 1 N,
      (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n - 1) / (outdatedBranchSNR γBarC ρ n - γBarSD) *
        (Real.exp (-γ / outdatedBranchSNR γBarC ρ n) - Real.exp (-γ / γBarSD))
  else 0

lemma pdfGammaOpr_def :
    pdfGammaOpr = fun (N : ℕ) (γBarC γBarSD ρ γ : ℝ) ↦
      if 0 ≤ γ then
        ∑ n ∈ Finset.Icc 1 N,
          (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n - 1) / (outdatedBranchSNR γBarC ρ n - γBarSD) *
            (Real.exp (-γ / outdatedBranchSNR γBarC ρ n) - Real.exp (-γ / γBarSD))
      else 0 := rfl

lemma pdfGammaOpr_of_nonneg {N : ℕ} {γBarC γBarSD ρ γ : ℝ} (hγ : 0 ≤ γ) :
    pdfGammaOpr N γBarC γBarSD ρ γ =
      ∑ n ∈ Finset.Icc 1 N,
        (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n - 1) / (outdatedBranchSNR γBarC ρ n - γBarSD) *
          (Real.exp (-γ / outdatedBranchSNR γBarC ρ n) - Real.exp (-γ / γBarSD)) := by
  simp [pdfGammaOpr, hγ]

lemma pdfGammaOpr_of_neg {N : ℕ} {γBarC γBarSD ρ γ : ℝ} (hγ : γ < 0) :
    pdfGammaOpr N γBarC γBarSD ρ γ = 0 := by
  simp [pdfGammaOpr, not_le.mpr hγ]

/-- Probability density function $f_{\gamma_{opr,e}}(\gamma)$ of the total eavesdropper SNR
$\gamma_{opr,e} = \gamma_{SE} + \min\{\gamma_{Sb}, \gamma_{bE}\}$ over Rayleigh fading channels
(Section III.A, Eq. (8), supported on $[0, \infty)$). -/
def pdfGammaOprE (γBarCE γBarSE γ : ℝ) : ℝ :=
  if 0 ≤ γ then
    (1 / (γBarCE - γBarSE)) * (Real.exp (-γ / γBarCE) - Real.exp (-γ / γBarSE))
  else 0

lemma pdfGammaOprE_def :
    pdfGammaOprE = fun (γBarCE γBarSE γ : ℝ) ↦
      if 0 ≤ γ then
        (1 / (γBarCE - γBarSE)) * (Real.exp (-γ / γBarCE) - Real.exp (-γ / γBarSE))
      else 0 := rfl

lemma pdfGammaOprE_of_nonneg {γBarCE γBarSE γ : ℝ} (hγ : 0 ≤ γ) :
    pdfGammaOprE γBarCE γBarSE γ =
      (1 / (γBarCE - γBarSE)) * (Real.exp (-γ / γBarCE) - Real.exp (-γ / γBarSE)) := by
  simp [pdfGammaOprE, hγ]

lemma pdfGammaOprE_of_neg {γBarCE γBarSE γ : ℝ} (hγ : γ < 0) :
    pdfGammaOprE γBarCE γBarSE γ = 0 := by
  simp [pdfGammaOprE, not_le.mpr hγ]

lemma pdfGammaOprE_nonneg {γBarCE γBarSE : ℝ}
    (hCE : 0 < γBarCE) (hSE : 0 < γBarSE) (γ : ℝ) :
    0 ≤ pdfGammaOprE γBarCE γBarSE γ := by
  by_cases hγ : 0 ≤ γ
  · rw [pdfGammaOprE_of_nonneg hγ]
    rcases lt_trichotomy γBarCE γBarSE with hlt | rfl | hgt
    · have hden : γBarCE - γBarSE < 0 := sub_lt_zero.mpr hlt
      have hexp_arg : -γ / γBarCE ≤ -γ / γBarSE := by
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left hγ hCE (le_of_lt hlt)
      have hnum : Real.exp (-γ / γBarCE) - Real.exp (-γ / γBarSE) ≤ 0 :=
        sub_nonpos.mpr (Real.exp_le_exp.mpr hexp_arg)
      exact mul_nonneg_of_nonpos_of_nonpos
        (div_nonpos_of_nonneg_of_nonpos zero_le_one (le_of_lt hden)) hnum
    · simp
    · have hden : 0 < γBarCE - γBarSE := sub_pos.mpr hgt
      have hexp_arg : -γ / γBarSE ≤ -γ / γBarCE := by
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left hγ hSE (le_of_lt hgt)
      have hnum : 0 ≤ Real.exp (-γ / γBarCE) - Real.exp (-γ / γBarSE) :=
        sub_nonneg.mpr (Real.exp_le_exp.mpr hexp_arg)
      exact mul_nonneg (div_nonneg zero_le_one (le_of_lt hden)) hnum
  · rw [pdfGammaOprE_of_neg (not_le.mp hγ)]

/-- Derivation of `pdfGammaOprE` from the `TauCeti` two-parameter hypoexponential density of
$\gamma_{SE} + \min\{\gamma_{Sb}, \gamma_{bE}\}$ for independent exponential SNRs with rates
$1/\bar{\gamma}_{SE}$ and $1/\bar{\gamma}_{ce} = 1/\bar{\gamma}_{Sb} + 1/\bar{\gamma}_{bE}$
(Eqs. (2) & (8)). -/
theorem pdfGammaOprE_eq_hypoexponentialPDFReal {γBarSb γBarbE γBarSE γ : ℝ}
    (hSb : 0 < γBarSb) (hbE : 0 < γBarbE) (hSE : 0 < γBarSE)
    (hne : gammaBarCE γBarSb γBarbE ≠ γBarSE) (hγ : 0 < γ) :
    pdfGammaOprE (gammaBarCE γBarSb γBarbE) γBarSE γ =
      TauCeti.Probability.hypoexponentialPDFReal
        (![(γBarSE)⁻¹, (gammaBarCE γBarSb γBarbE)⁻¹]) γ := by
  set γBarCE := gammaBarCE γBarSb γBarbE
  have hCE : 0 < γBarCE := gammaBarCE_pos hSb hbE
  let r : Fin 2 → ℝ := ![γBarSE⁻¹, γBarCE⁻¹]
  have hr : ∀ i : Fin 2, 0 < r i := by
    intro i
    fin_cases i
    · exact inv_pos.mpr hSE
    · exact inv_pos.mpr hCE
  have hinj : Function.Injective r := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · simp only [r] at hij
      exact absurd (inv_injective hij).symm hne
    · simp only [r] at hij
      exact absurd (inv_injective hij) hne
    · rfl
  rw [TauCeti.Probability.hypoexponentialPDFReal_of_injective hr hinj hγ,
    pdfGammaOprE_of_nonneg (le_of_lt hγ)]
  rw [Fin.sum_univ_two]
  have h01 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have h10 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [h01, h10, Finset.prod_singleton, Finset.prod_singleton]
  simp only [r, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hSE_ne : γBarSE ≠ 0 := ne_of_gt hSE
  have hCE_ne : γBarCE ≠ 0 := ne_of_gt hCE
  have hsub1 : γBarCE⁻¹ - γBarSE⁻¹ ≠ 0 := by
    intro h0
    exact hne (inv_injective (sub_eq_zero.mp h0))
  have hsub2 : γBarSE⁻¹ - γBarCE⁻¹ ≠ 0 := by
    intro h0
    exact hne (inv_injective (sub_eq_zero.mp h0)).symm
  have hsub3 : γBarCE - γBarSE ≠ 0 := sub_ne_zero.mpr hne
  have harg1 : -(γBarSE⁻¹ * γ) = -γ / γBarSE := by ring
  have harg2 : -(γBarCE⁻¹ * γ) = -γ / γBarCE := by ring
  rw [harg1, harg2]
  field_simp [hSE_ne, hCE_ne, hsub1, hsub2, hsub3]
  ring

/-- Helper exponential tail integrability of $e^{-x / \alpha}$ on $(0, \infty)$ for
$\alpha > 0$. -/
lemma integrableOn_Ioi_exp_neg_div {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-x / α)) (Ioi 0) := by
  have h : (fun x : ℝ ↦ Real.exp (-x / α)) = fun x : ℝ ↦ Real.exp ((-α⁻¹) * x) := by
    ext x; ring_nf
  rw [h]
  exact integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (inv_pos.mpr hα)) 0

/-- Helper exponential tail integral evaluation $\int_{(0, \infty)} e^{-x / \alpha}\,dx = \alpha$
for $\alpha > 0$. -/
lemma integral_Ioi_exp_neg_div {α : ℝ} (hα : 0 < α) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-x / α) = α := by
  have h : (fun x : ℝ ↦ Real.exp (-x / α)) = fun x : ℝ ↦ Real.exp ((-α⁻¹) * x) := by
    ext x; ring_nf
  rw [h, integral_exp_mul_Ioi (neg_lt_zero.mpr (inv_pos.mpr hα)) 0]
  simp

/-- Integrability of `pdfGammaOprE` on $(0, \infty)$. -/
lemma integrableOn_Ioi_pdfGammaOprE {γBarCE γBarSE : ℝ}
    (hCE : 0 < γBarCE) (hSE : 0 < γBarSE) :
    IntegrableOn (pdfGammaOprE γBarCE γBarSE) (Ioi 0) := by
  have hcongr : EqOn (pdfGammaOprE γBarCE γBarSE)
      (fun γ : ℝ ↦ (1 / (γBarCE - γBarSE)) * (Real.exp (-γ / γBarCE) - Real.exp (-γ / γBarSE)))
      (Ioi 0) :=
    fun γ hγ ↦ pdfGammaOprE_of_nonneg (le_of_lt hγ)
  rw [integrableOn_congr_fun hcongr measurableSet_Ioi]
  exact ((integrableOn_Ioi_exp_neg_div hCE).sub (integrableOn_Ioi_exp_neg_div hSE)).const_mul _

/-- Normalization of `pdfGammaOprE`: $\int_0^\infty f_{\gamma_{opr,e}}(\gamma)\,d\gamma = 1$
whenever $\bar{\gamma}_{ce}, \bar{\gamma}_{SE} > 0$ are distinct (Eq. (8)). -/
theorem integral_Ioi_pdfGammaOprE_eq_one {γBarCE γBarSE : ℝ}
    (hCE : 0 < γBarCE) (hSE : 0 < γBarSE) (hne : γBarCE ≠ γBarSE) :
    ∫ γ in Ioi (0 : ℝ), pdfGammaOprE γBarCE γBarSE γ = 1 := by
  have hcongr : EqOn (pdfGammaOprE γBarCE γBarSE)
      (fun γ : ℝ ↦ (1 / (γBarCE - γBarSE)) * (Real.exp (-γ / γBarCE) - Real.exp (-γ / γBarSE)))
      (Ioi 0) :=
    fun γ hγ ↦ pdfGammaOprE_of_nonneg (le_of_lt hγ)
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_const_mul,
    integral_sub (integrableOn_Ioi_exp_neg_div hCE) (integrableOn_Ioi_exp_neg_div hSE),
    integral_Ioi_exp_neg_div hCE, integral_Ioi_exp_neg_div hSE]
  have hsub : γBarCE - γBarSE ≠ 0 := sub_ne_zero.mpr hne
  field_simp [hsub]

private lemma integrableOn_finset_sum_aux {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (t : Set ℝ) (hf : ∀ i ∈ s, IntegrableOn (f i) t) :
    IntegrableOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : IntegrableOn (f a) t := hf a (Finset.mem_insert_self a s)
    have h2 : IntegrableOn (fun x ↦ ∑ i ∈ s, f i x) t :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    exact h1.add h2

private lemma integral_finset_sum_aux {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (t : Set ℝ) (hf : ∀ i ∈ s, IntegrableOn (f i) t) :
    (∫ x in t, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in t, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : IntegrableOn (f a) t := hf a (Finset.mem_insert_self a s)
    have h2 : IntegrableOn (fun x ↦ ∑ i ∈ s, f i x) t :=
      integrableOn_finset_sum_aux s f t fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add h1 h2, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Integrability of `pdfGammaOpr` on $(0, \infty)$. -/
lemma integrableOn_Ioi_pdfGammaOpr {N : ℕ} {γBarC γBarSD ρ : ℝ}
    (hC : 0 < γBarC) (hSD : 0 < γBarSD) (hρ1 : ρ < 1) :
    IntegrableOn (pdfGammaOpr N γBarC γBarSD ρ) (Ioi 0) := by
  have hcongr : EqOn (pdfGammaOpr N γBarC γBarSD ρ)
      (fun γ : ℝ ↦ ∑ n ∈ Finset.Icc 1 N,
        (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n - 1) / (outdatedBranchSNR γBarC ρ n - γBarSD) *
          (Real.exp (-γ / outdatedBranchSNR γBarC ρ n) - Real.exp (-γ / γBarSD)))
      (Ioi 0) :=
    fun γ hγ ↦ pdfGammaOpr_of_nonneg (le_of_lt hγ)
  rw [integrableOn_congr_fun hcongr measurableSet_Ioi]
  exact integrableOn_finset_sum_aux (Finset.Icc 1 N) _ (Ioi 0) fun n hn ↦
    ((integrableOn_Ioi_exp_neg_div (outdatedBranchSNR_pos hC hρ1 (Finset.mem_Icc.mp hn).1)).sub
      (integrableOn_Ioi_exp_neg_div hSD)).const_mul _

/-- Normalization of `pdfGammaOpr`: $\int_0^\infty f_{\gamma_{opr}}(\gamma)\,d\gamma = 1$
whenever $N \ge 1$, $\bar{\gamma}_c, \bar{\gamma}_{SD} > 0$, $\rho < 1$, and
$g_n \neq \bar{\gamma}_{SD}$ for all $1 \le n \le N$ (Eq. (7)). -/
theorem integral_Ioi_pdfGammaOpr_eq_one {N : ℕ} {γBarC γBarSD ρ : ℝ}
    (hN : 1 ≤ N) (hC : 0 < γBarC) (hSD : 0 < γBarSD) (hρ1 : ρ < 1)
    (hne : ∀ n ∈ Finset.Icc 1 N, outdatedBranchSNR γBarC ρ n ≠ γBarSD) :
    ∫ γ in Ioi (0 : ℝ), pdfGammaOpr N γBarC γBarSD ρ γ = 1 := by
  have hcongr : EqOn (pdfGammaOpr N γBarC γBarSD ρ)
      (fun γ : ℝ ↦ ∑ n ∈ Finset.Icc 1 N,
        (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n - 1) / (outdatedBranchSNR γBarC ρ n - γBarSD) *
          (Real.exp (-γ / outdatedBranchSNR γBarC ρ n) - Real.exp (-γ / γBarSD)))
      (Ioi 0) :=
    fun γ hγ ↦ pdfGammaOpr_of_nonneg (le_of_lt hγ)
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
  have hint : ∀ n ∈ Finset.Icc 1 N,
      IntegrableOn (fun γ : ℝ ↦
        (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n - 1) / (outdatedBranchSNR γBarC ρ n - γBarSD) *
          (Real.exp (-γ / outdatedBranchSNR γBarC ρ n) - Real.exp (-γ / γBarSD))) (Ioi 0) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hg : 0 < outdatedBranchSNR γBarC ρ n := outdatedBranchSNR_pos hC hρ1 hn1
    exact ((integrableOn_Ioi_exp_neg_div hg).sub (integrableOn_Ioi_exp_neg_div hSD)).const_mul _
  rw [integral_finset_sum_aux (Finset.Icc 1 N) _ (Ioi 0) hint]
  have hterm : ∀ n ∈ Finset.Icc 1 N,
      (∫ γ in Ioi (0 : ℝ),
        (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n - 1) / (outdatedBranchSNR γBarC ρ n - γBarSD) *
          (Real.exp (-γ / outdatedBranchSNR γBarC ρ n) - Real.exp (-γ / γBarSD))) =
      (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n - 1) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hg : 0 < outdatedBranchSNR γBarC ρ n := outdatedBranchSNR_pos hC hρ1 hn1
    rw [integral_const_mul,
      integral_sub (integrableOn_Ioi_exp_neg_div hg) (integrableOn_Ioi_exp_neg_div hSD),
      integral_Ioi_exp_neg_div hg, integral_Ioi_exp_neg_div hSD]
    have hsub : outdatedBranchSNR γBarC ρ n - γBarSD ≠ 0 := sub_ne_zero.mpr (hne n hn)
    field_simp [hsub]
  rw [Finset.sum_congr rfl hterm]
  have hbinom := (Commute.one_right (-1 : ℝ)).add_pow N
  have hzero : ((-1 : ℝ) + 1) ^ N = 0 := by
    rw [neg_add_cancel, zero_pow (by omega)]
  rw [hzero, Finset.sum_range_succ'] at hbinom
  simp only [pow_zero, one_pow, Nat.choose_zero_right, Nat.cast_one, mul_one] at hbinom
  have hshift :
      ∑ k ∈ Finset.range N, (-1 : ℝ) ^ (k + 1) * (Nat.choose N (k + 1) : ℝ) =
        - ∑ n ∈ Finset.Icc 1 N, (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n - 1) := by
    change _ = - ∑ n ∈ Finset.Ico 1 (N + 1), (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n - 1)
    rw [Finset.sum_Ico_eq_sum_range, ← Finset.sum_neg_distrib]
    simp only [Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [add_comm 1 k, pow_succ, Nat.add_sub_cancel]
    ring
  rw [hshift] at hbinom
  linarith

/-- Probability of non-zero secrecy capacity $p(C_s > 0) = p(\gamma_{opr} > \gamma_{opr,e})$
(Section III.A, Eq. (6)). -/
def probNonZeroSecrecy (N : ℕ) (γBarC γBarSD γBarCE γBarSE ρ : ℝ) : ℝ :=
  ∫ y in Ioi (0 : ℝ), ∫ x in Ioi (0 : ℝ),
    if x < y then pdfGammaOpr N γBarC γBarSD ρ y * pdfGammaOprE γBarCE γBarSE x else 0

lemma probNonZeroSecrecy_apply (N : ℕ) (γBarC γBarSD γBarCE γBarSE ρ : ℝ) :
    probNonZeroSecrecy N γBarC γBarSD γBarCE γBarSE ρ =
      ∫ y in Ioi (0 : ℝ), ∫ x in Ioi (0 : ℝ),
        if x < y then pdfGammaOpr N γBarC γBarSD ρ y * pdfGammaOprE γBarCE γBarSE x else 0 := rfl

/-- Secrecy outage probability $p_{out}(R_s) = p(C_s < R_s)$ for target secrecy rate $R_s > 0$
(Section III.B, Eq. (10)). -/
def secrecyOutageProb (N : ℕ) (γBarC γBarSD γBarCE γBarSE ρ Rs : ℝ) : ℝ :=
  ∫ y in Ioi (0 : ℝ), ∫ x in Ioi (0 : ℝ),
    if secrecyCapacity y x < Rs then
      pdfGammaOpr N γBarC γBarSD ρ y * pdfGammaOprE γBarCE γBarSE x
    else 0

lemma secrecyOutageProb_apply (N : ℕ) (γBarC γBarSD γBarCE γBarSE ρ Rs : ℝ) :
    secrecyOutageProb N γBarC γBarSD γBarCE γBarSE ρ Rs =
      ∫ y in Ioi (0 : ℝ), ∫ x in Ioi (0 : ℝ),
        if secrecyCapacity y x < Rs then
          pdfGammaOpr N γBarC γBarSD ρ y * pdfGammaOprE γBarCE γBarSE x
        else 0 := rfl

/-- Ergodic secrecy capacity $\overline{C}_s = \mathbb{E}[C_s]$ averaged over $\gamma_{opr}$ and
$\gamma_{opr,e}$ (Section III.C, Eq. (12)). -/
def ergodicSecrecyCapacity (N : ℕ) (γBarC γBarSD γBarCE γBarSE ρ : ℝ) : ℝ :=
  ∫ y in Ioi (0 : ℝ), ∫ x in Ioi (0 : ℝ),
    secrecyCapacity y x * (pdfGammaOpr N γBarC γBarSD ρ y * pdfGammaOprE γBarCE γBarSE x)

lemma ergodicSecrecyCapacity_apply (N : ℕ) (γBarC γBarSD γBarCE γBarSE ρ : ℝ) :
    ergodicSecrecyCapacity N γBarC γBarSD γBarCE γBarSE ρ =
      ∫ y in Ioi (0 : ℝ), ∫ x in Ioi (0 : ℝ),
        secrecyCapacity y x * (pdfGammaOpr N γBarC γBarSD ρ y * pdfGammaOprE γBarCE γBarSE x) :=
  rfl

end

end Papers.arxiv_2110_11102
