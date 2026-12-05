module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehmet Niyazi Çankaya, "On the estimating
   equations and objective functions for parameters of exponential power distribution:
   Application for disorder", arXiv:2102.03262 (v1), https://arxiv.org/abs/2102.03262. Original
   paper copyright (c) 2021 Mehmet Niyazi Çankaya, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0, see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_03262.InformationCriteria
public import Papers.arxiv_2102_03262.ScoreRobustness
public import Papers.arxiv_2102_03262.FisherInformation
public import Papers.arxiv_2102_03262.EPFisherElements

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Cross-Section Bridges and Source-Discrepancy Counterexamples

This module completes the formalization of Mehmet Niyazi Çankaya, *On the estimating equations and
objective functions for parameters of exponential power distribution: Application for disorder*
(`arXiv:2102.03262v1`) in two parts:

1. **Cross-section synthesis bridges**:
   - Exact matrix identity `epQScoreFisherMatrix_eq_qScoreFisherMatrix` connecting the Appendix C.2
     closed-form matrix `epQScoreFisherMatrix` to the general Section 5 matrix `qScoreFisherMatrix`
     over $\mathbb{R}$.
   - Exact matrix identity `epCombinedScoreFisherMatrix_eq` connecting the general Section 5
     three-region matrix `combinedScoreFisherMatrix` on $(-\infty, \mu - k)$, $[\mu - k, \mu + t]$,
     and $(\mu + t, \infty)$ to the Appendix C.1 closed-form entries `epCombinedFisherMuMu`,
     `epCombinedFisherMuSigma`, and `epCombinedFisherSigmaSigma`, together with strict determinant
     positivity in the symmetric threshold regime and strict positivity of the Section 6.1
     confidence-ellipsoid volume `fisherEllipsoidVolume`.
2. **Genuine-carrier counterexamples for all five statement discrepancies in
   `README.md#formalization-notes`**:
   - **Discrepancy 1** (Section 4.5, Eq. `\eqref{logqM}` and Table 1 `\label{qvaluetable}`):
     chain-rule factor $-\frac{1}{\sigma}$ omission on `generalizedNormalPDFReal 0 2 2` and
     $x \to \infty$ divergence direction for $0 < \alpha < 1, q > 1$.
   - **Discrepancy 2** (Section 4.5, Eqs. `\eqref{logDM}`–`\eqref{logDA}`):
     left-hand side $\log(f / (\beta + f))$ versus $\log(\beta + f)$ on
     `generalizedNormalPDFReal 0 1 2` with $\beta = 1 > 0$.
   - **Discrepancy 3** (Appendix B.1, line 464):
     on the actual exponential power distribution $(\mu, \sigma)$ submatrix of
     `epQScoreFisherMatrix 1 (1 / 2) 0 (14 / 5) 2` ($\alpha = 2 > 3/2$, $q = 1/2 \in (0, 1)$,
     $\sigma = 14/5 > 0$), all leading principal minors are strictly positive and
     $F_{00}^2 > F_{01} F_{10}$, yet the quadratic form is strictly negative at $v = (7, 1)^T$
     (`¬ IsQuadPosSemidef`).
   - **Discrepancy 4** (Appendix C.1, Eq. `\eqref{Esmsg}` line 497):
     central lower-incomplete-gamma shape $2 - 3/\alpha_2$ versus $2 - 2/\alpha_2$ on
     `generalizedNormalPDFReal 0 1 2` with $\alpha_1 = \alpha_2 = \alpha_3 = 2$, $k = 1$, $t = 2$.
   - **Discrepancy 5** (Appendix C.2, Eq. `\eqref{Esmsmq}` line 523 and Eq. `\eqref{Esalsgq}`
     line 552): sign of $2$ inside $\alpha(\cdots)$ for $E_{\mu\mu}$ at $\alpha = 2, q = 1/2,
     \sigma = 1$, and sign of $\psi^{(0)}(2 - 1/\alpha)$ for $E_{\alpha\sigma}$ at
     $\alpha = 100 > 3/2, q = 1/2, \sigma = 1$.

## Main declarations

* `Papers.«arxiv-2102.03262».epQScoreFisherMatrix_eq_qScoreFisherMatrix`,
  `Papers.«arxiv-2102.03262».epCombinedRegions`,
  `Papers.«arxiv-2102.03262».epCombinedScoreDeriv2`,
  `Papers.«arxiv-2102.03262».epCombinedScoreFisherMatrix_eq`,
  `Papers.«arxiv-2102.03262».epCombinedScoreFisherMatrix_det_symm_pos`,
  `Papers.«arxiv-2102.03262».epCombinedScoreFisher_ellipsoidVolume_pos`.
* `Papers.«arxiv-2102.03262».counterexample_logqM_deriv_ne_paperDisplayed`,
  `Papers.«arxiv-2102.03262».counterexample_table1_q_gt_one_alpha_lt_one`,
  `Papers.«arxiv-2102.03262».counterexample_logDS_lhs_ratio_ne_rhs`,
  `Papers.«arxiv-2102.03262».counterexample_epQScoreFisher_minors_pos_not_quadPosSemidef`,
  `Papers.«arxiv-2102.03262».counterexample_epCombinedFisherMuSigma_paperDisplayed_ne`,
  `Papers.«arxiv-2102.03262».counterexample_epQScoreFisher_mu_mu_paperDisplayed_neg`,
  `Papers.«arxiv-2102.03262».counterexample_epQScoreFisher_alpha_sigma_paperDisplayed_ne`.

## Source correspondence

All references are to `EEq.tex`, `table1.tex`, and `table2.tex`
(`arXiv:2102.03262v1`):
* Sections 5–6 and Appendix C synthesis: `epQScoreFisherMatrix_eq_qScoreFisherMatrix`,
  `epCombinedScoreFisherMatrix_eq`, `epCombinedScoreFisherMatrix_det_symm_pos`,
  `epCombinedScoreFisher_ellipsoidVolume_pos`.
* Section 4.5 (`\label{logqM}`, `\label{qvaluetable}`, `\label{logDM}`–`\label{logDA}`):
  `counterexample_logqM_deriv_ne_paperDisplayed`, `counterexample_table1_q_gt_one_alpha_lt_one`,
  `counterexample_logDS_lhs_ratio_ne_rhs`.
* Appendix B.1 (`\label{proofofFisherM}`, line 464):
  `counterexample_epQScoreFisher_minors_pos_not_quadPosSemidef`.
* Appendix C.1 (`\label{Esmsg}`, line 497):
  `paperDisplayedCombinedFisherMuSigma`,
  `counterexample_epCombinedFisherMuSigma_paperDisplayed_ne`.
* Appendix C.2 (`\label{Esmsmq}` line 523 and `\label{Esalsgq}` line 552):
  `paperDisplayedQScoreFisherMuMu`, `paperDisplayedQScoreFisherAlphaSigma`,
  `counterexample_epQScoreFisher_mu_mu_paperDisplayed_neg`,
  `counterexample_epQScoreFisher_alpha_sigma_paperDisplayed_ne`.

## Formalization notes

Documents and proves concrete genuine-carrier counterexamples for all five statement discrepancies
recorded in `README.md#formalization-notes`.
-/

public section

open scoped BigOperators ENNReal Matrix Topology
open Filter Finset MeasureTheory Set TauCeti.Probability

namespace Papers.arxiv_2102_03262

/-! ### 1. Cross-section synthesis bridges (Sections 5–6 and Appendix C) -/

section SynthesisBridges

/-- Exact synthesis bridge between Section 5 (`qScoreFisherMatrix` on `Set.univ`) and Appendix C.2
(`epQScoreFisherMatrix`). -/
theorem epQScoreFisherMatrix_eq_qScoreFisherMatrix (n q μ σ α : ℝ) :
    epQScoreFisherMatrix n q μ σ α =
      qScoreFisherMatrix n q Set.univ (epParamSignedScore μ σ α) (epScoreDerivVec μ σ α)
        (generalizedNormalPDFReal μ σ α) := by
  ext r c
  simp [epQScoreFisherMatrix_apply, qScoreFisherMatrix_apply, epQScoreFisherIntegrand_apply]

/-- Three-interval partition $(-\infty, \mu - k)$, $[\mu - k, \mu + t]$, $(\mu + t, \infty)$ of
$\mathbb{R}$ for the combined score $S^*$ Fisher matrix. -/
def epCombinedRegions (μ k t : ℝ) : Fin 3 → Set ℝ :=
  ![Iio (μ - k), Icc (μ - k) (μ + t), Ioi (μ + t)]

theorem epCombinedRegions_def (μ k t : ℝ) :
    epCombinedRegions μ k t = ![Iio (μ - k), Icc (μ - k) (μ + t), Ioi (μ + t)] := by rfl

@[simp] theorem epCombinedRegions_zero (μ k t : ℝ) :
    epCombinedRegions μ k t 0 = Iio (μ - k) := by rfl

@[simp] theorem epCombinedRegions_one (μ k t : ℝ) :
    epCombinedRegions μ k t 1 = Icc (μ - k) (μ + t) := by rfl

@[simp] theorem epCombinedRegions_two (μ k t : ℝ) :
    epCombinedRegions μ k t 2 = Ioi (μ + t) := by rfl

/-- Two-parameter $(\mu, \sigma)$ score-derivative vector for region $j \in \mathrm{Fin}\, 3$ with
shape parameters $(\alpha_1, \alpha_2, \alpha_3)$. -/
noncomputable def epCombinedScoreDeriv2 (μ σ α₁ α₂ α₃ : ℝ) (j : Fin 3) (x : ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then epSignedScoreDerivMu μ σ (![α₁, α₂, α₃] j) x
  else epSignedScoreDerivSigma μ σ (![α₁, α₂, α₃] j) x

theorem epCombinedScoreDeriv2_def (μ σ α₁ α₂ α₃ : ℝ) (j : Fin 3) (x : ℝ) (i : Fin 2) :
    epCombinedScoreDeriv2 μ σ α₁ α₂ α₃ j x i =
      if i = 0 then epSignedScoreDerivMu μ σ (![α₁, α₂, α₃] j) x
      else epSignedScoreDerivSigma μ σ (![α₁, α₂, α₃] j) x := by rfl

@[simp] theorem epCombinedScoreDeriv2_zero (μ σ α₁ α₂ α₃ : ℝ) (j : Fin 3) (x : ℝ) :
    epCombinedScoreDeriv2 μ σ α₁ α₂ α₃ j x 0 = epSignedScoreDerivMu μ σ (![α₁, α₂, α₃] j) x := by
  rfl

@[simp] theorem epCombinedScoreDeriv2_one (μ σ α₁ α₂ α₃ : ℝ) (j : Fin 3) (x : ℝ) :
    epCombinedScoreDeriv2 μ σ α₁ α₂ α₃ j x 1 =
      epSignedScoreDerivSigma μ σ (![α₁, α₂, α₃] j) x := by rfl

/-- Exact bridge from the Section 5 `combinedScoreFisherMatrix` to the Appendix C.1 entries
`epCombinedFisherMuMu`, `epCombinedFisherMuSigma`, and `epCombinedFisherSigmaSigma`
(Eq. `\eqref{musigmaalphaFS}`). -/
theorem epCombinedScoreFisherMatrix_eq (n μ σ α₁ α₂ α₃ k t : ℝ) :
    combinedScoreFisherMatrix n (epCombinedRegions μ k t)
        (epCombinedScoreDeriv2 μ σ α₁ α₂ α₃) (generalizedNormalPDFReal μ σ α₂) =
      Matrix.of ![![n * epCombinedFisherMuMu μ σ α₁ α₂ α₃ k t,
                    n * epCombinedFisherMuSigma μ σ α₁ α₂ α₃ k t],
                  ![n * epCombinedFisherMuSigma μ σ α₁ α₂ α₃ k t,
                    n * epCombinedFisherSigmaSigma μ σ α₁ α₂ α₃ k t]] := by
  ext r c
  have hsymm := congr_fun (congr_fun
    (isSymm_combinedScoreFisherMatrix n (epCombinedRegions μ k t)
      (epCombinedScoreDeriv2 μ σ α₁ α₂ α₃) (generalizedNormalPDFReal μ σ α₂)) 0) 1
  simp only [Matrix.transpose_apply] at hsymm
  fin_cases r <;> fin_cases c
  · rw [combinedScoreFisherMatrix_apply, Fin.sum_univ_three]
    simp [epCombinedFisherMuMu_apply, epCombinedFisherMuMuScaled_apply, sq]
  · rw [combinedScoreFisherMatrix_apply, Fin.sum_univ_three]
    simp [epCombinedFisherMuSigma_apply, epCombinedFisherMuSigmaScaled_apply]
  · simp only [Fin.mk_one, Fin.zero_eta, hsymm, combinedScoreFisherMatrix_apply,
      Fin.sum_univ_three]
    simp [epCombinedFisherMuSigma_apply, epCombinedFisherMuSigmaScaled_apply]
  · rw [combinedScoreFisherMatrix_apply, Fin.sum_univ_three]
    simp [epCombinedFisherSigmaSigma_apply, epCombinedFisherSigmaSigmaScaled_apply, sq]

/-- Under symmetric thresholds $k = t > 0$ and $\alpha_1 = \alpha_3$ with $\alpha_2 > 3/2$,
$\sigma > 0$, and $n > 0$, the Section 5 combined Fisher matrix has strictly positive determinant
$n^2 E_{\mu\mu} E_{\sigma\sigma} > 0$. -/
theorem epCombinedScoreFisherMatrix_det_symm_pos {n μ σ α₁ α₂ k : ℝ}
    (hn : 0 < n) (hσ : 0 < σ) (hα₂ : 3 / 2 < α₂) (hk : 0 < k) :
    0 < (combinedScoreFisherMatrix n (epCombinedRegions μ k k)
          (epCombinedScoreDeriv2 μ σ α₁ α₂ α₁) (generalizedNormalPDFReal μ σ α₂)).det := by
  rw [epCombinedScoreFisherMatrix_eq, Matrix.det_fin_two_of,
    epCombinedFisherMuSigma_eq_zero_of_symm hσ (by linarith) hk, mul_zero, mul_zero, sub_zero]
  have hm := epCombinedFisherMuMu_pos (μ := μ) (α₁ := α₁) (α₃ := α₁) hσ hα₂ hk hk
  have hs := epCombinedFisherSigmaSigma_pos (μ := μ) (α₁ := α₁) (α₃ := α₁) hσ hα₂ hk hk
  positivity

/-- End-to-end Section 5 → Appendix C.1 → Section 6.1 bridge: for $n > 0$, $v > 0$, $\sigma > 0$,
$\alpha_2 > 3/2$, and symmetric threshold $k > 0$, the confidence-ellipsoid volume
`fisherEllipsoidVolume` evaluated at the combined score Fisher matrix determinant is strictly
positive and equals $\frac{2 \pi v}{n \sqrt{\det F_{\log}}}$. -/
theorem epCombinedScoreFisher_ellipsoidVolume_pos {n v μ σ α₁ α₂ k : ℝ}
    (hn : 0 < n) (hv : 0 < v) (hσ : 0 < σ) (hα₂ : 3 / 2 < α₂) (hk : 0 < k) :
    let F := combinedScoreFisherMatrix n (epCombinedRegions μ k k)
      (epCombinedScoreDeriv2 μ σ α₁ α₂ α₁) (generalizedNormalPDFReal μ σ α₂)
    0 < fisherEllipsoidVolume n v 2 F.det ∧
      fisherEllipsoidVolume n v 2 F.det = 2 * Real.pi * v / (n * Real.sqrt F.det) := by
  intro F
  have hdet : 0 < F.det := epCombinedScoreFisherMatrix_det_symm_pos hn hσ hα₂ hk
  exact ⟨fisherEllipsoidVolume_pos hn hv 2 hdet, fisherEllipsoidVolume_two n v F.det⟩

end SynthesisBridges

/-! ### 2. Genuine-carrier counterexamples for `README.md#formalization-notes` -/

section Counterexamples

/-- **Discrepancy 1a (`\label{logqM}`, `EEq.tex:240`)**: At $\mu = 0$, $\sigma = 2 > 0$,
$\alpha = 2 > 0$, $q = 1$, and $x = 2 > \mu$, the true $\mu$-derivative of
$\log_q f(x; \mu, \sigma, \alpha)$ equals $1$, whereas the formula $-f^{1-q} \alpha y^{\alpha-1}$
printed in Eq. `\eqref{logqM}` evaluates to $-2 \ne 1$. -/
theorem counterexample_logqM_deriv_ne_paperDisplayed :
    deriv (fun μ' : ℝ ↦ realQLog 1 (generalizedNormalPDFReal μ' 2 2 2)) 0 = 1 ∧
      paperDisplayedLogQScoreMu 1 0 2 2 2 = -2 ∧
      deriv (fun μ' : ℝ ↦ realQLog 1 (generalizedNormalPDFReal μ' 2 2 2)) 0 ≠
        paperDisplayedLogQScoreMu 1 0 2 2 2 := by
  have hσ : (0 : ℝ) < 2 := by norm_num
  have hα : (0 : ℝ) < 2 := by norm_num
  have hx : (2 : ℝ) ≠ 0 := by norm_num
  have hd := (hasDerivAt_realQLog_generalizedNormalPDFReal_mu 1 hσ hα hx).deriv
  have htrue : epLogQScoreMu 1 0 2 2 2 = 1 := by
    rw [epLogQScoreMu_apply]
    simp [Real.sign_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hpap : paperDisplayedLogQScoreMu 1 0 2 2 2 = -2 := by
    rw [paperDisplayedLogQScoreMu_apply]
    norm_num
  exact ⟨hd.trans htrue, hpap, by rw [hd, htrue, hpap]; norm_num⟩

/-- **Discrepancy 1b (Table 1 `\label{qvaluetable}`, `table1.tex:7`)**: For $0 < \alpha = 1/2 < 1$,
$q = 2 > 1$, $\mu = 0$, and $\sigma = 1 > 0$, the paper's displayed formula
`paperDisplayedLogQScoreMu 2 0 1 (1 / 2) x` diverges to $-\infty$ (`atBot`) as $x \to +\infty$, not
$+\infty$ (`atTop`) as printed in Table 1 (`table1.tex:7`), while for $\alpha = 2 > 1, q = 2 > 1$
the true $\mu$-score `epLogQScoreMu 2 0 1 2 x` diverges to $+\infty$ rather than $-\infty$. -/
theorem counterexample_table1_q_gt_one_alpha_lt_one :
    Tendsto (paperDisplayedLogQScoreMu 2 0 1 (1 / 2)) atTop atBot ∧
      ¬ Tendsto (paperDisplayedLogQScoreMu 2 0 1 (1 / 2)) atTop atTop ∧
      Tendsto (epLogQScoreMu 2 0 1 2) atTop atTop := by
  have hbot : Tendsto (paperDisplayedLogQScoreMu 2 0 1 (1 / 2)) atTop atBot :=
    tendsto_paperDisplayedLogQScoreMu_atTop_of_one_lt (by norm_num) 0 (by norm_num) (by norm_num)
  have hnot_top : ¬ Tendsto (paperDisplayedLogQScoreMu 2 0 1 (1 / 2)) atTop atTop := by
    intro htop
    have h1 := (htop.eventually_gt_atTop (0 : ℝ)).and (hbot.eventually_lt_atBot (0 : ℝ))
    rcases h1.exists with ⟨x, hx1, hx2⟩
    linarith
  exact ⟨hbot, hnot_top,
    tendsto_epLogQScoreMu_atTop_of_one_lt (by norm_num) 0 (by norm_num) (by norm_num)⟩

/-- **Discrepancy 2 (`\label{logDM}`–`\label{logDA}`, `EEq.tex:253–259`)**: At $\beta = 1 > 0$,
$\mu = 0$, $\sigma = 1 > 0$, $\alpha = 2 > 0$, and $x = 1 > \mu$, the $\sigma$-derivative of the
printed left-hand side $\log(f / (\beta + f))$ does not equal the right-hand side
`epDistortedScoreSigma 1 0 1 2 1` (which is the $\sigma$-derivative of $\log(\beta + f)$). -/
theorem counterexample_logDS_lhs_ratio_ne_rhs :
    deriv (fun σ' : ℝ ↦ Real.log (generalizedNormalPDFReal 0 σ' 2 1 /
        (1 + generalizedNormalPDFReal 0 σ' 2 1))) 1 ≠
      epDistortedScoreSigma 1 0 1 2 1 := by
  have hσ : (0 : ℝ) < 1 := by norm_num
  have hα : (0 : ℝ) < 2 := by norm_num
  set f1 : ℝ := generalizedNormalPDFReal 0 1 2 1
  have hf1_pos : 0 < f1 := generalizedNormalPDFReal_pos hσ hα 0 1
  have hlogf : HasDerivAt (fun σ' : ℝ ↦ Real.log (generalizedNormalPDFReal 0 σ' 2 1))
      (epLogQScoreSigma 1 0 1 2 1) 1 := by
    simpa [realQLog_one] using
      hasDerivAt_realQLog_generalizedNormalPDFReal_sigma (μ := 0) 1 hσ hα 1
  have hlogadd : HasDerivAt (fun σ' : ℝ ↦ Real.log (1 + generalizedNormalPDFReal 0 σ' 2 1))
      (epDistortedScoreSigma 1 0 1 2 1) 1 :=
    hasDerivAt_log_add_generalizedNormalPDFReal_sigma (μ := 0) (by norm_num) hσ hα 1
  have hdiff : HasDerivAt (fun σ' : ℝ ↦ Real.log (generalizedNormalPDFReal 0 σ' 2 1 /
        (1 + generalizedNormalPDFReal 0 σ' 2 1)))
      (epLogQScoreSigma 1 0 1 2 1 - epDistortedScoreSigma 1 0 1 2 1) 1 := by
    refine (hlogf.sub hlogadd).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hσ] with σ' hσ'
    dsimp only [Pi.sub_apply]
    have hf_pos : 0 < generalizedNormalPDFReal 0 σ' 2 1 := generalizedNormalPDFReal_pos hσ' hα 0 1
    exact Real.log_div hf_pos.ne' (by positivity)
  rw [hdiff.deriv]
  have hL : epLogQScoreSigma 1 0 1 2 1 = 1 := by
    rw [epLogQScoreSigma_apply]
    norm_num
  have hf1_lt_one : f1 < 1 := by
    dsimp [f1]
    rw [generalizedNormalPDFReal_of_pos hσ hα 0 1]
    have hG : Real.Gamma (2 : ℝ)⁻¹ = Real.sqrt Real.pi := by
      rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, Real.Gamma_one_half_eq]
    rw [hG]
    have hsqrt : (1 : ℝ) < Real.sqrt Real.pi := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by linarith [Real.pi_gt_three])
    have hexp : Real.exp (-|(1 - (0 : ℝ)) / 1| ^ (2 : ℝ)) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      norm_num
    have hdiv : (2 : ℝ) / (2 * 1 * Real.sqrt Real.pi) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    nlinarith [Real.exp_pos (-|(1 - (0 : ℝ)) / 1| ^ (2 : ℝ))]
  have hR : epDistortedScoreSigma 1 0 1 2 1 = f1 / (1 + f1) := by
    rw [epDistortedScoreSigma_apply]
    change (f1 / (1 + f1)) * (-1 / 1 + (2 / 1) * (|1 - 0| / 1) ^ (2 : ℝ)) = f1 / (1 + f1)
    norm_num
  intro heq
  rw [hL, hR] at heq
  have h1f : (0 : ℝ) < 1 + f1 := by linarith
  have : 1 - f1 / (1 + f1) = f1 / (1 + f1) := heq
  field_simp [h1f.ne'] at this
  linarith

/-- Two-dimensional $(\mu, \sigma)$ submatrix of `epQScoreFisherMatrix n q μ σ α`. -/
noncomputable def epQScoreFisherSubmatrix2 (n q μ σ α : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r c : Fin 2 ↦ epQScoreFisherMatrix n q μ σ α r.castSucc c.castSucc

theorem epQScoreFisherSubmatrix2_def (n q μ σ α : ℝ) :
    epQScoreFisherSubmatrix2 n q μ σ α =
      Matrix.of fun r c : Fin 2 ↦ epQScoreFisherMatrix n q μ σ α r.castSucc c.castSucc := by rfl

@[simp] theorem epQScoreFisherSubmatrix2_apply (n q μ σ α : ℝ) (r c : Fin 2) :
    epQScoreFisherSubmatrix2 n q μ σ α r c =
      epQScoreFisherMatrix n q μ σ α r.castSucc c.castSucc := by rfl

/-- **Discrepancy 3 (Appendix B.1, `EEq.tex:464`)**: On the actual exponential power distribution
with $n = 1$, $q = 1/2 \in (0, 1)$, $\mu = 0$, $\sigma = 14/5 > 0$, and $\alpha = 2 > 3/2$, the
$2 \times 2$ $(\mu, \sigma)$ submatrix $A$ of `epQScoreFisherMatrix` satisfies:
1. $A_{00} > 0$, $A_{11} > 0$, and $A_{01} = 0$,
2. both leading principal minors are strictly positive ($A_{00} > 0$ and $\det A > 0$), and
   $A_{00}^2 > A_{01} A_{10}$,
3. yet for $v = (7, 1)^T$, $v^T A v < 0$, so `¬ IsQuadPosSemidef A`. -/
theorem counterexample_epQScoreFisher_minors_pos_not_quadPosSemidef :
    let A := epQScoreFisherSubmatrix2 1 (1 / 2) 0 (14 / 5) 2
    0 < A 0 0 ∧ 0 < A 1 1 ∧ A 0 1 = 0 ∧ 0 < A.det ∧ A 0 1 * A 1 0 < A 0 0 ^ 2 ∧
      dotProduct ![7, 1] (A.mulVec ![7, 1]) < 0 ∧ ¬ IsQuadPosSemidef A := by
  intro A
  have hσ : (0 : ℝ) < 14 / 5 := by norm_num
  have hα : (3 : ℝ) / 2 < 2 := by norm_num
  have hq : (1 : ℝ) / 2 < 2 := by norm_num
  set G : ℝ := Real.Gamma (2 : ℝ)⁻¹
  have hG_pos : 0 < G := Real.Gamma_pos_of_pos (by norm_num)
  have hG23 : Real.Gamma (2 - 3 / (2 : ℝ)) = G := by
    dsimp [G]; congr 1; norm_num
  have hG21 : Real.Gamma (2 - 1 / (2 : ℝ)) = (1 / 2) * G := by
    rw [show (2 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    dsimp [G]; ring
  have hG33 : Real.Gamma (3 - 3 / (2 : ℝ)) = (1 / 2) * G := by
    rw [show (3 : ℝ) - 3 / 2 = (2 : ℝ)⁻¹ + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    dsimp [G]; ring
  have hpow2_4 : (2 : ℝ) ^ ((1 : ℝ) / 2 - 1) * (2 : ℝ) ^ ((3 : ℝ) - 1 / 2) = 4 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hpow2_8 : (2 : ℝ) ^ ((1 : ℝ) / 2 - 1) * (2 : ℝ) ^ ((4 : ℝ) - 1 / 2) = 8 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    norm_num
  set K : ℝ := (14 / 5 : ℝ) ^ (-(5 : ℝ) / 2) * (3 / 2 : ℝ) ^ (-(3 : ℝ) / 2) * G *
    G ^ (-(3 : ℝ) / 2)
  have hK_pos : 0 < K := by dsimp [K]; positivity
  have hA00 : A 0 0 = (2 / 5) * K := by
    change epQScoreFisherMatrix 1 (1 / 2) 0 (14 / 5) 2 0 0 = (2 / 5) * K
    rw [epQScoreFisherMatrix_apply, one_mul, integral_epQScoreFisher_mu_mu hσ hα hq, hG23]
    have hlin : (2 : ℝ) + 3 * (14 / 5) * (1 / 2 - 1) - 1 / 2 +
        2 * (-2 + 2 * (14 / 5) * (1 - 1 / 2) + 1 / 2) = -(1 / 10) := by norm_num
    rw [hlin, show (1 : ℝ) / 2 - 3 = -(5 : ℝ) / 2 by norm_num,
      show (2 : ℝ) - 1 / 2 = 3 / 2 by norm_num,
      show (3 : ℝ) / 2 - 3 = -(3 : ℝ) / 2 by norm_num,
      show (1 : ℝ) / 2 - 2 = -(3 : ℝ) / 2 by norm_num]
    dsimp [K, G]
    calc -(2 : ℝ) ^ ((1 : ℝ) / 2 - 1) * (2 - 1) * (2 : ℝ) ^ ((3 : ℝ) - 1 / 2) *
          (14 / 5) ^ (-(5 : ℝ) / 2) * (3 / 2) ^ (-(3 : ℝ) / 2) * -(1 / 10) * G *
          G ^ (-(3 : ℝ) / 2)
      _ = ((2 : ℝ) ^ ((1 : ℝ) / 2 - 1) * (2 : ℝ) ^ ((3 : ℝ) - 1 / 2)) * (1 / 10) *
          ((14 / 5) ^ (-(5 : ℝ) / 2) * (3 / 2) ^ (-(3 : ℝ) / 2) * G * G ^ (-(3 : ℝ) / 2)) := by
            ring
      _ = (2 / 5) * ((14 / 5) ^ (-(5 : ℝ) / 2) * (3 / 2) ^ (-(3 : ℝ) / 2) * G *
            G ^ (-(3 : ℝ) / 2)) := by rw [hpow2_4]; ring
  have hA11 : A 1 1 = 2 * K := by
    change epQScoreFisherMatrix 1 (1 / 2) 0 (14 / 5) 2 1 1 = 2 * K
    rw [epQScoreFisherMatrix_apply, one_mul,
      integral_epQScoreFisher_sigma_sigma_simplified hσ hα hq, hG21,
      show (1 : ℝ) / 2 - 3 = -(5 : ℝ) / 2 by norm_num,
      show (2 : ℝ) - 1 / 2 = 3 / 2 by norm_num,
      show (1 : ℝ) / 2 - 2 = -(3 : ℝ) / 2 by norm_num]
    dsimp [K, G]
    calc (2 : ℝ) ^ ((1 : ℝ) / 2 - 1) * (2 - 1) ^ 2 * (2 : ℝ) ^ ((3 : ℝ) - 1 / 2) *
          (14 / 5) ^ (-(5 : ℝ) / 2) * (3 / 2) ^ (-(3 : ℝ) / 2) * (1 / 2 * G) *
          G ^ (-(3 : ℝ) / 2)
      _ = ((2 : ℝ) ^ ((1 : ℝ) / 2 - 1) * (2 : ℝ) ^ ((3 : ℝ) - 1 / 2)) * (1 / 2) *
          ((14 / 5) ^ (-(5 : ℝ) / 2) * (3 / 2) ^ (-(3 : ℝ) / 2) * G * G ^ (-(3 : ℝ) / 2)) := by
            ring
      _ = 2 * ((14 / 5) ^ (-(5 : ℝ) / 2) * (3 / 2) ^ (-(3 : ℝ) / 2) * G *
            G ^ (-(3 : ℝ) / 2)) := by rw [hpow2_4]; ring
  have hA01 : A 0 1 = 0 := by
    change epQScoreFisherMatrix 1 (1 / 2) 0 (14 / 5) 2 0 1 = 0
    rw [epQScoreFisherMatrix_apply, integral_epQScoreFisher_mu_sigma hσ hα, mul_zero]
  have hA10 : A 1 0 = -(28 / 5) * K := by
    change epQScoreFisherMatrix 1 (1 / 2) 0 (14 / 5) 2 1 0 = -(28 / 5) * K
    rw [epQScoreFisherMatrix_apply, one_mul, ← epQScoreFisher_alpha_mu_eq_sigma_mu hσ hα hq,
      integral_epQScoreFisher_alpha_mu hσ hα hq, hG33]
    have hsig : (14 / 5 : ℝ) ^ ((1 : ℝ) / 2 - 2) = (14 / 5) * (14 / 5 : ℝ) ^ (-(5 : ℝ) / 2) := by
      rw [show (1 : ℝ) / 2 - 2 = 1 + (-(5 : ℝ) / 2) by norm_num, Real.rpow_add hσ, Real.rpow_one]
    rw [hsig, show (2 : ℝ) - 1 / 2 = 3 / 2 by norm_num,
      show (3 : ℝ) / 2 - 3 = -(3 : ℝ) / 2 by norm_num,
      show (1 : ℝ) / 2 - 2 = -(3 : ℝ) / 2 by norm_num]
    dsimp [K, G]
    calc (2 : ℝ) ^ ((1 : ℝ) / 2 - 1) * (2 - 1) * (2 : ℝ) ^ ((4 : ℝ) - 1 / 2) *
          (14 / 5 * (14 / 5) ^ (-(5 : ℝ) / 2)) * (3 / 2) ^ (-(3 : ℝ) / 2) * (1 / 2 - 1) *
          (1 / 2 * G) * G ^ (-(3 : ℝ) / 2)
      _ = ((2 : ℝ) ^ ((1 : ℝ) / 2 - 1) * (2 : ℝ) ^ ((4 : ℝ) - 1 / 2)) * (-7 / 10) *
          ((14 / 5) ^ (-(5 : ℝ) / 2) * (3 / 2) ^ (-(3 : ℝ) / 2) * G * G ^ (-(3 : ℝ) / 2)) := by
            ring
      _ = -(28 / 5) * ((14 / 5) ^ (-(5 : ℝ) / 2) * (3 / 2) ^ (-(3 : ℝ) / 2) * G *
            G ^ (-(3 : ℝ) / 2)) := by rw [hpow2_8]; ring
  have hA00_pos : 0 < A 0 0 := by rw [hA00]; linarith
  have hA11_pos : 0 < A 1 1 := by rw [hA11]; linarith
  have hdet_pos : 0 < A.det := by
    rw [det_fin_two_of_upper_zero hA01]
    exact mul_pos hA00_pos hA11_pos
  have hsq_pos : A 0 1 * A 1 0 < A 0 0 ^ 2 := by
    rw [hA01, zero_mul]
    exact sq_pos_of_pos hA00_pos
  have hquad_neg : dotProduct ![7, 1] (A.mulVec ![7, 1]) < 0 := by
    have hexpand : dotProduct ![7, 1] (A.mulVec ![7, 1]) =
        49 * A 0 0 + 7 * A 0 1 + 7 * A 1 0 + A 1 1 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [hexpand, hA00, hA01, hA10, hA11]
    linarith
  have hnot_psd : ¬ IsQuadPosSemidef A := fun hpsd ↦
    not_le_of_gt hquad_neg ((isQuadPosSemidef_iff A).mp hpsd ![7, 1])
  exact ⟨hA00_pos, hA11_pos, hA01, hdet_pos, hsq_pos, hquad_neg, hnot_psd⟩

/-- Literal formula printed in Appendix C.1, Eq. `\eqref{Esmsg}` (`EEq.tex:496–497`), with central
shape parameter $2 - 3/\alpha_2$ instead of $2 - 2/\alpha_2$. -/
noncomputable def paperDisplayedCombinedFisherMuSigma (σ α₁ α₂ α₃ k t : ℝ) : ℝ :=
  (1 / (2 * σ ^ 2 * Real.Gamma α₂⁻¹)) *
    (-(α₁ ^ 2 - α₁) ^ 2 * Real.upperIncompleteGamma ((2 * α₁ - 2) / α₂) ((k / σ) ^ α₂) +
      (α₃ ^ 2 - α₃) ^ 2 * Real.upperIncompleteGamma ((2 * α₃ - 2) / α₂) ((t / σ) ^ α₂) +
      (α₂ ^ 2 - α₂) ^ 2 *
        (-TauCeti.lowerIncompleteGamma (2 - 3 / α₂) ((k / σ) ^ α₂) +
          TauCeti.lowerIncompleteGamma (2 - 3 / α₂) ((t / σ) ^ α₂)))

theorem paperDisplayedCombinedFisherMuSigma_def :
    paperDisplayedCombinedFisherMuSigma = fun σ α₁ α₂ α₃ k t : ℝ ↦
      (1 / (2 * σ ^ 2 * Real.Gamma α₂⁻¹)) *
        (-(α₁ ^ 2 - α₁) ^ 2 * Real.upperIncompleteGamma ((2 * α₁ - 2) / α₂) ((k / σ) ^ α₂) +
          (α₃ ^ 2 - α₃) ^ 2 * Real.upperIncompleteGamma ((2 * α₃ - 2) / α₂) ((t / σ) ^ α₂) +
          (α₂ ^ 2 - α₂) ^ 2 *
            (-TauCeti.lowerIncompleteGamma (2 - 3 / α₂) ((k / σ) ^ α₂) +
              TauCeti.lowerIncompleteGamma (2 - 3 / α₂) ((t / σ) ^ α₂))) := by rfl

@[simp] theorem paperDisplayedCombinedFisherMuSigma_apply (σ α₁ α₂ α₃ k t : ℝ) :
    paperDisplayedCombinedFisherMuSigma σ α₁ α₂ α₃ k t =
      (1 / (2 * σ ^ 2 * Real.Gamma α₂⁻¹)) *
        (-(α₁ ^ 2 - α₁) ^ 2 * Real.upperIncompleteGamma ((2 * α₁ - 2) / α₂) ((k / σ) ^ α₂) +
          (α₃ ^ 2 - α₃) ^ 2 * Real.upperIncompleteGamma ((2 * α₃ - 2) / α₂) ((t / σ) ^ α₂) +
          (α₂ ^ 2 - α₂) ^ 2 *
            (-TauCeti.lowerIncompleteGamma (2 - 3 / α₂) ((k / σ) ^ α₂) +
              TauCeti.lowerIncompleteGamma (2 - 3 / α₂) ((t / σ) ^ α₂))) := by rfl

/-- **Discrepancy 4 (Appendix C.1, Eq. `\eqref{Esmsg}`, `EEq.tex:496–497`)**: At $\mu = 0$,
$\sigma = 1 > 0$, $\alpha_1 = \alpha_2 = \alpha_3 = 2 > 3/2$, $k = 1 > 0$, and $t = 2 > 0$, the
true integral `epCombinedFisherMuSigma 0 1 2 2 2 1 2` equals $0$, whereas
`paperDisplayedCombinedFisherMuSigma 1 2 2 2 1 2` is strictly negative (hence unequal). -/
theorem counterexample_epCombinedFisherMuSigma_paperDisplayed_ne :
    epCombinedFisherMuSigma 0 1 2 2 2 1 2 = 0 ∧
      paperDisplayedCombinedFisherMuSigma 1 2 2 2 1 2 < 0 ∧
      epCombinedFisherMuSigma 0 1 2 2 2 1 2 ≠
        paperDisplayedCombinedFisherMuSigma 1 2 2 2 1 2 := by
  have hu1 : Real.upperIncompleteGamma 1 1 = Real.exp (-1) :=
    Real.upperIncompleteGamma_one_left (by norm_num)
  have hu4 : Real.upperIncompleteGamma 1 4 = Real.exp (-4) :=
    Real.upperIncompleteGamma_one_left (by norm_num)
  have hl1 : TauCeti.lowerIncompleteGamma 1 1 = 1 - Real.exp (-1) :=
    TauCeti.lowerIncompleteGamma_one (by norm_num)
  have hl4 : TauCeti.lowerIncompleteGamma 1 4 = 1 - Real.exp (-4) :=
    TauCeti.lowerIncompleteGamma_one (by norm_num)
  have htrue : epCombinedFisherMuSigma 0 1 2 2 2 1 2 = 0 := by
    rw [epCombinedFisherMuSigma_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    have hbr :
        -((2 : ℝ) ^ 2 - 2) ^ 2 *
            Real.upperIncompleteGamma ((2 * 2 - 2) / 2) ((1 / 1) ^ (2 : ℝ)) +
          ((2 : ℝ) ^ 2 - 2) ^ 2 *
            Real.upperIncompleteGamma ((2 * 2 - 2) / 2) ((2 / 1) ^ (2 : ℝ)) +
          ((2 : ℝ) ^ 2 - 2) ^ 2 *
            (-TauCeti.lowerIncompleteGamma (2 - 2 / 2) ((1 / 1) ^ (2 : ℝ)) +
              TauCeti.lowerIncompleteGamma (2 - 2 / 2) ((2 / 1) ^ (2 : ℝ))) = 0 := by
      norm_num [hu1, hu4, hl1, hl4]
      ring
    rw [hbr, mul_zero]
  have hneg : paperDisplayedCombinedFisherMuSigma 1 2 2 2 1 2 < 0 := by
    rw [paperDisplayedCombinedFisherMuSigma_apply]
    have hnorm : (2 * 2 - 2) / (2 : ℝ) = 1 ∧ ((1 : ℝ) / 1) ^ (2 : ℝ) = 1 ∧
        ((2 : ℝ) / 1) ^ (2 : ℝ) = 4 ∧ (2 : ℝ) - 3 / 2 = 1 / 2 := by
      refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
    rw [hnorm.1, hnorm.2.1, hnorm.2.2.1, hnorm.2.2.2, hu1, hu4]
    have hl_diff :
        -TauCeti.lowerIncompleteGamma (1 / 2) 1 + TauCeti.lowerIncompleteGamma (1 / 2) 4 =
          (∫ u in (1 : ℝ)..2, u ^ (-(1 : ℝ) / 2) * Real.exp (-u)) +
            ∫ u in (2 : ℝ)..4, u ^ (-(1 : ℝ) / 2) * Real.exp (-u) := by
      rw [TauCeti.lowerIncompleteGamma_eq_integral (by norm_num : (0 : ℝ) ≤ 1),
        TauCeti.lowerIncompleteGamma_eq_integral (by norm_num : (0 : ℝ) ≤ 4),
        show (1 : ℝ) / 2 - 1 = -(1 : ℝ) / 2 by norm_num]
      have hs04 := intervalIntegral.integral_add_adjacent_intervals
        (TauCeti.intervalIntegrable_rpow_mul_exp_neg (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 2) 0 1)
        (TauCeti.intervalIntegrable_rpow_mul_exp_neg (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 2) 1 4)
      have hs14 := intervalIntegral.integral_add_adjacent_intervals
        (TauCeti.intervalIntegrable_rpow_mul_exp_neg (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 2) 1 2)
        (TauCeti.intervalIntegrable_rpow_mul_exp_neg (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 2) 2 4)
      linarith
    have hexp_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
        ∫ u in a..b, Real.exp (-u) = Real.exp (-a) - Real.exp (-b) := by
      intro a b ha hab
      have hla := TauCeti.lowerIncompleteGamma_one ha
      have hlb := TauCeti.lowerIncompleteGamma_one (ha.trans hab)
      rw [TauCeti.lowerIncompleteGamma_eq_integral ha] at hla
      rw [TauCeti.lowerIncompleteGamma_eq_integral (ha.trans hab)] at hlb
      have hs := intervalIntegral.integral_add_adjacent_intervals
        (TauCeti.intervalIntegrable_rpow_mul_exp_neg (by norm_num : (-1 : ℝ) < 1 - 1) 0 a)
        (TauCeti.intervalIntegrable_rpow_mul_exp_neg (by norm_num : (-1 : ℝ) < 1 - 1) a b)
      simp only [sub_self, Real.rpow_zero, one_mul] at hla hlb hs
      linarith
    have hint0_12 : IntervalIntegrable (fun u : ℝ ↦ Real.exp (-u)) volume 1 2 := by
      simpa using TauCeti.intervalIntegrable_rpow_mul_exp_neg (by norm_num : (-1 : ℝ) < 0) 1 2
    have h12 : ∫ u in (1 : ℝ)..2, u ^ (-(1 : ℝ) / 2) * Real.exp (-u) ≤
        Real.exp (-1) - Real.exp (-2) := by
      rw [← hexp_int 1 2 (by norm_num) (by norm_num)]
      refine intervalIntegral.integral_mono_on (by norm_num)
        (TauCeti.intervalIntegrable_rpow_mul_exp_neg (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 2) 1 2)
        hint0_12 fun u hu ↦ ?_
      have hu_ge : (1 : ℝ) ≤ u := hu.1
      have hrp : u ^ (-(1 : ℝ) / 2) ≤ 1 := by
        rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by norm_num, Real.rpow_neg (by linarith)]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow hu_ge (by norm_num))
      exact mul_le_of_le_one_left (Real.exp_pos (-u)).le hrp
    have hint0_24 : IntervalIntegrable (fun u : ℝ ↦ Real.exp (-u)) volume 2 4 := by
      simpa using TauCeti.intervalIntegrable_rpow_mul_exp_neg (by norm_num : (-1 : ℝ) < 0) 2 4
    have h24 : ∫ u in (2 : ℝ)..4, u ^ (-(1 : ℝ) / 2) * Real.exp (-u) <
        Real.exp (-2) - Real.exp (-4) := by
      have hbound : ∫ u in (2 : ℝ)..4, u ^ (-(1 : ℝ) / 2) * Real.exp (-u) ≤
          (4 / 5) * ∫ u in (2 : ℝ)..4, Real.exp (-u) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on (by norm_num)
          (TauCeti.intervalIntegrable_rpow_mul_exp_neg (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 2) 2 4)
          (hint0_24.const_mul (4 / 5)) fun u hu ↦ ?_
        have hu2 : (2 : ℝ) ≤ u := hu.1
        have hsq : (5 / 4 : ℝ) ≤ u ^ ((1 : ℝ) / 2) := by
          rw [← Real.sqrt_eq_rpow]
          have : (5 / 4 : ℝ) = Real.sqrt ((5 / 4) ^ 2) :=
            (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 4)).symm
          rw [this]
          exact Real.sqrt_le_sqrt (by linarith)
        have hrp : u ^ (-(1 : ℝ) / 2) ≤ 4 / 5 := by
          rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by norm_num, Real.rpow_neg (by linarith)]
          have := inv_anti₀ (by norm_num : (0 : ℝ) < 5 / 4) hsq
          simpa using this
        exact mul_le_mul_of_nonneg_right hrp (Real.exp_pos (-u)).le
      rw [hexp_int 2 4 (by norm_num) (by norm_num)] at hbound
      have hexp_lt : Real.exp (-4) < Real.exp (-2) := Real.exp_lt_exp.mpr (by norm_num)
      linarith
    have hG : 0 < Real.Gamma (2 : ℝ)⁻¹ := Real.Gamma_pos_of_pos (by norm_num)
    have hpre : 0 < 1 / (2 * (1 : ℝ) ^ 2 * Real.Gamma (2 : ℝ)⁻¹) := by positivity
    have hbr_neg :
        -((2 : ℝ) ^ 2 - 2) ^ 2 * Real.exp (-1) + ((2 : ℝ) ^ 2 - 2) ^ 2 * Real.exp (-4) +
          ((2 : ℝ) ^ 2 - 2) ^ 2 *
            (-TauCeti.lowerIncompleteGamma (1 / 2) 1 +
              TauCeti.lowerIncompleteGamma (1 / 2) 4) < 0 := by
      rw [hl_diff, show ((2 : ℝ) ^ 2 - 2) ^ 2 = 4 by norm_num]
      linarith
    exact mul_neg_of_pos_of_neg hpre hbr_neg
  exact ⟨htrue, hneg, by linarith⟩

/-- Literal formula printed in Appendix C.2, Eq. `\eqref{Esmsmq}` (`EEq.tex:522–523`), with $+2$ in
place of $-2$ inside $\alpha(\cdots)$. -/
noncomputable def paperDisplayedQScoreFisherMuMu (σ α q : ℝ) : ℝ :=
  -2 ^ (q - 1) * (α - 1) * α ^ (3 - q) * σ ^ (q - 3) * (2 - q) ^ (3 / α - 3) *
    (2 + 3 * σ * (q - 1) - q + α * (2 + 2 * σ * (1 - q) + q)) *
    Real.Gamma (2 - 3 / α) * Real.Gamma α⁻¹ ^ (q - 2)

theorem paperDisplayedQScoreFisherMuMu_def :
    paperDisplayedQScoreFisherMuMu = fun σ α q : ℝ ↦
      -2 ^ (q - 1) * (α - 1) * α ^ (3 - q) * σ ^ (q - 3) * (2 - q) ^ (3 / α - 3) *
        (2 + 3 * σ * (q - 1) - q + α * (2 + 2 * σ * (1 - q) + q)) *
        Real.Gamma (2 - 3 / α) * Real.Gamma α⁻¹ ^ (q - 2) := by rfl

@[simp] theorem paperDisplayedQScoreFisherMuMu_apply (σ α q : ℝ) :
    paperDisplayedQScoreFisherMuMu σ α q =
      -2 ^ (q - 1) * (α - 1) * α ^ (3 - q) * σ ^ (q - 3) * (2 - q) ^ (3 / α - 3) *
        (2 + 3 * σ * (q - 1) - q + α * (2 + 2 * σ * (1 - q) + q)) *
        Real.Gamma (2 - 3 / α) * Real.Gamma α⁻¹ ^ (q - 2) := by rfl

/-- **Discrepancy 5a (Appendix C.2, Eq. `\eqref{Esmsmq}`, `EEq.tex:522–523`)**: At $\mu = 0$,
$\sigma = 1 > 0$, $\alpha = 2 > 3/2$, and $q = 1/2 \in (0, 1)$, the true integral $E_{\mu\mu}$ is
strictly positive, whereas `paperDisplayedQScoreFisherMuMu 1 2 (1 / 2)` is strictly negative (and
similarly at $q = 1$, where the integrand is $(\partial_\mu S)^2 f \ge 0$). -/
theorem counterexample_epQScoreFisher_mu_mu_paperDisplayed_neg :
    0 < (∫ x : ℝ, epQScoreFisherIntegrand (1 / 2) 0 1 2 0 0 x) ∧
      paperDisplayedQScoreFisherMuMu 1 2 (1 / 2) < 0 ∧
      (∫ x : ℝ, epQScoreFisherIntegrand (1 / 2) 0 1 2 0 0 x) ≠
        paperDisplayedQScoreFisherMuMu 1 2 (1 / 2) := by
  have htrue : 0 < ∫ x : ℝ, epQScoreFisherIntegrand (1 / 2) 0 1 2 0 0 x := by
    rw [integral_epQScoreFisher_mu_mu (by norm_num) (by norm_num) (by norm_num)]
    have hlin : (2 : ℝ) + 3 * 1 * (1 / 2 - 1) - 1 / 2 +
        2 * (-2 + 2 * 1 * (1 - 1 / 2) + 1 / 2) = -1 := by norm_num
    rw [hlin]
    have hG1 : 0 < Real.Gamma (2 - 3 / (2 : ℝ)) := Real.Gamma_pos_of_pos (by norm_num)
    have hG2 : 0 < Real.Gamma (2 : ℝ)⁻¹ := Real.Gamma_pos_of_pos (by norm_num)
    have h1 : 0 < (2 : ℝ) ^ ((1 : ℝ) / 2 - 1) := Real.rpow_pos_of_pos (by norm_num) _
    have h2 : 0 < (2 : ℝ) ^ ((3 : ℝ) - 1 / 2) := Real.rpow_pos_of_pos (by norm_num) _
    have h3 : 0 < (1 : ℝ) ^ ((1 : ℝ) / 2 - 3) := Real.rpow_pos_of_pos (by norm_num) _
    have h4 : 0 < (2 - (1 : ℝ) / 2) ^ (3 / (2 : ℝ) - 3) := Real.rpow_pos_of_pos (by norm_num) _
    have h5 : 0 < Real.Gamma (2 : ℝ)⁻¹ ^ ((1 : ℝ) / 2 - 2) := Real.rpow_pos_of_pos hG2 _
    have hprod : 0 < (2 : ℝ) ^ ((1 : ℝ) / 2 - 1) * (2 - 1) * (2 : ℝ) ^ ((3 : ℝ) - 1 / 2) *
        (1 : ℝ) ^ ((1 : ℝ) / 2 - 3) * (2 - (1 : ℝ) / 2) ^ (3 / (2 : ℝ) - 3) *
        Real.Gamma (2 - 3 / (2 : ℝ)) * Real.Gamma (2 : ℝ)⁻¹ ^ ((1 : ℝ) / 2 - 2) := by positivity
    linarith
  have hpap : paperDisplayedQScoreFisherMuMu 1 2 (1 / 2) < 0 := by
    rw [paperDisplayedQScoreFisherMuMu_apply]
    have hlin : (2 : ℝ) + 3 * 1 * (1 / 2 - 1) - 1 / 2 +
        2 * (2 + 2 * 1 * (1 - 1 / 2) + 1 / 2) = 7 := by norm_num
    rw [hlin]
    have hG1 : 0 < Real.Gamma (2 - 3 / (2 : ℝ)) := Real.Gamma_pos_of_pos (by norm_num)
    have hG2 : 0 < Real.Gamma (2 : ℝ)⁻¹ := Real.Gamma_pos_of_pos (by norm_num)
    have h1 : 0 < (2 : ℝ) ^ ((1 : ℝ) / 2 - 1) := Real.rpow_pos_of_pos (by norm_num) _
    have h2 : 0 < (2 : ℝ) ^ ((3 : ℝ) - 1 / 2) := Real.rpow_pos_of_pos (by norm_num) _
    have h3 : 0 < (1 : ℝ) ^ ((1 : ℝ) / 2 - 3) := Real.rpow_pos_of_pos (by norm_num) _
    have h4 : 0 < (2 - (1 : ℝ) / 2) ^ (3 / (2 : ℝ) - 3) := Real.rpow_pos_of_pos (by norm_num) _
    have h5 : 0 < Real.Gamma (2 : ℝ)⁻¹ ^ ((1 : ℝ) / 2 - 2) := Real.rpow_pos_of_pos hG2 _
    have hprod : 0 < (2 : ℝ) ^ ((1 : ℝ) / 2 - 1) * (2 - 1) * (2 : ℝ) ^ ((3 : ℝ) - 1 / 2) *
        (1 : ℝ) ^ ((1 : ℝ) / 2 - 3) * (2 - (1 : ℝ) / 2) ^ (3 / (2 : ℝ) - 3) * 7 *
        Real.Gamma (2 - 3 / (2 : ℝ)) * Real.Gamma (2 : ℝ)⁻¹ ^ ((1 : ℝ) / 2 - 2) := by positivity
    linarith
  exact ⟨htrue, hpap, by linarith⟩

/-- Literal formula printed in Appendix C.2, Eq. `\eqref{Esalsgq}` (`EEq.tex:551–552`), with
$+\psi^{(0)}(2 - 1/\alpha)$ in place of $-\psi^{(0)}(2 - 1/\alpha)$. -/
noncomputable def paperDisplayedQScoreFisherAlphaSigma (σ α q : ℝ) : ℝ :=
  2 ^ (q - 1) * (α - 1) * (σ / α) ^ (q - 2) * (2 - q) ^ (1 / α - 2) *
    Real.Gamma (2 - 1 / α) * Real.Gamma α⁻¹ ^ (q - 2) *
    (Real.log (2 - q) - 1 + Real.polygamma 0 (2 - 1 / α))

theorem paperDisplayedQScoreFisherAlphaSigma_def :
    paperDisplayedQScoreFisherAlphaSigma = fun σ α q : ℝ ↦
      2 ^ (q - 1) * (α - 1) * (σ / α) ^ (q - 2) * (2 - q) ^ (1 / α - 2) *
        Real.Gamma (2 - 1 / α) * Real.Gamma α⁻¹ ^ (q - 2) *
        (Real.log (2 - q) - 1 + Real.polygamma 0 (2 - 1 / α)) := by rfl

@[simp] theorem paperDisplayedQScoreFisherAlphaSigma_apply (σ α q : ℝ) :
    paperDisplayedQScoreFisherAlphaSigma σ α q =
      2 ^ (q - 1) * (α - 1) * (σ / α) ^ (q - 2) * (2 - q) ^ (1 / α - 2) *
        Real.Gamma (2 - 1 / α) * Real.Gamma α⁻¹ ^ (q - 2) *
        (Real.log (2 - q) - 1 + Real.polygamma 0 (2 - 1 / α)) := by rfl

/-- **Discrepancy 5b (Appendix C.2, Eq. `\eqref{Esalsgq}`, `EEq.tex:551–552`)**: At $\mu = 0$,
$\sigma = 1 > 0$, $\alpha = 100 > 3/2$, and $q = 1/2 \in (0, 1)$, the true integral
$E_{\alpha\sigma}$ does not equal `paperDisplayedQScoreFisherAlphaSigma 1 100 (1 / 2)`. -/
theorem counterexample_epQScoreFisher_alpha_sigma_paperDisplayed_ne :
    (∫ x : ℝ, epQScoreFisherIntegrand (1 / 2) 0 1 100 2 1 x) ≠
      paperDisplayedQScoreFisherAlphaSigma 1 100 (1 / 2) := by
  rw [integral_epQScoreFisher_alpha_sigma (by norm_num) (by norm_num) (by norm_num),
    paperDisplayedQScoreFisherAlphaSigma_apply]
  have hpsi_pos : 0 < Real.polygamma 0 (2 - 1 / (100 : ℝ)) := by
    rw [Real.polygamma_zero, show (2 : ℝ) - 1 / 100 = 199 / 100 by norm_num]
    have habs := Real.abs_digamma_sub_log_le (by norm_num : (0 : ℝ) < 199 / 100)
    have hlog : (2 : ℝ) / 3 < Real.log (199 / 100) := by
      rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 3), mul_comm,
        show (3 : ℝ) * Real.log (199 / 100) = Real.log ((199 / 100 : ℝ) ^ (3 : ℕ)) by
          simp [Real.log_pow],
        Real.lt_log_iff_exp_lt (by positivity)]
      have he1 : Real.exp 1 < 272 / 100 := by
        linarith [Real.exp_one_lt_d9]
      have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      have he1_pos : 0 < Real.exp 1 := Real.exp_pos 1
      nlinarith
    have hlow : Real.log (199 / 100) - 1 / (199 / 100) ≤ Real.digamma (199 / 100) := by
      linarith [(abs_le.mp habs).1]
    linarith
  have hG1 : 0 < Real.Gamma (2 - 1 / (100 : ℝ)) := Real.Gamma_pos_of_pos (by norm_num)
  have hG2 : 0 < Real.Gamma (100 : ℝ)⁻¹ := Real.Gamma_pos_of_pos (by norm_num)
  have hpre : 0 < (2 : ℝ) ^ ((1 : ℝ) / 2 - 1) * (100 - 1) * (1 / (100 : ℝ)) ^ ((1 : ℝ) / 2 - 2) *
      (2 - (1 : ℝ) / 2) ^ (1 / (100 : ℝ) - 2) * Real.Gamma (2 - 1 / (100 : ℝ)) *
      Real.Gamma (100 : ℝ)⁻¹ ^ ((1 : ℝ) / 2 - 2) := by
    have := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ((1 : ℝ) / 2 - 1)
    have := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 100) ((1 : ℝ) / 2 - 2)
    have := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2 - 1 / 2) (1 / (100 : ℝ) - 2)
    have := Real.rpow_pos_of_pos hG2 ((1 : ℝ) / 2 - 2)
    positivity
  intro heq
  have hsub :
      (Real.log (2 - (1 : ℝ) / 2) - 1 - Real.polygamma 0 (2 - 1 / (100 : ℝ))) =
        (Real.log (2 - (1 : ℝ) / 2) - 1 + Real.polygamma 0 (2 - 1 / (100 : ℝ))) :=
    mul_left_cancel₀ hpre.ne' heq
  linarith

end Counterexamples

end Papers.arxiv_2102_03262
