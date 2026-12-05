module

public import Papers.arxiv_2101_01302.SProcedureBridge
public import Papers.arxiv_2101_01302.SystemModel

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miao Zhang, Kanapathippillai Cumanan,
   Jeyarajan Thiyagalingam, Yanqun Tang, Wei Wang, Zhiguo Ding, Octavia A. Dobre, "Exploiting
   Deep Learning for Secure Transmission in an Underlay Cognitive Radio Network",
   arXiv:2101.01302 (v1), https://arxiv.org/abs/2101.01302. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# Imperfect-CSI Robust Secrecy Optimization and SDP Reformulation

This module formalizes Section III-B, the Section V imperfect-CSI parameter setup, and the
imperfect-CSI LMI errata counterexamples from `arXiv:2101.01302v1`:

1. **Uncertainty Balls and Worst-Case Robust Secrecy Formulation**:
   Complex norm-bounded channel uncertainty balls `errBall`, worst-case squared channel bounds
   `worstCaseChannelMaxSq` and `worstCaseChannelMinSq`, worst-case feasibility equivalence
   `robustFeasible_iff_worstCase`, worst-case fractional SINR objective `robustRatio`, infimum
   characterization `robustRatio_eq_sInf`, and zero-uncertainty reduction to perfect CSI
   (`robustFeasible_toRobust_iff`, `robustRatio_toRobust_eq`).
2. **Charnes--Cooper Epigraph Reformulation**:
   Semi-infinite epigraph feasibility `ccSemiInfiniteFeasible`, positive Charnes--Cooper scaling
   `ccScale`, forward and backward feasibility mappings (`ccSemiInfiniteFeasible_of_robustFeasible`,
   `robustFeasible_of_ccSemiInfiniteFeasible`), and global-maximizer equivalence
   `isMaxOn_robustRatio_iff_ccSemiInfinite`.
3. **Complex Hermitian $\mathcal{S}$-Procedure LMI and Convex SDP Reformulation**:
   Repaired $2 \times 2$ complex Hermitian LMI constraints `lmiMat1`, `lmiMat2`, `lmiMat3` and
   SDP feasible predicate `robustSdpFeasible`, unconditional LMI soundness
   `proposition1_sProcedure_sound`, exact equivalence `proposition1_sProcedure_iff` under positive
   uncertainty radii, global-maximizer equivalence `isMaxOn_robustRatio_iff_sdp`, and real
   convexity `convex_robustSdpFeasible` of the SDP feasible set.
4. **Section V Imperfect-CSI Witness and LMI Errata Counterexamples**:
   Concrete Section V imperfect-CSI parameter instantiation `sectionVImperfectParams` with
   strictly positive error radii and positive-power SDP feasibility witness
   `sectionVImperfectParams_feasible_witness` / `sectionVImperfectParams_posPower_witness`,
   alongside constructive counterexamples to the published LMI typos
   (`prop1_eq20_typo_counterexample`, `prop1_eq21_typo_counterexample`,
   `prop1_nonHermitian_counterexample`).

All results are proved under standard Lean axioms.

## Main declarations

* `errBall`, `errBall_def`, `mem_errBall_iff`, `robustFeasible`, `robustFeasible_def`,
  `worstCaseChannelMaxSq`, `worstCaseChannelMaxSq_def`, `worstCaseChannelMinSq`,
  `worstCaseChannelMinSq_def`, `forall_mem_errBall_normSq_le_iff`,
  `forall_mem_errBall_le_normSq_iff`, `robustFeasible_iff_worstCase`, `robustRatio`,
  `robustRatio_def`, `robustRatio_eq_sInf`, `robustFeasible_toRobust_iff`,
  `robustRatio_toRobust_eq`.
* `ccSemiInfiniteFeasible`, `ccSemiInfiniteFeasible_def`, `ccScale`, `ccScale_def`,
  `ccScale_pos`, `ccSemiInfiniteFeasible_of_robustFeasible`,
  `robustFeasible_of_ccSemiInfiniteFeasible`, `isMaxOn_robustRatio_iff_ccSemiInfinite`.
* `lmiMat1`, `lmiMat1_def`, `lmiMat2`, `lmiMat2_def`, `lmiMat3`, `lmiMat3_def`,
  `robustSdpFeasible`, `robustSdpFeasible_def`, `proposition1_sProcedure_sound`,
  `proposition1_sProcedure_iff`, `isMaxOn_robustRatio_iff_sdp`, `convex_robustSdpFeasible`.
* `sectionVImperfectParams`, `sectionVImperfectParams_def`,
  `sectionVImperfectParams_feasible_witness`, `sectionVImperfectParams_posPower_witness`,
  `prop1_eq20_typo_counterexample`, `prop1_eq21_typo_counterexample`,
  `prop1_nonHermitian_counterexample`.

## Source correspondence

* Section III-B (`uncertain_hs`--`robust_ori`): `errBall`, `robustFeasible`,
  `worstCaseChannelMaxSq`, `worstCaseChannelMinSq`, `robustFeasible_iff_worstCase`, `robustRatio`,
  `robustRatio_eq_sInf`, `robustFeasible_toRobust_iff`, `robustRatio_toRobust_eq`.
* Section III-B (`CC_trans`--`robust_epi`): `ccSemiInfiniteFeasible`, `ccScale`, `ccScale_pos`,
  `ccSemiInfiniteFeasible_of_robustFeasible`, `robustFeasible_of_ccSemiInfiniteFeasible`,
  `isMaxOn_robustRatio_iff_ccSemiInfinite`.
* Section III-B (``, `SP_C1`--`SP_C3`, Eqs. (19)--(21)):
  `lmiMat1`, `lmiMat2`, `lmiMat3`, `proposition1_sProcedure_sound`, `proposition1_sProcedure_iff`.
* Section III-B (`robust_final`, Eq. (22)): `robustSdpFeasible`, `isMaxOn_robustRatio_iff_sdp`,
  `convex_robustSdpFeasible`.
* Section V: `sectionVImperfectParams`, `sectionVImperfectParams_feasible_witness`,
  `sectionVImperfectParams_posPower_witness`.

## Formalization Notes

* In `arXiv:2101.01302v1` (Section III-B, Eq. (20) ``, and Appendix A Eq. (40)),
  the second LMI replaces `P_p |g_e|² + σ_e²` by `P_p |g_e|² + σ_s²` in the `(1, 1)`, `(1, 2)`,
  and `(2, 1)` entries and writes `|\hat{h}_s|²` instead of `|\hat{h}_e|²` in the `(2, 2)`
  entry; `prop1_eq20_typo_counterexample` exhibits valid parameters where the literal printed
  matrix is positive semidefinite while Eq. (18c) fails inside the uncertainty disk.
* In `arXiv:2101.01302v1` (Section III-B, Eq. (21) ``, and Appendix A Eq. (41)),
  the third LMI includes an extraneous `+ σ_s²` term (and writes `\lambda_e` for `\lambda_3`) in
  the `(2, 2)` entry; `prop1_eq21_typo_counterexample` exhibits valid parameters where the literal
  printed matrix is positive semidefinite while Eq. (18d) fails inside the uncertainty disk.
* In `arXiv:2101.01302v1` (Section III-B, Eqs. (19)--(21), and Appendix A Eqs. (37), (40)--(41)),
  the off-diagonal entries omit complex conjugation on `\hat{h}_s`, `\hat{h}_e`, and `\hat{h}_p`;
  `prop1_nonHermitian_counterexample` shows that for non-real channel coefficients the printed
  matrix fails to be Hermitian.
* In Appendix A (Eq. (36), lines 741--744), the reformulated numerator inequality omits the
  fraction over `P_p |g_s|² + σ_s²` and prints `e_e` instead of `e_s`; in Appendix A (Eq. (39),
  lines 761--764), the ball constraint prints `|e_e|² - ε_e² ≤ 0` instead of
  `|e_p|² - ε_p² ≤ 0`.
-/

@[expose] public section

open Matrix
open scoped MatrixOrder ComplexOrder

namespace Papers.arxiv_2101_01302

/-! ### Private Complex and Worst-Case Channel Helpers -/

private lemma complex_star_re (z : ℂ) : (star z).re = z.re := rfl

private lemma complex_star_im (z : ℂ) : (star z).im = -z.im := rfl

private lemma star_ofReal_mul_re (r : ℝ) (h e : ℂ) :
    (star ((r : ℂ) * h) * e).re = r * (star h * e).re := by
  have hstar : star ((r : ℂ) * h) = (r : ℂ) * star h := by
    rw [star_mul, mul_comm]
    congr 1
    exact Complex.ext rfl (by simp)
  rw [hstar, mul_assoc, Complex.re_ofReal_mul]

private lemma normSq_add_eq (h e : ℂ) :
    Complex.normSq (h + e) = Complex.normSq h + 2 * (star h * e).re + Complex.normSq e := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    complex_star_re, complex_star_im]
  ring

/-! ### Section 1: Uncertainty Balls and Worst-Case Robust Secrecy Problem -/

/-- Closed complex uncertainty disk `{e : ℂ | ‖e‖ ≤ ε}` of radius `ε`. -/
def errBall (ε : ℝ) : Set ℂ := {e : ℂ | ‖e‖ ≤ ε}

/-- Definitional unfolding lemma for `errBall`. -/
theorem errBall_def (ε : ℝ) : errBall ε = {e : ℂ | ‖e‖ ≤ ε} := rfl

/-- Membership characterization for `errBall`. -/
@[simp, grind =]
theorem mem_errBall_iff (ε : ℝ) (e : ℂ) : e ∈ errBall ε ↔ ‖e‖ ≤ ε := Iff.rfl

/-- Feasible set of secondary transmit powers `P_s` under imperfect CSI, requiring
`0 ≤ P_s ≤ P_t` and worst-case primary interference leakage `P_s * ‖h_p_hat + e_p‖² ≤ q` for all
`e_p ∈ errBall ε_p`. -/
def robustFeasible (p : RobustCRParams) (P_s : ℝ) : Prop :=
  0 ≤ P_s ∧ P_s ≤ p.P_t ∧ ∀ e_p ∈ errBall p.ε_p, P_s * Complex.normSq (p.h_p_hat + e_p) ≤ p.q

/-- Definitional unfolding lemma for `robustFeasible`. -/
theorem robustFeasible_def (p : RobustCRParams) (P_s : ℝ) :
    robustFeasible p P_s ↔
      0 ≤ P_s ∧ P_s ≤ p.P_t ∧
        ∀ e_p ∈ errBall p.ε_p, P_s * Complex.normSq (p.h_p_hat + e_p) ≤ p.q :=
  Iff.rfl

/-- Worst-case maximum squared channel magnitude `(‖h_hat‖ + ε)²` over `errBall ε`. -/
noncomputable def worstCaseChannelMaxSq (h_hat : ℂ) (ε : ℝ) : ℝ :=
  (‖h_hat‖ + ε) ^ 2

/-- Definitional unfolding lemma for `worstCaseChannelMaxSq`. -/
theorem worstCaseChannelMaxSq_def (h_hat : ℂ) (ε : ℝ) :
    worstCaseChannelMaxSq h_hat ε = (‖h_hat‖ + ε) ^ 2 := rfl

/-- Worst-case minimum squared channel magnitude `(max (‖h_hat‖ - ε) 0)²` over `errBall ε`. -/
noncomputable def worstCaseChannelMinSq (h_hat : ℂ) (ε : ℝ) : ℝ :=
  (max (‖h_hat‖ - ε) 0) ^ 2

/-- Definitional unfolding lemma for `worstCaseChannelMinSq`. -/
theorem worstCaseChannelMinSq_def (h_hat : ℂ) (ε : ℝ) :
    worstCaseChannelMinSq h_hat ε = (max (‖h_hat‖ - ε) 0) ^ 2 := rfl

private lemma exists_mem_errBall_normSq_eq_maxSq (h_hat : ℂ) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ e ∈ errBall ε, Complex.normSq (h_hat + e) = worstCaseChannelMaxSq h_hat ε := by
  by_cases hh : h_hat = 0
  · refine ⟨(ε : ℂ), ?_, ?_⟩
    · simp [mem_errBall_iff, Complex.norm_real, abs_of_nonneg hε]
    · simp [hh, worstCaseChannelMaxSq_def, Complex.normSq_ofReal, sq]
  · have hnorm_pos : 0 < ‖h_hat‖ := norm_pos_iff.mpr hh
    let e : ℂ := ((ε / ‖h_hat‖ : ℝ) : ℂ) * h_hat
    refine ⟨e, ?_, ?_⟩
    · simp only [mem_errBall_iff, e, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (div_nonneg hε hnorm_pos.le)]
      rw [div_mul_cancel₀ ε hnorm_pos.ne']
    · have hsum : h_hat + e = ((1 + ε / ‖h_hat‖ : ℝ) : ℂ) * h_hat := by
        simp only [e, Complex.ofReal_add, Complex.ofReal_one]
        ring
      have hpos : 0 ≤ 1 + ε / ‖h_hat‖ := by positivity
      rw [hsum, Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hpos, add_mul, one_mul, div_mul_cancel₀ ε hnorm_pos.ne',
        worstCaseChannelMaxSq_def]

private lemma exists_mem_errBall_normSq_eq_minSq (h_hat : ℂ) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ e ∈ errBall ε, Complex.normSq (h_hat + e) = worstCaseChannelMinSq h_hat ε := by
  by_cases hle : ‖h_hat‖ ≤ ε
  · refine ⟨-h_hat, ?_, ?_⟩
    · simp [mem_errBall_iff, hle]
    · have hmax : max (‖h_hat‖ - ε) 0 = 0 := max_eq_right (sub_nonpos.mpr hle)
      simp [worstCaseChannelMinSq_def, hmax]
  · have hlt : ε < ‖h_hat‖ := lt_of_not_ge hle
    have hnorm_pos : 0 < ‖h_hat‖ := lt_of_le_of_lt hε hlt
    let e : ℂ := -(((ε / ‖h_hat‖ : ℝ) : ℂ) * h_hat)
    refine ⟨e, ?_, ?_⟩
    · simp only [mem_errBall_iff, e, norm_neg, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (div_nonneg hε hnorm_pos.le)]
      rw [div_mul_cancel₀ ε hnorm_pos.ne']
    · have hsum : h_hat + e = ((1 - ε / ‖h_hat‖ : ℝ) : ℂ) * h_hat := by
        simp only [e, Complex.ofReal_sub, Complex.ofReal_one]
        ring
      have hpos : 0 ≤ 1 - ε / ‖h_hat‖ := by
        rw [sub_nonneg, div_le_one hnorm_pos]
        exact hlt.le
      have hmax : max (‖h_hat‖ - ε) 0 = ‖h_hat‖ - ε := max_eq_left (sub_nonneg.mpr hlt.le)
      rw [hsum, Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hpos, sub_mul, one_mul, div_mul_cancel₀ ε hnorm_pos.ne',
        worstCaseChannelMinSq_def, hmax]

/-- Universal upper bound over `errBall ε` on `Complex.normSq (h_hat + e)` in terms of
`worstCaseChannelMaxSq h_hat ε`. -/
theorem forall_mem_errBall_normSq_le_iff {h_hat : ℂ} {ε M : ℝ} (hε : 0 ≤ ε) :
    (∀ e ∈ errBall ε, Complex.normSq (h_hat + e) ≤ M) ↔ worstCaseChannelMaxSq h_hat ε ≤ M := by
  refine ⟨fun h ↦ ?_, fun h e he ↦ ?_⟩
  · obtain ⟨e, he, heq⟩ := exists_mem_errBall_normSq_eq_maxSq h_hat hε
    simpa [heq] using h e he
  · have he' : ‖e‖ ≤ ε := (mem_errBall_iff ε e).mp he
    have htri : ‖h_hat + e‖ ≤ ‖h_hat‖ + ε := (norm_add_le h_hat e).trans (by linarith)
    have hsq : Complex.normSq (h_hat + e) ≤ worstCaseChannelMaxSq h_hat ε := by
      rw [Complex.normSq_eq_norm_sq, worstCaseChannelMaxSq_def]
      exact sq_le_sq' (by linarith [norm_nonneg (h_hat + e)]) htri
    exact le_trans hsq h

/-- Universal lower bound over `errBall ε` on `Complex.normSq (h_hat + e)` in terms of
`worstCaseChannelMinSq h_hat ε`. -/
theorem forall_mem_errBall_le_normSq_iff {h_hat : ℂ} {ε m : ℝ} (hε : 0 ≤ ε) :
    (∀ e ∈ errBall ε, m ≤ Complex.normSq (h_hat + e)) ↔ m ≤ worstCaseChannelMinSq h_hat ε := by
  refine ⟨fun h ↦ ?_, fun h e he ↦ ?_⟩
  · obtain ⟨e, he, heq⟩ := exists_mem_errBall_normSq_eq_minSq h_hat hε
    simpa [heq] using h e he
  · have he' : ‖e‖ ≤ ε := (mem_errBall_iff ε e).mp he
    have hrev : ‖h_hat‖ - ε ≤ ‖h_hat + e‖ := by
      have h1 : ‖h_hat‖ ≤ ‖h_hat + e‖ + ‖e‖ := by
        simpa using norm_add_le (h_hat + e) (-e)
      linarith
    have hmax : max (‖h_hat‖ - ε) 0 ≤ ‖h_hat + e‖ := max_le hrev (norm_nonneg (h_hat + e))
    have hsq : worstCaseChannelMinSq h_hat ε ≤ Complex.normSq (h_hat + e) := by
      rw [worstCaseChannelMinSq_def, Complex.normSq_eq_norm_sq]
      exact sq_le_sq' (by linarith [le_max_right (‖h_hat‖ - ε) 0]) hmax
    exact le_trans h hsq

/-- Closed-form worst-case characterization of `robustFeasible p P_s`. -/
theorem robustFeasible_iff_worstCase (p : RobustCRParams) (P_s : ℝ) :
    robustFeasible p P_s ↔
      0 ≤ P_s ∧ P_s ≤ p.P_t ∧ P_s * worstCaseChannelMaxSq p.h_p_hat p.ε_p ≤ p.q := by
  rw [robustFeasible_def, and_congr_right_iff, and_congr_right_iff]
  intro hP _
  rcases hP.eq_or_lt with rfl | hP_pos
  · simp [p.q_nonneg]
  · have hiff :
        (∀ e_p ∈ errBall p.ε_p, P_s * Complex.normSq (p.h_p_hat + e_p) ≤ p.q) ↔
          (∀ e_p ∈ errBall p.ε_p, Complex.normSq (p.h_p_hat + e_p) ≤ p.q / P_s) := by
      refine forall₂_congr fun e_p _ ↦ ?_
      rw [mul_comm, ← le_div_iff₀ hP_pos]
    rw [hiff, forall_mem_errBall_normSq_le_iff p.ε_p_nonneg, le_div_iff₀ hP_pos, mul_comm]

/-- Worst-case fractional SINR ratio
`(1 + P_s * min|h_s|² / denomS) / (1 + P_s * max|h_e|² / denomE)` under bounded uncertainties. -/
noncomputable def robustRatio (p : RobustCRParams) (P_s : ℝ) : ℝ :=
  (1 + P_s * worstCaseChannelMinSq p.h_s_hat p.ε_s / p.denomS) /
    (1 + P_s * worstCaseChannelMaxSq p.h_e_hat p.ε_e / p.denomE)

/-- Definitional unfolding lemma for `robustRatio`. -/
theorem robustRatio_def (p : RobustCRParams) (P_s : ℝ) :
    robustRatio p P_s =
      (1 + P_s * worstCaseChannelMinSq p.h_s_hat p.ε_s / p.denomS) /
        (1 + P_s * worstCaseChannelMaxSq p.h_e_hat p.ε_e / p.denomE) := rfl

/-- Infimum characterization of `robustRatio p P_s` over `errBall p.ε_s ×ˢ errBall p.ε_e` for
nonnegative secondary transmit power `P_s`. -/
theorem robustRatio_eq_sInf (p : RobustCRParams) {P_s : ℝ} (hP : 0 ≤ P_s) :
    robustRatio p P_s =
      sInf ((fun e : ℂ × ℂ ↦
        (1 + P_s * Complex.normSq (p.h_s_hat + e.1) / p.denomS) /
          (1 + P_s * Complex.normSq (p.h_e_hat + e.2) / p.denomE)) ''
        (errBall p.ε_s ×ˢ errBall p.ε_e)) := by
  obtain ⟨e_s, hes, heqs⟩ := exists_mem_errBall_normSq_eq_minSq p.h_s_hat p.ε_s_nonneg
  obtain ⟨e_e, hee, heqe⟩ := exists_mem_errBall_normSq_eq_maxSq p.h_e_hat p.ε_e_nonneg
  have hmem :
      robustRatio p P_s ∈
        (fun e : ℂ × ℂ ↦
          (1 + P_s * Complex.normSq (p.h_s_hat + e.1) / p.denomS) /
            (1 + P_s * Complex.normSq (p.h_e_hat + e.2) / p.denomE)) ''
          (errBall p.ε_s ×ˢ errBall p.ε_e) := by
    refine ⟨(e_s, e_e), ⟨hes, hee⟩, ?_⟩
    simp [robustRatio_def, heqs, heqe]
  have hlb :
      ∀ y ∈
        (fun e : ℂ × ℂ ↦
          (1 + P_s * Complex.normSq (p.h_s_hat + e.1) / p.denomS) /
            (1 + P_s * Complex.normSq (p.h_e_hat + e.2) / p.denomE)) ''
          (errBall p.ε_s ×ˢ errBall p.ε_e),
        robustRatio p P_s ≤ y := by
    rintro y ⟨⟨e₁, e₂⟩, ⟨he₁, he₂⟩, rfl⟩
    have hs_le : worstCaseChannelMinSq p.h_s_hat p.ε_s ≤ Complex.normSq (p.h_s_hat + e₁) :=
      (forall_mem_errBall_le_normSq_iff p.ε_s_nonneg).mpr le_rfl e₁ he₁
    have he_le : Complex.normSq (p.h_e_hat + e₂) ≤ worstCaseChannelMaxSq p.h_e_hat p.ε_e :=
      (forall_mem_errBall_normSq_le_iff p.ε_e_nonneg).mpr le_rfl e₂ he₂
    have hnum_nonneg : 0 ≤ 1 + P_s * worstCaseChannelMinSq p.h_s_hat p.ε_s / p.denomS := by
      have hmin0 : 0 ≤ worstCaseChannelMinSq p.h_s_hat p.ε_s := sq_nonneg _
      have hds0 : 0 < p.denomS := p.denomS_pos
      positivity
    have hnum_le :
        1 + P_s * worstCaseChannelMinSq p.h_s_hat p.ε_s / p.denomS ≤
          1 + P_s * Complex.normSq (p.h_s_hat + e₁) / p.denomS := by
      gcongr
      exact p.denomS_pos.le
    have hden_pos : 0 < 1 + P_s * Complex.normSq (p.h_e_hat + e₂) / p.denomE := by
      have hns0 : 0 ≤ Complex.normSq (p.h_e_hat + e₂) := Complex.normSq_nonneg _
      have hde0 : 0 < p.denomE := p.denomE_pos
      positivity
    have hden_le :
        1 + P_s * Complex.normSq (p.h_e_hat + e₂) / p.denomE ≤
          1 + P_s * worstCaseChannelMaxSq p.h_e_hat p.ε_e / p.denomE := by
      gcongr
      exact p.denomE_pos.le
    exact div_le_div₀ (hnum_nonneg.trans hnum_le) hnum_le hden_pos hden_le
  exact le_antisymm (le_csInf ⟨_, hmem⟩ hlb) (csInf_le ⟨_, hlb⟩ hmem)

/-- Reduction of `robustFeasible` under zero-uncertainty embedding `p.toRobust` to
`p.perfectFeasible`. -/
theorem robustFeasible_toRobust_iff (p : CRNetworkParams) (P_s : ℝ) :
    robustFeasible p.toRobust P_s ↔ P_s ∈ p.perfectFeasible := by
  rw [p.mem_perfectFeasible_iff, p.interferenceLeakage_def, robustFeasible_iff_worstCase,
    p.toRobust_P_t, p.toRobust_h_p_hat, p.toRobust_ε_p, p.toRobust_q,
    worstCaseChannelMaxSq_def, add_zero, Complex.normSq_eq_norm_sq]

/-- Reduction of `robustRatio` under zero-uncertainty embedding `p.toRobust` to
`p.sinrRatio`. -/
theorem robustRatio_toRobust_eq (p : CRNetworkParams) (P_s : ℝ) :
    robustRatio p.toRobust P_s = p.sinrRatio P_s := by
  have hds : p.toRobust.denomS = p.denomS := by
    rw [p.toRobust.denomS_def, p.denomS_def, p.toRobust_P_p, p.toRobust_g_s, p.toRobust_σ_s_sq]
  have hde : p.toRobust.denomE = p.denomE := by
    rw [p.toRobust.denomE_def, p.denomE_def, p.toRobust_P_p, p.toRobust_g_e, p.toRobust_σ_e_sq]
  have hmin : worstCaseChannelMinSq p.h_s 0 = Complex.normSq p.h_s := by
    rw [worstCaseChannelMinSq_def, sub_zero, max_eq_left (norm_nonneg p.h_s),
      Complex.normSq_eq_norm_sq]
  have hmax : worstCaseChannelMaxSq p.h_e 0 = Complex.normSq p.h_e := by
    rw [worstCaseChannelMaxSq_def, add_zero, Complex.normSq_eq_norm_sq]
  rw [p.sinrRatio_def, p.sinrS_def, p.sinrE_def, robustRatio_def, p.toRobust_h_s_hat,
    p.toRobust_ε_s, p.toRobust_h_e_hat, p.toRobust_ε_e, hds, hde, hmin, hmax]

/-! ### Section 2: Charnes--Cooper Epigraph Reformulation -/

/-- Semi-infinite Charnes--Cooper epigraph feasible set on `(P_bar, t, τ)`. -/
def ccSemiInfiniteFeasible (p : RobustCRParams) (P_bar t τ : ℝ) : Prop :=
  0 < t ∧
    (∀ e_s ∈ errBall p.ε_s, τ ≤ t + P_bar * Complex.normSq (p.h_s_hat + e_s) / p.denomS) ∧
    (∀ e_e ∈ errBall p.ε_e, t + P_bar * Complex.normSq (p.h_e_hat + e_e) / p.denomE ≤ 1) ∧
    (∀ e_p ∈ errBall p.ε_p, P_bar * Complex.normSq (p.h_p_hat + e_p) ≤ t * p.q) ∧
    0 ≤ P_bar ∧
    P_bar ≤ t * p.P_t

/-- Definitional unfolding lemma for `ccSemiInfiniteFeasible`. -/
theorem ccSemiInfiniteFeasible_def (p : RobustCRParams) (P_bar t τ : ℝ) :
    ccSemiInfiniteFeasible p P_bar t τ ↔
      0 < t ∧
        (∀ e_s ∈ errBall p.ε_s, τ ≤ t + P_bar * Complex.normSq (p.h_s_hat + e_s) / p.denomS) ∧
        (∀ e_e ∈ errBall p.ε_e, t + P_bar * Complex.normSq (p.h_e_hat + e_e) / p.denomE ≤ 1) ∧
        (∀ e_p ∈ errBall p.ε_p, P_bar * Complex.normSq (p.h_p_hat + e_p) ≤ t * p.q) ∧
        0 ≤ P_bar ∧
        P_bar ≤ t * p.P_t :=
  Iff.rfl

/-- Charnes--Cooper denominator scaling
`1 / (1 + P_s * worstCaseChannelMaxSq h_e_hat ε_e / denomE)`. -/
noncomputable def ccScale (p : RobustCRParams) (P_s : ℝ) : ℝ :=
  1 / (1 + P_s * worstCaseChannelMaxSq p.h_e_hat p.ε_e / p.denomE)

/-- Definitional unfolding lemma for `ccScale`. -/
theorem ccScale_def (p : RobustCRParams) (P_s : ℝ) :
    ccScale p P_s = 1 / (1 + P_s * worstCaseChannelMaxSq p.h_e_hat p.ε_e / p.denomE) := rfl

/-- Strict positivity of `ccScale p P_s` for nonnegative secondary transmit power `P_s`. -/
theorem ccScale_pos (p : RobustCRParams) {P_s : ℝ} (hP : 0 ≤ P_s) : 0 < ccScale p P_s := by
  have hmax0 : 0 ≤ worstCaseChannelMaxSq p.h_e_hat p.ε_e := sq_nonneg _
  have hde0 : 0 < p.denomE := p.denomE_pos
  rw [ccScale_def]
  positivity

/-- Forward Charnes--Cooper feasibility map from `robustFeasible p P_s` to
`ccSemiInfiniteFeasible`. -/
theorem ccSemiInfiniteFeasible_of_robustFeasible (p : RobustCRParams) {P_s : ℝ}
    (hP : robustFeasible p P_s) :
    ccSemiInfiniteFeasible p (ccScale p P_s * P_s) (ccScale p P_s) (robustRatio p P_s) := by
  rw [robustFeasible_def] at hP
  rcases hP with ⟨hP0, hPt, hPp⟩
  set D : ℝ := 1 + P_s * worstCaseChannelMaxSq p.h_e_hat p.ε_e / p.denomE
  have hD_pos : 0 < D := by
    have hmax0 : 0 ≤ worstCaseChannelMaxSq p.h_e_hat p.ε_e := sq_nonneg _
    have hde0 : 0 < p.denomE := p.denomE_pos
    positivity
  have ht_eq : ccScale p P_s = 1 / D := ccScale_def p P_s
  have ht_pos : 0 < ccScale p P_s := ccScale_pos p hP0
  rw [ccSemiInfiniteFeasible_def]
  refine ⟨ht_pos, fun e_s hes ↦ ?_, fun e_e hee ↦ ?_, fun e_p hep ↦ ?_,
    mul_nonneg ht_pos.le hP0, mul_le_mul_of_nonneg_left hPt ht_pos.le⟩
  · have hs_le : worstCaseChannelMinSq p.h_s_hat p.ε_s ≤ Complex.normSq (p.h_s_hat + e_s) :=
      (forall_mem_errBall_le_normSq_iff p.ε_s_nonneg).mpr le_rfl e_s hes
    have hnum_le :
        1 + P_s * worstCaseChannelMinSq p.h_s_hat p.ε_s / p.denomS ≤
          1 + P_s * Complex.normSq (p.h_s_hat + e_s) / p.denomS := by
      gcongr
      exact p.denomS_pos.le
    have hmul := mul_le_mul_of_nonneg_left hnum_le ht_pos.le
    have hlhs :
        ccScale p P_s * (1 + P_s * worstCaseChannelMinSq p.h_s_hat p.ε_s / p.denomS) =
          robustRatio p P_s := by
      rw [ht_eq, robustRatio_def]
      ring
    have hrhs :
        ccScale p P_s * (1 + P_s * Complex.normSq (p.h_s_hat + e_s) / p.denomS) =
          ccScale p P_s + ccScale p P_s * P_s * Complex.normSq (p.h_s_hat + e_s) / p.denomS := by
      ring
    linarith
  · have he_le : Complex.normSq (p.h_e_hat + e_e) ≤ worstCaseChannelMaxSq p.h_e_hat p.ε_e :=
      (forall_mem_errBall_normSq_le_iff p.ε_e_nonneg).mpr le_rfl e_e hee
    have hden_le : 1 + P_s * Complex.normSq (p.h_e_hat + e_e) / p.denomE ≤ D := by
      dsimp [D]
      gcongr
      exact p.denomE_pos.le
    have hlhs :
        ccScale p P_s + ccScale p P_s * P_s * Complex.normSq (p.h_e_hat + e_e) / p.denomE =
          (1 + P_s * Complex.normSq (p.h_e_hat + e_e) / p.denomE) / D := by
      rw [ht_eq]
      ring
    rw [hlhs, div_le_one hD_pos]
    exact hden_le
  · calc
      ccScale p P_s * P_s * Complex.normSq (p.h_p_hat + e_p)
          = ccScale p P_s * (P_s * Complex.normSq (p.h_p_hat + e_p)) := by ring
      _ ≤ ccScale p P_s * p.q := mul_le_mul_of_nonneg_left (hPp e_p hep) ht_pos.le

/-- Backward recovery from `ccSemiInfiniteFeasible p P_bar t τ` to `robustFeasible p (P_bar / t)`
and `τ ≤ robustRatio p (P_bar / t)`. -/
theorem robustFeasible_of_ccSemiInfiniteFeasible (p : RobustCRParams) {P_bar t τ : ℝ}
    (hcc : ccSemiInfiniteFeasible p P_bar t τ) :
    robustFeasible p (P_bar / t) ∧ τ ≤ robustRatio p (P_bar / t) := by
  rw [ccSemiInfiniteFeasible_def] at hcc
  rcases hcc with ⟨ht, hC1, hC2, hC3, hPbar0, hPbart⟩
  have hPs0 : 0 ≤ P_bar / t := div_nonneg hPbar0 ht.le
  rw [robustFeasible_def]
  refine ⟨⟨hPs0, (div_le_iff₀ ht).mpr (by linarith), fun e_p hep ↦ ?_⟩, ?_⟩
  · have hmul : P_bar / t * Complex.normSq (p.h_p_hat + e_p) =
        P_bar * Complex.normSq (p.h_p_hat + e_p) / t := by ring
    rw [hmul, div_le_iff₀ ht]
    linarith [hC3 e_p hep]
  · obtain ⟨e_s, hes, heqs⟩ := exists_mem_errBall_normSq_eq_minSq p.h_s_hat p.ε_s_nonneg
    obtain ⟨e_e, hee, heqe⟩ := exists_mem_errBall_normSq_eq_maxSq p.h_e_hat p.ε_e_nonneg
    have h1 := hC1 e_s hes
    have h2 := hC2 e_e hee
    rw [heqs] at h1
    rw [heqe] at h2
    set N : ℝ := 1 + P_bar / t * worstCaseChannelMinSq p.h_s_hat p.ε_s / p.denomS
    set D : ℝ := 1 + P_bar / t * worstCaseChannelMaxSq p.h_e_hat p.ε_e / p.denomE
    have hN_pos : 0 < N := by
      have hmin0 : 0 ≤ worstCaseChannelMinSq p.h_s_hat p.ε_s := sq_nonneg _
      have hds0 : 0 < p.denomS := p.denomS_pos
      positivity
    have hD_pos : 0 < D := by
      have hmax0 : 0 ≤ worstCaseChannelMaxSq p.h_e_hat p.ε_e := sq_nonneg _
      have hde0 : 0 < p.denomE := p.denomE_pos
      positivity
    have htN : t + P_bar * worstCaseChannelMinSq p.h_s_hat p.ε_s / p.denomS = t * N := by
      dsimp [N]
      field_simp [ht.ne']
    have htD : t + P_bar * worstCaseChannelMaxSq p.h_e_hat p.ε_e / p.denomE = t * D := by
      dsimp [D]
      field_simp [ht.ne']
    rw [htN] at h1
    rw [htD] at h2
    have hratio : robustRatio p (P_bar / t) = N / D := robustRatio_def p (P_bar / t)
    have hND_pos : 0 < N / D := div_pos hN_pos hD_pos
    have hprod : (t * D) * (N / D) = t * N := by
      field_simp [hD_pos.ne']
    have hle : (t * D) * (N / D) ≤ 1 * (N / D) := mul_le_mul_of_nonneg_right h2 hND_pos.le
    linarith

/-- Global-maximizer equivalence between `robustRatio` on `robustFeasible` and the epigraph
variable `τ` on `ccSemiInfiniteFeasible` for feasible `P_star`. -/
theorem isMaxOn_robustRatio_iff_ccSemiInfinite (p : RobustCRParams) {P_star : ℝ}
    (hP : robustFeasible p P_star) :
    IsMaxOn (robustRatio p) {P_s | robustFeasible p P_s} P_star ↔
      ccSemiInfiniteFeasible p (ccScale p P_star * P_star) (ccScale p P_star)
          (robustRatio p P_star) ∧
        IsMaxOn (fun x : ℝ × ℝ × ℝ ↦ x.2.2) {x | ccSemiInfiniteFeasible p x.1 x.2.1 x.2.2}
          (ccScale p P_star * P_star, ccScale p P_star, robustRatio p P_star) := by
  have hcc_star : ccSemiInfiniteFeasible p (ccScale p P_star * P_star) (ccScale p P_star)
      (robustRatio p P_star) := ccSemiInfiniteFeasible_of_robustFeasible p hP
  refine ⟨fun hmax ↦ ⟨hcc_star, fun ⟨P_bar, t, τ⟩ hx ↦ ?_⟩, fun ⟨_, hmax⟩ P_s hPs ↦ ?_⟩
  · have hx' : ccSemiInfiniteFeasible p P_bar t τ := hx
    obtain ⟨hfeas, hτ⟩ := robustFeasible_of_ccSemiInfiniteFeasible p hx'
    exact hτ.trans (hmax hfeas)
  · have hPs' : robustFeasible p P_s := hPs
    exact @hmax (ccScale p P_s * P_s, ccScale p P_s, robustRatio p P_s)
      (ccSemiInfiniteFeasible_of_robustFeasible p hPs')

/-! ### Section 3: S-Procedure LMIs and Convex SDP Reformulation -/

/-- First repaired $2 \times 2$ complex Hermitian LMI matrix for the SU-Rx SINR epigraph
constraint. -/
noncomputable def lmiMat1 (p : RobustCRParams) (P_bar t τ lam₁ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  hermTwoByTwo (lam₁ + P_bar / p.denomS) (((P_bar / p.denomS : ℝ) : ℂ) * p.h_s_hat)
    (P_bar * Complex.normSq p.h_s_hat / p.denomS + t - τ - lam₁ * p.ε_s ^ 2)

/-- Definitional unfolding lemma for `lmiMat1`. -/
theorem lmiMat1_def (p : RobustCRParams) (P_bar t τ lam₁ : ℝ) :
    lmiMat1 p P_bar t τ lam₁ =
      hermTwoByTwo (lam₁ + P_bar / p.denomS) (((P_bar / p.denomS : ℝ) : ℂ) * p.h_s_hat)
        (P_bar * Complex.normSq p.h_s_hat / p.denomS + t - τ - lam₁ * p.ε_s ^ 2) := rfl

/-- Second repaired $2 \times 2$ complex Hermitian LMI matrix for the normalized EVE SINR upper
bound constraint. -/
noncomputable def lmiMat2 (p : RobustCRParams) (P_bar t lam₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  hermTwoByTwo (lam₂ - P_bar / p.denomE) (-(((P_bar / p.denomE : ℝ) : ℂ) * p.h_e_hat))
    (1 - P_bar * Complex.normSq p.h_e_hat / p.denomE - t - lam₂ * p.ε_e ^ 2)

/-- Definitional unfolding lemma for `lmiMat2`. -/
theorem lmiMat2_def (p : RobustCRParams) (P_bar t lam₂ : ℝ) :
    lmiMat2 p P_bar t lam₂ =
      hermTwoByTwo (lam₂ - P_bar / p.denomE) (-(((P_bar / p.denomE : ℝ) : ℂ) * p.h_e_hat))
        (1 - P_bar * Complex.normSq p.h_e_hat / p.denomE - t - lam₂ * p.ε_e ^ 2) := rfl

/-- Third repaired $2 \times 2$ complex Hermitian LMI matrix for the PU-Rx interference leakage
constraint. -/
noncomputable def lmiMat3 (p : RobustCRParams) (P_bar t lam₃ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  hermTwoByTwo (lam₃ - P_bar) (-((P_bar : ℂ) * p.h_p_hat))
    (t * p.q - P_bar * Complex.normSq p.h_p_hat - lam₃ * p.ε_p ^ 2)

/-- Definitional unfolding lemma for `lmiMat3`. -/
theorem lmiMat3_def (p : RobustCRParams) (P_bar t lam₃ : ℝ) :
    lmiMat3 p P_bar t lam₃ =
      hermTwoByTwo (lam₃ - P_bar) (-((P_bar : ℂ) * p.h_p_hat))
        (t * p.q - P_bar * Complex.normSq p.h_p_hat - lam₃ * p.ε_p ^ 2) := rfl

/-- Feasible set for the convex semidefinite program in `(P_bar, t, τ, lam₁, lam₂, lam₃)`. -/
def robustSdpFeasible (p : RobustCRParams) (P_bar t τ lam₁ lam₂ lam₃ : ℝ) : Prop :=
  0 < t ∧
    0 ≤ lam₁ ∧ (lmiMat1 p P_bar t τ lam₁).PosSemidef ∧
    0 ≤ lam₂ ∧ (lmiMat2 p P_bar t lam₂).PosSemidef ∧
    0 ≤ lam₃ ∧ (lmiMat3 p P_bar t lam₃).PosSemidef ∧
    0 ≤ P_bar ∧
    P_bar ≤ t * p.P_t

/-- Definitional unfolding lemma for `robustSdpFeasible`. -/
theorem robustSdpFeasible_def (p : RobustCRParams) (P_bar t τ lam₁ lam₂ lam₃ : ℝ) :
    robustSdpFeasible p P_bar t τ lam₁ lam₂ lam₃ ↔
      0 < t ∧
        0 ≤ lam₁ ∧ (lmiMat1 p P_bar t τ lam₁).PosSemidef ∧
        0 ≤ lam₂ ∧ (lmiMat2 p P_bar t lam₂).PosSemidef ∧
        0 ≤ lam₃ ∧ (lmiMat3 p P_bar t lam₃).PosSemidef ∧
        0 ≤ P_bar ∧
        P_bar ≤ t * p.P_t :=
  Iff.rfl

private lemma lmiMat1_eq_diskLmi (p : RobustCRParams) (P_bar t τ lam₁ : ℝ) :
    lmiMat1 p P_bar t τ lam₁ =
      hermTwoByTwo (lam₁ - (-(P_bar / p.denomS)))
        (-(-(((P_bar / p.denomS : ℝ) : ℂ) * p.h_s_hat)))
        (-lam₁ * p.ε_s ^ 2 - (τ - t - P_bar * Complex.normSq p.h_s_hat / p.denomS)) := by
  rw [lmiMat1_def]
  congr 1 <;> ring

private lemma lmiMat2_eq_diskLmi (p : RobustCRParams) (P_bar t lam₂ : ℝ) :
    lmiMat2 p P_bar t lam₂ =
      hermTwoByTwo (lam₂ - P_bar / p.denomE)
        (-(((P_bar / p.denomE : ℝ) : ℂ) * p.h_e_hat))
        (-lam₂ * p.ε_e ^ 2 - (t + P_bar * Complex.normSq p.h_e_hat / p.denomE - 1)) := by
  rw [lmiMat2_def]
  congr 1
  ring

private lemma lmiMat3_eq_diskLmi (p : RobustCRParams) (P_bar t lam₃ : ℝ) :
    lmiMat3 p P_bar t lam₃ =
      hermTwoByTwo (lam₃ - P_bar)
        (-((P_bar : ℂ) * p.h_p_hat))
        (-lam₃ * p.ε_p ^ 2 - (P_bar * Complex.normSq p.h_p_hat - t * p.q)) := by
  rw [lmiMat3_def]
  congr 1
  ring

private lemma quad1_le_zero_iff (p : RobustCRParams) (P_bar t τ : ℝ) (e_s : ℂ) :
    (-(P_bar / p.denomS)) * Complex.normSq e_s +
        2 * (star (-(((P_bar / p.denomS : ℝ) : ℂ) * p.h_s_hat)) * e_s).re +
        (τ - t - P_bar * Complex.normSq p.h_s_hat / p.denomS) ≤ 0 ↔
      τ ≤ t + P_bar * Complex.normSq (p.h_s_hat + e_s) / p.denomS := by
  have hre :
      (star (-(((P_bar / p.denomS : ℝ) : ℂ) * p.h_s_hat)) * e_s).re =
        -(P_bar / p.denomS) * (star p.h_s_hat * e_s).re := by
    rw [star_neg, neg_mul, Complex.neg_re, star_ofReal_mul_re]
    ring
  rw [hre, normSq_add_eq]
  have hid :
      (-(P_bar / p.denomS)) * Complex.normSq e_s +
          2 * (-(P_bar / p.denomS) * (star p.h_s_hat * e_s).re) +
          (τ - t - P_bar * Complex.normSq p.h_s_hat / p.denomS) =
        τ - (t + P_bar * (Complex.normSq p.h_s_hat + 2 * (star p.h_s_hat * e_s).re +
          Complex.normSq e_s) / p.denomS) := by
    ring
  rw [hid, sub_nonpos]

private lemma quad2_le_zero_iff (p : RobustCRParams) (P_bar t : ℝ) (e_e : ℂ) :
    (P_bar / p.denomE) * Complex.normSq e_e +
        2 * (star (((P_bar / p.denomE : ℝ) : ℂ) * p.h_e_hat) * e_e).re +
        (t + P_bar * Complex.normSq p.h_e_hat / p.denomE - 1) ≤ 0 ↔
      t + P_bar * Complex.normSq (p.h_e_hat + e_e) / p.denomE ≤ 1 := by
  rw [star_ofReal_mul_re, normSq_add_eq]
  have hid :
      (P_bar / p.denomE) * Complex.normSq e_e +
          2 * ((P_bar / p.denomE) * (star p.h_e_hat * e_e).re) +
          (t + P_bar * Complex.normSq p.h_e_hat / p.denomE - 1) =
        (t + P_bar * (Complex.normSq p.h_e_hat + 2 * (star p.h_e_hat * e_e).re +
          Complex.normSq e_e) / p.denomE) - 1 := by
    ring
  rw [hid, sub_nonpos]

private lemma quad3_le_zero_iff (p : RobustCRParams) (P_bar t : ℝ) (e_p : ℂ) :
    P_bar * Complex.normSq e_p +
        2 * (star ((P_bar : ℂ) * p.h_p_hat) * e_p).re +
        (P_bar * Complex.normSq p.h_p_hat - t * p.q) ≤ 0 ↔
      P_bar * Complex.normSq (p.h_p_hat + e_p) ≤ t * p.q := by
  rw [star_ofReal_mul_re, normSq_add_eq]
  have hid :
      P_bar * Complex.normSq e_p + 2 * (P_bar * (star p.h_p_hat * e_p).re) +
          (P_bar * Complex.normSq p.h_p_hat - t * p.q) =
        P_bar * (Complex.normSq p.h_p_hat + 2 * (star p.h_p_hat * e_p).re +
          Complex.normSq e_p) - t * p.q := by
    ring
  rw [hid, sub_nonpos]

/-- Unconditional soundness of the repaired $\mathcal{S}$-procedure LMI system (`robustSdpFeasible`
implies `ccSemiInfiniteFeasible` for all `0 ≤ ε_s, ε_e, ε_p`, including zero radii). -/
theorem proposition1_sProcedure_sound (p : RobustCRParams) {P_bar t τ lam₁ lam₂ lam₃ : ℝ}
    (hsdp : robustSdpFeasible p P_bar t τ lam₁ lam₂ lam₃) :
    ccSemiInfiniteFeasible p P_bar t τ := by
  rw [robustSdpFeasible_def] at hsdp
  rcases hsdp with ⟨ht, hlam₁, hlmi1, hlam₂, hlmi2, hlam₃, hlmi3, hPbar0, hPbart⟩
  rw [lmiMat1_eq_diskLmi] at hlmi1
  rw [lmiMat2_eq_diskLmi] at hlmi2
  rw [lmiMat3_eq_diskLmi] at hlmi3
  rw [ccSemiInfiniteFeasible_def]
  refine ⟨ht, fun e_s hes ↦ ?_, fun e_e hee ↦ ?_, fun e_p hep ↦ ?_, hPbar0, hPbart⟩
  · exact (quad1_le_zero_iff p P_bar t τ e_s).mp
      (complexDisk_sProcedure_sound p.ε_s_nonneg hlam₁ hlmi1 e_s hes)
  · exact (quad2_le_zero_iff p P_bar t e_e).mp
      (complexDisk_sProcedure_sound p.ε_e_nonneg hlam₂ hlmi2 e_e hee)
  · exact (quad3_le_zero_iff p P_bar t e_p).mp
      (complexDisk_sProcedure_sound p.ε_p_nonneg hlam₃ hlmi3 e_p hep)

/-- Exact equivalence between semi-infinite Charnes--Cooper constraints `ccSemiInfiniteFeasible`
and existence of nonnegative multipliers `(lam₁, lam₂, lam₃)` satisfying the repaired $2 \times 2$
complex Hermitian LMIs `robustSdpFeasible` under positive uncertainty radii. -/
theorem proposition1_sProcedure_iff (p : RobustCRParams)
    (hεs : 0 < p.ε_s) (hεe : 0 < p.ε_e) (hεp : 0 < p.ε_p) (P_bar t τ : ℝ) :
    ccSemiInfiniteFeasible p P_bar t τ ↔
      ∃ lam₁ lam₂ lam₃ : ℝ, robustSdpFeasible p P_bar t τ lam₁ lam₂ lam₃ := by
  refine ⟨fun hcc ↦ ?_, fun ⟨lam₁, lam₂, lam₃, hsdp⟩ ↦ proposition1_sProcedure_sound p hsdp⟩
  rw [ccSemiInfiniteFeasible_def] at hcc
  rcases hcc with ⟨ht, hC1, hC2, hC3, hPbar0, hPbart⟩
  have hq1 :
      ∀ e_s : ℂ, ‖e_s‖ ≤ p.ε_s →
        (-(P_bar / p.denomS)) * Complex.normSq e_s +
          2 * (star (-(((P_bar / p.denomS : ℝ) : ℂ) * p.h_s_hat)) * e_s).re +
          (τ - t - P_bar * Complex.normSq p.h_s_hat / p.denomS) ≤ 0 :=
    fun e_s hes ↦ (quad1_le_zero_iff p P_bar t τ e_s).mpr (hC1 e_s hes)
  have hq2 :
      ∀ e_e : ℂ, ‖e_e‖ ≤ p.ε_e →
        (P_bar / p.denomE) * Complex.normSq e_e +
          2 * (star (((P_bar / p.denomE : ℝ) : ℂ) * p.h_e_hat) * e_e).re +
          (t + P_bar * Complex.normSq p.h_e_hat / p.denomE - 1) ≤ 0 :=
    fun e_e hee ↦ (quad2_le_zero_iff p P_bar t e_e).mpr (hC2 e_e hee)
  have hq3 :
      ∀ e_p : ℂ, ‖e_p‖ ≤ p.ε_p →
        P_bar * Complex.normSq e_p +
          2 * (star ((P_bar : ℂ) * p.h_p_hat) * e_p).re +
          (P_bar * Complex.normSq p.h_p_hat - t * p.q) ≤ 0 :=
    fun e_p hep ↦ (quad3_le_zero_iff p P_bar t e_p).mpr (hC3 e_p hep)
  obtain ⟨lam₁, hlam₁, hlmi1⟩ := (complexDisk_sProcedure_iff hεs).mp hq1
  obtain ⟨lam₂, hlam₂, hlmi2⟩ := (complexDisk_sProcedure_iff hεe).mp hq2
  obtain ⟨lam₃, hlam₃, hlmi3⟩ := (complexDisk_sProcedure_iff hεp).mp hq3
  rw [← lmiMat1_eq_diskLmi] at hlmi1
  rw [← lmiMat2_eq_diskLmi] at hlmi2
  rw [← lmiMat3_eq_diskLmi] at hlmi3
  simp_rw [robustSdpFeasible_def]
  exact ⟨lam₁, lam₂, lam₃, ht, hlam₁, hlmi1, hlam₂, hlmi2, hlam₃, hlmi3, hPbar0, hPbart⟩

/-- Global-maximizer equivalence between the worst-case fractional secrecy problem (`robustRatio` on
`robustFeasible`) and the convex SDP reformulation (`robustSdpFeasible`) under positive
uncertainty radii. -/
theorem isMaxOn_robustRatio_iff_sdp (p : RobustCRParams)
    (hεs : 0 < p.ε_s) (hεe : 0 < p.ε_e) (hεp : 0 < p.ε_p)
    {P_star : ℝ} (hP : robustFeasible p P_star) :
    IsMaxOn (robustRatio p) {P_s | robustFeasible p P_s} P_star ↔
      ∃ lam₁ lam₂ lam₃ : ℝ,
        robustSdpFeasible p (ccScale p P_star * P_star) (ccScale p P_star)
          (robustRatio p P_star) lam₁ lam₂ lam₃ ∧
        IsMaxOn (fun x : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦ x.2.2.1)
          {x | robustSdpFeasible p x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2}
          (ccScale p P_star * P_star, ccScale p P_star, robustRatio p P_star,
            lam₁, lam₂, lam₃) := by
  rw [isMaxOn_robustRatio_iff_ccSemiInfinite p hP]
  set P_bar_star : ℝ := ccScale p P_star * P_star
  set t_star : ℝ := ccScale p P_star
  set τ_star : ℝ := robustRatio p P_star
  have hcc_star : ccSemiInfiniteFeasible p P_bar_star t_star τ_star :=
    ccSemiInfiniteFeasible_of_robustFeasible p hP
  obtain ⟨lam₁₀, lam₂₀, lam₃₀, hsdp_star⟩ :=
    (proposition1_sProcedure_iff p hεs hεe hεp P_bar_star t_star τ_star).mp hcc_star
  refine ⟨fun ⟨_, hmax⟩ ↦ ⟨lam₁₀, lam₂₀, lam₃₀, hsdp_star,
      fun ⟨P_bar, t, τ, lam₁, lam₂, lam₃⟩ hx ↦ ?_⟩,
    fun ⟨_, _, _, _, hmax⟩ ↦ ⟨hcc_star, fun ⟨P_bar, t, τ⟩ hx ↦ ?_⟩⟩
  · have hx' : robustSdpFeasible p P_bar t τ lam₁ lam₂ lam₃ := hx
    exact @hmax (P_bar, t, τ) (proposition1_sProcedure_sound p hx')
  · have hx' : ccSemiInfiniteFeasible p P_bar t τ := hx
    obtain ⟨lam₁, lam₂, lam₃, hsdp⟩ :=
      (proposition1_sProcedure_iff p hεs hεe hεp P_bar t τ).mp hx'
    exact @hmax (P_bar, t, τ, lam₁, lam₂, lam₃) hsdp

private lemma lmiMat1_affine (p : RobustCRParams)
    (a b P_bar₁ t₁ τ₁ lam₁₁ P_bar₂ t₂ τ₂ lam₁₂ : ℝ) :
    lmiMat1 p (a * P_bar₁ + b * P_bar₂) (a * t₁ + b * t₂) (a * τ₁ + b * τ₂)
        (a * lam₁₁ + b * lam₁₂) =
      (a : ℂ) • lmiMat1 p P_bar₁ t₁ τ₁ lam₁₁ + (b : ℂ) • lmiMat1 p P_bar₂ t₂ τ₂ lam₁₂ := by
  simp only [lmiMat1_def]
  rw [← hermTwoByTwo_smul, ← hermTwoByTwo_smul, ← hermTwoByTwo_add]
  congr 1
  · ring
  · push_cast
    ring
  · ring

private lemma lmiMat2_affine (p : RobustCRParams) {a b : ℝ} (hab : a + b = 1)
    (P_bar₁ t₁ lam₂₁ P_bar₂ t₂ lam₂₂ : ℝ) :
    lmiMat2 p (a * P_bar₁ + b * P_bar₂) (a * t₁ + b * t₂) (a * lam₂₁ + b * lam₂₂) =
      (a : ℂ) • lmiMat2 p P_bar₁ t₁ lam₂₁ + (b : ℂ) • lmiMat2 p P_bar₂ t₂ lam₂₂ := by
  simp only [lmiMat2_def]
  rw [← hermTwoByTwo_smul, ← hermTwoByTwo_smul, ← hermTwoByTwo_add]
  congr 1
  · ring
  · push_cast
    ring
  · linear_combination -hab

private lemma lmiMat3_affine (p : RobustCRParams) (a b P_bar₁ t₁ lam₃₁ P_bar₂ t₂ lam₃₂ : ℝ) :
    lmiMat3 p (a * P_bar₁ + b * P_bar₂) (a * t₁ + b * t₂) (a * lam₃₁ + b * lam₃₂) =
      (a : ℂ) • lmiMat3 p P_bar₁ t₁ lam₃₁ + (b : ℂ) • lmiMat3 p P_bar₂ t₂ lam₃₂ := by
  simp only [lmiMat3_def]
  rw [← hermTwoByTwo_smul, ← hermTwoByTwo_smul, ← hermTwoByTwo_add]
  congr 1
  · ring
  · push_cast
    ring
  · ring

/-- Real convexity of the SDP feasible set `{x | robustSdpFeasible p x.1 x.2.1 ...}`. -/
theorem convex_robustSdpFeasible (p : RobustCRParams) :
    Convex ℝ {x : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ |
      robustSdpFeasible p x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2} := by
  rintro ⟨P_bar₁, t₁, τ₁, lam₁₁, lam₂₁, lam₃₁⟩ hx
    ⟨P_bar₂, t₂, τ₂, lam₁₂, lam₂₂, lam₃₂⟩ hy a b ha hb hab
  have hcomb :
      a • (P_bar₁, t₁, τ₁, lam₁₁, lam₂₁, lam₃₁) +
          b • (P_bar₂, t₂, τ₂, lam₁₂, lam₂₂, lam₃₂) =
        (a * P_bar₁ + b * P_bar₂, a * t₁ + b * t₂, a * τ₁ + b * τ₂,
          a * lam₁₁ + b * lam₁₂, a * lam₂₁ + b * lam₂₂, a * lam₃₁ + b * lam₃₂) := rfl
  rw [Set.mem_ofPred_eq] at hx hy ⊢
  rw [hcomb, robustSdpFeasible_def]
  rw [robustSdpFeasible_def] at hx hy
  rcases hx with ⟨ht₁, hlam₁₁, hlmi1₁, hlam₂₁, hlmi2₁, hlam₃₁, hlmi3₁, hP1, hPt1⟩
  rcases hy with ⟨ht₂, hlam₁₂, hlmi1₂, hlam₂₂, hlmi2₂, hlam₃₂, hlmi3₂, hP2, hPt2⟩
  have ht_pos : 0 < a * t₁ + b * t₂ := by
    rcases ha.eq_or_lt with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      simpa [hb1] using ht₂
    · have h1 : 0 < a * t₁ := mul_pos ha_pos ht₁
      have h2 : 0 ≤ b * t₂ := mul_nonneg hb ht₂.le
      linarith
  refine ⟨ht_pos, add_nonneg (mul_nonneg ha hlam₁₁) (mul_nonneg hb hlam₁₂), ?_,
    add_nonneg (mul_nonneg ha hlam₂₁) (mul_nonneg hb hlam₂₂), ?_,
    add_nonneg (mul_nonneg ha hlam₃₁) (mul_nonneg hb hlam₃₂), ?_,
    add_nonneg (mul_nonneg ha hP1) (mul_nonneg hb hP2), ?_⟩
  · rw [lmiMat1_affine]
    exact (posSemidef_smul_real hlmi1₁ ha).add (posSemidef_smul_real hlmi1₂ hb)
  · rw [lmiMat2_affine p hab]
    exact (posSemidef_smul_real hlmi2₁ ha).add (posSemidef_smul_real hlmi2₂ hb)
  · rw [lmiMat3_affine]
    exact (posSemidef_smul_real hlmi3₁ ha).add (posSemidef_smul_real hlmi3₂ hb)
  · calc
      a * P_bar₁ + b * P_bar₂ ≤ a * (t₁ * p.P_t) + b * (t₂ * p.P_t) :=
        add_le_add (mul_le_mul_of_nonneg_left hPt1 ha) (mul_le_mul_of_nonneg_left hPt2 hb)
      _ = (a * t₁ + b * t₂) * p.P_t := by ring

/-! ### Section 4: Imperfect-CSI Witness and LMI Errata Counterexamples -/

/-- Concrete imperfect-CSI parameter tuple with uncertainty radii `ε_s = ε_e = ε_p = 0.1`,
primary transmit power `P_p = 60`, noise variances `σ_s² = σ_e² = 0.001`, interference tolerance
`q = 6`, and secondary power limit `P_t = 100`. -/
noncomputable def sectionVImperfectParams : RobustCRParams where
  g_s := 1 / 2
  g_e := 1 / 2
  h_p_hat := 1
  h_s_hat := 1
  h_e_hat := 1 / 2
  P_p := 60
  σ_s_sq := 1 / 1000
  σ_e_sq := 1 / 1000
  q := 6
  P_t := 100
  ε_s := 1 / 10
  ε_e := 1 / 10
  ε_p := 1 / 10
  P_p_nonneg := by norm_num
  σ_s_sq_pos := by norm_num
  σ_e_sq_pos := by norm_num
  q_nonneg := by norm_num
  P_t_nonneg := by norm_num
  ε_s_nonneg := by norm_num
  ε_e_nonneg := by norm_num
  ε_p_nonneg := by norm_num

/-- Definitional unfolding lemma for `sectionVImperfectParams`. -/
theorem sectionVImperfectParams_def :
    sectionVImperfectParams =
      { g_s := 1 / 2
        g_e := 1 / 2
        h_p_hat := 1
        h_s_hat := 1
        h_e_hat := 1 / 2
        P_p := 60
        σ_s_sq := 1 / 1000
        σ_e_sq := 1 / 1000
        q := 6
        P_t := 100
        ε_s := 1 / 10
        ε_e := 1 / 10
        ε_p := 1 / 10
        P_p_nonneg := by norm_num
        σ_s_sq_pos := by norm_num
        σ_e_sq_pos := by norm_num
        q_nonneg := by norm_num
        P_t_nonneg := by norm_num
        ε_s_nonneg := by norm_num
        ε_e_nonneg := by norm_num
        ε_p_nonneg := by norm_num } := rfl

/-- Non-vacuity witness for `sectionVImperfectParams`, certifying strict positivity of all three
channel uncertainty radii and feasibility of `(0, 1, 1, 0, 0, 0)` in `robustSdpFeasible`. -/
theorem sectionVImperfectParams_feasible_witness :
    0 < sectionVImperfectParams.ε_s ∧
      0 < sectionVImperfectParams.ε_e ∧
      0 < sectionVImperfectParams.ε_p ∧
      robustSdpFeasible sectionVImperfectParams 0 1 1 0 0 0 := by
  have hεs : 0 < sectionVImperfectParams.ε_s := by
    rw [sectionVImperfectParams_def]
    norm_num
  have hεe : 0 < sectionVImperfectParams.ε_e := by
    rw [sectionVImperfectParams_def]
    norm_num
  have hεp : 0 < sectionVImperfectParams.ε_p := by
    rw [sectionVImperfectParams_def]
    norm_num
  have hpt : (0 : ℝ) ≤ 1 * sectionVImperfectParams.P_t := by
    rw [sectionVImperfectParams_def]
    norm_num
  rw [robustSdpFeasible_def]
  refine ⟨hεs, hεe, hεp, ⟨zero_lt_one, le_rfl, ?_, le_rfl, ?_, le_rfl, ?_, le_rfl, hpt⟩⟩
  · rw [lmiMat1_def, hermTwoByTwo_posSemidef_iff]
    simp
  · rw [lmiMat2_def, hermTwoByTwo_posSemidef_iff]
    simp
  · rw [lmiMat3_def, hermTwoByTwo_posSemidef_iff, sectionVImperfectParams_def]
    norm_num

/-- Positive-power non-vacuity witness for `sectionVImperfectParams`: `P_star = 600 / 121` is
strictly positive and robustly feasible (`robustFeasible`), achieves `1 < robustRatio`, and maps via
`ccScale` to a strictly positive Charnes--Cooper SDP feasible tuple with active positive
multipliers. -/
theorem sectionVImperfectParams_posPower_witness :
    let P_star : ℝ := 600 / 121
    0 < P_star ∧
      robustFeasible sectionVImperfectParams P_star ∧
      1 < robustRatio sectionVImperfectParams P_star ∧
      ∃ lam₁ lam₂ lam₃ : ℝ, 0 < lam₁ ∧ 0 < lam₂ ∧ 0 < lam₃ ∧
        robustSdpFeasible sectionVImperfectParams
          (ccScale sectionVImperfectParams P_star * P_star)
          (ccScale sectionVImperfectParams P_star)
          (robustRatio sectionVImperfectParams P_star)
          lam₁ lam₂ lam₃ := by
  intro P_star
  have hP0 : 0 < P_star := by dsimp [P_star]; norm_num
  have hds : sectionVImperfectParams.denomS = 15001 / 1000 := by
    rw [RobustCRParams.denomS_def, sectionVImperfectParams_def]
    dsimp only
    norm_num
  have hde : sectionVImperfectParams.denomE = 15001 / 1000 := by
    rw [RobustCRParams.denomE_def, sectionVImperfectParams_def]
    dsimp only
    norm_num
  have hmaxp : worstCaseChannelMaxSq sectionVImperfectParams.h_p_hat
      sectionVImperfectParams.ε_p = 121 / 100 := by
    rw [worstCaseChannelMaxSq_def, sectionVImperfectParams_def]
    dsimp only
    norm_num
  have hmaxe : worstCaseChannelMaxSq sectionVImperfectParams.h_e_hat
      sectionVImperfectParams.ε_e = 9 / 25 := by
    rw [worstCaseChannelMaxSq_def, sectionVImperfectParams_def]
    dsimp only
    norm_num
  have hmins : worstCaseChannelMinSq sectionVImperfectParams.h_s_hat
      sectionVImperfectParams.ε_s = 81 / 100 := by
    rw [worstCaseChannelMinSq_def, sectionVImperfectParams_def]
    dsimp only
    norm_num
  have hfeas : robustFeasible sectionVImperfectParams P_star := by
    rw [robustFeasible_iff_worstCase, hmaxp, sectionVImperfectParams_def]
    dsimp only
    norm_num [P_star]
  have hratio : 1 < robustRatio sectionVImperfectParams P_star := by
    rw [robustRatio_def, hmins, hmaxe, hds, hde]
    norm_num [P_star]
  have hεs : 0 < sectionVImperfectParams.ε_s := by
    rw [sectionVImperfectParams_def]; norm_num
  have hεe : 0 < sectionVImperfectParams.ε_e := by
    rw [sectionVImperfectParams_def]; norm_num
  have hεp : 0 < sectionVImperfectParams.ε_p := by
    rw [sectionVImperfectParams_def]; norm_num
  have hcc := ccSemiInfiniteFeasible_of_robustFeasible sectionVImperfectParams hfeas
  obtain ⟨lam₁, lam₂, lam₃, hsdp⟩ :=
    (proposition1_sProcedure_iff sectionVImperfectParams hεs hεe hεp _ _ _).mp hcc
  rcases (robustSdpFeasible_def _ _ _ _ _ _ _).mp hsdp with
    ⟨ht, hlam1, hlmi1, hlam2, hlmi2, hlam3, hlmi3, hPbar, hPbart⟩
  have hPbar_pos : 0 < ccScale sectionVImperfectParams P_star * P_star :=
    mul_pos ht hP0
  have hlam2_pos : 0 < lam₂ := by
    rw [lmiMat2_def, hermTwoByTwo_posSemidef_iff, hde] at hlmi2
    linarith [div_pos hPbar_pos (by norm_num : (0 : ℝ) < 15001 / 1000)]
  have hlam3_pos : 0 < lam₃ := by
    rw [lmiMat3_def, hermTwoByTwo_posSemidef_iff] at hlmi3
    linarith
  have hlam1_pos : 0 < lam₁ := by
    have ht_val : ccScale sectionVImperfectParams P_star =
        1 / (1 + P_star * (9 / 25) / (15001 / 1000)) := by
      rw [ccScale_def, hmaxe, hde]
    have hτ_val : robustRatio sectionVImperfectParams P_star =
        (1 + P_star * (81 / 100) / (15001 / 1000)) /
          (1 + P_star * (9 / 25) / (15001 / 1000)) := by
      rw [robustRatio_def, hmins, hmaxe, hds, hde]
    have hhs : sectionVImperfectParams.h_s_hat = 1 := rfl
    have hεs_val : sectionVImperfectParams.ε_s = 1 / 10 := rfl
    rw [lmiMat1_def, hermTwoByTwo_posSemidef_iff, hds, hhs, hεs_val, ht_val, hτ_val] at hlmi1
    have hbd := hlmi1.2.2
    dsimp only [P_star] at hbd
    by_contra hnot
    have hlam1_0 : lam₁ = 0 := le_antisymm (not_lt.mp hnot) hlam1
    rw [hlam1_0] at hbd
    norm_num [Complex.normSq_ofReal] at hbd
  exact ⟨hP0, hfeas, hratio, lam₁, lam₂, lam₃, hlam1_pos, hlam2_pos, hlam3_pos,
    (robustSdpFeasible_def _ _ _ _ _ _ _).mpr
      ⟨ht, hlam1, hlmi1, hlam2, hlmi2, hlam3, hlmi3, hPbar, hPbart⟩⟩

/-- Counterexample showing that substituting `σ_s²` for `σ_e²` in the `(1, 1)`, `(1, 2)`, and
`(2, 1)` entries and `‖h_s_hat‖²` for `‖h_e_hat‖²` in the `(2, 2)` entry of the second LMI yields
a positive semidefinite matrix while the eavesdropper SINR constraint fails inside `errBall p.ε_e`.
-/
theorem prop1_eq20_typo_counterexample :
    ∃ (p : RobustCRParams) (P_bar t lam₂ : ℝ),
      0 < p.ε_e ∧ 0 ≤ P_bar ∧ 0 < t ∧ 0 ≤ lam₂ ∧
      (hermTwoByTwo
        (lam₂ - P_bar / (p.P_p * Complex.normSq p.g_e + p.σ_s_sq))
        (-(((P_bar / (p.P_p * Complex.normSq p.g_e + p.σ_s_sq) : ℝ) : ℂ) * p.h_e_hat))
        (1 - P_bar * Complex.normSq p.h_s_hat / p.denomE - t - lam₂ * p.ε_e ^ 2)).PosSemidef ∧
      ∃ e_e ∈ errBall p.ε_e, ¬ (t + P_bar * Complex.normSq (p.h_e_hat + e_e) / p.denomE ≤ 1) := by
  let p : RobustCRParams :=
    { g_s := 1
      g_e := 0
      h_p_hat := 1
      h_s_hat := 0
      h_e_hat := 1
      P_p := 0
      σ_s_sq := 10
      σ_e_sq := 1
      q := 10
      P_t := 2
      ε_s := 1
      ε_e := 1
      ε_p := 1
      P_p_nonneg := by norm_num
      σ_s_sq_pos := by norm_num
      σ_e_sq_pos := by norm_num
      q_nonneg := by norm_num
      P_t_nonneg := by norm_num
      ε_s_nonneg := by norm_num
      ε_e_nonneg := by norm_num
      ε_p_nonneg := by norm_num }
  have hde : p.denomE = 1 := by
    rw [p.denomE_def]
    norm_num [p]
  have hden_typo : p.P_p * Complex.normSq p.g_e + p.σ_s_sq = 10 := by
    norm_num [p]
  have hhs : Complex.normSq p.h_s_hat = 0 := by simp [p]
  have hhe : p.h_e_hat = 1 := rfl
  have hε : p.ε_e = 1 := rfl
  refine ⟨p, 1, 1 / 2, 3 / 10, by norm_num [hε], by norm_num, by norm_num, by norm_num, ?_,
    1, ?_, ?_⟩
  · rw [hermTwoByTwo_posSemidef_iff, hden_typo, hhe, hhs, hde, hε]
    norm_num
  · rw [mem_errBall_iff, hε]
    simp
  · have hns : Complex.normSq (p.h_e_hat + (1 : ℂ)) = 4 := by
      rw [hhe]
      have hsum : (1 : ℂ) + 1 = (2 : ℝ) := by norm_num
      rw [hsum, Complex.normSq_ofReal]
      norm_num
    rw [hde, hns]
    norm_num

/-- Counterexample showing that adding an extraneous `+ σ_s²` term in the `(2, 2)` entry of the
third LMI yields a positive semidefinite matrix while the primary interference leakage constraint
fails inside `errBall p.ε_p`. -/
theorem prop1_eq21_typo_counterexample :
    ∃ (p : RobustCRParams) (P_bar t lam₃ : ℝ),
      0 < p.ε_p ∧ 0 ≤ P_bar ∧ 0 < t ∧ 0 ≤ lam₃ ∧
      (hermTwoByTwo
        (lam₃ - P_bar)
        (-((P_bar : ℂ) * p.h_p_hat))
        (t * p.q - P_bar * Complex.normSq p.h_p_hat + p.σ_s_sq - lam₃ * p.ε_p ^ 2)).PosSemidef ∧
      ∃ e_p ∈ errBall p.ε_p, ¬ (P_bar * Complex.normSq (p.h_p_hat + e_p) ≤ t * p.q) := by
  let p : RobustCRParams :=
    { g_s := 1
      g_e := 1
      h_p_hat := 1
      h_s_hat := 1
      h_e_hat := 1
      P_p := 0
      σ_s_sq := 4
      σ_e_sq := 1
      q := 1
      P_t := 2
      ε_s := 1
      ε_e := 1
      ε_p := 1
      P_p_nonneg := by norm_num
      σ_s_sq_pos := by norm_num
      σ_e_sq_pos := by norm_num
      q_nonneg := by norm_num
      P_t_nonneg := by norm_num
      ε_s_nonneg := by norm_num
      ε_e_nonneg := by norm_num
      ε_p_nonneg := by norm_num }
  have hhp : p.h_p_hat = 1 := rfl
  have hhp_ns : Complex.normSq p.h_p_hat = 1 := by simp [hhp]
  have hq : p.q = 1 := rfl
  have hσ : p.σ_s_sq = 4 := rfl
  have hε : p.ε_p = 1 := rfl
  refine ⟨p, 1, 1, 2, by norm_num [hε], by norm_num, by norm_num, by norm_num, ?_, 1, ?_, ?_⟩
  · rw [hermTwoByTwo_posSemidef_iff, hhp, hhp_ns, hq, hσ, hε]
    norm_num
  · rw [mem_errBall_iff, hε]
    simp
  · have hns : Complex.normSq (p.h_p_hat + (1 : ℂ)) = 4 := by
      rw [hhp]
      have hsum : (1 : ℂ) + 1 = (2 : ℝ) := by norm_num
      rw [hsum, Complex.normSq_ofReal]
      norm_num
    rw [hq, hns]
    norm_num

/-- Counterexample showing that omitting complex conjugation on the off-diagonal entries of the
$2 \times 2$ LMI matrix yields a non-Hermitian matrix when the channel coefficient is non-real
(`h_s = Complex.I`). -/
theorem prop1_nonHermitian_counterexample :
    ∃ (p : CRNetworkParams) (P_bar : ℝ),
      0 < P_bar ∧
      ∀ t τ lam₁ ε_s : ℝ,
        ¬ (Matrix.of fun i j : Fin 2 ↦ match i, j with
          | 0, 0 => ((lam₁ + P_bar / p.denomS : ℝ) : ℂ)
          | 0, 1 => (P_bar : ℂ) * p.h_s / (p.denomS : ℂ)
          | 1, 0 => (P_bar : ℂ) * p.h_s / (p.denomS : ℂ)
          | 1, 1 => ((P_bar * Complex.normSq p.h_s / p.denomS + t - τ -
              lam₁ * ε_s ^ 2 : ℝ) : ℂ)).IsHermitian := by
  let p : CRNetworkParams :=
    { g_p := 1
      g_s := 0
      g_e := 0
      h_p := 1
      h_s := Complex.I
      h_e := 1
      P_p := 0
      σ_s_sq := 1
      σ_e_sq := 1
      q := 1
      P_t := 1
      P_p_nonneg := by norm_num
      σ_s_sq_pos := by norm_num
      σ_e_sq_pos := by norm_num
      q_nonneg := by norm_num
      P_t_nonneg := by norm_num }
  refine ⟨p, 1, by norm_num, fun t τ lam₁ ε_s hH ↦ ?_⟩
  have hds : p.denomS = 1 := by
    rw [p.denomS_def]
    norm_num [p]
  have hhs : p.h_s = Complex.I := rfl
  have h01 := congrArg Complex.im (hH.apply 0 1)
  simp only [Matrix.of_apply, hds, hhs] at h01
  norm_num at h01

end Papers.arxiv_2101_01302
