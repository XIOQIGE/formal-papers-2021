module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lin Deng, Zhenyun Qin, "Soliton resolution
   for the Harry Dym equation with weighted Sobolev initial data", arXiv:2103.10053 (v1),
   https://arxiv.org/abs/2103.10053. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_10053.DbarContours

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6 Exponential-Decay Bounds (`Proposition 6.1`)

This module proves the surviving pointwise and uniform exponential-decay estimates of
`Proposition 6.1` (`HDE.tex:1035–1044`) from Lin Deng and Zhenyun Qin, *"Soliton resolution for
the Harry Dym equation with weighted Sobolev initial data"* (`arXiv:2103.10053v1`), across all
eight contours $\Sigma_1, \dots, \Sigma_8$, together with the local sign discrepancy diagnostic
between Eq. (5.16) (`HDE.tex:918`) and `HDE.tex:871` (`jumpJ2Sigma7_literal_unbounded`) and the
exponent comparison remark (`prop6_1_exponent_note_sigma7`).

## Main declarations

- `Papers.«arxiv-2103.10053».prop6_1_outer_abs_re_sub`, `prop6_1_exponent_on_sigmaContour`:
  exact phase real-part identities across $\Sigma_1, \dots, \Sigma_8$.
- `Papers.«arxiv-2103.10053».prop6_1_pointwise_decay`, `prop6_1_sigma7_exp_decay`,
  `prop6_1_uniform_exp_decay`: surviving exponential-decay bounds of `Proposition 6.1`.
- `Papers.«arxiv-2103.10053».jumpJ2Sigma7_literal_unbounded`, `prop6_1_exponent_note_sigma7`:
  sign-discrepancy diagnostic and exponent comparison on $\Sigma_7$.
-/

public section

namespace Papers.arxiv_2103_10053

open Complex Matrix Set

private lemma sigmaContour_geometry {lam0 : ℝ} (hlam0 : 0 < lam0) {k : Fin 8} {lam : ℂ}
    (hlam : lam ∈ sigmaContour k lam0) :
    |(|lam.re| - lam0)| = |lam.im| ∧
      0 < |lam.im| ∧
      (if k.val < 4 then ‖lam - (lam0 : ℂ)‖ ^ 2 else ‖lam + (lam0 : ℂ)‖ ^ 2) =
        2 * |lam.im| ^ 2 ∧
      ((k = 0 ∨ k = 3 ∨ k = 5 ∨ k = 6) → |lam.re| = lam0 + |lam.im|) := by
  rw [mem_sigmaContour_iff hlam0] at hlam
  fin_cases k
  · rcases hlam with ⟨s, hs, hre, him⟩
    have hre_pos : 0 < lam.re := by linarith
    rw [abs_of_pos hre_pos, hre, him, abs_of_pos hs]
    refine ⟨by rw [show lam0 + s - lam0 = s by ring, abs_of_pos hs], hs, ?_, fun _ ↦ by ring⟩
    rw [ite_eq_left (by decide), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Complex.sub_re, Complex.sub_im, hre, him]; ring
  · rcases hlam with ⟨s, hs, hre, him⟩
    have hre_pos : 0 < lam.re := by linarith [hs.2]
    rw [abs_of_pos hre_pos, hre, him, abs_of_pos hs.1]
    refine ⟨by rw [show lam0 - s - lam0 = -s by ring, abs_neg, abs_of_pos hs.1], hs.1, ?_,
      fun h ↦ absurd h (by decide)⟩
    rw [ite_eq_left (by decide), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Complex.sub_re, Complex.sub_im, hre, him]; ring
  · rcases hlam with ⟨s, hs, hre, him⟩
    have hre_pos : 0 < lam.re := by linarith [hs.2]
    rw [abs_of_pos hre_pos, hre, him, abs_neg, abs_of_pos hs.1]
    refine ⟨by rw [show lam0 - s - lam0 = -s by ring, abs_neg, abs_of_pos hs.1], hs.1, ?_,
      fun h ↦ absurd h (by decide)⟩
    rw [ite_eq_left (by decide), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Complex.sub_re, Complex.sub_im, hre, him]; ring
  · rcases hlam with ⟨s, hs, hre, him⟩
    have hre_pos : 0 < lam.re := by linarith
    rw [abs_of_pos hre_pos, hre, him, abs_neg, abs_of_pos hs]
    refine ⟨by rw [show lam0 + s - lam0 = s by ring, abs_of_pos hs], hs, ?_, fun _ ↦ by ring⟩
    rw [ite_eq_left (by decide), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Complex.sub_re, Complex.sub_im, hre, him]; ring
  · rcases hlam with ⟨s, hs, hre, him⟩
    have hre_neg : lam.re < 0 := by linarith [hs.2]
    rw [abs_of_neg hre_neg, hre, him, abs_of_pos hs.1]
    refine ⟨by rw [show -(-lam0 + s) - lam0 = -s by ring, abs_neg, abs_of_pos hs.1], hs.1, ?_,
      fun h ↦ absurd h (by decide)⟩
    rw [ite_eq_right (by decide), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Complex.add_re, Complex.add_im, hre, him]; ring
  · rcases hlam with ⟨s, hs, hre, him⟩
    have hre_neg : lam.re < 0 := by linarith
    rw [abs_of_neg hre_neg, hre, him, abs_of_pos hs]
    refine ⟨by rw [show -(-lam0 - s) - lam0 = s by ring, abs_of_pos hs], hs, ?_,
      fun _ ↦ by ring⟩
    rw [ite_eq_right (by decide), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Complex.add_re, Complex.add_im, hre, him]; ring
  · rcases hlam with ⟨s, hs, hre, him⟩
    have hre_neg : lam.re < 0 := by linarith
    rw [abs_of_neg hre_neg, hre, him, abs_neg, abs_of_pos hs]
    refine ⟨by rw [show -(-lam0 - s) - lam0 = s by ring, abs_of_pos hs], hs, ?_,
      fun _ ↦ by ring⟩
    rw [ite_eq_right (by decide), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Complex.add_re, Complex.add_im, hre, him]; ring
  · rcases hlam with ⟨s, hs, hre, him⟩
    have hre_neg : lam.re < 0 := by linarith [hs.2]
    rw [abs_of_neg hre_neg, hre, him, abs_neg, abs_of_pos hs.1]
    refine ⟨by rw [show -(-lam0 + s) - lam0 = -s by ring, abs_neg, abs_of_pos hs.1], hs.1, ?_,
      fun h ↦ absurd h (by decide)⟩
    rw [ite_eq_right (by decide), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Complex.add_re, Complex.add_im, hre, him]; ring

/-- On the outer unbounded contours $\Sigma_1, \Sigma_4, \Sigma_6, \Sigma_7$
(`k = 0 ∨ k = 3 ∨ k = 5 ∨ k = 6`), `|lam.re| > lam0` so `|(|lam.re| - lam0)| = |lam.re| - lam0`. -/
theorem prop6_1_outer_abs_re_sub {lam0 : ℝ} (hlam0 : 0 < lam0) {k : Fin 8}
    (hk : k = 0 ∨ k = 3 ∨ k = 5 ∨ k = 6) {lam : ℂ} (hlam : lam ∈ sigmaContour k lam0) :
    |(|lam.re| - lam0)| = |lam.re| - lam0 := by
  obtain ⟨habs, _, _, houter⟩ := sigmaContour_geometry hlam0 hlam
  rw [habs, houter hk]
  ring

/-- Exact decay-exponent identity across all eight contours $\Sigma_1, \dots, \Sigma_8$
(`HDE.tex:498, 895–921, 1039–1040`): the real part of the repaired oscillatory phase exponent in
`jumpJ2Repaired` on $\Sigma_{k+1}$ equals
$-16 t \, ||\mathrm{Re}\,\lambda| - \lambda_0| \, |\mathrm{Im}\,\lambda| \,
(2\lambda_0 + |\mathrm{Re}\,\lambda|)$. -/
theorem prop6_1_exponent_on_sigmaContour {lam0 : ℝ} (hlam0 : 0 < lam0) (t : ℝ)
    (k : Fin 8) {lam : ℂ} (hlam : lam ∈ sigmaContour k lam0) :
    ((if k = 0 ∨ k = 2 ∨ k = 5 ∨ k = 7 then (2 : ℂ) else -2) * I * (t : ℂ) *
        phaseTheta lam0 lam).re =
      -16 * t * |(|lam.re| - lam0)| * |lam.im| * (2 * lam0 + |lam.re|) := by
  have hmul : ((if k = 0 ∨ k = 2 ∨ k = 5 ∨ k = 7 then (2 : ℂ) else -2) * I * (t : ℂ) *
      phaseTheta lam0 lam) =
      (((if k = 0 ∨ k = 2 ∨ k = 5 ∨ k = 7 then (1 : ℝ) else -1) * t : ℝ) : ℂ) *
        (2 * I * phaseTheta lam0 lam) := by
    split_ifs <;> push_cast <;> ring
  rw [hmul, Complex.re_ofReal_mul, re_two_I_mul_phaseTheta]
  rw [mem_sigmaContour_iff hlam0] at hlam
  fin_cases k
  · rcases hlam with ⟨s, hs, hre, him⟩
    have hre_pos : 0 < lam.re := by linarith
    rw [ite_eq_left (by decide), abs_of_pos hre_pos, hre, him, abs_of_pos hs,
      show lam0 + s - lam0 = s by ring, abs_of_pos hs]; ring
  · rcases hlam with ⟨s, hs, hre, him⟩
    have hre_pos : 0 < lam.re := by linarith [hs.2]
    rw [ite_eq_right (by decide), abs_of_pos hre_pos, hre, him, abs_of_pos hs.1,
      show lam0 - s - lam0 = -s by ring, abs_neg, abs_of_pos hs.1]; ring
  · rcases hlam with ⟨s, hs, hre, him⟩
    have hre_pos : 0 < lam.re := by linarith [hs.2]
    rw [ite_eq_left (by decide), abs_of_pos hre_pos, hre, him, abs_neg, abs_of_pos hs.1,
      show lam0 - s - lam0 = -s by ring, abs_neg, abs_of_pos hs.1]; ring
  · rcases hlam with ⟨s, hs, hre, him⟩
    have hre_pos : 0 < lam.re := by linarith
    rw [ite_eq_right (by decide), abs_of_pos hre_pos, hre, him, abs_neg, abs_of_pos hs,
      show lam0 + s - lam0 = s by ring, abs_of_pos hs]; ring
  · rcases hlam with ⟨s, hs, hre, him⟩
    have hre_neg : lam.re < 0 := by linarith [hs.2]
    rw [ite_eq_right (by decide), abs_of_neg hre_neg, hre, him, abs_of_pos hs.1,
      show -(-lam0 + s) - lam0 = -s by ring, abs_neg, abs_of_pos hs.1]; ring
  · rcases hlam with ⟨s, hs, hre, him⟩
    have hre_neg : lam.re < 0 := by linarith
    rw [ite_eq_left (by decide), abs_of_neg hre_neg, hre, him, abs_of_pos hs,
      show -(-lam0 - s) - lam0 = s by ring, abs_of_pos hs]; ring
  · rcases hlam with ⟨s, hs, hre, him⟩
    have hre_neg : lam.re < 0 := by linarith
    rw [ite_eq_right (by decide), abs_of_neg hre_neg, hre, him, abs_neg, abs_of_pos hs,
      show -(-lam0 - s) - lam0 = s by ring, abs_of_pos hs]; ring
  · rcases hlam with ⟨s, hs, hre, him⟩
    have hre_neg : lam.re < 0 := by linarith [hs.2]
    rw [ite_eq_left (by decide), abs_of_neg hre_neg, hre, him, abs_neg, abs_of_pos hs.1,
      show -(-lam0 + s) - lam0 = -s by ring, abs_neg, abs_of_pos hs.1]; ring

/-! ### Surviving Proposition 6.1 exponential-decay bounds (`HDE.tex:1035–1044`) -/

private lemma norm_sub_one_upper_entry (a : ℂ) {B : ℝ} (ha : ‖a‖ ≤ B) (hB : 0 ≤ B)
    (i j : Fin 2) :
    ‖(Matrix.of ![![(1 : ℂ), a], ![0, 1]] - 1) i j‖ ≤ B := by
  fin_cases i <;> fin_cases j
  · simp [hB]
  · simpa using ha
  · simp [hB]
  · simp [hB]

private lemma norm_sub_one_lower_entry (a : ℂ) {B : ℝ} (ha : ‖a‖ ≤ B) (hB : 0 ≤ B)
    (i j : Fin 2) :
    ‖(Matrix.of ![![(1 : ℂ), 0], ![a, 1]] - 1) i j‖ ≤ B := by
  fin_cases i <;> fin_cases j
  · simp [hB]
  · simp [hB]
  · simpa using ha
  · simp [hB]

/-- Pointwise exponential decay of `jumpJ2Repaired - 1` across all eight contours
$\Sigma_1, \dots, \Sigma_8$ (`Proposition 6.1`, `HDE.tex:1035–1044`): for $\lambda_0 > 0$,
$t > 0$, $\lambda \in \Sigma_{k+1}$, and $\|R_j(\lambda)\| \le M$, every entry of
$J^{(2)}_{\mathrm{rep}}(\lambda) - I$ satisfies
$\| (J^{(2)}_{\mathrm{rep}} - I)_{ij} \| \le M \exp(-16 t \, ||\mathrm{Re}\,\lambda| - \lambda_0| \,
|\mathrm{Im}\,\lambda| \, (2\lambda_0 + |\mathrm{Re}\,\lambda|))$. -/
theorem prop6_1_pointwise_decay {R1 R3 R4 R6 R7 R8 : ℂ → ℂ} {lam0 t M : ℝ}
    (hlam0 : 0 < lam0) (_ht : 0 < t) {k : Fin 8} {lam : ℂ} (hlam : lam ∈ sigmaContour k lam0)
    (hM : 0 ≤ M) (hR1 : ‖R1 lam‖ ≤ M) (hR3 : ‖R3 lam‖ ≤ M) (hR4 : ‖R4 lam‖ ≤ M)
    (hR6 : ‖R6 lam‖ ≤ M) (hR7 : ‖R7 lam‖ ≤ M) (hR8 : ‖R8 lam‖ ≤ M) (i j : Fin 2) :
    ‖(jumpJ2Repaired R1 R3 R4 R6 R7 R8 k lam0 t lam - 1) i j‖ ≤
      M * Real.exp (-16 * t * |(|lam.re| - lam0)| * |lam.im| * (2 * lam0 + |lam.re|)) := by
  have hexp_eq := prop6_1_exponent_on_sigmaContour hlam0 t k hlam
  have hB : 0 ≤ M * Real.exp (-16 * t * |(|lam.re| - lam0)| * |lam.im| * (2 * lam0 + |lam.re|)) :=
    mul_nonneg hM (Real.exp_pos _).le
  have hbound_pos : ∀ {R : ℂ → ℂ}, ‖R lam‖ ≤ M →
      (k = 0 ∨ k = 2 ∨ k = 5 ∨ k = 7) →
      ‖R lam * Complex.exp (2 * I * (t : ℂ) * phaseTheta lam0 lam)‖ ≤
        M * Real.exp (-16 * t * |(|lam.re| - lam0)| * |lam.im| * (2 * lam0 + |lam.re|)) := by
    intro R hR hk
    rw [norm_mul, Complex.norm_exp]
    have hre : (2 * I * (t : ℂ) * phaseTheta lam0 lam).re =
        -16 * t * |(|lam.re| - lam0)| * |lam.im| * (2 * lam0 + |lam.re|) := by
      simpa [hk] using hexp_eq
    rw [hre]
    exact mul_le_mul_of_nonneg_right hR (Real.exp_pos _).le
  have hbound_neg : ∀ {R : ℂ → ℂ}, ‖R lam‖ ≤ M →
      ¬ (k = 0 ∨ k = 2 ∨ k = 5 ∨ k = 7) →
      ‖-R lam * Complex.exp (-2 * I * (t : ℂ) * phaseTheta lam0 lam)‖ ≤
        M * Real.exp (-16 * t * |(|lam.re| - lam0)| * |lam.im| * (2 * lam0 + |lam.re|)) := by
    intro R hR hk
    rw [norm_mul, norm_neg, Complex.norm_exp]
    have hre : (-2 * I * (t : ℂ) * phaseTheta lam0 lam).re =
        -16 * t * |(|lam.re| - lam0)| * |lam.im| * (2 * lam0 + |lam.re|) := by
      simpa [hk] using hexp_eq
    rw [hre]
    exact mul_le_mul_of_nonneg_right hR (Real.exp_pos _).le
  fin_cases k
  · exact norm_sub_one_lower_entry _ (hbound_pos hR1 (by simp)) hB i j
  · exact norm_sub_one_upper_entry _ (hbound_neg hR7 (by simp)) hB i j
  · exact norm_sub_one_lower_entry _ (hbound_pos hR8 (by simp)) hB i j
  · exact norm_sub_one_upper_entry _ (hbound_neg hR6 (by simp)) hB i j
  · exact norm_sub_one_upper_entry _ (hbound_neg hR7 (by simp)) hB i j
  · exact norm_sub_one_lower_entry _ (hbound_pos hR3 (by simp)) hB i j
  · exact norm_sub_one_upper_entry _ (hbound_neg hR4 (by simp)) hB i j
  · exact norm_sub_one_lower_entry _ (hbound_pos hR8 (by simp)) hB i j

/-- Uniform exponential decay of `jumpJ2Repaired - 1` across BOTH
$\Sigma_+^{(2)} \setminus U_{\lambda_0}$ (`k.val < 4`, `ε < ‖lam - (lam0 : ℂ)‖`) and
$\Sigma_-^{(2)} \setminus U_{-\lambda_0}$ (`4 ≤ k.val`, `ε < ‖lam + (lam0 : ℂ)‖`), giving the
uniform bound $M e^{-16 t \varepsilon^2 \lambda_0}$ (`Proposition 6.1`, `HDE.tex:1035–1044`). -/
theorem prop6_1_uniform_exp_decay {R1 R3 R4 R6 R7 R8 : ℂ → ℂ} {lam0 t ε M : ℝ}
    (hlam0 : 0 < lam0) (ht : 0 < t) (hε : 0 < ε) {k : Fin 8} {lam : ℂ}
    (hlam : lam ∈ sigmaContour k lam0)
    (hout : if k.val < 4 then ε < ‖lam - (lam0 : ℂ)‖ else ε < ‖lam + (lam0 : ℂ)‖)
    (hM : 0 ≤ M) (hR1 : ‖R1 lam‖ ≤ M) (hR3 : ‖R3 lam‖ ≤ M) (hR4 : ‖R4 lam‖ ≤ M)
    (hR6 : ‖R6 lam‖ ≤ M) (hR7 : ‖R7 lam‖ ≤ M) (hR8 : ‖R8 lam‖ ≤ M) (i j : Fin 2) :
    ‖(jumpJ2Repaired R1 R3 R4 R6 R7 R8 k lam0 t lam - 1) i j‖ ≤
      M * Real.exp (-16 * t * ε ^ 2 * lam0) := by
  have hpt := prop6_1_pointwise_decay hlam0 ht hlam hM hR1 hR3 hR4 hR6 hR7 hR8 i j
  obtain ⟨habs, _, hnorm2, _⟩ := sigmaContour_geometry hlam0 hlam
  have hdist_sq : ε ^ 2 < 2 * |lam.im| ^ 2 := by
    rw [← hnorm2]
    split_ifs at hout ⊢
    · exact sq_lt_sq' (by linarith [norm_nonneg (lam - (lam0 : ℂ))]) hout
    · exact sq_lt_sq' (by linarith [norm_nonneg (lam + (lam0 : ℂ))]) hout
  have hmod_ge : 2 * lam0 ≤ 2 * lam0 + |lam.re| := le_add_of_nonneg_right (abs_nonneg _)
  have hexp_le : -16 * t * |(|lam.re| - lam0)| * |lam.im| * (2 * lam0 + |lam.re|) ≤
      -16 * t * ε ^ 2 * lam0 := by
    rw [habs]
    have hmul_pos : 16 * t * ε ^ 2 * lam0 ≤ 16 * t * |lam.im| * |lam.im| * (2 * lam0 + |lam.re|) :=
      calc
        16 * t * ε ^ 2 * lam0 = 8 * t * ε ^ 2 * (2 * lam0) := by ring
        _ ≤ 8 * t * (2 * |lam.im| ^ 2) * (2 * lam0) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hdist_sq.le (by positivity)) (by positivity)
        _ ≤ 8 * t * (2 * |lam.im| ^ 2) * (2 * lam0 + |lam.re|) :=
          mul_le_mul_of_nonneg_left hmod_ge (by positivity)
        _ = 16 * t * |lam.im| * |lam.im| * (2 * lam0 + |lam.re|) := by ring
    linarith
  exact le_trans hpt (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hM)

/-- Surviving Proposition 6.1 exponential-decay bounds on $\Sigma_7 \setminus U_{-\lambda_0}$
(`k = 6`, `ε < ‖lam + (lam0 : ℂ)‖`) for the repaired jump matrix `jumpJ2Sigma7Repaired`
(`HDE.tex:871, 1035–1044`). -/
theorem prop6_1_sigma7_exp_decay {R4 : ℂ → ℂ} {lam0 t ε M : ℝ}
    (hlam0 : 0 < lam0) (ht : 0 < t) (hε : 0 < ε) {lam : ℂ}
    (hlam : lam ∈ sigmaContour 6 lam0) (hout : ε < ‖lam + (lam0 : ℂ)‖)
    (hM : 0 ≤ M) (hR4 : ‖R4 lam‖ ≤ M) (i j : Fin 2) :
    ‖(jumpJ2Sigma7Repaired R4 lam0 t lam - 1) i j‖ ≤
        M * Real.exp (-16 * t * (|lam.re| - lam0) * |lam.im| * (2 * lam0 + |lam.re|)) ∧
      ‖(jumpJ2Sigma7Repaired R4 lam0 t lam - 1) i j‖ ≤
        M * Real.exp (-16 * t * ε ^ 2 * lam0) := by
  have hzero : ‖(0 : ℂ)‖ ≤ M := by simpa using hM
  have houter := prop6_1_outer_abs_re_sub hlam0 (k := 6) (by simp) hlam
  have hpt := prop6_1_pointwise_decay (R1 := fun _ ↦ 0) (R3 := fun _ ↦ 0) (R4 := R4)
    (R6 := fun _ ↦ 0) (R7 := fun _ ↦ 0) (R8 := fun _ ↦ 0)
    hlam0 ht hlam hM hzero hzero hR4 hzero hzero hzero i j
  have hunif := prop6_1_uniform_exp_decay (R1 := fun _ ↦ 0) (R3 := fun _ ↦ 0) (R4 := R4)
    (R6 := fun _ ↦ 0) (R7 := fun _ ↦ 0) (R8 := fun _ ↦ 0)
    hlam0 ht hε hlam (by simpa using hout) hM hzero hzero hR4 hzero hzero hzero i j
  refine ⟨?_, ?_⟩
  · simpa [jumpJ2Repaired_six, houter] using hpt
  · simpa [jumpJ2Repaired_six] using hunif

/-! ### Sign discrepancy diagnostic and exponent remark on $\Sigma_7$ -/

/-- Local sign-discrepancy diagnostic between Eq. (5.16) (`HDE.tex:918`) and `HDE.tex:871`:
the literal expression `jumpJ2Sigma7` (written with $+2 i t \theta$ in (5.16) rather than $-2 i t
\theta$ as in $\mathcal{R}^{(2)}$ on $\Omega_4$ at `HDE.tex:871`) grows without bound along
$\Sigma_7 \setminus U_{-\lambda_0}$ whenever $t > 0$ and $r(-\lambda_0) \ne 0$. (This diagnoses
the typographical sign in (5.16); Proposition 6.1 holds with `jumpJ2Sigma7Repaired`.) -/
theorem jumpJ2Sigma7_literal_unbounded {lam0 t ε : ℝ} (hlam0 : 0 < lam0) (ht : 0 < t)
    (hε : 0 < ε) {r_neg_lam0 T0_neg : ℂ} (hr_ne : r_neg_lam0 ≠ 0) (hT0_unit : ‖T0_neg‖ = 1)
    {R4 : ℂ → ℂ} (S₀ : ℝ)
    (hR4_ray : ∀ s ≥ S₀, R4 (sigma7Point lam0 s) = starRingEnd ℂ r_neg_lam0 * T0_neg ^ 2) :
    ∀ B : ℝ, ∃ s > 0,
      sigma7Point lam0 s ∈ sigmaContour 6 lam0 ∧
      ε < ‖sigma7Point lam0 s + (lam0 : ℂ)‖ ∧
      B < ‖(jumpJ2Sigma7 R4 lam0 t (sigma7Point lam0 s) - 1) 0 1‖ := by
  intro B
  have hr_pos : 0 < ‖r_neg_lam0‖ := norm_pos_iff.mpr hr_ne
  let target : ℝ := Real.log (max (B / ‖r_neg_lam0‖) 1 + 1)
  let s : ℝ := max (max S₀ ε) (max 1 (target / (16 * t * (3 * lam0))))
  have hs_ge1 : 1 ≤ s := le_trans (le_max_left 1 _) (le_max_right _ _)
  have hs_pos : 0 < s := lt_of_lt_of_le one_pos hs_ge1
  have hs_ge_S₀ : S₀ ≤ s := le_trans (le_max_left S₀ ε) (le_max_left _ _)
  have hs_ge_ε : ε ≤ s := le_trans (le_max_right S₀ ε) (le_max_left _ _)
  refine ⟨s, hs_pos, sigma7Point_mem_sigmaContour hlam0 hs_pos, ?_, ?_⟩
  · have hshift : sigma7Point lam0 s + (lam0 : ℂ) = (-(s : ℝ) : ℂ) + (-(s : ℝ)) * I := by
      apply Complex.ext <;> simp [sigma7Point_re, sigma7Point_im]
    rw [hshift]
    have hnsq : Complex.normSq ((-(s : ℝ) : ℂ) + (-(s : ℝ)) * I) = 2 * s ^ 2 := by
      simp [Complex.normSq_apply]
      ring
    have hnorm_sq : ‖((-(s : ℝ) : ℂ) + (-(s : ℝ)) * I)‖ ^ 2 = 2 * s ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, hnsq]
    have hgt : ε ^ 2 < ‖((-(s : ℝ) : ℂ) + (-(s : ℝ)) * I)‖ ^ 2 := by
      nlinarith [hs_pos, hs_ge_ε, hε]
    nlinarith [norm_nonneg ((-(s : ℝ) : ℂ) + (-(s : ℝ)) * I), hε]
  · have hentry : (jumpJ2Sigma7 R4 lam0 t (sigma7Point lam0 s) - 1) 0 1 =
        -R4 (sigma7Point lam0 s) *
          Complex.exp (2 * I * (t : ℂ) * phaseTheta lam0 (sigma7Point lam0 s)) := by
      rw [Matrix.sub_apply, jumpJ2Sigma7_zero_one, Matrix.one_apply_ne (by decide), sub_zero]
    rw [hentry, norm_mul, norm_neg, hR4_ray s hs_ge_S₀, norm_mul, Complex.norm_conj,
      norm_pow, hT0_unit, one_pow, mul_one, Complex.norm_exp,
      re_two_I_mul_t_phaseTheta_sigma7]
    have hs_ge_t : target / (16 * t * (3 * lam0)) ≤ s :=
      le_trans (le_max_right 1 _) (le_max_right _ _)
    have hexp_arg : target ≤ 16 * t * s ^ 2 * (s + 3 * lam0) := by
      have h1 : target ≤ 16 * t * (3 * lam0) * s := by
        have hpos_den : 0 < 16 * t * (3 * lam0) := by positivity
        linarith [(div_le_iff₀ hpos_den).mp hs_ge_t]
      have hprod : 3 * lam0 * s ≤ s ^ 2 * (s + 3 * lam0) := by
        have hstep1 : 3 * lam0 * s ≤ (3 * lam0) * s ^ 2 :=
          mul_le_mul_of_nonneg_left (by nlinarith [hs_ge1]) (by positivity)
        have hstep2 : (3 * lam0) * s ^ 2 ≤ s ^ 2 * (s + 3 * lam0) := by
          nlinarith [sq_nonneg s, hs_pos]
        exact le_trans hstep1 hstep2
      have h16t : 0 ≤ 16 * t := by positivity
      have h2 : 16 * t * (3 * lam0) * s ≤ 16 * t * s ^ 2 * (s + 3 * lam0) := by
        calc
          16 * t * (3 * lam0) * s = (16 * t) * (3 * lam0 * s) := by ring
          _ ≤ (16 * t) * (s ^ 2 * (s + 3 * lam0)) := mul_le_mul_of_nonneg_left hprod h16t
          _ = 16 * t * s ^ 2 * (s + 3 * lam0) := by ring
      exact le_trans h1 h2
    have hexp_ge : max (B / ‖r_neg_lam0‖) 1 + 1 ≤
        Real.exp (16 * t * s ^ 2 * (s + 3 * lam0)) := by
      have hpos_m : 0 < max (B / ‖r_neg_lam0‖) 1 + 1 := by
        linarith [le_max_right (B / ‖r_neg_lam0‖) 1]
      calc
        max (B / ‖r_neg_lam0‖) 1 + 1 = Real.exp target := (Real.exp_log hpos_m).symm
        _ ≤ Real.exp (16 * t * s ^ 2 * (s + 3 * lam0)) := Real.exp_le_exp.mpr hexp_arg
    have hdiv_lt : B / ‖r_neg_lam0‖ < Real.exp (16 * t * s ^ 2 * (s + 3 * lam0)) := by
      linarith [le_max_left (B / ‖r_neg_lam0‖) 1, hexp_ge]
    linarith [(div_lt_iff₀ hr_pos).mp hdiv_lt]

/-- On $\Sigma_7$ (`s > 0`, `lam0 > 0`, `t > 0`), the printed (6.6) exponent
$-16 t (|p| + \lambda_0) |q| (2\lambda_0 + |p|)$ yields a strictly smaller bound than the exact
contour exponent $-16 t (|p| - \lambda_0) |q| (2\lambda_0 + |p|)$, showing why the true pointwise
exponent across $\Sigma_1, \dots, \Sigma_8$ uses $||p| - \lambda_0|$ rather than $|p| + \lambda_0$.
-/
theorem prop6_1_exponent_note_sigma7 {lam0 t s : ℝ}
    (hlam0 : 0 < lam0) (ht : 0 < t) (hs : 0 < s) :
    Real.exp (-16 * t * (|(sigma7Point lam0 s).re| + lam0) *
        |(sigma7Point lam0 s).im| * (2 * lam0 + |(sigma7Point lam0 s).re|)) <
      Real.exp (-16 * t * (|(sigma7Point lam0 s).re| - lam0) *
        |(sigma7Point lam0 s).im| * (2 * lam0 + |(sigma7Point lam0 s).re|)) := by
  have hre_neg : (sigma7Point lam0 s).re < 0 := by simp; linarith
  rw [abs_of_neg hre_neg, sigma7Point_re, sigma7Point_im, abs_neg, abs_of_pos hs]
  refine Real.exp_lt_exp.mpr ?_
  have hpos : 0 < 16 * t * s * (2 * lam0 + (lam0 + s)) := by positivity
  nlinarith

end Papers.arxiv_2103_10053
