module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yadong Zheng, "Liouville theorems to system
   of elliptic differential inequalities on the Heisenberg group", arXiv:2106.01724,
   https://arxiv.org/abs/2106.01724. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_01724.HalfSpaceCounterexampleTools
public import Papers.arxiv_2106_01724.HalfSpaceLiouville
public import Papers.arxiv_2106_01724.WholeSpaceRadialLiouville

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Non-Vacuity Witnesses, Supercritical Sharpness, and Errata Counterexamples

This module provides concrete, non-degenerate mathematical witnesses and formal counterexamples on
`HeisenbergGroupN N` verifying:

1. **Joint hypothesis consistency (non-vacuity)** for Theorem 1.1 (`\label{thm1}`), Theorem 1.2
   (`\label{thm2}`), Theorem 1.3 (`\label{thm3}`), and Remark 1.4 on nonempty domains of
   `HeisenbergGroupN 1` ($Q = 4$) with nontrivial admissible test functions (`stdBumpTest 1`).
2. **Supercritical sharpness ($Q > \Lambda$)**: on `HeisenbergGroupN 2` ($Q = 6$), the smooth
   strictly positive profile $u(\eta) = v(\eta) = (1 + \|x\|^2 + \|y\|^2)^{-1/2} > 0$ satisfies
   $\Delta_{\mathrm{H}} u(\eta) + |\eta|_{\mathrm{H}}^0 |v(\eta)|^5 \le 0$ pointwise everywhere
   for $(p, q, m_1, m_2, \gamma_1, \gamma_2) = (5, 5, 1, 1, 0, 0)$, where $\Lambda = 5/2 < 6 = Q$.
3. **Sign-definiteness counterexamples (`README.md#formalization-notes` §1)**:
   - `lemma22_sign_definiteness_counterexample`: omitting nonnegativity $u, v \ge 0$ in Lemma 2.2
     (`\eqref{es-3}`–`\eqref{es-4}`) falsifies the pointwise upper bound on half-spaces.
   - `theorem1_2_sign_changing_counterexample` and
     `not_liouville_firstCoordHalfSpace_without_nonneg`:
     on $\Omega_2 = \{x_1 > 0\} \subset \mathbf{H}_1$ ($Q = 4$), $(u, v) = (-(x_1 + 1)^{-8},
     -(x_1 + 1)^{-8}) < 0$ is a genuine nontrivial weak solution (`IsWeakSolution`) for
     $m_1 = m_2 = 1$, $p = q = 5/4$, $\gamma_1 = \gamma_2 = 0 > -1$ where $\alpha = 5$,
     $\Lambda = 10$, and $Q = 4 \le 5 = \Lambda - \alpha$, refuting literal sign-changing
     Theorem 1.2 (`\label{thm2}`).
   - `theorem1_3_sign_changing_counterexample` and `not_liouville_verticalHalfSpace_without_nonneg`:
     on $\Omega_3 = \{\tau > 0\} \subset \mathbf{H}_2$ ($Q = 6$),
     $u = v = -(\tau + 1 + (1 + \|x\|^2 + \|y\|^2)^{-1/2})^{-20} < 0$ is a genuine nontrivial weak
     solution (`IsWeakSolution`) for $m_1 = m_2 = 1$, $p = q = 9/8$, $\gamma_1 = \gamma_2 = 1 > 0$
     where $\alpha = 9$, $\Lambda = 26$, and $Q = 6 \le 8 = \Lambda - 2\alpha$, refuting literal
     sign-changing Theorem 1.3 (`\label{thm3}`).
4. **Cesàro dyadic geometric-series counterexample (`README.md#formalization-notes` §2)**:
   `cesaroDyadic_sum_bound_counterexample` exhibits valid Theorem 1.1 parameters on $\mathbf{H}_1$
   ($Q = 4 \le 6 = \Lambda$) for which $\beta_2 = (1 - \lambda_2)\gamma_2 - 2\lambda_2 + Q = 1 > 0$
   and the geometric sum bound $\sum_{k=n+1}^{2n} 2^{k\beta_2} \lesssim n \cdot 2^{n\beta_2}$ in
   `\eqref{1-16}` (`main.tex:656–658`) fails.

## Main declarations

- `witness_theorem1_joint_hypotheses`, `witness_theorem2_joint_hypotheses`,
  `witness_theorem3_joint_hypotheses`: non-vacuity witnesses for Theorems 1.1–1.3.
- `supercriticalProfile`, `subLaplacian_supercriticalProfile`,
  `subLaplacian_supercriticalProfile_two_le`: supercritical sharpness on `HeisenbergGroupN 2`.
- `lemma22_sign_definiteness_counterexample`: Lemma 2.2 half-space sign-definiteness counterexample.
- `theorem1_2_sign_changing_counterexample`, `not_liouville_firstCoordHalfSpace_without_nonneg`:
  formal `IsWeakSolution` refutation of sign-changing Theorem 1.2.
- `theorem1_3_sign_changing_counterexample`, `not_liouville_verticalHalfSpace_without_nonneg`:
  formal `IsWeakSolution` refutation of sign-changing Theorem 1.3.
- `cesaroDyadic_sum_bound_counterexample`: formal refutation of `\eqref{1-16}` under $Q \le \Lambda$
  alone without $\beta_1, \beta_2 \le 0$.

## Source correspondence

* `main.tex` (`arXiv:2106.01724`):
  * Section 1 (`\label{thm1}`, `\label{thm2}`, `\label{thm3}`, Remark 1.4): non-vacuity,
    supercritical sharpness, and half-space sign-changing counterexamples.
  * Section 2, Lemma 2.2 (`\eqref{es-3}`–`\eqref{es-5}`):
    `lemma22_sign_definiteness_counterexample`.
  * Section 3, third proof (`\eqref{1-16}`, lines 656–658):
    `cesaroDyadic_sum_bound_counterexample`.

## Formalization Notes

* Section 1 (`\label{thm2}`, `\label{thm3}`, lines 188–202) and Section 2, Lemma 2.2
  (`\eqref{es-3}`–`\eqref{es-5}`, lines 343–395): formalized by
  `lemma22_sign_definiteness_counterexample`, `theorem1_2_sign_changing_counterexample`,
  `not_liouville_firstCoordHalfSpace_without_nonneg`, `theorem1_3_sign_changing_counterexample`,
  and `not_liouville_verticalHalfSpace_without_nonneg`.
* Section 3 (`\eqref{1-16}`, lines 656–658): formalized by `cesaroDyadic_sum_bound_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2106_01724

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Joint Intended-Domain Non-Vacuity Witnesses (Theorems 1.1–1.3, Remark 1.4) -/

section NonVacuityWitnesses

/-- Concrete intended-domain non-vacuity witness for Theorem 1.1 (`\label{thm1}`) on
`HeisenbergGroupN 1` ($Q = 4$) with $(p, q, m_1, m_2, \gamma_1, \gamma_2) = (2, 2, 1, 1, 2, 2)$,
where $\Lambda = 6 \ge 4 = Q$ and `stdBumpTest 1` is a nontrivial admissible test function. -/
theorem witness_theorem1_joint_hypotheses :
    homDim 1 = 4 ∧
      (0 : ℝ) < 1 ∧ (1 : ℝ) < 2 ∧ (-2 : ℝ) < 2 ∧
      homDim 1 ≤ criticalExp 2 2 1 1 2 2 ∧
      IsWeakSolution (wholeDomain 1) 2 2 1 1 2 2 0 0 ∧
      IsAdmissibleTest (wholeDomain 1) (stdBumpTest 1) ∧
      stdBumpTest 1 1 = 1 := by
  have hQ : homDim 1 = 4 := by rw [homDim_def]; norm_num
  have hlam1 : conjugateExp1 2 1 = 2 := by rw [conjugateExp1_def]; norm_num
  have hlam2 : conjugateExp2 2 1 = 2 := by rw [conjugateExp2_def]; norm_num
  have hcrit : criticalExp 2 2 1 1 2 2 = 6 := by rw [criticalExp_def]; norm_num
  refine ⟨hQ, zero_lt_one, one_lt_two, by norm_num, ?_,
    isWeakSolution_zero (wholeDomain 1) zero_lt_two zero_lt_two 1 1 2 2,
    isAdmissibleTest_stdBumpTest 1, stdBumpTest_apply_one 1⟩
  linarith

/-- Concrete intended-domain non-vacuity witness for Theorem 1.2 (`\label{thm2}`) and Remark 1.4
on the nonempty horizontal half-space $\Omega_2 = \{x_1 > 0\} \subset \mathbf{H}_1$ ($Q = 4$)
with $(p, q, m_1, m_2, \gamma_1, \gamma_2) = (2, 2, 1, 1, 2, 2)$, where $\alpha = 2$,
$\Lambda = 6$, and $Q = 4 \le 4 = \Lambda - \alpha$. -/
theorem witness_theorem2_joint_hypotheses :
    (⟨EuclideanSpace.single 0 1, 0, 0⟩ : HeisenbergGroupN 1) ∈ firstCoordHalfSpace 1 le_rfl ∧
      (0 : ℝ) < 1 ∧ (1 : ℝ) < 2 ∧ (-1 : ℝ) < 2 ∧
      homDim 1 ≤ criticalExp 2 2 1 1 2 2 - weightExp 2 2 1 1 ∧
      IsWeakSolution (firstCoordHalfSpace 1 le_rfl) 2 2 1 1 2 2 0 0 := by
  have hmem : (⟨EuclideanSpace.single 0 1, 0, 0⟩ : HeisenbergGroupN 1) ∈
      firstCoordHalfSpace 1 le_rfl := by
    simp [firstCoordHalfSpace_def]
  have hQ : homDim 1 = 4 := by rw [homDim_def]; norm_num
  have hα : weightExp 2 2 1 1 = 2 := by
    rw [weightExp_def, conjugateExp1_def, conjugateExp2_def]; norm_num
  have hcrit : criticalExp 2 2 1 1 2 2 = 6 := by rw [criticalExp_def]; norm_num
  refine ⟨hmem, zero_lt_one, one_lt_two, by norm_num, ?_,
    isWeakSolution_zero (firstCoordHalfSpace 1 le_rfl) zero_lt_two zero_lt_two 1 1 2 2⟩
  linarith

/-- Concrete intended-domain non-vacuity witness for Theorem 1.3 (`\label{thm3}`) and Remark 1.4
on the nonempty vertical half-space $\Omega_3 = \{\tau > 0\} \subset \mathbf{H}_1$ ($Q = 4$)
with $(p, q, m_1, m_2, \gamma_1, \gamma_2) = (2, 2, 1, 1, 4, 4)$, where $\alpha = 2$,
$\Lambda = 8$, and $Q = 4 \le 4 = \Lambda - 2\alpha$. -/
theorem witness_theorem3_joint_hypotheses :
    (⟨0, 0, 1⟩ : HeisenbergGroupN 1) ∈ verticalHalfSpace 1 ∧
      (0 : ℝ) < 1 ∧ (1 : ℝ) < 2 ∧ (0 : ℝ) < 4 ∧
      homDim 1 ≤ criticalExp 2 2 1 1 4 4 - 2 * weightExp 2 2 1 1 ∧
      IsWeakSolution (verticalHalfSpace 1) 2 2 1 1 4 4 0 0 := by
  have hmem : (⟨0, 0, 1⟩ : HeisenbergGroupN 1) ∈ verticalHalfSpace 1 := by
    simp [verticalHalfSpace_def]
  have hQ : homDim 1 = 4 := by rw [homDim_def]; norm_num
  have hα : weightExp 2 2 1 1 = 2 := by
    rw [weightExp_def, conjugateExp1_def, conjugateExp2_def]; norm_num
  have hcrit : criticalExp 2 2 1 1 4 4 = 8 := by rw [criticalExp_def]; norm_num
  refine ⟨hmem, zero_lt_one, one_lt_two, by norm_num, ?_,
    isWeakSolution_zero (verticalHalfSpace 1) zero_lt_two zero_lt_two 1 1 4 4⟩
  linarith

end NonVacuityWitnesses

/-! ### 2. Supercritical Sharpness Witness ($Q > \Lambda$) on `HeisenbergGroupN 2` -/

section SupercriticalSharpness

private abbrev ProdSpace (N : ℕ) := EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) × ℝ

/-- Strictly positive radial-horizontal profile
$u(x, y, \tau) = (1 + \|x\|^2 + \|y\|^2)^{-1/2}$ on `HeisenbergGroupN N`. -/
noncomputable def supercriticalProfile (N : ℕ) (η : HeisenbergGroupN N) : ℝ :=
  (1 + ‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) ^ (-(1 / 2 : ℝ))

/-- `supercriticalProfile N` is strictly positive everywhere on `HeisenbergGroupN N`. -/
theorem supercriticalProfile_pos (N : ℕ) (η : HeisenbergGroupN N) :
    0 < supercriticalProfile N η := by
  dsimp only [supercriticalProfile]
  exact Real.rpow_pos_of_pos (by positivity) _

/-- `supercriticalProfile N` is $C^\infty$ in global coordinates on `HeisenbergGroupN N`. -/
theorem contDiff_supercriticalProfile (N : ℕ) :
    ContDiff ℝ ⊤ (supercriticalProfile N ∘ HeisenbergGroupN.equivProd.symm) := by
  have hrad : ContDiff ℝ ⊤ (fun p : ProdSpace N ↦ 1 + ‖p.1‖ ^ 2 + ‖p.2.1‖ ^ 2) := by
    have hx : ContDiff ℝ ⊤ (fun p : ProdSpace N ↦ ‖p.1‖ ^ 2) := contDiff_fst.norm_sq ℝ
    have hy : ContDiff ℝ ⊤ (fun p : ProdSpace N ↦ ‖p.2.1‖ ^ 2) :=
      (contDiff_fst.comp contDiff_snd).norm_sq ℝ
    exact (contDiff_const.add hx).add hy
  have hpos : ∀ p : ProdSpace N, 1 + ‖p.1‖ ^ 2 + ‖p.2.1‖ ^ 2 ≠ 0 := fun p ↦ by positivity
  have hcomp : (supercriticalProfile N ∘ HeisenbergGroupN.equivProd.symm) =
      fun p : ProdSpace N ↦ (1 + ‖p.1‖ ^ 2 + ‖p.2.1‖ ^ 2) ^ (-(1 / 2 : ℝ)) := rfl
  rw [hcomp]
  exact hrad.rpow contDiff_const hpos

private theorem leftFieldX_supercriticalProfile (N : ℕ) (j : Fin N) (η : HeisenbergGroupN N) :
    HeisenbergGroupN.leftFieldX j (supercriticalProfile N) η =
      -η.x j * (1 + ‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) ^ (-(3 / 2 : ℝ)) := by
  rw [HeisenbergGroupN.leftFieldX_def]
  have hnorm_curve : ∀ s : ℝ,
      ‖η.x + s • EuclideanSpace.single j (1 : ℝ)‖ ^ 2 =
        ‖η.x‖ ^ 2 + 2 * η.x j * s + s ^ 2 := fun s ↦ by
    rw [norm_add_sq_real, real_inner_smul_right, EuclideanSpace.inner_single_right,
      norm_smul, Real.norm_eq_abs]
    simp only [PiLp.norm_single, Real.norm_eq_abs, abs_one, mul_one, sq_abs,
      starRingEnd_apply, star_trivial]
    ring
  have hfun : (fun s : ℝ ↦ supercriticalProfile N (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩)) =
      fun s : ℝ ↦ (1 + ‖η.x‖ ^ 2 + ‖η.y‖ ^ 2 + 2 * η.x j * s + s ^ 2) ^ (-(1 / 2 : ℝ)) := by
    ext s
    simp only [supercriticalProfile, HeisenbergGroupN.mul_x, HeisenbergGroupN.mul_y, add_zero,
      hnorm_curve]
    ring_nf
  rw [hfun]
  have hbase : HasDerivAt
      (fun s : ℝ ↦ 1 + ‖η.x‖ ^ 2 + ‖η.y‖ ^ 2 + 2 * η.x j * s + s ^ 2)
      (2 * η.x j) 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 2 * η.x j * s) (2 * η.x j) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * η.x j)
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ))
    have h12 := (h1.const_add (1 + ‖η.x‖ ^ 2 + ‖η.y‖ ^ 2)).fun_add h2
    rwa [add_zero] at h12
  have hb0 : 1 + ‖η.x‖ ^ 2 + ‖η.y‖ ^ 2 + 2 * η.x j * (0 : ℝ) + (0 : ℝ) ^ 2 ≠ 0 := by
    simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  have hder := (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hb0)).comp (0 : ℝ) hbase
  refine hder.deriv.trans ?_
  simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  have hexp : -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
  rw [hexp]
  ring

private theorem leftFieldY_supercriticalProfile (N : ℕ) (j : Fin N) (η : HeisenbergGroupN N) :
    HeisenbergGroupN.leftFieldY j (supercriticalProfile N) η =
      -η.y j * (1 + ‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) ^ (-(3 / 2 : ℝ)) := by
  rw [HeisenbergGroupN.leftFieldY_def]
  have hnorm_curve : ∀ s : ℝ,
      ‖η.y + s • EuclideanSpace.single j (1 : ℝ)‖ ^ 2 =
        ‖η.y‖ ^ 2 + 2 * η.y j * s + s ^ 2 := fun s ↦ by
    rw [norm_add_sq_real, real_inner_smul_right, EuclideanSpace.inner_single_right,
      norm_smul, Real.norm_eq_abs]
    simp only [PiLp.norm_single, Real.norm_eq_abs, abs_one, mul_one, sq_abs,
      starRingEnd_apply, star_trivial]
    ring
  have hfun : (fun s : ℝ ↦ supercriticalProfile N (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩)) =
      fun s : ℝ ↦ (1 + ‖η.x‖ ^ 2 + ‖η.y‖ ^ 2 + 2 * η.y j * s + s ^ 2) ^ (-(1 / 2 : ℝ)) := by
    ext s
    simp only [supercriticalProfile, HeisenbergGroupN.mul_x, HeisenbergGroupN.mul_y, add_zero,
      hnorm_curve]
    ring_nf
  rw [hfun]
  have hbase : HasDerivAt
      (fun s : ℝ ↦ 1 + ‖η.x‖ ^ 2 + ‖η.y‖ ^ 2 + 2 * η.y j * s + s ^ 2)
      (2 * η.y j) 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 2 * η.y j * s) (2 * η.y j) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * η.y j)
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ))
    have h12 := (h1.const_add (1 + ‖η.x‖ ^ 2 + ‖η.y‖ ^ 2)).fun_add h2
    rwa [add_zero] at h12
  have hb0 : 1 + ‖η.x‖ ^ 2 + ‖η.y‖ ^ 2 + 2 * η.y j * (0 : ℝ) + (0 : ℝ) ^ 2 ≠ 0 := by
    simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  have hder := (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hb0)).comp (0 : ℝ) hbase
  refine hder.deriv.trans ?_
  simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  have hexp : -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
  rw [hexp]
  ring

/-- Exact sub-Laplacian formula for `supercriticalProfile N`:
$$\Delta_{\mathrm{H}} u(\eta) = \bigl((3 - 2N)(\|x\|^2 + \|y\|^2) - 2N\bigr)
  (1 + \|x\|^2 + \|y\|^2)^{-5/2}.$$ -/
theorem subLaplacian_supercriticalProfile (N : ℕ) (η : HeisenbergGroupN N) :
    HeisenbergGroupN.subLaplacian (supercriticalProfile N) η =
      ((3 - 2 * (N : ℝ)) * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) - 2 * (N : ℝ)) *
        (1 + ‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) ^ (-(5 / 2 : ℝ)) := by
  let S : ℝ := 1 + ‖η.x‖ ^ 2 + ‖η.y‖ ^ 2
  have hS_pos : 0 < S := by dsimp only [S]; positivity
  have hXX : ∀ j : Fin N,
      HeisenbergGroupN.leftFieldX j (HeisenbergGroupN.leftFieldX j (supercriticalProfile N)) η =
        (-(1 + ‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) + 3 * η.x j ^ 2) * S ^ (-(5 / 2 : ℝ)) := fun j ↦ by
    rw [HeisenbergGroupN.leftFieldX_def]
    have hnorm_curve : ∀ s : ℝ,
        ‖η.x + s • EuclideanSpace.single j (1 : ℝ)‖ ^ 2 =
          ‖η.x‖ ^ 2 + 2 * η.x j * s + s ^ 2 := fun s ↦ by
      rw [norm_add_sq_real, real_inner_smul_right, EuclideanSpace.inner_single_right,
        norm_smul, Real.norm_eq_abs]
      simp only [PiLp.norm_single, Real.norm_eq_abs, abs_one, mul_one, sq_abs,
        starRingEnd_apply, star_trivial]
      ring
    have hfun : (fun s : ℝ ↦
        HeisenbergGroupN.leftFieldX j (supercriticalProfile N)
          (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩)) =
        fun s : ℝ ↦ (-(η.x j + s)) * (S + 2 * η.x j * s + s ^ 2) ^ (-(3 / 2 : ℝ)) := by
      ext s
      rw [leftFieldX_supercriticalProfile]
      simp only [HeisenbergGroupN.mul_x, HeisenbergGroupN.mul_y, add_zero, PiLp.add_apply,
        PiLp.smul_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul, mul_one, hnorm_curve, S]
      ring_nf
    rw [hfun]
    have hlin : HasDerivAt (fun s : ℝ ↦ -(η.x j + s)) (-1) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add (η.x j)).neg
    have hbase : HasDerivAt (fun s : ℝ ↦ S + 2 * η.x j * s + s ^ 2) (2 * η.x j) 0 := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 2 * η.x j * s) (2 * η.x j) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * η.x j)
      have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) 0 0 := by
        simpa using (hasDerivAt_pow 2 (0 : ℝ))
      have h12 := (h1.const_add S).fun_add h2
      rwa [add_zero] at h12
    have hb0 : S + 2 * η.x j * (0 : ℝ) + (0 : ℝ) ^ 2 ≠ 0 := by
      simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact hS_pos.ne'
    have hpow := (Real.hasDerivAt_rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hb0)).comp (0 : ℝ) hbase
    have hprod := hlin.mul hpow
    refine hprod.deriv.trans ?_
    simp only [Function.comp_apply, add_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    have hexp1 : -(3 / 2 : ℝ) = 1 + -(5 / 2 : ℝ) := by norm_num
    have hexp2 : -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) := by norm_num
    rw [hexp2]
    calc (-1 : ℝ) * S ^ (-(3 / 2 : ℝ)) + -η.x j * (-(3 / 2 : ℝ) * S ^ (-(5 / 2 : ℝ)) * (2 * η.x j))
        = (-1 : ℝ) * (S * S ^ (-(5 / 2 : ℝ))) +
            -η.x j * (-(3 / 2 : ℝ) * S ^ (-(5 / 2 : ℝ)) * (2 * η.x j)) := by
          rw [hexp1, Real.rpow_add hS_pos, Real.rpow_one]
      _ = (-S + 3 * η.x j ^ 2) * S ^ (-(5 / 2 : ℝ)) := by ring
  have hYY : ∀ j : Fin N,
      HeisenbergGroupN.leftFieldY j (HeisenbergGroupN.leftFieldY j (supercriticalProfile N)) η =
        (-(1 + ‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) + 3 * η.y j ^ 2) * S ^ (-(5 / 2 : ℝ)) := fun j ↦ by
    rw [HeisenbergGroupN.leftFieldY_def]
    have hnorm_curve : ∀ s : ℝ,
        ‖η.y + s • EuclideanSpace.single j (1 : ℝ)‖ ^ 2 =
          ‖η.y‖ ^ 2 + 2 * η.y j * s + s ^ 2 := fun s ↦ by
      rw [norm_add_sq_real, real_inner_smul_right, EuclideanSpace.inner_single_right,
        norm_smul, Real.norm_eq_abs]
      simp only [PiLp.norm_single, Real.norm_eq_abs, abs_one, mul_one, sq_abs,
        starRingEnd_apply, star_trivial]
      ring
    have hfun : (fun s : ℝ ↦
        HeisenbergGroupN.leftFieldY j (supercriticalProfile N)
          (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩)) =
        fun s : ℝ ↦ (-(η.y j + s)) * (S + 2 * η.y j * s + s ^ 2) ^ (-(3 / 2 : ℝ)) := by
      ext s
      rw [leftFieldY_supercriticalProfile]
      simp only [HeisenbergGroupN.mul_x, HeisenbergGroupN.mul_y, add_zero, PiLp.add_apply,
        PiLp.smul_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul, mul_one, hnorm_curve, S]
      ring_nf
    rw [hfun]
    have hlin : HasDerivAt (fun s : ℝ ↦ -(η.y j + s)) (-1) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add (η.y j)).neg
    have hbase : HasDerivAt (fun s : ℝ ↦ S + 2 * η.y j * s + s ^ 2) (2 * η.y j) 0 := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 2 * η.y j * s) (2 * η.y j) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * η.y j)
      have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) 0 0 := by
        simpa using (hasDerivAt_pow 2 (0 : ℝ))
      have h12 := (h1.const_add S).fun_add h2
      rwa [add_zero] at h12
    have hb0 : S + 2 * η.y j * (0 : ℝ) + (0 : ℝ) ^ 2 ≠ 0 := by
      simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact hS_pos.ne'
    have hpow := (Real.hasDerivAt_rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hb0)).comp (0 : ℝ) hbase
    have hprod := hlin.mul hpow
    refine hprod.deriv.trans ?_
    simp only [Function.comp_apply, add_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    have hexp1 : -(3 / 2 : ℝ) = 1 + -(5 / 2 : ℝ) := by norm_num
    have hexp2 : -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) := by norm_num
    rw [hexp2]
    calc (-1 : ℝ) * S ^ (-(3 / 2 : ℝ)) + -η.y j * (-(3 / 2 : ℝ) * S ^ (-(5 / 2 : ℝ)) * (2 * η.y j))
        = (-1 : ℝ) * (S * S ^ (-(5 / 2 : ℝ))) +
            -η.y j * (-(3 / 2 : ℝ) * S ^ (-(5 / 2 : ℝ)) * (2 * η.y j)) := by
          rw [hexp1, Real.rpow_add hS_pos, Real.rpow_one]
      _ = (-S + 3 * η.y j ^ 2) * S ^ (-(5 / 2 : ℝ)) := by ring
  have hx_sq : ‖η.x‖ ^ 2 = ∑ j : Fin N, η.x j ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  have hy_sq : ‖η.y‖ ^ 2 = ∑ j : Fin N, η.y j ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  rw [HeisenbergGroupN.subLaplacian_def]
  simp_rw [hXX, hYY, ← add_mul, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  rw [← hx_sq, ← hy_sq]
  dsimp only [S]
  ring

/-- **Supercritical sharpness witness ($Q > \Lambda$)**: on `HeisenbergGroupN 2` ($Q = 6$), with
$(p, q, m_1, m_2, \gamma_1, \gamma_2) = (5, 5, 1, 1, 0, 0)$, we have $\Lambda = 5/2 < 6 = Q$ and the
strictly positive $C^\infty$ pair $u = v = \mathrm{supercriticalProfile}\;2 > 0$ satisfies
$\Delta_{\mathrm{H}} u(\eta) + |\eta|_{\mathrm{H}}^0 |v(\eta)|^5 \le 0$ pointwise everywhere. -/
theorem subLaplacian_supercriticalProfile_two_le (η : HeisenbergGroupN 2) :
    criticalExp 5 5 1 1 0 0 < homDim 2 ∧
      0 < supercriticalProfile 2 η ∧
      HeisenbergGroupN.subLaplacian (supercriticalProfile 2) η +
        HeisenbergGroupN.koranyiNorm η ^ (0 : ℝ) * |supercriticalProfile 2 η| ^ (5 : ℝ) ≤ 0 := by
  have hcrit : criticalExp 5 5 1 1 0 0 = 5 / 2 := by rw [criticalExp_def]; norm_num
  have hQ : homDim 2 = 6 := by rw [homDim_def]; norm_num
  have hpos := supercriticalProfile_pos 2 η
  refine ⟨by linarith, hpos, ?_⟩
  rw [subLaplacian_supercriticalProfile, Real.rpow_zero, one_mul, abs_of_pos hpos]
  dsimp only [supercriticalProfile]
  rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 + ‖η.x‖ ^ 2 + ‖η.y‖ ^ 2)]
  have hexp : -(1 / 2 : ℝ) * 5 = -(5 / 2 : ℝ) := by norm_num
  rw [hexp]
  have hcoef : (3 - 2 * ((2 : ℕ) : ℝ)) * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) - 2 * ((2 : ℕ) : ℝ) + 1 ≤ 0 := by
    norm_num
    nlinarith [sq_nonneg ‖η.x‖, sq_nonneg ‖η.y‖]
  calc ((3 - 2 * ((2 : ℕ) : ℝ)) * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) - 2 * ((2 : ℕ) : ℝ)) *
        (1 + ‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) ^ (-(5 / 2 : ℝ)) +
      (1 + ‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) ^ (-(5 / 2 : ℝ))
      = ((3 - 2 * ((2 : ℕ) : ℝ)) * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) - 2 * ((2 : ℕ) : ℝ) + 1) *
          (1 + ‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) ^ (-(5 / 2 : ℝ)) := by ring
    _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hcoef (Real.rpow_nonneg (by positivity) _)

end SupercriticalSharpness

/-! ### 3. Sign-Definiteness Counterexample for Lemma 2.2 (`\eqref{es-3}`–`\eqref{es-4}`) -/

section SignDefinitenessCounterexample

private theorem deriv_horiz_eq_zero_of_eventuallyEq_const {N : ℕ} {c : ℝ}
    (vx vy : EuclideanSpace ℝ (Fin N)) {f : HeisenbergGroupN N → ℝ} {η : HeisenbergGroupN N}
    (hev : f =ᶠ[𝓝 η] fun _ ↦ c) :
    deriv (fun s : ℝ ↦ f (η * ⟨s • vx, s • vy, 0⟩)) 0 = 0 := by
  have h0 : η * ⟨(0 : ℝ) • vx, (0 : ℝ) • vy, 0⟩ = η := by ext <;> simp
  have hc : Continuous (fun s : ℝ ↦ η * ⟨s • vx, s • vy, 0⟩) := by
    rw [← HeisenbergGroupN.homeomorphProd.comp_continuous_iff]
    have hcomp : HeisenbergGroupN.homeomorphProd ∘ (fun s : ℝ ↦ η * ⟨s • vx, s • vy, 0⟩) =
        fun s ↦ (η.x + s • vx, η.y + s • vy,
          η.τ + 2 * (inner ℝ η.x (s • vy) - inner ℝ (s • vx) η.y)) := by
      ext s <;> simp [Function.comp_apply, HeisenbergGroupN.homeomorphProd_apply]
    rw [hcomp]; fun_prop
  have ht := (hc.continuousAt (x := (0 : ℝ))).tendsto; rw [h0] at ht
  have hev' : (fun s : ℝ ↦ f (η * ⟨s • vx, s • vy, 0⟩)) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ c :=
    ht.eventually hev
  rw [Filter.EventuallyEq.deriv_eq hev']; simp

private theorem horizGradNorm_zero_of_ev_const {N : ℕ} {c : ℝ}
    {f : HeisenbergGroupN N → ℝ} {η : HeisenbergGroupN N} (hev : f =ᶠ[𝓝 η] fun _ ↦ c) :
    horizGradNorm f η = 0 := by
  rw [horizGradNorm_def, horizGradNormSq_def]
  have hsum : ∑ j : Fin N,
      (HeisenbergGroupN.leftFieldX j f η ^ 2 + HeisenbergGroupN.leftFieldY j f η ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hX : HeisenbergGroupN.leftFieldX j f η = 0 := by
      simpa [HeisenbergGroupN.leftFieldX_def] using
        deriv_horiz_eq_zero_of_eventuallyEq_const (EuclideanSpace.single j 1) 0 hev
    have hY : HeisenbergGroupN.leftFieldY j f η = 0 := by
      simpa [HeisenbergGroupN.leftFieldY_def] using
        deriv_horiz_eq_zero_of_eventuallyEq_const 0 (EuclideanSpace.single j 1) hev
    rw [hX, hY]; simp
  rw [hsum, Real.sqrt_zero]

private theorem subLaplacian_zero_of_ev_const {N : ℕ} {c : ℝ}
    {f : HeisenbergGroupN N → ℝ} {η : HeisenbergGroupN N} (hev : f =ᶠ[𝓝 η] fun _ ↦ c) :
    HeisenbergGroupN.subLaplacian f η = 0 := by
  have hX_ev : ∀ j : Fin N, HeisenbergGroupN.leftFieldX j f =ᶠ[𝓝 η] fun _ ↦ (0 : ℝ) := fun j ↦ by
    filter_upwards [eventually_eventually_nhds.mpr hev] with ζ hζ
    simpa [HeisenbergGroupN.leftFieldX_def] using
      deriv_horiz_eq_zero_of_eventuallyEq_const (EuclideanSpace.single j 1) 0 hζ
  have hY_ev : ∀ j : Fin N, HeisenbergGroupN.leftFieldY j f =ᶠ[𝓝 η] fun _ ↦ (0 : ℝ) := fun j ↦ by
    filter_upwards [eventually_eventually_nhds.mpr hev] with ζ hζ
    simpa [HeisenbergGroupN.leftFieldY_def] using
      deriv_horiz_eq_zero_of_eventuallyEq_const 0 (EuclideanSpace.single j 1) hζ
  rw [HeisenbergGroupN.subLaplacian_def]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hXX : HeisenbergGroupN.leftFieldX j (HeisenbergGroupN.leftFieldX j f) η = 0 := by
    simpa [HeisenbergGroupN.leftFieldX_def] using
      deriv_horiz_eq_zero_of_eventuallyEq_const (EuclideanSpace.single j 1) 0 (hX_ev j)
  have hYY : HeisenbergGroupN.leftFieldY j (HeisenbergGroupN.leftFieldY j f) η = 0 := by
    simpa [HeisenbergGroupN.leftFieldY_def] using
      deriv_horiz_eq_zero_of_eventuallyEq_const 0 (EuclideanSpace.single j 1) (hY_ev j)
  rw [hXX, hYY, add_zero]
private theorem contDiffAt_affinePowerWeight_of_mem {N : ℕ} {α : ℝ}
    (a b : EuclideanSpace ℝ (Fin N)) (c d : ℝ) {η : HeisenbergGroupN N}
    (hη : η ∈ affineHalfSpace a b c d) :
    ContDiffAt ℝ 2 (affinePowerWeight α a b c d ∘ HeisenbergGroupN.equivProd.symm)
      (HeisenbergGroupN.equivProd η) := by
  have hw_pos : 0 < (affineWeight a b c d ∘ HeisenbergGroupN.equivProd.symm)
      (HeisenbergGroupN.equivProd η) := hη
  have hw_contDiff : ContDiff ℝ 2 (affineWeight a b c d ∘ HeisenbergGroupN.equivProd.symm) := by
    have ha : ContDiff ℝ 2
        (fun p : ProdSpace N ↦ inner ℝ a p.1) :=
      (innerSL ℝ a).contDiff.comp contDiff_fst
    have hb : ContDiff ℝ 2
        (fun p : ProdSpace N ↦ inner ℝ b p.2.1) :=
      (innerSL ℝ b).contDiff.comp (contDiff_fst.comp contDiff_snd)
    have hc : ContDiff ℝ 2
        (fun p : ProdSpace N ↦ c * p.2.2) :=
      contDiff_const.mul (contDiff_snd.comp contDiff_snd)
    exact ((ha.add hb).add hc).add contDiff_const
  have hev : (affinePowerWeight α a b c d ∘ HeisenbergGroupN.equivProd.symm) =ᶠ[
      𝓝 (HeisenbergGroupN.equivProd η)]
      fun q ↦ ((affineWeight a b c d ∘ HeisenbergGroupN.equivProd.symm) q) ^ α := by
    filter_upwards [(hw_contDiff.continuous.continuousAt.tendsto).eventually
      (Ioi_mem_nhds hw_pos)] with q hq
    have hq' : 0 < affineWeight a b c d (HeisenbergGroupN.equivProd.symm q) := hq
    dsimp only [Function.comp_apply]; rw [affinePowerWeight_def, max_eq_left hq'.le]
  exact ((Real.contDiffAt_rpow_const (Or.inl hw_pos.ne')).comp _
    hw_contDiff.contDiffAt).congr_of_eventuallyEq hev

/-- **Counterexample documenting why $u, v \ge 0$ is necessary in Lemma 2.2**: on
$\Omega_2 = \{x_1 > 0\} \subset \mathbf{H}_1$, for $m_1 = 1$, $u(\eta) \equiv -1 < 0$, $\alpha = 2$,
$f_2(\eta) = (\max(x_1, 0))^2$, and $\varphi = \mathrm{quarticCutoff}\;2$ ($\varphi \equiv 1$ on
$\overline{B_{\mathrm{H}}(1, 2)}$), at $\eta_0 = \langle e_1, 0, 0 \rangle \in \Omega_2 \cap
\overline{B_{\mathrm{H}}(1, 2)}$ we have
$-u(\eta_0)^{m_1} \Delta_{\mathrm{H}}(f_2 \varphi^4)(\eta_0) = 2 > 0$, whereas the upper-bound
expression $4 |u(\eta_0)|^{m_1} f_2(\eta_0) \varphi(\eta_0)^3 |\Delta_{\mathrm{H}}\varphi(\eta_0)| +
8 |u(\eta_0)|^{m_1} \varphi(\eta_0)^3 |\nabla_{\mathrm{H}} f_2(\eta_0)| |\nabla_{\mathrm{H}}
\varphi(\eta_0)|$ in Lemma 2.2 (`\eqref{es-4}`) evaluates to $0$. -/
theorem lemma22_sign_definiteness_counterexample :
    let η₀ : HeisenbergGroupN 1 := ⟨EuclideanSpace.single 0 1, 0, 0⟩
    let f₂ : HeisenbergGroupN 1 → ℝ := affinePowerWeight 2 (EuclideanSpace.single 0 1) 0 0 0
    let φ : HeisenbergGroupN 1 → ℝ := quarticCutoff 2
    let u : HeisenbergGroupN 1 → ℝ := fun _ ↦ -1
    η₀ ∈ firstCoordHalfSpace 1 le_rfl ∧
      -(signedRpow (u η₀) 1) * HeisenbergGroupN.subLaplacian (fun η ↦ f₂ η * φ η ^ (4 : ℝ)) η₀ = 2 ∧
      (4 : ℝ) * |signedRpow (u η₀) 1| * f₂ η₀ * φ η₀ ^ (3 : ℝ) *
        |HeisenbergGroupN.subLaplacian φ η₀| +
      8 * |signedRpow (u η₀) 1| * φ η₀ ^ (3 : ℝ) *
        horizGradNorm f₂ η₀ * horizGradNorm φ η₀ = 0 := by
  intro η₀ f₂ φ u
  have hmem : η₀ ∈ firstCoordHalfSpace 1 le_rfl := by simp [η₀, firstCoordHalfSpace_def]
  have hmem_aff : η₀ ∈ affineHalfSpace (EuclideanSpace.single 0 (1 : ℝ)) 0 0 0 := by
    simp [η₀, affineHalfSpace_def, affineWeight_def]
  have hφ_ev : φ =ᶠ[𝓝 η₀] fun _ ↦ (1 : ℝ) := by
    have hlt : HeisenbergGroupN.koranyiNorm η₀ < 2 := by
      rw [HeisenbergGroupN.koranyiNorm_def]
      have hx : ‖η₀.x‖ = 1 := by simp [η₀]
      have hy : ‖η₀.y‖ = 0 := by simp [η₀]
      have hτ : η₀.τ = 0 := rfl
      rw [hx, hy, hτ]
      norm_num
    have hkn_cont : Continuous (HeisenbergGroupN.koranyiNorm : HeisenbergGroupN 1 → ℝ) := by
      rw [show (HeisenbergGroupN.koranyiNorm : HeisenbergGroupN 1 → ℝ) = fun η ↦ dist η 1 from
        funext fun η ↦ (HeisenbergGroupN.dist_one_right η).symm]
      exact Continuous.dist continuous_id continuous_const
    filter_upwards [(hkn_cont.continuousAt (x := η₀)).eventually (Iio_mem_nhds hlt)] with ζ hζ
    exact quarticCutoff_eq_one_of_mem_closedBall zero_lt_two
      (Metric.mem_closedBall.mpr ((HeisenbergGroupN.dist_one_right ζ) ▸ (mem_Iio.mp hζ).le))
  have hφ_val : φ η₀ = 1 := hφ_ev.self_of_nhds
  have hΔφ : HeisenbergGroupN.subLaplacian φ η₀ = 0 := subLaplacian_zero_of_ev_const hφ_ev
  have hgradφ : horizGradNorm φ η₀ = 0 := horizGradNorm_zero_of_ev_const hφ_ev
  have hf₂_cd : ContDiffAt ℝ 2 (f₂ ∘ HeisenbergGroupN.equivProd.symm)
      (HeisenbergGroupN.equivProd η₀) :=
    contDiffAt_affinePowerWeight_of_mem (EuclideanSpace.single 0 1) 0 0 0 hmem_aff
  have hφ4_cd : ContDiff ℝ 2 ((fun η ↦ φ η ^ (4 : ℝ)) ∘ HeisenbergGroupN.equivProd.symm) := by
    have hcomp : ((fun η ↦ φ η ^ (4 : ℝ)) ∘ HeisenbergGroupN.equivProd.symm) =
        (fun t : ℝ ↦ (max t 0) ^ (4 : ℝ)) ∘ (φ ∘ HeisenbergGroupN.equivProd.symm) := by
      ext p
      exact congrArg (fun x ↦ x ^ (4 : ℝ))
        (max_eq_left (quarticCutoff_nonneg 2 (HeisenbergGroupN.equivProd.symm p))).symm
    rw [hcomp]
    exact (contDiff_posPart_rpow (by norm_num)).comp (contDiff_quarticCutoff 2)
  have hφ4_ev : (fun η ↦ φ η ^ (4 : ℝ)) =ᶠ[𝓝 η₀] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hφ_ev] with ζ hζ; simp [hζ]
  have hΔ_prod : HeisenbergGroupN.subLaplacian (fun η ↦ f₂ η * φ η ^ (4 : ℝ)) η₀ = 2 := by
    rw [subLaplacian_mul hf₂_cd hφ4_cd.contDiffAt, hφ_val, Real.one_rpow]
    have hΔφ4 : HeisenbergGroupN.subLaplacian (fun η ↦ φ η ^ (4 : ℝ)) η₀ = 0 :=
      subLaplacian_zero_of_ev_const hφ4_ev
    have hgradφ4 : horizGradNorm (fun η ↦ φ η ^ (4 : ℝ)) η₀ = 0 :=
      horizGradNorm_zero_of_ev_const hφ4_ev
    have hinner0 : horizGradInner f₂ (fun η ↦ φ η ^ (4 : ℝ)) η₀ = 0 := by
      have habs := abs_horizGradInner_le f₂ (fun η ↦ φ η ^ (4 : ℝ)) η₀
      rw [hgradφ4, mul_zero] at habs
      exact abs_nonpos_iff.mp habs
    have hΔf₂ : HeisenbergGroupN.subLaplacian f₂ η₀ = 2 := by
      rw [subLaplacian_affinePowerWeight_eq (EuclideanSpace.single 0 1) 0 0 0 hmem_aff]
      have hw : affineWeight (EuclideanSpace.single 0 1) 0 0 0 η₀ = 1 := by
        simp [affineWeight_def, η₀]
      have hgrad_w : horizGradNormSq (affineWeight (EuclideanSpace.single 0 1) 0 0 0) η₀ = 1 := by
        rw [horizGradNormSq_def]
        simp [leftFieldX_affineWeight, leftFieldY_affineWeight]
      rw [hw, hgrad_w]; norm_num
    rw [hΔφ4, hinner0, hΔf₂]; ring
  have hu_val : signedRpow (u η₀) 1 = -1 := by
    rw [signedRpow_of_neg (by norm_num : u η₀ < 0)]; norm_num
  refine ⟨hmem, ?_, ?_⟩
  · rw [hu_val, hΔ_prod]; ring
  · rw [hΔφ, hgradφ]; simp

end SignDefinitenessCounterexample

/-! ### 4. Formal Weak-Solution Counterexamples to Sign-Changing Theorems 1.2 & 1.3 -/

section HalfSpaceSignChangingCounterexamples

private noncomputable abbrev e₀1 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1

private noncomputable def thm12Shift (η : HeisenbergGroupN 1) : ℝ := smoothShift (η.x 0)

private noncomputable def thm12Profile (η : HeisenbergGroupN 1) : ℝ := -(thm12Shift η ^ (-8 : ℝ))

private theorem thm12Shift_pos (η : HeisenbergGroupN 1) : 0 < thm12Shift η := by
  dsimp only [thm12Shift]
  linarith [smoothShift_ge_quarter (η.x 0)]

private theorem contDiff_thm12Shift :
    ContDiff ℝ 2 (thm12Shift ∘ HeisenbergGroupN.equivProd.symm) := by
  have hx0 : ContDiff ℝ 2 (fun p : ProdSpace 1 ↦ p.1 0) := by
    have h : (fun p : ProdSpace 1 ↦ p.1 0) = fun p : ProdSpace 1 ↦ inner ℝ e₀1 p.1 := by
      ext p; simp [e₀1, EuclideanSpace.inner_single_left]
    rw [h]
    exact (innerSL ℝ e₀1).contDiff.comp contDiff_fst
  have heq : thm12Shift ∘ HeisenbergGroupN.equivProd.symm =
      smoothShift ∘ fun p : ProdSpace 1 ↦ p.1 0 := by
    ext p; simp [thm12Shift]
  rw [heq]
  exact (contDiff_smoothShift.of_le (WithTop.coe_le_coe.mpr le_top)).comp hx0

private theorem contDiff_thm12Profile :
    ContDiff ℝ 2 (thm12Profile ∘ HeisenbergGroupN.equivProd.symm) :=
  (contDiff_thm12Shift.rpow contDiff_const fun _ ↦ (thm12Shift_pos _).ne').neg

private theorem strip_volume_firstCoordHalfSpace (K : Set (HeisenbergGroupN 1)) (hK : IsCompact K) :
    ∃ C_vol : ℝ, 0 ≤ C_vol ∧ ∀ ε : ℝ, 0 < ε →
      volume.real {η ∈ K | 0 ≤ affineWeight e₀1 0 0 0 η ∧ affineWeight e₀1 0 0 0 η ≤ 2 * ε} ≤
        C_vol * ε := by
  obtain ⟨B, hB⟩ := hK.isBounded.subset_closedBall (1 : HeisenbergGroupN 1)
  let B₁ : ℝ := max B 1
  let Cy : ℝ≥0∞ := volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) B₁)
  let Cτ : ℝ≥0∞ := volume (Icc (-(B₁ ^ 2)) (B₁ ^ 2))
  let Cx : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt Real.pi ^ 1 / Real.Gamma (1 / 2 + 1))
  let C_vol : ℝ := (Cx * (Cy * Cτ)).toReal
  refine ⟨C_vol, ENNReal.toReal_nonneg, fun ε hε ↦ ?_⟩
  let S := {η ∈ K | 0 ≤ affineWeight e₀1 0 0 0 η ∧ affineWeight e₀1 0 0 0 η ≤ 2 * ε}
  let P : Set (ProdSpace 1) :=
    Metric.closedBall (EuclideanSpace.single 0 ε) ε ×ˢ
      (Metric.closedBall 0 B₁ ×ˢ Icc (-(B₁ ^ 2)) (B₁ ^ 2))
  have hP_meas : MeasurableSet P :=
    isClosed_closedBall.measurableSet.prod
      (isClosed_closedBall.measurableSet.prod measurableSet_Icc)
  have hvolP : volume ((HeisenbergGroupN.measurableEquivProd (n := 1)).symm '' P) =
      ENNReal.ofReal ε * (Cx * (Cy * Cτ)) := by
    rw [HeisenbergGroupN.volume_def,
      Measure.map_apply HeisenbergGroupN.measurableEquivProd.symm.measurable
        ((HeisenbergGroupN.measurableEquivProd (n := 1)).symm.measurableEmbedding
          |>.measurableSet_image.mpr hP_meas),
      Set.preimage_image_eq _ HeisenbergGroupN.measurableEquivProd.symm.injective,
      Measure.volume_eq_prod, Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod,
      EuclideanSpace.volume_closedBall, Fintype.card_fin, pow_one, Nat.cast_one, mul_assoc]
  have hfinP : volume ((HeisenbergGroupN.measurableEquivProd (n := 1)).symm '' P) ≠ ⊤ := by
    rw [hvolP]
    have hCy : Cy < ⊤ := (isCompact_closedBall _ _).measure_lt_top
    have hCτ : Cτ < ⊤ := isCompact_Icc.measure_lt_top
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top hCy hCτ))).ne
  have hmono : volume S ≤ volume ((HeisenbergGroupN.measurableEquivProd (n := 1)).symm '' P) := by
    refine measure_mono fun η ⟨hηK, hw0, hw2⟩ ↦ ?_
    have hkn : HeisenbergGroupN.koranyiNorm η ≤ B₁ :=
      (HeisenbergGroupN.dist_one_right η ▸ Metric.mem_closedBall.mp (hB hηK)).trans
        (le_max_left _ _)
    have hx_w : η.x 0 = affineWeight e₀1 0 0 0 η := by
      simp [affineWeight_def, e₀1, EuclideanSpace.inner_single_left]
    refine ⟨HeisenbergGroupN.measurableEquivProd η, ?_,
      HeisenbergGroupN.measurableEquivProd.symm_apply_apply η⟩
    rw [HeisenbergGroupN.measurableEquivProd_apply]
    refine ⟨?_, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm]
      have hsq : ‖η.x - EuclideanSpace.single 0 ε‖ ^ 2 = (η.x 0 - ε) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
        simp [Real.norm_eq_abs, sq_abs]
      have habs : ‖η.x - EuclideanSpace.single 0 ε‖ = |η.x 0 - ε| := by
        rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq_eq_abs]
      rw [habs, abs_le]; constructor <;> linarith
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact (HeisenbergGroupN.norm_y_le_koranyiNorm η).trans hkn
    · rw [mem_Icc, ← abs_le]
      exact (HeisenbergGroupN.abs_τ_le_koranyiNorm_sq η).trans
        (pow_le_pow_left₀ (HeisenbergGroupN.koranyiNorm_nonneg η) hkn 2)
  calc volume.real S
      ≤ (volume ((HeisenbergGroupN.measurableEquivProd (n := 1)).symm '' P)).toReal :=
        ENNReal.toReal_mono hfinP hmono
    _ = C_vol * ε := by
        rw [hvolP, ENNReal.toReal_mul, ENNReal.toReal_ofReal hε.le, mul_comm]

private theorem subsolution_thm12Profile :
    ∀ η ∈ affineHalfSpace e₀1 0 0 0,
      HeisenbergGroupN.subLaplacian thm12Profile η +
        HeisenbergGroupN.koranyiNorm η ^ (0 : ℝ) * |thm12Profile η| ^ (5 / 4 : ℝ) ≤ 0 := by
  intro η hη
  have hx_pos : 0 < η.x 0 := by
    rw [affineHalfSpace_def, Set.mem_ofPred_eq, affineWeight_def] at hη
    simpa [e₀1, EuclideanSpace.inner_single_left] using hη
  have hf_ev : thm12Shift =ᶠ[𝓝 η] affineWeight e₀1 0 0 1 := by
    have hx_c : Continuous (fun ζ : HeisenbergGroupN 1 ↦ ζ.x 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
        (continuous_fst.comp HeisenbergGroupN.homeomorphProd.continuous)
    filter_upwards [(hx_c.continuousAt (x := η)).eventually
      (Ioi_mem_nhds (by linarith : (-1 / 2 : ℝ) < η.x 0))] with ζ hζ
    dsimp only [thm12Shift]
    rw [smoothShift_eq_add_one (mem_Ioi.mp hζ).le]
    simp [affineWeight_def, e₀1, EuclideanSpace.inner_single_left]
  have hXf : HeisenbergGroupN.leftFieldX 0 thm12Shift η = 1 := by
    rw [leftFieldX_congr_nhds hf_ev 0, leftFieldX_affineWeight]
    simp [e₀1]
  have hYf : HeisenbergGroupN.leftFieldY 0 thm12Shift η = 0 := by
    rw [leftFieldY_congr_nhds hf_ev 0, leftFieldY_affineWeight]
    simp
  have hgradSq_f : horizGradNormSq thm12Shift η = 1 := by
    rw [horizGradNormSq_def, Fin.sum_univ_one, hXf, hYf]; norm_num
  have hlap_f : HeisenbergGroupN.subLaplacian thm12Shift η = 0 := by
    rw [subLaplacian_congr_nhds hf_ev, subLaplacian_affineWeight]
  have hlap_u : HeisenbergGroupN.subLaplacian thm12Profile η = -72 * thm12Shift η ^ (-10 : ℝ) := by
    have hneg_lap : HeisenbergGroupN.subLaplacian thm12Profile η =
        -HeisenbergGroupN.subLaplacian (fun ζ ↦ thm12Shift ζ ^ (-8 : ℝ)) η := by
      rw [HeisenbergGroupN.subLaplacian_def, HeisenbergGroupN.subLaplacian_def,
        Fin.sum_univ_one, Fin.sum_univ_one]
      have hXneg : HeisenbergGroupN.leftFieldX 0 thm12Profile =
          fun ζ ↦ -HeisenbergGroupN.leftFieldX 0 (fun ξ ↦ thm12Shift ξ ^ (-8 : ℝ)) ζ := by
        ext ζ; rw [HeisenbergGroupN.leftFieldX_def, HeisenbergGroupN.leftFieldX_def]
        exact deriv.neg
      have hYneg : HeisenbergGroupN.leftFieldY 0 thm12Profile =
          fun ζ ↦ -HeisenbergGroupN.leftFieldY 0 (fun ξ ↦ thm12Shift ξ ^ (-8 : ℝ)) ζ := by
        ext ζ; rw [HeisenbergGroupN.leftFieldY_def, HeisenbergGroupN.leftFieldY_def]
        exact deriv.neg
      have hXXneg : HeisenbergGroupN.leftFieldX 0 (HeisenbergGroupN.leftFieldX 0 thm12Profile) η =
          -HeisenbergGroupN.leftFieldX 0
            (HeisenbergGroupN.leftFieldX 0 (fun ξ ↦ thm12Shift ξ ^ (-8 : ℝ))) η := by
        rw [hXneg, HeisenbergGroupN.leftFieldX_def, HeisenbergGroupN.leftFieldX_def]
        exact deriv.neg
      have hYYneg : HeisenbergGroupN.leftFieldY 0 (HeisenbergGroupN.leftFieldY 0 thm12Profile) η =
          -HeisenbergGroupN.leftFieldY 0
            (HeisenbergGroupN.leftFieldY 0 (fun ξ ↦ thm12Shift ξ ^ (-8 : ℝ))) η := by
        rw [hYneg, HeisenbergGroupN.leftFieldY_def, HeisenbergGroupN.leftFieldY_def]
        exact deriv.neg
      rw [hXXneg, hYYneg]; ring
    rw [hneg_lap, subLaplacian_rpow_of_pos contDiff_thm12Shift thm12Shift_pos (-8) η,
      hgradSq_f, hlap_f]
    have hexp : (-8 : ℝ) - 2 = -10 := by norm_num
    rw [hexp]; ring
  have hrhs_pow : HeisenbergGroupN.koranyiNorm η ^ (0 : ℝ) * |thm12Profile η| ^ (5 / 4 : ℝ) =
      thm12Shift η ^ (-10 : ℝ) := by
    rw [Real.rpow_zero, one_mul]
    dsimp only [thm12Profile]
    rw [abs_neg, abs_of_pos (Real.rpow_pos_of_pos (thm12Shift_pos η) _),
      ← Real.rpow_mul (thm12Shift_pos η).le]
    norm_num
  rw [hlap_u, hrhs_pow]
  have hpos10 : 0 < thm12Shift η ^ (-10 : ℝ) := Real.rpow_pos_of_pos (thm12Shift_pos η) _
  linarith

/-- **Formal weak-solution counterexample refuting literal sign-changing Theorem 1.2
(`\label{thm2}`, `README.md#formalization-notes` §1)**: on
$\Omega_2 = \{x_1 > 0\} \subset \mathbf{H}_1$ ($Q = 4$),
for $(p, q, m_1, m_2, \gamma_1, \gamma_2) = (5/4, 5/4, 1, 1, 0, 0)$ with $\gamma_1, \gamma_2 > -1$,
$\alpha = 5$, $\Lambda = 10$, and $Q = 4 \le 5 = \Lambda - \alpha$, yet there exists a smooth
strictly negative pair $(u, v)$ satisfying `IsWeakSolution` on $\Omega_2$ with
$(u, v) \not=^{\mathrm{ae}} (0, 0)$. -/
theorem theorem1_2_sign_changing_counterexample :
    ∃ u v : HeisenbergGroupN 1 → ℝ,
      IsWeakSolution (firstCoordHalfSpace 1 le_rfl) (5 / 4) (5 / 4) 1 1 0 0 u v ∧
        homDim 1 ≤ criticalExp (5 / 4) (5 / 4) 1 1 0 0 - weightExp (5 / 4) (5 / 4) 1 1 ∧
        (∀ η, u η < 0 ∧ v η < 0) ∧
        ¬ (u =ᵐ[volume.restrict (firstCoordHalfSpace 1 le_rfl)] 0 ∧
          v =ᵐ[volume.restrict (firstCoordHalfSpace 1 le_rfl)] 0) := by
  have hdom : firstCoordHalfSpace 1 le_rfl = affineHalfSpace e₀1 0 0 0 := by
    ext η
    simp [firstCoordHalfSpace_def, affineHalfSpace_def, affineWeight_def, e₀1,
      EuclideanSpace.inner_single_left]
  have hsol : IsWeakSolution (firstCoordHalfSpace 1 le_rfl) (5 / 4) (5 / 4) 1 1 0 0
      thm12Profile thm12Profile := by
    rw [hdom]
    exact isWeakSolution_of_smooth_subsolution_affineHalfSpace e₀1 0 0 (e₀1, 0, 0)
      (by simp [e₀1]) strip_volume_firstCoordHalfSpace (by norm_num) le_rfl
      contDiff_thm12Profile subsolution_thm12Profile
  have hQ : homDim 1 ≤ criticalExp (5 / 4) (5 / 4) 1 1 0 0 - weightExp (5 / 4) (5 / 4) 1 1 := by
    rw [homDim_def, criticalExp_def, weightExp_def, conjugateExp1_def, conjugateExp2_def]
    norm_num
  have hu_neg : ∀ η, thm12Profile η < 0 := fun η ↦
    neg_lt_zero.mpr (Real.rpow_pos_of_pos (thm12Shift_pos η) _)
  refine ⟨thm12Profile, thm12Profile, hsol, hQ, fun η ↦ ⟨hu_neg η, hu_neg η⟩, fun ⟨hu0, _⟩ ↦ ?_⟩
  have hx_cont : Continuous (fun η : HeisenbergGroupN 1 ↦ η.x 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
      (continuous_fst.comp HeisenbergGroupN.homeomorphProd.continuous)
  have hu_cont : Continuous thm12Profile :=
    ((contDiff_smoothShift.continuous.comp hx_cont).rpow_const
      fun η ↦ Or.inl (thm12Shift_pos η).ne').neg
  have hη₀ : (⟨e₀1, 0, 0⟩ : HeisenbergGroupN 1) ∈ firstCoordHalfSpace 1 le_rfl := by
    simp [firstCoordHalfSpace_def, e₀1]
  have h0 := eqOn_zero_of_continuousOn_ae_eq_zero (isOpen_firstCoordHalfSpace 1 le_rfl)
    hu_cont.continuousOn hu0 _ hη₀
  exact (hu_neg ⟨e₀1, 0, 0⟩).ne h0

/-- Negated universal form of Theorem 1.2 (`\label{thm2}`) when `hu_nonneg` and `hv_nonneg` are
omitted (`README.md#formalization-notes` §1). -/
theorem not_liouville_firstCoordHalfSpace_without_nonneg :
    ¬ (∀ (u v : HeisenbergGroupN 1 → ℝ),
      IsWeakSolution (firstCoordHalfSpace 1 le_rfl) (5 / 4) (5 / 4) 1 1 0 0 u v →
      (0 : ℝ) < 1 → (1 : ℝ) < 5 / 4 → (-1 : ℝ) < 0 →
      homDim 1 ≤ criticalExp (5 / 4) (5 / 4) 1 1 0 0 - weightExp (5 / 4) (5 / 4) 1 1 →
      u =ᵐ[volume.restrict (firstCoordHalfSpace 1 le_rfl)] 0 ∧
        v =ᵐ[volume.restrict (firstCoordHalfSpace 1 le_rfl)] 0) := by
  intro hall
  obtain ⟨u, v, hsol, hQ, _, hnot0⟩ := theorem1_2_sign_changing_counterexample
  exact hnot0 (hall u v hsol zero_lt_one (by norm_num) (by norm_num) hQ)

private noncomputable def thm13Shift (η : HeisenbergGroupN 2) : ℝ :=
  smoothShift η.τ + supercriticalProfile 2 η

private noncomputable def thm13Profile (η : HeisenbergGroupN 2) : ℝ :=
  -(thm13Shift η ^ (-20 : ℝ))

private theorem thm13Shift_pos (η : HeisenbergGroupN 2) : 0 < thm13Shift η :=
  add_pos (by linarith [smoothShift_ge_quarter η.τ]) (supercriticalProfile_pos 2 η)

private theorem contDiff_thm13Shift :
    ContDiff ℝ 2 (thm13Shift ∘ HeisenbergGroupN.equivProd.symm) := by
  have hτ : ContDiff ℝ 2 (fun p : ProdSpace 2 ↦ p.2.2) := contDiff_snd.comp contDiff_snd
  have heq : thm13Shift ∘ HeisenbergGroupN.equivProd.symm =
      fun p : ProdSpace 2 ↦
        smoothShift p.2.2 + (supercriticalProfile 2 ∘ HeisenbergGroupN.equivProd.symm) p := by
    ext p; simp [thm13Shift]
  rw [heq]
  exact ((contDiff_smoothShift.of_le (WithTop.coe_le_coe.mpr le_top)).comp hτ).add
    ((contDiff_supercriticalProfile 2).of_le le_top)

private theorem contDiff_thm13Profile :
    ContDiff ℝ 2 (thm13Profile ∘ HeisenbergGroupN.equivProd.symm) :=
  (contDiff_thm13Shift.rpow contDiff_const fun _ ↦ (thm13Shift_pos _).ne').neg

private theorem strip_volume_verticalHalfSpace (K : Set (HeisenbergGroupN 2)) (hK : IsCompact K) :
    ∃ C_vol : ℝ, 0 ≤ C_vol ∧ ∀ ε : ℝ, 0 < ε →
      volume.real {η ∈ K |
        0 ≤ affineWeight (0 : EuclideanSpace ℝ (Fin 2)) 0 1 0 η ∧
          affineWeight (0 : EuclideanSpace ℝ (Fin 2)) 0 1 0 η ≤ 2 * ε} ≤ C_vol * ε := by
  obtain ⟨B, hB⟩ := hK.isBounded.subset_closedBall (1 : HeisenbergGroupN 2)
  let B₁ : ℝ := max B 1
  let Cxy : ℝ≥0∞ := volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) B₁)
  let C_vol : ℝ := 2 * (Cxy * Cxy).toReal
  refine ⟨C_vol, by positivity, fun ε hε ↦ ?_⟩
  let S := {η ∈ K | 0 ≤ affineWeight 0 0 1 0 η ∧ affineWeight 0 0 1 0 η ≤ 2 * ε}
  let P : Set (ProdSpace 2) :=
    Metric.closedBall 0 B₁ ×ˢ (Metric.closedBall 0 B₁ ×ˢ Icc 0 (2 * ε))
  have hP_meas : MeasurableSet P :=
    isClosed_closedBall.measurableSet.prod
      (isClosed_closedBall.measurableSet.prod measurableSet_Icc)
  have hvolP : volume ((HeisenbergGroupN.measurableEquivProd (n := 2)).symm '' P) =
      (Cxy * Cxy) * ENNReal.ofReal (2 * ε) := by
    rw [HeisenbergGroupN.volume_def,
      Measure.map_apply HeisenbergGroupN.measurableEquivProd.symm.measurable
        ((HeisenbergGroupN.measurableEquivProd (n := 2)).symm.measurableEmbedding
          |>.measurableSet_image.mpr hP_meas),
      Set.preimage_image_eq _ HeisenbergGroupN.measurableEquivProd.symm.injective,
      Measure.volume_eq_prod, Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod,
      Real.volume_Icc, sub_zero, mul_assoc]
  have hfinP : volume ((HeisenbergGroupN.measurableEquivProd (n := 2)).symm '' P) ≠ ⊤ := by
    rw [hvolP]
    have hCxy : Cxy < ⊤ := (isCompact_closedBall _ _).measure_lt_top
    exact (ENNReal.mul_lt_top (ENNReal.mul_lt_top hCxy hCxy) ENNReal.ofReal_lt_top).ne
  have hmono : volume S ≤ volume ((HeisenbergGroupN.measurableEquivProd (n := 2)).symm '' P) := by
    refine measure_mono fun η ⟨hηK, hw0, hw2⟩ ↦ ?_
    have hkn : HeisenbergGroupN.koranyiNorm η ≤ B₁ :=
      (HeisenbergGroupN.dist_one_right η ▸ Metric.mem_closedBall.mp (hB hηK)).trans
        (le_max_left _ _)
    have hτ_w : η.τ = affineWeight 0 0 1 0 η := by simp [affineWeight_def]
    refine ⟨HeisenbergGroupN.measurableEquivProd η, ?_,
      HeisenbergGroupN.measurableEquivProd.symm_apply_apply η⟩
    rw [HeisenbergGroupN.measurableEquivProd_apply]
    refine ⟨?_, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact (HeisenbergGroupN.norm_x_le_koranyiNorm η).trans hkn
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact (HeisenbergGroupN.norm_y_le_koranyiNorm η).trans hkn
    · rw [mem_Icc, hτ_w]; exact ⟨hw0, hw2⟩
  calc volume.real S
      ≤ (volume ((HeisenbergGroupN.measurableEquivProd (n := 2)).symm '' P)).toReal :=
        ENNReal.toReal_mono hfinP hmono
    _ = C_vol * ε := by
        rw [hvolP, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
        dsimp [C_vol]; ring

private theorem subsolution_thm13Profile :
    ∀ η ∈ affineHalfSpace (0 : EuclideanSpace ℝ (Fin 2)) 0 1 0,
      HeisenbergGroupN.subLaplacian thm13Profile η +
        HeisenbergGroupN.koranyiNorm η ^ (1 : ℝ) * |thm13Profile η| ^ (9 / 8 : ℝ) ≤ 0 := by
  intro η hη
  have hτ_pos : 0 < η.τ := by simpa [affineHalfSpace_def, affineWeight_def] using hη
  let f_lin : HeisenbergGroupN 2 → ℝ := fun ζ ↦ affineWeight 0 0 1 1 ζ + supercriticalProfile 2 ζ
  have hf_ev : thm13Shift =ᶠ[𝓝 η] f_lin := by
    have hτ_c : Continuous (fun ζ : HeisenbergGroupN 2 ↦ ζ.τ) :=
      continuous_snd.comp (continuous_snd.comp HeisenbergGroupN.homeomorphProd.continuous)
    filter_upwards [(hτ_c.continuousAt (x := η)).eventually
      (Ioi_mem_nhds (by linarith : (-1 / 2 : ℝ) < η.τ))] with ζ hζ
    dsimp only [thm13Shift, f_lin]
    rw [smoothShift_eq_add_one (mem_Ioi.mp hζ).le]
    simp [affineWeight_def]
  have hf_val : thm13Shift η = η.τ + 1 + supercriticalProfile 2 η := by
    rw [hf_ev.self_of_nhds]; simp [f_lin, affineWeight_def]
  have hf_gt_one : 1 < thm13Shift η := by
    rw [hf_val]; linarith [supercriticalProfile_pos 2 η]
  let r2 : ℝ := ‖η.x‖ ^ 2 + ‖η.y‖ ^ 2
  have hr2_nn : 0 ≤ r2 := by dsimp [r2]; positivity
  let S : ℝ := 1 + r2
  have hS_pos : 0 < S := by dsimp [S]; linarith
  have hS_eq : 1 + ‖η.x‖ ^ 2 + ‖η.y‖ ^ 2 = S := by dsimp only [S, r2]; ring
  have haff_cd1 : ContDiff ℝ 1 (affineWeight (0 : EuclideanSpace ℝ (Fin 2)) 0 1 1 ∘
      HeisenbergGroupN.equivProd.symm) := by
    have : (affineWeight (0 : EuclideanSpace ℝ (Fin 2)) 0 1 1 ∘
        HeisenbergGroupN.equivProd.symm) = fun p : ProdSpace 2 ↦ p.2.2 + 1 := by
      ext p; simp [affineWeight_def]
    rw [this]; fun_prop
  have haff_cd2 : ContDiff ℝ 2 (affineWeight (0 : EuclideanSpace ℝ (Fin 2)) 0 1 1 ∘
      HeisenbergGroupN.equivProd.symm) := by
    have : (affineWeight (0 : EuclideanSpace ℝ (Fin 2)) 0 1 1 ∘
        HeisenbergGroupN.equivProd.symm) = fun p : ProdSpace 2 ↦ p.2.2 + 1 := by
      ext p; simp [affineWeight_def]
    rw [this]; fun_prop
  have hsup_cd1 : ContDiff ℝ 1 (supercriticalProfile 2 ∘ HeisenbergGroupN.equivProd.symm) :=
    (contDiff_supercriticalProfile 2).of_le le_top
  have hsup_cd2 : ContDiff ℝ 2 (supercriticalProfile 2 ∘ HeisenbergGroupN.equivProd.symm) :=
    (contDiff_supercriticalProfile 2).of_le le_top
  have hXf : ∀ j : Fin 2, HeisenbergGroupN.leftFieldX j thm13Shift η =
      -2 * η.y j - η.x j * S ^ (-(3 / 2 : ℝ)) := fun j ↦ by
    rw [leftFieldX_congr_nhds hf_ev j, leftFieldX_add_of_contDiff haff_cd1 hsup_cd1 j η,
      leftFieldX_affineWeight, leftFieldX_supercriticalProfile, hS_eq]
    simp only [PiLp.zero_apply]; ring
  have hYf : ∀ j : Fin 2, HeisenbergGroupN.leftFieldY j thm13Shift η =
      2 * η.x j - η.y j * S ^ (-(3 / 2 : ℝ)) := fun j ↦ by
    rw [leftFieldY_congr_nhds hf_ev j, leftFieldY_add_of_contDiff haff_cd1 hsup_cd1 j η,
      leftFieldY_affineWeight, leftFieldY_supercriticalProfile, hS_eq]
    simp only [PiLp.zero_apply]; ring
  have hgradSq_ge : 4 * r2 ≤ horizGradNormSq thm13Shift η := by
    rw [horizGradNormSq_def]
    have hx_sq : ‖η.x‖ ^ 2 = ∑ j : Fin 2, η.x j ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [Real.norm_eq_abs, sq_abs]
    have hy_sq : ‖η.y‖ ^ 2 = ∑ j : Fin 2, η.y j ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [Real.norm_eq_abs, sq_abs]
    have hr2_sum : 4 * r2 = ∑ j : Fin 2, 4 * (η.x j ^ 2 + η.y j ^ 2) := by
      dsimp [r2]; rw [hx_sq, hy_sq, ← Finset.sum_add_distrib, Finset.mul_sum]
    rw [hr2_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [hXf j, hYf j]
    have h_id : (-2 * η.y j - η.x j * S ^ (-(3 / 2 : ℝ))) ^ 2 +
        (2 * η.x j - η.y j * S ^ (-(3 / 2 : ℝ))) ^ 2 =
        4 * (η.x j ^ 2 + η.y j ^ 2) + (η.x j ^ 2 + η.y j ^ 2) * (S ^ (-(3 / 2 : ℝ))) ^ 2 := by
      ring
    rw [h_id]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sq_nonneg _))
  have hlap_f : HeisenbergGroupN.subLaplacian thm13Shift η = -(r2 + 4) * S ^ (-(5 / 2 : ℝ)) := by
    rw [subLaplacian_congr_nhds hf_ev, subLaplacian_add_of_contDiff haff_cd2 hsup_cd2 η,
      subLaplacian_affineWeight, subLaplacian_supercriticalProfile, hS_eq]
    push_cast
    dsimp only [r2]
    ring
  have hneg_lap_u : -HeisenbergGroupN.subLaplacian thm13Profile η =
      420 * thm13Shift η ^ (-22 : ℝ) * horizGradNormSq thm13Shift η +
        20 * thm13Shift η ^ (-21 : ℝ) * (r2 + 4) * S ^ (-(5 / 2 : ℝ)) := by
    have hneg : HeisenbergGroupN.subLaplacian thm13Profile η =
        -HeisenbergGroupN.subLaplacian (fun ζ ↦ thm13Shift ζ ^ (-20 : ℝ)) η := by
      rw [HeisenbergGroupN.subLaplacian_def, HeisenbergGroupN.subLaplacian_def,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hX : HeisenbergGroupN.leftFieldX j thm13Profile =
          fun ζ ↦ -HeisenbergGroupN.leftFieldX j (fun ξ ↦ thm13Shift ξ ^ (-20 : ℝ)) ζ := by
        ext ζ; exact deriv.neg
      have hY : HeisenbergGroupN.leftFieldY j thm13Profile =
          fun ζ ↦ -HeisenbergGroupN.leftFieldY j (fun ξ ↦ thm13Shift ξ ^ (-20 : ℝ)) ζ := by
        ext ζ; exact deriv.neg
      have hXX : HeisenbergGroupN.leftFieldX j (HeisenbergGroupN.leftFieldX j thm13Profile) η =
          -HeisenbergGroupN.leftFieldX j
            (HeisenbergGroupN.leftFieldX j (fun ξ ↦ thm13Shift ξ ^ (-20 : ℝ))) η := by
        rw [hX]; exact deriv.neg
      have hYY : HeisenbergGroupN.leftFieldY j (HeisenbergGroupN.leftFieldY j thm13Profile) η =
          -HeisenbergGroupN.leftFieldY j
            (HeisenbergGroupN.leftFieldY j (fun ξ ↦ thm13Shift ξ ^ (-20 : ℝ))) η := by
        rw [hY]; exact deriv.neg
      rw [hXX, hYY]; ring
    rw [hneg, neg_neg, subLaplacian_rpow_of_pos contDiff_thm13Shift thm13Shift_pos (-20) η, hlap_f]
    have e1 : (-20 : ℝ) - 2 = -22 := by norm_num
    have e2 : (-20 : ℝ) - 1 = -21 := by norm_num
    rw [e1, e2]; ring
  have hf21_ge : thm13Shift η ^ (-22 : ℝ) ≤ thm13Shift η ^ (-21 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hf_gt_one.le (by norm_num)
  have hlow_sum :
      (r2 + 1) * thm13Shift η ^ (-22 : ℝ) ≤ -HeisenbergGroupN.subLaplacian thm13Profile η := by
    rw [hneg_lap_u]
    rcases le_or_gt r2 1 with hr_le | hr_gt
    · have hS_le2 : S ≤ 2 := by dsimp [S]; linarith
      have hS52_le8 : S ^ (5 / 2 : ℝ) ≤ 8 :=
        (Real.rpow_le_rpow hS_pos.le hS_le2 (by norm_num)).trans
          ((Real.rpow_le_rpow_of_exponent_le one_le_two
            (by norm_num : (5 / 2 : ℝ) ≤ 3)).trans_eq (by norm_num))
      have hS_inv : (1 / 8 : ℝ) ≤ S ^ (-(5 / 2 : ℝ)) := by
        rw [Real.rpow_neg hS_pos.le, one_div]
        exact inv_anti₀ (Real.rpow_pos_of_pos hS_pos _) hS52_le8
      have hterm2 : (r2 + 1) * thm13Shift η ^ (-22 : ℝ) ≤
          20 * thm13Shift η ^ (-21 : ℝ) * (r2 + 4) * S ^ (-(5 / 2 : ℝ)) := by
        have h80 : 10 ≤ 20 * (r2 + 4) * S ^ (-(5 / 2 : ℝ)) := by nlinarith [hr2_nn]
        have hr2_le2 : r2 + 1 ≤ 10 := by linarith
        calc (r2 + 1) * thm13Shift η ^ (-22 : ℝ) ≤ 10 * thm13Shift η ^ (-21 : ℝ) :=
              mul_le_mul hr2_le2 hf21_ge (Real.rpow_nonneg (thm13Shift_pos η).le _) (by norm_num)
          _ ≤ (20 * (r2 + 4) * S ^ (-(5 / 2 : ℝ))) * thm13Shift η ^ (-21 : ℝ) :=
              mul_le_mul_of_nonneg_right h80 (Real.rpow_nonneg (thm13Shift_pos η).le _)
          _ = 20 * thm13Shift η ^ (-21 : ℝ) * (r2 + 4) * S ^ (-(5 / 2 : ℝ)) := by ring
      have hterm1_nn : 0 ≤ 420 * thm13Shift η ^ (-22 : ℝ) * horizGradNormSq thm13Shift η :=
        mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (thm13Shift_pos η).le _))
          (horizGradNormSq_nonneg _ _)
      linarith
    · have hterm1 : (r2 + 1) * thm13Shift η ^ (-22 : ℝ) ≤
          420 * thm13Shift η ^ (-22 : ℝ) * horizGradNormSq thm13Shift η := by
        have h1680 : r2 + 1 ≤ 420 * horizGradNormSq thm13Shift η := by linarith [hgradSq_ge]
        calc (r2 + 1) * thm13Shift η ^ (-22 : ℝ)
            ≤ (420 * horizGradNormSq thm13Shift η) * thm13Shift η ^ (-22 : ℝ) :=
              mul_le_mul_of_nonneg_right h1680 (Real.rpow_nonneg (thm13Shift_pos η).le _)
          _ = 420 * thm13Shift η ^ (-22 : ℝ) * horizGradNormSq thm13Shift η := by ring
      have hterm2_nn : 0 ≤ 20 * thm13Shift η ^ (-21 : ℝ) * (r2 + 4) * S ^ (-(5 / 2 : ℝ)) := by
        positivity
      linarith
  have hkor_le : HeisenbergGroupN.koranyiNorm η ≤ (r2 + 1) * thm13Shift η ^ (1 / 2 : ℝ) := by
    have hpow4 :
        HeisenbergGroupN.koranyiNorm η ^ 4 ≤ ((r2 + 1) * thm13Shift η ^ (1 / 2 : ℝ)) ^ 4 := by
      rw [HeisenbergGroupN.koranyiNorm_pow_four, mul_pow]
      have hf_half4 : (thm13Shift η ^ (1 / 2 : ℝ)) ^ 4 = thm13Shift η ^ 2 := by
        rw [← Real.rpow_natCast (thm13Shift η ^ (1 / 2 : ℝ)) 4,
          ← Real.rpow_mul (thm13Shift_pos η).le, Nat.cast_ofNat]
        norm_num
      rw [hf_half4]
      have hf_gt_τ : η.τ < thm13Shift η := by
        rw [hf_val]; linarith [supercriticalProfile_pos 2 η]
      have hf_sq_ge1 : 1 ≤ thm13Shift η ^ 2 := by nlinarith [hf_gt_one]
      have hf_sq_ge_τ : η.τ ^ 2 ≤ thm13Shift η ^ 2 := by nlinarith [hτ_pos, hf_gt_τ]
      have hr4_le : r2 ^ 2 + 1 ≤ (r2 + 1) ^ 4 := by nlinarith [hr2_nn, sq_nonneg r2]
      have hprod : (r2 ^ 2 + 1) * thm13Shift η ^ 2 ≤ (r2 + 1) ^ 4 * thm13Shift η ^ 2 :=
        mul_le_mul_of_nonneg_right hr4_le (sq_nonneg _)
      change r2 ^ 2 + η.τ ^ 2 ≤ _
      nlinarith [sq_nonneg r2]
    exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0)
      (mul_nonneg (by linarith) (Real.rpow_nonneg (thm13Shift_pos η).le _)) hpow4
  have hrhs_le : HeisenbergGroupN.koranyiNorm η ^ (1 : ℝ) * |thm13Profile η| ^ (9 / 8 : ℝ) ≤
      (r2 + 1) * thm13Shift η ^ (-22 : ℝ) := by
    rw [Real.rpow_one]
    dsimp only [thm13Profile]
    rw [abs_neg, abs_of_pos (Real.rpow_pos_of_pos (thm13Shift_pos η) _),
      ← Real.rpow_mul (thm13Shift_pos η).le]
    have hexp : (-20 : ℝ) * (9 / 8) = -(1 / 2 : ℝ) + (-22 : ℝ) := by norm_num
    rw [hexp, Real.rpow_add (thm13Shift_pos η)]
    have h1 := mul_le_mul_of_nonneg_right hkor_le
      (mul_nonneg (Real.rpow_nonneg (thm13Shift_pos η).le (-(1 / 2 : ℝ)))
        (Real.rpow_nonneg (thm13Shift_pos η).le (-22 : ℝ)))
    refine h1.trans_eq ?_
    calc (r2 + 1) * thm13Shift η ^ (1 / 2 : ℝ) *
          (thm13Shift η ^ (-(1 / 2 : ℝ)) * thm13Shift η ^ (-22 : ℝ))
        = (r2 + 1) * (thm13Shift η ^ (1 / 2 : ℝ) * thm13Shift η ^ (-(1 / 2 : ℝ))) *
            thm13Shift η ^ (-22 : ℝ) := by ring
      _ = (r2 + 1) * thm13Shift η ^ (-22 : ℝ) := by
          rw [← Real.rpow_add (thm13Shift_pos η), add_neg_cancel, Real.rpow_zero, mul_one]
  linarith

/-- **Formal weak-solution counterexample refuting literal sign-changing Theorem 1.3
(`\label{thm3}`, `README.md#formalization-notes` §1)**: on
$\Omega_3 = \{\tau > 0\} \subset \mathbf{H}_2$ ($Q = 6$),
for $(p, q, m_1, m_2, \gamma_1, \gamma_2) = (9/8, 9/8, 1, 1, 1, 1)$ with $\gamma_1, \gamma_2 > 0$,
$\alpha = 9$, $\Lambda = 26$, and $Q = 6 \le 8 = \Lambda - 2\alpha$, yet there exists a smooth
strictly negative pair $(u, v)$ satisfying `IsWeakSolution` on $\Omega_3$ with
$(u, v) \not=^{\mathrm{ae}} (0, 0)$. -/
theorem theorem1_3_sign_changing_counterexample :
    ∃ u v : HeisenbergGroupN 2 → ℝ,
      IsWeakSolution (verticalHalfSpace 2) (9 / 8) (9 / 8) 1 1 1 1 u v ∧
        homDim 2 ≤ criticalExp (9 / 8) (9 / 8) 1 1 1 1 - 2 * weightExp (9 / 8) (9 / 8) 1 1 ∧
        (∀ η, u η < 0 ∧ v η < 0) ∧
        ¬ (u =ᵐ[volume.restrict (verticalHalfSpace 2)] 0 ∧
          v =ᵐ[volume.restrict (verticalHalfSpace 2)] 0) := by
  have hdom : verticalHalfSpace 2 = affineHalfSpace 0 0 1 0 := by
    ext η; simp [verticalHalfSpace_def, affineHalfSpace_def, affineWeight_def]
  have hsol : IsWeakSolution (verticalHalfSpace 2) (9 / 8) (9 / 8) 1 1 1 1
      thm13Profile thm13Profile := by
    rw [hdom]
    exact isWeakSolution_of_smooth_subsolution_affineHalfSpace 0 0 1 (0, 0, 1)
      (by simp) strip_volume_verticalHalfSpace (by norm_num) zero_le_one
      contDiff_thm13Profile subsolution_thm13Profile
  have hQ : homDim 2 ≤ criticalExp (9 / 8) (9 / 8) 1 1 1 1 - 2 * weightExp (9 / 8) (9 / 8) 1 1 := by
    rw [homDim_def, criticalExp_def, weightExp_def, conjugateExp1_def, conjugateExp2_def]
    norm_num
  have hu_neg : ∀ η, thm13Profile η < 0 := fun η ↦
    neg_lt_zero.mpr (Real.rpow_pos_of_pos (thm13Shift_pos η) _)
  refine ⟨thm13Profile, thm13Profile, hsol, hQ, fun η ↦ ⟨hu_neg η, hu_neg η⟩, fun ⟨hu0, _⟩ ↦ ?_⟩
  have hτ_cont : Continuous (fun η : HeisenbergGroupN 2 ↦ η.τ) :=
    continuous_snd.comp (continuous_snd.comp HeisenbergGroupN.homeomorphProd.continuous)
  have hsup_cont : Continuous (supercriticalProfile 2) := by
    have hx : Continuous (fun η : HeisenbergGroupN 2 ↦ η.x) :=
      continuous_fst.comp HeisenbergGroupN.homeomorphProd.continuous
    have hy : Continuous (fun η : HeisenbergGroupN 2 ↦ η.y) :=
      continuous_fst.comp (continuous_snd.comp HeisenbergGroupN.homeomorphProd.continuous)
    have hbase_ne : ∀ η : HeisenbergGroupN 2, (1 : ℝ) + ‖η.x‖ ^ 2 + ‖η.y‖ ^ 2 ≠ 0 :=
      fun η ↦ by positivity
    exact ((continuous_const.add (hx.norm.pow 2)).add (hy.norm.pow 2)).rpow_const
      fun η ↦ Or.inl (hbase_ne η)
  have hf_cont : Continuous thm13Shift :=
    (contDiff_smoothShift.continuous.comp hτ_cont).add hsup_cont
  have hu_cont : Continuous thm13Profile :=
    (hf_cont.rpow_const fun η ↦ Or.inl (thm13Shift_pos η).ne').neg
  have hη₀ : (⟨0, 0, 1⟩ : HeisenbergGroupN 2) ∈ verticalHalfSpace 2 := by
    simp [verticalHalfSpace_def]
  have h0 := eqOn_zero_of_continuousOn_ae_eq_zero (isOpen_verticalHalfSpace 2)
    hu_cont.continuousOn hu0 _ hη₀
  exact (hu_neg ⟨0, 0, 1⟩).ne h0

/-- Negated universal form of Theorem 1.3 (`\label{thm3}`) when `hu_nonneg` and `hv_nonneg` are
omitted (`README.md#formalization-notes` §1). -/
theorem not_liouville_verticalHalfSpace_without_nonneg :
    ¬ (∀ (u v : HeisenbergGroupN 2 → ℝ),
      IsWeakSolution (verticalHalfSpace 2) (9 / 8) (9 / 8) 1 1 1 1 u v →
      (0 : ℝ) < 1 → (1 : ℝ) < 9 / 8 → (0 : ℝ) < 1 →
      homDim 2 ≤ criticalExp (9 / 8) (9 / 8) 1 1 1 1 - 2 * weightExp (9 / 8) (9 / 8) 1 1 →
      u =ᵐ[volume.restrict (verticalHalfSpace 2)] 0 ∧
        v =ᵐ[volume.restrict (verticalHalfSpace 2)] 0) := by
  intro hall
  obtain ⟨u, v, hsol, hQ, _, hnot0⟩ := theorem1_3_sign_changing_counterexample
  exact hnot0 (hall u v hsol zero_lt_one (by norm_num) zero_lt_one hQ)

end HalfSpaceSignChangingCounterexamples

/-! ### 5. Cesàro Dyadic Geometric-Series Counterexample (`\eqref{1-16}`,
`README.md#formalization-notes` §2) -/

section CesaroDyadicCounterexample

/-- **Formal counterexample to the Cesàro dyadic sum bound in `\eqref{1-16}`
(`README.md#formalization-notes` §2)**:
for $(N, p, q, m_1, m_2, \gamma_1, \gamma_2) = (1, 2, 3, 1, 1, 4, 0)$, all hypotheses of
Theorem 1.1 hold ($Q = 4 \le 6 = \Lambda$, $\beta_1 = -4 \le 0$), yet
$\beta_2 = (1 - \lambda_2)\gamma_2 - 2\lambda_2 + Q = 1 > 0$ and neither
$\sum_{k=n+1}^{2n} 2^{(k-1)\beta_2}$ nor $\sum_{k=n+1}^{2n} 2^{k\beta_2}$ satisfies
$\lesssim n \cdot 2^{n\beta_2}$. -/
theorem cesaroDyadic_sum_bound_counterexample :
    let p : ℝ := 2
    let q : ℝ := 3
    let m₁ : ℝ := 1
    let m₂ : ℝ := 1
    let γ₁ : ℝ := 4
    let γ₂ : ℝ := 0
    let lam₂ : ℝ := conjugateExp2 q m₁
    let β₂ : ℝ := (1 - lam₂) * γ₂ - 2 * lam₂ + homDim 1
    homDim 1 ≤ criticalExp p q m₁ m₂ γ₁ γ₂ ∧
      0 < β₂ ∧
      ¬ (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
        (∑ k ∈ Finset.Icc (n + 1) (2 * n), (2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) * β₂)) ≤
          C * (n : ℝ) * (2 : ℝ) ^ ((n : ℝ) * β₂)) ∧
      ¬ (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
        (∑ k ∈ Finset.Icc (n + 1) (2 * n), (2 : ℝ) ^ ((k : ℝ) * β₂)) ≤
          C * (n : ℝ) * (2 : ℝ) ^ ((n : ℝ) * β₂)) := by
  intro p q m₁ m₂ γ₁ γ₂ lam₂ β₂
  have hQ_val : homDim 1 = 4 := by rw [homDim_def]; norm_num
  have hcrit : criticalExp p q m₁ m₂ γ₁ γ₂ = 6 := by
    dsimp [p, q, m₁, m₂, γ₁, γ₂]; rw [criticalExp_def]; norm_num
  have hβ₂_eq : β₂ = 1 := by
    dsimp [β₂, lam₂, q, m₁]; rw [conjugateExp2_def, homDim_def]; norm_num
  have h_nat_le_two_pow : ∀ m : ℕ, (m : ℝ) ≤ (2 : ℝ) ^ m := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ one_le_two
      push_cast [pow_succ]; linarith
  have hrefute : ¬ (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (∑ k ∈ Finset.Icc (n + 1) (2 * n), (2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) * β₂)) ≤
        C * (n : ℝ) * (2 : ℝ) ^ ((n : ℝ) * β₂)) := by
    rintro ⟨C, hC_pos, hC⟩
    let m : ℕ := Nat.ceil (4 * C) + 1
    have hm1 : 1 ≤ m := by omega
    let n : ℕ := 2 * m
    have hn1 : 1 ≤ n := by omega
    have hbound := hC n hn1
    rw [hβ₂_eq] at hbound
    simp only [mul_one, Real.rpow_natCast] at hbound
    have hmem : 2 * n ∈ Finset.Icc (n + 1) (2 * n) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hsingle : (2 : ℝ) ^ (2 * n - 1) ≤
        ∑ k ∈ Finset.Icc (n + 1) (2 * n), (2 : ℝ) ^ (k - 1) :=
      Finset.single_le_sum (f := fun k : ℕ ↦ (2 : ℝ) ^ (k - 1))
        (fun _ _ ↦ pow_nonneg zero_le_two _) hmem
    have h2n_ge : (m : ℝ) ^ 2 ≤ (2 : ℝ) ^ n := by
      dsimp only [n]
      rw [pow_mul', sq, sq]
      exact mul_le_mul (h_nat_le_two_pow m) (h_nat_le_two_pow m)
        (Nat.cast_nonneg m) (pow_nonneg zero_le_two m)
    have hpow_split : (2 : ℝ) ^ n * (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (2 * n - 1) := by
      rw [← pow_add, ← two_mul]
      conv_lhs => rw [show 2 * n = (2 * n - 1) + 1 by omega, pow_succ']
    have hm_gt : 4 * C < (m : ℝ) := by
      dsimp only [m]; push_cast
      linarith [Nat.le_ceil (4 * C)]
    have hn_cast : (n : ℝ) = 2 * (m : ℝ) := by dsimp [n]; push_cast; ring
    have h2n_pos : 0 < (2 : ℝ) ^ n := pow_pos zero_lt_two n
    have h1 : 2 * ((2 : ℝ) ^ (2 * n - 1)) ≤ 2 * (C * (2 * (m : ℝ)) * (2 : ℝ) ^ n) := by
      rw [hn_cast] at hbound
      linarith [hsingle.trans hbound]
    have h2 : (m : ℝ) ^ 2 * (2 : ℝ) ^ n ≤ 4 * C * (m : ℝ) * (2 : ℝ) ^ n := by
      have := mul_le_mul_of_nonneg_right h2n_ge h2n_pos.le
      linarith [hpow_split]
    have h3 : (m : ℝ) ^ 2 ≤ 4 * C * (m : ℝ) := le_of_mul_le_mul_right h2 h2n_pos
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    nlinarith
  refine ⟨by linarith, by linarith, hrefute, ?_⟩
  rintro ⟨C, hC_pos, hC⟩
  refine hrefute ⟨C, hC_pos, fun n hn ↦ (Finset.sum_le_sum fun k _ ↦ ?_).trans (hC n hn)⟩
  rw [hβ₂_eq, mul_one, mul_one]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (by exact_mod_cast Nat.sub_le k 1)

end CesaroDyadicCounterexample

end Papers.arxiv_2106_01724
