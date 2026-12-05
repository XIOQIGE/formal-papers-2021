module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Kudryavtsev, "On the nonlocal
   Darboux transformation for the stationary axially symmetric Schr\"odinger and Helmholtz
   equations", arXiv:2101.10654 (arXiv:2101.10654v1), https://arxiv.org/abs/2101.10654, DOI:
   https://doi.org/10.1134/S0021364021060084. Original paper copyright (c) 2021 Andrey
   Kudryavtsev, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2101_10654.GeneralizedMoutard
public import Papers.arxiv_2101_10654.RadialSolutions

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Twofold Generalized Moutard Examples (`arXiv:2101.10654v1`, Section 3)

Formalization of the two explicit twofold generalized Moutard examples at $C_1 = 1$ from Section 3
of A. G. Kudryavtsev, *On the nonlocal Darboux transformation for the stationary axially symmetric
Schrödinger and Helmholtz equations* (`arXiv:2101.10654v1`): specialization bridges from the
$C_1 = 1$ family (Eq. (29) and $\tilde{Y}_1, \tilde{Y}_2, \tilde{Y}_3$) to the initial rational
potential Eq. (33) and its three seed eigenfunctions, the first transformed potential Eq. (34) with
its exact solutions and nonsingularity region, and the second transformed potential Eq. (35) with
its exact solutions and global nonsingularity on $\mathbb{R}^2$ for $C > 0$ and $K \ge 15 C$,
together with the exact normalization discrepancies (and scale-invariant repairs) in the written
intermediate factors `F` for Eqs. (19)–(20).

## Main declarations

* `Papers.arxiv_2101_10654.c1Eq1Potential`, `Papers.arxiv_2101_10654.ex1Seed1`,
  `Papers.arxiv_2101_10654.ex1Seed2`, `Papers.arxiv_2101_10654.ex2Seed2`,
  `Papers.arxiv_2101_10654.radialTransformedPotential_one_eq`,
  `Papers.arxiv_2101_10654.radialTransformedSol1_one_eq`,
  `Papers.arxiv_2101_10654.radialTransformedSol2_one_eq`,
  `Papers.arxiv_2101_10654.radialTransformedSol3_one_eq`,
  `Papers.arxiv_2101_10654.isSchrodingerSolOn_ex1Seed1`,
  `Papers.arxiv_2101_10654.isSchrodingerSolOn_ex1Seed2`,
  `Papers.arxiv_2101_10654.isSchrodingerSolOn_ex2Seed2`.
* `Papers.arxiv_2101_10654.ex1Factor`, `Papers.arxiv_2101_10654.ex1TransformedPotential`,
  `Papers.arxiv_2101_10654.ex1Factor_not_doubleMoutardFactorCond`,
  `Papers.arxiv_2101_10654.doubleMoutardFactorCond_three_mul_ex1Factor`,
  `Papers.arxiv_2101_10654.doubleMoutardPotentialLog_three_mul_ex1Factor_eq`,
  `Papers.arxiv_2101_10654.doubleMoutardPotentialLog_ex1Factor_eq`,
  `Papers.arxiv_2101_10654.ex1TransformedPotential_denom_ne_zero`,
  `Papers.arxiv_2101_10654.isSchrodingerSolOn_ex1_sol1`,
  `Papers.arxiv_2101_10654.isSchrodingerSolOn_ex1_sol2`.
* `Papers.arxiv_2101_10654.ex2Factor`, `Papers.arxiv_2101_10654.ex2Num`,
  `Papers.arxiv_2101_10654.ex2Den`, `Papers.arxiv_2101_10654.ex2TransformedPotential`,
  `Papers.arxiv_2101_10654.ex2Factor_not_doubleMoutardFactorCond`,
  `Papers.arxiv_2101_10654.doubleMoutardFactorCond_neg_half_mul_ex2Factor`,
  `Papers.arxiv_2101_10654.ex2Den_pos_of_le`,
  `Papers.arxiv_2101_10654.ex2TransformedPotential_contDiff`,
  `Papers.arxiv_2101_10654.doubleMoutardPotentialLog_neg_half_mul_ex2Factor_eq`,
  `Papers.arxiv_2101_10654.doubleMoutardPotentialLog_ex2Factor_eq`,
  `Papers.arxiv_2101_10654.isSchrodingerSolOn_ex2_sol1`,
  `Papers.arxiv_2101_10654.isSchrodingerSolOn_ex2_sol2`.

## Source correspondence

* `main.tex` (`arXiv:2101.10654v1`, Section 3):
  `` (`c1Eq1Potential`, `ex1Seed1`, `ex1Seed2`, `ex2Seed2`,
  `radialTransformedPotential_one_eq`, `radialTransformedSol1_one_eq`,
  `radialTransformedSol2_one_eq`, `radialTransformedSol3_one_eq`),
  `` (`ex1Factor`, `ex1TransformedPotential`,
  `doubleMoutardFactorCond_three_mul_ex1Factor`, `doubleMoutardPotentialLog_ex1Factor_eq`,
  `isSchrodingerSolOn_ex1_sol1`, `isSchrodingerSolOn_ex1_sol2`),
  `` and nonsingularity condition $C > 0, K \ge 15 C$ (`ex2Factor`, `ex2Num`,
  `ex2Den`, `ex2TransformedPotential`, `doubleMoutardFactorCond_neg_half_mul_ex2Factor`,
  `ex2Den_pos_of_le`, `ex2TransformedPotential_contDiff`,
  `doubleMoutardPotentialLog_ex2Factor_eq`, `isSchrodingerSolOn_ex2_sol1`,
  `isSchrodingerSolOn_ex2_sol2`).

## Formalization Notes

* In Section 3 of `arXiv:2101.10654v1` (lines 586–590 and 609–615), the unscaled factors `F`
  displayed immediately before Eqs. (34) and (35) differ by nonzero multiplicative constants from
  exact solutions of Eqs. (19)–(20): `3 * ex1Factor K` satisfies Eqs. (19)–(20) for
  `(ex1Seed1 C, ex1Seed2 C)` (rather than `ex1Factor K`), and `-(1 / 2) * ex2Factor C K` satisfies
  Eqs. (19)–(20) for `(ex1Seed2 C, ex2Seed2 C)` (rather than `ex2Factor C K`). Counterexamples are
  formalized in `ex1Factor_not_doubleMoutardFactorCond` and
  `ex2Factor_not_doubleMoutardFactorCond`; because Eq. (18) is invariant under constant rescaling
  of `F`, Eqs. (34) and (35) themselves hold without change.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2101_10654

open Filter Set TauCeti.PDE Topology
open scoped ContDiff Papers.arxiv_2101_10654

private lemma diff_div {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (h0 : g p ≠ 0) :
    DifferentiableAt ℝ (fun q ↦ f q / g q) p := by
  simpa only [div_eq_mul_inv] using hf.fun_mul (hg.fun_inv h0)

/-! ### 1. Constant-rescaling invariance of Eq. (18) and base $C_1 = 1$ potential (Eq. (33)) -/

/-- Constant-rescaling invariance of the logarithmic twofold Moutard potential: scaling `F` by a
nonzero constant `c` leaves `doubleMoutardPotentialLog u F` unchanged where `F ≠ 0`. -/
theorem doubleMoutardPotentialLog_const_mul {u F : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {c : ℝ}
    (hc : c ≠ 0) (hF : ContinuousAt F p) (hF0 : F p ≠ 0) :
    doubleMoutardPotentialLog u (fun q ↦ c * F q) p = doubleMoutardPotentialLog u F p := by
  have hlog_ev : (fun q ↦ Real.log (c * F q)) =ᶠ[𝓝 p] fun q ↦ Real.log c + Real.log (F q) := by
    filter_upwards [hF.eventually_ne hF0] with q hq0
    exact Real.log_mul hc hq0
  have hr_ev : partialRho (fun q ↦ Real.log (c * F q)) =ᶠ[𝓝 p]
      partialRho (fun q ↦ Real.log (F q)) := by
    filter_upwards [hlog_ev.eventually_nhds] with q hq
    rw [partialRho_congr_nhds hq, partialRho_def, partialRho_def]
    exact deriv_const_add (Real.log c) (f := fun r ↦ Real.log (F (r, q.2)))
  have hz_ev : partialZ (fun q ↦ Real.log (c * F q)) =ᶠ[𝓝 p]
      partialZ (fun q ↦ Real.log (F q)) := by
    filter_upwards [hlog_ev.eventually_nhds] with q hq
    rw [partialZ_congr_nhds hq, partialZ_def, partialZ_def]
    exact deriv_const_add (Real.log c) (f := fun z ↦ Real.log (F (q.1, z)))
  rw [doubleMoutardPotentialLog_def, doubleMoutardPotentialLog_def,
    partialRho_congr_nhds hr_ev, partialZ_congr_nhds hz_ev]

/-- Initial rational potential for the $C_1 = 1$ twofold Moutard examples (Eq. (33)):
$u(r, z) = -8 C / (r^2 + z^2 + C)^2$. -/
def c1Eq1Potential (C : ℝ) (p : ℝ × ℝ) : ℝ :=
  -8 * C / (p.1 ^ 2 + p.2 ^ 2 + C) ^ 2

theorem c1Eq1Potential_def (C : ℝ) (p : ℝ × ℝ) :
    c1Eq1Potential C p = -8 * C / (p.1 ^ 2 + p.2 ^ 2 + C) ^ 2 := rfl

/-- First seed eigenfunction at $C_1 = 1$:
$Y_1(r, z) = (3 (r^2 + z^2) - C) / (\sqrt{r^2 + z^2} (r^2 + z^2 + C))$. -/
def ex1Seed1 (C : ℝ) (p : ℝ × ℝ) : ℝ :=
  (3 * (p.1 ^ 2 + p.2 ^ 2) - C) / (meridionalRadius p * (p.1 ^ 2 + p.2 ^ 2 + C))

theorem ex1Seed1_def (C : ℝ) (p : ℝ × ℝ) :
    ex1Seed1 C p =
      (3 * (p.1 ^ 2 + p.2 ^ 2) - C) / (meridionalRadius p * (p.1 ^ 2 + p.2 ^ 2 + C)) := rfl

/-- Second seed eigenfunction at $C_1 = 1$ (also used as $Y_1$ in the second example):
$Y_2(r, z) = (r^2 + z^2 - 3 C) / (r^2 + z^2 + C)$. -/
def ex1Seed2 (C : ℝ) (p : ℝ × ℝ) : ℝ :=
  (p.1 ^ 2 + p.2 ^ 2 - 3 * C) / (p.1 ^ 2 + p.2 ^ 2 + C)

theorem ex1Seed2_def (C : ℝ) (p : ℝ × ℝ) :
    ex1Seed2 C p = (p.1 ^ 2 + p.2 ^ 2 - 3 * C) / (p.1 ^ 2 + p.2 ^ 2 + C) := rfl

/-- Third seed eigenfunction at $C_1 = 1$ (used as $Y_2$ in the second example):
$Y_3(r, z) = z (r^2 + z^2 + 5 C) / (r^2 + z^2 + C)$. -/
def ex2Seed2 (C : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.2 * (p.1 ^ 2 + p.2 ^ 2 + 5 * C) / (p.1 ^ 2 + p.2 ^ 2 + C)

theorem ex2Seed2_def (C : ℝ) (p : ℝ × ℝ) :
    ex2Seed2 C p = p.2 * (p.1 ^ 2 + p.2 ^ 2 + 5 * C) / (p.1 ^ 2 + p.2 ^ 2 + C) := rfl

/-- Specialization bridge from Eq. (29) to Eq. (33): setting $C_1 = 1$ in
`radialTransformedPotential C1 C` yields `c1Eq1Potential C` everywhere on $\mathbb{R}^2$. -/
theorem radialTransformedPotential_one_eq (C : ℝ) (p : ℝ × ℝ) :
    radialTransformedPotential 1 C p = c1Eq1Potential C p := by
  rw [radialTransformedPotential_def, c1Eq1Potential_def]
  simp only [sub_self, Real.rpow_zero, Real.rpow_one, one_pow, mul_one]
  ring

/-- Specialization bridge for $\tilde{Y}_1$ at $C_1 = 1$:
`radialTransformedSol1 1 C p = ex1Seed1 C p` everywhere on $\mathbb{R}^2$. -/
theorem radialTransformedSol1_one_eq (C : ℝ) (p : ℝ × ℝ) :
    radialTransformedSol1 1 C p = ex1Seed1 C p := by
  rw [radialTransformedSol1_apply, ex1Seed1_def, Real.rpow_one]
  ring

/-- Specialization bridge for $\tilde{Y}_2$ at $C_1 = 1$:
`radialTransformedSol2 1 C p = -ex1Seed2 C p` everywhere on $\mathbb{R}^2$. -/
theorem radialTransformedSol2_one_eq (C : ℝ) (p : ℝ × ℝ) :
    radialTransformedSol2 1 C p = -ex1Seed2 C p := by
  rw [radialTransformedSol2_apply, ex1Seed2_def, Real.rpow_one]
  ring

/-- Specialization bridge for $\tilde{Y}_3$ at $C_1 = 1$:
`radialTransformedSol3 1 C p = ex2Seed2 C p` everywhere on $\mathbb{R}^2$. -/
theorem radialTransformedSol3_one_eq (C : ℝ) (p : ℝ × ℝ) :
    radialTransformedSol3 1 C p = ex2Seed2 C p := by
  rw [radialTransformedSol3_apply, ex2Seed2_def, Real.rpow_one]
  ring

private lemma isOpen_c1Eq1Domain (C : ℝ) :
    IsOpen {p : ℝ × ℝ | p ∈ meridionalHalfPlane ∧ p.1 ^ 2 + p.2 ^ 2 + C ≠ 0} :=
  isOpen_meridionalHalfPlane.inter
    (isOpen_ne_fun ((continuous_fst.pow 2).add (continuous_snd.pow 2) |>.add continuous_const)
      continuous_const)

private lemma contDiffAt_sqAdd (C : ℝ) (n : ℕ∞ω) (p : ℝ × ℝ) :
    ContDiffAt ℝ n (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2 + C) p :=
  (((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).add contDiff_const).contDiffAt

private lemma partialRho_sqAdd (c : ℝ) (p : ℝ × ℝ) :
    partialRho (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2 + c) p = 2 * p.1 := by
  have hd1 : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.1 ^ 2) p :=
    (differentiableAt_fst (𝕜 := ℝ)).fun_pow 2
  have hd2 : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.2 ^ 2) p :=
    (differentiableAt_snd (𝕜 := ℝ)).fun_pow 2
  rw [partialRho_fun_add (hd1.fun_add hd2) (differentiableAt_const c),
    partialRho_fun_add hd1 hd2, partialRho_pow 2 (differentiableAt_fst (𝕜 := ℝ)),
    partialRho_fst, partialRho_comp_snd (fun z ↦ z ^ 2), partialRho_const]; ring

private lemma partialZ_sqAdd (c : ℝ) (p : ℝ × ℝ) :
    partialZ (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2 + c) p = 2 * p.2 := by
  have hd1 : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.1 ^ 2) p :=
    (differentiableAt_fst (𝕜 := ℝ)).fun_pow 2
  have hd2 : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.2 ^ 2) p :=
    (differentiableAt_snd (𝕜 := ℝ)).fun_pow 2
  rw [partialZ_fun_add (hd1.fun_add hd2) (differentiableAt_const c),
    partialZ_fun_add hd1 hd2, partialZ_comp_fst (fun r ↦ r ^ 2),
    partialZ_pow 2 (differentiableAt_snd (𝕜 := ℝ)), partialZ_snd, partialZ_const]; ring

private lemma contDiffAt_ex1Seed1 {C : ℝ} {n : ℕ∞ω} {p : ℝ × ℝ}
    (hp : p ∈ meridionalHalfPlane) (hD : p.1 ^ 2 + p.2 ^ 2 + C ≠ 0) :
    ContDiffAt ℝ n (ex1Seed1 C) p := by
  have hR : 0 < meridionalRadius p := meridionalRadius_pos hp
  have hnum : ContDiffAt ℝ n (fun q : ℝ × ℝ ↦ 3 * (q.1 ^ 2 + q.2 ^ 2) - C) p :=
    ((contDiff_const.mul ((contDiff_fst.pow 2).add (contDiff_snd.pow 2))).sub
      contDiff_const).contDiffAt
  exact hnum.div ((contDiffAt_meridionalRadius hp).mul (contDiffAt_sqAdd C n p))
    (mul_ne_zero hR.ne' hD)

private lemma contDiffAt_ex1Seed2 {C : ℝ} {n : ℕ∞ω} {p : ℝ × ℝ}
    (hD : p.1 ^ 2 + p.2 ^ 2 + C ≠ 0) :
    ContDiffAt ℝ n (ex1Seed2 C) p :=
  ((((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).sub contDiff_const).contDiffAt).div
    (contDiffAt_sqAdd C n p) hD

private lemma contDiffAt_ex2Seed2 {C : ℝ} {n : ℕ∞ω} {p : ℝ × ℝ}
    (hD : p.1 ^ 2 + p.2 ^ 2 + C ≠ 0) :
    ContDiffAt ℝ n (ex2Seed2 C) p :=
  (contDiff_snd.mul (((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).add
    contDiff_const)).contDiffAt.div (contDiffAt_sqAdd C n p) hD

private lemma partialRho_ex1Seed1 {C : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ meridionalHalfPlane) (hD : p.1 ^ 2 + p.2 ^ 2 + C ≠ 0) :
    partialRho (ex1Seed1 C) p =
      p.1 * (C ^ 2 + 6 * C * (p.1 ^ 2 + p.2 ^ 2) - 3 * (p.1 ^ 2 + p.2 ^ 2) ^ 2) /
        (meridionalRadius p ^ 3 * (p.1 ^ 2 + p.2 ^ 2 + C) ^ 2) := by
  have hR : 0 < meridionalRadius p := meridionalRadius_pos hp
  have hRsq : meridionalRadius p ^ 2 = p.1 ^ 2 + p.2 ^ 2 := meridionalRadius_sq p
  have hnum_d : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ 3 * (q.1 ^ 2 + q.2 ^ 2) - C) p :=
    (((contDiff_const.mul ((contDiff_fst.pow 2).add (contDiff_snd.pow 2))).sub
      contDiff_const).contDiffAt (n := 1)).differentiableAt one_ne_zero
  have hR_d : DifferentiableAt ℝ meridionalRadius p :=
    (contDiffAt_meridionalRadius (n := 1) hp).differentiableAt one_ne_zero
  have hD_d : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2 + C) p :=
    (contDiffAt_sqAdd C 1 p).differentiableAt one_ne_zero
  have hnum_r : partialRho (fun q : ℝ × ℝ ↦ 3 * (q.1 ^ 2 + q.2 ^ 2) - C) p = 6 * p.1 := by
    have hsq_d : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2) p :=
      ((differentiableAt_fst (𝕜 := ℝ)).fun_pow 2).fun_add
        ((differentiableAt_snd (𝕜 := ℝ)).fun_pow 2)
    rw [partialRho_sub ((differentiableAt_const 3).fun_mul hsq_d) (differentiableAt_const C),
      partialRho_const_mul, partialRho_const,
      show (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2) = fun q ↦ q.1 ^ 2 + q.2 ^ 2 + 0 by ext; ring,
      partialRho_sqAdd 0 p]; ring
  rw [show ex1Seed1 C = fun q ↦ (3 * (q.1 ^ 2 + q.2 ^ 2) - C) /
      (meridionalRadius q * (q.1 ^ 2 + q.2 ^ 2 + C)) from rfl,
    partialRho_div hnum_d (hR_d.fun_mul hD_d) (mul_ne_zero hR.ne' hD),
    hnum_r, partialRho_mul hR_d hD_d, partialRho_meridionalRadius hp, partialRho_sqAdd C p]
  field_simp [hR.ne', hD]
  rw [hRsq]; ring

private lemma partialZ_ex1Seed1 {C : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ meridionalHalfPlane) (hD : p.1 ^ 2 + p.2 ^ 2 + C ≠ 0) :
    partialZ (ex1Seed1 C) p =
      p.2 * (C ^ 2 + 6 * C * (p.1 ^ 2 + p.2 ^ 2) - 3 * (p.1 ^ 2 + p.2 ^ 2) ^ 2) /
        (meridionalRadius p ^ 3 * (p.1 ^ 2 + p.2 ^ 2 + C) ^ 2) := by
  have hR : 0 < meridionalRadius p := meridionalRadius_pos hp
  have hRsq : meridionalRadius p ^ 2 = p.1 ^ 2 + p.2 ^ 2 := meridionalRadius_sq p
  have hnum_d : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ 3 * (q.1 ^ 2 + q.2 ^ 2) - C) p :=
    (((contDiff_const.mul ((contDiff_fst.pow 2).add (contDiff_snd.pow 2))).sub
      contDiff_const).contDiffAt (n := 1)).differentiableAt one_ne_zero
  have hR_d : DifferentiableAt ℝ meridionalRadius p :=
    (contDiffAt_meridionalRadius (n := 1) hp).differentiableAt one_ne_zero
  have hD_d : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2 + C) p :=
    (contDiffAt_sqAdd C 1 p).differentiableAt one_ne_zero
  have hnum_z : partialZ (fun q : ℝ × ℝ ↦ 3 * (q.1 ^ 2 + q.2 ^ 2) - C) p = 6 * p.2 := by
    have hsq_d : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2) p :=
      ((differentiableAt_fst (𝕜 := ℝ)).fun_pow 2).fun_add
        ((differentiableAt_snd (𝕜 := ℝ)).fun_pow 2)
    rw [partialZ_sub ((differentiableAt_const 3).fun_mul hsq_d) (differentiableAt_const C),
      partialZ_const_mul, partialZ_const,
      show (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2) = fun q ↦ q.1 ^ 2 + q.2 ^ 2 + 0 by ext; ring,
      partialZ_sqAdd 0 p]; ring
  rw [show ex1Seed1 C = fun q ↦ (3 * (q.1 ^ 2 + q.2 ^ 2) - C) /
      (meridionalRadius q * (q.1 ^ 2 + q.2 ^ 2 + C)) from rfl,
    partialZ_div hnum_d (hR_d.fun_mul hD_d) (mul_ne_zero hR.ne' hD),
    hnum_z, partialZ_mul hR_d hD_d, partialZ_meridionalRadius hp, partialZ_sqAdd C p]
  field_simp [hR.ne', hD]
  rw [hRsq]; ring

private lemma partialRho_ex1Seed2 {C : ℝ} {p : ℝ × ℝ} (hD : p.1 ^ 2 + p.2 ^ 2 + C ≠ 0) :
    partialRho (ex1Seed2 C) p = 8 * C * p.1 / (p.1 ^ 2 + p.2 ^ 2 + C) ^ 2 := by
  have hN_d : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2 + -(3 * C)) p :=
    (contDiffAt_sqAdd (-(3 * C)) 1 p).differentiableAt one_ne_zero
  have hD_d : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2 + C) p :=
    (contDiffAt_sqAdd C 1 p).differentiableAt one_ne_zero
  rw [show ex1Seed2 C = fun q ↦ (q.1 ^ 2 + q.2 ^ 2 + -(3 * C)) / (q.1 ^ 2 + q.2 ^ 2 + C) by
      ext q; rw [ex1Seed2_def]; ring,
    partialRho_div hN_d hD_d hD, partialRho_sqAdd (-(3 * C)) p, partialRho_sqAdd C p]
  field_simp [hD]; ring

private lemma partialZ_ex1Seed2 {C : ℝ} {p : ℝ × ℝ} (hD : p.1 ^ 2 + p.2 ^ 2 + C ≠ 0) :
    partialZ (ex1Seed2 C) p = 8 * C * p.2 / (p.1 ^ 2 + p.2 ^ 2 + C) ^ 2 := by
  have hN_d : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2 + -(3 * C)) p :=
    (contDiffAt_sqAdd (-(3 * C)) 1 p).differentiableAt one_ne_zero
  have hD_d : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2 + C) p :=
    (contDiffAt_sqAdd C 1 p).differentiableAt one_ne_zero
  rw [show ex1Seed2 C = fun q ↦ (q.1 ^ 2 + q.2 ^ 2 + -(3 * C)) / (q.1 ^ 2 + q.2 ^ 2 + C) by
      ext q; rw [ex1Seed2_def]; ring,
    partialZ_div hN_d hD_d hD, partialZ_sqAdd (-(3 * C)) p, partialZ_sqAdd C p]
  field_simp [hD]; ring

private lemma partialRho_ex2Seed2 {C : ℝ} {p : ℝ × ℝ} (hD : p.1 ^ 2 + p.2 ^ 2 + C ≠ 0) :
    partialRho (ex2Seed2 C) p = -8 * C * p.1 * p.2 / (p.1 ^ 2 + p.2 ^ 2 + C) ^ 2 := by
  have hD_d : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2 + C) p :=
    (contDiffAt_sqAdd C 1 p).differentiableAt one_ne_zero
  have h5_d : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2 + 5 * C) p :=
    (contDiffAt_sqAdd (5 * C) 1 p).differentiableAt one_ne_zero
  rw [show ex2Seed2 C = fun q ↦
      q.2 * (q.1 ^ 2 + q.2 ^ 2 + 5 * C) / (q.1 ^ 2 + q.2 ^ 2 + C) from rfl,
    partialRho_div ((differentiableAt_snd (𝕜 := ℝ)).fun_mul h5_d) hD_d hD,
    partialRho_mul (differentiableAt_snd (𝕜 := ℝ)) h5_d, partialRho_snd,
    partialRho_sqAdd (5 * C) p, partialRho_sqAdd C p]
  field_simp [hD]; ring

private lemma partialZ_ex2Seed2 {C : ℝ} {p : ℝ × ℝ} (hD : p.1 ^ 2 + p.2 ^ 2 + C ≠ 0) :
    partialZ (ex2Seed2 C) p =
      ((p.1 ^ 2 + p.2 ^ 2 + C) ^ 2 + 4 * C * (p.1 ^ 2 - p.2 ^ 2 + C)) /
        (p.1 ^ 2 + p.2 ^ 2 + C) ^ 2 := by
  have hD_d : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2 + C) p :=
    (contDiffAt_sqAdd C 1 p).differentiableAt one_ne_zero
  have h5_d : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2 + 5 * C) p :=
    (contDiffAt_sqAdd (5 * C) 1 p).differentiableAt one_ne_zero
  rw [show ex2Seed2 C = fun q ↦
      q.2 * (q.1 ^ 2 + q.2 ^ 2 + 5 * C) / (q.1 ^ 2 + q.2 ^ 2 + C) from rfl,
    partialZ_div ((differentiableAt_snd (𝕜 := ℝ)).fun_mul h5_d) hD_d hD,
    partialZ_mul (differentiableAt_snd (𝕜 := ℝ)) h5_d, partialZ_snd,
    partialZ_sqAdd (5 * C) p, partialZ_sqAdd C p]
  field_simp [hD]; ring

private lemma subset_radialPotentialDomain_one (C : ℝ) :
    {p : ℝ × ℝ | p ∈ meridionalHalfPlane ∧ p.1 ^ 2 + p.2 ^ 2 + C ≠ 0} ⊆
      radialPotentialDomain 1 C := fun _ ⟨hp, hD⟩ ↦ by
  rw [mem_radialPotentialDomain_iff, Real.rpow_one]; exact ⟨hp, hD⟩

/-- The first $C_1 = 1$ seed eigenfunction `ex1Seed1 C` solves Eq. (1) with potential
`c1Eq1Potential C` (Eq. (33)) everywhere on `{p ∈ meridionalHalfPlane | p.1^2 + p.2^2 + C ≠ 0}`. -/
theorem isSchrodingerSolOn_ex1Seed1 (C : ℝ) :
    IsSchrodingerSolOn (c1Eq1Potential C) (ex1Seed1 C)
      {p : ℝ × ℝ | p ∈ meridionalHalfPlane ∧ p.1 ^ 2 + p.2 ^ 2 + C ≠ 0} := fun p hp ↦ by
  have hsol := isSchrodingerSolOn_radialTransformedSol1 1 C p
    (subset_radialPotentialDomain_one C hp)
  have hcongr := schrodingerOp_congr_open (isOpen_c1Eq1Domain C)
    (fun q _ ↦ radialTransformedPotential_one_eq C q)
    (fun q _ ↦ radialTransformedSol1_one_eq C q) hp
  exact hcongr.symm.trans hsol

/-- The second $C_1 = 1$ seed eigenfunction `ex1Seed2 C` solves Eq. (1) with potential
`c1Eq1Potential C` (Eq. (33)) everywhere on `{p ∈ meridionalHalfPlane | p.1^2 + p.2^2 + C ≠ 0}`. -/
theorem isSchrodingerSolOn_ex1Seed2 (C : ℝ) :
    IsSchrodingerSolOn (c1Eq1Potential C) (ex1Seed2 C)
      {p : ℝ × ℝ | p ∈ meridionalHalfPlane ∧ p.1 ^ 2 + p.2 ^ 2 + C ≠ 0} := fun p hp ↦ by
  have hsol := (isSchrodingerSolOn_radialTransformedSol2 1 C).neg p
    (subset_radialPotentialDomain_one C hp)
  have hcongr := schrodingerOp_congr_open (isOpen_c1Eq1Domain C)
    (fun q _ ↦ radialTransformedPotential_one_eq C q)
    (fun q _ ↦ show -radialTransformedSol2 1 C q = ex1Seed2 C q by
      rw [radialTransformedSol2_one_eq C q]; ring) hp
  exact hcongr.symm.trans hsol

/-- The third $C_1 = 1$ seed eigenfunction `ex2Seed2 C` solves Eq. (1) with potential
`c1Eq1Potential C` (Eq. (33)) everywhere on `{p ∈ meridionalHalfPlane | p.1^2 + p.2^2 + C ≠ 0}`. -/
theorem isSchrodingerSolOn_ex2Seed2 (C : ℝ) :
    IsSchrodingerSolOn (c1Eq1Potential C) (ex2Seed2 C)
      {p : ℝ × ℝ | p ∈ meridionalHalfPlane ∧ p.1 ^ 2 + p.2 ^ 2 + C ≠ 0} := fun p hp ↦ by
  have hsol := isSchrodingerSolOn_radialTransformedSol3 1 C p
    (subset_radialPotentialDomain_one C hp)
  have hcongr := schrodingerOp_congr_open (isOpen_c1Eq1Domain C)
    (fun q _ ↦ radialTransformedPotential_one_eq C q)
    (fun q _ ↦ radialTransformedSol3_one_eq C q) hp
  exact hcongr.symm.trans hsol

/-! ### 2. First twofold Moutard example (Eq. (34)) and Erratum 1 -/

/-- Factor function written in the first twofold Moutard example:
$F(r, z) = z / \sqrt{r^2 + z^2} + K$. -/
def ex1Factor (K : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.2 / meridionalRadius p + K

theorem ex1Factor_def (K : ℝ) (p : ℝ × ℝ) :
    ex1Factor K p = p.2 / meridionalRadius p + K := rfl

/-- Transformed solvable potential of the first twofold Moutard example (Eq. (34)):
$\tilde{\tilde{u}}(r, z) = -8 C / (r^2 + z^2 + C)^2 +
2 (K z + \sqrt{r^2 + z^2}) / ((z + \sqrt{r^2 + z^2} K)^2 \sqrt{r^2 + z^2})$. -/
def ex1TransformedPotential (C K : ℝ) (p : ℝ × ℝ) : ℝ :=
  -8 * C / (p.1 ^ 2 + p.2 ^ 2 + C) ^ 2 +
    2 * (K * p.2 + meridionalRadius p) /
      ((p.2 + meridionalRadius p * K) ^ 2 * meridionalRadius p)

theorem ex1TransformedPotential_def (C K : ℝ) (p : ℝ × ℝ) :
    ex1TransformedPotential C K p =
      -8 * C / (p.1 ^ 2 + p.2 ^ 2 + C) ^ 2 +
        2 * (K * p.2 + meridionalRadius p) /
          ((p.2 + meridionalRadius p * K) ^ 2 * meridionalRadius p) := rfl

private lemma contDiffAt_ex1Factor {K : ℝ} {n : ℕ∞ω} {p : ℝ × ℝ}
    (hp : p ∈ meridionalHalfPlane) :
    ContDiffAt ℝ n (ex1Factor K) p :=
  (contDiffAt_snd.div (contDiffAt_meridionalRadius hp) (meridionalRadius_pos hp).ne').add
    contDiffAt_const

private lemma partialRho_ex1Factor {K : ℝ} {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    partialRho (ex1Factor K) p = -p.1 * p.2 / meridionalRadius p ^ 3 := by
  have hR : 0 < meridionalRadius p := meridionalRadius_pos hp
  have hR_d := (contDiffAt_meridionalRadius (n := 1) hp).differentiableAt one_ne_zero
  have hsnd_d : DifferentiableAt ℝ (Prod.snd : ℝ × ℝ → ℝ) p := differentiableAt_snd
  rw [show ex1Factor K = fun q ↦ q.2 / meridionalRadius q + K from rfl,
    partialRho_fun_add (diff_div hsnd_d hR_d hR.ne') (differentiableAt_const K),
    partialRho_const, partialRho_div hsnd_d hR_d hR.ne',
    partialRho_snd, partialRho_meridionalRadius hp]
  field_simp [hR.ne']; ring

private lemma partialZ_ex1Factor {K : ℝ} {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    partialZ (ex1Factor K) p = p.1 ^ 2 / meridionalRadius p ^ 3 := by
  have hR : 0 < meridionalRadius p := meridionalRadius_pos hp
  have hRsq : meridionalRadius p ^ 2 = p.1 ^ 2 + p.2 ^ 2 := meridionalRadius_sq p
  have hR_d := (contDiffAt_meridionalRadius (n := 1) hp).differentiableAt one_ne_zero
  have hsnd_d : DifferentiableAt ℝ (Prod.snd : ℝ × ℝ → ℝ) p := differentiableAt_snd
  rw [show ex1Factor K = fun q ↦ q.2 / meridionalRadius q + K from rfl,
    partialZ_fun_add (diff_div hsnd_d hR_d hR.ne') (differentiableAt_const K),
    partialZ_const, partialZ_div hsnd_d hR_d hR.ne',
    partialZ_snd, partialZ_meridionalRadius hp]
  field_simp [hR.ne']
  linear_combination hRsq

/-- **Repaired Eqs. (19)–(20) for Example 1**: multiplying `ex1Factor K` by `3` yields an exact
solution of `doubleMoutardFactorCond (ex1Seed1 C) (ex1Seed2 C)` on
`{p ∈ meridionalHalfPlane | p.1^2 + p.2^2 + C ≠ 0}`. -/
theorem doubleMoutardFactorCond_three_mul_ex1Factor (C K : ℝ) :
    doubleMoutardFactorCond (ex1Seed1 C) (ex1Seed2 C) (fun q ↦ 3 * ex1Factor K q)
      {p : ℝ × ℝ | p ∈ meridionalHalfPlane ∧ p.1 ^ 2 + p.2 ^ 2 + C ≠ 0} := by
  rintro p ⟨hp, hD⟩
  have hR : 0 < meridionalRadius p := meridionalRadius_pos hp
  have hRsq : meridionalRadius p ^ 2 = p.1 ^ 2 + p.2 ^ 2 := meridionalRadius_sq p
  rw [partialZ_const_mul, partialRho_const_mul,
    partialZ_ex1Factor hp, partialRho_ex1Factor hp,
    partialRho_ex1Seed1 hp hD, partialZ_ex1Seed1 hp hD,
    partialRho_ex1Seed2 hD, partialZ_ex1Seed2 hD,
    ex1Seed1_def, ex1Seed2_def]
  constructor
  · field_simp [hR.ne', hD]
    rw [hRsq]; ring
  · field_simp [hR.ne', hD]
    rw [hRsq]; ring

/-- **Erratum 1 counterexample (Example 1 factor normalization)**: for $C = 1$, $K = 2$, and
$p = (1, 0) \in \mathrm{meridionalHalfPlane}$ (where $r^2 + z^2 + C = 2 > 0$ and $F(1, 0) = 2 \neq
0$), $\partial_z F(1, 0) = 1$ whereas the right-hand side of Eq. (19) equals $3$; hence the
unscaled `ex1Factor 2` does not satisfy `doubleMoutardFactorCond (ex1Seed1 1) (ex1Seed2 1)` on
`meridionalHalfPlane`. -/
theorem ex1Factor_not_doubleMoutardFactorCond :
    partialZ (ex1Factor 2) (1, 0) = 1 ∧
      (1 : ℝ) * (partialRho (ex1Seed2 1) (1, 0) * ex1Seed1 1 (1, 0) -
        ex1Seed2 1 (1, 0) * partialRho (ex1Seed1 1) (1, 0)) = 3 ∧
      ¬ doubleMoutardFactorCond (ex1Seed1 1) (ex1Seed2 1) (ex1Factor 2) meridionalHalfPlane := by
  have hp : ((1 : ℝ), (0 : ℝ)) ∈ meridionalHalfPlane := by simp
  have hD : (1 : ℝ) ^ 2 + (0 : ℝ) ^ 2 + 1 ≠ 0 := by norm_num
  have hR1 : meridionalRadius (1, 0) = 1 := by simp [meridionalRadius_def]
  have hFz : partialZ (ex1Factor 2) (1, 0) = 1 := by
    rw [partialZ_ex1Factor hp, hR1]; norm_num
  have hcond3 := (doubleMoutardFactorCond_three_mul_ex1Factor 1 2 (1, 0) ⟨hp, hD⟩).1
  rw [partialZ_const_mul, hFz] at hcond3
  have hrhs : (1 : ℝ) * (partialRho (ex1Seed2 1) (1, 0) * ex1Seed1 1 (1, 0) -
      ex1Seed2 1 (1, 0) * partialRho (ex1Seed1 1) (1, 0)) = 3 := by linarith
  refine ⟨hFz, hrhs, fun h ↦ ?_⟩
  have h1 := (h (1, 0) hp).1
  linarith

/-- Exact equivalence between Eq. (18) applied to the repaired factor `3 * ex1Factor K` and
Eq. (34) (`ex1TransformedPotential C K`). -/
theorem doubleMoutardPotentialLog_three_mul_ex1Factor_eq {C K : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ meridionalHalfPlane) (hD : p.1 ^ 2 + p.2 ^ 2 + C ≠ 0)
    (hK : p.2 + meridionalRadius p * K ≠ 0) :
    doubleMoutardPotentialLog (c1Eq1Potential C) (fun q ↦ 3 * ex1Factor K q) p =
      ex1TransformedPotential C K p := by
  have hR : 0 < meridionalRadius p := meridionalRadius_pos hp
  have hRsq : meridionalRadius p ^ 2 = p.1 ^ 2 + p.2 ^ 2 := meridionalRadius_sq p
  have hR3 : meridionalRadius p ^ 3 = (p.1 ^ 2 + p.2 ^ 2) * meridionalRadius p := by
    calc meridionalRadius p ^ 3 = meridionalRadius p ^ 2 * meridionalRadius p := by ring
      _ = (p.1 ^ 2 + p.2 ^ 2) * meridionalRadius p := by rw [hRsq]
  have hF0 : ex1Factor K p ≠ 0 := by
    rw [ex1Factor_def]
    intro h
    apply hK
    field_simp [hR.ne'] at h
    linarith
  have h3F0 : 3 * ex1Factor K p ≠ 0 := mul_ne_zero (by norm_num) hF0
  have hcond := doubleMoutardFactorCond_three_mul_ex1Factor C K
  rw [doubleMoutardPotentialLog_eq_explicit (isOpen_c1Eq1Domain C) ⟨hp, hD⟩
      (contDiffAt_ex1Seed1 hp hD) (contDiffAt_ex1Seed2 hD)
      (contDiffAt_const.mul (contDiffAt_ex1Factor hp)) h3F0 hcond,
    doubleMoutardPotentialExplicit_def,
    partialRho_ex1Seed1 hp hD, partialZ_ex1Seed1 hp hD,
    partialRho_ex1Seed2 hD, partialZ_ex1Seed2 hD,
    c1Eq1Potential_def, ex1Seed1_def, ex1Seed2_def, ex1Factor_def, ex1TransformedPotential_def]
  have hF_eq : p.2 / meridionalRadius p + K =
      (p.2 + meridionalRadius p * K) / meridionalRadius p := by
    field_simp [hR.ne']
  have hR4 : meridionalRadius p ^ 4 = (p.1 ^ 2 + p.2 ^ 2) ^ 2 := by
    calc meridionalRadius p ^ 4 = (meridionalRadius p ^ 2) ^ 2 := by ring
      _ = (p.1 ^ 2 + p.2 ^ 2) ^ 2 := by rw [hRsq]
  have hR5 : meridionalRadius p ^ 5 = (p.1 ^ 2 + p.2 ^ 2) ^ 2 * meridionalRadius p := by
    calc meridionalRadius p ^ 5 = (meridionalRadius p ^ 2) ^ 2 * meridionalRadius p := by ring
      _ = (p.1 ^ 2 + p.2 ^ 2) ^ 2 * meridionalRadius p := by rw [hRsq]
  have hR6 : meridionalRadius p ^ 6 = (p.1 ^ 2 + p.2 ^ 2) ^ 3 := by
    calc meridionalRadius p ^ 6 = (meridionalRadius p ^ 2) ^ 3 := by ring
      _ = (p.1 ^ 2 + p.2 ^ 2) ^ 3 := by rw [hRsq]
  rw [hF_eq]
  field_simp [hR.ne', hD, hK]
  ring_nf
  rw [hR6, hR5, hR4, hR3, hRsq]
  ring

/-- Exact equivalence between Eq. (18) applied directly to `ex1Factor K` and Eq. (34)
(`ex1TransformedPotential C K`), following from scale invariance of `doubleMoutardPotentialLog`. -/
theorem doubleMoutardPotentialLog_ex1Factor_eq {C K : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ meridionalHalfPlane) (hD : p.1 ^ 2 + p.2 ^ 2 + C ≠ 0)
    (hK : p.2 + meridionalRadius p * K ≠ 0) :
    doubleMoutardPotentialLog (c1Eq1Potential C) (ex1Factor K) p =
      ex1TransformedPotential C K p := by
  have hR : 0 < meridionalRadius p := meridionalRadius_pos hp
  have hF0 : ex1Factor K p ≠ 0 := by
    rw [ex1Factor_def]
    intro h
    apply hK
    field_simp [hR.ne'] at h
    linarith
  rw [← doubleMoutardPotentialLog_const_mul (c := 3) (by norm_num)
      (contDiffAt_ex1Factor (n := 0) hp).continuousAt hF0]
  exact doubleMoutardPotentialLog_three_mul_ex1Factor_eq hp hD hK

/-- Nonsingularity of the denominators of `ex1TransformedPotential C K` on the entire meridional
half-plane whenever `0 < C` and `1 ≤ |K|`. -/
theorem ex1TransformedPotential_denom_ne_zero {C K : ℝ} (hC : 0 < C) (hK : 1 ≤ |K|)
    {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    p.1 ^ 2 + p.2 ^ 2 + C ≠ 0 ∧ p.2 + meridionalRadius p * K ≠ 0 := by
  have hR : 0 < meridionalRadius p := meridionalRadius_pos hp
  have hlt : |p.2| < meridionalRadius p := abs_snd_lt_meridionalRadius hp
  refine ⟨by positivity, fun h ↦ ?_⟩
  have heq : p.2 = -(meridionalRadius p * K) := by linarith
  have habs : |p.2| = meridionalRadius p * |K| := by
    rw [heq, abs_neg, abs_mul, abs_of_pos hR]
  nlinarith

/-- First exact solution $\tilde{\tilde{Y}}_1 = Y_1 / F$ of Eq. (1) for the transformed potential
Eq. (34) (`ex1TransformedPotential C K`). -/
theorem isSchrodingerSolOn_ex1_sol1 (C K : ℝ) :
    IsSchrodingerSolOn (ex1TransformedPotential C K) (fun q ↦ ex1Seed1 C q / ex1Factor K q)
      {p : ℝ × ℝ | p ∈ meridionalHalfPlane ∧ p.1 ^ 2 + p.2 ^ 2 + C ≠ 0 ∧
        p.2 + meridionalRadius p * K ≠ 0} := by
  let Ω : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | p ∈ meridionalHalfPlane ∧ p.1 ^ 2 + p.2 ^ 2 + C ≠ 0 ∧
      p.2 + meridionalRadius p * K ≠ 0}
  have hΩ_open : IsOpen Ω := by
    have hset : Ω = {p : ℝ × ℝ | p ∈ meridionalHalfPlane ∧ p.1 ^ 2 + p.2 ^ 2 + C ≠ 0} ∩
        {p : ℝ × ℝ | p.2 + meridionalRadius p * K ≠ 0} := by
      ext p; constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
    rw [hset]
    exact (isOpen_c1Eq1Domain C).inter
      (isOpen_ne_fun
        (continuous_snd.add
          ((Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))).mul
            (continuous_const (y := K))))
        (continuous_const (y := (0 : ℝ))))
  have hΩ_subM : Ω ⊆ meridionalHalfPlane := fun _ hp ↦ hp.1
  have hΩ_subD : Ω ⊆ {p : ℝ × ℝ | p ∈ meridionalHalfPlane ∧ p.1 ^ 2 + p.2 ^ 2 + C ≠ 0} :=
    fun _ hp ↦ ⟨hp.1, hp.2.1⟩
  have hF0 : ∀ p ∈ Ω, 3 * ex1Factor K p ≠ 0 := fun p hp ↦ by
    have hR := meridionalRadius_pos hp.1
    refine mul_ne_zero (by norm_num) fun h ↦ hp.2.2 ?_
    rw [ex1Factor_def] at h; field_simp [hR.ne'] at h; linarith
  have hsol := isSchrodingerSolOn_div_factor_fst hΩ_open hΩ_subM
    (fun p hp ↦ (contDiffAt_ex1Seed1 hp.1 hp.2.1).contDiffWithinAt)
    (fun p hp ↦ (contDiffAt_ex1Seed2 hp.2.1).contDiffWithinAt)
    (fun p hp ↦ (contDiffAt_const.mul (contDiffAt_ex1Factor hp.1)).contDiffWithinAt)
    hF0 ((isSchrodingerSolOn_ex1Seed1 C).mono hΩ_subD)
    (fun p hp ↦ doubleMoutardFactorCond_three_mul_ex1Factor C K p (hΩ_subD hp))
  have hsol3 := hsol.const_mul 3
  intro p hp
  have hpot : EqOn (doubleMoutardPotentialLog (c1Eq1Potential C) (fun q ↦ 3 * ex1Factor K q))
      (ex1TransformedPotential C K) Ω :=
    fun q hq ↦ doubleMoutardPotentialLog_three_mul_ex1Factor_eq hq.1 hq.2.1 hq.2.2
  have hwav : EqOn (fun q ↦ 3 * (ex1Seed1 C q / (3 * ex1Factor K q)))
      (fun q ↦ ex1Seed1 C q / ex1Factor K q) Ω := fun q _ ↦ by ring
  exact (schrodingerOp_congr_open hΩ_open hpot hwav hp).symm.trans (hsol3 p hp)

/-- Second exact solution $\tilde{\tilde{Y}}_2 = Y_2 / F$ of Eq. (1) for the transformed potential
Eq. (34) (`ex1TransformedPotential C K`). -/
theorem isSchrodingerSolOn_ex1_sol2 (C K : ℝ) :
    IsSchrodingerSolOn (ex1TransformedPotential C K) (fun q ↦ ex1Seed2 C q / ex1Factor K q)
      {p : ℝ × ℝ | p ∈ meridionalHalfPlane ∧ p.1 ^ 2 + p.2 ^ 2 + C ≠ 0 ∧
        p.2 + meridionalRadius p * K ≠ 0} := by
  let Ω : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | p ∈ meridionalHalfPlane ∧ p.1 ^ 2 + p.2 ^ 2 + C ≠ 0 ∧
      p.2 + meridionalRadius p * K ≠ 0}
  have hΩ_open : IsOpen Ω := by
    have hset : Ω = {p : ℝ × ℝ | p ∈ meridionalHalfPlane ∧ p.1 ^ 2 + p.2 ^ 2 + C ≠ 0} ∩
        {p : ℝ × ℝ | p.2 + meridionalRadius p * K ≠ 0} := by
      ext p; constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
    rw [hset]
    exact (isOpen_c1Eq1Domain C).inter
      (isOpen_ne_fun
        (continuous_snd.add
          ((Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))).mul
            (continuous_const (y := K))))
        (continuous_const (y := (0 : ℝ))))
  have hΩ_subM : Ω ⊆ meridionalHalfPlane := fun _ hp ↦ hp.1
  have hΩ_subD : Ω ⊆ {p : ℝ × ℝ | p ∈ meridionalHalfPlane ∧ p.1 ^ 2 + p.2 ^ 2 + C ≠ 0} :=
    fun _ hp ↦ ⟨hp.1, hp.2.1⟩
  have hF0 : ∀ p ∈ Ω, 3 * ex1Factor K p ≠ 0 := fun p hp ↦ by
    have hR := meridionalRadius_pos hp.1
    refine mul_ne_zero (by norm_num) fun h ↦ hp.2.2 ?_
    rw [ex1Factor_def] at h; field_simp [hR.ne'] at h; linarith
  have hsol := isSchrodingerSolOn_div_factor_snd hΩ_open hΩ_subM
    (fun p hp ↦ (contDiffAt_ex1Seed1 hp.1 hp.2.1).contDiffWithinAt)
    (fun p hp ↦ (contDiffAt_ex1Seed2 hp.2.1).contDiffWithinAt)
    (fun p hp ↦ (contDiffAt_const.mul (contDiffAt_ex1Factor hp.1)).contDiffWithinAt)
    hF0 ((isSchrodingerSolOn_ex1Seed2 C).mono hΩ_subD)
    (fun p hp ↦ doubleMoutardFactorCond_three_mul_ex1Factor C K p (hΩ_subD hp))
  have hsol3 := hsol.const_mul 3
  intro p hp
  have hpot : EqOn (doubleMoutardPotentialLog (c1Eq1Potential C) (fun q ↦ 3 * ex1Factor K q))
      (ex1TransformedPotential C K) Ω :=
    fun q hq ↦ doubleMoutardPotentialLog_three_mul_ex1Factor_eq hq.1 hq.2.1 hq.2.2
  have hwav : EqOn (fun q ↦ 3 * (ex1Seed2 C q / (3 * ex1Factor K q)))
      (fun q ↦ ex1Seed2 C q / ex1Factor K q) Ω := fun q _ ↦ by ring
  exact (schrodingerOp_congr_open hΩ_open hpot hwav hp).symm.trans (hsol3 p hp)

/-! ### 3. Second twofold Moutard example (Eq. (35)), nonsingularity, and Erratum 2 -/

/-- Factor function written in the second twofold Moutard example:
$F(r, z) = (r^4 + (z^2 - 15 C) r^2) / (r^2 + z^2 + C) + K$. -/
def ex2Factor (C K : ℝ) (p : ℝ × ℝ) : ℝ :=
  (p.1 ^ 4 + (p.2 ^ 2 - 15 * C) * p.1 ^ 2) / (p.1 ^ 2 + p.2 ^ 2 + C) + K

theorem ex2Factor_def (C K : ℝ) (p : ℝ × ℝ) :
    ex2Factor C K p =
      (p.1 ^ 4 + (p.2 ^ 2 - 15 * C) * p.1 ^ 2) / (p.1 ^ 2 + p.2 ^ 2 + C) + K := rfl

/-- Polynomial numerator $N(r, z)$ in Eq. (35). -/
def ex2Num (C K : ℝ) (p : ℝ × ℝ) : ℝ :=
  (p.1 ^ 2 - K) * (p.1 ^ 2 + p.2 ^ 2) ^ 2 -
    C * (30 * p.2 ^ 2 + 22 * K - 225 * C) * p.1 ^ 2 +
    K * C * (14 * p.2 ^ 2 - 2 * K + 15 * C)

theorem ex2Num_def (C K : ℝ) (p : ℝ × ℝ) :
    ex2Num C K p =
      (p.1 ^ 2 - K) * (p.1 ^ 2 + p.2 ^ 2) ^ 2 -
        C * (30 * p.2 ^ 2 + 22 * K - 225 * C) * p.1 ^ 2 +
        K * C * (14 * p.2 ^ 2 - 2 * K + 15 * C) := rfl

/-- Polynomial denominator $D(r, z) = r^4 + (z^2 + K - 15 C) r^2 + K (z^2 + C)$ in Eq. (35). -/
def ex2Den (C K : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.1 ^ 4 + (p.2 ^ 2 + K - 15 * C) * p.1 ^ 2 + K * (p.2 ^ 2 + C)

theorem ex2Den_def (C K : ℝ) (p : ℝ × ℝ) :
    ex2Den C K p = p.1 ^ 4 + (p.2 ^ 2 + K - 15 * C) * p.1 ^ 2 + K * (p.2 ^ 2 + C) := rfl

/-- Transformed solvable potential of the second twofold Moutard example (Eq. (35)):
$\tilde{\tilde{u}}(r, z) = 4 N(r, z) / D(r, z)^2$. -/
def ex2TransformedPotential (C K : ℝ) (p : ℝ × ℝ) : ℝ :=
  4 * ex2Num C K p / ex2Den C K p ^ 2

theorem ex2TransformedPotential_def (C K : ℝ) (p : ℝ × ℝ) :
    ex2TransformedPotential C K p = 4 * ex2Num C K p / ex2Den C K p ^ 2 := rfl

/-- Algebraic relation between `ex2Factor C K` and `ex2Den C K`:
`ex2Factor C K p = ex2Den C K p / (p.1^2 + p.2^2 + C)` whenever `p.1^2 + p.2^2 + C ≠ 0`. -/
theorem ex2Factor_eq_ex2Den_div {C K : ℝ} {p : ℝ × ℝ} (hD : p.1 ^ 2 + p.2 ^ 2 + C ≠ 0) :
    ex2Factor C K p = ex2Den C K p / (p.1 ^ 2 + p.2 ^ 2 + C) := by
  rw [ex2Factor_def, ex2Den_def]; field_simp [hD]; ring

/-- **Global nonsingularity bound for Eq. (35)**: for $C > 0$ and $K \ge 15 C$, the denominator
`ex2Den C K p` is uniformly bounded below by $15 C^2 > 0$ everywhere on $\mathbb{R}^2$. -/
theorem ex2Den_pos_of_le {C K : ℝ} (hC : 0 < C) (hK : 15 * C ≤ K) (p : ℝ × ℝ) :
    15 * C ^ 2 ≤ ex2Den C K p ∧ 0 < ex2Den C K p := by
  have hge : 15 * C ^ 2 ≤ ex2Den C K p := by
    rw [ex2Den_def]
    have h1 : 0 ≤ p.1 ^ 4 := by positivity
    have h2 : 0 ≤ (p.2 ^ 2 + (K - 15 * C)) * p.1 ^ 2 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
    have h3 : 0 ≤ K * p.2 ^ 2 := by nlinarith [sq_nonneg p.2]
    nlinarith
  exact ⟨hge, by nlinarith [sq_pos_of_pos hC]⟩

/-- **Global smoothness of Eq. (35)**: for $C > 0$ and $K \ge 15 C$, `ex2TransformedPotential C K`
is $C^\infty$ everywhere on $\mathbb{R}^2$ (no singularities). -/
theorem ex2TransformedPotential_contDiff {C K : ℝ} (hC : 0 < C) (hK : 15 * C ≤ K) :
    ContDiff ℝ ∞ (ex2TransformedPotential C K) := by
  have hnum : ContDiff ℝ ∞ (ex2Num C K) := by
    rw [show ex2Num C K = fun p ↦ (p.1 ^ 2 - K) * (p.1 ^ 2 + p.2 ^ 2) ^ 2 -
        C * (30 * p.2 ^ 2 + 22 * K - 225 * C) * p.1 ^ 2 +
        K * C * (14 * p.2 ^ 2 - 2 * K + 15 * C) from funext (ex2Num_def C K)]
    exact (((contDiff_fst.pow 2).sub contDiff_const).mul
        (((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).pow 2)).sub
      ((contDiff_const.mul (((contDiff_const.mul (contDiff_snd.pow 2)).add
        contDiff_const).sub contDiff_const)).mul (contDiff_fst.pow 2)) |>.add
      (contDiff_const.mul (((contDiff_const.mul (contDiff_snd.pow 2)).sub
        contDiff_const).add contDiff_const))
  have hden : ContDiff ℝ ∞ (ex2Den C K) := by
    rw [show ex2Den C K = fun p ↦
        p.1 ^ 4 + (p.2 ^ 2 + K - 15 * C) * p.1 ^ 2 + K * (p.2 ^ 2 + C)
        from funext (ex2Den_def C K)]
    exact ((contDiff_fst.pow 4).add ((((contDiff_snd.pow 2).add contDiff_const).sub
      contDiff_const).mul (contDiff_fst.pow 2))).add
      (contDiff_const.mul ((contDiff_snd.pow 2).add contDiff_const))
  exact (contDiff_const.mul hnum).div (hden.pow 2) fun p ↦
    pow_ne_zero 2 (ex2Den_pos_of_le hC hK p).2.ne'

private lemma contDiffAt_ex2Factor {C K : ℝ} {n : ℕ∞ω} {p : ℝ × ℝ}
    (hD : p.1 ^ 2 + p.2 ^ 2 + C ≠ 0) :
    ContDiffAt ℝ n (ex2Factor C K) p := by
  have hnum : ContDiffAt ℝ n (fun q : ℝ × ℝ ↦ q.1 ^ 4 + (q.2 ^ 2 - 15 * C) * q.1 ^ 2) p :=
    ((contDiff_fst.pow 4).add
      (((contDiff_snd.pow 2).sub contDiff_const).mul (contDiff_fst.pow 2))).contDiffAt
  exact (hnum.div (contDiffAt_sqAdd C n p) hD).add contDiffAt_const

private lemma partialRho_ex2Factor {C K : ℝ} {p : ℝ × ℝ} (hD : p.1 ^ 2 + p.2 ^ 2 + C ≠ 0) :
    partialRho (ex2Factor C K) p =
      2 * p.1 * ((p.1 ^ 2 + p.2 ^ 2) ^ 2 + 2 * C * p.1 ^ 2 - 14 * C * p.2 ^ 2 - 15 * C ^ 2) /
        (p.1 ^ 2 + p.2 ^ 2 + C) ^ 2 := by
  have hnum_d : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.1 ^ 4 + (q.2 ^ 2 - 15 * C) * q.1 ^ 2) p :=
    (((contDiff_fst.pow 4).add
      (((contDiff_snd.pow 2).sub contDiff_const).mul (contDiff_fst.pow 2))).contDiffAt
      (n := 1)).differentiableAt one_ne_zero
  have hD_d := (contDiffAt_sqAdd C 1 p).differentiableAt one_ne_zero
  have hnum_r : partialRho (fun q : ℝ × ℝ ↦ q.1 ^ 4 + (q.2 ^ 2 - 15 * C) * q.1 ^ 2) p =
      4 * p.1 ^ 3 + 2 * (p.2 ^ 2 - 15 * C) * p.1 := by
    have hz_d : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.2 ^ 2 - 15 * C) p :=
      ((differentiableAt_snd (𝕜 := ℝ)).fun_pow 2).fun_sub (differentiableAt_const (15 * C))
    rw [partialRho_fun_add ((differentiableAt_fst (𝕜 := ℝ)).fun_pow 4)
        (hz_d.fun_mul ((differentiableAt_fst (𝕜 := ℝ)).fun_pow 2)),
      partialRho_pow 4 (differentiableAt_fst (𝕜 := ℝ)), partialRho_fst,
      partialRho_mul hz_d ((differentiableAt_fst (𝕜 := ℝ)).fun_pow 2),
      partialRho_comp_snd (fun z ↦ z ^ 2 - 15 * C),
      partialRho_pow 2 (differentiableAt_fst (𝕜 := ℝ)), partialRho_fst]; ring
  have hdiv_d : DifferentiableAt ℝ
      (fun q : ℝ × ℝ ↦ (q.1 ^ 4 + (q.2 ^ 2 - 15 * C) * q.1 ^ 2) / (q.1 ^ 2 + q.2 ^ 2 + C)) p :=
    diff_div hnum_d hD_d hD
  rw [show ex2Factor C K = fun q ↦
      (q.1 ^ 4 + (q.2 ^ 2 - 15 * C) * q.1 ^ 2) / (q.1 ^ 2 + q.2 ^ 2 + C) + K from rfl,
    partialRho_fun_add hdiv_d (differentiableAt_const K),
    partialRho_const, partialRho_div hnum_d hD_d hD, hnum_r, partialRho_sqAdd C p]
  field_simp [hD]; ring

private lemma partialZ_ex2Factor {C K : ℝ} {p : ℝ × ℝ} (hD : p.1 ^ 2 + p.2 ^ 2 + C ≠ 0) :
    partialZ (ex2Factor C K) p =
      32 * C * p.1 ^ 2 * p.2 / (p.1 ^ 2 + p.2 ^ 2 + C) ^ 2 := by
  have hnum_d : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.1 ^ 4 + (q.2 ^ 2 - 15 * C) * q.1 ^ 2) p :=
    (((contDiff_fst.pow 4).add
      (((contDiff_snd.pow 2).sub contDiff_const).mul (contDiff_fst.pow 2))).contDiffAt
      (n := 1)).differentiableAt one_ne_zero
  have hD_d := (contDiffAt_sqAdd C 1 p).differentiableAt one_ne_zero
  have hnum_z : partialZ (fun q : ℝ × ℝ ↦ q.1 ^ 4 + (q.2 ^ 2 - 15 * C) * q.1 ^ 2) p =
      2 * p.2 * p.1 ^ 2 := by
    have hz_d : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.2 ^ 2 - 15 * C) p :=
      ((differentiableAt_snd (𝕜 := ℝ)).fun_pow 2).fun_sub (differentiableAt_const (15 * C))
    rw [partialZ_fun_add ((differentiableAt_fst (𝕜 := ℝ)).fun_pow 4)
        (hz_d.fun_mul ((differentiableAt_fst (𝕜 := ℝ)).fun_pow 2)),
      partialZ_comp_fst (fun r ↦ r ^ 4),
      partialZ_mul hz_d ((differentiableAt_fst (𝕜 := ℝ)).fun_pow 2),
      partialZ_sub ((differentiableAt_snd (𝕜 := ℝ)).fun_pow 2) (differentiableAt_const (15 * C)),
      partialZ_pow 2 (differentiableAt_snd (𝕜 := ℝ)), partialZ_snd, partialZ_const,
      partialZ_comp_fst (fun r ↦ r ^ 2)]; ring
  have hdiv_d : DifferentiableAt ℝ
      (fun q : ℝ × ℝ ↦ (q.1 ^ 4 + (q.2 ^ 2 - 15 * C) * q.1 ^ 2) / (q.1 ^ 2 + q.2 ^ 2 + C)) p :=
    diff_div hnum_d hD_d hD
  rw [show ex2Factor C K = fun q ↦
      (q.1 ^ 4 + (q.2 ^ 2 - 15 * C) * q.1 ^ 2) / (q.1 ^ 2 + q.2 ^ 2 + C) + K from rfl,
    partialZ_fun_add hdiv_d (differentiableAt_const K),
    partialZ_const, partialZ_div hnum_d hD_d hD, hnum_z, partialZ_sqAdd C p]
  field_simp [hD]; ring

/-- **Repaired Eqs. (19)–(20) for Example 2**: multiplying `ex2Factor C K` by `-(1 / 2)` yields an
exact solution of `doubleMoutardFactorCond (ex1Seed2 C) (ex2Seed2 C)` on
`{p ∈ meridionalHalfPlane | p.1^2 + p.2^2 + C ≠ 0}`. -/
theorem doubleMoutardFactorCond_neg_half_mul_ex2Factor (C K : ℝ) :
    doubleMoutardFactorCond (ex1Seed2 C) (ex2Seed2 C) (fun q ↦ -(1 / 2 : ℝ) * ex2Factor C K q)
      {p : ℝ × ℝ | p ∈ meridionalHalfPlane ∧ p.1 ^ 2 + p.2 ^ 2 + C ≠ 0} := by
  rintro p ⟨_, hD⟩
  rw [partialZ_const_mul, partialRho_const_mul,
    partialZ_ex2Factor hD, partialRho_ex2Factor hD,
    partialRho_ex1Seed2 hD, partialZ_ex1Seed2 hD,
    partialRho_ex2Seed2 hD, partialZ_ex2Seed2 hD,
    ex1Seed2_def, ex2Seed2_def]
  constructor <;> · field_simp [hD]; ring

/-- **Erratum 2 counterexample (Example 2 factor normalization)**: for $C = 1$, $K = 20 \ge 15 C$,
and $p = (1, 0) \in \mathrm{meridionalHalfPlane}$ (where $r^2 + z^2 + C = 2 > 0$ and
$F(1, 0) = 13 \neq 0$), $\partial_r F(1, 0) = -6$ whereas the right-hand side of Eq. (20) equals
$3$; hence the unscaled `ex2Factor 1 20` does not satisfy
`doubleMoutardFactorCond (ex1Seed2 1) (ex2Seed2 1)` on `meridionalHalfPlane`. -/
theorem ex2Factor_not_doubleMoutardFactorCond :
    partialRho (ex2Factor 1 20) (1, 0) = -6 ∧
      -(1 : ℝ) * (partialZ (ex2Seed2 1) (1, 0) * ex1Seed2 1 (1, 0) -
        ex2Seed2 1 (1, 0) * partialZ (ex1Seed2 1) (1, 0)) = 3 ∧
      ¬ doubleMoutardFactorCond (ex1Seed2 1) (ex2Seed2 1) (ex2Factor 1 20)
        meridionalHalfPlane := by
  have hp : ((1 : ℝ), (0 : ℝ)) ∈ meridionalHalfPlane := by simp
  have hD : (1 : ℝ) ^ 2 + (0 : ℝ) ^ 2 + 1 ≠ 0 := by norm_num
  have hFr : partialRho (ex2Factor 1 20) (1, 0) = -6 := by
    rw [partialRho_ex2Factor hD]; norm_num
  have hcond := (doubleMoutardFactorCond_neg_half_mul_ex2Factor 1 20 (1, 0) ⟨hp, hD⟩).2
  rw [partialRho_const_mul, hFr] at hcond
  have hrhs : -(1 : ℝ) * (partialZ (ex2Seed2 1) (1, 0) * ex1Seed2 1 (1, 0) -
      ex2Seed2 1 (1, 0) * partialZ (ex1Seed2 1) (1, 0)) = 3 := by linarith
  refine ⟨hFr, hrhs, fun h ↦ ?_⟩
  have h2 := (h (1, 0) hp).2
  linarith

/-- Exact equivalence between Eq. (18) applied to the repaired factor `-(1/2) * ex2Factor C K` and
Eq. (35) (`ex2TransformedPotential C K`). -/
theorem doubleMoutardPotentialLog_neg_half_mul_ex2Factor_eq {C K : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ meridionalHalfPlane) (hD : p.1 ^ 2 + p.2 ^ 2 + C ≠ 0) (hDen : ex2Den C K p ≠ 0) :
    doubleMoutardPotentialLog (c1Eq1Potential C) (fun q ↦ -(1 / 2 : ℝ) * ex2Factor C K q) p =
      ex2TransformedPotential C K p := by
  have hF0 : ex2Factor C K p ≠ 0 := by
    rw [ex2Factor_eq_ex2Den_div hD]; exact div_ne_zero hDen hD
  have hF0' : -(1 / 2 : ℝ) * ex2Factor C K p ≠ 0 := mul_ne_zero (by norm_num) hF0
  have hcond := doubleMoutardFactorCond_neg_half_mul_ex2Factor C K
  rw [doubleMoutardPotentialLog_eq_explicit (isOpen_c1Eq1Domain C) ⟨hp, hD⟩
      (contDiffAt_ex1Seed2 hD) (contDiffAt_ex2Seed2 hD)
      (contDiffAt_const.mul (contDiffAt_ex2Factor hD)) hF0' hcond,
    doubleMoutardPotentialExplicit_def,
    partialRho_ex1Seed2 hD, partialZ_ex1Seed2 hD,
    partialRho_ex2Seed2 hD, partialZ_ex2Seed2 hD,
    ex2Factor_eq_ex2Den_div hD, c1Eq1Potential_def, ex1Seed2_def, ex2Seed2_def,
    ex2TransformedPotential_def, ex2Num_def]
  field_simp [hD, hDen]
  rw [ex2Den_def]; ring

/-- Exact equivalence between Eq. (18) applied directly to `ex2Factor C K` and Eq. (35)
(`ex2TransformedPotential C K`), following from scale invariance of `doubleMoutardPotentialLog`. -/
theorem doubleMoutardPotentialLog_ex2Factor_eq {C K : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ meridionalHalfPlane) (hD : p.1 ^ 2 + p.2 ^ 2 + C ≠ 0) (hDen : ex2Den C K p ≠ 0) :
    doubleMoutardPotentialLog (c1Eq1Potential C) (ex2Factor C K) p =
      ex2TransformedPotential C K p := by
  have hF0 : ex2Factor C K p ≠ 0 := by
    rw [ex2Factor_eq_ex2Den_div hD]; exact div_ne_zero hDen hD
  rw [← doubleMoutardPotentialLog_const_mul (c := -(1 / 2 : ℝ)) (by norm_num)
      (contDiffAt_ex2Factor (n := 0) hD).continuousAt hF0]
  exact doubleMoutardPotentialLog_neg_half_mul_ex2Factor_eq hp hD hDen

/-- First exact solution $\tilde{\tilde{Y}}_1 = Y_1 / F$ of Eq. (1) for the transformed potential
Eq. (35) (`ex2TransformedPotential C K`) on any open domain `Ω` where `r > 0`, `r^2 + z^2 + C ≠ 0`,
and `ex2Den C K ≠ 0`. -/
theorem isSchrodingerSolOn_ex2_sol1 {C K : ℝ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (hΩsub : Ω ⊆ {p : ℝ × ℝ | p ∈ meridionalHalfPlane ∧ p.1 ^ 2 + p.2 ^ 2 + C ≠ 0 ∧
      ex2Den C K p ≠ 0}) :
    IsSchrodingerSolOn (ex2TransformedPotential C K)
      (fun q ↦ ex1Seed2 C q / ex2Factor C K q) Ω := by
  have hΩ_subM : Ω ⊆ meridionalHalfPlane := fun _ hp ↦ (hΩsub hp).1
  have hΩ_subD : Ω ⊆ {p : ℝ × ℝ | p ∈ meridionalHalfPlane ∧ p.1 ^ 2 + p.2 ^ 2 + C ≠ 0} :=
    fun _ hp ↦ ⟨(hΩsub hp).1, (hΩsub hp).2.1⟩
  have hF0 : ∀ p ∈ Ω, -(1 / 2 : ℝ) * ex2Factor C K p ≠ 0 := fun p hp ↦ by
    refine mul_ne_zero (by norm_num) ?_
    rw [ex2Factor_eq_ex2Den_div (hΩsub hp).2.1]
    exact div_ne_zero (hΩsub hp).2.2 (hΩsub hp).2.1
  have hsol := isSchrodingerSolOn_div_factor_fst hΩ hΩ_subM
    (fun p hp ↦ (contDiffAt_ex1Seed2 (hΩsub hp).2.1).contDiffWithinAt)
    (fun p hp ↦ (contDiffAt_ex2Seed2 (hΩsub hp).2.1).contDiffWithinAt)
    (fun p hp ↦ (contDiffAt_const.mul (contDiffAt_ex2Factor (hΩsub hp).2.1)).contDiffWithinAt)
    hF0 ((isSchrodingerSolOn_ex1Seed2 C).mono hΩ_subD)
    (fun p hp ↦ doubleMoutardFactorCond_neg_half_mul_ex2Factor C K p (hΩ_subD hp))
  have hsol' := hsol.const_mul (-(1 / 2 : ℝ))
  intro p hp
  have hpot : EqOn
      (doubleMoutardPotentialLog (c1Eq1Potential C) (fun q ↦ -(1 / 2 : ℝ) * ex2Factor C K q))
      (ex2TransformedPotential C K) Ω :=
    fun q hq ↦ doubleMoutardPotentialLog_neg_half_mul_ex2Factor_eq
      (hΩsub hq).1 (hΩsub hq).2.1 (hΩsub hq).2.2
  have hwav : EqOn (fun q ↦ -(1 / 2 : ℝ) * (ex1Seed2 C q / (-(1 / 2 : ℝ) * ex2Factor C K q)))
      (fun q ↦ ex1Seed2 C q / ex2Factor C K q) Ω := fun q _ ↦ by ring
  exact (schrodingerOp_congr_open hΩ hpot hwav hp).symm.trans (hsol' p hp)

/-- Second exact solution $\tilde{\tilde{Y}}_2 = Y_2 / F$ of Eq. (1) for the transformed potential
Eq. (35) (`ex2TransformedPotential C K`) on any open domain `Ω` where `r > 0`, `r^2 + z^2 + C ≠ 0`,
and `ex2Den C K ≠ 0`. -/
theorem isSchrodingerSolOn_ex2_sol2 {C K : ℝ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (hΩsub : Ω ⊆ {p : ℝ × ℝ | p ∈ meridionalHalfPlane ∧ p.1 ^ 2 + p.2 ^ 2 + C ≠ 0 ∧
      ex2Den C K p ≠ 0}) :
    IsSchrodingerSolOn (ex2TransformedPotential C K)
      (fun q ↦ ex2Seed2 C q / ex2Factor C K q) Ω := by
  have hΩ_subM : Ω ⊆ meridionalHalfPlane := fun _ hp ↦ (hΩsub hp).1
  have hΩ_subD : Ω ⊆ {p : ℝ × ℝ | p ∈ meridionalHalfPlane ∧ p.1 ^ 2 + p.2 ^ 2 + C ≠ 0} :=
    fun _ hp ↦ ⟨(hΩsub hp).1, (hΩsub hp).2.1⟩
  have hF0 : ∀ p ∈ Ω, -(1 / 2 : ℝ) * ex2Factor C K p ≠ 0 := fun p hp ↦ by
    refine mul_ne_zero (by norm_num) ?_
    rw [ex2Factor_eq_ex2Den_div (hΩsub hp).2.1]
    exact div_ne_zero (hΩsub hp).2.2 (hΩsub hp).2.1
  have hsol := isSchrodingerSolOn_div_factor_snd hΩ hΩ_subM
    (fun p hp ↦ (contDiffAt_ex1Seed2 (hΩsub hp).2.1).contDiffWithinAt)
    (fun p hp ↦ (contDiffAt_ex2Seed2 (hΩsub hp).2.1).contDiffWithinAt)
    (fun p hp ↦ (contDiffAt_const.mul (contDiffAt_ex2Factor (hΩsub hp).2.1)).contDiffWithinAt)
    hF0 ((isSchrodingerSolOn_ex2Seed2 C).mono hΩ_subD)
    (fun p hp ↦ doubleMoutardFactorCond_neg_half_mul_ex2Factor C K p (hΩ_subD hp))
  have hsol' := hsol.const_mul (-(1 / 2 : ℝ))
  intro p hp
  have hpot : EqOn
      (doubleMoutardPotentialLog (c1Eq1Potential C) (fun q ↦ -(1 / 2 : ℝ) * ex2Factor C K q))
      (ex2TransformedPotential C K) Ω :=
    fun q hq ↦ doubleMoutardPotentialLog_neg_half_mul_ex2Factor_eq
      (hΩsub hq).1 (hΩsub hq).2.1 (hΩsub hq).2.2
  have hwav : EqOn (fun q ↦ -(1 / 2 : ℝ) * (ex2Seed2 C q / (-(1 / 2 : ℝ) * ex2Factor C K q)))
      (fun q ↦ ex2Seed2 C q / ex2Factor C K q) Ω := fun q _ ↦ by ring
  exact (schrodingerOp_congr_open hΩ hpot hwav hp).symm.trans (hsol' p hp)

/-- Global half-plane specialization of the exact Eq. (35) solutions in the nonsingular parameter
regime $C > 0$, $K \ge 15 C$. -/
theorem isSchrodingerSolOn_ex2_meridionalHalfPlane {C K : ℝ} (hC : 0 < C) (hK : 15 * C ≤ K) :
    IsSchrodingerSolOn (ex2TransformedPotential C K) (fun q ↦ ex1Seed2 C q / ex2Factor C K q)
      meridionalHalfPlane ∧
    IsSchrodingerSolOn (ex2TransformedPotential C K) (fun q ↦ ex2Seed2 C q / ex2Factor C K q)
      meridionalHalfPlane := by
  have hsub : meridionalHalfPlane ⊆
      {p : ℝ × ℝ | p ∈ meridionalHalfPlane ∧ p.1 ^ 2 + p.2 ^ 2 + C ≠ 0 ∧ ex2Den C K p ≠ 0} :=
    fun p hp ↦ ⟨hp, by positivity, (ex2Den_pos_of_le hC hK p).2.ne'⟩
  exact ⟨isSchrodingerSolOn_ex2_sol1 isOpen_meridionalHalfPlane hsub,
    isSchrodingerSolOn_ex2_sol2 isOpen_meridionalHalfPlane hsub⟩

end Papers.arxiv_2101_10654
