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

public import Papers.arxiv_2101_10654.RadialFamily

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Exact Eigenfunctions of the Two-Parameter Potential Family (`arXiv:2101.10654v1`, Section 3)

Explicit zero-potential seed solutions $1, z, r^2 - 2 z^2, 3 z r^2 - 2 z^3, (r^2 + z^2)^{-1/2},
\ln r$ and the resulting six exact eigenfunctions $\tilde{Y}_1, \dots, \tilde{Y}_6$ of Eq. (1)
with the two-parameter solvable potential Eq. (29) (`radialTransformedPotential C1 C`),
obtained via the radial nonlocal Darboux transformation Eqs. (30)–(32)
(`isSchrodingerSolOn_radialTransformedWave`) in A. G. Kudryavtsev, *On the nonlocal Darboux
transformation for the stationary axially symmetric Schrödinger and Helmholtz equations*
(`arXiv:2101.10654v1`, Section 3, lines 518–562).

## Main declarations

* `Papers.arxiv_2101_10654.radialTransformedSol1` ..
  `Papers.arxiv_2101_10654.radialTransformedSol6` (with `_def` and `_apply` lemmas).
* `Papers.arxiv_2101_10654.isSchrodingerSolOn_radialSeed1` ..
  `Papers.arxiv_2101_10654.isSchrodingerSolOn_radialSeed6` (zero-potential verification of all
  six seeds on `meridionalHalfPlane`).
* `Papers.arxiv_2101_10654.isSchrodingerSolOn_radialTransformedSol1` ..
  `Papers.arxiv_2101_10654.isSchrodingerSolOn_radialTransformedSol6` (full-domain verification
  on `radialPotentialDomain C1 C` for all `C1, C : ℝ`).
* `Papers.arxiv_2101_10654.isSchrodingerSolOn_radialTransformedSol_meridionalHalfPlane` (all six
  eigenfunctions on `meridionalHalfPlane` for `0 < C`).

## Source correspondence

* `main.tex` (`arXiv:2101.10654v1`, Section 3, lines 518–562):
  zero-potential seeds (lines 518–520: `isSchrodingerSolOn_radialSeed1` ..
  `isSchrodingerSolOn_radialSeed6`), and transformed eigenfunctions (lines 523–562):
  $\tilde{Y}_1$ (`radialTransformedSol1`, `isSchrodingerSolOn_radialTransformedSol1`),
  $\tilde{Y}_2$ (`radialTransformedSol2`, `isSchrodingerSolOn_radialTransformedSol2`),
  $\tilde{Y}_3$ (`radialTransformedSol3`, `isSchrodingerSolOn_radialTransformedSol3`),
  $\tilde{Y}_4$ (`radialTransformedSol4`, `isSchrodingerSolOn_radialTransformedSol4`),
  $\tilde{Y}_5$ (`radialTransformedSol5`, `isSchrodingerSolOn_radialTransformedSol5`),
  $\tilde{Y}_6$ (`radialTransformedSol6`, `isSchrodingerSolOn_radialTransformedSol6`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_10654

open Filter Set TauCeti.PDE Topology
open scoped ContDiff Papers.arxiv_2101_10654

private lemma diff_div {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (h0 : g p ≠ 0) :
    DifferentiableAt ℝ (fun q ↦ f q / g q) p := by
  simpa only [div_eq_mul_inv] using hf.fun_mul (hg.fun_inv h0)

private lemma radialRadius_cubed {p : ℝ × ℝ} :
    meridionalRadius p ^ 3 = (p.1 ^ 2 + p.2 ^ 2) * meridionalRadius p := by
  calc meridionalRadius p ^ 3 = meridionalRadius p ^ 2 * meridionalRadius p := by ring
    _ = (p.1 ^ 2 + p.2 ^ 2) * meridionalRadius p := by rw [meridionalRadius_sq p]

/-! ### 1. Six exact transformed solutions $\tilde{Y}_1, \dots, \tilde{Y}_6$ (Section 3) -/

/-- First exact solution $\tilde{Y}_1$ of Eq. (1) with potential Eq. (29) (from $Y = 1$). -/
def radialTransformedSol1 (C1 C : ℝ) (p : ℝ × ℝ) : ℝ :=
  ((1 + 2 * C1) * (p.1 ^ 2 + p.2 ^ 2) ^ C1 + (1 - 2 * C1) * C) /
    (meridionalRadius p * ((p.1 ^ 2 + p.2 ^ 2) ^ C1 + C))

theorem radialTransformedSol1_def (C1 C : ℝ) :
    radialTransformedSol1 C1 C = fun p ↦
      ((1 + 2 * C1) * (p.1 ^ 2 + p.2 ^ 2) ^ C1 + (1 - 2 * C1) * C) /
        (meridionalRadius p * ((p.1 ^ 2 + p.2 ^ 2) ^ C1 + C)) := by rfl

@[simp, grind =] theorem radialTransformedSol1_apply (C1 C : ℝ) (p : ℝ × ℝ) :
    radialTransformedSol1 C1 C p =
      ((1 + 2 * C1) * (p.1 ^ 2 + p.2 ^ 2) ^ C1 + (1 - 2 * C1) * C) /
        (meridionalRadius p * ((p.1 ^ 2 + p.2 ^ 2) ^ C1 + C)) := by rfl

/-- Second exact solution $\tilde{Y}_2$ of Eq. (1) with potential Eq. (29) (from $Y = z$). -/
def radialTransformedSol2 (C1 C : ℝ) (p : ℝ × ℝ) : ℝ :=
  ((1 - 2 * C1) * (p.1 ^ 2 + p.2 ^ 2) ^ C1 + (1 + 2 * C1) * C) /
    ((p.1 ^ 2 + p.2 ^ 2) ^ C1 + C)

theorem radialTransformedSol2_def (C1 C : ℝ) :
    radialTransformedSol2 C1 C = fun p ↦
      ((1 - 2 * C1) * (p.1 ^ 2 + p.2 ^ 2) ^ C1 + (1 + 2 * C1) * C) /
        ((p.1 ^ 2 + p.2 ^ 2) ^ C1 + C) := by rfl

@[simp, grind =] theorem radialTransformedSol2_apply (C1 C : ℝ) (p : ℝ × ℝ) :
    radialTransformedSol2 C1 C p =
      ((1 - 2 * C1) * (p.1 ^ 2 + p.2 ^ 2) ^ C1 + (1 + 2 * C1) * C) /
        ((p.1 ^ 2 + p.2 ^ 2) ^ C1 + C) := by rfl

/-- Third exact solution $\tilde{Y}_3$ of Eq. (1) with potential Eq. (29)
(from $Y = r^2 - 2 z^2$). -/
def radialTransformedSol3 (C1 C : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.2 * ((3 - 2 * C1) * (p.1 ^ 2 + p.2 ^ 2) ^ C1 + (3 + 2 * C1) * C) /
    ((p.1 ^ 2 + p.2 ^ 2) ^ C1 + C)

theorem radialTransformedSol3_def (C1 C : ℝ) :
    radialTransformedSol3 C1 C = fun p ↦
      p.2 * ((3 - 2 * C1) * (p.1 ^ 2 + p.2 ^ 2) ^ C1 + (3 + 2 * C1) * C) /
        ((p.1 ^ 2 + p.2 ^ 2) ^ C1 + C) := by rfl

@[simp, grind =] theorem radialTransformedSol3_apply (C1 C : ℝ) (p : ℝ × ℝ) :
    radialTransformedSol3 C1 C p =
      p.2 * ((3 - 2 * C1) * (p.1 ^ 2 + p.2 ^ 2) ^ C1 + (3 + 2 * C1) * C) /
        ((p.1 ^ 2 + p.2 ^ 2) ^ C1 + C) := by rfl

/-- Fourth exact solution $\tilde{Y}_4$ of Eq. (1) with potential Eq. (29)
(from $Y = 3 z r^2 - 2 z^3$). -/
def radialTransformedSol4 (C1 C : ℝ) (p : ℝ × ℝ) : ℝ :=
  (p.1 ^ 2 - 2 * p.2 ^ 2) *
    ((5 - 2 * C1) * (p.1 ^ 2 + p.2 ^ 2) ^ C1 + (5 + 2 * C1) * C) /
    ((p.1 ^ 2 + p.2 ^ 2) ^ C1 + C)

theorem radialTransformedSol4_def (C1 C : ℝ) :
    radialTransformedSol4 C1 C = fun p ↦
      (p.1 ^ 2 - 2 * p.2 ^ 2) *
        ((5 - 2 * C1) * (p.1 ^ 2 + p.2 ^ 2) ^ C1 + (5 + 2 * C1) * C) /
        ((p.1 ^ 2 + p.2 ^ 2) ^ C1 + C) := by rfl

@[simp, grind =] theorem radialTransformedSol4_apply (C1 C : ℝ) (p : ℝ × ℝ) :
    radialTransformedSol4 C1 C p =
      (p.1 ^ 2 - 2 * p.2 ^ 2) *
        ((5 - 2 * C1) * (p.1 ^ 2 + p.2 ^ 2) ^ C1 + (5 + 2 * C1) * C) /
        ((p.1 ^ 2 + p.2 ^ 2) ^ C1 + C) := by rfl

/-- Fifth exact solution $\tilde{Y}_5$ of Eq. (1) with potential Eq. (29)
(from $Y = (r^2 + z^2)^{-1/2}$). -/
def radialTransformedSol5 (C1 C : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.2 * ((3 + 2 * C1) * (p.1 ^ 2 + p.2 ^ 2) ^ C1 + (3 - 2 * C1) * C) /
    ((p.1 ^ 2 + p.2 ^ 2) ^ (3 / 2 : ℝ) * ((p.1 ^ 2 + p.2 ^ 2) ^ C1 + C))

theorem radialTransformedSol5_def (C1 C : ℝ) :
    radialTransformedSol5 C1 C = fun p ↦
      p.2 * ((3 + 2 * C1) * (p.1 ^ 2 + p.2 ^ 2) ^ C1 + (3 - 2 * C1) * C) /
        ((p.1 ^ 2 + p.2 ^ 2) ^ (3 / 2 : ℝ) * ((p.1 ^ 2 + p.2 ^ 2) ^ C1 + C)) := by rfl

@[simp, grind =] theorem radialTransformedSol5_apply (C1 C : ℝ) (p : ℝ × ℝ) :
    radialTransformedSol5 C1 C p =
      p.2 * ((3 + 2 * C1) * (p.1 ^ 2 + p.2 ^ 2) ^ C1 + (3 - 2 * C1) * C) /
        ((p.1 ^ 2 + p.2 ^ 2) ^ (3 / 2 : ℝ) * ((p.1 ^ 2 + p.2 ^ 2) ^ C1 + C)) := by rfl

/-- Sixth exact solution $\tilde{Y}_6$ of Eq. (1) with potential Eq. (29)
(from $Y = \ln r$). -/
def radialTransformedSol6 (C1 C : ℝ) (p : ℝ × ℝ) : ℝ :=
  (((1 + 2 * C1) * (p.1 ^ 2 + p.2 ^ 2) ^ C1 + (1 - 2 * C1) * C) *
    (Real.log (p.2 + meridionalRadius p) - Real.log p.1)) /
    (((p.1 ^ 2 + p.2 ^ 2) ^ C1 + C) * meridionalRadius p)

theorem radialTransformedSol6_def (C1 C : ℝ) :
    radialTransformedSol6 C1 C = fun p ↦
      (((1 + 2 * C1) * (p.1 ^ 2 + p.2 ^ 2) ^ C1 + (1 - 2 * C1) * C) *
        (Real.log (p.2 + meridionalRadius p) - Real.log p.1)) /
        (((p.1 ^ 2 + p.2 ^ 2) ^ C1 + C) * meridionalRadius p) := by rfl

@[simp, grind =] theorem radialTransformedSol6_apply (C1 C : ℝ) (p : ℝ × ℝ) :
    radialTransformedSol6 C1 C p =
      (((1 + 2 * C1) * (p.1 ^ 2 + p.2 ^ 2) ^ C1 + (1 - 2 * C1) * C) *
        (Real.log (p.2 + meridionalRadius p) - Real.log p.1)) /
        (((p.1 ^ 2 + p.2 ^ 2) ^ C1 + C) * meridionalRadius p) := by rfl

/-! ### 2. Six seed-conjugate pairs `(Yᵢ, Qᵢ)` and zero-potential verification -/

private def radialSeed1Y : ℝ × ℝ → ℝ := fun _ ↦ 1
private def radialSeed1Q : ℝ × ℝ → ℝ := fun q ↦ q.2 / meridionalRadius q + 2

private lemma radialSeed1Y_eq : radialSeed1Y = fun _ ↦ 1 := rfl
private lemma radialSeed1Q_eq : radialSeed1Q = fun q ↦ q.2 / meridionalRadius q + 2 := rfl

private lemma contDiffOn_radialSeed1Y : ContDiffOn ℝ 3 radialSeed1Y meridionalHalfPlane :=
  contDiffOn_const

private lemma contDiffOn_radialSeed1Q :
    ContDiffOn ℝ 2 radialSeed1Q meridionalHalfPlane := fun _ hp ↦
  ((contDiffAt_snd.div (contDiffAt_meridionalRadius hp)
    (meridionalRadius_pos hp).ne').add contDiffAt_const).contDiffWithinAt

private lemma radialNonlocalSystem_radialSeed1 {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    (radialNonlocalSystem radialSeed1Y radialSeed1Q).1 p = 0 ∧
      (radialNonlocalSystem radialSeed1Y radialSeed1Q).2 p = 0 := by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  have hx : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := by positivity
  have hR := meridionalRadius_pos hp
  have hRd := (contDiffAt_meridionalRadius (n := 1) hp).differentiableAt one_ne_zero
  have hsnd : DifferentiableAt ℝ (Prod.snd : ℝ × ℝ → ℝ) p := differentiableAt_snd
  have hQr : partialRho radialSeed1Q p =
      -p.1 * p.2 / ((p.1 ^ 2 + p.2 ^ 2) * meridionalRadius p) := by
    rw [radialSeed1Q_eq,
      partialRho_fun_add (diff_div hsnd hRd hR.ne') (differentiableAt_const 2),
      partialRho_const, partialRho_div hsnd hRd hR.ne',
      partialRho_snd, partialRho_meridionalRadius hp, ← radialRadius_cubed]
    field_simp [hR.ne']; ring
  have hQz : partialZ radialSeed1Q p =
      p.1 ^ 2 / ((p.1 ^ 2 + p.2 ^ 2) * meridionalRadius p) := by
    rw [radialSeed1Q_eq,
      partialZ_fun_add (diff_div hsnd hRd hR.ne') (differentiableAt_const 2),
      partialZ_const, partialZ_div hsnd hRd hR.ne',
      partialZ_snd, partialZ_meridionalRadius hp, ← radialRadius_cubed]
    field_simp [hR.ne']; linear_combination meridionalRadius_sq p
  rw [radialNonlocalSystem_fst, radialNonlocalSystem_snd, radialSeed1Y_eq,
    partialRho_const, partialZ_const, hQr, hQz]
  constructor <;> · field_simp [hp1.ne', hx, hR.ne']; ring

private def radialSeed2Y : ℝ × ℝ → ℝ := fun q ↦ q.2
private def radialSeed2Q : ℝ × ℝ → ℝ := fun q ↦ -q.1 ^ 2 / meridionalRadius q

private lemma radialSeed2Y_eq : radialSeed2Y = Prod.snd := rfl
private lemma radialSeed2Q_eq : radialSeed2Q = fun q ↦ -q.1 ^ 2 / meridionalRadius q := rfl

private lemma contDiffOn_radialSeed2Y : ContDiffOn ℝ 3 radialSeed2Y meridionalHalfPlane :=
  contDiff_snd.contDiffOn

private lemma contDiffOn_radialSeed2Q :
    ContDiffOn ℝ 2 radialSeed2Q meridionalHalfPlane := fun _ hp ↦
  ((contDiff_fst.pow 2).neg.contDiffAt.div (contDiffAt_meridionalRadius hp)
    (meridionalRadius_pos hp).ne').contDiffWithinAt

private lemma radialNonlocalSystem_radialSeed2 {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    (radialNonlocalSystem radialSeed2Y radialSeed2Q).1 p = 0 ∧
      (radialNonlocalSystem radialSeed2Y radialSeed2Q).2 p = 0 := by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  have hx : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := by positivity
  have hR := meridionalRadius_pos hp
  have hRd := (contDiffAt_meridionalRadius (n := 1) hp).differentiableAt one_ne_zero
  have hQr : partialRho radialSeed2Q p =
      -p.1 * (p.1 ^ 2 + 2 * p.2 ^ 2) / ((p.1 ^ 2 + p.2 ^ 2) * meridionalRadius p) := by
    rw [radialSeed2Q_eq,
      partialRho_div ((differentiableAt_fst (𝕜 := ℝ)).fun_pow 2).fun_neg hRd hR.ne',
      partialRho_neg, partialRho_pow 2 (differentiableAt_fst (𝕜 := ℝ)), partialRho_fst,
      partialRho_meridionalRadius hp, ← radialRadius_cubed]
    field_simp [hR.ne']; rw [meridionalRadius_sq p]; ring
  have hQz : partialZ radialSeed2Q p =
      p.1 ^ 2 * p.2 / ((p.1 ^ 2 + p.2 ^ 2) * meridionalRadius p) := by
    rw [radialSeed2Q_eq,
      partialZ_div ((differentiableAt_fst (𝕜 := ℝ)).fun_pow 2).fun_neg hRd hR.ne',
      partialZ_comp_fst (fun r ↦ -r ^ 2), partialZ_meridionalRadius hp, ← radialRadius_cubed]
    field_simp [hR.ne']; ring
  rw [radialNonlocalSystem_fst, radialNonlocalSystem_snd, radialSeed2Y_eq,
    partialRho_snd, partialZ_snd, hQr, hQz]
  constructor <;> · field_simp [hp1.ne', hx, hR.ne']; ring

private def radialSeed3Y : ℝ × ℝ → ℝ := fun q ↦ q.1 ^ 2 - 2 * q.2 ^ 2
private def radialSeed3Q : ℝ × ℝ → ℝ := fun q ↦ 3 * q.2 * q.1 ^ 2 / meridionalRadius q

private lemma radialSeed3Y_eq : radialSeed3Y = fun q ↦ q.1 ^ 2 - 2 * q.2 ^ 2 := rfl
private lemma radialSeed3Q_eq :
    radialSeed3Q = fun q ↦ 3 * q.2 * q.1 ^ 2 / meridionalRadius q := rfl

private lemma contDiffOn_radialSeed3Y : ContDiffOn ℝ 3 radialSeed3Y meridionalHalfPlane :=
  ((contDiff_fst.pow 2).sub (contDiff_const.mul (contDiff_snd.pow 2))).contDiffOn

private lemma contDiffOn_radialSeed3Q :
    ContDiffOn ℝ 2 radialSeed3Q meridionalHalfPlane := fun _ hp ↦
  ((((contDiff_const.mul contDiff_snd).mul (contDiff_fst.pow 2)).contDiffAt).div
    (contDiffAt_meridionalRadius hp) (meridionalRadius_pos hp).ne').contDiffWithinAt

private lemma partialZ_radialSeed3Y (p : ℝ × ℝ) : partialZ radialSeed3Y p = -4 * p.2 := by
  rw [radialSeed3Y_eq, partialZ_sub ((differentiableAt_fst (𝕜 := ℝ)).fun_pow 2)
      ((differentiableAt_const 2).fun_mul ((differentiableAt_snd (𝕜 := ℝ)).fun_pow 2)),
    partialZ_comp_fst (fun r ↦ r ^ 2), partialZ_const_mul,
    partialZ_pow 2 (differentiableAt_snd (𝕜 := ℝ)), partialZ_snd]
  ring

private lemma radialNonlocalSystem_radialSeed3 {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    (radialNonlocalSystem radialSeed3Y radialSeed3Q).1 p = 0 ∧
      (radialNonlocalSystem radialSeed3Y radialSeed3Q).2 p = 0 := by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  have hx : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := by positivity
  have hR := meridionalRadius_pos hp
  have hRd := (contDiffAt_meridionalRadius (n := 1) hp).differentiableAt one_ne_zero
  have hYr : partialRho radialSeed3Y p = 2 * p.1 := by
    rw [radialSeed3Y_eq, partialRho_sub ((differentiableAt_fst (𝕜 := ℝ)).fun_pow 2)
        ((differentiableAt_const 2).fun_mul ((differentiableAt_snd (𝕜 := ℝ)).fun_pow 2)),
      partialRho_pow 2 (differentiableAt_fst (𝕜 := ℝ)), partialRho_fst,
      partialRho_comp_snd (fun z ↦ 2 * z ^ 2)]
    ring
  have hnum_d : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ 3 * q.2 * q.1 ^ 2) p := by fun_prop
  have hQr : partialRho radialSeed3Q p =
      3 * p.1 * p.2 * (p.1 ^ 2 + 2 * p.2 ^ 2) / ((p.1 ^ 2 + p.2 ^ 2) * meridionalRadius p) := by
    have hnum_r : partialRho (fun q : ℝ × ℝ ↦ 3 * q.2 * q.1 ^ 2) p = 6 * p.1 * p.2 := by
      rw [partialRho_mul ((differentiableAt_const 3).fun_mul (differentiableAt_snd (𝕜 := ℝ)))
          ((differentiableAt_fst (𝕜 := ℝ)).fun_pow 2),
        partialRho_const_mul, partialRho_snd, partialRho_pow 2 (differentiableAt_fst (𝕜 := ℝ)),
        partialRho_fst]
      ring
    rw [radialSeed3Q_eq, partialRho_div hnum_d hRd hR.ne', hnum_r,
      partialRho_meridionalRadius hp, ← radialRadius_cubed]
    field_simp [hR.ne']; rw [meridionalRadius_sq p]; ring
  have hQz : partialZ radialSeed3Q p =
      3 * p.1 ^ 4 / ((p.1 ^ 2 + p.2 ^ 2) * meridionalRadius p) := by
    have hnum_z : partialZ (fun q : ℝ × ℝ ↦ 3 * q.2 * q.1 ^ 2) p = 3 * p.1 ^ 2 := by
      rw [partialZ_mul ((differentiableAt_const 3).fun_mul (differentiableAt_snd (𝕜 := ℝ)))
          ((differentiableAt_fst (𝕜 := ℝ)).fun_pow 2),
        partialZ_const_mul, partialZ_snd, partialZ_comp_fst (fun r ↦ r ^ 2)]
      ring
    rw [radialSeed3Q_eq, partialZ_div hnum_d hRd hR.ne', hnum_z,
      partialZ_meridionalRadius hp, ← radialRadius_cubed]
    field_simp [hR.ne']; rw [meridionalRadius_sq p]; ring
  rw [radialNonlocalSystem_fst, radialNonlocalSystem_snd, hYr, partialZ_radialSeed3Y, hQr, hQz,
    radialSeed3Y_eq]
  constructor <;> · field_simp [hp1.ne', hx, hR.ne']; ring

private def radialSeed4Y : ℝ × ℝ → ℝ := fun q ↦ 3 * q.2 * q.1 ^ 2 - 2 * q.2 ^ 3
private def radialSeed4Q : ℝ × ℝ → ℝ :=
  fun q ↦ q.1 ^ 2 * (4 * q.2 ^ 2 - q.1 ^ 2) / meridionalRadius q

private lemma radialSeed4Y_eq :
    radialSeed4Y = fun q ↦ 3 * q.2 * q.1 ^ 2 - 2 * q.2 ^ 3 := rfl
private lemma radialSeed4Q_eq :
    radialSeed4Q = fun q ↦ q.1 ^ 2 * (4 * q.2 ^ 2 - q.1 ^ 2) / meridionalRadius q := rfl

private lemma contDiffOn_radialSeed4Y : ContDiffOn ℝ 3 radialSeed4Y meridionalHalfPlane :=
  (((contDiff_const.mul contDiff_snd).mul (contDiff_fst.pow 2)).sub
    (contDiff_const.mul (contDiff_snd.pow 3))).contDiffOn

private lemma contDiffOn_radialSeed4Q :
    ContDiffOn ℝ 2 radialSeed4Q meridionalHalfPlane := fun _ hp ↦
  ((((contDiff_fst.pow 2).mul
    ((contDiff_const.mul (contDiff_snd.pow 2)).sub (contDiff_fst.pow 2))).contDiffAt).div
    (contDiffAt_meridionalRadius hp) (meridionalRadius_pos hp).ne').contDiffWithinAt

private lemma partialZ_radialSeed4Y (p : ℝ × ℝ) :
    partialZ radialSeed4Y p = 3 * p.1 ^ 2 - 6 * p.2 ^ 2 := by
  rw [radialSeed4Y_eq, partialZ_sub
      (((differentiableAt_const 3).fun_mul (differentiableAt_snd (𝕜 := ℝ))).fun_mul
        ((differentiableAt_fst (𝕜 := ℝ)).fun_pow 2))
      ((differentiableAt_const 2).fun_mul ((differentiableAt_snd (𝕜 := ℝ)).fun_pow 3)),
    partialZ_mul ((differentiableAt_const 3).fun_mul (differentiableAt_snd (𝕜 := ℝ)))
      ((differentiableAt_fst (𝕜 := ℝ)).fun_pow 2),
    partialZ_const_mul, partialZ_snd, partialZ_comp_fst (fun r ↦ r ^ 2),
    partialZ_const_mul, partialZ_pow 3 (differentiableAt_snd (𝕜 := ℝ)), partialZ_snd]
  ring

private lemma radialNonlocalSystem_radialSeed4 {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    (radialNonlocalSystem radialSeed4Y radialSeed4Q).1 p = 0 ∧
      (radialNonlocalSystem radialSeed4Y radialSeed4Q).2 p = 0 := by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  have hx : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := by positivity
  have hR := meridionalRadius_pos hp
  have hRd := (contDiffAt_meridionalRadius (n := 1) hp).differentiableAt one_ne_zero
  have hYr : partialRho radialSeed4Y p = 6 * p.1 * p.2 := by
    rw [radialSeed4Y_eq, partialRho_sub
        (((differentiableAt_const 3).fun_mul (differentiableAt_snd (𝕜 := ℝ))).fun_mul
          ((differentiableAt_fst (𝕜 := ℝ)).fun_pow 2))
        ((differentiableAt_const 2).fun_mul ((differentiableAt_snd (𝕜 := ℝ)).fun_pow 3)),
      partialRho_mul ((differentiableAt_const 3).fun_mul (differentiableAt_snd (𝕜 := ℝ)))
        ((differentiableAt_fst (𝕜 := ℝ)).fun_pow 2),
      partialRho_const_mul, partialRho_snd, partialRho_pow 2 (differentiableAt_fst (𝕜 := ℝ)),
      partialRho_fst, partialRho_comp_snd (fun z ↦ 2 * z ^ 3)]
    ring
  have hnum_d : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.1 ^ 2 * (4 * q.2 ^ 2 - q.1 ^ 2)) p := by
    fun_prop
  have hf2 : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ 4 * q.2 ^ 2 - q.1 ^ 2) p := by fun_prop
  have hQr : partialRho radialSeed4Q p =
      p.1 * (8 * p.2 ^ 4 - 3 * p.1 ^ 4) / ((p.1 ^ 2 + p.2 ^ 2) * meridionalRadius p) := by
    have hnum_r : partialRho (fun q : ℝ × ℝ ↦ q.1 ^ 2 * (4 * q.2 ^ 2 - q.1 ^ 2)) p =
        8 * p.1 * p.2 ^ 2 - 4 * p.1 ^ 3 := by
      rw [partialRho_mul ((differentiableAt_fst (𝕜 := ℝ)).fun_pow 2) hf2,
        partialRho_pow 2 (differentiableAt_fst (𝕜 := ℝ)), partialRho_fst,
        partialRho_sub
          ((differentiableAt_const 4).fun_mul ((differentiableAt_snd (𝕜 := ℝ)).fun_pow 2))
          ((differentiableAt_fst (𝕜 := ℝ)).fun_pow 2),
        partialRho_comp_snd (fun z ↦ 4 * z ^ 2),
        partialRho_pow 2 (differentiableAt_fst (𝕜 := ℝ)), partialRho_fst]
      ring
    rw [radialSeed4Q_eq, partialRho_div hnum_d hRd hR.ne', hnum_r,
      partialRho_meridionalRadius hp, ← radialRadius_cubed]
    field_simp [hR.ne']; rw [meridionalRadius_sq p]; ring
  have hQz : partialZ radialSeed4Q p =
      p.1 ^ 2 * p.2 * (9 * p.1 ^ 2 + 4 * p.2 ^ 2) /
        ((p.1 ^ 2 + p.2 ^ 2) * meridionalRadius p) := by
    have hnum_z : partialZ (fun q : ℝ × ℝ ↦ q.1 ^ 2 * (4 * q.2 ^ 2 - q.1 ^ 2)) p =
        8 * p.1 ^ 2 * p.2 := by
      rw [partialZ_mul ((differentiableAt_fst (𝕜 := ℝ)).fun_pow 2) hf2,
        partialZ_comp_fst (fun r ↦ r ^ 2),
        partialZ_sub
          ((differentiableAt_const 4).fun_mul ((differentiableAt_snd (𝕜 := ℝ)).fun_pow 2))
          ((differentiableAt_fst (𝕜 := ℝ)).fun_pow 2),
        partialZ_const_mul, partialZ_pow 2 (differentiableAt_snd (𝕜 := ℝ)), partialZ_snd,
        partialZ_comp_fst (fun r ↦ r ^ 2)]
      ring
    rw [radialSeed4Q_eq, partialZ_div hnum_d hRd hR.ne', hnum_z,
      partialZ_meridionalRadius hp, ← radialRadius_cubed]
    field_simp [hR.ne']; rw [meridionalRadius_sq p]; ring
  rw [radialNonlocalSystem_fst, radialNonlocalSystem_snd, hYr, partialZ_radialSeed4Y, hQr, hQz,
    radialSeed4Y_eq]
  constructor <;> · field_simp [hp1.ne', hx, hR.ne']; ring

private def radialSeed5Y : ℝ × ℝ → ℝ := fun q ↦ 1 / meridionalRadius q
private def radialSeed5Q : ℝ × ℝ → ℝ := fun _ ↦ 0

private lemma radialSeed5Y_eq : radialSeed5Y = fun q ↦ 1 / meridionalRadius q := rfl
private lemma radialSeed5Q_eq : radialSeed5Q = fun _ ↦ 0 := rfl

private lemma contDiffOn_radialSeed5Y :
    ContDiffOn ℝ 3 radialSeed5Y meridionalHalfPlane := fun _ hp ↦
  (contDiffAt_const.div (contDiffAt_meridionalRadius hp)
    (meridionalRadius_pos hp).ne').contDiffWithinAt

private lemma contDiffOn_radialSeed5Q : ContDiffOn ℝ 2 radialSeed5Q meridionalHalfPlane :=
  contDiffOn_const

private lemma partialZ_radialSeed5Y {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    partialZ radialSeed5Y p = -p.2 / ((p.1 ^ 2 + p.2 ^ 2) * meridionalRadius p) := by
  have hR := meridionalRadius_pos hp
  have hRd := (contDiffAt_meridionalRadius (n := 1) hp).differentiableAt one_ne_zero
  rw [radialSeed5Y_eq, partialZ_div (differentiableAt_const 1) hRd hR.ne',
    partialZ_const, partialZ_meridionalRadius hp, ← radialRadius_cubed]
  field_simp [hR.ne']; ring

private lemma radialNonlocalSystem_radialSeed5 {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    (radialNonlocalSystem radialSeed5Y radialSeed5Q).1 p = 0 ∧
      (radialNonlocalSystem radialSeed5Y radialSeed5Q).2 p = 0 := by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  have hx : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := by positivity
  have hR := meridionalRadius_pos hp
  have hRd := (contDiffAt_meridionalRadius (n := 1) hp).differentiableAt one_ne_zero
  have hYr : partialRho radialSeed5Y p =
      -p.1 / ((p.1 ^ 2 + p.2 ^ 2) * meridionalRadius p) := by
    rw [radialSeed5Y_eq, partialRho_div (differentiableAt_const 1) hRd hR.ne',
      partialRho_const, partialRho_meridionalRadius hp, ← radialRadius_cubed]
    field_simp [hR.ne']; ring
  rw [radialNonlocalSystem_fst, radialNonlocalSystem_snd, hYr, partialZ_radialSeed5Y hp,
    radialSeed5Y_eq, radialSeed5Q_eq, partialRho_const, partialZ_const]
  constructor <;> · field_simp [hp1.ne', hx, hR.ne']; ring

private def radialSeed6Y : ℝ × ℝ → ℝ := fun q ↦ Real.log q.1
private def radialSeed6Q : ℝ × ℝ → ℝ := fun q ↦
  Real.log (q.2 + meridionalRadius q) - Real.log q.1 + q.2 * Real.log q.1 / meridionalRadius q

private lemma radialSeed6Y_eq : radialSeed6Y = fun q ↦ Real.log q.1 := rfl
private lemma radialSeed6Q_eq : radialSeed6Q = fun q ↦
    Real.log (q.2 + meridionalRadius q) - Real.log q.1 +
      q.2 * Real.log q.1 / meridionalRadius q := rfl

private lemma contDiffOn_radialSeed6Y :
    ContDiffOn ℝ 3 radialSeed6Y meridionalHalfPlane := fun p hp ↦
  (contDiffAt_fst.log ((mem_meridionalHalfPlane_iff p).mp hp).ne').contDiffWithinAt

private lemma contDiffOn_radialSeed6Q : ContDiffOn ℝ 2 radialSeed6Q meridionalHalfPlane :=
  fun p hp ↦ by
    have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
    have hzR : 0 < p.2 + meridionalRadius p := by
      linarith [meridionalRadius_add_snd_pos hp]
    have hlog1 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ Real.log q.1) p := contDiffAt_fst.log hp1.ne'
    have hlog2 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ Real.log (q.2 + meridionalRadius q)) p :=
      (contDiffAt_snd.add (contDiffAt_meridionalRadius hp)).log hzR.ne'
    exact ((hlog2.sub hlog1).add
      ((contDiffAt_snd.mul hlog1).div (contDiffAt_meridionalRadius hp)
        (meridionalRadius_pos hp).ne')).contDiffWithinAt

private lemma radialNonlocalSystem_radialSeed6 {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    (radialNonlocalSystem radialSeed6Y radialSeed6Q).1 p = 0 ∧
      (radialNonlocalSystem radialSeed6Y radialSeed6Q).2 p = 0 := by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  have hx : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := by positivity
  have hR := meridionalRadius_pos hp
  have hzR : 0 < p.2 + meridionalRadius p := by linarith [meridionalRadius_add_snd_pos hp]
  have hRd := (contDiffAt_meridionalRadius (n := 1) hp).differentiableAt one_ne_zero
  have hlogd : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ Real.log q.1) p :=
    (differentiableAt_fst (𝕜 := ℝ)).log hp1.ne'
  have hYr : partialRho radialSeed6Y p = 1 / p.1 := by
    rw [radialSeed6Y_eq, partialRho_log (differentiableAt_fst (𝕜 := ℝ)) hp1.ne', partialRho_fst]
  have hYz : partialZ radialSeed6Y p = 0 := partialZ_comp_fst Real.log p
  have hQr : partialRho radialSeed6Q p =
      -p.1 * p.2 * Real.log p.1 / ((p.1 ^ 2 + p.2 ^ 2) * meridionalRadius p) := by
    have h1 : partialRho (fun q : ℝ × ℝ ↦ Real.log (q.2 + meridionalRadius q)) p =
        (p.1 / meridionalRadius p) / (p.2 + meridionalRadius p) := by
      rw [partialRho_log ((differentiableAt_snd (𝕜 := ℝ)).fun_add hRd) hzR.ne',
        partialRho_fun_add (differentiableAt_snd (𝕜 := ℝ)) hRd,
        partialRho_snd, partialRho_meridionalRadius hp]; ring
    have h2 : partialRho (fun q : ℝ × ℝ ↦ q.2 * Real.log q.1 / meridionalRadius q) p =
        p.2 / (p.1 * meridionalRadius p) -
          p.1 * p.2 * Real.log p.1 / meridionalRadius p ^ 3 := by
      rw [partialRho_div ((differentiableAt_snd (𝕜 := ℝ)).fun_mul hlogd) hRd hR.ne',
        partialRho_mul (differentiableAt_snd (𝕜 := ℝ)) hlogd, partialRho_snd,
        partialRho_log (differentiableAt_fst (𝕜 := ℝ)) hp1.ne', partialRho_fst,
        partialRho_meridionalRadius hp]
      field_simp [hp1.ne', hR.ne']; ring
    rw [radialSeed6Q_eq,
      partialRho_fun_add
        (((differentiableAt_snd (𝕜 := ℝ)).fun_add hRd).log hzR.ne' |>.fun_sub hlogd)
        (diff_div ((differentiableAt_snd (𝕜 := ℝ)).fun_mul hlogd) hRd hR.ne'),
      partialRho_sub (((differentiableAt_snd (𝕜 := ℝ)).fun_add hRd).log hzR.ne') hlogd,
      h1, partialRho_log (differentiableAt_fst (𝕜 := ℝ)) hp1.ne', partialRho_fst, h2]
    have hR2 : meridionalRadius p ^ 2 = p.1 ^ 2 + p.2 ^ 2 := meridionalRadius_sq p
    have hR4 : meridionalRadius p ^ 4 = (p.1 ^ 2 + p.2 ^ 2) ^ 2 := by
      calc meridionalRadius p ^ 4 = (meridionalRadius p ^ 2) ^ 2 := by ring
        _ = (p.1 ^ 2 + p.2 ^ 2) ^ 2 := by rw [hR2]
    field_simp [hp1.ne', hx, hR.ne', hzR.ne']
    ring_nf; rw [hR4, hR2, radialRadius_cubed]; ring
  have hQz : partialZ radialSeed6Q p =
      1 / meridionalRadius p +
        p.1 ^ 2 * Real.log p.1 / ((p.1 ^ 2 + p.2 ^ 2) * meridionalRadius p) := by
    have h1 : partialZ (fun q : ℝ × ℝ ↦ Real.log (q.2 + meridionalRadius q)) p =
        1 / meridionalRadius p := by
      rw [partialZ_log ((differentiableAt_snd (𝕜 := ℝ)).fun_add hRd) hzR.ne',
        partialZ_fun_add (differentiableAt_snd (𝕜 := ℝ)) hRd,
        partialZ_snd, partialZ_meridionalRadius hp]
      field_simp [hR.ne', hzR.ne']; ring
    have h2 : partialZ (fun q : ℝ × ℝ ↦ q.2 * Real.log q.1 / meridionalRadius q) p =
        p.1 ^ 2 * Real.log p.1 / meridionalRadius p ^ 3 := by
      rw [partialZ_div ((differentiableAt_snd (𝕜 := ℝ)).fun_mul hlogd) hRd hR.ne',
        partialZ_mul (differentiableAt_snd (𝕜 := ℝ)) hlogd, partialZ_snd,
        partialZ_comp_fst Real.log, partialZ_meridionalRadius hp]
      field_simp [hR.ne']
      linear_combination Real.log p.1 * meridionalRadius_sq p
    rw [radialSeed6Q_eq,
      partialZ_fun_add
        (((differentiableAt_snd (𝕜 := ℝ)).fun_add hRd).log hzR.ne' |>.fun_sub hlogd)
        (diff_div ((differentiableAt_snd (𝕜 := ℝ)).fun_mul hlogd) hRd hR.ne'),
      partialZ_sub (((differentiableAt_snd (𝕜 := ℝ)).fun_add hRd).log hzR.ne') hlogd,
      h1, partialZ_comp_fst Real.log, h2, radialRadius_cubed]
    ring
  rw [radialNonlocalSystem_fst, radialNonlocalSystem_snd, hYr, hYz, hQr, hQz, radialSeed6Y_eq]
  constructor <;> · field_simp [hp1.ne', hx, hR.ne']; ring

/-- First zero-potential seed wave $Y_1(r, z) = 1$ solves Eq. (1) with $u = 0$ on
`meridionalHalfPlane`. -/
theorem isSchrodingerSolOn_radialSeed1 :
    IsSchrodingerSolOn (fun _ ↦ 0) (fun _ ↦ 1) meridionalHalfPlane :=
  isSchrodingerSolOn_zero_of_radialNonlocalSystem isOpen_meridionalHalfPlane (Subset.refl _)
    (contDiffOn_radialSeed1Y.of_le (by norm_num)) contDiffOn_radialSeed1Q
    fun _ hp ↦ radialNonlocalSystem_radialSeed1 hp

/-- Second zero-potential seed wave $Y_2(r, z) = z$ solves Eq. (1) with $u = 0$ on
`meridionalHalfPlane`. -/
theorem isSchrodingerSolOn_radialSeed2 :
    IsSchrodingerSolOn (fun _ ↦ 0) (fun q ↦ q.2) meridionalHalfPlane :=
  isSchrodingerSolOn_zero_of_radialNonlocalSystem isOpen_meridionalHalfPlane (Subset.refl _)
    (contDiffOn_radialSeed2Y.of_le (by norm_num)) contDiffOn_radialSeed2Q
    fun _ hp ↦ radialNonlocalSystem_radialSeed2 hp

/-- Third zero-potential seed wave $Y_3(r, z) = r^2 - 2 z^2$ solves Eq. (1) with $u = 0$ on
`meridionalHalfPlane`. -/
theorem isSchrodingerSolOn_radialSeed3 :
    IsSchrodingerSolOn (fun _ ↦ 0) (fun q ↦ q.1 ^ 2 - 2 * q.2 ^ 2) meridionalHalfPlane :=
  isSchrodingerSolOn_zero_of_radialNonlocalSystem isOpen_meridionalHalfPlane (Subset.refl _)
    (contDiffOn_radialSeed3Y.of_le (by norm_num)) contDiffOn_radialSeed3Q
    fun _ hp ↦ radialNonlocalSystem_radialSeed3 hp

/-- Fourth zero-potential seed wave $Y_4(r, z) = 3 z r^2 - 2 z^3$ solves Eq. (1) with $u = 0$ on
`meridionalHalfPlane`. -/
theorem isSchrodingerSolOn_radialSeed4 :
    IsSchrodingerSolOn (fun _ ↦ 0) (fun q ↦ 3 * q.2 * q.1 ^ 2 - 2 * q.2 ^ 3)
      meridionalHalfPlane :=
  isSchrodingerSolOn_zero_of_radialNonlocalSystem isOpen_meridionalHalfPlane (Subset.refl _)
    (contDiffOn_radialSeed4Y.of_le (by norm_num)) contDiffOn_radialSeed4Q
    fun _ hp ↦ radialNonlocalSystem_radialSeed4 hp

/-- Fifth zero-potential seed wave $Y_5(r, z) = (r^2 + z^2)^{-1/2}$ solves Eq. (1) with $u = 0$ on
`meridionalHalfPlane`. -/
theorem isSchrodingerSolOn_radialSeed5 :
    IsSchrodingerSolOn (fun _ ↦ 0) (fun q ↦ 1 / meridionalRadius q) meridionalHalfPlane :=
  isSchrodingerSolOn_zero_of_radialNonlocalSystem isOpen_meridionalHalfPlane (Subset.refl _)
    (contDiffOn_radialSeed5Y.of_le (by norm_num)) contDiffOn_radialSeed5Q
    fun _ hp ↦ radialNonlocalSystem_radialSeed5 hp

/-- Sixth zero-potential seed wave $Y_6(r, z) = \ln r$ solves Eq. (1) with $u = 0$ on
`meridionalHalfPlane`. -/
theorem isSchrodingerSolOn_radialSeed6 :
    IsSchrodingerSolOn (fun _ ↦ 0) (fun q ↦ Real.log q.1) meridionalHalfPlane :=
  isSchrodingerSolOn_zero_of_radialNonlocalSystem isOpen_meridionalHalfPlane (Subset.refl _)
    (contDiffOn_radialSeed6Y.of_le (by norm_num)) contDiffOn_radialSeed6Q
    fun _ hp ↦ radialNonlocalSystem_radialSeed6 hp

/-! ### 3. Full-domain verification of $\tilde{Y}_1, \dots, \tilde{Y}_6$ for $C_1, C \in \mathbb{R}$
-/

private lemma isSchrodingerSolOn_of_radialSeedPair (C1 C : ℝ) {Y Q Yt : ℝ × ℝ → ℝ} (c : ℝ)
    (hY : ContDiffOn ℝ 3 Y meridionalHalfPlane) (hQ : ContDiffOn ℝ 2 Q meridionalHalfPlane)
    (hsys : ∀ p ∈ meridionalHalfPlane,
      (radialNonlocalSystem Y Q).1 p = 0 ∧ (radialNonlocalSystem Y Q).2 p = 0)
    (heq : ∀ p, p ∈ meridionalHalfPlane → (p.1 ^ 2 + p.2 ^ 2) ^ C1 + C ≠ 0 →
      0 < p.1 ^ 2 + p.2 ^ 2 → 0 < meridionalRadius p →
      c * radialTransformedWave C1 C Y Q p = Yt p) :
    IsSchrodingerSolOn (radialTransformedPotential C1 C) Yt (radialPotentialDomain C1 C) := by
  have hsub : radialPotentialDomain C1 C ⊆ meridionalHalfPlane := fun _ hp ↦
    ((mem_radialPotentialDomain_iff C1 C _).mp hp).1
  have hsch := (isSchrodingerSolOn_radialTransformedWave (isOpen_radialPotentialDomain C1 C)
    (Subset.refl _) (hY.mono hsub) (hQ.mono hsub) fun p hp ↦ hsys p (hsub hp)).const_mul c
  have heq' : EqOn (fun q ↦ c * radialTransformedWave C1 C Y Q q) Yt
      (radialPotentialDomain C1 C) := fun p hp ↦ by
    obtain ⟨hpM, hD1⟩ := (mem_radialPotentialDomain_iff C1 C p).mp hp
    have hx : 0 < p.1 ^ 2 + p.2 ^ 2 := by
      have := (mem_meridionalHalfPlane_iff p).mp hpM; positivity
    exact heq p hpM hD1 hx (meridionalRadius_pos hpM)
  intro p hp
  rw [← schrodingerOp_congr_open (isOpen_radialPotentialDomain C1 C) (fun _ _ ↦ rfl) heq' hp]
  exact hsch p hp

/-- **First exact transformed eigenfunction $\tilde{Y}_1$ (Section 3)**:
`radialTransformedSol1 C1 C` solves Eq. (1) with potential `radialTransformedPotential C1 C` on
`radialPotentialDomain C1 C` via Eqs. (30)–(32) with seed wave $Y = 1$. -/
theorem isSchrodingerSolOn_radialTransformedSol1 (C1 C : ℝ) :
    IsSchrodingerSolOn (radialTransformedPotential C1 C)
      (radialTransformedSol1 C1 C) (radialPotentialDomain C1 C) :=
  isSchrodingerSolOn_of_radialSeedPair C1 C 1 contDiffOn_radialSeed1Y contDiffOn_radialSeed1Q
    (fun _ hp ↦ radialNonlocalSystem_radialSeed1 hp) fun p _ hD1 hx hR ↦ by
      rw [one_mul, radialTransformedWave_def, radialTransformedSol1_apply,
        radialSeed1Y_eq, radialSeed1Q_eq, partialZ_const]
      field_simp [hx.ne', hR.ne', hD1]; ring_nf; rw [meridionalRadius_sq p]; ring

/-- **Second exact transformed eigenfunction $\tilde{Y}_2$ (Section 3)**:
`radialTransformedSol2 C1 C` solves Eq. (1) with potential `radialTransformedPotential C1 C` on
`radialPotentialDomain C1 C` via Eqs. (30)–(32) with seed wave $Y = z$. -/
theorem isSchrodingerSolOn_radialTransformedSol2 (C1 C : ℝ) :
    IsSchrodingerSolOn (radialTransformedPotential C1 C)
      (radialTransformedSol2 C1 C) (radialPotentialDomain C1 C) :=
  isSchrodingerSolOn_of_radialSeedPair C1 C 2 contDiffOn_radialSeed2Y contDiffOn_radialSeed2Q
    (fun _ hp ↦ radialNonlocalSystem_radialSeed2 hp) fun _ _ hD1 hx hR ↦ by
      rw [radialTransformedWave_def, radialTransformedSol2_apply,
        radialSeed2Y_eq, radialSeed2Q_eq, partialZ_snd]
      field_simp [hx.ne', hR.ne', hD1]; ring

/-- **Third exact transformed eigenfunction $\tilde{Y}_3$ (Section 3)**:
`radialTransformedSol3 C1 C` solves Eq. (1) with potential `radialTransformedPotential C1 C` on
`radialPotentialDomain C1 C` via Eqs. (30)–(32) with seed wave $Y = r^2 - 2 z^2$. -/
theorem isSchrodingerSolOn_radialTransformedSol3 (C1 C : ℝ) :
    IsSchrodingerSolOn (radialTransformedPotential C1 C)
      (radialTransformedSol3 C1 C) (radialPotentialDomain C1 C) :=
  isSchrodingerSolOn_of_radialSeedPair C1 C (-1) contDiffOn_radialSeed3Y contDiffOn_radialSeed3Q
    (fun _ hp ↦ radialNonlocalSystem_radialSeed3 hp) fun _ _ hD1 hx hR ↦ by
      rw [radialTransformedWave_def, radialTransformedSol3_apply, partialZ_radialSeed3Y,
        radialSeed3Y_eq, radialSeed3Q_eq]
      field_simp [hx.ne', hR.ne', hD1]; ring

/-- **Fourth exact transformed eigenfunction $\tilde{Y}_4$ (Section 3)**:
`radialTransformedSol4 C1 C` solves Eq. (1) with potential `radialTransformedPotential C1 C` on
`radialPotentialDomain C1 C` via Eqs. (30)–(32) with seed wave $Y = 3 z r^2 - 2 z^3$. -/
theorem isSchrodingerSolOn_radialTransformedSol4 (C1 C : ℝ) :
    IsSchrodingerSolOn (radialTransformedPotential C1 C)
      (radialTransformedSol4 C1 C) (radialPotentialDomain C1 C) :=
  isSchrodingerSolOn_of_radialSeedPair C1 C 2 contDiffOn_radialSeed4Y contDiffOn_radialSeed4Q
    (fun _ hp ↦ radialNonlocalSystem_radialSeed4 hp) fun _ _ hD1 hx hR ↦ by
      rw [radialTransformedWave_def, radialTransformedSol4_apply, partialZ_radialSeed4Y,
        radialSeed4Y_eq, radialSeed4Q_eq]
      field_simp [hx.ne', hR.ne', hD1]; ring

/-- **Fifth exact transformed eigenfunction $\tilde{Y}_5$ (Section 3)**:
`radialTransformedSol5 C1 C` solves Eq. (1) with potential `radialTransformedPotential C1 C` on
`radialPotentialDomain C1 C` via Eqs. (30)–(32) with seed wave $Y = (r^2 + z^2)^{-1/2}$. -/
theorem isSchrodingerSolOn_radialTransformedSol5 (C1 C : ℝ) :
    IsSchrodingerSolOn (radialTransformedPotential C1 C)
      (radialTransformedSol5 C1 C) (radialPotentialDomain C1 C) :=
  isSchrodingerSolOn_of_radialSeedPair C1 C (-2) contDiffOn_radialSeed5Y contDiffOn_radialSeed5Q
    (fun _ hp ↦ radialNonlocalSystem_radialSeed5 hp) fun p hpM hD1 hx hR ↦ by
      have hr32 : (p.1 ^ 2 + p.2 ^ 2) ^ (3 / 2 : ℝ) =
          (p.1 ^ 2 + p.2 ^ 2) * meridionalRadius p := by
        have hsplit : (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) := by norm_num
        rw [hsplit, Real.rpow_add hx, Real.rpow_one, ← Real.sqrt_eq_rpow, meridionalRadius_def]
      rw [radialTransformedWave_def, radialTransformedSol5_apply, partialZ_radialSeed5Y hpM,
        hr32, radialSeed5Y_eq, radialSeed5Q_eq]
      field_simp [hx.ne', hR.ne', hD1]; ring

/-- **Sixth exact transformed eigenfunction $\tilde{Y}_6$ (Section 3)**:
`radialTransformedSol6 C1 C` solves Eq. (1) with potential `radialTransformedPotential C1 C` on
`radialPotentialDomain C1 C` via Eqs. (30)–(32) with seed wave $Y = \ln r$. -/
theorem isSchrodingerSolOn_radialTransformedSol6 (C1 C : ℝ) :
    IsSchrodingerSolOn (radialTransformedPotential C1 C)
      (radialTransformedSol6 C1 C) (radialPotentialDomain C1 C) :=
  isSchrodingerSolOn_of_radialSeedPair C1 C 2 contDiffOn_radialSeed6Y contDiffOn_radialSeed6Q
    (fun _ hp ↦ radialNonlocalSystem_radialSeed6 hp) fun p _ hD1 hx hR ↦ by
      have hYz : partialZ radialSeed6Y p = 0 := partialZ_comp_fst Real.log p
      rw [radialTransformedWave_def, radialTransformedSol6_apply, hYz,
        radialSeed6Y_eq, radialSeed6Q_eq]
      field_simp [hx.ne', hR.ne', hD1]; ring_nf; rw [meridionalRadius_sq p]; ring

/-- For `0 < C` and any `C1 : ℝ`, all six exact eigenfunctions $\tilde{Y}_1, \dots, \tilde{Y}_6$
solve Eq. (1) with potential `radialTransformedPotential C1 C` on the entire meridional half-plane
`meridionalHalfPlane`. -/
theorem isSchrodingerSolOn_radialTransformedSol_meridionalHalfPlane {C1 C : ℝ} (hC : 0 < C) :
    IsSchrodingerSolOn (radialTransformedPotential C1 C)
        (radialTransformedSol1 C1 C) meridionalHalfPlane ∧
      IsSchrodingerSolOn (radialTransformedPotential C1 C)
        (radialTransformedSol2 C1 C) meridionalHalfPlane ∧
      IsSchrodingerSolOn (radialTransformedPotential C1 C)
        (radialTransformedSol3 C1 C) meridionalHalfPlane ∧
      IsSchrodingerSolOn (radialTransformedPotential C1 C)
        (radialTransformedSol4 C1 C) meridionalHalfPlane ∧
      IsSchrodingerSolOn (radialTransformedPotential C1 C)
        (radialTransformedSol5 C1 C) meridionalHalfPlane ∧
      IsSchrodingerSolOn (radialTransformedPotential C1 C)
        (radialTransformedSol6 C1 C) meridionalHalfPlane :=
  have hsub : meridionalHalfPlane ⊆ radialPotentialDomain C1 C :=
    meridionalHalfPlane_subset_radialPotentialDomain hC
  ⟨(isSchrodingerSolOn_radialTransformedSol1 C1 C).mono hsub,
    (isSchrodingerSolOn_radialTransformedSol2 C1 C).mono hsub,
    (isSchrodingerSolOn_radialTransformedSol3 C1 C).mono hsub,
    (isSchrodingerSolOn_radialTransformedSol4 C1 C).mono hsub,
    (isSchrodingerSolOn_radialTransformedSol5 C1 C).mono hsub,
    (isSchrodingerSolOn_radialTransformedSol6 C1 C).mono hsub⟩

end Papers.arxiv_2101_10654
