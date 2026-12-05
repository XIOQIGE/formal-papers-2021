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

public import Papers.arxiv_2101_10654.NonlocalDarboux

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Two-Parameter Family of Solvable Potentials (`arXiv:2101.10654v1`, Section 3, Eqs. (28)–(32))

Application of the general nonlocal Darboux transformation to the zero-potential seed
$u = 0$, $f(r, z) = (r^2 + z^2)^{-1/2}$, $h_0(r, z) = -\ln r + \frac{1}{2} \ln(r^2 + z^2)$ via
the radial ansatz $s(r, z) = S(r^2 + z^2)$ from A. G. Kudryavtsev, *On the nonlocal Darboux
transformation for the stationary axially symmetric Schrödinger and Helmholtz equations*
(`arXiv:2101.10654v1`, Section 3, Eqs. (28)–(32)):

* Zero-potential seed $(r, z) \mapsto (r^2 + z^2)^{-1/2}$
  (`isSchrodingerSolOn_inv_meridionalRadius`) and logarithmic weight identity
  `neg_log_mul_inv_meridionalRadius_eq_zeroPotentialLogWeight`.
* Universal satisfaction of the first determining equation Eq. (22) for any $C^3$ radial shift
  `radialShift S p = S (p.1 ^ 2 + p.2 ^ 2)` (`darbouxG_zeroPotentialLogWeight_radialShift`,
  `darbouxDetEq1_zeroPotentialLogWeight_radialShift`).
* Explicit two-parameter solution $s_0(r, z)$ of Eqs. (22)–(23) (`radialSolProfile`,
  `radialSolShift`, `radialFamilyDomain`, `darbouxG_radialSolShift`,
  `isDarbouxDetSolOn_radialSolShift`, Eq. (28)).
* Resulting two-parameter solvable potential family $\tilde{u}(r, z)$
  (`radialTransformedPotential`, `radialPotentialDomain`,
  `fokkerPlanckPotential_add_radialSolShift_eq`, Eq. (29)), with strict negativity, global
  continuity on $\mathbb{R}^2$, and off-origin smoothness for $C > 0$, $C_1 \ge 1$
  (`radialTransformedPotential_neg`, `radialTransformedPotential_continuous`,
  `radialTransformedPotential_neg_and_contDiffOn`).
* Wave-level radial Darboux transformation `radialTransformedWave` (Eq. (30)) and conjugate
  system `radialNonlocalSystem` (Eqs. (31)–(32)), local rectangular conjugate existence
  `exists_radialNonlocal_of_isSchrodingerSolOn`, equivalence with `nonlocalDarbouxWave` where
  `darbouxG ≠ 0` (`radialTransformedWave_eq_nonlocalDarbouxWave`), and full-domain Schrödinger
  solution theorem `isSchrodingerSolOn_radialTransformedWave` on `radialPotentialDomain C1 C`.

## Main declarations

* `Papers.arxiv_2101_10654.isSchrodingerSolOn_inv_meridionalRadius`,
  `Papers.arxiv_2101_10654.neg_log_mul_inv_meridionalRadius_eq_zeroPotentialLogWeight`.
* `Papers.arxiv_2101_10654.radialShift`,
  `Papers.arxiv_2101_10654.darbouxG_zeroPotentialLogWeight_radialShift`,
  `Papers.arxiv_2101_10654.darbouxDetEq1_zeroPotentialLogWeight_radialShift`.
* `Papers.arxiv_2101_10654.radialSolProfile`, `Papers.arxiv_2101_10654.radialSolShift`,
  `Papers.arxiv_2101_10654.radialFamilyDomain`,
  `Papers.arxiv_2101_10654.darbouxG_radialSolShift`,
  `Papers.arxiv_2101_10654.isDarbouxDetSolOn_radialSolShift`.
* `Papers.arxiv_2101_10654.radialTransformedPotential`,
  `Papers.arxiv_2101_10654.radialPotentialDomain`,
  `Papers.arxiv_2101_10654.fokkerPlanckPotential_add_radialSolShift_eq`,
  `Papers.arxiv_2101_10654.radialTransformedPotential_neg`,
  `Papers.arxiv_2101_10654.radialTransformedPotential_continuous`,
  `Papers.arxiv_2101_10654.radialTransformedPotential_neg_and_contDiffOn`.
* `Papers.arxiv_2101_10654.radialTransformedWave`,
  `Papers.arxiv_2101_10654.radialNonlocalSystem`,
  `Papers.arxiv_2101_10654.radialNonlocalSystem_eq_waveNonlocalSystem`,
  `Papers.arxiv_2101_10654.isSchrodingerSolOn_zero_of_radialNonlocalSystem`,
  `Papers.arxiv_2101_10654.exists_radialNonlocal_of_isSchrodingerSolOn`,
  `Papers.arxiv_2101_10654.radialTransformedWave_eq_nonlocalDarbouxWave`,
  `Papers.arxiv_2101_10654.isSchrodingerSolOn_radialTransformedWave`.

## Source correspondence

* `main.tex` (`arXiv:2101.10654v1`, Section 3, lines 461–517):
  * Seed $u = 0$, $f = (r^2 + z^2)^{-1/2}$, $h_0$ (lines 468–470):
    `isSchrodingerSolOn_inv_meridionalRadius`,
    `neg_log_mul_inv_meridionalRadius_eq_zeroPotentialLogWeight`.
  * Radial ansatz and `` (lines 471–473): `radialShift`,
    `darbouxG_zeroPotentialLogWeight_radialShift`,
    `darbouxDetEq1_zeroPotentialLogWeight_radialShift`.
  * `` (lines 474–481): `radialSolProfile`, `radialSolShift`, `radialFamilyDomain`,
    `darbouxG_radialSolShift`, `isDarbouxDetSolOn_radialSolShift`.
  * `` and $C > 0, C_1 \ge 1$ regularity (lines 482–492):
    `radialTransformedPotential`, `radialPotentialDomain`,
    `fokkerPlanckPotential_add_radialSolShift_eq`, `radialTransformedPotential_neg`,
    `radialTransformedPotential_continuous`, `radialTransformedPotential_neg_and_contDiffOn`.
  * ``–`` (lines 494–517): `radialTransformedWave`,
    `radialNonlocalSystem`, `radialNonlocalSystem_eq_waveNonlocalSystem`,
    `isSchrodingerSolOn_zero_of_radialNonlocalSystem`,
    `exists_radialNonlocal_of_isSchrodingerSolOn`,
    `radialTransformedWave_eq_nonlocalDarbouxWave`, `isSchrodingerSolOn_radialTransformedWave`.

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

private lemma contDiffAt_sqSum (n : ℕ∞ω) (p : ℝ × ℝ) :
    ContDiffAt ℝ n (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2) p :=
  (contDiff_fst.pow 2).add (contDiff_snd.pow 2) |>.contDiffAt

private lemma sqSum_pos_of_ne_zero {p : ℝ × ℝ} (hp : p ≠ (0, 0)) :
    0 < p.1 ^ 2 + p.2 ^ 2 := by
  by_contra hle
  push Not at hle
  have h1 : p.1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg p.1, sq_nonneg p.2])
  have h2 : p.2 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg p.1, sq_nonneg p.2])
  exact hp (Prod.ext h1 h2)

private lemma sqSum_pos {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    0 < p.1 ^ 2 + p.2 ^ 2 := by
  have := (mem_meridionalHalfPlane_iff p).mp hp; positivity

private lemma contDiffAt_deriv_of_lt {m n : ℕ∞ω} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ n f x) (hn : n ≠ ∞) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (deriv f) x := by
  obtain ⟨U, hUsub, hUo, hxU⟩ := mem_nhds_iff.mp (hf.eventually hn)
  have hfU : ContDiffOn ℝ n f U := fun _ hy ↦ (hUsub hy).contDiffWithinAt
  exact (hfU.deriv_of_isOpen hUo hmn).contDiffAt (hUo.mem_nhds hxU)

private lemma partialRho_sum_sq (p : ℝ × ℝ) :
    partialRho (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2) p = 2 * p.1 := by
  rw [partialRho_fun_add ((differentiableAt_fst (𝕜 := ℝ)).fun_pow 2)
      ((differentiableAt_snd (𝕜 := ℝ)).fun_pow 2),
    partialRho_pow 2 (differentiableAt_fst (𝕜 := ℝ)), partialRho_fst,
    partialRho_comp_snd (fun z ↦ z ^ 2)]
  ring

private lemma partialZ_sum_sq (p : ℝ × ℝ) :
    partialZ (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2) p = 2 * p.2 := by
  rw [partialZ_fun_add ((differentiableAt_fst (𝕜 := ℝ)).fun_pow 2)
      ((differentiableAt_snd (𝕜 := ℝ)).fun_pow 2),
    partialZ_comp_fst (fun r ↦ r ^ 2),
    partialZ_pow 2 (differentiableAt_snd (𝕜 := ℝ)), partialZ_snd]
  ring

private lemma rpow_sub_one_eq_div {x c : ℝ} (hx : 0 < x) :
    x ^ (c - 1) = x ^ c / x := by
  rw [eq_div_iff hx.ne', mul_comm]
  calc x * x ^ (c - 1) = x ^ (1 : ℝ) * x ^ (c - 1) := by rw [Real.rpow_one]
    _ = x ^ (1 + (c - 1)) := (Real.rpow_add hx _ _).symm
    _ = x ^ c := by ring_nf

/-! ### 1. Zero-potential seed $(r^2 + z^2)^{-1/2}$ and log-weight $h_0$ -/

private lemma contDiffAt_zeroPotentialLogWeight {n : ℕ∞ω} {p : ℝ × ℝ}
    (hp : p ∈ meridionalHalfPlane) :
    ContDiffAt ℝ n zeroPotentialLogWeight p := by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  have hr2 : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := (sqSum_pos hp).ne'
  rw [funext zeroPotentialLogWeight_def]
  exact (contDiffAt_fst.log hp1.ne').neg.add
    (contDiffAt_const.mul ((contDiffAt_sqSum n p).log hr2))

private lemma exp_neg_zeroPotentialLogWeight {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    Real.exp (-zeroPotentialLogWeight p) = p.1 / meridionalRadius p := by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  have hx : 0 < p.1 ^ 2 + p.2 ^ 2 := sqSum_pos hp
  have hsqrt : Real.exp ((1 / 2 : ℝ) * Real.log (p.1 ^ 2 + p.2 ^ 2)) = meridionalRadius p := by
    rw [← Real.sqrt_sq (Real.exp_pos _).le, ← Real.exp_nat_mul]
    have hmul : (2 : ℕ) * ((1 / 2 : ℝ) * Real.log (p.1 ^ 2 + p.2 ^ 2)) =
        Real.log (p.1 ^ 2 + p.2 ^ 2) := by ring
    rw [hmul, Real.exp_log hx, meridionalRadius_def]
  rw [zeroPotentialLogWeight_def, neg_add, Real.exp_add, neg_neg, Real.exp_log hp1,
    Real.exp_neg, hsqrt]
  ring

private lemma exp_zeroPotentialLogWeight {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    Real.exp (zeroPotentialLogWeight p) = meridionalRadius p / p.1 := by
  rw [← inv_div, ← exp_neg_zeroPotentialLogWeight hp, Real.exp_neg, inv_inv]

private lemma partialRho_zeroPotentialLogWeight_val {p : ℝ × ℝ}
    (hp : p ∈ meridionalHalfPlane) :
    partialRho zeroPotentialLogWeight p = -1 / p.1 + p.1 / (p.1 ^ 2 + p.2 ^ 2) := by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  have hr2 : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := (sqSum_pos hp).ne'
  have hsq : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2) p := by fun_prop
  rw [funext zeroPotentialLogWeight_def,
    partialRho_fun_add ((differentiableAt_fst (𝕜 := ℝ)).log hp1.ne').fun_neg
      ((differentiableAt_const _).fun_mul (hsq.log hr2)),
    partialRho_neg, partialRho_log (differentiableAt_fst (𝕜 := ℝ)) hp1.ne', partialRho_fst,
    partialRho_const_mul, partialRho_log hsq hr2, partialRho_sum_sq]
  field_simp [hp1.ne', hr2]

private lemma partialZ_zeroPotentialLogWeight_val {p : ℝ × ℝ}
    (hp : p ∈ meridionalHalfPlane) :
    partialZ zeroPotentialLogWeight p = p.2 / (p.1 ^ 2 + p.2 ^ 2) := by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  have hr2 : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := (sqSum_pos hp).ne'
  have hsq : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2) p := by fun_prop
  rw [funext zeroPotentialLogWeight_def,
    partialZ_fun_add ((differentiableAt_fst (𝕜 := ℝ)).log hp1.ne').fun_neg
      ((differentiableAt_const _).fun_mul (hsq.log hr2)),
    partialZ_neg, partialZ_log (differentiableAt_fst (𝕜 := ℝ)) hp1.ne', partialZ_fst,
    partialZ_const_mul, partialZ_log hsq hr2, partialZ_sum_sq]
  field_simp [hr2]; ring

/-- The reciprocal Euclidean radius $(r, z) \mapsto (r^2 + z^2)^{-1/2}$ solves the stationary
axially symmetric Schrödinger equation with zero potential on `meridionalHalfPlane`. -/
theorem isSchrodingerSolOn_inv_meridionalRadius :
    IsSchrodingerSolOn (fun _ ↦ 0) (fun p ↦ 1 / meridionalRadius p) meridionalHalfPlane := by
  intro p hp
  have hu : EqOn (fokkerPlanckPotential zeroPotentialLogWeight) (fun _ ↦ 0)
      meridionalHalfPlane := fun _ hq ↦ fokkerPlanckPotential_zeroPotentialLogWeight hq
  have hY : EqOn (seedWave zeroPotentialLogWeight) (fun q ↦ 1 / meridionalRadius q)
      meridionalHalfPlane := fun q hq ↦ by
    have hq1 : 0 < q.1 := (mem_meridionalHalfPlane_iff q).mp hq
    rw [seedWave_def, exp_neg_zeroPotentialLogWeight hq]
    field_simp [hq1.ne']
  rw [← schrodingerOp_congr_open isOpen_meridionalHalfPlane hu hY hp]
  exact schrodingerOp_seedWave hp (contDiffAt_zeroPotentialLogWeight hp)

/-- Evaluating the logarithmic seed weight $-\ln(r f(r, z))$ on the zero-potential fundamental
solution $f(r, z) = (r^2 + z^2)^{-1/2}$ yields `zeroPotentialLogWeight` on
`meridionalHalfPlane`. -/
theorem neg_log_mul_inv_meridionalRadius_eq_zeroPotentialLogWeight {p : ℝ × ℝ}
    (hp : p ∈ meridionalHalfPlane) :
    -Real.log (p.1 * (1 / meridionalRadius p)) = zeroPotentialLogWeight p := by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  have hR : 0 < meridionalRadius p := meridionalRadius_pos hp
  rw [mul_one_div, Real.log_div hp1.ne' hR.ne', meridionalRadius_def,
    Real.log_sqrt (sqSum_pos hp).le, zeroPotentialLogWeight_def]
  ring

/-! ### 2. Radial shift ansatz $s(r, z) = S(r^2 + z^2)$ and universal Eq. (22) -/

/-- Radial shift ansatz $s(r, z) = S(r^2 + z^2)$ in the squared Euclidean radius. -/
def radialShift (S : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  S (p.1 ^ 2 + p.2 ^ 2)

theorem radialShift_def (S : ℝ → ℝ) (p : ℝ × ℝ) :
    radialShift S p = S (p.1 ^ 2 + p.2 ^ 2) := by rfl

@[simp, grind =] theorem radialShift_apply (S : ℝ → ℝ) (p : ℝ × ℝ) :
    radialShift S p = S (p.1 ^ 2 + p.2 ^ 2) := by rfl

private lemma contDiffAt_radialShift {n : ℕ∞ω} {S : ℝ → ℝ} {p : ℝ × ℝ}
    (hS : ContDiffAt ℝ n S (p.1 ^ 2 + p.2 ^ 2)) :
    ContDiffAt ℝ n (radialShift S) p := by
  rw [funext (radialShift_def S)]
  exact hS.fun_comp p (contDiffAt_sqSum n p)

private lemma partialRho_radialShift {S : ℝ → ℝ} {p : ℝ × ℝ}
    (hS : DifferentiableAt ℝ S (p.1 ^ 2 + p.2 ^ 2)) :
    partialRho (radialShift S) p = 2 * p.1 * deriv S (p.1 ^ 2 + p.2 ^ 2) := by
  have hsq : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2) p := by fun_prop
  rw [funext (radialShift_def S), partialRho_comp_scalar hS hsq, partialRho_sum_sq]
  ring

private lemma partialZ_radialShift {S : ℝ → ℝ} {p : ℝ × ℝ}
    (hS : DifferentiableAt ℝ S (p.1 ^ 2 + p.2 ^ 2)) :
    partialZ (radialShift S) p = 2 * p.2 * deriv S (p.1 ^ 2 + p.2 ^ 2) := by
  have hsq : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2) p := by fun_prop
  rw [funext (radialShift_def S), partialZ_comp_scalar hS hsq, partialZ_sum_sq]
  ring

private lemma darbouxAuxV_zeroPotentialLogWeight_eq (s : ℝ × ℝ → ℝ) :
    darbouxAuxV zeroPotentialLogWeight s =
      fun q ↦ s q - Real.log q.1 + Real.log (q.1 ^ 2 + q.2 ^ 2) :=
  funext fun q ↦ by rw [darbouxAuxV_def, zeroPotentialLogWeight_def]; ring

private lemma partialRho_darbouxAuxV_radialShift {S : ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p ∈ meridionalHalfPlane) (hS : DifferentiableAt ℝ S (p.1 ^ 2 + p.2 ^ 2)) :
    partialRho (darbouxAuxV zeroPotentialLogWeight (radialShift S)) p =
      2 * p.1 * deriv S (p.1 ^ 2 + p.2 ^ 2) - 1 / p.1 + 2 * p.1 / (p.1 ^ 2 + p.2 ^ 2) := by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  have hr2 : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := (sqSum_pos hp).ne'
  have hsq : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2) p := by fun_prop
  have hs1 : DifferentiableAt ℝ (radialShift S) p := hS.comp p hsq
  have hlog1 : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ Real.log q.1) p :=
    (differentiableAt_fst (𝕜 := ℝ)).log hp1.ne'
  have hlog2 : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ Real.log (q.1 ^ 2 + q.2 ^ 2)) p :=
    hsq.log hr2
  rw [darbouxAuxV_zeroPotentialLogWeight_eq,
    partialRho_fun_add (hs1.fun_sub hlog1) hlog2, partialRho_sub hs1 hlog1,
    partialRho_radialShift hS, partialRho_log (differentiableAt_fst (𝕜 := ℝ)) hp1.ne',
    partialRho_fst, partialRho_log hsq hr2, partialRho_sum_sq]

private lemma partialZ_darbouxAuxV_radialShift {S : ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p ∈ meridionalHalfPlane) (hS : DifferentiableAt ℝ S (p.1 ^ 2 + p.2 ^ 2)) :
    partialZ (darbouxAuxV zeroPotentialLogWeight (radialShift S)) p =
      2 * p.2 * deriv S (p.1 ^ 2 + p.2 ^ 2) + 2 * p.2 / (p.1 ^ 2 + p.2 ^ 2) := by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  have hr2 : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := (sqSum_pos hp).ne'
  have hsq : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2) p := by fun_prop
  have hs1 : DifferentiableAt ℝ (radialShift S) p := hS.comp p hsq
  have hlog1 : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ Real.log q.1) p :=
    (differentiableAt_fst (𝕜 := ℝ)).log hp1.ne'
  have hlog2 : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ Real.log (q.1 ^ 2 + q.2 ^ 2)) p :=
    hsq.log hr2
  rw [darbouxAuxV_zeroPotentialLogWeight_eq,
    partialZ_fun_add (hs1.fun_sub hlog1) hlog2, partialZ_sub hs1 hlog1,
    partialZ_radialShift hS, partialZ_comp_fst Real.log,
    partialZ_log hsq hr2, partialZ_sum_sq]
  ring

/-- Exact formula for $G = s_r V_r + s_z V_z$ under `zeroPotentialLogWeight` and a differentiable
radial shift `radialShift S`: $G(r, z) = 2 S'(r^2 + z^2)(2 (r^2 + z^2) S'(r^2 + z^2) + 1)$. -/
theorem darbouxG_zeroPotentialLogWeight_radialShift {S : ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p ∈ meridionalHalfPlane) (hS : DifferentiableAt ℝ S (p.1 ^ 2 + p.2 ^ 2)) :
    darbouxG (darbouxAuxV zeroPotentialLogWeight (radialShift S)) (radialShift S) p =
      2 * deriv S (p.1 ^ 2 + p.2 ^ 2) *
        (2 * (p.1 ^ 2 + p.2 ^ 2) * deriv S (p.1 ^ 2 + p.2 ^ 2) + 1) := by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  have hr2 : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := (sqSum_pos hp).ne'
  rw [darbouxG_def, partialRho_darbouxAuxV_radialShift hp hS,
    partialZ_darbouxAuxV_radialShift hp hS, partialRho_radialShift hS, partialZ_radialShift hS]
  field_simp [hp1.ne', hr2]; ring

private lemma radialShift_second_partials {S : ℝ → ℝ} {p : ℝ × ℝ}
    (hS : ContDiffAt ℝ 2 S (p.1 ^ 2 + p.2 ^ 2)) :
    partialRho (partialRho (radialShift S)) p =
        2 * deriv S (p.1 ^ 2 + p.2 ^ 2) +
          4 * p.1 ^ 2 * deriv (deriv S) (p.1 ^ 2 + p.2 ^ 2) ∧
      partialRho (partialZ (radialShift S)) p =
        4 * p.1 * p.2 * deriv (deriv S) (p.1 ^ 2 + p.2 ^ 2) ∧
      partialZ (partialZ (radialShift S)) p =
        2 * deriv S (p.1 ^ 2 + p.2 ^ 2) +
          4 * p.2 ^ 2 * deriv (deriv S) (p.1 ^ 2 + p.2 ^ 2) := by
  have hdS : ContDiffAt ℝ 1 (deriv S) (p.1 ^ 2 + p.2 ^ 2) :=
    contDiffAt_deriv_of_lt hS (by simp) (by norm_num)
  have hsq_cont : Continuous (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2) := by fun_prop
  have hS_ev_p : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 2 S (q.1 ^ 2 + q.2 ^ 2) :=
    hsq_cont.continuousAt.eventually (hS.eventually (by simp))
  have hdS1 := hdS.differentiableAt one_ne_zero
  have hsq_d : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2) p := by fun_prop
  have hdS_rad : DifferentiableAt ℝ (radialShift (deriv S)) p := hdS1.comp p hsq_d
  have hr_ev : partialRho (radialShift S) =ᶠ[𝓝 p] fun q ↦ 2 * q.1 * radialShift (deriv S) q :=
    hS_ev_p.mono fun _ hq ↦ partialRho_radialShift (hq.differentiableAt (by norm_num))
  have hz_ev : partialZ (radialShift S) =ᶠ[𝓝 p] fun q ↦ 2 * q.2 * radialShift (deriv S) q :=
    hS_ev_p.mono fun _ hq ↦ partialZ_radialShift (hq.differentiableAt (by norm_num))
  refine ⟨?_, ?_, ?_⟩
  · rw [partialRho_congr_nhds hr_ev,
      partialRho_mul ((differentiableAt_const 2).fun_mul (differentiableAt_fst (𝕜 := ℝ))) hdS_rad,
      partialRho_const_mul, partialRho_fst, partialRho_radialShift hdS1, radialShift_apply]; ring
  · rw [partialRho_congr_nhds hz_ev,
      partialRho_mul ((differentiableAt_const 2).fun_mul (differentiableAt_snd (𝕜 := ℝ))) hdS_rad,
      partialRho_const_mul, partialRho_snd, partialRho_radialShift hdS1, radialShift_apply]; ring
  · rw [partialZ_congr_nhds hz_ev,
      partialZ_mul ((differentiableAt_const 2).fun_mul (differentiableAt_snd (𝕜 := ℝ))) hdS_rad,
      partialZ_const_mul, partialZ_snd, partialZ_radialShift hdS1, radialShift_apply]; ring

private lemma radialShift_auxV_second_partials {S : ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p ∈ meridionalHalfPlane) (hS : ContDiffAt ℝ 2 S (p.1 ^ 2 + p.2 ^ 2)) :
    let V := darbouxAuxV zeroPotentialLogWeight (radialShift S)
    let s := radialShift S
    let x := p.1 ^ 2 + p.2 ^ 2
    let s1 := deriv S x
    let s2 := deriv (deriv S) x
    partialRho (partialRho V) p = 2 * s1 + 4 * p.1 ^ 2 * s2 + 1 / p.1 ^ 2 +
        2 * (p.2 ^ 2 - p.1 ^ 2) / x ^ 2 ∧
      partialRho (partialZ V) p = 4 * p.1 * p.2 * s2 - 4 * p.1 * p.2 / x ^ 2 ∧
      partialZ (partialZ V) p = 2 * s1 + 4 * p.2 ^ 2 * s2 +
        2 * (p.1 ^ 2 - p.2 ^ 2) / x ^ 2 ∧
      darbouxH V s p = (p.1 ^ 2 - p.2 ^ 2) * (2 / x ^ 2 - 4 * s2) ∧
      darbouxT V s p = -2 * p.1 * p.2 * (2 / x ^ 2 - 4 * s2) := by
  intro V s x s1 s2
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  have hr2 : x ≠ 0 := (sqSum_pos hp).ne'
  have hsq_cont : Continuous (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2) := by fun_prop
  have hU : ∀ᶠ q in 𝓝 p, q ∈ meridionalHalfPlane ∧ ContDiffAt ℝ 2 S (q.1 ^ 2 + q.2 ^ 2) :=
    Filter.inter_mem (isOpen_meridionalHalfPlane.mem_nhds hp)
      (hsq_cont.continuousAt.eventually (hS.eventually (by simp)))
  have hVr_ev : partialRho V =ᶠ[𝓝 p] fun q ↦
      2 * q.1 * radialShift (deriv S) q - 1 / q.1 + 2 * q.1 / (q.1 ^ 2 + q.2 ^ 2) :=
    hU.mono fun _ ⟨hq, hSq⟩ ↦
      partialRho_darbouxAuxV_radialShift hq (hSq.differentiableAt (by norm_num))
  have hVz_ev : partialZ V =ᶠ[𝓝 p] fun q ↦
      2 * q.2 * radialShift (deriv S) q + 2 * q.2 / (q.1 ^ 2 + q.2 ^ 2) :=
    hU.mono fun _ ⟨hq, hSq⟩ ↦
      partialZ_darbouxAuxV_radialShift hq (hSq.differentiableAt (by norm_num))
  have hdS1 : DifferentiableAt ℝ (deriv S) x :=
    (contDiffAt_deriv_of_lt hS (by simp) (by norm_num)).differentiableAt one_ne_zero
  have hsq : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2) p := by fun_prop
  have hdS_rad : DifferentiableAt ℝ (radialShift (deriv S)) p := hdS1.comp p hsq
  have h2r_d :=
    ((differentiableAt_const (2 : ℝ)).fun_mul (differentiableAt_fst (𝕜 := ℝ))).fun_mul hdS_rad
  have h2z_d :=
    ((differentiableAt_const (2 : ℝ)).fun_mul (differentiableAt_snd (𝕜 := ℝ))).fun_mul hdS_rad
  have hinv_d := diff_div (differentiableAt_const (1 : ℝ)) (differentiableAt_fst (𝕜 := ℝ)) hp1.ne'
  have hrr_frac :=
    diff_div ((differentiableAt_const (2 : ℝ)).fun_mul (differentiableAt_fst (𝕜 := ℝ))) hsq hr2
  have hzz_frac :=
    diff_div ((differentiableAt_const (2 : ℝ)).fun_mul (differentiableAt_snd (𝕜 := ℝ))) hsq hr2
  have hVrr : partialRho (partialRho V) p =
      2 * s1 + 4 * p.1 ^ 2 * s2 + 1 / p.1 ^ 2 + 2 * (p.2 ^ 2 - p.1 ^ 2) / x ^ 2 := by
    rw [partialRho_congr_nhds hVr_ev, partialRho_fun_add (h2r_d.fun_sub hinv_d) hrr_frac,
      partialRho_sub h2r_d hinv_d,
      partialRho_mul ((differentiableAt_const 2).fun_mul (differentiableAt_fst (𝕜 := ℝ))) hdS_rad,
      partialRho_const_mul, partialRho_fst, partialRho_radialShift hdS1, radialShift_apply,
      partialRho_div (differentiableAt_const 1) (differentiableAt_fst (𝕜 := ℝ)) hp1.ne',
      partialRho_const, partialRho_fst,
      partialRho_div ((differentiableAt_const 2).fun_mul (differentiableAt_fst (𝕜 := ℝ))) hsq hr2,
      partialRho_const_mul, partialRho_fst, partialRho_sum_sq]
    dsimp only [x, s1, s2]; field_simp [hp1.ne', hr2]; ring
  have hVrz : partialRho (partialZ V) p = 4 * p.1 * p.2 * s2 - 4 * p.1 * p.2 / x ^ 2 := by
    rw [partialRho_congr_nhds hVz_ev, partialRho_fun_add h2z_d hzz_frac,
      partialRho_mul ((differentiableAt_const 2).fun_mul (differentiableAt_snd (𝕜 := ℝ))) hdS_rad,
      partialRho_const_mul, partialRho_snd, partialRho_radialShift hdS1, radialShift_apply,
      partialRho_div ((differentiableAt_const 2).fun_mul (differentiableAt_snd (𝕜 := ℝ))) hsq hr2,
      partialRho_const_mul, partialRho_snd, partialRho_sum_sq]
    dsimp only [x, s2]; field_simp [hr2]; ring
  have hVzz : partialZ (partialZ V) p =
      2 * s1 + 4 * p.2 ^ 2 * s2 + 2 * (p.1 ^ 2 - p.2 ^ 2) / x ^ 2 := by
    rw [partialZ_congr_nhds hVz_ev, partialZ_fun_add h2z_d hzz_frac,
      partialZ_mul ((differentiableAt_const 2).fun_mul (differentiableAt_snd (𝕜 := ℝ))) hdS_rad,
      partialZ_const_mul, partialZ_snd, partialZ_radialShift hdS1, radialShift_apply,
      partialZ_div ((differentiableAt_const 2).fun_mul (differentiableAt_snd (𝕜 := ℝ))) hsq hr2,
      partialZ_const_mul, partialZ_snd, partialZ_sum_sq]
    dsimp only [x, s1, s2]; field_simp [hr2]; ring
  obtain ⟨hsrr, hsrz, _⟩ := radialShift_second_partials hS
  refine ⟨hVrr, hVrz, hVzz, ?_, ?_⟩
  · rw [darbouxH_def, hVzz, hsrr]; dsimp only [x, s1, s2]; ring
  · rw [darbouxT_def, hVrz, hsrz]; dsimp only [x, s2]; ring

private lemma radialShift_det_values {S : ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p ∈ meridionalHalfPlane) (hS : ContDiffAt ℝ 3 S (p.1 ^ 2 + p.2 ^ 2)) :
    let V := darbouxAuxV zeroPotentialLogWeight (radialShift S)
    let s := radialShift S
    let x := p.1 ^ 2 + p.2 ^ 2
    let s1 := deriv S x
    let s2 := deriv (deriv S) x
    let s3 := deriv (deriv (deriv S)) x
    darbouxDetEq1 V s p = 0 ∧
      darbouxDetEq2 V s p =
        8 * s1 ^ 2 *
          (8 * x ^ 3 * s1 ^ 4 - 8 * x ^ 3 * s1 * s3 + 8 * x ^ 3 * s2 ^ 2 +
            12 * x ^ 2 * s1 ^ 3 - 8 * x ^ 2 * s1 * s2 - 4 * x ^ 2 * s3 +
            6 * x * s1 ^ 2 - 12 * x * s2 - 3 * s1) := by
  intro V s x s1 s2 s3
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  have hr2 : x ≠ 0 := (sqSum_pos hp).ne'
  have hdS2 : ContDiffAt ℝ 2 (deriv S) x := contDiffAt_deriv_of_lt hS (by simp) (by norm_num)
  have hddS : ContDiffAt ℝ 1 (deriv (deriv S)) x :=
    contDiffAt_deriv_of_lt hdS2 (by simp) (by norm_num)
  have hS2 : ContDiffAt ℝ 2 S x := hS.of_le (by norm_num)
  have hsq_cont : Continuous (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2) := by fun_prop
  have hU : ∀ᶠ q in 𝓝 p, q ∈ meridionalHalfPlane ∧ ContDiffAt ℝ 2 S (q.1 ^ 2 + q.2 ^ 2) :=
    Filter.inter_mem (isOpen_meridionalHalfPlane.mem_nhds hp)
      (hsq_cont.continuousAt.eventually (hS2.eventually (by simp)))
  have hsq : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2) p := by fun_prop
  have hdS1 := hdS2.differentiableAt (by norm_num)
  have hdS_rad : DifferentiableAt ℝ (radialShift (deriv S)) p := hdS1.comp p hsq
  have hddS1 := hddS.differentiableAt one_ne_zero
  have hddS_rad : DifferentiableAt ℝ (radialShift (deriv (deriv S))) p := hddS1.comp p hsq
  have hG_ev : darbouxG V s =ᶠ[𝓝 p] fun q ↦
      2 * radialShift (deriv S) q * (2 * (q.1 ^ 2 + q.2 ^ 2) * radialShift (deriv S) q + 1) :=
    hU.mono fun _ ⟨hq, hSq⟩ ↦
      darbouxG_zeroPotentialLogWeight_radialShift hq (hSq.differentiableAt (by norm_num))
  have hH_ev : darbouxH V s =ᶠ[𝓝 p] fun q ↦
      (q.1 ^ 2 - q.2 ^ 2) * (2 / (q.1 ^ 2 + q.2 ^ 2) ^ 2 - 4 * radialShift (deriv (deriv S)) q) :=
    hU.mono fun _ ⟨hq, hSq⟩ ↦ (radialShift_auxV_second_partials hq hSq).2.2.2.1
  have hT_ev : darbouxT V s =ᶠ[𝓝 p] fun q ↦
      -2 * q.1 * q.2 * (2 / (q.1 ^ 2 + q.2 ^ 2) ^ 2 - 4 * radialShift (deriv (deriv S)) q) :=
    hU.mono fun _ ⟨hq, hSq⟩ ↦ (radialShift_auxV_second_partials hq hSq).2.2.2.2
  have h2x_d : DifferentiableAt ℝ
      (fun q : ℝ × ℝ ↦ 2 * (q.1 ^ 2 + q.2 ^ 2) * radialShift (deriv S) q + 1) p :=
    (((differentiableAt_const 2).fun_mul hsq).fun_mul hdS_rad).fun_add (differentiableAt_const 1)
  have hGr : partialRho (darbouxG V s) p =
      8 * p.1 * s1 ^ 2 + 4 * p.1 * (4 * x * s1 + 1) * s2 := by
    rw [partialRho_congr_nhds hG_ev,
      partialRho_mul ((differentiableAt_const 2).fun_mul hdS_rad) h2x_d, partialRho_const_mul,
      partialRho_fun_add (((differentiableAt_const 2).fun_mul hsq).fun_mul hdS_rad)
        (differentiableAt_const 1),
      partialRho_const, partialRho_mul ((differentiableAt_const 2).fun_mul hsq) hdS_rad,
      partialRho_const_mul, partialRho_sum_sq, partialRho_radialShift hdS1, radialShift_apply]
    dsimp only [x, s1, s2]; ring
  have hGz : partialZ (darbouxG V s) p =
      8 * p.2 * s1 ^ 2 + 4 * p.2 * (4 * x * s1 + 1) * s2 := by
    rw [partialZ_congr_nhds hG_ev,
      partialZ_mul ((differentiableAt_const 2).fun_mul hdS_rad) h2x_d, partialZ_const_mul,
      partialZ_fun_add (((differentiableAt_const 2).fun_mul hsq).fun_mul hdS_rad)
        (differentiableAt_const 1),
      partialZ_const, partialZ_mul ((differentiableAt_const 2).fun_mul hsq) hdS_rad,
      partialZ_const_mul, partialZ_sum_sq, partialZ_radialShift hdS1, radialShift_apply]
    dsimp only [x, s1, s2]; ring
  have hA_d : DifferentiableAt ℝ
      (fun q : ℝ × ℝ ↦ 2 / (q.1 ^ 2 + q.2 ^ 2) ^ 2 - 4 * radialShift (deriv (deriv S)) q) p :=
    (diff_div (differentiableAt_const 2) (hsq.fun_pow 2) (pow_ne_zero 2 hr2)).fun_sub
      ((differentiableAt_const 4).fun_mul hddS_rad)
  have hAr : partialRho
      (fun q : ℝ × ℝ ↦ 2 / (q.1 ^ 2 + q.2 ^ 2) ^ 2 - 4 * radialShift (deriv (deriv S)) q) p =
      -8 * p.1 / x ^ 3 - 8 * p.1 * s3 := by
    rw [partialRho_sub (diff_div (differentiableAt_const 2) (hsq.fun_pow 2) (pow_ne_zero 2 hr2))
        ((differentiableAt_const 4).fun_mul hddS_rad),
      partialRho_div (differentiableAt_const 2) (hsq.fun_pow 2) (pow_ne_zero 2 hr2),
      partialRho_const, partialRho_pow 2 hsq, partialRho_sum_sq,
      partialRho_const_mul, partialRho_radialShift hddS1]
    dsimp only [x, s3]; field_simp [hr2]; ring
  have hAz : partialZ
      (fun q : ℝ × ℝ ↦ 2 / (q.1 ^ 2 + q.2 ^ 2) ^ 2 - 4 * radialShift (deriv (deriv S)) q) p =
      -8 * p.2 / x ^ 3 - 8 * p.2 * s3 := by
    rw [partialZ_sub (diff_div (differentiableAt_const 2) (hsq.fun_pow 2) (pow_ne_zero 2 hr2))
        ((differentiableAt_const 4).fun_mul hddS_rad),
      partialZ_div (differentiableAt_const 2) (hsq.fun_pow 2) (pow_ne_zero 2 hr2),
      partialZ_const, partialZ_pow 2 hsq, partialZ_sum_sq,
      partialZ_const_mul, partialZ_radialShift hddS1]
    dsimp only [x, s3]; field_simp [hr2]; ring
  have hdiff_d : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.1 ^ 2 - q.2 ^ 2) p := by fun_prop
  have hHr : partialRho (darbouxH V s) p =
      2 * p.1 * (2 / x ^ 2 - 4 * s2) +
        (p.1 ^ 2 - p.2 ^ 2) * (-8 * p.1 / x ^ 3 - 8 * p.1 * s3) := by
    rw [partialRho_congr_nhds hH_ev, partialRho_mul hdiff_d hA_d,
      partialRho_sub ((differentiableAt_fst (𝕜 := ℝ)).fun_pow 2)
        ((differentiableAt_snd (𝕜 := ℝ)).fun_pow 2),
      partialRho_pow 2 (differentiableAt_fst (𝕜 := ℝ)), partialRho_fst,
      partialRho_comp_snd (fun z ↦ z ^ 2), hAr, radialShift_apply]; ring
  have hHz : partialZ (darbouxH V s) p =
      -2 * p.2 * (2 / x ^ 2 - 4 * s2) +
        (p.1 ^ 2 - p.2 ^ 2) * (-8 * p.2 / x ^ 3 - 8 * p.2 * s3) := by
    rw [partialZ_congr_nhds hH_ev, partialZ_mul hdiff_d hA_d,
      partialZ_sub ((differentiableAt_fst (𝕜 := ℝ)).fun_pow 2)
        ((differentiableAt_snd (𝕜 := ℝ)).fun_pow 2),
      partialZ_comp_fst (fun r ↦ r ^ 2), partialZ_pow 2 (differentiableAt_snd (𝕜 := ℝ)),
      partialZ_snd, hAz, radialShift_apply]; ring
  have hprod_d : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ -2 * q.1 * q.2) p := by fun_prop
  have hTr : partialRho (darbouxT V s) p =
      -2 * p.2 * (2 / x ^ 2 - 4 * s2) + (-2 * p.1 * p.2) * (-8 * p.1 / x ^ 3 - 8 * p.1 * s3) := by
    rw [partialRho_congr_nhds hT_ev, partialRho_mul hprod_d hA_d,
      partialRho_mul ((differentiableAt_const (-2 : ℝ)).fun_mul (differentiableAt_fst (𝕜 := ℝ)))
        (differentiableAt_snd (𝕜 := ℝ)),
      partialRho_const_mul, partialRho_fst, partialRho_snd, hAr, radialShift_apply]; ring
  have hTz : partialZ (darbouxT V s) p =
      -2 * p.1 * (2 / x ^ 2 - 4 * s2) + (-2 * p.1 * p.2) * (-8 * p.2 / x ^ 3 - 8 * p.2 * s3) := by
    rw [partialZ_congr_nhds hT_ev, partialZ_mul hprod_d hA_d,
      partialZ_mul ((differentiableAt_const (-2 : ℝ)).fun_mul (differentiableAt_fst (𝕜 := ℝ)))
        (differentiableAt_snd (𝕜 := ℝ)),
      partialZ_const_mul, partialZ_fst, partialZ_snd, hAz, radialShift_apply]; ring
  have hS_d := hS.differentiableAt (by norm_num)
  obtain ⟨hsrr, hsrz, hszz⟩ := radialShift_second_partials hS2
  obtain ⟨hVrr, hVrz, hVzz, hH_p, hT_p⟩ := radialShift_auxV_second_partials hp hS2
  have hG_p := darbouxG_zeroPotentialLogWeight_radialShift hp hS_d
  rw [darbouxDetEq1_def, darbouxDetEq2_def, hG_p, hH_p, hT_p, hGr, hGz, hHr, hHz, hTr, hTz,
    partialRho_darbouxAuxV_radialShift hp hS_d, partialZ_darbouxAuxV_radialShift hp hS_d,
    hVrr, hVrz, hVzz, hsrr, hsrz, hszz, partialRho_radialShift hS_d, partialZ_radialShift hS_d]
  dsimp only [x, s1, s2, s3]
  exact ⟨by field_simp [hp1.ne', hr2]; ring, by field_simp [hp1.ne', hr2]; ring⟩

/-- For `zeroPotentialLogWeight` and any $C^3$ scalar profile $S : \mathbb{R} \to \mathbb{R}$,
the radial shift $s(r, z) = S(r^2 + z^2)$ satisfies the first determining nonlinear PDE
`darbouxDetEq1 = 0` identically on `meridionalHalfPlane`. -/
theorem darbouxDetEq1_zeroPotentialLogWeight_radialShift {S : ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p ∈ meridionalHalfPlane) (hS : ContDiffAt ℝ 3 S (p.1 ^ 2 + p.2 ^ 2)) :
    darbouxDetEq1 (darbouxAuxV zeroPotentialLogWeight (radialShift S)) (radialShift S) p = 0 :=
  (radialShift_det_values hp hS).1

/-! ### 3. Two-parameter radial shift $s_0$ (Eq. (28)) and Eqs. (22)–(23) -/

/-- One-variable radial profile
$S(x) = -\frac{1}{2}\ln x + \ln(x^{C_1} + C) - \ln((1 - 2 C_1) x^{C_1} + (1 + 2 C_1) C)$. -/
def radialSolProfile (C1 C x : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * Real.log x + Real.log (x ^ C1 + C) -
    Real.log ((1 - 2 * C1) * x ^ C1 + (1 + 2 * C1) * C)

theorem radialSolProfile_def (C1 C x : ℝ) :
    radialSolProfile C1 C x =
      -(1 / 2 : ℝ) * Real.log x + Real.log (x ^ C1 + C) -
        Real.log ((1 - 2 * C1) * x ^ C1 + (1 + 2 * C1) * C) := by rfl

/-- Two-parameter radial Darboux shift `s_0(r, z) = radialSolProfile C1 C (r^2 + z^2)` solving the
determining system associated with `zeroPotentialLogWeight`. -/
def radialSolShift (C1 C : ℝ) (p : ℝ × ℝ) : ℝ :=
  radialShift (radialSolProfile C1 C) p

theorem radialSolShift_def (C1 C : ℝ) (p : ℝ × ℝ) :
    radialSolShift C1 C p = radialSolProfile C1 C (p.1 ^ 2 + p.2 ^ 2) := by rfl

@[simp, grind =] theorem radialSolShift_apply (C1 C : ℝ) (p : ℝ × ℝ) :
    radialSolShift C1 C p = radialSolProfile C1 C (p.1 ^ 2 + p.2 ^ 2) := by rfl

/-- Open meridional subdomain where both logarithmic arguments $(r^2 + z^2)^{C_1} + C$ and
$(1 - 2 C_1)(r^2 + z^2)^{C_1} + (1 + 2 C_1) C$ of `radialSolShift` are nonzero. -/
def radialFamilyDomain (C1 C : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p ∈ meridionalHalfPlane ∧
    (p.1 ^ 2 + p.2 ^ 2) ^ C1 + C ≠ 0 ∧
    (1 - 2 * C1) * (p.1 ^ 2 + p.2 ^ 2) ^ C1 + (1 + 2 * C1) * C ≠ 0}

theorem radialFamilyDomain_def (C1 C : ℝ) :
    radialFamilyDomain C1 C =
      {p : ℝ × ℝ | p ∈ meridionalHalfPlane ∧
        (p.1 ^ 2 + p.2 ^ 2) ^ C1 + C ≠ 0 ∧
        (1 - 2 * C1) * (p.1 ^ 2 + p.2 ^ 2) ^ C1 + (1 + 2 * C1) * C ≠ 0} := by rfl

@[simp, grind =] theorem mem_radialFamilyDomain_iff (C1 C : ℝ) (p : ℝ × ℝ) :
    p ∈ radialFamilyDomain C1 C ↔
      p ∈ meridionalHalfPlane ∧
        (p.1 ^ 2 + p.2 ^ 2) ^ C1 + C ≠ 0 ∧
        (1 - 2 * C1) * (p.1 ^ 2 + p.2 ^ 2) ^ C1 + (1 + 2 * C1) * C ≠ 0 := by rfl

private lemma continuousOn_rpow_sqSum (C1 : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ (p.1 ^ 2 + p.2 ^ 2) ^ C1) meridionalHalfPlane :=
  fun p hp ↦
    ((Real.contDiffAt_rpow_const_of_ne (n := 1) (sqSum_pos hp).ne').fun_comp p
      (contDiffAt_sqSum 1 p)).continuousAt.continuousWithinAt

/-- Openness of `radialFamilyDomain C1 C` in $\mathbb{R}^2$. -/
theorem isOpen_radialFamilyDomain (C1 C : ℝ) : IsOpen (radialFamilyDomain C1 C) := by
  have hcont := continuousOn_rpow_sqSum C1
  have h1 : IsOpen (meridionalHalfPlane ∩
      (fun p : ℝ × ℝ ↦ (p.1 ^ 2 + p.2 ^ 2) ^ C1 + C) ⁻¹' {0}ᶜ) :=
    (hcont.add continuousOn_const).isOpen_inter_preimage
      isOpen_meridionalHalfPlane isOpen_compl_singleton
  have h2 : IsOpen (meridionalHalfPlane ∩
      (fun p : ℝ × ℝ ↦ (1 - 2 * C1) * (p.1 ^ 2 + p.2 ^ 2) ^ C1 + (1 + 2 * C1) * C) ⁻¹' {0}ᶜ) :=
    ((continuousOn_const.mul hcont).add continuousOn_const).isOpen_inter_preimage
      isOpen_meridionalHalfPlane isOpen_compl_singleton
  convert h1.inter h2 using 1
  ext p; simp [radialFamilyDomain_def]; tauto

private lemma eventually_radialSolProfile_domain {C1 C x : ℝ}
    (hx : 0 < x) (hD1 : x ^ C1 + C ≠ 0)
    (hD2 : (1 - 2 * C1) * x ^ C1 + (1 + 2 * C1) * C ≠ 0) :
    ∀ᶠ y in 𝓝 x,
      0 < y ∧ y ^ C1 + C ≠ 0 ∧ (1 - 2 * C1) * y ^ C1 + (1 + 2 * C1) * C ≠ 0 := by
  have hrp : ContinuousAt (fun y : ℝ ↦ y ^ C1) x :=
    (Real.contDiffAt_rpow_const_of_ne (n := 1) hx.ne').continuousAt
  exact Filter.inter_mem (isOpen_Ioi.mem_nhds (mem_Ioi.mpr hx))
    (Filter.inter_mem ((hrp.add continuousAt_const).eventually_ne hD1)
      (((continuousAt_const.mul hrp).add continuousAt_const).eventually_ne hD2))

private lemma contDiffAt_radialSolProfile {C1 C x : ℝ} {n : ℕ∞ω}
    (hx : 0 < x) (hD1 : x ^ C1 + C ≠ 0)
    (hD2 : (1 - 2 * C1) * x ^ C1 + (1 + 2 * C1) * C ≠ 0) :
    ContDiffAt ℝ n (radialSolProfile C1 C) x := by
  have hrpow : ContDiffAt ℝ n (fun t : ℝ ↦ t ^ C1) x :=
    Real.contDiffAt_rpow_const_of_ne hx.ne'
  rw [funext (radialSolProfile_def C1 C)]
  exact ((contDiffAt_const.mul (contDiffAt_id.log hx.ne')).add
    ((hrpow.add contDiffAt_const).log hD1)).sub
    (((contDiffAt_const.mul hrpow).add contDiffAt_const).log hD2)

private def logLinD1 (a b c x : ℝ) : ℝ :=
  a * c * x ^ c / (x * (a * x ^ c + b))

private def logLinD2 (a b c x : ℝ) : ℝ :=
  a * c * x ^ c * ((c - 1) * b - a * x ^ c) / (x ^ 2 * (a * x ^ c + b) ^ 2)

private def logLinD3 (a b c x : ℝ) : ℝ :=
  a * c * x ^ c *
    ((c - 1) * (c - 2) * b ^ 2 - (c ^ 2 + 3 * c - 4) * a * b * x ^ c +
      2 * a ^ 2 * (x ^ c) ^ 2) /
    (x ^ 3 * (a * x ^ c + b) ^ 3)

private lemma hasDerivAt_log_lin_rpow {a b c x : ℝ} (hx : 0 < x) (hD : a * x ^ c + b ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ Real.log (a * t ^ c + b)) (logLinD1 a b c x) x := by
  have hrp : HasDerivAt (fun t : ℝ ↦ t ^ c) (c * x ^ (c - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  refine (((hrp.const_mul a).add_const b).log hD).congr_deriv ?_
  rw [logLinD1, rpow_sub_one_eq_div hx]
  set Dx : ℝ := a * x ^ c + b
  field_simp [hx.ne', hD]

private lemma hasDerivAt_logLinD1 {a b c x : ℝ} (hx : 0 < x) (hD : a * x ^ c + b ≠ 0) :
    HasDerivAt (logLinD1 a b c) (logLinD2 a b c x) x := by
  have hrp : HasDerivAt (fun t : ℝ ↦ t ^ c) (c * x ^ (c - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hD_d : HasDerivAt (fun t : ℝ ↦ a * t ^ c + b) (a * (c * x ^ (c - 1))) x :=
    (hrp.const_mul a).add_const b
  have hnum := hrp.const_mul (a * c)
  have hden := (hasDerivAt_id' x).fun_mul hD_d
  refine (hnum.fun_div hden (mul_ne_zero hx.ne' hD)).congr_deriv ?_
  rw [logLinD2, rpow_sub_one_eq_div hx]
  set Dx : ℝ := a * x ^ c + b
  field_simp [hx.ne', hD]; dsimp only [Dx]; ring

private lemma hasDerivAt_logLinD2 {a b c x : ℝ} (hx : 0 < x) (hD : a * x ^ c + b ≠ 0) :
    HasDerivAt (logLinD2 a b c) (logLinD3 a b c x) x := by
  have hrp : HasDerivAt (fun t : ℝ ↦ t ^ c) (c * x ^ (c - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hD_d : HasDerivAt (fun t : ℝ ↦ a * t ^ c + b) (a * (c * x ^ (c - 1))) x :=
    (hrp.const_mul a).add_const b
  have hlin_d := (hasDerivAt_const x ((c - 1) * b)).fun_sub (hrp.const_mul a)
  have hnum := (hrp.const_mul (a * c)).fun_mul hlin_d
  have hden := ((hasDerivAt_id' x).fun_pow 2).fun_mul (hD_d.fun_pow 2)
  have hden0 : x ^ 2 * (a * x ^ c + b) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hx.ne') (pow_ne_zero 2 hD)
  refine (hnum.fun_div hden hden0).congr_deriv ?_
  rw [logLinD3, rpow_sub_one_eq_div hx]
  set Dx : ℝ := a * x ^ c + b
  field_simp [hx.ne', hD]; dsimp only [Dx]; ring

private lemma radialSolProfile_derivs {C1 C x : ℝ}
    (hx : 0 < x) (hD1 : x ^ C1 + C ≠ 0)
    (hD2 : (1 - 2 * C1) * x ^ C1 + (1 + 2 * C1) * C ≠ 0) :
    deriv (radialSolProfile C1 C) x =
        -(1 / (2 * x)) + logLinD1 1 C C1 x - logLinD1 (1 - 2 * C1) ((1 + 2 * C1) * C) C1 x ∧
      deriv (deriv (radialSolProfile C1 C)) x =
        1 / (2 * x ^ 2) + logLinD2 1 C C1 x - logLinD2 (1 - 2 * C1) ((1 + 2 * C1) * C) C1 x ∧
      deriv (deriv (deriv (radialSolProfile C1 C))) x =
        -1 / x ^ 3 + logLinD3 1 C C1 x - logLinD3 (1 - 2 * C1) ((1 + 2 * C1) * C) C1 x := by
  have hd1_at : ∀ {y : ℝ}, 0 < y → y ^ C1 + C ≠ 0 →
      (1 - 2 * C1) * y ^ C1 + (1 + 2 * C1) * C ≠ 0 →
      HasDerivAt (radialSolProfile C1 C)
        (-(1 / (2 * y)) + logLinD1 1 C C1 y -
          logLinD1 (1 - 2 * C1) ((1 + 2 * C1) * C) C1 y) y := by
    intro y hy hy1 hy2
    have h0 : HasDerivAt (fun t : ℝ ↦ -(1 / 2 : ℝ) * Real.log t) (-(1 / (2 * y))) y :=
      ((Real.hasDerivAt_log hy.ne').const_mul (-(1 / 2 : ℝ))).congr_deriv (by field_simp [hy.ne'])
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.log (t ^ C1 + C)) (logLinD1 1 C C1 y) y := by
      simpa only [one_mul] using
        hasDerivAt_log_lin_rpow (a := 1) (b := C) (c := C1) hy (by simpa using hy1)
    have h2 := hasDerivAt_log_lin_rpow (a := 1 - 2 * C1) (b := (1 + 2 * C1) * C) (c := C1) hy hy2
    rw [funext (radialSolProfile_def C1 C)]
    exact (h0.fun_add h1).fun_sub h2
  have hd2_at : ∀ {y : ℝ}, 0 < y → y ^ C1 + C ≠ 0 →
      (1 - 2 * C1) * y ^ C1 + (1 + 2 * C1) * C ≠ 0 →
      HasDerivAt (fun t ↦ -(1 / (2 * t)) + logLinD1 1 C C1 t -
          logLinD1 (1 - 2 * C1) ((1 + 2 * C1) * C) C1 t)
        (1 / (2 * y ^ 2) + logLinD2 1 C C1 y -
          logLinD2 (1 - 2 * C1) ((1 + 2 * C1) * C) C1 y) y := by
    intro y hy hy1 hy2
    have h0 : HasDerivAt (fun t : ℝ ↦ -(1 / (2 * t))) (1 / (2 * y ^ 2)) y := by
      refine (((hasDerivAt_const y (1 : ℝ)).fun_div ((hasDerivAt_id' y).const_mul 2)
        (mul_ne_zero two_ne_zero hy.ne')).fun_neg).congr_deriv ?_
      field_simp [hy.ne']; ring
    have h1 := hasDerivAt_logLinD1 (a := 1) (b := C) (c := C1) hy (by simpa using hy1)
    have h2 := hasDerivAt_logLinD1 (a := 1 - 2 * C1) (b := (1 + 2 * C1) * C) (c := C1) hy hy2
    exact (h0.fun_add h1).fun_sub h2
  have hd3_at : HasDerivAt (fun t ↦ 1 / (2 * t ^ 2) + logLinD2 1 C C1 t -
        logLinD2 (1 - 2 * C1) ((1 + 2 * C1) * C) C1 t)
      (-1 / x ^ 3 + logLinD3 1 C C1 x -
        logLinD3 (1 - 2 * C1) ((1 + 2 * C1) * C) C1 x) x := by
    have h0 : HasDerivAt (fun t : ℝ ↦ 1 / (2 * t ^ 2)) (-1 / x ^ 3) x := by
      refine ((hasDerivAt_const x (1 : ℝ)).fun_div (((hasDerivAt_id' x).fun_pow 2).const_mul 2)
        (mul_ne_zero two_ne_zero (pow_ne_zero 2 hx.ne'))).congr_deriv ?_
      field_simp [hx.ne']; ring
    have h1 := hasDerivAt_logLinD2 (a := 1) (b := C) (c := C1) hx (by simpa using hD1)
    have h2 := hasDerivAt_logLinD2 (a := 1 - 2 * C1) (b := (1 + 2 * C1) * C) (c := C1) hx hD2
    exact (h0.fun_add h1).fun_sub h2
  have hU := eventually_radialSolProfile_domain hx hD1 hD2
  have hev1 : deriv (radialSolProfile C1 C) =ᶠ[𝓝 x]
      fun t ↦ -(1 / (2 * t)) + logLinD1 1 C C1 t -
        logLinD1 (1 - 2 * C1) ((1 + 2 * C1) * C) C1 t :=
    hU.mono fun _ ⟨hy, hy1, hy2⟩ ↦ (hd1_at hy hy1 hy2).deriv
  have hev2 : deriv (deriv (radialSolProfile C1 C)) =ᶠ[𝓝 x]
      fun t ↦ 1 / (2 * t ^ 2) + logLinD2 1 C C1 t -
        logLinD2 (1 - 2 * C1) ((1 + 2 * C1) * C) C1 t :=
    hU.eventually_nhds.mono fun y hyU ↦ by
      obtain ⟨hy, hy1, hy2⟩ := hyU.self_of_nhds
      have hloc : deriv (radialSolProfile C1 C) =ᶠ[𝓝 y]
          fun t ↦ -(1 / (2 * t)) + logLinD1 1 C C1 t -
            logLinD1 (1 - 2 * C1) ((1 + 2 * C1) * C) C1 t :=
        hyU.mono fun _ ⟨hz, hz1, hz2⟩ ↦ (hd1_at hz hz1 hz2).deriv
      rw [hloc.deriv_eq, (hd2_at hy hy1 hy2).deriv]
  exact ⟨(hd1_at hx hD1 hD2).deriv, hev1.deriv_eq.trans (hd2_at hx hD1 hD2).deriv,
    hev2.deriv_eq.trans hd3_at.deriv⟩

/-- Exact formula for $G = s_r V_r + s_z V_z$ on `radialFamilyDomain C1 C`:
$G(r, z) = \frac{8 C C_1^2 \rho^{C_1}(8 C C_1^2 \rho^{C_1} - D_1 D_2)}{\rho D_1^2 D_2^2}$, where
$\rho = r^2 + z^2$, $D_1 = \rho^{C_1} + C$, and $D_2 = (1 - 2 C_1)\rho^{C_1} + (1 + 2 C_1) C$. -/
theorem darbouxG_radialSolShift {C1 C : ℝ} {p : ℝ × ℝ} (hp : p ∈ radialFamilyDomain C1 C) :
    darbouxG (darbouxAuxV zeroPotentialLogWeight (radialSolShift C1 C))
        (radialSolShift C1 C) p =
      8 * C * C1 ^ 2 * (p.1 ^ 2 + p.2 ^ 2) ^ C1 *
        (8 * C * C1 ^ 2 * (p.1 ^ 2 + p.2 ^ 2) ^ C1 -
          ((p.1 ^ 2 + p.2 ^ 2) ^ C1 + C) *
            ((1 - 2 * C1) * (p.1 ^ 2 + p.2 ^ 2) ^ C1 + (1 + 2 * C1) * C)) /
      ((p.1 ^ 2 + p.2 ^ 2) * ((p.1 ^ 2 + p.2 ^ 2) ^ C1 + C) ^ 2 *
        ((1 - 2 * C1) * (p.1 ^ 2 + p.2 ^ 2) ^ C1 + (1 + 2 * C1) * C) ^ 2) := by
  obtain ⟨hpM, hD1, hD2⟩ := hp
  have hx : 0 < p.1 ^ 2 + p.2 ^ 2 := sqSum_pos hpM
  have hS : DifferentiableAt ℝ (radialSolProfile C1 C) (p.1 ^ 2 + p.2 ^ 2) :=
    (contDiffAt_radialSolProfile (n := 1) hx hD1 hD2).differentiableAt one_ne_zero
  rw [show radialSolShift C1 C = radialShift (radialSolProfile C1 C) from rfl,
    darbouxG_zeroPotentialLogWeight_radialShift hpM hS,
    (radialSolProfile_derivs hx hD1 hD2).1, logLinD1, logLinD1]
  simp only [one_mul]
  set xp : ℝ := p.1 ^ 2 + p.2 ^ 2; set up : ℝ := xp ^ C1
  set D1p : ℝ := up + C; set D2p : ℝ := (1 - 2 * C1) * up + (1 + 2 * C1) * C
  field_simp [hx.ne', hD1, hD2]; dsimp only [D1p, D2p, up, xp]; ring

/-- For all real constants $C_1, C \in \mathbb{R}$, `radialSolShift C1 C` solves both coupled
third-order nonlinear determining PDEs `darbouxDetEq1 = 0` and `darbouxDetEq2 = 0` associated with
`zeroPotentialLogWeight` everywhere on `radialFamilyDomain C1 C`. -/
theorem isDarbouxDetSolOn_radialSolShift (C1 C : ℝ) :
    IsDarbouxDetSolOn zeroPotentialLogWeight (radialSolShift C1 C)
      (radialFamilyDomain C1 C) := by
  rw [isDarbouxDetSolOn_iff]
  rintro p ⟨hpM, hD1, hD2⟩
  have hx : 0 < p.1 ^ 2 + p.2 ^ 2 := sqSum_pos hpM
  have hS3 : ContDiffAt ℝ 3 (radialSolProfile C1 C) (p.1 ^ 2 + p.2 ^ 2) :=
    contDiffAt_radialSolProfile hx hD1 hD2
  obtain ⟨h1, h2⟩ := radialShift_det_values hpM hS3
  obtain ⟨hd1, hd2, hd3⟩ := radialSolProfile_derivs hx hD1 hD2
  refine ⟨h1, ?_⟩
  rw [show radialSolShift C1 C = radialShift (radialSolProfile C1 C) from rfl,
    h2, hd1, hd2, hd3, logLinD1, logLinD1, logLinD2, logLinD2, logLinD3, logLinD3]
  simp only [one_mul, one_pow]
  set xp : ℝ := p.1 ^ 2 + p.2 ^ 2; set up : ℝ := xp ^ C1
  set D1p : ℝ := up + C; set D2p : ℝ := (1 - 2 * C1) * up + (1 + 2 * C1) * C
  field_simp [hx.ne', hD1, hD2]; dsimp only [D1p, D2p, up, xp]; ring

/-! ### 4. Two-parameter family of solvable potentials $\tilde{u}(r, z)$ (Eq. (29)) -/

/-- Two-parameter family of solvable potentials
$\tilde{u}(r, z) = -8 \frac{C C_1^2 (r^2 + z^2)^{C_1 - 1}}{((r^2 + z^2)^{C_1} + C)^2}$. -/
def radialTransformedPotential (C1 C : ℝ) (p : ℝ × ℝ) : ℝ :=
  -8 * (C * C1 ^ 2 * (p.1 ^ 2 + p.2 ^ 2) ^ (C1 - 1) / ((p.1 ^ 2 + p.2 ^ 2) ^ C1 + C) ^ 2)

theorem radialTransformedPotential_def (C1 C : ℝ) (p : ℝ × ℝ) :
    radialTransformedPotential C1 C p =
      -8 * (C * C1 ^ 2 * (p.1 ^ 2 + p.2 ^ 2) ^ (C1 - 1) /
        ((p.1 ^ 2 + p.2 ^ 2) ^ C1 + C) ^ 2) := by rfl

/-- Open meridional subdomain where the denominator $(r^2 + z^2)^{C_1} + C$ of
`radialTransformedPotential C1 C` and `radialTransformedWave C1 C` is nonzero. -/
def radialPotentialDomain (C1 C : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p ∈ meridionalHalfPlane ∧ (p.1 ^ 2 + p.2 ^ 2) ^ C1 + C ≠ 0}

theorem radialPotentialDomain_def (C1 C : ℝ) :
    radialPotentialDomain C1 C =
      {p : ℝ × ℝ | p ∈ meridionalHalfPlane ∧ (p.1 ^ 2 + p.2 ^ 2) ^ C1 + C ≠ 0} := by rfl

@[simp, grind =] theorem mem_radialPotentialDomain_iff (C1 C : ℝ) (p : ℝ × ℝ) :
    p ∈ radialPotentialDomain C1 C ↔
      p ∈ meridionalHalfPlane ∧ (p.1 ^ 2 + p.2 ^ 2) ^ C1 + C ≠ 0 := by rfl

/-- Openness of `radialPotentialDomain C1 C` in $\mathbb{R}^2$. -/
theorem isOpen_radialPotentialDomain (C1 C : ℝ) : IsOpen (radialPotentialDomain C1 C) :=
  ((continuousOn_rpow_sqSum C1).add continuousOn_const).isOpen_inter_preimage
    isOpen_meridionalHalfPlane isOpen_compl_singleton

/-- `radialFamilyDomain C1 C` is contained in `radialPotentialDomain C1 C`. -/
theorem radialFamilyDomain_subset_radialPotentialDomain {C1 C : ℝ} :
    radialFamilyDomain C1 C ⊆ radialPotentialDomain C1 C := fun _ hp ↦ ⟨hp.1, hp.2.1⟩

/-- When $C > 0$, $(r^2 + z^2)^{C_1} + C > 0$ on `meridionalHalfPlane`, so
`meridionalHalfPlane ⊆ radialPotentialDomain C1 C` for every $C_1 \in \mathbb{R}$. -/
theorem meridionalHalfPlane_subset_radialPotentialDomain {C1 C : ℝ} (hC : 0 < C) :
    meridionalHalfPlane ⊆ radialPotentialDomain C1 C := fun _ hp ↦
  ⟨hp, (add_pos (Real.rpow_pos_of_pos (sqSum_pos hp) C1) hC).ne'⟩

/-- Evaluating `fokkerPlanckPotential` on the shifted logarithmic weight
`zeroPotentialLogWeight + radialSolShift C1 C` yields `radialTransformedPotential C1 C` everywhere
on `radialFamilyDomain C1 C`. -/
theorem fokkerPlanckPotential_add_radialSolShift_eq {C1 C : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ radialFamilyDomain C1 C) :
    fokkerPlanckPotential (fun q ↦ zeroPotentialLogWeight q + radialSolShift C1 C q) p =
      radialTransformedPotential C1 C p := by
  obtain ⟨hpM, hD1, hD2⟩ := hp
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hpM
  have hx : 0 < p.1 ^ 2 + p.2 ^ 2 := sqSum_pos hpM
  let S_tilde : ℝ → ℝ := fun x ↦
    Real.log (x ^ C1 + C) - Real.log ((1 - 2 * C1) * x ^ C1 + (1 + 2 * C1) * C)
  have hsum_eq : (fun q ↦ zeroPotentialLogWeight q + radialSolShift C1 C q) =
      fun q ↦ -Real.log q.1 + radialShift S_tilde q := funext fun q ↦ by
    rw [zeroPotentialLogWeight_def, radialSolShift_apply, radialSolProfile_def, radialShift_apply]
    ring
  have hSt2 : ContDiffAt ℝ 2 S_tilde (p.1 ^ 2 + p.2 ^ 2) := by
    have hrpow : ContDiffAt ℝ 2 (fun t : ℝ ↦ t ^ C1) (p.1 ^ 2 + p.2 ^ 2) :=
      Real.contDiffAt_rpow_const_of_ne hx.ne'
    exact ((hrpow.add contDiffAt_const).log hD1).sub
      (((contDiffAt_const.mul hrpow).add contDiffAt_const).log hD2)
  have hSt_d1 : ∀ {y : ℝ}, 0 < y → y ^ C1 + C ≠ 0 →
      (1 - 2 * C1) * y ^ C1 + (1 + 2 * C1) * C ≠ 0 →
      HasDerivAt S_tilde
        (logLinD1 1 C C1 y - logLinD1 (1 - 2 * C1) ((1 + 2 * C1) * C) C1 y) y := by
    intro y hy hy1 hy2
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.log (t ^ C1 + C)) (logLinD1 1 C C1 y) y := by
      simpa only [one_mul] using
        hasDerivAt_log_lin_rpow (a := 1) (b := C) (c := C1) hy (by simpa using hy1)
    exact h1.fun_sub
      (hasDerivAt_log_lin_rpow (a := 1 - 2 * C1) (b := (1 + 2 * C1) * C) (c := C1) hy hy2)
  have hd1 := (hSt_d1 hx hD1 hD2).deriv
  have hd2 : deriv (deriv S_tilde) (p.1 ^ 2 + p.2 ^ 2) =
      logLinD2 1 C C1 (p.1 ^ 2 + p.2 ^ 2) -
        logLinD2 (1 - 2 * C1) ((1 + 2 * C1) * C) C1 (p.1 ^ 2 + p.2 ^ 2) := by
    have hev : deriv S_tilde =ᶠ[𝓝 (p.1 ^ 2 + p.2 ^ 2)]
        fun y ↦ logLinD1 1 C C1 y - logLinD1 (1 - 2 * C1) ((1 + 2 * C1) * C) C1 y :=
      (eventually_radialSolProfile_domain hx hD1 hD2).mono fun _ ⟨hy, hy1, hy2⟩ ↦
        (hSt_d1 hy hy1 hy2).deriv
    rw [hev.deriv_eq]
    exact ((hasDerivAt_logLinD1 (a := 1) (b := C) (c := C1) hx (by simpa using hD1)).fun_sub
      (hasDerivAt_logLinD1 (a := 1 - 2 * C1) (b := (1 + 2 * C1) * C) (c := C1) hx hD2)).deriv
  have hU_p : ∀ᶠ q in 𝓝 p, q ∈ meridionalHalfPlane ∧ ContDiffAt ℝ 2 S_tilde (q.1 ^ 2 + q.2 ^ 2) :=
    Filter.inter_mem (isOpen_meridionalHalfPlane.mem_nhds hpM)
      ((by fun_prop : Continuous fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2).continuousAt.eventually
        (hSt2.eventually (by simp)))
  have hparts_ev : ∀ᶠ q in 𝓝 p,
      partialRho (fun w ↦ -Real.log w.1 + radialShift S_tilde w) q =
        -1 / q.1 + partialRho (radialShift S_tilde) q ∧
      partialZ (fun w ↦ -Real.log w.1 + radialShift S_tilde w) q =
        partialZ (radialShift S_tilde) q := by
    filter_upwards [hU_p] with q ⟨hqM, hStq⟩
    have hq1 : 0 < q.1 := (mem_meridionalHalfPlane_iff q).mp hqM
    have hlog_d := ((differentiableAt_fst (𝕜 := ℝ) (p := q)).log hq1.ne').fun_neg
    have hrad_d : DifferentiableAt ℝ (radialShift S_tilde) q :=
      (hStq.differentiableAt (by norm_num)).comp q (by fun_prop)
    refine ⟨?_, ?_⟩
    · rw [partialRho_fun_add hlog_d hrad_d, partialRho_neg,
        partialRho_log (differentiableAt_fst (𝕜 := ℝ)) hq1.ne', partialRho_fst]; ring
    · rw [partialZ_fun_add hlog_d hrad_d, partialZ_comp_fst (fun r ↦ -Real.log r), zero_add]
  have hr_ev : partialRho (fun q ↦ -Real.log q.1 + radialShift S_tilde q) =ᶠ[𝓝 p]
      fun q ↦ -1 / q.1 + partialRho (radialShift S_tilde) q := hparts_ev.mono fun _ h ↦ h.1
  have hz_ev : partialZ (fun q ↦ -Real.log q.1 + radialShift S_tilde q) =ᶠ[𝓝 p]
      partialZ (radialShift S_tilde) := hparts_ev.mono fun _ h ↦ h.2
  have hrad2 : ContDiffAt ℝ 2 (radialShift S_tilde) p := contDiffAt_radialShift hSt2
  have hrr : partialRho (partialRho (fun q ↦ -Real.log q.1 + radialShift S_tilde q)) p =
      1 / p.1 ^ 2 + partialRho (partialRho (radialShift S_tilde)) p := by
    rw [partialRho_congr_nhds hr_ev,
      partialRho_fun_add (diff_div (differentiableAt_const (-1 : ℝ))
        (differentiableAt_fst (𝕜 := ℝ)) hp1.ne') (differentiableAt_partialRho hrad2),
      partialRho_div (differentiableAt_const (-1 : ℝ)) (differentiableAt_fst (𝕜 := ℝ)) hp1.ne',
      partialRho_const, partialRho_fst]; ring
  have hzz := partialZ_congr_nhds hz_ev
  obtain ⟨hsrr, _, hszz⟩ := radialShift_second_partials hSt2
  have hSt_d := hSt2.differentiableAt (by norm_num)
  rw [hsum_eq, fokkerPlanckPotential_def, hrr, hzz, hr_ev.eq_of_nhds, hz_ev.eq_of_nhds,
    hsrr, hszz, partialRho_radialShift hSt_d, partialZ_radialShift hSt_d,
    hd1, hd2, logLinD1, logLinD1, logLinD2, logLinD2,
    radialTransformedPotential_def, rpow_sub_one_eq_div hx]
  simp only [one_mul]
  set xp : ℝ := p.1 ^ 2 + p.2 ^ 2; set up : ℝ := xp ^ C1
  set D1p : ℝ := up + C; set D2p : ℝ := (1 - 2 * C1) * up + (1 + 2 * C1) * C
  field_simp [hp1.ne', hx.ne', hD1, hD2]; dsimp only [D1p, D2p, up, xp]; ring

/-- For $C > 0$ and $C_1 \neq 0$, `radialTransformedPotential C1 C` is strictly negative at every
nonzero point $p \neq (0, 0)$ of $\mathbb{R}^2$. -/
theorem radialTransformedPotential_neg {C1 C : ℝ} (hC : 0 < C) (hC1 : C1 ≠ 0) {p : ℝ × ℝ}
    (hp : p ≠ (0, 0)) :
    radialTransformedPotential C1 C p < 0 := by
  have hx : 0 < p.1 ^ 2 + p.2 ^ 2 := sqSum_pos_of_ne_zero hp
  have hC1_sq : 0 < C1 ^ 2 := sq_pos_of_ne_zero hC1
  have hr1 : 0 < (p.1 ^ 2 + p.2 ^ 2) ^ (C1 - 1) := Real.rpow_pos_of_pos hx _
  have hr2 : 0 < (p.1 ^ 2 + p.2 ^ 2) ^ C1 + C := add_pos (Real.rpow_pos_of_pos hx _) hC
  rw [radialTransformedPotential_def]
  have hpos : 0 < C * C1 ^ 2 * (p.1 ^ 2 + p.2 ^ 2) ^ (C1 - 1) /
      ((p.1 ^ 2 + p.2 ^ 2) ^ C1 + C) ^ 2 := by positivity
  linarith

/-- For $C > 0$ and $C_1 \ge 1$, `radialTransformedPotential C1 C` has no singularities and is
globally continuous on all of $\mathbb{R}^2$ (including the origin $(0, 0)$). -/
theorem radialTransformedPotential_continuous {C1 C : ℝ} (hC : 0 < C) (hC1 : 1 ≤ C1) :
    Continuous (radialTransformedPotential C1 C) := by
  have hsq : Continuous (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2) := by fun_prop
  have hr1 : Continuous (fun q : ℝ × ℝ ↦ (q.1 ^ 2 + q.2 ^ 2) ^ (C1 - 1)) :=
    (Real.continuous_rpow_const (by linarith)).comp hsq
  have hr2 : Continuous (fun q : ℝ × ℝ ↦ (q.1 ^ 2 + q.2 ^ 2) ^ C1) :=
    (Real.continuous_rpow_const (by linarith)).comp hsq
  have hden_ne : ∀ q : ℝ × ℝ, ((q.1 ^ 2 + q.2 ^ 2) ^ C1 + C) ^ 2 ≠ 0 := fun q ↦ by
    have hnn : 0 ≤ (q.1 ^ 2 + q.2 ^ 2) ^ C1 := Real.rpow_nonneg (by positivity) C1
    exact pow_ne_zero 2 (by linarith)
  rw [funext (radialTransformedPotential_def C1 C)]
  exact continuous_const.mul
    ((continuous_const.mul hr1).div ((hr2.add continuous_const).pow 2) hden_ne)

/-- For $C > 0$ and $C_1 \ge 1$, `radialTransformedPotential C1 C` is strictly negative on
`meridionalHalfPlane`, globally continuous on $\mathbb{R}^2$, and $C^\infty$ smooth everywhere
away from the origin. -/
theorem radialTransformedPotential_neg_and_contDiffOn {C1 C : ℝ} (hC : 0 < C) (hC1 : 1 ≤ C1) :
    (∀ p ∈ meridionalHalfPlane, radialTransformedPotential C1 C p < 0) ∧
      Continuous (radialTransformedPotential C1 C) ∧
      ContDiffOn ℝ ∞ (radialTransformedPotential C1 C) {p : ℝ × ℝ | p ≠ (0, 0)} := by
  refine ⟨fun p hp ↦ radialTransformedPotential_neg hC (by linarith) ?_,
    radialTransformedPotential_continuous hC hC1, fun p hp ↦ ?_⟩
  · intro h0
    have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
    rw [h0] at hp1; exact lt_irrefl 0 hp1
  · have hx : 0 < p.1 ^ 2 + p.2 ^ 2 := sqSum_pos_of_ne_zero hp
    have hden : (p.1 ^ 2 + p.2 ^ 2) ^ C1 + C ≠ 0 :=
      (add_pos (Real.rpow_pos_of_pos hx C1) hC).ne'
    have hsq := contDiffAt_sqSum ∞ p
    have hr1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ (q.1 ^ 2 + q.2 ^ 2) ^ (C1 - 1)) p :=
      (Real.contDiffAt_rpow_const_of_ne hx.ne').fun_comp p hsq
    have hr2 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ (q.1 ^ 2 + q.2 ^ 2) ^ C1) p :=
      (Real.contDiffAt_rpow_const_of_ne hx.ne').fun_comp p hsq
    rw [funext (radialTransformedPotential_def C1 C)]
    exact (contDiffAt_const.mul
      ((contDiffAt_const.mul hr1).div ((hr2.add contDiffAt_const).pow 2)
        (pow_ne_zero 2 hden))).contDiffWithinAt

/-! ### 5. Wave-level radial Darboux formula (Eq. (30)) and conjugate system (Eqs. (31)–(32)) -/

/-- Transformed wave function $\tilde{Y}(r, z) = Y_z - \frac{((1 + 2 C_1) \rho^{C_1} +
C(1 - 2 C_1))(z Y - \sqrt{\rho} Q)}{2 \rho (\rho^{C_1} + C)}$ with $\rho = r^2 + z^2$. -/
def radialTransformedWave (C1 C : ℝ) (Y Q : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialZ Y p -
    (((1 + 2 * C1) * (p.1 ^ 2 + p.2 ^ 2) ^ C1 + C * (1 - 2 * C1)) *
      (p.2 * Y p - meridionalRadius p * Q p)) /
    (2 * (p.1 ^ 2 + p.2 ^ 2) * ((p.1 ^ 2 + p.2 ^ 2) ^ C1 + C))

theorem radialTransformedWave_def (C1 C : ℝ) (Y Q : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    radialTransformedWave C1 C Y Q p =
      partialZ Y p -
        (((1 + 2 * C1) * (p.1 ^ 2 + p.2 ^ 2) ^ C1 + C * (1 - 2 * C1)) *
          (p.2 * Y p - meridionalRadius p * Q p)) /
        (2 * (p.1 ^ 2 + p.2 ^ 2) * ((p.1 ^ 2 + p.2 ^ 2) ^ C1 + C)) := by rfl

/-- Nonlocal conjugate system for `(Y, Q)` associated with `zeroPotentialLogWeight`:
component 1 is $(Y_r + \frac{r Y}{r^2 + z^2})\frac{r}{\sqrt{r^2 + z^2}} - Q_z$, and
component 2 is $(Y_z + \frac{z Y}{r^2 + z^2})\frac{r}{\sqrt{r^2 + z^2}} + Q_r$. -/
def radialNonlocalSystem (Y Q : ℝ × ℝ → ℝ) : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) :=
  (fun p ↦ (partialRho Y p + p.1 * Y p / (p.1 ^ 2 + p.2 ^ 2)) *
      (p.1 / meridionalRadius p) - partialZ Q p,
   fun p ↦ (partialZ Y p + p.2 * Y p / (p.1 ^ 2 + p.2 ^ 2)) *
      (p.1 / meridionalRadius p) + partialRho Q p)

theorem radialNonlocalSystem_def (Y Q : ℝ × ℝ → ℝ) :
    radialNonlocalSystem Y Q =
      (fun p ↦ (partialRho Y p + p.1 * Y p / (p.1 ^ 2 + p.2 ^ 2)) *
          (p.1 / meridionalRadius p) - partialZ Q p,
       fun p ↦ (partialZ Y p + p.2 * Y p / (p.1 ^ 2 + p.2 ^ 2)) *
          (p.1 / meridionalRadius p) + partialRho Q p) := by rfl

@[simp, grind =] theorem radialNonlocalSystem_fst (Y Q : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (radialNonlocalSystem Y Q).1 p =
      (partialRho Y p + p.1 * Y p / (p.1 ^ 2 + p.2 ^ 2)) *
        (p.1 / meridionalRadius p) - partialZ Q p := by rfl

@[simp, grind =] theorem radialNonlocalSystem_snd (Y Q : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (radialNonlocalSystem Y Q).2 p =
      (partialZ Y p + p.2 * Y p / (p.1 ^ 2 + p.2 ^ 2)) *
        (p.1 / meridionalRadius p) + partialRho Q p := by rfl

/-- Pointwise equivalence between `radialNonlocalSystem` and
`waveNonlocalSystem zeroPotentialLogWeight` on `meridionalHalfPlane`. -/
theorem radialNonlocalSystem_eq_waveNonlocalSystem {Y Q : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p ∈ meridionalHalfPlane) :
    (radialNonlocalSystem Y Q).1 p = (waveNonlocalSystem zeroPotentialLogWeight Y Q).1 p ∧
      (radialNonlocalSystem Y Q).2 p = (waveNonlocalSystem zeroPotentialLogWeight Y Q).2 p := by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  have hr2 : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := (sqSum_pos hp).ne'
  have hR : 0 < meridionalRadius p := meridionalRadius_pos hp
  rw [radialNonlocalSystem_fst, radialNonlocalSystem_snd,
    waveNonlocalSystem_fst, waveNonlocalSystem_snd,
    exp_neg_zeroPotentialLogWeight hp,
    partialRho_zeroPotentialLogWeight_val hp, partialZ_zeroPotentialLogWeight_val hp]
  constructor
  · field_simp [hp1.ne', hr2, hR.ne']; ring
  · field_simp [hp1.ne', hr2, hR.ne']

/-- If `(Y, Q)` are $C^2$ on an open subdomain `Ω ⊆ meridionalHalfPlane` and solve
`radialNonlocalSystem Y Q = 0` on `Ω`, then `Y` solves the zero-potential stationary axially
symmetric Schrödinger equation on `Ω`. -/
theorem isSchrodingerSolOn_zero_of_radialNonlocalSystem {Y Q : ℝ × ℝ → ℝ}
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hΩsub : Ω ⊆ meridionalHalfPlane)
    (hY : ContDiffOn ℝ 2 Y Ω) (hQ : ContDiffOn ℝ 2 Q Ω)
    (hsys : ∀ p ∈ Ω, (radialNonlocalSystem Y Q).1 p = 0 ∧ (radialNonlocalSystem Y Q).2 p = 0) :
    IsSchrodingerSolOn (fun _ ↦ 0) Y Ω := by
  have hh : ContDiffOn ℝ 2 zeroPotentialLogWeight Ω := fun _ hp ↦
    (contDiffAt_zeroPotentialLogWeight (hΩsub hp)).contDiffWithinAt
  have hwave : ∀ p ∈ Ω, (waveNonlocalSystem zeroPotentialLogWeight Y Q).1 p = 0 ∧
      (waveNonlocalSystem zeroPotentialLogWeight Y Q).2 p = 0 := fun p hp ↦ by
    obtain ⟨e1, e2⟩ := radialNonlocalSystem_eq_waveNonlocalSystem (Y := Y) (Q := Q) (hΩsub hp)
    exact ⟨e1.symm.trans (hsys p hp).1, e2.symm.trans (hsys p hp).2⟩
  have hnl : IsNonlocalSolOn zeroPotentialLogWeight
      (fun q ↦ Y q * Real.exp (-zeroPotentialLogWeight q), Q) Ω :=
    (isNonlocalSolOn_iff_waveNonlocalSystem hΩ (hh.of_le (by norm_num))
      (hY.of_le (by norm_num))).mpr hwave
  have hsch := isSchrodingerSolOn_of_isNonlocalSolOn hΩ hΩsub hh (hY.mul hh.neg.exp) hQ
    (fun _ hp ↦ (fokkerPlanckPotential_zeroPotentialLogWeight (hΩsub hp)).symm) hnl
  have heq : (fun q ↦ Y q * Real.exp (-zeroPotentialLogWeight q) *
      Real.exp (zeroPotentialLogWeight q)) = Y := funext fun q ↦ by
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rwa [heq] at hsch

/-- On any open convex rectangle `I ×ˢ J ⊆ meridionalHalfPlane`, every $C^2$ zero-potential
Schrödinger solution `Y` admits a $C^2$ conjugate function `Q` solving `radialNonlocalSystem Y Q`
on `I ×ˢ J`. -/
theorem exists_radialNonlocal_of_isSchrodingerSolOn {I J : Set ℝ}
    (hI : IsOpen I) (hIc : Convex ℝ I) (hJ : IsOpen J) (hJc : Convex ℝ J)
    (hsub : I ×ˢ J ⊆ meridionalHalfPlane) {Y : ℝ × ℝ → ℝ}
    (hY : ContDiffOn ℝ 2 Y (I ×ˢ J))
    (hsol : IsSchrodingerSolOn (fun _ ↦ 0) Y (I ×ˢ J)) :
    ∃ Q : ℝ × ℝ → ℝ, ContDiffOn ℝ 2 Q (I ×ˢ J) ∧
      ∀ p ∈ I ×ˢ J, (radialNonlocalSystem Y Q).1 p = 0 ∧ (radialNonlocalSystem Y Q).2 p = 0 := by
  have hh : ContDiffOn ℝ 2 zeroPotentialLogWeight (I ×ˢ J) := fun _ hp ↦
    (contDiffAt_zeroPotentialLogWeight (hsub hp)).contDiffWithinAt
  obtain ⟨Q, hQ, hwave⟩ := exists_waveNonlocal_of_isSchrodingerSolOn hI hIc hJ hJc hsub hh hY
    (fun _ hp ↦ (fokkerPlanckPotential_zeroPotentialLogWeight (hsub hp)).symm) hsol
  refine ⟨Q, hQ, fun p hp ↦ ?_⟩
  obtain ⟨e1, e2⟩ := radialNonlocalSystem_eq_waveNonlocalSystem (Y := Y) (Q := Q) (hsub hp)
  exact ⟨e1.trans (hwave p hp).1, e2.trans (hwave p hp).2⟩

/-- On `radialFamilyDomain C1 C` wherever `darbouxG ≠ 0`, `radialTransformedWave C1 C Y Q` agrees
identically with the general `nonlocalDarbouxWave` evaluated at `zeroPotentialLogWeight` and
`radialSolShift C1 C`. -/
theorem radialTransformedWave_eq_nonlocalDarbouxWave {C1 C : ℝ} {Y Q : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p ∈ radialFamilyDomain C1 C)
    (hG : darbouxG (darbouxAuxV zeroPotentialLogWeight (radialSolShift C1 C))
      (radialSolShift C1 C) p ≠ 0) :
    radialTransformedWave C1 C Y Q p =
      nonlocalDarbouxWave zeroPotentialLogWeight
        (darbouxAuxV zeroPotentialLogWeight (radialSolShift C1 C))
        (radialSolShift C1 C) Y Q p := by
  obtain ⟨hpM, hD1, hD2⟩ := hp
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hpM
  have hx : 0 < p.1 ^ 2 + p.2 ^ 2 := sqSum_pos hpM
  have hR : 0 < meridionalRadius p := meridionalRadius_pos hpM
  have hS2 : ContDiffAt ℝ 2 (radialSolProfile C1 C) (p.1 ^ 2 + p.2 ^ 2) :=
    contDiffAt_radialSolProfile hx hD1 hD2
  have hS1 : DifferentiableAt ℝ (radialSolProfile C1 C) (p.1 ^ 2 + p.2 ^ 2) :=
    hS2.differentiableAt (by norm_num)
  obtain ⟨hd1, hd2, _⟩ := radialSolProfile_derivs hx hD1 hD2
  obtain ⟨_, _, _, hH, hT⟩ := radialShift_auxV_second_partials hpM hS2
  have hCu : 8 * C * C1 ^ 2 * (p.1 ^ 2 + p.2 ^ 2) ^ C1 ≠ 0 := by
    intro h0; apply hG; rw [darbouxG_radialSolShift ⟨hpM, hD1, hD2⟩, h0]; simp
  have hC0 : C ≠ 0 := by intro h0; apply hCu; rw [h0]; ring
  have hC10 : C1 ≠ 0 := by intro h0; apply hCu; rw [h0]; ring
  have hu0 : (p.1 ^ 2 + p.2 ^ 2) ^ C1 ≠ 0 := (Real.rpow_pos_of_pos hx C1).ne'
  have hG_num : 8 * C * C1 ^ 2 * (p.1 ^ 2 + p.2 ^ 2) ^ C1 -
      ((p.1 ^ 2 + p.2 ^ 2) ^ C1 + C) *
        ((1 - 2 * C1) * (p.1 ^ 2 + p.2 ^ 2) ^ C1 + (1 + 2 * C1) * C) ≠ 0 := by
    intro h0; apply hG; rw [darbouxG_radialSolShift ⟨hpM, hD1, hD2⟩, h0]; simp
  rw [radialTransformedWave_def, nonlocalDarbouxWave_def, darbouxR1_def, darbouxR2_def,
    darbouxG_radialSolShift ⟨hpM, hD1, hD2⟩,
    show radialSolShift C1 C = radialShift (radialSolProfile C1 C) from rfl,
    hH, hT, exp_zeroPotentialLogWeight hpM, partialZ_zeroPotentialLogWeight_val hpM,
    partialRho_darbouxAuxV_radialShift hpM hS1, partialZ_darbouxAuxV_radialShift hpM hS1,
    partialRho_radialShift hS1, partialZ_radialShift hS1,
    hd1, hd2, logLinD1, logLinD1, logLinD2, logLinD2]
  simp only [one_mul]
  set xp : ℝ := p.1 ^ 2 + p.2 ^ 2
  set up : ℝ := xp ^ C1
  set D1p : ℝ := up + C
  set D2p : ℝ := (1 - 2 * C1) * up + (1 + 2 * C1) * C
  set Gnp : ℝ := 8 * C * C1 ^ 2 * up - D1p * D2p
  field_simp [hp1.ne', hx.ne', hR.ne', hD1, hD2, hC0, hC10, hu0, hG_num]
  dsimp only [Gnp, D1p, D2p, up, xp]
  ring

/-! ### 6. Direct full-domain Schrödinger proof for `radialTransformedWave` -/

private def radialAuxW (Y Q : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  q.2 * Y q - meridionalRadius q * Q q

private def radialWaveFactor (C1 C t : ℝ) : ℝ :=
  ((1 + 2 * C1) * t ^ C1 + C * (1 - 2 * C1)) / (2 * t * (t ^ C1 + C))

private lemma axisymmetricLaplacian_partialZ_eq_zero {Y : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hΩM : Ω ⊆ meridionalHalfPlane) (hY : ContDiffOn ℝ 3 Y Ω)
    (hharm : ∀ q ∈ Ω, axisymmetricLaplacian Y q = 0) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    axisymmetricLaplacian (partialZ Y) p = 0 := by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp (hΩM hp)
  have hnhds := hΩ.mem_nhds hp
  have hYr2 : ContDiffOn ℝ 2 (partialRho Y) Ω := partialRho_contDiffOn hΩ hY (by norm_num)
  have hYz2 : ContDiffOn ℝ 2 (partialZ Y) Ω := partialZ_contDiffOn hΩ hY (by norm_num)
  have hY2 : ContDiffOn ℝ 2 Y Ω := hY.of_le (by norm_num)
  have hcomm_on : EqOn (partialRho (partialZ Y)) (partialZ (partialRho Y)) Ω := fun _ hq ↦
    partialRho_partialZ_comm (hY2.contDiffAt (hΩ.mem_nhds hq))
  have hrr_z : partialRho (partialRho (partialZ Y)) p =
      partialZ (partialRho (partialRho Y)) p := by
    rw [partialRho_congr_open hΩ hcomm_on hp]
    exact partialRho_partialZ_comm (hYr2.contDiffAt hnhds)
  have hYrr_d : DifferentiableAt ℝ (partialRho (partialRho Y)) p :=
    differentiableAt_partialRho (hYr2.contDiffAt hnhds)
  have hYr_d : DifferentiableAt ℝ (partialRho Y) p :=
    differentiableAt_partialRho (hY2.contDiffAt hnhds)
  have hYzz_d : DifferentiableAt ℝ (partialZ (partialZ Y)) p :=
    differentiableAt_partialZ (hYz2.contDiffAt hnhds)
  have hdiv_d : DifferentiableAt ℝ (fun q ↦ partialRho Y q / q.1) p :=
    diff_div hYr_d (differentiableAt_fst (𝕜 := ℝ)) hp1.ne'
  have h0 : partialZ (axisymmetricLaplacian Y) p = 0 := by
    rw [partialZ_congr_open hΩ hharm hp, partialZ_const]
  have hdiv_z : partialZ (fun q ↦ partialRho Y q / q.1) p = partialZ (partialRho Y) p / p.1 := by
    rw [partialZ_div hYr_d (differentiableAt_fst (𝕜 := ℝ)) hp1.ne', partialZ_fst]
    field_simp [hp1.ne']; ring
  rw [funext (axisymmetricLaplacian_def Y),
    partialZ_fun_add (hYrr_d.fun_add hdiv_d) hYzz_d,
    partialZ_fun_add hYrr_d hdiv_d, hdiv_z] at h0
  rw [axisymmetricLaplacian_def, hrr_z, hcomm_on hp]
  linarith

private lemma radialAuxW_identities {Y Q : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hΩM : Ω ⊆ meridionalHalfPlane)
    (hY : ContDiffOn ℝ 3 Y Ω) (hQ : ContDiffOn ℝ 2 Q Ω)
    (hsys : ∀ p ∈ Ω, (radialNonlocalSystem Y Q).1 p = 0 ∧ (radialNonlocalSystem Y Q).2 p = 0) :
    ContDiffOn ℝ 2 (radialAuxW Y Q) Ω ∧
      (∀ p ∈ Ω, axisymmetricLaplacian (partialZ Y) p = 0) ∧
      (∀ p ∈ Ω,
        axisymmetricLaplacian (radialAuxW Y Q) p =
          4 * partialZ Y p + 2 * radialAuxW Y Q p / (p.1 ^ 2 + p.2 ^ 2) ∧
        2 * p.1 * partialRho (radialAuxW Y Q) p + 2 * p.2 * partialZ (radialAuxW Y Q) p =
          2 * (p.1 ^ 2 + p.2 ^ 2) * partialZ Y p + 2 * radialAuxW Y Q p) := by
  have hY2 : ContDiffOn ℝ 2 Y Ω := hY.of_le (by norm_num)
  have hR_cd : ContDiffOn ℝ 2 meridionalRadius Ω :=
    fun _ hq ↦ (contDiffAt_meridionalRadius (hΩM hq)).contDiffWithinAt
  have hW_cd : ContDiffOn ℝ 2 (radialAuxW Y Q) Ω :=
    (contDiffOn_snd.mul hY2).sub (hR_cd.mul hQ)
  have hY_harm : ∀ q ∈ Ω, axisymmetricLaplacian Y q = 0 := fun q hq ↦ by
    have hsol := isSchrodingerSolOn_zero_of_radialNonlocalSystem hΩ hΩM hY2 hQ hsys q hq
    rw [schrodingerOp_def] at hsol; linarith
  have hWr : EqOn (partialRho (radialAuxW Y Q))
      (fun q ↦ q.1 * partialZ Y q + q.2 * partialRho Y q +
        q.1 * radialAuxW Y Q q / (q.1 ^ 2 + q.2 ^ 2)) Ω := fun q hq ↦ by
    have hqM := hΩM hq
    have hx : q.1 ^ 2 + q.2 ^ 2 ≠ 0 := (sqSum_pos hqM).ne'
    have hR : 0 < meridionalRadius q := meridionalRadius_pos hqM
    have hYd := (hY2.contDiffAt (hΩ.mem_nhds hq)).differentiableAt (by norm_num)
    have hQd := (hQ.contDiffAt (hΩ.mem_nhds hq)).differentiableAt (by norm_num)
    have hRd := (contDiffAt_meridionalRadius (n := 1) hqM).differentiableAt one_ne_zero
    have hs2 := (hsys q hq).2
    rw [radialNonlocalSystem_snd] at hs2
    have hQr : partialRho Q q =
        -(partialZ Y q + q.2 * Y q / (q.1 ^ 2 + q.2 ^ 2)) * (q.1 / meridionalRadius q) := by
      linarith
    rw [show radialAuxW Y Q = fun w ↦ w.2 * Y w - meridionalRadius w * Q w from rfl,
      partialRho_sub ((differentiableAt_snd (𝕜 := ℝ)).fun_mul hYd) (hRd.fun_mul hQd),
      partialRho_mul (differentiableAt_snd (𝕜 := ℝ)) hYd, partialRho_snd,
      partialRho_mul hRd hQd, partialRho_meridionalRadius hqM, hQr]
    dsimp only [radialAuxW]
    field_simp [hx, hR.ne']
    ring_nf; rw [meridionalRadius_sq q]; ring
  have hWz : EqOn (partialZ (radialAuxW Y Q))
      (fun q ↦ q.2 * partialZ Y q - q.1 * partialRho Y q +
        q.2 * radialAuxW Y Q q / (q.1 ^ 2 + q.2 ^ 2)) Ω := fun q hq ↦ by
    have hqM := hΩM hq
    have hx : q.1 ^ 2 + q.2 ^ 2 ≠ 0 := (sqSum_pos hqM).ne'
    have hR : 0 < meridionalRadius q := meridionalRadius_pos hqM
    have hYd := (hY2.contDiffAt (hΩ.mem_nhds hq)).differentiableAt (by norm_num)
    have hQd := (hQ.contDiffAt (hΩ.mem_nhds hq)).differentiableAt (by norm_num)
    have hRd := (contDiffAt_meridionalRadius (n := 1) hqM).differentiableAt one_ne_zero
    have hs1 := (hsys q hq).1
    rw [radialNonlocalSystem_fst] at hs1
    have hQz : partialZ Q q =
        (partialRho Y q + q.1 * Y q / (q.1 ^ 2 + q.2 ^ 2)) * (q.1 / meridionalRadius q) := by
      linarith
    rw [show radialAuxW Y Q = fun w ↦ w.2 * Y w - meridionalRadius w * Q w from rfl,
      partialZ_sub ((differentiableAt_snd (𝕜 := ℝ)).fun_mul hYd) (hRd.fun_mul hQd),
      partialZ_mul (differentiableAt_snd (𝕜 := ℝ)) hYd, partialZ_snd,
      partialZ_mul hRd hQd, partialZ_meridionalRadius hqM, hQz]
    dsimp only [radialAuxW]
    field_simp [hx, hR.ne']
    ring_nf; rw [meridionalRadius_sq q]; ring
  refine ⟨hW_cd, fun p hp ↦ axisymmetricLaplacian_partialZ_eq_zero hΩ hΩM hY hY_harm hp,
    fun p hp ↦ ?_⟩
  have hpM := hΩM hp
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hpM
  have hx : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := (sqSum_pos hpM).ne'
  have hnhds := hΩ.mem_nhds hp
  have hYr_d : DifferentiableAt ℝ (partialRho Y) p :=
    differentiableAt_partialRho (hY2.contDiffAt hnhds)
  have hYz_d : DifferentiableAt ℝ (partialZ Y) p :=
    differentiableAt_partialZ (hY2.contDiffAt hnhds)
  have hWd : DifferentiableAt ℝ (radialAuxW Y Q) p :=
    (hW_cd.contDiffAt hnhds).differentiableAt (by norm_num)
  have hsq : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2) p := by fun_prop
  have hWrr : partialRho (partialRho (radialAuxW Y Q)) p =
      partialZ Y p + p.1 * partialRho (partialZ Y) p + p.2 * partialRho (partialRho Y) p +
        ((p.1 ^ 2 + p.2 ^ 2) * (radialAuxW Y Q p + p.1 * partialRho (radialAuxW Y Q) p) -
          p.1 * radialAuxW Y Q p * (2 * p.1)) / (p.1 ^ 2 + p.2 ^ 2) ^ 2 := by
    rw [partialRho_congr_open hΩ hWr hp,
      partialRho_fun_add (((differentiableAt_fst (𝕜 := ℝ)).fun_mul hYz_d).fun_add
          ((differentiableAt_snd (𝕜 := ℝ)).fun_mul hYr_d))
        (diff_div ((differentiableAt_fst (𝕜 := ℝ)).fun_mul hWd) hsq hx),
      partialRho_fun_add ((differentiableAt_fst (𝕜 := ℝ)).fun_mul hYz_d)
        ((differentiableAt_snd (𝕜 := ℝ)).fun_mul hYr_d),
      partialRho_mul (differentiableAt_fst (𝕜 := ℝ)) hYz_d, partialRho_fst,
      partialRho_mul (differentiableAt_snd (𝕜 := ℝ)) hYr_d, partialRho_snd,
      partialRho_div ((differentiableAt_fst (𝕜 := ℝ)).fun_mul hWd) hsq hx,
      partialRho_mul (differentiableAt_fst (𝕜 := ℝ)) hWd, partialRho_fst, partialRho_sum_sq]
    ring
  have hWzz : partialZ (partialZ (radialAuxW Y Q)) p =
      partialZ Y p + p.2 * partialZ (partialZ Y) p - p.1 * partialRho (partialZ Y) p +
        ((p.1 ^ 2 + p.2 ^ 2) * (radialAuxW Y Q p + p.2 * partialZ (radialAuxW Y Q) p) -
          p.2 * radialAuxW Y Q p * (2 * p.2)) / (p.1 ^ 2 + p.2 ^ 2) ^ 2 := by
    rw [partialZ_congr_open hΩ hWz hp,
      partialZ_fun_add (((differentiableAt_snd (𝕜 := ℝ)).fun_mul hYz_d).fun_sub
          ((differentiableAt_fst (𝕜 := ℝ)).fun_mul hYr_d))
        (diff_div ((differentiableAt_snd (𝕜 := ℝ)).fun_mul hWd) hsq hx),
      partialZ_sub ((differentiableAt_snd (𝕜 := ℝ)).fun_mul hYz_d)
        ((differentiableAt_fst (𝕜 := ℝ)).fun_mul hYr_d),
      partialZ_mul (differentiableAt_snd (𝕜 := ℝ)) hYz_d, partialZ_snd,
      partialZ_mul (differentiableAt_fst (𝕜 := ℝ)) hYr_d, partialZ_fst,
      ← partialRho_partialZ_comm (hY2.contDiffAt hnhds),
      partialZ_div ((differentiableAt_snd (𝕜 := ℝ)).fun_mul hWd) hsq hx,
      partialZ_mul (differentiableAt_snd (𝕜 := ℝ)) hWd, partialZ_snd, partialZ_sum_sq]
    ring
  have hYp := hY_harm p hp
  rw [axisymmetricLaplacian_def] at hYp
  constructor
  · rw [axisymmetricLaplacian_def, hWrr, hWzz, hWr hp, hWz hp]
    have hYzz_eq : partialZ (partialZ Y) p =
        -partialRho (partialRho Y) p - partialRho Y p / p.1 := by linarith
    rw [hYzz_eq]
    field_simp [hp1.ne', hx]; ring
  · rw [hWr hp, hWz hp]
    field_simp [hx]; ring

private lemma axisymmetricLaplacian_radialShift_mul {F : ℝ → ℝ} {W : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p ∈ meridionalHalfPlane) (hF : ContDiffAt ℝ 2 F (p.1 ^ 2 + p.2 ^ 2))
    (hW : ContDiffAt ℝ 2 W p) :
    axisymmetricLaplacian (fun q ↦ radialShift F q * W q) p =
      (4 * (p.1 ^ 2 + p.2 ^ 2) * deriv (deriv F) (p.1 ^ 2 + p.2 ^ 2) +
        6 * deriv F (p.1 ^ 2 + p.2 ^ 2)) * W p +
      F (p.1 ^ 2 + p.2 ^ 2) * axisymmetricLaplacian W p +
      2 * deriv F (p.1 ^ 2 + p.2 ^ 2) *
        (2 * p.1 * partialRho W p + 2 * p.2 * partialZ W p) := by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  have hM : ContDiffAt ℝ 2 (radialShift F) p := contDiffAt_radialShift hF
  have hMd := hM.differentiableAt (by norm_num)
  have hWd := hW.differentiableAt (by norm_num)
  have hMr_d := differentiableAt_partialRho hM
  have hMz_d := differentiableAt_partialZ hM
  have hWr_d := differentiableAt_partialRho hW
  have hWz_d := differentiableAt_partialZ hW
  have hr_ev : partialRho (fun q ↦ radialShift F q * W q) =ᶠ[𝓝 p]
      fun q ↦ partialRho (radialShift F) q * W q + radialShift F q * partialRho W q := by
    filter_upwards [hM.eventually (by simp), hW.eventually (by simp)] with q hMq hWq
    exact partialRho_mul (hMq.differentiableAt (by norm_num)) (hWq.differentiableAt (by norm_num))
  have hz_ev : partialZ (fun q ↦ radialShift F q * W q) =ᶠ[𝓝 p]
      fun q ↦ partialZ (radialShift F) q * W q + radialShift F q * partialZ W q := by
    filter_upwards [hM.eventually (by simp), hW.eventually (by simp)] with q hMq hWq
    exact partialZ_mul (hMq.differentiableAt (by norm_num)) (hWq.differentiableAt (by norm_num))
  have hrr : partialRho (partialRho (fun q ↦ radialShift F q * W q)) p =
      partialRho (partialRho (radialShift F)) p * W p +
        2 * partialRho (radialShift F) p * partialRho W p +
        radialShift F p * partialRho (partialRho W) p := by
    rw [partialRho_congr_nhds hr_ev,
      partialRho_fun_add (hMr_d.fun_mul hWd) (hMd.fun_mul hWr_d),
      partialRho_mul hMr_d hWd, partialRho_mul hMd hWr_d]
    ring
  have hzz : partialZ (partialZ (fun q ↦ radialShift F q * W q)) p =
      partialZ (partialZ (radialShift F)) p * W p +
        2 * partialZ (radialShift F) p * partialZ W p +
        radialShift F p * partialZ (partialZ W) p := by
    rw [partialZ_congr_nhds hz_ev,
      partialZ_fun_add (hMz_d.fun_mul hWd) (hMd.fun_mul hWz_d),
      partialZ_mul hMz_d hWd, partialZ_mul hMd hWz_d]
    ring
  obtain ⟨hsrr, _, hszz⟩ := radialShift_second_partials hF
  have hFd : DifferentiableAt ℝ F (p.1 ^ 2 + p.2 ^ 2) := hF.differentiableAt (by norm_num)
  rw [axisymmetricLaplacian_def, axisymmetricLaplacian_def, hrr, hzz, hr_ev.eq_of_nhds,
    hsrr, hszz, partialRho_radialShift hFd, partialZ_radialShift hFd, radialShift_apply]
  field_simp [hp1.ne']; ring

private lemma radialWaveFactor_derivs {C1 C x : ℝ} (hx : 0 < x) (hD1 : x ^ C1 + C ≠ 0) :
    ContDiffAt ℝ 2 (radialWaveFactor C1 C) x ∧
      deriv (radialWaveFactor C1 C) x =
        -(1 + 2 * C1) / (2 * x ^ 2) +
          2 * C * C1 * ((1 + C1) * x ^ C1 + C) / (x ^ 2 * (x ^ C1 + C) ^ 2) ∧
      deriv (deriv (radialWaveFactor C1 C)) x =
        (1 + 2 * C1) / x ^ 3 +
          2 * C * C1 *
            (C1 * (1 + C1) * x ^ C1 * (x ^ C1 + C) - 2 * ((1 + C1) * x ^ C1 + C) ^ 2) /
            (x ^ 3 * (x ^ C1 + C) ^ 3) := by
  have hrpow2 : ContDiffAt ℝ 2 (fun t : ℝ ↦ t ^ C1) x := Real.contDiffAt_rpow_const_of_ne hx.ne'
  have hcd : ContDiffAt ℝ 2 (radialWaveFactor C1 C) x := by
    rw [funext (fun t ↦ (rfl : radialWaveFactor C1 C t = _))]
    exact ((contDiffAt_const.mul hrpow2).add contDiffAt_const).div
      ((contDiffAt_const.mul contDiffAt_id).mul (hrpow2.add contDiffAt_const))
      (mul_ne_zero (mul_ne_zero two_ne_zero hx.ne') hD1)
  let F0 : ℝ → ℝ := fun t ↦ (1 + 2 * C1) / (2 * t) - 2 * C * C1 * (1 / (t * (t ^ C1 + C)))
  let F1 : ℝ → ℝ := fun t ↦ -(1 + 2 * C1) / (2 * t ^ 2) +
    2 * C * C1 * (((1 + C1) * t ^ C1 + C) / (t ^ 2 * (t ^ C1 + C) ^ 2))
  have hF_eq : ∀ {y : ℝ}, 0 < y → y ^ C1 + C ≠ 0 → radialWaveFactor C1 C y = F0 y := by
    intro y hy hy1; dsimp only [radialWaveFactor, F0]; field_simp [hy.ne', hy1]; ring
  have hd1_at : ∀ {y : ℝ}, 0 < y → y ^ C1 + C ≠ 0 → HasDerivAt F0 (F1 y) y := by
    intro y hy hy1
    have hrp : HasDerivAt (fun t : ℝ ↦ t ^ C1) (C1 * y ^ (C1 - 1)) y :=
      Real.hasDerivAt_rpow_const (Or.inl hy.ne')
    have h0 : HasDerivAt (fun t : ℝ ↦ (1 + 2 * C1) / (2 * t)) (-(1 + 2 * C1) / (2 * y ^ 2)) y :=
      ((hasDerivAt_const y (1 + 2 * C1)).fun_div ((hasDerivAt_id' y).const_mul 2)
        (mul_ne_zero two_ne_zero hy.ne')).congr_deriv (by field_simp [hy.ne']; ring)
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 / (t * (t ^ C1 + C)))
        (-(((1 + C1) * y ^ C1 + C) / (y ^ 2 * (y ^ C1 + C) ^ 2))) y := by
      refine ((hasDerivAt_const y (1 : ℝ)).fun_div
        ((hasDerivAt_id' y).fun_mul (hrp.add_const C)) (mul_ne_zero hy.ne' hy1)).congr_deriv ?_
      rw [rpow_sub_one_eq_div hy]
      set Dy : ℝ := y ^ C1 + C
      field_simp [hy.ne', hy1]; dsimp only [Dy]; ring
    exact (h0.fun_sub (h1.const_mul (2 * C * C1))).congr_deriv (by dsimp only [F1]; ring)
  have hU : ∀ᶠ y in 𝓝 x, 0 < y ∧ y ^ C1 + C ≠ 0 :=
    Filter.inter_mem (isOpen_Ioi.mem_nhds (mem_Ioi.mpr hx))
      ((((Real.contDiffAt_rpow_const_of_ne (n := 1) hx.ne').continuousAt).add
        continuousAt_const).eventually_ne hD1)
  have hev0 : radialWaveFactor C1 C =ᶠ[𝓝 x] F0 := hU.mono fun _ ⟨hy, hy1⟩ ↦ hF_eq hy hy1
  have hev1 : deriv (radialWaveFactor C1 C) =ᶠ[𝓝 x] F1 :=
    hU.eventually_nhds.mono fun y hyU ↦ by
      obtain ⟨hy, hy1⟩ := hyU.self_of_nhds
      have hloc : radialWaveFactor C1 C =ᶠ[𝓝 y] F0 := hyU.mono fun _ ⟨hz, hz1⟩ ↦ hF_eq hz hz1
      rw [hloc.deriv_eq, (hd1_at hy hy1).deriv]
  have hd2_at : HasDerivAt F1
      ((1 + 2 * C1) / x ^ 3 +
        2 * C * C1 *
          (C1 * (1 + C1) * x ^ C1 * (x ^ C1 + C) - 2 * ((1 + C1) * x ^ C1 + C) ^ 2) /
          (x ^ 3 * (x ^ C1 + C) ^ 3)) x := by
    have hrp : HasDerivAt (fun t : ℝ ↦ t ^ C1) (C1 * x ^ (C1 - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx.ne')
    have h0 : HasDerivAt (fun t : ℝ ↦ -(1 + 2 * C1) / (2 * t ^ 2)) ((1 + 2 * C1) / x ^ 3) x :=
      ((hasDerivAt_const x (-(1 + 2 * C1))).fun_div (((hasDerivAt_id' x).fun_pow 2).const_mul 2)
        (mul_ne_zero two_ne_zero (pow_ne_zero 2 hx.ne'))).congr_deriv
        (by field_simp [hx.ne']; ring)
    have hnum := (hrp.const_mul (1 + C1)).add_const C
    have hden := ((hasDerivAt_id' x).fun_pow 2).fun_mul ((hrp.add_const C).fun_pow 2)
    have h1 : HasDerivAt (fun t : ℝ ↦ ((1 + C1) * t ^ C1 + C) / (t ^ 2 * (t ^ C1 + C) ^ 2))
        ((C1 * (1 + C1) * x ^ C1 * (x ^ C1 + C) - 2 * ((1 + C1) * x ^ C1 + C) ^ 2) /
          (x ^ 3 * (x ^ C1 + C) ^ 3)) x := by
      refine (hnum.fun_div hden
        (mul_ne_zero (pow_ne_zero 2 hx.ne') (pow_ne_zero 2 hD1))).congr_deriv ?_
      rw [rpow_sub_one_eq_div hx]
      set Dx : ℝ := x ^ C1 + C
      field_simp [hx.ne', hD1]; dsimp only [Dx]; ring
    exact (h0.fun_add (h1.const_mul (2 * C * C1))).congr_deriv (by ring)
  exact ⟨hcd, hev0.deriv_eq.trans ((hd1_at hx hD1).deriv.trans (by dsimp only [F1]; ring)),
    hev1.deriv_eq.trans hd2_at.deriv⟩

/-- On any open subdomain `Ω ⊆ radialPotentialDomain C1 C`, if $Y$ is $C^3$, $Q$ is $C^2$, and
`(Y, Q)` solves `radialNonlocalSystem Y Q = 0` on `Ω`, then `radialTransformedWave C1 C Y Q`
solves the stationary axially symmetric Schrödinger equation with potential
`radialTransformedPotential C1 C` on `Ω` for all real constants $C_1, C \in \mathbb{R}$. -/
theorem isSchrodingerSolOn_radialTransformedWave {C1 C : ℝ} {Y Q : ℝ × ℝ → ℝ}
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hΩsub : Ω ⊆ radialPotentialDomain C1 C)
    (hY : ContDiffOn ℝ 3 Y Ω) (hQ : ContDiffOn ℝ 2 Q Ω)
    (hsys : ∀ p ∈ Ω, (radialNonlocalSystem Y Q).1 p = 0 ∧ (radialNonlocalSystem Y Q).2 p = 0) :
    IsSchrodingerSolOn (radialTransformedPotential C1 C)
      (radialTransformedWave C1 C Y Q) Ω := by
  have hΩM : Ω ⊆ meridionalHalfPlane := fun _ hp ↦ (hΩsub hp).1
  obtain ⟨hW_cd, hYz_harm, hW_eqs⟩ := radialAuxW_identities hΩ hΩM hY hQ hsys
  have hYz_cd2 : ContDiffOn ℝ 2 (partialZ Y) Ω := partialZ_contDiffOn hΩ hY (by norm_num)
  have hwave_eq : radialTransformedWave C1 C Y Q =
      fun q ↦ partialZ Y q - radialShift (radialWaveFactor C1 C) q * radialAuxW Y Q q :=
    funext fun q ↦ by
      rw [radialTransformedWave_def, radialShift_apply, radialWaveFactor, radialAuxW,
        div_mul_eq_mul_div]
  rw [isSchrodingerSolOn_iff, hwave_eq]
  intro p hp
  obtain ⟨hpM, hD1⟩ := hΩsub hp
  have hx : 0 < p.1 ^ 2 + p.2 ^ 2 := sqSum_pos hpM
  have hnhds := hΩ.mem_nhds hp
  obtain ⟨hF_cd, hF1, hF2⟩ := radialWaveFactor_derivs (C1 := C1) (C := C) hx hD1
  have hMW_cd : ContDiffAt ℝ 2
      (fun q ↦ radialShift (radialWaveFactor C1 C) q * radialAuxW Y Q q) p :=
    (contDiffAt_radialShift hF_cd).mul (hW_cd.contDiffAt hnhds)
  obtain ⟨hW_lap, hW_grad⟩ := hW_eqs p hp
  rw [schrodingerOp_sub (hYz_cd2.contDiffAt hnhds) hMW_cd,
    schrodingerOp_def, schrodingerOp_def,
    hYz_harm p hp,
    axisymmetricLaplacian_radialShift_mul hpM hF_cd (hW_cd.contDiffAt hnhds),
    hW_lap, hW_grad, hF1, hF2, radialShift_apply, radialWaveFactor,
    radialTransformedPotential_def, rpow_sub_one_eq_div hx]
  set xp : ℝ := p.1 ^ 2 + p.2 ^ 2
  set D1p : ℝ := xp ^ C1 + C
  field_simp [hx.ne', hD1]; dsimp only [D1p, xp]; ring

end Papers.arxiv_2101_10654
