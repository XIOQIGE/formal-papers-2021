module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordi Penalva, Mathieu Desroches, Antonio
   E. Teruel, Catalina Vich, "Slow passage through a Hopf-like bifurcation in piecewise linear
   systems: application to elliptic bursting", arXiv:2111.12416,
   https://arxiv.org/abs/2111.12416, DOI: https://doi.org/10.1063/5.0101778. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.PiecewiseLinear.Basic

import Mathlib.Topology.Order.IntermediateValue

/-!
# Application to the Doi–Kumagai Piecewise-Linear Neural Burster

This module formalizes Section 4 (`\label{sec:4dk}`, lines 740–831) of Penalva, Desroches, Teruel,
and Vich (`arXiv:2111.12416v1`) (the modified four-zone Doi–Kumagai model and stiffness eigenvalue
asymptotics of lines 840–902 appear in `Papers.arxiv_2111_12416.DoiKumagaiModified`):

1. **Doi–Kumagai (DK) model and global flow (`\eqref{eq:DK}`)**: the continuous three-zone
   piecewise-linear nullcline $f(x) = -x + |x + 1| - |x - 1|$ represented via
   `Dynamics.threeZoneLinear`, global Lipschitz regularity, the global flow `dkFlow` on
   `EuclideanSpace ℝ (Fin 3)` via `TauCeti.flowOfLipschitz`, the polygonal critical manifold
   $\mathcal{S}_0$, and the three zone equilibria `dkEqL`, `dkEqM`, `dkEqR`.
2. **Characteristic polynomials, spectral classification, and slow manifolds (`\eqref{eq:u_J}`)**:
   the cubic characteristic polynomial $p_s(\lambda)$ in each linearity zone $s \in \{-1, 1\}$,
   IVT existence of real roots (`exists_dkCharPoly_root`) and slow $O(\varepsilon)$ eigenvalue
   branches (`exists_dk_eigenvalue_branch`, `exists_dk_slow_eigenvalue_branches`), the canonical
   elliptic-bursting regime $a = 4/5$, $\eta = 1/2$, $b = 1/2$, $-9/4 < I < 9/4$ (unique real
   saddle-focus equilibrium `dkEqM` and virtual attracting lateral node-foci `dkEqL`, `dkEqR` for
   small $\varepsilon > 0$), the explicit slow eigenvector $\mathbf{v}(\lambda)$, and zone-wise flow
   invariance via `Dynamics.flowOfLipschitz_eq_affineEigenCurve`.
3. **Slow-manifold connection criterion**: proof that for
   $a, b, \eta, \varepsilon \neq 0$ with $\eta a \neq \varepsilon b$ and non-degenerate zone
   denominators, the closed left ($L = \{x \le -1\}$) and middle ($M = \{-1 \le x \le 1\}$)
   slow-manifold segments intersect on the switching plane $\{x = -1\}$ if and only if the
   equilibrium lies on $\{x = -1\}$ ($x_{0,L} = x_{0,M} = -1$, equivalently $I = 1 - 1/a - 1/b$),
   together with inhabitation along proved slow eigenvalue branches
   (`exists_dk_connection_slow_branches`).

## Main declarations

- `Papers.arxiv_2111_12416.dkNullcline`, `Papers.arxiv_2111_12416.dkVec`,
  `Papers.arxiv_2111_12416.dkFlow`: DK nullcline, vector field, and global flow.
- `Papers.arxiv_2111_12416.dkCritManifold`, `Papers.arxiv_2111_12416.dkEqL`,
  `Papers.arxiv_2111_12416.dkEqM`, `Papers.arxiv_2111_12416.dkEqR`: critical manifold and
  zone equilibria.
- `Papers.arxiv_2111_12416.dkCharPoly`, `Papers.arxiv_2111_12416.exists_dkCharPoly_root`,
  `Papers.arxiv_2111_12416.exists_dk_eigenvalue_branch`,
  `Papers.arxiv_2111_12416.exists_dk_slow_eigenvalue_branches`,
  `Papers.arxiv_2111_12416.dk_canonical_bursting_spectral`,
  `Papers.arxiv_2111_12416.dk_canonical_bursting_equilibria`: characteristic polynomial, real
  slow eigenvalue branches, and canonical bursting equilibria and spectral types.
- `Papers.arxiv_2111_12416.dkSlowVec`, `Papers.arxiv_2111_12416.dkSlowCurve`,
  `Papers.arxiv_2111_12416.dkSlowManifold`, `Papers.arxiv_2111_12416.dkSlowSegmentLeft`,
  `Papers.arxiv_2111_12416.dkSlowSegmentMid`,
  `Papers.arxiv_2111_12416.dkFlow_eq_affineEigenCurve_left`,
  `Papers.arxiv_2111_12416.dkFlow_eq_affineEigenCurve_mid`: slow eigenvector, slow segments,
  and zone-wise slow manifold invariance.
- `Papers.arxiv_2111_12416.lemma_dk_connection`,
  `Papers.arxiv_2111_12416.dkSlowSegment_inter_nonempty_iff`,
  `Papers.arxiv_2111_12416.dk_boundary_eq_iff`,
  `Papers.arxiv_2111_12416.exists_dk_connection_slow_branches`: slow-manifold segment connection
  equivalence on $\{x = -1\}$ and branch realization.

## Source correspondence

Corresponds to Section 4 (`\label{sec:4dk}`, lines 740–831) of
`PDTV.tex`:

- `\eqref{eq:DK}`: `dkNullcline`, `dkVec`, `dkFlow`, `dkCritManifold`, `dkEqL`, `dkEqM`, `dkEqR`,
  `dk_canonical_bursting_spectral`, `dk_canonical_bursting_equilibria`.
- `\eqref{eq:u_J}`: `dkCharPoly`, `exists_dkCharPoly_root`, `exists_dk_slow_eigenvalue_branches`,
  `dkSlowVec`, `dkSlowCurve`, `dkSlowManifold`, `dkSlowSegmentLeft`, `dkSlowSegmentMid`.
- `\label{lema:dk.connection}`, `\eqref{eq:systemX0LX0M}`, `\eqref{eq:detLambda}`:
  `dk_connection_linear_system`, `dkConnectionDet`, `lemma_dk_connection`,
  `dkSlowSegment_inter_nonempty_iff`, `dk_boundary_eq_iff`, `exists_dk_connection_slow_branches`.

## Formalization Notes

None in this module; see `Papers.arxiv_2111_12416.DoiKumagaiModified` for the Section 4
stiffness eigenvalue expansion discrepancy (lines 882–885 of `PDTV.tex`).
-/

public section

open Filter Function Set
open scoped NNReal Topology

namespace Papers.arxiv_2111_12416

/-- Global Lipschitz bound for a three-dimensional piecewise-linear slow-fast vector field
`(x, y, z) ↦ (g(x) - y - z + I, η (x - a y), ε (x - b z))` on `EuclideanSpace ℝ (Fin 3)` from a
global Lipschitz bound `L ≥ 1` on `g`. -/
theorem lipschitzWith_pwl3dVec {g : ℝ → ℝ} {L : ℝ} (hL : 1 ≤ L)
    (hg : LipschitzWith (Real.toNNReal L) g) (a b η ε I : ℝ) :
    LipschitzWith
      (Real.toNNReal (3 * L ^ 2 + η ^ 2 * (1 + a ^ 2) + ε ^ 2 * (1 + b ^ 2)))
      (fun u : EuclideanSpace ℝ (Fin 3) ↦
        WithLp.toLp 2 ![g (u 0) - u 1 - u 2 + I, η * (u 0 - a * u 1), ε * (u 0 - b * u 2)]) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  let C : ℝ := 3 * L ^ 2 + η ^ 2 * (1 + a ^ 2) + ε ^ 2 * (1 + b ^ 2)
  have hC1 : 1 ≤ C := by
    have : 0 ≤ η ^ 2 * (1 + a ^ 2) + ε ^ 2 * (1 + b ^ 2) := by positivity
    dsimp [C]; nlinarith
  have hf : |g (u 0) - g (v 0)| ≤ L * |u 0 - v 0| := by
    have hlip := hg.dist_le_mul (u 0) (v 0)
    rwa [Real.coe_toNNReal L (by linarith), Real.dist_eq, Real.dist_eq] at hlip
  have hsqf : (g (u 0) - g (v 0)) ^ 2 ≤ L ^ 2 * (u 0 - v 0) ^ 2 := by
    simpa only [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hf 2
  have hrhs : 0 ≤ (Real.toNNReal C : ℝ) * dist u v :=
    mul_nonneg (NNReal.coe_nonneg _) dist_nonneg
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  refine Real.sqrt_le_iff.mpr ⟨hrhs, ?_⟩
  rw [mul_pow, Real.coe_toNNReal C (by linarith), dist_eq_norm, EuclideanSpace.norm_eq,
    Fin.sum_univ_three, Real.sq_sqrt (by positivity)]
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Real.norm_eq_abs, sq_abs]
  let dx : ℝ := u.ofLp 0 - v.ofLp 0
  let dy : ℝ := u.ofLp 1 - v.ofLp 1
  let dz : ℝ := u.ofLp 2 - v.ofLp 2
  let df : ℝ := g (u.ofLp 0) - g (v.ofLp 0)
  have h0 : (df - dy - dz) ^ 2 ≤ 3 * L ^ 2 * (dx ^ 2 + dy ^ 2 + dz ^ 2) := by
    have hL2 : 1 ≤ L ^ 2 := by nlinarith
    have hsqf' : df ^ 2 ≤ L ^ 2 * dx ^ 2 := hsqf
    nlinarith [sq_nonneg (df + dy), sq_nonneg (df + dz), sq_nonneg (dy - dz),
      sq_nonneg dy, sq_nonneg dz]
  have h1 : (η * (dx - a * dy)) ^ 2 ≤ η ^ 2 * (1 + a ^ 2) * (dx ^ 2 + dy ^ 2 + dz ^ 2) := by
    have hsub : (dx - a * dy) ^ 2 ≤ (1 + a ^ 2) * (dx ^ 2 + dy ^ 2 + dz ^ 2) := by
      nlinarith [sq_nonneg (a * dx + dy), sq_nonneg dz]
    calc
      (η * (dx - a * dy)) ^ 2 = η ^ 2 * (dx - a * dy) ^ 2 := by ring
      _ ≤ η ^ 2 * ((1 + a ^ 2) * (dx ^ 2 + dy ^ 2 + dz ^ 2)) :=
          mul_le_mul_of_nonneg_left hsub (sq_nonneg η)
      _ = η ^ 2 * (1 + a ^ 2) * (dx ^ 2 + dy ^ 2 + dz ^ 2) := by ring
  have h2 : (ε * (dx - b * dz)) ^ 2 ≤ ε ^ 2 * (1 + b ^ 2) * (dx ^ 2 + dy ^ 2 + dz ^ 2) := by
    have hsub : (dx - b * dz) ^ 2 ≤ (1 + b ^ 2) * (dx ^ 2 + dy ^ 2 + dz ^ 2) := by
      nlinarith [sq_nonneg (b * dx + dz), sq_nonneg dy]
    calc
      (ε * (dx - b * dz)) ^ 2 = ε ^ 2 * (dx - b * dz) ^ 2 := by ring
      _ ≤ ε ^ 2 * ((1 + b ^ 2) * (dx ^ 2 + dy ^ 2 + dz ^ 2)) :=
          mul_le_mul_of_nonneg_left hsub (sq_nonneg ε)
      _ = ε ^ 2 * (1 + b ^ 2) * (dx ^ 2 + dy ^ 2 + dz ^ 2) := by ring
  have hsum :
      (df - dy - dz) ^ 2 + (η * (dx - a * dy)) ^ 2 + (ε * (dx - b * dz)) ^ 2 ≤
        C * (dx ^ 2 + dy ^ 2 + dz ^ 2) := by dsimp [C]; linarith
  have hCC : C ≤ C ^ 2 := by nlinarith
  have hgoal := hsum.trans (mul_le_mul_of_nonneg_right hCC (by positivity))
  dsimp [df, dx, dy, dz] at hgoal
  simp only [Function.comp_apply, Matrix.cons_val_succ, Matrix.cons_val_zero]
  linarith

/-! ### 1. Doi–Kumagai nullcline, vector field, and global flow (`\eqref{eq:DK}`) -/

section DKModel

/-- Continuous three-zone piecewise-linear nullcline `f(x) = -x + |x + 1| - |x - 1|` of the
Doi–Kumagai model. -/
@[expose] noncomputable def dkNullcline (x : ℝ) : ℝ := -x + |x + 1| - |x - 1|

/-- Definitional expansion of `dkNullcline`. -/
theorem dkNullcline_def (x : ℝ) : dkNullcline x = -x + |x + 1| - |x - 1| := rfl

/-- Exact identification of `dkNullcline` with `Dynamics.threeZoneLinear` having outer slopes `-1`,
switching points `-1` and `1`, and switching values `-1` and `1`. -/
theorem dkNullcline_eq_threeZoneLinear (x : ℝ) :
    dkNullcline x = Dynamics.threeZoneLinear (-1) (-1) (-1) 1 (-1) 1 x := by
  have h1 : (-1 : ℝ) < 1 := by norm_num
  have hslope : Dynamics.threeZoneSlope (-1) 1 (-1) 1 = 1 := by
    rw [Dynamics.threeZoneSlope_def]; norm_num
  have hinter : Dynamics.threeZoneIntercept (-1) 1 (-1) 1 = 0 := by
    rw [Dynamics.threeZoneIntercept_def]; norm_num
  rcases lt_trichotomy x (-1) with hlt1 | rfl | hgt1
  · rw [dkNullcline_def, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
      Dynamics.threeZoneLinear_of_lt_left hlt1]; ring
  · rw [dkNullcline_def, Dynamics.threeZoneLinear_left h1]; norm_num
  · rcases lt_trichotomy x 1 with hlt2 | rfl | hgt2
    · rw [dkNullcline_def, abs_of_nonneg (by linarith), abs_of_nonpos (by linarith),
        Dynamics.threeZoneLinear_of_ge_of_lt hgt1.le hlt2, hslope, hinter]; ring
    · rw [dkNullcline_def, Dynamics.threeZoneLinear_right h1]; norm_num
    · rw [dkNullcline_def, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
        Dynamics.threeZoneLinear_of_ge_right h1 hgt2.le]; ring

/-- Evaluation of `dkNullcline` on the closed left region `x ≤ -1`. -/
@[simp, grind =]
theorem dkNullcline_of_le_neg_one {x : ℝ} (hx : x ≤ -1) : dkNullcline x = -x - 2 := by
  rw [dkNullcline_eq_threeZoneLinear,
    Dynamics.threeZoneLinear_of_le_left (by norm_num : (-1 : ℝ) < 1) hx]; ring

/-- Evaluation of `dkNullcline` on the closed central strip `[-1, 1]`. -/
@[simp, grind =]
theorem dkNullcline_of_mem_Icc {x : ℝ} (hx : x ∈ Icc (-1) 1) : dkNullcline x = x := by
  rw [dkNullcline_eq_threeZoneLinear,
    Dynamics.threeZoneLinear_of_mem_Icc (by norm_num : (-1 : ℝ) < 1) hx,
    Dynamics.threeZoneSlope_def, Dynamics.threeZoneIntercept_def]; norm_num

/-- Evaluation of `dkNullcline` on the closed right region `1 ≤ x`. -/
@[simp, grind =]
theorem dkNullcline_of_one_le {x : ℝ} (hx : 1 ≤ x) : dkNullcline x = -x + 2 := by
  rw [dkNullcline_eq_threeZoneLinear,
    Dynamics.threeZoneLinear_of_ge_right (by norm_num : (-1 : ℝ) < 1) hx]; ring

/-- Continuity of `dkNullcline` on `ℝ`. -/
theorem continuous_dkNullcline : Continuous dkNullcline := by
  simpa only [funext dkNullcline_eq_threeZoneLinear] using
    Dynamics.continuous_threeZoneLinear (sL := -1) (sR := -1) (yL := -1) (yR := 1)
      (by norm_num : (-1 : ℝ) < 1)

/-- Global `1`-Lipschitz bound for `dkNullcline` on `ℝ`. -/
theorem lipschitzWith_dkNullcline : LipschitzWith 1 dkNullcline := by
  have hmax : Real.toNNReal (max |(-1 : ℝ)|
      (max |Dynamics.threeZoneSlope (-1) 1 (-1) 1| |(-1 : ℝ)|)) = 1 := by
    rw [Dynamics.threeZoneSlope_def]; ext; norm_num
  simpa only [funext dkNullcline_eq_threeZoneLinear, hmax] using
    Dynamics.lipschitzWith_threeZoneLinear (sL := -1) (sR := -1) (yL := -1) (yR := 1)
      (by norm_num : (-1 : ℝ) < 1)

/-- Three-dimensional Doi–Kumagai vector field
`(x, y, z) ↦ (f(x) - y - z + I, η (x - a y), ε (x - b z))` on `EuclideanSpace ℝ (Fin 3)`. -/
@[expose] noncomputable def dkVec (a b η ε I : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![dkNullcline (u 0) - u 1 - u 2 + I, η * (u 0 - a * u 1), ε * (u 0 - b * u 2)]

/-- Definitional expansion of `dkVec`. -/
theorem dkVec_def (a b η ε I : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    dkVec a b η ε I u =
      WithLp.toLp 2 ![dkNullcline (u 0) - u 1 - u 2 + I, η * (u 0 - a * u 1),
        ε * (u 0 - b * u 2)] := rfl

/-- First coordinate of `dkVec`. -/
@[simp]
theorem dkVec_apply_zero (a b η ε I : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    (dkVec a b η ε I u) 0 = dkNullcline (u 0) - u 1 - u 2 + I := rfl

/-- Second coordinate of `dkVec`. -/
@[simp]
theorem dkVec_apply_one (a b η ε I : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    (dkVec a b η ε I u) 1 = η * (u 0 - a * u 1) := rfl

/-- Third coordinate of `dkVec`. -/
@[simp]
theorem dkVec_apply_two (a b η ε I : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    (dkVec a b η ε I u) 2 = ε * (u 0 - b * u 2) := rfl

/-- Global Lipschitz bound `3 + η^2 (1 + a^2) + ε^2 (1 + b^2)` for `dkVec` on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem lipschitzWith_dkVec (a b η ε I : ℝ) :
    LipschitzWith (Real.toNNReal (3 + η ^ 2 * (1 + a ^ 2) + ε ^ 2 * (1 + b ^ 2)))
      (dkVec a b η ε I) := by
  have hg : LipschitzWith (Real.toNNReal 1) dkNullcline := by
    simpa only [Real.toNNReal_one] using lipschitzWith_dkNullcline
  have h := lipschitzWith_pwl3dVec le_rfl hg a b η ε I
  have hC : Real.toNNReal (3 * 1 ^ 2 + η ^ 2 * (1 + a ^ 2) + ε ^ 2 * (1 + b ^ 2)) =
      Real.toNNReal (3 + η ^ 2 * (1 + a ^ 2) + ε ^ 2 * (1 + b ^ 2)) := by
    congr 1; ring
  rwa [hC] at h

/-- Global Lipschitz flow of the Doi–Kumagai system on `EuclideanSpace ℝ (Fin 3)`. -/
@[expose] noncomputable def dkFlow (a b η ε I : ℝ) : Flow ℝ (EuclideanSpace ℝ (Fin 3)) :=
  TauCeti.flowOfLipschitz (dkVec a b η ε I) (lipschitzWith_dkVec a b η ε I)

/-- Definitional expansion of `dkFlow`. -/
theorem dkFlow_def (a b η ε I : ℝ) :
    dkFlow a b η ε I =
      TauCeti.flowOfLipschitz (dkVec a b η ε I) (lipschitzWith_dkVec a b η ε I) := rfl

end DKModel

/-! ### 2. Critical manifold `\mathcal{S}_0` and zone equilibria -/

section Equilibria

/-- Polygonal critical manifold `S₀ = { (x, y, z) | f(x) - y - z + I = 0 ∧ x - a y = 0 }` of the
Doi–Kumagai fast subsystem (`ε = 0`). -/
@[expose] def dkCritManifold (a I : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  { u | dkNullcline (u 0) - u 1 - u 2 + I = 0 ∧ u 0 - a * u 1 = 0 }

/-- Membership characterization for `dkCritManifold`. -/
@[simp, grind =]
theorem mem_dkCritManifold_iff {a I : ℝ} {u : EuclideanSpace ℝ (Fin 3)} :
    u ∈ dkCritManifold a I ↔ dkNullcline (u 0) - u 1 - u 2 + I = 0 ∧ u 0 - a * u 1 = 0 :=
  Iff.rfl

/-- For `η ≠ 0`, the zeros of the fast subsystem (`ε = 0`) coincide with `dkCritManifold a I`. -/
theorem dkVec_zero_eq_zero_iff {a b η I : ℝ} (hη : η ≠ 0) (u : EuclideanSpace ℝ (Fin 3)) :
    dkVec a b η 0 I u = 0 ↔ u ∈ dkCritManifold a I := by
  constructor
  · intro hu
    have h0 : (dkVec a b η 0 I u) 0 = (0 : EuclideanSpace ℝ (Fin 3)) 0 := congrArg (· 0) hu
    have h1 : (dkVec a b η 0 I u) 1 = (0 : EuclideanSpace ℝ (Fin 3)) 1 := congrArg (· 1) hu
    simp only [dkVec_apply_zero, dkVec_apply_one, PiLp.zero_apply, mul_eq_zero, hη,
      false_or] at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩
    ext i; fin_cases i <;> simp [dkVec, h0, h1]

/-- The two fold points `(-1, -1/a, -1 + 1/a + I)` and `(1, 1/a, 1 - 1/a + I)` lie at the
intersections of `dkCritManifold a I` with the switching planes `{x = -1}` and `{x = 1}`. -/
theorem fold_points_mem_dkCritManifold {a : ℝ} (ha : a ≠ 0) (I : ℝ) :
    WithLp.toLp 2 ![-1, -1 / a, -1 + 1 / a + I] ∈ dkCritManifold a I ∧
      WithLp.toLp 2 ![1, 1 / a, 1 - 1 / a + I] ∈ dkCritManifold a I := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp; ring
  · simp; field_simp [ha]; ring
  · simp
  · simp; field_simp [ha]; ring

/-- First coordinate `x_{0,L} = (I - 2) / (1 + 1/a + 1/b)` of the equilibrium of the left affine
subsystem (`x ≤ -1`). -/
@[expose] noncomputable def dkEqXLeft (a b I : ℝ) : ℝ := (I - 2) / (1 + 1 / a + 1 / b)

/-- First coordinate `x_{0,M} = -I / (1 - 1/a - 1/b)` of the equilibrium of the middle affine
subsystem (`-1 ≤ x ≤ 1`). -/
@[expose] noncomputable def dkEqXMid (a b I : ℝ) : ℝ := -I / (1 - 1 / a - 1 / b)

/-- First coordinate `x_{0,R} = (I + 2) / (1 + 1/a + 1/b)` of the equilibrium of the right affine
subsystem (`1 ≤ x`). -/
@[expose] noncomputable def dkEqXRight (a b I : ℝ) : ℝ := (I + 2) / (1 + 1 / a + 1 / b)

/-- Equilibrium point `u_{0,L} = (x_{0,L}, x_{0,L}/a, x_{0,L}/b)` of the left linear zone. -/
@[expose] noncomputable def dkEqL (a b I : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![dkEqXLeft a b I, dkEqXLeft a b I / a, dkEqXLeft a b I / b]

/-- Equilibrium point `u_{0,M} = (x_{0,M}, x_{0,M}/a, x_{0,M}/b)` of the middle linear zone. -/
@[expose] noncomputable def dkEqM (a b I : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![dkEqXMid a b I, dkEqXMid a b I / a, dkEqXMid a b I / b]

/-- Equilibrium point `u_{0,R} = (x_{0,R}, x_{0,R}/a, x_{0,R}/b)` of the right linear zone. -/
@[expose] noncomputable def dkEqR (a b I : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![dkEqXRight a b I, dkEqXRight a b I / a, dkEqXRight a b I / b]

/-- When `dkEqXLeft a b I ≤ -1`, `dkEqL a b I` is a real equilibrium of `dkVec`. -/
theorem dkVec_dkEqL_eq_zero {a b η ε I : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hden : 1 + 1 / a + 1 / b ≠ 0) (hx : dkEqXLeft a b I ≤ -1) :
    dkVec a b η ε I (dkEqL a b I) = 0 := by
  ext i
  fin_cases i
  · change dkNullcline (dkEqXLeft a b I) - dkEqXLeft a b I / a - dkEqXLeft a b I / b + I = 0
    rw [dkNullcline_of_le_neg_one hx]
    have hmul : dkEqXLeft a b I * (1 + 1 / a + 1 / b) = I - 2 := div_mul_cancel₀ _ hden
    linarith [show dkEqXLeft a b I * (1 + 1 / a + 1 / b) =
      dkEqXLeft a b I + dkEqXLeft a b I / a + dkEqXLeft a b I / b by ring]
  · simp [dkVec_apply_one, dkEqL, mul_div_cancel₀ _ ha]
  · simp [dkVec_apply_two, dkEqL, mul_div_cancel₀ _ hb]

/-- When `dkEqXMid a b I ∈ [-1, 1]`, `dkEqM a b I` is a real equilibrium of `dkVec`. -/
theorem dkVec_dkEqM_eq_zero {a b η ε I : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hden : 1 - 1 / a - 1 / b ≠ 0) (hx : dkEqXMid a b I ∈ Icc (-1) 1) :
    dkVec a b η ε I (dkEqM a b I) = 0 := by
  ext i
  fin_cases i
  · change dkNullcline (dkEqXMid a b I) - dkEqXMid a b I / a - dkEqXMid a b I / b + I = 0
    rw [dkNullcline_of_mem_Icc hx]
    have hmul : dkEqXMid a b I * (1 - 1 / a - 1 / b) = -I := div_mul_cancel₀ _ hden
    linarith [show dkEqXMid a b I * (1 - 1 / a - 1 / b) =
      dkEqXMid a b I - dkEqXMid a b I / a - dkEqXMid a b I / b by ring]
  · simp [dkVec_apply_one, dkEqM, mul_div_cancel₀ _ ha]
  · simp [dkVec_apply_two, dkEqM, mul_div_cancel₀ _ hb]

/-- When `1 ≤ dkEqXRight a b I`, `dkEqR a b I` is a real equilibrium of `dkVec`. -/
theorem dkVec_dkEqR_eq_zero {a b η ε I : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hden : 1 + 1 / a + 1 / b ≠ 0) (hx : 1 ≤ dkEqXRight a b I) :
    dkVec a b η ε I (dkEqR a b I) = 0 := by
  ext i
  fin_cases i
  · change dkNullcline (dkEqXRight a b I) - dkEqXRight a b I / a - dkEqXRight a b I / b + I = 0
    rw [dkNullcline_of_one_le hx]
    have hmul : dkEqXRight a b I * (1 + 1 / a + 1 / b) = I + 2 := div_mul_cancel₀ _ hden
    linarith [show dkEqXRight a b I * (1 + 1 / a + 1 / b) =
      dkEqXRight a b I + dkEqXRight a b I / a + dkEqXRight a b I / b by ring]
  · simp [dkVec_apply_one, dkEqR, mul_div_cancel₀ _ ha]
  · simp [dkVec_apply_two, dkEqR, mul_div_cancel₀ _ hb]

end Equilibria

/-! ### 3. Characteristic polynomials, spectral regimes, and slow manifolds (`\eqref{eq:u_J}`) -/

section Eigenvectors

/-- Cubic characteristic polynomial `p_s(λ) = det(A_s - λ I)` of the Doi–Kumagai Jacobian in a
linearity zone of slope `s`. -/
@[expose] def dkCharPoly (s a b η ε lam : ℝ) : ℝ :=
  -lam ^ 3 + (s - ε * b - η * a) * lam ^ 2 -
    (η + ε - ε * b * s + ε * b * η * a - η * a * s) * lam -
    η * ε * (b + a - b * a * s)

/-- Definitional expansion of `dkCharPoly`. -/
theorem dkCharPoly_def (s a b η ε lam : ℝ) :
    dkCharPoly s a b η ε lam =
      -lam ^ 3 + (s - ε * b - η * a) * lam ^ 2 -
        (η + ε - ε * b * s + ε * b * η * a - η * a * s) * lam -
        η * ε * (b + a - b * a * s) := rfl

/-- Exact polynomial factorization of `dkCharPoly` around any real root `lam₀`. -/
theorem dkCharPoly_factor_of_root {s a b η ε lam₀ : ℝ}
    (hroot : dkCharPoly s a b η ε lam₀ = 0) (lam : ℝ) :
    let α : ℝ := (s - ε * b - η * a - lam₀) / 2
    let βsq : ℝ :=
      (η + ε - ε * b * s + ε * b * η * a - η * a * s) - α ^ 2 - 2 * α * lam₀
    dkCharPoly s a b η ε lam = -(lam - lam₀) * ((lam - α) ^ 2 + βsq) := by
  intro α βsq
  have hdiff : dkCharPoly s a b η ε lam - dkCharPoly s a b η ε lam₀ =
      -(lam - lam₀) * ((lam - α) ^ 2 + βsq) := by
    dsimp only [α, βsq, dkCharPoly]
    ring
  rwa [hroot, sub_zero] at hdiff

/-- Every zone characteristic cubic `dkCharPoly s a b η ε` admits at least one real root. -/
theorem exists_dkCharPoly_root (s a b η ε : ℝ) :
    ∃ lam : ℝ, dkCharPoly s a b η ε lam = 0 := by
  set c₂ : ℝ := s - ε * b - η * a
  set c₁ : ℝ := η + ε - ε * b * s + ε * b * η * a - η * a * s
  set c₀ : ℝ := η * ε * (b + a - b * a * s)
  set R : ℝ := 1 + |c₂| + |c₁| + |c₀|
  have hR1 : 1 ≤ R := by
    have : 0 ≤ |c₂| + |c₁| + |c₀| := by positivity
    dsimp [R]; linarith
  have hR_le_sq : R ≤ R ^ 2 := by nlinarith
  have h1_le_sq : 1 ≤ R ^ 2 := by nlinarith
  have hbound : |c₂| * R ^ 2 + |c₁| * R + |c₀| ≤ (R - 1) * R ^ 2 := by
    have h1 : |c₁| * R ≤ |c₁| * R ^ 2 := mul_le_mul_of_nonneg_left hR_le_sq (abs_nonneg _)
    have h2 : |c₀| ≤ |c₀| * R ^ 2 := le_mul_of_one_le_right (abs_nonneg _) h1_le_sq
    have hRsub : R - 1 = |c₂| + |c₁| + |c₀| := by dsimp [R]; ring
    rw [hRsub]; linarith
  have hR_cube : (R - 1) * R ^ 2 = R ^ 3 - R ^ 2 := by ring
  have hc₂ : -(|c₂| * R ^ 2) ≤ c₂ * R ^ 2 ∧ c₂ * R ^ 2 ≤ |c₂| * R ^ 2 := by
    have h : |c₂ * R ^ 2| = |c₂| * R ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg R)]
    rw [← h]; exact ⟨neg_abs_le _, le_abs_self _⟩
  have hc₁ : -(|c₁| * R) ≤ c₁ * R ∧ -(c₁ * R) ≤ |c₁| * R := by
    have h : |c₁ * R| = |c₁| * R := by
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ R)]
    rw [← h]; exact ⟨neg_abs_le _, neg_le_abs _⟩
  have hc₀ : -|c₀| ≤ -c₀ ∧ -c₀ ≤ |c₀| := ⟨by linarith [le_abs_self c₀], neg_le_abs _⟩
  have hp_neg : 0 ≤ dkCharPoly s a b η ε (-R) := by
    have hrew : dkCharPoly s a b η ε (-R) = R ^ 3 + c₂ * R ^ 2 + c₁ * R - c₀ := by
      dsimp [dkCharPoly, c₂, c₁, c₀]; ring
    rw [hrew]; linarith [hc₂.1, hc₁.1, hc₀.1]
  have hp_pos : dkCharPoly s a b η ε R ≤ 0 := by
    have hrew : dkCharPoly s a b η ε R = -R ^ 3 + c₂ * R ^ 2 - c₁ * R - c₀ := by
      dsimp [dkCharPoly, c₂, c₁, c₀]
    rw [hrew]; linarith [hc₂.2, hc₁.2, hc₀.2]
  have hcont : ContinuousOn (fun lam ↦ dkCharPoly s a b η ε lam) (Icc (-R) R) := by
    unfold dkCharPoly; fun_prop
  obtain ⟨lam, _, hlam⟩ :=
    intermediate_value_Icc' (by linarith : -R ≤ R) hcont ⟨hp_pos, hp_neg⟩
  exact ⟨lam, hlam⟩

private lemma dkCharPoly_split (s a b η ε l : ℝ) :
    dkCharPoly s a b η ε l =
      -η * (1 - s * a) * l - η * (b + a - b * a * s) * ε +
        l * (-l ^ 2 + (s - ε * b - η * a) * l - ε * (1 - b * s + b * η * a)) := by
  dsimp [dkCharPoly]; ring

private lemma dk_quad_rem_bound_gen {s a b η₀ η' ε l C : ℝ}
    (hl : |l| ≤ C * |ε|) (hη : |η'| ≤ |η₀| + 1) (hε : |ε| ≤ 1) :
    |-l ^ 2 + (s - ε * b - η' * a) * l - ε * (1 - b * s + b * η' * a)| ≤
      (C ^ 2 + (|s| + |b| + (|η₀| + 1) * |a|) * C +
        (|1 - b * s| + |b| * (|η₀| + 1) * |a|)) * |ε| := by
  have hq1 : |-l ^ 2| ≤ C ^ 2 * |ε| := by
    rw [abs_neg, abs_pow]
    calc
      |l| ^ 2 ≤ (C * |ε|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hl 2
      _ = C ^ 2 * (|ε| * |ε|) := by ring
      _ ≤ C ^ 2 * (1 * |ε|) := by gcongr
      _ = C ^ 2 * |ε| := by ring
  have hq2 : |(s - ε * b - η' * a) * l| ≤ (|s| + |b| + (|η₀| + 1) * |a|) * C * |ε| := by
    rw [abs_mul]
    have hc : |s - ε * b - η' * a| ≤ |s| + |b| + (|η₀| + 1) * |a| := by
      have ht1 := abs_sub (s - ε * b) (η' * a)
      have ht2 := abs_sub s (ε * b)
      rw [abs_mul] at ht1 ht2
      have hεb : |ε| * |b| ≤ 1 * |b| := mul_le_mul_of_nonneg_right hε (abs_nonneg _)
      have hηa : |η'| * |a| ≤ (|η₀| + 1) * |a| := mul_le_mul_of_nonneg_right hη (abs_nonneg _)
      linarith
    have hmul := mul_le_mul hc hl (abs_nonneg _) (by positivity)
    linarith
  have hq3 : |ε * (1 - b * s + b * η' * a)| ≤ (|1 - b * s| + |b| * (|η₀| + 1) * |a|) * |ε| := by
    rw [abs_mul, mul_comm]
    have hc : |1 - b * s + b * η' * a| ≤ |1 - b * s| + |b| * (|η₀| + 1) * |a| := by
      have ht := abs_add_le (1 - b * s) (b * η' * a)
      rw [abs_mul, abs_mul] at ht
      have hba : |b| * |η'| * |a| ≤ |b| * (|η₀| + 1) * |a| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη (abs_nonneg b)) (abs_nonneg a)
      linarith
    exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)
  have htri1 := abs_add_le (-l ^ 2 + (s - ε * b - η' * a) * l) (-(ε * (1 - b * s + b * η' * a)))
  have htri2 := abs_add_le (-l ^ 2) ((s - ε * b - η' * a) * l)
  rw [abs_neg] at htri1
  have hrew : -l ^ 2 + (s - ε * b - η' * a) * l - ε * (1 - b * s + b * η' * a) =
      (-l ^ 2 + (s - ε * b - η' * a) * l) + -(ε * (1 - b * s + b * η' * a)) := by ring
  rw [hrew]
  linarith

private lemma dk_nhds_eta_bounds_gen {s a η₀ : ℝ} {η : ℝ → ℝ}
    (hη₀ : η₀ ≠ 0) (hsa : 1 - s * a ≠ 0) (hηlim : Tendsto η (𝓝 0) (𝓝 η₀)) :
    (∀ᶠ ε in 𝓝 0, |η₀ * (1 - s * a)| / 2 ≤ |η ε * (1 - s * a)|) ∧
      (∀ᶠ ε in 𝓝 0, |η ε| ≤ |η₀| + 1) ∧
      (∀ᶠ ε : ℝ in 𝓝 0, |ε| ≤ 1) := by
  have hηa_pos : 0 < |η₀ * (1 - s * a)| := abs_pos.mpr (mul_ne_zero hη₀ hsa)
  refine ⟨?_, ?_, ?_⟩
  · have hlim' : Tendsto (fun ε ↦ η ε * (1 - s * a)) (𝓝 0) (𝓝 (η₀ * (1 - s * a))) :=
      hηlim.mul_const (1 - s * a)
    have hdist : ∀ᶠ ε in 𝓝 0,
        |η ε * (1 - s * a) - η₀ * (1 - s * a)| < |η₀ * (1 - s * a)| / 2 :=
      (Metric.tendsto_nhds.mp hlim') (|η₀ * (1 - s * a)| / 2) (half_pos hηa_pos)
    filter_upwards [hdist] with ε hε
    have htri := abs_sub_abs_le_abs_sub (η₀ * (1 - s * a)) (η ε * (1 - s * a))
    rw [abs_sub_comm] at htri; linarith
  · have hdist : ∀ᶠ ε in 𝓝 0, |η ε - η₀| < 1 := (Metric.tendsto_nhds.mp hηlim) 1 zero_lt_one
    filter_upwards [hdist] with ε hε
    linarith [abs_sub_abs_le_abs_sub (η ε) η₀]
  · have hdist : ∀ᶠ ε : ℝ in 𝓝 0, |ε - 0| < 1 :=
      (Metric.tendsto_nhds.mp tendsto_id) 1 zero_lt_one
    filter_upwards [hdist] with ε hε
    simpa using hε.le

/-- Existence of a real slow `O(ε)` eigenvalue branch `λ(ε) → 0` solving
`dkCharPoly s a b (η ε) ε (λ ε) = 0` near `ε = 0` whenever `η(ε) → η₀ ≠ 0` and `1 - s * a ≠ 0`. -/
theorem exists_dk_eigenvalue_branch {s a b η₀ : ℝ} {η : ℝ → ℝ}
    (hη₀ : η₀ ≠ 0) (hsa : 1 - s * a ≠ 0) (hηlim : Tendsto η (𝓝 0) (𝓝 η₀)) :
    ∃ lam : ℝ → ℝ,
      (∀ᶠ ε in 𝓝 0, dkCharPoly s a b (η ε) ε (lam ε) = 0) ∧
      Tendsto lam (𝓝 0) (𝓝 0) := by
  have hηa_pos : 0 < |η₀ * (1 - s * a)| := abs_pos.mpr (mul_ne_zero hη₀ hsa)
  obtain ⟨hη_lb, hη_ub, _⟩ := dk_nhds_eta_bounds_gen hη₀ hsa hηlim
  set C : ℝ := 4 * (|η₀| + 1) * (|b + a - b * a * s| + 1) / |η₀ * (1 - s * a)|
  have hC_pos : 0 < C := by positivity
  set B : ℝ :=
    C ^ 2 + (|s| + |b| + (|η₀| + 1) * |a|) * C + (|1 - b * s| + |b| * (|η₀| + 1) * |a|)
  have hB_pos : 0 < B := by positivity
  have hε_small : ∀ᶠ ε in 𝓝 0, |ε| ≤ min 1 (|η₀ * (1 - s * a)| / (4 * B)) := by
    have hpos : 0 < min 1 (|η₀ * (1 - s * a)| / (4 * B)) := by positivity
    have hdist : ∀ᶠ ε in 𝓝 0, |ε - 0| < min 1 (|η₀ * (1 - s * a)| / (4 * B)) :=
      (Metric.tendsto_nhds.mp tendsto_id) _ hpos
    filter_upwards [hdist] with ε hε; simpa using hε.le
  have hex : ∀ᶠ ε in 𝓝 0, ∃ l ∈ Icc (-(C * |ε|)) (C * |ε|),
      dkCharPoly s a b (η ε) ε l = 0 := by
    filter_upwards [hη_lb, hη_ub, hε_small] with ε hlb hηub hεs
    have hε1 : |ε| ≤ 1 := hεs.trans (min_le_left _ _)
    have hεB : |ε| ≤ |η₀ * (1 - s * a)| / (4 * B) := hεs.trans (min_le_right _ _)
    have hQ_bound : ∀ l, |l| ≤ C * |ε| →
        |l * (-l ^ 2 + (s - ε * b - η ε * a) * l - ε * (1 - b * s + b * η ε * a))| ≤
          (|η₀ * (1 - s * a)| / 4) * (C * |ε|) := fun l hl ↦ by
      have hq := dk_quad_rem_bound_gen (s := s) (a := a) (b := b) (η₀ := η₀) hl hηub hε1
      have hBε : B * |ε| ≤ |η₀ * (1 - s * a)| / 4 := by
        rw [le_div_iff₀ (by positivity)] at hεB; linarith
      rw [abs_mul]
      calc
        |l| * |-l ^ 2 + (s - ε * b - η ε * a) * l - ε * (1 - b * s + b * η ε * a)|
            ≤ (C * |ε|) * (B * |ε|) := mul_le_mul hl hq (abs_nonneg _) (by positivity)
        _ = (B * |ε|) * (C * |ε|) := by ring
        _ ≤ (|η₀ * (1 - s * a)| / 4) * (C * |ε|) :=
            mul_le_mul_of_nonneg_right hBε (by positivity)
    have hlin_bound :
        2 * ((|η₀| + 1) * |b + a - b * a * s| * |ε|) ≤
          (|η₀ * (1 - s * a)| / 2) * (C * |ε|) := by
      have hC_eq : (|η₀ * (1 - s * a)| / 2) * C =
          2 * ((|η₀| + 1) * (|b + a - b * a * s| + 1)) := by
        dsimp [C]; field_simp [hηa_pos.ne']; ring
      have h1 : 2 * ((|η₀| + 1) * |b + a - b * a * s|) ≤
          2 * ((|η₀| + 1) * (|b + a - b * a * s| + 1)) := by nlinarith [abs_nonneg η₀]
      have hmul := mul_le_mul_of_nonneg_right h1 (abs_nonneg ε)
      calc
        2 * ((|η₀| + 1) * |b + a - b * a * s| * |ε|)
            = 2 * ((|η₀| + 1) * |b + a - b * a * s|) * |ε| := by ring
        _ ≤ 2 * ((|η₀| + 1) * (|b + a - b * a * s| + 1)) * |ε| := hmul
        _ = ((|η₀ * (1 - s * a)| / 2) * C) * |ε| := by rw [← hC_eq]
        _ = (|η₀ * (1 - s * a)| / 2) * (C * |ε|) := by ring
    have hconst_bound :
        |η ε * (b + a - b * a * s) * ε| ≤ (|η₀| + 1) * |b + a - b * a * s| * |ε| := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hηub (abs_nonneg _)) (abs_nonneg _)
    have hcont : ContinuousOn (fun l ↦ dkCharPoly s a b (η ε) ε l)
        (Icc (-(C * |ε|)) (C * |ε|)) := by unfold dkCharPoly; fun_prop
    have hab : -(C * |ε|) ≤ C * |ε| := by nlinarith [abs_nonneg ε]
    have hR : (|η₀ * (1 - s * a)| / 2) * (C * |ε|) ≤ |η ε * (1 - s * a)| * (C * |ε|) :=
      mul_le_mul_of_nonneg_right hlb (by positivity)
    have hCε_abs : abs (C * |ε|) = C * |ε| := abs_of_nonneg (by positivity)
    rcases le_or_gt 0 (η ε * (1 - s * a)) with hpos | hneg
    · rw [abs_of_nonneg hpos] at hR
      have h0_le : 0 ≤ dkCharPoly s a b (η ε) ε (-(C * |ε|)) := by
        rw [dkCharPoly_split]
        have habs_q := neg_le_of_abs_le (hQ_bound (-(C * |ε|)) (by rw [abs_neg, hCε_abs]))
        have habs_c := le_of_abs_le hconst_bound
        ring_nf at hR hlin_bound habs_q habs_c ⊢; linarith
      have h_le0 : dkCharPoly s a b (η ε) ε (C * |ε|) ≤ 0 := by
        rw [dkCharPoly_split]
        have habs_q := le_of_abs_le (hQ_bound (C * |ε|) hCε_abs.le)
        have habs_c := neg_le_of_abs_le hconst_bound
        ring_nf at hR hlin_bound habs_q habs_c ⊢; linarith
      exact intermediate_value_Icc' hab hcont ⟨h_le0, h0_le⟩
    · rw [abs_of_neg hneg] at hR
      have h_le0 : dkCharPoly s a b (η ε) ε (-(C * |ε|)) ≤ 0 := by
        rw [dkCharPoly_split]
        have habs_q := le_of_abs_le (hQ_bound (-(C * |ε|)) (by rw [abs_neg, hCε_abs]))
        have habs_c := neg_le_of_abs_le hconst_bound
        ring_nf at hR hlin_bound habs_q habs_c ⊢; linarith
      have h0_le : 0 ≤ dkCharPoly s a b (η ε) ε (C * |ε|) := by
        rw [dkCharPoly_split]
        have habs_q := neg_le_of_abs_le (hQ_bound (C * |ε|) hCε_abs.le)
        have habs_c := le_of_abs_le hconst_bound
        ring_nf at hR hlin_bound habs_q habs_c ⊢; linarith
      exact intermediate_value_Icc hab hcont ⟨h_le0, h0_le⟩
  classical
  let lam : ℝ → ℝ := fun ε ↦
    if h : ∃ l ∈ Icc (-(C * |ε|)) (C * |ε|), dkCharPoly s a b (η ε) ε l = 0 then
      h.choose
    else 0
  refine ⟨lam, ?_, ?_⟩
  · filter_upwards [hex] with ε h
    change dkCharPoly s a b (η ε) ε
      (if h' : ∃ l ∈ Icc (-(C * |ε|)) (C * |ε|), dkCharPoly s a b (η ε) ε l = 0 then
        h'.choose else 0) = 0
    rw [dite_eq_left h]
    exact h.choose_spec.2
  · have hbound : ∀ᶠ ε in 𝓝 0, |lam ε| ≤ C * |ε| := by
      filter_upwards [hex] with ε h
      change |if h' : ∃ l ∈ Icc (-(C * |ε|)) (C * |ε|), dkCharPoly s a b (η ε) ε l = 0 then
        h'.choose else 0| ≤ C * |ε|
      rw [dite_eq_left h]
      exact abs_le.mpr h.choose_spec.1
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero' (g := fun ε ↦ C * |ε|)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
    · filter_upwards [hbound] with ε hε; simpa [Real.norm_eq_abs] using hε
    · simpa using (tendsto_const_nhds.mul tendsto_id.abs :
        Tendsto (fun ε : ℝ ↦ C * |ε|) (𝓝 0) (𝓝 (C * |0|)))

/-- Simultaneous existence of real slow eigenvalue branches `λ_L(ε) → 0` (left/right zones
`s = -1`) and `λ_M(ε) → 0` (central zone `s = 1`) solving `dkCharPoly` near `ε = 0` under
`η ≠ 0`, `1 + a ≠ 0`, and `1 - a ≠ 0`. -/
theorem exists_dk_slow_eigenvalue_branches {a b η : ℝ}
    (hη : η ≠ 0) (ha_neg : 1 + a ≠ 0) (ha_pos : 1 - a ≠ 0) :
    ∃ lamL lamM : ℝ → ℝ,
      (∀ᶠ ε in 𝓝 0,
        dkCharPoly (-1) a b η ε (lamL ε) = 0 ∧ dkCharPoly 1 a b η ε (lamM ε) = 0) ∧
      Tendsto lamL (𝓝 0) (𝓝 0) ∧ Tendsto lamM (𝓝 0) (𝓝 0) := by
  have hsaL : 1 - (-1) * a ≠ 0 := by
    rw [neg_mul, sub_neg_eq_add, one_mul]; exact ha_neg
  have hsaM : 1 - 1 * a ≠ 0 := by simpa using ha_pos
  obtain ⟨lamL, hL_root, hL_lim⟩ :=
    exists_dk_eigenvalue_branch (s := -1) (b := b) (η := fun _ ↦ η) hη hsaL tendsto_const_nhds
  obtain ⟨lamM, hM_root, hM_lim⟩ :=
    exists_dk_eigenvalue_branch (s := 1) (b := b) (η := fun _ ↦ η) hη hsaM tendsto_const_nhds
  exact ⟨lamL, lamM, hL_root.and hM_root, hL_lim, hM_lim⟩

/-- Canonical elliptic-bursting spectral classification (`PDTV.tex`, line 761) at `a = 4/5`,
`η = 1/2`, `b = 1/2` for small `ε > 0`: both lateral zones (`s = -1`, governing virtual equilibria
`dkEqL` and `dkEqR`) are attracting **node-focus** (`λ_L < 0, α_L < 0, β_L > 0, λ_L α_L > 0`),
while the central zone (`s = 1`, governing `dkEqM`) is **saddle-focus** (`λ_M < 0, α_M > 0,
β_M > 0, λ_M α_M < 0`). -/
theorem dk_canonical_bursting_spectral :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (∃ lamL αL βL : ℝ, lamL < 0 ∧ αL < 0 ∧ 0 < βL ∧ 0 < lamL * αL ∧
        ∀ lam, dkCharPoly (-1) (4 / 5) (1 / 2) (1 / 2) ε lam =
          -(lam - lamL) * ((lam - αL) ^ 2 + βL ^ 2)) ∧
      (∃ lamM αM βM : ℝ, lamM < 0 ∧ 0 < αM ∧ 0 < βM ∧ lamM * αM < 0 ∧
        ∀ lam, dkCharPoly 1 (4 / 5) (1 / 2) (1 / 2) ε lam =
          -(lam - lamM) * ((lam - αM) ^ 2 + βM ^ 2)) := by
  obtain ⟨lamL, lamM, hroots, hL_lim, hM_lim⟩ :=
    exists_dk_slow_eigenvalue_branches (a := 4 / 5) (b := 1 / 2) (η := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
  let αL : ℝ → ℝ := fun ε ↦ (-1 - ε * (1 / 2) - (1 / 2) * (4 / 5) - lamL ε) / 2
  let βsqL : ℝ → ℝ := fun ε ↦
    ((1 / 2 : ℝ) + ε - ε * (1 / 2) * (-1) + ε * (1 / 2) * (1 / 2) * (4 / 5) -
      (1 / 2) * (4 / 5) * (-1)) - (αL ε) ^ 2 - 2 * (αL ε) * lamL ε
  let αM : ℝ → ℝ := fun ε ↦ (1 - ε * (1 / 2) - (1 / 2) * (4 / 5) - lamM ε) / 2
  let βsqM : ℝ → ℝ := fun ε ↦
    ((1 / 2 : ℝ) + ε - ε * (1 / 2) * 1 + ε * (1 / 2) * (1 / 2) * (4 / 5) -
      (1 / 2) * (4 / 5) * 1) - (αM ε) ^ 2 - 2 * (αM ε) * lamM ε
  have hαL_lim : Tendsto αL (𝓝 0) (𝓝 (-7 / 10)) := by
    have h1 := (by fun_prop : Continuous fun ε : ℝ ↦
      (-1 - ε * (1 / 2) - (1 / 2 : ℝ) * (4 / 5)) / 2).tendsto 0
    have h := h1.sub (hL_lim.div_const 2)
    have heq : (fun ε : ℝ ↦ (-1 - ε * (1 / 2) - (1 / 2 : ℝ) * (4 / 5)) / 2 - lamL ε / 2) = αL :=
      funext fun ε ↦ by dsimp [αL]; ring
    have hlim_eq : (-1 - (0 : ℝ) * (1 / 2) - (1 / 2 : ℝ) * (4 / 5)) / 2 - 0 / 2 = -7 / 10 := by
      norm_num
    rwa [heq, hlim_eq] at h
  have hβsqL_lim : Tendsto βsqL (𝓝 0) (𝓝 (41 / 100)) := by
    have hlin := (by fun_prop : Continuous fun ε : ℝ ↦
      (1 / 2 : ℝ) + ε - ε * (1 / 2) * (-1) + ε * (1 / 2) * (1 / 2) * (4 / 5) -
        (1 / 2) * (4 / 5) * (-1)).tendsto 0
    have h := (hlin.sub (hαL_lim.pow 2)).sub ((hαL_lim.const_mul 2).mul hL_lim)
    have hlim_eq : (1 / 2 : ℝ) + 0 - 0 * (1 / 2) * (-1) +
        0 * (1 / 2) * (1 / 2) * (4 / 5) - (1 / 2) * (4 / 5) * (-1) -
        (-7 / 10) ^ 2 - 2 * (-7 / 10) * 0 = 41 / 100 := by norm_num
    rwa [hlim_eq] at h
  have hαM_lim : Tendsto αM (𝓝 0) (𝓝 (3 / 10)) := by
    have h1 := (by fun_prop : Continuous fun ε : ℝ ↦
      (1 - ε * (1 / 2) - (1 / 2 : ℝ) * (4 / 5)) / 2).tendsto 0
    have h := h1.sub (hM_lim.div_const 2)
    have heq : (fun ε : ℝ ↦ (1 - ε * (1 / 2) - (1 / 2 : ℝ) * (4 / 5)) / 2 - lamM ε / 2) = αM :=
      funext fun ε ↦ by dsimp [αM]; ring
    have hlim_eq : (1 - (0 : ℝ) * (1 / 2) - (1 / 2 : ℝ) * (4 / 5)) / 2 - 0 / 2 = 3 / 10 := by
      norm_num
    rwa [heq, hlim_eq] at h
  have hβsqM_lim : Tendsto βsqM (𝓝 0) (𝓝 (1 / 100)) := by
    have hlin := (by fun_prop : Continuous fun ε : ℝ ↦
      (1 / 2 : ℝ) + ε - ε * (1 / 2) * 1 + ε * (1 / 2) * (1 / 2) * (4 / 5) -
        (1 / 2) * (4 / 5) * 1).tendsto 0
    have h := (hlin.sub (hαM_lim.pow 2)).sub ((hαM_lim.const_mul 2).mul hM_lim)
    have hlim_eq : (1 / 2 : ℝ) + 0 - 0 * (1 / 2) * 1 +
        0 * (1 / 2) * (1 / 2) * (4 / 5) - (1 / 2) * (4 / 5) * 1 -
        (3 / 10) ^ 2 - 2 * (3 / 10) * 0 = 1 / 100 := by norm_num
    rwa [hlim_eq] at h
  have hαL_neg : ∀ᶠ ε in 𝓝[>] 0, αL ε < 0 :=
    (hαL_lim.eventually (Iio_mem_nhds (by norm_num))).filter_mono nhdsWithin_le_nhds
  have hβsqL_pos : ∀ᶠ ε in 𝓝[>] 0, 0 < βsqL ε :=
    (hβsqL_lim.eventually (Ioi_mem_nhds (by norm_num))).filter_mono nhdsWithin_le_nhds
  have hαM_pos : ∀ᶠ ε in 𝓝[>] 0, 0 < αM ε :=
    (hαM_lim.eventually (Ioi_mem_nhds (by norm_num))).filter_mono nhdsWithin_le_nhds
  have hβsqM_pos : ∀ᶠ ε in 𝓝[>] 0, 0 < βsqM ε :=
    (hβsqM_lim.eventually (Ioi_mem_nhds (by norm_num))).filter_mono nhdsWithin_le_nhds
  have hroots' := hroots.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  filter_upwards [eventually_mem_nhdsWithin, hroots', hαL_neg, hβsqL_pos, hαM_pos,
    hβsqM_pos] with ε hε hroot hαL hβLpos hαM hβMpos
  have hε_pos : 0 < ε := hε
  refine ⟨?_, ?_⟩
  · refine ⟨lamL ε, αL ε, Real.sqrt (βsqL ε), ?_, hαL, Real.sqrt_pos.mpr hβLpos, ?_, ?_⟩
    · have h0 := dkCharPoly_factor_of_root hroot.1 0
      dsimp only at h0
      have hLHS : dkCharPoly (-1) (4 / 5) (1 / 2) (1 / 2) ε 0 = -17 / 20 * ε := by
        dsimp [dkCharPoly]; ring
      have hRHS : -(0 - lamL ε) * ((0 - αL ε) ^ 2 + βsqL ε) =
          lamL ε * (αL ε ^ 2 + βsqL ε) := by dsimp [αL, βsqL]; ring
      rw [hLHS, hRHS] at h0
      have hpos_sum : 0 < αL ε ^ 2 + βsqL ε := by positivity
      by_contra hnonneg
      push Not at hnonneg
      linarith [mul_nonneg hnonneg hpos_sum.le]
    · have h0 := dkCharPoly_factor_of_root hroot.1 0
      dsimp only at h0
      have hLHS : dkCharPoly (-1) (4 / 5) (1 / 2) (1 / 2) ε 0 = -17 / 20 * ε := by
        dsimp [dkCharPoly]; ring
      have hRHS : -(0 - lamL ε) * ((0 - αL ε) ^ 2 + βsqL ε) =
          lamL ε * (αL ε ^ 2 + βsqL ε) := by dsimp [αL, βsqL]; ring
      rw [hLHS, hRHS] at h0
      have hpos_sum : 0 < αL ε ^ 2 + βsqL ε := by positivity
      have hlam_neg : lamL ε < 0 := by
        by_contra hnonneg
        push Not at hnonneg
        linarith [mul_nonneg hnonneg hpos_sum.le]
      exact mul_pos_of_neg_of_neg hlam_neg hαL
    · intro lam
      rw [Real.sq_sqrt hβLpos.le]
      exact dkCharPoly_factor_of_root hroot.1 lam
  · refine ⟨lamM ε, αM ε, Real.sqrt (βsqM ε), ?_, hαM, Real.sqrt_pos.mpr hβMpos, ?_, ?_⟩
    · have h0 := dkCharPoly_factor_of_root hroot.2 0
      dsimp only at h0
      have hLHS : dkCharPoly 1 (4 / 5) (1 / 2) (1 / 2) ε 0 = -9 / 20 * ε := by
        dsimp [dkCharPoly]; ring
      have hRHS : -(0 - lamM ε) * ((0 - αM ε) ^ 2 + βsqM ε) =
          lamM ε * (αM ε ^ 2 + βsqM ε) := by dsimp [αM, βsqM]; ring
      rw [hLHS, hRHS] at h0
      have hpos_sum : 0 < αM ε ^ 2 + βsqM ε := by positivity
      by_contra hnonneg
      push Not at hnonneg
      linarith [mul_nonneg hnonneg hpos_sum.le]
    · have h0 := dkCharPoly_factor_of_root hroot.2 0
      dsimp only at h0
      have hLHS : dkCharPoly 1 (4 / 5) (1 / 2) (1 / 2) ε 0 = -9 / 20 * ε := by
        dsimp [dkCharPoly]; ring
      have hRHS : -(0 - lamM ε) * ((0 - αM ε) ^ 2 + βsqM ε) =
          lamM ε * (αM ε ^ 2 + βsqM ε) := by dsimp [αM, βsqM]; ring
      rw [hLHS, hRHS] at h0
      have hpos_sum : 0 < αM ε ^ 2 + βsqM ε := by positivity
      have hlam_neg : lamM ε < 0 := by
        by_contra hnonneg
        push Not at hnonneg
        linarith [mul_nonneg hnonneg hpos_sum.le]
      exact mul_neg_of_neg_of_pos hlam_neg hαM
    · intro lam
      rw [Real.sq_sqrt hβMpos.le]
      exact dkCharPoly_factor_of_root hroot.2 lam

/-- Canonical elliptic-bursting parameter regime (`a = 4/5`, `η = 1/2`, `b = 1/2`,
`-9/4 < I < 9/4`, `PDTV.tex`, lines 761–764): the left and right equilibria are virtual
(`-1 < x_{0,L}` and `x_{0,R} < 1`), the central equilibrium `dkEqM` lies strictly inside `(-1, 1)`,
for `ε ≠ 0` `dkEqM` is the unique global equilibrium of `dkVec`, and for small `ε > 0` both lateral
zones (`s = -1`, covering `dkEqL` and `dkEqR`) are attracting node-foci while the central zone
(`s = 1`, covering `dkEqM`) is a saddle-focus. -/
theorem dk_canonical_bursting_equilibria {ε I : ℝ} (hε : ε ≠ 0)
    (hI : I ∈ Ioo (-9 / 4) (9 / 4)) :
    -1 < dkEqXLeft (4 / 5) (1 / 2) I ∧
      dkEqXMid (4 / 5) (1 / 2) I ∈ Ioo (-1) 1 ∧
      dkEqXRight (4 / 5) (1 / 2) I < 1 ∧
      (∀ u, dkVec (4 / 5) (1 / 2) (1 / 2) ε I u = 0 ↔ u = dkEqM (4 / 5) (1 / 2) I) ∧
      (∀ᶠ δ : ℝ in 𝓝[>] 0,
        (∃ lamL αL βL : ℝ, lamL < 0 ∧ αL < 0 ∧ 0 < βL ∧ 0 < lamL * αL ∧
          ∀ lam, dkCharPoly (-1) (4 / 5) (1 / 2) (1 / 2) δ lam =
            -(lam - lamL) * ((lam - αL) ^ 2 + βL ^ 2)) ∧
        (∃ lamM αM βM : ℝ, lamM < 0 ∧ 0 < αM ∧ 0 < βM ∧ lamM * αM < 0 ∧
          ∀ lam, dkCharPoly 1 (4 / 5) (1 / 2) (1 / 2) δ lam =
            -(lam - lamM) * ((lam - αM) ^ 2 + βM ^ 2))) := by
  have hxL : dkEqXLeft (4 / 5) (1 / 2) I = 4 * (I - 2) / 17 := by rw [dkEqXLeft]; ring
  have hxM : dkEqXMid (4 / 5) (1 / 2) I = 4 * I / 9 := by rw [dkEqXMid]; ring
  have hxR : dkEqXRight (4 / 5) (1 / 2) I = 4 * (I + 2) / 17 := by rw [dkEqXRight]; ring
  rcases hI with ⟨hI1, hI2⟩
  have hM_mem : dkEqXMid (4 / 5) (1 / 2) I ∈ Ioo (-1) 1 := ⟨by linarith, by linarith⟩
  refine ⟨by linarith, hM_mem, by linarith, fun u ↦ ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩,
    dk_canonical_bursting_spectral⟩
  · have h0 : (dkVec (4 / 5) (1 / 2) (1 / 2) ε I u) 0 = 0 := congrArg (· 0) hu
    have h1 : (dkVec (4 / 5) (1 / 2) (1 / 2) ε I u) 1 = 0 := congrArg (· 1) hu
    have h2 : (dkVec (4 / 5) (1 / 2) (1 / 2) ε I u) 2 = 0 := congrArg (· 2) hu
    simp only [dkVec_apply_zero, dkVec_apply_one, dkVec_apply_two, mul_eq_zero,
      hε, false_or] at h0 h1 h2
    have h1' : u 0 - (4 / 5) * u 1 = 0 := h1.resolve_left (by norm_num)
    have hy : u 1 = u 0 / (4 / 5) := by linarith
    have hz : u 2 = u 0 / (1 / 2) := by linarith
    have hu0_eq : u 0 = dkEqXMid (4 / 5) (1 / 2) I := by
      rcases lt_trichotomy (u 0) (-1) with hlt | heq | hgt
      · rw [dkNullcline_of_le_neg_one hlt.le] at h0; linarith
      · rw [dkNullcline_of_mem_Icc ⟨heq.ge, by linarith⟩] at h0; linarith
      · rcases le_or_gt (u 0) 1 with hle | hgt'
        · rw [dkNullcline_of_mem_Icc ⟨hgt.le, hle⟩] at h0; linarith
        · rw [dkNullcline_of_one_le hgt'.le] at h0; linarith
    ext i; fin_cases i <;> simp [dkEqM, hu0_eq, hy, hz]
  · rw [hu]
    exact dkVec_dkEqM_eq_zero (by norm_num) (by norm_num) (by norm_num)
      ⟨hM_mem.1.le, hM_mem.2.le⟩

/-- Linearization operator `A_s` of the Doi–Kumagai system in a zone of slope `s`. -/
@[expose] noncomputable def dkLinearOp (s a b η ε : ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun u := WithLp.toLp 2 ![s * u 0 - u 1 - u 2, η * (u 0 - a * u 1), ε * (u 0 - b * u 2)]
      map_add' u v := by ext i; fin_cases i <;> (dsimp; ring)
      map_smul' c u := by ext i; fin_cases i <;> (dsimp; ring) }

/-- On the three linearity zones (`x ≤ -1`, `-1 ≤ x ≤ 1`, `1 ≤ x`), `dkVec` agrees with the
affine map `u ↦ dkLinearOp s a b η ε u + bVec` with slope `s = -1` in both lateral zones and
`s = 1` in the central zone. -/
theorem dkVec_eq_dkLinearOp_add (a b η ε I : ℝ) :
    EqOn (dkVec a b η ε I)
        (fun u ↦ dkLinearOp (-1) a b η ε u + WithLp.toLp 2 ![-2 + I, 0, 0])
        { u | u 0 ≤ -1 } ∧
      EqOn (dkVec a b η ε I)
        (fun u ↦ dkLinearOp 1 a b η ε u + WithLp.toLp 2 ![I, 0, 0])
        { u | u 0 ∈ Icc (-1) 1 } ∧
      EqOn (dkVec a b η ε I)
        (fun u ↦ dkLinearOp (-1) a b η ε u + WithLp.toLp 2 ![2 + I, 0, 0])
        { u | 1 ≤ u 0 } := by
  refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · ext i; fin_cases i <;>
      (dsimp [dkVec, dkLinearOp]; (try rw [dkNullcline_of_le_neg_one hu]); ring)
  · ext i; fin_cases i <;>
      (dsimp [dkVec, dkLinearOp]; (try rw [dkNullcline_of_mem_Icc hu]); ring)
  · ext i; fin_cases i <;>
      (dsimp [dkVec, dkLinearOp]; (try rw [dkNullcline_of_one_le hu]); ring)

/-- Slow eigenvector candidate
`v(λ) = ((λ + η a)(λ + ε b), η (λ + ε b), ε (λ + η a))` from `\eqref{eq:u_J}`. -/
@[expose] noncomputable def dkSlowVec (a b η ε lam : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![(lam + η * a) * (lam + ε * b), η * (lam + ε * b), ε * (lam + η * a)]

/-- Definitional expansion of `dkSlowVec`. -/
theorem dkSlowVec_def (a b η ε lam : ℝ) :
    dkSlowVec a b η ε lam =
      WithLp.toLp 2 ![(lam + η * a) * (lam + ε * b), η * (lam + ε * b), ε * (lam + η * a)] := rfl

/-- Exact algebraic residual `(A_s - λ I) v(λ) = (p_s(λ), 0, 0)`. -/
theorem dkLinearOp_dkSlowVec_sub_smul (s a b η ε lam : ℝ) :
    dkLinearOp s a b η ε (dkSlowVec a b η ε lam) - lam • dkSlowVec a b η ε lam =
      WithLp.toLp 2 ![dkCharPoly s a b η ε lam, 0, 0] := by
  ext i; fin_cases i <;> (dsimp [dkLinearOp, dkSlowVec, dkCharPoly]; ring)

/-- Whenever `dkCharPoly s a b η ε lam = 0`, `dkSlowVec a b η ε lam` satisfies the eigenvector
equation `A_s v = λ • v`. -/
theorem dkLinearOp_dkSlowVec_eq_smul {s a b η ε lam : ℝ}
    (hlam : dkCharPoly s a b η ε lam = 0) :
    dkLinearOp s a b η ε (dkSlowVec a b η ε lam) = lam • dkSlowVec a b η ε lam := by
  rw [← sub_eq_zero, dkLinearOp_dkSlowVec_sub_smul, hlam]
  ext i; fin_cases i <;> rfl

/-- Parameterized slow curve `u_j(τ) = u_{0,j} + τ v_j` from `\eqref{eq:u_J}`. -/
@[expose] noncomputable def dkSlowCurve (uEq : EuclideanSpace ℝ (Fin 3)) (a b η ε lam τ : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  uEq + τ • dkSlowVec a b η ε lam

/-- Canonical slow manifold line `u_{0,j} + ℝ • v_j` in `EuclideanSpace ℝ (Fin 3)`. -/
@[expose] noncomputable def dkSlowManifold (uEq : EuclideanSpace ℝ (Fin 3)) (a b η ε lam : ℝ) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  Dynamics.affineInvariantLine uEq (dkSlowVec a b η ε lam)

/-- Closed left slow-manifold segment `{ u ∈ u_{0,L} + ℝ • v_L | u_0 ≤ -1 }` on the closure of
`L = {x < -1}` (`PDTV.tex`, line 795). -/
@[expose] noncomputable def dkSlowSegmentLeft (a b η ε I lamL : ℝ) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  { u ∈ dkSlowManifold (dkEqL a b I) a b η ε lamL | u 0 ≤ -1 }

/-- Closed middle slow-manifold segment `{ u ∈ u_{0,M} + ℝ • v_M | -1 ≤ u_0 ≤ 1 }` on the
closure of `M = {-1 < x < 1}` (`PDTV.tex`, line 795). -/
@[expose] noncomputable def dkSlowSegmentMid (a b η ε I lamM : ℝ) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  { u ∈ dkSlowManifold (dkEqM a b I) a b η ε lamM | u 0 ∈ Icc (-1) 1 }

/-- Zone-wise invariance of the left slow manifold (`x ≤ -1`) under `dkFlow` via
`Dynamics.flowOfLipschitz_eq_affineEigenCurve`. -/
theorem dkFlow_eq_affineEigenCurve_left {a b η ε I lam r t : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hden : 1 + 1 / a + 1 / b ≠ 0)
    (hlam : dkCharPoly (-1) a b η ε lam = 0)
    (hZ : ∀ s ∈ uIcc 0 t,
      (Dynamics.affineEigenCurve (dkEqL a b I) (dkSlowVec a b η ε lam) lam r s) 0 ≤ -1) :
    dkFlow a b η ε I t (dkSlowCurve (dkEqL a b I) a b η ε lam r) =
      Dynamics.affineEigenCurve (dkEqL a b I) (dkSlowVec a b η ε lam) lam r t := by
  let bVec : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-2 + I, 0, 0]
  have hvZ : EqOn (dkVec a b η ε I) (fun u ↦ dkLinearOp (-1) a b η ε u + bVec) { u | u 0 ≤ -1 } :=
    (dkVec_eq_dkLinearOp_add a b η ε I).1
  have huEq : dkLinearOp (-1) a b η ε (dkEqL a b I) + bVec = 0 := by
    have hmul : dkEqXLeft a b I * (1 + 1 / a + 1 / b) = I - 2 := div_mul_cancel₀ _ hden
    ext i; fin_cases i
    · dsimp [dkLinearOp, dkEqL, bVec]
      linarith [show dkEqXLeft a b I * (1 + 1 / a + 1 / b) =
        dkEqXLeft a b I + dkEqXLeft a b I / a + dkEqXLeft a b I / b by ring]
    · simp [dkLinearOp, dkEqL, bVec, mul_div_cancel₀ _ ha]
    · simp [dkLinearOp, dkEqL, bVec, mul_div_cancel₀ _ hb]
  exact Dynamics.flowOfLipschitz_eq_affineEigenCurve (lipschitzWith_dkVec a b η ε I)
    hvZ huEq (dkLinearOp_dkSlowVec_eq_smul hlam) hZ

/-- Zone-wise invariance of the middle slow manifold (`-1 ≤ x ≤ 1`) under `dkFlow` via
`Dynamics.flowOfLipschitz_eq_affineEigenCurve`. -/
theorem dkFlow_eq_affineEigenCurve_mid {a b η ε I lam r t : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hden : 1 - 1 / a - 1 / b ≠ 0)
    (hlam : dkCharPoly 1 a b η ε lam = 0)
    (hZ : ∀ s ∈ uIcc 0 t,
      (Dynamics.affineEigenCurve (dkEqM a b I) (dkSlowVec a b η ε lam) lam r s) 0 ∈ Icc (-1) 1) :
    dkFlow a b η ε I t (dkSlowCurve (dkEqM a b I) a b η ε lam r) =
      Dynamics.affineEigenCurve (dkEqM a b I) (dkSlowVec a b η ε lam) lam r t := by
  let bVec : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![I, 0, 0]
  have hvZ :
      EqOn (dkVec a b η ε I) (fun u ↦ dkLinearOp 1 a b η ε u + bVec) { u | u 0 ∈ Icc (-1) 1 } :=
    (dkVec_eq_dkLinearOp_add a b η ε I).2.1
  have huEq : dkLinearOp 1 a b η ε (dkEqM a b I) + bVec = 0 := by
    have hmul : dkEqXMid a b I * (1 - 1 / a - 1 / b) = -I := div_mul_cancel₀ _ hden
    ext i; fin_cases i
    · dsimp [dkLinearOp, dkEqM, bVec]
      linarith [show dkEqXMid a b I * (1 - 1 / a - 1 / b) =
        dkEqXMid a b I - dkEqXMid a b I / a - dkEqXMid a b I / b by ring]
    · simp [dkLinearOp, dkEqM, bVec, mul_div_cancel₀ _ ha]
    · simp [dkLinearOp, dkEqM, bVec, mul_div_cancel₀ _ hb]
  exact Dynamics.flowOfLipschitz_eq_affineEigenCurve (lipschitzWith_dkVec a b η ε I)
    hvZ huEq (dkLinearOp_dkSlowVec_eq_smul hlam) hZ

end Eigenvectors

/-! ### 4. Slow-manifold connection criterion -/

section ConnectionLemma

/-- Evaluation of `dkCharPoly` at `λ = -η * a`: `p_s(-η a) = η (η a - ε b)`. -/
theorem dkCharPoly_neg_eta_mul_a (s a b η ε : ℝ) :
    dkCharPoly s a b η ε (-η * a) = η * (η * a - ε * b) := by dsimp [dkCharPoly]; ring

/-- Evaluation of `dkCharPoly` at `λ = -ε * b`: `p_s(-ε b) = ε (ε b - η a)`. -/
theorem dkCharPoly_neg_eps_mul_b (s a b η ε : ℝ) :
    dkCharPoly s a b η ε (-ε * b) = ε * (ε * b - η * a) := by dsimp [dkCharPoly]; ring

/-- Difference of characteristic polynomials between slopes `1` and `-1`:
`p_1(λ) - p_{-1}(λ) = 2 (λ + η a)(λ + ε b)`. -/
theorem dkCharPoly_one_sub_neg_one (a b η ε lam : ℝ) :
    dkCharPoly 1 a b η ε lam - dkCharPoly (-1) a b η ε lam =
      2 * (lam + η * a) * (lam + ε * b) := by dsimp [dkCharPoly]; ring

/-- Under `a, b, η, ε ≠ 0`, `η a ≠ ε b`, and `1 ± (1/a + 1/b) ≠ 0`, any slow eigenvalues `λ_L`
(`p_{-1}(λ_L) = 0`) and `λ_M` (`p_1(λ_M) = 0`) are nonzero, distinct (`λ_L ≠ λ_M`), and avoid
`-η a` and `-ε b`. -/
theorem dk_slow_eigenvalues_ne {a b η ε lamL lamM : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hη : η ≠ 0) (hε : ε ≠ 0) (hηa_εb : η * a ≠ ε * b)
    (hdenL : 1 + 1 / a + 1 / b ≠ 0) (hdenM : 1 - 1 / a - 1 / b ≠ 0)
    (hlamL : dkCharPoly (-1) a b η ε lamL = 0)
    (hlamM : dkCharPoly 1 a b η ε lamM = 0) :
    lamL ≠ 0 ∧ lamM ≠ 0 ∧ lamL ≠ lamM ∧
      lamL + η * a ≠ 0 ∧ lamL + ε * b ≠ 0 ∧ lamM + η * a ≠ 0 ∧ lamM + ε * b ≠ 0 := by
  have hL_ηa : lamL + η * a ≠ 0 := fun h ↦ by
    have heq : lamL = -η * a := by linarith
    rw [heq, dkCharPoly_neg_eta_mul_a] at hlamL
    rcases mul_eq_zero.mp hlamL with h1 | h2
    · exact hη h1
    · exact hηa_εb (sub_eq_zero.mp h2)
  have hL_εb : lamL + ε * b ≠ 0 := fun h ↦ by
    have heq : lamL = -ε * b := by linarith
    rw [heq, dkCharPoly_neg_eps_mul_b] at hlamL
    rcases mul_eq_zero.mp hlamL with h1 | h2
    · exact hε h1
    · exact hηa_εb (by linarith)
  have hM_ηa : lamM + η * a ≠ 0 := fun h ↦ by
    have heq : lamM = -η * a := by linarith
    rw [heq, dkCharPoly_neg_eta_mul_a] at hlamM
    rcases mul_eq_zero.mp hlamM with h1 | h2
    · exact hη h1
    · exact hηa_εb (sub_eq_zero.mp h2)
  have hM_εb : lamM + ε * b ≠ 0 := fun h ↦ by
    have heq : lamM = -ε * b := by linarith
    rw [heq, dkCharPoly_neg_eps_mul_b] at hlamM
    rcases mul_eq_zero.mp hlamM with h1 | h2
    · exact hε h1
    · exact hηa_εb (by linarith)
  have hL_zero : lamL ≠ 0 := fun h ↦ by
    rw [h] at hlamL
    simp only [dkCharPoly, neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero, sub_zero, zero_sub] at hlamL
    have hab : a * b ≠ 0 := mul_ne_zero ha hb
    have hfac : b + a - b * a * (-1) = a * b * (1 + 1 / a + 1 / b) := by
      field_simp [ha, hb]; ring
    rw [hfac] at hlamL
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hη hε) (mul_ne_zero hab hdenL)) hlamL
  have hM_zero : lamM ≠ 0 := fun h ↦ by
    rw [h] at hlamM
    simp only [dkCharPoly, neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero, sub_zero, zero_sub] at hlamM
    have hab : a * b ≠ 0 := mul_ne_zero ha hb
    have hfac : b + a - b * a * 1 = -(a * b * (1 - 1 / a - 1 / b)) := by
      field_simp [ha, hb]; ring
    rw [hfac] at hlamM
    exact neg_ne_zero.mpr
      (mul_ne_zero (mul_ne_zero hη hε) (neg_ne_zero.mpr (mul_ne_zero hab hdenM))) hlamM
  have hLM_ne : lamL ≠ lamM := fun h ↦ by
    subst h
    have hdiff := dkCharPoly_one_sub_neg_one a b η ε lamL
    rw [hlamM, hlamL, sub_self] at hdiff
    exact mul_ne_zero (mul_ne_zero two_ne_zero hL_ηa) hL_εb hdiff.symm
  exact ⟨hL_zero, hM_zero, hLM_ne, hL_ηa, hL_εb, hM_ηa, hM_εb⟩

/-- Determinant `\eqref{eq:detLambda}` of the `2 × 2` linear connection system
`\eqref{eq:systemX0LX0M}`. -/
@[expose] noncomputable def dkConnectionDet (a b η ε lamL lamM : ℝ) : ℝ :=
  -lamL * lamM * (lamM - lamL) * (ε * b - η * a) /
    (a * b * (lamL + η * a) * (lamM + η * a) * (lamL + ε * b) * (lamM + ε * b))

/-- Nonvanishing of the connection determinant `dkConnectionDet` under the hypotheses of
`dk_slow_eigenvalues_ne`. -/
theorem dkConnectionDet_ne_zero {a b η ε lamL lamM : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hη : η ≠ 0) (hε : ε ≠ 0) (hηa_εb : η * a ≠ ε * b)
    (hdenL : 1 + 1 / a + 1 / b ≠ 0) (hdenM : 1 - 1 / a - 1 / b ≠ 0)
    (hlamL : dkCharPoly (-1) a b η ε lamL = 0)
    (hlamM : dkCharPoly 1 a b η ε lamM = 0) :
    dkConnectionDet a b η ε lamL lamM ≠ 0 := by
  obtain ⟨hL0, hM0, hLM, hL_ηa, hL_εb, hM_ηa, hM_εb⟩ :=
    dk_slow_eigenvalues_ne ha hb hη hε hηa_εb hdenL hdenM hlamL hlamM
  rw [dkConnectionDet]
  refine div_ne_zero ?_ ?_
  · exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hL0) hM0) (sub_ne_zero.mpr hLM.symm))
      (sub_ne_zero.mpr hηa_εb.symm)
  · exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hL_ηa) hM_ηa) hL_εb) hM_εb

/-- Derivation of the `2 × 2` connection linear system `\eqref{eq:systemX0LX0M}` from intersection
of `dkSlowCurve` in zones `L` and `M` on the switching plane `{x = -1}`. -/
theorem dk_connection_linear_system {a b η ε I lamL lamM tauL tauM : ℝ}
    (hL_ηa : lamL + η * a ≠ 0) (hL_εb : lamL + ε * b ≠ 0)
    (hM_ηa : lamM + η * a ≠ 0) (hM_εb : lamM + ε * b ≠ 0)
    (hconn : dkSlowCurve (dkEqL a b I) a b η ε lamL tauL =
      dkSlowCurve (dkEqM a b I) a b η ε lamM tauM)
    (hx : (dkSlowCurve (dkEqL a b I) a b η ε lamL tauL) 0 = -1) :
    dkEqXLeft a b I / a - (1 + dkEqXLeft a b I) * η / (lamL + η * a) =
        dkEqXMid a b I / a - (1 + dkEqXMid a b I) * η / (lamM + η * a) ∧
      dkEqXLeft a b I / b - (1 + dkEqXLeft a b I) * ε / (lamL + ε * b) =
        dkEqXMid a b I / b - (1 + dkEqXMid a b I) * ε / (lamM + ε * b) := by
  have hxM : (dkSlowCurve (dkEqM a b I) a b η ε lamM tauM) 0 = -1 := by rw [← hconn]; exact hx
  have hy : (dkSlowCurve (dkEqL a b I) a b η ε lamL tauL) 1 =
      (dkSlowCurve (dkEqM a b I) a b η ε lamM tauM) 1 := congrArg (· 1) hconn
  have hz : (dkSlowCurve (dkEqL a b I) a b η ε lamL tauL) 2 =
      (dkSlowCurve (dkEqM a b I) a b η ε lamM tauM) 2 := congrArg (· 2) hconn
  change dkEqXLeft a b I + tauL * ((lamL + η * a) * (lamL + ε * b)) = -1 at hx
  change dkEqXMid a b I + tauM * ((lamM + η * a) * (lamM + ε * b)) = -1 at hxM
  change dkEqXLeft a b I / a + tauL * (η * (lamL + ε * b)) =
    dkEqXMid a b I / a + tauM * (η * (lamM + ε * b)) at hy
  change dkEqXLeft a b I / b + tauL * (ε * (lamL + η * a)) =
    dkEqXMid a b I / b + tauM * (ε * (lamM + η * a)) at hz
  have htauL : tauL = -(1 + dkEqXLeft a b I) / ((lamL + η * a) * (lamL + ε * b)) := by
    rw [eq_div_iff (mul_ne_zero hL_ηa hL_εb)]; linarith
  have htauM : tauM = -(1 + dkEqXMid a b I) / ((lamM + η * a) * (lamM + ε * b)) := by
    rw [eq_div_iff (mul_ne_zero hM_ηa hM_εb)]; linarith
  rw [htauL, htauM] at hy hz
  refine ⟨?_, ?_⟩
  · have h1 : -(1 + dkEqXLeft a b I) / ((lamL + η * a) * (lamL + ε * b)) *
        (η * (lamL + ε * b)) = -((1 + dkEqXLeft a b I) * η / (lamL + η * a)) := by
      field_simp [hL_ηa, hL_εb]
    have h2 : -(1 + dkEqXMid a b I) / ((lamM + η * a) * (lamM + ε * b)) *
        (η * (lamM + ε * b)) = -((1 + dkEqXMid a b I) * η / (lamM + η * a)) := by
      field_simp [hM_ηa, hM_εb]
    linarith
  · have h1 : -(1 + dkEqXLeft a b I) / ((lamL + η * a) * (lamL + ε * b)) *
        (ε * (lamL + η * a)) = -((1 + dkEqXLeft a b I) * ε / (lamL + ε * b)) := by
      field_simp [hL_ηa, hL_εb]
    have h2 : -(1 + dkEqXMid a b I) / ((lamM + η * a) * (lamM + ε * b)) *
        (ε * (lamM + η * a)) = -((1 + dkEqXMid a b I) * ε / (lamM + ε * b)) := by
      field_simp [hM_ηa, hM_εb]
    linarith

/-- **Lemma 7.** Under `a, b, η, ε ≠ 0`, `η a ≠ ε b`, and
non-degenerate zone denominators `1 ± (1/a + 1/b) ≠ 0`, the closed left and middle slow-manifold
segments associated with slow eigenvalues `λ_L` (`p_{-1}(λ_L) = 0`) and `λ_M` (`p_1(λ_M) = 0`)
connect on the switching plane `{x = -1}` (with `x_L(τ_L) ≤ -1` and `x_M(τ_M) ∈ [-1, 1]`) if
and only if both zone equilibria coincide on `{x = -1}` (`x_{0,L} = -1` and `x_{0,M} = -1`). -/
theorem lemma_dk_connection {a b η ε I lamL lamM : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hη : η ≠ 0) (hε : ε ≠ 0) (hηa_εb : η * a ≠ ε * b)
    (hdenL : 1 + 1 / a + 1 / b ≠ 0) (hdenM : 1 - 1 / a - 1 / b ≠ 0)
    (hlamL : dkCharPoly (-1) a b η ε lamL = 0)
    (hlamM : dkCharPoly 1 a b η ε lamM = 0) :
    (∃ tauL tauM : ℝ,
      dkSlowCurve (dkEqL a b I) a b η ε lamL tauL =
        dkSlowCurve (dkEqM a b I) a b η ε lamM tauM ∧
      (dkSlowCurve (dkEqL a b I) a b η ε lamL tauL) 0 = -1 ∧
      (dkSlowCurve (dkEqL a b I) a b η ε lamL tauL) 0 ≤ -1 ∧
      (dkSlowCurve (dkEqM a b I) a b η ε lamM tauM) 0 ∈ Icc (-1) 1) ↔
    dkEqXLeft a b I = -1 ∧ dkEqXMid a b I = -1 := by
  constructor
  · rintro ⟨tauL, tauM, hconn, hx, _, _⟩
    obtain ⟨_, _, _, hL_ηa, hL_εb, hM_ηa, hM_εb⟩ :=
      dk_slow_eigenvalues_ne ha hb hη hε hηa_εb hdenL hdenM hlamL hlamM
    obtain ⟨hsys1, hsys2⟩ :=
      dk_connection_linear_system hL_ηa hL_εb hM_ηa hM_εb hconn hx
    set ξL : ℝ := 1 + dkEqXLeft a b I
    set ξM : ℝ := 1 + dkEqXMid a b I
    have heq1 : (lamL / (a * (lamL + η * a))) * ξL -
        (lamM / (a * (lamM + η * a))) * ξM = 0 := by
      have hidL : dkEqXLeft a b I / a - ξL * η / (lamL + η * a) =
          (lamL / (a * (lamL + η * a))) * ξL - 1 / a := by
        apply mul_left_cancel₀ (mul_ne_zero ha hL_ηa)
        have h1 : a * (lamL + η * a) * (dkEqXLeft a b I / a) =
            (lamL + η * a) * dkEqXLeft a b I := by
          rw [mul_assoc, mul_comm (lamL + η * a), ← mul_assoc, mul_div_cancel₀ _ ha]; ring
        have h2 : a * (lamL + η * a) * (ξL * η / (lamL + η * a)) =
            a * (ξL * η) := by rw [mul_assoc, mul_div_cancel₀ _ hL_ηa]
        have h3 : a * (lamL + η * a) * ((lamL / (a * (lamL + η * a))) * ξL) =
            lamL * ξL := by rw [← mul_assoc, mul_div_cancel₀ _ (mul_ne_zero ha hL_ηa)]
        have h4 : a * (lamL + η * a) * (1 / a) = lamL + η * a := by
          rw [mul_assoc, mul_comm (lamL + η * a), ← mul_assoc, mul_div_cancel₀ _ ha]; ring
        rw [mul_sub, mul_sub, h1, h2, h3, h4]; dsimp [ξL]; ring
      have hidM : dkEqXMid a b I / a - ξM * η / (lamM + η * a) =
          (lamM / (a * (lamM + η * a))) * ξM - 1 / a := by
        apply mul_left_cancel₀ (mul_ne_zero ha hM_ηa)
        have h1 : a * (lamM + η * a) * (dkEqXMid a b I / a) =
            (lamM + η * a) * dkEqXMid a b I := by
          rw [mul_assoc, mul_comm (lamM + η * a), ← mul_assoc, mul_div_cancel₀ _ ha]; ring
        have h2 : a * (lamM + η * a) * (ξM * η / (lamM + η * a)) =
            a * (ξM * η) := by rw [mul_assoc, mul_div_cancel₀ _ hM_ηa]
        have h3 : a * (lamM + η * a) * ((lamM / (a * (lamM + η * a))) * ξM) =
            lamM * ξM := by rw [← mul_assoc, mul_div_cancel₀ _ (mul_ne_zero ha hM_ηa)]
        have h4 : a * (lamM + η * a) * (1 / a) = lamM + η * a := by
          rw [mul_assoc, mul_comm (lamM + η * a), ← mul_assoc, mul_div_cancel₀ _ ha]; ring
        rw [mul_sub, mul_sub, h1, h2, h3, h4]; dsimp [ξM]; ring
      linarith
    have heq2 : (lamL / (b * (lamL + ε * b))) * ξL -
        (lamM / (b * (lamM + ε * b))) * ξM = 0 := by
      have hidL : dkEqXLeft a b I / b - ξL * ε / (lamL + ε * b) =
          (lamL / (b * (lamL + ε * b))) * ξL - 1 / b := by
        apply mul_left_cancel₀ (mul_ne_zero hb hL_εb)
        have h1 : b * (lamL + ε * b) * (dkEqXLeft a b I / b) =
            (lamL + ε * b) * dkEqXLeft a b I := by
          rw [mul_assoc, mul_comm (lamL + ε * b), ← mul_assoc, mul_div_cancel₀ _ hb]; ring
        have h2 : b * (lamL + ε * b) * (ξL * ε / (lamL + ε * b)) =
            b * (ξL * ε) := by rw [mul_assoc, mul_div_cancel₀ _ hL_εb]
        have h3 : b * (lamL + ε * b) * ((lamL / (b * (lamL + ε * b))) * ξL) =
            lamL * ξL := by rw [← mul_assoc, mul_div_cancel₀ _ (mul_ne_zero hb hL_εb)]
        have h4 : b * (lamL + ε * b) * (1 / b) = lamL + ε * b := by
          rw [mul_assoc, mul_comm (lamL + ε * b), ← mul_assoc, mul_div_cancel₀ _ hb]; ring
        rw [mul_sub, mul_sub, h1, h2, h3, h4]; dsimp [ξL]; ring
      have hidM : dkEqXMid a b I / b - ξM * ε / (lamM + ε * b) =
          (lamM / (b * (lamM + ε * b))) * ξM - 1 / b := by
        apply mul_left_cancel₀ (mul_ne_zero hb hM_εb)
        have h1 : b * (lamM + ε * b) * (dkEqXMid a b I / b) =
            (lamM + ε * b) * dkEqXMid a b I := by
          rw [mul_assoc, mul_comm (lamM + ε * b), ← mul_assoc, mul_div_cancel₀ _ hb]; ring
        have h2 : b * (lamM + ε * b) * (ξM * ε / (lamM + ε * b)) =
            b * (ξM * ε) := by rw [mul_assoc, mul_div_cancel₀ _ hM_εb]
        have h3 : b * (lamM + ε * b) * ((lamM / (b * (lamM + ε * b))) * ξM) =
            lamM * ξM := by rw [← mul_assoc, mul_div_cancel₀ _ (mul_ne_zero hb hM_εb)]
        have h4 : b * (lamM + ε * b) * (1 / b) = lamM + ε * b := by
          rw [mul_assoc, mul_comm (lamM + ε * b), ← mul_assoc, mul_div_cancel₀ _ hb]; ring
        rw [mul_sub, mul_sub, h1, h2, h3, h4]; dsimp [ξM]; ring
      linarith
    have hdet_eq :
        (lamL / (a * (lamL + η * a))) * (-(lamM / (b * (lamM + ε * b)))) -
          (-(lamM / (a * (lamM + η * a)))) * (lamL / (b * (lamL + ε * b))) =
          dkConnectionDet a b η ε lamL lamM := by
      rw [dkConnectionDet]
      have hden_ne :
          a * b * (lamL + η * a) * (lamM + η * a) * (lamL + ε * b) * (lamM + ε * b) ≠ 0 :=
        mul_ne_zero
          (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hL_ηa) hM_ηa) hL_εb) hM_εb
      apply mul_left_cancel₀ hden_ne
      rw [mul_div_cancel₀ _ hden_ne, mul_sub]
      have t1 : a * b * (lamL + η * a) * (lamM + η * a) * (lamL + ε * b) * (lamM + ε * b) *
          ((lamL / (a * (lamL + η * a))) * (-(lamM / (b * (lamM + ε * b))))) =
          -lamL * lamM * (lamM + η * a) * (lamL + ε * b) := by
        have hfac : a * b * (lamL + η * a) * (lamM + η * a) * (lamL + ε * b) * (lamM + ε * b) =
            (a * (lamL + η * a)) * (b * (lamM + ε * b)) * ((lamM + η * a) * (lamL + ε * b)) := by
          ring
        rw [hfac]
        calc
          (a * (lamL + η * a)) * (b * (lamM + ε * b)) * ((lamM + η * a) * (lamL + ε * b)) *
              ((lamL / (a * (lamL + η * a))) * (-(lamM / (b * (lamM + ε * b)))))
              = -((a * (lamL + η * a) * (lamL / (a * (lamL + η * a)))) *
                  (b * (lamM + ε * b) * (lamM / (b * (lamM + ε * b)))) *
                  ((lamM + η * a) * (lamL + ε * b))) := by ring
          _ = -(lamL * lamM * ((lamM + η * a) * (lamL + ε * b))) := by
              rw [mul_div_cancel₀ _ (mul_ne_zero ha hL_ηa),
                mul_div_cancel₀ _ (mul_ne_zero hb hM_εb)]
          _ = -lamL * lamM * (lamM + η * a) * (lamL + ε * b) := by ring
      have t2 : a * b * (lamL + η * a) * (lamM + η * a) * (lamL + ε * b) * (lamM + ε * b) *
          ((-(lamM / (a * (lamM + η * a)))) * (lamL / (b * (lamL + ε * b)))) =
          -lamL * lamM * (lamL + η * a) * (lamM + ε * b) := by
        have hfac : a * b * (lamL + η * a) * (lamM + η * a) * (lamL + ε * b) * (lamM + ε * b) =
            (a * (lamM + η * a)) * (b * (lamL + ε * b)) * ((lamL + η * a) * (lamM + ε * b)) := by
          ring
        rw [hfac]
        calc
          (a * (lamM + η * a)) * (b * (lamL + ε * b)) * ((lamL + η * a) * (lamM + ε * b)) *
              ((-(lamM / (a * (lamM + η * a)))) * (lamL / (b * (lamL + ε * b))))
              = -((a * (lamM + η * a) * (lamM / (a * (lamM + η * a)))) *
                  (b * (lamL + ε * b) * (lamL / (b * (lamL + ε * b)))) *
                  ((lamL + η * a) * (lamM + ε * b))) := by ring
          _ = -(lamM * lamL * ((lamL + η * a) * (lamM + ε * b))) := by
              rw [mul_div_cancel₀ _ (mul_ne_zero ha hM_ηa),
                mul_div_cancel₀ _ (mul_ne_zero hb hL_εb)]
          _ = -lamL * lamM * (lamL + η * a) * (lamM + ε * b) := by ring
      rw [t1, t2]; ring
    have hdet_ne := dkConnectionDet_ne_zero ha hb hη hε hηa_εb hdenL hdenM hlamL hlamM
    rw [← hdet_eq] at hdet_ne
    have hξL : ξL = 0 := by
      have hcomb :
          ((lamL / (a * (lamL + η * a))) * (-(lamM / (b * (lamM + ε * b)))) -
            (-(lamM / (a * (lamM + η * a)))) * (lamL / (b * (lamL + ε * b)))) * ξL = 0 := by
        linear_combination
          (-(lamM / (b * (lamM + ε * b)))) * heq1 - (-(lamM / (a * (lamM + η * a)))) * heq2
      exact (mul_eq_zero.mp hcomb).resolve_left hdet_ne
    have hξM : ξM = 0 := by
      have hcomb :
          ((lamL / (a * (lamL + η * a))) * (-(lamM / (b * (lamM + ε * b)))) -
            (-(lamM / (a * (lamM + η * a)))) * (lamL / (b * (lamL + ε * b)))) * ξM = 0 := by
        linear_combination
          (lamL / (a * (lamL + η * a))) * heq2 - (lamL / (b * (lamL + ε * b))) * heq1
      exact (mul_eq_zero.mp hcomb).resolve_left hdet_ne
    exact ⟨by dsimp [ξL] at hξL; linarith, by dsimp [ξM] at hξM; linarith⟩
  · rintro ⟨hxL, hxM⟩
    refine ⟨0, 0, ?_, ?_, ?_, ?_⟩
    · ext i; fin_cases i <;> simp [dkSlowCurve, dkEqL, dkEqM, hxL, hxM]
    · simp [dkSlowCurve, dkEqL, hxL]
    · simp [dkSlowCurve, dkEqL, hxL]
    · simp [dkSlowCurve, dkEqM, hxM]

/-- Segment-intersection form of Lemma 7: the closed left and
middle slow-manifold segments `dkSlowSegmentLeft` and `dkSlowSegmentMid` intersect if and only
if both zone equilibria coincide on `{x = -1}` (`x_{0,L} = -1` and `x_{0,M} = -1`). -/
theorem dkSlowSegment_inter_nonempty_iff {a b η ε I lamL lamM : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hη : η ≠ 0) (hε : ε ≠ 0) (hηa_εb : η * a ≠ ε * b)
    (hdenL : 1 + 1 / a + 1 / b ≠ 0) (hdenM : 1 - 1 / a - 1 / b ≠ 0)
    (hlamL : dkCharPoly (-1) a b η ε lamL = 0)
    (hlamM : dkCharPoly 1 a b η ε lamM = 0) :
    (dkSlowSegmentLeft a b η ε I lamL ∩ dkSlowSegmentMid a b η ε I lamM).Nonempty ↔
      dkEqXLeft a b I = -1 ∧ dkEqXMid a b I = -1 := by
  rw [← lemma_dk_connection ha hb hη hε hηa_εb hdenL hdenM hlamL hlamM]
  constructor
  · rintro ⟨u, ⟨⟨tauL, hL⟩, huL⟩, ⟨⟨tauM, hM⟩, huM⟩⟩
    have hx_eq : u 0 = -1 := le_antisymm huL huM.1
    have hL' : dkSlowCurve (dkEqL a b I) a b η ε lamL tauL = u := hL.symm
    have hM' : dkSlowCurve (dkEqM a b I) a b η ε lamM tauM = u := hM.symm
    refine ⟨tauL, tauM, hL'.trans hM'.symm, ?_, ?_, ?_⟩
    · rw [hL']; exact hx_eq
    · rw [hL']; exact huL
    · rw [hM']; exact huM
  · rintro ⟨tauL, tauM, hconn, _, huL, huM⟩
    refine ⟨dkSlowCurve (dkEqL a b I) a b η ε lamL tauL,
      ⟨⟨tauL, rfl⟩, huL⟩, ⟨⟨tauM, hconn⟩, ?_⟩⟩
    rw [hconn]; exact huM

/-- Boundary-equilibrium characterization for `lemma_dk_connection`: `x_{0,L} = -1 ∧ x_{0,M} = -1`
holds if and only if `I = 1 - 1/a - 1/b`, in which case `(-1, -1/a, -1/b)` is an equilibrium of
`dkVec` on `{x = -1}`. -/
theorem dk_boundary_eq_iff {a b η ε I : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hdenL : 1 + 1 / a + 1 / b ≠ 0) (hdenM : 1 - 1 / a - 1 / b ≠ 0) :
    (dkEqXLeft a b I = -1 ∧ dkEqXMid a b I = -1) ↔
      I = 1 - 1 / a - 1 / b ∧
        dkVec a b η ε I (WithLp.toLp 2 ![-1, -1 / a, -1 / b]) = 0 := by
  constructor
  · rintro ⟨hxL, _⟩
    rw [dkEqXLeft, div_eq_iff hdenL] at hxL
    have hI : I = 1 - 1 / a - 1 / b := by
      linarith [show -1 * (1 + 1 / a + 1 / b) = -1 - 1 / a - 1 / b by ring]
    refine ⟨hI, ?_⟩
    ext i; fin_cases i
    · change dkNullcline (-1) - (-1 / a) - (-1 / b) + I = 0
      rw [dkNullcline_of_le_neg_one (le_rfl : (-1 : ℝ) ≤ -1), hI]; ring
    · simp [dkVec_apply_one, mul_div_cancel₀ _ ha]
    · simp [dkVec_apply_two, mul_div_cancel₀ _ hb]
  · rintro ⟨hI, _⟩
    refine ⟨?_, ?_⟩
    · rw [dkEqXLeft, hI, div_eq_iff hdenL]; ring
    · rw [dkEqXMid, hI, div_eq_iff hdenM]; ring

/-- Non-vacuity realization of Lemma 7 along proved real slow
eigenvalue branches `λ_L(ε) → 0` and `λ_M(ε) → 0` for `∀ᶠ ε in 𝓝[≠] 0`. -/
theorem exists_dk_connection_slow_branches {a b η I : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hη : η ≠ 0)
    (ha_neg : 1 + a ≠ 0) (ha_pos : 1 - a ≠ 0)
    (hdenL : 1 + 1 / a + 1 / b ≠ 0) (hdenM : 1 - 1 / a - 1 / b ≠ 0) :
    ∃ lamL lamM : ℝ → ℝ,
      Tendsto lamL (𝓝 0) (𝓝 0) ∧ Tendsto lamM (𝓝 0) (𝓝 0) ∧
      ∀ᶠ ε in 𝓝[≠] 0,
        dkCharPoly (-1) a b η ε (lamL ε) = 0 ∧
          dkCharPoly 1 a b η ε (lamM ε) = 0 ∧
          ((∃ tauL tauM : ℝ,
            dkSlowCurve (dkEqL a b I) a b η ε (lamL ε) tauL =
              dkSlowCurve (dkEqM a b I) a b η ε (lamM ε) tauM ∧
            (dkSlowCurve (dkEqL a b I) a b η ε (lamL ε) tauL) 0 = -1 ∧
            (dkSlowCurve (dkEqL a b I) a b η ε (lamL ε) tauL) 0 ≤ -1 ∧
            (dkSlowCurve (dkEqM a b I) a b η ε (lamM ε) tauM) 0 ∈ Icc (-1) 1) ↔
            dkEqXLeft a b I = -1 ∧ dkEqXMid a b I = -1) := by
  obtain ⟨lamL, lamM, hroots, hL_lim, hM_lim⟩ :=
    exists_dk_slow_eigenvalue_branches hη ha_neg ha_pos
  have hηa_ne : η * a ≠ 0 := mul_ne_zero hη ha
  have hεb_lim : Tendsto (fun ε : ℝ ↦ ε * b) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id.mul_const b : Tendsto (fun ε : ℝ ↦ ε * b) (𝓝 0) (𝓝 (0 * b)))
  have hηa_εb : ∀ᶠ ε : ℝ in 𝓝 0, η * a ≠ ε * b := by
    have hne : ∀ᶠ ε : ℝ in 𝓝 0, ε * b ≠ η * a := hεb_lim.eventually_ne hηa_ne.symm
    filter_upwards [hne] with ε hε using hε.symm
  have hroots' : ∀ᶠ ε : ℝ in 𝓝[≠] 0,
      dkCharPoly (-1) a b η ε (lamL ε) = 0 ∧ dkCharPoly 1 a b η ε (lamM ε) = 0 :=
    hroots.filter_mono nhdsWithin_le_nhds
  have hηa_εb' : ∀ᶠ ε : ℝ in 𝓝[≠] 0, η * a ≠ ε * b :=
    hηa_εb.filter_mono nhdsWithin_le_nhds
  refine ⟨lamL, lamM, hL_lim, hM_lim, ?_⟩
  filter_upwards [eventually_mem_nhdsWithin, hroots', hηa_εb'] with ε hε hr hsep
  exact ⟨hr.1, hr.2, lemma_dk_connection ha hb hη hε hsep hdenL hdenM hr.1 hr.2⟩

end ConnectionLemma

end Papers.arxiv_2111_12416
