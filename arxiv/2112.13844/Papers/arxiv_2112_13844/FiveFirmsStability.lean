module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoliang Li, "Stability analysis of
   heterogeneous oligopoly games of increasing players with quadratic costs", arXiv:2112.13844
   (v1), https://arxiv.org/abs/2112.13844. Original paper copyright (c) 2021 Xiaoliang Li,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Papers.arxiv_2112_13844.FiveFirms
public import Papers.arxiv_2112_13844.FourFirmsStability
public import PaperLib.Algebra.Polynomial.SchurCohn
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Five-Firm Heterogeneous Oligopoly Game (Model GBALR): Schur–Cohn Stability and Counterexample

This module completes the local stability analysis of Section 5 (`Game of Five Firms`, Model
$T_{GBALR}$) of Xiaoliang Li, *Stability analysis of heterogeneous oligopoly games of increasing
players with quadratic costs*, `arXiv:2112.13844v1`.

## Main declarations

- `cdGBALR1`–`cdGBALR6`: the six Schur–Cohn quantities (`main.tex` lines 808–826).
- `charpoly_jacobianGBALRPaperEq`, `isSchurStable_jacobianGBALRPaperEq_iff`,
  `cdGBALRPaper_iff_bound`, `table3_sample_points`: characteristic polynomial and Schur–Cohn
  analysis of the displayed Jacobian `jacobianGBALRPaperEq`, equivalence with
  $k\sqrt{c} < 10172\sqrt{2}/5737$, and verification of all 12 sample points in Table 3.
- `charpoly_jacobianGBALREq`, `isSchurStable_jacobianGBALREq_iff`,
  `isDiscreteAttractingPt_mapGBALR4_eqGBALR2_iff`: characteristic polynomial and sharp necessary
  and sufficient Schur–Cohn criterion for the true 4D Jacobian `jacobianGBALREq`.
- `not_isDiscreteLyapunovStable_mapGBALR4_eqGBALR2_of_gt`,
  `not_isDiscreteLyapunovStable_mapGBALR5_eqGBALR2_5_of_gt`,
  `gbalr_paper_bound_counterexample`, `not_section5_paper_bound`: instability above the true
  threshold and concrete counterexample at $(88/25, 1, 1/2)$ refuting the paper's Section 5 bound.
- `jacobianGBALR5Eq`, `hasFDerivAt_mapGBALR5_eqGBALR2_5`, `charpoly_jacobianGBALR5Eq`,
  `isDiscreteAttractingPt_mapGBALR5_iff`: 5D Jacobian at `eqGBALR2_5 c`, characteristic
  polynomial factorization $X \cdot \chi(J_4)$, and 5D $\leftrightarrow$ 4D attractivity.
- `fiveFirms_equilibrium_stability`: unified 5D and 4D uniqueness and local stability/instability
  dichotomy at $E_{GBALR}^2$.
- `gbal_threshold_lt_gbalr_threshold`, `stability_region_GBALR_strictly_larger_than_GBAL`,
  `stability_regions_nested_chain`: strict threshold dominance of Model GBALR over Model GBAL,
  strict enlargement of the stability region with witness `(9/4, 1/2, 1)`, and the full nested
  chain $T_{GB} \subsetneq T_{GBA} \subsetneq T_{GBAL} \subsetneq T_{GBALR}$.

## Source correspondence

- `main.tex` lines 788–841, 858–923 (`\eqref{eq:inequality-6-5firm}`,
  Section 5 Proposition, Table 3 ).
- `main.tex` lines 845–854 (Section 5 comparison Proposition) and
  lines 930–935: `gbal_threshold_lt_gbalr_threshold`,
  `stability_region_GBALR_strictly_larger_than_GBAL`, `stability_regions_nested_chain`.
-/

public section

open Polynomial
open scoped Topology Matrix

namespace Papers.arxiv_2112_13844

/-! ### Schur–Cohn Quantities $CD_{GBALR}^1$–$CD_{GBALR}^6$ and Table 3 -/

/-- First Schur–Cohn stability quantity $CD_{GBALR}^1$ (`main.tex` line 808). -/
@[expose] noncomputable def cdGBALR1 (k l c : ℝ) : ℝ := k * l * Real.sqrt (25 * c / 2)

/-- Definitional unfolding of `cdGBALR1`. -/
theorem cdGBALR1_def : cdGBALR1 = fun k l c ↦ k * l * Real.sqrt (25 * c / 2) := rfl

@[simp] theorem cdGBALR1_apply (k l c : ℝ) : cdGBALR1 k l c = k * l * Real.sqrt (25 * c / 2) := rfl

/-- Second Schur–Cohn stability quantity $CD_{GBALR}^2$ (`main.tex` line 810). -/
@[expose] noncomputable def cdGBALR2 (k l c : ℝ) : ℝ :=
  (25 * l - 56) * (5737 * k * Real.sqrt (25 * c / 2) - 50860)

/-- Definitional unfolding of `cdGBALR2`. -/
theorem cdGBALR2_def :
    cdGBALR2 = fun k l c ↦ (25 * l - 56) * (5737 * k * Real.sqrt (25 * c / 2) - 50860) := rfl

@[simp] theorem cdGBALR2_apply (k l c : ℝ) :
    cdGBALR2 k l c = (25 * l - 56) * (5737 * k * Real.sqrt (25 * c / 2) - 50860) := rfl

/-- Third Schur–Cohn stability quantity $CD_{GBALR}^3$ (`main.tex` lines 812–818). -/
@[expose] noncomputable def cdGBALR3 (k l c : ℝ) : ℝ :=
  (3934321875 * k ^ 3 * l ^ 3 - 104905111500 * k ^ 3 * l ^ 2 + 1172129631120 * k ^ 3 * l -
      1186719653952 * k ^ 3) * (Real.sqrt (25 * c / 2)) ^ 3 +
    (-439562531250 * k ^ 2 * l ^ 3 + 19054516460000 * k ^ 2 * l ^ 2 -
      144796527937600 * k ^ 2 * l + 134072666053760 * k ^ 2) * (Real.sqrt (25 * c / 2)) ^ 2 +
    (19706242500000 * k * l ^ 3 - 579386747450000 * k * l ^ 2 - 1721529608680000 * k * l +
      3133067852544000 * k) * Real.sqrt (25 * c / 2) - 113004562500000 * l ^ 3 +
    1975821995000000 * l ^ 2 + 12875890524000000 * l - 37485773024000000

/-- Definitional unfolding of `cdGBALR3`. -/
theorem cdGBALR3_def :
    cdGBALR3 = fun k l c ↦
      (3934321875 * k ^ 3 * l ^ 3 - 104905111500 * k ^ 3 * l ^ 2 + 1172129631120 * k ^ 3 * l -
          1186719653952 * k ^ 3) * (Real.sqrt (25 * c / 2)) ^ 3 +
        (-439562531250 * k ^ 2 * l ^ 3 + 19054516460000 * k ^ 2 * l ^ 2 -
          144796527937600 * k ^ 2 * l + 134072666053760 * k ^ 2) * (Real.sqrt (25 * c / 2)) ^ 2 +
        (19706242500000 * k * l ^ 3 - 579386747450000 * k * l ^ 2 - 1721529608680000 * k * l +
          3133067852544000 * k) * Real.sqrt (25 * c / 2) - 113004562500000 * l ^ 3 +
        1975821995000000 * l ^ 2 + 12875890524000000 * l - 37485773024000000 := rfl

@[simp] theorem cdGBALR3_apply (k l c : ℝ) :
    cdGBALR3 k l c =
      (3934321875 * k ^ 3 * l ^ 3 - 104905111500 * k ^ 3 * l ^ 2 + 1172129631120 * k ^ 3 * l -
          1186719653952 * k ^ 3) * (Real.sqrt (25 * c / 2)) ^ 3 +
        (-439562531250 * k ^ 2 * l ^ 3 + 19054516460000 * k ^ 2 * l ^ 2 -
          144796527937600 * k ^ 2 * l + 134072666053760 * k ^ 2) * (Real.sqrt (25 * c / 2)) ^ 2 +
        (19706242500000 * k * l ^ 3 - 579386747450000 * k * l ^ 2 - 1721529608680000 * k * l +
          3133067852544000 * k) * Real.sqrt (25 * c / 2) - 113004562500000 * l ^ 3 +
        1975821995000000 * l ^ 2 + 12875890524000000 * l - 37485773024000000 := rfl

/-- Fourth Schur–Cohn stability quantity $CD_{GBALR}^4$ (`main.tex` lines 819–822). -/
@[expose] noncomputable def cdGBALR4 (k l c : ℝ) : ℝ :=
  (9423 * k ^ 2 * (Real.sqrt (25 * c / 2)) ^ 2 - 981050 * k * Real.sqrt (25 * c / 2) - 33575000) *
    ((3375 * k * l ^ 3 - 89180 * k * l ^ 2 - 629552 * k * l + 812224 * k) *
        Real.sqrt (25 * c / 2) - 22500 * l ^ 3 + 343000 * l ^ 2 + 3332000 * l)

/-- Definitional unfolding of `cdGBALR4`. -/
theorem cdGBALR4_def :
    cdGBALR4 = fun k l c ↦
      (9423 * k ^ 2 * (Real.sqrt (25 * c / 2)) ^ 2 -
          981050 * k * Real.sqrt (25 * c / 2) - 33575000) *
        ((3375 * k * l ^ 3 - 89180 * k * l ^ 2 - 629552 * k * l + 812224 * k) *
            Real.sqrt (25 * c / 2) - 22500 * l ^ 3 + 343000 * l ^ 2 + 3332000 * l) := rfl

@[simp] theorem cdGBALR4_apply (k l c : ℝ) :
    cdGBALR4 k l c =
      (9423 * k ^ 2 * (Real.sqrt (25 * c / 2)) ^ 2 -
          981050 * k * Real.sqrt (25 * c / 2) - 33575000) *
        ((3375 * k * l ^ 3 - 89180 * k * l ^ 2 - 629552 * k * l + 812224 * k) *
            Real.sqrt (25 * c / 2) - 22500 * l ^ 3 + 343000 * l ^ 2 + 3332000 * l) := rfl

/-- Fifth Schur–Cohn stability quantity $CD_{GBALR}^5$ (`main.tex` line 824). -/
@[expose] noncomputable def cdGBALR5 (k l c : ℝ) : ℝ :=
  (225 * k * l - 252 * k) * Real.sqrt (25 * c / 2) - 1500 * l - 217840

/-- Definitional unfolding of `cdGBALR5`. -/
theorem cdGBALR5_def :
    cdGBALR5 = fun k l c ↦ (225 * k * l - 252 * k) * Real.sqrt (25 * c / 2) - 1500 * l - 217840 :=
  rfl

@[simp] theorem cdGBALR5_apply (k l c : ℝ) :
    cdGBALR5 k l c = (225 * k * l - 252 * k) * Real.sqrt (25 * c / 2) - 1500 * l - 217840 := rfl

/-- Sixth Schur–Cohn stability quantity $CD_{GBALR}^6$ (`main.tex` line 826). -/
@[expose] noncomputable def cdGBALR6 (k l c : ℝ) : ℝ :=
  (225 * k * l - 252 * k) * Real.sqrt (25 * c / 2) - 1500 * l + 221200

/-- Definitional unfolding of `cdGBALR6`. -/
theorem cdGBALR6_def :
    cdGBALR6 = fun k l c ↦ (225 * k * l - 252 * k) * Real.sqrt (25 * c / 2) - 1500 * l + 221200 :=
  rfl

@[simp] theorem cdGBALR6_apply (k l c : ℝ) :
    cdGBALR6 k l c = (225 * k * l - 252 * k) * Real.sqrt (25 * c / 2) - 1500 * l + 221200 := rfl

private theorem charpoly_fin4_of_entries
    {a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 a3 a2 a1 a0 : ℝ}
    (h3 : -(a00 + a11 + a22 + a33) = a3)
    (h2 : (a00 * a11 - a01 * a10) + (a00 * a22 - a02 * a20) + (a00 * a33 - a03 * a30) +
      (a11 * a22 - a12 * a21) + (a11 * a33 - a13 * a31) + (a22 * a33 - a23 * a32) = a2)
    (h1 : -((a11 * (a22 * a33 - a23 * a32) - a12 * (a21 * a33 - a23 * a31) +
        a13 * (a21 * a32 - a22 * a31)) +
      (a00 * (a22 * a33 - a23 * a32) - a02 * (a20 * a33 - a23 * a30) +
        a03 * (a20 * a32 - a22 * a30)) +
      (a00 * (a11 * a33 - a13 * a31) - a01 * (a10 * a33 - a13 * a30) +
        a03 * (a10 * a31 - a11 * a30)) +
      (a00 * (a11 * a22 - a12 * a21) - a01 * (a10 * a22 - a12 * a20) +
        a02 * (a10 * a21 - a11 * a20))) = a1)
    (h0 : Matrix.det
      !![a00, a01, a02, a03; a10, a11, a12, a13; a20, a21, a22, a23; a30, a31, a32, a33] = a0) :
    Matrix.charpoly
      !![a00, a01, a02, a03; a10, a11, a12, a13; a20, a21, a22, a23; a30, a31, a32, a33] =
      X ^ 4 + C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0 := by
  rw [← h3, ← h2, ← h1, ← h0, Matrix.charpoly, Matrix.det_succ_row_zero,
    Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_four]
  dsimp [Matrix.charmatrix, Matrix.diagonal]
  simp [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
  ring

private lemma coeff_quartic_poly (a3 a2 a1 a0 : ℝ) :
    let p : ℝ[X] := X ^ 4 + C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0
    p.coeff 3 = a3 ∧ p.coeff 2 = a2 ∧ p.coeff 1 = a1 ∧ p.coeff 0 = a0 := by
  dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [coeff_X_pow, coeff_X, coeff_C]

private lemma sqrt_25_div_2_eq {c : ℝ} (hc : 0 ≤ c) :
    Real.sqrt (25 * c / 2) = 5 * Real.sqrt (2 * c) / 2 := by
  have hsq : (Real.sqrt (25 * c / 2)) ^ 2 = (5 * Real.sqrt (2 * c) / 2) ^ 2 := by
    rw [Real.sq_sqrt (by positivity), div_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq

/-- Explicit characteristic polynomial of the paper's displayed Jacobian `jacobianGBALRPaperEq`. -/
theorem charpoly_jacobianGBALRPaperEq (k l c : ℝ) :
    (jacobianGBALRPaperEq k l c).charpoly =
      let u : ℝ := k * Real.sqrt (2 * c)
      X ^ 4 + C (-4913 / 2352 + 25 * l / 28 + 31 * u / 56) * X ^ 3 +
        C (172 / 147 - 64025 * l / 65856 - 1441 * u / 2352 + 775 * u * l / 1568) * X ^ 2 +
        C (-173 / 2352 + 4775 * l / 65856 + 529 * u / 9408 - 3475 * u * l / 65856) * X +
        C (-3 / 392 + 75 * l / 10976 + 9 * u / 3136 - 225 * u * l / 87808) := by
  have hJ : jacobianGBALRPaperEq k l c =
      let u : ℝ := k * Real.sqrt (2 * c)
      !![1 - 31 * u / 56, -3 * u / 56, -3 * u / 56, -3 * u / 56;
         -75 / 784, 9 / 784, -75 / 784, -75 / 784; 0, 0, 1 - 25 * l / 28, 0;
         -5 / 56, -5 / 56, -5 / 56, 13 / 168] := by
    ext i j; rw [jacobianGBALRPaperEq_def]; fin_cases i <;> fin_cases j <;> simp <;> ring
  rw [hJ]; dsimp only
  apply charpoly_fin4_of_entries (by ring) (by ring) (by ring)
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]; ring

/-- Equivalence between Schur stability of the paper's displayed Jacobian `jacobianGBALRPaperEq`
and the six Schur–Cohn inequalities `cdGBALR1 > 0 ∧ cdGBALR2 > 0 ∧ cdGBALR3 < 0 ∧ cdGBALR4 < 0 ∧
cdGBALR5 < 0 ∧ cdGBALR6 > 0` (`\eqref{eq:inequality-6-5firm}`). -/
theorem isSchurStable_jacobianGBALRPaperEq_iff {k l c : ℝ} (hc : 0 ≤ c) :
    (jacobianGBALRPaperEq k l c).IsSchurStable ↔
      cdGBALR1 k l c > 0 ∧ cdGBALR2 k l c > 0 ∧ cdGBALR3 k l c < 0 ∧
      cdGBALR4 k l c < 0 ∧ cdGBALR5 k l c < 0 ∧ cdGBALR6 k l c > 0 := by
  rw [Matrix.isSchurStable_fin4_iff_charpoly, charpoly_jacobianGBALRPaperEq]
  dsimp only
  obtain ⟨hc3, hc2, hc1, hc0⟩ := coeff_quartic_poly _ _ _ _
  rw [hc3, hc2, hc1, hc0]
  have hsqrt : Real.sqrt (25 * c / 2) = 5 * Real.sqrt (2 * c) / 2 := sqrt_25_div_2_eq hc
  set u : ℝ := k * Real.sqrt (2 * c)
  set a3 : ℝ := -4913 / 2352 + 25 * l / 28 + 31 * u / 56
  set a2 : ℝ := 172 / 147 - 64025 * l / 65856 - 1441 * u / 2352 + 775 * u * l / 1568
  set a1 : ℝ := -173 / 2352 + 4775 * l / 65856 + 529 * u / 9408 - 3475 * u * l / 65856
  set a0 : ℝ := -3 / 392 + 75 * l / 10976 + 9 * u / 3136 - 225 * u * l / 87808
  have hid1 : 1 + a3 + a2 + a1 + a0 = (23125 / 131712) * cdGBALR1 k l c := by
    dsimp [a3, a2, a1, a0, u, cdGBALR1]; rw [hsqrt]; ring
  have hid2 : 1 - a3 + a2 - a1 + a0 = (1 / 658560) * cdGBALR2 k l c := by
    dsimp [a3, a2, a1, a0, u, cdGBALR2]; rw [hsqrt]; ring
  have hid3 : -a0 ^ 3 - a0 ^ 2 * a2 + a0 * a1 * a3 + a0 * a3 ^ 2 - a0 ^ 2 - a1 ^ 2 - a1 * a3 +
      a0 + a2 + 1 = -(1 / 19041220716134400) * cdGBALR3 k l c := by
    dsimp [a3, a2, a1, a0, u, cdGBALR3]; rw [hsqrt]; ring
  have hid4 : a0 ^ 3 - a0 ^ 2 * a2 + a0 * a1 * a3 - a0 * a3 ^ 2 - a0 ^ 2 + 2 * a0 * a2 - a1 ^ 2 +
      a1 * a3 - a0 - a2 + 1 = -(5 / 761648828645376) * cdGBALR4 k l c := by
    dsimp [a3, a2, a1, a0, u, cdGBALR4]; rw [hsqrt]; ring
  have hid5 : 1 + a0 = -(1 / 219520) * cdGBALR5 k l c := by
    dsimp [a0, u, cdGBALR5]; rw [hsqrt]; ring
  have hid6 : 1 - a0 = (1 / 219520) * cdGBALR6 k l c := by
    dsimp [a0, u, cdGBALR6]; rw [hsqrt]; ring
  rw [hid1, hid2, hid3, hid4, hid5, hid6]
  exact ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦
      ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩,
    fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦
      ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩⟩

private lemma v_lt_bound_of_cdGBALR2_pos {k l c : ℝ} (hl1 : l ≤ 1)
    (h2 : cdGBALR2 k l c > 0) : k * Real.sqrt (25 * c / 2) < 50860 / 5737 := by
  have hfac_neg : 25 * l - 56 < 0 := by linarith
  dsimp [cdGBALR2] at h2
  have hmul : 5737 * k * Real.sqrt (25 * c / 2) - 50860 < 0 :=
    (mul_pos_iff.mp h2).resolve_left (fun h ↦ by linarith [h.1]) |>.2
  linarith

private lemma cdGBALR3_neg_of_cdGBALR2_pos {k l c : ℝ} (hk : 0 < k) (hl : 0 < l) (hl1 : l ≤ 1)
    (h2 : cdGBALR2 k l c > 0) : cdGBALR3 k l c < 0 := by
  set vmax : ℝ := 50860 / 5737
  set v : ℝ := k * Real.sqrt (25 * c / 2)
  have hv_nonneg : 0 ≤ v := mul_nonneg hk.le (Real.sqrt_nonneg _)
  have hv_lt : v < vmax := v_lt_bound_of_cdGBALR2_pos hl1 h2
  have hv_lt9 : v < 9 := lt_trans hv_lt (by dsimp [vmax]; norm_num)
  have hvmax_nonneg : 0 ≤ vmax := by dsimp [vmax]; norm_num
  have hvmax_lt9 : vmax < 9 := by dsimp [vmax]; norm_num
  have hl2 : l ^ 2 ≤ l := by nlinarith
  have hl3 : l ^ 3 ≤ l ^ 2 := by nlinarith
  set P3 : ℝ := 3934321875 * l ^ 3 - 104905111500 * l ^ 2 + 1172129631120 * l - 1186719653952
  set P2 : ℝ := -439562531250 * l ^ 3 + 19054516460000 * l ^ 2 -
    144796527937600 * l + 134072666053760
  set P1 : ℝ := 19706242500000 * l ^ 3 - 579386747450000 * l ^ 2 -
    1721529608680000 * l + 3133067852544000
  set P0 : ℝ := -113004562500000 * l ^ 3 + 1975821995000000 * l ^ 2 +
    12875890524000000 * l - 37485773024000000
  have hcd3 : cdGBALR3 k l c = P3 * v ^ 3 + P2 * v ^ 2 + P1 * v + P0 := by
    dsimp [cdGBALR3, v, P3, P2, P1, P0]; ring
  rw [hcd3]
  have hP3_low : -1291624765452 ≤ P3 := by dsimp [P3]; nlinarith
  have hP2_low : -439562531250 ≤ P2 := by dsimp [P2]; nlinarith
  have hP1_low : 832151496414000 ≤ P1 := by dsimp [P1]; nlinarith
  have hmono : P3 * v ^ 3 + P2 * v ^ 2 + P1 * v + P0 <
      P3 * vmax ^ 3 + P2 * vmax ^ 2 + P1 * vmax + P0 := by
    have hdiff : (P3 * vmax ^ 3 + P2 * vmax ^ 2 + P1 * vmax + P0) -
        (P3 * v ^ 3 + P2 * v ^ 2 + P1 * v + P0) =
        (vmax - v) * (P3 * (vmax ^ 2 + vmax * v + v ^ 2) + P2 * (vmax + v) + P1) := by ring
    have hsq_b : vmax ^ 2 + vmax * v + v ^ 2 ≤ 243 := by nlinarith
    have hlin_b : vmax + v ≤ 18 := by linarith
    have h3 : -1291624765452 * 243 ≤ P3 * (vmax ^ 2 + vmax * v + v ^ 2) := by nlinarith
    have h2' : -439562531250 * 18 ≤ P2 * (vmax + v) := by nlinarith
    have hprod_pos :
        0 < (vmax - v) * (P3 * (vmax ^ 2 + vmax * v + v ^ 2) + P2 * (vmax + v) + P1) :=
      mul_pos (sub_pos.mpr hv_lt) (by linarith)
    linarith
  have hvmax_neg : P3 * vmax ^ 3 + P2 * vmax ^ 2 + P1 * vmax + P0 < 0 := by
    have hexp : 5737 ^ 3 * (P3 * vmax ^ 3 + P2 * vmax ^ 2 + P1 * vmax + P0) =
        l * (-2445107215840080050000000000 - 327822159963017912500000000 * l +
          5644135116390375000000000 * l ^ 2) := by
      dsimp [P3, P2, P1, P0, vmax]; ring
    have hprod_neg : 5737 ^ 3 * (P3 * vmax ^ 3 + P2 * vmax ^ 2 + P1 * vmax + P0) < 0 := by
      rw [hexp]; exact mul_neg_of_pos_of_neg hl (by nlinarith [sq_nonneg l])
    linarith
  linarith

/-- Equivalence between the six Schur–Cohn inequalities of `jacobianGBALRPaperEq` and the paper's
claimed bound $k\sqrt{c} < \frac{10172\sqrt{2}}{5737}$ for `k > 0`, `0 < l ≤ 1`, and `c > 0`. -/
theorem cdGBALRPaper_iff_bound {k l c : ℝ} (hk : 0 < k) (hl : 0 < l) (hl1 : l ≤ 1)
    (hc : 0 < c) :
    (cdGBALR1 k l c > 0 ∧ cdGBALR2 k l c > 0 ∧ cdGBALR3 k l c < 0 ∧
      cdGBALR4 k l c < 0 ∧ cdGBALR5 k l c < 0 ∧ cdGBALR6 k l c > 0) ↔
      k * Real.sqrt c < 10172 * Real.sqrt 2 / 5737 := by
  have hsqrt : Real.sqrt (25 * c / 2) = 5 * Real.sqrt 2 * Real.sqrt c / 2 := by
    have hsq : (Real.sqrt (25 * c / 2)) ^ 2 = (5 * Real.sqrt 2 * Real.sqrt c / 2) ^ 2 := by
      rw [Real.sq_sqrt (by positivity), div_pow, mul_pow, mul_pow,
        Real.sq_sqrt (by norm_num), Real.sq_sqrt hc.le]; ring
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
  have h2_iff : cdGBALR2 k l c > 0 ↔ k * Real.sqrt c < 10172 * Real.sqrt 2 / 5737 := by
    have hfac_neg : 25 * l - 56 < 0 := by linarith
    have hid : cdGBALR2 k l c = (25 * l - 56) * (5 * Real.sqrt 2 / 2) *
        (5737 * (k * Real.sqrt c) - 10172 * Real.sqrt 2) := by
      dsimp [cdGBALR2]; rw [hsqrt]
      linear_combination (25430 * (25 * l - 56)) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    rw [hid]
    have hpre_neg : (25 * l - 56) * (5 * Real.sqrt 2 / 2) < 0 :=
      mul_neg_of_neg_of_pos hfac_neg (by positivity)
    refine ⟨fun hpos ↦ ?_, fun hlt ↦ mul_pos_of_neg_of_neg hpre_neg (by linarith)⟩
    have hsub := (mul_pos_iff.mp hpos).resolve_left (fun h ↦ by linarith [h.1]) |>.2
    linarith
  constructor
  · rintro ⟨-, h2, -, -, -, -⟩; exact h2_iff.mp h2
  · intro hlt
    have h2 : cdGBALR2 k l c > 0 := h2_iff.mpr hlt
    set v : ℝ := k * Real.sqrt (25 * c / 2)
    have hv_pos : 0 < v := by dsimp [v]; positivity
    have hv_lt9 : v < 9 := lt_trans (v_lt_bound_of_cdGBALR2_pos hl1 h2) (by norm_num)
    have hl2 : l ^ 2 ≤ l := by nlinarith
    have hl3 : l ^ 3 ≤ l ^ 2 := by nlinarith
    refine ⟨by dsimp [cdGBALR1]; positivity, h2, cdGBALR3_neg_of_cdGBALR2_pos hk hl hl1 h2,
      ?_, by dsimp [cdGBALR5]; nlinarith, by dsimp [cdGBALR6]; nlinarith⟩
    have hcd4 : cdGBALR4 k l c = (9423 * v ^ 2 - 981050 * v - 33575000) *
        ((3375 * l ^ 3 - 89180 * l ^ 2 - 629552 * l + 812224) * v -
          22500 * l ^ 3 + 343000 * l ^ 2 + 3332000 * l) := by dsimp [cdGBALR4, v]; ring
    rw [hcd4]
    have hf1 : 9423 * v ^ 2 - 981050 * v - 33575000 < 0 := by nlinarith
    have hcoeff : 0 < 3375 * l ^ 3 - 89180 * l ^ 2 - 629552 * l + 812224 := by nlinarith
    have hf2 : 0 < (3375 * l ^ 3 - 89180 * l ^ 2 - 629552 * l + 812224) * v -
        22500 * l ^ 3 + 343000 * l ^ 2 + 3332000 * l := by nlinarith [mul_pos hcoeff hv_pos]
    exact mul_neg_of_neg_of_pos hf1 hf2

/-- Truth-table verification of the six Schur–Cohn stability inequalities
`(cdGBALR1 > 0, cdGBALR2 > 0, cdGBALR3 < 0, cdGBALR4 < 0, cdGBALR5 < 0, cdGBALR6 > 0)` at all 12
sample points in Table 3 (`main.tex` lines 858–923; correcting row
10's printed `false` for $CD_{GBALR}^5 < 0$ to `true`, since
$CD_{GBALR}^5 = -29260141775/131072 < 0$). -/
theorem table3_sample_points :
    let cond (k l c : ℝ) : Prop :=
      (cdGBALR1 k l c > 0 ↔ True) ∧
      (cdGBALR2 k l c > 0 ↔ (k = 453 / 256)) ∧
      (cdGBALR3 k l c < 0 ↔ (k ≠ 7183 / 256 ∧ k ≠ 225 / 8)) ∧
      (cdGBALR4 k l c < 0 ↔
        (k ≠ 10587 / 32 ∧ k ≠ 9755 / 16 ∧ k ≠ 91267 / 64 ∧ k ≠ 89603 / 32)) ∧
      (cdGBALR5 k l c < 0 ↔ True) ∧
      (cdGBALR6 k l c > 0 ↔ (k ≠ 9755 / 16 ∧ k ≠ 89603 / 32))
    cond (453 / 256) (61 / 128) (1 / 2) ∧ cond (1007 / 256) (61 / 128) (1 / 2) ∧
    cond (7183 / 256) (61 / 128) (1 / 2) ∧ cond (6675 / 128) (61 / 128) (1 / 2) ∧
    cond (10587 / 32) (61 / 128) (1 / 2) ∧ cond (9755 / 16) (61 / 128) (1 / 2) ∧
    cond (453 / 256) (251 / 256) (1 / 2) ∧ cond (1567 / 256) (251 / 256) (1 / 2) ∧
    cond (225 / 8) (251 / 256) (1 / 2) ∧ cond (12807 / 256) (251 / 256) (1 / 2) ∧
    cond (91267 / 64) (251 / 256) (1 / 2) ∧ cond (89603 / 32) (251 / 256) (1 / 2) := by
  have hsq : Real.sqrt (25 * (1 / 2 : ℝ) / 2) = 5 / 2 := by
    rw [show (25 * (1 / 2 : ℝ) / 2) = (5 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  dsimp only [cdGBALR1, cdGBALR2, cdGBALR3, cdGBALR4, cdGBALR5, cdGBALR6]
  rw [hsq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-! ### True 4D Jacobian Characteristic Polynomial and Sharp Schur–Cohn Criterion -/

/-- Explicit characteristic polynomial of the true Jacobian `jacobianGBALREq k l c`. -/
theorem charpoly_jacobianGBALREq (k l c : ℝ) :
    (jacobianGBALREq k l c).charpoly =
      let u : ℝ := k * Real.sqrt (2 * c)
      X ^ 4 + C (-4913 / 2352 + 775 * l / 784 + 31 * u / 56) * X ^ 3 +
        C (172 / 147 - 36025 * l / 32928 - 1441 * u / 2352 + 425 * u * l / 784) * X ^ 2 +
        C (-173 / 2352 + 13225 * l / 131712 + 529 * u / 9408 - 8675 * u * l / 131712) * X +
        C (-3 / 392 + 225 * l / 43904 + 9 * u / 3136 - 75 * u * l / 43904) := by
  have hJ : jacobianGBALREq k l c =
      let u : ℝ := k * Real.sqrt (2 * c)
      !![1 - 31 * u / 56, -3 * u / 56, -3 * u / 56, -3 * u / 56;
         -75 / 784, 9 / 784, -75 / 784, -75 / 784;
         -75 * l / 784, -75 * l / 784, 1 - 775 * l / 784, -75 * l / 784;
         -5 / 56, -5 / 56, -5 / 56, 13 / 168] := by
    ext i j; rw [jacobianGBALREq_def]; fin_cases i <;> fin_cases j <;> simp <;> ring
  rw [hJ]; dsimp only
  apply charpoly_fin4_of_entries (by ring) (by ring) (by ring)
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]; ring

private lemma true_dp_pos_of_bound {l u : ℝ} (hl : 0 < l) (hl1 : l ≤ 1)
    (hu_pos : 0 < u) (hu_lt : u < (284816 - 143425 * l) / (80318 - 39925 * l)) :
    0 < (741699783720 - 526851366300 * l + 52829358750 * l ^ 2 - 1201078125 * l ^ 3) * u ^ 3 +
      (-33518166513440 + 41159028864100 * l - 5380208067500 * l ^ 2 +
        94338140625 * l ^ 3) * u ^ 2 +
      (-313306785254400 + 172961679604000 * l + 73498265828750 * l ^ 2 -
        1680010734375 * l ^ 3) * u +
      (1499430920960000 - 559476402240000 * l - 106881908525000 * l ^ 2 +
        4223418046875 * l ^ 3) := by
  have hl2 : l ^ 2 ≤ l := by nlinarith
  have hl3 : l ^ 3 ≤ l ^ 2 := by nlinarith
  have hl4 : l ^ 4 ≤ l ^ 3 := by nlinarith
  set N : ℝ := 284816 - 143425 * l
  set D : ℝ := 80318 - 39925 * l
  have hD_pos : 0 < D := by dsimp [D]; linarith
  set umax : ℝ := N / D
  have humax_pos : 0 < umax := div_pos (by dsimp [N]; linarith) hD_pos
  have humax_lt : umax < 71 / 20 := by rw [div_lt_iff₀ hD_pos]; dsimp [D, N]; linarith
  have hu_lt_71 : u < 71 / 20 := lt_trans hu_lt humax_lt
  set Q3 : ℝ := 741699783720 - 526851366300 * l + 52829358750 * l ^ 2 - 1201078125 * l ^ 3
  set Q2 : ℝ := -33518166513440 + 41159028864100 * l - 5380208067500 * l ^ 2 + 94338140625 * l ^ 3
  set Q1 : ℝ := -313306785254400 + 172961679604000 * l +
    73498265828750 * l ^ 2 - 1680010734375 * l ^ 3
  set Q0 : ℝ := 1499430920960000 - 559476402240000 * l -
    106881908525000 * l ^ 2 + 4223418046875 * l ^ 3
  have hQ3_up : Q3 ≤ 741700985760 := by dsimp [Q3]; nlinarith
  have hmono : Q3 * umax ^ 3 + Q2 * umax ^ 2 + Q1 * umax + Q0 <
      Q3 * u ^ 3 + Q2 * u ^ 2 + Q1 * u + Q0 := by
    have hdiff : (Q3 * u ^ 3 + Q2 * u ^ 2 + Q1 * u + Q0) -
        (Q3 * umax ^ 3 + Q2 * umax ^ 2 + Q1 * umax + Q0) =
        (umax - u) * (-(Q3 * (umax ^ 2 + umax * u + u ^ 2) + Q2 * (umax + u) + Q1)) := by ring
    have hsq_b : umax ^ 2 + umax * u + u ^ 2 ≤ 3 * (71 / 20 : ℝ) ^ 2 := by nlinarith
    have hlin_b : umax + u ≤ 71 / 10 := by linarith
    have h3 : Q3 * (umax ^ 2 + umax * u + u ^ 2) ≤ 741700985760 * (3 * (71 / 20 : ℝ) ^ 2) := by
      nlinarith
    have h21 : Q2 * (umax + u) + Q1 ≤ -49934148006852 := by
      by_cases hQ2 : Q2 ≤ 0
      · have hQ2_mul : Q2 * (umax + u) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hQ2 (by linarith)
        have hQ1_up : Q1 ≤ -66839173069050 := by dsimp [Q1]; nlinarith [pow_pos hl 3]
        linarith
      · push Not at hQ2
        have hQ2_mul : Q2 * (umax + u) ≤ Q2 * (71 / 10) :=
          mul_le_mul_of_nonneg_left hlin_b hQ2.le
        dsimp [Q2, Q1] at hQ2_mul ⊢; nlinarith [pow_pos hl 3]
    have hprod_pos :
        0 < (umax - u) * (-(Q3 * (umax ^ 2 + umax * u + u ^ 2) + Q2 * (umax + u) + Q1)) :=
      mul_pos (sub_pos.mpr hu_lt) (by linarith)
    linarith
  have humax_pos_val : 0 < Q3 * umax ^ 3 + Q2 * umax ^ 2 + Q1 * umax + Q0 := by
    have hD3 : 0 < D ^ 3 := pow_pos hD_pos 3
    have hnum : (Q3 * umax ^ 3 + Q2 * umax ^ 2 + Q1 * umax + Q0) * D ^ 3 =
        Q3 * N ^ 3 + Q2 * N ^ 2 * D + Q1 * N * D ^ 2 + Q0 * D ^ 3 := by
      dsimp [umax]; field_simp [ne_of_gt hD_pos]
    have hpoly : 0 < Q3 * N ^ 3 + Q2 * N ^ 2 * D + Q1 * N * D ^ 2 + Q0 * D ^ 3 := by
      have hexp : Q3 * N ^ 3 + Q2 * N ^ 2 * D + Q1 * N * D ^ 2 + Q0 * D ^ 3 =
          78125000 * l * (284816 - 143425 * l) *
            (13039047269344768 - 10918268810271872 * l + 1161179175629480 * l ^ 2 +
              526514246814500 * l ^ 3 - 3691923159375 * l ^ 4) := by
        dsimp [Q3, Q2, Q1, Q0, N, D]; ring
      rw [hexp]
      have hfac3 : 0 < 13039047269344768 - 10918268810271872 * l + 1161179175629480 * l ^ 2 +
          526514246814500 * l ^ 3 - 3691923159375 * l ^ 4 := by
        have h1 : 2120778459072896 ≤ 13039047269344768 - 10918268810271872 * l := by linarith
        have h2 : 0 ≤ 1161179175629480 * l ^ 2 := by positivity
        have h3 : 0 ≤ 526514246814500 * l ^ 3 - 3691923159375 * l ^ 4 := by
          linarith [pow_nonneg hl.le 3]
        linarith
      exact mul_pos (mul_pos (by positivity) (by linarith)) hfac3
    exact pos_of_mul_pos_left (by rw [hnum]; exact hpoly) hD3.le
  exact lt_trans humax_pos_val hmono

/-- Necessary and sufficient Schur–Cohn stability criterion for the true Jacobian
`jacobianGBALREq k l c` when `k > 0`, `0 < l ≤ 1`, and `c > 0`. -/
theorem isSchurStable_jacobianGBALREq_iff {k l c : ℝ} (hk : 0 < k) (hl : 0 < l) (hl1 : l ≤ 1)
    (hc : 0 < c) :
    (jacobianGBALREq k l c).IsSchurStable ↔
      k * Real.sqrt c < Real.sqrt 2 * (284816 - 143425 * l) / (2 * (80318 - 39925 * l)) := by
  rw [Matrix.isSchurStable_fin4_iff_charpoly, charpoly_jacobianGBALREq]
  dsimp only
  obtain ⟨hc3, hc2, hc1, hc0⟩ := coeff_quartic_poly _ _ _ _
  rw [hc3, hc2, hc1, hc0]
  set u : ℝ := k * Real.sqrt (2 * c)
  have hu_pos : 0 < u := by dsimp [u]; positivity
  set a3 : ℝ := -4913 / 2352 + 775 * l / 784 + 31 * u / 56
  set a2 : ℝ := 172 / 147 - 36025 * l / 32928 - 1441 * u / 2352 + 425 * u * l / 784
  set a1 : ℝ := -173 / 2352 + 13225 * l / 131712 + 529 * u / 9408 - 8675 * u * l / 131712
  set a0 : ℝ := -3 / 392 + 225 * l / 43904 + 9 * u / 3136 - 75 * u * l / 43904
  have hden_pos : 0 < 80318 - 39925 * l := by linarith
  have hu_eq : u = Real.sqrt 2 * (k * Real.sqrt c) := by
    dsimp [u]; rw [Real.sqrt_mul (by norm_num)]; ring
  have hid2 : 1 - a3 + a2 - a1 + a0 =
      ((284816 - 143425 * l) - (80318 - 39925 * l) * u) / 65856 := by dsimp [a3, a2, a1, a0]; ring
  have h2_iff : 1 - a3 + a2 - a1 + a0 > 0 ↔
      k * Real.sqrt c < Real.sqrt 2 * (284816 - 143425 * l) / (2 * (80318 - 39925 * l)) := by
    rw [hid2, gt_iff_lt, div_pos_iff_of_pos_right (by norm_num), sub_pos, hu_eq,
      lt_div_iff₀ (by positivity)]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    constructor <;> intro h
    · have hmul2 : Real.sqrt 2 * ((80318 - 39925 * l) * (Real.sqrt 2 * (k * Real.sqrt c))) <
          Real.sqrt 2 * (284816 - 143425 * l) := mul_lt_mul_of_pos_left h (by positivity)
      linear_combination hmul2 - ((80318 - 39925 * l) * (k * Real.sqrt c)) * h2
    · have hmul2 : Real.sqrt 2 * ((80318 - 39925 * l) * (Real.sqrt 2 * (k * Real.sqrt c))) <
          Real.sqrt 2 * (284816 - 143425 * l) := by
        linear_combination h + ((80318 - 39925 * l) * (k * Real.sqrt c)) * h2
      exact lt_of_mul_lt_mul_left hmul2 (by positivity)
  constructor
  · rintro ⟨-, h2, -, -, -, -⟩; exact h2_iff.mp h2
  · intro hlt
    have h2 : 1 - a3 + a2 - a1 + a0 > 0 := h2_iff.mpr hlt
    have hu_lt : u < (284816 - 143425 * l) / (80318 - 39925 * l) := by
      rw [hid2, gt_iff_lt, div_pos_iff_of_pos_right (by norm_num), sub_pos] at h2
      exact (lt_div_iff₀ hden_pos).mpr (by linarith)
    have hu_lt_71 : u < 71 / 20 := lt_trans hu_lt (by rw [div_lt_iff₀ hden_pos]; linarith)
    have hl2 : l ^ 2 ≤ l := by nlinarith
    have hl3 : l ^ 3 ≤ l ^ 2 := by nlinarith
    have hid1 : 1 + a3 + a2 + a1 + a0 = (15625 / 32928) * u * l := by dsimp [a3, a2, a1, a0]; ring
    have hid3 : 761648828645376 * (-a0 ^ 3 - a0 ^ 2 * a2 + a0 * a1 * a3 + a0 * a3 ^ 2 - a0 ^ 2 -
        a1 ^ 2 - a1 * a3 + a0 + a2 + 1) =
        (741699783720 - 526851366300 * l + 52829358750 * l ^ 2 - 1201078125 * l ^ 3) * u ^ 3 +
          (-33518166513440 + 41159028864100 * l - 5380208067500 * l ^ 2 +
            94338140625 * l ^ 3) * u ^ 2 +
          (-313306785254400 + 172961679604000 * l + 73498265828750 * l ^ 2 -
            1680010734375 * l ^ 3) * u +
          (1499430920960000 - 559476402240000 * l - 106881908525000 * l ^ 2 +
            4223418046875 * l ^ 3) := by dsimp [a3, a2, a1, a0]; ring
    set M3 : ℝ := -597936465000 + 270508297500 * l + 52867631250 * l ^ 2 - 1208671875 * l ^ 3
    set M2 : ℝ := 24901011100000 - 23610706962500 * l - 3943232562500 * l ^ 2 + 94406484375 * l ^ 3
    set M1 : ℝ := 340880260000000 - 229999507500000 * l -
      42161976718750 * l ^ 2 + 862590234375 * l ^ 3
    set M0 : ℝ := 608714750000000 * l + 79403734375000 * l ^ 2 - 3404794921875 * l ^ 3
    have hid4 : 761648828645376 * (a0 ^ 3 - a0 ^ 2 * a2 + a0 * a1 * a3 - a0 * a3 ^ 2 - a0 ^ 2 +
        2 * a0 * a2 - a1 ^ 2 + a1 * a3 - a0 - a2 + 1) = (M3 * u ^ 2 + M2 * u + M1) * u + M0 := by
      dsimp [a3, a2, a1, a0, M3, M2, M1, M0]; ring
    have hid5 : 1 + a0 = (389 * 112 + 225 * l + 126 * u - 75 * u * l) / 43904 := by
      dsimp [a0]; ring
    have hid6 : 1 - a0 = (395 * 112 - 225 * l - 126 * u + 75 * u * l) / 43904 := by
      dsimp [a0]; ring
    clear_value u a3 a2 a1 a0
    have hM3_low : -599145136875 ≤ M3 := by dsimp [M3]; linarith [pow_nonneg hl.le 3]
    have hM2_low : -2652928425000 ≤ M2 := by dsimp [M2]; linarith [pow_nonneg hl.le 3]
    have hM1_low : 68718775781250 ≤ M1 := by dsimp [M1]; linarith [pow_nonneg hl.le 3]
    have hM0_pos : 0 < M0 := by dsimp [M0]; linarith [sq_nonneg l]
    clear_value M3 M2 M1 M0
    have hul_lt : u * l < 71 / 20 := by nlinarith
    have hq : 0 < M3 * u ^ 2 + M2 * u + M1 := by nlinarith [sq_pos_of_pos hu_pos]
    have hterm : 0 < (M3 * u ^ 2 + M2 * u + M1) * u := mul_pos hq hu_pos
    refine ⟨by rw [hid1]; positivity, h2,
      by have hpos := true_dp_pos_of_bound hl hl1 hu_pos hu_lt; linarith,
      by linarith, by rw [hid5]; linarith, by rw [hid6]; linarith⟩

/-- Equivalence between `Dynamics.IsDiscreteAttractingPt (mapGBALR4 k l c) (eqGBALR2 c)` and the
sharp stability threshold for `k > 0`, `0 < l ≤ 1`, and `c > 0`. -/
theorem isDiscreteAttractingPt_mapGBALR4_eqGBALR2_iff {k l c : ℝ} (hk : 0 < k) (hl : 0 < l)
    (hl1 : l ≤ 1) (hc : 0 < c) :
    Dynamics.IsDiscreteAttractingPt (mapGBALR4 k l c) (eqGBALR2 c) ↔
      k * Real.sqrt c < Real.sqrt 2 * (284816 - 143425 * l) / (2 * (80318 - 39925 * l)) := by
  rw [isDiscreteAttractingPt_iff_of_hasFDerivAt (eqGBALR2_isPositiveEquilibrium k l hc).2
    (hasFDerivAt_mapGBALR4_eqGBALR2 k l hc)]
  exact isSchurStable_jacobianGBALREq_iff hk hl hl1 hc

/-! ### Instability Above the True Threshold and Paper Bound Counterexample -/

/-- Instability of `eqGBALR2 c` under `mapGBALR4 k l c` when `l ≤ 1`, `c > 0`, and
$k\sqrt{c} > \frac{\sqrt{2}(284816 - 143425 l)}{2(80318 - 39925 l)}$: failure of
$1 - a_3 + a_2 - a_1 + a_0 > 0$ produces a real characteristic root $r < -1$, refuting discrete
Lyapunov stability. -/
theorem not_isDiscreteLyapunovStable_mapGBALR4_eqGBALR2_of_gt {k l c : ℝ}
    (hl1 : l ≤ 1) (hc : 0 < c)
    (hgt : Real.sqrt 2 * (284816 - 143425 * l) / (2 * (80318 - 39925 * l)) < k * Real.sqrt c) :
    ¬ Dynamics.IsDiscreteLyapunovStable (mapGBALR4 k l c) (eqGBALR2 c) := by
  refine not_isDiscreteLyapunovStable_of_hasFDerivAt_charpoly_root
    (eqGBALR2_isPositiveEquilibrium k l hc).2 (hasFDerivAt_mapGBALR4_eqGBALR2 k l hc) ?_
  rw [charpoly_jacobianGBALREq]
  dsimp only
  refine exists_complex_root_norm_gt_one_of_quartic _ _ _ _ ?_
  set u : ℝ := k * Real.sqrt (2 * c)
  have hu_eq : u = Real.sqrt 2 * (k * Real.sqrt c) := by
    dsimp [u]; rw [Real.sqrt_mul (by norm_num)]; ring
  have hden_pos : 0 < 80318 - 39925 * l := by linarith
  have hmul : Real.sqrt 2 * (284816 - 143425 * l) <
      (k * Real.sqrt c) * (2 * (80318 - 39925 * l)) := (div_lt_iff₀ (by positivity)).mp hgt
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hmul2 : Real.sqrt 2 * (284816 - 143425 * l) <
      Real.sqrt 2 * ((80318 - 39925 * l) * u) := by
    rw [hu_eq]
    linear_combination hmul - ((80318 - 39925 * l) * (k * Real.sqrt c)) * h2
  have hu_gt : 284816 - 143425 * l < (80318 - 39925 * l) * u :=
    lt_of_mul_lt_mul_left hmul2 (by positivity)
  linarith

/-- Instability of `eqGBALR2_5 c` under the 5D map `mapGBALR5 k l c` above the true threshold. -/
theorem not_isDiscreteLyapunovStable_mapGBALR5_eqGBALR2_5_of_gt {k l c : ℝ}
    (hl1 : l ≤ 1) (hc : 0 < c)
    (hgt : Real.sqrt 2 * (284816 - 143425 * l) / (2 * (80318 - 39925 * l)) < k * Real.sqrt c) :
    ¬ Dynamics.IsDiscreteLyapunovStable (mapGBALR5 k l c) (eqGBALR2_5 c) := by
  rw [isDiscreteLyapunovStable_mapGBALR5_iff hc]
  exact not_isDiscreteLyapunovStable_mapGBALR4_eqGBALR2_of_gt hl1 hc hgt

/-- Concrete counterexample witnessing the erratum in `main.tex` line 791 and Proposition
(lines 834–841): at $(k, l, c) = (88/25, 1, 1/2)$, all standing parameter assumptions hold and
$k\sqrt{c} = \frac{44\sqrt{2}}{25} < \frac{10172\sqrt{2}}{5737}$, yet `eqGBALR2 (1 / 2)` and
`eqGBALR2_5 (1 / 2)` are unstable (not Lyapunov stable, not locally asymptotically stable, and not
attracting) under `mapGBALR4` and `mapGBALR5`. -/
theorem gbalr_paper_bound_counterexample :
    (0 : ℝ) < 88 / 25 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 ∧ (0 : ℝ) < 1 / 2 ∧
      (88 / 25 : ℝ) * Real.sqrt (1 / 2) < 10172 * Real.sqrt 2 / 5737 ∧
      ¬ Dynamics.IsDiscreteLyapunovStable (mapGBALR4 (88 / 25) 1 (1 / 2)) (eqGBALR2 (1 / 2)) ∧
      ¬ Dynamics.IsDiscreteLocallyAsymptoticallyStable
          (mapGBALR4 (88 / 25) 1 (1 / 2)) (eqGBALR2 (1 / 2)) ∧
      ¬ Dynamics.IsDiscreteAttractingPt (mapGBALR4 (88 / 25) 1 (1 / 2)) (eqGBALR2 (1 / 2)) ∧
      ¬ Dynamics.IsDiscreteLyapunovStable
          (mapGBALR5 (88 / 25) 1 (1 / 2)) (eqGBALR2_5 (1 / 2)) ∧
      ¬ Dynamics.IsDiscreteLocallyAsymptoticallyStable
          (mapGBALR5 (88 / 25) 1 (1 / 2)) (eqGBALR2_5 (1 / 2)) := by
  have hlt_paper : (88 / 25 : ℝ) * Real.sqrt (1 / 2) < 10172 * Real.sqrt 2 / 5737 := by
    have hsq : ((88 / 25 : ℝ) * Real.sqrt (1 / 2)) ^ 2 < (10172 * Real.sqrt 2 / 5737) ^ 2 := by
      simp only [div_pow, mul_pow]
      rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg (1 / 2 : ℝ), Real.sqrt_nonneg 2]
  have hgt_true : Real.sqrt 2 * (284816 - 143425 * (1 : ℝ)) / (2 * (80318 - 39925 * 1)) <
      (88 / 25 : ℝ) * Real.sqrt (1 / 2) := by
    have hsq :
        (Real.sqrt 2 * (284816 - 143425 * (1 : ℝ)) / (2 * (80318 - 39925 * 1))) ^ 2 <
          ((88 / 25 : ℝ) * Real.sqrt (1 / 2)) ^ 2 := by
      simp only [div_pow, mul_pow]
      rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg (1 / 2 : ℝ), Real.sqrt_nonneg 2]
  have h4_lyap :=
    not_isDiscreteLyapunovStable_mapGBALR4_eqGBALR2_of_gt (l := 1) le_rfl (by norm_num) hgt_true
  have h5_lyap :=
    not_isDiscreteLyapunovStable_mapGBALR5_eqGBALR2_5_of_gt (l := 1) le_rfl (by norm_num) hgt_true
  have h4_attr :
      ¬ Dynamics.IsDiscreteAttractingPt (mapGBALR4 (88 / 25) 1 (1 / 2)) (eqGBALR2 (1 / 2)) := by
    rw [isDiscreteAttractingPt_mapGBALR4_eqGBALR2_iff (by norm_num) (by norm_num) le_rfl
      (by norm_num)]
    linarith
  exact ⟨by norm_num, by norm_num, le_rfl, by norm_num, hlt_paper, h4_lyap,
    fun h ↦ h4_lyap h.isDiscreteLyapunovStable, h4_attr, h5_lyap,
    fun h ↦ h5_lyap h.isDiscreteLyapunovStable⟩

/-- Refutation of the universal Section 5 stability claim (`main.tex` lines 834–841) asserting that
$k\sqrt{c} < \frac{10172\sqrt{2}}{5737}$ suffices for local asymptotic stability of `mapGBALR5` at
`eqGBALR2_5 c`. -/
theorem not_section5_paper_bound :
    ¬ (∀ {k l c : ℝ}, 0 < k → 0 < l → l ≤ 1 → 0 < c →
        k * Real.sqrt c < 10172 * Real.sqrt 2 / 5737 →
        Dynamics.IsDiscreteLocallyAsymptoticallyStable (mapGBALR5 k l c) (eqGBALR2_5 c)) := by
  intro h
  obtain ⟨hk, hl, hl1, hc, hbound, -, -, -, -, hnot⟩ := gbalr_paper_bound_counterexample
  exact hnot (h hk hl hl1 hc hbound)

/-! ### 5D Jacobian at $E_{GBALR}^2$ and 5D $\leftrightarrow$ 4D Attractivity Equivalence -/

/-- Analytical 5×5 Jacobian matrix of `mapGBALR5 k l c` at `eqGBALR2_5 c`, whose top 4×5 block is
the differential of the first four coordinates and whose fifth row is `(-3 / 28)` times the sum of
the first four rows. -/
@[expose] noncomputable def jacobianGBALR5Eq (k l c : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  let u : ℝ := k * Real.sqrt (2 * c)
  let r0 : Fin 5 → ℝ := ![1 - 14 * u / 25, -3 * u / 50, -3 * u / 50, -3 * u / 50, -3 * u / 50]
  let r1 : Fin 5 → ℝ := ![-3 / 28, 0, -3 / 28, -3 / 28, -3 / 28]
  let r2 : Fin 5 → ℝ := ![-3 * l / 28, -3 * l / 28, 1 - l, -3 * l / 28, -3 * l / 28]
  let r3 : Fin 5 → ℝ := ![-1 / 10, -1 / 10, -1 / 10, 1 / 15, -1 / 10]
  ![r0, r1, r2, r3, (-3 / 28 : ℝ) • (r0 + r1 + r2 + r3)]

/-- Definitional unfolding of `jacobianGBALR5Eq`. -/
theorem jacobianGBALR5Eq_def :
    jacobianGBALR5Eq = fun k l c ↦
      let u : ℝ := k * Real.sqrt (2 * c)
      let r0 : Fin 5 → ℝ := ![1 - 14 * u / 25, -3 * u / 50, -3 * u / 50, -3 * u / 50, -3 * u / 50]
      let r1 : Fin 5 → ℝ := ![-3 / 28, 0, -3 / 28, -3 / 28, -3 / 28]
      let r2 : Fin 5 → ℝ := ![-3 * l / 28, -3 * l / 28, 1 - l, -3 * l / 28, -3 * l / 28]
      let r3 : Fin 5 → ℝ := ![-1 / 10, -1 / 10, -1 / 10, 1 / 15, -1 / 10]
      ![r0, r1, r2, r3, (-3 / 28 : ℝ) • (r0 + r1 + r2 + r3)] := rfl

/-- Total Fréchet derivative of `mapGBALR5 k l c` at `eqGBALR2_5 c` for `c > 0`. -/
theorem hasFDerivAt_mapGBALR5_eqGBALR2_5 (k l : ℝ) {c : ℝ} (hc : 0 < c) :
    HasFDerivAt (mapGBALR5 k l c) (Matrix.toLin' (jacobianGBALR5Eq k l c)).toContinuousLinearMap
      (eqGBALR2_5 c) := by
  let p : Fin 5 → (Fin 5 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj
  have hp (i : Fin 5) : HasFDerivAt (fun x : Fin 5 → ℝ ↦ x i) (p i) (eqGBALR2_5 c) :=
    (p i).hasFDerivAt
  set s : ℝ := Real.sqrt (2 / (25 * c))
  have hs_pos : 0 < s := by dsimp [s]; positivity
  have hs_sq : 25 * c * s ^ 2 = 2 := by
    dsimp [s]; rw [Real.sq_sqrt (by positivity)]; field_simp [ne_of_gt hc]
  have hcs : c * s = Real.sqrt (2 * c) / 5 := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ c * s), show (c * s) ^ 2 = (2 * c) / 25 by
      linear_combination (c / 25) * hs_sq, Real.sqrt_div (by positivity),
      show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hbr_deriv : HasStrictDerivAt (bestResponse c) (-3 / 28) (s + s + s + s) := by
    have hrel : 2 * c * (5 : ℝ) ^ 2 * s ^ 2 = (5 : ℝ) - 1 := by linarith
    convert hasStrictDerivAt_bestResponse_symm_eq (n := 5) hc hs_pos (by norm_num) hrel
      using 1 <;> ring
  let df0 : (Fin 5 → ℝ) →L[ℝ] ℝ := (1 - 14 * k * Real.sqrt (2 * c) / 25) • p 0 +
    (-3 * k * Real.sqrt (2 * c) / 50) • (p 1 + p 2 + p 3 + p 4)
  let df1 : (Fin 5 → ℝ) →L[ℝ] ℝ := (-3 / 28 : ℝ) • (p 0 + p 2 + p 3 + p 4)
  let df2 : (Fin 5 → ℝ) →L[ℝ] ℝ :=
    (1 - l) • p 2 + l • ((-3 / 28 : ℝ) • (p 0 + p 1 + p 3 + p 4))
  let df3 : (Fin 5 → ℝ) →L[ℝ] ℝ := (1 / 15 : ℝ) • p 3 + (-1 / 10 : ℝ) • (p 0 + p 1 + p 2 + p 4)
  have hcoord0 : HasFDerivAt (fun x : Fin 5 → ℝ ↦ mapGBALR5 k l c x 0) df0 (eqGBALR2_5 c) := by
    have hg := hasFDerivAt_gradientAdj (k := k) (c := c) (hp 0)
      ((((hp 1).add (hp 2)).add (hp 3)).add (hp 4))
      (by simp only [eqGBALR2_5_zero]; change s + (s + s + s + s) ≠ 0; positivity)
    convert hg using 1
    · ext x; simp [mapGBALR5_zero]
    · simp only [eqGBALR2_5_zero, Pi.add_apply, eqGBALR2_5_one, eqGBALR2_5_two, eqGBALR2_5_three,
        eqGBALR2_5_four]
      have h5s3 : (s + (s + s + s + s)) ^ 3 ≠ 0 := by positivity
      have h1 : (s + s + s + s) * ((s + s + s + s - s) / (s + (s + s + s + s)) ^ 3) =
          6 / 5 * (c * s) := by
        rw [← mul_div_assoc, div_eq_iff h5s3]; linear_combination -6 * s ^ 2 * hs_sq
      have h2 : s * ((s - (s + s + s + s)) / (s + (s + s + s + s)) ^ 3) = -(3 / 10) * (c * s) := by
        rw [← mul_div_assoc, div_eq_iff h5s3]; linear_combination (3 / 2) * s ^ 2 * hs_sq
      have h4cks : 4 * c * k * s = 4 * k * (c * s) := by ring
      have ha : 1 + k * (s + s + s + s) * ((s + s + s + s - s) / (s + (s + s + s + s)) ^ 3) -
          4 * c * k * s = 1 - 14 * k * Real.sqrt (2 * c) / 25 := by
        rw [mul_assoc k, h1, h4cks, hcs]; ring
      have hb : k * s * ((s - (s + s + s + s)) / (s + (s + s + s + s)) ^ 3) =
          -3 * k * Real.sqrt (2 * c) / 50 := by rw [mul_assoc k, h2, hcs]; ring
      dsimp [df0]; rw [ha, hb]
  have hcoord1 : HasFDerivAt (fun x : Fin 5 → ℝ ↦ mapGBALR5 k l c x 1) df1 (eqGBALR2_5 c) := by
    convert hbr_deriv.hasDerivAt.comp_hasFDerivAt (eqGBALR2_5 c)
      ((((hp 0).add (hp 2)).add (hp 3)).add (hp 4)) using 1
    ext x; simp [mapGBALR5_one]
  have hcoord2 : HasFDerivAt (fun x : Fin 5 → ℝ ↦ mapGBALR5 k l c x 2) df2 (eqGBALR2_5 c) := by
    have hbr3 := hbr_deriv.hasDerivAt.comp_hasFDerivAt (eqGBALR2_5 c)
      ((((hp 0).add (hp 1)).add (hp 3)).add (hp 4))
    convert ((hp 2).const_mul (1 - l)).add (hbr3.const_mul l) using 1
    ext x; simp [mapGBALR5_two]
  have hcoord3 : HasFDerivAt (fun x : Fin 5 → ℝ ↦ mapGBALR5 k l c x 3) df3 (eqGBALR2_5 c) := by
    have hlma := hasFDerivAt_lmaUpdate (c := c) (hp 3)
      ((((hp 0).add (hp 1)).add (hp 2)).add (hp 4))
      (by simp only [eqGBALR2_5_three]; change 1 + c * (s + (s + s + s + s)) ^ 2 ≠ 0; positivity)
    convert hlma using 1
    · ext x; simp [mapGBALR5_three]
    · simp only [eqGBALR2_5_three, Pi.add_apply, eqGBALR2_5_zero, eqGBALR2_5_one, eqGBALR2_5_two,
        eqGBALR2_5_four]
      have hs4 : (25 * c * s ^ 2) ^ 2 = 4 := by rw [hs_sq]; norm_num
      have ha : (1 + c * (s + (s + s + s + s)) ^ 2 -
            c * (2 * s + (s + s + s + s)) * (s + (s + s + s + s))) /
            (1 + c * (s + (s + s + s + s)) ^ 2) ^ 2 = 1 / 15 := by
        rw [div_eq_div_iff (by positivity) (by norm_num)]; linear_combination -5 * hs_sq - hs4
      have hb : (1 + c * (s + (s + s + s + s)) ^ 2 -
            2 * c * (2 * s + (s + s + s + s)) * (s + (s + s + s + s))) /
            (2 * (1 + c * (s + (s + s + s + s)) ^ 2) ^ 2) = -1 / 10 := by
        rw [div_eq_div_iff (by positivity) (by norm_num)]; linear_combination -10 * hs_sq + 2 * hs4
      dsimp [df3]; rw [ha, hb]
  have hcoord4 : HasFDerivAt (fun x : Fin 5 → ℝ ↦ mapGBALR5 k l c x 4)
      ((-3 / 28 : ℝ) • (((df0 + df1) + df2) + df3)) (eqGBALR2_5 c) := by
    have hfix := (eqGBALR2_5_isPositiveEquilibrium k l hc).2
    have hsum_eq : mapGBALR5 k l c (eqGBALR2_5 c) 0 + mapGBALR5 k l c (eqGBALR2_5 c) 1 +
        mapGBALR5 k l c (eqGBALR2_5 c) 2 + mapGBALR5 k l c (eqGBALR2_5 c) 3 = s + s + s + s := by
      rw [congr_fun hfix 0, congr_fun hfix 1, congr_fun hfix 2, congr_fun hfix 3]; rfl
    have hd : HasDerivAt (bestResponse c) (-3 / 28)
        (mapGBALR5 k l c (eqGBALR2_5 c) 0 + mapGBALR5 k l c (eqGBALR2_5 c) 1 +
          mapGBALR5 k l c (eqGBALR2_5 c) 2 + mapGBALR5 k l c (eqGBALR2_5 c) 3) := by
      rw [hsum_eq]; exact hbr_deriv.hasDerivAt
    convert hd.comp_hasFDerivAt (eqGBALR2_5 c) (((hcoord0.add hcoord1).add hcoord2).add hcoord3)
      using 1
    ext x; simp [mapGBALR5_four]
  have hpi : HasFDerivAt (mapGBALR5 k l c)
      (ContinuousLinearMap.pi ![df0, df1, df2, df3, (-3 / 28 : ℝ) • (((df0 + df1) + df2) + df3)])
      (eqGBALR2_5 c) := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i
    · simpa using hcoord0
    · simpa using hcoord1
    · simpa using hcoord2
    · simpa using hcoord3
    · simpa using hcoord4
  convert hpi using 1
  ext v i; rw [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply', Matrix.mulVecLin_apply]
  dsimp [Matrix.mulVec, dotProduct, p, df0, df1, df2, df3, jacobianGBALR5Eq]
  fin_cases i <;> simp [Fin.sum_univ_five] <;> ring

/-- Characteristic polynomial factorization of the 5D Jacobian `jacobianGBALR5Eq k l c`:
$\det(\lambda I_5 - J_5) = \lambda \cdot \det(\lambda I_4 - J_4)$. -/
theorem charpoly_jacobianGBALR5Eq (k l c : ℝ) :
    (jacobianGBALR5Eq k l c).charpoly = Polynomial.X * (jacobianGBALREq k l c).charpoly := by
  let P : Matrix (Fin 5) (Fin 5) ℝ :=
    ![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0],
      ![3 / 28, 3 / 28, 3 / 28, 3 / 28, 1]]
  let Pinv : Matrix (Fin 5) (Fin 5) ℝ :=
    ![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0],
      ![-3 / 28, -3 / 28, -3 / 28, -3 / 28, 1]]
  have hPPinv : P * Pinv = 1 := by
    ext i j; rw [Matrix.mul_apply]; fin_cases i <;> fin_cases j <;>
      simp [P, Pinv, Fin.sum_univ_five] <;> norm_num
  have hPinvP : Pinv * P = 1 := by
    ext i j; rw [Matrix.mul_apply]; fin_cases i <;> fin_cases j <;>
      simp [P, Pinv, Fin.sum_univ_five] <;> norm_num
  let uP : (Matrix (Fin 5) (Fin 5) ℝ)ˣ := ⟨P, Pinv, hPPinv, hPinvP⟩
  let B : Matrix (Fin 5) (Fin 5) ℝ :=
    ![![1 - 31 * k * Real.sqrt (2 * c) / 56, -3 * k * Real.sqrt (2 * c) / 56,
        -3 * k * Real.sqrt (2 * c) / 56, -3 * k * Real.sqrt (2 * c) / 56,
        -3 * k * Real.sqrt (2 * c) / 50],
      ![-75 / 784, 9 / 784, -75 / 784, -75 / 784, -3 / 28],
      ![-75 * l / 784, -75 * l / 784, 1 - 775 * l / 784, -75 * l / 784, -3 * l / 28],
      ![-5 / 56, -5 / 56, -5 / 56, 13 / 168, -1 / 10],
      ![0, 0, 0, 0, 0]]
  let J5 := jacobianGBALR5Eq k l c
  have hPJ (i m : Fin 5) : (P * J5) i m = if i = 4 then 0 else J5 i m := by
    rw [Matrix.mul_apply, Fin.sum_univ_five]
    fin_cases i
    · simp [P]
    · simp [P]
    · simp [P]
    · simp [P]
    · fin_cases m <;> simp [P, J5, jacobianGBALR5Eq] <;> ring
  have hconj : P * J5 * Pinv = B := by
    have hmul : ∀ i j : Fin 5, (P * J5 * Pinv) i j =
        ∑ m : Fin 5, (if i = 4 then 0 else J5 i m) * Pinv m j := by
      intro i j
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [hPJ]
    ext i j
    rw [hmul, Fin.sum_univ_five]
    fin_cases i <;> fin_cases j <;>
      simp [Pinv, J5, B, jacobianGBALR5Eq] <;> ring
  have hinv : uP.val⁻¹ = Pinv := by
    have h1 : (P : Matrix (Fin 5) (Fin 5) ℝ) * Pinv = 1 := hPPinv
    exact Matrix.inv_eq_right_inv h1
  have hBchar : B.charpoly = Polynomial.X * (jacobianGBALREq k l c).charpoly := by
    let M12 : Matrix (Fin 4) (Fin 1) ℝ :=
      ![![-3 * k * Real.sqrt (2 * c) / 50], ![-3 / 28], ![-3 * l / 28], ![-1 / 10]]
    let e : Fin 4 ⊕ Fin 1 ≃ Fin 5 :=
      { toFun := Sum.elim Fin.castSucc (fun _ ↦ 4)
        invFun := fun i ↦ if h : i.val < 4 then Sum.inl ⟨i.val, h⟩ else Sum.inr 0
        left_inv := fun s ↦ by
          rcases s with i | j
          · fin_cases i <;> rfl
          · fin_cases j; rfl
        right_inv := fun i ↦ by fin_cases i <;> rfl }
    have hreidx : Matrix.reindex e e (Matrix.fromBlocks (jacobianGBALREq k l c) M12 0 0) = B := by
      ext i j
      obtain ⟨si, rfl⟩ := e.surjective i
      obtain ⟨sj, rfl⟩ := e.surjective j
      change (Matrix.fromBlocks (jacobianGBALREq k l c) M12 0 0) (e.symm (e si)) (e.symm (e sj)) =
        B (e si) (e sj)
      rw [e.symm_apply_apply, e.symm_apply_apply]
      rcases si with i4 | i1 <;> rcases sj with j4 | j1
      · rw [Matrix.fromBlocks_apply₁₁]
        fin_cases i4 <;> fin_cases j4 <;> rfl
      · fin_cases j1
        rw [Matrix.fromBlocks_apply₁₂]
        fin_cases i4 <;> rfl
      · fin_cases i1
        rw [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        fin_cases j4 <;> rfl
      · fin_cases i1; fin_cases j1
        rw [Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
        rfl
    have h0char : (0 : Matrix (Fin 1) (Fin 1) ℝ).charpoly = Polynomial.X := by
      rw [Matrix.charpoly, Matrix.det_fin_one, Matrix.charmatrix_apply_eq, Matrix.zero_apply,
        map_zero, sub_zero]
    rw [← hreidx, Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₂₁, h0char, mul_comm]
  calc (jacobianGBALR5Eq k l c).charpoly
      = (uP.val * J5 * uP.val⁻¹).charpoly := (Matrix.charpoly_units_conj uP J5).symm
    _ = (P * J5 * Pinv).charpoly := by rw [hinv]
    _ = B.charpoly := by rw [hconj]
    _ = Polynomial.X * (jacobianGBALREq k l c).charpoly := hBchar

/-- Discrete attractivity equivalence between the 5D map `mapGBALR5 k l c` at `eqGBALR2_5 c` and
the 4D reduced map `mapGBALR4 k l c` at `eqGBALR2 c` for `c > 0`. -/
theorem isDiscreteAttractingPt_mapGBALR5_iff {k l c : ℝ} (hc : 0 < c) :
    Dynamics.IsDiscreteAttractingPt (mapGBALR5 k l c) (eqGBALR2_5 c) ↔
      Dynamics.IsDiscreteAttractingPt (mapGBALR4 k l c) (eqGBALR2 c) := by
  rw [isDiscreteAttractingPt_iff_of_hasFDerivAt (eqGBALR2_5_isPositiveEquilibrium k l hc).2
      (hasFDerivAt_mapGBALR5_eqGBALR2_5 k l hc),
    isDiscreteAttractingPt_iff_of_hasFDerivAt (eqGBALR2_isPositiveEquilibrium k l hc).2
      (hasFDerivAt_mapGBALR4_eqGBALR2 k l hc),
    Matrix.isSchurStable_iff_isSchur_charpoly, Matrix.isSchurStable_iff_isSchur_charpoly,
    charpoly_jacobianGBALR5Eq, Polynomial.isSchur_iff, Polynomial.isSchur_iff]
  constructor
  · rintro ⟨hne, hroot⟩
    refine ⟨right_ne_zero_of_mul hne, fun z hz ↦ hroot z ?_⟩
    rw [Polynomial.map_mul, Polynomial.IsRoot.def, Polynomial.eval_mul, hz.eq_zero, mul_zero]
  · rintro ⟨hne, hroot⟩
    refine ⟨mul_ne_zero Polynomial.X_ne_zero hne, fun z hz ↦ ?_⟩
    rw [Polynomial.IsRoot.def, Polynomial.map_mul, Polynomial.eval_mul,
      Polynomial.map_X, Polynomial.eval_X, mul_eq_zero] at hz
    rcases hz with hz0 | hzp
    · rw [hz0, norm_zero]; exact zero_lt_one
    · exact hroot z hzp

/-! ### Repaired Main Theorem of Section 5 (`fiveFirms_equilibrium_stability`) -/

/-- Repaired Main Theorem of Section 5: for `k > 0`, `0 < l ≤ 1`, and `c > 0`, both the 5D model
`mapGBALR5 k l c` (at `eqGBALR2_5 c`) and the 4D reduced model `mapGBALR4 k l c` (at `eqGBALR2 c`)
have a unique positive equilibrium, which is attracting and locally asymptotically stable if and
only
if $k\sqrt{c} < \frac{\sqrt{2}(284816 - 143425 l)}{2(80318 - 39925 l)}$, and is neither Lyapunov
stable nor locally asymptotically stable when the reverse strict inequality holds. -/
theorem fiveFirms_equilibrium_stability {k l c : ℝ} (hk : 0 < k) (hl : 0 < l) (hl1 : l ≤ 1)
    (hc : 0 < c) :
    (∃! E, IsPositiveEquilibrium (mapGBALR5 k l c) E) ∧
      IsPositiveEquilibrium (mapGBALR5 k l c) (eqGBALR2_5 c) ∧
      (∃! E, IsPositiveEquilibrium (mapGBALR4 k l c) E) ∧
      IsPositiveEquilibrium (mapGBALR4 k l c) (eqGBALR2 c) ∧
      (Dynamics.IsDiscreteAttractingPt (mapGBALR5 k l c) (eqGBALR2_5 c) ↔
        k * Real.sqrt c <
          Real.sqrt 2 * (284816 - 143425 * l) / (2 * (80318 - 39925 * l))) ∧
      (Dynamics.IsDiscreteAttractingPt (mapGBALR4 k l c) (eqGBALR2 c) ↔
        k * Real.sqrt c <
          Real.sqrt 2 * (284816 - 143425 * l) / (2 * (80318 - 39925 * l))) ∧
      (k * Real.sqrt c < Real.sqrt 2 * (284816 - 143425 * l) / (2 * (80318 - 39925 * l)) →
        Dynamics.IsDiscreteLocallyAsymptoticallyStable (mapGBALR5 k l c) (eqGBALR2_5 c) ∧
          Dynamics.IsDiscreteLyapunovStable (mapGBALR5 k l c) (eqGBALR2_5 c) ∧
          Dynamics.IsDiscreteLocallyAsymptoticallyStable (mapGBALR4 k l c) (eqGBALR2 c) ∧
          Dynamics.IsDiscreteLyapunovStable (mapGBALR4 k l c) (eqGBALR2 c)) ∧
      (Real.sqrt 2 * (284816 - 143425 * l) / (2 * (80318 - 39925 * l)) < k * Real.sqrt c →
        ¬ Dynamics.IsDiscreteLyapunovStable (mapGBALR5 k l c) (eqGBALR2_5 c) ∧
          ¬ Dynamics.IsDiscreteLocallyAsymptoticallyStable
            (mapGBALR5 k l c) (eqGBALR2_5 c) ∧
          ¬ Dynamics.IsDiscreteLyapunovStable (mapGBALR4 k l c) (eqGBALR2 c) ∧
          ¬ Dynamics.IsDiscreteLocallyAsymptoticallyStable (mapGBALR4 k l c) (eqGBALR2 c)) := by
  have h4_attr := isDiscreteAttractingPt_mapGBALR4_eqGBALR2_iff hk hl hl1 hc
  have h5_attr := (isDiscreteAttractingPt_mapGBALR5_iff (k := k) (l := l) hc).trans h4_attr
  refine ⟨⟨eqGBALR2_5 c, eqGBALR2_5_isPositiveEquilibrium k l hc,
      fun _ hE ↦ eqGBALR2_5_unique_positive hk hl hc hE⟩,
    eqGBALR2_5_isPositiveEquilibrium k l hc,
    ⟨eqGBALR2 c, eqGBALR2_isPositiveEquilibrium k l hc,
      fun _ hE ↦ eqGBALR2_unique_positive hk hl hc hE⟩,
    eqGBALR2_isPositiveEquilibrium k l hc, h5_attr, h4_attr, ?_, ?_⟩
  · intro hlt
    have h4_las :
        Dynamics.IsDiscreteLocallyAsymptoticallyStable (mapGBALR4 k l c) (eqGBALR2 c) :=
      isDiscreteLocallyAsymptoticallyStable_of_hasFDerivAt_schurStable
        (eqGBALR2_isPositiveEquilibrium k l hc).2 (hasFDerivAt_mapGBALR4_eqGBALR2 k l hc)
        ((isSchurStable_jacobianGBALREq_iff hk hl hl1 hc).mpr hlt)
    have h5_las :
        Dynamics.IsDiscreteLocallyAsymptoticallyStable (mapGBALR5 k l c) (eqGBALR2_5 c) :=
      (isDiscreteLocallyAsymptoticallyStable_mapGBALR5_iff hc).mpr h4_las
    exact ⟨h5_las, h5_las.isDiscreteLyapunovStable, h4_las, h4_las.isDiscreteLyapunovStable⟩
  · intro hgt
    have h4_not := not_isDiscreteLyapunovStable_mapGBALR4_eqGBALR2_of_gt hl1 hc hgt
    have h5_not := not_isDiscreteLyapunovStable_mapGBALR5_eqGBALR2_5_of_gt hl1 hc hgt
    exact ⟨h5_not, fun h ↦ h5_not h.isDiscreteLyapunovStable,
      h4_not, fun h ↦ h4_not h.isDiscreteLyapunovStable⟩

/-! ### Strict Enlargement over Model GBAL and Nested Stability Chain (`fig:regions`) -/

/-- Strict threshold comparison: for every adaptive weight `0 < l ≤ 1`, the five-firm Model GBALR
stability threshold strictly exceeds the four-firm Model GBAL stability threshold. -/
theorem gbal_threshold_lt_gbalr_threshold {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) :
    2 * Real.sqrt 6 * (226 * l - 441) / (512 * l - 1017) <
      Real.sqrt 2 * (284816 - 143425 * l) / (2 * (80318 - 39925 * l)) := by
  have hfrac1 : (226 * l - 441) / (512 * l - 1017) ≤ 441 / 1017 := by
    rw [div_le_iff_of_neg (by linarith)]
    linarith [hl]
  have hsqrt6 : 2 * Real.sqrt 6 * (441 / 1017) < 213 / 100 := by
    have hsq : (2 * Real.sqrt 6 * (441 / 1017 : ℝ)) ^ 2 < (213 / 100 : ℝ) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg 6]
  have h1 : 2 * Real.sqrt 6 * (226 * l - 441) / (512 * l - 1017) < 213 / 100 := by
    have hmul : 2 * Real.sqrt 6 * (226 * l - 441) / (512 * l - 1017) =
        2 * Real.sqrt 6 * ((226 * l - 441) / (512 * l - 1017)) := by ring
    rw [hmul]
    have hle : 2 * Real.sqrt 6 * ((226 * l - 441) / (512 * l - 1017)) ≤
        2 * Real.sqrt 6 * (441 / 1017) :=
      mul_le_mul_of_nonneg_left hfrac1 (by positivity)
    linarith
  have hsqrt2 : (247 / 100 : ℝ) < Real.sqrt 2 * (141391 / 80786) := by
    have hsq : (247 / 100 : ℝ) ^ 2 < (Real.sqrt 2 * (141391 / 80786)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hfrac2 : (141391 / 80786 : ℝ) ≤
      (284816 - 143425 * l) / (2 * (80318 - 39925 * l)) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    linarith [hl1]
  have h2 : (247 / 100 : ℝ) <
      Real.sqrt 2 * (284816 - 143425 * l) / (2 * (80318 - 39925 * l)) := by
    have hmul : Real.sqrt 2 * (284816 - 143425 * l) / (2 * (80318 - 39925 * l)) =
        Real.sqrt 2 * ((284816 - 143425 * l) / (2 * (80318 - 39925 * l))) := by ring
    rw [hmul]
    have hle : Real.sqrt 2 * (141391 / 80786) ≤
        Real.sqrt 2 * ((284816 - 143425 * l) / (2 * (80318 - 39925 * l))) :=
      mul_le_mul_of_nonneg_left hfrac2 (by positivity)
    linarith
  linarith

/-- Strict enlargement of the stability region (`main.tex` lines 845–854): for every `l ∈ (0, 1]`,
the Model GBALR stability threshold strictly exceeds the Model GBAL threshold, both discrete
attractivity and local asymptotic stability of `eqGBAL2 c` under `mapGBAL k l c` imply the
corresponding stability of `eqGBALR2 c` under `mapGBALR4 k l c` and `eqGBALR2_5 c` under
`mapGBALR5 k l c`, and the inclusion is strict as witnessed by `(k, l, c) = (9/4, 1/2, 1)`. -/
theorem stability_region_GBALR_strictly_larger_than_GBAL :
    (∀ {l : ℝ}, 0 < l → l ≤ 1 →
      2 * Real.sqrt 6 * (226 * l - 441) / (512 * l - 1017) <
        Real.sqrt 2 * (284816 - 143425 * l) / (2 * (80318 - 39925 * l))) ∧
      (∀ {k l c : ℝ}, 0 < k → 0 < l → l ≤ 1 → 0 < c →
        Dynamics.IsDiscreteAttractingPt (mapGBAL k l c) (eqGBAL2 c) →
        Dynamics.IsDiscreteAttractingPt (mapGBALR4 k l c) (eqGBALR2 c) ∧
          Dynamics.IsDiscreteAttractingPt (mapGBALR5 k l c) (eqGBALR2_5 c)) ∧
      (∀ {k l c : ℝ}, 0 < k → 0 < l → l ≤ 1 → 0 < c →
        Dynamics.IsDiscreteLocallyAsymptoticallyStable (mapGBAL k l c) (eqGBAL2 c) →
        Dynamics.IsDiscreteLocallyAsymptoticallyStable (mapGBALR4 k l c) (eqGBALR2 c) ∧
          Dynamics.IsDiscreteLocallyAsymptoticallyStable (mapGBALR5 k l c) (eqGBALR2_5 c)) ∧
      (¬ Dynamics.IsDiscreteLyapunovStable (mapGBAL (9 / 4) (1 / 2) 1) (eqGBAL2 1) ∧
        ¬ Dynamics.IsDiscreteLocallyAsymptoticallyStable
            (mapGBAL (9 / 4) (1 / 2) 1) (eqGBAL2 1) ∧
        ¬ Dynamics.IsDiscreteAttractingPt (mapGBAL (9 / 4) (1 / 2) 1) (eqGBAL2 1) ∧
        Dynamics.IsDiscreteLocallyAsymptoticallyStable
            (mapGBALR4 (9 / 4) (1 / 2) 1) (eqGBALR2 1) ∧
        Dynamics.IsDiscreteAttractingPt (mapGBALR4 (9 / 4) (1 / 2) 1) (eqGBALR2 1) ∧
        Dynamics.IsDiscreteLocallyAsymptoticallyStable
            (mapGBALR5 (9 / 4) (1 / 2) 1) (eqGBALR2_5 1) ∧
        Dynamics.IsDiscreteAttractingPt (mapGBALR5 (9 / 4) (1 / 2) 1) (eqGBALR2_5 1)) := by
  refine ⟨fun hl hl1 ↦ gbal_threshold_lt_gbalr_threshold hl hl1,
    fun {k l c} hk hl hl1 hc hgbal ↦ ?_,
    fun {k l c} hk hl hl1 hc hgbal ↦ ?_,
    ?_⟩
  · have hlt : k * Real.sqrt c < 2 * Real.sqrt 6 * (226 * l - 441) / (512 * l - 1017) :=
      ((fourFirms_equilibrium_stability hk hl hl1 hc).2.2.1).mp hgbal
    have hlt' := lt_trans hlt (gbal_threshold_lt_gbalr_threshold hl hl1)
    obtain ⟨_, _, _, _, h5_attr, h4_attr, _, _⟩ := fiveFirms_equilibrium_stability hk hl hl1 hc
    exact ⟨h4_attr.mpr hlt', h5_attr.mpr hlt'⟩
  · have hlyap : Dynamics.IsDiscreteLyapunovStable (mapGBAL k l c) (eqGBAL2 c) :=
      hgbal.isDiscreteLyapunovStable
    have hle : k * Real.sqrt c ≤ 2 * Real.sqrt 6 * (226 * l - 441) / (512 * l - 1017) := by
      by_contra hgt
      exact not_isDiscreteLyapunovStable_mapGBAL_eqGBAL2_of_gt hl hl1 hc
        (not_le.mp hgt) hlyap
    have hlt' := lt_of_le_of_lt hle (gbal_threshold_lt_gbalr_threshold hl hl1)
    obtain ⟨_, _, _, _, _, _, h_las, _⟩ := fiveFirms_equilibrium_stability hk hl hl1 hc
    exact ⟨(h_las hlt').2.2.1, (h_las hlt').1⟩
  · have hgt_gbal :
        2 * Real.sqrt 6 * (226 * (1 / 2 : ℝ) - 441) / (512 * (1 / 2 : ℝ) - 1017) <
          (9 / 4 : ℝ) * Real.sqrt 1 := by
      rw [Real.sqrt_one, mul_one, div_lt_iff_of_neg (by norm_num)]
      have hsq : (656 * Real.sqrt 6) ^ 2 < ((9 / 4 : ℝ) * 761) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      have h656 : 656 * Real.sqrt 6 < (9 / 4 : ℝ) * 761 := by nlinarith [Real.sqrt_nonneg 6]
      linarith
    have hnot_lyap :
        ¬ Dynamics.IsDiscreteLyapunovStable (mapGBAL (9 / 4) (1 / 2) 1) (eqGBAL2 1) :=
      not_isDiscreteLyapunovStable_mapGBAL_eqGBAL2_of_gt
        (by norm_num) (by norm_num) zero_lt_one hgt_gbal
    have hnot_las :
        ¬ Dynamics.IsDiscreteLocallyAsymptoticallyStable
            (mapGBAL (9 / 4) (1 / 2) 1) (eqGBAL2 1) :=
      fun h ↦ hnot_lyap h.isDiscreteLyapunovStable
    have hnot_attr :
        ¬ Dynamics.IsDiscreteAttractingPt (mapGBAL (9 / 4) (1 / 2) 1) (eqGBAL2 1) := by
      have hiff := (fourFirms_equilibrium_stability (k := 9 / 4) (l := 1 / 2) (c := 1)
        (by norm_num) (by norm_num) (by norm_num) zero_lt_one).2.2.1
      exact hiff.not.mpr (not_lt.mpr hgt_gbal.le)
    have hlt_gbalr : (9 / 4 : ℝ) * Real.sqrt 1 <
        Real.sqrt 2 * (284816 - 143425 * (1 / 2 : ℝ)) / (2 * (80318 - 39925 * (1 / 2 : ℝ))) := by
      rw [Real.sqrt_one, mul_one, lt_div_iff₀ (by norm_num)]
      have hsq : ((9 / 4 : ℝ) * (2 * (80318 - 39925 * (1 / 2 : ℝ)))) ^ 2 <
          (Real.sqrt 2 * (284816 - 143425 * (1 / 2 : ℝ))) ^ 2 := by
        simp only [mul_pow]
        rw [Real.sq_sqrt (by norm_num)]
        norm_num
      nlinarith [Real.sqrt_nonneg 2]
    obtain ⟨_, _, _, _, h5_attr, h4_attr, h_las, _⟩ :=
      fiveFirms_equilibrium_stability (k := 9 / 4) (l := 1 / 2) (c := 1)
        (by norm_num) (by norm_num) (by norm_num) zero_lt_one
    exact ⟨hnot_lyap, hnot_las, hnot_attr,
      (h_las hlt_gbalr).2.2.1, h4_attr.mpr hlt_gbalr,
      (h_las hlt_gbalr).1, h5_attr.mpr hlt_gbalr⟩

/-- Strict nested chain of stability regions across all four models
$T_{GB} \subsetneq T_{GBA} \subsetneq T_{GBAL} \subsetneq T_{GBALR}$ (`main.tex` lines
930–935, ): threshold ordering, discrete attractivity inclusions, local
asymptotic stability inclusions, and strict separation witnesses `(3/2, 1/2, 1)`, `(2, 1/2, 1)`,
and `(9/4, 1/2, 1)`. -/
theorem stability_regions_nested_chain :
    (∀ {l : ℝ}, 0 < l → l ≤ 1 →
      Real.sqrt 2 < 9 * (101 * l - 200) / (2 * (252 * l - 505)) ∧
        9 * (101 * l - 200) / (2 * (252 * l - 505)) <
          2 * Real.sqrt 6 * (226 * l - 441) / (512 * l - 1017) ∧
        2 * Real.sqrt 6 * (226 * l - 441) / (512 * l - 1017) <
          Real.sqrt 2 * (284816 - 143425 * l) / (2 * (80318 - 39925 * l))) ∧
      (∀ {k l c : ℝ}, 0 < k → 0 < l → l ≤ 1 → 0 < c →
        (Dynamics.IsDiscreteAttractingPt (mapGB k c) (eqGB c) →
          Dynamics.IsDiscreteAttractingPt (mapGBA k l c) (eqGBA2 c)) ∧
        (Dynamics.IsDiscreteAttractingPt (mapGBA k l c) (eqGBA2 c) →
          Dynamics.IsDiscreteAttractingPt (mapGBAL k l c) (eqGBAL2 c)) ∧
        (Dynamics.IsDiscreteAttractingPt (mapGBAL k l c) (eqGBAL2 c) →
          Dynamics.IsDiscreteAttractingPt (mapGBALR4 k l c) (eqGBALR2 c) ∧
            Dynamics.IsDiscreteAttractingPt (mapGBALR5 k l c) (eqGBALR2_5 c))) ∧
      (∀ {k l c : ℝ}, 0 < k → 0 < l → l ≤ 1 → 0 < c →
        (Dynamics.IsDiscreteLocallyAsymptoticallyStable (mapGB k c) (eqGB c) →
          Dynamics.IsDiscreteLocallyAsymptoticallyStable (mapGBA k l c) (eqGBA2 c)) ∧
        (Dynamics.IsDiscreteLocallyAsymptoticallyStable (mapGBA k l c) (eqGBA2 c) →
          Dynamics.IsDiscreteLocallyAsymptoticallyStable (mapGBAL k l c) (eqGBAL2 c)) ∧
        (Dynamics.IsDiscreteLocallyAsymptoticallyStable (mapGBAL k l c) (eqGBAL2 c) →
          Dynamics.IsDiscreteLocallyAsymptoticallyStable (mapGBALR4 k l c) (eqGBALR2 c) ∧
            Dynamics.IsDiscreteLocallyAsymptoticallyStable (mapGBALR5 k l c) (eqGBALR2_5 c))) ∧
      (¬ Dynamics.IsDiscreteLyapunovStable (mapGB (3 / 2) 1) (eqGB 1) ∧
        ¬ Dynamics.IsDiscreteLocallyAsymptoticallyStable (mapGB (3 / 2) 1) (eqGB 1) ∧
        ¬ Dynamics.IsDiscreteAttractingPt (mapGB (3 / 2) 1) (eqGB 1) ∧
        Dynamics.IsDiscreteLocallyAsymptoticallyStable (mapGBA (3 / 2) (1 / 2) 1) (eqGBA2 1) ∧
        Dynamics.IsDiscreteAttractingPt (mapGBA (3 / 2) (1 / 2) 1) (eqGBA2 1)) ∧
      (¬ Dynamics.IsDiscreteLyapunovStable (mapGBA 2 (1 / 2) 1) (eqGBA2 1) ∧
        ¬ Dynamics.IsDiscreteLocallyAsymptoticallyStable (mapGBA 2 (1 / 2) 1) (eqGBA2 1) ∧
        ¬ Dynamics.IsDiscreteAttractingPt (mapGBA 2 (1 / 2) 1) (eqGBA2 1) ∧
        Dynamics.IsDiscreteLocallyAsymptoticallyStable (mapGBAL 2 (1 / 2) 1) (eqGBAL2 1) ∧
        Dynamics.IsDiscreteAttractingPt (mapGBAL 2 (1 / 2) 1) (eqGBAL2 1)) ∧
      (¬ Dynamics.IsDiscreteLyapunovStable (mapGBAL (9 / 4) (1 / 2) 1) (eqGBAL2 1) ∧
        ¬ Dynamics.IsDiscreteLocallyAsymptoticallyStable
            (mapGBAL (9 / 4) (1 / 2) 1) (eqGBAL2 1) ∧
        ¬ Dynamics.IsDiscreteAttractingPt (mapGBAL (9 / 4) (1 / 2) 1) (eqGBAL2 1) ∧
        Dynamics.IsDiscreteLocallyAsymptoticallyStable
            (mapGBALR4 (9 / 4) (1 / 2) 1) (eqGBALR2 1) ∧
        Dynamics.IsDiscreteAttractingPt (mapGBALR4 (9 / 4) (1 / 2) 1) (eqGBALR2 1) ∧
        Dynamics.IsDiscreteLocallyAsymptoticallyStable
            (mapGBALR5 (9 / 4) (1 / 2) 1) (eqGBALR2_5 1) ∧
        Dynamics.IsDiscreteAttractingPt (mapGBALR5 (9 / 4) (1 / 2) 1) (eqGBALR2_5 1)) := by
  obtain ⟨ht1, ha1, hl1, hw1⟩ := stability_region_GBA_strictly_larger_than_GB
  obtain ⟨ht2, ha2, hl2, hw2⟩ := stability_region_GBAL_strictly_larger_than_GBA
  obtain ⟨ht3, ha3, hl3, hw3⟩ := stability_region_GBALR_strictly_larger_than_GBAL
  exact ⟨fun hl hle ↦ ⟨ht1 hle, ht2 hl hle, ht3 hl hle⟩,
    fun hk hl hle hc ↦ ⟨ha1 hk hl hle hc, ha2 hk hl hle hc, ha3 hk hl hle hc⟩,
    fun hk hl hle hc ↦ ⟨hl1 hk hl hle hc, hl2 hk hl hle hc, hl3 hk hl hle hc⟩,
    hw1, hw2, hw3⟩

end Papers.arxiv_2112_13844
