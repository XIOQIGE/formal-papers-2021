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

public import Papers.arxiv_2112_13844.TriopolyStability
public import Papers.arxiv_2112_13844.FourFirms

import PaperLib.Algebra.Polynomial.SchurCohn
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Four-Firm Local Stability and Comparison with Triopoly (Section 4, Part 2)

This module completes the formalization of Section 4 (`Game of Four Firms`) of Xiaoliang Li,
*Stability analysis of heterogeneous oligopoly games of increasing players with quadratic costs*,
`arXiv:2112.13844v1`, proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

Building on `mapGBAL`, `eqGBAL2`, `jacobianGBALEq`, `hasFDerivAt_mapGBAL_eqGBAL2`,
`charpoly_jacobianGBALEq`, and `cdGBAL1`--`cdGBAL6` in `Papers.arxiv_2112_13844.FourFirms`, we
establish:

## Main declarations

- `schurCohn_dim4_corollary`, `schurCohn_dim4_system_corollary`: 4-dimensional Schur--Cohn
  stability corollary (`\eqref{eq:cd6-stable}`) for monic real
  quartic polynomials and 4D discrete dynamical systems.
- `isDiscreteAttractingPt_mapGBAL_eqGBAL2_iff`: equivalence between
  `Dynamics.IsDiscreteAttractingPt (mapGBAL k l c) (eqGBAL2 c)` and the repaired Schur--Cohn
  inequalities with `cdGBAL3 k l c < 0`.
- `cdGBAL3_sample_point_neg`, `not_cdGBAL3_pos_stability_equiv`: explicit interior stable
  sample-point witness `(55/64, 109/256, 3/2)` and formal refutation of the sign typo
  `CD_{GBAL}^3 > 0` in `\eqref{eq:inequality-6}`.
- `cdGBAL_iff_cdGBAL2`: algebraic reduction of the six Schur--Cohn inequalities to
  $CD_{GBAL}^2 > 0$, i.e., $k\sqrt{c} < \frac{2\sqrt{6}(226 l - 441)}{512 l - 1017}$, for
  $k > 0$, $0 < l \le 1$, and $c > 0$.
- `isDiscreteLocallyAsymptoticallyStable_mapGBAL_eqGBAL2`,
  `not_isDiscreteLyapunovStable_mapGBAL_eqGBAL2_of_gt`, `fourFirms_equilibrium_stability`:
  existence, uniqueness, and full local stability/instability dichotomy of `eqGBAL2 c`.
- `gba_threshold_lt_gbal_threshold`, `stability_region_GBAL_strictly_larger_than_GBA`: strict
  threshold dominance, strict inclusion of the Model GBA stability region inside the Model GBAL
  stability region, and explicit witness `(k, l, c) = (2, 1/2, 1)`.

## Source correspondence

- `main.tex` lines 528–542 (`\eqref{eq:cd6-stable}`): `schurCohn_dim4_corollary`,
  `schurCohn_dim4_system_corollary`.
- `main.tex` lines 545–574 (`\eqref{eq:inequality-6}`):
  `isDiscreteAttractingPt_mapGBAL_eqGBAL2_iff`, `cdGBAL3_sample_point_neg`,
  `not_cdGBAL3_pos_stability_equiv`.
- `main.tex` lines 671–687: `cdGBAL_iff_cdGBAL2`,
  `isDiscreteLocallyAsymptoticallyStable_mapGBAL_eqGBAL2`,
  `not_isDiscreteLyapunovStable_mapGBAL_eqGBAL2_of_gt`, `fourFirms_equilibrium_stability`.
- `main.tex` lines 691–702: `gba_threshold_lt_gbal_threshold`,
  `stability_region_GBAL_strictly_larger_than_GBA`.

## Source notes

- `main.tex` line 548 (`\eqref{eq:inequality-6}`) prints
  `CD_{GBAL}^3 > 0` instead of `CD_{GBAL}^3 < 0`; `cdGBAL3_sample_point_neg` and
  `not_cdGBAL3_pos_stability_equiv` formally refute the printed `CD_{GBAL}^3 > 0` equivalence.
-/

public section

open Polynomial
open scoped Topology Matrix

namespace Papers.arxiv_2112_13844

/-! ### Four-Dimensional Schur--Cohn Stability Corollary -/

/-- Four-dimensional Schur--Cohn polynomial stability criterion: the monic real quartic
polynomial $X^4 + a_3 X^3 + a_2 X^2 + a_1 X + a_0$ has all complex roots in the open unit disk if
and only if the six Schur--Cohn inequalities hold. -/
theorem schurCohn_dim4_corollary (a₃ a₂ a₁ a₀ : ℝ) :
    (Polynomial.X ^ 4 + Polynomial.C a₃ * Polynomial.X ^ 3 +
        Polynomial.C a₂ * Polynomial.X ^ 2 + Polynomial.C a₁ * Polynomial.X +
        Polynomial.C a₀).IsSchur ↔
      1 + a₃ + a₂ + a₁ + a₀ > 0 ∧
        1 - a₃ + a₂ - a₁ + a₀ > 0 ∧
        -a₀ ^ 3 - a₀ ^ 2 * a₂ + a₀ * a₁ * a₃ + a₀ * a₃ ^ 2 -
          a₀ ^ 2 - a₁ ^ 2 - a₁ * a₃ + a₀ + a₂ + 1 > 0 ∧
        a₀ ^ 3 - a₀ ^ 2 * a₂ + a₀ * a₁ * a₃ - a₀ * a₃ ^ 2 -
          a₀ ^ 2 + 2 * a₀ * a₂ - a₁ ^ 2 + a₁ * a₃ - a₀ - a₂ + 1 > 0 ∧
        1 + a₀ > 0 ∧
        1 - a₀ > 0 :=
  Polynomial.schurCohn_deg4_iff a₃ a₂ a₁ a₀

/-- Discrete-time 4-dimensional Jacobian stability criterion: if `E` is a fixed point of
`T : (Fin 4 → ℝ) → (Fin 4 → ℝ)` with Fréchet derivative `J` whose characteristic polynomial is
$X^4 + a_3 X^3 + a_2 X^2 + a_1 X + a_0$, then `E` is a discrete attracting point of `T` if and only
if the six Schur--Cohn inequalities hold, and those inequalities imply local asymptotic stability
of `E`. -/
theorem schurCohn_dim4_system_corollary
    {T : (Fin 4 → ℝ) → (Fin 4 → ℝ)} {E : Fin 4 → ℝ} {J : Matrix (Fin 4) (Fin 4) ℝ}
    {a₃ a₂ a₁ a₀ : ℝ}
    (hfix : T E = E)
    (hT : HasFDerivAt T (Matrix.toLin' J).toContinuousLinearMap E)
    (hchar : J.charpoly =
      Polynomial.X ^ 4 + Polynomial.C a₃ * Polynomial.X ^ 3 +
        Polynomial.C a₂ * Polynomial.X ^ 2 + Polynomial.C a₁ * Polynomial.X +
        Polynomial.C a₀) :
    (Dynamics.IsDiscreteAttractingPt T E ↔
      1 + a₃ + a₂ + a₁ + a₀ > 0 ∧
        1 - a₃ + a₂ - a₁ + a₀ > 0 ∧
        -a₀ ^ 3 - a₀ ^ 2 * a₂ + a₀ * a₁ * a₃ + a₀ * a₃ ^ 2 -
          a₀ ^ 2 - a₁ ^ 2 - a₁ * a₃ + a₀ + a₂ + 1 > 0 ∧
        a₀ ^ 3 - a₀ ^ 2 * a₂ + a₀ * a₁ * a₃ - a₀ * a₃ ^ 2 -
          a₀ ^ 2 + 2 * a₀ * a₂ - a₁ ^ 2 + a₁ * a₃ - a₀ - a₂ + 1 > 0 ∧
        1 + a₀ > 0 ∧
        1 - a₀ > 0) ∧
      ((1 + a₃ + a₂ + a₁ + a₀ > 0 ∧
        1 - a₃ + a₂ - a₁ + a₀ > 0 ∧
        -a₀ ^ 3 - a₀ ^ 2 * a₂ + a₀ * a₁ * a₃ + a₀ * a₃ ^ 2 -
          a₀ ^ 2 - a₁ ^ 2 - a₁ * a₃ + a₀ + a₂ + 1 > 0 ∧
        a₀ ^ 3 - a₀ ^ 2 * a₂ + a₀ * a₁ * a₃ - a₀ * a₃ ^ 2 -
          a₀ ^ 2 + 2 * a₀ * a₂ - a₁ ^ 2 + a₁ * a₃ - a₀ - a₂ + 1 > 0 ∧
        1 + a₀ > 0 ∧
        1 - a₀ > 0) →
        Dynamics.IsDiscreteLocallyAsymptoticallyStable T E) := by
  have hschur : J.IsSchurStable ↔
      1 + a₃ + a₂ + a₁ + a₀ > 0 ∧
        1 - a₃ + a₂ - a₁ + a₀ > 0 ∧
        -a₀ ^ 3 - a₀ ^ 2 * a₂ + a₀ * a₁ * a₃ + a₀ * a₃ ^ 2 -
          a₀ ^ 2 - a₁ ^ 2 - a₁ * a₃ + a₀ + a₂ + 1 > 0 ∧
        a₀ ^ 3 - a₀ ^ 2 * a₂ + a₀ * a₁ * a₃ - a₀ * a₃ ^ 2 -
          a₀ ^ 2 + 2 * a₀ * a₂ - a₁ ^ 2 + a₁ * a₃ - a₀ - a₂ + 1 > 0 ∧
        1 + a₀ > 0 ∧
        1 - a₀ > 0 := by
    rw [Matrix.isSchurStable_iff_isSchur_charpoly, hchar]
    exact schurCohn_dim4_corollary a₃ a₂ a₁ a₀
  refine ⟨(isDiscreteAttractingPt_iff_of_hasFDerivAt hfix hT).trans hschur, fun hcond ↦ ?_⟩
  exact isDiscreteLocallyAsymptoticallyStable_of_hasFDerivAt_schurStable hfix hT
    (hschur.mpr hcond)

/-! ### Schur--Cohn Characterization, Counterexample, and Reduction for Model GBAL -/

/-- Characterization of `Dynamics.IsDiscreteAttractingPt (mapGBAL k l c) (eqGBAL2 c)` for `c > 0`
in terms of the repaired six Schur--Cohn stability quantities. -/
theorem isDiscreteAttractingPt_mapGBAL_eqGBAL2_iff {k l c : ℝ} (hc : 0 < c) :
    Dynamics.IsDiscreteAttractingPt (mapGBAL k l c) (eqGBAL2 c) ↔
      cdGBAL1 k l c > 0 ∧ cdGBAL2 k l c > 0 ∧ cdGBAL3 k l c < 0 ∧
        cdGBAL4 k l c < 0 ∧ cdGBAL5 k l c < 0 ∧ cdGBAL6 k l c > 0 := by
  rw [isDiscreteAttractingPt_iff_of_hasFDerivAt
    (eqGBAL2_isPositiveEquilibrium k l hc).2 (hasFDerivAt_mapGBAL_eqGBAL2 k l hc)]
  exact isSchurStable_jacobianGBALEq_iff (le_of_lt hc)

/-- Concrete counterexample witnessing the sign erratum on `cdGBAL3`: at the interior stable
sample point `(55/64, 109/256, 3/2)`, all standing parameter assumptions hold and `eqGBAL2 (3/2)`
is locally asymptotically stable and attracting under `mapGBAL (55/64) (109/256) (3/2)`, yet
`cdGBAL3 (55/64) (109/256) (3/2) < 0`. -/
theorem cdGBAL3_sample_point_neg :
    (0 : ℝ) < 55 / 64 ∧ (0 : ℝ) < 109 / 256 ∧ (109 / 256 : ℝ) ≤ 1 ∧ (0 : ℝ) < 3 / 2 ∧
      Dynamics.IsDiscreteLocallyAsymptoticallyStable
        (mapGBAL (55 / 64) (109 / 256) (3 / 2)) (eqGBAL2 (3 / 2)) ∧
      Dynamics.IsDiscreteAttractingPt
        (mapGBAL (55 / 64) (109 / 256) (3 / 2)) (eqGBAL2 (3 / 2)) ∧
      cdGBAL3 (55 / 64) (109 / 256) (3 / 2) < 0 := by
  have hsq : Real.sqrt (32 * (3 / 2 : ℝ) / 3) = 4 := by
    have : (32 * (3 / 2 : ℝ) / 3) = 4 ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  have hcd : cdGBAL1 (55 / 64) (109 / 256) (3 / 2) > 0 ∧
      cdGBAL2 (55 / 64) (109 / 256) (3 / 2) > 0 ∧
      cdGBAL3 (55 / 64) (109 / 256) (3 / 2) < 0 ∧
      cdGBAL4 (55 / 64) (109 / 256) (3 / 2) < 0 ∧
      cdGBAL5 (55 / 64) (109 / 256) (3 / 2) < 0 ∧
      cdGBAL6 (55 / 64) (109 / 256) (3 / 2) > 0 := by
    simp only [cdGBAL1_apply, cdGBAL2_apply, cdGBAL3_apply, cdGBAL4_apply,
      cdGBAL5_apply, cdGBAL6_apply, hsq]
    norm_num
  have hschur : (jacobianGBALEq (55 / 64) (109 / 256) (3 / 2)).IsSchurStable :=
    (isSchurStable_jacobianGBALEq_iff (by norm_num)).mpr hcd
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    isDiscreteLocallyAsymptoticallyStable_of_hasFDerivAt_schurStable
      (eqGBAL2_isPositiveEquilibrium (55 / 64) (109 / 256) (by norm_num)).2
      (hasFDerivAt_mapGBAL_eqGBAL2 (55 / 64) (109 / 256) (by norm_num)) hschur,
    (isDiscreteAttractingPt_mapGBAL_eqGBAL2_iff (by norm_num)).mpr hcd, hcd.2.2.1⟩

/-- Formal refutation of the printed sign condition `cdGBAL3 k l c > 0` for discrete attractivity
of `eqGBAL2 c` under `mapGBAL k l c` on `k > 0`, `0 < l ≤ 1`, `c > 0`. -/
theorem not_cdGBAL3_pos_stability_equiv :
    ¬ (∀ {k l c : ℝ}, 0 < k → 0 < l → l ≤ 1 → 0 < c →
      (Dynamics.IsDiscreteAttractingPt (mapGBAL k l c) (eqGBAL2 c) ↔
        cdGBAL1 k l c > 0 ∧ cdGBAL2 k l c > 0 ∧ cdGBAL3 k l c > 0 ∧
        cdGBAL4 k l c < 0 ∧ cdGBAL5 k l c < 0 ∧ cdGBAL6 k l c > 0)) := by
  intro h
  obtain ⟨hk, hl, hl1, hc, _, hattr, hneg⟩ := cdGBAL3_sample_point_neg
  have hpos := (h hk hl hl1 hc).mp hattr
  linarith

private lemma u_lt_seven_of_cdGBAL2_pos {k l c : ℝ} (hl : 0 < l) (hl1 : l ≤ 1)
    (h2 : cdGBAL2 k l c > 0) :
    k * Real.sqrt (32 * c / 3) < 7 := by
  set u : ℝ := k * Real.sqrt (32 * c / 3)
  have hden : 0 < 1017 - 512 * l := by linarith
  have hmul : (1017 - 512 * l) * u < 7056 - 3616 * l := by
    simp only [cdGBAL2_apply] at h2
    dsimp [u]
    linarith
  have h7 : 7056 - 3616 * l < 7 * (1017 - 512 * l) := by linarith
  have hlt : (1017 - 512 * l) * u < (1017 - 512 * l) * 7 := by linarith
  exact (mul_lt_mul_iff_right₀ hden).mp hlt

private lemma cdGBAL3_neg_of_cdGBAL2_pos {k l c : ℝ} (hk : 0 < k) (hl : 0 < l) (hl1 : l ≤ 1)
    (hc : 0 < c) (h2 : cdGBAL2 k l c > 0) :
    cdGBAL3 k l c < 0 := by
  set u : ℝ := k * Real.sqrt (32 * c / 3)
  have hu_pos : 0 < u := by dsimp [u]; positivity
  have hu7 : u < 7 := u_lt_seven_of_cdGBAL2_pos hl hl1 h2
  have hl2 : l ^ 2 ≤ l := by nlinarith
  have hl3 : l ^ 3 ≤ l ^ 2 := by nlinarith
  set B3 : ℝ := 28672 * l ^ 3 - 1062432 * l ^ 2 + 9180054 * l - 12603681
  set B2 : ℝ := -3777536 * l ^ 3 + 179157888 * l ^ 2 - 1194862752 * l + 945483840
  set B1 : ℝ := 116054016 * l ^ 3 - 4248400896 * l ^ 2 - 5573546496 * l + 13237426944
  set B0 : ℝ := -566525952 * l ^ 3 + 11952783360 * l ^ 2 + 47066406912 * l - 133145026560
  have hcd3 : cdGBAL3 k l c = B3 * u ^ 3 + B2 * u ^ 2 + B1 * u + B0 := by
    simp only [cdGBAL3_apply]
    dsimp [u, B3, B2, B1, B0]
    ring
  rw [hcd3]
  set D : ℝ := 1017 - 512 * l
  set N : ℝ := 7056 - 3616 * l
  have hD_pos : 0 < D := by dsimp [D]; linarith
  have hN_pos : 0 < N := by dsimp [N]; linarith
  set umax : ℝ := N / D
  have humax_pos : 0 < umax := div_pos hN_pos hD_pos
  have hu_lt_umax : u < umax := by
    rw [lt_div_iff₀ hD_pos]
    simp only [cdGBAL2_apply] at h2
    dsimp [u, D, N]
    linarith
  have humax_lt7 : umax < 7 := by
    rw [div_lt_iff₀ hD_pos]
    dsimp [D, N]
    linarith
  have hB3_low : -13666113 ≤ B3 := by dsimp [B3]; nlinarith
  have hB2_low : -73998560 ≤ B2 := by dsimp [B2]; nlinarith
  have hB1_low : 3415479552 ≤ B1 := by dsimp [B1]; nlinarith
  have hmono : B3 * u ^ 3 + B2 * u ^ 2 + B1 * u + B0 <
      B3 * umax ^ 3 + B2 * umax ^ 2 + B1 * umax + B0 := by
    have hdiff :
        (B3 * umax ^ 3 + B2 * umax ^ 2 + B1 * umax + B0) -
          (B3 * u ^ 3 + B2 * u ^ 2 + B1 * u + B0) =
          (umax - u) * (B3 * (umax ^ 2 + umax * u + u ^ 2) + B2 * (umax + u) + B1) := by ring
    have hsq_b : umax ^ 2 + umax * u + u ^ 2 ≤ 147 := by nlinarith
    have hlin_b : umax + u ≤ 14 := by linarith
    have h3 : -13666113 * 147 ≤ B3 * (umax ^ 2 + umax * u + u ^ 2) := by nlinarith
    have h2' : -73998560 * 14 ≤ B2 * (umax + u) := by nlinarith
    have hfac_pos : 0 < B3 * (umax ^ 2 + umax * u + u ^ 2) + B2 * (umax + u) + B1 := by linarith
    have hprod_pos :
        0 < (umax - u) * (B3 * (umax ^ 2 + umax * u + u ^ 2) + B2 * (umax + u) + B1) :=
      mul_pos (sub_pos.mpr hu_lt_umax) hfac_pos
    linarith
  have humax_neg : B3 * umax ^ 3 + B2 * umax ^ 2 + B1 * umax + B0 < 0 := by
    have hD3 : 0 < D ^ 3 := pow_pos hD_pos 3
    have hnum : (B3 * umax ^ 3 + B2 * umax ^ 2 + B1 * umax + B0) * D ^ 3 =
        B3 * N ^ 3 + B2 * N ^ 2 * D + B1 * N * D ^ 2 + B0 * D ^ 3 := by
      dsimp [umax]
      field_simp [ne_of_gt hD_pos]
    have hpoly : B3 * N ^ 3 + B2 * N ^ 2 * D + B1 * N * D ^ 2 + B0 * D ^ 3 < 0 := by
      set Q : ℝ :=
        10037667538403328 * l ^ 5 - 1331265894176784384 * l ^ 4 +
          1106275893422063616 * l ^ 3 + 23734344871393099776 * l ^ 2 -
          66434231568647061504 * l + 50059788493592199168
      have hexp : B3 * N ^ 3 + B2 * N ^ 2 * D + B1 * N * D ^ 2 + B0 * D ^ 3 = -l * Q := by
        dsimp [B3, B2, B1, B0, D, N, Q]; ring
      have h1ml : 0 ≤ 1 - l := sub_nonneg.mpr hl1
      have hQ_decomp : Q =
          10037667538403328 * l ^ 5 + 1331265894176784384 * l ^ 3 * (1 - l) +
            23509354870638379008 * l ^ 2 + 224990000754720768 * l ^ 2 * (1 - l) +
            50059788493592199168 * (1 - l) - 16374443075054862336 * l := by
        dsimp [Q]; ring
      have hp2 : 0 ≤ l ^ 2 := sq_nonneg l
      have hp3 : 0 ≤ l ^ 3 := pow_nonneg hl.le 3
      have hp5 : 0 ≤ l ^ 5 := pow_nonneg hl.le 5
      have ht5 : 0 ≤ 10037667538403328 * l ^ 5 := by positivity
      have ht3 : 0 ≤ 1331265894176784384 * l ^ 3 * (1 - l) := by positivity
      have ht2 : 0 ≤ 224990000754720768 * l ^ 2 * (1 - l) := by positivity
      have hQ_pos : 0 < Q := by
        rw [hQ_decomp]
        by_cases hl_case : l ≤ 3 / 4
        · nlinarith only [hl, hl1, h1ml, hl_case, hp2, ht5, ht3, ht2]
        · push Not at hl_case
          nlinarith only [hl, hl1, h1ml, hl_case, hp2, ht5, ht3, ht2]
      rw [hexp]
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hl) hQ_pos
    have hdiv_neg : (B3 * umax ^ 3 + B2 * umax ^ 2 + B1 * umax + B0) * D ^ 3 < 0 := by
      rw [hnum]; exact hpoly
    exact neg_of_mul_neg_left hdiv_neg hD3.le
  linarith

private lemma cdGBAL4_neg_of_cdGBAL2_pos {k l c : ℝ} (hk : 0 < k) (hl : 0 < l) (hl1 : l ≤ 1)
    (hc : 0 < c) (h2 : cdGBAL2 k l c > 0) :
    cdGBAL4 k l c < 0 := by
  set u : ℝ := k * Real.sqrt (32 * c / 3)
  have hu_pos : 0 < u := by dsimp [u]; positivity
  have hu7 : u < 7 := u_lt_seven_of_cdGBAL2_pos hl hl1 h2
  have hl2 : l ^ 2 ≤ l := by nlinarith
  have hl3 : l ^ 3 ≤ l ^ 2 := by nlinarith
  set A3 : ℝ := 3616 * l ^ 3 - 132966 * l ^ 2 - 512973 * l + 1226907
  set A2 : ℝ := -472768 * l ^ 3 + 16419744 * l ^ 2 + 77813136 * l - 83525904
  set A1 : ℝ := -6484992 * l ^ 3 + 276668928 * l ^ 2 + 1145829888 * l - 1868106240
  set A0 : ℝ := 55148544 * l ^ 3 - 1055932416 * l ^ 2 - 6642155520 * l
  have hcd4 : cdGBAL4 k l c = A3 * u ^ 3 + A2 * u ^ 2 + A1 * u + A0 := by
    simp only [cdGBAL4_apply]
    dsimp [u, A3, A2, A1, A0]
    ring
  rw [hcd4]
  have hA3_up : A3 ≤ 1230523 := by dsimp [A3]; nlinarith
  have hA1_neg : A1 < 0 := by dsimp [A1]; nlinarith
  have hA1u_neg : A1 * u < 0 := mul_neg_of_neg_of_pos hA1_neg hu_pos
  have hu2_pos : 0 < u ^ 2 := sq_pos_of_pos hu_pos
  have hu2_lt : u ^ 2 < 49 := by nlinarith
  have hu3_pos : 0 < u ^ 3 := pow_pos hu_pos 3
  have hu3_lt : u ^ 3 < 343 := by nlinarith
  by_cases hl_small : l ≤ 1 / 5
  · have hA2_up : A2 ≤ -67306487 := by dsimp [A2]; nlinarith
    have hfac : A3 * u + A2 < 0 := by nlinarith
    have h32 : A3 * u ^ 3 + A2 * u ^ 2 < 0 := by
      have hid : A3 * u ^ 3 + A2 * u ^ 2 = u ^ 2 * (A3 * u + A2) := by ring
      rw [hid]
      exact mul_neg_of_pos_of_neg hu2_pos hfac
    have hA0_neg : A0 < 0 := by dsimp [A0]; nlinarith
    linarith
  · push Not at hl_small
    have hA2_up : A2 ≤ 10706976 := by dsimp [A2]; nlinarith
    have h3 : A3 * u ^ 3 ≤ 1230523 * 343 := by nlinarith
    have h2' : A2 * u ^ 2 ≤ 10706976 * 49 := by nlinarith
    have hA0_up : A0 ≤ -1317401395 := by dsimp [A0]; nlinarith
    linarith

private lemma cdGBAL2_eq {k l c : ℝ} (hc : 0 < c) :
    cdGBAL2 k l c =
      (4 * Real.sqrt 6 / 3) * ((512 * l - 1017) * (k * Real.sqrt c) -
        2 * Real.sqrt 6 * (226 * l - 441)) := by
  have hsqrt : Real.sqrt (32 * c / 3) = 4 * Real.sqrt 6 * Real.sqrt c / 3 := by
    have hsq : (Real.sqrt (32 * c / 3)) ^ 2 = (4 * Real.sqrt 6 * Real.sqrt c / 3) ^ 2 := by
      rw [Real.sq_sqrt (by positivity), div_pow, mul_pow, mul_pow,
        Real.sq_sqrt (by norm_num), Real.sq_sqrt hc.le]
      ring
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
  simp only [cdGBAL2_apply]
  rw [hsqrt]
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  linear_combination (8 * (226 * l - 441) / 3) * h6

/-- Reduction of the six Schur--Cohn stability inequalities at $E_{GBAL}^2$ to the single
condition $CD_{GBAL}^2 > 0$, equivalently
$k \sqrt{c} < \frac{2\sqrt{6}(226 l - 441)}{512 l - 1017}$. -/
theorem cdGBAL_iff_cdGBAL2 {k l c : ℝ} (hk : 0 < k) (hl : 0 < l) (hl1 : l ≤ 1) (hc : 0 < c) :
    (cdGBAL1 k l c > 0 ∧ cdGBAL2 k l c > 0 ∧ cdGBAL3 k l c < 0 ∧
      cdGBAL4 k l c < 0 ∧ cdGBAL5 k l c < 0 ∧ cdGBAL6 k l c > 0) ↔
      k * Real.sqrt c < 2 * Real.sqrt 6 * (226 * l - 441) / (512 * l - 1017) := by
  have h2_iff : cdGBAL2 k l c > 0 ↔
      k * Real.sqrt c < 2 * Real.sqrt 6 * (226 * l - 441) / (512 * l - 1017) := by
    have hden_neg : 512 * l - 1017 < 0 := by linarith
    rw [cdGBAL2_eq hc]
    have hfac_pos : 0 < 4 * Real.sqrt 6 / 3 := by positivity
    constructor
    · intro hpos
      have hsub : 0 < (512 * l - 1017) * (k * Real.sqrt c) - 2 * Real.sqrt 6 * (226 * l - 441) :=
        (mul_pos_iff_of_pos_left hfac_pos).mp hpos
      have hmul : 2 * Real.sqrt 6 * (226 * l - 441) < (k * Real.sqrt c) * (512 * l - 1017) := by
        linarith [mul_comm (k * Real.sqrt c) (512 * l - 1017)]
      exact (lt_div_iff_of_neg hden_neg).mpr hmul
    · intro hlt
      have hmul : 2 * Real.sqrt 6 * (226 * l - 441) < (k * Real.sqrt c) * (512 * l - 1017) :=
        (lt_div_iff_of_neg hden_neg).mp hlt
      have hsub : 0 < (512 * l - 1017) * (k * Real.sqrt c) - 2 * Real.sqrt 6 * (226 * l - 441) := by
        linarith [mul_comm (k * Real.sqrt c) (512 * l - 1017)]
      exact mul_pos hfac_pos hsub
  constructor
  · rintro ⟨-, h2, -, -, -, -⟩
    exact h2_iff.mp h2
  · intro hlt
    have h2 : cdGBAL2 k l c > 0 := h2_iff.mpr hlt
    have hu_pos : 0 < k * Real.sqrt (32 * c / 3) := by positivity
    have hu7 : k * Real.sqrt (32 * c / 3) < 7 := u_lt_seven_of_cdGBAL2_pos hl hl1 h2
    refine ⟨?_, h2, cdGBAL3_neg_of_cdGBAL2_pos hk hl hl1 hc h2,
      cdGBAL4_neg_of_cdGBAL2_pos hk hl hl1 hc h2, ?_, ?_⟩
    · simp only [cdGBAL1_apply]; positivity
    · simp only [cdGBAL5_apply]; nlinarith
    · simp only [cdGBAL6_apply]; nlinarith

/-! ### Four-Firm Equilibrium Stability Dichotomy and Strict Enlargement over Triopoly -/

/-- Local asymptotic stability of `eqGBAL2 c` under `mapGBAL k l c` when `k > 0`, `0 < l ≤ 1`,
`c > 0`, and $k \sqrt{c} < \frac{2\sqrt{6}(226 l - 441)}{512 l - 1017}$. -/
theorem isDiscreteLocallyAsymptoticallyStable_mapGBAL_eqGBAL2 {k l c : ℝ}
    (hk : 0 < k) (hl : 0 < l) (hl1 : l ≤ 1) (hc : 0 < c)
    (hlt : k * Real.sqrt c < 2 * Real.sqrt 6 * (226 * l - 441) / (512 * l - 1017)) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable (mapGBAL k l c) (eqGBAL2 c) :=
  isDiscreteLocallyAsymptoticallyStable_of_hasFDerivAt_schurStable
    (eqGBAL2_isPositiveEquilibrium k l hc).2 (hasFDerivAt_mapGBAL_eqGBAL2 k l hc)
    ((isSchurStable_jacobianGBALEq_iff hc.le).mpr
      ((cdGBAL_iff_cdGBAL2 hk hl hl1 hc).mpr hlt))

/-- Instability of `eqGBAL2 c` under `mapGBAL k l c` when `0 < l ≤ 1`, `c > 0`, and
$k \sqrt{c} > \frac{2\sqrt{6}(226 l - 441)}{512 l - 1017}$: failure of $CD_{GBAL}^2 > 0$ produces
a real characteristic root $r < -1$, refuting discrete Lyapunov stability. -/
theorem not_isDiscreteLyapunovStable_mapGBAL_eqGBAL2_of_gt {k l c : ℝ}
    (_hl : 0 < l) (hl1 : l ≤ 1) (hc : 0 < c)
    (hgt : 2 * Real.sqrt 6 * (226 * l - 441) / (512 * l - 1017) < k * Real.sqrt c) :
    ¬ Dynamics.IsDiscreteLyapunovStable (mapGBAL k l c) (eqGBAL2 c) := by
  refine not_isDiscreteLyapunovStable_of_hasFDerivAt_charpoly_root
    (eqGBAL2_isPositiveEquilibrium k l hc).2 (hasFDerivAt_mapGBAL_eqGBAL2 k l hc) ?_
  rw [charpoly_jacobianGBALEq]
  dsimp only
  refine exists_complex_root_norm_gt_one_of_quartic _ _ _ _ ?_
  have hsqrt : Real.sqrt (32 * c / 3) = 4 * Real.sqrt (6 * c) / 3 := by
    have hsq : (Real.sqrt (32 * c / 3)) ^ 2 = (4 * Real.sqrt (6 * c) / 3) ^ 2 := by
      rw [Real.sq_sqrt (by positivity), div_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
  have hcd2_neg : cdGBAL2 k l c < 0 := by
    have hden_neg : 512 * l - 1017 < 0 := by linarith
    have hmul : (k * Real.sqrt c) * (512 * l - 1017) < 2 * Real.sqrt 6 * (226 * l - 441) :=
      (div_lt_iff_of_neg hden_neg).mp hgt
    have hsub_neg :
        (512 * l - 1017) * (k * Real.sqrt c) - 2 * Real.sqrt 6 * (226 * l - 441) < 0 := by
      linarith [mul_comm (k * Real.sqrt c) (512 * l - 1017)]
    rw [cdGBAL2_eq hc]
    exact mul_neg_of_pos_of_neg (by positivity) hsub_neg
  have hid :
      1 - (7290 * (k * Real.sqrt (6 * c) / 24) + 810 * l - 1701) / 810 +
        ((7200 * l - 8190) * (k * Real.sqrt (6 * c) / 24) - 910 * l + 963) / 810 -
        ((846 - 1024 * l) * (k * Real.sqrt (6 * c) / 24) + 94 * l - 63) / 810 +
        ((54 - 32 * l) * (k * Real.sqrt (6 * c) / 24) + 6 * l - 9) / 810 =
        (1 / 1620) * cdGBAL2 k l c := by
    simp only [cdGBAL2_apply]
    rw [hsqrt]
    ring
  rw [hid]
  linarith

/-- Existence, uniqueness, and full local stability/instability dichotomy of the positive
equilibrium $E_{GBAL}^2$ of Model GBAL: for `k > 0`, `0 < l ≤ 1`, and `c > 0`, `eqGBAL2 c` is
the unique positive equilibrium of `mapGBAL k l c`, is attracting and locally asymptotically stable
when $k\sqrt{c} < \frac{2\sqrt{6}(226 l - 441)}{512 l - 1017}$, and is not Lyapunov stable when
$k\sqrt{c} > \frac{2\sqrt{6}(226 l - 441)}{512 l - 1017}$. -/
theorem fourFirms_equilibrium_stability {k l c : ℝ} (hk : 0 < k) (hl : 0 < l) (hl1 : l ≤ 1)
    (hc : 0 < c) :
    (∃! E, IsPositiveEquilibrium (mapGBAL k l c) E) ∧
      IsPositiveEquilibrium (mapGBAL k l c) (eqGBAL2 c) ∧
      (Dynamics.IsDiscreteAttractingPt (mapGBAL k l c) (eqGBAL2 c) ↔
        k * Real.sqrt c < 2 * Real.sqrt 6 * (226 * l - 441) / (512 * l - 1017)) ∧
      (k * Real.sqrt c < 2 * Real.sqrt 6 * (226 * l - 441) / (512 * l - 1017) →
        Dynamics.IsDiscreteLocallyAsymptoticallyStable (mapGBAL k l c) (eqGBAL2 c) ∧
          Dynamics.IsDiscreteLyapunovStable (mapGBAL k l c) (eqGBAL2 c)) ∧
      (2 * Real.sqrt 6 * (226 * l - 441) / (512 * l - 1017) < k * Real.sqrt c →
        ¬ Dynamics.IsDiscreteLyapunovStable (mapGBAL k l c) (eqGBAL2 c) ∧
          ¬ Dynamics.IsDiscreteLocallyAsymptoticallyStable (mapGBAL k l c) (eqGBAL2 c)) := by
  refine ⟨⟨eqGBAL2 c, eqGBAL2_isPositiveEquilibrium k l hc,
      fun _ hE ↦ eqGBAL2_unique_positive hk hl hc hE⟩,
    eqGBAL2_isPositiveEquilibrium k l hc,
    (isDiscreteAttractingPt_mapGBAL_eqGBAL2_iff hc).trans (cdGBAL_iff_cdGBAL2 hk hl hl1 hc),
    ?_, ?_⟩
  · intro hlt
    have hlas := isDiscreteLocallyAsymptoticallyStable_mapGBAL_eqGBAL2 hk hl hl1 hc hlt
    exact ⟨hlas, hlas.isDiscreteLyapunovStable⟩
  · intro hgt
    have hnot := not_isDiscreteLyapunovStable_mapGBAL_eqGBAL2_of_gt hl hl1 hc hgt
    exact ⟨hnot, fun hlas ↦ hnot hlas.isDiscreteLyapunovStable⟩

/-- Strict threshold comparison: for every adaptive weight `0 < l ≤ 1`, the four-firm Model GBAL
stability threshold strictly exceeds the three-firm Model GBA stability threshold. -/
theorem gba_threshold_lt_gbal_threshold {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) :
    9 * (101 * l - 200) / (2 * (252 * l - 505)) <
      2 * Real.sqrt 6 * (226 * l - 441) / (512 * l - 1017) := by
  have hl0 : 0 ≤ l := hl.le
  have hd1 : 0 < -(2 * (252 * l - 505)) := by linarith [hl0]
  have hd2 : 0 < -(512 * l - 1017) := by linarith
  conv_lhs => rw [← neg_div_neg_eq]
  conv_rhs => rw [← neg_div_neg_eq]
  rw [div_lt_div_iff₀ hd1 hd2]
  have hsqrt6 : 2449 / 1000 < Real.sqrt 6 := by
    have hsq : ((2449 / 1000 : ℝ)) ^ 2 < (Real.sqrt 6) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg 6]
  set a : ℝ := -227808 * Real.sqrt 6 + 465408
  set b : ℝ := 901048 * Real.sqrt 6 - 1846053
  set d : ℝ := -890820 * Real.sqrt 6 + 1830600
  have ha_neg : a < 0 := by dsimp [a]; linarith
  have hp1_neg : a + b + d < 0 := by dsimp [a, b, d]; linarith
  have hder1_pos : 0 < 2 * a + b := by dsimp [a, b]; linarith
  have h1ml : 0 ≤ 1 - l := sub_nonneg.mpr hl1
  have hquad : a * l ^ 2 + b * l + d < 0 := by
    have hid : a * l ^ 2 + b * l + d =
        (a + b + d) - (2 * a + b) * (1 - l) + a * (1 - l) ^ 2 := by ring
    rw [hid]
    nlinarith [sq_nonneg (1 - l)]
  have hrearr :
      -(9 * (101 * l - 200)) * -(512 * l - 1017) -
        -(2 * Real.sqrt 6 * (226 * l - 441)) * -(2 * (252 * l - 505)) =
        a * l ^ 2 + b * l + d := by
    dsimp [a, b, d]; ring
  linarith

/-- Strict enlargement of the stability region: for every `l ∈ (0, 1]`, the Model GBAL stability
threshold strictly exceeds the Model GBA threshold, both discrete attractivity and local asymptotic
stability of `eqGBA2 c` under `mapGBA k l c` imply the corresponding stability of `eqGBAL2 c`
under `mapGBAL k l c`, and the inclusion is strict as witnessed by `(k, l, c) = (2, 1/2, 1)`. -/
theorem stability_region_GBAL_strictly_larger_than_GBA :
    (∀ {l : ℝ}, 0 < l → l ≤ 1 →
      9 * (101 * l - 200) / (2 * (252 * l - 505)) <
        2 * Real.sqrt 6 * (226 * l - 441) / (512 * l - 1017)) ∧
      (∀ {k l c : ℝ}, 0 < k → 0 < l → l ≤ 1 → 0 < c →
        Dynamics.IsDiscreteAttractingPt (mapGBA k l c) (eqGBA2 c) →
        Dynamics.IsDiscreteAttractingPt (mapGBAL k l c) (eqGBAL2 c)) ∧
      (∀ {k l c : ℝ}, 0 < k → 0 < l → l ≤ 1 → 0 < c →
        Dynamics.IsDiscreteLocallyAsymptoticallyStable (mapGBA k l c) (eqGBA2 c) →
        Dynamics.IsDiscreteLocallyAsymptoticallyStable (mapGBAL k l c) (eqGBAL2 c)) ∧
      (¬ Dynamics.IsDiscreteLyapunovStable (mapGBA 2 (1 / 2) 1) (eqGBA2 1) ∧
        ¬ Dynamics.IsDiscreteLocallyAsymptoticallyStable (mapGBA 2 (1 / 2) 1) (eqGBA2 1) ∧
        ¬ Dynamics.IsDiscreteAttractingPt (mapGBA 2 (1 / 2) 1) (eqGBA2 1) ∧
        Dynamics.IsDiscreteLocallyAsymptoticallyStable (mapGBAL 2 (1 / 2) 1) (eqGBAL2 1) ∧
        Dynamics.IsDiscreteAttractingPt (mapGBAL 2 (1 / 2) 1) (eqGBAL2 1)) := by
  refine ⟨fun hl hl1 ↦ gba_threshold_lt_gbal_threshold hl hl1,
    fun {k l c} hk hl hl1 hc hgba ↦ ?_,
    fun {k l c} hk hl hl1 hc hgba ↦ ?_,
    ?_⟩
  · have hlt : k * Real.sqrt c < 9 * (101 * l - 200) / (2 * (252 * l - 505)) :=
      ((triopoly_equilibrium_stability hk hl hl1 hc).2.2.1).mp hgba
    exact ((fourFirms_equilibrium_stability hk hl hl1 hc).2.2.1).mpr
      (lt_trans hlt (gba_threshold_lt_gbal_threshold hl hl1))
  · have hlyap : Dynamics.IsDiscreteLyapunovStable (mapGBA k l c) (eqGBA2 c) :=
      hgba.isDiscreteLyapunovStable
    have hle : k * Real.sqrt c ≤ 9 * (101 * l - 200) / (2 * (252 * l - 505)) := by
      by_contra hgt
      exact not_isDiscreteLyapunovStable_mapGBA_eqGBA2_of_gt hl hl1 hc
        (not_le.mp hgt) hlyap
    exact ((fourFirms_equilibrium_stability hk hl hl1 hc).2.2.2.1
      (lt_of_le_of_lt hle (gba_threshold_lt_gbal_threshold hl hl1))).1
  · have hgt_gba :
        9 * (101 * (1 / 2 : ℝ) - 200) / (2 * (252 * (1 / 2 : ℝ) - 505)) <
          (2 : ℝ) * Real.sqrt 1 := by
      rw [Real.sqrt_one]
      norm_num
    have hnot_lyap : ¬ Dynamics.IsDiscreteLyapunovStable (mapGBA 2 (1 / 2) 1) (eqGBA2 1) :=
      not_isDiscreteLyapunovStable_mapGBA_eqGBA2_of_gt
        (by norm_num) (by norm_num) zero_lt_one hgt_gba
    have hnot_las :
        ¬ Dynamics.IsDiscreteLocallyAsymptoticallyStable (mapGBA 2 (1 / 2) 1) (eqGBA2 1) :=
      fun h ↦ hnot_lyap h.isDiscreteLyapunovStable
    have hnot_attr : ¬ Dynamics.IsDiscreteAttractingPt (mapGBA 2 (1 / 2) 1) (eqGBA2 1) := by
      have hiff := (triopoly_equilibrium_stability (k := 2) (l := 1 / 2) (c := 1)
        (by norm_num) (by norm_num) (by norm_num) zero_lt_one).2.2.1
      exact hiff.not.mpr (not_lt.mpr hgt_gba.le)
    have hlt_gbal : (2 : ℝ) * Real.sqrt 1 <
        2 * Real.sqrt 6 * (226 * (1 / 2 : ℝ) - 441) / (512 * (1 / 2 : ℝ) - 1017) := by
      rw [Real.sqrt_one, mul_one]
      have hden : (512 * (1 / 2 : ℝ) - 1017) < 0 := by norm_num
      rw [lt_div_iff_of_neg hden]
      have hsq : (761 : ℝ) ^ 2 < (328 * Real.sqrt 6) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      have h761 : (761 : ℝ) < 328 * Real.sqrt 6 := by nlinarith [Real.sqrt_nonneg 6]
      linarith
    have hstab := fourFirms_equilibrium_stability (k := 2) (l := 1 / 2) (c := 1)
      (by norm_num) (by norm_num) (by norm_num) zero_lt_one
    exact ⟨hnot_lyap, hnot_las, hnot_attr,
      (hstab.2.2.2.1 hlt_gbal).1, hstab.2.2.1.mpr hlt_gbal⟩

end Papers.arxiv_2112_13844
