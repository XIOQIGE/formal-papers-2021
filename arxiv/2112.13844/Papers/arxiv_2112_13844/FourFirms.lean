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

public import Papers.arxiv_2112_13844.ReactionCalculus
public import PaperLib.Algebra.Polynomial.SchurCohn
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Four-Firm Heterogeneous Oligopoly Game (Model GBAL)

This module formalizes the four-firm dynamic model (`Game of Four Firms`, Model $T_{GBAL}$), its
equilibrium classification, Jacobian matrix, and Schur–Cohn stability conditions from Section 4 of
Xiaoliang Li, *Stability analysis of heterogeneous oligopoly games of increasing players with
quadratic costs*, `arXiv:2112.13844v1`.

In Model GBAL, firm 1 uses gradient adjustment (`gradientAdj`), firm 2 uses naive best response
(`bestResponse`), firm 3 uses adaptive best-response adjustment with speed $l \in (0, 1]$, and
firm 4 uses the local monopolistic approximation (`lmaUpdate`).

## Main declarations

- `mapGBAL`: discrete-time four-firm iteration map $T_{GBAL}$ (`\eqref{eq:gbal-map}`).
- `eqGBAL1`, `eqGBAL2`: boundary equilibrium
  $E_{GBAL}^1 = (0, 1/\sqrt{9c}, 1/\sqrt{9c}, 1/\sqrt{9c})$ and symmetric positive equilibrium
  $E_{GBAL}^2 = (\sqrt{3/(32c)}, \sqrt{3/(32c)}, \sqrt{3/(32c)}, \sqrt{3/(32c)})$.
- `eqGBAL1_isEquilibrium`, `eqGBAL2_isPositiveEquilibrium`, `eqGBAL2_isEquilibrium`,
  `eqGBAL_classification`, `eqGBAL2_unique_positive`: existence, complete equilibrium
  classification, and uniqueness of the positive equilibrium $E_{GBAL}^2$ for $k > 0$, $l > 0$,
  and $c > 0$.
- `jacobianGBALEq`, `hasFDerivAt_mapGBAL_eqGBAL2`, `charpoly_jacobianGBALEq`: Jacobian matrix
  $J_{GBAL}(E_{GBAL}^2)$, Fréchet differentiability of $T_{GBAL}$ at $E_{GBAL}^2$, and explicit
  characteristic polynomial.
- `cdGBAL1`, `cdGBAL2`, `cdGBAL3`, `cdGBAL4`, `cdGBAL5`, `cdGBAL6`,
  `isSchurStable_jacobianGBALEq_iff`: Schur–Cohn stability quantities and necessary and sufficient
  Schur stability criterion at $E_{GBAL}^2$, repairing the sign typo $CD_{GBAL}^3 > 0$ in
  `\eqref{eq:inequality-6}` (`main.tex` line 548) to $CD_{GBAL}^3 < 0$.
- `table2_sample_points`: exact verification of all 10 sample points in Table 2.

## Source correspondence

- `main.tex` lines 486–497 (`\eqref{eq:gbal-map}`): `mapGBAL`.
- `main.tex` lines 498–514: `eqGBAL1`, `eqGBAL2`,
  `eqGBAL1_isEquilibrium`, `eqGBAL2_isPositiveEquilibrium`, `eqGBAL_classification`,
  `eqGBAL2_unique_positive`.
- `main.tex` lines 515–524: `jacobianGBALEq`,
  `hasFDerivAt_mapGBAL_eqGBAL2`.
- `main.tex` lines 528–574 (`\eqref{eq:cd6-stable}`, `\eqref{eq:inequality-6}`):
  `cdGBAL1`–`cdGBAL6`,
  `isSchurStable_jacobianGBALEq_iff` (building on `Matrix.isSchurStable_fin4_iff_charpoly` in
  `PaperLib.Algebra.Polynomial.SchurCohn`).
- `main.tex` lines 612–669:
  `table2_sample_points`.

## Source notes

- `main.tex` line 548 (`\eqref{eq:inequality-6}`): prints
  `CD_{GBAL}^3 > 0` instead of `CD_{GBAL}^3 < 0` (the third Schur–Cohn quantity in
  `\eqref{eq:cd6-stable}` is equivalent to $CD_{GBAL}^3 < 0$, as reflected in Table 2 and proved
  in `isSchurStable_jacobianGBALEq_iff`).
-/

public section

open Polynomial
open scoped Topology Matrix

namespace Papers.arxiv_2112_13844

/-! ### Four-Firm Iteration Map $T_{GBAL}$ (`\eqref{eq:gbal-map}`) -/

/-- Discrete-time four-firm dynamic system $T_{GBAL}(q_1, q_2, q_3, q_4)$ (`\eqref{eq:gbal-map}`),
combining gradient adjustment (firm 1), naive best response (firm 2), adaptive best response
with speed `l` (firm 3), and local monopolistic approximation (firm 4). -/
@[expose] noncomputable def mapGBAL (k l c : ℝ) (q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![gradientAdj k c (q 0) (q 1 + q 2 + q 3),
    bestResponse c (q 0 + q 2 + q 3),
    (1 - l) * q 2 + l * bestResponse c (q 0 + q 1 + q 3),
    lmaUpdate c (q 3) (q 0 + q 1 + q 2)]

/-- Definitional unfolding of `mapGBAL`. -/
theorem mapGBAL_def :
    mapGBAL = fun k l c q ↦
      ![gradientAdj k c (q 0) (q 1 + q 2 + q 3),
        bestResponse c (q 0 + q 2 + q 3),
        (1 - l) * q 2 + l * bestResponse c (q 0 + q 1 + q 3),
        lmaUpdate c (q 3) (q 0 + q 1 + q 2)] := rfl

/-- First coordinate of `mapGBAL k l c q`. -/
@[simp]
theorem mapGBAL_zero (k l c : ℝ) (q : Fin 4 → ℝ) :
    mapGBAL k l c q 0 = gradientAdj k c (q 0) (q 1 + q 2 + q 3) := rfl

/-- Second coordinate of `mapGBAL k l c q`. -/
@[simp]
theorem mapGBAL_one (k l c : ℝ) (q : Fin 4 → ℝ) :
    mapGBAL k l c q 1 = bestResponse c (q 0 + q 2 + q 3) := rfl

/-- Third coordinate of `mapGBAL k l c q`. -/
@[simp]
theorem mapGBAL_two (k l c : ℝ) (q : Fin 4 → ℝ) :
    mapGBAL k l c q 2 = (1 - l) * q 2 + l * bestResponse c (q 0 + q 1 + q 3) := rfl

/-- Fourth coordinate of `mapGBAL k l c q`. -/
@[simp]
theorem mapGBAL_three (k l c : ℝ) (q : Fin 4 → ℝ) :
    mapGBAL k l c q 3 = lmaUpdate c (q 3) (q 0 + q 1 + q 2) := rfl

/-! ### Equilibria $E_{GBAL}^1, E_{GBAL}^2$ and Classification -/

/-- Boundary equilibrium $E_{GBAL}^1 = \left(0, \frac{1}{\sqrt{9c}}, \frac{1}{\sqrt{9c}},
\frac{1}{\sqrt{9c}}\right)$ of Model GBAL (`main.tex` line 511). -/
@[expose] noncomputable def eqGBAL1 (c : ℝ) : Fin 4 → ℝ :=
  ![0, 1 / Real.sqrt (9 * c), 1 / Real.sqrt (9 * c), 1 / Real.sqrt (9 * c)]

/-- Definitional unfolding of `eqGBAL1`. -/
theorem eqGBAL1_def :
    eqGBAL1 = fun c ↦
      ![0, 1 / Real.sqrt (9 * c), 1 / Real.sqrt (9 * c), 1 / Real.sqrt (9 * c)] := rfl

/-- First coordinate of `eqGBAL1 c`. -/
@[simp]
theorem eqGBAL1_zero (c : ℝ) : eqGBAL1 c 0 = 0 := rfl

/-- Second coordinate of `eqGBAL1 c`. -/
@[simp]
theorem eqGBAL1_one (c : ℝ) : eqGBAL1 c 1 = 1 / Real.sqrt (9 * c) := rfl

/-- Third coordinate of `eqGBAL1 c`. -/
@[simp]
theorem eqGBAL1_two (c : ℝ) : eqGBAL1 c 2 = 1 / Real.sqrt (9 * c) := rfl

/-- Fourth coordinate of `eqGBAL1 c`. -/
@[simp]
theorem eqGBAL1_three (c : ℝ) : eqGBAL1 c 3 = 1 / Real.sqrt (9 * c) := rfl

/-- Symmetric positive equilibrium
$E_{GBAL}^2 = \left(\sqrt{\frac{3}{32c}}, \sqrt{\frac{3}{32c}}, \sqrt{\frac{3}{32c}},
\sqrt{\frac{3}{32c}}\right)$ of Model GBAL (`main.tex` line 512). -/
@[expose] noncomputable def eqGBAL2 (c : ℝ) : Fin 4 → ℝ :=
  ![Real.sqrt (3 / (32 * c)), Real.sqrt (3 / (32 * c)),
    Real.sqrt (3 / (32 * c)), Real.sqrt (3 / (32 * c))]

/-- Definitional unfolding of `eqGBAL2`. -/
theorem eqGBAL2_def :
    eqGBAL2 = fun c ↦
      ![Real.sqrt (3 / (32 * c)), Real.sqrt (3 / (32 * c)),
        Real.sqrt (3 / (32 * c)), Real.sqrt (3 / (32 * c))] := rfl

/-- First coordinate of `eqGBAL2 c`. -/
@[simp]
theorem eqGBAL2_zero (c : ℝ) : eqGBAL2 c 0 = Real.sqrt (3 / (32 * c)) := rfl

/-- Second coordinate of `eqGBAL2 c`. -/
@[simp]
theorem eqGBAL2_one (c : ℝ) : eqGBAL2 c 1 = Real.sqrt (3 / (32 * c)) := rfl

/-- Third coordinate of `eqGBAL2 c`. -/
@[simp]
theorem eqGBAL2_two (c : ℝ) : eqGBAL2 c 2 = Real.sqrt (3 / (32 * c)) := rfl

/-- Fourth coordinate of `eqGBAL2 c`. -/
@[simp]
theorem eqGBAL2_three (c : ℝ) : eqGBAL2 c 3 = Real.sqrt (3 / (32 * c)) := rfl

/-- Every coordinate of `eqGBAL2 c` is strictly positive when `c > 0`. -/
theorem eqGBAL2_pos {c : ℝ} (hc : 0 < c) : ∀ i, 0 < eqGBAL2 c i := by
  intro i
  fin_cases i <;> dsimp [eqGBAL2] <;> positivity

private lemma eqGBAL1_br {c : ℝ} (hc : 0 < c) :
    bestResponse c (0 + 1 / Real.sqrt (9 * c) + 1 / Real.sqrt (9 * c)) =
      1 / Real.sqrt (9 * c) := by
  set r : ℝ := 1 / Real.sqrt (9 * c)
  have hr : 0 < r := by dsimp [r]; positivity
  have hrel : 2 * c * (3 : ℝ) ^ 2 * r ^ 2 = (3 : ℝ) - 1 := by
    dsimp [r]
    rw [one_div_pow, Real.sq_sqrt (by positivity)]
    field_simp [ne_of_gt hc]
    norm_num
  have hbr := bestResponse_symm_eq (n := 3) hc hr (by norm_num) hrel
  convert hbr using 2
  push_cast
  ring

/-- `eqGBAL1 c` is an economically admissible equilibrium of `mapGBAL k l c` for all `k, l`
and `c > 0`. -/
theorem eqGBAL1_isEquilibrium (k l : ℝ) {c : ℝ} (hc : 0 < c) :
    IsEquilibrium (mapGBAL k l c) (eqGBAL1 c) := by
  set r : ℝ := 1 / Real.sqrt (9 * c)
  have hr : 0 < r := by dsimp [r]; positivity
  have hr_sq : 9 * c * r ^ 2 = 1 := by
    dsimp [r]
    rw [one_div_pow, Real.sq_sqrt (by positivity)]
    field_simp [ne_of_gt hc]
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [eqGBAL1]
  · simp only [Fin.sum_univ_four, eqGBAL1_zero, eqGBAL1_one, eqGBAL1_two, eqGBAL1_three]
    change 0 < 0 + r + r + r
    linarith
  · ext i
    fin_cases i
    · simp [mapGBAL_zero, eqGBAL1, gradientAdj_apply]
    · dsimp [mapGBAL, eqGBAL1]
      exact eqGBAL1_br hc
    · dsimp [mapGBAL, eqGBAL1]
      rw [eqGBAL1_br hc]
      ring
    · dsimp [mapGBAL, eqGBAL1]
      change (2 * r + (0 + r + r)) / (2 * (1 + c * (r + (0 + r + r)) ^ 2)) = r
      have hden : 2 * (1 + c * (r + (0 + r + r)) ^ 2) ≠ 0 := by positivity
      rw [div_eq_iff hden]
      have hsum : (r + (0 + r + r)) ^ 2 = 9 * r ^ 2 := by ring
      rw [hsum]
      linear_combination -2 * r * hr_sq

private lemma eqGBAL2_br {c : ℝ} (hc : 0 < c) :
    bestResponse c
        (Real.sqrt (3 / (32 * c)) + Real.sqrt (3 / (32 * c)) + Real.sqrt (3 / (32 * c))) =
      Real.sqrt (3 / (32 * c)) := by
  set s : ℝ := Real.sqrt (3 / (32 * c))
  have hs : 0 < s := by dsimp [s]; positivity
  have hrel : 2 * c * (4 : ℝ) ^ 2 * s ^ 2 = (4 : ℝ) - 1 := by
    dsimp [s]
    rw [Real.sq_sqrt (by positivity)]
    field_simp [ne_of_gt hc]
    norm_num
  have hbr := bestResponse_symm_eq (n := 4) hc hs (by norm_num) hrel
  convert hbr using 2
  push_cast
  ring

/-- `eqGBAL2 c` is a strictly positive equilibrium of `mapGBAL k l c` for all `k, l` and `c > 0`. -/
theorem eqGBAL2_isPositiveEquilibrium (k l : ℝ) {c : ℝ} (hc : 0 < c) :
    IsPositiveEquilibrium (mapGBAL k l c) (eqGBAL2 c) := by
  refine ⟨eqGBAL2_pos hc, ?_⟩
  set s : ℝ := Real.sqrt (3 / (32 * c))
  have hs : 0 < s := by dsimp [s]; positivity
  have hs_sq : 32 * c * s ^ 2 = 3 := by
    dsimp [s]
    rw [Real.sq_sqrt (by positivity)]
    field_simp [ne_of_gt hc]
  ext i
  fin_cases i
  · dsimp [mapGBAL, eqGBAL2]
    change s + k * s * ((s + s + s) / (s + (s + s + s)) ^ 2 - 2 * c * s) = s
    have h4s : s + (s + s + s) ≠ 0 := by positivity
    have hmar : (s + s + s) / (s + (s + s + s)) ^ 2 - 2 * c * s = 0 := by
      rw [sub_eq_zero, div_eq_iff (pow_ne_zero 2 h4s)]
      linear_combination -s * hs_sq
    rw [hmar]
    ring
  · dsimp [mapGBAL, eqGBAL2]
    exact eqGBAL2_br hc
  · dsimp [mapGBAL, eqGBAL2]
    rw [eqGBAL2_br hc]
    ring
  · dsimp [mapGBAL, eqGBAL2]
    change (2 * s + (s + s + s)) / (2 * (1 + c * (s + (s + s + s)) ^ 2)) = s
    have hden : 2 * (1 + c * (s + (s + s + s)) ^ 2) ≠ 0 := by positivity
    rw [div_eq_iff hden]
    have hsum : (s + (s + s + s)) ^ 2 = 16 * s ^ 2 := by ring
    rw [hsum]
    linear_combination -s * hs_sq

/-- `eqGBAL2 c` is an economically admissible equilibrium of `mapGBAL k l c` for all `k, l`
and `c > 0`. -/
theorem eqGBAL2_isEquilibrium (k l : ℝ) {c : ℝ} (hc : 0 < c) :
    IsEquilibrium (mapGBAL k l c) (eqGBAL2 c) :=
  (eqGBAL2_isPositiveEquilibrium k l hc).isEquilibrium

/-- Complete classification of economically admissible equilibria of `mapGBAL k l c` when
`k > 0`, `l > 0`, and `c > 0`: every equilibrium equals either `eqGBAL1 c` or `eqGBAL2 c`. -/
theorem eqGBAL_classification {k l c : ℝ} {q : Fin 4 → ℝ} (hk : 0 < k) (hl : 0 < l)
    (hc : 0 < c) :
    IsEquilibrium (mapGBAL k l c) q ↔ q = eqGBAL1 c ∨ q = eqGBAL2 c := by
  refine ⟨fun hq ↦ ?_, ?_⟩
  · obtain ⟨hq_nonneg, hq_sum, hfix⟩ := hq
    set Q : ℝ := q 0 + q 1 + q 2 + q 3
    have hQ_pos : 0 < Q := by simpa [Q, Fin.sum_univ_four, add_assoc] using hq_sum
    have hfix0 : gradientAdj k c (q 0) (q 1 + q 2 + q 3) = q 0 := by
      simpa [mapGBAL_zero] using congr_fun hfix 0
    have hfix1 : bestResponse c (q 0 + q 2 + q 3) = q 1 := by
      simpa [mapGBAL_one] using congr_fun hfix 1
    have hfix2 : (1 - l) * q 2 + l * bestResponse c (q 0 + q 1 + q 3) = q 2 := by
      simpa [mapGBAL_two] using congr_fun hfix 2
    have hfix3 : lmaUpdate c (q 3) (q 0 + q 1 + q 2) = q 3 := by
      simpa [mapGBAL_three] using congr_fun hfix 3
    have hbr2 : bestResponse c (q 0 + q 1 + q 3) = q 2 := by
      have hmul : l * (bestResponse c (q 0 + q 1 + q 3) - q 2) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (ne_of_gt hl))
    have hrel3 : Q = q 3 * (1 + 2 * c * Q ^ 2) := by
      rw [lmaUpdate_apply] at hfix3
      have hQeq : q 3 + (q 0 + q 1 + q 2) = Q := by dsimp [Q]; ring
      rw [hQeq] at hfix3
      have hden : 2 * (1 + c * Q ^ 2) ≠ 0 := by positivity
      have hmul : 2 * q 3 + (q 0 + q 1 + q 2) = q 3 * (2 * (1 + c * Q ^ 2)) :=
        (div_eq_iff hden).mp hfix3
      dsimp [Q] at hmul ⊢; linarith
    have hfac_pos : 0 < 1 + 2 * c * Q ^ 2 := by positivity
    have hq3_pos : 0 < q 3 := by nlinarith
    have hq023_pos : 0 < q 0 + q 2 + q 3 := by linarith [hq_nonneg 0, hq_nonneg 2]
    have hq013_pos : 0 < q 0 + q 1 + q 3 := by linarith [hq_nonneg 0, hq_nonneg 1]
    have hq1_pos : 0 < q 1 := by rw [← hfix1]; exact bestResponse_pos hc hq023_pos
    have hrel1 : Q = q 1 * (1 + 2 * c * Q ^ 2) := by
      have hspec := bestResponse_spec hc hq023_pos
      rw [hfix1] at hspec
      have hQeq : q 1 + (q 0 + q 2 + q 3) = Q := by dsimp [Q]; ring
      rw [hQeq] at hspec; dsimp [Q]; linarith
    have hrel2 : Q = q 2 * (1 + 2 * c * Q ^ 2) := by
      have hspec := bestResponse_spec hc hq013_pos
      rw [hbr2] at hspec
      have hQeq : q 2 + (q 0 + q 1 + q 3) = Q := by dsimp [Q]; ring
      rw [hQeq] at hspec; dsimp [Q]; linarith
    have h12 : q 1 = q 2 := mul_right_cancel₀ (ne_of_gt hfac_pos) (hrel1.symm.trans hrel2)
    have h13 : q 1 = q 3 := mul_right_cancel₀ (ne_of_gt hfac_pos) (hrel1.symm.trans hrel3)
    by_cases hq0_zero : q 0 = 0
    · left
      have hQ3 : Q = 3 * q 1 := by dsimp [Q]; linarith
      have hsq : 9 * c * q 1 ^ 2 = 1 := by
        have h1 : 3 * q 1 = q 1 * (1 + 2 * c * (3 * q 1) ^ 2) := by simpa [hQ3] using hrel1
        have h2 : q 1 * (9 * c * q 1 ^ 2 - 1) = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (ne_of_gt hq1_pos))
      have hq1_val : q 1 = 1 / Real.sqrt (9 * c) := by
        have hsq' : q 1 ^ 2 = (1 / Real.sqrt (9 * c)) ^ 2 := by
          rw [one_div_pow, Real.sq_sqrt (by positivity)]; field_simp [ne_of_gt hc]; linarith
        exact (sq_eq_sq₀ (le_of_lt hq1_pos) (by positivity)).mp hsq'
      ext i
      fin_cases i
      · simp [hq0_zero]
      · simp [hq1_val]
      · simp [← h12, hq1_val]
      · simp [← h13, hq1_val]
    · right
      have hq0_pos : 0 < q 0 := lt_of_le_of_ne (hq_nonneg 0) (Ne.symm hq0_zero)
      have hrel0 : Q = q 0 * (1 + 2 * c * Q ^ 2) := by
        rw [gradientAdj_apply] at hfix0
        have hprod :
            k * q 0 * ((q 1 + q 2 + q 3) / (q 0 + (q 1 + q 2 + q 3)) ^ 2 - 2 * c * q 0) = 0 := by
          linarith
        have hbr : (q 1 + q 2 + q 3) / Q ^ 2 - 2 * c * q 0 = 0 := by
          have h' := (mul_eq_zero.mp hprod).resolve_left (by positivity)
          have hQeq : q 0 + (q 1 + q 2 + q 3) = Q := by dsimp [Q]; ring
          rwa [hQeq] at h'
        have hdiv : (q 1 + q 2 + q 3) / Q ^ 2 = 2 * c * q 0 := sub_eq_zero.mp hbr
        have h1 : q 1 + q 2 + q 3 = 2 * c * q 0 * Q ^ 2 := by
          calc
            q 1 + q 2 + q 3 = ((q 1 + q 2 + q 3) / Q ^ 2) * Q ^ 2 := by
              field_simp [ne_of_gt hQ_pos]
            _ = 2 * c * q 0 * Q ^ 2 := by rw [hdiv]
        dsimp [Q]; linarith
      have h01 : q 0 = q 1 := mul_right_cancel₀ (ne_of_gt hfac_pos) (hrel0.symm.trans hrel1)
      have hQ4 : Q = 4 * q 0 := by dsimp [Q]; linarith
      have hsq : 32 * c * q 0 ^ 2 = 3 := by
        have h1 : 4 * q 0 = q 0 * (1 + 2 * c * (4 * q 0) ^ 2) := by simpa [hQ4] using hrel0
        have h2 : q 0 * (32 * c * q 0 ^ 2 - 3) = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (ne_of_gt hq0_pos))
      have hq0_val : q 0 = Real.sqrt (3 / (32 * c)) := by
        have hsq' : q 0 ^ 2 = (Real.sqrt (3 / (32 * c))) ^ 2 := by
          rw [Real.sq_sqrt (by positivity)]; field_simp [ne_of_gt hc]; linarith
        exact (sq_eq_sq₀ (le_of_lt hq0_pos) (by positivity)).mp hsq'
      ext i
      fin_cases i
      · exact hq0_val
      · simp [← h01, hq0_val]
      · simp [← h01, ← h12, hq0_val]
      · simp [← h01, ← h13, hq0_val]
  · rintro (rfl | rfl)
    · exact eqGBAL1_isEquilibrium k l hc
    · exact eqGBAL2_isEquilibrium k l hc

/-- Uniqueness of the positive equilibrium of Model GBAL (`main.tex` line 515): for `k > 0`,
`l > 0`, and `c > 0`, every strictly positive equilibrium `q` of `mapGBAL k l c` equals
`eqGBAL2 c`. -/
theorem eqGBAL2_unique_positive {k l c : ℝ} {q : Fin 4 → ℝ} (hk : 0 < k) (hl : 0 < l)
    (hc : 0 < c) (hq : IsPositiveEquilibrium (mapGBAL k l c) q) :
    q = eqGBAL2 c := by
  rcases (eqGBAL_classification hk hl hc).mp hq.isEquilibrium with rfl | rfl
  · exact absurd (hq.1 0) (by simp)
  · rfl

/-! ### Jacobian Matrix $J_{GBAL}(E_{GBAL}^2)$ and Fréchet Derivative -/

/-- Jacobian matrix $J_{GBAL}(E_{GBAL}^2)$ of Model GBAL evaluated at the positive equilibrium
$E_{GBAL}^2$ (`main.tex` lines 517–523). -/
@[expose] noncomputable def jacobianGBALEq (k l c : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![1 - 3 * k * Real.sqrt (6 * c) / 8, -k * Real.sqrt (6 * c) / 24,
      -k * Real.sqrt (6 * c) / 24, -k * Real.sqrt (6 * c) / 24],
    ![-1 / 9, 0, -1 / 9, -1 / 9],
    ![-l / 9, -l / 9, 1 - l, -l / 9],
    ![-1 / 10, -1 / 10, -1 / 10, 1 / 10]]

/-- Definitional unfolding of `jacobianGBALEq`. -/
theorem jacobianGBALEq_def :
    jacobianGBALEq = fun k l c ↦
      ![![1 - 3 * k * Real.sqrt (6 * c) / 8, -k * Real.sqrt (6 * c) / 24,
          -k * Real.sqrt (6 * c) / 24, -k * Real.sqrt (6 * c) / 24],
        ![-1 / 9, 0, -1 / 9, -1 / 9],
        ![-l / 9, -l / 9, 1 - l, -l / 9],
        ![-1 / 10, -1 / 10, -1 / 10, 1 / 10]] := rfl

private lemma sqrt_three_div_32_rel {c : ℝ} (hc : 0 < c) :
    c * Real.sqrt (3 / (32 * c)) = Real.sqrt (6 * c) / 8 ∧
      32 * c * (Real.sqrt (3 / (32 * c))) ^ 2 = 3 := by
  set s : ℝ := Real.sqrt (3 / (32 * c))
  have hs_pos : 0 < s := by dsimp [s]; positivity
  have hs_sq : 32 * c * s ^ 2 = 3 := by
    dsimp [s]; rw [Real.sq_sqrt (by positivity)]; field_simp [ne_of_gt hc]
  have hcs : c * s = Real.sqrt (6 * c) / 8 := by
    have hsq : (c * s) ^ 2 = (Real.sqrt (6 * c) / 8) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by positivity)]
      calc
        (c * s) ^ 2 = c * (32 * c * s ^ 2) / 32 := by ring
        _ = c * 3 / 32 := by rw [hs_sq]
        _ = 6 * c / 8 ^ 2 := by ring
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
  exact ⟨hcs, hs_sq⟩

/-- Total Fréchet derivative of `mapGBAL k l c` at the positive equilibrium `eqGBAL2 c` for
`c > 0` (`main.tex` lines 515–524). -/
theorem hasFDerivAt_mapGBAL_eqGBAL2 (k l : ℝ) {c : ℝ} (hc : 0 < c) :
    HasFDerivAt (mapGBAL k l c) (Matrix.toLin' (jacobianGBALEq k l c)).toContinuousLinearMap
      (eqGBAL2 c) := by
  let p0 : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 4)
  let p1 : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (1 : Fin 4)
  let p2 : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (2 : Fin 4)
  let p3 : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (3 : Fin 4)
  have hp0 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ x 0) p0 (eqGBAL2 c) := p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ x 1) p1 (eqGBAL2 c) := p1.hasFDerivAt
  have hp2 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ x 2) p2 (eqGBAL2 c) := p2.hasFDerivAt
  have hp3 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ x 3) p3 (eqGBAL2 c) := p3.hasFDerivAt
  set s : ℝ := Real.sqrt (3 / (32 * c))
  have hs_pos : 0 < s := by dsimp [s]; positivity
  obtain ⟨hcs, hs_sq⟩ := sqrt_three_div_32_rel hc
  have hbr_deriv : HasStrictDerivAt (bestResponse c) (-1 / 9) (s + s + s) := by
    have hrel : 2 * c * (4 : ℝ) ^ 2 * s ^ 2 = (4 : ℝ) - 1 := by linarith
    have hd := hasStrictDerivAt_bestResponse_symm_eq (n := 4) hc hs_pos (by norm_num) hrel
    convert hd using 1 <;> ring
  have hcoord0 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ mapGBAL k l c x 0)
      ((1 - 3 * k * Real.sqrt (6 * c) / 8) • p0 + (-k * Real.sqrt (6 * c) / 24) • (p1 + p2 + p3))
      (eqGBAL2 c) := by
    have hg := hasFDerivAt_gradientAdj (k := k) (c := c) hp0 ((hp1.add hp2).add hp3)
      (by simp only [eqGBAL2_zero]; change s + (s + s + s) ≠ 0; positivity)
    convert hg using 1
    · ext x; simp [mapGBAL_zero]
    · simp only [eqGBAL2_zero]
      change (1 - 3 * k * Real.sqrt (6 * c) / 8) • p0 +
          (-k * Real.sqrt (6 * c) / 24) • (p1 + p2 + p3) =
        (1 + k * (s + s + s) * ((s + s + s - s) / (s + (s + s + s)) ^ 3) - 4 * c * k * s) • p0 +
          (k * s * ((s - (s + s + s)) / (s + (s + s + s)) ^ 3)) • (p1 + p2 + p3)
      have h4s3 : (s + (s + s + s)) ^ 3 ≠ 0 := by positivity
      have ha1 : (s + s + s) * ((s + s + s - s) / (s + (s + s + s)) ^ 3) = c * s := by
        rw [← mul_div_assoc, div_eq_iff h4s3]
        calc (s + s + s) * (s + s + s - s) = 2 * (32 * c * s ^ 2) * s ^ 2 := by rw [hs_sq]; ring
          _ = c * s * (s + (s + s + s)) ^ 3 := by ring
      have hb1 : s * ((s - (s + s + s)) / (s + (s + s + s)) ^ 3) = -(c * s) / 3 := by
        rw [← mul_div_assoc, div_eq_iff h4s3]
        calc s * (s - (s + s + s)) = -(2 / 3) * (32 * c * s ^ 2) * s ^ 2 := by rw [hs_sq]; ring
          _ = -(c * s) / 3 * (s + (s + s + s)) ^ 3 := by ring
      have ha : 1 + k * (s + s + s) * ((s + s + s - s) / (s + (s + s + s)) ^ 3) - 4 * c * k * s =
          1 - 3 * k * Real.sqrt (6 * c) / 8 := by
        rw [show 1 + k * (s + s + s) * ((s + s + s - s) / (s + (s + s + s)) ^ 3) - 4 * c * k * s =
          1 + k * ((s + s + s) * ((s + s + s - s) / (s + (s + s + s)) ^ 3)) - 4 * k * (c * s) by
            ring, ha1, hcs]
        ring
      have hb : k * s * ((s - (s + s + s)) / (s + (s + s + s)) ^ 3) =
          -k * Real.sqrt (6 * c) / 24 := by
        rw [mul_assoc, hb1, hcs]
        ring
      rw [ha, hb]
  have hcoord1 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ mapGBAL k l c x 1)
      ((-1 / 9 : ℝ) • (p0 + p2 + p3)) (eqGBAL2 c) := by
    have hd : HasDerivAt (bestResponse c) (-1 / 9) (eqGBAL2 c 0 + eqGBAL2 c 2 + eqGBAL2 c 3) :=
      hbr_deriv.hasDerivAt
    convert hd.comp_hasFDerivAt (eqGBAL2 c) ((hp0.add hp2).add hp3) using 1
    ext x; simp [mapGBAL_one]
  have hcoord2 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ mapGBAL k l c x 2)
      ((1 - l) • p2 + l • ((-1 / 9 : ℝ) • (p0 + p1 + p3))) (eqGBAL2 c) := by
    have hd : HasDerivAt (bestResponse c) (-1 / 9) (eqGBAL2 c 0 + eqGBAL2 c 1 + eqGBAL2 c 3) :=
      hbr_deriv.hasDerivAt
    have hbr2 := hd.comp_hasFDerivAt (eqGBAL2 c) ((hp0.add hp1).add hp3)
    convert (hp2.const_mul (1 - l)).add (hbr2.const_mul l) using 1
    ext x; simp [mapGBAL_two]
  have hcoord3 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ mapGBAL k l c x 3)
      ((1 / 10 : ℝ) • p3 + (-1 / 10 : ℝ) • (p0 + p1 + p2)) (eqGBAL2 c) := by
    have hlma := hasFDerivAt_lmaUpdate (c := c) hp3 ((hp0.add hp1).add hp2)
      (by simp only [eqGBAL2_three]; change 1 + c * (s + (s + s + s)) ^ 2 ≠ 0; positivity)
    convert hlma using 1
    · ext x; simp [mapGBAL_three]
    · simp only [eqGBAL2_three]
      change (1 / 10 : ℝ) • p3 + (-1 / 10 : ℝ) • (p0 + p1 + p2) =
        ((1 + c * (s + (s + s + s)) ^ 2 - c * (2 * s + (s + s + s)) * (s + (s + s + s))) /
            (1 + c * (s + (s + s + s)) ^ 2) ^ 2) • p3 +
          ((1 + c * (s + (s + s + s)) ^ 2 - 2 * c * (2 * s + (s + s + s)) * (s + (s + s + s))) /
            (2 * (1 + c * (s + (s + s + s)) ^ 2) ^ 2)) • (p0 + p1 + p2)
      have hden_sq : (1 + c * (s + (s + s + s)) ^ 2) ^ 2 ≠ 0 := by positivity
      have hden2_sq : 2 * (1 + c * (s + (s + s + s)) ^ 2) ^ 2 ≠ 0 := by positivity
      have hs4 : (32 * c * s ^ 2) ^ 2 = 9 := by rw [hs_sq]; norm_num
      have ha : (1 + c * (s + (s + s + s)) ^ 2 - c * (2 * s + (s + s + s)) * (s + (s + s + s))) /
          (1 + c * (s + (s + s + s)) ^ 2) ^ 2 = 1 / 10 := by
        rw [div_eq_div_iff hden_sq (by norm_num)]
        have hexp :
            10 * (1 + c * (s + (s + s + s)) ^ 2 - c * (2 * s + (s + s + s)) * (s + (s + s + s))) -
              1 * (1 + c * (s + (s + s + s)) ^ 2) ^ 2 =
              (36 - 9 * (32 * c * s ^ 2) - (32 * c * s ^ 2) ^ 2) / 4 := by ring
        linarith [hs_sq, hs4]
      have hb : (1 + c * (s + (s + s + s)) ^ 2 -
          2 * c * (2 * s + (s + s + s)) * (s + (s + s + s))) /
          (2 * (1 + c * (s + (s + s + s)) ^ 2) ^ 2) = -1 / 10 := by
        rw [div_eq_div_iff hden2_sq (by norm_num)]
        have hexp :
            10 * (1 + c * (s + (s + s + s)) ^ 2 -
                2 * c * (2 * s + (s + s + s)) * (s + (s + s + s))) -
              (-1) * (2 * (1 + c * (s + (s + s + s)) ^ 2) ^ 2) =
              (24 - 11 * (32 * c * s ^ 2) + (32 * c * s ^ 2) ^ 2) / 2 := by ring
        linarith [hs_sq, hs4]
      rw [ha, hb]
  have hpi : HasFDerivAt (mapGBAL k l c)
      (ContinuousLinearMap.pi ![
        (1 - 3 * k * Real.sqrt (6 * c) / 8) • p0 + (-k * Real.sqrt (6 * c) / 24) • (p1 + p2 + p3),
        (-1 / 9 : ℝ) • (p0 + p2 + p3),
        (1 - l) • p2 + l • ((-1 / 9 : ℝ) • (p0 + p1 + p3)),
        (1 / 10 : ℝ) • p3 + (-1 / 10 : ℝ) • (p0 + p1 + p2)]) (eqGBAL2 c) := by
    rw [hasFDerivAt_pi]
    intro i; fin_cases i <;> [simpa using hcoord0; simpa using hcoord1;
      simpa using hcoord2; simpa using hcoord3]
  convert hpi using 1
  ext v i
  rw [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply', Matrix.mulVecLin_apply]
  dsimp [Matrix.mulVec, dotProduct, p0, p1, p2, p3, jacobianGBALEq]
  fin_cases i <;> simp [Fin.sum_univ_four] <;> ring

/-! ### Characteristic Polynomial and 4D Schur–Cohn Criteria -/

private theorem charpoly_of_entries (a00 a01 a02 a03 a10 a11 a12 a13
    a20 a21 a22 a23 a30 a31 a32 a33 : ℝ) :
    Matrix.charpoly
      !![a00, a01, a02, a03; a10, a11, a12, a13; a20, a21, a22, a23; a30, a31, a32, a33] =
      X ^ 4 + C (-(a00 + a11 + a22 + a33)) * X ^ 3 +
      C ((a00 * a11 - a01 * a10) + (a00 * a22 - a02 * a20) +
        (a00 * a33 - a03 * a30) + (a11 * a22 - a12 * a21) +
        (a11 * a33 - a13 * a31) + (a22 * a33 - a23 * a32)) * X ^ 2 +
      C (-((a11 * (a22 * a33 - a23 * a32) - a12 * (a21 * a33 - a23 * a31) +
          a13 * (a21 * a32 - a22 * a31)) +
        (a00 * (a22 * a33 - a23 * a32) - a02 * (a20 * a33 - a23 * a30) +
          a03 * (a20 * a32 - a22 * a30)) +
        (a00 * (a11 * a33 - a13 * a31) - a01 * (a10 * a33 - a13 * a30) +
          a03 * (a10 * a31 - a11 * a30)) +
        (a00 * (a11 * a22 - a12 * a21) - a01 * (a10 * a22 - a12 * a20) +
          a02 * (a10 * a21 - a11 * a20)))) * X +
      C (Matrix.det
        !![a00, a01, a02, a03; a10, a11, a12, a13; a20, a21, a22, a23; a30, a31, a32, a33]) := by
  rw [Matrix.charpoly, Matrix.det_succ_row_zero, Matrix.det_succ_row_zero,
    Fin.sum_univ_four, Fin.sum_univ_four]
  dsimp [Matrix.charmatrix, Matrix.diagonal]
  simp [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
  ring

/-- Explicit characteristic polynomial of `jacobianGBALEq k l c`. -/
theorem charpoly_jacobianGBALEq (k l c : ℝ) :
    (jacobianGBALEq k l c).charpoly =
      let α : ℝ := k * Real.sqrt (6 * c) / 24
      X ^ 4 + C ((7290 * α + 810 * l - 1701) / 810) * X ^ 3 +
        C (((7200 * l - 8190) * α - 910 * l + 963) / 810) * X ^ 2 +
        C (((846 - 1024 * l) * α + 94 * l - 63) / 810) * X +
        C (((54 - 32 * l) * α + 6 * l - 9) / 810) := by
  have hJ : jacobianGBALEq k l c =
      let α : ℝ := k * Real.sqrt (6 * c) / 24
      !![1 + α * (-9), α * (-1), α * (-1), α * (-1);
         -1 / 9, 0, -1 / 9, -1 / 9;
         l * (-1 / 9), l * (-1 / 9), 1 - l, l * (-1 / 9);
         -1 / 10, -1 / 10, -1 / 10, 1 / 10] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [jacobianGBALEq] <;> ring
  rw [hJ]
  dsimp only
  rw [charpoly_of_entries, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
  simp only [← map_mul C, ← map_add C, ← map_sub C, ← map_neg C, ← map_one C, ← map_pow C]
  congr 1
  · congr 1
    · congr 1
      · congr 1; congr 2; ring
      · congr 2; ring
    · congr 2; ring
  · congr 1; ring

/-! ### Schur–Cohn Quantities $CD_{GBAL}^1$–$CD_{GBAL}^6$ (`main.tex` lines 548–573) -/

/-- First Schur–Cohn stability quantity $CD_{GBAL}^1$ (`main.tex` line 556). -/
@[expose] noncomputable def cdGBAL1 (k l c : ℝ) : ℝ :=
  k * l * Real.sqrt (32 * c / 3)

/-- Evaluation lemma for `cdGBAL1`. -/
@[simp]
theorem cdGBAL1_apply (k l c : ℝ) : cdGBAL1 k l c = k * l * Real.sqrt (32 * c / 3) := rfl

/-- Second Schur–Cohn stability quantity $CD_{GBAL}^2$ (`main.tex` line 558). -/
@[expose] noncomputable def cdGBAL2 (k l c : ℝ) : ℝ :=
  (512 * k * l - 1017 * k) * Real.sqrt (32 * c / 3) - 3616 * l + 7056

/-- Evaluation lemma for `cdGBAL2`. -/
@[simp]
theorem cdGBAL2_apply (k l c : ℝ) :
    cdGBAL2 k l c = (512 * k * l - 1017 * k) * Real.sqrt (32 * c / 3) - 3616 * l + 7056 := rfl

/-- Third Schur–Cohn stability quantity $CD_{GBAL}^3$ (`main.tex` lines 560–563). -/
@[expose] noncomputable def cdGBAL3 (k l c : ℝ) : ℝ :=
  (28672 * k ^ 3 * l ^ 3 - 1062432 * k ^ 3 * l ^ 2 + 9180054 * k ^ 3 * l -
      12603681 * k ^ 3) * (Real.sqrt (32 * c / 3)) ^ 3 +
    (-3777536 * k ^ 2 * l ^ 3 + 179157888 * k ^ 2 * l ^ 2 - 1194862752 * k ^ 2 * l +
      945483840 * k ^ 2) * (Real.sqrt (32 * c / 3)) ^ 2 +
    (116054016 * k * l ^ 3 - 4248400896 * k * l ^ 2 - 5573546496 * k * l +
      13237426944 * k) * Real.sqrt (32 * c / 3) -
    566525952 * l ^ 3 + 11952783360 * l ^ 2 + 47066406912 * l - 133145026560

/-- Evaluation lemma for `cdGBAL3`. -/
@[simp]
theorem cdGBAL3_apply (k l c : ℝ) :
    cdGBAL3 k l c =
      (28672 * k ^ 3 * l ^ 3 - 1062432 * k ^ 3 * l ^ 2 + 9180054 * k ^ 3 * l -
          12603681 * k ^ 3) * (Real.sqrt (32 * c / 3)) ^ 3 +
        (-3777536 * k ^ 2 * l ^ 3 + 179157888 * k ^ 2 * l ^ 2 - 1194862752 * k ^ 2 * l +
          945483840 * k ^ 2) * (Real.sqrt (32 * c / 3)) ^ 2 +
        (116054016 * k * l ^ 3 - 4248400896 * k * l ^ 2 - 5573546496 * k * l +
          13237426944 * k) * Real.sqrt (32 * c / 3) -
        566525952 * l ^ 3 + 11952783360 * l ^ 2 + 47066406912 * l - 133145026560 := rfl

/-- Fourth Schur–Cohn stability quantity $CD_{GBAL}^4$ (`main.tex` lines 565–568). -/
@[expose] noncomputable def cdGBAL4 (k l c : ℝ) : ℝ :=
  (3616 * k ^ 3 * l ^ 3 - 132966 * k ^ 3 * l ^ 2 - 512973 * k ^ 3 * l +
      1226907 * k ^ 3) * (Real.sqrt (32 * c / 3)) ^ 3 +
    (-472768 * k ^ 2 * l ^ 3 + 16419744 * k ^ 2 * l ^ 2 + 77813136 * k ^ 2 * l -
      83525904 * k ^ 2) * (Real.sqrt (32 * c / 3)) ^ 2 +
    (-6484992 * k * l ^ 3 + 276668928 * k * l ^ 2 + 1145829888 * k * l -
      1868106240 * k) * Real.sqrt (32 * c / 3) +
    55148544 * l ^ 3 - 1055932416 * l ^ 2 - 6642155520 * l

/-- Evaluation lemma for `cdGBAL4`. -/
@[simp]
theorem cdGBAL4_apply (k l c : ℝ) :
    cdGBAL4 k l c =
      (3616 * k ^ 3 * l ^ 3 - 132966 * k ^ 3 * l ^ 2 - 512973 * k ^ 3 * l +
          1226907 * k ^ 3) * (Real.sqrt (32 * c / 3)) ^ 3 +
        (-472768 * k ^ 2 * l ^ 3 + 16419744 * k ^ 2 * l ^ 2 + 77813136 * k ^ 2 * l -
          83525904 * k ^ 2) * (Real.sqrt (32 * c / 3)) ^ 2 +
        (-6484992 * k * l ^ 3 + 276668928 * k * l ^ 2 + 1145829888 * k * l -
          1868106240 * k) * Real.sqrt (32 * c / 3) +
        55148544 * l ^ 3 - 1055932416 * l ^ 2 - 6642155520 * l := rfl

/-- Fifth Schur–Cohn stability quantity $CD_{GBAL}^5$ (`main.tex` line 570). -/
@[expose] noncomputable def cdGBAL5 (k l c : ℝ) : ℝ :=
  (16 * k * l - 27 * k) * Real.sqrt (32 * c / 3) - 96 * l - 12816

/-- Evaluation lemma for `cdGBAL5`. -/
@[simp]
theorem cdGBAL5_apply (k l c : ℝ) :
    cdGBAL5 k l c = (16 * k * l - 27 * k) * Real.sqrt (32 * c / 3) - 96 * l - 12816 := rfl

/-- Sixth Schur–Cohn stability quantity $CD_{GBAL}^6$ (`main.tex` line 572). -/
@[expose] noncomputable def cdGBAL6 (k l c : ℝ) : ℝ :=
  (16 * k * l - 27 * k) * Real.sqrt (32 * c / 3) - 96 * l + 13104

/-- Evaluation lemma for `cdGBAL6`. -/
@[simp]
theorem cdGBAL6_apply (k l c : ℝ) :
    cdGBAL6 k l c = (16 * k * l - 27 * k) * Real.sqrt (32 * c / 3) - 96 * l + 13104 := rfl

private lemma sqrt_32_div_3_eq {c : ℝ} (hc : 0 ≤ c) :
    Real.sqrt (32 * c / 3) = 4 * Real.sqrt (6 * c) / 3 := by
  have hsq : (Real.sqrt (32 * c / 3)) ^ 2 = (4 * Real.sqrt (6 * c) / 3) ^ 2 := by
    rw [Real.sq_sqrt (by positivity), div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq

private lemma coeff_quartic_poly (a3 a2 a1 a0 : ℝ) :
    let p : ℝ[X] := X ^ 4 + C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0
    p.coeff 3 = a3 ∧ p.coeff 2 = a2 ∧ p.coeff 1 = a1 ∧ p.coeff 0 = a0 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [coeff_X_pow, coeff_X, coeff_C]

/-- Necessary and sufficient Schur–Cohn stability criterion at $E_{GBAL}^2$ for `c ≥ 0`
(`\eqref{eq:cd6-stable}`, repairing the sign typo `CD_{GBAL}^3 > 0` in `\eqref{eq:inequality-6}`,
`main.tex` line 548, to `cdGBAL3 k l c < 0`). -/
theorem isSchurStable_jacobianGBALEq_iff {k l c : ℝ} (hc : 0 ≤ c) :
    (jacobianGBALEq k l c).IsSchurStable ↔
      cdGBAL1 k l c > 0 ∧ cdGBAL2 k l c > 0 ∧ cdGBAL3 k l c < 0 ∧
      cdGBAL4 k l c < 0 ∧ cdGBAL5 k l c < 0 ∧ cdGBAL6 k l c > 0 := by
  rw [Matrix.isSchurStable_fin4_iff_charpoly, charpoly_jacobianGBALEq]
  dsimp only
  let α : ℝ := k * Real.sqrt (6 * c) / 24
  obtain ⟨hc3, hc2, hc1, hc0⟩ := coeff_quartic_poly
    ((7290 * α + 810 * l - 1701) / 810)
    (((7200 * l - 8190) * α - 910 * l + 963) / 810)
    (((846 - 1024 * l) * α + 94 * l - 63) / 810)
    (((54 - 32 * l) * α + 6 * l - 9) / 810)
  rw [hc3, hc2, hc1, hc0]
  have hsqrt : Real.sqrt (32 * c / 3) = 4 * Real.sqrt (6 * c) / 3 := sqrt_32_div_3_eq hc
  set a3 : ℝ := (7290 * α + 810 * l - 1701) / 810
  set a2 : ℝ := ((7200 * l - 8190) * α - 910 * l + 963) / 810
  set a1 : ℝ := ((846 - 1024 * l) * α + 94 * l - 63) / 810
  set a0 : ℝ := ((54 - 32 * l) * α + 6 * l - 9) / 810
  have hid1 : 1 + a3 + a2 + a1 + a0 = (32 / 135) * cdGBAL1 k l c := by
    dsimp [a3, a2, a1, a0, α, cdGBAL1]; rw [hsqrt]; ring
  have hid2 : 1 - a3 + a2 - a1 + a0 = (1 / 1620) * cdGBAL2 k l c := by
    dsimp [a3, a2, a1, a0, α, cdGBAL2]; rw [hsqrt]; ring
  have hid3 :
      -a0 ^ 3 - a0 ^ 2 * a2 + a0 * a1 * a3 + a0 * a3 ^ 2 -
        a0 ^ 2 - a1 ^ 2 - a1 * a3 + a0 + a2 + 1 = -(1 / (128 * 810 ^ 3)) * cdGBAL3 k l c := by
    dsimp [a3, a2, a1, a0, α, cdGBAL3]; rw [hsqrt]; ring
  have hid4 :
      a0 ^ 3 - a0 ^ 2 * a2 + a0 * a1 * a3 - a0 * a3 ^ 2 -
        a0 ^ 2 + 2 * a0 * a2 - a1 ^ 2 + a1 * a3 - a0 - a2 + 1 =
        -(1 / (16 * 810 ^ 3)) * cdGBAL4 k l c := by
    dsimp [a3, a2, a1, a0, α, cdGBAL4]; rw [hsqrt]; ring
  have hid5 : 1 + a0 = -(1 / 12960) * cdGBAL5 k l c := by
    dsimp [a0, α, cdGBAL5]; rw [hsqrt]; ring
  have hid6 : 1 - a0 = (1 / 12960) * cdGBAL6 k l c := by
    dsimp [a0, α, cdGBAL6]; rw [hsqrt]; ring
  rw [hid1, hid2, hid3, hid4, hid5, hid6]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-! ### Table 2 Sample Points (`main.tex` lines 612–669) -/

/-- Truth-table verification of the six Schur–Cohn stability inequalities
`(cdGBAL1 > 0, cdGBAL2 > 0, cdGBAL3 < 0, cdGBAL4 < 0, cdGBAL5 < 0, cdGBAL6 > 0)` at all 10
sample points in Table 2 (`main.tex` lines 612–669). -/
theorem table2_sample_points :
    let cond (k l c : ℝ) : Prop :=
      (cdGBAL1 k l c > 0 ↔ True) ∧
      (cdGBAL2 k l c > 0 ↔ (k = 55 / 64 ∨ k = 109 / 128)) ∧
      (cdGBAL3 k l c < 0 ↔ k ≠ 301 / 32) ∧
      (cdGBAL4 k l c < 0 ↔
        (k ≠ 5725 / 64 ∧ k ≠ 20771 / 128 ∧ k ≠ 35405 / 256 ∧ k ≠ 34413 / 128)) ∧
      (cdGBAL5 k l c < 0 ↔ True) ∧
      (cdGBAL6 k l c > 0 ↔ (k ≠ 20771 / 128 ∧ k ≠ 34413 / 128))
    cond (55 / 64) (109 / 256) (3 / 2) ∧
    cond (243 / 128) (109 / 256) (3 / 2) ∧
    cond (301 / 32) (109 / 256) (3 / 2) ∧
    cond (271 / 16) (109 / 256) (3 / 2) ∧
    cond (5725 / 64) (109 / 256) (3 / 2) ∧
    cond (20771 / 128) (109 / 256) (3 / 2) ∧
    cond (109 / 128) (119 / 128) (3 / 2) ∧
    cond (1275 / 256) (119 / 128) (3 / 2) ∧
    cond (35405 / 256) (119 / 128) (3 / 2) ∧
    cond (34413 / 128) (119 / 128) (3 / 2) := by
  have hsq : Real.sqrt (32 * (3 / 2 : ℝ) / 3) = 4 := by
    have : (32 * (3 / 2 : ℝ) / 3) = 4 ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  dsimp [cdGBAL1, cdGBAL2, cdGBAL3, cdGBAL4, cdGBAL5, cdGBAL6]
  rw [hsq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

end Papers.arxiv_2112_13844
