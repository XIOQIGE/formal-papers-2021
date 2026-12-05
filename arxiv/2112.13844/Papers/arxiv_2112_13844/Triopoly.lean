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

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Triopoly Game with Gradient Adjustment, Best-Response, and Adaptive Players (Model GBA)

This module formalizes the triopoly map, equilibria, Jacobian, characteristic polynomial,
Schur–Cohn determinants, and sample-point verification from Section 3 (`Game of Three Firms`) of
Xiaoliang Li, *Stability analysis of heterogeneous oligopoly games of increasing players with
quadratic costs*, `arXiv:2112.13844v1`. The 3-dimensional Schur–Cohn corollary, algebraic
reduction to $CD_{GBA}^2 > 0$, local stability theorem, and comparison with Model GB live in
`Papers.arxiv_2112_13844.TriopolyStability`.

In Model GBA, firm 1 uses gradient adjustment with speed $k > 0$, firm 2 plays its naive best
response $R_2(q_1, q_3)$, and firm 3 adapts with weight $l \in (0, 1]$ toward its naive best
response $R_3(q_1, q_2)$ (`\eqref{eq:gba-map}`):
$$T_{GBA}(q_1, q_2, q_3) = \left(q_1 + k q_1 \left[\frac{q_2 + q_3}{(q_1 + q_2 + q_3)^2}
  - 2 c q_1\right],\; R_2(q_1, q_3),\; (1 - l) q_3 + l R_3(q_1, q_2)\right).$$

## Main declarations

- `mapGBA`: discrete-time triopoly iteration map $T_{GBA}$ (`\eqref{eq:gba-map}`).
- `eqGBA1`, `eqGBA2`: boundary equilibrium $E_{GBA}^1 = (0, 1/\sqrt{8c}, 1/\sqrt{8c})$ and
  interior symmetric equilibrium $E_{GBA}^2 = (1/\sqrt{9c}, 1/\sqrt{9c}, 1/\sqrt{9c})$.
- `eqGBA1_isEquilibrium`, `eqGBA2_isPositiveEquilibrium`, `eqGBA2_isEquilibrium`,
  `eqGBA_classification`, `eqGBA2_unique_positive`: existence, complete classification of
  economically admissible equilibria, and uniqueness of the positive equilibrium $E_{GBA}^2$.
- `jacobianGBAEq`, `hasFDerivAt_mapGBA_eqGBA2`, `charpoly_jacobianGBAEq`: analytical Jacobian
  matrix $J_{GBA}(E_{GBA}^2)$, total Fréchet derivative of $T_{GBA}$ at $E_{GBA}^2$, and its
  characteristic polynomial.
- `cdGBA1`, `cdGBA2`, `cdGBA3`, `cdGBA4`, `isSchurStable_jacobianGBAEq_iff`,
  `table1_sample_points`: Schur–Cohn stability quantities `\eqref{eq:inequality-4}`, exact
  equivalence with Schur stability of $J_{GBA}(E_{GBA}^2)$, and sample-point verification.

## Source correspondence

- `main.tex` lines 249–257 (`\eqref{eq:gba-map}`): `mapGBA`.
- `main.tex` lines 258–273: `eqGBA1`, `eqGBA2`,
  `eqGBA1_isEquilibrium`, `eqGBA2_isPositiveEquilibrium`, `eqGBA2_isEquilibrium`,
  `eqGBA_classification`, `eqGBA2_unique_positive`.
- `main.tex` lines 276–301: `jacobianGBAEq`,
  `hasFDerivAt_mapGBA_eqGBA2`.
- `main.tex` lines 304–383 (`\eqref{eq:cd4-stable}`,
  `\eqref{eq:inequality-4}`): `charpoly_jacobianGBAEq`, `cdGBA1`, `cdGBA2`, `cdGBA3`, `cdGBA4`,
  `isSchurStable_jacobianGBAEq_iff` (using `Matrix.isSchurStable_fin3_iff_charpoly` in
  `PaperLib.Algebra.Polynomial.SchurCohn`; general criterion proved in
  `PaperLib.Algebra.Polynomial.SchurCohnCriterion` and `schurCohn_criterion_proposition` in
  `Papers.arxiv_2112_13844.ReactionCalculus`).
- `main.tex` lines 387–419:
  `table1_sample_points`.

## Source notes

None.
-/

public section

open Polynomial
open scoped Topology Matrix

namespace Papers.arxiv_2112_13844

/-! ### Iteration Map and Equilibria (`\eqref{eq:gba-map}`) -/

/-- Discrete-time triopoly dynamic system $T_{GBA}(q_1, q_2, q_3)$ (`\eqref{eq:gba-map}`), where
firm 1 uses gradient adjustment with speed `k`, firm 2 plays naive best response `bestResponse c`,
and firm 3 adapts with proportion `l` toward `bestResponse c`. -/
@[expose] noncomputable def mapGBA (k l c : ℝ) (q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![gradientAdj k c (q 0) (q 1 + q 2),
    bestResponse c (q 0 + q 2),
    (1 - l) * q 2 + l * bestResponse c (q 0 + q 1)]

/-- Definitional unfolding of `mapGBA`. -/
theorem mapGBA_def :
    mapGBA = fun k l c q ↦
      ![gradientAdj k c (q 0) (q 1 + q 2),
        bestResponse c (q 0 + q 2),
        (1 - l) * q 2 + l * bestResponse c (q 0 + q 1)] := rfl

/-- First coordinate of `mapGBA k l c q`. -/
@[simp]
theorem mapGBA_zero (k l c : ℝ) (q : Fin 3 → ℝ) :
    mapGBA k l c q 0 = gradientAdj k c (q 0) (q 1 + q 2) := rfl

/-- Second coordinate of `mapGBA k l c q`. -/
@[simp]
theorem mapGBA_one (k l c : ℝ) (q : Fin 3 → ℝ) :
    mapGBA k l c q 1 = bestResponse c (q 0 + q 2) := rfl

/-- Third coordinate of `mapGBA k l c q`. -/
@[simp]
theorem mapGBA_two (k l c : ℝ) (q : Fin 3 → ℝ) :
    mapGBA k l c q 2 = (1 - l) * q 2 + l * bestResponse c (q 0 + q 1) := rfl

/-- Boundary equilibrium $E_{GBA}^1 = \left(0, \frac{1}{\sqrt{8c}}, \frac{1}{\sqrt{8c}}\right)$
of Model GBA (`main.tex` line 270). -/
@[expose] noncomputable def eqGBA1 (c : ℝ) : Fin 3 → ℝ :=
  ![0, 1 / Real.sqrt (8 * c), 1 / Real.sqrt (8 * c)]

/-- Definitional unfolding of `eqGBA1`. -/
theorem eqGBA1_def :
    eqGBA1 = fun c ↦ ![0, 1 / Real.sqrt (8 * c), 1 / Real.sqrt (8 * c)] := rfl

/-- First coordinate of `eqGBA1 c`. -/
@[simp]
theorem eqGBA1_zero (c : ℝ) : eqGBA1 c 0 = 0 := rfl

/-- Second coordinate of `eqGBA1 c`. -/
@[simp]
theorem eqGBA1_one (c : ℝ) : eqGBA1 c 1 = 1 / Real.sqrt (8 * c) := rfl

/-- Third coordinate of `eqGBA1 c`. -/
@[simp]
theorem eqGBA1_two (c : ℝ) : eqGBA1 c 2 = 1 / Real.sqrt (8 * c) := rfl

/-- Positive symmetric equilibrium
$E_{GBA}^2 = \left(\frac{1}{\sqrt{9c}}, \frac{1}{\sqrt{9c}}, \frac{1}{\sqrt{9c}}\right)$
of Model GBA (`main.tex` line 271). -/
@[expose] noncomputable def eqGBA2 (c : ℝ) : Fin 3 → ℝ :=
  ![1 / Real.sqrt (9 * c), 1 / Real.sqrt (9 * c), 1 / Real.sqrt (9 * c)]

/-- Definitional unfolding of `eqGBA2`. -/
theorem eqGBA2_def :
    eqGBA2 = fun c ↦ ![1 / Real.sqrt (9 * c), 1 / Real.sqrt (9 * c), 1 / Real.sqrt (9 * c)] := rfl

/-- First coordinate of `eqGBA2 c`. -/
@[simp]
theorem eqGBA2_zero (c : ℝ) : eqGBA2 c 0 = 1 / Real.sqrt (9 * c) := rfl

/-- Second coordinate of `eqGBA2 c`. -/
@[simp]
theorem eqGBA2_one (c : ℝ) : eqGBA2 c 1 = 1 / Real.sqrt (9 * c) := rfl

/-- Third coordinate of `eqGBA2 c`. -/
@[simp]
theorem eqGBA2_two (c : ℝ) : eqGBA2 c 2 = 1 / Real.sqrt (9 * c) := rfl

/-- Every coordinate of `eqGBA2 c` is strictly positive when `c > 0`. -/
theorem eqGBA2_pos {c : ℝ} (hc : 0 < c) : ∀ i, 0 < eqGBA2 c i := by
  intro i
  fin_cases i <;> dsimp [eqGBA2] <;> positivity

private lemma bestResponse_inv_sqrt_eight {c : ℝ} (hc : 0 < c) :
    bestResponse c (1 / Real.sqrt (8 * c)) = 1 / Real.sqrt (8 * c) := by
  have hs_pos : 0 < 1 / Real.sqrt (8 * c) := by positivity
  have hrel : 2 * c * (2 : ℝ) ^ 2 * (1 / Real.sqrt (8 * c)) ^ 2 = (2 : ℝ) - 1 := by
    rw [one_div_pow, Real.sq_sqrt (by positivity)]
    field_simp [ne_of_gt hc]
    norm_num
  have hbr := bestResponse_symm_eq (n := 2) hc hs_pos le_rfl hrel
  norm_num at hbr
  simpa [one_div, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8), mul_comm] using hbr

private lemma bestResponse_two_mul_inv_sqrt_nine {c : ℝ} (hc : 0 < c) :
    bestResponse c (1 / Real.sqrt (9 * c) + 1 / Real.sqrt (9 * c)) = 1 / Real.sqrt (9 * c) := by
  have hs_pos : 0 < 1 / Real.sqrt (9 * c) := by positivity
  have hrel : 2 * c * (3 : ℝ) ^ 2 * (1 / Real.sqrt (9 * c)) ^ 2 = (3 : ℝ) - 1 := by
    rw [one_div_pow, Real.sq_sqrt (by positivity)]
    field_simp [ne_of_gt hc]
    norm_num
  have hbr := bestResponse_symm_eq (n := 3) hc hs_pos (by decide) hrel
  have h2 : (((3 : ℕ) : ℝ) - 1) * (1 / Real.sqrt (9 * c)) =
      1 / Real.sqrt (9 * c) + 1 / Real.sqrt (9 * c) := by norm_num; ring
  rwa [h2] at hbr

/-- `eqGBA1 c` is an economically admissible boundary equilibrium of `mapGBA k l c` for all
`k`, `l`, and `c > 0`. -/
theorem eqGBA1_isEquilibrium {k l c : ℝ} (hc : 0 < c) :
    IsEquilibrium (mapGBA k l c) (eqGBA1 c) := by
  have hs_pos : 0 < 1 / Real.sqrt (8 * c) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp
  · simp [Fin.sum_univ_three]
    linarith
  · ext i
    fin_cases i
    · change gradientAdj k c (eqGBA1 c 0) (eqGBA1 c 1 + eqGBA1 c 2) = eqGBA1 c 0
      simp only [eqGBA1_zero, eqGBA1_one, eqGBA1_two, gradientAdj_apply,
        zero_mul, mul_zero, add_zero]
    · change bestResponse c (eqGBA1 c 0 + eqGBA1 c 2) = eqGBA1 c 1
      simp only [eqGBA1_zero, eqGBA1_one, eqGBA1_two, zero_add,
        bestResponse_inv_sqrt_eight hc]
    · change (1 - l) * eqGBA1 c 2 + l * bestResponse c (eqGBA1 c 0 + eqGBA1 c 1) = eqGBA1 c 2
      simp only [eqGBA1_zero, eqGBA1_one, eqGBA1_two, zero_add,
        bestResponse_inv_sqrt_eight hc]
      ring

/-- `eqGBA2 c` is a strictly positive equilibrium of `mapGBA k l c` for all `k`, `l`, and
`c > 0`. -/
theorem eqGBA2_isPositiveEquilibrium {k l c : ℝ} (hc : 0 < c) :
    IsPositiveEquilibrium (mapGBA k l c) (eqGBA2 c) := by
  refine ⟨eqGBA2_pos hc, ?_⟩
  ext i
  fin_cases i
  · change gradientAdj k c (eqGBA2 c 0) (eqGBA2 c 1 + eqGBA2 c 2) = eqGBA2 c 0
    simp only [eqGBA2_zero, eqGBA2_one, eqGBA2_two, gradientAdj_apply]
    set s : ℝ := 1 / Real.sqrt (9 * c)
    have hs_pos : 0 < s := by dsimp [s]; positivity
    have hs_sq : 9 * c * s ^ 2 = 1 := by
      dsimp [s]; rw [one_div_pow, Real.sq_sqrt (by positivity)]; field_simp [ne_of_gt hc]
    have hmar : (s + s) / (s + (s + s)) ^ 2 - 2 * c * s = 0 := by
      have h3s : s + (s + s) ≠ 0 := by positivity
      field_simp [h3s]
      linarith
    rw [hmar]
    ring
  · change bestResponse c (eqGBA2 c 0 + eqGBA2 c 2) = eqGBA2 c 1
    simp only [eqGBA2_zero, eqGBA2_one, eqGBA2_two, bestResponse_two_mul_inv_sqrt_nine hc]
  · change (1 - l) * eqGBA2 c 2 + l * bestResponse c (eqGBA2 c 0 + eqGBA2 c 1) = eqGBA2 c 2
    simp only [eqGBA2_zero, eqGBA2_one, eqGBA2_two, bestResponse_two_mul_inv_sqrt_nine hc]
    ring

/-- `eqGBA2 c` is an economically admissible equilibrium of `mapGBA k l c` for all `k`, `l`, and
`c > 0`. -/
theorem eqGBA2_isEquilibrium {k l c : ℝ} (hc : 0 < c) :
    IsEquilibrium (mapGBA k l c) (eqGBA2 c) :=
  (eqGBA2_isPositiveEquilibrium hc).isEquilibrium

/-- Complete classification of economically admissible equilibria of `mapGBA k l c` when
`k > 0`, `l > 0`, and `c > 0`: every equilibrium equals either `eqGBA1 c` or `eqGBA2 c`. -/
theorem eqGBA_classification {k l c : ℝ} {q : Fin 3 → ℝ} (hk : 0 < k) (hl : 0 < l) (hc : 0 < c) :
    IsEquilibrium (mapGBA k l c) q ↔ q = eqGBA1 c ∨ q = eqGBA2 c := by
  refine ⟨fun hq ↦ ?_, ?_⟩
  · obtain ⟨hq_nonneg, hq_sum, hfix⟩ := hq
    have hq_sum' : 0 < q 0 + q 1 + q 2 := by
      simpa [Fin.sum_univ_three, add_assoc] using hq_sum
    have hfix0 : gradientAdj k c (q 0) (q 1 + q 2) = q 0 := by
      simpa [mapGBA_zero] using congr_fun hfix 0
    have hfix1 : bestResponse c (q 0 + q 2) = q 1 := by
      simpa [mapGBA_one] using congr_fun hfix 1
    have hfix2 : (1 - l) * q 2 + l * bestResponse c (q 0 + q 1) = q 2 := by
      simpa [mapGBA_two] using congr_fun hfix 2
    have hbr2 : bestResponse c (q 0 + q 1) = q 2 := by
      have hmul : l * (bestResponse c (q 0 + q 1) - q 2) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (ne_of_gt hl))
    by_cases hq0_zero : q 0 = 0
    · left
      have hbr1' : bestResponse c (q 2) = q 1 := by simpa [hq0_zero] using hfix1
      have hbr2' : bestResponse c (q 1) = q 2 := by simpa [hq0_zero] using hbr2
      have hq1_pos : 0 < q 1 := by
        by_contra hle
        have hq1 : q 1 = 0 := le_antisymm (not_lt.mp hle) (hq_nonneg 1)
        have hq2 : q 2 = 0 := by rw [← hbr2', hq1, bestResponse_zero_left]
        linarith
      have hq2_pos : 0 < q 2 := by
        rw [← hbr2']
        exact bestResponse_pos hc hq1_pos
      have heq1 : q 1 = 2 * c * q 2 * (q 1 + q 2) ^ 2 := by
        have hs := bestResponse_spec hc hq1_pos
        rw [hbr2', add_comm (q 2) (q 1)] at hs
        linarith
      have heq2 : q 2 = 2 * c * q 1 * (q 1 + q 2) ^ 2 := by
        have hs := bestResponse_spec hc hq2_pos
        rw [hbr1'] at hs
        linarith
      have hdiff : (q 2 - q 1) * (1 + 2 * c * (q 1 + q 2) ^ 2) = 0 := by linarith
      have hq21 : q 2 = q 1 :=
        sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (by positivity))
      have hsq : 8 * c * q 1 ^ 2 = 1 := by
        have hcube : q 1 = 8 * c * q 1 ^ 3 := by
          calc
            q 1 = 2 * c * q 2 * (q 1 + q 2) ^ 2 := heq1
            _ = 2 * c * q 1 * (q 1 + q 1) ^ 2 := by rw [hq21]
            _ = 8 * c * q 1 ^ 3 := by ring
        have hfac : q 1 * (8 * c * q 1 ^ 2 - 1) = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (ne_of_gt hq1_pos))
      have hq1_val : q 1 = 1 / Real.sqrt (8 * c) := by
        have hsq' : q 1 ^ 2 = (1 / Real.sqrt (8 * c)) ^ 2 := by
          rw [one_div_pow, Real.sq_sqrt (by positivity)]
          field_simp [ne_of_gt hc]
          linarith
        exact (sq_eq_sq₀ (le_of_lt hq1_pos) (by positivity)).mp hsq'
      ext i
      fin_cases i
      · simp [hq0_zero]
      · simp [hq1_val]
      · simp [hq21, hq1_val]
    · right
      have hq0_pos : 0 < q 0 := lt_of_le_of_ne (hq_nonneg 0) (Ne.symm hq0_zero)
      have hq02_pos : 0 < q 0 + q 2 := add_pos_of_pos_of_nonneg hq0_pos (hq_nonneg 2)
      have hq01_pos : 0 < q 0 + q 1 := add_pos_of_pos_of_nonneg hq0_pos (hq_nonneg 1)
      have hq1_pos : 0 < q 1 := by rw [← hfix1]; exact bestResponse_pos hc hq02_pos
      have hq2_pos : 0 < q 2 := by rw [← hbr2]; exact bestResponse_pos hc hq01_pos
      set Q : ℝ := q 0 + q 1 + q 2
      have hQ_pos : 0 < Q := by dsimp [Q]; linarith
      have hQ_ne : Q ≠ 0 := ne_of_gt hQ_pos
      have heq0 : q 1 + q 2 = 2 * c * q 0 * Q ^ 2 := by
        rw [gradientAdj_apply] at hfix0
        have hprod : k * q 0 * ((q 1 + q 2) / (q 0 + (q 1 + q 2)) ^ 2 - 2 * c * q 0) = 0 := by
          linarith
        have hbr : (q 1 + q 2) / Q ^ 2 - 2 * c * q 0 = 0 := by
          have h := (mul_eq_zero.mp hprod).resolve_left (by positivity)
          simpa [Q, add_assoc] using h
        have hdiv : (q 1 + q 2) / Q ^ 2 = 2 * c * q 0 := sub_eq_zero.mp hbr
        calc
          q 1 + q 2 = ((q 1 + q 2) / Q ^ 2) * Q ^ 2 := by field_simp [hQ_ne]
          _ = 2 * c * q 0 * Q ^ 2 := by rw [hdiv]
      have heq1 : q 0 + q 2 = 2 * c * q 1 * Q ^ 2 := by
        have hs := bestResponse_spec hc hq02_pos
        rw [hfix1] at hs
        have hsum1 : q 1 + (q 0 + q 2) = Q := by dsimp [Q]; ring
        rw [hsum1] at hs
        linarith
      have heq2 : q 0 + q 1 = 2 * c * q 2 * Q ^ 2 := by
        have hs := bestResponse_spec hc hq01_pos
        rw [hbr2] at hs
        have hsum2 : q 2 + (q 0 + q 1) = Q := by dsimp [Q]; ring
        rw [hsum2] at hs
        linarith
      have hdiff10 : (q 1 - q 0) * (1 + 2 * c * Q ^ 2) = 0 := by linarith
      have hq10 : q 1 = q 0 :=
        sub_eq_zero.mp ((mul_eq_zero.mp hdiff10).resolve_right (by positivity))
      have hdiff20 : (q 2 - q 0) * (1 + 2 * c * Q ^ 2) = 0 := by linarith
      have hq20 : q 2 = q 0 :=
        sub_eq_zero.mp ((mul_eq_zero.mp hdiff20).resolve_right (by positivity))
      have hsq : 9 * c * q 0 ^ 2 = 1 := by
        have hcube : 2 * q 0 = 18 * c * q 0 ^ 3 := by
          have hQ3 : Q = 3 * q 0 := by dsimp [Q]; linarith
          calc
            2 * q 0 = q 1 + q 2 := by linarith
            _ = 2 * c * q 0 * Q ^ 2 := heq0
            _ = 2 * c * q 0 * (3 * q 0) ^ 2 := by rw [hQ3]
            _ = 18 * c * q 0 ^ 3 := by ring
        have hfac : 2 * q 0 * (9 * c * q 0 ^ 2 - 1) = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (by positivity))
      have hq0_val : q 0 = 1 / Real.sqrt (9 * c) := by
        have hsq' : q 0 ^ 2 = (1 / Real.sqrt (9 * c)) ^ 2 := by
          rw [one_div_pow, Real.sq_sqrt (by positivity)]
          field_simp [ne_of_gt hc]
          linarith
        exact (sq_eq_sq₀ (le_of_lt hq0_pos) (by positivity)).mp hsq'
      ext i
      fin_cases i
      · simp [hq0_val]
      · simp [hq10, hq0_val]
      · simp [hq20, hq0_val]
  · rintro (rfl | rfl)
    · exact eqGBA1_isEquilibrium hc
    · exact eqGBA2_isEquilibrium hc

/-- Uniqueness of the positive triopoly equilibrium: for `k > 0`, `l > 0`, and `c > 0`, every
strictly positive equilibrium of `mapGBA k l c` equals `eqGBA2 c`. -/
theorem eqGBA2_unique_positive {k l c : ℝ} {q : Fin 3 → ℝ} (hk : 0 < k) (hl : 0 < l)
    (hc : 0 < c) (hq : IsPositiveEquilibrium (mapGBA k l c) q) : q = eqGBA2 c := by
  rcases (eqGBA_classification hk hl hc).mp hq.isEquilibrium with h1 | h2
  · exfalso
    have h0 := hq.1 0
    rw [h1, eqGBA1_zero] at h0
    exact lt_irrefl 0 h0
  · exact h2

/-! ### Jacobian Matrix $J_{GBA}(E_{GBA}^2)$ (`main.tex` lines 294–301) -/

/-- Analytical Jacobian matrix $J_{GBA}(E_{GBA}^2)$ of `mapGBA k l c` at the positive symmetric
equilibrium `eqGBA2 c` (`main.tex` lines 295–300). -/
@[expose] noncomputable def jacobianGBAEq (k l c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![1 - 10 * k * Real.sqrt c / 9, -k * Real.sqrt c / 9, -k * Real.sqrt c / 9],
    ![-1 / 10, 0, -1 / 10],
    ![-l / 10, -l / 10, 1 - l]]

/-- Definitional unfolding of `jacobianGBAEq`. -/
theorem jacobianGBAEq_def :
    jacobianGBAEq = fun k l c ↦
      ![![1 - 10 * k * Real.sqrt c / 9, -k * Real.sqrt c / 9, -k * Real.sqrt c / 9],
        ![-1 / 10, 0, -1 / 10],
        ![-l / 10, -l / 10, 1 - l]] := rfl

/-- `(0, 0)` entry of `jacobianGBAEq k l c`. -/
@[simp]
theorem jacobianGBAEq_zero_zero (k l c : ℝ) :
    jacobianGBAEq k l c 0 0 = 1 - 10 * k * Real.sqrt c / 9 := rfl

/-- `(0, 1)` entry of `jacobianGBAEq k l c`. -/
@[simp]
theorem jacobianGBAEq_zero_one (k l c : ℝ) :
    jacobianGBAEq k l c 0 1 = -k * Real.sqrt c / 9 := rfl

/-- `(0, 2)` entry of `jacobianGBAEq k l c`. -/
@[simp]
theorem jacobianGBAEq_zero_two (k l c : ℝ) :
    jacobianGBAEq k l c 0 2 = -k * Real.sqrt c / 9 := rfl

/-- `(1, 0)` entry of `jacobianGBAEq k l c`. -/
@[simp]
theorem jacobianGBAEq_one_zero (k l c : ℝ) :
    jacobianGBAEq k l c 1 0 = -1 / 10 := rfl

/-- `(1, 1)` entry of `jacobianGBAEq k l c`. -/
@[simp]
theorem jacobianGBAEq_one_one (k l c : ℝ) :
    jacobianGBAEq k l c 1 1 = 0 := rfl

/-- `(1, 2)` entry of `jacobianGBAEq k l c`. -/
@[simp]
theorem jacobianGBAEq_one_two (k l c : ℝ) :
    jacobianGBAEq k l c 1 2 = -1 / 10 := rfl

/-- `(2, 0)` entry of `jacobianGBAEq k l c`. -/
@[simp]
theorem jacobianGBAEq_two_zero (k l c : ℝ) :
    jacobianGBAEq k l c 2 0 = -l / 10 := rfl

/-- `(2, 1)` entry of `jacobianGBAEq k l c`. -/
@[simp]
theorem jacobianGBAEq_two_one (k l c : ℝ) :
    jacobianGBAEq k l c 2 1 = -l / 10 := rfl

/-- `(2, 2)` entry of `jacobianGBAEq k l c`. -/
@[simp]
theorem jacobianGBAEq_two_two (k l c : ℝ) :
    jacobianGBAEq k l c 2 2 = 1 - l := rfl

private lemma inv_sqrt_nine_mul_rel {c : ℝ} (hc : 0 < c) :
    let s : ℝ := 1 / Real.sqrt (9 * c)
    c * s = Real.sqrt c / 3 ∧ 1 / s = 3 * Real.sqrt c := by
  intro s
  have h9 : Real.sqrt (9 * c) = 3 * Real.sqrt c := by
    rw [show (9 * c : ℝ) = 3 ^ 2 * c by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  have hsqrt_ne : Real.sqrt c ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hc)
  have hc_eq : c = Real.sqrt c * Real.sqrt c := (Real.mul_self_sqrt (le_of_lt hc)).symm
  refine ⟨?_, ?_⟩
  · dsimp [s]
    rw [h9]
    calc
      c * (1 / (3 * Real.sqrt c)) = (Real.sqrt c * Real.sqrt c) / (3 * Real.sqrt c) := by
        nth_rw 1 [hc_eq]; ring
      _ = Real.sqrt c / 3 := by field_simp [hsqrt_ne]
  · dsimp [s]
    rw [h9, one_div_one_div]

/-- Total Fréchet derivative of `mapGBA k l c` at the positive equilibrium `eqGBA2 c` for
`c > 0` (`main.tex` lines 276–301). -/
theorem hasFDerivAt_mapGBA_eqGBA2 {k l c : ℝ} (hc : 0 < c) :
    HasFDerivAt (mapGBA k l c)
      (Matrix.toLin' (jacobianGBAEq k l c)).toContinuousLinearMap (eqGBA2 c) := by
  let p0 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 3)
  let p1 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (1 : Fin 3)
  let p2 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (2 : Fin 3)
  have hp0 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ x 0) p0 (eqGBA2 c) := p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ x 1) p1 (eqGBA2 c) := p1.hasFDerivAt
  have hp2 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ x 2) p2 (eqGBA2 c) := p2.hasFDerivAt
  set s : ℝ := 1 / Real.sqrt (9 * c)
  have hs_pos : 0 < s := by dsimp [s]; positivity
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  obtain ⟨hcs, hinv_s⟩ := inv_sqrt_nine_mul_rel hc
  have hsum_ne : eqGBA2 c 0 + (eqGBA2 c 1 + eqGBA2 c 2) ≠ 0 := by
    simp only [eqGBA2_zero, eqGBA2_one, eqGBA2_two]
    positivity
  have hcoord0 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ mapGBA k l c x 0)
      ((1 - 10 * k * Real.sqrt c / 9) • p0 +
        (-k * Real.sqrt c / 9) • p1 + (-k * Real.sqrt c / 9) • p2) (eqGBA2 c) := by
    refine (hasFDerivAt_gradientAdj (k := k) (c := c) hp0 (hp1.add hp2) hsum_ne).congr_fderiv ?_
    ext v
    simp only [Pi.add_apply, eqGBA2_zero, eqGBA2_one, eqGBA2_two,
      add_apply, smul_apply, smul_eq_mul]
    have h1 : k * (s + s) * ((s + s - s) / (s + (s + s)) ^ 3) =
        (2 * k / 27) * (1 / s) := by
      field_simp [hs_ne]
      ring
    have h2 : k * s * ((s - (s + s)) / (s + (s + s)) ^ 3) = -(k / 27) * (1 / s) := by
      field_simp [hs_ne]
      ring
    change (1 + k * (s + s) * ((s + s - s) / (s + (s + s)) ^ 3) - 4 * c * k * s) * v 0 +
        (k * s * ((s - (s + s)) / (s + (s + s)) ^ 3)) * (v 1 + v 2) =
      (1 - 10 * k * Real.sqrt c / 9) * v 0 +
        (-k * Real.sqrt c / 9) * v 1 + (-k * Real.sqrt c / 9) * v 2
    rw [h1, h2, hinv_s]
    have h4cks : 4 * c * k * s = 4 * k * (c * s) := by ring
    rw [h4cks, hcs]
    ring
  have hrel3 : 2 * c * (3 : ℝ) ^ 2 * s ^ 2 = (3 : ℝ) - 1 := by
    dsimp [s]
    rw [one_div_pow, Real.sq_sqrt (by positivity)]
    field_simp [ne_of_gt hc]
    norm_num
  have hbr_deriv : HasStrictDerivAt (bestResponse c) (-1 / 10) ((((3 : ℕ) : ℝ) - 1) * s) := by
    convert hasStrictDerivAt_bestResponse_symm_eq (n := 3) hc hs_pos (by decide) hrel3 using 1
    norm_num
  have h2s : (((3 : ℕ) : ℝ) - 1) * s = s + s := by norm_num; ring
  rw [h2s] at hbr_deriv
  have hcoord1 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ mapGBA k l c x 1)
      ((-1 / 10 : ℝ) • p0 + (-1 / 10 : ℝ) • p2) (eqGBA2 c) := by
    have hcomp := hbr_deriv.hasDerivAt.comp_hasFDerivAt (eqGBA2 c) (hp0.add hp2)
    refine hcomp.congr_fderiv ?_
    ext v
    simp only [smul_add, add_apply, smul_apply, smul_eq_mul]
  have hcoord2 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ mapGBA k l c x 2)
      ((-l / 10) • p0 + (-l / 10) • p1 + (1 - l) • p2) (eqGBA2 c) := by
    have hcomp := hbr_deriv.hasDerivAt.comp_hasFDerivAt (eqGBA2 c) (hp0.add hp1)
    refine ((hp2.const_mul (1 - l)).add (hcomp.const_mul l)).congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hpi : HasFDerivAt (mapGBA k l c)
      (ContinuousLinearMap.pi ![
        (1 - 10 * k * Real.sqrt c / 9) • p0 +
          (-k * Real.sqrt c / 9) • p1 + (-k * Real.sqrt c / 9) • p2,
        (-1 / 10 : ℝ) • p0 + (-1 / 10 : ℝ) • p2,
        (-l / 10) • p0 + (-l / 10) • p1 + (1 - l) • p2]) (eqGBA2 c) := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · simpa using hcoord0
    · simpa using hcoord1
    · simpa using hcoord2
  convert hpi using 1
  ext v i
  fin_cases i
  · simp [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three, p0, p1, p2]
  · simp [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three, p0, p1, p2]
  · simp [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three, p0, p1, p2]

/-! ### Characteristic Polynomial and 3D Schur–Cohn Criterion (`\eqref{eq:cd4-stable}`) -/

private lemma charpoly_fin3_eq (M : Matrix (Fin 3) (Fin 3) ℝ) :
    M.charpoly =
      X ^ 3 +
        C (-(M 0 0 + M 1 1 + M 2 2)) * X ^ 2 +
        C (M 0 0 * M 1 1 + M 0 0 * M 2 2 + M 1 1 * M 2 2 -
          M 0 1 * M 1 0 - M 0 2 * M 2 0 - M 1 2 * M 2 1) * X +
        C (-(M 0 0 * M 1 1 * M 2 2 + M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 1 0 * M 2 1 -
          M 0 0 * M 1 2 * M 2 1 - M 0 1 * M 1 0 * M 2 2 - M 0 2 * M 1 1 * M 2 0)) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply_eq,
    Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 3) ≠ 1),
    Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 3) ≠ 2),
    Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 3) ≠ 0),
    Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 3) ≠ 2),
    Matrix.diagonal_apply_ne _ (by decide : (2 : Fin 3) ≠ 0),
    Matrix.diagonal_apply_ne _ (by decide : (2 : Fin 3) ≠ 1),
    C_add, C_sub, C_mul, C_neg]
  ring

/-- Characteristic polynomial of `jacobianGBAEq k l c` (`main.tex` lines 304–383). -/
theorem charpoly_jacobianGBAEq (k l c : ℝ) :
    (jacobianGBAEq k l c).charpoly =
      X ^ 3 +
        C (10 * k * Real.sqrt c / 9 + l - 2) * X ^ 2 +
        C (1 - 101 * l / 100 - 101 * k * Real.sqrt c / 90 + 11 * k * l * Real.sqrt c / 10) * X +
        C (k * Real.sqrt c / 90 + l / 100 - k * l * Real.sqrt c / 50) := by
  rw [charpoly_fin3_eq]
  simp only [jacobianGBAEq_zero_zero, jacobianGBAEq_zero_one, jacobianGBAEq_zero_two,
    jacobianGBAEq_one_zero, jacobianGBAEq_one_one, jacobianGBAEq_one_two,
    jacobianGBAEq_two_zero, jacobianGBAEq_two_one, jacobianGBAEq_two_two]
  refine congr_arg₂ (· + ·) (congr_arg₂ (· + ·) (congr_arg₂ (· + ·) rfl ?_) ?_) ?_
  · exact congr_arg₂ (· * ·) (congr_arg C (by ring)) rfl
  · exact congr_arg₂ (· * ·) (congr_arg C (by ring)) rfl
  · exact congr_arg C (by ring)

/-! ### Schur–Cohn Determinants $CD_{GBA}^1, CD_{GBA}^2, CD_{GBA}^3, CD_{GBA}^4$ -/

/-- First Schur–Cohn stability determinant $CD_{GBA}^1 = k l \sqrt{c}$ (`main.tex` line 373). -/
@[expose] noncomputable def cdGBA1 (k l c : ℝ) : ℝ :=
  k * l * Real.sqrt c

/-- Definitional unfolding of `cdGBA1`. -/
theorem cdGBA1_def : cdGBA1 = fun k l c ↦ k * l * Real.sqrt c := rfl

/-- Evaluation lemma for `cdGBA1`. -/
@[simp]
theorem cdGBA1_apply (k l c : ℝ) : cdGBA1 k l c = k * l * Real.sqrt c := rfl

/-- Second Schur–Cohn stability determinant
$CD_{GBA}^2 = 504 k l \sqrt{c} - 1010 k \sqrt{c} - 909 l + 1800$ (`main.tex` line 375). -/
@[expose] noncomputable def cdGBA2 (k l c : ℝ) : ℝ :=
  504 * k * l * Real.sqrt c - 1010 * k * Real.sqrt c - 909 * l + 1800

/-- Definitional unfolding of `cdGBA2`. -/
theorem cdGBA2_def :
    cdGBA2 = fun k l c ↦ 504 * k * l * Real.sqrt c - 1010 * k * Real.sqrt c - 909 * l + 1800 := rfl

/-- Evaluation lemma for `cdGBA2`. -/
@[simp]
theorem cdGBA2_apply (k l c : ℝ) :
    cdGBA2 k l c = 504 * k * l * Real.sqrt c - 1010 * k * Real.sqrt c - 909 * l + 1800 := rfl

/-- Third Schur–Cohn stability determinant $CD_{GBA}^3$ (`main.tex` lines 377–378). -/
@[expose] noncomputable def cdGBA3 (k l c : ℝ) : ℝ :=
  324 * c * k ^ 2 * l ^ 2 - 18360 * c * k ^ 2 * l + 10100 * c * k ^ 2 -
    16524 * k * l ^ 2 * Real.sqrt c - 840420 * k * l * Real.sqrt c +
    8181 * l ^ 2 + 891000 * k * Real.sqrt c + 801900 * l - 1620000

/-- Definitional unfolding of `cdGBA3`. -/
theorem cdGBA3_def :
    cdGBA3 = fun k l c ↦
      324 * c * k ^ 2 * l ^ 2 - 18360 * c * k ^ 2 * l + 10100 * c * k ^ 2 -
        16524 * k * l ^ 2 * Real.sqrt c - 840420 * k * l * Real.sqrt c +
        8181 * l ^ 2 + 891000 * k * Real.sqrt c + 801900 * l - 1620000 := rfl

/-- Evaluation lemma for `cdGBA3`. -/
@[simp]
theorem cdGBA3_apply (k l c : ℝ) :
    cdGBA3 k l c =
      324 * c * k ^ 2 * l ^ 2 - 18360 * c * k ^ 2 * l + 10100 * c * k ^ 2 -
        16524 * k * l ^ 2 * Real.sqrt c - 840420 * k * l * Real.sqrt c +
        8181 * l ^ 2 + 891000 * k * Real.sqrt c + 801900 * l - 1620000 := rfl

/-- Fourth Schur–Cohn stability determinant $CD_{GBA}^4$ (`main.tex` lines 380–381). -/
@[expose] noncomputable def cdGBA4 (k l c : ℝ) : ℝ :=
  36 * c * k ^ 2 * l ^ 2 + 1960 * c * k ^ 2 * l + 1764 * k * l ^ 2 * Real.sqrt c -
    1100 * c * k ^ 2 + 93420 * k * l * Real.sqrt c - 99000 * k * Real.sqrt c -
    891 * l ^ 2 - 89100 * l

/-- Definitional unfolding of `cdGBA4`. -/
theorem cdGBA4_def :
    cdGBA4 = fun k l c ↦
      36 * c * k ^ 2 * l ^ 2 + 1960 * c * k ^ 2 * l + 1764 * k * l ^ 2 * Real.sqrt c -
        1100 * c * k ^ 2 + 93420 * k * l * Real.sqrt c - 99000 * k * Real.sqrt c -
        891 * l ^ 2 - 89100 * l := rfl

/-- Evaluation lemma for `cdGBA4`. -/
@[simp]
theorem cdGBA4_apply (k l c : ℝ) :
    cdGBA4 k l c =
      36 * c * k ^ 2 * l ^ 2 + 1960 * c * k ^ 2 * l + 1764 * k * l ^ 2 * Real.sqrt c -
        1100 * c * k ^ 2 + 93420 * k * l * Real.sqrt c - 99000 * k * Real.sqrt c -
        891 * l ^ 2 - 89100 * l := rfl

private lemma coeff_cubic_poly (a2 a1 a0 : ℝ) :
    let p : ℝ[X] := X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0
    p.coeff 2 = a2 ∧ p.coeff 1 = a1 ∧ p.coeff 0 = a0 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> simp [coeff_X_pow, coeff_X, coeff_C]

/-- Exact equivalence between Schur stability of `jacobianGBAEq k l c` and the four
Schur–Cohn inequalities `\eqref{eq:inequality-4}` for `c ≥ 0` (`main.tex` lines 365–383). -/
theorem isSchurStable_jacobianGBAEq_iff {k l c : ℝ} (hc : 0 ≤ c) :
    (jacobianGBAEq k l c).IsSchurStable ↔
      0 < cdGBA1 k l c ∧ 0 < cdGBA2 k l c ∧ cdGBA3 k l c < 0 ∧ cdGBA4 k l c < 0 := by
  rw [Matrix.isSchurStable_fin3_iff_charpoly, charpoly_jacobianGBAEq]
  obtain ⟨hc2, hc1, hc0⟩ := coeff_cubic_poly
    (10 * k * Real.sqrt c / 9 + l - 2)
    (1 - 101 * l / 100 - 101 * k * Real.sqrt c / 90 + 11 * k * l * Real.sqrt c / 10)
    (k * Real.sqrt c / 90 + l / 100 - k * l * Real.sqrt c / 50)
  rw [hc2, hc1, hc0]
  have hcsq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc
  set a₂ : ℝ := 10 * k * Real.sqrt c / 9 + l - 2
  set a₁ : ℝ := 1 - 101 * l / 100 - 101 * k * Real.sqrt c / 90 + 11 * k * l * Real.sqrt c / 10
  set a₀ : ℝ := k * Real.sqrt c / 90 + l / 100 - k * l * Real.sqrt c / 50
  have h1 : 1 + a₂ + a₁ + a₀ = (27 / 25) * cdGBA1 k l c := by
    dsimp [a₂, a₁, a₀, cdGBA1]
    ring
  have h2 : 1 - a₂ + a₁ - a₀ = (1 / 450) * cdGBA2 k l c := by
    dsimp [a₂, a₁, a₀, cdGBA2]
    ring
  have h3 : 810000 * (-a₀ ^ 2 - a₀ * a₂ + a₁ + 1) = -cdGBA3 k l c := by
    dsimp [a₂, a₁, a₀, cdGBA3]
    linear_combination (-324 * k ^ 2 * l ^ 2 + 18360 * k ^ 2 * l - 10100 * k ^ 2) * hcsq
  have h4 : 810000 * (-a₀ ^ 2 + a₀ * a₂ - a₁ + 1) = -9 * cdGBA4 k l c := by
    dsimp [a₂, a₁, a₀, cdGBA4]
    linear_combination (-324 * k ^ 2 * l ^ 2 - 17640 * k ^ 2 * l + 9900 * k ^ 2) * hcsq
  simp only [cdGBA1_apply, cdGBA2_apply, cdGBA3_apply, cdGBA4_apply] at h1 h2 h3 h4 ⊢
  constructor
  · rintro ⟨ha1, ha2, ha3, ha4⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hd1, hd2, hd3, hd4⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ### Sample-Point Evaluation -/

private lemma sqrt_one_fourth : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
  rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Exact truth values of `(0 < cdGBA1, 0 < cdGBA2, cdGBA3 < 0, cdGBA4 < 0)` at all eleven
PCAD sample points in  (`main.tex` lines 387–419). -/
theorem table1_sample_points :
    (0 < cdGBA1 (455 / 256) (71 / 256) (1 / 4) ∧
        0 < cdGBA2 (455 / 256) (71 / 256) (1 / 4) ∧
        cdGBA3 (455 / 256) (71 / 256) (1 / 4) < 0 ∧
        cdGBA4 (455 / 256) (71 / 256) (1 / 4) < 0) ∧
      (0 < cdGBA1 (31 / 8) (71 / 256) (1 / 4) ∧
        ¬ (0 < cdGBA2 (31 / 8) (71 / 256) (1 / 4)) ∧
        cdGBA3 (31 / 8) (71 / 256) (1 / 4) < 0 ∧
        cdGBA4 (31 / 8) (71 / 256) (1 / 4) < 0) ∧
      (0 < cdGBA1 (601 / 128) (71 / 256) (1 / 4) ∧
        ¬ (0 < cdGBA2 (601 / 128) (71 / 256) (1 / 4)) ∧
        ¬ (cdGBA3 (601 / 128) (71 / 256) (1 / 4) < 0) ∧
        cdGBA4 (601 / 128) (71 / 256) (1 / 4) < 0) ∧
      (0 < cdGBA1 (453 / 256) (183 / 256) (1 / 4) ∧
        0 < cdGBA2 (453 / 256) (183 / 256) (1 / 4) ∧
        cdGBA3 (453 / 256) (183 / 256) (1 / 4) < 0 ∧
        cdGBA4 (453 / 256) (183 / 256) (1 / 4) < 0) ∧
      (0 < cdGBA1 (1439 / 256) (183 / 256) (1 / 4) ∧
        ¬ (0 < cdGBA2 (1439 / 256) (183 / 256) (1 / 4)) ∧
        cdGBA3 (1439 / 256) (183 / 256) (1 / 4) < 0 ∧
        cdGBA4 (1439 / 256) (183 / 256) (1 / 4) < 0) ∧
      (0 < cdGBA1 (1577 / 16) (183 / 256) (1 / 4) ∧
        ¬ (0 < cdGBA2 (1577 / 16) (183 / 256) (1 / 4)) ∧
        ¬ (cdGBA3 (1577 / 16) (183 / 256) (1 / 4) < 0) ∧
        cdGBA4 (1577 / 16) (183 / 256) (1 / 4) < 0) ∧
      (0 < cdGBA1 (49855 / 256) (183 / 256) (1 / 4) ∧
        ¬ (0 < cdGBA2 (49855 / 256) (183 / 256) (1 / 4)) ∧
        cdGBA3 (49855 / 256) (183 / 256) (1 / 4) < 0 ∧
        cdGBA4 (49855 / 256) (183 / 256) (1 / 4) < 0) ∧
      (0 < cdGBA1 (25673 / 128) (183 / 256) (1 / 4) ∧
        ¬ (0 < cdGBA2 (25673 / 128) (183 / 256) (1 / 4)) ∧
        cdGBA3 (25673 / 128) (183 / 256) (1 / 4) < 0 ∧
        ¬ (cdGBA4 (25673 / 128) (183 / 256) (1 / 4) < 0)) ∧
      (0 < cdGBA1 (451 / 256) (15 / 16) (1 / 4) ∧
        0 < cdGBA2 (451 / 256) (15 / 16) (1 / 4) ∧
        cdGBA3 (451 / 256) (15 / 16) (1 / 4) < 0 ∧
        cdGBA4 (451 / 256) (15 / 16) (1 / 4) < 0) ∧
      (0 < cdGBA1 (5237 / 256) (15 / 16) (1 / 4) ∧
        ¬ (0 < cdGBA2 (5237 / 256) (15 / 16) (1 / 4)) ∧
        cdGBA3 (5237 / 256) (15 / 16) (1 / 4) < 0 ∧
        cdGBA4 (5237 / 256) (15 / 16) (1 / 4) < 0) ∧
      (0 < cdGBA1 (2425 / 64) (15 / 16) (1 / 4) ∧
        ¬ (0 < cdGBA2 (2425 / 64) (15 / 16) (1 / 4)) ∧
        cdGBA3 (2425 / 64) (15 / 16) (1 / 4) < 0 ∧
        ¬ (cdGBA4 (2425 / 64) (15 / 16) (1 / 4) < 0)) := by
  simp only [cdGBA1_apply, cdGBA2_apply, cdGBA3_apply, cdGBA4_apply, sqrt_one_fourth]
  norm_num

end Papers.arxiv_2112_13844
