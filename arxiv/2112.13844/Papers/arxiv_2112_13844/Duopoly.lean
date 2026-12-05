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

import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Duopoly Game with Gradient Adjustment and Best-Response Players (Model GB)

This module formalizes Section 2 (`Game of Two Firms`, ) of Xiaoliang Li,
*Stability analysis of heterogeneous oligopoly games of increasing players with quadratic costs*,
`arXiv:2112.13844v1`.

In Model GB, firm 1 adjusts output proportionally to its marginal profit with adjustment speed
$k > 0$, while firm 2 plays its best response $R_2(q_1)$ under naive expectations:
$$T_{GB}(q_1, q_2) = \left(q_1 + k q_1 \left[\frac{q_2}{(q_1 + q_2)^2} - 2 c q_1\right],\;
R_2(q_1)\right).$$

## Main declarations

- `mapGB`: discrete-time duopoly iteration map $T_{GB}$ (`\eqref{eq:gb-map}`).
- `eqGB`: symmetric positive equilibrium $E_{GB}^1 = (1/\sqrt{8c}, 1/\sqrt{8c})$.
- `eqGB_isPositiveEquilibrium`, `eqGB_isEquilibrium`, `eqGB_unique`: existence and uniqueness
  of `eqGB c` among all economically admissible equilibria (`0 ≤ q i` and `0 < q 0 + q 1`) for
  `k > 0` and `c > 0`.
- `jacobianGB`, `jacobianGB_eqGB`, `charpoly_jacobianGB_eqGB`, `hasFDerivAt_mapGB`,
  `hasFDerivAt_mapGB_eqGB`, `fderiv_mapGB_eqGB_eq`: Jacobian matrix $J_{GB}(q_1, q_2)$, its
  evaluation $\mathrm{diag}(1 - k\sqrt{2c}, 0)$ at $E_{GB}^1$, and its characteristic polynomial
  $(X - (1 - k\sqrt{2c})) X$.
- `isSchurStable_jacobianGB_eqGB_iff`, `isDiscreteAttractingPt_mapGB_eqGB_iff`,
  `isDiscreteLocallyAsymptoticallyStable_mapGB_eqGB`,
  `not_isDiscreteLyapunovStable_mapGB_eqGB_of_gt`, `duopoly_equilibrium_stability`: Schur
  stability, discrete attracting-point equivalence, local asymptotic and Lyapunov stability for
  $k\sqrt{c} < \sqrt{2}$, and instability for $k\sqrt{c} > \sqrt{2}$ (`\eqref{eq:gb-stable-cd}`).

## Source correspondence

- `main.tex` lines 164–171 (`\eqref{eq:gb-map}`): `mapGB`.
- `main.tex` lines 174–192: `eqGB`,
  `eqGB_isPositiveEquilibrium`, `eqGB_unique`.
- `main.tex` lines 194–222: `jacobianGB`,
  `jacobianGB_eqGB`, `charpoly_jacobianGB_eqGB`, `hasFDerivAt_mapGB`, `fderiv_mapGB_eqGB_eq`.
- `main.tex` lines 222–232 (Proposition, `\eqref{eq:gb-stable-cd}`):
  `isSchurStable_jacobianGB_eqGB_iff`, `isDiscreteAttractingPt_mapGB_eqGB_iff`,
  `isDiscreteLocallyAsymptoticallyStable_mapGB_eqGB`,
  `not_isDiscreteLyapunovStable_mapGB_eqGB_of_gt`, `duopoly_equilibrium_stability`.

## Source notes

None.
-/

public section

open scoped Topology Matrix

namespace Papers.arxiv_2112_13844

/-! ### Iteration Map and Unique Equilibrium -/

/-- Discrete-time duopoly dynamic system $T_{GB}(q_1, q_2)$ (`\eqref{eq:gb-map}`), where firm 1
uses gradient adjustment with speed `k` and firm 2 uses best response `bestResponse c`. -/
@[expose] noncomputable def mapGB (k c : ℝ) (q : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![q 0 + k * q 0 * (q 1 / (q 0 + q 1) ^ 2 - 2 * c * q 0), bestResponse c (q 0)]

/-- Definitional unfolding of `mapGB`. -/
theorem mapGB_def :
    mapGB = fun k c q ↦
      ![q 0 + k * q 0 * (q 1 / (q 0 + q 1) ^ 2 - 2 * c * q 0), bestResponse c (q 0)] := rfl

/-- First coordinate of `mapGB k c q`. -/
@[simp]
theorem mapGB_zero (k c : ℝ) (q : Fin 2 → ℝ) :
    mapGB k c q 0 = q 0 + k * q 0 * (q 1 / (q 0 + q 1) ^ 2 - 2 * c * q 0) := rfl

/-- Second coordinate of `mapGB k c q`. -/
@[simp]
theorem mapGB_one (k c : ℝ) (q : Fin 2 → ℝ) :
    mapGB k c q 1 = bestResponse c (q 0) := rfl

/-- Positive duopoly equilibrium $E_{GB}^1 = \left(\frac{1}{\sqrt{8c}}, \frac{1}{\sqrt{8c}}\right)$
of Model GB. -/
@[expose] noncomputable def eqGB (c : ℝ) : Fin 2 → ℝ :=
  ![1 / Real.sqrt (8 * c), 1 / Real.sqrt (8 * c)]

/-- Definitional unfolding of `eqGB`. -/
theorem eqGB_def :
    eqGB = fun c ↦ ![1 / Real.sqrt (8 * c), 1 / Real.sqrt (8 * c)] := rfl

/-- First coordinate of `eqGB c`. -/
@[simp]
theorem eqGB_zero (c : ℝ) : eqGB c 0 = 1 / Real.sqrt (8 * c) := rfl

/-- Second coordinate of `eqGB c`. -/
@[simp]
theorem eqGB_one (c : ℝ) : eqGB c 1 = 1 / Real.sqrt (8 * c) := rfl

/-- Every coordinate of `eqGB c` is strictly positive when `c > 0`. -/
theorem eqGB_pos {c : ℝ} (hc : 0 < c) : ∀ i, 0 < eqGB c i := by
  intro i
  fin_cases i <;> dsimp [eqGB] <;> positivity

private lemma eqGB_symm_rel {c : ℝ} (hc : 0 < c) :
    2 * c * (2 : ℝ) ^ 2 * (1 / Real.sqrt (8 * c)) ^ 2 = (2 : ℝ) - 1 := by
  rw [one_div_pow, Real.sq_sqrt (by positivity)]
  field_simp [ne_of_gt hc]
  norm_num

/-- `eqGB c` is a strictly positive equilibrium of `mapGB k c` for all `k` and `c > 0`. -/
theorem eqGB_isPositiveEquilibrium {k c : ℝ} (hc : 0 < c) :
    IsPositiveEquilibrium (mapGB k c) (eqGB c) := by
  refine ⟨eqGB_pos hc, ?_⟩
  ext i
  fin_cases i
  · dsimp [mapGB, eqGB]
    set s : ℝ := 1 / Real.sqrt (8 * c)
    have hs_pos : 0 < s := by dsimp [s]; positivity
    have hs_sq : 8 * c * s ^ 2 = 1 := by
      dsimp [s]; rw [one_div_pow, Real.sq_sqrt (by positivity)]; field_simp [ne_of_gt hc]
    have hmar : s / (s + s) ^ 2 - 2 * c * s = 0 := by
      have h2s : s + s ≠ 0 := by positivity
      field_simp [h2s]
      linarith
    rw [hmar]
    ring
  · dsimp [mapGB, eqGB]
    have hs_pos : 0 < 1 / Real.sqrt (8 * c) := by positivity
    have hbr := bestResponse_symm_eq (n := 2) hc hs_pos le_rfl (eqGB_symm_rel hc)
    norm_num at hbr
    simpa [one_div, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8), mul_comm] using hbr

/-- `eqGB c` is an economically admissible equilibrium of `mapGB k c` for all `k` and `c > 0`. -/
theorem eqGB_isEquilibrium {k c : ℝ} (hc : 0 < c) :
    IsEquilibrium (mapGB k c) (eqGB c) :=
  (eqGB_isPositiveEquilibrium hc).isEquilibrium

/-- Uniqueness of the duopoly equilibrium: for `k > 0` and `c > 0`, every equilibrium `q` of
`mapGB k c` (with `0 ≤ q i` and `0 < q 0 + q 1`) equals `eqGB c`. -/
theorem eqGB_unique {k c : ℝ} {q : Fin 2 → ℝ} (hk : 0 < k) (hc : 0 < c)
    (hq : IsEquilibrium (mapGB k c) q) : q = eqGB c := by
  obtain ⟨hq_nonneg, hq_sum, hfix⟩ := hq
  have hfix0 : q 0 + k * q 0 * (q 1 / (q 0 + q 1) ^ 2 - 2 * c * q 0) = q 0 := by
    simpa [mapGB_zero] using congr_fun hfix 0
  have hfix1 : bestResponse c (q 0) = q 1 := by
    simpa [mapGB_one] using congr_fun hfix 1
  have hq0_pos : 0 < q 0 := by
    by_contra hle
    have hq0 : q 0 = 0 := le_antisymm (not_lt.mp hle) (hq_nonneg 0)
    have hq1 : q 1 = 0 := by rw [← hfix1, hq0, bestResponse_zero_left]
    rw [Fin.sum_univ_two, hq0, hq1] at hq_sum
    linarith
  have hq1_pos : 0 < q 1 := by
    rw [← hfix1]
    exact bestResponse_pos hc hq0_pos
  have hsum_ne : q 0 + q 1 ≠ 0 := by positivity
  have heq1 : q 1 = 2 * c * q 0 * (q 0 + q 1) ^ 2 := by
    have hprod : k * q 0 * (q 1 / (q 0 + q 1) ^ 2 - 2 * c * q 0) = 0 := by linarith
    have hbracket : q 1 / (q 0 + q 1) ^ 2 - 2 * c * q 0 = 0 :=
      (mul_eq_zero.mp hprod).resolve_left (by positivity)
    have hdiv : q 1 / (q 0 + q 1) ^ 2 = 2 * c * q 0 := sub_eq_zero.mp hbracket
    calc
      q 1 = (q 1 / (q 0 + q 1) ^ 2) * (q 0 + q 1) ^ 2 := by field_simp [hsum_ne]
      _ = 2 * c * q 0 * (q 0 + q 1) ^ 2 := by rw [hdiv]
  have heq2 : q 0 = 2 * c * q 1 * (q 0 + q 1) ^ 2 := by
    have hspec := bestResponse_spec hc hq0_pos
    rw [hfix1] at hspec
    linarith
  have hdiff : (q 1 - q 0) * (1 + 2 * c * (q 0 + q 1) ^ 2) = 0 := by linarith
  have hq10 : q 1 = q 0 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (by positivity))
  have hsq : 8 * c * q 0 ^ 2 = 1 := by
    have : q 0 = 8 * c * q 0 ^ 3 := by
      calc
        q 0 = 2 * c * q 1 * (q 0 + q 1) ^ 2 := heq2
        _ = 2 * c * q 0 * (q 0 + q 0) ^ 2 := by rw [hq10]
        _ = 8 * c * q 0 ^ 3 := by ring
    have : q 0 * (8 * c * q 0 ^ 2 - 1) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (ne_of_gt hq0_pos))
  have hq0_val : q 0 = 1 / Real.sqrt (8 * c) := by
    have hsq' : q 0 ^ 2 = (1 / Real.sqrt (8 * c)) ^ 2 := by
      rw [one_div_pow, Real.sq_sqrt (by positivity)]
      field_simp [ne_of_gt hc]
      linarith
    exact (sq_eq_sq₀ (le_of_lt hq0_pos) (by positivity)).mp hsq'
  ext i
  fin_cases i
  · exact hq0_val
  · simp [hq10, hq0_val]

/-! ### Jacobian Matrix and Local Stability (Proposition `eq:gb-stable-cd`) -/

/-- Analytical Jacobian matrix $J_{GB}(q_1, q_2)$ of the duopoly map $T_{GB}$ at interior outputs
$(q_1, q_2)$ (`main.tex` lines 194–212). -/
@[expose] noncomputable def jacobianGB (k c : ℝ) (q : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => 1 + k * q 1 * ((q 1 - q 0) / (q 0 + q 1) ^ 3) - 4 * c * k * q 0
    | 0, 1 => k * q 0 * ((q 0 - q 1) / (q 0 + q 1) ^ 3)
    | 1, 0 =>
        -(4 * c * q 0 * q 1 + 4 * c * q 1 ^ 2 - 1) /
          (2 * c * (q 0 ^ 2 + 4 * q 0 * q 1 + 3 * q 1 ^ 2))
    | 1, 1 => 0

/-- Definitional unfolding of `jacobianGB`. -/
theorem jacobianGB_def :
    jacobianGB = fun k c q ↦
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => 1 + k * q 1 * ((q 1 - q 0) / (q 0 + q 1) ^ 3) - 4 * c * k * q 0
        | 0, 1 => k * q 0 * ((q 0 - q 1) / (q 0 + q 1) ^ 3)
        | 1, 0 =>
            -(4 * c * q 0 * q 1 + 4 * c * q 1 ^ 2 - 1) /
              (2 * c * (q 0 ^ 2 + 4 * q 0 * q 1 + 3 * q 1 ^ 2))
        | 1, 1 => 0 := rfl

/-- `(0, 0)` entry of `jacobianGB k c q`. -/
@[simp]
theorem jacobianGB_zero_zero (k c : ℝ) (q : Fin 2 → ℝ) :
    jacobianGB k c q 0 0 = 1 + k * q 1 * ((q 1 - q 0) / (q 0 + q 1) ^ 3) - 4 * c * k * q 0 := rfl

/-- `(0, 1)` entry of `jacobianGB k c q`. -/
@[simp]
theorem jacobianGB_zero_one (k c : ℝ) (q : Fin 2 → ℝ) :
    jacobianGB k c q 0 1 = k * q 0 * ((q 0 - q 1) / (q 0 + q 1) ^ 3) := rfl

/-- `(1, 0)` entry of `jacobianGB k c q`. -/
@[simp]
theorem jacobianGB_one_zero (k c : ℝ) (q : Fin 2 → ℝ) :
    jacobianGB k c q 1 0 =
      -(4 * c * q 0 * q 1 + 4 * c * q 1 ^ 2 - 1) /
        (2 * c * (q 0 ^ 2 + 4 * q 0 * q 1 + 3 * q 1 ^ 2)) := rfl

/-- `(1, 1)` entry of `jacobianGB k c q`. -/
@[simp]
theorem jacobianGB_one_one (k c : ℝ) (q : Fin 2 → ℝ) :
    jacobianGB k c q 1 1 = 0 := rfl

/-- Evaluation of `jacobianGB k c` at the positive equilibrium `eqGB c`:
$J_{GB}(E_{GB}^1) = \mathrm{diag}(1 - k\sqrt{2c}, 0)$. -/
theorem jacobianGB_eqGB {k c : ℝ} (hc : 0 < c) :
    jacobianGB k c (eqGB c) = Matrix.diagonal ![1 - k * Real.sqrt (2 * c), 0] := by
  ext i j
  fin_cases i <;> fin_cases j
  · dsimp [jacobianGB, eqGB]
    simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_zero]
    set s : ℝ := 1 / Real.sqrt (8 * c)
    have h4c : 4 * c * s = Real.sqrt (2 * c) := by
      dsimp [s]
      have h8 : Real.sqrt (8 * c) = 2 * Real.sqrt (2 * c) := by
        rw [show (8 * c : ℝ) = 2 ^ 2 * (2 * c) by ring, Real.sqrt_mul (by positivity),
          Real.sqrt_sq (by norm_num)]
      rw [h8]
      have hsqrt_ne : Real.sqrt (2 * c) ≠ 0 := by positivity
      field_simp [hsqrt_ne]
      rw [Real.sq_sqrt (by positivity)]
      ring
    calc
      1 + k * s * ((s - s) / (s + s) ^ 3) - 4 * c * k * s
          = 1 - k * (4 * c * s) := by ring
      _ = 1 - k * Real.sqrt (2 * c) := by rw [h4c]
  · simp [jacobianGB, eqGB]
  · dsimp [jacobianGB, eqGB]
    simp only [Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0)]
    set s : ℝ := 1 / Real.sqrt (8 * c)
    have hs_sq : 8 * c * s ^ 2 = 1 := by
      dsimp [s]; rw [one_div_pow, Real.sq_sqrt (by positivity)]; field_simp [ne_of_gt hc]
    have hnum : 4 * c * s * s + 4 * c * s ^ 2 - 1 = 0 := by linarith
    rw [hnum]
    ring
  · simp [jacobianGB]

/-- Total Fréchet derivative of `mapGB k c` at any interior equilibrium-manifold point `(q 0, q 1)`
with `0 < q 0`, `0 < q 1`, and `q 0 - 2 * c * q 1 * (q 0 + q 1) ^ 2 = 0` (`main.tex` lines
194–212). -/
theorem hasFDerivAt_mapGB {k c : ℝ} {q : Fin 2 → ℝ} (hc : 0 < c) (hq0 : 0 < q 0) (hq1 : 0 < q 1)
    (heq2 : q 0 - 2 * c * q 1 * (q 0 + q 1) ^ 2 = 0) :
    HasFDerivAt (mapGB k c) (Matrix.toLin' (jacobianGB k c q)).toContinuousLinearMap q := by
  have hp0 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 0)
      (ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ) q :=
    (ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ).hasFDerivAt
  have hp1 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 1)
      (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ) q :=
    (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ).hasFDerivAt
  have hsum_ne : q 0 + q 1 ≠ 0 := by positivity
  have hcoord0 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ mapGB k c x 0)
      ((1 + k * q 1 * ((q 1 - q 0) / (q 0 + q 1) ^ 3) - 4 * c * k * q 0) •
          (ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ) +
        (k * q 0 * ((q 0 - q 1) / (q 0 + q 1) ^ 3)) •
          (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ)) q := by
    simpa [mapGB_zero, gradientAdj_apply] using
      hasFDerivAt_gradientAdj (k := k) (c := c) hp0 hp1 hsum_ne
  have hcoord1 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ mapGB k c x 1)
      ((-(4 * c * q 0 * q 1 + 4 * c * q 1 ^ 2 - 1) /
          (2 * c * (q 0 ^ 2 + 4 * q 0 * q 1 + 3 * q 1 ^ 2))) •
        (ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ)) q := by
    have hr := (hasStrictDerivAt_bestResponse hc hq0).hasDerivAt.comp_hasFDerivAt q hp0
    have hrq : bestResponse c (q 0) = q 1 :=
      bestResponse_eq_of_spec hc hq0 hq1 (by linear_combination heq2)
    rw [hrq] at hr
    exact hr
  have hpi : HasFDerivAt (mapGB k c)
      (ContinuousLinearMap.pi ![
        (1 + k * q 1 * ((q 1 - q 0) / (q 0 + q 1) ^ 3) - 4 * c * k * q 0) •
            (ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ) +
          (k * q 0 * ((q 0 - q 1) / (q 0 + q 1) ^ 3)) •
            (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ),
        (-(4 * c * q 0 * q 1 + 4 * c * q 1 ^ 2 - 1) /
            (2 * c * (q 0 ^ 2 + 4 * q 0 * q 1 + 3 * q 1 ^ 2))) •
          (ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ)]) q := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · simpa using hcoord0
    · simpa using hcoord1
  convert hpi using 1
  ext v i
  fin_cases i
  · simp [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, jacobianGB_zero_zero, jacobianGB_zero_one]
  · simp [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, jacobianGB_one_zero, jacobianGB_one_one]

/-- Total Fréchet derivative of `mapGB k c` at the positive equilibrium `eqGB c`. -/
theorem hasFDerivAt_mapGB_eqGB {k c : ℝ} (hc : 0 < c) :
    HasFDerivAt (mapGB k c)
      (Matrix.toLin' (Matrix.diagonal ![1 - k * Real.sqrt (2 * c), 0])).toContinuousLinearMap
      (eqGB c) := by
  have hpos := eqGB_pos hc
  have heq2 : eqGB c 0 - 2 * c * eqGB c 1 * (eqGB c 0 + eqGB c 1) ^ 2 = 0 := by
    simp only [eqGB_zero, eqGB_one]
    set s : ℝ := 1 / Real.sqrt (8 * c)
    have hs_sq : 8 * c * s ^ 2 = 1 := by
      dsimp [s]; rw [one_div_pow, Real.sq_sqrt (by positivity)]; field_simp [ne_of_gt hc]
    calc
      s - 2 * c * s * (s + s) ^ 2 = s * (1 - 8 * c * s ^ 2) := by ring
      _ = 0 := by rw [hs_sq]; ring
  rw [← jacobianGB_eqGB hc]
  exact hasFDerivAt_mapGB hc (hpos 0) (hpos 1) heq2

/-- Fréchet derivative of `mapGB k c` at `eqGB c`. -/
theorem fderiv_mapGB_eqGB_eq {k c : ℝ} (hc : 0 < c) :
    fderiv ℝ (mapGB k c) (eqGB c) =
      (Matrix.toLin' (Matrix.diagonal ![1 - k * Real.sqrt (2 * c), 0])).toContinuousLinearMap :=
  (hasFDerivAt_mapGB_eqGB hc).fderiv

/-- Characteristic polynomial of `jacobianGB k c (eqGB c)` (`main.tex` line 222):
$(X - (1 - k\sqrt{2c})) X$, with eigenvalues $1 - k\sqrt{2c}$ and $0$. -/
theorem charpoly_jacobianGB_eqGB {k c : ℝ} (hc : 0 < c) :
    (jacobianGB k c (eqGB c)).charpoly =
      (Polynomial.X - Polynomial.C (1 - k * Real.sqrt (2 * c))) * Polynomial.X := by
  rw [jacobianGB_eqGB hc, Matrix.charpoly_diagonal, Fin.prod_univ_two]
  simp

private lemma hasFDerivAt_mapGB_jacobian {k c : ℝ} (hc : 0 < c) :
    HasFDerivAt (mapGB k c)
      (Matrix.toLin' (jacobianGB k c (eqGB c))).toContinuousLinearMap (eqGB c) := by
  rw [jacobianGB_eqGB hc]
  exact hasFDerivAt_mapGB_eqGB hc

private lemma sqrt_two_mul_mul_lt_two_iff {k c : ℝ} :
    k * Real.sqrt (2 * c) < 2 ↔ k * Real.sqrt c < Real.sqrt 2 := by
  have hsqrt : k * Real.sqrt (2 * c) = Real.sqrt 2 * (k * Real.sqrt c) := by
    rw [Real.sqrt_mul (by norm_num)]
    ring
  have h2 : (2 : ℝ) = Real.sqrt 2 * Real.sqrt 2 := (Real.mul_self_sqrt (by norm_num)).symm
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [hsqrt]
  nth_rw 2 [h2]
  constructor <;> intro h <;> nlinarith

private lemma two_lt_sqrt_two_mul_mul_iff {k c : ℝ} :
    2 < k * Real.sqrt (2 * c) ↔ Real.sqrt 2 < k * Real.sqrt c := by
  have hsqrt : k * Real.sqrt (2 * c) = Real.sqrt 2 * (k * Real.sqrt c) := by
    rw [Real.sqrt_mul (by norm_num)]
    ring
  have h2 : (2 : ℝ) = Real.sqrt 2 * Real.sqrt 2 := (Real.mul_self_sqrt (by norm_num)).symm
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [hsqrt]
  nth_rw 1 [h2]
  constructor <;> intro h <;> nlinarith

/-- Necessary and sufficient condition for Schur stability of `jacobianGB k c (eqGB c)` for
`k > 0` and `c > 0`: $k\sqrt{c} < \sqrt{2}$. -/
theorem isSchurStable_jacobianGB_eqGB_iff {k c : ℝ} (hk : 0 < k) (hc : 0 < c) :
    (jacobianGB k c (eqGB c)).IsSchurStable ↔ k * Real.sqrt c < Real.sqrt 2 := by
  rw [jacobianGB_eqGB hc, isSchurStable_diagonal_iff]
  have hpos : 0 < k * Real.sqrt (2 * c) := by positivity
  rw [← sqrt_two_mul_mul_lt_two_iff]
  constructor
  · intro h
    have h0 : |1 - k * Real.sqrt (2 * c)| < 1 := by simpa using h 0
    linarith [(abs_lt.mp h0).1]
  · intro hlt2 i
    fin_cases i
    · dsimp
      rw [abs_lt]
      constructor <;> linarith
    · simp

/-- Equivalence between `Dynamics.IsDiscreteAttractingPt (mapGB k c) (eqGB c)` and
$k\sqrt{c} < \sqrt{2}$ for `k > 0` and `c > 0` (`\eqref{eq:gb-stable-cd}`). -/
theorem isDiscreteAttractingPt_mapGB_eqGB_iff {k c : ℝ} (hk : 0 < k) (hc : 0 < c) :
    Dynamics.IsDiscreteAttractingPt (mapGB k c) (eqGB c) ↔ k * Real.sqrt c < Real.sqrt 2 := by
  rw [isDiscreteAttractingPt_iff_of_hasFDerivAt (eqGB_isPositiveEquilibrium hc).2
    (hasFDerivAt_mapGB_jacobian hc)]
  exact isSchurStable_jacobianGB_eqGB_iff hk hc

/-- Local asymptotic stability of `eqGB c` under `mapGB k c` for `k > 0`, `c > 0`, and
$k\sqrt{c} < \sqrt{2}$ (`\eqref{eq:gb-stable-cd}`). -/
theorem isDiscreteLocallyAsymptoticallyStable_mapGB_eqGB {k c : ℝ} (hk : 0 < k) (hc : 0 < c)
    (hlt : k * Real.sqrt c < Real.sqrt 2) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable (mapGB k c) (eqGB c) :=
  isDiscreteLocallyAsymptoticallyStable_of_hasFDerivAt_schurStable
    (eqGB_isPositiveEquilibrium hc).2 (hasFDerivAt_mapGB_jacobian hc)
    ((isSchurStable_jacobianGB_eqGB_iff hk hc).mpr hlt)

/-- Instability of `eqGB c` under `mapGB k c` when $k\sqrt{c} > \sqrt{2}$: the eigenvalue
$1 - k\sqrt{2c} < -1$ yields failure of discrete Lyapunov stability. -/
theorem not_isDiscreteLyapunovStable_mapGB_eqGB_of_gt {k c : ℝ} (_hk : 0 < k) (hc : 0 < c)
    (hgt : Real.sqrt 2 < k * Real.sqrt c) :
    ¬ Dynamics.IsDiscreteLyapunovStable (mapGB k c) (eqGB c) := by
  refine not_isDiscreteLyapunovStable_of_hasFDerivAt_charpoly_root
    (eqGB_isPositiveEquilibrium hc).2 (hasFDerivAt_mapGB_jacobian hc) ?_
  have h2lt : 2 < k * Real.sqrt (2 * c) := two_lt_sqrt_two_mul_mul_iff.mpr hgt
  refine ⟨((1 - k * Real.sqrt (2 * c) : ℝ) : ℂ), ?_, ?_⟩
  · rw [charpoly_jacobianGB_eqGB hc]
    simp
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    linarith

/-- Existence, uniqueness, and local stability/instability dichotomy of the equilibrium $E_{GB}^1$
of Model GB (Section 2 Proposition, `\eqref{eq:gb-stable-cd}`). -/
theorem duopoly_equilibrium_stability {k c : ℝ} (hk : 0 < k) (hc : 0 < c) :
    (∃! E, IsEquilibrium (mapGB k c) E) ∧
      IsPositiveEquilibrium (mapGB k c) (eqGB c) ∧
      (Dynamics.IsDiscreteAttractingPt (mapGB k c) (eqGB c) ↔
        k * Real.sqrt c < Real.sqrt 2) ∧
      (k * Real.sqrt c < Real.sqrt 2 →
        Dynamics.IsDiscreteLocallyAsymptoticallyStable (mapGB k c) (eqGB c) ∧
          Dynamics.IsDiscreteLyapunovStable (mapGB k c) (eqGB c)) ∧
      (Real.sqrt 2 < k * Real.sqrt c →
        ¬ Dynamics.IsDiscreteLyapunovStable (mapGB k c) (eqGB c) ∧
          ¬ Dynamics.IsDiscreteLocallyAsymptoticallyStable (mapGB k c) (eqGB c)) := by
  refine ⟨⟨eqGB c, eqGB_isEquilibrium hc, fun _ hE ↦ eqGB_unique hk hc hE⟩,
    eqGB_isPositiveEquilibrium hc, isDiscreteAttractingPt_mapGB_eqGB_iff hk hc, ?_, ?_⟩
  · intro hlt
    have hlas := isDiscreteLocallyAsymptoticallyStable_mapGB_eqGB hk hc hlt
    exact ⟨hlas, hlas.isDiscreteLyapunovStable⟩
  · intro hgt
    have hnot := not_isDiscreteLyapunovStable_mapGB_eqGB_of_gt hk hc hgt
    exact ⟨hnot, fun hlas ↦ hnot hlas.isDiscreteLyapunovStable⟩

end Papers.arxiv_2112_13844
