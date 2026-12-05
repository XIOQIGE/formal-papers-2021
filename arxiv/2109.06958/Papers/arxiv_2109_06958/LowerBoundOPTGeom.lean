module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claire Mathieu, Hang Zhou, "Probabilistic
   Analysis of Euclidean Capacitated Vehicle Routing", arXiv:2109.06958,
   https://arxiv.org/abs/2109.06958, DOI: https://doi.org/10.4230/LIPIcs.ISAAC.2021.43. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_06958.Preliminaries
public import Papers.arxiv_2109_06958.TSPUpperBound
public import Papers.arxiv_2109_06958.UpperBoundHelpers

import Mathlib.Data.List.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Geometry, Decomposition, and Mixed Tours for `lem:OPT-better`

This module formalizes the deterministic geometric constructions of Section 5.1 of Mathieu and Zhou
(`arXiv:2109.06958`, `main.tex` lines 265–554):

## Main definitions

- `depotLower`: fixed depot `O = (1 / 2, -1000)`.
- `c1Lower`: explicit positive constant `c₁ ∈ (0, β)` from `main.tex:550` (roughly `0.000068`).
- `optQ`, `optD`, `optM`, `optH`, `optW`, `optL`: exact integer-rounded decomposition parameters
  avoiding non-integrality assumptions on `n^(1/4)` and `m`.
- `rectTypeI`, `rectTypeII`, `rectTypeIIIBox`, `rectTypeIIIBot`: the three-type decomposition of
  `[0, 1)²`.

## Main results

- `c1Lower_pos`, `c1Lower_lt_tspBeta`, `c1Lower_lt_betaTerm`: positivity and strict gap against
  `tspBeta`.
- `mixed_path_cost_bound` (`fact:Ti`, `main.tex:383-432`): `cost(T_i) < δ(O, P₁) + 1/4000 + n_i W +
  (W + 2 D)`.
- `exists_mixed_route_cost_le`: existence of a feasible CVRP route covering `V_A ∪ V_{B₁} ∪ V_{B₂}`
  satisfying `eqn:T-mix-1`.
- `tspCost_grid_rects_stitch_le`: deterministic column-wise stitching bound for a `q × p` array of
  axis-aligned rectangles inside `[0, 1]²`.
-/

open Filter Topology
open scoped ENNReal

public section

namespace Papers.arxiv_2109_06958

section LowerBoundOPTGeom

/-! ### 1. Depot, `c₁`, and exact integer-rounded decomposition parameters -/

/-- Fixed depot `O = (1 / 2, -1000)` from Section 5 (`main.tex:265`). -/
noncomputable def depotLower : Plane :=
  WithLp.toLp 2 ![(1 / 2 : ℝ), (-1000 : ℝ)]

theorem depotLower_coord0 : depotLower 0 = 1 / 2 := by unfold depotLower; rfl

theorem depotLower_coord1 : depotLower 1 = -1000 := by unfold depotLower; rfl

/-- Explicit positive constant `c₁` from `main.tex:550` (approximately `0.0000678`):
`c₁ = (1 / (8 * (40 - β₀))) * ((9 β₀ / 10 - 1 / 2) * β₀ - 1 / 50)`. -/
noncomputable def c1Lower : ℝ :=
  (1 / (8 * (40 - betaLower))) * (((9 * betaLower / 10 - 1 / 2) * betaLower) - 1 / 50)

theorem c1Lower_eq :
    c1Lower =
      (1 / (8 * (40 - betaLower))) * (((9 * betaLower / 10 - 1 / 2) * betaLower) - 1 / 50) := by
  rw [c1Lower]

theorem c1Lower_pos : 0 < c1Lower := by
  rw [c1Lower_eq, betaLower_eq]; norm_num

theorem c1Lower_lt_tspBeta : c1Lower < tspBeta := by
  have h1 : c1Lower < betaLower := by rw [c1Lower_eq, betaLower_eq]; norm_num
  exact lt_trans h1 betaLower_lt_tspBeta

theorem c1Lower_lt_betaTerm :
    c1Lower < (1 / (8 * (40 - tspBeta))) * (((9 * tspBeta / 10 - 1 / 2) * tspBeta) - 1 / 50) := by
  have hlo : betaLower < tspBeta := betaLower_lt_tspBeta
  have hhi : tspBeta < betaUpper := tspBeta_lt_betaUpper
  have hb0 : betaLower = 0.62866 := betaLower_eq
  have hb1 : betaUpper = 0.92117 := betaUpper_eq
  have hnum_lt :
      ((9 * betaLower / 10 - 1 / 2) * betaLower) - 1 / 50 <
      ((9 * tspBeta / 10 - 1 / 2) * tspBeta) - 1 / 50 := by
    have hpos1 : 0 < 9 * betaLower / 10 - 1 / 2 := by rw [hb0]; norm_num
    have hpos2 : 0 < betaLower := by rw [hb0]; norm_num
    nlinarith
  have hnum_pos : 0 < ((9 * betaLower / 10 - 1 / 2) * betaLower) - 1 / 50 := by
    rw [hb0]; norm_num
  have hden_lt : 8 * (40 - tspBeta) < 8 * (40 - betaLower) := by linarith
  have hden_pos : 0 < 8 * (40 - tspBeta) := by linarith [hb1]
  have hinv_lt : 1 / (8 * (40 - betaLower)) < 1 / (8 * (40 - tspBeta)) :=
    div_lt_div_of_pos_left zero_lt_one hden_pos hden_lt
  rw [c1Lower_eq]
  have hinv_nn : 0 ≤ 1 / (8 * (40 - betaLower)) := by rw [hb0]; norm_num
  exact mul_lt_mul'' hinv_lt hnum_lt hinv_nn (le_of_lt hnum_pos)

/-- Exact integer box count `q(n) = max 1 ⌊n^(1/4)⌋ = max 1 (Nat.sqrt (Nat.sqrt n))`. -/
def optQ (n : ℕ) : ℕ := max 1 (Nat.sqrt (Nat.sqrt n))

/-- Box width `D(n) = 1 / q(n)`. -/
noncomputable def optD (n : ℕ) : ℝ := 1 / (optQ n : ℝ)

/-- Exact integer number of Type I rectangles per box:
`m(n) = max 1 ⌈5 √n / ((40 - β) * q(n))⌉`. -/
noncomputable def optM (n : ℕ) : ℕ :=
  max 1 (Nat.ceil (5 * Real.sqrt (n : ℝ) / ((40 - tspBeta) * (optQ n : ℝ))))

/-- Height of each Type I rectangle: `H = (1 - ε₂) / (8 m)`. -/
noncomputable def optH (ε₂ : ℝ) (n : ℕ) : ℝ := (1 - ε₂) / (8 * (optM n : ℝ))

/-- Width of each Type II rectangle: `W = (β / 10) / √n`. -/
noncomputable def optW (n : ℕ) : ℝ := (tspBeta / 10) / Real.sqrt (n : ℝ)

/-- Width of the Type III rectangle inside each box: `L = max 0 (D - 2 m W)`. -/
noncomputable def optL (n : ℕ) : ℝ := max 0 (optD n - 2 * (optM n : ℝ) * optW n)

theorem optD_eq (n : ℕ) : optD n = 1 / (optQ n : ℝ) := by rw [optD]

theorem optH_eq (ε₂ : ℝ) (n : ℕ) : optH ε₂ n = (1 - ε₂) / (8 * (optM n : ℝ)) := by rw [optH]

theorem optW_eq (n : ℕ) : optW n = (tspBeta / 10) / Real.sqrt (n : ℝ) := by rw [optW]

theorem optL_eq (n : ℕ) : optL n = max 0 (optD n - 2 * (optM n : ℝ) * optW n) := by rw [optL]

theorem optQ_pos (n : ℕ) : 1 ≤ optQ n := le_max_left _ _

theorem optM_pos (n : ℕ) : 1 ≤ optM n := le_max_left _ _

theorem optD_pos (n : ℕ) : 0 < optD n := by
  rw [optD]; exact div_pos zero_lt_one (Nat.cast_pos.mpr (optQ_pos n))

theorem optH_pos {ε₂ : ℝ} (hε₂ : ε₂ < 1) (n : ℕ) : 0 < optH ε₂ n := by
  rw [optH]
  exact div_pos (by linarith) (mul_pos (by norm_num) (Nat.cast_pos.mpr (optM_pos n)))

theorem optW_pos {n : ℕ} (hn : 1 ≤ n) : 0 < optW n := by
  rw [optW]
  have hbeta : 0 < tspBeta := lt_trans (by rw [betaLower_eq]; norm_num) betaLower_lt_tspBeta
  exact div_pos (by positivity) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))

theorem optQ_bounds {n : ℕ} (hn : 16 ≤ n) :
    (optQ n : ℝ) ^ 4 ≤ (n : ℝ) ∧ (n : ℝ) < ((optQ n : ℝ) + 1) ^ 4 ∧
    (optQ n : ℝ) ^ 2 ≤ Real.sqrt (n : ℝ) ∧ Real.sqrt (n : ℝ) < ((optQ n : ℝ) + 1) ^ 2 := by
  have hss_pos : 1 ≤ Nat.sqrt (Nat.sqrt n) := by
    have h1 : 4 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
    exact Nat.le_sqrt.mpr (by omega)
  have hq_eq : optQ n = Nat.sqrt (Nat.sqrt n) := max_eq_right hss_pos
  have hsq1 : (optQ n) ^ 2 ≤ Nat.sqrt n := by
    rw [hq_eq, sq]; exact Nat.sqrt_le (Nat.sqrt n)
  have hsq2 : Nat.sqrt n < (optQ n + 1) ^ 2 := by
    rw [hq_eq, sq]; exact Nat.lt_succ_sqrt (Nat.sqrt n)
  have h4lo : (optQ n) ^ 4 ≤ n := by
    have h1 : (optQ n) ^ 2 * (optQ n) ^ 2 ≤ Nat.sqrt n * Nat.sqrt n := Nat.mul_le_mul hsq1 hsq1
    have h2 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
    have h3 : (optQ n) ^ 4 = (optQ n) ^ 2 * (optQ n) ^ 2 := by ring
    omega
  have h4hi : n < (optQ n + 1) ^ 4 := by
    have h1 : Nat.sqrt n + 1 ≤ (optQ n + 1) ^ 2 := by omega
    have h2 : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
    have h3 : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ (optQ n + 1) ^ 2 * (optQ n + 1) ^ 2 :=
      Nat.mul_le_mul h1 h1
    have h4 : (optQ n + 1) ^ 4 = (optQ n + 1) ^ 2 * (optQ n + 1) ^ 2 := by ring
    omega
  have h4loR : (optQ n : ℝ) ^ 4 ≤ (n : ℝ) := by exact_mod_cast h4lo
  have h4hiR : (n : ℝ) < ((optQ n : ℝ) + 1) ^ 4 := by exact_mod_cast h4hi
  have h2lo : (optQ n : ℝ) ^ 2 ≤ Real.sqrt (n : ℝ) := by
    have h1 := Real.sqrt_le_sqrt h4loR
    have heq : (optQ n : ℝ) ^ 4 = ((optQ n : ℝ) ^ 2) ^ 2 := by ring
    rw [heq, Real.sqrt_sq (sq_nonneg _)] at h1
    exact h1
  have h2hi : Real.sqrt (n : ℝ) < ((optQ n : ℝ) + 1) ^ 2 := by
    have h1 := Real.sqrt_lt_sqrt (Nat.cast_nonneg n) h4hiR
    have heq : ((optQ n : ℝ) + 1) ^ 4 = (((optQ n : ℝ) + 1) ^ 2) ^ 2 := by ring
    rw [heq, Real.sqrt_sq (sq_nonneg _)] at h1
    exact h1
  exact ⟨h4loR, h4hiR, h2lo, h2hi⟩

theorem optQ_tendsto_atTop : Tendsto (fun n ↦ (optQ n : ℝ)) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨max 16 ((Nat.ceil (max b 0) + 1) ^ 4), fun n hn ↦ ?_⟩
  have hn16 : 16 ≤ n := le_trans (le_max_left _ _) hn
  have hge : ((Nat.ceil (max b 0) + 1 : ℕ) : ℝ) ^ 4 ≤ (n : ℝ) := by
    exact_mod_cast le_trans (le_max_right _ _) hn
  have hhi := (optQ_bounds hn16).2.1
  have hlt : ((Nat.ceil (max b 0) + 1 : ℕ) : ℝ) < (optQ n : ℝ) + 1 := by
    by_contra hle; push Not at hle
    have hpow : ((optQ n : ℝ) + 1) ^ 4 ≤ ((Nat.ceil (max b 0) + 1 : ℕ) : ℝ) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hle 4
    linarith
  have hce : b ≤ (Nat.ceil (max b 0) : ℝ) := (le_max_left b 0).trans (Nat.le_ceil _)
  push_cast at hlt
  linarith

theorem optQM_bounds {n : ℕ} (hn : 16 ≤ n) :
    5 * Real.sqrt (n : ℝ) / (40 - tspBeta) ≤ (optQ n : ℝ) * (optM n : ℝ) ∧
    (optQ n : ℝ) * (optM n : ℝ) ≤
      5 * Real.sqrt (n : ℝ) / (40 - tspBeta) + 2 * (optQ n : ℝ) := by
  have hq_pos : (0 : ℝ) < (optQ n : ℝ) := Nat.cast_pos.mpr (optQ_pos n)
  have h40 : 0 < 40 - tspBeta := by linarith [tspBeta_lt_betaUpper, betaUpper_eq]
  have hm_ge : 5 * Real.sqrt (n : ℝ) / ((40 - tspBeta) * (optQ n : ℝ)) ≤ (optM n : ℝ) := by
    have h1 : 5 * Real.sqrt (n : ℝ) / ((40 - tspBeta) * (optQ n : ℝ)) ≤
        (Nat.ceil (5 * Real.sqrt (n : ℝ) / ((40 - tspBeta) * (optQ n : ℝ))) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (5 * Real.sqrt (n : ℝ) / ((40 - tspBeta) * (optQ n : ℝ))) : ℝ) ≤
        (optM n : ℝ) := by exact_mod_cast le_max_right 1 _
    linarith
  have hm_le : (optM n : ℝ) ≤
      5 * Real.sqrt (n : ℝ) / ((40 - tspBeta) * (optQ n : ℝ)) + 2 := by
    have hceil_lt : (Nat.ceil (5 * Real.sqrt (n : ℝ) / ((40 - tspBeta) * (optQ n : ℝ))) : ℝ) <
        5 * Real.sqrt (n : ℝ) / ((40 - tspBeta) * (optQ n : ℝ)) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    dsimp only [optM]
    rcases max_choice 1 (Nat.ceil (5 * Real.sqrt (n : ℝ) / ((40 - tspBeta) * (optQ n : ℝ)))) with
      h1 | h2
    · have hdiv : 0 ≤ 5 * Real.sqrt (n : ℝ) / ((40 - tspBeta) * (optQ n : ℝ)) := by positivity
      rw [h1]; push_cast; linarith
    · rw [h2]; linarith
  constructor
  · have hmul := mul_le_mul_of_nonneg_left hm_ge (le_of_lt hq_pos)
    have heq : (optQ n : ℝ) * (5 * Real.sqrt (n : ℝ) / ((40 - tspBeta) * (optQ n : ℝ))) =
        5 * Real.sqrt (n : ℝ) / (40 - tspBeta) := by field_simp [hq_pos.ne', h40.ne']
    linarith
  · have hmul := mul_le_mul_of_nonneg_left hm_le (le_of_lt hq_pos)
    have heq : (optQ n : ℝ) * (5 * Real.sqrt (n : ℝ) / ((40 - tspBeta) * (optQ n : ℝ)) + 2) =
        5 * Real.sqrt (n : ℝ) / (40 - tspBeta) + 2 * (optQ n : ℝ) := by
      field_simp [hq_pos.ne', h40.ne']
    linarith

/-! ### 2. The three-type rectangle decomposition of `[0, 1)²` -/

/-- Type I rectangle `(i, j)` in box `i : Fin (optQ n)`, row `j : Fin (optM n)`. -/
noncomputable def rectTypeI (ε₂ : ℝ) (hε₂ : ε₂ < 1) (n : ℕ)
    (i : Fin (optQ n)) (j : Fin (optM n)) : Rect where
  x0 := (i.val : ℝ) * optD n
  w := optD n
  y0 := (7 + ε₂) / 8 + (j.val : ℝ) * optH ε₂ n
  h := optH ε₂ n
  hw := (optD_pos n).le
  hh := (optH_pos hε₂ n).le

/-- Type II rectangle `(i, j)` in box `i : Fin (optQ n)`, slice `j : Fin (2 * optM n)`. -/
noncomputable def rectTypeII (ε₂ : ℝ) (hε₂ : ε₂ < 1) (n : ℕ) (hn : 1 ≤ n)
    (i : Fin (optQ n)) (j : Fin (2 * optM n)) : Rect where
  x0 := (i.val : ℝ) * optD n + (j.val : ℝ) * optW n
  w := optW n
  y0 := (3 + ε₂) / 4
  h := (1 - ε₂) / 8
  hw := (optW_pos hn).le
  hh := by linarith

/-- Type III rectangle inside box `i : Fin (optQ n)` (right of the `2 m` Type II slices). -/
noncomputable def rectTypeIIIBox (ε₂ : ℝ) (hε₂ : ε₂ < 1) (n : ℕ) (i : Fin (optQ n)) : Rect where
  x0 := (i.val : ℝ) * optD n + 2 * (optM n : ℝ) * optW n
  w := optL n
  y0 := (3 + ε₂) / 4
  h := (1 - ε₂) / 8
  hw := le_max_left 0 _
  hh := by linarith

/-- Lower Type III rectangle `[0, 1] × [0, (3 + ε₂) / 4]`. -/
noncomputable def rectTypeIIIBot (ε₂ : ℝ) (hε₂0 : 0 ≤ ε₂) : Rect where
  x0 := 0
  w := 1
  y0 := 0
  h := (3 + ε₂) / 4
  hw := zero_le_one
  hh := by linarith

@[simp]
theorem rectTypeI_x0 (ε₂ : ℝ) (hε₂ : ε₂ < 1) (n : ℕ) (i : Fin (optQ n)) (j : Fin (optM n)) :
    (rectTypeI ε₂ hε₂ n i j).x0 = (i.val : ℝ) * optD n := by unfold rectTypeI; rfl

@[simp]
theorem rectTypeI_w (ε₂ : ℝ) (hε₂ : ε₂ < 1) (n : ℕ) (i : Fin (optQ n)) (j : Fin (optM n)) :
    (rectTypeI ε₂ hε₂ n i j).w = optD n := by unfold rectTypeI; rfl

@[simp]
theorem rectTypeI_y0 (ε₂ : ℝ) (hε₂ : ε₂ < 1) (n : ℕ) (i : Fin (optQ n)) (j : Fin (optM n)) :
    (rectTypeI ε₂ hε₂ n i j).y0 = (7 + ε₂) / 8 + (j.val : ℝ) * optH ε₂ n := by
  unfold rectTypeI; rfl

@[simp]
theorem rectTypeI_h (ε₂ : ℝ) (hε₂ : ε₂ < 1) (n : ℕ) (i : Fin (optQ n)) (j : Fin (optM n)) :
    (rectTypeI ε₂ hε₂ n i j).h = optH ε₂ n := by unfold rectTypeI; rfl

@[simp]
theorem rectTypeII_x0 (ε₂ : ℝ) (hε₂ : ε₂ < 1) (n : ℕ) (hn : 1 ≤ n)
    (i : Fin (optQ n)) (j : Fin (2 * optM n)) :
    (rectTypeII ε₂ hε₂ n hn i j).x0 = (i.val : ℝ) * optD n + (j.val : ℝ) * optW n := by
  unfold rectTypeII; rfl

@[simp]
theorem rectTypeII_w (ε₂ : ℝ) (hε₂ : ε₂ < 1) (n : ℕ) (hn : 1 ≤ n)
    (i : Fin (optQ n)) (j : Fin (2 * optM n)) :
    (rectTypeII ε₂ hε₂ n hn i j).w = optW n := by unfold rectTypeII; rfl

@[simp]
theorem rectTypeII_y0 (ε₂ : ℝ) (hε₂ : ε₂ < 1) (n : ℕ) (hn : 1 ≤ n)
    (i : Fin (optQ n)) (j : Fin (2 * optM n)) :
    (rectTypeII ε₂ hε₂ n hn i j).y0 = (3 + ε₂) / 4 := by unfold rectTypeII; rfl

@[simp]
theorem rectTypeII_h (ε₂ : ℝ) (hε₂ : ε₂ < 1) (n : ℕ) (hn : 1 ≤ n)
    (i : Fin (optQ n)) (j : Fin (2 * optM n)) :
    (rectTypeII ε₂ hε₂ n hn i j).h = (1 - ε₂) / 8 := by unfold rectTypeII; rfl

@[simp]
theorem rectTypeIIIBox_x0 (ε₂ : ℝ) (hε₂ : ε₂ < 1) (n : ℕ) (i : Fin (optQ n)) :
    (rectTypeIIIBox ε₂ hε₂ n i).x0 = (i.val : ℝ) * optD n + 2 * (optM n : ℝ) * optW n := by
  unfold rectTypeIIIBox; rfl

@[simp]
theorem rectTypeIIIBox_w (ε₂ : ℝ) (hε₂ : ε₂ < 1) (n : ℕ) (i : Fin (optQ n)) :
    (rectTypeIIIBox ε₂ hε₂ n i).w = optL n := by unfold rectTypeIIIBox; rfl

@[simp]
theorem rectTypeIIIBox_y0 (ε₂ : ℝ) (hε₂ : ε₂ < 1) (n : ℕ) (i : Fin (optQ n)) :
    (rectTypeIIIBox ε₂ hε₂ n i).y0 = (3 + ε₂) / 4 := by unfold rectTypeIIIBox; rfl

@[simp]
theorem rectTypeIIIBox_h (ε₂ : ℝ) (hε₂ : ε₂ < 1) (n : ℕ) (i : Fin (optQ n)) :
    (rectTypeIIIBox ε₂ hε₂ n i).h = (1 - ε₂) / 8 := by unfold rectTypeIIIBox; rfl

@[simp]
theorem rectTypeIIIBot_x0 (ε₂ : ℝ) (hε₂0 : 0 ≤ ε₂) :
    (rectTypeIIIBot ε₂ hε₂0).x0 = 0 := by unfold rectTypeIIIBot; rfl

@[simp]
theorem rectTypeIIIBot_w (ε₂ : ℝ) (hε₂0 : 0 ≤ ε₂) :
    (rectTypeIIIBot ε₂ hε₂0).w = 1 := by unfold rectTypeIIIBot; rfl

@[simp]
theorem rectTypeIIIBot_y0 (ε₂ : ℝ) (hε₂0 : 0 ≤ ε₂) :
    (rectTypeIIIBot ε₂ hε₂0).y0 = 0 := by unfold rectTypeIIIBot; rfl

@[simp]
theorem rectTypeIIIBot_h (ε₂ : ℝ) (hε₂0 : 0 ≤ ε₂) :
    (rectTypeIIIBot ε₂ hε₂0).h = (3 + ε₂) / 4 := by unfold rectTypeIIIBot; rfl

/-! ### 3. Fact `fact:Ti` (`main.tex:383-432`) and Mixed Tour `T_mix` -/

/-- Canonical `y`-sorted list of points in a finite set `U ⊆ ℝ²`. -/
noncomputable def ySortedList (U : Finset Plane) : List Plane := by
  classical
  exact U.toList.mergeSort (fun p q ↦ decide (p 1 ≤ q 1))

theorem ySortedList_perm (U : Finset Plane) : (ySortedList U).Perm U.toList := by
  classical
  unfold ySortedList
  exact List.mergeSort_perm _ _

theorem mem_ySortedList_iff {U : Finset Plane} {p : Plane} :
    p ∈ ySortedList U ↔ p ∈ U := by
  rw [(ySortedList_perm U).mem_iff, Finset.mem_toList]

theorem length_ySortedList (U : Finset Plane) : (ySortedList U).length = U.card := by
  rw [(ySortedList_perm U).length_eq, Finset.length_toList]

theorem ySortedList_pairwise (U : Finset Plane) :
    (ySortedList U).Pairwise (fun p q ↦ p 1 ≤ q 1) := by
  classical
  unfold ySortedList
  have h1 := List.pairwise_mergeSort (le := fun p q : Plane ↦ decide (p 1 ≤ q 1))
    (fun a b c hab hbc ↦ by simp only [decide_eq_true_eq] at hab hbc ⊢; exact le_trans hab hbc)
    (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total (a 1) (b 1))
    U.toList
  exact h1.imp (fun h ↦ by simpa using h)

private theorem pathCost_yMonotone_le {W yHi : ℝ}
    {x0 : ℝ} {l : List Plane}
    (hl_pair : l.Pairwise (fun p q ↦ p 1 ≤ q 1))
    (hl_x : ∀ p ∈ l, x0 ≤ p 0 ∧ p 0 ≤ x0 + W)
    (hl_y : ∀ p ∈ l, p 1 ≤ yHi) :
    ∀ {a : Plane}, x0 ≤ a 0 → a 0 ≤ x0 + W → a 1 ≤ yHi →
      (∀ p ∈ l, a 1 ≤ p 1) →
      pathCost (a :: l ++ [WithLp.toLp 2 ![x0, yHi]]) ≤
        (yHi - a 1) + ((l.length : ℝ) + 1) * W := by
  induction l with
  | nil =>
    intro a ha0 ha1 hay _
    simp only [List.cons_append, List.nil_append, pathCost_cons_cons, pathCost_singleton, add_zero,
      List.length_nil, Nat.cast_zero, zero_add, one_mul]
    have h1 := dist_plane_le_l1 a (WithLp.toLp 2 ![x0, yHi])
    have hx : |a 0 - (WithLp.toLp 2 ![x0, yHi] : Plane) 0| ≤ W := by
      change |a 0 - x0| ≤ W
      rw [abs_of_nonneg (by linarith)]; linarith
    have hy : |a 1 - (WithLp.toLp 2 ![x0, yHi] : Plane) 1| = yHi - a 1 := by
      change |a 1 - yHi| = yHi - a 1
      rw [abs_of_nonpos (by linarith)]; ring
    linarith
  | cons b bs ih =>
    intro a ha0 ha1 hay hle_a
    simp only [List.cons_append, pathCost_cons_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hb_x := hl_x b List.mem_cons_self
    have hb_y := hl_y b List.mem_cons_self
    have hab_y : a 1 ≤ b 1 := hle_a b List.mem_cons_self
    have hstep : dist a b ≤ (b 1 - a 1) + W := by
      have h1 := dist_plane_le_l1 a b
      have hx : |a 0 - b 0| ≤ W := abs_le.mpr ⟨by linarith, by linarith⟩
      have hy : |a 1 - b 1| = b 1 - a 1 := by rw [abs_of_nonpos (by linarith)]; ring
      linarith
    have hrec := ih (List.pairwise_cons.mp hl_pair).2
      (fun p hp ↦ hl_x p (List.mem_cons_of_mem b hp))
      (fun p hp ↦ hl_y p (List.mem_cons_of_mem b hp))
      hb_x.1 hb_x.2 hb_y (List.pairwise_cons.mp hl_pair).1
    simp only [List.cons_append] at hrec
    linarith

/-- **Fact `fact:Ti`** (`main.tex` lines 383–432): for a Type II rectangle `B` of width `W` and
height `(1 - ε₂) / 8` inside a box `[xB, xB + D] × [(3 + ε₂)/4, 1]` and a point
`P₁ = (xB, yA)` on the upper half of the left edge of the box, the `O`-to-`P₁` path visiting `U ⊆ B`
in nondecreasing `y`-order satisfies
`pathCost T_i < dist depotLower P₁ + 1 / 4000 + |U| * W + (W + 2 * D)`. -/
theorem mixed_path_cost_bound {ε₂ xB D W yA : ℝ}
    (hε₂0 : 0 < ε₂) (hε₂1 : ε₂ < 1)
    (hxB0 : 0 ≤ xB) (hxB1 : xB ≤ 1)
    (hW : 0 ≤ W)
    (hyA_lo : (7 + ε₂) / 8 ≤ yA) (hyA_hi : yA ≤ 1)
    {xBi : ℝ} (hxBi_lo : xB ≤ xBi) (hxBi_hi : xBi ≤ xB + D)
    {U : Finset Plane}
    (hU : ∀ p ∈ U, xBi ≤ p 0 ∧ p 0 ≤ xBi + W ∧ (3 + ε₂) / 4 ≤ p 1 ∧ p 1 ≤ (7 + ε₂) / 8) :
    let Q : Plane := WithLp.toLp 2 ![xBi, (3 + ε₂) / 4]
    let S : Plane := WithLp.toLp 2 ![xBi, (7 + ε₂) / 8]
    let P₁ : Plane := WithLp.toLp 2 ![xB, yA]
    pathCost (depotLower :: Q :: (ySortedList U ++ [S, P₁])) <
      dist depotLower P₁ + 1 / 4000 + (U.card : ℝ) * W + (W + 2 * D) := by
  intro Q S P₁
  let P₂ : Plane := WithLp.toLp 2 ![xB, (7 + ε₂) / 8]
  let P₃ : Plane := WithLp.toLp 2 ![xB, (3 + ε₂) / 4]
  have hpath_split :
      pathCost (depotLower :: Q :: (ySortedList U ++ [S, P₁])) =
        dist depotLower Q + pathCost (Q :: ySortedList U ++ [S]) + dist S P₁ := by
    have hrew : Q :: (ySortedList U ++ [S, P₁]) = (Q :: ySortedList U ++ [S]) ++ [P₁] := by
      simp [List.append_assoc]
    rw [pathCost_cons_cons, hrew]
    have hlast := pathCost_cons_append_singleton Q P₁ (ySortedList U ++ [S])
    have hget : (Q :: (ySortedList U ++ [S])).getLast (List.cons_ne_nil _ _) = S := by simp
    rw [hget] at hlast
    simp only [List.cons_append] at hlast ⊢
    linarith
  have hsub_le : pathCost (Q :: ySortedList U ++ [S]) ≤
      ((7 + ε₂) / 8 - (3 + ε₂) / 4) + ((U.card : ℝ) + 1) * W := by
    have h := pathCost_yMonotone_le (W := W) (x0 := xBi) (yHi := (7 + ε₂) / 8)
      (ySortedList_pairwise U)
      (fun p hp ↦ ⟨(hU p (mem_ySortedList_iff.mp hp)).1, (hU p (mem_ySortedList_iff.mp hp)).2.1⟩)
      (fun p hp ↦ (hU p (mem_ySortedList_iff.mp hp)).2.2.2)
      (a := Q) le_rfl (by change xBi ≤ xBi + W; linarith)
      (by change (3 + ε₂) / 4 ≤ (7 + ε₂) / 8; linarith)
      (fun p hp ↦ (hU p (mem_ySortedList_iff.mp hp)).2.2.1)
    rw [length_ySortedList] at h
    exact h
  have hdist_Q : dist depotLower Q ≤ dist depotLower P₃ + D := by
    have hQP : dist P₃ Q ≤ D := by
      have h1 := dist_plane_le_l1 P₃ Q
      have hx : |P₃ 0 - Q 0| ≤ D := by
        change |xB - xBi| ≤ D; rw [abs_of_nonpos (by linarith)]; linarith
      have hy : |P₃ 1 - Q 1| = 0 := by change |(3 + ε₂) / 4 - (3 + ε₂) / 4| = 0; simp
      linarith
    exact (dist_triangle depotLower P₃ Q).trans (by linarith)
  have hdist_S : dist S P₁ ≤ dist P₂ P₁ + D := by
    have hSP : dist S P₂ ≤ D := by
      have h1 := dist_plane_le_l1 S P₂
      have hx : |S 0 - P₂ 0| ≤ D := by
        change |xBi - xB| ≤ D; rw [abs_of_nonneg (by linarith)]; linarith
      have hy : |S 1 - P₂ 1| = 0 := by change |(7 + ε₂) / 8 - (7 + ε₂) / 8| = 0; simp
      linarith
    exact (dist_triangle S P₂ P₁).trans (by linarith)
  have hdist_P2P1 : dist P₂ P₁ = yA - (7 + ε₂) / 8 := by
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    have hx : P₂ 0 - P₁ 0 = 0 := by change xB - xB = 0; ring
    have hy : P₂ 1 - P₁ 1 = -((yA - (7 + ε₂) / 8)) := by
      change (7 + ε₂) / 8 - yA = _; ring
    rw [hx, hy, zero_pow two_ne_zero, zero_add, neg_sq, Real.sqrt_sq (by linarith)]
  have hdist_P3P1 : dist P₃ P₁ = yA - (3 + ε₂) / 4 := by
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    have hx : P₃ 0 - P₁ 0 = 0 := by change xB - xB = 0; ring
    have hy : P₃ 1 - P₁ 1 = -((yA - (3 + ε₂) / 4)) := by
      change (3 + ε₂) / 4 - yA = _; ring
    rw [hx, hy, zero_pow two_ne_zero, zero_add, neg_sq, Real.sqrt_sq (by linarith)]
  have hsum_P3 : dist depotLower Q + pathCost (Q :: ySortedList U ++ [S]) + dist S P₁ ≤
      dist depotLower P₃ + dist P₃ P₁ + ((U.card : ℝ) + 1) * W + 2 * D := by
    linarith [hsub_le, hdist_Q, hdist_S, hdist_P2P1, hdist_P3P1]
  -- Project `P₃` horizontally onto the segment `depotLower`–`P₁`.
  set t : ℝ := (P₃ 1 - depotLower 1) / (P₁ 1 - depotLower 1)
  have hden_pos : 0 < P₁ 1 - depotLower 1 := by
    change 0 < yA - (-1000 : ℝ); linarith
  have hnum_pos : 0 < P₃ 1 - depotLower 1 := by
    change 0 < (3 + ε₂) / 4 - (-1000 : ℝ); linarith
  have ht0 : 0 < t := div_pos hnum_pos hden_pos
  have ht1 : t ≤ 1 := (div_le_one hden_pos).mpr (by
    change (3 + ε₂) / 4 - (-1000 : ℝ) ≤ yA - (-1000 : ℝ); linarith)
  let P₃' : Plane := (1 - t) • depotLower + t • P₁
  have hseg : dist depotLower P₃' + dist P₃' P₁ = dist depotLower P₁ := by
    have h1 : P₃' - depotLower = t • (P₁ - depotLower) := by
      dsimp only [P₃']; module
    have h2 : P₁ - P₃' = (1 - t) • (P₁ - depotLower) := by
      dsimp only [P₃']; module
    rw [dist_comm depotLower P₃', dist_eq_norm, h1, norm_smul, Real.norm_of_nonneg (le_of_lt ht0),
      dist_comm P₃' P₁, dist_eq_norm, h2, norm_smul, Real.norm_of_nonneg (by linarith),
      dist_comm depotLower P₁, dist_eq_norm]
    ring
  have hP3'_y : P₃' 1 = P₃ 1 := by
    change (1 - t) * depotLower 1 + t * P₁ 1 = P₃ 1
    dsimp only [t]
    field_simp [hden_pos.ne']; ring
  have hP3'_dist : dist P₃ P₃' < 1 / 8000 := by
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    rw [hP3'_y, sub_self, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]
    have hx_eq : P₃ 0 - P₃' 0 = (xB - 1 / 2) * (1 - t) := by
      change xB - ((1 - t) * (1 / 2 : ℝ) + t * xB) = _; ring
    rw [hx_eq, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - t)]
    have habs_x : |xB - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h1mt : 1 - t < 1 / 4000 := by
      have heq : 1 - t = (yA - (3 + ε₂) / 4) / (yA + 1000) := by
        dsimp only [t]
        change 1 - ((3 + ε₂) / 4 - (-1000 : ℝ)) / (yA - (-1000 : ℝ)) = _
        have hne : yA - (-1000 : ℝ) ≠ 0 := hden_pos.ne'
        have hne2 : yA + 1000 ≠ 0 := by linarith
        field_simp [hne, hne2]; ring
      rw [heq, div_lt_iff₀ (by linarith)]
      linarith
    have hmul : |xB - 1 / 2| * (1 - t) ≤ (1 / 2) * (1 - t) :=
      mul_le_mul_of_nonneg_right habs_x (by linarith)
    linarith
  have htri_P3 : dist depotLower P₃ + dist P₃ P₁ ≤ dist depotLower P₁ + 2 * dist P₃ P₃' := by
    have h1 := dist_triangle depotLower P₃' P₃
    have h2 := dist_triangle P₃ P₃' P₁
    rw [dist_comm P₃' P₃] at h1
    linarith
  linarith

/-- Existence of a single mixed CVRP route covering `V_A ∪ V_{B₁} ∪ V_{B₂}` satisfying `eqn:T-mix-1`
(`main.tex:437`). -/
theorem exists_mixed_route_cost_le {ε₂ xB D H W yA xB1 xB2 : ℝ}
    (hε₂0 : 0 < ε₂) (hε₂1 : ε₂ < 1)
    (hxB0 : 0 ≤ xB) (hxB1 : xB ≤ 1)
    (hD : 0 < D) (hH : 0 < H) (hW : 0 ≤ W)
    (hyA_lo : (7 + ε₂) / 8 ≤ yA) (hyA_hi : yA ≤ 1)
    (hxB1_lo : xB ≤ xB1) (hxB1_hi : xB1 ≤ xB + D)
    (hxB2_lo : xB ≤ xB2) (hxB2_hi : xB2 ≤ xB + D)
    {VA VB1 VB2 : Finset Plane}
    (hVA : ∀ p ∈ VA, xB ≤ p 0 ∧ p 0 ≤ xB + D ∧ yA ≤ p 1 ∧ p 1 ≤ yA + H)
    (hVB1 : ∀ p ∈ VB1, xB1 ≤ p 0 ∧ p 0 ≤ xB1 + W ∧ (3 + ε₂) / 4 ≤ p 1 ∧ p 1 ≤ (7 + ε₂) / 8)
    (hVB2 : ∀ p ∈ VB2, xB2 ≤ p 0 ∧ p 0 ≤ xB2 + W ∧ (3 + ε₂) / 4 ≤ p 1 ∧ p 1 ≤ (7 + ε₂) / 8) :
    let P₁ : Plane := WithLp.toLp 2 ![xB, yA]
    ∃ r : List Plane,
      r.length ≤ VA.card + VB1.card + VB2.card ∧
      (∀ x, x ∈ r ↔ x ∈ VA ∪ VB1 ∪ VB2) ∧
      depotTourCost depotLower r <
        tspCost VA + 2 * dist depotLower P₁ + 1 / 2000 +
          ((VB1.card : ℝ) + (VB2.card : ℝ)) * W + (2 * W + 6 * D + 2 * H) := by
  classical
  intro P₁
  let Q₁ : Plane := WithLp.toLp 2 ![xB1, (3 + ε₂) / 4]
  let S₁ : Plane := WithLp.toLp 2 ![xB1, (7 + ε₂) / 8]
  let Q₂ : Plane := WithLp.toLp 2 ![xB2, (3 + ε₂) / 4]
  let S₂ : Plane := WithLp.toLp 2 ![xB2, (7 + ε₂) / 8]
  have hT1 := mixed_path_cost_bound hε₂0 hε₂1 hxB0 hxB1 hW hyA_lo hyA_hi
    hxB1_lo hxB1_hi hVB1
  have hT2 := mixed_path_cost_bound hε₂0 hε₂1 hxB0 hxB1 hW hyA_lo hyA_hi
    hxB2_lo hxB2_hi hVB2
  -- Build a `P₁`-based tour on `VA` of cost `< tspCost VA + 2 * (D + H)`.
  have hT0 : ∃ c₀ : List Plane,
      c₀.length ≤ VA.card ∧ (∀ x, x ∈ c₀ ↔ x ∈ VA) ∧
      pathCost (P₁ :: c₀ ++ [P₁]) < tspCost VA + 2 * (D + H) := by
    rcases VA.eq_empty_or_nonempty with rfl | hne
    · refine ⟨[], by simp, by simp, ?_⟩
      simp only [List.cons_append, List.nil_append, pathCost_cons_cons, dist_self,
        pathCost_singleton, add_zero, tspCost_empty, zero_add]
      linarith
    · obtain ⟨t, ht, hct⟩ := exists_optimal_tspTour VA
      have ht' := isTSPTour_iff.mp ht
      have ht_ne : t ≠ [] := by
        intro h0; obtain ⟨p, hp⟩ := hne
        have := (ht'.2 p).2 hp; rw [h0] at this; exact List.not_mem_nil this
      obtain ⟨a, as, rfl⟩ := List.exists_cons_of_ne_nil ht_ne
      have ha_mem : a ∈ VA := (ht'.2 a).1 List.mem_cons_self
      have hlen : (a :: as).length = VA.card := by
        have hto : (a :: as).toFinset = VA := by
          ext x; rw [List.mem_toFinset]; exact ht'.2 x
        rw [← hto, List.toFinset_card_of_nodup ht'.1]
      exact ⟨a :: as, by omega, ht'.2, by
        have hstrict : dist P₁ a < D + H := by
          have ha := hVA a ha_mem
          have hx : |P₁ 0 - a 0| ≤ D := by
            change |xB - a 0| ≤ D; rw [abs_of_nonpos (by linarith)]; linarith
          have hy : |P₁ 1 - a 1| ≤ H := by
            change |yA - a 1| ≤ H; rw [abs_of_nonpos (by linarith)]; linarith
          have hsq : dist P₁ a ^ 2 < (D + H) ^ 2 := by
            rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
            simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
            have hx2 : (P₁ 0 - a 0) ^ 2 ≤ D ^ 2 := by
              rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (P₁ 0 - a 0)]) hx
            have hy2 : (P₁ 1 - a 1) ^ 2 ≤ H ^ 2 := by
              rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (P₁ 1 - a 1)]) hy
            nlinarith
          nlinarith [dist_nonneg (x := P₁) (y := a)]
        have hsub : List.Sublist (P₁ :: (a :: as) ++ [P₁]) (P₁ :: ((a :: as ++ [a]) ++ [P₁])) := by
          refine List.Sublist.cons_cons P₁ ?_
          simp only [List.append_assoc]
          exact (List.Sublist.refl _).append (List.Sublist.cons a (List.Sublist.refl _))
        have hpc : pathCost (P₁ :: ((a :: as ++ [a]) ++ [P₁])) =
            dist P₁ a + pathCost (a :: as ++ [a]) + dist a P₁ := by
          have h1 : (a :: as ++ [a]) ++ [P₁] = a :: ((as ++ [a]) ++ [P₁]) := by
            simp [List.append_assoc]
          rw [h1, pathCost_cons_cons]
          have h2 := pathCost_cons_append_singleton a P₁ (as ++ [a])
          have hlast : (a :: (as ++ [a])).getLast (List.cons_ne_nil _ _) = a := by simp
          rw [hlast] at h2
          simp only [List.cons_append] at h2 ⊢
          linarith
        have hcyc : pathCost (a :: as ++ [a]) = cycleCost (a :: as) := by
          cases as with
          | nil => simp [dist_self]
          | cons b bs => simp [cycleCost_cons_cons]
        have hle := pathCost_le_of_sublist hsub
        rw [hpc, hcyc, hct, dist_comm a P₁] at hle
        linarith⟩
  obtain ⟨c₀, hc0_len, hc0_mem, hc0_cost⟩ := hT0
  let r : List Plane := ySortedList VB1 ++ c₀ ++ (ySortedList VB2).reverse
  refine ⟨r, ?_, ?_, ?_⟩
  · simp only [r, List.length_append, List.length_reverse, length_ySortedList]
    omega
  · intro x
    simp only [r, List.mem_append, List.mem_reverse, mem_ySortedList_iff, hc0_mem,
      Finset.mem_union]
    tauto
  · rw [depotTourCost_eq]
    let w1 : List Plane := depotLower :: Q₁ :: (ySortedList VB1 ++ [S₁, P₁])
    let w0 : List Plane := P₁ :: c₀ ++ [P₁]
    let w2 : List Plane := (depotLower :: Q₂ :: (ySortedList VB2 ++ [S₂, P₁])).reverse
    have hw2_head : w2 = P₁ :: (S₂ :: (ySortedList VB2).reverse ++ [Q₂, depotLower]) := by
      simp [w2, List.append_assoc]
    have hsub : List.Sublist (depotLower :: r ++ [depotLower])
        (w1 ++ c₀ ++ (P₁ :: S₂ :: (ySortedList VB2).reverse ++ [Q₂, depotLower])) := by
      have hrew : w1 ++ c₀ ++ (P₁ :: S₂ :: (ySortedList VB2).reverse ++ [Q₂, depotLower]) =
          depotLower :: (Q₁ :: ySortedList VB1 ++ [S₁, P₁] ++ c₀ ++
            (P₁ :: S₂ :: (ySortedList VB2).reverse ++ [Q₂, depotLower])) := by
        simp [w1, List.append_assoc]
      rw [hrew]
      refine List.Sublist.cons_cons depotLower ?_
      have h1 : List.Sublist (ySortedList VB1) (Q₁ :: ySortedList VB1 ++ [S₁, P₁]) :=
        List.Sublist.cons Q₁ (List.sublist_append_left _ _)
      have h2 : List.Sublist c₀ c₀ := List.Sublist.refl c₀
      have h3 : List.Sublist ((ySortedList VB2).reverse ++ [depotLower])
          (P₁ :: S₂ :: (ySortedList VB2).reverse ++ [Q₂, depotLower]) := by
        simp only [List.cons_append]
        refine List.Sublist.cons P₁ (List.Sublist.cons S₂ ?_)
        exact (List.Sublist.refl _).append (List.Sublist.cons Q₂ (List.Sublist.refl _))
      have h12 := (h1.append h2).append h3
      have hr_eq : r ++ [depotLower] =
          ySortedList VB1 ++ c₀ ++ ((ySortedList VB2).reverse ++ [depotLower]) := by
        simp [r, List.append_assoc]
      change List.Sublist (r ++ [depotLower]) _
      rw [hr_eq]
      exact h12
    have hcost_big :
        pathCost (w1 ++ c₀ ++ (P₁ :: S₂ :: (ySortedList VB2).reverse ++ [Q₂, depotLower])) =
          pathCost w1 + pathCost w0 + pathCost w2 := by
      have hsplit1 : w1 ++ c₀ ++ (P₁ :: S₂ :: (ySortedList VB2).reverse ++ [Q₂, depotLower]) =
          (depotLower :: Q₁ :: ySortedList VB1 ++ [S₁]) ++
            P₁ :: (c₀ ++ (P₁ :: S₂ :: (ySortedList VB2).reverse ++ [Q₂, depotLower])) := by
        simp [w1, List.append_assoc]
      rw [hsplit1, pathCost_append_cons]
      have hfirst : (depotLower :: Q₁ :: ySortedList VB1 ++ [S₁]) ++ [P₁] = w1 := by
        simp [w1, List.append_assoc]
      rw [hfirst]
      have hsplit2 : P₁ :: (c₀ ++ (P₁ :: S₂ :: (ySortedList VB2).reverse ++ [Q₂, depotLower])) =
          (P₁ :: c₀) ++ P₁ :: (S₂ :: (ySortedList VB2).reverse ++ [Q₂, depotLower]) := by
        simp
      rw [hsplit2, pathCost_append_cons, ← hw2_head]
      dsimp only [w0]; ring
    have hrev_cost : pathCost w2 =
        pathCost (depotLower :: Q₂ :: (ySortedList VB2 ++ [S₂, P₁])) :=
      pathCost_reverse _
    have hle := pathCost_le_of_sublist hsub
    rw [hcost_big, hrev_cost] at hle
    dsimp only [w1, w0] at hle
    linarith

/-! ### 4. Column-wise grid stitching bound on `[0, 1]²` -/

/-- Deterministic column-wise stitching bound for any `q × p` array of rectangles inside `[0, 1]²`
whose columns have constant `x0` and nondecreasing `y0` along each column:
`tspCost (⋃_{i, j} S i j) ≤ (∑ i, ∑ j, tspCost (S i j)) + 2 q p (W_max + H_max) + 3 q + 2`. -/
theorem tspCost_grid_rects_stitch_le {q p : ℕ} (hq : 1 ≤ q) (hp : 1 ≤ p)
    (G : Fin q → Fin p → Rect) {W_max H_max : ℝ}
    (hG_unit : ∀ i j, (G i j).x0 ∈ Set.Icc (0 : ℝ) 1 ∧ (G i j).y0 ∈ Set.Icc (0 : ℝ) 1)
    (hG_col : ∀ (i : Fin q) (j₁ j₂ : Fin p), (G i j₁).x0 = (G i j₂).x0)
    (hG_mono : ∀ (i : Fin q) (j₁ j₂ : Fin p), j₁ ≤ j₂ → (G i j₁).y0 ≤ (G i j₂).y0)
    (hG_dim : ∀ i j, (G i j).w ≤ W_max ∧ (G i j).h ≤ H_max)
    (S : Fin q → Fin p → Finset Plane)
    (hS_mem : ∀ i j, ∀ x ∈ S i j, x ∈ (G i j).toSet) :
    tspCost (Finset.univ.biUnion fun ij : Fin q × Fin p ↦ S ij.1 ij.2) ≤
      (∑ i : Fin q, ∑ j : Fin p, tspCost (S i j)) +
        2 * (q : ℝ) * (p : ℝ) * (W_max + H_max) + 3 * (q : ℝ) + 2 := by
  classical
  let corner (i : Fin q) (j : Fin p) : Plane := WithLp.toLp 2 ![(G i j).x0, (G i j).y0]
  have hcorner_unit : ∀ i j, corner i j ∈ unitSquare := fun i j ↦
    mem_unitSquare_iff.mpr (hG_unit i j)
  have hcorner_dist : ∀ i j x, x ∈ S i j → dist (corner i j) x ≤ W_max + H_max := by
    intro i j x hx
    have hmem := hS_mem i j x hx
    have h1 := dist_plane_le_l1 (corner i j) x
    rw [Rect.mem_toSet_iff] at hmem
    have hdim := hG_dim i j
    have hx0 : |corner i j 0 - x 0| ≤ W_max := by
      change |(G i j).x0 - x 0| ≤ W_max
      rw [abs_of_nonpos (by linarith [hmem.1.1])]; linarith [hmem.1.2]
    have hy0 : |corner i j 1 - x 1| ≤ H_max := by
      change |(G i j).y0 - x 1| ≤ H_max
      rw [abs_of_nonpos (by linarith [hmem.2.1])]; linarith [hmem.2.2]
    linarith
  have hWH_nn : 0 ≤ W_max + H_max := by
    have h0 := hG_dim ⟨0, hq⟩ ⟨0, hp⟩
    linarith [(G ⟨0, hq⟩ ⟨0, hp⟩).hw, (G ⟨0, hq⟩ ⟨0, hp⟩).hh]
  have hcell_loop : ∀ (i : Fin q) (j : Fin p), ∃ w : List Plane,
      (∀ x ∈ S i j, x ∈ w) ∧
      pathCost (corner i j :: w ++ [corner i j]) ≤ tspCost (S i j) + 2 * (W_max + H_max) := by
    intro i j
    rcases (S i j).eq_empty_or_nonempty with hemp | hne
    · refine ⟨[], by simp [hemp], ?_⟩
      simp only [List.cons_append, List.nil_append, pathCost_cons_cons, dist_self,
        pathCost_singleton, add_zero, hemp, tspCost_empty, zero_add]
      linarith
    · obtain ⟨t, ht, hct⟩ := exists_optimal_tspTour (S i j)
      have ht' := isTSPTour_iff.mp ht
      have ht_ne : t ≠ [] := by
        intro h0; obtain ⟨x, hx⟩ := hne
        have := (ht'.2 x).2 hx; rw [h0] at this; exact List.not_mem_nil this
      obtain ⟨a, as, rfl⟩ := List.exists_cons_of_ne_nil ht_ne
      have ha_mem : a ∈ S i j := (ht'.2 a).1 List.mem_cons_self
      refine ⟨a :: as ++ [a], fun x hx ↦ List.mem_append_left _ ((ht'.2 x).2 hx), ?_⟩
      have hpc : pathCost (corner i j :: (a :: as ++ [a]) ++ [corner i j]) =
          dist (corner i j) a + pathCost (a :: as ++ [a]) + dist a (corner i j) := by
        have h1 : (a :: as ++ [a]) ++ [corner i j] = a :: ((as ++ [a]) ++ [corner i j]) := by
          simp [List.append_assoc]
        change pathCost (corner i j :: ((a :: as ++ [a]) ++ [corner i j])) = _
        rw [h1, pathCost_cons_cons]
        have h2 := pathCost_cons_append_singleton a (corner i j) (as ++ [a])
        have hlast : (a :: (as ++ [a])).getLast (List.cons_ne_nil _ _) = a := by simp
        rw [hlast] at h2
        simp only [List.cons_append] at h2 ⊢
        linarith
      have hcyc : pathCost (a :: as ++ [a]) = cycleCost (a :: as) := by
        cases as with
        | nil => simp [dist_self]
        | cons b bs => simp [cycleCost_cons_cons]
      rw [hpc, hcyc, hct, dist_comm a (corner i j)]
      linarith [hcorner_dist i j a ha_mem]
  choose cellWalk hcellWalk_cov hcellWalk_cost using hcell_loop
  let allCells : List (Fin q × Fin p) :=
    ((List.finRange q).map (fun i ↦ (List.finRange p).map (fun j ↦ (i, j)))).flatten
  let spliceOne (ij : Fin q × Fin p) : List Plane := corner ij.1 ij.2 :: cellWalk ij.1 ij.2
  let walk : List Plane := (allCells.map spliceOne).flatten
  let c0 : Plane := corner ⟨0, hq⟩ ⟨0, hp⟩
  have hcov : ∀ x ∈ Finset.univ.biUnion (fun ij : Fin q × Fin p ↦ S ij.1 ij.2), x ∈ walk := by
    intro x hx
    obtain ⟨⟨i, j⟩, _, hxi⟩ := Finset.mem_biUnion.mp hx
    have hij : (i, j) ∈ allCells :=
      List.mem_flatten.mpr ⟨(List.finRange p).map (fun j' ↦ (i, j')),
        List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩,
        List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩
    exact List.mem_flatten.mpr ⟨spliceOne (i, j), List.mem_map.mpr ⟨(i, j), hij, rfl⟩,
      List.mem_cons_of_mem _ (hcellWalk_cov i j x hxi)⟩
  have hpath_splice : ∀ (l : List (Fin q × Fin p)) (e : Plane),
      pathCost ((l.map spliceOne).flatten ++ [e]) ≤
        pathCost ((l.map (fun ij ↦ corner ij.1 ij.2)) ++ [e]) +
        (l.map (fun ij ↦ tspCost (S ij.1 ij.2) + 2 * (W_max + H_max))).sum := by
    intro l
    induction l with
    | nil => intro e; simp
    | cons ij rest ih =>
      intro e
      simp only [List.map_cons, List.flatten_cons, List.sum_cons, List.append_assoc]
      have hne_tail : (rest.map spliceOne).flatten ++ [e] ≠ [] := by simp
      obtain ⟨b, bs, hbb⟩ := List.exists_cons_of_ne_nil hne_tail
      have hb_eq : b = ((rest.map (fun ij' ↦ corner ij'.1 ij'.2)) ++ [e]).head (by simp) := by
        cases rest with
        | nil =>
          simp only [List.map_nil, List.flatten_nil, List.nil_append, List.cons.injEq] at hbb
          simp [hbb.1]
        | cons ij₂ rest₂ =>
          simp only [List.map_cons, List.flatten_cons, spliceOne, List.cons_append,
            List.cons.injEq] at hbb
          simp [hbb.1]
      have hstep : pathCost (spliceOne ij ++ ((rest.map spliceOne).flatten ++ [e])) ≤
          pathCost (spliceOne ij ++ [corner ij.1 ij.2]) + dist (corner ij.1 ij.2) b +
            pathCost ((rest.map spliceOne).flatten ++ [e]) := by
        have hsub : List.Sublist (spliceOne ij ++ (b :: bs))
            (spliceOne ij ++ corner ij.1 ij.2 :: b :: bs) :=
          (List.Sublist.refl _).append (List.Sublist.cons _ (List.Sublist.refl _))
        rw [hbb]
        calc pathCost (spliceOne ij ++ b :: bs)
            ≤ pathCost (spliceOne ij ++ corner ij.1 ij.2 :: b :: bs) := pathCost_le_of_sublist hsub
          _ = pathCost (spliceOne ij ++ [corner ij.1 ij.2]) +
                pathCost (corner ij.1 ij.2 :: b :: bs) := pathCost_append_cons _ _ _
          _ = pathCost (spliceOne ij ++ [corner ij.1 ij.2]) + dist (corner ij.1 ij.2) b +
                pathCost (b :: bs) := by rw [pathCost_cons_cons]; ring
      have hpc_head : pathCost ((corner ij.1 ij.2 :: rest.map (fun ij' ↦ corner ij'.1 ij'.2)) ++
          [e]) = dist (corner ij.1 ij.2) b +
            pathCost (rest.map (fun ij' ↦ corner ij'.1 ij'.2) ++ [e]) := by
        cases rest with
        | nil =>
          simp only [List.map_nil, List.nil_append, List.head_cons] at hb_eq
          subst hb_eq; simp
        | cons ij₂ rest₂ =>
          simp only [List.map_cons, List.cons_append, List.head_cons] at hb_eq
          subst hb_eq; simp
      have hih := ih e
      have hcell := hcellWalk_cost ij.1 ij.2
      linarith
  have hall_head : ∃ rest, allCells = (⟨0, hq⟩, ⟨0, hp⟩) :: rest := by
    have hq_cons : ∃ qs, List.finRange q = ⟨0, hq⟩ :: qs := by
      cases hr : List.finRange q with
      | nil => have := congrArg List.length hr; simp at this; omega
      | cons a as =>
        have ha : a = ⟨0, hq⟩ := by
          have h0 : (List.finRange q)[0]'(by simp; omega) = a := by simp [hr]
          simpa using h0.symm
        exact ⟨as, by rw [ha]⟩
    have hp_cons : ∃ ps, List.finRange p = ⟨0, hp⟩ :: ps := by
      cases hr : List.finRange p with
      | nil => have := congrArg List.length hr; simp at this; omega
      | cons a as =>
        have ha : a = ⟨0, hp⟩ := by
          have h0 : (List.finRange p)[0]'(by simp; omega) = a := by simp [hr]
          simpa using h0.symm
        exact ⟨as, by rw [ha]⟩
    obtain ⟨qs, hqs⟩ := hq_cons
    obtain ⟨ps, hps⟩ := hp_cons
    refine ⟨(ps.map fun j ↦ (⟨0, hq⟩, j)) ++
      (qs.map fun i ↦ (List.finRange p).map fun j ↦ (i, j)).flatten, ?_⟩
    simp [allCells, hqs, hps]
  obtain ⟨rest0, hrest0⟩ := hall_head
  have hcyc_le : cycleCost walk ≤ pathCost (walk ++ [c0]) := by
    have hhead : ∃ ws, walk = c0 :: ws :=
      ⟨cellWalk ⟨0, hq⟩ ⟨0, hp⟩ ++ (rest0.map spliceOne).flatten,
        by simp [walk, hrest0, spliceOne, c0]⟩
    obtain ⟨ws, hws⟩ := hhead
    rw [hws]
    cases ws with
    | nil => simp
    | cons y ys => simp [cycleCost_cons_cons]
  have hcol_cost : ∀ i : Fin q,
      pathCost ((List.finRange p).map (fun j ↦ corner i j)) ≤ 1 := by
    intro i
    have haux : ∀ k : ℕ, (hk1 : 1 ≤ k) → (hkp : k ≤ p) →
        pathCost (((List.finRange p).take k).map (fun j ↦ corner i j)) ≤
          (G i ⟨k - 1, by omega⟩).y0 - (G i ⟨0, hp⟩).y0 := by
      intro k
      induction k with
      | zero => intro h0 _; omega
      | succ k ih =>
        intro _ hk
        cases k with
        | zero =>
          have h1 : (List.finRange p).take 1 = [⟨0, hp⟩] := by
            apply List.ext_getElem <;> simp [hk]
          rw [h1]; simp
        | succ k' =>
          have htake : (List.finRange p).take (k' + 2) =
              (List.finRange p).take (k' + 1) ++ [⟨k' + 1, by omega⟩] := by
            apply List.ext_getElem
            · simp; omega
            · intro idx h1 h2
              by_cases hlt : idx < k' + 1
              · rw [List.getElem_append_left (by simp; omega)]; simp
              · have heq : idx = k' + 1 := by simp at h1; omega
                subst heq; simp [List.getElem_append_right]
          rw [htake, List.map_append, List.map_singleton]
          have hne_pre : ((List.finRange p).take (k' + 1)).map (fun j ↦ corner i j) ≠ [] := by
            simp; omega
          obtain ⟨a, as, ha_eq⟩ := List.exists_cons_of_ne_nil hne_pre
          rw [ha_eq, pathCost_cons_append_singleton]
          have hlast : (a :: as).getLast (List.cons_ne_nil _ _) = corner i ⟨k', by omega⟩ := by
            have hq' : (a :: as).getLast? = some (corner i ⟨k', by omega⟩) := by
              rw [← ha_eq, List.getLast?_eq_getElem?]
              simp [Nat.min_eq_left (show k' + 1 ≤ p by omega)]
            rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at hq'
            exact Option.some.inj hq'
          rw [hlast]
          have hstep : dist (corner i ⟨k', by omega⟩) (corner i ⟨k' + 1, by omega⟩) ≤
              (G i ⟨k' + 1, by omega⟩).y0 - (G i ⟨k', by omega⟩).y0 := by
            have h1 := dist_plane_le_l1 (corner i ⟨k', by omega⟩) (corner i ⟨k' + 1, by omega⟩)
            have hx : |corner i ⟨k', by omega⟩ 0 - corner i ⟨k' + 1, by omega⟩ 0| = 0 := by
              change |(G i ⟨k', by omega⟩).x0 - (G i ⟨k' + 1, by omega⟩).x0| = 0
              rw [hG_col i ⟨k', by omega⟩ ⟨k' + 1, by omega⟩, sub_self, abs_zero]
            have hmono := hG_mono i ⟨k', by omega⟩ ⟨k' + 1, by omega⟩ (by change k' ≤ k' + 1; omega)
            have hy : |corner i ⟨k', by omega⟩ 1 - corner i ⟨k' + 1, by omega⟩ 1| =
                (G i ⟨k' + 1, by omega⟩).y0 - (G i ⟨k', by omega⟩).y0 := by
              change |(G i ⟨k', by omega⟩).y0 - (G i ⟨k' + 1, by omega⟩).y0| = _
              rw [abs_of_nonpos (by linarith)]; ring
            linarith
          have hih := ih (by omega) (by omega)
          rw [ha_eq] at hih
          simp only [Nat.add_sub_cancel] at hih ⊢
          linarith
    have hfull := haux p hp le_rfl
    rw [List.take_of_length_le (by simp)] at hfull
    have h0 := (hG_unit i ⟨0, hp⟩).2.1
    have h1 := (hG_unit i ⟨p - 1, by omega⟩).2.2
    linarith
  have hcorner_tour : pathCost (allCells.map (fun ij ↦ corner ij.1 ij.2) ++ [c0]) ≤
      3 * (q : ℝ) + 2 := by
    have hcols : ∀ l : List (Fin q),
        pathCost (((l.map fun i ↦ (List.finRange p).map fun j ↦ corner i j).flatten) ++ [c0]) ≤
          3 * (l.length : ℝ) + 2 := by
      intro l
      induction l with
      | nil => simp
      | cons i rest ih =>
        simp only [List.map_cons, List.flatten_cons, List.append_assoc, List.length_cons,
          Nat.cast_add, Nat.cast_one]
        have hne_col : ((List.finRange p).map (fun j ↦ corner i j)) ≠ [] := by simp; omega
        have hne_tail :
            ((rest.map fun i' ↦ (List.finRange p).map fun j ↦ corner i' j).flatten ++ [c0]) ≠
              [] := by simp
        obtain ⟨b, bs, hbb⟩ := List.exists_cons_of_ne_nil hne_tail
        have hb_unit : b ∈ unitSquare := by
          have hmem : b ∈ (rest.map fun i' ↦
              (List.finRange p).map fun j ↦ corner i' j).flatten ++ [c0] := by
            rw [hbb]; exact List.mem_cons_self
          rcases List.mem_append.mp hmem with hfl | hsing
          · obtain ⟨col, hcol_in, hbc⟩ := List.mem_flatten.mp hfl
            obtain ⟨i', _, rfl⟩ := List.mem_map.mp hcol_in
            obtain ⟨j', _, rfl⟩ := List.mem_map.mp hbc
            exact hcorner_unit i' j'
          · rw [List.mem_singleton.mp hsing]; exact hcorner_unit ⟨0, hq⟩ ⟨0, hp⟩
        obtain ⟨a, as, ha_eq⟩ := List.exists_cons_of_ne_nil hne_col
        have hlast_unit : (a :: as).getLast (List.cons_ne_nil _ _) ∈ unitSquare := by
          have hmem : (a :: as).getLast (List.cons_ne_nil _ _) ∈
              (List.finRange p).map (fun j ↦ corner i j) := by rw [ha_eq]; exact List.getLast_mem _
          obtain ⟨j', _, hj'⟩ := List.mem_map.mp hmem
          rw [← hj']; exact hcorner_unit i j'
        rw [hbb, ha_eq, pathCost_append_cons, pathCost_cons_append_singleton, ← hbb]
        have hjump : dist ((a :: as).getLast (List.cons_ne_nil _ _)) b ≤ 2 := by
          have h1 := dist_plane_le_l1 ((a :: as).getLast (List.cons_ne_nil _ _)) b
          rw [mem_unitSquare_iff] at hlast_unit hb_unit
          have hx : |((a :: as).getLast (List.cons_ne_nil _ _)) 0 - b 0| ≤ 1 :=
            abs_le.mpr ⟨by linarith [hlast_unit.1.1, hb_unit.1.2],
              by linarith [hlast_unit.1.2, hb_unit.1.1]⟩
          have hy : |((a :: as).getLast (List.cons_ne_nil _ _)) 1 - b 1| ≤ 1 :=
            abs_le.mpr ⟨by linarith [hlast_unit.2.1, hb_unit.2.2],
              by linarith [hlast_unit.2.2, hb_unit.2.1]⟩
          linarith
        have hci := hcol_cost i
        rw [ha_eq] at hci
        linarith
    have hmap_eq : allCells.map (fun ij ↦ corner ij.1 ij.2) =
        ((List.finRange q).map fun i ↦ (List.finRange p).map fun j ↦ corner i j).flatten := by
      simp [allCells, List.map_flatten, List.map_map, Function.comp_def]
    rw [hmap_eq]
    simpa [List.length_finRange] using hcols (List.finRange q)
  have hsum_cells :
      (allCells.map (fun ij ↦ tspCost (S ij.1 ij.2) + 2 * (W_max + H_max))).sum =
        (∑ i : Fin q, ∑ j : Fin p, tspCost (S i j)) +
          2 * (q : ℝ) * (p : ℝ) * (W_max + H_max) := by
    have h1 : (allCells.map (fun ij ↦ tspCost (S ij.1 ij.2) + 2 * (W_max + H_max))).sum =
        ∑ i : Fin q, ∑ j : Fin p, (tspCost (S i j) + 2 * (W_max + H_max)) := by
      simp only [allCells, List.map_flatten, List.sum_flatten, List.map_map, Function.comp_def]
      rw [← Fin.sum_univ_def]
      refine Finset.sum_congr rfl fun i _ ↦ (Fin.sum_univ_def _).symm
    rw [h1]
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  have hsplice := hpath_splice allCells c0
  exact (tspCost_le_cycleCost_of_subset hcov).trans (by dsimp only [walk] at hcyc_le ⊢; linarith)

end LowerBoundOPTGeom

end Papers.arxiv_2109_06958
