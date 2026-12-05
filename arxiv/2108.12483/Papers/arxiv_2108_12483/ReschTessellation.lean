module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johnna Farnham, Thomas C. Hull, Aubrey
   Rumbolt, "Rigid folding equations of degree-6 origami vertices", arXiv:2108.12483v2,
   https://arxiv.org/abs/2108.12483, DOI: https://doi.org/10.1098/rspa.2022.0051. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_12483.IglooModes

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The 7-Vertex 1-DOF Resch Triangle Twist Tessellation

Formalizes the 120°-rotationally-symmetric 7-vertex Resch triangle twist tessellation
(`arXiv:2108.12483v2`, Section 4.4, Example `ex:Resch`, under standard Lean axioms):

- Coupled 1-DOF vertex patterns: `g60Pattern` at center vertex `r₁` (trifold Mode 1),
  `reschInnerPattern = I_{π/2, π/3}` at inner-ring vertices `r₂`--`r₄` (repaired generalized
  igloo Mode 2), and `reschOuterPattern = I_{π/6, π/3}` at outer-ring vertices `r₅`--`r₇`
  (2-DOF generalized igloo equations).
- Explicit angle parameterizations `reschCenterAngles`, `reschInnerAngles`, `reschOuterAngles`,
  shared-crease coupling identities (`resch_center_trifold_mode1`, `resch_inner_matches_center`,
  `resch_inner_rho2`, `resch_outer_matches_center_and_inner`), exact Belcastro--Hull closure for
  all three vertex types (`belcastroHullProduct_reschCenter`, `belcastroHullProduct_reschInner`,
  `belcastroHullProduct_reschOuter`), and simultaneous non-stationary `IsRigidFolding` realization
  `exists_resch_coupled_rigidFolding`.

## Main declarations

- `Papers.arxiv_2108_12483.reschInnerPattern`, `reschOuterPattern`, `reschCenterAngles`,
  `reschInnerAngles`, `reschOuterK`, `reschOuterRho3`, `reschOuterDen4`, `reschOuterRho4`,
  `reschOuterAngles`.
- `Papers.arxiv_2108_12483.resch_center_trifold_mode1`, `resch_inner_matches_center`,
  `resch_inner_rho2`, `resch_outer_matches_center_and_inner`.
- `Papers.arxiv_2108_12483.belcastroHullProduct_reschCenter`,
  `belcastroHullProduct_reschInner`, `belcastroHullProduct_reschOuter`,
  `exists_resch_coupled_rigidFolding`.

## Source correspondence

Section 4.4 of `FHR-degree-6-origami-2.tex` (`arXiv:2108.12483v2`):
- Example `ex:Resch` and Figure `fig:Resch` (lines 458--462): `reschInnerPattern`,
  `reschOuterPattern`, `reschCenterAngles`, `reschInnerAngles`, `reschOuterAngles`, and
  `exists_resch_coupled_rigidFolding`.
-/

public section

namespace Papers.arxiv_2108_12483

open Matrix

/-! ### 1. Coupled vertex patterns and folding-angle maps -/

/-- Inner-ring vertex pattern (`r₂`, `r₃`, `r₄`) of the Resch triangle twist tessellation:
generalized igloo `I_{π/2, π/3}` with sector angles `(π/2, π/3, π/6, π/6, π/3, π/2)`. -/
noncomputable def reschInnerPattern : CreasePattern 6 :=
  genIglooPattern (Real.pi / 2) (Real.pi / 3) (by positivity) (by positivity)
    (by linarith [Real.pi_pos])

/-- Outer-ring vertex pattern (`r₅`, `r₆`, `r₇`) of the Resch triangle twist tessellation:
generalized igloo `I_{π/6, π/3}` with sector angles `(π/6, π/3, π/2, π/2, π/3, π/6)`. -/
noncomputable def reschOuterPattern : CreasePattern 6 :=
  genIglooPattern (Real.pi / 6) (Real.pi / 3) (by positivity) (by positivity)
    (by linarith [Real.pi_pos])

/-- Coupled folding angles at the center vertex `r₁` (`g60Pattern` in trifold mode 1) parameterized
by the thin-crease angle `ρ_v`: bold creases `r₁`--`r₂`, `r₁`--`r₃`, `r₁`--`r₄` receive
`ρ_m = -4 * arctan((2 - √3) * tan(ρ_v / 4))`. -/
noncomputable def reschCenterAngles (ρ_v : ℝ) : Fin 6 → ℝ :=
  let ρ_m := -4 * Real.arctan ((2 - Real.sqrt 3) * Real.tan (ρ_v / 4))
  ![ρ_m, ρ_v, ρ_m, ρ_v, ρ_m, ρ_v]

/-- Definitional unfolding of `reschCenterAngles`. -/
theorem reschCenterAngles_def (ρ_v : ℝ) :
    reschCenterAngles ρ_v =
      ![-4 * Real.arctan ((2 - Real.sqrt 3) * Real.tan (ρ_v / 4)), ρ_v,
        -4 * Real.arctan ((2 - Real.sqrt 3) * Real.tan (ρ_v / 4)), ρ_v,
        -4 * Real.arctan ((2 - Real.sqrt 3) * Real.tan (ρ_v / 4)), ρ_v] := (rfl)

/-- Coupled folding angles at inner-ring vertices `r₂`--`r₄` (`reschInnerPattern` in repaired
generalized igloo Mode 2). -/
noncomputable def reschInnerAngles (ρ_v : ℝ) : Fin 6 → ℝ :=
  iglooMode2Angles (Real.pi / 2) (Real.pi / 3) ρ_v

/-- Definitional unfolding of `reschInnerAngles`. -/
theorem reschInnerAngles_def (ρ_v : ℝ) :
    reschInnerAngles ρ_v = iglooMode2Angles (Real.pi / 2) (Real.pi / 3) ρ_v := (rfl)

/-- Smooth auxiliary ratio `k(q)` governing `tan(ρ₃) = sin(q) * k(q)` at outer-ring vertices
`r₅`--`r₇` (`q = ρ_v / 4`). -/
noncomputable def reschOuterK (q : ℝ) : ℝ :=
  (Real.cos q ^ 2 - Real.sqrt 3 / 4 * Real.cos (2 * q)) /
    (Real.cos q * Real.cos (2 * q) * (1 - Real.sqrt 3 / 2))

/-- Definitional unfolding of `reschOuterK`. -/
theorem reschOuterK_def (q : ℝ) :
    reschOuterK q =
      (Real.cos q ^ 2 - Real.sqrt 3 / 4 * Real.cos (2 * q)) /
        (Real.cos q * Real.cos (2 * q) * (1 - Real.sqrt 3 / 2)) := (rfl)

/-- Explicit closed-form `ρ₃` at outer-ring vertices `r₅`--`r₇` solving the first reflection-plane
equation. -/
noncomputable def reschOuterRho3 (ρ_v : ℝ) : ℝ :=
  Real.arctan (Real.sin (ρ_v / 4) * reschOuterK (ρ_v / 4))

/-- Definitional unfolding of `reschOuterRho3`. -/
theorem reschOuterRho3_def (ρ_v : ℝ) :
    reschOuterRho3 ρ_v = Real.arctan (Real.sin (ρ_v / 4) * reschOuterK (ρ_v / 4)) := (rfl)

/-- Reduced denominator for `tan(ρ₄ / 2)` at outer-ring vertices `r₅`--`r₇` after cancelling the
common `sin(ρ_v / 4)` factor from `iglooNum4 / iglooDen4`. -/
noncomputable def reschOuterDen4 (ρ_v : ℝ) : ℝ :=
  Real.cos (reschOuterRho3 ρ_v) *
    (-Real.cos (ρ_v / 4) + (Real.cos (ρ_v / 2) / 4 + 3 / 4) * reschOuterK (ρ_v / 4))

/-- Definitional unfolding of `reschOuterDen4`. -/
theorem reschOuterDen4_def (ρ_v : ℝ) :
    reschOuterDen4 ρ_v =
      Real.cos (reschOuterRho3 ρ_v) *
        (-Real.cos (ρ_v / 4) + (Real.cos (ρ_v / 2) / 4 + 3 / 4) * reschOuterK (ρ_v / 4)) := (rfl)

/-- Explicit closed-form `ρ₄` at outer-ring vertices `r₅`--`r₇` solving the flipped reflection-plane
equation. -/
noncomputable def reschOuterRho4 (ρ_v : ℝ) : ℝ :=
  2 * Real.arctan (Real.sqrt 3 / 2 * Real.sin (ρ_v / 4) / reschOuterDen4 ρ_v)

/-- Definitional unfolding of `reschOuterRho4`. -/
theorem reschOuterRho4_def (ρ_v : ℝ) :
    reschOuterRho4 ρ_v =
      2 * Real.arctan (Real.sqrt 3 / 2 * Real.sin (ρ_v / 4) / reschOuterDen4 ρ_v) := (rfl)

/-- Coupled folding angles at outer-ring vertices `r₅`--`r₇` (`reschOuterPattern = I_{π/6, π/3}`),
receiving shared-crease inputs `ρ₁ = ρ_v` (from `r₁`) and `ρ₂ = -ρ_v / 2` (from `r₂`--`r₄`). -/
noncomputable def reschOuterAngles (ρ_v : ℝ) : Fin 6 → ℝ :=
  ![ρ_v, -(ρ_v / 2), reschOuterRho3 ρ_v, reschOuterRho4 ρ_v, reschOuterRho3 ρ_v, -(ρ_v / 2)]

/-- Definitional unfolding of `reschOuterAngles`. -/
theorem reschOuterAngles_def (ρ_v : ℝ) :
    reschOuterAngles ρ_v =
      ![ρ_v, -(ρ_v / 2), reschOuterRho3 ρ_v, reschOuterRho4 ρ_v,
        reschOuterRho3 ρ_v, -(ρ_v / 2)] := (rfl)

/-! ### 2. Shared-crease coupling identities -/

/-- The center vertex `r₁` obeys trifold Mode 1:
`tan(ρ_v / 4) = -(2 + √3) * tan(ρ_m / 4)`. -/
theorem resch_center_trifold_mode1 (ρ_v : ℝ) :
    Real.tan (reschCenterAngles ρ_v 1 / 4) =
      -(2 + Real.sqrt 3) * Real.tan (reschCenterAngles ρ_v 0 / 4) := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
  rw [reschCenterAngles_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show -4 * Real.arctan ((2 - Real.sqrt 3) * Real.tan (ρ_v / 4)) / 4 =
      -Real.arctan ((2 - Real.sqrt 3) * Real.tan (ρ_v / 4)) by ring,
    Real.tan_neg, Real.tan_arctan]
  linear_combination Real.tan (ρ_v / 4) * hs3

/-- Shared bold crease `r₁`--`r₂`: `ρ₁(r₂) = ρ_m(r₁)`. -/
theorem resch_inner_matches_center (ρ_v : ℝ) :
    reschInnerAngles ρ_v 0 = reschCenterAngles ρ_v 0 := by
  rw [reschInnerAngles_def, reschCenterAngles_def, iglooMode2Angles_zero,
    iglooPleatMult_pi_div_three]
  rfl

/-- Shared crease `r₂`--`r₅` from the `α = π / 2` Mode 2 degeneration: `ρ₂(r₂) = -ρ_v / 2`. -/
theorem resch_inner_rho2 (ρ_v : ℝ) :
    reschInnerAngles ρ_v 1 = -(ρ_v / 2) :=
  iglooMode2_alpha_pi_div_two (Real.pi / 3) ρ_v

/-- Shared creases incident to outer vertices `r₅`--`r₇`:
`ρ₁(r₅) = ρ_v(r₁)` and `ρ₂(r₅) = ρ₂(r₂)`. -/
theorem resch_outer_matches_center_and_inner (ρ_v : ℝ) :
    reschOuterAngles ρ_v 0 = reschCenterAngles ρ_v 1 ∧
    reschOuterAngles ρ_v 1 = reschInnerAngles ρ_v 1 := by
  refine ⟨rfl, ?_⟩
  rw [reschOuterAngles_def, resch_inner_rho2]
  rfl

/-! ### 3. Belcastro--Hull closure for all three vertex types -/

private lemma resch_four_mul_arctan_mem_Ioo_pi {s : ℝ} (hs : |s| < 1) :
    4 * Real.arctan s ∈ Set.Ioo (-Real.pi) Real.pi := by
  obtain ⟨h1, h2⟩ := abs_lt.mp hs
  have ha : Real.arctan s ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨Real.neg_pi_div_two_lt_arctan s, Real.arctan_lt_pi_div_two s⟩
  have hp : Real.pi / 4 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hnp : -(Real.pi / 4) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hlt1 : -(Real.pi / 4) < Real.arctan s := by
    refine (Real.strictMonoOn_tan.lt_iff_lt hnp ha).mp ?_
    have hp1 : -(Real.pi / 4) = Real.arctan (-1) := by rw [Real.arctan_neg, Real.arctan_one]
    rwa [hp1, Real.tan_arctan, Real.tan_arctan]
  have hlt2 : Real.arctan s < Real.pi / 4 := by
    refine (Real.strictMonoOn_tan.lt_iff_lt ha hp).mp ?_
    rwa [← Real.arctan_one, Real.tan_arctan, Real.tan_arctan]
  exact ⟨by linarith, by linarith⟩

/-- Belcastro--Hull closure for the center vertex `r₁` (`g60Pattern`). -/
theorem belcastroHullProduct_reschCenter {ρ_v : ℝ} (hρ : ρ_v ∈ Set.Ioo (-Real.pi) Real.pi) :
    belcastroHullProduct g60Pattern (reschCenterAngles ρ_v) = 1 := by
  have ht_lt : |Real.tan (ρ_v / 4)| < 1 := by
    have h4 : ρ_v / 4 ∈ Set.Ioo (-(Real.pi / 4)) (Real.pi / 4) :=
      ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
    have ha : -(Real.pi / 4) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hb : Real.pi / 4 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hc : ρ_v / 4 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [hρ.1, Real.pi_pos], by linarith [hρ.2, Real.pi_pos]⟩
    rw [abs_lt]
    constructor
    · have := Real.strictMonoOn_tan ha hc h4.1
      rwa [Real.tan_neg, Real.tan_pi_div_four] at this
    · have := Real.strictMonoOn_tan hc hb h4.2
      rwa [Real.tan_pi_div_four] at this
  have h2ms : 0 < 2 - Real.sqrt 3 := by
    have : Real.sqrt 3 < 2 := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
    linarith
  have h2ms_lt1 : 2 - Real.sqrt 3 < 1 := by
    have : (1 : ℝ) < Real.sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hm_lt : |(2 - Real.sqrt 3) * Real.tan (ρ_v / 4)| < 1 := by
    rw [abs_mul, abs_of_pos h2ms]
    nlinarith [abs_nonneg (Real.tan (ρ_v / 4))]
  have hρm : reschCenterAngles ρ_v 0 ∈ Set.Ioo (-Real.pi) Real.pi := by
    have hpos := resch_four_mul_arctan_mem_Ioo_pi hm_lt
    rw [reschCenterAngles_def]
    simp only [Matrix.cons_val_zero]
    exact ⟨by linarith [hpos.2], by linarith [hpos.1]⟩
  have hsym : reschCenterAngles ρ_v =
      ![reschCenterAngles ρ_v 0, ρ_v, reschCenterAngles ρ_v 0, ρ_v,
        reschCenterAngles ρ_v 0, ρ_v] := by ext i; fin_cases i <;> rfl
  rw [hsym]
  exact belcastroHullProduct_g60_trifold_eq_one_of_mode hρm hρ
    (Or.inr (resch_center_trifold_mode1 ρ_v))

/-- Belcastro--Hull closure for inner-ring vertices `r₂`--`r₄` (`reschInnerPattern`). -/
theorem belcastroHullProduct_reschInner {ρ_v : ℝ} (hρ : ρ_v ∈ Set.Ioo (-Real.pi) Real.pi) :
    belcastroHullProduct reschInnerPattern (reschInnerAngles ρ_v) = 1 := by
  have hden : iglooMode2Rho3Den (Real.pi / 2) (Real.pi / 3) ρ_v ≠ 0 := by
    rw [iglooMode2Rho3Den_def, Real.cos_add, Real.cos_sub]
    have h1 : Real.pi / 2 / 2 + Real.pi / 3 = Real.pi / 12 + Real.pi / 2 := by ring
    have hcos_neg : Real.cos (Real.pi / 2 / 2 + Real.pi / 3) < 0 := by
      rw [h1, Real.cos_add_pi_div_two]
      linarith [Real.sin_pos_of_pos_of_lt_pi (by positivity : (0 : ℝ) < Real.pi / 12)
        (by linarith [Real.pi_pos])]
    have hc_pos : 0 < Real.cos (ρ_v / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
    have hs_pos : 0 < Real.sin (Real.pi / 2 / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    have hsum : Real.cos (Real.pi / 2 / 2 + Real.pi / 3) * Real.cos (ρ_v / 2) -
        Real.sin (Real.pi / 2 / 2 + Real.pi / 3) * Real.sin (ρ_v / 2) +
        (Real.cos (Real.pi / 2 / 2 + Real.pi / 3) * Real.cos (ρ_v / 2) +
        Real.sin (Real.pi / 2 / 2 + Real.pi / 3) * Real.sin (ρ_v / 2)) -
        2 * Real.sin (Real.pi / 2 / 2) =
        2 * Real.cos (Real.pi / 2 / 2 + Real.pi / 3) * Real.cos (ρ_v / 2) -
          2 * Real.sin (Real.pi / 2 / 2) := by ring
    rw [hsum]
    have hneg : 2 * Real.cos (Real.pi / 2 / 2 + Real.pi / 3) * Real.cos (ρ_v / 2) < 0 := by
      nlinarith
    linarith
  exact belcastroHullProduct_genIglooPattern_mode2 _ _ _ hρ hden

private lemma reschOuter_pos_bounds {q : ℝ} (hq : |q| ≤ 1 / 8) :
    0 < Real.cos q ∧ 0 < Real.cos (2 * q) ∧ 4 < reschOuterK q ∧
      1 < -Real.cos q + (Real.cos (2 * q) / 4 + 3 / 4) * reschOuterK q := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hq_abs := abs_le.mp hq
  have hcq_ge : (1 / 2 : ℝ) ≤ Real.cos q := by
    rw [← Real.cos_pi_div_three]
    by_cases h0 : 0 ≤ q
    · exact Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) (by linarith)
    · rw [← Real.cos_neg q]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have hc2q_ge : (1 / 2 : ℝ) ≤ Real.cos (2 * q) := by
    rw [← Real.cos_pi_div_three]
    by_cases h0 : 0 ≤ q
    · exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    · rw [← Real.cos_neg (2 * q)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have hc2q_le : Real.cos (2 * q) ≤ 1 := Real.cos_le_one _
  have hcq_le : Real.cos q ≤ 1 := Real.cos_le_one _
  have hs3_gt : (173 / 100 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 173 / 100)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs3_lt : Real.sqrt 3 < 174 / 100 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 174 / 100)]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  have h1ms3_pos : 0 < 1 - Real.sqrt 3 / 2 := by linarith
  have h1ms3_lt : 1 - Real.sqrt 3 / 2 < 27 / 200 := by linarith
  have hcq_tight : (127 / 128 : ℝ) ≤ Real.cos q := by
    have hcos : Real.cos q = 1 - 2 * Real.sin (q / 2) ^ 2 := by
      have h := Real.cos_two_mul' (q / 2)
      have hsc := Real.cos_sq_add_sin_sq (q / 2)
      rw [show 2 * (q / 2) = q by ring] at h; linarith
    have hs_le : |Real.sin (q / 2)| ≤ |q / 2| := Real.abs_sin_le_abs
    have hsq_le : Real.sin (q / 2) ^ 2 ≤ (1 / 16) ^ 2 := by
      have habs : |Real.sin (q / 2)| ≤ 1 / 16 := le_trans hs_le
        (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith)
      nlinarith [sq_abs (Real.sin (q / 2)), abs_nonneg (Real.sin (q / 2))]
    linarith
  have hnum_gt : (109 / 200 : ℝ) < Real.cos q ^ 2 - Real.sqrt 3 / 4 * Real.cos (2 * q) := by
    nlinarith
  have hden_pos : 0 < Real.cos q * Real.cos (2 * q) * (1 - Real.sqrt 3 / 2) := by positivity
  have hden_lt : Real.cos q * Real.cos (2 * q) * (1 - Real.sqrt 3 / 2) < 27 / 200 := by
    have hprod : Real.cos q * Real.cos (2 * q) ≤ 1 := by nlinarith
    nlinarith
  have hk_gt : 4 < reschOuterK q := by
    rw [reschOuterK_def, lt_div_iff₀ hden_pos]
    linarith
  have hmid_gt : 1 < -Real.cos q + (Real.cos (2 * q) / 4 + 3 / 4) * reschOuterK q := by
    have hcoef : (7 / 8 : ℝ) ≤ Real.cos (2 * q) / 4 + 3 / 4 := by linarith
    nlinarith
  exact ⟨by linarith, by linarith, hk_gt, hmid_gt⟩

/-- Belcastro--Hull closure and reflection-plane equations for outer-ring vertices `r₅`--`r₇`
(`reschOuterPattern = I_{π/6, π/3}`) on `|ρ_v| ≤ 1 / 2`. -/
theorem belcastroHullProduct_reschOuter {ρ_v : ℝ} (hρ : |ρ_v| ≤ 1 / 2) :
    belcastroHullProduct reschOuterPattern (reschOuterAngles ρ_v) = 1 ∧
      (iglooHalfImage (Real.pi / 6) (Real.pi / 3) ρ_v (-(ρ_v / 2)) (reschOuterRho3 ρ_v)) 2 = 0 ∧
      (iglooHalfImage (Real.pi - Real.pi / 6 - Real.pi / 3) (Real.pi / 3)
        (reschOuterRho4 ρ_v) (reschOuterRho3 ρ_v) (-(ρ_v / 2))) 2 = 0 := by
  by_cases h0 : ρ_v = 0
  · subst h0
    have hzero : reschOuterAngles 0 = 0 := by
      ext i; fin_cases i <;> simp [reschOuterAngles_def, reschOuterRho3_def, reschOuterRho4_def]
    have hB : belcastroHullProduct reschOuterPattern (reschOuterAngles 0) = 1 := by
      rw [hzero]; exact (inConfigSpace_zero _).belcastroHullProduct_eq_one
    have hB' := hB
    rw [reschOuterAngles_def] at hB'
    obtain ⟨h1, h4⟩ := thm_iglooconfig_necessity _ _ _ hB'
    exact ⟨hB, (iglooHalfImage_two_eq_zero_iff _ _ _ _ _).mpr h1,
      (iglooHalfImage_flip_two_eq_zero_iff _ _ _ _ _).mpr h4⟩
  · let q := ρ_v / 4
    have hq : |q| ≤ 1 / 8 := by
      dsimp [q]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith
    have hq_ne : q ≠ 0 := by dsimp [q]; exact div_ne_zero h0 (by norm_num)
    obtain ⟨hcq_pos, hc2q_pos, hk_gt, hmid_gt⟩ := reschOuter_pos_bounds hq
    have hsq_ne : Real.sin q ≠ 0 := by
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hq_abs := abs_le.mp hq
      rcases lt_or_gt_of_ne hq_ne with hlt | hgt
      · have hpos := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < -q) (by linarith)
        rw [Real.sin_neg] at hpos; linarith
      · exact (Real.sin_pos_of_pos_of_lt_pi hgt (by linarith)).ne'
    let r3 := reschOuterRho3 ρ_v
    let r4 := reschOuterRho4 ρ_v
    have hcr3_pos : 0 < Real.cos r3 := Real.cos_arctan_pos _
    have hsr3 : Real.sin r3 = Real.sin q * reschOuterK q * Real.cos r3 := by
      have ht : Real.tan r3 = Real.sin q * reschOuterK q := Real.tan_arctan _
      rw [Real.tan_eq_sin_div_cos, div_eq_iff hcr3_pos.ne'] at ht
      exact ht
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
    have hpi2 : Real.pi / 6 + Real.pi / 3 = Real.pi / 2 := by ring
    have hc2q : Real.cos (ρ_v / 2) = Real.cos (2 * q) := by congr 1; dsimp [q]; ring
    have hs2q : Real.sin (ρ_v / 2) = 2 * Real.sin q * Real.cos q := by
      rw [show ρ_v / 2 = 2 * q by dsimp [q]; ring, Real.sin_two_mul]
    have h1mc2q : 1 - Real.cos (2 * q) = 2 * Real.sin q ^ 2 := by
      have h := Real.cos_two_mul' q
      have hsc := Real.cos_sq_add_sin_sq q
      linarith
    have hs3_lt2 : Real.sqrt 3 < 2 := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
    have h2ms3 : (2 : ℝ) - Real.sqrt 3 ≠ 0 := by linarith
    have hden_k_ne : Real.cos q * Real.cos (2 * q) * (1 - Real.sqrt 3 / 2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hcq_pos.ne' hc2q_pos.ne') (by linarith)
    have heq1 : Real.cos (ρ_v / 2) * iglooNum1 (Real.pi / 6) (Real.pi / 3) (-(ρ_v / 2)) r3 =
        Real.sin (ρ_v / 2) * iglooDen1 (Real.pi / 6) (Real.pi / 3) (-(ρ_v / 2)) r3 := by
      rw [iglooNum1_def, iglooDen1_def, hpi2, Real.sin_pi_div_two, Real.cos_pi_div_two,
        Real.sin_pi_div_six, Real.cos_pi_div_six, Real.sin_pi_div_three, Real.cos_pi_div_three,
        Real.cos_neg, Real.sin_neg, hc2q, hs2q, hsr3, reschOuterK_def]
      field_simp [hden_k_ne, h2ms3]
      have hsq : Real.sin q ^ 2 = 1 - Real.cos q ^ 2 := by
        linarith [Real.cos_sq_add_sin_sq q]
      have hc2' : Real.cos (2 * q) = 2 * Real.cos q ^ 2 - 1 := Real.cos_two_mul q
      rw [hc2']
      ring_nf
      rw [hsq, hs3]
      ring
    have hnum4_eq : iglooNum4 (Real.pi / 6) (Real.pi / 3) (-(ρ_v / 2)) r3 =
        Real.sqrt 3 / 2 * Real.sin q ^ 2 := by
      rw [iglooNum4_def]
      simp only [hpi2, show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi,
        Real.cos_pi_div_two, Real.sin_pi_div_two, Real.sin_pi_div_six, Real.cos_pi_div_six,
        Real.cos_neg, hc2q]
      linear_combination (Real.sqrt 3 / 4) * h1mc2q
    have hden4_eq : iglooDen4 (Real.pi / 6) (Real.pi / 3) (-(ρ_v / 2)) r3 =
        Real.sin q * reschOuterDen4 ρ_v := by
      rw [iglooDen4_def, reschOuterDen4_def, Real.sin_pi_div_six, Real.cos_pi_div_six,
        Real.sin_pi_div_three, Real.cos_pi_div_three, Real.cos_neg, Real.sin_neg, hs2q, hsr3]
      dsimp only [r3, q]
      ring_nf
      rw [hs3]
      ring
    have hden4_red_pos : 0 < reschOuterDen4 ρ_v := by
      rw [reschOuterDen4_def]
      exact mul_pos hcr3_pos (by rw [hc2q]; linarith)
    have hden4_ne : iglooDen4 (Real.pi / 6) (Real.pi / 3) (-(ρ_v / 2)) r3 ≠ 0 := by
      rw [hden4_eq]; exact mul_ne_zero hsq_ne hden4_red_pos.ne'
    have hcr4_ne : Real.cos (r4 / 2) ≠ 0 := by
      dsimp [r4]; rw [reschOuterRho4_def, mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]
      exact (Real.cos_arctan_pos _).ne'
    have heq4 : Real.cos (r4 / 2) * iglooNum4 (Real.pi / 6) (Real.pi / 3) (-(ρ_v / 2)) r3 =
        Real.sin (r4 / 2) * iglooDen4 (Real.pi / 6) (Real.pi / 3) (-(ρ_v / 2)) r3 := by
      have ht : Real.tan (r4 / 2) =
          iglooNum4 (Real.pi / 6) (Real.pi / 3) (-(ρ_v / 2)) r3 /
            iglooDen4 (Real.pi / 6) (Real.pi / 3) (-(ρ_v / 2)) r3 := by
        rw [hnum4_eq, hden4_eq]
        dsimp [r4]
        rw [reschOuterRho4_def, mul_div_cancel_left₀ _ (two_ne_zero' ℝ), Real.tan_arctan]
        field_simp [hsq_ne, hden4_red_pos.ne']
        rfl
      rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hcr4_ne hden4_ne] at ht
      linarith
    have hden1_ne : iglooDen1 (Real.pi / 6) (Real.pi / 3) (-(ρ_v / 2)) r3 ≠ 0 := by
      rw [iglooDen1_def, hpi2, Real.sin_pi_div_two, Real.cos_pi_div_two, Real.cos_pi_div_three,
        Real.cos_neg, Real.sin_neg, hc2q, hs2q, hsr3]
      have hfac : Real.sin (Real.pi / 3) * 0 * -(2 * Real.sin q * Real.cos q) -
          1 * (1 / 2 * -(2 * Real.sin q * Real.cos q) * Real.cos r3 +
            Real.cos (2 * q) * (Real.sin q * reschOuterK q * Real.cos r3)) =
          Real.sin q * Real.cos r3 * (Real.cos q - Real.cos (2 * q) * reschOuterK q) := by ring
      rw [hfac]
      have hcq_le : Real.cos q ≤ 1 := Real.cos_le_one q
      have hc2q_ge : (1 / 2 : ℝ) ≤ Real.cos (2 * q) := by
        have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
        have hq_abs := abs_le.mp hq
        rw [← Real.cos_pi_div_three]
        by_cases hpos : 0 ≤ q
        · exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
        · rw [← Real.cos_neg (2 * q)]
          exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
      have hneg : Real.cos q - Real.cos (2 * q) * reschOuterK q < 0 := by nlinarith
      exact mul_ne_zero (mul_ne_zero hsq_ne hcr3_pos.ne') hneg.ne
    have hB : belcastroHullProduct reschOuterPattern (reschOuterAngles ρ_v) = 1 :=
      belcastroHullProduct_genIglooPattern_eq_one_of_eqs _ _ _ heq1 heq4 (Or.inr hden1_ne)
    exact ⟨hB, (iglooHalfImage_two_eq_zero_iff _ _ _ _ _).mpr heq1,
      (iglooHalfImage_flip_two_eq_zero_iff _ _ _ _ _).mpr heq4⟩

/-! ### 4. Simultaneous coupled rigid folding realization -/

/-- **Resch triangle twist tessellation**: there exists `ε > 0` such that on `[-ε, ε]`, the coupled
1-DOF angle paths for the center vertex `r₁` (`g60Pattern`, trifold mode 1), inner-ring vertices
`r₂`--`r₄` (`I_{π/2, π/3}`, repaired igloo mode 2), and outer-ring vertices `r₅`--`r₇`
(`I_{π/6, π/3}`, 2-DOF igloo equations) simultaneously form genuine non-self-intersecting
`IsRigidFolding`s through the unfolded state `0`, agree on every shared crease, and are
non-stationary. -/
theorem exists_resch_coupled_rigidFolding :
    ∃ ε > 0,
      IsRigidFolding g60Pattern (-ε) ε (fun t ↦ reschCenterAngles t.1) ∧
      IsRigidFolding reschInnerPattern (-ε) ε (fun t ↦ reschInnerAngles t.1) ∧
      IsRigidFolding reschOuterPattern (-ε) ε (fun t ↦ reschOuterAngles t.1) ∧
      reschCenterAngles 0 = 0 ∧
      reschInnerAngles 0 = 0 ∧
      reschOuterAngles 0 = 0 ∧
      (∀ t : Set.Icc (-ε) ε,
        reschInnerAngles t.1 0 = reschCenterAngles t.1 0 ∧
        reschOuterAngles t.1 0 = reschCenterAngles t.1 1 ∧
        reschOuterAngles t.1 1 = reschInnerAngles t.1 1) ∧
      (∀ t : Set.Icc (-ε) ε, t.1 ≠ 0 →
        reschCenterAngles t.1 ≠ 0 ∧ reschInnerAngles t.1 ≠ 0 ∧ reschOuterAngles t.1 ≠ 0) := by
  let r : ℝ := 1 / 2
  have hr_pos : 0 < r := by norm_num
  let cl : ℝ → ℝ := fun s ↦ max (-r) (min r s)
  have hcl_cont : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
  have hcl_bound : ∀ s : ℝ, |cl s| ≤ 1 / 2 := fun s ↦ abs_le.mpr
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hcl_eq : ∀ s : ℝ, |s| ≤ r → cl s = s := fun s hs ↦ by
    obtain ⟨h1, h2⟩ := abs_le.mp hs
    dsimp [cl]; rw [min_eq_right h2, max_eq_right h1]
  have hcl0 : cl 0 = 0 := hcl_eq 0 (by norm_num [r])
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hcos_cl_div4 : ∀ s : ℝ, Real.cos (cl s / 4) ≠ 0 := fun s ↦ by
    have hq : |cl s / 4| ≤ 1 / 8 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith [hcl_bound s]
    exact (reschOuter_pos_bounds hq).1.ne'
  have hcont_tan4 : Continuous (fun s : ℝ ↦ Real.tan (cl s / 4)) := by
    have hrew : (fun s : ℝ ↦ Real.tan (cl s / 4)) =
        (fun s : ℝ ↦ Real.sin (cl s / 4) / Real.cos (cl s / 4)) := by
      funext s; exact Real.tan_eq_sin_div_cos _
    rw [hrew]
    exact (Real.continuous_sin.comp (hcl_cont.div_const 4)).div
      (Real.continuous_cos.comp (hcl_cont.div_const 4)) hcos_cl_div4
  have hcont_c : Continuous (fun s : ℝ ↦ reschCenterAngles (cl s)) := by
    refine continuous_pi fun i ↦ ?_
    have hm : Continuous (fun s : ℝ ↦ -4 * Real.arctan ((2 - Real.sqrt 3) * Real.tan (cl s / 4))) :=
      continuous_const.mul (Real.continuous_arctan.comp (continuous_const.mul hcont_tan4))
    fin_cases i <;> simp only [reschCenterAngles_def] <;>
      first | exact hm | exact hcl_cont
  have hden_in_ne : ∀ s : ℝ, iglooMode2Rho3Den (Real.pi / 2) (Real.pi / 3) (cl s) ≠ 0 := fun s ↦ by
    have hmem : cl s ∈ Set.Ioo (-Real.pi) Real.pi := by
      have := abs_le.mp (hcl_bound s); exact ⟨by linarith, by linarith⟩
    rw [iglooMode2Rho3Den_def, Real.cos_add, Real.cos_sub]
    have h1 : Real.pi / 2 / 2 + Real.pi / 3 = Real.pi / 12 + Real.pi / 2 := by ring
    have hcos_neg : Real.cos (Real.pi / 2 / 2 + Real.pi / 3) < 0 := by
      rw [h1, Real.cos_add_pi_div_two]
      linarith [Real.sin_pos_of_pos_of_lt_pi (by positivity : (0 : ℝ) < Real.pi / 12)
        (by linarith [Real.pi_pos])]
    have hc_pos : 0 < Real.cos (cl s / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    have hs_pos : 0 < Real.sin (Real.pi / 2 / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    have hsum : Real.cos (Real.pi / 2 / 2 + Real.pi / 3) * Real.cos (cl s / 2) -
        Real.sin (Real.pi / 2 / 2 + Real.pi / 3) * Real.sin (cl s / 2) +
        (Real.cos (Real.pi / 2 / 2 + Real.pi / 3) * Real.cos (cl s / 2) +
        Real.sin (Real.pi / 2 / 2 + Real.pi / 3) * Real.sin (cl s / 2)) -
        2 * Real.sin (Real.pi / 2 / 2) =
        2 * Real.cos (Real.pi / 2 / 2 + Real.pi / 3) * Real.cos (cl s / 2) -
          2 * Real.sin (Real.pi / 2 / 2) := by ring
    rw [hsum]; nlinarith
  have hcont_in : Continuous (fun s : ℝ ↦ reschInnerAngles (cl s)) := by
    refine continuous_pi fun i ↦ ?_
    have h1 : Continuous (fun s : ℝ ↦
        -4 * Real.arctan (iglooPleatMult (Real.pi / 3) * Real.tan (cl s / 4))) :=
      continuous_const.mul (Real.continuous_arctan.comp (continuous_const.mul hcont_tan4))
    have h2 : Continuous (fun s : ℝ ↦ -(cl s / 2) +
        2 * Real.arctan (iglooPleatMult (Real.pi / 2) * iglooPleatMult (Real.pi / 3) *
          Real.tan (cl s / 4))) :=
      ((hcl_cont.div_const 2).neg).add
        (continuous_const.mul (Real.continuous_arctan.comp (continuous_const.mul hcont_tan4)))
    have hden_cont : Continuous (fun s : ℝ ↦
        iglooMode2Rho3Den (Real.pi / 2) (Real.pi / 3) (cl s)) := by
      simp_rw [iglooMode2Rho3Den_def]
      exact ((Real.continuous_cos.comp (continuous_const.add (hcl_cont.div_const 2))).add
        (Real.continuous_cos.comp (continuous_const.sub (hcl_cont.div_const 2)))).sub
        continuous_const
    have h3 : Continuous (fun s : ℝ ↦ 2 * Real.arctan
        (2 * Real.cos (Real.pi / 2 / 2) * Real.sin (cl s / 2) /
          iglooMode2Rho3Den (Real.pi / 2) (Real.pi / 3) (cl s))) :=
      continuous_const.mul (Real.continuous_arctan.comp
        ((continuous_const.mul (Real.continuous_sin.comp (hcl_cont.div_const 2))).div
          hden_cont hden_in_ne))
    fin_cases i
    · change Continuous (fun s ↦ reschInnerAngles (cl s) 0)
      simpa only [reschInnerAngles_def, iglooMode2Angles_zero] using h1
    · change Continuous (fun s ↦ reschInnerAngles (cl s) 1)
      simpa only [reschInnerAngles_def, iglooMode2Angles_one] using h2
    · change Continuous (fun s ↦ reschInnerAngles (cl s) 2)
      simpa only [reschInnerAngles_def, iglooMode2Angles_two] using h3
    · change Continuous (fun s ↦ reschInnerAngles (cl s) 3)
      simpa only [reschInnerAngles_def, iglooMode2Angles_three] using hcl_cont
    · change Continuous (fun s ↦ reschInnerAngles (cl s) 4)
      simpa only [reschInnerAngles_def, iglooMode2Angles_four, iglooMode2Angles_two] using h3
    · change Continuous (fun s ↦ reschInnerAngles (cl s) 5)
      simpa only [reschInnerAngles_def, iglooMode2Angles_five, iglooMode2Angles_one] using h2
  have hcont_K : Continuous (fun s : ℝ ↦ reschOuterK (cl s / 4)) := by
    have hdenK : ∀ s : ℝ,
        Real.cos (cl s / 4) * Real.cos (2 * (cl s / 4)) * (1 - Real.sqrt 3 / 2) ≠ 0 := fun s ↦ by
      have hq : |cl s / 4| ≤ 1 / 8 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith [hcl_bound s]
      have hb := reschOuter_pos_bounds hq
      have hs3_lt : Real.sqrt 3 < 2 := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
      exact mul_ne_zero (mul_ne_zero hb.1.ne' hb.2.1.ne') (by linarith)
    dsimp [reschOuterK]
    exact (((Real.continuous_cos.comp (hcl_cont.div_const 4)).pow 2).sub
      (continuous_const.mul (Real.continuous_cos.comp
        (continuous_const.mul (hcl_cont.div_const 4))))).div
      (((Real.continuous_cos.comp (hcl_cont.div_const 4)).mul
        (Real.continuous_cos.comp (continuous_const.mul (hcl_cont.div_const 4)))).mul
        continuous_const) hdenK
  have hcont_r3 : Continuous (fun s : ℝ ↦ reschOuterRho3 (cl s)) := by
    dsimp [reschOuterRho3]
    exact Real.continuous_arctan.comp
      ((Real.continuous_sin.comp (hcl_cont.div_const 4)).mul hcont_K)
  have hcont_den4 : Continuous (fun s : ℝ ↦ reschOuterDen4 (cl s)) := by
    dsimp [reschOuterDen4]
    exact (Real.continuous_cos.comp hcont_r3).mul
      (((Real.continuous_cos.comp (hcl_cont.div_const 4)).neg).add
        ((((Real.continuous_cos.comp (hcl_cont.div_const 2)).div_const 4).add
          continuous_const).mul hcont_K))
  have hden4_ne : ∀ s : ℝ, reschOuterDen4 (cl s) ≠ 0 := fun s ↦ by
    have hq : |cl s / 4| ≤ 1 / 8 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith [hcl_bound s]
    have hb := reschOuter_pos_bounds hq
    rw [reschOuterDen4_def, show cl s / 2 = 2 * (cl s / 4) by ring]
    exact mul_ne_zero (Real.cos_arctan_pos _).ne' (by linarith [hb.2.2.2])
  have hcont_r4 : Continuous (fun s : ℝ ↦ reschOuterRho4 (cl s)) := by
    dsimp [reschOuterRho4]
    exact continuous_const.mul (Real.continuous_arctan.comp
      ((continuous_const.mul (Real.continuous_sin.comp (hcl_cont.div_const 4))).div
        hcont_den4 hden4_ne))
  have hcont_out : Continuous (fun s : ℝ ↦ reschOuterAngles (cl s)) := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i <;> simp only [reschOuterAngles_def] <;>
      first | exact hcl_cont | exact (hcl_cont.div_const 2).neg | exact hcont_r3 | exact hcont_r4
  have hc0 : reschCenterAngles 0 = 0 := by ext i; fin_cases i <;> simp [reschCenterAngles_def]
  have hi0 : reschInnerAngles 0 = 0 := by
    ext i; fin_cases i <;> simp [reschInnerAngles_def]
  have ho0 : reschOuterAngles 0 = 0 := by
    ext i; fin_cases i <;> simp [reschOuterAngles_def, reschOuterRho3_def, reschOuterRho4_def]
  obtain ⟨ε₁, hε₁, hε₁_le, hrf₁⟩ := exists_isRigidFolding_of_continuous_closure
    g60Pattern g60Pattern_sectorAngle_lt_pi hcont_c (by rw [hcl0, hc0]) hr_pos
    (fun s hs ↦ by
      rw [hcl_eq s hs]
      have hsr := abs_le.mp hs
      dsimp [r] at hsr
      exact belcastroHullProduct_reschCenter ⟨by linarith, by linarith⟩)
  obtain ⟨ε₂, hε₂, hε₂_le, hrf₂⟩ := exists_isRigidFolding_of_continuous_closure
    reschInnerPattern (genIglooPattern_sectorAngle_lt_pi _ _ _ _ _) hcont_in
    (by rw [hcl0, hi0]) hr_pos
    (fun s hs ↦ by
      rw [hcl_eq s hs]
      have hsr := abs_le.mp hs
      dsimp [r] at hsr
      exact belcastroHullProduct_reschInner ⟨by linarith, by linarith⟩)
  obtain ⟨ε₃, hε₃, hε₃_le, hrf₃⟩ := exists_isRigidFolding_of_continuous_closure
    reschOuterPattern (genIglooPattern_sectorAngle_lt_pi _ _ _ _ _) hcont_out
    (by rw [hcl0, ho0]) hr_pos
    (fun s hs ↦ by
      rw [hcl_eq s hs]
      exact (belcastroHullProduct_reschOuter hs).1)
  let ε : ℝ := min ε₁ (min ε₂ ε₃)
  have hε_pos : 0 < ε := lt_min hε₁ (lt_min hε₂ hε₃)
  have hε_le1 : ε ≤ ε₁ := min_le_left _ _
  have hε_le2 : ε ≤ ε₂ := le_trans (min_le_right _ _) (min_le_left _ _)
  have hε_le3 : ε ≤ ε₃ := le_trans (min_le_right _ _) (min_le_right _ _)
  have hε_ler : ε ≤ r := le_trans hε_le1 hε₁_le
  have hrestrict : ∀ {P : CreasePattern 6} {ε' : ℝ} {γ : ℝ → Fin 6 → ℝ},
      ε ≤ ε' → IsRigidFolding P (-ε') ε' (fun t ↦ γ (cl t.1)) →
      IsRigidFolding P (-ε) ε (fun t ↦ γ t.1) := by
    intro P ε' γ hle hrf
    obtain ⟨_, hct, hcfg⟩ := (isRigidFolding_iff_forall_inConfigSpace P (-ε') ε' _).mp hrf
    rw [isRigidFolding_iff_forall_inConfigSpace]
    refine ⟨by linarith [hε_pos], ?_, fun t ↦ ?_⟩
    · have heq : (fun t : Set.Icc (-ε) ε ↦ γ t.1) =
          (fun t : Set.Icc (-ε') ε' ↦ γ (cl t.1)) ∘
            (fun t : Set.Icc (-ε) ε ↦ ⟨t.1, by linarith [t.2.1], by linarith [t.2.2]⟩) := by
        funext t; dsimp
        rw [hcl_eq t.1 (le_trans (abs_le.mpr ⟨t.2.1, t.2.2⟩) hε_ler)]
      rw [heq]
      exact hct.comp (Continuous.subtype_mk continuous_subtype_val _)
    · have hmem := hcfg ⟨t.1, by linarith [t.2.1], by linarith [t.2.2]⟩
      dsimp only at hmem
      rwa [hcl_eq t.1 (le_trans (abs_le.mpr ⟨t.2.1, t.2.2⟩) hε_ler)] at hmem
  refine ⟨ε, hε_pos, hrestrict hε_le1 hrf₁, hrestrict hε_le2 hrf₂, hrestrict hε_le3 hrf₃,
    hc0, hi0, ho0, fun t ↦ ⟨resch_inner_matches_center t.1,
      (resch_outer_matches_center_and_inner t.1).1,
      (resch_outer_matches_center_and_inner t.1).2⟩, fun t ht ↦ ?_⟩
  refine ⟨fun h ↦ ht (by simpa [reschCenterAngles_def] using congrFun h 1),
    fun h ↦ ht (by simpa [reschInnerAngles_def] using congrFun h 3),
    fun h ↦ ht (by simpa [reschOuterAngles_def] using congrFun h 0)⟩

end Papers.arxiv_2108_12483
