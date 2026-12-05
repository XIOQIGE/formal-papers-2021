module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janel Chua, Vaibhav Agrawal, Timothy
   Breitzman, George Gazonas, Kaushik Dayal, "Phase-Field Modeling and Peridynamics for Defect
   Dynamics, and an Augmented Phase-Field Model with Viscous Stresses", arXiv:2111.11648,
   https://arxiv.org/abs/2111.11648, DOI: https://doi.org/10.1016/j.jmps.2021.104716. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_11648.ConstitutiveResponse

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Classical Quasistatic and Dynamic Sharp-Interface Theory

Classical nonlinear elasticity results for one-dimensional phase-transforming bars with a
non-monotone trilinear stress-strain law (`arXiv:2111.11648`, Section ``
of `manuscript.tex`), covering:

1. **Quasistatic equilibrium (`IsQuasistaticEq`, `IsConstantStress`, `qstaticDisp`)**:
   momentum balance in smooth regions, constant-stress profiles with derivatives in
   `{σ₀ / E₁, σ₀ / E₂}`, continuous single-interface displacement family, zero stress jump
   across the interface, interface-location nonuniqueness, and load/displacement-control range
   and surjectivity for `(E₁, E₂, ε₁m, ε₂m) = (5, 1, 1, 2)`.
2. **Dynamic balance, Rankine-Hugoniot jump, and driving force**:
   the dynamic elastic field PDE `IsDynamicElasticField` (with an explicit phase-1 acoustic
   traveling-wave solution), the Rankine-Hugoniot jump condition `IsRankineHugoniotJump`, the
   classical interface driving force `classicalDrivingForce` and its two-phase closed form
   `classicalDrivingForce_two_phase`, chord slope bounds (`ρ sdot² < E₁` and `|sdot| < c₁`),
   linear chord relation, supersonic equivalence `c₂ < |sdot| ↔ εm < 0`, thermodynamic
   exclusion of `M₂ < -1` via negative dissipation, and concrete subsonic and supersonic
   benchmark witnesses for `(E₁, E₂, ε₁m, ε₂m, ρ) = (5, 1, 1, 2, 1)`.

## Main declarations

* `Papers.arxiv_2111_11648.IsQuasistaticEq`, `Papers.arxiv_2111_11648.isQuasistaticEq_def`,
  `Papers.arxiv_2111_11648.IsConstantStress`, `Papers.arxiv_2111_11648.isConstantStress_def`,
  `Papers.arxiv_2111_11648.isConstantStress_of_deriv_eq`,
  `Papers.arxiv_2111_11648.isQuasistaticEq_of_forall_deriv_eq`.
* `Papers.arxiv_2111_11648.qstaticDisp`, `Papers.arxiv_2111_11648.qstaticDisp_def`,
  `Papers.arxiv_2111_11648.continuous_qstaticDisp`,
  `Papers.arxiv_2111_11648.hasDerivAt_qstaticDisp_of_lt`,
  `Papers.arxiv_2111_11648.hasDerivAt_qstaticDisp_of_gt`,
  `Papers.arxiv_2111_11648.hasDerivWithinAt_qstaticDisp_left`,
  `Papers.arxiv_2111_11648.hasDerivWithinAt_qstaticDisp_right`,
  `Papers.arxiv_2111_11648.stressResponse_qstaticDisp_of_lt`,
  `Papers.arxiv_2111_11648.stressResponse_qstaticDisp_of_gt`,
  `Papers.arxiv_2111_11648.qstatic_jump_zero`,
  `Papers.arxiv_2111_11648.isQuasistaticEq_qstaticDisp_ne`,
  `Papers.arxiv_2111_11648.qstaticDisp_injective_in_interface`,
  `Papers.arxiv_2111_11648.qstaticDisp_benchmark_avg_strain_mem`,
  `Papers.arxiv_2111_11648.qstaticDisp_benchmark_avg_strain_surj`.
* `Papers.arxiv_2111_11648.IsDynamicElasticField`,
  `Papers.arxiv_2111_11648.isDynamicElasticField_def`,
  `Papers.arxiv_2111_11648.isDynamicElasticField_travelingWave_regHeaviside`,
  `Papers.arxiv_2111_11648.IsRankineHugoniotJump`,
  `Papers.arxiv_2111_11648.isRankineHugoniotJump_def`,
  `Papers.arxiv_2111_11648.not_exists_mach_gt_one_le_one`,
  `Papers.arxiv_2111_11648.exists_mach_subsonic_range`.
* `Papers.arxiv_2111_11648.classicalDrivingForce`,
  `Papers.arxiv_2111_11648.classicalDrivingForce_def`,
  `Papers.arxiv_2111_11648.classicalDrivingForce_two_phase`,
  `Papers.arxiv_2111_11648.strain_lt_of_two_phase`,
  `Papers.arxiv_2111_11648.chord_relation_linear`,
  `Papers.arxiv_2111_11648.rankineHugoniot_speed_sq`,
  `Papers.arxiv_2111_11648.rankineHugoniot_speed_unique_of_nonneg`,
  `Papers.arxiv_2111_11648.chord_slope_lt_E₁`,
  `Papers.arxiv_2111_11648.abs_speed_lt_sonicSpeed_one`,
  `Papers.arxiv_2111_11648.speed_lt_sonicSpeed_one`,
  `Papers.arxiv_2111_11648.supersonic_iff_neg_left_strain`,
  `Papers.arxiv_2111_11648.chord_strain_right_eq`,
  `Papers.arxiv_2111_11648.thermodynamic_exclusion_neg_supersonic`,
  `Papers.arxiv_2111_11648.supersonic_dissipation_pos`,
  `Papers.arxiv_2111_11648.isRankineHugoniotJump_supersonic_benchmark`,
  `Papers.arxiv_2111_11648.isSupersonicSpeed_benchmark`,
  `Papers.arxiv_2111_11648.dissipation_supersonic_benchmark`,
  `Papers.arxiv_2111_11648.dissipation_neg_supersonic_benchmark`,
  `Papers.arxiv_2111_11648.dissipation_subsonic_benchmark`.

## Source correspondence

In `manuscript.tex`:
- Section ``:
  - Quasistatic balance and single-interface family (``):
    `IsQuasistaticEq`, `IsConstantStress`, `qstaticDisp`, `qstatic_jump_zero`,
    `qstaticDisp_injective_in_interface`, `qstaticDisp_benchmark_avg_strain_mem`,
    `qstaticDisp_benchmark_avg_strain_surj`.
  - Dynamic field and jump conditions (``, ``):
    `IsDynamicElasticField`, `IsRankineHugoniotJump`, `chord_slope_lt_E₁`,
    `abs_speed_lt_sonicSpeed_one`, `chord_relation_linear`, `supersonic_iff_neg_left_strain`.
  - Driving force and thermodynamic admissibility (``):
    `classicalDrivingForce`, `classicalDrivingForce_two_phase`,
    `thermodynamic_exclusion_neg_supersonic`, `supersonic_dissipation_pos`.

## Formalization Notes

In `manuscript.tex` (Section ``),
the first inequality stated for the subsonic regime omits the minus sign on the lower bound
(`1 < M_2 \le 1`), whereas the following paragraph gives the intended range `-1 < M_2 \le 1`.
These statements are recorded in `Papers.arxiv_2111_11648.not_exists_mach_gt_one_le_one` and
`Papers.arxiv_2111_11648.exists_mach_subsonic_range`.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2111_11648

/-! ### Private constitutive branch helpers -/

private lemma stressResponse_of_ge {E₁ E₂ ε₁m ε₂m ε : ℝ} (hε : ε₁m < ε₂m) (h : ε₂m ≤ ε) :
    stressResponse E₁ E₂ ε₁m ε₂m ε = E₂ * ε := by
  rcases eq_or_lt_of_le h with rfl | hgt
  · exact stressResponse_at_right hε
  · exact stressResponse_of_gt hε hgt

private lemma strainEnergy_of_ge {E₁ E₂ ε₁m ε₂m ε : ℝ} (hε : ε₁m < ε₂m) (h : ε₂m ≤ ε) :
    strainEnergy E₁ E₂ ε₁m ε₂m ε = (1 / 2 : ℝ) * E₂ * ε ^ 2 + deltaPsi E₁ E₂ ε₁m ε₂m := by
  rcases eq_or_lt_of_le h with rfl | hgt
  · exact strainEnergy_at_right hε
  · exact strainEnergy_of_gt hε hgt

private lemma stressResponse_eq_of_two_branch {E₁ E₂ ε₁m ε₂m σ₀ ε : ℝ}
    (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (hε : ε₁m < ε₂m)
    (hσ₁ : E₂ * ε₂m ≤ σ₀) (hσ₂ : σ₀ ≤ E₁ * ε₁m)
    (hbranch : ε = σ₀ / E₁ ∨ ε = σ₀ / E₂) :
    stressResponse E₁ E₂ ε₁m ε₂m ε = σ₀ := by
  rcases hbranch with rfl | rfl
  · have hle : σ₀ / E₁ ≤ ε₁m := (div_le_iff₀ hE₁).mpr (by linarith)
    rw [stressResponse_of_le hle]
    field_simp [hE₁.ne']
  · have hge : ε₂m ≤ σ₀ / E₂ := (le_div_iff₀ hE₂).mpr (by linarith)
    rw [stressResponse_of_ge hε hge]
    field_simp [hE₂.ne']

/-! ### Quasistatic balance and single-interface displacement family -/

/-- Quasistatic momentum balance `∂_x σ̂(∂_x u) = 0` at position `x`. -/
@[expose] def IsQuasistaticEq (E₁ E₂ ε₁m ε₂m : ℝ) (u : ℝ → ℝ) (x : ℝ) : Prop :=
  deriv (fun y ↦ stressResponse E₁ E₂ ε₁m ε₂m (deriv u y)) x = 0

/-- Definitional formula for `Papers.arxiv_2111_11648.IsQuasistaticEq`. -/
theorem isQuasistaticEq_def (E₁ E₂ ε₁m ε₂m : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    IsQuasistaticEq E₁ E₂ ε₁m ε₂m u x =
      (deriv (fun y ↦ stressResponse E₁ E₂ ε₁m ε₂m (deriv u y)) x = 0) := rfl

/-- Constant-stress predicate `σ̂(∂_x u(x)) = σ₀` at position `x`. -/
@[expose] def IsConstantStress (E₁ E₂ ε₁m ε₂m σ₀ : ℝ) (u : ℝ → ℝ) (x : ℝ) : Prop :=
  stressResponse E₁ E₂ ε₁m ε₂m (deriv u x) = σ₀

/-- Definitional formula for `Papers.arxiv_2111_11648.IsConstantStress`. -/
theorem isConstantStress_def (E₁ E₂ ε₁m ε₂m σ₀ : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    IsConstantStress E₁ E₂ ε₁m ε₂m σ₀ u x =
      (stressResponse E₁ E₂ ε₁m ε₂m (deriv u x) = σ₀) := rfl

/-- Any displacement profile whose derivative at `x` equals `σ₀ / E₁` or `σ₀ / E₂` yields
constant stress `σ₀` at `x` when `0 < E₁`, `0 < E₂`, `ε₁m < ε₂m`, and
`E₂ * ε₂m ≤ σ₀ ≤ E₁ * ε₁m`. -/
theorem isConstantStress_of_deriv_eq {E₁ E₂ ε₁m ε₂m σ₀ : ℝ} {u : ℝ → ℝ} {x : ℝ}
    (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (hε : ε₁m < ε₂m)
    (hσ₁ : E₂ * ε₂m ≤ σ₀) (hσ₂ : σ₀ ≤ E₁ * ε₁m)
    (hderiv : deriv u x = σ₀ / E₁ ∨ deriv u x = σ₀ / E₂) :
    IsConstantStress E₁ E₂ ε₁m ε₂m σ₀ u x := by
  rw [isConstantStress_def]
  exact stressResponse_eq_of_two_branch hE₁ hE₂ hε hσ₁ hσ₂ hderiv

/-- Any displacement profile whose spatial derivative everywhere lies in `{σ₀ / E₁, σ₀ / E₂}`
satisfies quasistatic momentum balance at every point `x` when `0 < E₁`, `0 < E₂`,
`ε₁m < ε₂m`, and `E₂ * ε₂m ≤ σ₀ ≤ E₁ * ε₁m`. -/
theorem isQuasistaticEq_of_forall_deriv_eq {E₁ E₂ ε₁m ε₂m σ₀ : ℝ} {u : ℝ → ℝ}
    (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (hε : ε₁m < ε₂m)
    (hσ₁ : E₂ * ε₂m ≤ σ₀) (hσ₂ : σ₀ ≤ E₁ * ε₁m)
    (hderiv : ∀ y, deriv u y = σ₀ / E₁ ∨ deriv u y = σ₀ / E₂) (x : ℝ) :
    IsQuasistaticEq E₁ E₂ ε₁m ε₂m u x := by
  rw [isQuasistaticEq_def]
  have hconst : (fun y ↦ stressResponse E₁ E₂ ε₁m ε₂m (deriv u y)) = fun _ ↦ σ₀ :=
    funext fun y ↦ stressResponse_eq_of_two_branch hE₁ hE₂ hε hσ₁ hσ₂ (hderiv y)
  rw [hconst, deriv_const]

/-- Continuous single-interface quasistatic displacement family with strain `σ₀ / E₁` for
`x < s` and strain `σ₀ / E₂` for `x ≥ s`. -/
@[expose] def qstaticDisp (E₁ E₂ σ₀ s x : ℝ) : ℝ :=
  if x < s then (σ₀ / E₁) * x else (σ₀ / E₁) * s + (σ₀ / E₂) * (x - s)

/-- Definitional formula for `Papers.arxiv_2111_11648.qstaticDisp`. -/
theorem qstaticDisp_def (E₁ E₂ σ₀ s x : ℝ) :
    qstaticDisp E₁ E₂ σ₀ s x =
      if x < s then (σ₀ / E₁) * x else (σ₀ / E₁) * s + (σ₀ / E₂) * (x - s) := rfl

/-- The single-interface quasistatic displacement `qstaticDisp E₁ E₂ σ₀ s` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_qstaticDisp (E₁ E₂ σ₀ s : ℝ) : Continuous (qstaticDisp E₁ E₂ σ₀ s) := by
  have heq : qstaticDisp E₁ E₂ σ₀ s =
      fun x ↦ if x ≤ s then (σ₀ / E₁) * x else (σ₀ / E₁) * s + (σ₀ / E₂) * (x - s) := by
    ext x
    rw [qstaticDisp_def]
    rcases lt_trichotomy x s with hlt | rfl | hgt
    · simp only [hlt, hlt.le, ↓reduceIte]
    · simp only [lt_irrefl, le_rfl, ↓reduceIte, sub_self, mul_zero, add_zero]
    · have h1 : ¬ x < s := not_lt.mpr hgt.le
      have h2 : ¬ x ≤ s := not_le.mpr hgt
      simp only [h1, h2, ↓reduceIte]
  rw [heq]
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
  intro x hx
  rw [hx]
  ring

/-- Derivative of `qstaticDisp E₁ E₂ σ₀ s` on the phase-1 side `x < s`. -/
theorem hasDerivAt_qstaticDisp_of_lt {E₁ E₂ σ₀ s x : ℝ} (hx : x < s) :
    HasDerivAt (qstaticDisp E₁ E₂ σ₀ s) (σ₀ / E₁) x := by
  have hev : qstaticDisp E₁ E₂ σ₀ s =ᶠ[𝓝 x] fun y ↦ (σ₀ / E₁) * y := by
    filter_upwards [Iio_mem_nhds hx] with y hy
    have hlt : y < s := hy
    simp only [qstaticDisp_def, hlt, ↓reduceIte]
  have hlin : HasDerivAt (fun y : ℝ ↦ (σ₀ / E₁) * y) (σ₀ / E₁) x := by
    simpa using (hasDerivAt_id x).const_mul (σ₀ / E₁)
  exact hlin.congr_of_eventuallyEq hev

/-- Derivative of `qstaticDisp E₁ E₂ σ₀ s` on the phase-2 side `s < x`. -/
theorem hasDerivAt_qstaticDisp_of_gt {E₁ E₂ σ₀ s x : ℝ} (hx : s < x) :
    HasDerivAt (qstaticDisp E₁ E₂ σ₀ s) (σ₀ / E₂) x := by
  have hev : qstaticDisp E₁ E₂ σ₀ s =ᶠ[𝓝 x]
      fun y ↦ (σ₀ / E₁) * s + (σ₀ / E₂) * (y - s) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    have hnot : ¬ y < s := not_lt.mpr (le_of_lt hy)
    simp only [qstaticDisp_def, hnot, ↓reduceIte]
  have hlin : HasDerivAt (fun y : ℝ ↦ (σ₀ / E₁) * s + (σ₀ / E₂) * (y - s)) (σ₀ / E₂) x := by
    have hsub : HasDerivAt (fun y : ℝ ↦ y - s) 1 x := by
      simpa using (hasDerivAt_id x).sub_const s
    simpa using (hsub.const_mul (σ₀ / E₂)).const_add ((σ₀ / E₁) * s)
  exact hlin.congr_of_eventuallyEq hev

/-- Left-hand derivative of `qstaticDisp E₁ E₂ σ₀ s` at the interface `s`. -/
theorem hasDerivWithinAt_qstaticDisp_left (E₁ E₂ σ₀ s : ℝ) :
    HasDerivWithinAt (qstaticDisp E₁ E₂ σ₀ s) (σ₀ / E₁) (Iic s) s := by
  have hlin : HasDerivWithinAt (fun y : ℝ ↦ (σ₀ / E₁) * y) (σ₀ / E₁) (Iic s) s := by
    simpa using ((hasDerivAt_id s).const_mul (σ₀ / E₁)).hasDerivWithinAt
  refine hlin.congr (fun y hy ↦ ?_) ?_
  · rw [qstaticDisp_def]
    rcases eq_or_lt_of_le hy with rfl | hlt
    · simp only [lt_irrefl, ↓reduceIte, sub_self, mul_zero, add_zero]
    · simp only [hlt, ↓reduceIte]
  · simp only [qstaticDisp_def, lt_irrefl, ↓reduceIte, sub_self, mul_zero, add_zero]

/-- Right-hand derivative of `qstaticDisp E₁ E₂ σ₀ s` at the interface `s`. -/
theorem hasDerivWithinAt_qstaticDisp_right (E₁ E₂ σ₀ s : ℝ) :
    HasDerivWithinAt (qstaticDisp E₁ E₂ σ₀ s) (σ₀ / E₂) (Ici s) s := by
  have hsub : HasDerivWithinAt (fun y : ℝ ↦ y - s) 1 (Ici s) s := by
    simpa using ((hasDerivAt_id s).sub_const s).hasDerivWithinAt
  have hlin : HasDerivWithinAt (fun y : ℝ ↦ (σ₀ / E₁) * s + (σ₀ / E₂) * (y - s))
      (σ₀ / E₂) (Ici s) s := by
    simpa using (hsub.const_mul (σ₀ / E₂)).const_add ((σ₀ / E₁) * s)
  refine hlin.congr (fun y hy ↦ ?_) ?_
  · have hnot : ¬ y < s := not_lt.mpr hy
    simp only [qstaticDisp_def, hnot, ↓reduceIte]
  · simp only [qstaticDisp_def, lt_irrefl, ↓reduceIte]

/-- Stress evaluation on the phase-1 side `x < s` of `qstaticDisp E₁ E₂ σ₀ s`. -/
theorem stressResponse_qstaticDisp_of_lt {E₁ E₂ ε₁m ε₂m σ₀ s x : ℝ}
    (hE₁ : 0 < E₁) (hσ₂ : σ₀ ≤ E₁ * ε₁m) (hx : x < s) :
    stressResponse E₁ E₂ ε₁m ε₂m (deriv (qstaticDisp E₁ E₂ σ₀ s) x) = σ₀ := by
  rw [(hasDerivAt_qstaticDisp_of_lt hx).deriv]
  have hle : σ₀ / E₁ ≤ ε₁m := (div_le_iff₀ hE₁).mpr (by linarith)
  rw [stressResponse_of_le hle]
  field_simp [hE₁.ne']

/-- Stress evaluation on the phase-2 side `s < x` of `qstaticDisp E₁ E₂ σ₀ s`. -/
theorem stressResponse_qstaticDisp_of_gt {E₁ E₂ ε₁m ε₂m σ₀ s x : ℝ}
    (hE₂ : 0 < E₂) (hε : ε₁m < ε₂m) (hσ₁ : E₂ * ε₂m ≤ σ₀) (hx : s < x) :
    stressResponse E₁ E₂ ε₁m ε₂m (deriv (qstaticDisp E₁ E₂ σ₀ s) x) = σ₀ := by
  rw [(hasDerivAt_qstaticDisp_of_gt hx).deriv]
  have hge : ε₂m ≤ σ₀ / E₂ := (le_div_iff₀ hE₂).mpr (by linarith)
  rw [stressResponse_of_ge hε hge]
  field_simp [hE₂.ne']

/-- Zero stress jump `σ(s⁺) - σ(s⁻) = 0` across the interface `s` of `qstaticDisp E₁ E₂ σ₀ s`. -/
theorem qstatic_jump_zero {E₁ E₂ ε₁m ε₂m σ₀ : ℝ}
    (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (hε : ε₁m < ε₂m)
    (hσ₁ : E₂ * ε₂m ≤ σ₀) (hσ₂ : σ₀ ≤ E₁ * ε₁m) (s : ℝ) :
    stressResponse E₁ E₂ ε₁m ε₂m (derivWithin (qstaticDisp E₁ E₂ σ₀ s) (Ici s) s) -
      stressResponse E₁ E₂ ε₁m ε₂m (derivWithin (qstaticDisp E₁ E₂ σ₀ s) (Iic s) s) = 0 := by
  have hR : derivWithin (qstaticDisp E₁ E₂ σ₀ s) (Ici s) s = σ₀ / E₂ :=
    (hasDerivWithinAt_qstaticDisp_right E₁ E₂ σ₀ s).derivWithin (uniqueDiffWithinAt_Ici s)
  have hL : derivWithin (qstaticDisp E₁ E₂ σ₀ s) (Iic s) s = σ₀ / E₁ :=
    (hasDerivWithinAt_qstaticDisp_left E₁ E₂ σ₀ s).derivWithin (uniqueDiffWithinAt_Iic s)
  rw [hR, hL]
  rw [stressResponse_eq_of_two_branch hE₁ hE₂ hε hσ₁ hσ₂ (Or.inr rfl),
    stressResponse_eq_of_two_branch hE₁ hE₂ hε hσ₁ hσ₂ (Or.inl rfl), sub_self]

/-- Quasistatic momentum balance holds away from the interface (`x ≠ s`) for
`qstaticDisp E₁ E₂ σ₀ s`. -/
theorem isQuasistaticEq_qstaticDisp_ne {E₁ E₂ ε₁m ε₂m σ₀ s x : ℝ}
    (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (hε : ε₁m < ε₂m)
    (hσ₁ : E₂ * ε₂m ≤ σ₀) (hσ₂ : σ₀ ≤ E₁ * ε₁m) (hx : x ≠ s) :
    IsQuasistaticEq E₁ E₂ ε₁m ε₂m (qstaticDisp E₁ E₂ σ₀ s) x := by
  rw [isQuasistaticEq_def]
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have hev : (fun y ↦ stressResponse E₁ E₂ ε₁m ε₂m (deriv (qstaticDisp E₁ E₂ σ₀ s) y)) =ᶠ[𝓝 x]
        fun _ ↦ σ₀ := by
      filter_upwards [Iio_mem_nhds hlt] with y hy
      exact stressResponse_qstaticDisp_of_lt hE₁ hσ₂ hy
    rw [hev.deriv_eq, deriv_const]
  · have hev : (fun y ↦ stressResponse E₁ E₂ ε₁m ε₂m (deriv (qstaticDisp E₁ E₂ σ₀ s) y)) =ᶠ[𝓝 x]
        fun _ ↦ σ₀ := by
      filter_upwards [Ioi_mem_nhds hgt] with y hy
      exact stressResponse_qstaticDisp_of_gt hE₂ hε hσ₁ hy
    rw [hev.deriv_eq, deriv_const]

/-- Quasistatic nonuniqueness: distinct interface locations `s₁ ≠ s₂` yield distinct displacement
profiles `qstaticDisp E₁ E₂ σ₀ s₁ ≠ qstaticDisp E₁ E₂ σ₀ s₂` whenever `σ₀ / E₁ ≠ σ₀ / E₂`. -/
theorem qstaticDisp_injective_in_interface {E₁ E₂ σ₀ : ℝ}
    (hslope : σ₀ / E₁ ≠ σ₀ / E₂) :
    Function.Injective (qstaticDisp E₁ E₂ σ₀) := by
  intro s₁ s₂ heq
  by_contra hne
  have hdiff_eval : ∀ a b : ℝ, a < b → qstaticDisp E₁ E₂ σ₀ a ≠ qstaticDisp E₁ E₂ σ₀ b := by
    intro a b hab hfun
    have hval := congrFun hfun b
    have hnot : ¬ b < a := not_lt.mpr hab.le
    simp only [qstaticDisp_def, hnot, lt_irrefl, ↓reduceIte, sub_self, mul_zero, add_zero] at hval
    have hmul : (σ₀ / E₁ - σ₀ / E₂) * (b - a) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h0 | h0
    · exact hslope (sub_eq_zero.mp h0)
    · linarith
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hdiff_eval s₁ s₂ hlt heq
  · exact hdiff_eval s₂ s₁ hgt heq.symm

private lemma qstaticDisp_benchmark_avg_strain_eq {σ₀ s L : ℝ} (hs : s ∈ Icc 0 L) :
    (qstaticDisp 5 1 σ₀ s L - qstaticDisp 5 1 σ₀ s 0) / L =
      ((σ₀ / 5) * s + σ₀ * (L - s)) / L := by
  have h0 : qstaticDisp 5 1 σ₀ s 0 = 0 := by
    rw [qstaticDisp_def]
    rcases eq_or_lt_of_le hs.1 with rfl | hpos
    · simp only [lt_irrefl, ↓reduceIte, mul_zero, sub_self, add_zero]
    · simp only [hpos, ↓reduceIte, mul_zero]
  have hLval : qstaticDisp 5 1 σ₀ s L = (σ₀ / 5) * s + σ₀ * (L - s) := by
    have hnot : ¬ L < s := not_lt.mpr hs.2
    simp only [qstaticDisp_def, hnot, ↓reduceIte, div_one]
  rw [h0, hLval, sub_zero]

/-- Benchmark load-control to average-strain range for `(E₁, E₂, ε₁m, ε₂m) = (5, 1, 1, 2)`:
for `0 < L`, `σ₀ ∈ [2, 5]`, and `s ∈ [0, L]`, the average strain lies in `[2 / 5, 5]`. -/
theorem qstaticDisp_benchmark_avg_strain_mem {σ₀ s L : ℝ}
    (hL : 0 < L) (hσ : σ₀ ∈ Icc 2 5) (hs : s ∈ Icc 0 L) :
    (qstaticDisp 5 1 σ₀ s L - qstaticDisp 5 1 σ₀ s 0) / L ∈ Icc (2 / 5 : ℝ) 5 := by
  rw [qstaticDisp_benchmark_avg_strain_eq hs]
  have hlow : (2 / 5 : ℝ) * L ≤ (σ₀ / 5) * s + σ₀ * (L - s) := by
    nlinarith [hs.1, hs.2, hσ.1]
  have hhigh : (σ₀ / 5) * s + σ₀ * (L - s) ≤ 5 * L := by
    nlinarith [hs.1, hs.2, hσ.2]
  exact ⟨(le_div_iff₀ hL).mpr hlow, (div_le_iff₀ hL).mpr hhigh⟩

/-- Benchmark displacement-control surjectivity for `(E₁, E₂, ε₁m, ε₂m) = (5, 1, 1, 2)`:
for `0 < L` and any target average strain `εbar ∈ [2 / 5, 5]`, there exist `σ₀ ∈ [2, 5]` and
`s ∈ [0, L]` realizing `εbar`. -/
theorem qstaticDisp_benchmark_avg_strain_surj {L εbar : ℝ}
    (hL : 0 < L) (hε : εbar ∈ Icc (2 / 5 : ℝ) 5) :
    ∃ σ₀ ∈ Icc 2 5, ∃ s ∈ Icc 0 L,
      (qstaticDisp 5 1 σ₀ s L - qstaticDisp 5 1 σ₀ s 0) / L = εbar := by
  rcases le_or_gt εbar 2 with hle | hgt
  · refine ⟨2, ⟨le_rfl, by norm_num⟩, (5 / 8 : ℝ) * (2 - εbar) * L, ⟨?_, ?_⟩, ?_⟩
    · nlinarith [hL, hle]
    · nlinarith [hL, hε.1]
    · have hs : (5 / 8 : ℝ) * (2 - εbar) * L ∈ Icc 0 L :=
        ⟨by nlinarith [hL, hle], by nlinarith [hL, hε.1]⟩
      rw [qstaticDisp_benchmark_avg_strain_eq hs]
      field_simp [hL.ne']
      ring
  · refine ⟨εbar, ⟨hgt.le, hε.2⟩, 0, ⟨le_rfl, hL.le⟩, ?_⟩
    rw [qstaticDisp_benchmark_avg_strain_eq ⟨le_rfl, hL.le⟩]
    field_simp [hL.ne']
    ring

/-! ### Dynamic balance, Rankine-Hugoniot jump, and chord construction -/

/-- Dynamic momentum balance `∂_x σ̂(∂_x u) = ρ ∂_{tt} u` at `(x, t)`. -/
@[expose] def IsDynamicElasticField (E₁ E₂ ε₁m ε₂m ρ : ℝ)
    (u : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  deriv (fun y ↦ stressResponse E₁ E₂ ε₁m ε₂m (deriv (fun z ↦ u z t) y)) x =
    ρ * deriv (fun τ ↦ deriv (fun r ↦ u x r) τ) t

/-- Definitional formula for `Papers.arxiv_2111_11648.IsDynamicElasticField`. -/
theorem isDynamicElasticField_def (E₁ E₂ ε₁m ε₂m ρ : ℝ)
    (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    IsDynamicElasticField E₁ E₂ ε₁m ε₂m ρ u x t =
      (deriv (fun y ↦ stressResponse E₁ E₂ ε₁m ε₂m (deriv (fun z ↦ u z t) y)) x =
        ρ * deriv (fun τ ↦ deriv (fun r ↦ u x r) τ) t) := rfl

/-- Non-vacuity witness for `IsDynamicElasticField`: the smooth phase-1 traveling wave
`u(x, t) = ε₁m * regHeaviside 1 (x - sonicSpeed E₁ ρ * t)` solves the dynamic elastic field
equation everywhere when `0 < E₁`, `0 < ρ`, and `0 < ε₁m`. -/
theorem isDynamicElasticField_travelingWave_regHeaviside {E₁ E₂ ε₁m ε₂m ρ : ℝ}
    (hE₁ : 0 < E₁) (hρ : 0 < ρ) (hεm_pos : 0 < ε₁m) (x t : ℝ) :
    IsDynamicElasticField E₁ E₂ ε₁m ε₂m ρ
      (fun y τ ↦ ε₁m * regHeaviside 1 (y - sonicSpeed E₁ ρ * τ)) x t := by
  let c : ℝ := sonicSpeed E₁ ρ
  let ψ : ℝ → ℝ := deriv (regHeaviside 1)
  have hψ_eq : ∀ z, ψ z = 2 * regHeaviside 1 z * (1 - regHeaviside 1 z) := by
    intro z
    simpa using deriv_regHeaviside_eq_mul 1 z
  have hψ_diff : Differentiable ℝ ψ := by
    have heq : ψ = fun z ↦ 2 * regHeaviside 1 z * (1 - regHeaviside 1 z) := funext hψ_eq
    rw [heq]
    have hH : Differentiable ℝ (regHeaviside 1) := fun z ↦
      (hasDerivAt_regHeaviside 1 z).differentiableAt
    exact (hH.const_mul 2).mul (differentiable_const 1 |>.sub hH)
  have hψ_le : ∀ z, ψ z ≤ 1 / 2 := by
    intro z
    rw [hψ_eq z]
    have hsq : 0 ≤ (2 * regHeaviside 1 z - 1) ^ 2 := sq_nonneg _
    linarith
  have hx_deriv : ∀ y τ,
      deriv (fun z ↦ ε₁m * regHeaviside 1 (z - c * τ)) y = ε₁m * ψ (y - c * τ) := by
    intro y τ
    have hlin : HasDerivAt (fun z : ℝ ↦ z - c * τ) 1 y := by
      simpa using (hasDerivAt_id y).sub_const (c * τ)
    have hcomp : HasDerivAt (fun z ↦ ε₁m * regHeaviside 1 (z - c * τ))
        (ε₁m * (deriv (regHeaviside 1) (y - c * τ) * 1)) y := by
      have hH : HasDerivAt (regHeaviside 1) (deriv (regHeaviside 1) (y - c * τ)) (y - c * τ) := by
        rw [deriv_regHeaviside]
        exact hasDerivAt_regHeaviside 1 (y - c * τ)
      exact (hH.comp y hlin).const_mul ε₁m
    simpa [ψ] using hcomp.deriv
  have hstress : ∀ y,
      stressResponse E₁ E₂ ε₁m ε₂m (deriv (fun z ↦ ε₁m * regHeaviside 1 (z - c * t)) y) =
        E₁ * ε₁m * ψ (y - c * t) := by
    intro y
    rw [hx_deriv y t]
    have hle : ε₁m * ψ (y - c * t) ≤ ε₁m := by nlinarith [hψ_le (y - c * t)]
    rw [stressResponse_of_le hle]
    ring
  have ht_deriv : ∀ τ,
      deriv (fun r ↦ ε₁m * regHeaviside 1 (x - c * r)) τ = (-c * ε₁m) * ψ (x - c * τ) := by
    intro τ
    have hlin : HasDerivAt (fun r : ℝ ↦ x - c * r) (-c) τ := by
      simpa using ((hasDerivAt_id τ).const_mul c).const_sub x
    have hH : HasDerivAt (regHeaviside 1) (deriv (regHeaviside 1) (x - c * τ)) (x - c * τ) := by
      rw [deriv_regHeaviside]
      exact hasDerivAt_regHeaviside 1 (x - c * τ)
    have hcomp : HasDerivAt (fun r ↦ ε₁m * regHeaviside 1 (x - c * r))
        (ε₁m * (deriv (regHeaviside 1) (x - c * τ) * -c)) τ := by
      simpa [Function.comp_def] using (hH.comp τ hlin).const_mul ε₁m
    rw [hcomp.deriv]
    dsimp only [ψ]
    ring
  have hLHS :
      deriv (fun y ↦ stressResponse E₁ E₂ ε₁m ε₂m
        (deriv (fun z ↦ ε₁m * regHeaviside 1 (z - c * t)) y)) x =
        E₁ * ε₁m * deriv ψ (x - c * t) := by
    rw [show (fun y ↦ stressResponse E₁ E₂ ε₁m ε₂m
        (deriv (fun z ↦ ε₁m * regHeaviside 1 (z - c * t)) y)) =
        fun y ↦ E₁ * ε₁m * ψ (y - c * t) from funext hstress]
    have hlin : HasDerivAt (fun y : ℝ ↦ y - c * t) 1 x := by
      simpa using (hasDerivAt_id x).sub_const (c * t)
    have hcomp := ((hψ_diff (x - c * t)).hasDerivAt.comp x hlin).const_mul (E₁ * ε₁m)
    simpa using hcomp.deriv
  have hRHS :
      deriv (fun τ ↦ deriv (fun r ↦ ε₁m * regHeaviside 1 (x - c * r)) τ) t =
        c ^ 2 * ε₁m * deriv ψ (x - c * t) := by
    rw [show (fun τ ↦ deriv (fun r ↦ ε₁m * regHeaviside 1 (x - c * r)) τ) =
        fun τ ↦ (-c * ε₁m) * ψ (x - c * τ) from funext ht_deriv]
    have hlin : HasDerivAt (fun τ : ℝ ↦ x - c * τ) (-c) t := by
      simpa using ((hasDerivAt_id t).const_mul c).const_sub x
    have hcomp : HasDerivAt (fun τ ↦ (-c * ε₁m) * ψ (x - c * τ))
        ((-c * ε₁m) * (deriv ψ (x - c * t) * -c)) t := by
      simpa [Function.comp_def] using
        ((hψ_diff (x - c * t)).hasDerivAt.comp t hlin).const_mul (-c * ε₁m)
    rw [hcomp.deriv]
    ring
  rw [isDynamicElasticField_def, hLHS, hRHS]
  have hc_sq : c ^ 2 = E₁ / ρ := sonicSpeed_sq hE₁.le hρ
  rw [hc_sq]
  field_simp [hρ.ne']

/-- Rankine-Hugoniot dynamic jump condition `σ̂(εp) - σ̂(εm) = ρ sdot² (εp - εm)` across a
sharp interface moving with velocity `sdot`. -/
@[expose] def IsRankineHugoniotJump (E₁ E₂ ε₁m ε₂m ρ sdot εm εp : ℝ) : Prop :=
  stressResponse E₁ E₂ ε₁m ε₂m εp - stressResponse E₁ E₂ ε₁m ε₂m εm =
    ρ * sdot ^ 2 * (εp - εm)

/-- Definitional formula for `Papers.arxiv_2111_11648.IsRankineHugoniotJump`. -/
theorem isRankineHugoniotJump_def (E₁ E₂ ε₁m ε₂m ρ sdot εm εp : ℝ) :
    IsRankineHugoniotJump E₁ E₂ ε₁m ε₂m ρ sdot εm εp =
      (stressResponse E₁ E₂ ε₁m ε₂m εp - stressResponse E₁ E₂ ε₁m ε₂m εm =
        ρ * sdot ^ 2 * (εp - εm)) := rfl

/-- Erratum verification: the interval `1 < M₂ ≤ 1` is empty. -/
theorem not_exists_mach_gt_one_le_one : ¬ ∃ M₂ : ℝ, 1 < M₂ ∧ M₂ ≤ 1 := by
  rintro ⟨M₂, h1, h2⟩
  linarith

/-- Nonemptiness of the intended subsonic Mach-number range `-1 < M₂ ≤ 1`. -/
theorem exists_mach_subsonic_range : ∃ M₂ : ℝ, -1 < M₂ ∧ M₂ ≤ 1 :=
  ⟨0, by norm_num, by norm_num⟩

/-- Classical interface driving force
`f = (W(εp) - W(εm)) - ((σ̂(εp) + σ̂(εm)) / 2) * (εp - εm)`. -/
@[expose] def classicalDrivingForce (E₁ E₂ ε₁m ε₂m εm εp : ℝ) : ℝ :=
  (strainEnergy E₁ E₂ ε₁m ε₂m εp - strainEnergy E₁ E₂ ε₁m ε₂m εm) -
    ((stressResponse E₁ E₂ ε₁m ε₂m εp + stressResponse E₁ E₂ ε₁m ε₂m εm) / 2) * (εp - εm)

/-- Definitional formula for `Papers.arxiv_2111_11648.classicalDrivingForce`. -/
theorem classicalDrivingForce_def (E₁ E₂ ε₁m ε₂m εm εp : ℝ) :
    classicalDrivingForce E₁ E₂ ε₁m ε₂m εm εp =
      (strainEnergy E₁ E₂ ε₁m ε₂m εp - strainEnergy E₁ E₂ ε₁m ε₂m εm) -
        ((stressResponse E₁ E₂ ε₁m ε₂m εp + stressResponse E₁ E₂ ε₁m ε₂m εm) / 2) *
          (εp - εm) := rfl

/-- Closed-form two-phase classical driving force for `εm ≤ ε₁m < ε₂m ≤ εp`. -/
theorem classicalDrivingForce_two_phase {E₁ E₂ ε₁m ε₂m εm εp : ℝ}
    (hε : ε₁m < ε₂m) (hm : εm ≤ ε₁m) (hp : ε₂m ≤ εp) :
    classicalDrivingForce E₁ E₂ ε₁m ε₂m εm εp =
      ((E₁ - E₂) * (ε₁m * ε₂m - εm * εp)) / 2 := by
  rw [classicalDrivingForce_def,
    strainEnergy_of_ge hε hp, strainEnergy_of_le hm,
    stressResponse_of_ge hε hp, stressResponse_of_le hm,
    deltaPsi_eq hε.ne]
  ring

private lemma classicalDrivingForce_pos_of_neg_left_strain {E₁ E₂ ε₁m ε₂m εm εp : ℝ}
    (hE : E₂ < E₁) (hεm_pos : 0 < ε₁m) (hε : ε₁m < ε₂m)
    (hm : εm ≤ ε₁m) (hp : ε₂m ≤ εp) (hεm_neg : εm < 0) :
    0 < classicalDrivingForce E₁ E₂ ε₁m ε₂m εm εp := by
  rw [classicalDrivingForce_two_phase hε hm hp]
  have hεp_pos : 0 < εp := hεm_pos.trans (hε.trans_le hp)
  have hprod1 : 0 < ε₁m * ε₂m := mul_pos hεm_pos (hεm_pos.trans hε)
  have hprod2 : εm * εp < 0 := mul_neg_of_neg_of_pos hεm_neg hεp_pos
  exact div_pos (mul_pos (sub_pos.mpr hE) (sub_pos.mpr (hprod2.trans hprod1))) two_pos

/-- Strictly positive strain jump `εm < εp` across a phase-1 to phase-2 interface
`εm ≤ ε₁m < ε₂m ≤ εp`. -/
theorem strain_lt_of_two_phase {ε₁m ε₂m εm εp : ℝ}
    (hε : ε₁m < ε₂m) (hm : εm ≤ ε₁m) (hp : ε₂m ≤ εp) :
    εm < εp :=
  hm.trans_lt (hε.trans_le hp)

/-- Linear chord identity `(ρ * sdot ^ 2 - E₂) * εp = (ρ * sdot ^ 2 - E₁) * εm` for a
two-phase Rankine-Hugoniot jump `εm ≤ ε₁m < ε₂m ≤ εp`. -/
theorem chord_relation_linear {E₁ E₂ ε₁m ε₂m ρ sdot εm εp : ℝ}
    (hε : ε₁m < ε₂m) (hm : εm ≤ ε₁m) (hp : ε₂m ≤ εp)
    (hRH : IsRankineHugoniotJump E₁ E₂ ε₁m ε₂m ρ sdot εm εp) :
    (ρ * sdot ^ 2 - E₂) * εp = (ρ * sdot ^ 2 - E₁) * εm := by
  rw [isRankineHugoniotJump_def, stressResponse_of_ge hε hp, stressResponse_of_le hm] at hRH
  linarith

/-- Squared interface velocity formula `sdot ^ 2 = (E₂ * εp - E₁ * εm) / (ρ * (εp - εm))`
for a two-phase Rankine-Hugoniot jump with `0 < ρ`. -/
theorem rankineHugoniot_speed_sq {E₁ E₂ ε₁m ε₂m ρ sdot εm εp : ℝ}
    (hρ : 0 < ρ) (hε : ε₁m < ε₂m) (hm : εm ≤ ε₁m) (hp : ε₂m ≤ εp)
    (hRH : IsRankineHugoniotJump E₁ E₂ ε₁m ε₂m ρ sdot εm εp) :
    sdot ^ 2 = (E₂ * εp - E₁ * εm) / (ρ * (εp - εm)) := by
  rw [isRankineHugoniotJump_def, stressResponse_of_ge hε hp, stressResponse_of_le hm] at hRH
  have hjump : εp - εm ≠ 0 := sub_ne_zero.mpr (strain_lt_of_two_phase hε hm hp).ne'
  rw [eq_div_iff (mul_ne_zero hρ.ne' hjump)]
  linarith

/-- Uniqueness of the nonnegative interface speed `0 ≤ sdot` solving the two-phase
Rankine-Hugoniot jump condition for fixed end strains `εm ≤ ε₁m < ε₂m ≤ εp`. -/
theorem rankineHugoniot_speed_unique_of_nonneg {E₁ E₂ ε₁m ε₂m ρ sdot₁ sdot₂ εm εp : ℝ}
    (hρ : 0 < ρ) (hε : ε₁m < ε₂m) (hm : εm ≤ ε₁m) (hp : ε₂m ≤ εp)
    (hs₁ : 0 ≤ sdot₁) (hs₂ : 0 ≤ sdot₂)
    (hRH₁ : IsRankineHugoniotJump E₁ E₂ ε₁m ε₂m ρ sdot₁ εm εp)
    (hRH₂ : IsRankineHugoniotJump E₁ E₂ ε₁m ε₂m ρ sdot₂ εm εp) :
    sdot₁ = sdot₂ := by
  have hsq : sdot₁ ^ 2 = sdot₂ ^ 2 := by
    rw [rankineHugoniot_speed_sq hρ hε hm hp hRH₁, rankineHugoniot_speed_sq hρ hε hm hp hRH₂]
  nlinarith

/-- Any chord connecting phase 1 (`εm ≤ ε₁m`) and phase 2 (`ε₂m ≤ εp`) with `E₂ < E₁` and
`0 < ε₁m < ε₂m` has slope strictly below `E₁`: `ρ * sdot ^ 2 < E₁`. -/
theorem chord_slope_lt_E₁ {E₁ E₂ ε₁m ε₂m ρ sdot εm εp : ℝ}
    (hE : E₂ < E₁) (hεm_pos : 0 < ε₁m) (hε : ε₁m < ε₂m)
    (hm : εm ≤ ε₁m) (hp : ε₂m ≤ εp)
    (hRH : IsRankineHugoniotJump E₁ E₂ ε₁m ε₂m ρ sdot εm εp) :
    ρ * sdot ^ 2 < E₁ := by
  rw [isRankineHugoniotJump_def, stressResponse_of_ge hε hp, stressResponse_of_le hm] at hRH
  have hjump : 0 < εp - εm := sub_pos.mpr (strain_lt_of_two_phase hε hm hp)
  have hεp_pos : 0 < εp := hεm_pos.trans (hε.trans_le hp)
  have hid : (E₁ - ρ * sdot ^ 2) * (εp - εm) = (E₁ - E₂) * εp := by linarith
  have hprod : 0 < (E₁ - ρ * sdot ^ 2) * (εp - εm) := by
    rw [hid]
    exact mul_pos (sub_pos.mpr hE) hεp_pos
  have hdiff : 0 < E₁ - ρ * sdot ^ 2 := (mul_pos_iff_of_pos_right hjump).mp hprod
  linarith

/-- Every two-phase Rankine-Hugoniot interface speed satisfies `|sdot| < c₁ = sonicSpeed E₁ ρ`. -/
theorem abs_speed_lt_sonicSpeed_one {E₁ E₂ ε₁m ε₂m ρ sdot εm εp : ℝ}
    (hE : E₂ < E₁) (hE₂ : 0 < E₂) (hρ : 0 < ρ)
    (hεm_pos : 0 < ε₁m) (hε : ε₁m < ε₂m) (hm : εm ≤ ε₁m) (hp : ε₂m ≤ εp)
    (hRH : IsRankineHugoniotJump E₁ E₂ ε₁m ε₂m ρ sdot εm εp) :
    |sdot| < sonicSpeed E₁ ρ := by
  have hslope : ρ * sdot ^ 2 < E₁ := chord_slope_lt_E₁ hE hεm_pos hε hm hp hRH
  have hE₁ : 0 < E₁ := hE₂.trans hE
  have hsq : sdot ^ 2 < sonicSpeed E₁ ρ ^ 2 := by
    rw [sonicSpeed_sq hE₁.le hρ, lt_div_iff₀ hρ]
    linarith
  exact abs_lt.mpr ((sq_lt_sonicSpeed_sq_iff E₁ ρ sdot).mp hsq)

/-- Every two-phase Rankine-Hugoniot interface velocity satisfies `sdot < c₁ = sonicSpeed E₁ ρ`. -/
theorem speed_lt_sonicSpeed_one {E₁ E₂ ε₁m ε₂m ρ sdot εm εp : ℝ}
    (hE : E₂ < E₁) (hE₂ : 0 < E₂) (hρ : 0 < ρ)
    (hεm_pos : 0 < ε₁m) (hε : ε₁m < ε₂m) (hm : εm ≤ ε₁m) (hp : ε₂m ≤ εp)
    (hRH : IsRankineHugoniotJump E₁ E₂ ε₁m ε₂m ρ sdot εm εp) :
    sdot < sonicSpeed E₁ ρ :=
  (abs_lt.mp (abs_speed_lt_sonicSpeed_one hE hE₂ hρ hεm_pos hε hm hp hRH)).2

/-- A two-phase Rankine-Hugoniot interface is supersonic with respect to phase 2
(`sonicSpeed E₂ ρ < |sdot|`) if and only if the left strain is negative (`εm < 0`). -/
theorem supersonic_iff_neg_left_strain {E₁ E₂ ε₁m ε₂m ρ sdot εm εp : ℝ}
    (hE : E₂ < E₁) (hE₂ : 0 < E₂) (hρ : 0 < ρ)
    (hεm_pos : 0 < ε₁m) (hε : ε₁m < ε₂m) (hm : εm ≤ ε₁m) (hp : ε₂m ≤ εp)
    (hRH : IsRankineHugoniotJump E₁ E₂ ε₁m ε₂m ρ sdot εm εp) :
    sonicSpeed E₂ ρ < |sdot| ↔ εm < 0 := by
  have hslope : ρ * sdot ^ 2 < E₁ := chord_slope_lt_E₁ hE hεm_pos hε hm hp hRH
  have hlin : (ρ * sdot ^ 2 - E₂) * εp = (ρ * sdot ^ 2 - E₁) * εm :=
    chord_relation_linear hε hm hp hRH
  have hεp_pos : 0 < εp := hεm_pos.trans (hε.trans_le hp)
  have hc₂_nonneg : 0 ≤ sonicSpeed E₂ ρ := Real.sqrt_nonneg _
  have h1 : sonicSpeed E₂ ρ < |sdot| ↔ E₂ < ρ * sdot ^ 2 := by
    rw [← sq_lt_sq₀ hc₂_nonneg (abs_nonneg sdot), sonicSpeed_sq hE₂.le hρ, sq_abs,
      div_lt_iff₀ hρ]
    constructor <;> intro h <;> linarith
  have h2 : E₂ < ρ * sdot ^ 2 ↔ 0 < (ρ * sdot ^ 2 - E₂) * εp := by
    rw [mul_pos_iff_of_pos_right hεp_pos]
    constructor <;> intro h <;> linarith
  have h3 : 0 < (ρ * sdot ^ 2 - E₁) * εm ↔ εm < 0 := by
    have hneg : ρ * sdot ^ 2 - E₁ < 0 := sub_neg.mpr hslope
    exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_pos_of_neg_of_neg hneg h⟩
  rw [h1, h2, hlin, h3]

/-- In the supersonic regime (`sonicSpeed E₂ ρ < |sdot|`), the Rankine-Hugoniot chord
uniquely expresses the right strain `εp` in terms of `εm` and `sdot`. -/
theorem chord_strain_right_eq {E₁ E₂ ε₁m ε₂m ρ sdot εm εp : ℝ}
    (hE₂ : 0 < E₂) (hρ : 0 < ρ) (hε : ε₁m < ε₂m) (hm : εm ≤ ε₁m) (hp : ε₂m ≤ εp)
    (hRH : IsRankineHugoniotJump E₁ E₂ ε₁m ε₂m ρ sdot εm εp)
    (hsup : sonicSpeed E₂ ρ < |sdot|) :
    εp = ((ρ * sdot ^ 2 - E₁) / (ρ * sdot ^ 2 - E₂)) * εm := by
  have hc₂_nonneg : 0 ≤ sonicSpeed E₂ ρ := Real.sqrt_nonneg _
  have hsq : E₂ / ρ < sdot ^ 2 := by
    rw [← sonicSpeed_sq hE₂.le hρ, ← sq_abs sdot]
    exact (sq_lt_sq₀ hc₂_nonneg (abs_nonneg sdot)).mpr hsup
  have hden : ρ * sdot ^ 2 - E₂ ≠ 0 := by
    have hlt : E₂ < ρ * sdot ^ 2 := by
      rw [div_lt_iff₀ hρ] at hsq
      linarith
    linarith
  have hlin := chord_relation_linear hε hm hp hRH
  rw [div_mul_eq_mul_div, eq_div_iff hden]
  linarith

/-- Thermodynamic exclusion of negative supersonic interfaces (`M₂ < -1`): any two-phase
Rankine-Hugoniot jump with `machNumber E₂ ρ sdot < -1` has strictly positive driving force
`f > 0` and strictly negative dissipation `f * sdot < 0`. -/
theorem thermodynamic_exclusion_neg_supersonic {E₁ E₂ ε₁m ε₂m ρ sdot εm εp : ℝ}
    (hE : E₂ < E₁) (hE₂ : 0 < E₂) (hρ : 0 < ρ)
    (hεm_pos : 0 < ε₁m) (hε : ε₁m < ε₂m) (hm : εm ≤ ε₁m) (hp : ε₂m ≤ εp)
    (hRH : IsRankineHugoniotJump E₁ E₂ ε₁m ε₂m ρ sdot εm εp)
    (hM : machNumber E₂ ρ sdot < -1) :
    0 < classicalDrivingForce E₁ E₂ ε₁m ε₂m εm εp ∧
      classicalDrivingForce E₁ E₂ ε₁m ε₂m εm εp * sdot < 0 := by
  have hc₂ : 0 < sonicSpeed E₂ ρ := sonicSpeed_pos hE₂ hρ
  rw [machNumber_def, div_lt_iff₀ hc₂] at hM
  have hsdot_neg : sdot < 0 := by linarith
  have hsup : sonicSpeed E₂ ρ < |sdot| := by
    rw [abs_of_neg hsdot_neg]
    linarith
  have hεm_neg : εm < 0 :=
    (supersonic_iff_neg_left_strain hE hE₂ hρ hεm_pos hε hm hp hRH).mp hsup
  have hf := classicalDrivingForce_pos_of_neg_left_strain hE hεm_pos hε hm hp hεm_neg
  exact ⟨hf, mul_neg_of_pos_of_neg hf hsdot_neg⟩

/-- Forward supersonic two-phase Rankine-Hugoniot interfaces (`1 < machNumber E₂ ρ sdot`)
satisfy `IsSupersonicSpeed E₁ E₂ ρ sdot`, `0 < classicalDrivingForce`, and strictly positive
dissipation `0 < f * sdot`. -/
theorem supersonic_dissipation_pos {E₁ E₂ ε₁m ε₂m ρ sdot εm εp : ℝ}
    (hE : E₂ < E₁) (hE₂ : 0 < E₂) (hρ : 0 < ρ)
    (hεm_pos : 0 < ε₁m) (hε : ε₁m < ε₂m) (hm : εm ≤ ε₁m) (hp : ε₂m ≤ εp)
    (hRH : IsRankineHugoniotJump E₁ E₂ ε₁m ε₂m ρ sdot εm εp)
    (hM : 1 < machNumber E₂ ρ sdot) :
    IsSupersonicSpeed E₁ E₂ ρ sdot ∧
      0 < classicalDrivingForce E₁ E₂ ε₁m ε₂m εm εp ∧
      0 < classicalDrivingForce E₁ E₂ ε₁m ε₂m εm εp * sdot := by
  have hc₂ : 0 < sonicSpeed E₂ ρ := sonicSpeed_pos hE₂ hρ
  rw [machNumber_def, one_lt_div hc₂] at hM
  have hsdot_pos : 0 < sdot := hc₂.trans hM
  have hsup : sonicSpeed E₂ ρ < |sdot| := by rwa [abs_of_pos hsdot_pos]
  have hεm_neg : εm < 0 :=
    (supersonic_iff_neg_left_strain hE hE₂ hρ hεm_pos hε hm hp hRH).mp hsup
  have hf := classicalDrivingForce_pos_of_neg_left_strain hE hεm_pos hε hm hp hεm_neg
  have hlt1 : sdot < sonicSpeed E₁ ρ :=
    speed_lt_sonicSpeed_one hE hE₂ hρ hεm_pos hε hm hp hRH
  exact ⟨⟨hM, hlt1⟩, hf, mul_pos hf hsdot_pos⟩

/-! ### Benchmark supersonic and subsonic chord witnesses -/

/-- Concrete supersonic Rankine-Hugoniot jump witness at `(E₁, E₂, ε₁m, ε₂m, ρ) = (5, 1, 1, 2, 1)`
with `sdot = 2`, `εm = -9`, and `εp = 3`. -/
theorem isRankineHugoniotJump_supersonic_benchmark :
    IsRankineHugoniotJump 5 1 1 2 1 2 (-9) 3 := by
  rw [isRankineHugoniotJump_def, stressResponse_of_gt (by norm_num) (by norm_num),
    stressResponse_of_le (by norm_num)]
  norm_num

/-- Concrete benchmark speed `sdot = 2` is supersonic (`IsSupersonicSpeed 5 1 1 2`). -/
theorem isSupersonicSpeed_benchmark : IsSupersonicSpeed 5 1 1 2 := by
  rw [isSupersonicSpeed_iff_sq (by norm_num) (by norm_num) one_pos (by norm_num)]
  norm_num

/-- Concrete benchmark supersonic driving force and positive dissipation `f * sdot = 116 > 0`. -/
theorem dissipation_supersonic_benchmark :
    classicalDrivingForce 5 1 1 2 (-9) 3 = 58 ∧
      0 < classicalDrivingForce 5 1 1 2 (-9) 3 * 2 := by
  rw [classicalDrivingForce_two_phase (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- Concrete negative-supersonic witness (`sdot = -2`, `εm = -9`, `εp = 3`): Rankine-Hugoniot
balance holds with `M₂ = -2 < -1`, yielding negative dissipation `f * sdot < 0`. -/
theorem dissipation_neg_supersonic_benchmark :
    IsRankineHugoniotJump 5 1 1 2 1 (-2) (-9) 3 ∧
      machNumber 1 1 (-2) < -1 ∧
      classicalDrivingForce 5 1 1 2 (-9) 3 * (-2) < 0 := by
  have hRH : IsRankineHugoniotJump 5 1 1 2 1 (-2) (-9) 3 := by
    rw [isRankineHugoniotJump_def, stressResponse_of_gt (by norm_num) (by norm_num),
      stressResponse_of_le (by norm_num)]
    norm_num
  have hM : machNumber 1 1 (-2) < -1 := by
    rw [machNumber_def, sonicSpeed_phase2_benchmark]
    norm_num
  have hneg := (thermodynamic_exclusion_neg_supersonic (by norm_num) one_pos one_pos
    one_pos (by norm_num) (by norm_num) (by norm_num) hRH hM).2
  exact ⟨hRH, hM, hneg⟩

/-- Concrete subsonic Rankine-Hugoniot witnesses with positive dissipation in both propagation
directions (`sdot = 1 / 2 > 0` and `sdot = -1 / 2 < 0`). -/
theorem dissipation_subsonic_benchmark :
    (IsRankineHugoniotJump 5 1 1 2 1 (1 / 2) (1 / 2) (19 / 6) ∧
      IsSubsonicSpeed 1 1 (1 / 2) ∧
      0 < classicalDrivingForce 5 1 1 2 (1 / 2) (19 / 6) * (1 / 2)) ∧
    (IsRankineHugoniotJump 5 1 1 2 1 (-1 / 2) (3 / 5) (19 / 5) ∧
      IsSubsonicSpeed 1 1 (-1 / 2) ∧
      0 < classicalDrivingForce 5 1 1 2 (3 / 5) (19 / 5) * (-1 / 2)) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [isRankineHugoniotJump_def, stressResponse_of_gt (by norm_num) (by norm_num),
      stressResponse_of_le (by norm_num)]
    norm_num
  · rw [isSubsonicSpeed_iff_sq (by norm_num) one_pos]
    norm_num
  · rw [classicalDrivingForce_two_phase (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · rw [isRankineHugoniotJump_def, stressResponse_of_gt (by norm_num) (by norm_num),
      stressResponse_of_le (by norm_num)]
    norm_num
  · rw [isSubsonicSpeed_iff_sq (by norm_num) one_pos]
    norm_num
  · rw [classicalDrivingForce_two_phase (by norm_num) (by norm_num) (by norm_num)]
    norm_num

end Papers.arxiv_2111_11648
