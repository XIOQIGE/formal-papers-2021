module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael K.-H. Kiessling, Eric Ling, A.
   Shadi Tahvildar-Zadeh, "On the discrete Dirac spectrum of a point electron in the
   zero-gravity Kerr–Newman spacetime", arXiv:2112.00073, https://arxiv.org/abs/2112.00073, DOI:
   https://doi.org/10.1063/5.0084471. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2112_00073.DiracBoundStates
public import Papers.arxiv_2112_00073.NullclineCriteria

import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Nullclines and Equilibria of the `Ω`-Cylinder Dynamical System

This module formalizes Section 3.5 (through Proposition 3.18) of Kiessling, Ling, and
Tahvildar-Zadeh (2022), `arXiv:2112.00073`:

1. **`Ω`-cylinder vector field `omegaFlow` (`V_Ω`)**: regularity (`omegaFlow_isCylinderReg`),
   rightward horizontal flow (`omegaFlow_hasRightwardFlow`), base flow `xiOfTau`
   (`xiOfTau_isBaseFlow`), and parameter monotonicity (`omegaFlow_isMonotoneInParam`).
2. **Boundary equilibria `nMinusOm`, `sMinusOm`, `sPlusOm`, `nPlusOm`**: verification of
   assumptions `(b)`–`(c)` (`omegaFlow_hasCylinderEquilibria`) and Proposition 3.16
   (`prop_equi_points_for_om_Ioo`, `prop_equi_points_for_om_one`,
   `prop_equi_points_for_om_one_mem`).
3. **Nullcline cardinality bound and assumption `(e)`**: Lemma 3.17 proving `(𝒜 ∪ ℬ).ncard ≤ 64`
   and finiteness for all `E ∈ (0, 1]` (`omegaFlow_nullclineHoriz_union_vert_ncard_le`,
   `omegaFlow_nullclineHoriz_union_vert_finite_Ioc`,
   `omegaFlow_nullclineHoriz_union_vert_finite`), yielding `omegaFlow_isHeteroclinic`.
4. **Right-boundary negativity at `E = 1`**: Proposition 3.18 (`omega_nhd_pi_half_neg_at_one`),
   showing `g_1(ξ, Ω) < 0` on `(π/2 - ε, π/2) × ℝ` for small `ε > 0`.

## Main declarations

* `omegaFlow`, `omegaFlow_isCylinderReg`, `omegaFlow_hasRightwardFlow`, `xiOfTau_isBaseFlow`,
  `omegaFlow_isMonotoneInParam`.
* `nMinusOm`, `sMinusOm`, `sPlusOm`, `nPlusOm`, `omegaFlow_hasCylinderEquilibria`.
* `prop_equi_points_for_om_Ioo`, `prop_equi_points_for_om_one`,
  `prop_equi_points_for_om_one_mem`, `omegaFlow_nullclineHoriz_union_vert_ncard_le`,
  `omegaFlow_nullclineHoriz_union_vert_finite_Ioc`,
  `omegaFlow_nullclineHoriz_union_vert_finite`, `omegaFlow_isHeteroclinic`,
  `omega_nhd_pi_half_neg_at_one`.

## Source correspondence

* `Draft3.tex` (`arXiv:2112.00073`), Section 3.5:
  eq. `(2.29)` (`\label{dynsysOm}`), Proposition `\label{equi points for Om prop}` (Prop. 3.16),
  Lemma `\label{resultant lem}` (Lem. 3.17), and Proposition `\label{monotone prop}` (Prop. 3.18).
-/

@[expose] public section

open Filter Polynomial Real Set Topology

namespace Papers.arxiv_2112_00073

noncomputable section

/-! ### 1. `Ω`-Cylinder Vector Field and Basic Flow Properties -/

/-- The `Ω`-cylinder vector field `V_Ω` on `[-π/2, π/2] × S¹` parameterized by energy
`E ∈ (0, 1)` for fixed `(a, γ, κ, λ)`. -/
def omegaFlow (a γ κ lam : ℝ) : CylinderVectorField where
  xMinus := -(Real.pi / 2)
  xPlus := Real.pi / 2
  f := fun ξ ↦ Real.cos ξ ^ 2
  g := fun E ξ Ω ↦ omegaFieldRHS a γ κ lam E ξ Ω
  I := Set.Ioo 0 1

lemma omegaFlow_def (a γ κ lam : ℝ) :
    omegaFlow a γ κ lam =
      { xMinus := -(Real.pi / 2)
        xPlus := Real.pi / 2
        f := fun ξ ↦ Real.cos ξ ^ 2
        g := fun E ξ Ω ↦ omegaFieldRHS a γ κ lam E ξ Ω
        I := Set.Ioo 0 1 } := rfl

private lemma omegaFieldRHS_eq (a γ κ lam E ξ Ω : ℝ) :
    omegaFieldRHS a γ κ lam E ξ Ω =
      2 * a * Real.sin ξ * Real.cos Ω + 2 * lam * Real.cos ξ * Real.sin Ω +
        2 * γ * Real.sin ξ * Real.cos ξ + 2 * κ * Real.cos ξ ^ 2 - 2 * a * E := rfl

private lemma hasDerivAt_omegaFieldRHS_y (a γ κ lam E ξ Ω : ℝ) :
    HasDerivAt (omegaFieldRHS a γ κ lam E ξ)
      (-2 * a * Real.sin ξ * Real.sin Ω + 2 * lam * Real.cos ξ * Real.cos Ω) Ω := by
  have h1 : HasDerivAt (fun w ↦ 2 * a * Real.sin ξ * Real.cos w)
      (2 * a * Real.sin ξ * (-Real.sin Ω)) Ω :=
    (Real.hasDerivAt_cos Ω).const_mul _
  have h2 : HasDerivAt (fun w ↦ 2 * lam * Real.cos ξ * Real.sin w)
      (2 * lam * Real.cos ξ * Real.cos Ω) Ω :=
    (Real.hasDerivAt_sin Ω).const_mul _
  have h3 : HasDerivAt (fun _ : ℝ ↦ 2 * γ * Real.sin ξ * Real.cos ξ +
      2 * κ * Real.cos ξ ^ 2 - 2 * a * E) 0 Ω :=
    hasDerivAt_const Ω _
  have hsum : HasDerivAt
      ((fun w ↦ 2 * a * Real.sin ξ * Real.cos w) +
        (fun w ↦ 2 * lam * Real.cos ξ * Real.sin w) +
        fun _ : ℝ ↦ 2 * γ * Real.sin ξ * Real.cos ξ + 2 * κ * Real.cos ξ ^ 2 - 2 * a * E)
      (-2 * a * Real.sin ξ * Real.sin Ω + 2 * lam * Real.cos ξ * Real.cos Ω) Ω :=
    ((h1.add h2).add h3).congr_deriv (by ring)
  exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by
    simp only [Pi.add_apply, omegaFieldRHS_eq]; ring)

private lemma deriv_omegaFieldRHS_y (a γ κ lam E ξ Ω : ℝ) :
    deriv (omegaFieldRHS a γ κ lam E ξ) Ω =
      -2 * a * Real.sin ξ * Real.sin Ω + 2 * lam * Real.cos ξ * Real.cos Ω :=
  (hasDerivAt_omegaFieldRHS_y a γ κ lam E ξ Ω).deriv

private lemma hasDerivAt_omegaFieldRHS_x (a γ κ lam E ξ Ω : ℝ) :
    HasDerivAt (fun x ↦ omegaFieldRHS a γ κ lam E x Ω)
      (2 * a * Real.cos ξ * Real.cos Ω - 2 * lam * Real.sin ξ * Real.sin Ω +
        2 * γ * (Real.cos ξ ^ 2 - Real.sin ξ ^ 2) - 4 * κ * Real.sin ξ * Real.cos ξ) ξ := by
  have h1 : HasDerivAt (fun x ↦ 2 * a * Real.sin x * Real.cos Ω)
      (2 * a * Real.cos ξ * Real.cos Ω) ξ := by
    simpa [mul_assoc] using ((Real.hasDerivAt_sin ξ).const_mul (2 * a)).mul_const (Real.cos Ω)
  have h2 : HasDerivAt (fun x ↦ 2 * lam * Real.cos x * Real.sin Ω)
      (2 * lam * (-Real.sin ξ) * Real.sin Ω) ξ := by
    simpa [mul_assoc] using ((Real.hasDerivAt_cos ξ).const_mul (2 * lam)).mul_const (Real.sin Ω)
  have h3 : HasDerivAt (fun x ↦ 2 * γ * Real.sin x * Real.cos x)
      (2 * γ * (Real.cos ξ * Real.cos ξ + Real.sin ξ * (-Real.sin ξ))) ξ := by
    have hm := ((Real.hasDerivAt_sin ξ).mul (Real.hasDerivAt_cos ξ)).const_mul (2 * γ)
    simpa [mul_assoc] using hm
  have h4 : HasDerivAt (fun x ↦ 2 * κ * Real.cos x ^ 2)
      (2 * κ * (2 * Real.cos ξ ^ 1 * (-Real.sin ξ))) ξ :=
    ((Real.hasDerivAt_cos ξ).pow 2).const_mul (2 * κ)
  have h5 : HasDerivAt (fun _ : ℝ ↦ 2 * a * E) 0 ξ := hasDerivAt_const ξ _
  have hall : HasDerivAt
      (((fun x ↦ 2 * a * Real.sin x * Real.cos Ω) +
          (fun x ↦ 2 * lam * Real.cos x * Real.sin Ω) +
          (fun x ↦ 2 * γ * Real.sin x * Real.cos x) +
          fun x ↦ 2 * κ * Real.cos x ^ 2) - fun _ : ℝ ↦ 2 * a * E)
      (2 * a * Real.cos ξ * Real.cos Ω - 2 * lam * Real.sin ξ * Real.sin Ω +
        2 * γ * (Real.cos ξ ^ 2 - Real.sin ξ ^ 2) - 4 * κ * Real.sin ξ * Real.cos ξ) ξ :=
    ((((h1.add h2).add h3).add h4).sub h5).congr_deriv (by ring)
  exact hall.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
    simp only [Pi.add_apply, Pi.sub_apply, omegaFieldRHS_eq])

private lemma deriv_omegaFieldRHS_x (a γ κ lam E ξ Ω : ℝ) :
    deriv (fun x ↦ omegaFieldRHS a γ κ lam E x Ω) ξ =
      2 * a * Real.cos ξ * Real.cos Ω - 2 * lam * Real.sin ξ * Real.sin Ω +
        2 * γ * (Real.cos ξ ^ 2 - Real.sin ξ ^ 2) - 4 * κ * Real.sin ξ * Real.cos ξ :=
  (hasDerivAt_omegaFieldRHS_x a γ κ lam E ξ Ω).deriv

/-- Standing regularity `IsCylinderReg` holds for `omegaFlow a γ κ lam` for all parameters. -/
theorem omegaFlow_isCylinderReg (a γ κ lam : ℝ) : IsCylinderReg (omegaFlow a γ κ lam) where
  x_lt := by rw [omegaFlow_def]; linarith [Real.pi_pos]
  I_nonempty := ⟨1 / 2, by norm_num, by norm_num⟩
  I_convex := convex_Ioo 0 1
  I_int_nonempty := by
    rw [omegaFlow_def, isOpen_Ioo.interior_eq]
    exact ⟨1 / 2, by norm_num, by norm_num⟩
  f_smooth := Real.contDiff_cos.pow 2
  g_smooth := fun E _ ↦ by
    rw [omegaFlow_def]
    simp only [omegaFieldRHS_eq]
    have hsin1 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ Real.sin p.1) :=
      Real.contDiff_sin.comp contDiff_fst
    have hcos1 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ Real.cos p.1) :=
      Real.contDiff_cos.comp contDiff_fst
    have hsin2 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ Real.sin p.2) :=
      Real.contDiff_sin.comp contDiff_snd
    have hcos2 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ Real.cos p.2) :=
      Real.contDiff_cos.comp contDiff_snd
    exact (((((contDiff_const.mul hsin1).mul hcos2).add
      ((contDiff_const.mul hcos1).mul hsin2)).add
      ((contDiff_const.mul hsin1).mul hcos1)).add
      (contDiff_const.mul (hcos1.pow 2))).sub contDiff_const
  g_periodic := fun _ _ ξ Ω ↦ by
    rw [omegaFlow_def]
    simp only [omegaFieldRHS_eq, Real.cos_add_two_pi, Real.sin_add_two_pi]
  g_contOn := by
    rw [omegaFlow_def]
    simp only [omegaFieldRHS_eq]
    have hcont : Continuous (fun p : ℝ × ℝ × ℝ ↦
        2 * a * Real.sin p.2.1 * Real.cos p.2.2 + 2 * lam * Real.cos p.2.1 * Real.sin p.2.2 +
          2 * γ * Real.sin p.2.1 * Real.cos p.2.1 +
          2 * κ * Real.cos p.2.1 ^ 2 - 2 * a * p.1) := by
      fun_prop
    exact hcont.continuousOn
  g_deriv_y_contOn := by
    have heq : (fun p : ℝ × ℝ × ℝ ↦ deriv ((omegaFlow a γ κ lam).g p.1 p.2.1) p.2.2) =
        fun p : ℝ × ℝ × ℝ ↦ -2 * a * Real.sin p.2.1 * Real.sin p.2.2 +
          2 * lam * Real.cos p.2.1 * Real.cos p.2.2 := by
      ext p
      rw [omegaFlow_def]
      exact deriv_omegaFieldRHS_y a γ κ lam p.1 p.2.1 p.2.2
    rw [heq]
    have hcont : Continuous (fun p : ℝ × ℝ × ℝ ↦
        -2 * a * Real.sin p.2.1 * Real.sin p.2.2 +
          2 * lam * Real.cos p.2.1 * Real.cos p.2.2) := by
      fun_prop
    exact hcont.continuousOn

/-- Rightward horizontal flow (`HasRightwardFlow`) holds for `omegaFlow a γ κ lam`. -/
theorem omegaFlow_hasRightwardFlow (a γ κ lam : ℝ) : HasRightwardFlow (omegaFlow a γ κ lam) where
  f_xMinus := by rw [omegaFlow_def]; simp
  f_xPlus := by rw [omegaFlow_def]; simp
  f_pos := fun ξ hξ ↦ by rw [omegaFlow_def]; exact sq_pos_of_pos (Real.cos_pos_of_mem_Ioo hξ)
  deriv_xMinus_nonneg := by
    have hd : HasDerivAt (fun ξ : ℝ ↦ Real.cos ξ ^ 2)
        (2 * Real.cos (-(Real.pi / 2)) ^ 1 * (-Real.sin (-(Real.pi / 2)))) (-(Real.pi / 2)) :=
      (Real.hasDerivAt_cos _).pow 2
    rw [omegaFlow_def, hd.deriv]
    simp
  deriv_xPlus_nonpos := by
    have hd : HasDerivAt (fun ξ : ℝ ↦ Real.cos ξ ^ 2)
        (2 * Real.cos (Real.pi / 2) ^ 1 * (-Real.sin (Real.pi / 2))) (Real.pi / 2) :=
      (Real.hasDerivAt_cos _).pow 2
    rw [omegaFlow_def, hd.deriv]
    simp

/-- `xiOfTau τ = arctan τ` is a base horizontal flow for `omegaFlow a γ κ lam`. -/
theorem xiOfTau_isBaseFlow (a γ κ lam : ℝ) : IsBaseFlow (omegaFlow a γ κ lam) xiOfTau where
  hasDeriv := hasDerivAt_xiOfTau
  mem_Ioo := xiOfTau_mem_Ioo
  tendsto_bot := tendsto_xiOfTau_atBot
  tendsto_top := tendsto_xiOfTau_atTop

/-- Parameter monotonicity (`IsMonotoneInParam`) holds for `omegaFlow a γ κ lam` when `0 ≤ a`. -/
theorem omegaFlow_isMonotoneInParam {a : ℝ} (ha : 0 ≤ a) (γ κ lam : ℝ) :
    IsMonotoneInParam (omegaFlow a γ κ lam) := by
  intro ξ _ Ω E₁ _ E₂ _ hle
  rw [omegaFlow_def]
  simp only [omegaFieldRHS_eq]
  nlinarith

/-! ### 2. Boundary Equilibria and Proposition 3.16 -/

/-- Left source equilibrium coordinate `n^-_E = -π - arccos E` of `V_Ω`. -/
def nMinusOm (E : ℝ) : ℝ := -Real.pi - Real.arccos E

/-- Left saddle equilibrium coordinate `s^-_E = -π + arccos E` of `V_Ω`. -/
def sMinusOm (E : ℝ) : ℝ := -Real.pi + Real.arccos E

/-- Right saddle equilibrium coordinate `s^+_E = -arccos E` of `V_Ω`. -/
def sPlusOm (E : ℝ) : ℝ := -Real.arccos E

/-- Right sink equilibrium coordinate `n^+_E = arccos E` of `V_Ω`. -/
def nPlusOm (E : ℝ) : ℝ := Real.arccos E

lemma nMinusOm_def (E : ℝ) : nMinusOm E = -Real.pi - Real.arccos E := rfl

lemma sMinusOm_def (E : ℝ) : sMinusOm E = -Real.pi + Real.arccos E := rfl

lemma sPlusOm_def (E : ℝ) : sPlusOm E = -Real.arccos E := rfl

lemma nPlusOm_def (E : ℝ) : nPlusOm E = Real.arccos E := rfl

lemma arccos_mem_Ioo_of_mem_Ioo {E : ℝ} (hE0 : 0 < E) (hE1 : E < 1) :
    Real.arccos E ∈ Set.Ioo 0 (Real.pi / 2) := by
  refine ⟨?_, ?_⟩
  · rw [← Real.arccos_one]
    exact Real.arccos_lt_arccos (by linarith) hE1 le_rfl
  · rw [← Real.arccos_zero]
    exact Real.arccos_lt_arccos (by norm_num) hE0 (by linarith)

lemma sin_arccos_pos_of_mem_Ioo {E : ℝ} (hE0 : 0 < E) (hE1 : E < 1) :
    0 < Real.sin (Real.arccos E) := by
  rw [Real.sin_arccos]
  exact Real.sqrt_pos.mpr (by nlinarith)

private lemma cos_eq_neg_arccos_iff_angle {E Ω : ℝ} (hE : E ∈ Set.Icc (-1) 1) :
    Real.cos Ω = -E ↔
      (Ω : Real.Angle) = (nMinusOm E : Real.Angle) ∨
        (Ω : Real.Angle) = (sMinusOm E : Real.Angle) := by
  have hcos_s : Real.cos (sMinusOm E) = -E := by
    rw [sMinusOm_def, show -Real.pi + Real.arccos E = -(Real.pi - Real.arccos E) by ring,
      Real.cos_neg, Real.cos_pi_sub, Real.cos_arccos hE.1 hE.2]
  have hiff : Real.cos Ω = Real.cos (sMinusOm E) ↔
      (Ω : Real.Angle) = (nMinusOm E : Real.Angle) ∨
        (Ω : Real.Angle) = (sMinusOm E : Real.Angle) := by
    rw [Real.cos_eq_cos_iff]
    have hns : nMinusOm E = -sMinusOm E - 2 * Real.pi := by
      dsimp [nMinusOm, sMinusOm]; ring
    constructor
    · rintro ⟨k, hk | hk⟩
      · right
        rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub]
        refine ⟨-k, ?_⟩
        push_cast
        linear_combination -hk
      · left
        rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub]
        refine ⟨k + 1, ?_⟩
        push_cast
        linear_combination hk - hns
    · rintro (hang | hang)
      · obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hang
        refine ⟨k - 1, Or.inr ?_⟩
        push_cast at hk ⊢
        linear_combination hk + hns
      · obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hang
        refine ⟨-k, Or.inl ?_⟩
        push_cast at hk ⊢
        linear_combination -hk
  rwa [hcos_s] at hiff

private lemma cos_eq_arccos_iff_angle {E Ω : ℝ} (hE : E ∈ Set.Icc (-1) 1) :
    Real.cos Ω = E ↔
      (Ω : Real.Angle) = (sPlusOm E : Real.Angle) ∨
        (Ω : Real.Angle) = (nPlusOm E : Real.Angle) := by
  have hcos_n : Real.cos (nPlusOm E) = E := Real.cos_arccos hE.1 hE.2
  have hiff : Real.cos Ω = Real.cos (nPlusOm E) ↔
      (Ω : Real.Angle) = (sPlusOm E : Real.Angle) ∨
        (Ω : Real.Angle) = (nPlusOm E : Real.Angle) := by
    rw [Real.cos_eq_cos_iff]
    have hsp : sPlusOm E = -nPlusOm E := rfl
    constructor
    · rintro ⟨k, hk | hk⟩
      · right
        rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub]
        refine ⟨-k, ?_⟩
        push_cast
        linear_combination -hk
      · left
        rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub]
        refine ⟨k, ?_⟩
        linear_combination hk - hsp
    · rintro (hang | hang)
      · obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hang
        refine ⟨k, Or.inr ?_⟩
        linear_combination hk + hsp
      · obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hang
        refine ⟨-k, Or.inl ?_⟩
        push_cast at hk ⊢
        linear_combination -hk
  rwa [hcos_n] at hiff

/-- Boundary equilibrium structure (`HasCylinderEquilibria`) holds for `omegaFlow a γ κ lam` on
`[-3π/2, π/2)` when `0 < a`. -/
theorem omegaFlow_hasCylinderEquilibria {a : ℝ} (ha : 0 < a) (γ κ lam : ℝ) :
    HasCylinderEquilibria (omegaFlow a γ κ lam) (-(3 * Real.pi / 2))
      nMinusOm sMinusOm sPlusOm nPlusOm where
  fund_left := fun E hE ↦ by
    obtain ⟨h1, h2⟩ := arccos_mem_Ioo_of_mem_Ioo hE.1 hE.2
    dsimp [nMinusOm, sMinusOm]
    exact ⟨by linarith, by linarith, by linarith [Real.pi_pos]⟩
  fund_right := fun E hE ↦ by
    obtain ⟨h1, h2⟩ := arccos_mem_Ioo_of_mem_Ioo hE.1 hE.2
    dsimp [sPlusOm, nPlusOm]
    exact ⟨by linarith [Real.pi_pos], by linarith, by linarith⟩
  eq_left_iff := fun E hE Ω ↦ by
    rw [omegaFlow_def]
    dsimp only
    rw [omegaFieldRHS_eq]
    have hval : 2 * a * Real.sin (-(Real.pi / 2)) * Real.cos Ω +
        2 * lam * Real.cos (-(Real.pi / 2)) * Real.sin Ω +
        2 * γ * Real.sin (-(Real.pi / 2)) * Real.cos (-(Real.pi / 2)) +
        2 * κ * Real.cos (-(Real.pi / 2)) ^ 2 - 2 * a * E =
        -2 * a * (Real.cos Ω + E) := by
      simp only [Real.sin_neg, Real.sin_pi_div_two, Real.cos_neg, Real.cos_pi_div_two]
      ring
    rw [hval, mul_eq_zero, or_iff_right (by linarith), add_eq_zero_iff_eq_neg]
    exact cos_eq_neg_arccos_iff_angle ⟨by linarith [hE.1], by linarith [hE.2]⟩
  eq_right_iff := fun E hE Ω ↦ by
    rw [omegaFlow_def]
    dsimp only
    rw [omegaFieldRHS_eq]
    have hval : 2 * a * Real.sin (Real.pi / 2) * Real.cos Ω +
        2 * lam * Real.cos (Real.pi / 2) * Real.sin Ω +
        2 * γ * Real.sin (Real.pi / 2) * Real.cos (Real.pi / 2) +
        2 * κ * Real.cos (Real.pi / 2) ^ 2 - 2 * a * E =
        2 * a * (Real.cos Ω - E) := by
      simp only [Real.sin_pi_div_two, Real.cos_pi_div_two]
      ring
    rw [hval, mul_eq_zero, or_iff_right (by linarith), sub_eq_zero]
    exact cos_eq_arccos_iff_angle ⟨by linarith [hE.1], by linarith [hE.2]⟩
  deriv_nMinus_pos := fun E hE ↦ by
    rw [omegaFlow_def]
    dsimp only
    rw [deriv_omegaFieldRHS_y]
    have hsin : Real.sin (nMinusOm E) = Real.sin (Real.arccos E) := by
      rw [nMinusOm_def, show -Real.pi - Real.arccos E = -(Real.arccos E + Real.pi) by ring,
        Real.sin_neg, Real.sin_add_pi, neg_neg]
    simp only [Real.sin_neg, Real.sin_pi_div_two, Real.cos_neg, Real.cos_pi_div_two, hsin]
    nlinarith [sin_arccos_pos_of_mem_Ioo hE.1 hE.2]
  deriv_sMinus_neg := fun E hE ↦ by
    rw [omegaFlow_def]
    dsimp only
    rw [deriv_omegaFieldRHS_y]
    have hsin : Real.sin (sMinusOm E) = -Real.sin (Real.arccos E) := by
      rw [sMinusOm_def, show -Real.pi + Real.arccos E = -(Real.pi - Real.arccos E) by ring,
        Real.sin_neg, Real.sin_pi_sub]
    simp only [Real.sin_neg, Real.sin_pi_div_two, Real.cos_neg, Real.cos_pi_div_two, hsin]
    nlinarith [sin_arccos_pos_of_mem_Ioo hE.1 hE.2]
  deriv_nPlus_neg := fun E hE ↦ by
    rw [omegaFlow_def]
    dsimp only
    rw [deriv_omegaFieldRHS_y]
    simp only [Real.sin_pi_div_two, Real.cos_pi_div_two, nPlusOm_def]
    nlinarith [sin_arccos_pos_of_mem_Ioo hE.1 hE.2]
  deriv_sPlus_pos := fun E hE ↦ by
    rw [omegaFlow_def]
    dsimp only
    rw [deriv_omegaFieldRHS_y]
    simp only [Real.sin_pi_div_two, Real.cos_pi_div_two, sPlusOm_def, Real.sin_neg]
    nlinarith [sin_arccos_pos_of_mem_Ioo hE.1 hE.2]

private lemma cos_sin_eq_of_angle_eq {y₁ y₂ : ℝ} (h : (y₁ : Real.Angle) = (y₂ : Real.Angle)) :
    Real.cos y₁ = Real.cos y₂ ∧ Real.sin y₁ = Real.sin y₂ := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp h
  have hy : y₁ = y₂ + (k : ℝ) * (2 * Real.pi) := by linarith
  rw [hy]
  exact ⟨Real.cos_periodic.int_mul k y₂, Real.sin_periodic.int_mul k y₂⟩

private lemma mem_omega_nullclineHorizSet_iff_of_coe (a γ κ lam E x : ℝ) {y : ℝ}
    {θ : Real.Angle} (hθ : (y : Real.Angle) = θ) :
    (x, θ) ∈ nullclineHorizSet (omegaFlow a γ κ lam) E ↔
      x ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) ∧
        omegaFieldRHS a γ κ lam E x y = 0 ∧
        deriv (fun x' ↦ omegaFieldRHS a γ κ lam E x' y) x = 0 := by
  have hcs := cos_sin_eq_of_angle_eq ((Real.Angle.coe_toReal θ).trans hθ.symm)
  have hg_eq : ∀ x' : ℝ,
      omegaFieldRHS a γ κ lam E x' θ.toReal = omegaFieldRHS a γ κ lam E x' y := fun x' ↦ by
    simp only [omegaFieldRHS_eq, hcs.1, hcs.2]
  have hd_eq : deriv (fun x' ↦ omegaFieldRHS a γ κ lam E x' θ.toReal) x =
      deriv (fun x' ↦ omegaFieldRHS a γ κ lam E x' y) x :=
    congrArg (fun fn ↦ deriv fn x) (funext hg_eq)
  change (x ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) ∧
      omegaFieldRHS a γ κ lam E x θ.toReal = 0) ∧
      deriv (fun x' ↦ omegaFieldRHS a γ κ lam E x' θ.toReal) x = 0 ↔ _
  rw [hg_eq x, hd_eq, and_assoc]

private lemma mem_omega_nullclineVertSet_iff_of_coe (a γ κ lam E x : ℝ) {y : ℝ}
    {θ : Real.Angle} (hθ : (y : Real.Angle) = θ) :
    (x, θ) ∈ nullclineVertSet (omegaFlow a γ κ lam) E ↔
      x ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) ∧
        omegaFieldRHS a γ κ lam E x y = 0 ∧
        deriv (omegaFieldRHS a γ κ lam E x) y = 0 := by
  have hcs := cos_sin_eq_of_angle_eq ((Real.Angle.coe_toReal θ).trans hθ.symm)
  have hg_eq : omegaFieldRHS a γ κ lam E x θ.toReal = omegaFieldRHS a γ κ lam E x y := by
    simp only [omegaFieldRHS_eq, hcs.1, hcs.2]
  have hd_eq : deriv (omegaFieldRHS a γ κ lam E x) θ.toReal =
      deriv (omegaFieldRHS a γ κ lam E x) y := by
    rw [deriv_omegaFieldRHS_y, deriv_omegaFieldRHS_y, hcs.1, hcs.2]
  change (x ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) ∧
      omegaFieldRHS a γ κ lam E x θ.toReal = 0) ∧
      deriv (omegaFieldRHS a γ κ lam E x) θ.toReal = 0 ↔ _
  rw [hg_eq, hd_eq, and_assoc]

/-- For `E ∈ (0, 1)`, none of the boundary equilibria `N^±_E, S^±_E` lies in the
vertical-tangent nullcline `nullclineVertSet (omegaFlow a γ κ lam) E`. -/
theorem prop_equi_points_for_om_Ioo {a : ℝ} (ha : 0 < a) (γ κ lam : ℝ)
    {E : ℝ} (hE : E ∈ Set.Ioo 0 1) :
    (-(Real.pi / 2), (nMinusOm E : Real.Angle)) ∉ nullclineVertSet (omegaFlow a γ κ lam) E ∧
      (-(Real.pi / 2), (sMinusOm E : Real.Angle)) ∉ nullclineVertSet (omegaFlow a γ κ lam) E ∧
      (Real.pi / 2, (sPlusOm E : Real.Angle)) ∉ nullclineVertSet (omegaFlow a γ κ lam) E ∧
      (Real.pi / 2, (nPlusOm E : Real.Angle)) ∉ nullclineVertSet (omegaFlow a γ κ lam) E := by
  have hreg := omegaFlow_isCylinderReg a γ κ lam
  have heq := omegaFlow_hasCylinderEquilibria ha γ κ lam
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact not_mem_nullclineVertSet_of_deriv_ne_zero hreg hE (heq.deriv_nMinus_pos E hE).ne'
  · exact not_mem_nullclineVertSet_of_deriv_ne_zero hreg hE (heq.deriv_sMinus_neg E hE).ne
  · exact not_mem_nullclineVertSet_of_deriv_ne_zero hreg hE (heq.deriv_sPlus_pos E hE).ne'
  · exact not_mem_nullclineVertSet_of_deriv_ne_zero hreg hE (heq.deriv_nPlus_neg E hE).ne

/-- At `E = 1`, `N^-_1 = S^-_1 = (-π/2, -π)` and `N^+_1 = S^+_1 = (π/2, 0)` satisfy `g_1 = 0`,
`∂_Ω g_1 = 0`, and `∂_ξ g_1 = -2γ ≠ 0`. -/
theorem prop_equi_points_for_om_one (a : ℝ) {γ : ℝ} (hγ : γ < 0) (κ lam : ℝ) :
    nMinusOm 1 = -Real.pi ∧ sMinusOm 1 = -Real.pi ∧ sPlusOm 1 = 0 ∧ nPlusOm 1 = 0 ∧
      omegaFieldRHS a γ κ lam 1 (-(Real.pi / 2)) (-Real.pi) = 0 ∧
      deriv (omegaFieldRHS a γ κ lam 1 (-(Real.pi / 2))) (-Real.pi) = 0 ∧
      deriv (fun ξ ↦ omegaFieldRHS a γ κ lam 1 ξ (-Real.pi)) (-(Real.pi / 2)) ≠ 0 ∧
      omegaFieldRHS a γ κ lam 1 (Real.pi / 2) 0 = 0 ∧
      deriv (omegaFieldRHS a γ κ lam 1 (Real.pi / 2)) 0 = 0 ∧
      deriv (fun ξ ↦ omegaFieldRHS a γ κ lam 1 ξ 0) (Real.pi / 2) ≠ 0 := by
  have hnM : nMinusOm 1 = -Real.pi := by simp [nMinusOm]
  have hsM : sMinusOm 1 = -Real.pi := by simp [sMinusOm]
  have hsP : sPlusOm 1 = 0 := by simp [sPlusOm]
  have hnP : nPlusOm 1 = 0 := by simp [nPlusOm]
  refine ⟨hnM, hsM, hsP, hnP, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [omegaFieldRHS_eq]
    simp only [Real.sin_neg, Real.sin_pi_div_two, Real.cos_neg, Real.cos_pi_div_two, Real.cos_pi,
      Real.sin_pi]
    ring
  · rw [deriv_omegaFieldRHS_y]
    simp
  · rw [deriv_omegaFieldRHS_x]
    simp only [Real.sin_neg, Real.sin_pi_div_two, Real.cos_neg, Real.cos_pi_div_two, Real.cos_pi,
      Real.sin_pi, neg_zero]
    have hval : 2 * a * 0 * (-1) - 2 * lam * (-1) * 0 + 2 * γ * (0 ^ 2 - (-1) ^ 2) -
        4 * κ * (-1) * 0 = -2 * γ := by ring
    rw [hval]
    linarith
  · rw [omegaFieldRHS_eq]
    simp only [Real.sin_pi_div_two, Real.cos_pi_div_two, Real.cos_zero, Real.sin_zero]
    ring
  · rw [deriv_omegaFieldRHS_y]
    simp
  · rw [deriv_omegaFieldRHS_x]
    simp only [Real.sin_pi_div_two, Real.cos_pi_div_two, Real.cos_zero, Real.sin_zero]
    have hval : 2 * a * 0 * 1 - 2 * lam * 1 * 0 + 2 * γ * (0 ^ 2 - 1 ^ 2) -
        4 * κ * 1 * 0 = -2 * γ := by ring
    rw [hval]
    linarith

/-- At `E = 1`, the boundary equilibria coalesce as `sMinusOm 1 = nMinusOm 1` and
`sPlusOm 1 = nPlusOm 1`, and both `N^-_1` and `N^+_1` belong to `ℬ \ 𝒜` (`nullclineVertSet \
nullclineHorizSet`). -/
theorem prop_equi_points_for_om_one_mem (a : ℝ) {γ : ℝ} (hγ : γ < 0) (κ lam : ℝ) :
    sMinusOm 1 = nMinusOm 1 ∧ sPlusOm 1 = nPlusOm 1 ∧
      (-(Real.pi / 2), (nMinusOm 1 : Real.Angle)) ∈
        nullclineVertSet (omegaFlow a γ κ lam) 1 \
          nullclineHorizSet (omegaFlow a γ κ lam) 1 ∧
      (Real.pi / 2, (nPlusOm 1 : Real.Angle)) ∈
        nullclineVertSet (omegaFlow a γ κ lam) 1 \
          nullclineHorizSet (omegaFlow a γ κ lam) 1 := by
  obtain ⟨hnM, hsM, hsP, hnP, hgM, hdyM, hdxM, hgP, hdyP, hdxP⟩ :=
    prop_equi_points_for_om_one a hγ κ lam
  have hxM : -(Real.pi / 2) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨le_rfl, by linarith [Real.pi_pos]⟩
  have hxP : Real.pi / 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], le_rfl⟩
  refine ⟨hsM.trans hnM.symm, hsP.trans hnP.symm, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [mem_omega_nullclineVertSet_iff_of_coe a γ κ lam 1 _ (congrArg _ hnM.symm)]
    exact ⟨hxM, hgM, hdyM⟩
  · rw [mem_omega_nullclineHorizSet_iff_of_coe a γ κ lam 1 _ (congrArg _ hnM.symm)]
    exact fun h ↦ hdxM h.2.2
  · rw [mem_omega_nullclineVertSet_iff_of_coe a γ κ lam 1 _ (congrArg _ hnP.symm)]
    exact ⟨hxP, hgP, hdyP⟩
  · rw [mem_omega_nullclineHorizSet_iff_of_coe a γ κ lam 1 _ (congrArg _ hnP.symm)]
    exact fun h ↦ hdxP h.2.2

/-! ### 3. Lemma 3.17 (Nullcline Cardinality Bound) and Assumption `(e)` -/

private lemma angle_eq_of_cos_eq_and_sin_eq {u v : ℝ}
    (hc : Real.cos u = Real.cos v) (hs : Real.sin u = Real.sin v) :
    (u : Real.Angle) = (v : Real.Angle) := by
  have hcos1 : Real.cos (u - v) = 1 := by
    rw [Real.cos_sub, ← hc, ← hs]
    nlinarith [Real.cos_sq_add_sin_sq u]
  rw [Real.cos_eq_one_iff] at hcos1
  obtain ⟨n, hn⟩ := hcos1
  rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub]
  exact ⟨n, by linarith⟩

private lemma exists_finset_angle_of_cos_eq (c : ℝ) :
    ∃ F : Finset Real.Angle, F.card ≤ 2 ∧
      { θ : Real.Angle | Real.cos θ.toReal = c } ⊆ (F : Set Real.Angle) := by
  classical
  let F : Finset Real.Angle := {(Real.arccos c : Real.Angle), (-Real.arccos c : Real.Angle)}
  have hcard : F.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  refine ⟨F, hcard, ?_⟩
  by_cases hc : c ∈ Set.Icc (-1) 1
  · intro θ hθ
    change Real.cos θ.toReal = c at hθ
    rw [← Real.cos_arccos hc.1 hc.2, Real.cos_eq_cos_iff] at hθ
    simp only [F, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    rcases hθ with ⟨k, hk | hk⟩
    · left
      rw [← Real.Angle.coe_toReal θ, Real.Angle.angle_eq_iff_two_pi_dvd_sub]
      refine ⟨-k, ?_⟩
      push_cast
      linear_combination -hk
    · right
      rw [← Real.Angle.coe_neg, ← Real.Angle.coe_toReal θ,
        Real.Angle.angle_eq_iff_two_pi_dvd_sub]
      refine ⟨k, ?_⟩
      linear_combination hk
  · rw [Set.mem_Icc, not_and_or, not_le, not_le] at hc
    intro θ hθ
    change Real.cos θ.toReal = c at hθ
    have hbd := Real.cos_mem_Icc θ.toReal
    exfalso
    rcases hc with hlt | hgt <;> linarith [hbd.1, hbd.2]

private lemma exists_finset_angle_of_linear_trig {C₁ C₂ C₃ : ℝ} (hC₂ : C₂ ≠ 0) :
    ∃ F : Finset Real.Angle, F.card ≤ 2 ∧
      { θ : Real.Angle | C₁ * Real.cos θ.toReal + C₂ * Real.sin θ.toReal + C₃ = 0 } ⊆
        (F : Set Real.Angle) := by
  classical
  let P : ℝ[X] :=
    C (C₁ ^ 2 + C₂ ^ 2) * X ^ 2 + C (2 * C₁ * C₃) * X + C (C₃ ^ 2 - C₂ ^ 2)
  have hP_ne : P ≠ 0 := by
    intro h0
    have hc2 := congrArg (fun p : ℝ[X] ↦ p.coeff 2) h0
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero] at hc2
    norm_num at hc2
    have hpos : 0 < C₁ ^ 2 + C₂ ^ 2 := by positivity
    linarith
  have hP_deg : P.natDegree ≤ 2 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    have h0 : k ≠ 0 := by omega
    have h1 : 1 ≠ k := by omega
    have h2 : k ≠ 2 := by omega
    simp [h0, h1, h2]
  let angleMap : ℝ → Real.Angle := fun x ↦
    if 0 ≤ -(C₁ * x + C₃) / C₂ then (Real.arccos x : Real.Angle)
    else (-Real.arccos x : Real.Angle)
  let F : Finset Real.Angle := P.roots.toFinset.image angleMap
  have hF_card : F.card ≤ 2 :=
    (Finset.card_image_le).trans
      ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hP_deg))
  refine ⟨F, hF_card, ?_⟩
  intro θ hθ
  change C₁ * Real.cos θ.toReal + C₂ * Real.sin θ.toReal + C₃ = 0 at hθ
  set x := Real.cos θ.toReal
  set s := -(C₁ * x + C₃) / C₂
  have hs_eq : Real.sin θ.toReal = s := by
    dsimp [s, x]
    rw [eq_div_iff hC₂]
    linarith
  have hcs : x ^ 2 + s ^ 2 = 1 := by
    rw [← hs_eq]
    exact Real.cos_sq_add_sin_sq θ.toReal
  have hx_root : x ∈ P.roots := by
    rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot, Polynomial.eval_add,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    have hcs' := hcs
    dsimp [s] at hcs'
    field_simp [hC₂] at hcs'
    linarith
  have hx_icc : x ∈ Set.Icc (-1) 1 := Real.cos_mem_Icc θ.toReal
  have hcos_arc : Real.cos (Real.arccos x) = x := Real.cos_arccos hx_icc.1 hx_icc.2
  have hsin_arc : Real.sin (Real.arccos x) = |s| := by
    rw [Real.sin_arccos, show 1 - x ^ 2 = s ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  have hang_eq : angleMap x = θ := by
    dsimp [angleMap]
    change (if 0 ≤ s then (Real.arccos x : Real.Angle) else (-Real.arccos x : Real.Angle)) = θ
    split_ifs with hs0
    · rw [← Real.Angle.coe_toReal θ]
      exact angle_eq_of_cos_eq_and_sin_eq hcos_arc
        (by rw [hsin_arc, abs_of_nonneg hs0, hs_eq])
    · rw [← Real.Angle.coe_toReal θ, ← Real.Angle.coe_neg]
      exact angle_eq_of_cos_eq_and_sin_eq (by rw [Real.cos_neg, hcos_arc])
        (by rw [Real.sin_neg, hsin_arc, abs_of_neg (not_le.mp hs0), neg_neg, hs_eq])
  exact Finset.mem_coe.mpr
    (Finset.mem_image.mpr ⟨x, Multiset.mem_toFinset.mpr hx_root, hang_eq⟩)

private lemma sin_cos_half_angle_identities {ξ : ℝ} (hcos_half : Real.cos (ξ / 2) ≠ 0) :
    let t := Real.tan (ξ / 2)
    Real.sin ξ = 2 * t / (1 + t ^ 2) ∧ Real.cos ξ = (1 - t ^ 2) / (1 + t ^ 2) ∧
      1 + t ^ 2 ≠ 0 := by
  intro t
  have h1t : 1 + t ^ 2 ≠ 0 := by positivity
  have hcos_sq : Real.cos (ξ / 2) ^ 2 * (1 + t ^ 2) = 1 := by
    dsimp [t]
    rw [Real.tan_eq_sin_div_cos, div_pow]
    field_simp [hcos_half]
    linarith [Real.sin_sq_add_cos_sq (ξ / 2)]
  have hcs : Real.sin (ξ / 2) ^ 2 + Real.cos (ξ / 2) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq (ξ / 2)
  have h1cs : Real.cos (ξ / 2) ^ 2 + Real.sin (ξ / 2) ^ 2 ≠ 0 := by linarith
  have hsin : Real.sin ξ = 2 * t / (1 + t ^ 2) := by
    have h2 : Real.sin ξ = 2 * Real.sin (ξ / 2) * Real.cos (ξ / 2) := by
      have := Real.sin_two_mul (ξ / 2)
      rwa [show 2 * (ξ / 2) = ξ by ring] at this
    rw [h2]
    dsimp [t]
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hcos_half, h1cs]
    linear_combination Real.sin (ξ / 2) * hcs
  have hcos : Real.cos ξ = (1 - t ^ 2) / (1 + t ^ 2) := by
    have h2 : Real.cos ξ = 2 * Real.cos (ξ / 2) ^ 2 - 1 := by
      have := Real.cos_two_mul (ξ / 2)
      rwa [show 2 * (ξ / 2) = ξ by ring] at this
    rw [h2]
    dsimp [t]
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hcos_half, h1cs]
    linear_combination 2 * Real.cos (ξ / 2) ^ 2 * hcs
  exact ⟨hsin, hcos, h1t⟩

private lemma exists_finset_fst_nullclineHoriz_Ioo {a γ κ lam E : ℝ}
    (ha : 0 < a) (ha_lt : a < 1 / 2) (hγ : γ < 0) (hκ : IsHalfInt κ) (hlam : lam ≠ 0)
    (hE0 : 0 < E) (hE1 : E ≤ 1) :
    ∃ F : Finset ℝ, F.card ≤ 12 ∧
      { ξ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) |
        ∃ Ω : ℝ, omegaFieldRHS a γ κ lam E ξ Ω = 0 ∧
          deriv (fun x ↦ omegaFieldRHS a γ κ lam E x Ω) ξ = 0 } ⊆ (F : Set ℝ) := by
  classical
  let U : ℝ[X] := C (2 * a * E) * (1 + X ^ 2) ^ 2 - C (4 * γ) * X * (1 - X ^ 2) -
    C (2 * κ) * (1 - X ^ 2) ^ 2
  let V : ℝ[X] := C (-2 * γ) * ((1 - X ^ 2) ^ 2 - C 4 * X ^ 2) +
    C (8 * κ) * X * (1 - X ^ 2)
  let W₁ : ℝ[X] := C 2 * X * U + (1 - X ^ 2) * V
  let W₂ : ℝ[X] := (1 - X ^ 2) * U - C 2 * X * V
  let PA : ℝ[X] := C (lam ^ 2) * W₁ ^ 2 + C (a ^ 2) * W₂ ^ 2 -
    C (4 * a ^ 2 * lam ^ 2) * (1 + X ^ 2) ^ 6
  have hW₁ : W₁ = C (-2 * γ) + C (4 * a * E + 4 * κ) * X + C (6 * γ) * X ^ 2 +
      C (8 * a * E - 8 * κ) * X ^ 3 + C (-6 * γ) * X ^ 4 +
      C (4 * a * E + 4 * κ) * X ^ 5 + C (2 * γ) * X ^ 6 := by
    dsimp [W₁, U, V]
    simp only [map_add, map_sub, map_mul, map_neg, map_ofNat]
    ring
  have hW₂ : W₂ = C (2 * a * E - 2 * κ) + C (2 * a * E - 10 * κ) * X ^ 2 +
      C (-16 * γ) * X ^ 3 + C (-2 * a * E + 10 * κ) * X ^ 4 +
      C (2 * κ - 2 * a * E) * X ^ 6 := by
    dsimp [W₂, U, V]
    simp only [map_add, map_sub, map_mul, map_neg, map_ofNat]
    ring
  have hW₁_hi : ∀ k : ℕ, 7 ≤ k → W₁.coeff k = 0 := by
    intro k hk
    rw [hW₁]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    simp [show k ≠ 0 by omega, show 1 ≠ k by omega, show k ≠ 2 by omega, show k ≠ 3 by omega,
      show k ≠ 4 by omega, show k ≠ 5 by omega, show k ≠ 6 by omega]
  have hW₂_hi : ∀ k : ℕ, 7 ≤ k → W₂.coeff k = 0 := by
    intro k hk
    rw [hW₂]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_C]
    simp [show k ≠ 0 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega, show k ≠ 4 by omega,
      show k ≠ 6 by omega]
  have hexp : ((1 + X ^ 2) ^ 6 : ℝ[X]) =
      1 + C 6 * X ^ 2 + C 15 * X ^ 4 + C 20 * X ^ 6 +
        C 15 * X ^ 8 + C 6 * X ^ 10 + X ^ 12 := by
    simp only [map_ofNat]; ring
  have hPA_deg : PA.natDegree ≤ 12 := by
    have hd1 : W₁.natDegree ≤ 6 :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ hW₁_hi k (by omega)
    have hd2 : W₂.natDegree ≤ 6 :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ hW₂_hi k (by omega)
    have hd3 : ((1 + X ^ 2) ^ 6 : ℝ[X]).natDegree ≤ 12 := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [hexp]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_one]
      simp [show k ≠ 0 by omega, show k ≠ 2 by omega, show k ≠ 4 by omega, show k ≠ 6 by omega,
        show k ≠ 8 by omega, show k ≠ 10 by omega, show k ≠ 12 by omega]
    have hA1 : (C (lam ^ 2) * W₁ ^ 2).natDegree ≤ 12 :=
      (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_pow_le.trans (by omega))
    have hA2 : (C (a ^ 2) * W₂ ^ 2).natDegree ≤ 12 :=
      (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_pow_le.trans (by omega))
    have hA3 : (C (4 * a ^ 2 * lam ^ 2) * (1 + X ^ 2) ^ 6).natDegree ≤ 12 :=
      (Polynomial.natDegree_C_mul_le _ _).trans hd3
    exact (Polynomial.natDegree_sub_le _ _).trans
      (max_le ((Polynomial.natDegree_add_le _ _).trans (max_le hA1 hA2)) hA3)
  have hPA_coeff11 : PA.coeff 11 = 16 * γ * lam ^ 2 * (a * E + κ) := by
    have hW₁_5 : W₁.coeff 5 = 4 * a * E + 4 * κ := by
      rw [hW₁]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
    have hW₁_6 : W₁.coeff 6 = 2 * γ := by
      rw [hW₁]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
    have hW₂_5 : W₂.coeff 5 = 0 := by
      rw [hW₂]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_C]; norm_num
    have h12 : ((1 + X ^ 2) ^ 6 : ℝ[X]).coeff 11 = 0 := by
      rw [hexp]
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_one]
    have hW₁_sq : (W₁ ^ 2).coeff 11 = 16 * γ * (a * E + κ) := by
      rw [sq, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have hsum : ∑ k ∈ Finset.range 12, W₁.coeff k * W₁.coeff (11 - k) =
          W₁.coeff 5 * W₁.coeff 6 + W₁.coeff 6 * W₁.coeff 5 := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub,
          hW₁_hi 11 (by omega), hW₁_hi 10 (by omega), hW₁_hi 9 (by omega),
          hW₁_hi 8 (by omega), hW₁_hi 7 (by omega), zero_mul, mul_zero, zero_add, add_zero]
      rw [hsum, hW₁_5, hW₁_6]; ring
    have hW₂_sq : (W₂ ^ 2).coeff 11 = 0 := by
      rw [sq, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have hsum : ∑ k ∈ Finset.range 12, W₂.coeff k * W₂.coeff (11 - k) =
          W₂.coeff 5 * W₂.coeff 6 + W₂.coeff 6 * W₂.coeff 5 := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub,
          hW₂_hi 11 (by omega), hW₂_hi 10 (by omega), hW₂_hi 9 (by omega),
          hW₂_hi 8 (by omega), hW₂_hi 7 (by omega), zero_mul, mul_zero, zero_add, add_zero]
      rw [hsum, hW₂_5]; ring
    dsimp [PA]
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      hW₁_sq, hW₂_sq, h12]; ring
  have haEk_ne : a * E + κ ≠ 0 := by
    have hκ_abs := hκ.abs_ge_half
    rcases le_or_gt 0 κ with hκ0 | hκ0
    · rw [abs_of_nonneg hκ0] at hκ_abs; nlinarith
    · rw [abs_of_neg hκ0] at hκ_abs; nlinarith
  have hPA_ne : PA ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : ℝ[X] ↦ p.coeff 11) h0
    rw [hPA_coeff11, Polynomial.coeff_zero] at hc
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hγ.ne) (pow_ne_zero 2 hlam))
      haEk_ne hc
  let liftTan : ℝ → ℝ := fun t ↦ 2 * Real.arctan t
  let F : Finset ℝ := PA.roots.toFinset.image liftTan
  have hF_card : F.card ≤ 12 :=
    (Finset.card_image_le).trans
      ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' PA).trans hPA_deg))
  refine ⟨F, hF_card, ?_⟩
  rintro ξ ⟨hξ_mem, Ω, hg0, hdx0⟩
  rw [deriv_omegaFieldRHS_x] at hdx0
  rw [omegaFieldRHS_eq] at hg0
  have hhalf_mem : ξ / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hξ_mem.1, Real.pi_pos], by linarith [hξ_mem.2, Real.pi_pos]⟩
  have hcos_half : Real.cos (ξ / 2) ≠ 0 := (Real.cos_pos_of_mem_Ioo hhalf_mem).ne'
  obtain ⟨hsin_t, hcos_t, h1t⟩ := sin_cos_half_angle_identities hcos_half
  set t := Real.tan (ξ / 2)
  set s := Real.sin ξ
  set c := Real.cos ξ
  set R₁ := 2 * a * E - 2 * γ * s * c - 2 * κ * c ^ 2
  set R₂ := -2 * γ * (c ^ 2 - s ^ 2) + 4 * κ * s * c
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq ξ
  have heq1 : 2 * a * s * Real.cos Ω + 2 * lam * c * Real.sin Ω = R₁ := by
    dsimp [R₁]; linarith
  have heq2 : 2 * a * c * Real.cos Ω - 2 * lam * s * Real.sin Ω = R₂ := by
    dsimp [R₂]; linarith
  have hX : 2 * a * Real.cos Ω = s * R₁ + c * R₂ := by
    calc
      2 * a * Real.cos Ω = 2 * a * (s ^ 2 + c ^ 2) * Real.cos Ω := by rw [hsc]; ring
      _ = s * (2 * a * s * Real.cos Ω + 2 * lam * c * Real.sin Ω) +
          c * (2 * a * c * Real.cos Ω - 2 * lam * s * Real.sin Ω) := by ring
      _ = s * R₁ + c * R₂ := by rw [heq1, heq2]
  have hY : 2 * lam * Real.sin Ω = c * R₁ - s * R₂ := by
    calc
      2 * lam * Real.sin Ω = 2 * lam * (c ^ 2 + s ^ 2) * Real.sin Ω := by
        rw [add_comm (c ^ 2), hsc]; ring
      _ = c * (2 * a * s * Real.cos Ω + 2 * lam * c * Real.sin Ω) -
          s * (2 * a * c * Real.cos Ω - 2 * lam * s * Real.sin Ω) := by ring
      _ = c * R₁ - s * R₂ := by rw [heq1, heq2]
  have htrig_id : lam ^ 2 * (s * R₁ + c * R₂) ^ 2 + a ^ 2 * (c * R₁ - s * R₂) ^ 2 =
      4 * a ^ 2 * lam ^ 2 := by
    rw [← hX, ← hY]
    have hcsΩ : Real.cos Ω ^ 2 + Real.sin Ω ^ 2 = 1 := Real.cos_sq_add_sin_sq Ω
    linear_combination 4 * a ^ 2 * lam ^ 2 * hcsΩ
  have hU_eval : U.eval t = (1 + t ^ 2) ^ 2 * R₁ := by
    simp only [U, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_one]
    dsimp [R₁]; rw [hsin_t, hcos_t]; field_simp [h1t]; ring
  have hV_eval : V.eval t = (1 + t ^ 2) ^ 2 * R₂ := by
    simp only [V, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_one]
    dsimp [R₂]; rw [hsin_t, hcos_t]; field_simp [h1t]; ring
  have hW₁_eval : W₁.eval t = (1 + t ^ 2) ^ 3 * (s * R₁ + c * R₂) := by
    simp only [W₁, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_one]
    rw [hU_eval, hV_eval, hsin_t, hcos_t]; field_simp [h1t]
  have hW₂_eval : W₂.eval t = (1 + t ^ 2) ^ 3 * (c * R₁ - s * R₂) := by
    simp only [W₂, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_one]
    rw [hU_eval, hV_eval, hsin_t, hcos_t]; field_simp [h1t]
  have ht_root : t ∈ PA.roots := by
    rw [Polynomial.mem_roots hPA_ne, Polynomial.IsRoot]
    simp only [PA, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_one]
    rw [hW₁_eval, hW₂_eval]
    linear_combination (1 + t ^ 2) ^ 6 * htrig_id
  refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨t, Multiset.mem_toFinset.mpr ht_root, ?_⟩)
  dsimp [liftTan, t]
  rw [Real.arctan_tan hhalf_mem.1 hhalf_mem.2]; ring

private lemma exists_finset_fst_nullclineVert_Ioo {a γ κ lam E : ℝ}
    (ha : 0 < a) (ha_lt : a < 1 / 2) (hγ : γ < 0) (hκ : IsHalfInt κ) (hlam : lam ≠ 0)
    (hE0 : 0 < E) (hE1 : E ≤ 1) :
    ∃ F : Finset ℝ, F.card ≤ 8 ∧
      { ξ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) |
        ∃ Ω : ℝ, omegaFieldRHS a γ κ lam E ξ Ω = 0 ∧
          deriv (omegaFieldRHS a γ κ lam E ξ) Ω = 0 } ⊆ (F : Set ℝ) := by
  classical
  let U : ℝ[X] := C (2 * a * E) * (1 + X ^ 2) ^ 2 - C (4 * γ) * X * (1 - X ^ 2) -
    C (2 * κ) * (1 - X ^ 2) ^ 2
  let Q : ℝ[X] := C 4 * (1 + X ^ 2) ^ 2 *
    (C (4 * a ^ 2) * X ^ 2 + C (lam ^ 2) * (1 - X ^ 2) ^ 2)
  let PB : ℝ[X] := U ^ 2 - Q
  have hU_exp : U = C (2 * a * E - 2 * κ) + C (-4 * γ) * X + C (4 * a * E + 4 * κ) * X ^ 2 +
      C (4 * γ) * X ^ 3 + C (2 * a * E - 2 * κ) * X ^ 4 := by
    dsimp [U]; simp only [map_add, map_sub, map_mul, map_neg, map_ofNat]; ring
  have hQ_exp : Q = C (4 * lam ^ 2) + C (16 * a ^ 2) * X ^ 2 +
      C (32 * a ^ 2 - 8 * lam ^ 2) * X ^ 4 + C (16 * a ^ 2) * X ^ 6 +
      C (4 * lam ^ 2) * X ^ 8 := by
    dsimp [Q]; simp only [map_sub, map_mul, map_ofNat]; ring
  have hU_hi : ∀ k : ℕ, 5 ≤ k → U.coeff k = 0 := by
    intro k hk
    rw [hU_exp]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    simp [show k ≠ 0 by omega, show 1 ≠ k by omega, show k ≠ 2 by omega, show k ≠ 3 by omega,
      show k ≠ 4 by omega]
  have hPB_deg : PB.natDegree ≤ 8 := by
    have hdU : U.natDegree ≤ 4 :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ hU_hi k (by omega)
    have hdQ : Q.natDegree ≤ 8 := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [hQ_exp]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_C]
      simp [show k ≠ 0 by omega, show k ≠ 2 by omega, show k ≠ 4 by omega,
        show k ≠ 6 by omega, show k ≠ 8 by omega]
    exact (Polynomial.natDegree_sub_le _ _).trans
      (max_le (Polynomial.natDegree_pow_le.trans (by omega)) hdQ)
  have hPB_coeff7 : PB.coeff 7 = 16 * γ * (a * E - κ) := by
    have hU3 : U.coeff 3 = 4 * γ := by
      rw [hU_exp]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
    have hU4 : U.coeff 4 = 2 * a * E - 2 * κ := by
      rw [hU_exp]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
    have hQ7 : Q.coeff 7 = 0 := by
      rw [hQ_exp]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_C]; norm_num
    have hU_sq7 : (U ^ 2).coeff 7 = 16 * γ * (a * E - κ) := by
      rw [sq, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have hsum : ∑ k ∈ Finset.range 8, U.coeff k * U.coeff (7 - k) =
          U.coeff 3 * U.coeff 4 + U.coeff 4 * U.coeff 3 := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub,
          hU_hi 7 (by omega), hU_hi 6 (by omega), hU_hi 5 (by omega),
          zero_mul, mul_zero, zero_add, add_zero]
      rw [hsum, hU3, hU4]; ring
    dsimp [PB]
    rw [hU_sq7, hQ7, sub_zero]
  have haEk_sub_ne : a * E - κ ≠ 0 := by
    have hκ_abs := hκ.abs_ge_half
    rcases le_or_gt 0 κ with hκ0 | hκ0
    · rw [abs_of_nonneg hκ0] at hκ_abs; nlinarith
    · rw [abs_of_neg hκ0] at hκ_abs; nlinarith
  have hPB_ne : PB ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : ℝ[X] ↦ p.coeff 7) h0
    rw [hPB_coeff7, Polynomial.coeff_zero] at hc
    exact mul_ne_zero (mul_ne_zero (by norm_num) hγ.ne) haEk_sub_ne hc
  let liftTan : ℝ → ℝ := fun t ↦ 2 * Real.arctan t
  let F : Finset ℝ := PB.roots.toFinset.image liftTan
  have hF_card : F.card ≤ 8 :=
    (Finset.card_image_le).trans
      ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' PB).trans hPB_deg))
  refine ⟨F, hF_card, ?_⟩
  rintro ξ ⟨hξ_mem, Ω, hg0, hdy0⟩
  rw [deriv_omegaFieldRHS_y] at hdy0
  rw [omegaFieldRHS_eq] at hg0
  have hhalf_mem : ξ / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hξ_mem.1, Real.pi_pos], by linarith [hξ_mem.2, Real.pi_pos]⟩
  have hcos_half : Real.cos (ξ / 2) ≠ 0 := (Real.cos_pos_of_mem_Ioo hhalf_mem).ne'
  obtain ⟨hsin_t, hcos_t, h1t⟩ := sin_cos_half_angle_identities hcos_half
  set t := Real.tan (ξ / 2)
  set s := Real.sin ξ
  set c := Real.cos ξ
  set R := 2 * a * E - 2 * γ * s * c - 2 * κ * c ^ 2
  set Δ := (2 * a * s) ^ 2 + (2 * lam * c) ^ 2
  have hc_pos : 0 < c := Real.cos_pos_of_mem_Ioo hξ_mem
  have hΔ_pos : 0 < Δ := by
    dsimp [Δ]
    have h2 : 0 < (2 * lam * c) ^ 2 :=
      sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hlam) hc_pos.ne')
    linarith [sq_nonneg (2 * a * s)]
  have heq1 : (2 * a * s) * Real.cos Ω + (2 * lam * c) * Real.sin Ω = R := by
    dsimp [R]; linarith
  have heq2 : (2 * lam * c) * Real.cos Ω - (2 * a * s) * Real.sin Ω = 0 := by linarith
  have hΔX : Δ * Real.cos Ω = 2 * a * s * R := by
    dsimp [Δ]; linear_combination (2 * a * s) * heq1 + (2 * lam * c) * heq2
  have hΔY : Δ * Real.sin Ω = 2 * lam * c * R := by
    dsimp [Δ]; linear_combination (2 * lam * c) * heq1 - (2 * a * s) * heq2
  have hR_sq : R ^ 2 = Δ := by
    have hcsΩ : Real.cos Ω ^ 2 + Real.sin Ω ^ 2 = 1 := Real.cos_sq_add_sin_sq Ω
    have h1 : Δ ^ 2 * (Real.cos Ω ^ 2 + Real.sin Ω ^ 2) = Δ * R ^ 2 := by
      calc
        Δ ^ 2 * (Real.cos Ω ^ 2 + Real.sin Ω ^ 2) =
            (Δ * Real.cos Ω) ^ 2 + (Δ * Real.sin Ω) ^ 2 := by ring
        _ = (2 * a * s * R) ^ 2 + (2 * lam * c * R) ^ 2 := by rw [hΔX, hΔY]
        _ = Δ * R ^ 2 := by dsimp [Δ]; ring
    rw [hcsΩ, mul_one, sq] at h1
    exact mul_left_cancel₀ hΔ_pos.ne' h1.symm
  have hU_eval : U.eval t = (1 + t ^ 2) ^ 2 * R := by
    simp only [U, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_one]
    dsimp [R]; rw [hsin_t, hcos_t]; field_simp [h1t]; ring
  have ht_root : t ∈ PB.roots := by
    rw [Polynomial.mem_roots hPB_ne, Polynomial.IsRoot]
    simp only [PB, Q, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_one]
    rw [hU_eval]
    have hΔ_t : 4 * (1 + t ^ 2) ^ 2 * (4 * a ^ 2 * t ^ 2 + lam ^ 2 * (1 - t ^ 2) ^ 2) =
        (1 + t ^ 2) ^ 4 * Δ := by
      dsimp [Δ]; rw [hsin_t, hcos_t]; field_simp [h1t]; ring
    rw [hΔ_t]
    linear_combination (1 + t ^ 2) ^ 4 * hR_sq
  refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨t, Multiset.mem_toFinset.mpr ht_root, ?_⟩)
  dsimp [liftTan, t]
  rw [Real.arctan_tan hhalf_mem.1 hhalf_mem.2]; ring

private lemma exists_finset_nullclineHoriz_union_vert {a γ κ lam : ℝ}
    (ha : 0 < a) (ha_lt : a < 1 / 2) (hγ : γ < 0) (hκ : IsHalfInt κ) (hlam : lam ≠ 0)
    {E : ℝ} (hE : E ∈ Set.Ioc 0 1) :
    ∃ F : Finset (ℝ × Real.Angle), F.card ≤ 64 ∧
      nullclineHorizSet (omegaFlow a γ κ lam) E ∪
        nullclineVertSet (omegaFlow a γ κ lam) E ⊆ (F : Set (ℝ × Real.Angle)) := by
  classical
  set S : Set (ℝ × Real.Angle) :=
    nullclineHorizSet (omegaFlow a γ κ lam) E ∪ nullclineVertSet (omegaFlow a γ κ lam) E
  obtain ⟨FH, hFH_card, hFH_sub⟩ :=
    exists_finset_fst_nullclineHoriz_Ioo ha ha_lt hγ hκ hlam hE.1 hE.2
  obtain ⟨FV, hFV_card, hFV_sub⟩ :=
    exists_finset_fst_nullclineVert_Ioo ha ha_lt hγ hκ hlam hE.1 hE.2
  let Fξ : Finset ℝ := insert (-(Real.pi / 2)) (insert (Real.pi / 2) (FH ∪ FV))
  have hFξ_card : Fξ.card ≤ 22 := by
    dsimp only [Fξ]
    have h1 := Finset.card_insert_le (-(Real.pi / 2)) (insert (Real.pi / 2) (FH ∪ FV))
    have h2 := Finset.card_insert_le (Real.pi / 2) (FH ∪ FV)
    have h3 := Finset.card_union_le FH FV
    omega
  have hfib_ex : ∀ ξ : ℝ, ∃ Fθ : Finset Real.Angle, Fθ.card ≤ 2 ∧
      (ξ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) →
        { θ : Real.Angle | omegaFieldRHS a γ κ lam E ξ θ.toReal = 0 } ⊆
          (Fθ : Set Real.Angle)) := by
    intro ξ
    by_cases hξ : ξ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)
    · rcases eq_or_lt_of_le hξ.1 with hL | hL
      · obtain ⟨Fθ, hcard, hsub⟩ := exists_finset_angle_of_cos_eq (-E)
        refine ⟨Fθ, hcard, fun _ θ h0 ↦ hsub ?_⟩
        change omegaFieldRHS a γ κ lam E ξ θ.toReal = 0 at h0
        change Real.cos θ.toReal = -E
        rw [← hL, omegaFieldRHS_eq] at h0
        simp only [Real.sin_neg, Real.sin_pi_div_two, Real.cos_neg, Real.cos_pi_div_two] at h0
        nlinarith
      · rcases eq_or_lt_of_le hξ.2 with hR | hR
        · obtain ⟨Fθ, hcard, hsub⟩ := exists_finset_angle_of_cos_eq E
          refine ⟨Fθ, hcard, fun _ θ h0 ↦ hsub ?_⟩
          change omegaFieldRHS a γ κ lam E ξ θ.toReal = 0 at h0
          change Real.cos θ.toReal = E
          rw [hR, omegaFieldRHS_eq] at h0
          simp only [Real.sin_pi_div_two, Real.cos_pi_div_two] at h0
          nlinarith
        · have hC₂ : 2 * lam * Real.cos ξ ≠ 0 :=
            mul_ne_zero (mul_ne_zero two_ne_zero hlam) (Real.cos_pos_of_mem_Ioo ⟨hL, hR⟩).ne'
          obtain ⟨Fθ, hcard, hsub⟩ := exists_finset_angle_of_linear_trig
            (C₁ := 2 * a * Real.sin ξ)
            (C₃ := 2 * γ * Real.sin ξ * Real.cos ξ + 2 * κ * Real.cos ξ ^ 2 - 2 * a * E) hC₂
          refine ⟨Fθ, hcard, fun _ θ h0 ↦ hsub ?_⟩
          change omegaFieldRHS a γ κ lam E ξ θ.toReal = 0 at h0
          change 2 * a * Real.sin ξ * Real.cos θ.toReal +
            2 * lam * Real.cos ξ * Real.sin θ.toReal +
            (2 * γ * Real.sin ξ * Real.cos ξ + 2 * κ * Real.cos ξ ^ 2 - 2 * a * E) = 0
          rw [omegaFieldRHS_eq] at h0
          linarith
    · exact ⟨∅, by simp, fun h ↦ absurd h hξ⟩
  choose Fθ hFθ_card hFθ_sub using hfib_ex
  let F_all : Finset (ℝ × Real.Angle) := Fξ.biUnion fun ξ ↦ (Fθ ξ).image fun θ ↦ (ξ, θ)
  have hcard_all : F_all.card ≤ 64 := by
    have h1 : F_all.card ≤ ∑ ξ ∈ Fξ, ((Fθ ξ).image fun θ ↦ (ξ, θ)).card :=
      Finset.card_biUnion_le
    have h2 : ∑ ξ ∈ Fξ, ((Fθ ξ).image fun θ ↦ (ξ, θ)).card ≤ ∑ _ ∈ Fξ, 2 :=
      Finset.sum_le_sum fun ξ _ ↦ (Finset.card_image_le).trans (hFθ_card ξ)
    have h3 : ∑ _ ∈ Fξ, 2 = Fξ.card * 2 := by simp
    omega
  refine ⟨F_all, hcard_all, ?_⟩
  rintro ⟨ξ, θ⟩ hmem
  have hprop : ξ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) ∧
      omegaFieldRHS a γ κ lam E ξ θ.toReal = 0 ∧
      (deriv (fun x ↦ omegaFieldRHS a γ κ lam E x θ.toReal) ξ = 0 ∨
        deriv (omegaFieldRHS a γ κ lam E ξ) θ.toReal = 0) := by
    rcases hmem with hH | hV
    · obtain ⟨hx, hg, hd⟩ :=
        (mem_omega_nullclineHorizSet_iff_of_coe a γ κ lam E ξ (Real.Angle.coe_toReal θ)).mp hH
      exact ⟨hx, hg, Or.inl hd⟩
    · obtain ⟨hx, hg, hd⟩ :=
        (mem_omega_nullclineVertSet_iff_of_coe a γ κ lam E ξ (Real.Angle.coe_toReal θ)).mp hV
      exact ⟨hx, hg, Or.inr hd⟩
  rcases hprop with ⟨hx_icc, hg0, hder⟩
  have hξ_mem : ξ ∈ Fξ := by
    simp only [Fξ, Finset.mem_insert, Finset.mem_union]
    rcases eq_or_lt_of_le hx_icc.1 with hL | hL
    · left; exact hL.symm
    · rcases eq_or_lt_of_le hx_icc.2 with hR | hR
      · right; left; exact hR
      · right; right
        rcases hder with hdx | hdy
        · left; exact Finset.mem_coe.mp (hFH_sub ⟨⟨hL, hR⟩, θ.toReal, hg0, hdx⟩)
        · right; exact Finset.mem_coe.mp (hFV_sub ⟨⟨hL, hR⟩, θ.toReal, hg0, hdy⟩)
  have hθ_mem : θ ∈ Fθ ξ := Finset.mem_coe.mp (hFθ_sub ξ hx_icc hg0)
  exact Finset.mem_coe.mpr
    (Finset.mem_biUnion.mpr ⟨ξ, hξ_mem, Finset.mem_image.mpr ⟨θ, hθ_mem, rfl⟩⟩)

/-- For all `E ∈ (0, 1]`, the union of horizontal- and vertical-tangent nullcline points of
`omegaFlow a γ κ lam` has cardinality at most `64`. -/
theorem omegaFlow_nullclineHoriz_union_vert_ncard_le {a γ κ lam : ℝ}
    (ha : 0 < a) (ha_lt : a < 1 / 2) (hγ : γ < 0) (hκ : IsHalfInt κ) (hlam : lam ≠ 0)
    {E : ℝ} (hE : E ∈ Set.Ioc 0 1) :
    (nullclineHorizSet (omegaFlow a γ κ lam) E ∪
      nullclineVertSet (omegaFlow a γ κ lam) E).ncard ≤ 64 := by
  obtain ⟨F, hcard, hsub⟩ :=
    exists_finset_nullclineHoriz_union_vert ha ha_lt hγ hκ hlam hE
  exact (Set.ncard_le_ncard hsub F.finite_toSet).trans (by rw [Set.ncard_coe_finset]; exact hcard)

/-- For all `E ∈ (0, 1]`, the union of horizontal- and vertical-tangent nullcline points of
`omegaFlow a γ κ lam` is finite. -/
theorem omegaFlow_nullclineHoriz_union_vert_finite_Ioc {a γ κ lam : ℝ}
    (ha : 0 < a) (ha_lt : a < 1 / 2) (hγ : γ < 0) (hκ : IsHalfInt κ) (hlam : lam ≠ 0)
    {E : ℝ} (hE : E ∈ Set.Ioc 0 1) :
    (nullclineHorizSet (omegaFlow a γ κ lam) E ∪
      nullclineVertSet (omegaFlow a γ κ lam) E).Finite := by
  obtain ⟨F, _, hsub⟩ := exists_finset_nullclineHoriz_union_vert ha ha_lt hγ hκ hlam hE
  exact F.finite_toSet.subset hsub

/-- For `E ∈ (0, 1)`, the union of horizontal- and vertical-tangent nullcline points of
`omegaFlow a γ κ lam` is finite. -/
theorem omegaFlow_nullclineHoriz_union_vert_finite {a γ κ lam : ℝ}
    (ha : 0 < a) (ha_lt : a < 1 / 2) (hγ : γ < 0) (hκ : IsHalfInt κ) (hlam : lam ≠ 0)
    {E : ℝ} (hE : E ∈ Set.Ioo 0 1) :
    (nullclineHorizSet (omegaFlow a γ κ lam) E ∪
      nullclineVertSet (omegaFlow a γ κ lam) E).Finite :=
  omegaFlow_nullclineHoriz_union_vert_finite_Ioc ha ha_lt hγ hκ hlam (Set.Ioo_subset_Ioc_self hE)

/-- Heteroclinic convergence (`IsHeteroclinicCylinderFlow`) holds for `omegaFlow a γ κ lam`
along `xiOfTau`. -/
theorem omegaFlow_isHeteroclinic {a γ κ lam : ℝ}
    (ha : 0 < a) (ha_lt : a < 1 / 2) (hγ : γ < 0) (hκ : IsHalfInt κ) (hlam : lam ≠ 0) :
    IsHeteroclinicCylinderFlow (omegaFlow a γ κ lam) xiOfTau :=
  thm_verification_of_e (omegaFlow_isCylinderReg a γ κ lam)
    (omegaFlow_hasRightwardFlow a γ κ lam) (xiOfTau_isBaseFlow a γ κ lam)
    (omegaFlow_hasCylinderEquilibria ha γ κ lam)
    (fun _ hE ↦ omegaFlow_nullclineHoriz_union_vert_finite ha ha_lt hγ hκ hlam hE)

/-! ### 4. Proposition 3.18: Right-Boundary Negativity at `E = 1` -/

/-- At `E = 1`, there exists `ε > 0` such that `omegaFieldRHS a γ κ lam 1 ξ Ω < 0` on
`(π/2 - ε, π/2) × ℝ`. -/
theorem omega_nhd_pi_half_neg_at_one {a γ κ lam : ℝ} (ha : 0 < a) (hγ : γ < 0) :
    ∃ ε > 0, ∀ ξ ∈ Set.Ioo (Real.pi / 2 - ε) (Real.pi / 2), ∀ Ω : ℝ,
      omegaFieldRHS a γ κ lam 1 ξ Ω < 0 := by
  set C : ℝ := 2 * lam ^ 2 / a + 2 * |κ| + 1
  have hC_pos : 0 < C := by dsimp [C]; positivity
  set ε : ℝ := min 1 (min (Real.pi / 4) ((-γ) / (2 * C)))
  have hε_pos : 0 < ε := lt_min zero_lt_one
    (lt_min (by linarith [Real.pi_pos]) (div_pos (by linarith) (by positivity)))
  refine ⟨ε, hε_pos, fun ξ hξ Ω ↦ ?_⟩
  set δ : ℝ := Real.pi / 2 - ξ
  have hδ_pos : 0 < δ := sub_pos.mpr hξ.2
  have hδ_lt_ε : δ < ε := by dsimp [δ]; linarith [hξ.1]
  have hδ_lt_pi4 : δ < Real.pi / 4 :=
    hδ_lt_ε.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hsin_ξ : Real.sin ξ = Real.cos δ := by
    rw [show ξ = Real.pi / 2 - δ by dsimp [δ]; ring, Real.sin_pi_div_two_sub]
  have hcos_ξ : Real.cos ξ = Real.sin δ := by
    rw [show ξ = Real.pi / 2 - δ by dsimp [δ]; ring, Real.cos_pi_div_two_sub]
  have hcos_ge : (1 : ℝ) / 2 ≤ Real.cos δ := by
    have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi hδ_pos.le (by linarith [Real.pi_pos]) hδ_lt_pi4
    rw [Real.cos_pi_div_four] at hlt
    have h1 : ((1 : ℝ) / 2) ^ 2 < (Real.sqrt 2 / 2) ^ 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  have hcos_le : Real.cos δ ≤ 1 := Real.cos_le_one δ
  have hsin_pos : 0 < Real.sin δ :=
    Real.sin_pos_of_pos_of_lt_pi hδ_pos (by linarith [Real.pi_pos])
  have hsin_le : Real.sin δ ≤ δ := by
    obtain ⟨θ, _, hθ⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos hδ_pos
      Real.continuous_sin.continuousOn (fun x _ ↦ Real.hasDerivAt_sin x)
    rw [Real.sin_zero, sub_zero, sub_zero] at hθ
    have hmul := (div_eq_iff hδ_pos.ne').mp hθ.symm
    nlinarith [Real.cos_le_one θ]
  set s := Real.sin (Ω / 2)
  set c := Real.cos (Ω / 2)
  have hcsΩ : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq (Ω / 2)
  have hcosΩ : Real.cos Ω - 1 = -2 * s ^ 2 := by
    have h2 := Real.cos_two_mul (Ω / 2)
    rw [show 2 * (Ω / 2) = Ω by ring] at h2
    dsimp [s]; linarith
  have hsinΩ : Real.sin Ω = 2 * s * c := by
    have h2 := Real.sin_two_mul (Ω / 2)
    rw [show 2 * (Ω / 2) = Ω by ring] at h2
    exact h2
  have hac_ge : a / 2 ≤ a * Real.cos δ := by
    have h1 := mul_le_mul_of_nonneg_left hcos_ge ha.le
    linarith
  have hquad : 2 * a * Real.cos δ * (Real.cos Ω - 1) + 2 * lam * Real.sin δ * Real.sin Ω ≤
      (2 * lam ^ 2 / a) * Real.sin δ ^ 2 := by
    rw [hcosΩ, hsinΩ]
    set Q := -4 * a * Real.cos δ * s ^ 2 + 4 * lam * Real.sin δ * s * c
    rcases le_or_gt Q 0 with hnp | hpos
    · have hrhs : 0 ≤ (2 * lam ^ 2 / a) * Real.sin δ ^ 2 := by positivity
      dsimp [Q] at hnp
      linarith
    · have hsq_nonneg : 0 ≤ (2 * (a * Real.cos δ) * s - lam * Real.sin δ * c) ^ 2 := sq_nonneg _
      have h1 : (a * Real.cos δ) * Q ≤ lam ^ 2 * Real.sin δ ^ 2 * c ^ 2 := by
        dsimp [Q]; linarith
      have hc_sq_le : c ^ 2 ≤ 1 := by nlinarith [sq_nonneg s]
      have h2 : lam ^ 2 * Real.sin δ ^ 2 * c ^ 2 ≤ lam ^ 2 * Real.sin δ ^ 2 :=
        mul_le_of_le_one_right (by positivity) hc_sq_le
      have h3 : (a / 2) * Q ≤ (a * Real.cos δ) * Q :=
        mul_le_mul_of_nonneg_right hac_ge hpos.le
      have h5 : (a / 2) * Q ≤ lam ^ 2 * Real.sin δ ^ 2 := h3.trans (h1.trans h2)
      have h4 : Q ≤ (2 * lam ^ 2 / a) * Real.sin δ ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ ha]
        linarith
      dsimp [Q] at h4
      linarith
  have hκ_bd : 2 * κ * Real.sin δ ^ 2 ≤ 2 * |κ| * Real.sin δ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self κ]) (sq_nonneg _)
  have hγ_bd : 2 * γ * Real.cos δ * Real.sin δ ≤ γ * Real.sin δ := by
    have h1 : 2 * γ * Real.cos δ ≤ γ := by nlinarith
    exact mul_le_mul_of_nonneg_right h1 hsin_pos.le
  have hsin_sq : Real.sin δ ^ 2 ≤ Real.sin δ * δ := by
    rw [sq]; exact mul_le_mul_of_nonneg_left hsin_le hsin_pos.le
  have hC_δ : C * δ < (-γ) / 2 := by
    have hδ_bound : δ < (-γ) / (2 * C) :=
      hδ_lt_ε.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hmul := (lt_div_iff₀ (by positivity : 0 < 2 * C)).mp hδ_bound
    linarith
  rw [omegaFieldRHS_eq, hsin_ξ, hcos_ξ]
  have hsplit : 2 * a * Real.cos δ * Real.cos Ω + 2 * lam * Real.sin δ * Real.sin Ω +
      2 * γ * Real.cos δ * Real.sin δ + 2 * κ * Real.sin δ ^ 2 - 2 * a * 1 =
      (2 * a * Real.cos δ * (Real.cos Ω - 1) + 2 * lam * Real.sin δ * Real.sin Ω) +
        2 * γ * Real.cos δ * Real.sin δ + 2 * κ * Real.sin δ ^ 2 -
        2 * a * (1 - Real.cos δ) := by ring
  rw [hsplit]
  have ha_cos : 0 ≤ 2 * a * (1 - Real.cos δ) := by nlinarith
  have hcomb : (2 * lam ^ 2 / a + 2 * |κ|) * Real.sin δ ^ 2 ≤ Real.sin δ * (C * δ) := by
    have h1 : 2 * lam ^ 2 / a + 2 * |κ| ≤ C := by dsimp [C]; linarith
    have h2 : (2 * lam ^ 2 / a + 2 * |κ|) * Real.sin δ ^ 2 ≤ C * Real.sin δ ^ 2 :=
      mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    have h3 : C * Real.sin δ ^ 2 ≤ C * (Real.sin δ * δ) :=
      mul_le_mul_of_nonneg_left hsin_sq hC_pos.le
    linarith
  have hfinal : Real.sin δ * (γ + C * δ) < 0 :=
    mul_neg_of_pos_of_neg hsin_pos (by linarith)
  linarith

end

end Papers.arxiv_2112_00073
