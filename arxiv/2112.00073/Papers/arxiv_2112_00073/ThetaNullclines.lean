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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2112_00073.CylinderFlows
public import Papers.arxiv_2112_00073.DiracBoundStates
public import Papers.arxiv_2112_00073.DiracEquations
public import Papers.arxiv_2112_00073.NullclineCriteria

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.ComputeDegree

/-!
# The `Θ`-Cylinder Dynamical System, Equilibria, and Nullcline Cardinality

This module formalizes the first part of Section 3.4 of Kiessling, Ling, and Tahvildar-Zadeh
(2022), `arXiv:2112.00073`:

1. **The `Θ`-cylinder vector field `thetaFlow`**: `V_Θ` on `[0, π] × S¹` with parameter
   `μ = -λ ∈ ℝ`, horizontal field `f(θ) = sin θ`, vertical field `g_μ(θ, Θ) = g_λ(θ, Θ)`,
   regularity `thetaFlow_isCylinderReg`, rightward flow `thetaFlow_hasRightwardFlow`, base flow
   `thetaOfTau_isBaseFlow`, and parameter monotonicity `thetaFlow_isMonotoneInParam`.
2. **Boundary equilibria and Proposition 3.6 (`equi points for Th prop`)**: canonical equilibria
   `thetaY0`, `thetaNMinus`, `thetaSMinus`, `thetaSPlus`, `thetaNPlus` for `κ > 0` and `κ < 0`,
   verification of `HasCylinderEquilibria` (`thetaFlow_hasCylinderEquilibria_pos`,
   `thetaFlow_hasCylinderEquilibria_neg`, `thetaFlow_hasCylinderEquilibria`), and non-membership
   in `ℬ` (`thetaFlow_equilibria_not_mem_nullclineVertSet`).
3. **Lemma 3.7 (`resultant lem for Th`)**: algebraic elimination in `cos θ` establishing
   `Set.ncard (𝒜 ∪ ℬ) ≤ 64` (`thetaFlow_nullclineHoriz_union_vert_ncard_le`) and finiteness
   (`thetaFlow_nullclineHoriz_union_vert_finite`) under the repaired non-degeneracy condition
   `a * E ≠ κ ∨ lam ≠ 0`.

## Main declarations

* `thetaFlow`, `thetaFlow_isCylinderReg`, `thetaFlow_hasRightwardFlow`, `thetaOfTau_isBaseFlow`,
  `thetaFlow_isMonotoneInParam`.
* `thetaY0`, `thetaNMinus`, `thetaSMinus`, `thetaSPlus`, `thetaNPlus`,
  `thetaFlow_hasCylinderEquilibria_pos`, `thetaFlow_hasCylinderEquilibria_neg`,
  `thetaFlow_hasCylinderEquilibria`, `thetaFlow_equilibria_not_mem_nullclineVertSet`.
* `thetaFlow_nullclineHoriz_union_vert_ncard_le`, `thetaFlow_nullclineHoriz_union_vert_finite`.

## Source correspondence

* `Draft3.tex` (`arXiv:2112.00073`), Section 3.4:
  Proposition `\label{equi points for Th prop}` (Prop. 3.6) and Lemma
  `\label{resultant lem for Th}` (Lemma 3.7).
-/

public section

open Filter Real Set Topology

namespace Papers.arxiv_2112_00073

noncomputable section

/-! ### 1. Partial Derivatives and the `Θ`-Cylinder Vector Field -/

/-- Partial derivative with respect to `Θ` of `thetaFieldRHS`. -/
def thetaFieldRHS_derivTheta (a E κ θ Θ : ℝ) : ℝ :=
  2 * a * Real.sin θ * Real.cos θ * Real.sin Θ +
    (2 * a * E * Real.sin θ ^ 2 - 2 * κ) * Real.cos Θ

lemma thetaFieldRHS_derivTheta_def (a E κ θ Θ : ℝ) :
    thetaFieldRHS_derivTheta a E κ θ Θ =
      2 * a * Real.sin θ * Real.cos θ * Real.sin Θ +
        (2 * a * E * Real.sin θ ^ 2 - 2 * κ) * Real.cos Θ := by rfl

/-- Partial derivative with respect to `θ` of `thetaFieldRHS`. -/
def thetaFieldRHS_derivBase (a E lam θ Θ : ℝ) : ℝ :=
  -2 * a * (Real.cos θ ^ 2 - Real.sin θ ^ 2) * Real.cos Θ +
    4 * a * E * Real.sin θ * Real.cos θ * Real.sin Θ + 2 * lam * Real.cos θ

lemma thetaFieldRHS_derivBase_def (a E lam θ Θ : ℝ) :
    thetaFieldRHS_derivBase a E lam θ Θ =
      -2 * a * (Real.cos θ ^ 2 - Real.sin θ ^ 2) * Real.cos Θ +
        4 * a * E * Real.sin θ * Real.cos θ * Real.sin Θ + 2 * lam * Real.cos θ := by rfl

lemma continuous_thetaFieldRHS_derivTheta (a E κ : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ thetaFieldRHS_derivTheta a E κ p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ thetaFieldRHS_derivTheta a E κ p.1 p.2) =
      fun p : ℝ × ℝ ↦ 2 * a * Real.sin p.1 * Real.cos p.1 * Real.sin p.2 +
        (2 * a * E * Real.sin p.1 ^ 2 - 2 * κ) * Real.cos p.2 :=
    funext fun p ↦ thetaFieldRHS_derivTheta_def a E κ p.1 p.2
  rw [heq]
  have h1 : Continuous (fun p : ℝ × ℝ ↦ Real.sin p.1) := Real.continuous_sin.comp continuous_fst
  have h2 : Continuous (fun p : ℝ × ℝ ↦ Real.cos p.1) := Real.continuous_cos.comp continuous_fst
  have h3 : Continuous (fun p : ℝ × ℝ ↦ Real.sin p.2) := Real.continuous_sin.comp continuous_snd
  have h4 : Continuous (fun p : ℝ × ℝ ↦ Real.cos p.2) := Real.continuous_cos.comp continuous_snd
  exact (((continuous_const.mul h1).mul h2).mul h3).add
    (((continuous_const.mul (h1.pow 2)).sub continuous_const).mul h4)

lemma hasDerivAt_thetaFieldRHS_theta_var (a E κ lam θ Θ : ℝ) :
    HasDerivAt (fun Θ' ↦ thetaFieldRHS a E κ lam θ Θ')
      (thetaFieldRHS_derivTheta a E κ θ Θ) Θ := by
  have heq : (fun Θ' ↦ thetaFieldRHS a E κ lam θ Θ') = fun Θ' ↦
      -2 * a * Real.sin θ * Real.cos θ * Real.cos Θ' +
        2 * a * E * Real.sin θ ^ 2 * Real.sin Θ' - 2 * κ * Real.sin Θ' +
        2 * lam * Real.sin θ :=
    funext fun Θ' ↦ thetaFieldRHS_def a E κ lam θ Θ'
  rw [heq]
  have hcos : HasDerivAt (fun Θ' ↦ -2 * a * Real.sin θ * Real.cos θ * Real.cos Θ')
      (-2 * a * Real.sin θ * Real.cos θ * (-Real.sin Θ)) Θ :=
    (Real.hasDerivAt_cos Θ).const_mul _
  have hsin1 : HasDerivAt (fun Θ' ↦ 2 * a * E * Real.sin θ ^ 2 * Real.sin Θ')
      (2 * a * E * Real.sin θ ^ 2 * Real.cos Θ) Θ :=
    (Real.hasDerivAt_sin Θ).const_mul _
  have hsin2 : HasDerivAt (fun Θ' ↦ 2 * κ * Real.sin Θ') (2 * κ * Real.cos Θ) Θ :=
    (Real.hasDerivAt_sin Θ).const_mul _
  have hconst : HasDerivAt (fun _ : ℝ ↦ 2 * lam * Real.sin θ) 0 Θ := hasDerivAt_const Θ _
  refine (((hcos.add hsin1).sub hsin2).add hconst).congr_deriv ?_
  rw [thetaFieldRHS_derivTheta_def]
  ring

lemma deriv_thetaFieldRHS_theta_var (a E κ lam θ Θ : ℝ) :
    deriv (fun Θ' ↦ thetaFieldRHS a E κ lam θ Θ') Θ =
      thetaFieldRHS_derivTheta a E κ θ Θ :=
  (hasDerivAt_thetaFieldRHS_theta_var a E κ lam θ Θ).deriv

lemma hasDerivAt_thetaFieldRHS_base_var (a E κ lam θ Θ : ℝ) :
    HasDerivAt (fun θ' ↦ thetaFieldRHS a E κ lam θ' Θ)
      (thetaFieldRHS_derivBase a E lam θ Θ) θ := by
  have heq : (fun θ' ↦ thetaFieldRHS a E κ lam θ' Θ) = fun θ' ↦
      -2 * a * Real.sin θ' * Real.cos θ' * Real.cos Θ +
        2 * a * E * Real.sin θ' ^ 2 * Real.sin Θ - 2 * κ * Real.sin Θ +
        2 * lam * Real.sin θ' :=
    funext fun θ' ↦ thetaFieldRHS_def a E κ lam θ' Θ
  rw [heq]
  have hsc : HasDerivAt (fun θ' ↦ Real.sin θ' * Real.cos θ')
      (Real.cos θ * Real.cos θ + Real.sin θ * (-Real.sin θ)) θ :=
    (Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_cos θ)
  have ht1 : HasDerivAt (fun θ' ↦ -2 * a * Real.sin θ' * Real.cos θ' * Real.cos Θ)
      (-2 * a * Real.cos Θ * (Real.cos θ * Real.cos θ + Real.sin θ * (-Real.sin θ))) θ :=
    (hsc.const_mul (-2 * a * Real.cos Θ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by ring)
  have hsin2 : HasDerivAt (fun θ' ↦ Real.sin θ' ^ 2) (2 * Real.sin θ ^ 1 * Real.cos θ) θ :=
    (Real.hasDerivAt_sin θ).pow 2
  have ht2 : HasDerivAt (fun θ' ↦ 2 * a * E * Real.sin θ' ^ 2 * Real.sin Θ)
      (2 * a * E * Real.sin Θ * (2 * Real.sin θ ^ 1 * Real.cos θ)) θ :=
    (hsin2.const_mul (2 * a * E * Real.sin Θ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by ring)
  have ht3 : HasDerivAt (fun _ : ℝ ↦ 2 * κ * Real.sin Θ) 0 θ := hasDerivAt_const θ _
  have ht4 : HasDerivAt (fun θ' ↦ 2 * lam * Real.sin θ') (2 * lam * Real.cos θ) θ :=
    (Real.hasDerivAt_sin θ).const_mul (2 * lam)
  refine (((ht1.add ht2).sub ht3).add ht4).congr_deriv ?_
  rw [thetaFieldRHS_derivBase_def]
  ring

lemma deriv_thetaFieldRHS_base_var (a E κ lam θ Θ : ℝ) :
    deriv (fun θ' ↦ thetaFieldRHS a E κ lam θ' Θ) θ =
      thetaFieldRHS_derivBase a E lam θ Θ :=
  (hasDerivAt_thetaFieldRHS_base_var a E κ lam θ Θ).deriv

/-- The `Θ`-cylinder vector field on `[0, π] × S¹` parameterized by `μ = -λ ∈ ℝ`. -/
def thetaFlow (a E κ : ℝ) : CylinderVectorField where
  xMinus := 0
  xPlus := Real.pi
  f := Real.sin
  g := fun μ θ Θ ↦ thetaFieldRHS a E κ (-μ) θ Θ
  I := Set.univ

lemma thetaFlow_def (a E κ : ℝ) :
    thetaFlow a E κ =
      { xMinus := 0
        xPlus := Real.pi
        f := Real.sin
        g := fun μ θ Θ ↦ thetaFieldRHS a E κ (-μ) θ Θ
        I := Set.univ } := by rfl

@[simp]
lemma thetaFlow_xMinus (a E κ : ℝ) : (thetaFlow a E κ).xMinus = 0 := by rfl

@[simp]
lemma thetaFlow_xPlus (a E κ : ℝ) : (thetaFlow a E κ).xPlus = Real.pi := by rfl

@[simp]
lemma thetaFlow_f (a E κ : ℝ) : (thetaFlow a E κ).f = Real.sin := by rfl

@[simp]
lemma thetaFlow_g (a E κ : ℝ) (μ θ Θ : ℝ) :
    (thetaFlow a E κ).g μ θ Θ = thetaFieldRHS a E κ (-μ) θ Θ := by rfl

@[simp]
lemma thetaFlow_I (a E κ : ℝ) : (thetaFlow a E κ).I = Set.univ := by rfl

lemma deriv_thetaFlow_g_theta (a E κ μ θ Θ : ℝ) :
    deriv ((thetaFlow a E κ).g μ θ) Θ = thetaFieldRHS_derivTheta a E κ θ Θ := by
  have hg : (thetaFlow a E κ).g μ θ = fun Θ' ↦ thetaFieldRHS a E κ (-μ) θ Θ' :=
    funext (thetaFlow_g a E κ μ θ)
  rw [hg, deriv_thetaFieldRHS_theta_var]

lemma deriv_thetaFlow_g_base (a E κ μ θ Θ : ℝ) :
    deriv (fun θ' ↦ (thetaFlow a E κ).g μ θ' Θ) θ =
      thetaFieldRHS_derivBase a E (-μ) θ Θ := by
  have hg : (fun θ' ↦ (thetaFlow a E κ).g μ θ' Θ) =
      fun θ' ↦ thetaFieldRHS a E κ (-μ) θ' Θ :=
    funext fun θ' ↦ thetaFlow_g a E κ μ θ' Θ
  rw [hg, deriv_thetaFieldRHS_base_var]

lemma thetaFlow_isCylinderReg (a E κ : ℝ) : IsCylinderReg (thetaFlow a E κ) where
  x_lt := Real.pi_pos
  I_nonempty := Set.univ_nonempty
  I_convex := convex_univ
  I_int_nonempty := by simp
  f_smooth := Real.contDiff_sin
  g_smooth := fun μ _ ↦ by
    have heq : (fun p : ℝ × ℝ ↦ (thetaFlow a E κ).g μ p.1 p.2) = fun p : ℝ × ℝ ↦
        -2 * a * Real.sin p.1 * Real.cos p.1 * Real.cos p.2 +
          2 * a * E * Real.sin p.1 ^ 2 * Real.sin p.2 - 2 * κ * Real.sin p.2 +
          2 * (-μ) * Real.sin p.1 :=
      funext fun p ↦ (thetaFlow_g a E κ μ p.1 p.2).trans (thetaFieldRHS_def a E κ (-μ) p.1 p.2)
    rw [heq]
    have hs1 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ Real.sin p.1) := Real.contDiff_sin.comp contDiff_fst
    have hc1 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ Real.cos p.1) := Real.contDiff_cos.comp contDiff_fst
    have hs2 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ Real.sin p.2) := Real.contDiff_sin.comp contDiff_snd
    have hc2 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ Real.cos p.2) := Real.contDiff_cos.comp contDiff_snd
    exact (((((contDiff_const.mul hs1).mul hc1).mul hc2).add
      ((contDiff_const.mul (hs1.pow 2)).mul hs2)).sub (contDiff_const.mul hs2)).add
      (contDiff_const.mul hs1)
  g_periodic := fun μ _ θ Θ ↦ by
    rw [thetaFlow_g, thetaFlow_g, thetaFieldRHS_def, thetaFieldRHS_def,
      Real.sin_add_two_pi, Real.cos_add_two_pi]
  g_contOn := by
    have heq : (fun p : ℝ × ℝ × ℝ ↦ (thetaFlow a E κ).g p.1 p.2.1 p.2.2) = fun p : ℝ × ℝ × ℝ ↦
        -2 * a * Real.sin p.2.1 * Real.cos p.2.1 * Real.cos p.2.2 +
          2 * a * E * Real.sin p.2.1 ^ 2 * Real.sin p.2.2 - 2 * κ * Real.sin p.2.2 +
          2 * (-p.1) * Real.sin p.2.1 :=
      funext fun p ↦
        (thetaFlow_g a E κ p.1 p.2.1 p.2.2).trans (thetaFieldRHS_def a E κ (-p.1) p.2.1 p.2.2)
    rw [heq]
    have h1 : Continuous (fun p : ℝ × ℝ × ℝ ↦ Real.sin p.2.1) :=
      Real.continuous_sin.comp (continuous_fst.comp continuous_snd)
    have h2 : Continuous (fun p : ℝ × ℝ × ℝ ↦ Real.cos p.2.1) :=
      Real.continuous_cos.comp (continuous_fst.comp continuous_snd)
    have h3 : Continuous (fun p : ℝ × ℝ × ℝ ↦ Real.sin p.2.2) :=
      Real.continuous_sin.comp (continuous_snd.comp continuous_snd)
    have h4 : Continuous (fun p : ℝ × ℝ × ℝ ↦ Real.cos p.2.2) :=
      Real.continuous_cos.comp (continuous_snd.comp continuous_snd)
    have h5 : Continuous (fun p : ℝ × ℝ × ℝ ↦ -p.1) := continuous_fst.neg
    exact (((((continuous_const.mul h1).mul h2).mul h4).add
      ((continuous_const.mul (h1.pow 2)).mul h3)).sub (continuous_const.mul h3)).add
      ((continuous_const.mul h5).mul h1) |>.continuousOn
  g_deriv_y_contOn := by
    have heq : (fun p : ℝ × ℝ × ℝ ↦ deriv ((thetaFlow a E κ).g p.1 p.2.1) p.2.2) =
        fun p : ℝ × ℝ × ℝ ↦ thetaFieldRHS_derivTheta a E κ p.2.1 p.2.2 :=
      funext fun p ↦ deriv_thetaFlow_g_theta a E κ p.1 p.2.1 p.2.2
    rw [heq]
    exact ((continuous_thetaFieldRHS_derivTheta a E κ).comp continuous_snd).continuousOn

lemma thetaFlow_hasRightwardFlow (a E κ : ℝ) : HasRightwardFlow (thetaFlow a E κ) where
  f_xMinus := by rw [thetaFlow_f, thetaFlow_xMinus, Real.sin_zero]
  f_xPlus := by rw [thetaFlow_f, thetaFlow_xPlus, Real.sin_pi]
  f_pos := fun θ hθ ↦ by
    rw [thetaFlow_xMinus, thetaFlow_xPlus] at hθ
    rw [thetaFlow_f]
    exact Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  deriv_xMinus_nonneg := by
    rw [thetaFlow_f, thetaFlow_xMinus, Real.deriv_sin, Real.cos_zero]
    norm_num
  deriv_xPlus_nonpos := by
    rw [thetaFlow_f, thetaFlow_xPlus, Real.deriv_sin, Real.cos_pi]
    norm_num

lemma thetaOfTau_isBaseFlow (a E κ : ℝ) : IsBaseFlow (thetaFlow a E κ) thetaOfTau where
  hasDeriv := fun τ ↦ by rw [thetaFlow_f]; exact hasDerivAt_thetaOfTau τ
  mem_Ioo := fun τ ↦ by rw [thetaFlow_xMinus, thetaFlow_xPlus]; exact thetaOfTau_mem_Ioo τ
  tendsto_bot := by rw [thetaFlow_xMinus]; exact tendsto_thetaOfTau_atBot
  tendsto_top := by rw [thetaFlow_xPlus]; exact tendsto_thetaOfTau_atTop

lemma thetaFlow_isMonotoneInParam (a E κ : ℝ) : IsMonotoneInParam (thetaFlow a E κ) := by
  have hd_all : ∀ θ Θ μ : ℝ,
      HasDerivAt (fun m ↦ (thetaFlow a E κ).g m θ Θ) (-2 * Real.sin θ) μ := by
    intro θ Θ μ
    have h1 : HasDerivAt (fun m : ℝ ↦ -m) (-1) μ := hasDerivAt_neg μ
    have h2 := (h1.const_mul (2 * Real.sin θ)).const_add
      (-2 * a * Real.sin θ * Real.cos θ * Real.cos Θ +
        2 * a * E * Real.sin θ ^ 2 * Real.sin Θ - 2 * κ * Real.sin Θ)
    refine (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun m ↦ ?_)).congr_deriv (by ring)
    rw [thetaFlow_g, thetaFieldRHS_def]
    ring
  refine isMonotoneInParam_of_deriv_nonpos (thetaFlow a E κ)
    (by rw [thetaFlow_I]; exact convex_univ) (fun θ _ Θ μ _ ↦ ?_) (fun θ hθ Θ μ _ ↦ ?_)
  · rw [(hd_all θ Θ μ).deriv]
    exact (hd_all θ Θ μ).hasDerivWithinAt
  · rw [thetaFlow_xMinus, thetaFlow_xPlus] at hθ
    rw [(hd_all θ Θ μ).deriv]
    have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
    linarith

/-! ### 2. Boundary Equilibria and Proposition 3.6 -/

/-- Fundamental-domain base height for `thetaFlow`: `-π` when `κ > 0`, and `0` when `κ < 0`. -/
def thetaY0 (κ : ℝ) : ℝ :=
  if 0 < κ then -Real.pi else 0

/-- Left boundary source equilibrium height for `thetaFlow`. -/
def thetaNMinus (κ : ℝ) (_ : ℝ) : ℝ :=
  if 0 < κ then -Real.pi else 0

/-- Left boundary saddle equilibrium height for `thetaFlow`. -/
def thetaSMinus (κ : ℝ) (_ : ℝ) : ℝ :=
  if 0 < κ then 0 else Real.pi

/-- Right boundary saddle equilibrium height for `thetaFlow`. -/
def thetaSPlus (κ : ℝ) (_ : ℝ) : ℝ :=
  if 0 < κ then -Real.pi else 0

/-- Right boundary sink equilibrium height for `thetaFlow`. -/
def thetaNPlus (κ : ℝ) (_ : ℝ) : ℝ :=
  if 0 < κ then 0 else Real.pi

lemma thetaY0_def (κ : ℝ) : thetaY0 κ = if 0 < κ then -Real.pi else 0 := by rfl
lemma thetaNMinus_def (κ μ : ℝ) : thetaNMinus κ μ = if 0 < κ then -Real.pi else 0 := by rfl
lemma thetaSMinus_def (κ μ : ℝ) : thetaSMinus κ μ = if 0 < κ then 0 else Real.pi := by rfl
lemma thetaSPlus_def (κ μ : ℝ) : thetaSPlus κ μ = if 0 < κ then -Real.pi else 0 := by rfl
lemma thetaNPlus_def (κ μ : ℝ) : thetaNPlus κ μ = if 0 < κ then 0 else Real.pi := by rfl

@[simp]
lemma thetaY0_pos {κ : ℝ} (hκ : 0 < κ) : thetaY0 κ = -Real.pi := by
  rw [thetaY0_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hκ h

@[simp]
lemma thetaY0_neg {κ : ℝ} (hκ : κ < 0) : thetaY0 κ = 0 := by
  rw [thetaY0_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hκ.le)

@[simp]
lemma thetaNMinus_pos {κ : ℝ} (hκ : 0 < κ) (μ : ℝ) : thetaNMinus κ μ = -Real.pi := by
  rw [thetaNMinus_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hκ h

@[simp]
lemma thetaNMinus_neg {κ : ℝ} (hκ : κ < 0) (μ : ℝ) : thetaNMinus κ μ = 0 := by
  rw [thetaNMinus_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hκ.le)

@[simp]
lemma thetaSMinus_pos {κ : ℝ} (hκ : 0 < κ) (μ : ℝ) : thetaSMinus κ μ = 0 := by
  rw [thetaSMinus_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hκ h

@[simp]
lemma thetaSMinus_neg {κ : ℝ} (hκ : κ < 0) (μ : ℝ) : thetaSMinus κ μ = Real.pi := by
  rw [thetaSMinus_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hκ.le)

@[simp]
lemma thetaSPlus_pos {κ : ℝ} (hκ : 0 < κ) (μ : ℝ) : thetaSPlus κ μ = -Real.pi := by
  rw [thetaSPlus_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hκ h

@[simp]
lemma thetaSPlus_neg {κ : ℝ} (hκ : κ < 0) (μ : ℝ) : thetaSPlus κ μ = 0 := by
  rw [thetaSPlus_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hκ.le)

@[simp]
lemma thetaNPlus_pos {κ : ℝ} (hκ : 0 < κ) (μ : ℝ) : thetaNPlus κ μ = 0 := by
  rw [thetaNPlus_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hκ h

@[simp]
lemma thetaNPlus_neg {κ : ℝ} (hκ : κ < 0) (μ : ℝ) : thetaNPlus κ μ = Real.pi := by
  rw [thetaNPlus_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hκ.le)

private lemma sin_eq_zero_iff_angle_eq_zero_or_pi (Θ : ℝ) :
    Real.sin Θ = 0 ↔ (Θ : Real.Angle) = ((0 : ℝ) : Real.Angle) ∨
      (Θ : Real.Angle) = (Real.pi : Real.Angle) := by
  rw [← Real.Angle.sin_coe, Real.Angle.sin_eq_zero_iff, Real.Angle.coe_zero]

private lemma sin_eq_zero_iff_angle_eq_neg_pi_or_zero (Θ : ℝ) :
    Real.sin Θ = 0 ↔ (Θ : Real.Angle) = ((-Real.pi : ℝ) : Real.Angle) ∨
      (Θ : Real.Angle) = ((0 : ℝ) : Real.Angle) := by
  rw [sin_eq_zero_iff_angle_eq_zero_or_pi, Real.Angle.coe_neg, Real.Angle.neg_coe_pi, or_comm]

lemma thetaFieldRHS_at_zero (a E κ lam Θ : ℝ) :
    thetaFieldRHS a E κ lam 0 Θ = -2 * κ * Real.sin Θ := by
  rw [thetaFieldRHS_def]
  simp

lemma thetaFieldRHS_at_pi (a E κ lam Θ : ℝ) :
    thetaFieldRHS a E κ lam Real.pi Θ = -2 * κ * Real.sin Θ := by
  rw [thetaFieldRHS_def]
  simp

/-- Hyperbolic boundary equilibrium structure for `thetaFlow` when `κ > 0`. -/
theorem thetaFlow_hasCylinderEquilibria_pos (a E : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    HasCylinderEquilibria (thetaFlow a E κ) (-Real.pi) (fun _ ↦ -Real.pi)
      (fun _ ↦ 0) (fun _ ↦ -Real.pi) (fun _ ↦ 0) where
  fund_left := fun _ _ ↦ ⟨le_rfl, by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  fund_right := fun _ _ ↦ ⟨le_rfl, by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  eq_left_iff := fun μ _ Θ ↦ by
    rw [thetaFlow_xMinus, thetaFlow_g, thetaFieldRHS_at_zero, mul_eq_zero,
      or_iff_right (by linarith), sin_eq_zero_iff_angle_eq_neg_pi_or_zero]
  eq_right_iff := fun μ _ Θ ↦ by
    rw [thetaFlow_xPlus, thetaFlow_g, thetaFieldRHS_at_pi, mul_eq_zero,
      or_iff_right (by linarith), sin_eq_zero_iff_angle_eq_neg_pi_or_zero]
  deriv_nMinus_pos := fun μ _ ↦ by
    rw [thetaFlow_xMinus, deriv_thetaFlow_g_theta, thetaFieldRHS_derivTheta_def,
      Real.sin_zero, Real.cos_neg, Real.cos_pi]
    linarith
  deriv_sMinus_neg := fun μ _ ↦ by
    rw [thetaFlow_xMinus, deriv_thetaFlow_g_theta, thetaFieldRHS_derivTheta_def,
      Real.sin_zero, Real.cos_zero]
    linarith
  deriv_nPlus_neg := fun μ _ ↦ by
    rw [thetaFlow_xPlus, deriv_thetaFlow_g_theta, thetaFieldRHS_derivTheta_def,
      Real.sin_pi, Real.cos_zero]
    linarith
  deriv_sPlus_pos := fun μ _ ↦ by
    rw [thetaFlow_xPlus, deriv_thetaFlow_g_theta, thetaFieldRHS_derivTheta_def,
      Real.sin_pi, Real.cos_neg, Real.cos_pi]
    linarith

/-- Hyperbolic boundary equilibrium structure for `thetaFlow` when `κ < 0`. -/
theorem thetaFlow_hasCylinderEquilibria_neg (a E : ℝ) {κ : ℝ} (hκ : κ < 0) :
    HasCylinderEquilibria (thetaFlow a E κ) 0 (fun _ ↦ 0)
      (fun _ ↦ Real.pi) (fun _ ↦ 0) (fun _ ↦ Real.pi) where
  fund_left := fun _ _ ↦ ⟨le_rfl, Real.pi_pos, by linarith [Real.pi_pos]⟩
  fund_right := fun _ _ ↦ ⟨le_rfl, Real.pi_pos, by linarith [Real.pi_pos]⟩
  eq_left_iff := fun μ _ Θ ↦ by
    rw [thetaFlow_xMinus, thetaFlow_g, thetaFieldRHS_at_zero, mul_eq_zero,
      or_iff_right (by linarith), sin_eq_zero_iff_angle_eq_zero_or_pi]
  eq_right_iff := fun μ _ Θ ↦ by
    rw [thetaFlow_xPlus, thetaFlow_g, thetaFieldRHS_at_pi, mul_eq_zero,
      or_iff_right (by linarith), sin_eq_zero_iff_angle_eq_zero_or_pi]
  deriv_nMinus_pos := fun μ _ ↦ by
    rw [thetaFlow_xMinus, deriv_thetaFlow_g_theta, thetaFieldRHS_derivTheta_def,
      Real.sin_zero, Real.cos_zero]
    linarith
  deriv_sMinus_neg := fun μ _ ↦ by
    rw [thetaFlow_xMinus, deriv_thetaFlow_g_theta, thetaFieldRHS_derivTheta_def,
      Real.sin_zero, Real.cos_pi]
    linarith
  deriv_nPlus_neg := fun μ _ ↦ by
    rw [thetaFlow_xPlus, deriv_thetaFlow_g_theta, thetaFieldRHS_derivTheta_def,
      Real.sin_pi, Real.cos_pi]
    linarith
  deriv_sPlus_pos := fun μ _ ↦ by
    rw [thetaFlow_xPlus, deriv_thetaFlow_g_theta, thetaFieldRHS_derivTheta_def,
      Real.sin_pi, Real.cos_zero]
    linarith

/-- Unified hyperbolic boundary equilibrium structure for `thetaFlow` whenever `κ ≠ 0`. -/
theorem thetaFlow_hasCylinderEquilibria (a E : ℝ) {κ : ℝ} (hκ : κ ≠ 0) :
    HasCylinderEquilibria (thetaFlow a E κ) (thetaY0 κ) (thetaNMinus κ)
      (thetaSMinus κ) (thetaSPlus κ) (thetaNPlus κ) := by
  rcases hκ.lt_or_gt with hneg | hpos
  · have hnm : thetaNMinus κ = fun _ ↦ 0 := funext (thetaNMinus_neg hneg)
    have hsm : thetaSMinus κ = fun _ ↦ Real.pi := funext (thetaSMinus_neg hneg)
    have hsp : thetaSPlus κ = fun _ ↦ 0 := funext (thetaSPlus_neg hneg)
    have hnp : thetaNPlus κ = fun _ ↦ Real.pi := funext (thetaNPlus_neg hneg)
    rw [thetaY0_neg hneg, hnm, hsm, hsp, hnp]
    exact thetaFlow_hasCylinderEquilibria_neg a E hneg
  · have hnm : thetaNMinus κ = fun _ ↦ -Real.pi := funext (thetaNMinus_pos hpos)
    have hsm : thetaSMinus κ = fun _ ↦ 0 := funext (thetaSMinus_pos hpos)
    have hsp : thetaSPlus κ = fun _ ↦ -Real.pi := funext (thetaSPlus_pos hpos)
    have hnp : thetaNPlus κ = fun _ ↦ 0 := funext (thetaNPlus_pos hpos)
    rw [thetaY0_pos hpos, hnm, hsm, hsp, hnp]
    exact thetaFlow_hasCylinderEquilibria_pos a E hpos

/-- The four boundary equilibria of `thetaFlow` do not lie in the vertical-tangent nullcline
set. -/
theorem thetaFlow_equilibria_not_mem_nullclineVertSet (a E : ℝ) {κ : ℝ} (hκ : κ ≠ 0) (lam : ℝ) :
    (0, (thetaNMinus κ (-lam) : Real.Angle)) ∉ nullclineVertSet (thetaFlow a E κ) (-lam) ∧
    (0, (thetaSMinus κ (-lam) : Real.Angle)) ∉ nullclineVertSet (thetaFlow a E κ) (-lam) ∧
    (Real.pi, (thetaSPlus κ (-lam) : Real.Angle)) ∉ nullclineVertSet (thetaFlow a E κ) (-lam) ∧
    (Real.pi, (thetaNPlus κ (-lam) : Real.Angle)) ∉ nullclineVertSet (thetaFlow a E κ) (-lam) := by
  have hreg := thetaFlow_isCylinderReg a E κ
  have heq := thetaFlow_hasCylinderEquilibria a E hκ
  exact ⟨not_mem_nullclineVertSet_of_deriv_ne_zero hreg (mem_univ _)
      (heq.deriv_nMinus_pos (-lam) (mem_univ _)).ne',
    not_mem_nullclineVertSet_of_deriv_ne_zero hreg (mem_univ _)
      (heq.deriv_sMinus_neg (-lam) (mem_univ _)).ne,
    not_mem_nullclineVertSet_of_deriv_ne_zero hreg (mem_univ _)
      (heq.deriv_sPlus_pos (-lam) (mem_univ _)).ne',
    not_mem_nullclineVertSet_of_deriv_ne_zero hreg (mem_univ _)
      (heq.deriv_nPlus_neg (-lam) (mem_univ _)).ne⟩

/-! ### 3. Lemma 3.7: Nullcline Cardinality Bound `Set.ncard (𝒜 ∪ ℬ) ≤ 64` -/

private lemma angle_eq_of_cos_eq_and_sin_eq {α β : Real.Angle}
    (hc : α.cos = β.cos) (hs : α.sin = β.sin) : α = β := by
  have hc' : Real.cos α.toReal = Real.cos β.toReal := by
    rwa [← Real.Angle.cos_coe, ← Real.Angle.cos_coe, Real.Angle.coe_toReal,
      Real.Angle.coe_toReal]
  rcases Real.Angle.cos_eq_iff_coe_eq_or_eq_neg.mp hc' with heq | hneg
  · simpa [Real.Angle.coe_toReal] using heq
  · have hneg' : α = -β := by simpa [Real.Angle.coe_toReal] using hneg
    have hs0 : β.sin = 0 := by
      have h1 : α.sin = -β.sin := by rw [hneg', Real.Angle.sin_neg]
      linarith
    rcases Real.Angle.sin_eq_zero_iff.mp hs0 with rfl | rfl
    · simp [hneg']
    · rw [hneg', Real.Angle.neg_coe_pi]

private def angleOfCosSin (x y : ℝ) : Real.Angle := by
  classical
  exact if h : ∃ β : Real.Angle, β.cos = x ∧ β.sin = y then Classical.choose h else 0

private lemma eq_angleOfCosSin {α : Real.Angle} {x y : ℝ}
    (hx : α.cos = x) (hy : α.sin = y) : α = angleOfCosSin x y := by
  dsimp only [angleOfCosSin]
  split_ifs with hex
  · obtain ⟨hc, hs⟩ := Classical.choose_spec hex
    exact angle_eq_of_cos_eq_and_sin_eq (hx.trans hc.symm) (hy.trans hs.symm)
  · exact absurd ⟨α, hx, hy⟩ hex

private def linTrigAnglePos (X Y Z : ℝ) : Real.Angle :=
  let R2 := X ^ 2 + Y ^ 2
  let r := Real.sqrt (R2 - Z ^ 2)
  angleOfCosSin ((X * Z - Y * r) / R2) ((Y * Z + X * r) / R2)

private def linTrigAngleNeg (X Y Z : ℝ) : Real.Angle :=
  let R2 := X ^ 2 + Y ^ 2
  let r := Real.sqrt (R2 - Z ^ 2)
  angleOfCosSin ((X * Z + Y * r) / R2) ((Y * Z - X * r) / R2)

private lemma eq_linTrigAngle_of_linear {α : Real.Angle} {X Y Z : ℝ}
    (hR2 : X ^ 2 + Y ^ 2 ≠ 0) (hlin : X * α.cos + Y * α.sin = Z) :
    α = linTrigAnglePos X Y Z ∨ α = linTrigAngleNeg X Y Z := by
  set R2 : ℝ := X ^ 2 + Y ^ 2
  set W : ℝ := -Y * α.cos + X * α.sin
  have hcs : α.cos ^ 2 + α.sin ^ 2 = 1 := by
    rw [← Real.Angle.coe_toReal α, Real.Angle.cos_coe, Real.Angle.sin_coe]
    exact Real.cos_sq_add_sin_sq α.toReal
  have hW_sq : W ^ 2 = R2 - Z ^ 2 := by
    rw [← hlin]
    dsimp only [W, R2]
    linear_combination (X ^ 2 + Y ^ 2) * hcs
  set r : ℝ := Real.sqrt (R2 - Z ^ 2)
  have hr_sq : r ^ 2 = W ^ 2 := by
    dsimp only [r]
    rw [Real.sq_sqrt (hW_sq ▸ sq_nonneg W), ← hW_sq]
  have hcos_eq : α.cos = (X * Z - Y * W) / R2 := by
    rw [eq_div_iff hR2]
    dsimp only [W, R2]
    rw [← hlin]
    ring
  have hsin_eq : α.sin = (Y * Z + X * W) / R2 := by
    rw [eq_div_iff hR2]
    dsimp only [W, R2]
    rw [← hlin]
    ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hr_sq.symm with hW | hW
  · left
    exact eq_angleOfCosSin (by rw [hcos_eq, hW]) (by rw [hsin_eq, hW])
  · right
    exact eq_angleOfCosSin (by rw [hcos_eq, hW]; ring) (by rw [hsin_eq, hW]; ring)

private lemma roots_toFinset_card_le {P : Polynomial ℝ} {n : ℕ} (hdeg : P.natDegree ≤ n) :
    P.roots.toFinset.card ≤ n :=
  (Multiset.toFinset_card_le P.roots).trans ((Polynomial.card_roots' P).trans hdeg)

private lemma mem_roots_toFinset_of_eval_eq_zero {P : Polynomial ℝ} {c : ℝ}
    (hP : P ≠ 0) (hev : P.eval c = 0) : c ∈ P.roots.toFinset := by
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot.def]
  exact hev

private lemma exists_finset_superset_nullclines {a E κ lam : ℝ} (ha : a ≠ 0) (hκ : κ ≠ 0)
    (hnd : a * E ≠ κ ∨ lam ≠ 0) :
    ∃ F : Finset (ℝ × Real.Angle),
      (nullclineHorizSet (thetaFlow a E κ) (-lam) ∪
        nullclineVertSet (thetaFlow a E κ) (-lam)) ⊆ (F : Set (ℝ × Real.Angle)) ∧
      F.card ≤ 64 := by
  classical
  have hreg := thetaFlow_isCylinderReg a E κ
  let PB : Polynomial ℝ :=
    Polynomial.C (4 * a ^ 2) * (1 - Polynomial.X ^ 2) * Polynomial.X ^ 2 +
      (Polynomial.C (2 * a * E) * (1 - Polynomial.X ^ 2) - Polynomial.C (2 * κ)) ^ 2 -
      Polynomial.C (4 * lam ^ 2) * (1 - Polynomial.X ^ 2)
  let PD : Polynomial ℝ :=
    Polynomial.C (2 * κ - a * E) * (1 - Polynomial.X ^ 2) - Polynomial.C κ
  let PA : Polynomial ℝ :=
    Polynomial.C (lam ^ 2) * Polynomial.X ^ 2 *
      (Polynomial.C (a * E) * (1 - Polynomial.X ^ 2) + Polynomial.C κ) ^ 2 +
      Polynomial.C (a ^ 2 * lam ^ 2) * (1 - Polynomial.X ^ 2) ^ 3 -
      Polynomial.C (a ^ 2) *
        (Polynomial.C (2 * κ - a * E) * (1 - Polynomial.X ^ 2) - Polynomial.C κ) ^ 2
  have hPB_ne : PB ≠ 0 := by
    intro h0
    have hev := congrArg (fun p : Polynomial ℝ ↦ p.eval 1) h0
    simp only [PB, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_zero] at hev
    have hκ2 : 4 * κ ^ 2 = 0 := by linarith
    exact hκ (sq_eq_zero_iff.mp ((mul_eq_zero.mp hκ2).resolve_left (by norm_num)))
  have hPD_ne : PD ≠ 0 := by
    intro h0
    have hev := congrArg (fun p : Polynomial ℝ ↦ p.eval 1) h0
    simp only [PD, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_zero] at hev
    exact hκ (neg_eq_zero.mp (by linarith : -κ = 0))
  have hPA_ne : PA ≠ 0 := by
    intro h0
    have hev1 := congrArg (fun p : Polynomial ℝ ↦ p.eval 1) h0
    have hev0 := congrArg (fun p : Polynomial ℝ ↦ p.eval 0) h0
    have hev2 := congrArg (fun p : Polynomial ℝ ↦ p.eval 2) h0
    have hev3 := congrArg (fun p : Polynomial ℝ ↦ p.eval 3) h0
    simp only [PA, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_zero] at hev1 hev0 hev2 hev3
    have hlam_sq : lam ^ 2 = a ^ 2 := by
      have hprod : κ ^ 2 * (lam ^ 2 - a ^ 2) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (pow_ne_zero 2 hκ))
    rw [hlam_sq] at hev0 hev2 hev3
    have hcomb : 360 * a ^ 2 * κ ^ 2 = 0 := by
      linear_combination 80 * hev0 - 16 * hev2 + hev3
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 ha)) (pow_ne_zero 2 hκ) hcomb
  let F₁ : Finset (ℝ × Real.Angle) :=
    ({(0 : ℝ), Real.pi} : Finset ℝ) ×ˢ ({(0 : Real.Angle), (Real.pi : Real.Angle)} : Finset _)
  let mapB (c : ℝ) : ℝ × Real.Angle :=
    let θ := Real.arccos c
    let s := Real.sin θ
    let X := -2 * a * s * c
    let Y := 2 * a * E * s ^ 2 - 2 * κ
    let Z := -2 * lam * s
    let R2 := X ^ 2 + Y ^ 2
    (θ, angleOfCosSin (X * Z / R2) (Y * Z / R2))
  let F₂ : Finset (ℝ × Real.Angle) := PB.roots.toFinset.image mapB
  let pairD (c : ℝ) : Finset (ℝ × Real.Angle) :=
    let θ := Real.arccos c
    let s := Real.sin θ
    let X := -2 * a * s * c
    let Y := 2 * a * E * s ^ 2 - 2 * κ
    let Z := -2 * lam * s
    {(θ, linTrigAnglePos X Y Z), (θ, linTrigAngleNeg X Y Z)}
  let F₃ : Finset (ℝ × Real.Angle) := PD.roots.toFinset.biUnion pairD
  let mapA (c : ℝ) : ℝ × Real.Angle :=
    let θ := Real.arccos c
    let s := Real.sin θ
    let D₀ := a * ((2 * κ - a * E) * s ^ 2 - κ)
    (θ, angleOfCosSin ((-lam * c * (a * E * s ^ 2 + κ)) / D₀) ((a * lam * s ^ 3) / D₀))
  let F₄ : Finset (ℝ × Real.Angle) := PA.roots.toFinset.image mapA
  have hdegPB : PB.natDegree ≤ 4 := by dsimp only [PB]; compute_degree!
  have hdegPD : PD.natDegree ≤ 2 := by dsimp only [PD]; compute_degree!
  have hdegPA : PA.natDegree ≤ 6 := by dsimp only [PA]; compute_degree!
  have hcard₁ : F₁.card ≤ 4 := by
    rw [Finset.card_product]
    exact Nat.mul_le_mul (Finset.card_insert_le _ _) (Finset.card_insert_le _ _)
  have hcard₂ : F₂.card ≤ 4 :=
    Finset.card_image_le.trans (roots_toFinset_card_le hdegPB)
  have hcard₃ : F₃.card ≤ 4 := by
    calc
      F₃.card ≤ PD.roots.toFinset.sum fun c ↦ (pairD c).card := Finset.card_biUnion_le
      _ ≤ PD.roots.toFinset.sum fun _ ↦ 2 :=
        Finset.sum_le_sum fun _ _ ↦ Finset.card_insert_le _ _
      _ = PD.roots.toFinset.card * 2 := by simp
      _ ≤ 2 * 2 := Nat.mul_le_mul_right 2 (roots_toFinset_card_le hdegPD)
  have hcard₄ : F₄.card ≤ 6 :=
    Finset.card_image_le.trans (roots_toFinset_card_le hdegPA)
  refine ⟨((F₁ ∪ F₂) ∪ F₃) ∪ F₄, ?_, ?_⟩
  · rintro ⟨θ, α⟩ hmem
    have hprops : θ ∈ Set.Icc (0 : ℝ) Real.pi ∧
        thetaFieldRHS a E κ lam θ α.toReal = 0 ∧
        (thetaFieldRHS_derivBase a E lam θ α.toReal = 0 ∨
          thetaFieldRHS_derivTheta a E κ θ α.toReal = 0) := by
      rcases hmem with hH | hV
      · obtain ⟨hθ, hg, hd⟩ := (mem_nullclineHorizSet_iff_of_coe hreg (mem_univ (-lam))
          (Real.Angle.coe_toReal α)).mp hH
        rw [thetaFlow_xMinus, thetaFlow_xPlus] at hθ
        rw [thetaFlow_g, neg_neg] at hg
        rw [deriv_thetaFlow_g_base, neg_neg] at hd
        exact ⟨hθ, hg, Or.inl hd⟩
      · obtain ⟨hθ, hg, hd⟩ := (mem_nullclineVertSet_iff_of_coe hreg (mem_univ (-lam))
          (Real.Angle.coe_toReal α)).mp hV
        rw [thetaFlow_xMinus, thetaFlow_xPlus] at hθ
        rw [thetaFlow_g, neg_neg] at hg
        rw [deriv_thetaFlow_g_theta] at hd
        exact ⟨hθ, hg, Or.inr hd⟩
    obtain ⟨hθ_icc, hg0, hder⟩ := hprops
    have hcosα : Real.cos α.toReal = α.cos := by
      rw [← Real.Angle.cos_coe, Real.Angle.coe_toReal]
    have hsinα : Real.sin α.toReal = α.sin := by
      rw [← Real.Angle.sin_coe, Real.Angle.coe_toReal]
    have hcsα : α.cos ^ 2 + α.sin ^ 2 = 1 := by
      rw [← hcosα, ← hsinα]
      exact Real.cos_sq_add_sin_sq α.toReal
    simp only [Finset.coe_union, Set.mem_union]
    by_cases hbdry : θ = 0 ∨ θ = Real.pi
    · left; left; left
      have hsinθ : Real.sin θ = 0 := by rcases hbdry with rfl | rfl <;> simp
      rw [thetaFieldRHS_def, hsinθ, hsinα] at hg0
      have hsinα0 : α.sin = 0 :=
        (mul_eq_zero.mp (by linarith : (-2 * κ) * α.sin = 0)).resolve_left
          (mul_ne_zero (by norm_num) hκ)
      have hα_mem : α = 0 ∨ α = (Real.pi : Real.Angle) :=
        Real.Angle.sin_eq_zero_iff.mp hsinα0
      simp only [F₁, Finset.mem_coe, Finset.mem_product, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨hbdry, hα_mem⟩
    · have hθ_ioo : θ ∈ Set.Ioo (0 : ℝ) Real.pi :=
        ⟨lt_of_le_of_ne hθ_icc.1 (Ne.symm (not_or.mp hbdry).1),
          lt_of_le_of_ne hθ_icc.2 (not_or.mp hbdry).2⟩
      set c : ℝ := Real.cos θ
      have hθ_arc : Real.arccos c = θ := Real.arccos_cos hθ_icc.1 hθ_icc.2
      set s : ℝ := Real.sin θ
      have hs_pos : 0 < s := Real.sin_pos_of_pos_of_lt_pi hθ_ioo.1 hθ_ioo.2
      have hcs : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
      have hs2_eq : 1 - c ^ 2 = s ^ 2 := by linarith
      set X : ℝ := -2 * a * s * c
      set Y : ℝ := 2 * a * E * s ^ 2 - 2 * κ
      set Z : ℝ := -2 * lam * s
      have hlin : X * α.cos + Y * α.sin = Z := by
        rw [thetaFieldRHS_def, hcosα, hsinα] at hg0
        dsimp only [X, Y, Z]
        linarith
      have hR2_ne : X ^ 2 + Y ^ 2 ≠ 0 := by
        intro hR20
        have hX0 : X = 0 := by nlinarith [sq_nonneg X, sq_nonneg Y]
        have hY0 : Y = 0 := by nlinarith [sq_nonneg X, sq_nonneg Y]
        have hZ0 : Z = 0 := by rw [← hlin, hX0, hY0]; ring
        have hlam0 : lam = 0 :=
          (mul_eq_zero.mp (by dsimp only [Z] at hZ0; linarith : lam * s = 0)).resolve_right
            hs_pos.ne'
        have hc0 : c = 0 :=
          (mul_eq_zero.mp (by dsimp only [X] at hX0; linarith : (a * s) * c = 0)).resolve_left
            (mul_ne_zero ha hs_pos.ne')
        have hs2_one : s ^ 2 = 1 := by rw [hc0] at hcs; linarith
        have hae : a * E = κ := by dsimp only [Y] at hY0; rw [hs2_one] at hY0; linarith
        rcases hnd with h1 | h2
        · exact h1 hae
        · exact h2 hlam0
      rcases hder with hdA | hdB
      · rw [thetaFieldRHS_derivBase_def, hcosα, hsinα] at hdA
        change -2 * a * (c ^ 2 - s ^ 2) * α.cos + 4 * a * E * s * c * α.sin +
          2 * lam * c = 0 at hdA
        set D₀ : ℝ := a * ((2 * κ - a * E) * s ^ 2 - κ)
        have hDc : D₀ * α.cos = -lam * c * (a * E * s ^ 2 + κ) := by
          dsimp only [D₀]
          dsimp only [X, Y, Z] at hlin
          linear_combination a * E * s * c * hlin - (a * E * s ^ 2 - κ) / 2 * hdA +
            a * (a * E * s ^ 2 + κ) * α.cos * hcs
        have hDs : D₀ * α.sin = a * lam * s ^ 3 := by
          dsimp only [D₀]
          dsimp only [X, Y, Z] at hlin
          linear_combination a * (c ^ 2 - s ^ 2) / 2 * hlin - a * s * c / 2 * hdA +
            a * (a * E * s ^ 2 + κ) * α.sin * hcs
        by_cases hD0 : D₀ = 0
        · left; right
          have hPD0 : PD.eval c = 0 := by
            have hfac : (2 * κ - a * E) * s ^ 2 - κ = 0 :=
              (mul_eq_zero.mp hD0).resolve_left ha
            simp only [PD, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
              Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, hs2_eq]
            exact hfac
          have hc_mem := mem_roots_toFinset_of_eval_eq_zero hPD_ne hPD0
          simp only [F₃, Finset.mem_coe, Finset.mem_biUnion]
          refine ⟨c, hc_mem, ?_⟩
          dsimp only [pairD]
          rw [hθ_arc]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases eq_linTrigAngle_of_linear hR2_ne hlin with hα1 | hα2
          · exact Or.inl (Prod.ext rfl hα1)
          · exact Or.inr (Prod.ext rfl hα2)
        · right
          have hPA0 : PA.eval c = 0 := by
            have hsq : (D₀ * α.cos) ^ 2 + (D₀ * α.sin) ^ 2 - D₀ ^ 2 = 0 := by
              linear_combination D₀ ^ 2 * hcsα
            rw [hDc, hDs] at hsq
            simp only [PA, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
              Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one,
              hs2_eq]
            dsimp only [D₀] at hsq
            linear_combination hsq
          have hc_mem := mem_roots_toFinset_of_eval_eq_zero hPA_ne hPA0
          simp only [F₄, Finset.mem_coe, Finset.mem_image]
          refine ⟨c, hc_mem, ?_⟩
          dsimp only [mapA]
          rw [hθ_arc]
          refine Prod.ext rfl (eq_angleOfCosSin ?_ ?_).symm
          · exact (eq_div_iff hD0).mpr (by linear_combination hDc)
          · exact (eq_div_iff hD0).mpr (by linear_combination hDs)
      · left; left; right
        have horth : -Y * α.cos + X * α.sin = 0 := by
          rw [thetaFieldRHS_derivTheta_def, hcosα, hsinα] at hdB
          dsimp only [X, Y]
          linarith
        have hPB0 : PB.eval c = 0 := by
          have hXYZ : X ^ 2 + Y ^ 2 - Z ^ 2 = 0 := by
            rw [← hlin]
            linear_combination -(X ^ 2 + Y ^ 2) * hcsα + (-Y * α.cos + X * α.sin) * horth
          simp only [PB, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
            Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one,
            hs2_eq]
          dsimp only [X, Y, Z] at hXYZ
          linear_combination hXYZ
        have hc_mem := mem_roots_toFinset_of_eval_eq_zero hPB_ne hPB0
        simp only [F₂, Finset.mem_coe, Finset.mem_image]
        refine ⟨c, hc_mem, ?_⟩
        dsimp only [mapB]
        rw [hθ_arc]
        refine Prod.ext rfl (eq_angleOfCosSin ?_ ?_).symm
        · exact (eq_div_iff hR2_ne).mpr (by linear_combination X * hlin - Y * horth)
        · exact (eq_div_iff hR2_ne).mpr (by linear_combination Y * hlin + X * horth)
  · have u1 := Finset.card_union_le ((F₁ ∪ F₂) ∪ F₃) F₄
    have u2 := Finset.card_union_le (F₁ ∪ F₂) F₃
    have u3 := Finset.card_union_le F₁ F₂
    omega

/-- Under the non-degeneracy condition `a * E ≠ κ ∨ lam ≠ 0`, the union of the
horizontal-tangent and vertical-tangent nullcline sets of `thetaFlow` on `[0, π] × S¹` is
finite. -/
theorem thetaFlow_nullclineHoriz_union_vert_finite {a E κ lam : ℝ} (ha : a ≠ 0) (hκ : κ ≠ 0)
    (hnd : a * E ≠ κ ∨ lam ≠ 0) :
    (nullclineHorizSet (thetaFlow a E κ) (-lam) ∪
      nullclineVertSet (thetaFlow a E κ) (-lam)).Finite := by
  obtain ⟨F, hsub, _⟩ := exists_finset_superset_nullclines ha hκ hnd
  exact F.finite_toSet.subset hsub

/-- Under the non-degeneracy condition `a * E ≠ κ ∨ lam ≠ 0`, the union of the
horizontal-tangent and vertical-tangent nullcline sets of `thetaFlow` on `[0, π] × S¹` has
cardinality at most `64`. -/
theorem thetaFlow_nullclineHoriz_union_vert_ncard_le {a E κ lam : ℝ} (ha : a ≠ 0) (hκ : κ ≠ 0)
    (hnd : a * E ≠ κ ∨ lam ≠ 0) :
    (nullclineHorizSet (thetaFlow a E κ) (-lam) ∪
      nullclineVertSet (thetaFlow a E κ) (-lam)).ncard ≤ 64 := by
  obtain ⟨F, hsub, hcard⟩ := exists_finset_superset_nullclines ha hκ hnd
  exact (Set.ncard_le_ncard hsub F.finite_toSet).trans
    (by rw [Set.ncard_coe_finset]; exact hcard)

end

end Papers.arxiv_2112_00073
