module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhael Balabane, "On the Burgers dynamical
   system with an external force and its Koopman decomposition", arXiv:2110.11119,
   https://arxiv.org/abs/2110.11119. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2110_11119.Basic
public import Papers.arxiv_2110_11119.ColeHopf
public import Papers.arxiv_2110_11119.LinearHeatFlow
public import Papers.arxiv_2110_11119.SturmLiouvilleBasis

import PaperLib.Analysis.PDE.ViscousBurgers
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2110_11119.LinearHeatEstimates
import Papers.arxiv_2110_11119.SturmLiouvilleEstimates
import Papers.arxiv_2110_11119.SturmLiouvilleGroundState
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Forced Viscous Burgers Flow, Cole–Hopf Equivalence, and Spatial Regularity

This module formalizes the forced viscous Burgers dynamical system on `[0, 1]`, its differential
equivalence with the linear and nonlocal nonlinear Neumann heat equations via the Cole–Hopf
transforms, and global existence and spatial `C^∞` regularity for arbitrary `L²(0, 1)` Cauchy
data, proved under standard Lean axioms:

1. **Classical forced Burgers PDE and Cole–Hopf differential equivalence**: classical solution
   predicates `IsForcedBurgersClassical`, `IsLinearHeatClassical`, and `IsNonlinearHeatClassical`,
   the forward transformations `isForcedBurgersClassical_classicalCole_of_linearHeat` and
   `isForcedBurgersClassical_classicalCole_of_nonlinearHeat`, and the converse transformation
   `isNonlinearHeatClassical_hopf_of_isForcedBurgersClassical`.
2. **Global forced Burgers flow `Φ^t_ℬ : L²(0, 1) → L²(0, 1)` and `C^∞` regularity**: the global
   semiflow `burgersFlow`, intertwining `burgersFlow_coleTransform`, semigroup law
   `burgersFlow_add`, continuity in state and time, pointwise representation `burgersEval`,
   `C^∞([0, 1])` spatial regularity for `t > 0`, and verification that `burgersEval` solves
   `IsForcedBurgersClassical`.

## Source correspondence

`main.tex` (`arXiv:2110.11119v1`):
* Introduction Eq. `\label{burgers}` & Section 3.1 `\label{ssBN}`: `IsForcedBurgersClassical` and
  bidirectional Cole–Hopf differential equivalence with the linear and nonlinear heat PDEs.
* Section 3.2 Eq. `\label{projtraj}` & Section 5.1 `\label{ssregB}`: `burgersFlow`, intertwining
  `Φ^t_ℬ ∘ C = C ∘ Φ^t_ℋ`, global existence on `L²(0, 1)`, and `C^∞([0, 1])` regularity.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Interval Topology

namespace Papers.arxiv_2110_11119

/-! ### 1. Classical Forced Burgers PDE and Cole–Hopf Differential Equivalence -/

section ClassicalEquivalence

private def dIccB (f : ℝ → ℝ) : ℝ → ℝ := derivWithin f (Icc (0 : ℝ) 1)

private lemma isFiniteMeasure_Ioc_b (a b : ℝ) : IsFiniteMeasure (volume.restrict (Ioc a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩

private lemma continuousOn_intervalIntegral_Icc {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    ContinuousOn (fun x ↦ ∫ ξ in (0 : ℝ)..x, f ξ) (Icc (0 : ℝ) 1) :=
  (intervalIntegral.continuousOn_primitive_Icc hf.integrableOn_Icc).congr fun x hx ↦ by
    rw [intervalIntegral.integral_of_le hx.1, ← integral_Icc_eq_integral_Ioc]

private lemma abs_intervalIntegral_le_of_norm_le {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hfC : ∀ ξ ∈ Icc (0 : ℝ) 1, ‖f ξ‖ ≤ C)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : |∫ ξ in (0 : ℝ)..x, f ξ| ≤ C := by
  rcases hx with ⟨hx0, hx1⟩; have := isFiniteMeasure_Ioc_b 0 x
  rw [intervalIntegral.integral_of_le hx0]
  calc ‖∫ ξ in Ioc 0 x, f ξ‖ ≤ ∫ ξ in Ioc 0 x, ‖f ξ‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ in Ioc 0 x, C := setIntegral_mono_on
          (hf.norm.integrableOn_Icc.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hx1)))
          (integrableOn_const (hs := by simp)) measurableSet_Ioc
          fun ξ hξ ↦ hfC ξ (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hx1) hξ)
    _ = x * C := by rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal hx0]
    _ ≤ C := by nlinarith

/-- Classical solution predicate on `[0, 1] × (0, ∞)` for the forced viscous Burgers equation
`∂_t u = ∂_{xx}^2 u - u ∂_x u + 2 ∂_x V` with homogeneous Dirichlet boundary conditions
`u(t, 0) = u(t, 1) = 0` (`main.tex` Eq. `\label{burgers}`). -/
def IsForcedBurgersClassical (V : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t →
    ContDiffOn ℝ 2 (fun x ↦ u t x) (Icc (0 : ℝ) 1) ∧
    u t 0 = 0 ∧ u t 1 = 0 ∧
    ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun s ↦ u s x)
        (derivWithin (derivWithin (fun y ↦ u t y) (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) x -
          u t x * derivWithin (fun y ↦ u t y) (Icc (0 : ℝ) 1) x + 2 * deriv V x) t

/-- Unfolding characterization of `IsForcedBurgersClassical`. -/
theorem isForcedBurgersClassical_iff {V : ℝ → ℝ} {u : ℝ → ℝ → ℝ} :
    IsForcedBurgersClassical V u ↔
      ∀ t : ℝ, 0 < t →
        ContDiffOn ℝ 2 (fun x ↦ u t x) (Icc (0 : ℝ) 1) ∧
        u t 0 = 0 ∧ u t 1 = 0 ∧
        ∀ x ∈ Ioo (0 : ℝ) 1,
          HasDerivAt (fun s ↦ u s x)
            (derivWithin (derivWithin (fun y ↦ u t y) (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) x -
              u t x * derivWithin (fun y ↦ u t y) (Icc (0 : ℝ) 1) x + 2 * deriv V x) t :=
  Iff.rfl

/-- Classical strictly positive Neumann solution predicate on `[0, 1] × (0, ∞)` for the linear
heat equation `∂_t v = ∂_{xx}^2 v - V v` (`main.tex` Eq. `\label{eqH}`). -/
def IsLinearHeatClassical (V : ℝ → ℝ) (v : ℝ → ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t →
    ContDiffOn ℝ 3 (fun x ↦ v t x) (Icc (0 : ℝ) 1) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, 0 < v t x) ∧
    derivWithin (fun y ↦ v t y) (Icc (0 : ℝ) 1) 0 = 0 ∧
    derivWithin (fun y ↦ v t y) (Icc (0 : ℝ) 1) 1 = 0 ∧
    (∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun s ↦ v s x)
        (derivWithin (derivWithin (fun y ↦ v t y) (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) x -
          V x * v t x) t) ∧
    ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun s ↦ deriv (fun y ↦ v s y) x)
        (deriv (fun y ↦ derivWithin (derivWithin (fun z ↦ v t z) (Icc (0 : ℝ) 1))
          (Icc (0 : ℝ) 1) y - V y * v t y) x) t

/-- Classical strictly positive unit-mean Neumann solution predicate on `[0, 1] × (0, ∞)` for
the nonlocal nonlinear heat equation `∂_t ṽ = ∂_{xx}^2 ṽ - V ṽ + (∫₀¹ V ṽ) ṽ`
(`main.tex` Eq. `\label{Nheat}`). -/
def IsNonlinearHeatClassical (V : ℝ → ℝ) (vtilde : ℝ → ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t →
    ContDiffOn ℝ 3 (fun x ↦ vtilde t x) (Icc (0 : ℝ) 1) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, 0 < vtilde t x) ∧
    (∫ x in (0 : ℝ)..1, vtilde t x) = 1 ∧
    derivWithin (fun y ↦ vtilde t y) (Icc (0 : ℝ) 1) 0 = 0 ∧
    derivWithin (fun y ↦ vtilde t y) (Icc (0 : ℝ) 1) 1 = 0 ∧
    (∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun s ↦ vtilde s x)
        (derivWithin (derivWithin (fun y ↦ vtilde t y) (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) x -
          V x * vtilde t x + (∫ ξ in (0 : ℝ)..1, V ξ * vtilde t ξ) * vtilde t x) t) ∧
    ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun s ↦ deriv (fun y ↦ vtilde s y) x)
        (deriv (fun y ↦ derivWithin (derivWithin (fun z ↦ vtilde t z) (Icc (0 : ℝ) 1))
          (Icc (0 : ℝ) 1) y - V y * vtilde t y +
          (∫ ξ in (0 : ℝ)..1, V ξ * vtilde t ξ) * vtilde t y) x) t

private lemma classicalCole_eq_coleHopf {v : ℝ → ℝ → ℝ} {t x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    classicalCole (v t) x = TauCeti.PDE.coleHopfTransform 1 (fun y s ↦ v s y) x t := by
  rw [classicalCole_eq_of_mem_Ioo (v t) hx, TauCeti.PDE.coleHopfTransform_apply]; ring

private lemma hasDerivAt_classicalCole_of_heat {W : ℝ → ℝ} {v : ℝ → ℝ → ℝ} {t x : ℝ}
    (hW_diff : DifferentiableAt ℝ W x)
    (hcd3 : ContDiffOn ℝ 3 (fun y ↦ v t y) (Icc (0 : ℝ) 1))
    (hpos : ∀ y ∈ Icc (0 : ℝ) 1, 0 < v t y) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hvt : HasDerivAt (fun s ↦ v s x) (dIccB (dIccB (v t)) x - W x * v t x) t)
    (hvxt : HasDerivAt (fun s ↦ deriv (fun y ↦ v s y) x)
      (deriv (fun y ↦ dIccB (dIccB (v t)) y - W y * v t y) x) t) :
    HasDerivAt (fun s ↦ classicalCole (v s) x)
      (dIccB (dIccB (classicalCole (v t))) x -
        classicalCole (v t) x * dIccB (classicalCole (v t)) x + 2 * deriv W x) t := by
  have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  have hud := uniqueDiffOn_Icc zero_lt_one
  let φ : ℝ → ℝ → ℝ := fun y s ↦ v s y
  have hφ_ne : ∀ᶠ y in 𝓝 x, φ y t ≠ 0 :=
    Filter.mem_of_superset hnhds fun y hy ↦ (hpos y hy).ne'
  have hφ_x : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ φ z t) y :=
    Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦
      ((hcd3.of_le (by norm_num)).differentiableOn one_ne_zero y
        (Ioo_subset_Icc_self hy)).differentiableAt (Icc_mem_nhds hy.1 hy.2)
  have hφ_d1 : ContDiffOn ℝ 1 (dIccB (fun z ↦ φ z t)) (Icc (0 : ℝ) 1) :=
    ((contDiffOn_succ_iff_derivWithin hud).mp
      (hcd3.of_le (by norm_num) : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) _ _)).2.2
  have hφ_xx : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (deriv (fun z ↦ φ z t)) y :=
    Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦ by
      have hev : deriv (fun z ↦ φ z t) =ᶠ[𝓝 y] dIccB (fun z ↦ φ z t) :=
        Filter.mem_of_superset (Ioo_mem_nhds hy.1 hy.2) fun z hz ↦
          (derivWithin_of_mem_nhds (Icc_mem_nhds hz.1 hz.2)).symm
      exact ((hφ_d1.differentiableOn one_ne_zero y (Ioo_subset_Icc_self hy)).differentiableAt
        (Icc_mem_nhds hy.1 hy.2)).congr_of_eventuallyEq hev
  have hφ_d2 : ContDiffOn ℝ 1 (dIccB (dIccB (fun z ↦ φ z t))) (Icc (0 : ℝ) 1) :=
    ((contDiffOn_succ_iff_derivWithin hud).mp
      (((contDiffOn_succ_iff_derivWithin hud).mp
        (hcd3 : ContDiffOn ℝ ((2 : WithTop ℕ∞) + 1) _ _)).2.2)).2.2
  have hev_d2 : deriv (deriv (fun z ↦ φ z t)) =ᶠ[𝓝 x] dIccB (dIccB (fun z ↦ φ z t)) :=
    Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦ by
      dsimp only [Set.mem_ofPred_eq]
      have h1 : deriv (fun z ↦ φ z t) =ᶠ[𝓝 y] dIccB (fun z ↦ φ z t) :=
        Filter.mem_of_superset (Ioo_mem_nhds hy.1 hy.2) fun z hz ↦
          (derivWithin_of_mem_nhds (Icc_mem_nhds hz.1 hz.2)).symm
      rw [h1.deriv_eq]; exact (derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)).symm
  have hφ_xxx : DifferentiableAt ℝ (deriv (deriv (fun z ↦ φ z t))) x :=
    ((hφ_d2.differentiableOn one_ne_zero x (Ioo_subset_Icc_self hx)).differentiableAt
      hnhds).congr_of_eventuallyEq hev_d2
  have hres := TauCeti.PDE.viscousBurgersResidual_coleHopfTransform_eq (ν := 1) hφ_ne hφ_x hφ_xx
    hφ_xxx hvt.differentiableAt hvxt.differentiableAt
  have hd2_at : DifferentiableAt ℝ (dIccB (dIccB (v t))) x :=
    (hφ_d2.differentiableOn one_ne_zero x (Ioo_subset_Icc_self hx)).differentiableAt hnhds
  have hmul_diff : DifferentiableAt ℝ (fun y ↦ W y * v t y) x := hW_diff.mul hφ_x.self_of_nhds
  have hres_val : TauCeti.PDE.viscousBurgersResidual 1 (TauCeti.PDE.coleHopfTransform 1 φ) x t =
      2 * deriv W x := by
    rw [hres, hvt.deriv, hvxt.deriv, deriv_fun_sub hd2_at hmul_diff,
      deriv_fun_mul hW_diff hφ_x.self_of_nhds, hev_d2.deriv_eq, hev_d2.self_of_nhds]
    dsimp only [φ, dIccB]
    have hvne : v t x ≠ 0 := (hpos x (Ioo_subset_Icc_self hx)).ne'
    field_simp [hvne]; ring
  have hut_ch : HasDerivAt (fun s ↦ TauCeti.PDE.coleHopfTransform 1 φ x s)
      (deriv (fun s ↦ TauCeti.PDE.coleHopfTransform 1 φ x s) t) t :=
    (TauCeti.PDE.hasDerivAt_coleHopfTransform_time (ν := 1) (φ := φ)
      (hpos x (Ioo_subset_Icc_self hx)).ne' hvt hvxt).differentiableAt.hasDerivAt
  have hu_eq : (fun y ↦ TauCeti.PDE.coleHopfTransform 1 φ y t) =ᶠ[𝓝 x] classicalCole (v t) :=
    Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦ (classicalCole_eq_coleHopf hy).symm
  have hux_eq : deriv (fun y ↦ TauCeti.PDE.coleHopfTransform 1 φ y t) x =
      dIccB (classicalCole (v t)) x := by rw [hu_eq.deriv_eq, dIccB, derivWithin_of_mem_nhds hnhds]
  have huxx_eq : deriv (deriv (fun y ↦ TauCeti.PDE.coleHopfTransform 1 φ y t)) x =
      dIccB (dIccB (classicalCole (v t))) x := by
    have hev : deriv (fun y ↦ TauCeti.PDE.coleHopfTransform 1 φ y t) =ᶠ[𝓝 x]
        dIccB (classicalCole (v t)) :=
      Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦ by
        dsimp only [Set.mem_ofPred_eq]
        have h1 : (fun z ↦ TauCeti.PDE.coleHopfTransform 1 φ z t) =ᶠ[𝓝 y] classicalCole (v t) :=
          Filter.mem_of_superset (Ioo_mem_nhds hy.1 hy.2) fun z hz ↦
            (classicalCole_eq_coleHopf hz).symm
        rw [h1.deriv_eq, dIccB, derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)]
    rw [hev.deriv_eq]; exact (derivWithin_of_mem_nhds hnhds).symm
  rw [TauCeti.PDE.viscousBurgersResidual_apply, one_mul, hux_eq, huxx_eq,
    ← classicalCole_eq_coleHopf hx] at hres_val
  refine (hut_ch.congr_of_eventuallyEq
    (.of_forall fun s ↦ classicalCole_eq_coleHopf hx)).congr_deriv ?_; linarith

/-- Forward Cole–Hopf PDE theorem (`main.tex` §3.1 `\label{ssBN}`): any classical strictly
positive Neumann solution `v` of `∂_t v = ∂_{xx}^2 v - V v` induces a classical solution
`u(t, x) = classicalCole (v t) x` of the forced Burgers equation `IsForcedBurgersClassical V u`. -/
theorem isForcedBurgersClassical_classicalCole_of_linearHeat {V : ℝ → ℝ}
    (hV : ContDiffOn ℝ 1 V (Icc (0 : ℝ) 1)) {v : ℝ → ℝ → ℝ}
    (hv : IsLinearHeatClassical V v) :
    IsForcedBurgersClassical V (fun t x ↦ classicalCole (v t) x) := by
  intro t ht
  obtain ⟨hcd3, hpos, hbc0, hbc1, hvt, hvxt⟩ := hv t ht
  refine ⟨contDiffOn_classicalCole (s := 2) (by simpa using hcd3) fun y hy ↦ (hpos y hy).ne',
    ?_, ?_, fun x hx ↦ ?_⟩
  · dsimp only; rw [classicalCole_apply, hbc0]; simp
  · dsimp only; rw [classicalCole_apply, hbc1]; simp
  · exact hasDerivAt_classicalCole_of_heat
      ((hV.differentiableOn one_ne_zero x (Ioo_subset_Icc_self hx)).differentiableAt
        (Icc_mem_nhds hx.1 hx.2)) hcd3 hpos hx (hvt x hx) (hvxt x hx)

/-- Forward Cole–Hopf PDE theorem from the nonlinear heat equation (`main.tex` §3.1
`\label{ssBN}`): any classical strictly positive Neumann solution `ṽ` of
`∂_t ṽ = ∂_{xx}^2 ṽ - V ṽ + (∫₀¹ V ṽ) ṽ` induces a classical solution
`u(t, x) = classicalCole (ṽ t) x` of `IsForcedBurgersClassical V u`. -/
theorem isForcedBurgersClassical_classicalCole_of_nonlinearHeat {V : ℝ → ℝ}
    (hV : ContDiffOn ℝ 1 V (Icc (0 : ℝ) 1)) {vtilde : ℝ → ℝ → ℝ}
    (hv : IsNonlinearHeatClassical V vtilde) :
    IsForcedBurgersClassical V (fun t x ↦ classicalCole (vtilde t) x) := by
  intro t ht
  obtain ⟨hcd3, hpos, _, hbc0, hbc1, hvt, hvxt⟩ := hv t ht
  set n : ℝ := ∫ ξ in (0 : ℝ)..1, V ξ * vtilde t ξ
  have hdn : deriv (fun y ↦ V y - n) = deriv V := funext fun y ↦ deriv_sub_const n
  refine ⟨contDiffOn_classicalCole (s := 2) (by simpa using hcd3) fun y hy ↦ (hpos y hy).ne',
    ?_, ?_, fun x hx ↦ ?_⟩
  · dsimp only; rw [classicalCole_apply, hbc0]; simp
  · dsimp only; rw [classicalCole_apply, hbc1]; simp
  · have hstep := hasDerivAt_classicalCole_of_heat
      (((hV.differentiableOn one_ne_zero x (Ioo_subset_Icc_self hx)).differentiableAt
        (Icc_mem_nhds hx.1 hx.2)).sub_const n) hcd3 hpos hx
      ((hvt x hx).congr_deriv (by dsimp only [dIccB]; ring))
      ((hvxt x hx).congr_deriv (by congr 1; ext y; dsimp only [dIccB]; ring))
    rwa [hdn] at hstep

/-- Converse Cole–Hopf PDE theorem (`main.tex` §3.1 `\label{ssBN}`): if `u` is a classical
solution of `IsForcedBurgersClassical V u` with locally bounded continuous time derivative `u_t`
on `[0, 1]`, then the normalized Hopf transform
`ṽ(t, x) = hopfExpProfile (l2OfContinuousOn (u t) _) x / hopfNormConst (l2OfContinuousOn (u t) _)`
solves the nonlocal nonlinear heat equation `IsNonlinearHeatClassical V vtilde`. -/
theorem isNonlinearHeatClassical_hopf_of_isForcedBurgersClassical {V : ℝ → ℝ}
    (hV : ContDiffOn ℝ 1 V (Icc (0 : ℝ) 1)) {u u_t : ℝ → ℝ → ℝ}
    (hu : IsForcedBurgersClassical V u)
    (hut_cont : ∀ t : ℝ, 0 < t → ContinuousOn (u_t t) (Icc (0 : ℝ) 1))
    (hut_deriv : ∀ t : ℝ, 0 < t → ∀ ξ ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s ↦ u s ξ) (u_t t ξ) t)
    (hut_bd : ∀ t : ℝ, 0 < t →
      ∃ C : ℝ, ∀ᶠ s in 𝓝 t, ∀ ξ ∈ Icc (0 : ℝ) 1, ‖u s ξ‖ ≤ C ∧ ‖u_t s ξ‖ ≤ C) :
    IsNonlinearHeatClassical V (fun t x ↦ if ht : 0 < t then
      hopfExpProfile
          (l2OfContinuousOn (u t) (isForcedBurgersClassical_iff.mp hu t ht).1.continuousOn) x /
        hopfNormConst
          (l2OfContinuousOn (u t) (isForcedBurgersClassical_iff.mp hu t ht).1.continuousOn)
      else 1) := by
  let vtilde : ℝ → ℝ → ℝ := fun s x ↦ if hs : 0 < s then
    hopfExpProfile
        (l2OfContinuousOn (u s) (isForcedBurgersClassical_iff.mp hu s hs).1.continuousOn) x /
      hopfNormConst
        (l2OfContinuousOn (u s) (isForcedBurgersClassical_iff.mp hu s hs).1.continuousOn)
    else 1
  change IsNonlinearHeatClassical V vtilde; intro t ht
  have hud := uniqueDiffOn_Icc zero_lt_one
  have hu_cd2_at : ∀ {s : ℝ} (hs : 0 < s), ContDiffOn ℝ 2 (fun x ↦ u s x) (Icc (0 : ℝ) 1) :=
    fun {s} hs ↦ (isForcedBurgersClassical_iff.mp hu s hs).1
  obtain ⟨hu_cd2, hu0, hu1, hu_pde⟩ := isForcedBurgersClassical_iff.mp hu t ht
  have hu_cd1 : ContDiffOn ℝ 1 (u t) (Icc (0 : ℝ) 1) := hu_cd2.of_le (by norm_num)
  have hu_cont : ContinuousOn (u t) (Icc (0 : ℝ) 1) := hu_cd2.continuousOn
  let w : ℝ → ℝ → ℝ := fun s x ↦ Real.exp (-(1 / 2 : ℝ) * ∫ ξ in (0 : ℝ)..x, u s ξ)
  let Z : ℝ → ℝ := fun s ↦ ∫ x in (0 : ℝ)..1, w s x
  have hw_eq_hopf : ∀ {s : ℝ} (hs : 0 < s) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1),
      hopfExpProfile (l2OfContinuousOn (u s) (hu_cd2_at hs).continuousOn) x = w s x := by
    intro s hs x hx; rw [hopfExpProfile_apply]; congr 2
    rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_ae measurableSet_Ioo ((ae_restrict_iff' measurableSet_Ioo).mp
      (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hx.2)
        (coeFn_l2OfContinuousOn (u s) (hu_cd2_at hs).continuousOn)))
  have hZ_eq_norm : ∀ {s : ℝ} (hs : 0 < s),
      hopfNormConst (l2OfContinuousOn (u s) (hu_cd2_at hs).continuousOn) = Z s := fun {s} hs ↦ by
    rw [hopfNormConst_def]; exact intervalIntegral.integral_congr fun x hx ↦ by
      rw [uIcc_of_le zero_le_one] at hx; exact hw_eq_hopf hs hx
  have hZ_pos : 0 < Z t := by rw [← hZ_eq_norm ht]; exact hopfNormConst_pos _
  have hv_eq : ∀ {s : ℝ} (hs : 0 < s), EqOn (vtilde s) (fun x ↦ w s x / Z s) (Icc (0 : ℝ) 1) :=
    fun hs x hx ↦ by dsimp only [vtilde]; rw [dite_eq_left hs, hw_eq_hopf hs hx, hZ_eq_norm hs]
  have hw_d1_at : ∀ {s : ℝ} (hs : 0 < s), ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (w s) (-(1 / 2 : ℝ) * u s x * w s x) (Icc (0 : ℝ) 1) x := by
    intro s hs x hx; have : Fact (x ∈ Icc (0 : ℝ) 1) := ⟨hx⟩
    have hsc := (hu_cd2_at hs).continuousOn
    have hprim := intervalIntegral.integral_hasDerivWithinAt_right (f := u s) (a := (0 : ℝ))
      (b := x) (s := Icc (0 : ℝ) 1)
      ((hsc.intervalIntegrable_of_Icc zero_le_one).mono_set (by
        rw [uIcc_of_le zero_le_one, uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2))
      ⟨Icc 0 1, self_mem_nhdsWithin, hsc.aestronglyMeasurable measurableSet_Icc⟩ (hsc x hx)
    refine ((hprim.const_mul (-(1 / 2 : ℝ))).exp).congr_deriv ?_; dsimp only [w]; ring
  have hw_cd3 : ContDiffOn ℝ 3 (w t) (Icc (0 : ℝ) 1) := by
    have hd1_eq : EqOn (derivWithin (w t) (Icc (0 : ℝ) 1))
        (fun x ↦ -(1 / 2 : ℝ) * u t x * w t x) (Icc (0 : ℝ) 1) :=
      fun x hx ↦ (hw_d1_at ht x hx).derivWithin (hud x hx)
    have hcd1_w : ContDiffOn ℝ 1 (w t) (Icc (0 : ℝ) 1) := by
      rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 by norm_num,
        contDiffOn_succ_iff_derivWithin hud]
      refine ⟨fun x hx ↦ (hw_d1_at ht x hx).differentiableWithinAt, fun h ↦ absurd h (by simp),
        contDiffOn_zero.mpr (((continuousOn_const (c := -(1 / 2 : ℝ))).mul hu_cont).mul
          (fun x hx ↦ (hw_d1_at ht x hx).continuousWithinAt) |>.congr fun x hx ↦ by
            dsimp only [Pi.mul_apply]; exact hd1_eq hx)⟩
    have hcd2_w : ContDiffOn ℝ 2 (w t) (Icc (0 : ℝ) 1) := by
      rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 by norm_num,
        contDiffOn_succ_iff_derivWithin hud]
      exact ⟨hcd1_w.differentiableOn one_ne_zero, fun h ↦ absurd h (by simp),
        (ContDiffOn.mul (ContDiffOn.mul contDiffOn_const hu_cd1) hcd1_w).congr fun x hx ↦
          hd1_eq hx⟩
    rw [show (3 : WithTop ℕ∞) = (2 : WithTop ℕ∞) + 1 by norm_num,
      contDiffOn_succ_iff_derivWithin hud]
    exact ⟨hcd2_w.differentiableOn (by norm_num), fun h ↦ absurd h (by simp),
      (ContDiffOn.mul (ContDiffOn.mul contDiffOn_const hu_cd2) hcd2_w).congr fun x hx ↦
        hd1_eq hx⟩
  have hw_d2_eq : EqOn (dIccB (dIccB (w t)))
      (fun x ↦ (-(1 / 2 : ℝ) * dIccB (u t) x + (1 / 4 : ℝ) * u t x ^ 2) * w t x)
      (Icc (0 : ℝ) 1) := fun x hx ↦ by
    have hd1_eq : EqOn (dIccB (w t)) (fun y ↦ -(1 / 2 : ℝ) * u t y * w t y) (Icc (0 : ℝ) 1) :=
      fun y hy ↦ (hw_d1_at ht y hy).derivWithin (hud y hy)
    have hdu : HasDerivWithinAt (u t) (dIccB (u t) x) (Icc (0 : ℝ) 1) x :=
      (hu_cd1.differentiableOn one_ne_zero x hx).hasDerivWithinAt
    rw [dIccB, derivWithin_congr hd1_eq (hd1_eq hx)]
    exact (((hdu.const_mul (-(1 / 2 : ℝ))).mul
      (hw_d1_at ht x hx)).derivWithin (hud x hx)).trans (by ring)
  have hw_dt_raw : ∀ {s : ℝ} (hs : 0 < s), ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun r ↦ w r x) (-(1 / 2 : ℝ) * (∫ ξ in (0 : ℝ)..x, u_t s ξ) * w s x) s := by
    intro s hs x hx; obtain ⟨C, hC⟩ := hut_bd s hs; have := isFiniteMeasure_Ioc_b 0 x
    have hsub : Ioc (0 : ℝ) x ⊆ Icc (0 : ℝ) 1 :=
      Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hx.2)
    have hd_int := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := u) (F' := u_t)
      (Filter.inter_mem (Ioi_mem_nhds hs) hC)
      (Filter.mem_of_superset (Ioi_mem_nhds hs) fun r hr ↦
        (hu_cd2_at hr).continuousOn.aestronglyMeasurable measurableSet_Icc |>.mono_set hsub)
      (((hu_cd2_at hs).continuousOn.integrableOn_Icc).mono_set hsub)
      ((hut_cont s hs).aestronglyMeasurable measurableSet_Icc |>.mono_set hsub)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun ξ hξ r hr ↦ (hr.2 ξ (hsub hξ)).2)
      (integrableOn_const (μ := volume) (hs := by simp))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun ξ hξ r hr ↦ hut_deriv r hr.1 ξ (hsub hξ))
    have h1 : HasDerivAt (fun r ↦ ∫ ξ in (0 : ℝ)..x, u r ξ) (∫ ξ in (0 : ℝ)..x, u_t s ξ) s := by
      simpa only [intervalIntegral.integral_of_le hx.1] using hd_int.2
    refine ((h1.const_mul (-(1 / 2 : ℝ))).exp).congr_deriv ?_; dsimp only [w]; ring
  have hu_cd2' : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) (u t) (Icc (0 : ℝ) 1) := by
    rwa [show (1 : WithTop ℕ∞) + 1 = 2 by norm_num]
  have hd_du_at : ∀ {ξ : ℝ} (hξ : ξ ∈ Ioo (0 : ℝ) 1),
      HasDerivAt (dIccB (u t)) (dIccB (dIccB (u t)) ξ) ξ := fun hξ ↦
    (((contDiffOn_succ_iff_derivWithin hud).mp hu_cd2').2.2.differentiableOn one_ne_zero _
      (Ioo_subset_Icc_self hξ)).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hξ.1 hξ.2)
  have hd_u_at : ∀ {ξ : ℝ} (hξ : ξ ∈ Ioo (0 : ℝ) 1), HasDerivAt (u t) (dIccB (u t) ξ) ξ :=
    fun hξ ↦ (hu_cd1.differentiableOn one_ne_zero _
      (Ioo_subset_Icc_self hξ)).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hξ.1 hξ.2)
  have hd_V_at : ∀ {ξ : ℝ} (hξ : ξ ∈ Ioo (0 : ℝ) 1), HasDerivAt V (deriv V ξ) ξ := fun hξ ↦
    ((hV.differentiableOn one_ne_zero _ (Ioo_subset_Icc_self hξ)).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds hξ.1 hξ.2)).congr_deriv (derivWithin_of_mem_nhds (Icc_mem_nhds hξ.1 hξ.2))
  have hftc_ut : ∀ x ∈ Icc (0 : ℝ) 1,
      ∫ ξ in (0 : ℝ)..x, u_t t ξ =
        (dIccB (u t) x - (1 / 2 : ℝ) * u t x ^ 2 + 2 * V x) - (dIccB (u t) 0 + 2 * V 0) := by
    intro x hx
    let F : ℝ → ℝ := fun ξ ↦ dIccB (u t) ξ - (1 / 2 : ℝ) * u t ξ ^ 2 + 2 * V ξ
    have hF_cont : ContinuousOn F (Icc (0 : ℝ) 1) :=
      (((contDiffOn_succ_iff_derivWithin hud).mp hu_cd2').2.2.continuousOn.sub
        (continuousOn_const.mul (hu_cont.pow 2))).add (continuousOn_const.mul hV.continuousOn)
    have hF_deriv : ∀ ξ ∈ Ioo (0 : ℝ) 1, HasDerivAt F (u_t t ξ) ξ := fun ξ hξ ↦
      ((((hd_du_at hξ).sub (((hd_u_at hξ).pow 2).const_mul (1 / 2 : ℝ))).add
        ((hd_V_at hξ).const_mul 2)).congr_deriv (by dsimp only [dIccB]; ring)).congr_deriv
        ((hu_pde ξ hξ).unique (hut_deriv t ht ξ (Ioo_subset_Icc_self hξ)))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
      (hF_cont.mono (Icc_subset_Icc_right hx.2))
      (fun ξ hξ ↦ hF_deriv ξ ⟨hξ.1, hξ.2.trans_le hx.2⟩)
      ((hut_cont t ht).mono (Icc_subset_Icc_right hx.2) |>.intervalIntegrable_of_Icc hx.1)]
    dsimp only [F]; rw [hu0]; ring
  let α : ℝ := (1 / 2 : ℝ) * (dIccB (u t) 0 + 2 * V 0)
  have hwt_deriv : ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ w s x) (dIccB (dIccB (w t)) x - V x * w t x + α * w t x) t := fun x hx ↦
    (hw_dt_raw ht x hx).congr_deriv (by rw [hftc_ut x hx, hw_d2_eq hx]; dsimp only [α]; ring)
  have hZt_deriv : HasDerivAt Z (-(∫ x in (0 : ℝ)..1, V x * w t x) + α * Z t) t := by
    obtain ⟨C, hC⟩ := hut_bd t ht; have := isFiniteMeasure_Ioc_b 0 1
    have hC_nn : 0 ≤ C :=
      le_trans (norm_nonneg _) (hC.self_of_nhds 0 (left_mem_Icc.2 zero_le_one)).1
    have hw_cont_s : ∀ {s : ℝ} (hs : 0 < s), ContinuousOn (w s) (Icc (0 : ℝ) 1) := fun hs ↦
      Real.continuous_exp.comp_continuousOn ((continuousOn_const (c := -(1 / 2 : ℝ))).mul
        (continuousOn_intervalIntegral_Icc (hu_cd2_at hs).continuousOn))
    let F' : ℝ → ℝ → ℝ := fun s x ↦ -(1 / 2 : ℝ) * (∫ ξ in (0 : ℝ)..x, u_t s ξ) * w s x
    have hF'_cont : ContinuousOn (F' t) (Icc (0 : ℝ) 1) :=
      ((continuousOn_const (c := -(1 / 2 : ℝ))).mul
        (continuousOn_intervalIntegral_Icc (hut_cont t ht))).mul (hw_cont_s ht)
    have hd_Z := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := w) (F' := F')
      (Filter.inter_mem (Ioi_mem_nhds ht) hC)
      (Filter.mem_of_superset (Ioi_mem_nhds ht) fun s hs ↦
        (hw_cont_s hs).aestronglyMeasurable measurableSet_Icc |>.mono_set Ioc_subset_Icc_self)
      ((hw_cont_s ht).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (hF'_cont.aestronglyMeasurable measurableSet_Icc |>.mono_set Ioc_subset_Icc_self)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx s hs ↦ by
        have hxI : x ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hx
        have hw_le : w s x ≤ Real.exp ((1 / 2 : ℝ) * C) := Real.exp_le_exp.mpr (by
          nlinarith [(abs_le.mp (abs_intervalIntegral_le_of_norm_le hC_nn
            (hu_cd2_at hs.1).continuousOn (fun ξ hξ ↦ (hs.2 ξ hξ).1) hxI)).1])
        dsimp only [F']; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
          abs_of_pos (by positivity : (0 : ℝ) < 1 / 2), abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left
          (abs_intervalIntegral_le_of_norm_le hC_nn (hut_cont s hs.1)
            (fun ξ hξ ↦ (hs.2 ξ hξ).2) hxI) (by positivity)) hw_le
          (Real.exp_pos _).le (by positivity))
      (integrableOn_const (μ := volume) (hs := by simp))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx s hs ↦
        hw_dt_raw hs.1 x (Ioc_subset_Icc_self hx))
    have hZ_eq : (fun s ↦ ∫ x in Ioc (0 : ℝ) 1, w s x) = Z :=
      funext fun s ↦ (intervalIntegral.integral_of_le zero_le_one).symm
    rw [hZ_eq] at hd_Z; refine hd_Z.2.congr_deriv ?_
    have hint_congr : ∫ x in Ioc (0 : ℝ) 1, F' t x =
        ∫ x in (0 : ℝ)..1, (dIccB (dIccB (w t)) x - V x * w t x + α * w t x) := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      exact setIntegral_congr_ae measurableSet_Ioc (.of_forall fun x hx ↦ by
        have hxI := Ioc_subset_Icc_self hx; dsimp only [F']
        rw [hftc_ut x hxI, hw_d2_eq hxI]; dsimp only [α]; ring)
    have hw_cd3' : ContDiffOn ℝ (((1 : WithTop ℕ∞) + 1) + 1) (w t) (Icc (0 : ℝ) 1) := by
      rwa [show (((1 : WithTop ℕ∞) + 1) + 1 : WithTop ℕ∞) = 3 by norm_num]
    have hd1_cont : ContinuousOn (dIccB (w t)) (Icc (0 : ℝ) 1) :=
      ((contDiffOn_succ_iff_derivWithin hud).mp
        (hw_cd3.of_le (by norm_num) : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) _ _)).2.2.continuousOn
    have hd2_cont : ContinuousOn (dIccB (dIccB (w t))) (Icc (0 : ℝ) 1) :=
      ((contDiffOn_succ_iff_derivWithin hud).mp
        ((contDiffOn_succ_iff_derivWithin hud).mp hw_cd3').2.2).2.2.continuousOn
    have hd2_int : IntervalIntegrable (dIccB (dIccB (w t))) volume 0 1 :=
      hd2_cont.intervalIntegrable_of_Icc zero_le_one
    have hVw_int : IntervalIntegrable (fun x ↦ V x * w t x) volume 0 1 :=
      (hV.continuousOn.mul hw_cd3.continuousOn).intervalIntegrable_of_Icc zero_le_one
    have haw_int : IntervalIntegrable (fun x ↦ α * w t x) volume 0 1 :=
      (continuousOn_const.mul hw_cd3.continuousOn).intervalIntegrable_of_Icc zero_le_one
    have hd2_ftc : ∫ x in (0 : ℝ)..1, dIccB (dIccB (w t)) x = 0 := by
      have hd_d1 : ∀ ξ ∈ Ioo (0 : ℝ) 1,
          HasDerivAt (dIccB (w t)) (dIccB (dIccB (w t)) ξ) ξ := fun ξ hξ ↦
        (((contDiffOn_succ_iff_derivWithin hud).mp hw_cd3').2.2.differentiableOn
          (by norm_num) ξ (Ioo_subset_Icc_self hξ)).hasDerivWithinAt.hasDerivAt
          (Icc_mem_nhds hξ.1 hξ.2)
      have hsub : ∫ y in (0 : ℝ)..1, dIccB (dIccB (w t)) y = dIccB (w t) 1 - dIccB (w t) 0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hd1_cont hd_d1 hd2_int
      rw [hsub, dIccB, (hw_d1_at ht 0 (left_mem_Icc.2 zero_le_one)).derivWithin
        (hud 0 (left_mem_Icc.2 zero_le_one)),
        (hw_d1_at ht 1 (right_mem_Icc.2 zero_le_one)).derivWithin
        (hud 1 (right_mem_Icc.2 zero_le_one)), hu0, hu1]; ring
    rw [hint_congr, intervalIntegral.integral_add (hd2_int.sub hVw_int) haw_int,
      intervalIntegral.integral_sub hd2_int hVw_int, hd2_ftc,
      intervalIntegral.integral_const_mul]
    dsimp only [Z]; ring
  have hvt_deriv : ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ vtilde s x)
        ((dIccB (dIccB (w t)) x - V x * w t x + α * w t x) / Z t -
          (-(∫ ξ in (0 : ℝ)..1, V ξ * w t ξ) + α * Z t) * w t x / Z t ^ 2) t := fun x hx ↦
    (((hwt_deriv x hx).div hZt_deriv hZ_pos.ne').congr_deriv
      (by field_simp [hZ_pos.ne'])).congr_of_eventuallyEq
      (Filter.mem_of_superset (Ioi_mem_nhds ht) fun s hs ↦ hv_eq hs hx)
  have hd1_v : EqOn (dIccB (vtilde t)) (fun y ↦ dIccB (w t) y / Z t) (Icc (0 : ℝ) 1) :=
    fun y hy ↦ by
      rw [dIccB, derivWithin_congr (hv_eq ht) (hv_eq ht hy)]
      exact (((hw_cd3.of_le (by norm_num)).differentiableOn one_ne_zero y
        hy).hasDerivWithinAt.div_const (Z t)).derivWithin (hud y hy)
  have hd2_v_eq : EqOn (dIccB (dIccB (vtilde t)))
      (fun y ↦ dIccB (dIccB (w t)) y / Z t) (Icc (0 : ℝ) 1) := fun y hy ↦ by
    have hcd2_w : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) (w t) (Icc (0 : ℝ) 1) :=
      hw_cd3.of_le (by norm_num)
    rw [dIccB, derivWithin_congr hd1_v (hd1_v hy)]
    exact ((((contDiffOn_succ_iff_derivWithin hud).mp hcd2_w).2.2.differentiableOn
      one_ne_zero y hy).hasDerivWithinAt.div_const (Z t)).derivWithin (hud y hy)
  have hint_V : ∫ ξ in (0 : ℝ)..1, V ξ * vtilde t ξ =
      (∫ ξ in (0 : ℝ)..1, V ξ * w t ξ) / Z t := by
    rw [← intervalIntegral.integral_div]; refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    rw [uIcc_of_le zero_le_one] at hξ; rw [hv_eq ht hξ]; ring
  refine ⟨(hw_cd3.div_const (Z t)).congr (hv_eq ht),
    fun x hx ↦ by rw [hv_eq ht hx]; exact div_pos (Real.exp_pos _) hZ_pos,
    ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : ∫ x in (0 : ℝ)..1, vtilde t x = ∫ x in (0 : ℝ)..1, w t x / Z t :=
      intervalIntegral.integral_congr fun x hx ↦ hv_eq ht (by rwa [uIcc_of_le zero_le_one] at hx)
    rw [h1, intervalIntegral.integral_div]; exact div_self hZ_pos.ne'
  · rw [derivWithin_congr (hv_eq ht) (hv_eq ht (left_mem_Icc.2 zero_le_one)),
      ((hw_d1_at ht 0 (left_mem_Icc.2 zero_le_one)).div_const (Z t)).derivWithin
      (hud 0 (left_mem_Icc.2 zero_le_one)), hu0]; simp
  · rw [derivWithin_congr (hv_eq ht) (hv_eq ht (right_mem_Icc.2 zero_le_one)),
      ((hw_d1_at ht 1 (right_mem_Icc.2 zero_le_one)).div_const (Z t)).derivWithin
      (hud 1 (right_mem_Icc.2 zero_le_one)), hu1]; simp
  · intro x hx; have hxI := Ioo_subset_Icc_self hx
    refine (hvt_deriv x hxI).congr_deriv ?_
    change _ = dIccB (dIccB (vtilde t)) x - V x * vtilde t x +
      (∫ ξ in (0 : ℝ)..1, V ξ * vtilde t ξ) * vtilde t x
    rw [hd2_v_eq hxI, hint_V, hv_eq ht hxI]; field_simp [hZ_pos.ne']; ring
  · intro x hx; have hxI := Ioo_subset_Icc_self hx
    have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
    have hdx_eq : ∀ {s : ℝ} (hs : 0 < s),
        deriv (fun y ↦ vtilde s y) x = -(1 / 2 : ℝ) * u s x * vtilde s x := fun {s} hs ↦ by
      have hev : (fun y ↦ vtilde s y) =ᶠ[𝓝 x] fun y ↦ w s y / Z s :=
        Filter.mem_of_superset hnhds fun y hy ↦ hv_eq hs hy
      rw [hev.deriv_eq, ← derivWithin_of_mem_nhds hnhds,
        (((hw_d1_at hs x hxI).div_const (Z s)).derivWithin (hud x hxI)), hv_eq hs hxI]; ring
    have hdt_dx := (((hut_deriv t ht x hxI).const_mul (-(1 / 2 : ℝ))).mul
      (hvt_deriv x hxI)).congr_of_eventuallyEq (Filter.mem_of_superset (Ioi_mem_nhds ht)
        fun s hs ↦ by dsimp only [Pi.mul_apply]; exact (hdx_eq hs).trans (by ring))
    refine hdt_dx.congr_deriv ?_
    have hrhs_eq : (fun y ↦ dIccB (dIccB (vtilde t)) y - V y * vtilde t y +
        (∫ ξ in (0 : ℝ)..1, V ξ * vtilde t ξ) * vtilde t y) =ᶠ[𝓝 x]
        fun y ↦ (-(1 / 2 : ℝ) * dIccB (u t) y + (1 / 4 : ℝ) * u t y ^ 2 - V y +
          (∫ ξ in (0 : ℝ)..1, V ξ * w t ξ) / Z t) * (w t y / Z t) :=
      Filter.mem_of_superset hnhds fun y hy ↦ by
        change dIccB (dIccB (vtilde t)) y - V y * vtilde t y +
            (∫ ξ in (0 : ℝ)..1, V ξ * vtilde t ξ) * vtilde t y =
          (-(1 / 2 : ℝ) * dIccB (u t) y + (1 / 4 : ℝ) * u t y ^ 2 - V y +
            (∫ ξ in (0 : ℝ)..1, V ξ * w t ξ) / Z t) * (w t y / Z t)
        rw [hd2_v_eq hy, hint_V, hv_eq ht hy]; dsimp only; rw [hw_d2_eq hy]; ring
    change _ = deriv (fun y ↦ dIccB (dIccB (vtilde t)) y - V y * vtilde t y +
      (∫ ξ in (0 : ℝ)..1, V ξ * vtilde t ξ) * vtilde t y) x
    rw [hrhs_eq.deriv_eq]
    set cV : ℝ := (∫ ξ in (0 : ℝ)..1, V ξ * w t ξ) / Z t
    have hfac1 : HasDerivAt
        (fun y ↦ -(1 / 2 : ℝ) * dIccB (u t) y + (1 / 4 : ℝ) * u t y ^ 2 - V y + cV)
        (-(1 / 2 : ℝ) * dIccB (dIccB (u t)) x + (1 / 2 : ℝ) * u t x * dIccB (u t) x - deriv V x)
        x :=
      (((((hd_du_at hx).const_mul (-(1 / 2 : ℝ))).add
        (((hd_u_at hx).pow 2).const_mul (1 / 4 : ℝ))).sub (hd_V_at hx)).add_const cV).congr_deriv
        (by ring)
    have hfac2 : HasDerivAt (fun y ↦ w t y / Z t) ((-(1 / 2 : ℝ) * u t x * w t x) / Z t) x :=
      ((hw_d1_at ht x hxI).hasDerivAt hnhds).div_const (Z t)
    change _ = deriv ((fun y ↦ -(1 / 2 : ℝ) * dIccB (u t) y + (1 / 4 : ℝ) * u t y ^ 2 - V y + cV) *
      (fun y ↦ w t y / Z t)) x
    rw [(hfac1.mul hfac2).deriv, hv_eq ht hxI,
      ((hut_deriv t ht x hxI).unique (hu_pde x hx)), hw_d2_eq hxI]
    dsimp only [dIccB, cV, α]; field_simp [hZ_pos.ne']; ring

end ClassicalEquivalence

/-! ### 2. Global Forced Burgers Flow `Φ^t_ℬ`, Intertwining, and `C^∞` Regularity -/

section BurgersSemiflow

/-- Global forced viscous Burgers semiflow `Φ^t_ℬ : L²(0, 1) → L²(0, 1)` defined via the
Cole–Hopf conjugation `Φ^t_ℬ(u₀) = C(Φ^t_ℋ(H(u₀)))` for `t > 0` (`id` for `t ≤ 0`,
`main.tex` §3.2 Eq. `\label{projtraj}` and §5.1 `\label{ssregB}`). -/
def burgersFlow (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (t : ℝ)
    (u₀ : L2UnitInterval) : L2UnitInterval :=
  if t ≤ 0 then u₀ else coleTransform (linearHeatFlow V hV t (hopfTransform u₀))

/-- Unfolding identity for `burgersFlow`. -/
theorem burgersFlow_def (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (t : ℝ)
    (u₀ : L2UnitInterval) :
    burgersFlow V hV t u₀ =
      if t ≤ 0 then u₀ else coleTransform (linearHeatFlow V hV t (hopfTransform u₀)) := by
  rw [burgersFlow]

/-- Initial identity `burgersFlow V hV 0 u₀ = u₀`. -/
@[simp, grind =]
theorem burgersFlow_zero (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (u₀ : L2UnitInterval) :
    burgersFlow V hV 0 u₀ = u₀ := by rw [burgersFlow_def, ite_eq_left le_rfl]

/-- Evaluation of `burgersFlow` for `t > 0`. -/
theorem burgersFlow_of_pos (V : ℝ → ℝ) (hV : IsRegularPosPotential V) {t : ℝ} (ht : 0 < t)
    (u₀ : L2UnitInterval) :
    burgersFlow V hV t u₀ = coleTransform (linearHeatFlow V hV t (hopfTransform u₀)) := by
  rw [burgersFlow_def, ite_eq_right (not_le.mpr ht)]

/-- Evaluation of `burgersFlow` for all `t ≥ 0`. -/
theorem burgersFlow_of_nonneg (V : ℝ → ℝ) (hV : IsRegularPosPotential V) {t : ℝ} (ht : 0 ≤ t)
    (u₀ : L2UnitInterval) :
    burgersFlow V hV t u₀ = coleTransform (linearHeatFlow V hV t (hopfTransform u₀)) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [burgersFlow_zero, linearHeatFlow_zero, ContinuousLinearMap.id_apply,
      coleTransform_hopfTransform]
  · exact burgersFlow_of_pos V hV ht_pos u₀

/-- Intertwining with the linear heat flow (`main.tex` §3.2 Eq. `\label{projtraj}`):
`Φ^t_ℬ(C(v₀)) = C(Φ^t_ℋ(v₀))` for every `v₀ ∈ posH1Set` and `t ≥ 0`. -/
theorem burgersFlow_coleTransform (V : ℝ → ℝ) (hV : IsRegularPosPotential V) {t : ℝ}
    (ht : 0 ≤ t) {v₀ : H1UnitInterval} (hv₀ : v₀ ∈ posH1Set) :
    burgersFlow V hV t (coleTransform v₀) =
      coleTransform (linearHeatFlow V hV t v₀) := by
  have hm : spatialMean v₀ ≠ 0 := (spatialMean_pos_of_mem_posH1Set hv₀).ne'
  rw [burgersFlow_of_nonneg V hV ht, hopfTransform_coleTransform_of_mem_posH1Set hv₀, map_smul,
    coleTransform_smul (inv_ne_zero hm) (linearHeatFlow_mem_posH1Set hV ht hv₀)]

/-- Semiflow property `Φ^{t+s}_ℬ(u₀) = Φ^t_ℬ(Φ^s_ℬ(u₀))` for `t, s ≥ 0`. -/
theorem burgersFlow_add (V : ℝ → ℝ) (hV : IsRegularPosPotential V) {t s : ℝ}
    (ht : 0 ≤ t) (hs : 0 ≤ s) (u₀ : L2UnitInterval) :
    burgersFlow V hV (t + s) u₀ = burgersFlow V hV t (burgersFlow V hV s u₀) := by
  have hvs := linearHeatFlow_mem_posH1Set hV hs (hopfTransform_mem_posH1Set u₀)
  rw [burgersFlow_of_nonneg V hV hs u₀, burgersFlow_coleTransform V hV ht hvs,
    ← ContinuousLinearMap.comp_apply, ← linearHeatFlow_add hV ht hs,
    ← burgersFlow_of_nonneg V hV (add_nonneg ht hs) u₀]

/-- Continuity of `burgersFlow V hV t : L²(0, 1) → L²(0, 1)` for every `t : ℝ`. -/
theorem continuous_burgersFlow (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (t : ℝ) :
    Continuous (burgersFlow V hV t) := by
  by_cases ht : t ≤ 0
  · exact continuous_id.congr fun u₀ ↦ by rw [burgersFlow_def, ite_eq_left ht]; rfl
  · refine (differentiableOn_coleTransform.continuousOn.comp_continuous
      ((linearHeatFlow V hV t).continuous.comp
        (continuous_subtype_val.comp hopfHomeomorph.continuous))
      fun u₀ ↦ linearHeatFlow_mem_posH1Set hV (not_le.mp ht).le
        (hopfTransform_mem_posH1Set u₀)).congr fun u₀ ↦ by
      rw [burgersFlow_def, ite_eq_right ht]; rfl

/-- Strong `L²(0, 1)` continuity of `t ↦ burgersFlow V hV t u₀` on `[0, ∞)`. -/
theorem continuousOn_burgersFlow_time (V : ℝ → ℝ) (hV : IsRegularPosPotential V)
    (u₀ : L2UnitInterval) : ContinuousOn (fun t ↦ burgersFlow V hV t u₀) (Ici 0) :=
  (differentiableOn_coleTransform.continuousOn.comp
    (continuousOn_linearHeatFlow hV (hopfTransform u₀))
    fun _ ht ↦ linearHeatFlow_mem_posH1Set hV ht (hopfTransform_mem_posH1Set u₀)).congr
    fun _ ht ↦ burgersFlow_of_nonneg V hV ht u₀

/-- Pointwise evaluation `u(t, x) = classicalCole (linearHeatEval V hV (hopfTransform u₀) t) x`
of the forced Burgers flow on `[0, 1]` (`main.tex` §5.1 `\label{ssregB}`). -/
def burgersEval (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (u₀ : L2UnitInterval)
    (t x : ℝ) : ℝ :=
  classicalCole (linearHeatEval V hV (hopfTransform u₀) t) x

/-- Unfolding identity for `burgersEval`. -/
theorem burgersEval_def (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (u₀ : L2UnitInterval)
    (t x : ℝ) :
    burgersEval V hV u₀ t x = classicalCole (linearHeatEval V hV (hopfTransform u₀) t) x := by
  rw [burgersEval]

/-- Exponential damping summability `(1 + μ_n)^p exp(-μ_n t)` for `t > 0`. -/
theorem summable_one_add_eigenval_pow_mul_exp_burgers (V : ℝ → ℝ) (hV : IsRegularPosPotential V)
    (p : ℕ) {t : ℝ} (ht : 0 < t) :
    Summable (fun n ↦ (1 + eigenval V n) ^ p * Real.exp (-eigenval V n * t)) := by
  let K : ℝ := (infPot V)⁻¹ + 1
  have hK_nn : 0 ≤ K := by dsimp [K]; have := hV.infPot_pos; positivity
  refine Summable.of_nonneg_of_le (fun n ↦ by have := (eigenval_pos hV n).le; positivity)
    (fun n ↦ ?_)
    ((summable_one_div_eigenval hV).mul_left (K ^ p * ((p + 1).factorial / t ^ (p + 1))))
  have hμ := eigenval_pos hV n
  have h1 : 1 ≤ (infPot V)⁻¹ * eigenval V n := by
    rw [inv_mul_eq_div, one_le_div hV.infPot_pos]; exact infPot_le_eigenval hV n
  have hpow : (1 + eigenval V n) ^ p ≤ K ^ p * (eigenval V n) ^ p :=
    (pow_le_pow_left₀ (by positivity) (by linarith : 1 + eigenval V n ≤ K * eigenval V n)
      p).trans_eq (mul_pow _ _ _)
  have hexp :
      (eigenval V n * t) ^ (p + 1) * Real.exp (-eigenval V n * t) ≤ (p + 1).factorial := by
    have hA := (div_le_iff₀' (by positivity : (0 : ℝ) < (p + 1).factorial)).mp
      (Real.pow_div_factorial_le_exp (eigenval V n * t) (by positivity) (p + 1))
    exact (mul_le_mul_of_nonneg_right hA (Real.exp_pos _).le).trans_eq (by
      rw [mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, mul_one])
  have hμ_exp : (eigenval V n) ^ (p + 1) * Real.exp (-eigenval V n * t) ≤
      (p + 1).factorial / t ^ (p + 1) := by
    rw [mul_pow] at hexp; rw [le_div_iff₀ (pow_pos ht _)]
    exact (by ring : eigenval V n ^ (p + 1) * Real.exp (-eigenval V n * t) * t ^ (p + 1) =
      eigenval V n ^ (p + 1) * t ^ (p + 1) * Real.exp (-eigenval V n * t)).le.trans hexp
  calc (1 + eigenval V n) ^ p * Real.exp (-eigenval V n * t)
      ≤ K ^ p * ((eigenval V n) ^ p * Real.exp (-eigenval V n * t)) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = K ^ p * (((eigenval V n) ^ (p + 1) * Real.exp (-eigenval V n * t)) *
          (1 / eigenval V n)) := by rw [pow_succ]; field_simp [hμ.ne']
    _ ≤ (K ^ p * ((p + 1).factorial / t ^ (p + 1))) * (1 / eigenval V n) :=
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hμ_exp (by positivity))
          (pow_nonneg hK_nn p)).trans_eq (by ring)

private lemma hasDerivWithinAt_tsum_Icc_b {f f' : ℕ → ℝ → ℝ} {u u' : ℕ → ℝ}
    (hf_cont : ∀ n, ContinuousOn (f n) (Icc 0 1)) (hf'_cont : ∀ n, ContinuousOn (f' n) (Icc 0 1))
    (hf_deriv : ∀ n, ∀ ξ ∈ Ioo (0 : ℝ) 1, HasDerivAt (f n) (f' n ξ) ξ)
    (hu_sum : Summable u) (hu_bd : ∀ n, ∀ x ∈ Icc (0 : ℝ) 1, ‖f n x‖ ≤ u n)
    (hu'_sum : Summable u') (hu'_bd : ∀ n, ∀ x ∈ Icc (0 : ℝ) 1, ‖f' n x‖ ≤ u' n)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun y ↦ ∑' n, f n y) (∑' n, f' n x) (Icc 0 1) x := by
  have hcont' : ContinuousOn (fun y ↦ ∑' n, f' n y) (Icc 0 1) :=
    continuousOn_tsum hf'_cont hu'_sum hu'_bd
  have hftc : ∀ y ∈ Icc (0 : ℝ) 1,
      (∑' n, f n y) = (∑' n, f n 0) + ∫ ξ in (0 : ℝ)..y, ∑' n, f' n ξ := fun y hy ↦ by
    have hsub : Ioo (0 : ℝ) y ⊆ Icc (0 : ℝ) 1 :=
      Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hy.2)
    have hswap : ∫ ξ in (0 : ℝ)..y, (∑' n, f' n ξ) = ∑' n, ∫ ξ in (0 : ℝ)..y, f' n ξ := by
      simp_rw [intervalIntegral.integral_of_le hy.1, integral_Ioc_eq_integral_Ioo]
      refine (integral_tsum_of_summable_integral_norm
        (fun n ↦ (hf'_cont n).integrableOn_Icc.mono_set hsub) ?_).symm
      have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) y)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
      refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun n ↦ ?_) (hu'_sum.mul_left y)
      rw [← (show (∫ _ in Ioo (0 : ℝ) y, u' n) = y * u' n by
        rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo, sub_zero,
          ENNReal.toReal_ofReal hy.1])]
      exact setIntegral_mono_on ((hf'_cont n).norm.integrableOn_Icc.mono_set hsub)
        (integrableOn_const (hs := by simp)) measurableSet_Ioo
        fun ξ hξ ↦ hu'_bd n ξ ⟨hξ.1.le, hξ.2.le.trans hy.2⟩
    rw [hswap]; simp_rw [fun n ↦ intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.1
      ((hf_cont n).mono (Icc_subset_Icc_right hy.2))
      (fun ξ hξ ↦ hf_deriv n ξ ⟨hξ.1, hξ.2.trans_le hy.2⟩)
      (((hf'_cont n).mono (Icc_subset_Icc_right hy.2)).intervalIntegrable_of_Icc hy.1)]
    rw [(Summable.of_norm_bounded hu_sum fun n ↦ hu_bd n y hy).tsum_sub
      (Summable.of_norm_bounded hu_sum fun n ↦ hu_bd n 0 (left_mem_Icc.2 zero_le_one))]; ring
  have : Fact (x ∈ Icc (0 : ℝ) 1) := ⟨hx⟩
  exact ((intervalIntegral.integral_hasDerivWithinAt_right (a := (0 : ℝ)) (b := x)
    ((hcont'.intervalIntegrable_of_Icc zero_le_one).mono_set (by
      rw [uIcc_of_le zero_le_one, uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2))
    ⟨Icc 0 1, self_mem_nhdsWithin, hcont'.aestronglyMeasurable measurableSet_Icc⟩
    (hcont' x hx)).const_add (∑' n, f n 0)).congr hftc (hftc x hx)

private lemma dIccB_iterate_congr {f g : ℝ → ℝ} (hfg : EqOn f g (Icc (0 : ℝ) 1)) (k : ℕ) :
    EqOn (dIccB^[k] f) (dIccB^[k] g) (Icc (0 : ℝ) 1) := by
  induction k with
  | zero => exact hfg
  | succ k ih =>
    intro x hx; simp only [Function.iterate_succ', Function.comp_apply, dIccB]
    exact derivWithin_congr ih (ih hx)

private lemma contDiffOn_dIccB_iterate {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Icc (0 : ℝ) 1)) (k : ℕ) :
    ContDiffOn ℝ ∞ (dIccB^[k] f) (Icc (0 : ℝ) 1) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ', Function.comp_apply]
    have h1 : ContDiffOn ℝ ((⊤ : ℕ∞) + 1) (dIccB^[k] f) (Icc (0 : ℝ) 1) := by simpa using ih
    exact ((contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)).mp h1).2.2

private lemma dIccB_iterate_add {f g : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Icc (0 : ℝ) 1))
    (hg : ContDiffOn ℝ ∞ g (Icc (0 : ℝ) 1)) (k : ℕ) :
    EqOn (dIccB^[k] (fun x ↦ f x + g x))
      (fun x ↦ dIccB^[k] f x + dIccB^[k] g x) (Icc (0 : ℝ) 1) := by
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro x hx; simp only [Function.iterate_succ', Function.comp_apply]
    rw [dIccB, derivWithin_congr ih (ih hx)]
    exact (((contDiffOn_dIccB_iterate hf k).differentiableOn (by simp) x hx).hasDerivWithinAt.add
      ((contDiffOn_dIccB_iterate hg k).differentiableOn
        (by simp) x hx).hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)

private lemma dIccB_iterate_const_mul (c : ℝ) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Icc (0 : ℝ) 1)) (k : ℕ) :
    EqOn (dIccB^[k] (fun x ↦ c * f x)) (fun x ↦ c * dIccB^[k] f x) (Icc (0 : ℝ) 1) := by
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro x hx; simp only [Function.iterate_succ', Function.comp_apply]
    rw [dIccB, derivWithin_congr ih (ih hx)]
    exact (((contDiffOn_dIccB_iterate hf k).differentiableOn
      (by simp) x hx).hasDerivWithinAt.const_mul c).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)

private lemma dIccB_iterate_mul_le {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Icc (0 : ℝ) 1)) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {g : ℝ → ℝ}, ContDiffOn ℝ ∞ g (Icc (0 : ℝ) 1) →
      ∀ {B : ℝ}, 0 ≤ B → (∀ j ≤ k, ∀ x ∈ Icc (0 : ℝ) 1, |dIccB^[j] g x| ≤ B) →
      ∀ x ∈ Icc (0 : ℝ) 1, |dIccB^[k] (fun y ↦ f y * g y) x| ≤ C * B := by
  induction k generalizing f with
  | zero =>
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
    refine ⟨max 0 M, le_max_left 0 M, fun {_} _ {_} _ hB x hx ↦ ?_⟩
    rw [Function.iterate_zero_apply, abs_mul]
    exact mul_le_mul ((hM x hx).trans (le_max_right 0 M)) (hB 0 (Nat.zero_le _) x hx)
      (abs_nonneg _) (le_max_left 0 M)
  | succ k ih =>
    obtain ⟨C₁, hC₁, hih1⟩ := ih hf; obtain ⟨C₂, hC₂, hih2⟩ := ih (contDiffOn_dIccB_iterate hf 1)
    refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun {g} hg {B} hB_nn hB x hx ↦ ?_⟩
    have hprod_d : EqOn (dIccB (fun y ↦ f y * g y))
        (fun y ↦ dIccB^[1] f y * g y + f y * dIccB^[1] g y) (Icc (0 : ℝ) 1) := fun y hy ↦
      (((hf.differentiableOn (by simp) y hy).hasDerivWithinAt).mul
        ((hg.differentiableOn (by simp) y hy).hasDerivWithinAt)).derivWithin
        (uniqueDiffOn_Icc zero_lt_one y hy)
    rw [Function.iterate_succ_apply, dIccB_iterate_congr hprod_d k hx,
      dIccB_iterate_add ((contDiffOn_dIccB_iterate hf 1).mul hg)
        (hf.mul (contDiffOn_dIccB_iterate hg 1)) k hx]
    calc |dIccB^[k] (fun z ↦ dIccB^[1] f z * g z) x +
            dIccB^[k] (fun z ↦ f z * dIccB^[1] g z) x|
        ≤ |dIccB^[k] (fun z ↦ dIccB^[1] f z * g z) x| +
            |dIccB^[k] (fun z ↦ f z * dIccB^[1] g z) x| := abs_add_le _ _
      _ ≤ C₂ * B + C₁ * B := add_le_add
          (hih2 hg hB_nn (fun j hj y hy ↦ hB j (Nat.le_succ_of_le hj) y hy) x hx)
          (hih1 (contDiffOn_dIccB_iterate hg 1) hB_nn (fun j hj y hy ↦ by
            rw [← Function.iterate_add_apply]; exact hB (j + 1) (Nat.succ_le_succ hj) y hy) x hx)
      _ = (C₁ + C₂) * B := by ring

private lemma abs_dIccB_iterate_eigenfunc_le {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ j ≤ k, ∀ x ∈ Icc (0 : ℝ) 1,
      |dIccB^[j] (eigenfunc V n) x| ≤ C * (1 + eigenval V n) ^ (k + 1) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · refine ⟨2, by norm_num, fun n j hj x hx ↦ ?_⟩
      cases Nat.eq_zero_of_le_zero hj; rw [Function.iterate_zero_apply, pow_one]
      have hsq : Real.sqrt (eigenval V n) ≤ 1 + eigenval V n := by
        nlinarith [Real.sqrt_nonneg (eigenval V n), Real.sq_sqrt (eigenval_pos hV n).le]
      linarith [abs_eigenfunc_le hV n hx, hsq, (eigenval_pos hV n).le]
    · obtain ⟨C₀, hC₀, h0⟩ := ih 0 (by omega)
      refine ⟨max C₀ (potConst V), le_trans hC₀ (le_max_left _ _), fun n j hj x hx ↦ ?_⟩
      have hμ := (eigenval_pos hV n).le; have hbase1 : 1 ≤ 1 + eigenval V n := by linarith
      rcases Nat.of_le_succ hj with hj0 | rfl
      · exact (h0 n j hj0 x hx).trans (mul_le_mul (le_max_left _ _)
          (pow_le_pow_right₀ hbase1 (by omega)) (by positivity) (by positivity))
      · rw [Function.iterate_one]
        have hsq1 : 1 + eigenval V n ≤ (1 + eigenval V n) ^ 2 := by nlinarith
        exact ((abs_derivWithin_eigenfunc_le hV n hx).trans (mul_le_mul_of_nonneg_left
          hsq1 (potConst_pos V).le)).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
    · obtain ⟨C₁, hC₁, hbound_k⟩ := ih k (by omega)
      obtain ⟨C₁', hC₁', hbound_k1⟩ := ih (k + 1) (by omega)
      obtain ⟨C₂, hC₂, hmul⟩ := dIccB_iterate_mul_le hV.contDiffOn k
      refine ⟨max C₁' (C₂ * C₁ + C₁), le_trans hC₁' (le_max_left _ _), fun n j hj x hx ↦ ?_⟩
      have hμ := (eigenval_pos hV n).le; have hbase1 : 1 ≤ 1 + eigenval V n := by linarith
      rcases Nat.of_le_succ hj with hj' | rfl
      · exact (hbound_k1 n j hj' x hx).trans (mul_le_mul (le_max_left _ _)
          (pow_le_pow_right₀ hbase1 (by omega)) (by positivity) (by positivity))
      · have hode : EqOn (dIccB^[2] (eigenfunc V n))
            (fun y ↦ V y * eigenfunc V n y + (-eigenval V n) * eigenfunc V n y) (Icc 0 1) :=
          fun y hy ↦ by
            rw [Function.iterate_succ_apply, Function.iterate_one]; dsimp only [dIccB]
            linarith [secondDerivWithin_eigenfunc_sub_mul_eq hV n hy]
        have hadd := dIccB_iterate_add (hV.contDiffOn.mul (contDiffOn_eigenfunc hV n))
          (((contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : ℝ ↦ -eigenval V n) (Icc 0 1))).mul
            (contDiffOn_eigenfunc hV n)) k hx
        have hcmul := dIccB_iterate_const_mul (-eigenval V n) (contDiffOn_eigenfunc hV n) k hx
        rw [show (k + 1).succ = k + 2 by rfl, Function.iterate_add_apply,
          dIccB_iterate_congr hode k hx, hadd]; dsimp only [Pi.add_apply]; rw [hcmul]
        have h1 := hmul (contDiffOn_eigenfunc hV n) (by positivity) (hbound_k n) x hx
        have h2 : |-eigenval V n * dIccB^[k] (eigenfunc V n) x| ≤
            C₁ * (1 + eigenval V n) ^ (k + 2) := by
          rw [abs_mul, abs_neg, abs_of_nonneg hμ]
          exact ((mul_le_mul_of_nonneg_left (hbound_k n k le_rfl x hx) hμ).trans
            (mul_le_mul_of_nonneg_right (by linarith : eigenval V n ≤ 1 + eigenval V n)
              (by positivity))).trans_eq (by rw [pow_succ]; ring)
        have hpow13 := pow_le_pow_right₀ hbase1 (show k + 1 ≤ k + 3 by omega)
        have hpow23 := pow_le_pow_right₀ hbase1 (show k + 2 ≤ k + 3 by omega)
        calc _ ≤ |dIccB^[k] (fun y ↦ V y * eigenfunc V n y) x| +
                |-eigenval V n * dIccB^[k] (eigenfunc V n) x| := abs_add_le _ _
          _ ≤ (C₂ * C₁ + C₁) * (1 + eigenval V n) ^ (k + 3) := by
              rw [add_mul, mul_assoc]
              exact add_le_add (h1.trans (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hpow13 hC₁) hC₂))
                (h2.trans (mul_le_mul_of_nonneg_left hpow23 hC₁))
          _ ≤ max C₁' (C₂ * C₁ + C₁) * (1 + eigenval V n) ^ (k + 3) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

private lemma linearHeatEval_iterate_data {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (v₀ : H1UnitInterval) {t : ℝ} (ht : 0 < t) :
    ContDiffOn ℝ ∞ (fun x ↦ linearHeatEval V hV v₀ t x) (Icc (0 : ℝ) 1) ∧
    ∀ (m : ℕ), ∀ x ∈ Icc (0 : ℝ) 1,
      dIccB^[m] (fun y ↦ linearHeatEval V hV v₀ t y) x =
        ∑' n, Real.exp (-eigenval V n * t) * fourierCoeff V n v₀ *
          dIccB^[m] (eigenfunc V n) x := by
  let u₀ := TauCeti.W1p.value v₀
  have hc_eq : ∀ n, fourierCoeffL2 V n u₀ = fourierCoeff V n v₀ := fun n ↦ by
    rw [fourierCoeff_def, ContinuousLinearMap.comp_apply, TauCeti.W1p.valueL_apply]
  have hc_le : ∀ n, |fourierCoeffL2 V n u₀| ≤ ‖u₀‖ := fun n ↦ by
    rw [fourierCoeffL2_apply]
    exact (abs_real_inner_le_norm _ _).trans_eq (by rw [norm_eigenfuncL2 hV n, one_mul])
  have hterm_bd : ∀ m : ℕ, ∃ u : ℕ → ℝ, Summable u ∧ ∀ n, ∀ x ∈ Icc (0 : ℝ) 1,
      ‖Real.exp (-eigenval V n * t) * fourierCoeffL2 V n u₀ *
        dIccB^[m] (eigenfunc V n) x‖ ≤ u n := fun m ↦ by
    obtain ⟨C, _, hbd⟩ := abs_dIccB_iterate_eigenfunc_le hV m
    refine ⟨fun n ↦ (‖u₀‖ * C) * ((1 + eigenval V n) ^ (m + 1) * Real.exp (-eigenval V n * t)),
      (summable_one_add_eigenval_pow_mul_exp_burgers V hV (m + 1) ht).mul_left (‖u₀‖ * C),
      fun n x hx ↦ ?_⟩
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (hc_le n) (Real.exp_pos _).le)
      (hbd n m le_rfl x hx) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hd_all : ∀ (m : ℕ), ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt
        (fun y ↦ ∑' n, Real.exp (-eigenval V n * t) * fourierCoeffL2 V n u₀ *
          dIccB^[m] (eigenfunc V n) y)
        (∑' n, Real.exp (-eigenval V n * t) * fourierCoeffL2 V n u₀ *
          dIccB^[m + 1] (eigenfunc V n) x) (Icc 0 1) x := fun m x hx ↦ by
    obtain ⟨u₁, hu₁_sum, hu₁_bd⟩ := hterm_bd m; obtain ⟨u₂, hu₂_sum, hu₂_bd⟩ := hterm_bd (m + 1)
    exact hasDerivWithinAt_tsum_Icc_b
      (fun n ↦ continuousOn_const.mul
        (contDiffOn_dIccB_iterate (contDiffOn_eigenfunc hV n) m).continuousOn)
      (fun n ↦ continuousOn_const.mul
        (contDiffOn_dIccB_iterate (contDiffOn_eigenfunc hV n) (m + 1)).continuousOn)
      (fun n ξ hξ ↦ by
        rw [Function.iterate_succ_apply']
        exact (((contDiffOn_dIccB_iterate (contDiffOn_eigenfunc hV n) m).differentiableOn
          (by simp) ξ (Ioo_subset_Icc_self hξ)).hasDerivWithinAt.hasDerivAt
          (Icc_mem_nhds hξ.1 hξ.2)).const_mul _)
      hu₁_sum hu₁_bd hu₂_sum hu₂_bd hx
  have hseries_cd : ∀ (j m : ℕ), ContDiffOn ℝ j
      (fun y ↦ ∑' n, Real.exp (-eigenval V n * t) * fourierCoeffL2 V n u₀ *
        dIccB^[m] (eigenfunc V n) y) (Icc (0 : ℝ) 1) := by
    intro j; induction j with
    | zero =>
      intro m; obtain ⟨u₁, hu₁_sum, hu₁_bd⟩ := hterm_bd m
      rw [Nat.cast_zero, contDiffOn_zero]
      exact continuousOn_tsum (fun n ↦ continuousOn_const.mul
        (contDiffOn_dIccB_iterate (contDiffOn_eigenfunc hV n) m).continuousOn) hu₁_sum hu₁_bd
    | succ j ihj =>
      intro m; have hud := uniqueDiffOn_Icc zero_lt_one
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_derivWithin hud]
      exact ⟨fun x hx ↦ (hd_all m x hx).differentiableWithinAt, fun h ↦ absurd h (by simp),
        (ihj (m + 1)).congr fun x hx ↦ (hd_all m x hx).derivWithin (hud x hx)⟩
  have h0_eq : EqOn (fun y ↦ linearHeatEval V hV v₀ t y)
      (fun y ↦ ∑' n, Real.exp (-eigenval V n * t) * fourierCoeffL2 V n u₀ *
        dIccB^[0] (eigenfunc V n) y) (Icc (0 : ℝ) 1) := fun x _ ↦ by
    dsimp only; simp_rw [Function.iterate_zero_apply]
    rw [linearHeatEval_eq_linearHeatEvalOfL2 hV v₀ ht x]
    exact (hasSum_linearHeatEvalOfL2 hV u₀ ht x).tsum_eq.symm
  refine ⟨(contDiffOn_infty.mpr fun j ↦ hseries_cd j 0).congr h0_eq, fun m ↦ ?_⟩
  induction m with
  | zero => intro x hx; simp only [Function.iterate_zero_apply, ← hc_eq]; exact h0_eq hx
  | succ m ihm =>
    intro x hx
    rw [Function.iterate_succ_apply', dIccB, derivWithin_congr ihm (ihm x hx)]
    have h1 := (hd_all m x hx).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)
    simp_rw [← hc_eq]; rw [h1]

/-- Term-by-term spatial derivative expansion on `[0, 1]` of `linearHeatEval V hV v₀ t`
for `t > 0`. -/
theorem derivWithin_linearHeatEval_eq_tsum (V : ℝ → ℝ) (hV : IsRegularPosPotential V)
    (v₀ : H1UnitInterval) {t x : ℝ} (ht : 0 < t) (hx : x ∈ Icc (0 : ℝ) 1) :
    derivWithin (fun y ↦ linearHeatEval V hV v₀ t y) (Icc (0 : ℝ) 1) x =
      ∑' n, Real.exp (-eigenval V n * t) * fourierCoeff V n v₀ *
        derivWithin (eigenfunc V n) (Icc (0 : ℝ) 1) x := by
  simpa only [Function.iterate_one, dIccB] using (linearHeatEval_iterate_data hV v₀ ht).2 1 x hx

/-- Spatial `ContDiffOn ℝ ∞` regularity on `[0, 1]` of `burgersEval V hV u₀ t` for every `t > 0`
and arbitrary `u₀ : L2UnitInterval` (`main.tex` §5.1 `\label{ssregB}`). -/
theorem contDiffOn_infty_space_burgersEval (V : ℝ → ℝ) (hV : IsRegularPosPotential V)
    (u₀ : L2UnitInterval) {t : ℝ} (ht : 0 < t) :
    ContDiffOn ℝ ∞ (fun x ↦ burgersEval V hV u₀ t x) (Icc (0 : ℝ) 1) :=
  contDiffOn_infty_classicalCole
    (linearHeatEval_iterate_data hV (hopfTransform u₀) ht).1
    fun _ hx ↦ (linearHeatEval_pos_of_mem_posH1Set hV
      (hopfTransform_mem_posH1Set u₀) ht.le hx).ne'

/-- Compatibility between `burgersEval` and `burgersFlow` in `L²(0, 1)` for `t > 0`. -/
theorem burgersEval_ae_eq (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (u₀ : L2UnitInterval)
    {t : ℝ} (ht : 0 < t) :
    l2OfContinuousOn (burgersEval V hV u₀ t)
      (contDiffOn_infty_space_burgersEval V hV u₀ ht).continuousOn =
    burgersFlow V hV t u₀ := by
  let v₀ := hopfTransform u₀
  let f := fun x : ℝ ↦ linearHeatEval V hV v₀ t x
  have hf1 : ContDiffOn ℝ 1 f (Icc (0 : ℝ) 1) :=
    (contDiffOn_space_linearHeatEval hV v₀ ht).of_le (by norm_num)
  have hne : ∀ x ∈ Icc (0 : ℝ) 1, f x ≠ 0 := fun x hx ↦
    (linearHeatEval_pos_of_mem_posH1Set hV (hopfTransform_mem_posH1Set u₀) ht.le hx).ne'
  have hv_eq : linearHeatFlow V hV t v₀ = h1OfContDiffOn_one f hf1 := by
    apply evalH1_injective; ext x; rw [evalH1_h1OfContDiffOn_one]
    conv_lhs => rw [← Subtype.eta x x.property, ← Set.projIcc_of_mem zero_le_one x.property]
    let δ : H1UnitInterval →L[ℝ] ℝ :=
      (ContinuousMap.evalCLM ℝ (Set.projIcc 0 1 zero_le_one x.val)).comp evalH1
    refine ((δ.hasSum (hasSum_linearHeatFlow hV ht.le v₀)).congr_fun fun n ↦ ?_).unique
      (hasSum_linearHeatEval hV v₀ ht.le x.val)
    simp [δ, eigenfunc_apply]
  rw [burgersFlow_of_pos V hV ht u₀, hv_eq, coleTransform_h1OfContDiffOn_one hf1 hne]; rfl

private lemma hasDerivAt_time_deriv_linearHeatEval (V : ℝ → ℝ) (hV : IsRegularPosPotential V)
    (v₀ : H1UnitInterval) {t x : ℝ} (ht : 0 < t) (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s ↦ deriv (fun y ↦ linearHeatEval V hV v₀ s y) x)
      (deriv (fun y ↦ dIccB (dIccB (linearHeatEval V hV v₀ t)) y -
        V y * linearHeatEval V hV v₀ t y) x) t := by
  have hxI := Ioo_subset_Icc_self hx; have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  have hud := uniqueDiffOn_Icc zero_lt_one
  have hc_le : ∀ n, |fourierCoeff V n v₀| ≤ ‖TauCeti.W1p.value v₀‖ := fun n ↦ by
    rw [fourierCoeff_apply]
    exact (abs_real_inner_le_norm _ _).trans_eq (by rw [norm_eigenfuncL2 hV n, one_mul])
  obtain ⟨C₂, hC₂, hb2⟩ := abs_dIccB_iterate_eigenfunc_le hV 2
  let g : ℕ → ℝ → ℝ := fun n s ↦
    Real.exp (-eigenval V n * s) * (fourierCoeff V n v₀ * dIccB (eigenfunc V n) x)
  have hbnd := (summable_one_add_eigenval_pow_mul_exp_burgers V hV 4 (half_pos ht)).mul_left
    (‖TauCeti.W1p.value v₀‖ * C₂)
  have hsum_g : Summable (fun n ↦ g n t) := Summable.of_norm_bounded
    ((summable_one_add_eigenval_pow_mul_exp_burgers V hV 3 ht).mul_left
      (‖TauCeti.W1p.value v₀‖ * C₂)) fun n ↦ by
      dsimp only [g]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), ← mul_assoc]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (hc_le n) (Real.exp_pos _).le)
        (by simpa only [Function.iterate_one] using hb2 n 1 (by omega) x hxI)
        (abs_nonneg _) (by positivity)).trans_eq (by rw [show (2 : ℕ) + 1 = 3 by rfl]; ring)
  have htsum_deriv := hasDerivAt_tsum_of_isPreconnected hbnd isOpen_Ioi isPreconnected_Ioi
    (fun n s _ ↦ ((hasDerivAt_id' s).const_mul (-eigenval V n)).exp.mul_const _)
    (fun n s hs ↦ by
      have hμ := eigenval_pos hV n
      rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_one, abs_neg,
        abs_of_pos hμ, abs_of_pos (Real.exp_pos _), abs_mul]
      have hexp_le : Real.exp (-eigenval V n * s) ≤ Real.exp (-eigenval V n * (t / 2)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (mem_Ioi.mp hs).le (neg_nonpos.mpr hμ.le))
      calc Real.exp (-eigenval V n * s) * eigenval V n *
              (|fourierCoeff V n v₀| * |dIccB (eigenfunc V n) x|)
          ≤ Real.exp (-eigenval V n * (t / 2)) * (1 + eigenval V n) *
              (‖TauCeti.W1p.value v₀‖ * (C₂ * (1 + eigenval V n) ^ 3)) :=
            mul_le_mul (mul_le_mul hexp_le (by linarith) (by positivity) (by positivity))
              (mul_le_mul (hc_le n)
                (by simpa only [Function.iterate_one] using hb2 n 1 (by omega) x hxI)
                (abs_nonneg _) (norm_nonneg _)) (by positivity) (by positivity)
        _ = _ := by ring)
    (show t / 2 < t by linarith) hsum_g (show t / 2 < t by linarith)
  have hev_t : (fun s ↦ ∑' n, g n s) =ᶠ[𝓝 t]
      fun s ↦ deriv (fun y ↦ linearHeatEval V hV v₀ s y) x :=
    Filter.Eventually.mono (Ioi_mem_nhds ht) fun s hs ↦ by
      change (∑' n, g n s) = deriv (fun y ↦ linearHeatEval V hV v₀ s y) x
      rw [← derivWithin_of_mem_nhds hnhds, derivWithin_linearHeatEval_eq_tsum V hV v₀ hs hxI]
      exact tsum_congr fun n ↦ by dsimp only [g, dIccB]; ring
  have hdt := htsum_deriv.congr_of_eventuallyEq hev_t.symm
  have hlin_sum : EqOn (fun y ↦ dIccB (dIccB (linearHeatEval V hV v₀ t)) y -
      V y * linearHeatEval V hV v₀ t y)
      (fun y ↦ ∑' n, -eigenval V n * Real.exp (-eigenval V n * t) * fourierCoeff V n v₀ *
        eigenfunc V n y) (Icc (0 : ℝ) 1) := fun y hy ↦ by
    have hd2 := (linearHeatEval_iterate_data hV v₀ ht).2 2 y hy
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply] at hd2
    have hsumm2 : Summable (fun n ↦ Real.exp (-eigenval V n * t) * fourierCoeff V n v₀ *
        dIccB (dIccB (eigenfunc V n)) y) :=
      Summable.of_norm_bounded ((summable_one_add_eigenval_pow_mul_exp_burgers V hV 3 ht).mul_left
        (‖TauCeti.W1p.value v₀‖ * C₂)) fun n ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact (mul_le_mul (mul_le_mul_of_nonneg_left (hc_le n) (Real.exp_pos _).le)
          (hb2 n 2 le_rfl y hy) (abs_nonneg _) (by positivity)).trans_eq
          (by rw [show (2 : ℕ) + 1 = 3 by rfl]; ring)
    change dIccB (dIccB fun y ↦ linearHeatEval V hV v₀ t y) y -
      V y * linearHeatEval V hV v₀ t y = _
    rw [hd2, ← (hasSum_linearHeatEval hV v₀ ht.le y).tsum_eq, ← tsum_mul_left,
      ← hsumm2.tsum_sub ((hasSum_linearHeatEval hV v₀ ht.le y).summable.mul_left (V y))]
    refine tsum_congr fun n ↦ ?_
    calc _ = Real.exp (-eigenval V n * t) * fourierCoeff V n v₀ *
            (dIccB (dIccB (eigenfunc V n)) y - V y * eigenfunc V n y) := by ring
      _ = _ := by
            rw [show dIccB (dIccB (eigenfunc V n)) y =
              derivWithin (derivWithin (eigenfunc V n) (Icc (0 : ℝ) 1))
                (Icc (0 : ℝ) 1) y from rfl,
              secondDerivWithin_eigenfunc_sub_mul_eq hV n hy]; ring
  have hm4 := (summable_one_add_eigenval_pow_mul_exp_burgers V hV 4 ht).mul_left
    (‖TauCeti.W1p.value v₀‖ * C₂)
  have hterm4 : ∀ (φ : ℕ → ℝ → ℝ),
      (∀ n, ∀ z ∈ Icc (0 : ℝ) 1, |φ n z| ≤ C₂ * (1 + eigenval V n) ^ 3) →
      ∀ n, ∀ z ∈ Icc (0 : ℝ) 1,
        ‖(-eigenval V n * Real.exp (-eigenval V n * t) * fourierCoeff V n v₀) * φ n z‖ ≤
          (‖TauCeti.W1p.value v₀‖ * C₂) *
            ((1 + eigenval V n) ^ 4 * Real.exp (-eigenval V n * t)) := fun φ hφ n z hz ↦ by
    have hμ := (eigenval_pos hV n).le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg,
      abs_of_pos (eigenval_pos hV n), abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul (mul_le_mul
      (mul_le_mul_of_nonneg_right (by linarith : eigenval V n ≤ 1 + eigenval V n)
        (Real.exp_pos _).le)
      (hc_le n) (abs_nonneg _) (by positivity))
      (hφ n z hz) (abs_nonneg _) (by positivity)).trans_eq
      (by
        rw [show (1 + eigenval V n) ^ 4 = (1 + eigenval V n) * (1 + eigenval V n) ^ 3 by ring]
        ring)
  have hseries := hasDerivWithinAt_tsum_Icc_b
    (fun n ↦ continuousOn_const.mul (continuousOn_eigenfunc hV n))
    (fun n ↦ continuousOn_const.mul ((contDiffOn_eigenfunc hV n).continuousOn_derivWithin
      hud (by norm_num)))
    (fun n ξ hξ ↦ (((contDiffOn_eigenfunc hV n).differentiableOn (by norm_num) ξ
      (Ioo_subset_Icc_self hξ)).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds hξ.1 hξ.2)).const_mul _)
    hm4 (hterm4 _ fun n z hz ↦ hb2 n 0 (by omega) z hz)
    hm4 (hterm4 _ fun n z hz ↦ by
      simpa only [Function.iterate_one, dIccB] using hb2 n 1 (by omega) z hz)
    hxI
  have hev_x : (fun y ↦ dIccB (dIccB (linearHeatEval V hV v₀ t)) y -
      V y * linearHeatEval V hV v₀ t y) =ᶠ[𝓝 x]
      fun y ↦ ∑' n, -eigenval V n * Real.exp (-eigenval V n * t) * fourierCoeff V n v₀ *
        eigenfunc V n y := Filter.mem_of_superset hnhds fun y hy ↦ hlin_sum hy
  have hd : derivWithin (fun y ↦ ∑' n, -eigenval V n * Real.exp (-eigenval V n * t) *
      fourierCoeff V n v₀ * eigenfunc V n y) (Icc 0 1) x =
      ∑' n, Real.exp (-eigenval V n * t) * (-eigenval V n * 1) *
        (fourierCoeff V n v₀ * dIccB (eigenfunc V n) x) :=
    (hseries.derivWithin (hud x hxI)).trans
      (tsum_congr fun n ↦ by
        rw [Pi.mul_apply, show dIccB (eigenfunc V n) x =
          derivWithin (eigenfunc V n) (Icc (0 : ℝ) 1) x from rfl]
        ring)
  have hspatial_deriv : deriv (fun y ↦ dIccB (dIccB (linearHeatEval V hV v₀ t)) y -
      V y * linearHeatEval V hV v₀ t y) x =
      ∑' n, Real.exp (-eigenval V n * t) * (-eigenval V n * 1) *
        (fourierCoeff V n v₀ * dIccB (eigenfunc V n) x) :=
    hev_x.deriv_eq.trans ((derivWithin_of_mem_nhds hnhds).symm.trans hd)
  rwa [← hspatial_deriv] at hdt

/-- Every `linearHeatEval V hV v₀` with `v₀ ∈ posH1Set` is a classical strictly positive Neumann
solution of the linear heat equation (`main.tex` Eq. `\label{eqH}`). -/
theorem isLinearHeatClassical_linearHeatEval (V : ℝ → ℝ) (hV : IsRegularPosPotential V)
    {v₀ : H1UnitInterval} (hv₀ : v₀ ∈ posH1Set) :
    IsLinearHeatClassical V (linearHeatEval V hV v₀) := fun t ht ↦
  ⟨(linearHeatEval_iterate_data hV v₀ ht).1.of_le (by norm_num),
   fun _ hx ↦ linearHeatEval_pos_of_mem_posH1Set hV hv₀ ht.le hx,
   derivWithin_linearHeatEval_zero hV v₀ ht,
   derivWithin_linearHeatEval_one hV v₀ ht,
   fun _ hx ↦ hasDerivAt_time_linearHeatEval hV v₀ ht (Ioo_subset_Icc_self hx),
   fun _ hx ↦ hasDerivAt_time_deriv_linearHeatEval V hV v₀ ht hx⟩

/-- Classical forced Burgers PDE theorem (`main.tex` Eq. `\label{burgers}` and §5.1
`\label{ssregB}`): for every initial profile `u₀ : L2UnitInterval`, `burgersEval V hV u₀` is a
classical solution of `IsForcedBurgersClassical V`. -/
theorem isForcedBurgersClassical_burgersEval (V : ℝ → ℝ) (hV : IsRegularPosPotential V)
    (u₀ : L2UnitInterval) : IsForcedBurgersClassical V (burgersEval V hV u₀) :=
  isForcedBurgersClassical_classicalCole_of_linearHeat (hV.contDiffOn.of_le (by norm_num))
    (isLinearHeatClassical_linearHeatEval V hV (hopfTransform_mem_posH1Set u₀))

end BurgersSemiflow
end Papers.arxiv_2110_11119
