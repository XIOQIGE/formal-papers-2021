module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hailiang Liu, Peimeng Yin, "Energy stable
   Runge-Kutta discontinuous Galerkin schemes for fourth order gradient flows",
   arXiv:2101.00152, https://arxiv.org/abs/2101.00152. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2101_00152.PredictorCorrector

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases

/-!
# Continuous and Multi-Step Discrete Benchmark Non-Vacuity

This module establishes joint intended-domain non-vacuity witnesses for both the continuous
fourth-order gradient flow theory (Section 1) and the multi-step predictor-corrector Runge–Kutta
discontinuous Galerkin scheme `leqrkDGPCEvolve` (Sections 3.2 and 4) of Hailiang Liu and Peimeng
Yin, *Energy stable Runge-Kutta discontinuous Galerkin schemes for fourth order gradient flows*
(`arXiv:2101.00152v1`), verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2101_00152.continuousFlow_periodic_nonvacuity`,
  `Papers.arxiv_2101_00152.continuousFlow_neumann_nonvacuity`,
  `Papers.arxiv_2101_00152.continuousFlow_periodic_nonconst_nonvacuity`,
  `Papers.arxiv_2101_00152.continuousFlow_neumann_nonconst_nonvacuity`:
  smooth non-stationary 2D solutions (both spatially uniform and spatially non-constant modes) of
  the fourth-order gradient flow PDE under box-periodic and polyhedral homogeneous Neumann boundary
  conditions with strictly negative free-energy derivative
  $\frac{\mathrm{d}}{\mathrm{d}t}\mathcal{E}(u(t)) < 0$ for all $t > 0$.
* `Papers.arxiv_2101_00152.swiftHohenberg_multiStep_nonvacuity_dgSubmodule`:
  concrete 2D conforming-triangulation (`uniformTriMesh 2`, $k = 1$, $a = 1$, Neumann)
  Swift–Hohenberg multi-step evolution across all three benchmark 2-stage Runge–Kutta tableaus
  (`gaussLegendreTwoTableau`, `qinZhangTableau`, `crouzeixTableau`), proving $u_h^0 \ne 0$,
  $u_h^1 \ne u_h^0$, strict step-1 energy drop $E_h^1 < E_h^0$, and global `Antitone` energy decay.

## Source correspondence

In `LEQRK-DG-PC.tex` (`arXiv:2101.00152v1`):

* Section 1, equations `(1.1)`–`(1.4)`:
  `continuousFlow_periodic_nonvacuity`, `continuousFlow_neumann_nonvacuity`,
  `continuousFlow_periodic_nonconst_nonvacuity`, `continuousFlow_neumann_nonconst_nonvacuity`.
* Section 3.2 (Scheme 3.2) and Section 4 (`(4.1)`–`(4.2)`, Example 4.3):
  `swiftHohenberg_multiStep_nonvacuity_dgSubmodule`.
-/

@[expose] public section

noncomputable section

open Bornology Filter InnerProductSpace MeasureTheory Metric Module Real Set
open scoped ContDiff ENNReal Gradient Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2101_00152

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

/-! ### 1. Continuous Fourth-Order Gradient Flow Non-Vacuity Witnesses -/

section ContinuousFlowNonVacuity

private lemma hasDerivAt_exp_neg_two (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t := by
  have hin : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2 * 1) t := (hasDerivAt_id' t).const_mul (-2)
  convert hin.exp using 1; ring

private lemma isFourthOrderGradFlowSol_exp_quad {d : ℕ} (Ω : Set Euc[d]) :
    IsFourthOrderGradFlowSol Ω (-1) (fun w : ℝ ↦ (1 / 2 : ℝ) * w ^ 2)
      (fun t _ ↦ Real.exp (-2 * t)) := by
  intro t _ x _
  have hL1 : helmholtzOp (-1) (fun _ : Euc[d] ↦ Real.exp (-2 * t)) =
      fun _ ↦ Real.exp (-2 * t) := by ext y; simp [helmholtzOp_apply]
  have hL2 : helmholtzOp (-1) (helmholtzOp (-1) (fun _ : Euc[d] ↦ Real.exp (-2 * t))) x =
      Real.exp (-2 * t) := by rw [hL1]; simp [helmholtzOp_apply]
  have hPhi : deriv (fun w : ℝ ↦ (1 / 2 : ℝ) * w ^ 2) (Real.exp (-2 * t)) = Real.exp (-2 * t) := by
    rw [((hasDerivAt_pow 2 (Real.exp (-2 * t))).const_mul (1 / 2 : ℝ)).deriv]; norm_num; ring
  rw [hL2, hPhi]
  convert hasDerivAt_exp_neg_two t using 1; ring

private lemma neg_setIntegral_exp_deriv_sq_lt_zero {d : ℕ} {Ω : Set Euc[d]}
    (hΩ_pos : 0 < volume Ω) (hΩ_ne : volume Ω ≠ ⊤) (t : ℝ) :
    -(∫ _ in Ω, (deriv (fun s : ℝ ↦ Real.exp (-2 * s)) t) ^ 2) < 0 := by
  simp_rw [(hasDerivAt_exp_neg_two t).deriv, setIntegral_const, smul_eq_mul]
  have hvol : 0 < volume.real Ω := ENNReal.toReal_pos hΩ_pos.ne' hΩ_ne
  have hsq : 0 < (-2 * Real.exp (-2 * t)) ^ 2 := by positivity
  linarith [mul_pos hvol hsq]

/-- **Continuous periodic flow non-vacuity witness**: on the 2D box $[0, 1]^2$ with $a = -1$ and
quadratic potential $\Phi(w) = \frac{1}{2}w^2$, the spatially uniform mode
$u(t, x) = \mathrm{e}^{-2t}$ is jointly $C^4$, box-periodic, solves the fourth-order gradient flow
equation (`IsFourthOrderGradFlowSol`), and exhibits strictly negative free-energy dissipation rate
$\frac{\mathrm{d}}{\mathrm{d}t}\mathcal{E}(u(t)) < 0$ for all $t > 0$. -/
theorem continuousFlow_periodic_nonvacuity :
    let ℓ : Euc[2] := !₂[0, 0]
    let r : Euc[2] := !₂[1, 1]
    let Phi : ℝ → ℝ := fun w ↦ (1 / 2 : ℝ) * w ^ 2
    let u : ℝ → Euc[2] → ℝ := fun t _ ↦ Real.exp (-2 * t)
    ContDiff ℝ 4 (Function.uncurry u) ∧ (∀ s, IsBoxPeriodic ℓ r (u s)) ∧
      IsFourthOrderGradFlowSol (Icc ℓ r) (-1) Phi u ∧
      ∀ t > 0, deriv (fun s ↦ continuousFreeEnergy (Icc ℓ r) (-1) Phi (u s)) t < 0 := by
  intro ℓ r Phi u
  have hu_reg : ContDiff ℝ 4 (Function.uncurry u) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)
  have hu_per : ∀ s, IsBoxPeriodic ℓ r (u s) := fun _ _ _ ↦ rfl
  have hu_sol : IsFourthOrderGradFlowSol (Icc ℓ r) (-1) Phi u :=
    isFourthOrderGradFlowSol_exp_quad (Icc ℓ r)
  have hℓr : ℓ ≤ r := fun i ↦ by fin_cases i <;> norm_num [ℓ, r]
  have hPhi : ContDiff ℝ 1 Phi := by dsimp only [Phi]; fun_prop
  have hcube_sub : TauCeti.openPolyhedron (TauCeti.unitCubeNormal 2)
      (TauCeti.unitCubeThreshold 2) ⊆ Icc ℓ r := by
    intro x hx; rw [TauCeti.openPolyhedron_unitCube 2] at hx
    exact ⟨fun i ↦ by fin_cases i <;> simp [ℓ, (hx _).1.le],
      fun i ↦ by fin_cases i <;> simp [r, (hx _).2.le]⟩
  have hbox_pos : 0 < volume (Icc ℓ r) :=
    lt_of_lt_of_le ((TauCeti.isOpen_openPolyhedron _ _).measure_pos volume
      (TauCeti.nonempty_and_isBounded_openPolyhedron_unitCube 2).1) (measure_mono hcube_sub)
  have hbox_bdd : IsBounded (Icc ℓ r) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt 2, fun x hx ↦ ?_⟩
    rw [EuclideanSpace.norm_eq]; refine Real.sqrt_le_sqrt ?_
    calc ∑ k : Fin 2, ‖x k‖ ^ 2 ≤ ∑ _k : Fin 2, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ by
          have hk0 : 0 ≤ x k := by have := hx.1 k; fin_cases k <;> simpa [ℓ] using this
          have hk1 : x k ≤ 1 := by have := hx.2 k; fin_cases k <;> simpa [r] using this
          rw [Real.norm_of_nonneg hk0]; nlinarith
      _ = 2 := by norm_num
  refine ⟨hu_reg, hu_per, hu_sol, fun t ht ↦ ?_⟩
  rw [(hasDerivAt_continuousFreeEnergy_periodic hℓr (-1) hPhi hu_reg hu_per hu_sol ht).deriv]
  exact neg_setIntegral_exp_deriv_sq_lt_zero hbox_pos hbox_bdd.measure_lt_top.ne t

/-- **Continuous Neumann polyhedral flow non-vacuity witness**: on the 2D open unit cube
$\Omega = \mathrm{openPolyhedron}\;(\mathrm{unitCubeNormal}\;2)\;(\mathrm{unitCubeThreshold}\;2)$
with $a = -1$ and quadratic potential $\Phi(w) = \frac{1}{2}w^2$, the spatially uniform mode
$u(t, x) = \mathrm{e}^{-2t}$ is jointly $C^4$, satisfies homogeneous Neumann and Laplacian-Neumann
facet boundary conditions (`HasHomogeneousNeumannLaplacianBC`), solves the fourth-order gradient
flow equation (`IsFourthOrderGradFlowSol`), and exhibits strictly negative free-energy dissipation
rate $\frac{\mathrm{d}}{\mathrm{d}t}\mathcal{E}(u(t)) < 0$ for all $t > 0$. -/
theorem continuousFlow_neumann_nonvacuity :
    let ν := TauCeti.unitCubeNormal 2
    let c := TauCeti.unitCubeThreshold 2
    let Ω := TauCeti.openPolyhedron ν c
    let Phi : ℝ → ℝ := fun w ↦ (1 / 2 : ℝ) * w ^ 2
    let u : ℝ → Euc[2] → ℝ := fun t _ ↦ Real.exp (-2 * t)
    ContDiff ℝ 4 (Function.uncurry u) ∧ (∀ s, HasHomogeneousNeumannLaplacianBC ν c (u s)) ∧
      IsFourthOrderGradFlowSol Ω (-1) Phi u ∧
      ∀ t > 0, deriv (fun s ↦ continuousFreeEnergy Ω (-1) Phi (u s)) t < 0 := by
  intro ν c Ω Phi u
  have hu_reg : ContDiff ℝ 4 (Function.uncurry u) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)
  have hu_bc : ∀ s, HasHomogeneousNeumannLaplacianBC ν c (u s) := fun s ↦
    ⟨fun i x _ ↦ by simp [u], fun i x _ ↦ by simp [u]⟩
  have hu_sol : IsFourthOrderGradFlowSol Ω (-1) Phi u := isFourthOrderGradFlowSol_exp_quad Ω
  have hPhi : ContDiff ℝ 1 Phi := by dsimp only [Phi]; fun_prop
  have ⟨hΩ_ne, hΩ_bdd⟩ := TauCeti.nonempty_and_isBounded_openPolyhedron_unitCube 2
  have hΩ_pos : 0 < volume Ω := (TauCeti.isOpen_openPolyhedron ν c).measure_pos volume hΩ_ne
  refine ⟨hu_reg, hu_bc, hu_sol, fun t ht ↦ ?_⟩
  rw [(hasDerivAt_continuousFreeEnergy_neumann (TauCeti.norm_unitCubeNormal 2)
    (TauCeti.pairwise_ne_unitCubeNormal 2) c hΩ_bdd (-1) hPhi hu_reg hu_bc hu_sol ht).deriv]
  exact neg_setIntegral_exp_deriv_sq_lt_zero hΩ_pos hΩ_bdd.measure_lt_top.ne t

private lemma setIntegral_sq_pos_of_open_point {d : ℕ} {Ω : Set Euc[d]}
    (hΩ_bdd : IsBounded Ω) {g : Euc[d] → ℝ} (hg_cont : Continuous g)
    {x₀ : Euc[d]} (hx₀ : x₀ ∈ interior Ω) (hgx₀ : g x₀ ≠ 0) :
    0 < ∫ x in Ω, (g x) ^ 2 := by
  obtain ⟨R, hΩ_sub⟩ := hΩ_bdd.subset_closedBall 0
  have hint : IntegrableOn (fun x ↦ (g x) ^ 2) Ω volume :=
    ((hg_cont.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
      hΩ_sub
  rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _) hint]
  have hsupp_open : IsOpen (Function.support fun x ↦ (g x) ^ 2) := by
    have heq : (Function.support fun x ↦ (g x) ^ 2) = {x | g x ≠ 0} := by
      ext x; simp [Function.mem_support]
    rw [heq]; exact isOpen_ne.preimage hg_cont
  have hpos_int : 0 < volume ((Function.support fun x ↦ (g x) ^ 2) ∩ interior Ω) :=
    (hsupp_open.inter isOpen_interior).measure_pos volume ⟨x₀, by simpa using hgx₀, hx₀⟩
  exact lt_of_lt_of_le hpos_int
    (measure_mono (inter_subset_inter_right _ interior_subset))

private lemma deriv_example41ExactSol_t (t : ℝ) (x : Euc[2]) :
    deriv (fun s ↦ example41ExactSol s x) t =
      -(1 / 4 : ℝ) * Real.exp (-t / 4) * Real.sin (x 0 / 2) * Real.sin (x 1 / 2) := by
  have hin : HasDerivAt (fun s : ℝ ↦ -s / 4) (-1 / 4) t := by
    simpa [neg_div] using ((hasDerivAt_id' t).neg.div_const 4)
  have hd := (hin.exp.mul_const (Real.sin (x 0 / 2))).mul_const (Real.sin (x 1 / 2))
  have heq : (fun s ↦ example41ExactSol s x) =
      fun s : ℝ ↦ Real.exp (-s / 4) * Real.sin (x 0 / 2) * Real.sin (x 1 / 2) := rfl
  rw [heq, hd.deriv]; ring

/-- **Spatially non-constant continuous periodic flow non-vacuity witness**: on the 2D box
$[-2\pi, 2\pi]^2$ with $a = 1$ and $\Phi = 0$, the non-stationary separable mode
$u(t, x) = \mathrm{e}^{-t/4}\sin(x_0/2)\sin(x_1/2)$ (`example41ExactSol`) is jointly $C^4$,
box-periodic, spatially non-constant (`u t !₂[π, π] ≠ u t !₂[0, 0]`), solves the fourth-order
gradient flow PDE (`IsFourthOrderGradFlowSol`), and satisfies
$\frac{\mathrm{d}}{\mathrm{d}t}\mathcal{E}(u(t)) < 0$ for all $t > 0$. -/
theorem continuousFlow_periodic_nonconst_nonvacuity :
    let ℓ : Euc[2] := !₂[-2 * π, -2 * π]
    let r : Euc[2] := !₂[2 * π, 2 * π]
    let Phi : ℝ → ℝ := fun _ ↦ 0
    let u : ℝ → Euc[2] → ℝ := example41ExactSol
    ContDiff ℝ 4 (Function.uncurry u) ∧ (∀ s, IsBoxPeriodic ℓ r (u s)) ∧
      (∀ s, u s !₂[π, π] ≠ u s !₂[0, 0]) ∧
      IsFourthOrderGradFlowSol (Icc ℓ r) 1 Phi u ∧
      ∀ t > 0, deriv (fun s ↦ continuousFreeEnergy (Icc ℓ r) 1 Phi (u s)) t < 0 := by
  intro ℓ r Phi u
  have hu_reg : ContDiff ℝ 4 (Function.uncurry u) :=
    contDiff_example41ExactSol.of_le (by norm_num)
  have hu_per : ∀ s, IsBoxPeriodic ℓ r (u s) := isBoxPeriodic_example41ExactSol
  have hu_nonconst : ∀ s, u s !₂[π, π] ≠ u s !₂[0, 0] := fun s ↦ by
    simp only [u, example41ExactSol_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have hpi2 : Real.sin (π / 2) = 1 := Real.sin_pi_div_two
    simp [hpi2, Real.exp_ne_zero]
  have hu_sol : IsFourthOrderGradFlowSol (Icc ℓ r) 1 Phi u := by
    intro t _ x _
    have hpde := example41ExactSol_pde 1 0 t x
    refine hpde.congr_deriv ?_
    have hL1_eq : helmholtzOp 1 (u t) = -(euclidLaplacian (u t) + u t) := by
      ext y; simp [helmholtzOp_apply]
    have hu_t_sm : ContDiff ℝ (⊤ : ℕ∞) (u t) :=
      contDiff_example41ExactSol.comp₂ contDiff_const contDiff_id
    have hu_t_c2 : ContDiff ℝ 2 (u t) := hu_t_sm.of_le (by norm_num)
    have hΔu_c2 : ContDiff ℝ 2 (euclidLaplacian (u t)) :=
      contDiff_euclidLaplacian hu_t_sm (by norm_num)
    have hL2 : helmholtzOp 1 (helmholtzOp 1 (u t)) x =
        euclidLaplacian (euclidLaplacian (u t)) x + 2 * euclidLaplacian (u t) x + u t x := by
      rw [helmholtzOp_apply, hL1_eq, euclidLaplacian_neg, euclidLaplacian_add hΔu_c2 hu_t_c2 x]
      simp only [Pi.neg_apply, Pi.add_apply]; ring
    have hPhi_d : deriv Phi (u t x) = 0 := by simp [Phi]
    rw [hL2, hPhi_d, example41Source_def]; ring
  have hℓr : ℓ ≤ r := fun i ↦ by fin_cases i <;> simp [ℓ, r] <;> linarith [Real.pi_pos]
  have hPhi : ContDiff ℝ 1 Phi := contDiff_const
  refine ⟨hu_reg, hu_per, hu_nonconst, hu_sol, fun t ht ↦ ?_⟩
  rw [(hasDerivAt_continuousFreeEnergy_periodic hℓr 1 hPhi hu_reg hu_per hu_sol ht).deriv]
  have hg_eq : (fun x ↦ (deriv (fun s ↦ u s x) t) ^ 2) =
      fun x ↦ (-(1 / 4 : ℝ) * Real.exp (-t / 4) * Real.sin (x 0 / 2) *
        Real.sin (x 1 / 2)) ^ 2 := by
    ext x; rw [deriv_example41ExactSol_t]
  rw [hg_eq, neg_lt_zero]
  have hg_cont : Continuous
      (fun x : Euc[2] ↦ -(1 / 4 : ℝ) * Real.exp (-t / 4) * Real.sin (x 0 / 2) *
        Real.sin (x 1 / 2)) := by
    fun_prop
  have hbox_bdd : IsBounded (Icc ℓ r) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt 2 * (2 * π), fun x hx ↦ ?_⟩
    rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt 2 * (2 * π))]
    refine Real.sqrt_le_sqrt ?_
    calc ∑ k : Fin 2, ‖x k‖ ^ 2 ≤ ∑ _k : Fin 2, (2 * π) ^ 2 := Finset.sum_le_sum fun k _ ↦ by
          have hk0 : -2 * π ≤ x k := by have := hx.1 k; fin_cases k <;> simpa [ℓ] using this
          have hk1 : x k ≤ 2 * π := by have := hx.2 k; fin_cases k <;> simpa [r] using this
          change |x k| ^ 2 ≤ (2 * π) ^ 2
          rw [sq_abs]; nlinarith
      _ = (Real.sqrt 2 * (2 * π)) ^ 2 := by
          rw [Finset.sum_const, Finset.card_fin]
          calc (2 : ℕ) • (2 * π) ^ 2 = (2 : ℝ) * (2 * π) ^ 2 := by simp
            _ = (Real.sqrt 2 ^ 2) * (2 * π) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
            _ = (Real.sqrt 2 * (2 * π)) ^ 2 := by ring
  have hx₀_int : (!₂[π, π] : Euc[2]) ∈ interior (Icc ℓ r) := by
    refine mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset (Metric.ball_mem_nhds _ one_pos) ?_)
    intro y hy
    have hcoord : ∀ i : Fin 2, |y i - (!₂[π, π] : Euc[2]) i| < 1 := fun i ↦
      lt_of_le_of_lt (PiLp.norm_apply_le (y - !₂[π, π]) i) (Metric.mem_ball.mp hy)
    have hpi2 : (2 : ℝ) ≤ π := Real.two_le_pi
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · have hi := (abs_lt.mp (hcoord i)).1
      fin_cases i <;> simp [ℓ] at hi ⊢ <;> linarith
    · have hi := (abs_lt.mp (hcoord i)).2
      fin_cases i <;> simp [r] at hi ⊢ <;> linarith
  have hgx₀ : -(1 / 4 : ℝ) * Real.exp (-t / 4) *
      Real.sin ((!₂[π, π] : Euc[2]) 0 / 2) * Real.sin ((!₂[π, π] : Euc[2]) 1 / 2) ≠ 0 := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [Real.sin_pi_div_two]
    norm_num [Real.exp_ne_zero]
  exact setIntegral_sq_pos_of_open_point hbox_bdd hg_cont hx₀_int hgx₀

private def cosMode2D (k : ℝ) (x : Euc[2]) : ℝ := Real.cos (k * x 0) * Real.cos (k * x 1)

private lemma contDiff_cosMode2D (k : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (cosMode2D k) :=
  (Real.contDiff_cos.comp
      (contDiff_const.mul (EuclideanSpace.proj (0 : Fin 2) : Euc[2] →L[ℝ] ℝ).contDiff)).mul
    (Real.contDiff_cos.comp
      (contDiff_const.mul (EuclideanSpace.proj (1 : Fin 2) : Euc[2] →L[ℝ] ℝ).contDiff))

private lemma euclidLaplacian_cosMode2D (k : ℝ) (x : Euc[2]) :
    euclidLaplacian (cosMode2D k) x = -2 * k ^ 2 * cosMode2D k x := by
  rw [euclidLaplacian_eq_sum_iteratedDeriv_two (contDiff_cosMode2D k) x, Fin.sum_univ_two]
  have h1d : ∀ (a c : ℝ), iteratedDeriv 2 (fun t : ℝ ↦ c * Real.cos (k * (a + t))) 0 =
      -k ^ 2 * (c * Real.cos (k * a)) := fun a c ↦ by
    have hd1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ c * Real.cos (k * (a + s)))
        (-c * k * Real.sin (k * (a + t))) t := fun t ↦ by
      have hin : HasDerivAt (fun s : ℝ ↦ k * (a + s)) k t := by
        simpa using ((hasDerivAt_id t).const_add a).const_mul k
      convert hin.cos.const_mul c using 1; ring
    have hd2 : HasDerivAt (fun t : ℝ ↦ -c * k * Real.sin (k * (a + t)))
        (-k ^ 2 * (c * Real.cos (k * a))) 0 := by
      have hin : HasDerivAt (fun s : ℝ ↦ k * (a + s)) k 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add a).const_mul k
      convert hin.sin.const_mul (-c * k) using 1; simp only [add_zero]; ring
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext fun t ↦ (hd1 t).deriv, hd2.deriv]
  have he0 : (fun t : ℝ ↦ cosMode2D k (x + t • EuclideanSpace.single 0 1)) =
      fun t ↦ Real.cos (k * x 1) * Real.cos (k * (x 0 + t)) := by ext t; simp [cosMode2D, mul_comm]
  have he1 : (fun t : ℝ ↦ cosMode2D k (x + t • EuclideanSpace.single 1 1)) =
      fun t ↦ Real.cos (k * x 0) * Real.cos (k * (x 1 + t)) := by ext t; simp [cosMode2D]
  rw [he0, he1, h1d (x 0) (Real.cos (k * x 1)), h1d (x 1) (Real.cos (k * x 0))]
  simp only [cosMode2D]; ring

private lemma hasGradientAt_cosMode2D (k : ℝ) (x : Euc[2]) :
    HasGradientAt (cosMode2D k)
      ((-k * Real.sin (k * x 0) * Real.cos (k * x 1)) • (EuclideanSpace.single 0 1 : Euc[2]) +
       (-k * Real.cos (k * x 0) * Real.sin (k * x 1)) •
         (EuclideanSpace.single 1 1 : Euc[2])) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hd0 : HasFDerivAt (fun y : Euc[2] ↦ Real.cos (k * y 0))
      ((-k * Real.sin (k * x 0)) • (EuclideanSpace.proj (0 : Fin 2) : Euc[2] →L[ℝ] ℝ)) x := by
    have hin : HasFDerivAt (fun y : Euc[2] ↦ k * y 0)
        (k • (EuclideanSpace.proj (0 : Fin 2) : Euc[2] →L[ℝ] ℝ)) x :=
      (EuclideanSpace.proj (0 : Fin 2) : Euc[2] →L[ℝ] ℝ).hasFDerivAt.const_mul k
    convert hin.cos using 1; ext y; simp [smul_eq_mul]; ring
  have hd1 : HasFDerivAt (fun y : Euc[2] ↦ Real.cos (k * y 1))
      ((-k * Real.sin (k * x 1)) • (EuclideanSpace.proj (1 : Fin 2) : Euc[2] →L[ℝ] ℝ)) x := by
    have hin : HasFDerivAt (fun y : Euc[2] ↦ k * y 1)
        (k • (EuclideanSpace.proj (1 : Fin 2) : Euc[2] →L[ℝ] ℝ)) x :=
      (EuclideanSpace.proj (1 : Fin 2) : Euc[2] →L[ℝ] ℝ).hasFDerivAt.const_mul k
    convert hin.cos using 1; ext y; simp [smul_eq_mul]; ring
  refine (hd0.mul hd1).congr_fderiv ?_
  ext y
  change (Real.cos (k * x 0) • (-k * Real.sin (k * x 1)) •
      (EuclideanSpace.proj (1 : Fin 2) : Euc[2] →L[ℝ] ℝ) +
    Real.cos (k * x 1) • (-k * Real.sin (k * x 0)) •
      (EuclideanSpace.proj (0 : Fin 2) : Euc[2] →L[ℝ] ℝ)) y =
    ⟪((-k * Real.sin (k * x 0) * Real.cos (k * x 1)) • (EuclideanSpace.single 0 1 : Euc[2]) +
      (-k * Real.cos (k * x 0) * Real.sin (k * x 1)) •
        (EuclideanSpace.single 1 1 : Euc[2])), y⟫_ℝ
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
    EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
  simp only [add_apply, smul_apply, smul_eq_mul, PiLp.proj_apply, conj_trivial, one_mul]
  ring

/-- **Spatially non-constant continuous Neumann polyhedral flow non-vacuity witness**: on the 2D
open unit cube $\Omega = (0, 1)^2$ (`openPolyhedron (unitCubeNormal 2) (unitCubeThreshold 2)`)
with $a = 0$ and $\Phi = 0$, the standing cosine mode
$u(t, x) = \mathrm{e}^{-4\pi^4 t}\cos(\pi x_0)\cos(\pi x_1)$ is jointly $C^4$, satisfies both
$\partial_\nu u = 0$ and $\partial_\nu (\Delta u) = 0$ on every facet of $\partial\Omega$
(`HasHomogeneousNeumannLaplacianBC`), is spatially non-constant on $\Omega$, solves the
fourth-order gradient flow PDE (`IsFourthOrderGradFlowSol`), and exhibits strictly negative
free-energy dissipation rate $\frac{\mathrm{d}}{\mathrm{d}t}\mathcal{E}(u(t)) < 0$ for all
$t > 0$. -/
theorem continuousFlow_neumann_nonconst_nonvacuity :
    let ν := TauCeti.unitCubeNormal 2
    let c := TauCeti.unitCubeThreshold 2
    let Ω := TauCeti.openPolyhedron ν c
    let Phi : ℝ → ℝ := fun _ ↦ 0
    let u : ℝ → Euc[2] → ℝ :=
      fun t x ↦ Real.exp (-4 * π ^ 4 * t) * Real.cos (π * x 0) * Real.cos (π * x 1)
    ContDiff ℝ 4 (Function.uncurry u) ∧ (∀ s, HasHomogeneousNeumannLaplacianBC ν c (u s)) ∧
      (∀ s, !₂[1 / 4, 1 / 4] ∈ Ω ∧ !₂[1 / 2, 1 / 2] ∈ Ω ∧
        u s !₂[1 / 4, 1 / 4] ≠ u s !₂[1 / 2, 1 / 2]) ∧
      IsFourthOrderGradFlowSol Ω 0 Phi u ∧
      ∀ t > 0, deriv (fun s ↦ continuousFreeEnergy Ω 0 Phi (u s)) t < 0 := by
  intro ν c Ω Phi u
  have hu_eq_mode : ∀ s, u s = fun y ↦ Real.exp (-4 * π ^ 4 * s) * cosMode2D π y := fun s ↦ by
    ext y; simp [u, cosMode2D, mul_assoc]
  have hu_smul : ∀ s, u s = Real.exp (-4 * π ^ 4 * s) • cosMode2D π := fun s ↦ by
    ext y; rw [hu_eq_mode s]; rfl
  have hu_reg : ContDiff ℝ 4 (Function.uncurry u) := by
    have heq : Function.uncurry u =
        fun p : ℝ × Euc[2] ↦ Real.exp (-4 * π ^ 4 * p.1) * cosMode2D π p.2 := by
      ext ⟨s, y⟩; simp [u, cosMode2D, mul_assoc]
    rw [heq]
    exact (Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)).mul
      ((contDiff_cosMode2D π).comp contDiff_snd)
  have hgrad_u : ∀ s x, ∇ (u s) x = Real.exp (-4 * π ^ 4 * s) • ∇ (cosMode2D π) x :=
    fun s x ↦ by
      have hg : HasGradientAt (Real.exp (-4 * π ^ 4 * s) • cosMode2D π)
          (Real.exp (-4 * π ^ 4 * s) •
            ((-π * Real.sin (π * x 0) * Real.cos (π * x 1)) • (EuclideanSpace.single 0 1 : Euc[2]) +
             (-π * Real.cos (π * x 0) * Real.sin (π * x 1)) •
               (EuclideanSpace.single 1 1 : Euc[2]))) x := by
        have h0 := (hasGradientAt_cosMode2D π x).const_smul (Real.exp (-4 * π ^ 4 * s))
        rwa [← map_smul] at h0
      rw [hu_smul s, hg.gradient, (hasGradientAt_cosMode2D π x).gradient]
  have hΔ_u : ∀ s, euclidLaplacian (u s) =
      (-2 * π ^ 2 * Real.exp (-4 * π ^ 4 * s)) • cosMode2D π := fun s ↦ by
    ext x
    rw [hu_smul s, euclidLaplacian_smul _ (contDiff_cosMode2D π) x, euclidLaplacian_cosMode2D π x]
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hgrad_Δu : ∀ s x, ∇ (euclidLaplacian (u s)) x =
      (-2 * π ^ 2 * Real.exp (-4 * π ^ 4 * s)) • ∇ (cosMode2D π) x := fun s x ↦ by
    have hg : HasGradientAt ((-2 * π ^ 2 * Real.exp (-4 * π ^ 4 * s)) • cosMode2D π)
        ((-2 * π ^ 2 * Real.exp (-4 * π ^ 4 * s)) •
          ((-π * Real.sin (π * x 0) * Real.cos (π * x 1)) • (EuclideanSpace.single 0 1 : Euc[2]) +
           (-π * Real.cos (π * x 0) * Real.sin (π * x 1)) •
             (EuclideanSpace.single 1 1 : Euc[2]))) x := by
      have h0 := (hasGradientAt_cosMode2D π x).const_smul
        (-2 * π ^ 2 * Real.exp (-4 * π ^ 4 * s))
      rwa [← map_smul] at h0
    rw [hΔ_u s, hg.gradient, (hasGradientAt_cosMode2D π x).gradient]
  have hunitCubeNormal_inl : ∀ m : Fin 2,
      TauCeti.unitCubeNormal 2 (Sum.inl m) = EuclideanSpace.single m 1 := fun _ ↦ rfl
  have hunitCubeNormal_inr : ∀ m : Fin 2,
      TauCeti.unitCubeNormal 2 (Sum.inr m) = -EuclideanSpace.single m 1 := fun _ ↦ rfl
  have hunitCubeThreshold_inl : ∀ m : Fin 2,
      TauCeti.unitCubeThreshold 2 (Sum.inl m) = 1 := fun _ ↦ rfl
  have hunitCubeThreshold_inr : ∀ m : Fin 2,
      TauCeti.unitCubeThreshold 2 (Sum.inr m) = 0 := fun _ ↦ rfl
  have hcos_bc : ∀ i : Fin 2 ⊕ Fin 2, ∀ x ∈ TauCeti.polyhedronFacet ν c i,
      ⟪∇ (cosMode2D π) x, ν i⟫ = 0 := by
    intro i x hx
    have hhyper := (TauCeti.mem_polyhedronFacet_iff.mp hx).2
    have hgrad_eq : ∇ (cosMode2D π) x =
        (-π * Real.sin (π * x 0) * Real.cos (π * x 1)) • (EuclideanSpace.single 0 1 : Euc[2]) +
        (-π * Real.cos (π * x 0) * Real.sin (π * x 1)) • (EuclideanSpace.single 1 1 : Euc[2]) :=
      (hasGradientAt_cosMode2D π x).gradient
    rw [hgrad_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    rcases i with m | m
    · fin_cases m
      · have hx0 : x 0 = 1 := by
          simpa [ν, c, hunitCubeNormal_inl, hunitCubeThreshold_inl,
            EuclideanSpace.inner_single_right] using hhyper
        simp [ν, hunitCubeNormal_inl, EuclideanSpace.inner_single_left, hx0]
      · have hx1 : x 1 = 1 := by
          simpa [ν, c, hunitCubeNormal_inl, hunitCubeThreshold_inl,
            EuclideanSpace.inner_single_right] using hhyper
        simp [ν, hunitCubeNormal_inl, EuclideanSpace.inner_single_left, hx1]
    · fin_cases m
      · have hx0 : x 0 = 0 := by
          simpa [ν, c, hunitCubeNormal_inr, hunitCubeThreshold_inr,
            EuclideanSpace.inner_single_right] using hhyper
        simp [ν, hunitCubeNormal_inr, EuclideanSpace.inner_single_left, hx0]
      · have hx1 : x 1 = 0 := by
          simpa [ν, c, hunitCubeNormal_inr, hunitCubeThreshold_inr,
            EuclideanSpace.inner_single_right] using hhyper
        simp [ν, hunitCubeNormal_inr, EuclideanSpace.inner_single_left, hx1]
  have hu_bc : ∀ s, HasHomogeneousNeumannLaplacianBC ν c (u s) := fun s ↦ by
    refine ⟨fun i x hx ↦ ?_, fun i x hx ↦ ?_⟩
    · rw [hgrad_u s x, real_inner_smul_left, hcos_bc i x hx, mul_zero]
    · rw [hgrad_Δu s x, real_inner_smul_left, hcos_bc i x hx, mul_zero]
  have hx14 : (!₂[1 / 4, 1 / 4] : Euc[2]) ∈ Ω := by
    change (!₂[1 / 4, 1 / 4] : Euc[2]) ∈ TauCeti.openPolyhedron ν c
    rw [TauCeti.openPolyhedron_unitCube 2]
    intro k; fin_cases k <;> norm_num
  have hx12 : (!₂[1 / 2, 1 / 2] : Euc[2]) ∈ Ω := by
    change (!₂[1 / 2, 1 / 2] : Euc[2]) ∈ TauCeti.openPolyhedron ν c
    rw [TauCeti.openPolyhedron_unitCube 2]
    intro k; fin_cases k <;> norm_num
  have hu_nonconst : ∀ s, !₂[1 / 4, 1 / 4] ∈ Ω ∧ !₂[1 / 2, 1 / 2] ∈ Ω ∧
      u s !₂[1 / 4, 1 / 4] ≠ u s !₂[1 / 2, 1 / 2] := fun s ↦ by
    refine ⟨hx14, hx12, ?_⟩
    have hcos_pi2 : Real.cos (π * (1 / 2 : ℝ)) = 0 := by
      have : π * (1 / 2 : ℝ) = π / 2 := by ring
      rw [this, Real.cos_pi_div_two]
    have hcos_pi4 : Real.cos (π * (1 / 4 : ℝ)) ≠ 0 := by
      have : π * (1 / 4 : ℝ) = π / 4 := by ring
      rw [this, Real.cos_pi_div_four]; positivity
    simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      hcos_pi2, mul_zero]
    exact mul_ne_zero (mul_ne_zero (Real.exp_ne_zero _) hcos_pi4) hcos_pi4
  have hderiv_u : ∀ t x, HasDerivAt (fun s ↦ u s x)
      (-4 * π ^ 4 * Real.exp (-4 * π ^ 4 * t) * cosMode2D π x) t := fun t x ↦ by
    have hd := ((hasDerivAt_id' t).const_mul (-4 * π ^ 4)).exp.mul_const (cosMode2D π x)
    have heq : (fun s ↦ u s x) = fun s : ℝ ↦ Real.exp (-4 * π ^ 4 * s) * cosMode2D π x := by
      ext s; rw [hu_eq_mode s]
    rw [heq]
    exact hd.congr_deriv (by ring)
  have hu_sol : IsFourthOrderGradFlowSol Ω 0 Phi u := by
    intro t _ x _
    have hL1 : helmholtzOp 0 (u t) = (2 * π ^ 2 * Real.exp (-4 * π ^ 4 * t)) • cosMode2D π := by
      ext y; rw [helmholtzOp_apply, hΔ_u t]; simp only [Pi.smul_apply, smul_eq_mul]; ring
    have hL2 : helmholtzOp 0 (helmholtzOp 0 (u t)) x = 4 * π ^ 4 * u t x := by
      rw [hL1, helmholtzOp_apply, euclidLaplacian_smul _ (contDiff_cosMode2D π) x,
        euclidLaplacian_cosMode2D π x, hu_eq_mode t]
      simp only [Pi.smul_apply, smul_eq_mul]; ring
    have hPhi_d : deriv Phi (u t x) = 0 := by simp [Phi]
    rw [hL2, hPhi_d]
    exact (hderiv_u t x).congr_deriv (by rw [hu_eq_mode t]; ring)
  have hPhi : ContDiff ℝ 1 Phi := contDiff_const
  have ⟨_, hΩ_bdd⟩ := TauCeti.nonempty_and_isBounded_openPolyhedron_unitCube 2
  have hΩ_open : IsOpen Ω := TauCeti.isOpen_openPolyhedron ν c
  refine ⟨hu_reg, hu_bc, hu_nonconst, hu_sol, fun t ht ↦ ?_⟩
  rw [(hasDerivAt_continuousFreeEnergy_neumann (TauCeti.norm_unitCubeNormal 2)
    (TauCeti.pairwise_ne_unitCubeNormal 2) c hΩ_bdd 0 hPhi hu_reg hu_bc hu_sol ht).deriv]
  have hg_eq : (fun x ↦ (deriv (fun s ↦ u s x) t) ^ 2) =
      fun x ↦ (-4 * π ^ 4 * Real.exp (-4 * π ^ 4 * t) * cosMode2D π x) ^ 2 := by
    ext x; rw [(hderiv_u t x).deriv]
  rw [hg_eq, neg_lt_zero]
  have hg_cont : Continuous (fun x ↦ -4 * π ^ 4 * Real.exp (-4 * π ^ 4 * t) * cosMode2D π x) :=
    continuous_const.mul (contDiff_cosMode2D π (n := 0)).continuous
  have hx14_int : (!₂[1 / 4, 1 / 4] : Euc[2]) ∈ interior Ω := by
    rw [hΩ_open.interior_eq]; exact hx14
  have hgx14 : -4 * π ^ 4 * Real.exp (-4 * π ^ 4 * t) * cosMode2D π !₂[1 / 4, 1 / 4] ≠ 0 := by
    have hcos_pi4 : Real.cos (π * (1 / 4 : ℝ)) ≠ 0 := by
      have : π * (1 / 4 : ℝ) = π / 4 := by ring
      rw [this, Real.cos_pi_div_four]; positivity
    dsimp only [cosMode2D]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 Real.pi_ne_zero))
      (Real.exp_ne_zero _)) (mul_ne_zero hcos_pi4 hcos_pi4)
  exact setIntegral_sq_pos_of_open_point hΩ_bdd hg_cont hx14_int hgx14

end ContinuousFlowNonVacuity

/-! ### 2. Multi-Step Swift–Hohenberg Non-Vacuity on 2D Conforming DG Meshes -/

section DiscreteMultiStepNonVacuity

private lemma lpSmulTop_ae_const_left_pc {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {h : α → ℝ} (hh : MemLp h (∞ : ℝ≥0∞) μ) {c : ℝ}
    (hc : h =ᵐ[μ] fun _ ↦ c) (f : Lp ℝ 2 μ) :
    lpSmulTop hh f = c • f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_lpSmulTop_ae hh f, Lp.coeFn_smul c f, hc] with x h1 h2 h3
  simp only [Pi.smul_apply, smul_eq_mul] at h2
  rw [h1, h2, h3]

private lemma dgBilinearFormNeumann_one_const_pc {d : ℕ} [NeZero d]
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (k : ℕ) (c : ℝ) (φ : dgSubmodule hmesh k) :
    dgBilinearFormNeumann hmesh k 1 (dgConst hmesh k c) φ =
      -c * ⟪(dgConst hmesh k 1 : Lp ℝ 2 (volume.restrict Ω)),
        (φ : Lp ℝ 2 (volume.restrict Ω))⟫_ℝ := by
  have hs := dgBilinearFormNeumann_eq_setIntegral_of_smooth hmesh k 1 (dgConst hmesh k c) φ
    (fun p _ _ _ ↦ by simp only [dgCellPoly_dgConst]; exact ⟨trivial, trivial⟩)
    (fun p _ _ _ ↦ by
      simp only [dgCellPoly_dgConst]
      change ⟪∇ (Function.const Euc[d] c) _, FiniteElement.simplexOutwardNormal p.1 p.2⟫_ℝ = 0
      simp)
  rw [hs, L2.inner_def]
  have hint_glob : IntegrableOn
      (fun x ↦ (φ : Lp ℝ 2 (volume.restrict Ω)) x *
        (dgConst hmesh k 1 : Lp ℝ 2 (volume.restrict Ω)) x) Ω volume :=
    (Lp.memLp _).integrable_mul (Lp.memLp _)
  simp only [RCLike.inner_apply, conj_trivial]
  change _ = -c * ∫ x in Ω, (φ : Lp ℝ 2 (volume.restrict Ω)) x *
    (dgConst hmesh k 1 : Lp ℝ 2 (volume.restrict Ω)) x
  rw [hmesh.setIntegral_eq_sum_closedInterior hint_glob, Finset.mul_sum]
  conv_rhs =>
    rw [← Finset.sum_attach mesh fun T ↦ -c * ∫ x in T.closedInterior,
      (φ : Lp ℝ 2 (volume.restrict Ω)) x * (dgConst hmesh k 1 : Lp ℝ 2 (volume.restrict Ω)) x]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  have hlap : Laplacian.laplacian
      (dgCellPoly hmesh T.2 (dgConst hmesh k c) : Euc[d] → ℝ) = 0 := by
    rw [dgCellPoly_dgConst]; ext x; simp [InnerProductSpace.laplacian_const]
  rw [hlap]
  simp only [Pi.zero_apply, dgCellPoly_dgConst, zero_add, one_mul, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_eq_dgCellPoly hmesh T.2 (dgConst hmesh k 1),
    ae_eq_dgCellPoly hmesh T.2 φ] with _ hx1 hxφ
  rw [hx1, hxφ, dgCellPoly_dgConst]; ring

private lemma swiftHohenberg_benchmark_wellPlus_bounds :
    let u_plus := swiftHohenbergWellPlus 0.025 0
    (0.15 : ℝ) < u_plus ∧ u_plus < (0.16 : ℝ) ∧
    (31 : ℝ) < Real.sqrt (swiftHohenbergPotential 0.025 0 u_plus + 1000) ∧
    Real.sqrt (swiftHohenbergPotential 0.025 0 u_plus + 1000) < (32 : ℝ) := by
  intro u_plus
  have hu_pos : 0 < u_plus :=
    (swiftHohenbergWellMinus_lt_zero_and_pos (g := 0) (by norm_num)).2
  have hsq : u_plus ^ 2 = (0.025 : ℝ) := by
    dsimp only [u_plus]
    rw [swiftHohenbergWellPlus_def]
    have hs : Real.sqrt ((0 : ℝ) ^ 2 + 4 * 0.025) ^ 2 = (0.1 : ℝ) := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith
  have hu_lo : (0.15 : ℝ) < u_plus := by
    have hmul : 0 < (u_plus - (0.15 : ℝ)) * (u_plus + (0.15 : ℝ)) := by
      have hid : (u_plus - (0.15 : ℝ)) * (u_plus + (0.15 : ℝ)) = u_plus ^ 2 - (0.15 : ℝ) ^ 2 := by
        ring
      rw [hid, hsq]; norm_num
    exact sub_pos.mp (pos_of_mul_pos_left hmul (by linarith))
  have hu_hi : u_plus < (0.16 : ℝ) := by
    have hmul : 0 < ((0.16 : ℝ) - u_plus) * (u_plus + (0.16 : ℝ)) := by
      have hid : ((0.16 : ℝ) - u_plus) * (u_plus + (0.16 : ℝ)) = (0.16 : ℝ) ^ 2 - u_plus ^ 2 := by
        ring
      rw [hid, hsq]; norm_num
    exact sub_pos.mp (pos_of_mul_pos_left hmul (by linarith))
  have hPhi_ge : (0 : ℝ) < swiftHohenbergPotential 0.025 0 u_plus + 1000 :=
    swiftHohenbergPotential_add_pos (by norm_num) (by norm_num)
      (by linarith [swiftHohenberg_benchmark_params_bound.1]) u_plus
  have hPhi_bds : (999 : ℝ) < swiftHohenbergPotential 0.025 0 u_plus + 1000 ∧
      swiftHohenbergPotential 0.025 0 u_plus + 1000 < (1001 : ℝ) := by
    have h_eq : swiftHohenbergPotential 0.025 0 u_plus =
        -(0.025 : ℝ) / 2 * u_plus ^ 2 + (u_plus ^ 2) ^ 2 / 4 := by
      rw [swiftHohenbergPotential_apply]; ring
    rw [h_eq, hsq]; norm_num
  refine ⟨hu_lo, hu_hi, ?_, ?_⟩
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 31)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 32)]
    exact Real.sqrt_lt_sqrt hPhi_ge.le (by linarith)

private lemma swiftHohenberg_benchmark_abs_ieqAuxFactor_le {c : ℝ}
    (hc : c ∈ Set.Icc (0.1 : ℝ) (0.2 : ℝ)) :
    |ieqAuxFactor (swiftHohenbergPotential 0.025 0) 1000 c| ≤ (0.0003 : ℝ) := by
  rcases hc with ⟨hc1, hc2⟩
  rw [ieqAuxFactor_def, deriv_swiftHohenbergPotential, abs_div]
  have hsqrt_ge : (31 : ℝ) ≤ Real.sqrt (swiftHohenbergPotential 0.025 0 c + 1000) := by
    have hge : (999 : ℝ) < swiftHohenbergPotential 0.025 0 c + 1000 := by
      rw [swiftHohenbergPotential_apply]
      have hc2_bd : c ^ 2 ≤ (0.04 : ℝ) := by nlinarith
      have hc4_nn : 0 ≤ c ^ 4 := by positivity
      linarith
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 31)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hnum_le : |-(0.025 : ℝ) * c - 0 * c ^ 2 + c ^ 3| ≤ (0.009 : ℝ) := by
    have hc2_bd : c ^ 2 ≤ (0.04 : ℝ) := by nlinarith
    have hc3_bd : c ^ 3 ≤ (0.008 : ℝ) := by nlinarith
    have hc3_nn : 0 ≤ c ^ 3 := by positivity
    rw [abs_le]; constructor <;> linarith
  have h1 : |-(0.025 : ℝ) * c - 0 * c ^ 2 + c ^ 3| /
      |Real.sqrt (swiftHohenbergPotential 0.025 0 c + 1000)| ≤ (0.009 : ℝ) / 31 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_div₀ (by norm_num) hnum_le (by norm_num) hsqrt_ge
  linarith

private lemma gl2_matrix_abs_le_one (i j : Fin 2) :
    |gaussLegendreTwoTableau.matrix i j| ≤ 1 := by
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_lt : Real.sqrt 3 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
  · rw [gaussLegendreTwoTableau_matrix_zero_zero]; norm_num
  · rw [gaussLegendreTwoTableau_matrix_zero_one, abs_le]; constructor <;> linarith
  · rw [gaussLegendreTwoTableau_matrix_one_zero, abs_le]; constructor <;> linarith
  · rw [gaussLegendreTwoTableau_matrix_one_one]; norm_num

private lemma gl2_inv_solve (rhs : Fin 2 → ℝ) (hrhs : ∀ i, |rhs i| ≤ (0.3 : ℝ)) :
    ∃ ξ : Fin 2 → ℝ,
      (∀ i : Fin 2, ξ i + (0.01 : ℝ) * ∑ j : Fin 2, gaussLegendreTwoTableau.matrix i j * ξ j =
        rhs i) ∧
      (∀ i : Fin 2, |ξ i| ≤ (0.4 : ℝ)) := by
  let M₀ : ℝ := 1 + (0.01 : ℝ) * (1 / 4 : ℝ)
  let M₁ : ℝ := (0.01 : ℝ) * gaussLegendreTwoTableau.matrix 0 1
  let M₂ : ℝ := (0.01 : ℝ) * gaussLegendreTwoTableau.matrix 1 0
  have hM12 : M₁ * M₂ = (0.01 : ℝ) ^ 2 * (-1 / 48 : ℝ) := by
    dsimp only [M₁, M₂]
    rw [gaussLegendreTwoTableau_matrix_zero_one, gaussLegendreTwoTableau_matrix_one_zero]
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  let detM : ℝ := M₀ * M₀ - M₁ * M₂
  have hdet_gt : (0.99 : ℝ) < detM := by dsimp only [detM, M₀]; linarith [hM12]
  have hdet_pos : 0 < detM := by linarith
  let ξ₀ : ℝ := (M₀ * rhs 0 - M₁ * rhs 1) / detM
  let ξ₁ : ℝ := (M₀ * rhs 1 - M₂ * rhs 0) / detM
  have hbd_pair : ∀ {m r₁ r₂ : ℝ}, |m| ≤ (0.01 : ℝ) → |r₁| ≤ (0.3 : ℝ) → |r₂| ≤ (0.3 : ℝ) →
      |(M₀ * r₁ - m * r₂) / detM| ≤ (0.4 : ℝ) := by
    intro m r₁ r₂ hm hr₁ hr₂
    rw [abs_div, abs_of_pos hdet_pos, div_le_iff₀ hdet_pos]
    have h1 : |M₀ * r₁| ≤ M₀ * (0.3 : ℝ) := by
      rw [abs_mul, abs_of_pos (by dsimp only [M₀]; norm_num)]
      exact mul_le_mul_of_nonneg_left hr₁ (by dsimp only [M₀]; norm_num)
    have h2 : |m * r₂| ≤ (0.01 : ℝ) * (0.3 : ℝ) := by
      rw [abs_mul]; exact mul_le_mul hm hr₂ (abs_nonneg _) (by norm_num)
    have hsum := (abs_sub _ _).trans (add_le_add h1 h2)
    have hdM0 : M₀ * (0.3 : ℝ) + (0.01 : ℝ) * (0.3 : ℝ) ≤ (0.35 : ℝ) := by
      dsimp only [M₀]; norm_num
    linarith
  refine ⟨![ξ₀, ξ₁], fun i ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Fin.sum_univ_two,
        gaussLegendreTwoTableau_matrix_zero_zero, gaussLegendreTwoTableau_matrix_zero_one,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      change ξ₀ + (0.01 : ℝ) * ((1 / 4 : ℝ) * ξ₀ + gaussLegendreTwoTableau.matrix 0 1 * ξ₁) =
        rhs 0
      rw [show (0.01 : ℝ) * ((1 / 4 : ℝ) * ξ₀ + gaussLegendreTwoTableau.matrix 0 1 * ξ₁) =
        (M₀ - 1) * ξ₀ + M₁ * ξ₁ by dsimp only [M₀, M₁]; ring]
      dsimp only [ξ₀, ξ₁]
      rw [show (M₀ * rhs 0 - M₁ * rhs 1) / detM + ((M₀ - 1) * ((M₀ * rhs 0 - M₁ * rhs 1) / detM) +
          M₁ * ((M₀ * rhs 1 - M₂ * rhs 0) / detM)) =
          ((M₀ * M₀ - M₁ * M₂) * rhs 0) / detM by ring]
      exact mul_div_cancel_left₀ (rhs 0) hdet_pos.ne'
    · simp only [Fin.mk_one, Fin.isValue, Fin.sum_univ_two,
        gaussLegendreTwoTableau_matrix_one_zero, gaussLegendreTwoTableau_matrix_one_one,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      change ξ₁ + (0.01 : ℝ) * (gaussLegendreTwoTableau.matrix 1 0 * ξ₀ + (1 / 4 : ℝ) * ξ₁) =
        rhs 1
      rw [show (0.01 : ℝ) * (gaussLegendreTwoTableau.matrix 1 0 * ξ₀ + (1 / 4 : ℝ) * ξ₁) =
        M₂ * ξ₀ + (M₀ - 1) * ξ₁ by dsimp only [M₀, M₂]; ring]
      dsimp only [ξ₀, ξ₁]
      rw [show (M₀ * rhs 1 - M₂ * rhs 0) / detM + (M₂ * ((M₀ * rhs 0 - M₁ * rhs 1) / detM) +
          (M₀ - 1) * ((M₀ * rhs 1 - M₂ * rhs 0) / detM)) =
          ((M₀ * M₀ - M₁ * M₂) * rhs 1) / detM by ring]
      exact mul_div_cancel_left₀ (rhs 1) hdet_pos.ne'
  · have hM1_abs : |M₁| ≤ (0.01 : ℝ) := by
      dsimp only [M₁]; rw [abs_mul, abs_of_pos (by norm_num)]
      nlinarith [gl2_matrix_abs_le_one 0 1]
    have hM2_abs : |M₂| ≤ (0.01 : ℝ) := by
      dsimp only [M₂]; rw [abs_mul, abs_of_pos (by norm_num)]
      nlinarith [gl2_matrix_abs_le_one 1 0]
    fin_cases i
    · exact hbd_pair hM1_abs (hrhs 0) (hrhs 1)
    · exact hbd_pair hM2_abs (hrhs 1) (hrhs 0)

private lemma predictSweep_ξ_eq_of_const_rhs {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {Vh : Submodule ℝ (Lp ℝ 2 μ)} [FiniteDimensional ℝ Vh]
    (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (hG_symm : ∀ w v : Vh, G w v = G v w)
    {τ : ℝ} (hτ : 0 < τ) {H : ℝ → ℝ} (hH : ∀ v : Vh, MemLp (fun x ↦ H ((v : Lp ℝ 2 μ) x)) ∞ μ)
    (u_n U_nh : Vh) (uPrev auxPrev : Fin 2 → Vh) (oneDG : Vh)
    (hL2_one : dgDiscreteOp G (dgDiscreteOp G oneDG) = oneDG)
    (u_plus : ℝ) (hu_curr : u_n = u_plus • oneDG) (hu_c : Fin 2 → ℝ)
    (hH_U : ∀ i : Fin 2, Vh.orthogonalProjectionOnto
      (lpSmulTop (hH (uPrev i)) (auxPrev i : Lp ℝ 2 μ)) = hu_c i • oneDG)
    (ξc : Fin 2 → ℝ)
    (hξ_eq : ∀ i : Fin 2,
      ξc i + τ * ∑ j : Fin 2, gaussLegendreTwoTableau.matrix i j * ξc j = -(u_plus + hu_c i))
    {sw : LEQRKDGPCPredictIter Vh 2}
    (hsw_prop : IsLEQRKDGPCPredictSweep gaussLegendreTwoTableau G τ H hH
      u_n U_nh uPrev auxPrev sw) :
    ∀ i : Fin 2, sw.ξ i = ξc i • oneDG := by
  let : CompleteSpace Vh := FiniteDimensional.completeSpace ℝ Vh
  let ξ_cand : Fin 2 → Vh := fun i ↦ ξc i • oneDG
  have h_cand_sol : ∀ i : Fin 2,
      ξ_cand i + τ • ∑ j : Fin 2,
        gaussLegendreTwoTableau.matrix i j • dgDiscreteOp G (dgDiscreteOp G (ξ_cand j)) =
      -(dgDiscreteOp G (dgDiscreteOp G u_n) +
        Vh.orthogonalProjectionOnto (lpSmulTop (hH (uPrev i)) (auxPrev i : Lp ℝ 2 μ))) := fun i ↦ by
    rw [hu_curr, map_smul, map_smul, hL2_one, hH_U i]
    have hL2_ξ : ∀ j, dgDiscreteOp G (dgDiscreteOp G (ξ_cand j)) = ξc j • oneDG := fun j ↦ by
      dsimp only [ξ_cand]; rw [map_smul, map_smul, hL2_one]
    simp_rw [hL2_ξ, smul_smul]
    rw [← Finset.sum_smul, smul_smul]
    change ξc i • oneDG + (τ * ∑ j, gaussLegendreTwoTableau.matrix i j * ξc j) • oneDG =
      -(u_plus • oneDG + hu_c i • oneDG)
    rw [← add_smul, hξ_eq i, ← add_smul, neg_smul]
  have h_sw_sol : ∀ i : Fin 2,
      sw.ξ i + τ • ∑ j : Fin 2,
        gaussLegendreTwoTableau.matrix i j • dgDiscreteOp G (dgDiscreteOp G (sw.ξ j)) =
      -(dgDiscreteOp G (dgDiscreteOp G u_n) +
        Vh.orthogonalProjectionOnto
          (lpSmulTop (hH (uPrev i)) (auxPrev i : Lp ℝ 2 μ))) := fun i ↦ by
    apply ext_inner_right ℝ
    intro φ
    have hp := hsw_prop.1 i φ
    have hqt : sw.qTilde i = dgDiscreteOp G (sw.uTilde i) :=
      (eq_dgDiscreteOp_iff G).mpr (hsw_prop.2.1 i)
    have hproj : ⟪(Vh.orthogonalProjectionOnto
        (lpSmulTop (hH (uPrev i)) (auxPrev i : Lp ℝ 2 μ)) : Lp ℝ 2 μ), (φ : Lp ℝ 2 μ)⟫_ℝ =
        ⟪lpSmulTop (hH (uPrev i)) (auxPrev i : Lp ℝ 2 μ), (φ : Lp ℝ 2 μ)⟫_ℝ := by
      have hs := Submodule.starProjection_inner_eq_zero
        (lpSmulTop (hH (uPrev i)) (auxPrev i : Lp ℝ 2 μ)) (φ : Lp ℝ 2 μ) φ.2
      rw [inner_sub_left, sub_eq_zero] at hs
      simpa using hs.symm
    have hG_u : G (dgDiscreteOp G (sw.uTilde i)) φ =
        G (dgDiscreteOp G u_n) φ +
          τ * ∑ j : Fin 2, gaussLegendreTwoTableau.matrix i j *
            G (dgDiscreteOp G (sw.ξ j)) φ := by
      rw [hsw_prop.2.2.1 i, map_add, map_add, LinearMap.add_apply, map_smul, map_smul,
        LinearMap.smul_apply, smul_eq_mul, map_sum, map_sum, LinearMap.sum_apply]
      congr 2
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
    have h_sum_eq : ∑ j : Fin 2, ⟪((gaussLegendreTwoTableau.matrix i j •
        dgDiscreteOp G (dgDiscreteOp G (sw.ξ j)) : Vh) : Lp ℝ 2 μ), (φ : Lp ℝ 2 μ)⟫_ℝ =
        ∑ j : Fin 2, gaussLegendreTwoTableau.matrix i j * G (dgDiscreteOp G (sw.ξ j)) φ := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [SetLike.val_smul, real_inner_smul_left, inner_dgDiscreteOp_left]
    change ⟪((sw.ξ i + τ • ∑ j, gaussLegendreTwoTableau.matrix i j •
        dgDiscreteOp G (dgDiscreteOp G (sw.ξ j)) : Vh) : Lp ℝ 2 μ), (φ : Lp ℝ 2 μ)⟫_ℝ =
      ⟪((-(dgDiscreteOp G (dgDiscreteOp G u_n) +
        Vh.orthogonalProjectionOnto
          (lpSmulTop (hH (uPrev i)) (auxPrev i : Lp ℝ 2 μ))) : Vh) : Lp ℝ 2 μ),
        (φ : Lp ℝ 2 μ)⟫_ℝ
    rw [Submodule.coe_add, SetLike.val_smul, Submodule.coe_sum, inner_add_left,
      real_inner_smul_left, sum_inner, hp, hqt, hG_u, Submodule.coe_neg,
      Submodule.coe_add, inner_neg_left, inner_add_left, hproj, inner_dgDiscreteOp_left, h_sum_eq]
    ring
  have hbij := bijective_zeroHStageOp gaussLegendreTwoTableau
    gaussLegendreTwoTableau_isAlgebraicallyStable gaussLegendreTwoTableau_weights_pos
    G hG_symm hτ
  have heq_fn : sw.ξ = ξ_cand :=
    hbij.injective (funext fun i ↦ (h_sw_sol i).trans (h_cand_sol i).symm)
  exact fun i ↦ congrFun heq_fn i

private lemma gl2_predictLoop_const_of_abstract {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {Vh : Submodule ℝ (Lp ℝ 2 μ)} [FiniteDimensional ℝ Vh]
    (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (hG_symm : ∀ w v : Vh, G w v = G v w)
    (H : ℝ → ℝ) (hH : ∀ v : Vh, MemLp (fun x ↦ H ((v : Lp ℝ 2 μ) x)) (∞ : ℝ≥0∞) μ)
    (oneDG : Vh) (hL2_one : dgDiscreteOp G (dgDiscreteOp G oneDG) = oneDG)
    (hH_const : ∀ c : ℝ, (fun x ↦ H (((c • oneDG : Vh) : Lp ℝ 2 μ) x)) =ᵐ[μ] fun _ ↦ H c)
    (u_plus U_plus : ℝ)
    (hu_plus_bounds : (0.15 : ℝ) < u_plus ∧ u_plus < (0.16 : ℝ))
    (hU_plus_bounds : (31 : ℝ) < U_plus ∧ U_plus < (32 : ℝ))
    (h_H_bound : ∀ c ∈ Set.Icc (0.1 : ℝ) (0.2 : ℝ), |H c| ≤ (0.0003 : ℝ))
    (u_n U_nh : Vh) (hu_curr_0 : u_n = u_plus • oneDG) (hU_curr_0 : U_nh = U_plus • oneDG)
    (M : ℕ) (u_c U_c : Fin 2 → ℝ)
    (hu_in : ∀ i, u_c i ∈ Set.Icc (0.1 : ℝ) (0.2 : ℝ)) (hU_in : ∀ i, |U_c i| ≤ (33 : ℝ)) :
    ∃ c_out : Fin 2 → ℝ,
      (∀ i, leqrkDGPCPredictLoop gaussLegendreTwoTableau
        gaussLegendreTwoTableau_isAlgebraicallyStable gaussLegendreTwoTableau_weights_pos
        G hG_symm (by norm_num : (0 : ℝ) < 0.01) H hH u_n U_nh 1e-10 M
        (fun i ↦ u_c i • oneDG) (fun i ↦ U_c i • oneDG) i = c_out i • oneDG) ∧
      (∀ i, c_out i ∈ Set.Icc (0.1 : ℝ) (0.2 : ℝ)) := by
  let : CompleteSpace Vh := FiniteDimensional.completeSpace ℝ Vh
  have hu_plus_pos : 0 < u_plus := by linarith [hu_plus_bounds.1]
  have hU_plus_nn : 0 ≤ U_plus := by linarith [hU_plus_bounds.1]
  have h_sweep_inv : ∀ (uc Uc : Fin 2 → ℝ),
      (∀ i, uc i ∈ Set.Icc (0.1 : ℝ) (0.2 : ℝ)) → (∀ i, |Uc i| ≤ (33 : ℝ)) →
      let sw := leqrkDGPCPredictSweep gaussLegendreTwoTableau
        gaussLegendreTwoTableau_isAlgebraicallyStable gaussLegendreTwoTableau_weights_pos
        G hG_symm (by norm_num : (0 : ℝ) < 0.01) H hH
        u_n U_nh (fun i ↦ uc i • oneDG) (fun i ↦ Uc i • oneDG)
      ∃ u_c' U_c' : Fin 2 → ℝ,
        (∀ i, sw.uTilde i = u_c' i • oneDG) ∧ (∀ i, sw.auxTilde i = U_c' i • oneDG) ∧
        (∀ i, u_c' i ∈ Set.Icc (0.1 : ℝ) (0.2 : ℝ)) ∧ (∀ i, |U_c' i| ≤ (33 : ℝ)) := by
    intro uc Uc hu_in0 hU_in0
    obtain ⟨sw, hsw_eq, hsw_prop⟩ :
        ∃ sw : LEQRKDGPCPredictIter Vh 2,
          leqrkDGPCPredictSweep gaussLegendreTwoTableau
            gaussLegendreTwoTableau_isAlgebraicallyStable gaussLegendreTwoTableau_weights_pos
            G hG_symm (by norm_num : (0 : ℝ) < 0.01) H hH
            u_n U_nh (fun i ↦ uc i • oneDG) (fun i ↦ Uc i • oneDG) = sw ∧
          IsLEQRKDGPCPredictSweep gaussLegendreTwoTableau G (0.01 : ℝ) H hH
            u_n U_nh (fun i ↦ uc i • oneDG) (fun i ↦ Uc i • oneDG) sw :=
      ⟨_, rfl, isLEQRKDGPCPredictSweep_leqrkDGPCPredictSweep gaussLegendreTwoTableau
        gaussLegendreTwoTableau_isAlgebraicallyStable gaussLegendreTwoTableau_weights_pos
        G hG_symm (by norm_num : (0 : ℝ) < 0.01) H hH
        u_n U_nh (fun i ↦ uc i • oneDG) (fun i ↦ Uc i • oneDG)⟩
    change ∃ u_c' U_c' : Fin 2 → ℝ, _; rw [hsw_eq]
    let rhs : Fin 2 → ℝ := fun i ↦ -(u_plus + H (uc i) * Uc i)
    have hrhs_bd : ∀ i, |rhs i| ≤ (0.3 : ℝ) := fun i ↦ by
      dsimp only [rhs]; rw [abs_neg]
      have h1 : |u_plus| ≤ (0.16 : ℝ) := by rw [abs_of_pos hu_plus_pos]; linarith [hu_plus_bounds.2]
      have h2 : |H (uc i) * Uc i| ≤ (0.0003 : ℝ) * 33 := by
        rw [abs_mul]
        exact mul_le_mul (h_H_bound _ (hu_in0 i)) (hU_in0 i) (abs_nonneg _) (by norm_num)
      exact (abs_add_le _ _).trans (by linarith)
    obtain ⟨ξc, hξ_eq, hξ_bd⟩ := gl2_inv_solve rhs hrhs_bd
    have hH_U : ∀ i : Fin 2, Vh.orthogonalProjectionOnto
        (lpSmulTop (hH (uc i • oneDG)) ((Uc i • oneDG : Vh) : Lp ℝ 2 μ)) =
        (H (uc i) * Uc i) • oneDG := fun i ↦ by
      rw [lpSmulTop_ae_const_left_pc _ (hH_const (uc i)), SetLike.val_smul, smul_smul, map_smul,
        Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    have hsw_const : ∀ i, sw.ξ i = ξc i • oneDG :=
      predictSweep_ξ_eq_of_const_rhs G hG_symm (by norm_num : (0 : ℝ) < 0.01) hH
        u_n U_nh (fun i ↦ uc i • oneDG) (fun i ↦ Uc i • oneDG) oneDG hL2_one
        u_plus hu_curr_0 (fun i ↦ H (uc i) * Uc i) hH_U ξc hξ_eq hsw_prop
    let u_c' : Fin 2 → ℝ := fun i ↦ u_plus + (0.01 : ℝ) * ∑ j : Fin 2,
      gaussLegendreTwoTableau.matrix i j * ξc j
    let U_c' : Fin 2 → ℝ := fun i ↦ U_plus +
      (0.01 : ℝ) * ∑ j : Fin 2, gaussLegendreTwoTableau.matrix i j *
        ((1 / 2 : ℝ) * (H (u_c' j) * ξc j))
    have hu_tilde_eq : ∀ i, sw.uTilde i = u_c' i • oneDG := fun i ↦ by
      rw [hsw_prop.2.2.1 i, hu_curr_0]; simp_rw [hsw_const, smul_smul]
      rw [← Finset.sum_smul, smul_smul, ← add_smul]
    have hu_in' : ∀ i, u_c' i ∈ Set.Icc (0.1 : ℝ) (0.2 : ℝ) := fun i ↦ by
      dsimp only [u_c']
      have hsum_bd : |∑ j : Fin 2, gaussLegendreTwoTableau.matrix i j * ξc j| ≤ 2 * (0.4 : ℝ) := by
        rw [Fin.sum_univ_two]
        have hj : ∀ j : Fin 2, |gaussLegendreTwoTableau.matrix i j * ξc j| ≤ 1 * (0.4 : ℝ) :=
          fun j ↦ by
            rw [abs_mul]
            exact mul_le_mul (gl2_matrix_abs_le_one i j) (hξ_bd j) (abs_nonneg _) (by norm_num)
        exact (abs_add_le _ _).trans (by linarith [hj 0, hj 1])
      rw [abs_le] at hsum_bd; constructor <;> nlinarith [hu_plus_bounds.1, hu_plus_bounds.2]
    have hU_tilde_eq : ∀ i, sw.auxTilde i = U_c' i • oneDG := fun i ↦ by
      rw [hsw_prop.2.2.2.2.2 i, hsw_prop.2.2.2.2.1 i, hU_curr_0, SetLike.val_smul]
      have hl_eq : ∀ j, sw.l j = ((1 / 2 : ℝ) * (H (u_c' j) * ξc j)) • (oneDG : Lp ℝ 2 μ) :=
        fun j ↦ by
          have hH_ae : (fun x ↦ H ((sw.uTilde j : Lp ℝ 2 μ) x)) =ᵐ[μ] fun _ ↦ H (u_c' j) := by
            rw [hu_tilde_eq j]; exact hH_const (u_c' j)
          rw [hsw_prop.2.2.2.1 j, hsw_const j, lpSmulTop_ae_const_left_pc _ hH_ae,
            SetLike.val_smul, smul_smul, smul_smul, mul_assoc]
      simp_rw [hl_eq, smul_smul]
      rw [← Finset.sum_smul, smul_smul, ← add_smul, ← SetLike.val_smul,
        Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    have hU_in' : ∀ i, |U_c' i| ≤ (33 : ℝ) := fun i ↦ by
      dsimp only [U_c']
      have h1 : |U_plus| ≤ (32 : ℝ) := by rw [abs_of_nonneg hU_plus_nn]; exact hU_plus_bounds.2.le
      have hsum_bd : |∑ j : Fin 2, gaussLegendreTwoTableau.matrix i j *
          ((1 / 2 : ℝ) * (H (u_c' j) * ξc j))| ≤ 1 := by
        rw [Fin.sum_univ_two]
        have hj : ∀ j : Fin 2,
            |gaussLegendreTwoTableau.matrix i j * ((1 / 2 : ℝ) * (H (u_c' j) * ξc j))| ≤
              (0.1 : ℝ) := fun j ↦ by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_mul]
          have hp1 : |H (u_c' j)| * |ξc j| ≤ (0.0003 : ℝ) * (0.4 : ℝ) :=
            mul_le_mul (h_H_bound _ (hu_in' j)) (hξ_bd j) (abs_nonneg _) (by norm_num)
          nlinarith [gl2_matrix_abs_le_one i j,
            mul_nonneg (abs_nonneg (H (u_c' j))) (abs_nonneg (ξc j))]
        exact (abs_add_le _ _).trans (by linarith [hj 0, hj 1])
      have h2 : |(0.01 : ℝ) * ∑ j : Fin 2, gaussLegendreTwoTableau.matrix i j *
          ((1 / 2 : ℝ) * (H (u_c' j) * ξc j))| ≤ (0.01 : ℝ) * 1 := by
        rw [abs_mul, abs_of_pos (by norm_num)]
        exact mul_le_mul_of_nonneg_left hsum_bd (by norm_num)
      exact (abs_add_le _ _).trans (by linarith)
    exact ⟨u_c', U_c', hu_tilde_eq, hU_tilde_eq, hu_in', hU_in'⟩
  induction M generalizing u_c U_c with
  | zero => exact ⟨u_c, fun i ↦ by rw [leqrkDGPCPredictLoop_zero], hu_in⟩
  | succ M ih =>
    obtain ⟨u_c', U_c', hu', hU', hu_in', hU_in'⟩ := h_sweep_inv u_c U_c hu_in hU_in
    have hloop := leqrkDGPCPredictLoop_succ gaussLegendreTwoTableau
      gaussLegendreTwoTableau_isAlgebraicallyStable gaussLegendreTwoTableau_weights_pos
      G hG_symm (by norm_num : (0 : ℝ) < 0.01) H hH u_n U_nh 1e-10 M
      (fun i ↦ u_c i • oneDG) (fun i ↦ U_c i • oneDG)
    dsimp only at hloop
    split_ifs at hloop
    · exact ⟨u_c', fun i ↦ by rw [hloop]; exact hu' i, hu_in'⟩
    · obtain ⟨c_out, hc_eq, hc_in⟩ := ih u_c' U_c' hu_in' hU_in'
      refine ⟨c_out, fun i ↦ ?_, hc_in⟩
      rw [hloop, show (leqrkDGPCPredictSweep gaussLegendreTwoTableau
        gaussLegendreTwoTableau_isAlgebraicallyStable gaussLegendreTwoTableau_weights_pos
        G hG_symm (by norm_num : (0 : ℝ) < 0.01) H hH u_n U_nh
        (fun i ↦ u_c i • oneDG) (fun i ↦ U_c i • oneDG)).uTilde =
        fun i ↦ u_c' i • oneDG from funext hu',
        show (leqrkDGPCPredictSweep gaussLegendreTwoTableau
          gaussLegendreTwoTableau_isAlgebraicallyStable gaussLegendreTwoTableau_weights_pos
          G hG_symm (by norm_num : (0 : ℝ) < 0.01) H hH u_n U_nh
          (fun i ↦ u_c i • oneDG) (fun i ↦ U_c i • oneDG)).auxTilde =
          fun i ↦ U_c' i • oneDG from funext hU']
      exact hc_eq i

private lemma gl2_scalar_proj_contradiction
    {H : ℝ → ℝ} {c_out : Fin 2 → ℝ} {u_plus U_plus nrm2 : ℝ} {x : Fin 2 → ℝ}
    (hnrm_pos : 0 < nrm2)
    (hu_plus_bounds : (0.15 : ℝ) < u_plus ∧ u_plus < (0.16 : ℝ))
    (hU_plus_bounds : (31 : ℝ) < U_plus ∧ U_plus < (32 : ℝ))
    (hc_out_in : ∀ i, c_out i ∈ Set.Icc (0.1 : ℝ) (0.2 : ℝ))
    (h_H_bound : ∀ c ∈ Set.Icc (0.1 : ℝ) (0.2 : ℝ), |H c| ≤ (0.0003 : ℝ))
    (hx_sum : x 0 + x 1 = 0)
    (hx_eq : ∀ i : Fin 2, x i = -(u_plus * nrm2 +
      (0.01 : ℝ) * ∑ j : Fin 2, gaussLegendreTwoTableau.matrix i j * x j +
      (H (c_out i) * U_plus * nrm2 +
        (0.01 : ℝ) * ∑ j : Fin 2, gaussLegendreTwoTableau.matrix i j *
          ((1 / 2 : ℝ) * (H (c_out i) * (H (c_out j) * x j)))))) : False := by
  have hu_plus_pos : 0 < u_plus := by linarith [hu_plus_bounds.1]
  have hU_plus_nn : 0 ≤ U_plus := by linarith [hU_plus_bounds.1]
  have hH_nrm : ∀ i : Fin 2, |H (c_out i) * U_plus * nrm2| ≤ (0.01 : ℝ) * nrm2 := fun i ↦ by
    have h0 : |H (c_out i) * U_plus * nrm2| ≤ (0.0003 : ℝ) * 32 * nrm2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hU_plus_nn, abs_of_pos hnrm_pos]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (h_H_bound _ (hc_out_in i))
        hU_plus_bounds.2.le hU_plus_nn (by norm_num)) hnrm_pos.le
    linarith
  have hA_i : ∀ i : Fin 2, |(0.01 : ℝ) * (gaussLegendreTwoTableau.matrix i 0 * x 0 +
      -(gaussLegendreTwoTableau.matrix i 1 * x 0))| ≤ (0.02 : ℝ) * |x 0| := fun i ↦ by
    have hbd_mat : |gaussLegendreTwoTableau.matrix i 0 - gaussLegendreTwoTableau.matrix i 1| ≤ 2 :=
      (abs_sub _ _).trans (by linarith [gl2_matrix_abs_le_one i 0, gl2_matrix_abs_le_one i 1])
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 0.01),
      show gaussLegendreTwoTableau.matrix i 0 * x 0 + -(gaussLegendreTwoTableau.matrix i 1 * x 0) =
        (gaussLegendreTwoTableau.matrix i 0 - gaussLegendreTwoTableau.matrix i 1) * x 0 by ring,
      abs_mul]
    have h1 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hbd_mat (abs_nonneg (x 0))) (by norm_num : (0 : ℝ) ≤ 0.01)
    linarith
  have hB_i : ∀ i : Fin 2, |(0.01 : ℝ) * (gaussLegendreTwoTableau.matrix i 0 *
        ((1 / 2 : ℝ) * (H (c_out i) * (H (c_out 0) * x 0))) +
      -(gaussLegendreTwoTableau.matrix i 1 *
        ((1 / 2 : ℝ) * (H (c_out i) * (H (c_out 1) * x 0)))))| ≤ (0.01 : ℝ) * |x 0| := fun i ↦ by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 0.01)]
    have hj : ∀ j : Fin 2, |gaussLegendreTwoTableau.matrix i j *
        ((1 / 2 : ℝ) * (H (c_out i) * (H (c_out j) * x 0)))| ≤ (0.1 : ℝ) * |x 0| := fun j ↦ by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_mul, abs_mul]
      have hp1 : |H (c_out i)| * (|H (c_out j)| * |x 0|) ≤
          (0.0003 : ℝ) * ((0.0003 : ℝ) * |x 0|) :=
        mul_le_mul (h_H_bound _ (hc_out_in i))
          (mul_le_mul_of_nonneg_right (h_H_bound _ (hc_out_in j)) (abs_nonneg _))
          (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)
      have hp2 := mul_le_mul (gl2_matrix_abs_le_one i j)
        (mul_le_mul_of_nonneg_left hp1 (by norm_num : (0 : ℝ) ≤ 1 / 2))
        (by positivity) (by norm_num)
      linarith [abs_nonneg (x 0)]
    have hsum := (abs_add_le _ _).trans (add_le_add (hj 0) ((abs_neg _).trans_le (hj 1)))
    linarith [abs_nonneg (x 0)]
  have hx1_eq : x 1 = -x 0 := by linarith
  have hx0_abs : |x 0| ≤ (0.25 : ℝ) * nrm2 := by
    have h0 := hx_eq 0; simp only [Fin.sum_univ_two, hx1_eq, mul_neg] at h0
    have hu_nrm : |u_plus * nrm2| ≤ (0.16 : ℝ) * nrm2 := by
      rw [abs_mul, abs_of_pos hu_plus_pos, abs_of_pos hnrm_pos]
      exact mul_le_mul_of_nonneg_right hu_plus_bounds.2.le hnrm_pos.le
    have hx0_le : |x 0| ≤ |u_plus * nrm2| + (0.02 : ℝ) * |x 0| +
        ((0.01 : ℝ) * nrm2 + (0.01 : ℝ) * |x 0|) := by
      conv_lhs => rw [h0, abs_neg]
      exact (abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add le_rfl (hA_i 0)))
        ((abs_add_le _ _).trans (add_le_add (hH_nrm 0) (hB_i 0))))
    linarith
  have hx_sum_eq := congrArg₂ (· + ·) (hx_eq 0) (hx_eq 1)
  rw [hx_sum] at hx_sum_eq; simp only [Fin.sum_univ_two, hx1_eq, mul_neg] at hx_sum_eq
  have hH_sum := (abs_add_le _ _).trans (add_le_add (hH_nrm 0) (hH_nrm 1))
  have hremA := (abs_add_le _ _).trans (add_le_add
    ((hA_i 0).trans (mul_le_mul_of_nonneg_left hx0_abs (by norm_num)))
    ((hA_i 1).trans (mul_le_mul_of_nonneg_left hx0_abs (by norm_num))))
  have hremB := (abs_add_le _ _).trans (add_le_add
    ((hB_i 0).trans (mul_le_mul_of_nonneg_left hx0_abs (by norm_num)))
    ((hB_i 1).trans (mul_le_mul_of_nonneg_left hx0_abs (by norm_num))))
  rw [abs_le] at hH_sum hremA hremB
  nlinarith [hu_plus_bounds.1]

private lemma gl2_step1_not_all_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {Vh : Submodule ℝ (Lp ℝ 2 μ)} [FiniteDimensional ℝ Vh]
    (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ)
    (H : ℝ → ℝ) (hH : ∀ v : Vh, MemLp (fun x ↦ H ((v : Lp ℝ 2 μ) x)) (∞ : ℝ≥0∞) μ)
    (oneDG : Vh) (h_one_ne : oneDG ≠ 0)
    (hL_one : dgDiscreteOp G oneDG = -oneDG)
    (hG_one : ∀ v : Vh, G v oneDG = -⟪(v : Lp ℝ 2 μ), (oneDG : Lp ℝ 2 μ)⟫_ℝ)
    (hH_const : ∀ c : ℝ, (fun x ↦ H (((c • oneDG : Vh) : Lp ℝ 2 μ) x)) =ᵐ[μ] fun _ ↦ H c)
    (u_plus U_plus : ℝ)
    (hu_plus_bounds : (0.15 : ℝ) < u_plus ∧ u_plus < (0.16 : ℝ))
    (hU_plus_bounds : (31 : ℝ) < U_plus ∧ U_plus < (32 : ℝ))
    (h_H_bound : ∀ c ∈ Set.Icc (0.1 : ℝ) (0.2 : ℝ), |H c| ≤ (0.0003 : ℝ))
    {u_n U_nh : Vh} (hu_curr_0 : u_n = u_plus • oneDG) (hU_curr_0 : U_nh = U_plus • oneDG)
    {uStar : Fin 2 → Vh} {c_out : Fin 2 → ℝ}
    (hc_out_eq : ∀ i, uStar i = c_out i • oneDG)
    (hc_out_in : ∀ i, c_out i ∈ Set.Icc (0.1 : ℝ) (0.2 : ℝ))
    {corr : LEQRKDGStageStep Vh 2}
    (hcorr : IsLEQRKDGStep gaussLegendreTwoTableau G (0.01 : ℝ) (fun i ↦ hH (uStar i))
      u_n U_nh corr) :
    ¬ (corr.ξ 0 = 0 ∧ corr.ξ 1 = 0) := by
  rintro ⟨hξ0, hξ1⟩
  have hU_plus_nn : 0 ≤ U_plus := by linarith [hU_plus_bounds.1]
  obtain ⟨_, _, _, _, hstage_a, hstage_b, hl_def, hu_tilde_def, hU_tilde_def⟩ := hcorr
  have hstage0 := hstage_a 0 oneDG
  have hut0 : corr.uTilde 0 = u_plus • oneDG := by
    rw [hu_tilde_def 0, hu_curr_0, Fin.sum_univ_two, hξ0, hξ1, smul_zero,
      smul_zero, add_zero, smul_zero, add_zero]
  have hqt0 : corr.qTilde 0 = -(u_plus • oneDG) := by
    have h1 : corr.qTilde 0 = dgDiscreteOp G (corr.uTilde 0) :=
      (eq_dgDiscreteOp_iff G).mpr (hstage_b 0)
    rw [h1, hut0, map_smul, hL_one, smul_neg]
  have hU0 : corr.auxTilde 0 = ((U_plus • oneDG : Vh) : Lp ℝ 2 μ) := by
    have hl0 : corr.l 0 = 0 := by
      rw [hl_def 0, hξ0, Submodule.coe_zero, map_zero, smul_zero]
    have hl1 : corr.l 1 = 0 := by
      rw [hl_def 1, hξ1, Submodule.coe_zero, map_zero, smul_zero]
    rw [hU_tilde_def 0, hU_curr_0, Fin.sum_univ_two, hl0, hl1, smul_zero,
      smul_zero, add_zero, smul_zero, add_zero]
  have hH_ae : (fun x ↦ H ((uStar 0 : Lp ℝ 2 μ) x)) =ᵐ[μ] fun _ ↦ H (c_out 0) := by
    rw [hc_out_eq 0]; exact hH_const (c_out 0)
  have h_inner_H :
      ⟪lpSmulTop (hH (uStar 0)) (corr.auxTilde 0), (oneDG : Lp ℝ 2 μ)⟫_ℝ =
        (H (c_out 0) * U_plus) * ‖(oneDG : Lp ℝ 2 μ)‖ ^ 2 := by
    rw [hU0, lpSmulTop_ae_const_left_pc _ hH_ae, SetLike.val_smul, real_inner_smul_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, mul_assoc]
  have h_G_qt : -G (corr.qTilde 0) oneDG = -(u_plus * ‖(oneDG : Lp ℝ 2 μ)‖ ^ 2) := by
    rw [hqt0, map_neg, LinearMap.neg_apply, neg_neg, hG_one (u_plus • oneDG),
      SetLike.val_smul, real_inner_smul_left, real_inner_self_eq_norm_sq]
  rw [hξ0, Submodule.coe_zero, inner_zero_left, h_G_qt, h_inner_H] at hstage0
  have hnorm_pos : 0 < ‖(oneDG : Lp ℝ 2 μ)‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ h_one_ne (Subtype.ext h0))
  have hcoef : u_plus + H (c_out 0) * U_plus = 0 := by
    have h0 : (u_plus + H (c_out 0) * U_plus) * ‖(oneDG : Lp ℝ 2 μ)‖ ^ 2 = 0 := by linarith
    exact (mul_eq_zero.mp h0).resolve_right hnorm_pos.ne'
  have hbd : |H (c_out 0) * U_plus| ≤ (0.0003 : ℝ) * 32 := by
    rw [abs_mul, abs_of_nonneg hU_plus_nn]
    exact mul_le_mul (h_H_bound _ (hc_out_in 0)) hU_plus_bounds.2.le hU_plus_nn (by norm_num)
  rw [abs_le] at hbd; linarith [hu_plus_bounds.1]

private theorem gl2_step1_nontrivial_abstract {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {Vh : Submodule ℝ (Lp ℝ 2 μ)} [FiniteDimensional ℝ Vh]
    (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (hG_symm : ∀ w v : Vh, G w v = G v w)
    (H : ℝ → ℝ) (hH : ∀ v : Vh, MemLp (fun x ↦ H ((v : Lp ℝ 2 μ) x)) (∞ : ℝ≥0∞) μ)
    (oneDG : Vh) (h_one_ne : oneDG ≠ 0)
    (hG_one : ∀ v : Vh, G v oneDG = -⟪(v : Lp ℝ 2 μ), (oneDG : Lp ℝ 2 μ)⟫_ℝ)
    (hH_const : ∀ c : ℝ, (fun x ↦ H (((c • oneDG : Vh) : Lp ℝ 2 μ) x)) =ᵐ[μ] fun _ ↦ H c)
    (u_plus U_plus : ℝ)
    (hu_plus_bounds : (0.15 : ℝ) < u_plus ∧ u_plus < (0.16 : ℝ))
    (hU_plus_bounds : (31 : ℝ) < U_plus ∧ U_plus < (32 : ℝ))
    (h_H_bound : ∀ c ∈ Set.Icc (0.1 : ℝ) (0.2 : ℝ), |H c| ≤ (0.0003 : ℝ))
    (st0 : LEQRKDGPCHistory Vh 2) (hst0_idx : st0.stepIdx = 0)
    (hu_curr_0 : st0.uCurr = u_plus • oneDG)
    (hU_curr_0 : st0.auxCurr = U_plus • oneDG)
    (hq_curr_0 : st0.qCurr = dgDiscreteOp G st0.uCurr) :
    let st1 := leqrkDGPCEvolveStep gaussLegendreTwoTableau
      gaussLegendreTwoTableau_isAlgebraicallyStable gaussLegendreTwoTableau_weights_pos
      G hG_symm (by norm_num : (0 : ℝ) < 0.01) H hH 10 1e-10 st0
    st1.uCurr ≠ st0.uCurr ∧
      discreteEnergy st1.qCurr st1.auxCurr < discreteEnergy st0.qCurr st0.auxCurr := by
  intro st1
  let : CompleteSpace Vh := FiniteDimensional.completeSpace ℝ Vh
  have hL_one : dgDiscreteOp G oneDG = -oneDG := by
    refine ((eq_dgDiscreteOp_iff G).mpr fun φ ↦ ?_).symm
    rw [hG_symm, hG_one φ, Submodule.coe_neg, inner_neg_left, real_inner_comm]
  have hL2_one : dgDiscreteOp G (dgDiscreteOp G oneDG) = oneDG := by
    rw [hL_one, map_neg, hL_one, neg_neg]
  have hU_plus_nn : 0 ≤ U_plus := by linarith [hU_plus_bounds.1]
  obtain ⟨step1, hstep1_eq, hstep1⟩ :
      ∃ s1 : LEQRKDGPCStepIterate Vh 2,
        leqrkDGPCStep gaussLegendreTwoTableau
          gaussLegendreTwoTableau_isAlgebraicallyStable gaussLegendreTwoTableau_weights_pos
          G hG_symm (by norm_num : (0 : ℝ) < 0.01) H hH 10 1e-10 st0.uCurr st0.auxCurr
          (prepareStageExtrapZero st0.uCurr) (prepareStageExtrapZero st0.auxCurr) = s1 ∧
        IsLEQRKDGPCStep gaussLegendreTwoTableau
          G (0.01 : ℝ) H hH 10 1e-10 st0.uCurr st0.auxCurr
          (prepareStageExtrapZero st0.uCurr) (prepareStageExtrapZero st0.auxCurr) s1 :=
    ⟨_, rfl, isLEQRKDGPCStep_leqrkDGPCStep gaussLegendreTwoTableau
      gaussLegendreTwoTableau_isAlgebraicallyStable gaussLegendreTwoTableau_weights_pos
      G hG_symm (by norm_num : (0 : ℝ) < 0.01) H hH 10 1e-10 st0.uCurr st0.auxCurr
      (prepareStageExtrapZero st0.uCurr) (prepareStageExtrapZero st0.auxCurr)⟩
  have hst1 : st1.uCurr = step1.corr.uNext ∧
      st1.qCurr = step1.corr.qNext ∧ st1.auxCurr = step1.corr.auxNext := by
    have hev := leqrkDGPCEvolveStep_of_stepIdx_zero gaussLegendreTwoTableau
      gaussLegendreTwoTableau_isAlgebraicallyStable gaussLegendreTwoTableau_weights_pos
      G hG_symm (by norm_num : (0 : ℝ) < 0.01) H hH 10 1e-10 st0 hst0_idx
    dsimp only [st1]
    rw [hev, hstep1_eq]
    exact ⟨rfl, rfl, rfl⟩
  have hu_star_const : ∃ c_out : Fin 2 → ℝ,
      (∀ i, step1.uStar i = c_out i • oneDG) ∧
      (∀ i, c_out i ∈ Set.Icc (0.1 : ℝ) (0.2 : ℝ)) := by
    have hinit_u : prepareStageExtrapZero (s := 2) st0.uCurr = fun _ ↦ u_plus • oneDG := by
      ext1 i; rw [prepareStageExtrapZero_apply, hu_curr_0]
    have hinit_U : prepareStageExtrapZero (s := 2) st0.auxCurr = fun _ ↦ U_plus • oneDG := by
      ext1 i; rw [prepareStageExtrapZero_apply, hU_curr_0]
    obtain ⟨c_out, hc_eq, hc_in⟩ := gl2_predictLoop_const_of_abstract G hG_symm H hH oneDG hL2_one
      hH_const u_plus U_plus hu_plus_bounds hU_plus_bounds h_H_bound st0.uCurr st0.auxCurr
      hu_curr_0 hU_curr_0 10 (fun _ ↦ u_plus) (fun _ ↦ U_plus)
      (fun _ ↦ ⟨by linarith [hu_plus_bounds.1], by linarith [hu_plus_bounds.2]⟩)
      (fun _ ↦ by rw [abs_of_nonneg hU_plus_nn]; linarith [hU_plus_bounds.2])
    refine ⟨c_out, fun i ↦ ?_, hc_in⟩
    have hloop_eq := eq_leqrkDGPCPredictLoop_of_isLEQRKDGPCPredictResult gaussLegendreTwoTableau
      gaussLegendreTwoTableau_isAlgebraicallyStable gaussLegendreTwoTableau_weights_pos
      G hG_symm (by norm_num : (0 : ℝ) < 0.01) H hH hstep1.1
    rw [hloop_eq, hinit_u, hinit_U]; exact hc_eq i
  obtain ⟨c_out, hc_out_eq, hc_out_in⟩ := hu_star_const
  have hnot_all_zero : ¬ (step1.corr.ξ 0 = 0 ∧ step1.corr.ξ 1 = 0) :=
    gl2_step1_not_all_zero G H hH oneDG h_one_ne hL_one hG_one hH_const u_plus U_plus
      hu_plus_bounds hU_plus_bounds h_H_bound hu_curr_0 hU_curr_0 hc_out_eq hc_out_in hstep1.2.1
  obtain ⟨hu_next, _, _, _, hstage_a, hstage_b, hl_def, hu_tilde_def, hU_tilde_def⟩ := hstep1.2.1
  have hE_drop : discreteEnergy st1.qCurr st1.auxCurr < discreteEnergy st0.qCurr st0.auxCurr := by
    rw [hst1.2.1, hst1.2.2]
    have hstab := (discreteEnergy_le_of_isLEQRKDGPCStep
      gaussLegendreTwoTableau_isAlgebraicallyStable hG_symm (by norm_num : (0 : ℝ) ≤ 0.01)
      hq_curr_0 hstep1).1
    have hξ_sum_pos : 0 < ∑ i : Fin 2, gaussLegendreTwoTableau.weights i *
        ‖(step1.corr.ξ i : Lp ℝ 2 μ)‖ ^ 2 := by
      rw [Fin.sum_univ_two]
      have hne : step1.corr.ξ 0 ≠ 0 ∨ step1.corr.ξ 1 ≠ 0 := by tauto
      rcases hne with h0 | h1
      · have hp : 0 < ‖(step1.corr.ξ 0 : Lp ℝ 2 μ)‖ ^ 2 :=
          sq_pos_of_pos (norm_pos_iff.mpr fun hc ↦ h0 (Subtype.ext hc))
        exact add_pos_of_pos_of_nonneg
          (mul_pos (gaussLegendreTwoTableau_weights_pos 0) hp)
          (mul_nonneg (gaussLegendreTwoTableau_weights_pos 1).le (sq_nonneg _))
      · have hp : 0 < ‖(step1.corr.ξ 1 : Lp ℝ 2 μ)‖ ^ 2 :=
          sq_pos_of_pos (norm_pos_iff.mpr fun hc ↦ h1 (Subtype.ext hc))
        exact add_pos_of_nonneg_of_pos
          (mul_nonneg (gaussLegendreTwoTableau_weights_pos 0).le (sq_nonneg _))
          (mul_pos (gaussLegendreTwoTableau_weights_pos 1) hp)
    have hmul_pos : 0 < (0.01 : ℝ) * ∑ i : Fin 2, gaussLegendreTwoTableau.weights i *
        ‖(step1.corr.ξ i : Lp ℝ 2 μ)‖ ^ 2 := mul_pos (by norm_num) hξ_sum_pos
    linarith
  have hu1_ne : st1.uCurr ≠ st0.uCurr := by
    rw [hst1.1]
    intro heq
    have h1 := hu_next
    rw [heq] at h1
    have hsm0 : (0.01 : ℝ) • ∑ i : Fin 2, gaussLegendreTwoTableau.weights i • step1.corr.ξ i = 0 :=
      add_left_cancel (h1.symm.trans (add_zero st0.uCurr).symm)
    have hsum0 : ∑ i : Fin 2, gaussLegendreTwoTableau.weights i • step1.corr.ξ i = 0 :=
      (smul_eq_zero.mp hsm0).resolve_left (by norm_num)
    let x : Fin 2 → ℝ := fun i ↦ ⟪(step1.corr.ξ i : Lp ℝ 2 μ), (oneDG : Lp ℝ 2 μ)⟫_ℝ
    let nrm2 : ℝ := ‖(oneDG : Lp ℝ 2 μ)‖ ^ 2
    have hnrm_pos : 0 < nrm2 :=
      sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ h_one_ne (Subtype.ext h0))
    have hx_sum : x 0 + x 1 = 0 := by
      have hw0 : gaussLegendreTwoTableau.weights 0 = 1 / 2 := by simp
      have hw1 : gaussLegendreTwoTableau.weights 1 = 1 / 2 := by simp
      have h0d := congrArg (fun v : Vh ↦ ⟪(v : Lp ℝ 2 μ), (oneDG : Lp ℝ 2 μ)⟫_ℝ) hsum0
      rw [Fin.sum_univ_two, Submodule.coe_add, SetLike.val_smul, SetLike.val_smul,
        Submodule.coe_zero, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        inner_zero_left, hw0, hw1] at h0d
      dsimp only [x]; linarith
    have hx_eq : ∀ i : Fin 2,
        x i = -(u_plus * nrm2 +
          (0.01 : ℝ) * ∑ j : Fin 2, gaussLegendreTwoTableau.matrix i j * x j +
          (H (c_out i) * U_plus * nrm2 +
            (0.01 : ℝ) * ∑ j : Fin 2, gaussLegendreTwoTableau.matrix i j *
              ((1 / 2 : ℝ) * (H (c_out i) * (H (c_out j) * x j))))) := by
      intro i
      have hstage := hstage_a i oneDG
      have hGq : G (step1.corr.qTilde i) oneDG =
          u_plus * nrm2 + (0.01 : ℝ) * ∑ j : Fin 2, gaussLegendreTwoTableau.matrix i j * x j := by
        have hqt_inner := hstage_b i oneDG
        rw [hG_one (step1.corr.qTilde i), hqt_inner, hG_one (step1.corr.uTilde i),
          hu_tilde_def i, hu_curr_0, Submodule.coe_add, SetLike.val_smul,
          SetLike.val_smul, Submodule.coe_sum, inner_add_left, real_inner_smul_left,
          real_inner_smul_left, sum_inner, real_inner_self_eq_norm_sq]
        simp_rw [SetLike.val_smul, real_inner_smul_left]; dsimp only [x, nrm2]; ring
      have hH_ae : ∀ k : Fin 2,
          (fun z ↦ H ((step1.uStar k : Lp ℝ 2 μ) z)) =ᵐ[μ] fun _ ↦ H (c_out k) := fun k ↦ by
        rw [hc_out_eq k]; exact hH_const (c_out k)
      have hl_inner : ∀ j : Fin 2,
          ⟪lpSmulTop (hH (step1.uStar i)) (step1.corr.l j), (oneDG : Lp ℝ 2 μ)⟫_ℝ =
            (1 / 2 : ℝ) * (H (c_out i) * (H (c_out j) * x j)) := fun j ↦ by
        rw [hl_def j, lpSmulTop_ae_const_left_pc _ (hH_ae i),
          lpSmulTop_ae_const_left_pc _ (hH_ae j), real_inner_smul_left, real_inner_smul_left,
          real_inner_smul_left]; dsimp only [x]; ring
      have hHU : ⟪lpSmulTop (hH (step1.uStar i)) (step1.corr.auxTilde i), (oneDG : Lp ℝ 2 μ)⟫_ℝ =
          H (c_out i) * U_plus * nrm2 +
            (0.01 : ℝ) * ∑ j : Fin 2, gaussLegendreTwoTableau.matrix i j *
              ((1 / 2 : ℝ) * (H (c_out i) * (H (c_out j) * x j))) := by
        rw [hU_tilde_def i, hU_curr_0, SetLike.val_smul, map_add, map_smul, map_smul, map_sum,
          inner_add_left, real_inner_smul_left, real_inner_smul_left, sum_inner,
          lpSmulTop_ae_const_left_pc _ (hH_ae i) (oneDG : Lp ℝ 2 μ),
          real_inner_smul_left, real_inner_self_eq_norm_sq]
        simp_rw [map_smul, real_inner_smul_left, hl_inner]; dsimp only [nrm2]; ring
      change x i = -G (step1.corr.qTilde i) oneDG -
        ⟪lpSmulTop (hH (step1.uStar i)) (step1.corr.auxTilde i), (oneDG : Lp ℝ 2 μ)⟫_ℝ at hstage
      rw [hGq, hHU] at hstage; linarith
    exact gl2_scalar_proj_contradiction hnrm_pos hu_plus_bounds hU_plus_bounds hc_out_in
      h_H_bound hx_sum hx_eq
  exact ⟨hu1_ne, hE_drop⟩

private theorem swiftHohenberg_multiStep_nonvacuity_of_mesh {d : ℕ} [NeZero d]
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) :
    let Vh := dgSubmodule hmesh 1; let G := dgBilinearFormNeumann hmesh 1 1
    let Phi := swiftHohenbergPotential 0.025 0; let H := ieqAuxFactor Phi 1000
    let hPhi : ContDiff ℝ 1 Phi := contDiff_swiftHohenbergPotential 0.025 0
    let hpos : ∀ w : ℝ, 0 < Phi w + 1000 := swiftHohenbergPotential_add_pos (by norm_num)
      (by norm_num) (by linarith [swiftHohenberg_benchmark_params_bound.1])
    let hH : ∀ v : Vh, MemLp (fun x ↦ H ((v : Lp ℝ 2 (volume.restrict Ω)) x))
        (∞ : ℝ≥0∞) (volume.restrict Ω) :=
      fun v ↦ memLp_top_ieqAuxFactor_dgSubmodule hmesh 1 hPhi hpos v
    let u_plus := swiftHohenbergWellPlus 0.025 0
    let u₀ : Lp ℝ 2 (volume.restrict Ω) := dgConst hmesh 1 u_plus
    let U₀ : Lp ℝ 2 (volume.restrict Ω) := dgConst hmesh 1 (Real.sqrt (Phi u_plus + 1000))
    let trajGL := leqrkDGPCEvolve gaussLegendreTwoTableau
      gaussLegendreTwoTableau_isAlgebraicallyStable gaussLegendreTwoTableau_weights_pos
      G (dgBilinearFormNeumann_symm hmesh 1 1) (by norm_num : (0 : ℝ) < 0.01) H hH 10 1e-10 u₀ U₀
    let trajQZ := leqrkDGPCEvolve qinZhangTableau qinZhangTableau_isAlgebraicallyStable
      qinZhangTableau_weights_pos G (dgBilinearFormNeumann_symm hmesh 1 1)
      (by norm_num : (0 : ℝ) < 0.01) H hH 10 1e-10 u₀ U₀
    let trajCR := leqrkDGPCEvolve crouzeixTableau crouzeixTableau_isAlgebraicallyStable
      crouzeixTableau_weights_pos G (dgBilinearFormNeumann_symm hmesh 1 1)
      (by norm_num : (0 : ℝ) < 0.01) H hH 10 1e-10 u₀ U₀
    (trajGL 0).uCurr ≠ 0 ∧ (trajGL 1).uCurr ≠ (trajGL 0).uCurr ∧
      discreteEnergy (trajGL 1).qCurr (trajGL 1).auxCurr <
        discreteEnergy (trajGL 0).qCurr (trajGL 0).auxCurr ∧
      Antitone (fun n ↦ discreteEnergy (trajGL n).qCurr (trajGL n).auxCurr) ∧
      Antitone (fun n ↦ discreteEnergy (trajQZ n).qCurr (trajQZ n).auxCurr) ∧
      Antitone (fun n ↦ discreteEnergy (trajCR n).qCurr (trajCR n).auxCurr) := by
  intro Vh G Phi H hPhi hpos hH u_plus u₀ U₀ trajGL trajQZ trajCR
  have hantiGL := discreteEnergy_leqrkDGPCEvolve_antitone gaussLegendreTwoTableau
    gaussLegendreTwoTableau_isAlgebraicallyStable gaussLegendreTwoTableau_weights_pos
    G (dgBilinearFormNeumann_symm hmesh 1 1) (by norm_num : (0 : ℝ) < 0.01) H hH 10 1e-10 u₀ U₀
  have hantiQZ := discreteEnergy_leqrkDGPCEvolve_antitone qinZhangTableau
    qinZhangTableau_isAlgebraicallyStable qinZhangTableau_weights_pos
    G (dgBilinearFormNeumann_symm hmesh 1 1) (by norm_num : (0 : ℝ) < 0.01) H hH 10 1e-10 u₀ U₀
  have hantiCR := discreteEnergy_leqrkDGPCEvolve_antitone crouzeixTableau
    crouzeixTableau_isAlgebraicallyStable crouzeixTableau_weights_pos
    G (dgBilinearFormNeumann_symm hmesh 1 1) (by norm_num : (0 : ℝ) < 0.01) H hH 10 1e-10 u₀ U₀
  let : CompleteSpace Vh := FiniteDimensional.completeSpace ℝ Vh
  have h_smul_one : ∀ c : ℝ, dgConst hmesh 1 c = c • dgConst hmesh 1 1 := fun c ↦
    (dgCellPolyEquiv hmesh 1).injective (by ext T x; simp [map_smul, dgCellPoly_dgConst])
  have hG_one : ∀ v : Vh, G v (dgConst hmesh 1 1) =
      -⟪(v : Lp ℝ 2 (volume.restrict Ω)), (dgConst hmesh 1 1 : Lp ℝ 2 (volume.restrict Ω))⟫_ℝ :=
    fun v ↦ by
      rw [dgBilinearFormNeumann_symm, dgBilinearFormNeumann_one_const_pc hmesh 1 1 v,
        real_inner_comm]; ring
  have hH_const : ∀ c : ℝ, (fun x ↦ H (((c • dgConst hmesh 1 1 : Vh) :
      Lp ℝ 2 (volume.restrict Ω)) x)) =ᵐ[volume.restrict Ω] fun _ ↦ H c := fun c ↦ by
    rw [← h_smul_one c]; exact (ae_eq_dgConst hmesh 1 c).mono fun _ hx ↦ congrArg H hx
  have hu_curr_0 : (trajGL 0).uCurr = u_plus • dgConst hmesh 1 1 := by
    change Vh.orthogonalProjectionOnto u₀ = _
    dsimp only [u₀]; rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, h_smul_one]
  have hU_curr_0 : (trajGL 0).auxCurr = Real.sqrt (Phi u_plus + 1000) • dgConst hmesh 1 1 := by
    change Vh.orthogonalProjectionOnto U₀ = _
    dsimp only [U₀]; rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, h_smul_one]
  have hu_plus_pos : 0 < u_plus := by
    dsimp only [u_plus]; linarith [swiftHohenberg_benchmark_wellPlus_bounds.1]
  have hu₀_ne : (trajGL 0).uCurr ≠ 0 := by
    rw [hu_curr_0, ← h_smul_one]; exact dgConst_ne_zero hmesh 1 hu_plus_pos.ne'
  obtain ⟨hu1_ne, hE_drop⟩ := gl2_step1_nontrivial_abstract G (dgBilinearFormNeumann_symm hmesh 1 1)
    H hH (dgConst hmesh 1 1) (dgConst_ne_zero hmesh 1 one_ne_zero) hG_one hH_const
    u_plus (Real.sqrt (Phi u_plus + 1000))
    ⟨swiftHohenberg_benchmark_wellPlus_bounds.1, swiftHohenberg_benchmark_wellPlus_bounds.2.1⟩
    swiftHohenberg_benchmark_wellPlus_bounds.2.2
    (fun _ hc ↦ swiftHohenberg_benchmark_abs_ieqAuxFactor_le hc) (trajGL 0) rfl hu_curr_0 hU_curr_0
    (leqrkDGPCEvolve_qCurr_eq gaussLegendreTwoTableau
      gaussLegendreTwoTableau_isAlgebraicallyStable gaussLegendreTwoTableau_weights_pos
      G (dgBilinearFormNeumann_symm hmesh 1 1) (by norm_num : (0 : ℝ) < 0.01) H hH 10 1e-10 u₀ U₀ 0)
  exact ⟨hu₀_ne, hu1_ne, hE_drop, hantiGL, hantiQZ, hantiCR⟩

/-- **Joint intended-domain non-vacuity witness**: on the concrete 2D conforming triangulation
`uniformTriMesh 2` with piecewise affine polynomials (`k = 1`), Neumann penalty-free DG bilinear
form (`a = 1`, `θ = 0`), Swift–Hohenberg double-well potential $\Phi(u) = -\frac{0.025}{2}u^2 +
\frac{1}{4}u^4$ ($C_0 = 1000$), step size $\tau = 0.01$, and all three benchmark algebraically
stable Runge–Kutta tableaus (`gaussLegendreTwoTableau`, `qinZhangTableau`, `crouzeixTableau`),
starting at the nontrivial double-well minimum $u_0 = u_+ = \mathrm{swiftHohenbergWellPlus}\;
0.025\; 0$ (`u_h^0 ≠ 0`) generates a well-posed multi-step LEQRK-DG-PC evolution whose step-1
state strictly advances (`u_h^1 ≠ u_h^0`) with strictly positive energy dissipation
(`E_h^1 < E_h^0`), and whose modified discrete energy is non-increasing along all `n ∈ ℕ`. -/
theorem swiftHohenberg_multiStep_nonvacuity_dgSubmodule :
    let hmesh := FiniteElement.isConformingMesh_uniformTriMesh 2 (by norm_num)
    let Vh := dgSubmodule hmesh 1; let G := dgBilinearFormNeumann hmesh 1 1
    let Phi := swiftHohenbergPotential 0.025 0; let H := ieqAuxFactor Phi 1000
    let hPhi : ContDiff ℝ 1 Phi := contDiff_swiftHohenbergPotential 0.025 0
    let hpos : ∀ w : ℝ, 0 < Phi w + 1000 := swiftHohenbergPotential_add_pos (by norm_num)
      (by norm_num) (by linarith [swiftHohenberg_benchmark_params_bound.1])
    let hH : ∀ v : Vh, MemLp (fun x ↦
          H ((v : Lp ℝ 2 (volume.restrict FiniteElement.TaylorHood.unitSquareOpen)) x))
        (∞ : ℝ≥0∞) (volume.restrict FiniteElement.TaylorHood.unitSquareOpen) :=
      fun v ↦ memLp_top_ieqAuxFactor_dgSubmodule hmesh 1 hPhi hpos v
    let u_plus := swiftHohenbergWellPlus 0.025 0
    let u₀ : Lp ℝ 2 (volume.restrict FiniteElement.TaylorHood.unitSquareOpen) :=
      dgConst hmesh 1 u_plus
    let U₀ : Lp ℝ 2 (volume.restrict FiniteElement.TaylorHood.unitSquareOpen) :=
      dgConst hmesh 1 (Real.sqrt (Phi u_plus + 1000))
    let trajGL := leqrkDGPCEvolve gaussLegendreTwoTableau
      gaussLegendreTwoTableau_isAlgebraicallyStable gaussLegendreTwoTableau_weights_pos
      G (dgBilinearFormNeumann_symm hmesh 1 1) (by norm_num : (0 : ℝ) < 0.01) H hH 10 1e-10 u₀ U₀
    let trajQZ := leqrkDGPCEvolve qinZhangTableau qinZhangTableau_isAlgebraicallyStable
      qinZhangTableau_weights_pos G (dgBilinearFormNeumann_symm hmesh 1 1)
      (by norm_num : (0 : ℝ) < 0.01) H hH 10 1e-10 u₀ U₀
    let trajCR := leqrkDGPCEvolve crouzeixTableau crouzeixTableau_isAlgebraicallyStable
      crouzeixTableau_weights_pos G (dgBilinearFormNeumann_symm hmesh 1 1)
      (by norm_num : (0 : ℝ) < 0.01) H hH 10 1e-10 u₀ U₀
    (trajGL 0).uCurr ≠ 0 ∧ (trajGL 1).uCurr ≠ (trajGL 0).uCurr ∧
      discreteEnergy (trajGL 1).qCurr (trajGL 1).auxCurr <
        discreteEnergy (trajGL 0).qCurr (trajGL 0).auxCurr ∧
      Antitone (fun n ↦ discreteEnergy (trajGL n).qCurr (trajGL n).auxCurr) ∧
      Antitone (fun n ↦ discreteEnergy (trajQZ n).qCurr (trajQZ n).auxCurr) ∧
      Antitone (fun n ↦ discreteEnergy (trajCR n).qCurr (trajCR n).auxCurr) :=
  swiftHohenberg_multiStep_nonvacuity_of_mesh
    (FiniteElement.isConformingMesh_uniformTriMesh 2 (by norm_num))

end DiscreteMultiStepNonVacuity

end Papers.arxiv_2101_00152

end
