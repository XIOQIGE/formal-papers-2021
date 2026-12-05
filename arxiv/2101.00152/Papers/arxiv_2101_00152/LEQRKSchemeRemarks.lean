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

public import Papers.arxiv_2101_00152.LEQRKScheme

import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Remarks and Source-Discrepancy Counterexamples for LEQRK-DG

This module formalizes Remarks 3.1, 3.2, and 3.4 and intended-domain counterexamples for four
compiled-source discrepancies under standard Lean axioms for Hailiang Liu and Peimeng Yin,
*Energy stable Runge-Kutta discontinuous Galerkin schemes for fourth order gradient flows*
(`arXiv:2101.00152v1`).

## Main declarations

* `Papers.arxiv_2101_00152.zeroWeightAlgebraicallyStableTableau`,
  `Papers.arxiv_2101_00152.zeroWeightAlgebraicallyStableTableau_nonunique_homogeneous_step`,
  `Papers.arxiv_2101_00152.zeroWeightAlgebraicallyStableTableau_no_step_at_wellPlus`:
  2-stage consistent, 2nd-order, diagonally implicit, symplectic (hence algebraically stable)
  tableau with $b_1 = 0$ exhibiting both non-uniqueness and non-existence on `uniformTriMesh 2`
  with $a = 1$ (Neumann), $k = 1$, and Swift–Hohenberg potential $\Phi$ ($C_0 = 1000$).
* `Papers.arxiv_2101_00152.norm_sq_gradient_ieqInitAux`,
  `Papers.arxiv_2101_00152.setIntegral_norm_sq_gradient_ieqInitAux_eq_sum_mesh`,
  `Papers.arxiv_2101_00152.ieqInitAux_h1Seminorm_sq_ne_unscaled_mesh_sum`,
  `Papers.arxiv_2101_00152.norm_sq_gradient_ieqInitAux_lt_of_lt`,
  `Papers.arxiv_2101_00152.setIntegral_norm_sq_gradient_ieqInitAux_lt_of_lt`: exact pointwise
  and mesh-sum $H^1$ seminorm identities for $U_0 = \sqrt{\Phi(u_0) + C_0}$ carrying the chain-rule
  factor $1/4$, intended-domain counterexample to the unscaled Remark 3.1 display, and strict
  shift-parameter monotonicity in $C_0$.
* `Papers.arxiv_2101_00152.isLEQRKDGStage_iff_closedLinearSystem`,
  `Papers.arxiv_2101_00152.closedLinearSystem_diag_of_stage_indep`,
  `Papers.arxiv_2101_00152.gaussLegendreTwo_leqrkDGStep_not_diag_closedSystem`: exact closed
  linear stage system with cross-stage multiplier $H(u_{ih}^{n,*}) H(u_{jh}^{n,*})$, collapse
  to $H(u_{ih}^{n,*})^2$ for stage-independent predictions, and 2-stage Gauss–Legendre
  counterexample to the diagonal-squared coefficient printed in Remark 3.2.
* `Papers.arxiv_2101_00152.isLEQRKDGStep_backwardEuler_iff`,
  `Papers.arxiv_2101_00152.isLEQRKDGStep_implicitMidpoint_iff`: exact single-stage reductions
  to the first-order and second-order IEQ-DG schemes.
* `Papers.arxiv_2101_00152.swiftHohenberg_critical_shift_vanishes`: counterexample at the
  equality threshold $C_0 = b = -\min \Phi$.

## Source correspondence

In `LEQRK-DG-PC.tex` (`arXiv:2101.00152v1`):

* Section 3.1, Remark 3.1: `norm_sq_gradient_ieqInitAux`,
  `setIntegral_norm_sq_gradient_ieqInitAux_eq_sum_mesh`,
  `ieqInitAux_h1Seminorm_sq_ne_unscaled_mesh_sum`, `norm_sq_gradient_ieqInitAux_lt_of_lt`,
  `setIntegral_norm_sq_gradient_ieqInitAux_lt_of_lt`.
* Section 3.1, Remark 3.2: `isLEQRKDGStage_iff_closedLinearSystem`,
  `closedLinearSystem_diag_of_stage_indep`.
* Section 3.1, Remark 3.4: `isLEQRKDGStep_backwardEuler_iff`,
  `isLEQRKDGStep_implicitMidpoint_iff`.

## Formalization Notes

* **Theorem 3.1 unique solvability (`b_i \ge 0` vs `b_i > 0`)**: in `LEQRK-DG-PC.tex` lines
  451--454 and 561--569 (`arXiv:2101.00152v1`), algebraic stability `(3.8)`--`(3.9)` (`b_i \ge
  0` and
  `M` positive semidefinite) is used to deduce unique solvability of Scheme 3.1 by concluding
  `\xi_{ih} = 0` from `\sum_{i=1}^s b_i \|\xi_{ih}\|^2 = 0` in the homogeneous energy identity.
  When `b_i = 0` for some stage `i`, `b_i \xi_{ih} = 0` does not force `\xi_{ih} = 0`. Using the
  algebraically stable 2-stage tableau `zeroWeightAlgebraicallyStableTableau` (`A = [[1/2, 0],
  [1, -1]]`, `b = [1, 0]`, `c = [1/2, 0]`) on `uniformTriMesh 2` with `k = 1`, `a = 1`, and
  Swift–Hohenberg potential `C_0 = 1000`,
  `zeroWeightAlgebraicallyStableTableau_nonunique_homogeneous_step` exhibits two distinct
  solutions for homogeneous initial data and
  `zeroWeightAlgebraicallyStableTableau_no_step_at_wellPlus` exhibits non-existence at the
  positive double-well minimum `u_+`.
* **Remark 3.2 closed linear system (`H(u_{ih}^{n,*})^2` vs `H(u_{ih}^{n,*}) H(u_{jh}^{n,*})`)**:
  in `LEQRK-DG-PC.tex` line 617 (`arXiv:2101.00152v1`), substituting `(3.7b)` and `(3.6c)` into
  `(3.6a)` yields `H(u_{ih}^{n,*}) H(u_{jh}^{n,*}) \xi_{jh}` inside the `\sum_j a_{ij}` sum, not
  `H(u_{ih}^{n,*})^2 \xi_{jh}`. The two agree when `u_{ih}^{n,*}` is independent of `i`
  (`closedLinearSystem_diag_of_stage_indep`), whereas for `gaussLegendreTwoTableau` (`a_{01} \ne 0`)
  and `u_star = ![1, 0]` on `uniformTriMesh 2`, the unique step fails the diagonal-squared
  equation printed in Remark 3.2 (`gaussLegendreTwo_leqrkDGStep_not_diag_closedSystem`).
* **Section 4 IEQ shift threshold (`C_0 \ge b` vs `C_0 > b`)**: in `LEQRK-DG-PC.tex` line 916
  (`arXiv:2101.00152v1`), `C_0 \ge b = -\min \Phi` is stated as sufficient, whereas `(3.1)` and
  Remark 3.1 require strict positivity `\Phi(w) + C_0 > 0` everywhere (`C_0 > b`). At the equality
  threshold `C_0 = -swiftHohenbergLowerBound ε g`, `swiftHohenberg_critical_shift_vanishes`
  proves `\Phi(u_+) + C_0 = 0` and `\sqrt{\Phi(u_+) + C_0} = 0`.
* **Remark 3.1 auxiliary $H^1$ seminorm prefactor (`1/4` vs `1`)**: in `LEQRK-DG-PC.tex` line 608
  (`arXiv:2101.00152v1`), differentiating `U_0 = \sqrt{\Phi(u_0) + C_0}` introduces the chain-rule
  factor `1/2`, so `|U_0|_{H^1(\Omega)}^2` carries a factor `1/4` omitted in the printed mesh-sum
  display (`setIntegral_norm_sq_gradient_ieqInitAux_eq_sum_mesh`,
  `ieqInitAux_h1Seminorm_sq_ne_unscaled_mesh_sum`).
-/

@[expose] public section

noncomputable section

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Module Set
open scoped ContDiff ENNReal Gradient Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2101_00152

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

/-! ### 1. Erratum 1 Witness: Zero-Weight Algebraically Stable Tableau on a 2D DG Mesh -/

section Erratum1Counterexample

/-- A consistent, 2nd-order, diagonally implicit, symplectic (hence algebraically stable) 2-stage
Butcher tableau with a zero quadrature weight `b_1 = 0`:
`A = [[1/2, 0], [1, -1]]`, `b = (1, 0)`, `c = (1/2, 0)`. -/
noncomputable def zeroWeightAlgebraicallyStableTableau : ButcherTableau 2 where
  matrix := Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => 1 / 2 | 0, 1 => 0 | 1, 0 => 1 | _, _ => -1
  weights := fun i ↦ match i.1 with | 0 => 1 | _ => 0
  nodes := fun i ↦ match i.1 with | 0 => 1 / 2 | _ => 0

lemma zeroWeightAlgebraicallyStableTableau_def : zeroWeightAlgebraicallyStableTableau =
    ⟨Matrix.of fun i j ↦ match i.1, j.1 with
      | 0, 0 => 1 / 2 | 0, 1 => 0 | 1, 0 => 1 | _, _ => -1,
    fun i ↦ match i.1 with | 0 => 1 | _ => 0,
    fun i ↦ match i.1 with | 0 => 1 / 2 | _ => 0⟩ := rfl

@[simp, grind =] lemma zeroWeightAlgebraicallyStableTableau_matrix_zero_zero :
    zeroWeightAlgebraicallyStableTableau.matrix 0 0 = 1 / 2 := rfl
@[simp, grind =] lemma zeroWeightAlgebraicallyStableTableau_matrix_zero_one :
    zeroWeightAlgebraicallyStableTableau.matrix 0 1 = 0 := rfl
@[simp, grind =] lemma zeroWeightAlgebraicallyStableTableau_matrix_one_zero :
    zeroWeightAlgebraicallyStableTableau.matrix 1 0 = 1 := rfl
@[simp, grind =] lemma zeroWeightAlgebraicallyStableTableau_matrix_one_one :
    zeroWeightAlgebraicallyStableTableau.matrix 1 1 = -1 := rfl
@[simp, grind =] lemma zeroWeightAlgebraicallyStableTableau_weights_zero :
    zeroWeightAlgebraicallyStableTableau.weights 0 = 1 := rfl
@[simp, grind =] lemma zeroWeightAlgebraicallyStableTableau_weights_one :
    zeroWeightAlgebraicallyStableTableau.weights 1 = 0 := rfl
@[simp, grind =] lemma zeroWeightAlgebraicallyStableTableau_nodes_zero :
    zeroWeightAlgebraicallyStableTableau.nodes 0 = 1 / 2 := rfl
@[simp, grind =] lemma zeroWeightAlgebraicallyStableTableau_nodes_one :
    zeroWeightAlgebraicallyStableTableau.nodes 1 = 0 := rfl

theorem zeroWeightAlgebraicallyStableTableau_isNodeConsistent :
    zeroWeightAlgebraicallyStableTableau.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]
  intro i; rw [Fin.sum_univ_two]; fin_cases i <;> simp

theorem zeroWeightAlgebraicallyStableTableau_isOrderTwo :
    zeroWeightAlgebraicallyStableTableau.IsOrderTwo := by
  rw [ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff]
  constructor <;> rw [Fin.sum_univ_two] <;> norm_num

theorem zeroWeightAlgebraicallyStableTableau_isDiagonallyImplicit :
    zeroWeightAlgebraicallyStableTableau.IsDiagonallyImplicit := by
  rw [ButcherTableau.isDiagonallyImplicit_iff]
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

theorem zeroWeightAlgebraicallyStableTableau_isSymplecticTableau :
    zeroWeightAlgebraicallyStableTableau.IsSymplecticTableau := by
  rw [ButcherTableau.isSymplecticTableau_iff_forall]
  intro i j; fin_cases i <;> fin_cases j <;> simp; norm_num

theorem zeroWeightAlgebraicallyStableTableau_isAlgebraicallyStable :
    zeroWeightAlgebraicallyStableTableau.IsAlgebraicallyStable :=
  zeroWeightAlgebraicallyStableTableau_isSymplecticTableau.isAlgebraicallyStable fun i ↦ by
    fin_cases i <;> simp

private lemma dgBilinearFormNeumann_one_const {d : ℕ} [NeZero d]
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (k : ℕ)
    (c : ℝ) (v : dgSubmodule hmesh k) :
    dgBilinearFormNeumann hmesh k 1 (dgConst hmesh k c) v =
      -c * ⟪(dgConst hmesh k 1 : Lp ℝ 2 (volume.restrict Ω)),
        (v : Lp ℝ 2 (volume.restrict Ω))⟫_ℝ := by
  have hsmooth := dgBilinearFormNeumann_eq_setIntegral_of_smooth hmesh k 1
    (dgConst hmesh k c) v
    (fun p hp x _ ↦ by simp only [dgCellPoly_dgConst]; exact ⟨trivial, trivial⟩)
    (fun p hp x _ ↦ by
      simp only [dgCellPoly_dgConst]
      change ⟪∇ (Function.const Euc[d] c) x,
        FiniteElement.simplexOutwardNormal p.1 p.2⟫_ℝ = 0
      simp)
  rw [hsmooth]
  have hint_glob : IntegrableOn
      (fun x ↦ (v : Lp ℝ 2 (volume.restrict Ω)) x *
        (dgConst hmesh k 1 : Lp ℝ 2 (volume.restrict Ω)) x) Ω volume :=
    (Lp.memLp (v : Lp ℝ 2 (volume.restrict Ω))).integrable_mul
      (Lp.memLp (dgConst hmesh k 1 : Lp ℝ 2 (volume.restrict Ω)))
  rw [L2.inner_def]
  simp only [RCLike.inner_apply, conj_trivial]
  change _ = -c * ∫ x in Ω, (v : Lp ℝ 2 (volume.restrict Ω)) x *
    (dgConst hmesh k 1 : Lp ℝ 2 (volume.restrict Ω)) x
  rw [hmesh.setIntegral_eq_sum_closedInterior hint_glob, Finset.mul_sum]
  conv_rhs =>
    rw [← Finset.sum_attach mesh fun T ↦ -c * ∫ x in T.closedInterior,
      (v : Lp ℝ 2 (volume.restrict Ω)) x *
        (dgConst hmesh k 1 : Lp ℝ 2 (volume.restrict Ω)) x]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  have hlap : Δ (dgCellPoly hmesh T.2 (dgConst hmesh k c) : Euc[d] → ℝ) = 0 := by
    rw [dgCellPoly_dgConst]; ext x; simp [InnerProductSpace.laplacian_const]
  rw [hlap]
  simp only [Pi.zero_apply, dgCellPoly_dgConst, zero_add, one_mul, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_eq_dgCellPoly hmesh T.2 (dgConst hmesh k 1),
    ae_eq_dgCellPoly hmesh T.2 v] with x hx1 hxv
  rw [hx1, hxv, dgCellPoly_dgConst]
  ring

private lemma dgDiscreteOp_neumann_one_dgConst {d : ℕ} [NeZero d]
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (k : ℕ) (c : ℝ) :
    dgDiscreteOp (dgBilinearFormNeumann hmesh k 1) (dgConst hmesh k c) = -dgConst hmesh k c := by
  refine ((eq_dgDiscreteOp_iff _).mpr fun φ ↦ ?_).symm
  have hsm : dgConst hmesh k c = c • dgConst hmesh k 1 := by
    apply (dgCellPolyEquiv hmesh k).injective
    ext T x
    simp [map_smul, dgCellPoly_dgConst]
  rw [dgBilinearFormNeumann_one_const hmesh k c φ, hsm, Submodule.coe_neg, SetLike.val_smul,
    inner_neg_left, real_inner_smul_left]
  ring

private lemma lpSmulTop_ae_const_left {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {h : α → ℝ} (hh : MemLp h (∞ : ℝ≥0∞) μ) {c : ℝ}
    (hc : h =ᵐ[μ] fun _ ↦ c) (f : Lp ℝ 2 μ) :
    lpSmulTop hh f = c • f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_lpSmulTop_ae hh f, Lp.coeFn_smul c f, hc] with x h1 h2 h3
  simp only [Pi.smul_apply, smul_eq_mul] at h2
  rw [h1, h2, h3]

private lemma ae_eq_ieqAuxFactor_dgConst {d : ℕ} [NeZero d]
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (k : ℕ)
    (Phi : ℝ → ℝ) (C₀ c : ℝ) :
    (fun x ↦ ieqAuxFactor Phi C₀
        ((dgConst hmesh k c : Lp ℝ 2 (volume.restrict Ω)) x)) =ᵐ[volume.restrict Ω]
      fun _ ↦ ieqAuxFactor Phi C₀ c :=
  (ae_eq_dgConst hmesh k c).mono fun _ hx ↦ congrArg (ieqAuxFactor Phi C₀) hx

private lemma dgConst_smul {d : ℕ} [NeZero d]
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (k : ℕ) (r c : ℝ) :
    r • dgConst hmesh k c = dgConst hmesh k (r * c) := by
  apply (dgCellPolyEquiv hmesh k).injective
  ext T x
  simp [map_smul, dgCellPoly_dgConst]

theorem swiftHohenberg_benchmark_shift_pos (w : ℝ) :
    0 < swiftHohenbergPotential 0.025 0 w + (1000 : ℝ) :=
  swiftHohenbergPotential_add_pos (by norm_num) (by norm_num)
    (by linarith [swiftHohenberg_benchmark_params_bound.1]) w

private lemma lpSmulTop_eq_zero_of_ae_zero' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} (hg : MemLp g (∞ : ℝ≥0∞) μ) (hg0 : g =ᵐ[μ] fun _ ↦ (0 : ℝ))
    (f : Lp ℝ 2 μ) : lpSmulTop hg f = 0 := by
  rw [lpSmulTop_ae_const_left hg hg0 f, zero_smul]

private theorem zeroWeight_nonunique_abstract {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {Vh : Submodule ℝ (Lp ℝ 2 μ)} [FiniteDimensional ℝ Vh]
    (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ)
    {H_star : Fin 2 → α → ℝ} (hH : ∀ i : Fin 2, MemLp (H_star i) (∞ : ℝ≥0∞) μ)
    (hH_zero : ∀ i : Fin 2, H_star i =ᵐ[μ] fun _ ↦ (0 : ℝ))
    (oneDG : Vh) (h_one_ne : oneDG ≠ 0)
    (hL2_one : dgDiscreteOp G (dgDiscreteOp G oneDG) = oneDG) :
    ∃ step₀ step₁ : LEQRKDGStageStep Vh 2,
      IsLEQRKDGStep zeroWeightAlgebraicallyStableTableau G 1 hH 0 0 step₀ ∧
      IsLEQRKDGStep zeroWeightAlgebraicallyStableTableau G 1 hH 0 0 step₁ ∧
      step₀ ≠ step₁ := by
  let : CompleteSpace Vh := FiniteDimensional.completeSpace ℝ Vh
  have hsm0 : ∀ (j : Fin 2) (f : Lp ℝ 2 μ), lpSmulTop (hH j) f = 0 :=
    fun j f ↦ lpSmulTop_eq_zero_of_ae_zero' (hH j) (hH_zero j) f
  have hsol : ∀ α : ℝ,
      let ξ : Fin 2 → Vh := ![0, α • oneDG]
      IsLEQRKDGStep zeroWeightAlgebraicallyStableTableau G 1 hH 0 0
        (stageStepOfStages zeroWeightAlgebraicallyStableTableau G 1 hH 0 0 ξ) := by
    intro α
    let ξ : Fin 2 → Vh := ![0, α • oneDG]
    refine (leqrkStageOp_apply_sub_rhs_iff zeroWeightAlgebraicallyStableTableau
      G 1 hH 0 0 ξ).mpr ?_
    funext i
    rw [leqrkStageOp_apply]
    dsimp only
    simp only [hsm0, map_zero, smul_zero, add_zero, neg_zero]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Fin.sum_univ_two,
        zeroWeightAlgebraicallyStableTableau_matrix_zero_zero,
        zeroWeightAlgebraicallyStableTableau_matrix_zero_one, zero_smul, smul_zero,
        add_zero, ξ, Matrix.cons_val_zero, map_zero]
    · simp only [Fin.mk_one, Fin.isValue, Fin.sum_univ_two,
        zeroWeightAlgebraicallyStableTableau_matrix_one_zero,
        zeroWeightAlgebraicallyStableTableau_matrix_one_one, one_smul, ξ,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_zero, zero_add]
      rw [map_smul, map_smul, hL2_one]
      module
  refine ⟨stageStepOfStages _ _ _ _ _ _ ![0, (0 : ℝ) • oneDG],
    stageStepOfStages _ _ _ _ _ _ ![0, (1 : ℝ) • oneDG],
    hsol 0, hsol 1, fun heq ↦ ?_⟩
  have hξ1 := congrArg (fun s : LEQRKDGStageStep Vh 2 ↦ s.ξ 1) heq
  simp only [stageStepOfStages_ξ, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_smul,
    one_smul] at hξ1
  exact h_one_ne hξ1.symm

private theorem zeroWeight_nonunique_of_mesh {d : ℕ} [NeZero d]
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) :
    let Phi := swiftHohenbergPotential 0.025 0
    let hH : ∀ _i : Fin 2, MemLp (fun x ↦ ieqAuxFactor Phi 1000
        (((0 : dgSubmodule hmesh 1) : Lp ℝ 2 (volume.restrict Ω)) x))
        (∞ : ℝ≥0∞) (volume.restrict Ω) :=
      fun _ ↦ memLp_top_ieqAuxFactor_dgSubmodule hmesh 1
        (contDiff_swiftHohenbergPotential 0.025 0) swiftHohenberg_benchmark_shift_pos 0
    ∃ step₀ step₁ : LEQRKDGStageStep (dgSubmodule hmesh 1) 2,
      IsLEQRKDGStep zeroWeightAlgebraicallyStableTableau
        (dgBilinearFormNeumann hmesh 1 1) 1 hH 0 0 step₀ ∧
      IsLEQRKDGStep zeroWeightAlgebraicallyStableTableau
        (dgBilinearFormNeumann hmesh 1 1) 1 hH 0 0 step₁ ∧
      step₀ ≠ step₁ := by
  intro Phi hH
  have hH_zero : ∀ _i : Fin 2,
      (fun x ↦ ieqAuxFactor Phi 1000
          (((0 : dgSubmodule hmesh 1) : Lp ℝ 2 (volume.restrict Ω)) x))
        =ᵐ[volume.restrict Ω] fun _ ↦ (0 : ℝ) := fun _ ↦ by
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with x hx
    rw [Submodule.coe_zero, hx]
    simp only [Pi.zero_apply, ieqAuxFactor_def]
    dsimp only [Phi]
    rw [deriv_swiftHohenbergPotential]
    ring_nf
  have hL2_one : dgDiscreteOp (dgBilinearFormNeumann hmesh 1 1)
      (dgDiscreteOp (dgBilinearFormNeumann hmesh 1 1) (dgConst hmesh 1 1)) = dgConst hmesh 1 1 := by
    rw [dgDiscreteOp_neumann_one_dgConst, map_neg, dgDiscreteOp_neumann_one_dgConst, neg_neg]
  exact zeroWeight_nonunique_abstract (dgBilinearFormNeumann hmesh 1 1) hH hH_zero
    (dgConst hmesh 1 1) (dgConst_ne_zero hmesh 1 one_ne_zero) hL2_one

/-- **Zero-weight counterexample (non-uniqueness)**: on the concrete 2D uniform conforming
triangulation `uniformTriMesh 2` with `k = 1`, `a = 1` (Neumann), Swift–Hohenberg potential
`Phi = swiftHohenbergPotential 0.025 0` and `C₀ = 1000`, `τ = 1 > 0`, and the algebraically stable
tableau `zeroWeightAlgebraicallyStableTableau`, homogeneous initial data `(u_n = 0, U_nh = 0,
u_star = 0)` admits infinitely many distinct `IsLEQRKDGStep` solutions parameterized by
`ξ_1 = α • dgConst _ 1 1` (in particular two distinct solutions for `α = 0` and `α = 1`). -/
theorem zeroWeightAlgebraicallyStableTableau_nonunique_homogeneous_step :
    let hmesh := FiniteElement.isConformingMesh_uniformTriMesh 2 (by norm_num)
    let Phi := swiftHohenbergPotential 0.025 0
    let hH : ∀ _i : Fin 2, MemLp (fun x ↦ ieqAuxFactor Phi 1000
        (((0 : dgSubmodule hmesh 1) :
          Lp ℝ 2 (volume.restrict FiniteElement.TaylorHood.unitSquareOpen)) x))
        (∞ : ℝ≥0∞) (volume.restrict FiniteElement.TaylorHood.unitSquareOpen) :=
      fun _ ↦ memLp_top_ieqAuxFactor_dgSubmodule hmesh 1
        (contDiff_swiftHohenbergPotential 0.025 0) swiftHohenberg_benchmark_shift_pos 0
    ∃ step₀ step₁ : LEQRKDGStageStep (dgSubmodule hmesh 1) 2,
      IsLEQRKDGStep zeroWeightAlgebraicallyStableTableau
        (dgBilinearFormNeumann hmesh 1 1) 1 hH 0 0 step₀ ∧
      IsLEQRKDGStep zeroWeightAlgebraicallyStableTableau
        (dgBilinearFormNeumann hmesh 1 1) 1 hH 0 0 step₁ ∧
      step₀ ≠ step₁ :=
  zeroWeight_nonunique_of_mesh (FiniteElement.isConformingMesh_uniformTriMesh 2 (by norm_num))

private theorem zeroWeight_no_step_abstract {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {Vh : Submodule ℝ (Lp ℝ 2 μ)} [FiniteDimensional ℝ Vh]
    (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (hG_symm : ∀ w v : Vh, G w v = G v w)
    {H_star : Fin 2 → α → ℝ} (hH : ∀ i : Fin 2, MemLp (H_star i) (∞ : ℝ≥0∞) μ)
    (hH_zero : ∀ i : Fin 2, H_star i =ᵐ[μ] fun _ ↦ (0 : ℝ))
    (u_n U_nh : Vh) (hu_ne : u_n ≠ 0)
    (hL2u : dgDiscreteOp G (dgDiscreteOp G u_n) = u_n) :
    ¬ ∃ step : LEQRKDGStageStep Vh 2,
      IsLEQRKDGStep zeroWeightAlgebraicallyStableTableau G 1 hH u_n U_nh step := by
  rintro ⟨step, hstep⟩
  have hdata := eq_stageStepOfStages_of_isLEQRKDGStep hstep
  have hlin := (leqrkStageOp_apply_sub_rhs_iff zeroWeightAlgebraicallyStableTableau
    G 1 hH u_n U_nh step.ξ).mp (hdata ▸ hstep)
  have hsm0 : ∀ (i : Fin 2) (f : Lp ℝ 2 μ), lpSmulTop (hH i) f = 0 :=
    fun i f ↦ lpSmulTop_eq_zero_of_ae_zero' (hH i) (hH_zero i) f
  have h0 := congrFun hlin 0
  have h1 := congrFun hlin 1
  rw [leqrkStageOp_apply] at h0 h1
  simp only [hsm0, map_zero, smul_zero, add_zero, Fin.sum_univ_two,
    zeroWeightAlgebraicallyStableTableau_matrix_zero_zero,
    zeroWeightAlgebraicallyStableTableau_matrix_zero_one,
    zeroWeightAlgebraicallyStableTableau_matrix_one_zero,
    zeroWeightAlgebraicallyStableTableau_matrix_one_one, one_smul, zero_smul] at h0 h1
  let L := dgDiscreteOp G
  change step.ξ 0 + (1 / 2 : ℝ) • L (L (step.ξ 0)) = -L (L u_n) at h0
  change step.ξ 1 + (L (L (step.ξ 0)) + (-1 : ℝ) • L (L (step.ξ 1))) = -L (L u_n) at h1
  rw [hL2u] at h0 h1
  have h0_const : step.ξ 0 = (-2 / 3 : ℝ) • u_n := by
    let δ : Vh := step.ξ 0 - (-2 / 3 : ℝ) • u_n
    have hL2_eq : δ + (1 / 2 : ℝ) • L (L δ) = 0 := by
      dsimp only [δ]
      rw [map_sub, map_sub, map_smul, map_smul, hL2u]
      have hsub : step.ξ 0 - (-2 / 3 : ℝ) • u_n +
          (1 / 2 : ℝ) • (L (L (step.ξ 0)) - (-2 / 3 : ℝ) • u_n) =
          (step.ξ 0 + (1 / 2 : ℝ) • L (L (step.ξ 0)) + u_n) := by
        module
      rw [hsub, h0, neg_add_cancel]
    have hinner :
        ⟪(δ : Lp ℝ 2 μ), (δ : Lp ℝ 2 μ)⟫_ℝ +
          (1 / 2 : ℝ) * ‖(L δ : Lp ℝ 2 μ)‖ ^ 2 = 0 := by
      have h0d := congrArg (fun w : Vh ↦
        ⟪(w : Lp ℝ 2 μ), (δ : Lp ℝ 2 μ)⟫_ℝ) hL2_eq
      have hL2_self :
          ⟪(L (L δ) : Lp ℝ 2 μ), (δ : Lp ℝ 2 μ)⟫_ℝ =
            ‖(L δ : Lp ℝ 2 μ)‖ ^ 2 := by
        dsimp only [L]
        rw [inner_dgDiscreteOp_left, hG_symm,
          ← inner_dgDiscreteOp_left G δ (L δ), real_inner_comm,
          real_inner_self_eq_norm_sq]
      rw [Submodule.coe_add, SetLike.val_smul, Submodule.coe_zero, inner_add_left,
        real_inner_smul_left, inner_zero_left, hL2_self] at h0d
      exact h0d
    rw [real_inner_self_eq_norm_sq] at hinner
    have hnδ : ‖(δ : Lp ℝ 2 μ)‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖(δ : Lp ℝ 2 μ)‖, sq_nonneg ‖(L δ : Lp ℝ 2 μ)‖]
    have hδ0 : δ = 0 := Subtype.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp hnδ))
    exact sub_eq_zero.mp hδ0
  have h1_const : step.ξ 1 - L (L (step.ξ 1)) = (-1 / 3 : ℝ) • u_n := by
    have hL2ξ0 : L (L (step.ξ 0)) = (-2 / 3 : ℝ) • u_n := by
      rw [h0_const, map_smul, map_smul, hL2u]
    rw [hL2ξ0] at h1
    have h1' : step.ξ 1 - L (L (step.ξ 1)) =
        (step.ξ 1 + ((-2 / 3 : ℝ) • u_n + (-1 : ℝ) • L (L (step.ξ 1)))) - (-2 / 3 : ℝ) • u_n := by
      module
    rw [h1', h1]
    module
  have h_one_orth :
      ⟪((step.ξ 1 - L (L (step.ξ 1)) : Vh) : Lp ℝ 2 μ), (u_n : Lp ℝ 2 μ)⟫_ℝ = 0 := by
    have hsymm :
        ⟪(L (L (step.ξ 1)) : Lp ℝ 2 μ), (u_n : Lp ℝ 2 μ)⟫_ℝ =
        ⟪(step.ξ 1 : Lp ℝ 2 μ), (L (L u_n) : Lp ℝ 2 μ)⟫_ℝ := by
      dsimp only [L]
      rw [inner_dgDiscreteOp_comm _ hG_symm, inner_dgDiscreteOp_comm _ hG_symm]
    rw [Submodule.coe_sub, inner_sub_left, hsymm, hL2u, sub_self]
  rw [h1_const, SetLike.val_smul, real_inner_smul_left, real_inner_self_eq_norm_sq] at h_one_orth
  have hone_ne : (u_n : Lp ℝ 2 μ) ≠ 0 := fun h0' ↦ hu_ne (Subtype.ext h0')
  have hnorm_pos : 0 < ‖(u_n : Lp ℝ 2 μ)‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hone_ne)
  nlinarith

private theorem zeroWeight_no_step_of_mesh {d : ℕ} [NeZero d]
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) :
    let Phi := swiftHohenbergPotential 0.025 0
    let u_plus : ℝ := swiftHohenbergWellPlus 0.025 0
    let u_n : dgSubmodule hmesh 1 := dgConst hmesh 1 u_plus
    let U_nh : dgSubmodule hmesh 1 :=
      dgConst hmesh 1 (Real.sqrt (Phi u_plus + 1000))
    let hH : ∀ _i : Fin 2, MemLp (fun x ↦ ieqAuxFactor Phi 1000
        ((u_n : Lp ℝ 2 (volume.restrict Ω)) x))
        (∞ : ℝ≥0∞) (volume.restrict Ω) :=
      fun _ ↦ memLp_top_ieqAuxFactor_dgSubmodule hmesh 1
        (contDiff_swiftHohenbergPotential 0.025 0) swiftHohenberg_benchmark_shift_pos u_n
    ¬ ∃ step : LEQRKDGStageStep (dgSubmodule hmesh 1) 2,
      IsLEQRKDGStep zeroWeightAlgebraicallyStableTableau
        (dgBilinearFormNeumann hmesh 1 1) 1 hH u_n U_nh step := by
  intro Phi u_plus u_n U_nh hH
  have hH_zero : ∀ _i : Fin 2,
      (fun x ↦ ieqAuxFactor Phi 1000 ((u_n : Lp ℝ 2 (volume.restrict Ω)) x))
        =ᵐ[volume.restrict Ω] fun _ ↦ (0 : ℝ) := fun _ ↦ by
    filter_upwards [ae_eq_dgConst hmesh 1 u_plus] with x hx
    change ieqAuxFactor Phi 1000 ((dgConst hmesh 1 u_plus :
      Lp ℝ 2 (volume.restrict Ω)) x) = 0
    rw [hx, ieqAuxFactor_def, deriv_swiftHohenbergPotential_wellPlus (by norm_num), zero_div]
  have hu_plus_pos : 0 < u_plus :=
    (swiftHohenbergWellMinus_lt_zero_and_pos (g := 0) (by norm_num)).2
  have hu_ne : u_n ≠ 0 := dgConst_ne_zero hmesh 1 hu_plus_pos.ne'
  have hL2u : dgDiscreteOp (dgBilinearFormNeumann hmesh 1 1)
      (dgDiscreteOp (dgBilinearFormNeumann hmesh 1 1) u_n) = u_n := by
    dsimp only [u_n]
    rw [dgDiscreteOp_neumann_one_dgConst, map_neg, dgDiscreteOp_neumann_one_dgConst, neg_neg]
  exact zeroWeight_no_step_abstract (dgBilinearFormNeumann hmesh 1 1)
    (dgBilinearFormNeumann_symm hmesh 1 1) hH hH_zero u_n U_nh hu_ne hL2u

/-- **Zero-weight counterexample (non-existence)**: for the algebraically stable tableau
`zeroWeightAlgebraicallyStableTableau` on `uniformTriMesh 2` (`k = 1`, `a = 1`, `τ = 1`), taking
nonzero Swift–Hohenberg double-well minimum `u_n = u_+ = swiftHohenbergWellPlus 0.025 0` (so
`H(u_+) = 0`) and `U_nh = √(Φ(u_+) + 1000) > 0` yields **no** solution to the LEQRK-DG step
equations. -/
theorem zeroWeightAlgebraicallyStableTableau_no_step_at_wellPlus :
    let hmesh := FiniteElement.isConformingMesh_uniformTriMesh 2 (by norm_num)
    let Phi := swiftHohenbergPotential 0.025 0
    let u_plus : ℝ := swiftHohenbergWellPlus 0.025 0
    let u_n : dgSubmodule hmesh 1 := dgConst hmesh 1 u_plus
    let U_nh : dgSubmodule hmesh 1 :=
      dgConst hmesh 1 (Real.sqrt (Phi u_plus + 1000))
    let hH : ∀ _i : Fin 2, MemLp (fun x ↦ ieqAuxFactor Phi 1000
        ((u_n : Lp ℝ 2 (volume.restrict FiniteElement.TaylorHood.unitSquareOpen)) x))
        (∞ : ℝ≥0∞) (volume.restrict FiniteElement.TaylorHood.unitSquareOpen) :=
      fun _ ↦ memLp_top_ieqAuxFactor_dgSubmodule hmesh 1
        (contDiff_swiftHohenbergPotential 0.025 0) swiftHohenberg_benchmark_shift_pos u_n
    ¬ ∃ step : LEQRKDGStageStep (dgSubmodule hmesh 1) 2,
      IsLEQRKDGStep zeroWeightAlgebraicallyStableTableau
        (dgBilinearFormNeumann hmesh 1 1) 1 hH u_n U_nh step :=
  zeroWeight_no_step_of_mesh (FiniteElement.isConformingMesh_uniformTriMesh 2 (by norm_num))

end Erratum1Counterexample

/-! ### 2. Remark 3.1: Gradient Norm of $U_0 = \sqrt{\Phi(u_0) + C_0}$ and Shift Monotonicity -/

section Remark31

/-- **Pointwise auxiliary gradient identity**: for $C^1$ potential $\Phi$ and $C^1$ scalar field
$u_0 : \mathbb{R}^d \to \mathbb{R}$ with $\Phi(u_0(x)) + C_0 > 0$,
$\|\nabla (\sqrt{\Phi(u_0) + C_0})(x)\|^2 =
\frac{1}{4} (H(u_0(x)))^2 \|\nabla u_0(x)\|^2$. -/
theorem norm_sq_gradient_ieqInitAux {d : ℕ} {Phi : ℝ → ℝ} {C₀ : ℝ} {u₀ : Euc[d] → ℝ}
    {x : Euc[d]} (hPhi : ContDiff ℝ 1 Phi) (hu₀ : DifferentiableAt ℝ u₀ x)
    (hpos : 0 < Phi (u₀ x) + C₀) :
    ‖∇ (ieqInitAux Phi C₀ u₀) x‖ ^ 2 =
      (1 / 4 : ℝ) * (ieqAuxFactor Phi C₀ (u₀ x)) ^ 2 * ‖∇ u₀ x‖ ^ 2 := by
  have hPhi_d : HasDerivAt (fun w ↦ Phi w + C₀) (deriv Phi (u₀ x)) (u₀ x) :=
    ((hPhi.differentiable one_ne_zero (u₀ x)).hasDerivAt).add_const C₀
  have hsqrt_d : HasDerivAt (fun w ↦ Real.sqrt (Phi w + C₀))
      ((1 / 2 : ℝ) * ieqAuxFactor Phi C₀ (u₀ x)) (u₀ x) := by
    have hd := hPhi_d.sqrt hpos.ne'
    refine hd.congr_deriv ?_
    rw [ieqAuxFactor_def]
    ring
  have hcomp : HasFDerivAt (ieqInitAux Phi C₀ u₀)
      (((1 / 2 : ℝ) * ieqAuxFactor Phi C₀ (u₀ x)) • fderiv ℝ u₀ x) x := by
    have hsm : ((1 / 2 : ℝ) * ieqAuxFactor Phi C₀ (u₀ x)) • fderiv ℝ u₀ x =
        (ContinuousLinearMap.toSpanSingleton ℝ
          ((1 / 2 : ℝ) * ieqAuxFactor Phi C₀ (u₀ x))).comp (fderiv ℝ u₀ x) := by
      ext v; simp [mul_comm]
    rw [hsm]
    exact hsqrt_d.hasFDerivAt.comp x hu₀.hasFDerivAt
  have hgrad : ∇ (ieqInitAux Phi C₀ u₀) x =
      ((1 / 2 : ℝ) * ieqAuxFactor Phi C₀ (u₀ x)) • ∇ u₀ x := by
    rw [gradient, gradient, hcomp.fderiv, map_smul]
  rw [hgrad, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

private lemma continuousOn_norm_sq_gradient_ieqInitAux {d : ℕ} {Ω : Set Euc[d]}
    {Phi : ℝ → ℝ} {C : ℝ} {u₀ : Euc[d] → ℝ}
    (hPhi : ContDiff ℝ 1 Phi) (hu₀ : ContDiff ℝ 1 u₀)
    (hC : ∀ x ∈ closure Ω, 0 < Phi (u₀ x) + C) :
    ContinuousOn (fun x ↦ ‖∇ (ieqInitAux Phi C u₀) x‖ ^ 2) (closure Ω) := fun x hx ↦ by
  have hcont_grad : Continuous (∇ u₀) :=
    (InnerProductSpace.toDual ℝ Euc[d]).symm.continuous.comp (hu₀.continuous_fderiv one_ne_zero)
  have hd_grad : ContinuousAt (fun y ↦ (1 / 4 : ℝ) * (deriv Phi (u₀ y) /
      Real.sqrt (Phi (u₀ y) + C)) ^ 2 * ‖∇ u₀ y‖ ^ 2) x := by
    have hc1 : Continuous (fun y ↦ deriv Phi (u₀ y)) :=
      (hPhi.continuous_deriv le_rfl).comp hu₀.continuous
    have hc2 : Continuous (fun y ↦ Real.sqrt (Phi (u₀ y) + C)) :=
      ((hPhi.continuous.comp hu₀.continuous).add continuous_const).sqrt
    have hne : Real.sqrt (Phi (u₀ x) + C) ≠ 0 := (Real.sqrt_pos.mpr (hC x hx)).ne'
    exact ((continuousAt_const.mul ((hc1.continuousAt.div hc2.continuousAt hne).pow 2)).mul
      ((hcont_grad.norm.pow 2).continuousAt))
  have hnear : ∀ᶠ y in 𝓝 x, 0 < Phi (u₀ y) + C := by
    have hcont : Continuous (fun y ↦ Phi (u₀ y) + C) :=
      (hPhi.continuous.comp hu₀.continuous).add continuous_const
    exact continuousAt_const.eventually_lt hcont.continuousAt (hC x hx)
  refine (hd_grad.congr ?_).continuousWithinAt
  filter_upwards [hnear] with y hy
  rw [norm_sq_gradient_ieqInitAux hPhi ((hu₀.differentiable one_ne_zero) y) hy, ieqAuxFactor_def]

/-- **Conforming-mesh $H^1$-seminorm identity** (repaired Remark 3.1 display with the chain-rule
factor $\frac{1}{4}$): on any $(\sigma, Q)$-conforming simplicial mesh of $\Omega \subset
\mathbb{R}^d$ ($d \ge 1$), for $C^1$ potential $\Phi$ and $C^1$ initial field $u_0$ satisfying
$\Phi(u_0) + C_0 > 0$ on $\overline{\Omega}$,
$\int_\Omega \|\nabla U_0(x)\|^2\,\mathrm{d}x = \sum_{T \in \mathcal{T}_h} \int_T \frac{1}{4}
(H(u_0(x)))^2 \|\nabla u_0(x)\|^2\,\mathrm{d}x$. -/
theorem setIntegral_norm_sq_gradient_ieqInitAux_eq_sum_mesh {d : ℕ} [NeZero d]
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    {Phi : ℝ → ℝ} {C₀ : ℝ} {u₀ : Euc[d] → ℝ}
    (hPhi : ContDiff ℝ 1 Phi) (hu₀ : ContDiff ℝ 1 u₀)
    (hpos : ∀ x ∈ closure Ω, 0 < Phi (u₀ x) + C₀) :
    ∫ x in Ω, ‖∇ (ieqInitAux Phi C₀ u₀) x‖ ^ 2 =
      ∑ T ∈ mesh, ∫ x in T.closedInterior,
        (1 / 4 : ℝ) * (ieqAuxFactor Phi C₀ (u₀ x)) ^ 2 * ‖∇ u₀ x‖ ^ 2 := by
  have hint : IntegrableOn (fun x ↦ ‖∇ (ieqInitAux Phi C₀ u₀) x‖ ^ 2) Ω volume :=
    ((continuousOn_norm_sq_gradient_ieqInitAux hPhi hu₀ hpos).integrableOn_compact
      hmesh.isCompact_closure).mono_set subset_closure
  rw [hmesh.setIntegral_eq_sum_closedInterior hint]
  refine Finset.sum_congr rfl fun T hT ↦ setIntegral_congr_fun
    (FiniteElement.isClosed_closedInterior T).measurableSet fun x hx ↦ ?_
  have hx_cl : x ∈ closure Ω := by
    rw [← hmesh.iUnion_closedInterior]
    exact Set.mem_iUnion₂.mpr ⟨T, hT, hx⟩
  exact norm_sq_gradient_ieqInitAux hPhi ((hu₀.differentiable one_ne_zero) x) (hpos x hx_cl)

/-- **Intended-domain counterexample to the unscaled Remark 3.1 display**: on the 2D unit square
$\Omega = (0, 1)^2$ equipped with `uniformTriMesh 2`, Swift–Hohenberg potential
$\Phi = \mathrm{swiftHohenbergPotential}\;0.025\;0$ with $C_0 = 1000$, and smooth non-constant
initial field $u_0(x, y) = x$, the true $H^1$-seminorm square $\int_\Omega \|\nabla U_0\|^2$ is
strictly positive and differs from the unscaled mesh sum $\sum_{T} \int_T H(u_0)^2 \|\nabla u_0\|^2$
printed in `LEQRK-DG-PC.tex` line 608 (which omits the factor $1/4$). -/
theorem ieqInitAux_h1Seminorm_sq_ne_unscaled_mesh_sum :
    let Ω := FiniteElement.TaylorHood.unitSquareOpen
    let mesh := FiniteElement.TaylorHood.uniformTriMesh 2 (by norm_num)
    let Phi := swiftHohenbergPotential 0.025 0
    let u₀ : Euc[2] → ℝ := fun x ↦ x 0
    (0 < ∫ x in Ω, ‖∇ (ieqInitAux Phi 1000 u₀) x‖ ^ 2) ∧
      (∫ x in Ω, ‖∇ (ieqInitAux Phi 1000 u₀) x‖ ^ 2) ≠
        ∑ T ∈ mesh, ∫ x in T.closedInterior,
          (ieqAuxFactor Phi 1000 (u₀ x)) ^ 2 * ‖∇ u₀ x‖ ^ 2 := by
  intro Ω mesh Phi u₀
  have hmesh := FiniteElement.isConformingMesh_uniformTriMesh 2 (by norm_num)
  have hPhi : ContDiff ℝ 1 Phi := contDiff_swiftHohenbergPotential 0.025 0
  have hu₀ : ContDiff ℝ 1 u₀ :=
    (EuclideanSpace.proj (0 : Fin 2) : Euc[2] →L[ℝ] ℝ).contDiff
  have hpos : ∀ x ∈ closure Ω, 0 < Phi (u₀ x) + 1000 :=
    fun x _ ↦ swiftHohenberg_benchmark_shift_pos (u₀ x)
  have hgrad_ne : ∀ x : Euc[2], ∇ u₀ x ≠ 0 := fun x h0 ↦ by
    have hfd : fderiv ℝ u₀ x = (EuclideanSpace.proj (0 : Fin 2) : Euc[2] →L[ℝ] ℝ) :=
      (EuclideanSpace.proj (0 : Fin 2) : Euc[2] →L[ℝ] ℝ).hasFDerivAt.fderiv
    have h1 : ⟪∇ u₀ x, EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫_ℝ = 1 := by
      rw [gradient, toDual_symm_apply, hfd]; simp
    rw [h0, inner_zero_left] at h1; norm_num at h1
  let x₀ : Euc[2] := !₂[(1 / 2 : ℝ), (1 / 2 : ℝ)]
  have hx₀_mem : x₀ ∈ Ω := by
    rw [FiniteElement.TaylorHood.mem_unitSquareOpen_iff]
    constructor <;> simp [x₀] <;> norm_num
  have hx₀_Phi' : deriv Phi (u₀ x₀) ≠ 0 := by
    dsimp only [Phi, u₀, x₀]
    rw [deriv_swiftHohenbergPotential]
    simp only [Matrix.cons_val_zero]; norm_num
  have hint_fn : IntegrableOn (fun x ↦ ‖∇ (ieqInitAux Phi 1000 u₀) x‖ ^ 2) Ω volume :=
    ((continuousOn_norm_sq_gradient_ieqInitAux hPhi hu₀ hpos).integrableOn_compact
      hmesh.isCompact_closure).mono_set subset_closure
  have hint_pos : 0 < ∫ x in Ω, ‖∇ (ieqInitAux Phi 1000 u₀) x‖ ^ 2 :=
    (integral_pos_iff_support_of_nonneg_ae
      (.of_forall fun _ ↦ sq_nonneg _) hint_fn).mpr <| by
      have hca : ContinuousAt (fun x ↦ ‖∇ (ieqInitAux Phi 1000 u₀) x‖ ^ 2) x₀ :=
        ((continuousOn_norm_sq_gradient_ieqInitAux hPhi hu₀ hpos).mono subset_closure).continuousAt
          (hmesh.isOpen.mem_nhds hx₀_mem)
      have hpt_pos : 0 < ‖∇ (ieqInitAux Phi 1000 u₀) x₀‖ ^ 2 := by
        rw [norm_sq_gradient_ieqInitAux hPhi ((hu₀.differentiable one_ne_zero) x₀)
          (swiftHohenberg_benchmark_shift_pos _), ieqAuxFactor_def]
        have h1 : 0 < (deriv Phi (u₀ x₀) / Real.sqrt (Phi (u₀ x₀) + 1000)) ^ 2 :=
          sq_pos_of_ne_zero (div_ne_zero hx₀_Phi'
            (Real.sqrt_pos.mpr (swiftHohenberg_benchmark_shift_pos _)).ne')
        have h2 : 0 < ‖∇ u₀ x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hgrad_ne x₀))
        positivity
      obtain ⟨U, hUx₀, hUopen, hUpos⟩ := _root_.eventually_nhds_iff.mp
        (continuousAt_const.eventually_lt hca hpt_pos)
      have hm : 0 < volume (U ∩ Ω) :=
        (hUopen.inter hmesh.isOpen).measure_pos volume ⟨x₀, hUpos, hx₀_mem⟩
      rw [Measure.restrict_apply' hmesh.isOpen.measurableSet, Set.inter_comm]
      exact hm.trans_le (measure_mono fun x ⟨hxU, hxΩ⟩ ↦ ⟨hxΩ, (hUx₀ x hxU).ne'⟩)
  have hsum_rel : (∫ x in Ω, ‖∇ (ieqInitAux Phi 1000 u₀) x‖ ^ 2) =
      (1 / 4 : ℝ) * ∑ T ∈ mesh, ∫ x in T.closedInterior,
        (ieqAuxFactor Phi 1000 (u₀ x)) ^ 2 * ‖∇ u₀ x‖ ^ 2 := by
    rw [setIntegral_norm_sq_gradient_ieqInitAux_eq_sum_mesh hmesh hPhi hu₀ hpos, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    simp_rw [mul_assoc, integral_const_mul]
  exact ⟨hint_pos, fun heq ↦ by linarith⟩

/-- **Pointwise shift monotonicity**: increasing $C_0$ strictly reduces
$\|\nabla U_0(x)\|^2$ whenever $\Phi'(u_0(x)) \ne 0$ and $\nabla u_0(x) \ne 0$. -/
theorem norm_sq_gradient_ieqInitAux_lt_of_lt {d : ℕ} {Phi : ℝ → ℝ} {C₁ C₂ : ℝ}
    {u₀ : Euc[d] → ℝ} {x : Euc[d]} (hPhi : ContDiff ℝ 1 Phi) (hu₀ : DifferentiableAt ℝ u₀ x)
    (hC₁ : 0 < Phi (u₀ x) + C₁) (hC₁₂ : C₁ < C₂)
    (hPhi' : deriv Phi (u₀ x) ≠ 0) (hgrad : ∇ u₀ x ≠ 0) :
    ‖∇ (ieqInitAux Phi C₂ u₀) x‖ ^ 2 < ‖∇ (ieqInitAux Phi C₁ u₀) x‖ ^ 2 := by
  have hC₂ : 0 < Phi (u₀ x) + C₂ := by linarith
  rw [norm_sq_gradient_ieqInitAux hPhi hu₀ hC₁, norm_sq_gradient_ieqInitAux hPhi hu₀ hC₂,
    ieqAuxFactor_def, ieqAuxFactor_def, div_pow, div_pow, Real.sq_sqrt hC₁.le,
    Real.sq_sqrt hC₂.le]
  have hnum_pos : 0 < (deriv Phi (u₀ x)) ^ 2 := sq_pos_of_ne_zero hPhi'
  have hgn_pos : 0 < ‖∇ u₀ x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hgrad)
  have hdiv : (deriv Phi (u₀ x)) ^ 2 / (Phi (u₀ x) + C₂) <
      (deriv Phi (u₀ x)) ^ 2 / (Phi (u₀ x) + C₁) :=
    div_lt_div_of_pos_left hnum_pos hC₁ (by linarith)
  nlinarith

/-- **Integral shift monotonicity**: if $\Phi, u_0 \in C^1$ on an open set $\Omega$ with compact
closure, $\Phi(u_0) + C_1 > 0$ on $\overline{\Omega}$, and $\Phi'(u_0(x)) \ne 0$ and
$\nabla u_0(x) \ne 0$ at some point $x \in \Omega$, then
$\int_\Omega \|\nabla U_0^{(C_2)}\|^2\,\mathrm{d}x <
\int_\Omega \|\nabla U_0^{(C_1)}\|^2\,\mathrm{d}x$ for $C_1 < C_2$. -/
theorem setIntegral_norm_sq_gradient_ieqInitAux_lt_of_lt {d : ℕ} {Ω : Set Euc[d]}
    (hΩ_open : IsOpen Ω)
    {Phi : ℝ → ℝ} {C₁ C₂ : ℝ} {u₀ : Euc[d] → ℝ}
    (hPhi : ContDiff ℝ 1 Phi) (hu₀ : ContDiff ℝ 1 u₀)
    (hC₁ : ∀ x ∈ closure Ω, 0 < Phi (u₀ x) + C₁) (hC_compact : IsCompact (closure Ω))
    (hC₁₂ : C₁ < C₂) (hx₀ : ∃ x ∈ Ω, deriv Phi (u₀ x) ≠ 0 ∧ ∇ u₀ x ≠ 0) :
    ∫ x in Ω, ‖∇ (ieqInitAux Phi C₂ u₀) x‖ ^ 2 <
      ∫ x in Ω, ‖∇ (ieqInitAux Phi C₁ u₀) x‖ ^ 2 := by
  have h_le : ∀ x ∈ Ω, ‖∇ (ieqInitAux Phi C₂ u₀) x‖ ^ 2 ≤
      ‖∇ (ieqInitAux Phi C₁ u₀) x‖ ^ 2 := fun x hx ↦ by
    have hd : DifferentiableAt ℝ u₀ x := (hu₀.differentiable one_ne_zero) x
    have h1 := hC₁ x (subset_closure hx)
    have h2 : 0 < Phi (u₀ x) + C₂ := by linarith
    rw [norm_sq_gradient_ieqInitAux hPhi hd h1, norm_sq_gradient_ieqInitAux hPhi hd h2,
      ieqAuxFactor_def, ieqAuxFactor_def, div_pow, div_pow, Real.sq_sqrt h1.le,
      Real.sq_sqrt h2.le]
    have hdiv : (deriv Phi (u₀ x)) ^ 2 / (Phi (u₀ x) + C₂) ≤
        (deriv Phi (u₀ x)) ^ 2 / (Phi (u₀ x) + C₁) :=
      div_le_div_of_nonneg_left (sq_nonneg _) h1 (by linarith)
    nlinarith [sq_nonneg ‖∇ u₀ x‖]
  have hC₂ : ∀ x ∈ closure Ω, 0 < Phi (u₀ x) + C₂ := fun x hx ↦ by linarith [hC₁ x hx]
  have hint1 : IntegrableOn (fun x ↦ ‖∇ (ieqInitAux Phi C₁ u₀) x‖ ^ 2) Ω volume :=
    ((continuousOn_norm_sq_gradient_ieqInitAux hPhi hu₀ hC₁).integrableOn_compact
      hC_compact).mono_set subset_closure
  have hint2 : IntegrableOn (fun x ↦ ‖∇ (ieqInitAux Phi C₂ u₀) x‖ ^ 2) Ω volume :=
    ((continuousOn_norm_sq_gradient_ieqInitAux hPhi hu₀ hC₂).integrableOn_compact
      hC_compact).mono_set subset_closure
  have hdiff_nn : ∀ᵐ x ∂(volume.restrict Ω),
      0 ≤ ‖∇ (ieqInitAux Phi C₁ u₀) x‖ ^ 2 - ‖∇ (ieqInitAux Phi C₂ u₀) x‖ ^ 2 := by
    filter_upwards [ae_restrict_mem hΩ_open.measurableSet] with x hx
    linarith [h_le x hx]
  obtain ⟨x₀, hx₀_mem, hx₀_Phi', hx₀_grad⟩ := hx₀
  have hdiff_cont : ContinuousOn (fun x ↦ ‖∇ (ieqInitAux Phi C₁ u₀) x‖ ^ 2 -
      ‖∇ (ieqInitAux Phi C₂ u₀) x‖ ^ 2) Ω :=
    ((continuousOn_norm_sq_gradient_ieqInitAux hPhi hu₀ hC₁).mono subset_closure).sub
      ((continuousOn_norm_sq_gradient_ieqInitAux hPhi hu₀ hC₂).mono subset_closure)
  have hdiff_pos_pt :
      0 < ‖∇ (ieqInitAux Phi C₁ u₀) x₀‖ ^ 2 - ‖∇ (ieqInitAux Phi C₂ u₀) x₀‖ ^ 2 :=
    sub_pos.mpr (norm_sq_gradient_ieqInitAux_lt_of_lt hPhi
      ((hu₀.differentiable one_ne_zero) x₀) (hC₁ x₀ (subset_closure hx₀_mem))
      hC₁₂ hx₀_Phi' hx₀_grad)
  have hint_pos : 0 < ∫ x in Ω,
      (‖∇ (ieqInitAux Phi C₁ u₀) x‖ ^ 2 - ‖∇ (ieqInitAux Phi C₂ u₀) x‖ ^ 2) :=
    (integral_pos_iff_support_of_nonneg_ae hdiff_nn (hint1.sub hint2)).mpr <| by
      have hca : ContinuousAt (fun x ↦ ‖∇ (ieqInitAux Phi C₁ u₀) x‖ ^ 2 -
          ‖∇ (ieqInitAux Phi C₂ u₀) x‖ ^ 2) x₀ :=
        hdiff_cont.continuousAt (hΩ_open.mem_nhds hx₀_mem)
      have hev : ∀ᶠ x in 𝓝 x₀, 0 < ‖∇ (ieqInitAux Phi C₁ u₀) x‖ ^ 2 -
          ‖∇ (ieqInitAux Phi C₂ u₀) x‖ ^ 2 :=
        continuousAt_const.eventually_lt hca hdiff_pos_pt
      obtain ⟨U, hUx₀, hUopen, hUpos⟩ := _root_.eventually_nhds_iff.mp hev
      have hUΩ_open : IsOpen (U ∩ Ω) := hUopen.inter hΩ_open
      have hUΩ_ne : (U ∩ Ω).Nonempty := ⟨x₀, hUpos, hx₀_mem⟩
      have hm : 0 < volume (U ∩ Ω) := hUΩ_open.measure_pos volume hUΩ_ne
      have hsub : U ∩ Ω ⊆ Ω ∩ Function.support (fun x ↦ ‖∇ (ieqInitAux Phi C₁ u₀) x‖ ^ 2 -
          ‖∇ (ieqInitAux Phi C₂ u₀) x‖ ^ 2) := fun x ⟨hxU, hxΩ⟩ ↦
        ⟨hxΩ, ne_of_gt (hUx₀ x hxU)⟩
      rw [Measure.restrict_apply' hΩ_open.measurableSet, Set.inter_comm]
      exact hm.trans_le (measure_mono hsub)
  rw [integral_sub hint1 hint2] at hint_pos
  linarith

end Remark31

/-! ### 3. Remark 3.2: Closed Linear System, Diagonal Case, and Erratum 2 Witness -/

section Remark32

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Exact equivalence between the LEQRK-DG stage equations and the closed linear system in
$(\xi_{ih}, \tilde{q}_{ih})$ featuring the **cross-stage** multiplier product
$H(u_{ih}^{n,*}) H(u_{jh}^{n,*})$ inside $\sum_j a_{ij}$. -/
theorem isLEQRKDGStage_iff_closedLinearSystem
    {Vh : Submodule ℝ (Lp ℝ 2 μ)} {s : ℕ}
    (T : ButcherTableau s) (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (τ : ℝ)
    {H_star : Fin s → α → ℝ} (hH : ∀ i : Fin s, MemLp (H_star i) (∞ : ℝ≥0∞) μ)
    (u_n U_nh : Vh) (ξ q_tilde : Fin s → Vh) :
    (let u_tilde : Fin s → Vh := fun i ↦ u_n + τ • ∑ j : Fin s, T.matrix i j • ξ j
     let l : Fin s → Lp ℝ 2 μ := fun i ↦ (1 / 2 : ℝ) • lpSmulTop (hH i) (ξ i : Lp ℝ 2 μ)
     let U_tilde : Fin s → Lp ℝ 2 μ := fun i ↦
       (U_nh : Lp ℝ 2 μ) + τ • ∑ j : Fin s, T.matrix i j • l j
     (∀ i : Fin s, ∀ φ : Vh,
       ⟪(ξ i : Lp ℝ 2 μ), (φ : Lp ℝ 2 μ)⟫_ℝ =
         -G (q_tilde i) φ - ⟪lpSmulTop (hH i) (U_tilde i), (φ : Lp ℝ 2 μ)⟫_ℝ) ∧
     (∀ i : Fin s, ∀ ψ : Vh,
       ⟪(q_tilde i : Lp ℝ 2 μ), (ψ : Lp ℝ 2 μ)⟫_ℝ = G (u_tilde i) ψ)) ↔
    (∀ i : Fin s, ∀ φ : Vh,
      ⟪(ξ i : Lp ℝ 2 μ), (φ : Lp ℝ 2 μ)⟫_ℝ +
        (τ / 2 : ℝ) * ∑ j : Fin s, T.matrix i j *
          (∫ x, H_star i x * H_star j x * (ξ j : Lp ℝ 2 μ) x * (φ : Lp ℝ 2 μ) x ∂μ) +
        G (q_tilde i) φ = -⟪lpSmulTop (hH i) (U_nh : Lp ℝ 2 μ), (φ : Lp ℝ 2 μ)⟫_ℝ) ∧
    (∀ i : Fin s, ∀ ψ : Vh,
      τ * ∑ j : Fin s, T.matrix i j * G (ξ j) ψ -
        ⟪(q_tilde i : Lp ℝ 2 μ), (ψ : Lp ℝ 2 μ)⟫_ℝ = -G u_n ψ) := by
  have h1_eq : ∀ (i : Fin s) (φ : Vh),
      ⟪lpSmulTop (hH i) ((U_nh : Lp ℝ 2 μ) + τ • ∑ j : Fin s, T.matrix i j •
          ((1 / 2 : ℝ) • lpSmulTop (hH j) (ξ j : Lp ℝ 2 μ))), (φ : Lp ℝ 2 μ)⟫_ℝ =
        ⟪lpSmulTop (hH i) (U_nh : Lp ℝ 2 μ), (φ : Lp ℝ 2 μ)⟫_ℝ +
          (τ / 2 : ℝ) * ∑ j : Fin s, T.matrix i j *
            ∫ x, H_star i x * H_star j x * (ξ j : Lp ℝ 2 μ) x * (φ : Lp ℝ 2 μ) x ∂μ := by
    intro i φ
    rw [map_add, map_smul, map_sum, inner_add_left, real_inner_smul_left, sum_inner]
    congr 1
    simp_rw [map_smul, real_inner_smul_left, Finset.mul_sum]
    have hterm : ∀ j : Fin s,
        τ * (T.matrix i j * ((1 / 2 : ℝ) *
          ⟪lpSmulTop (hH i) (lpSmulTop (hH j) (ξ j : Lp ℝ 2 μ)), (φ : Lp ℝ 2 μ)⟫_ℝ)) =
        (τ / 2 : ℝ) * (T.matrix i j *
          ∫ x, H_star i x * H_star j x * (ξ j : Lp ℝ 2 μ) x * (φ : Lp ℝ 2 μ) x ∂μ) := fun j ↦ by
      rw [inner_lpSmulTop_left]
      have hint : ∫ x, H_star i x * (lpSmulTop (hH j) (ξ j : Lp ℝ 2 μ) : α → ℝ) x *
            (φ : Lp ℝ 2 μ) x ∂μ =
          ∫ x, H_star i x * H_star j x * (ξ j : Lp ℝ 2 μ) x * (φ : Lp ℝ 2 μ) x ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [coeFn_lpSmulTop_ae (hH j) (ξ j : Lp ℝ 2 μ)] with x hx
        rw [hx]
        ring
      rw [hint]
      ring
    simp_rw [hterm]
  have h2_eq : ∀ (i : Fin s) (ψ : Vh),
      G (u_n + τ • ∑ j : Fin s, T.matrix i j • ξ j) ψ =
        G u_n ψ + τ * ∑ j : Fin s, T.matrix i j * G (ξ j) ψ := fun i ψ ↦ by
    rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      map_sum, LinearMap.sum_apply]
    simp_rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  constructor
  · rintro ⟨ha, hb⟩
    refine ⟨fun i φ ↦ ?_, fun i ψ ↦ ?_⟩
    · have ha' := ha i φ
      rw [h1_eq i φ] at ha'
      linarith
    · have hb' := hb i ψ
      rw [h2_eq i ψ] at hb'
      linarith
  · rintro ⟨ha, hb⟩
    refine ⟨fun i φ ↦ ?_, fun i ψ ↦ ?_⟩
    · have ha' := ha i φ
      rw [h1_eq i φ]
      linarith
    · have hb' := hb i ψ
      rw [h2_eq i ψ]
      linarith

/-- Whenever `H_star` is independent of the stage index (`∀ i j, H_star i = H_star j`), as holds
at step $n = 0$ or for any 1-stage RK method, the cross-factor $H_i H_j$ in
`isLEQRKDGStage_iff_closedLinearSystem` collapses to the diagonal square $H_i^2$. -/
theorem closedLinearSystem_diag_of_stage_indep
    {Vh : Submodule ℝ (Lp ℝ 2 μ)} {s : ℕ}
    (T : ButcherTableau s) (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (τ : ℝ)
    {H_star : Fin s → α → ℝ} (hH : ∀ i : Fin s, MemLp (H_star i) (∞ : ℝ≥0∞) μ)
    (h_indep : ∀ i j : Fin s, H_star i = H_star j)
    (u_n U_nh : Vh) (ξ q_tilde : Fin s → Vh) :
    (let u_tilde : Fin s → Vh := fun i ↦ u_n + τ • ∑ j : Fin s, T.matrix i j • ξ j
     let l : Fin s → Lp ℝ 2 μ := fun i ↦ (1 / 2 : ℝ) • lpSmulTop (hH i) (ξ i : Lp ℝ 2 μ)
     let U_tilde : Fin s → Lp ℝ 2 μ := fun i ↦
       (U_nh : Lp ℝ 2 μ) + τ • ∑ j : Fin s, T.matrix i j • l j
     (∀ i : Fin s, ∀ φ : Vh,
       ⟪(ξ i : Lp ℝ 2 μ), (φ : Lp ℝ 2 μ)⟫_ℝ =
         -G (q_tilde i) φ - ⟪lpSmulTop (hH i) (U_tilde i), (φ : Lp ℝ 2 μ)⟫_ℝ) ∧
     (∀ i : Fin s, ∀ ψ : Vh,
       ⟪(q_tilde i : Lp ℝ 2 μ), (ψ : Lp ℝ 2 μ)⟫_ℝ = G (u_tilde i) ψ)) ↔
    (∀ i : Fin s, ∀ φ : Vh,
      ⟪(ξ i : Lp ℝ 2 μ), (φ : Lp ℝ 2 μ)⟫_ℝ +
        (τ / 2 : ℝ) * ∑ j : Fin s, T.matrix i j *
          (∫ x, (H_star i x) ^ 2 * (ξ j : Lp ℝ 2 μ) x * (φ : Lp ℝ 2 μ) x ∂μ) +
        G (q_tilde i) φ = -⟪lpSmulTop (hH i) (U_nh : Lp ℝ 2 μ), (φ : Lp ℝ 2 μ)⟫_ℝ) ∧
    (∀ i : Fin s, ∀ ψ : Vh,
      τ * ∑ j : Fin s, T.matrix i j * G (ξ j) ψ -
        ⟪(q_tilde i : Lp ℝ 2 μ), (ψ : Lp ℝ 2 μ)⟫_ℝ = -G u_n ψ) := by
  have heq : ∀ i j : Fin s, ∀ (f g : Lp ℝ 2 μ),
      (∫ x, H_star i x * H_star j x * f x * g x ∂μ) =
      ∫ x, (H_star i x) ^ 2 * f x * g x ∂μ := fun i j f g ↦ by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    rw [h_indep i j]
    ring
  simpa only [heq] using isLEQRKDGStage_iff_closedLinearSystem T G τ hH u_n U_nh ξ q_tilde

private lemma gaussLegendreTwo_inner_zero_of_diag
    {Vh : Submodule ℝ (Lp ℝ 2 μ)} [FiniteDimensional ℝ Vh]
    (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ)
    {H_star : Fin 2 → α → ℝ} (hH : ∀ i : Fin 2, MemLp (H_star i) (∞ : ℝ≥0∞) μ)
    {c₀ : ℝ} (hc₀_ne : c₀ ≠ 0)
    (hH0_ae : H_star 0 =ᵐ[μ] fun _ ↦ c₀) (hH1_ae : H_star 1 =ᵐ[μ] fun _ ↦ (0 : ℝ))
    (oneDG : Vh) {step : LEQRKDGStageStep Vh 2}
    (hstep : IsLEQRKDGStep gaussLegendreTwoTableau G 1 hH oneDG 0 step)
    (hdiag : ∀ φ : Vh,
      ⟪(step.ξ 0 : Lp ℝ 2 μ), (φ : Lp ℝ 2 μ)⟫_ℝ +
        (1 / 2 : ℝ) * ∑ j : Fin 2, gaussLegendreTwoTableau.matrix 0 j *
          (∫ x, (H_star 0 x) ^ 2 * (step.ξ j : Lp ℝ 2 μ) x * (φ : Lp ℝ 2 μ) x ∂μ) +
        G (step.qTilde 0) φ =
      -⟪lpSmulTop (hH 0) ((0 : Vh) : Lp ℝ 2 μ), (φ : Lp ℝ 2 μ)⟫_ℝ) :
    ⟪(step.ξ 1 : Lp ℝ 2 μ), (oneDG : Lp ℝ 2 μ)⟫_ℝ = 0 := by
  have hclosed := (isLEQRKDGStage_iff_closedLinearSystem gaussLegendreTwoTableau
    G 1 hH oneDG 0 step.ξ step.qTilde).mp <| by
    refine ⟨fun i φ ↦ ?_, fun i ψ ↦ ?_⟩
    · have ha := hstep.2.2.2.2.1 i φ
      have hU : step.auxTilde i = ((0 : Vh) : Lp ℝ 2 μ) +
          (1 : ℝ) • ∑ j : Fin 2, gaussLegendreTwoTableau.matrix i j •
            ((1 / 2 : ℝ) • lpSmulTop (hH j) (step.ξ j : Lp ℝ 2 μ)) := by
        rw [hstep.2.2.2.2.2.2.2.2 i]
        congr 2
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hstep.2.2.2.2.2.2.1 j]
      rw [hU] at ha
      exact ha
    · have hb := hstep.2.2.2.2.2.1 i ψ
      rw [hstep.2.2.2.2.2.2.2.1 i] at hb
      exact hb
  have htrue0 := hclosed.1 0 oneDG
  have hdiag0 := hdiag oneDG
  have hdiff :
      ((1 / 2 : ℝ) * ∑ j : Fin 2, gaussLegendreTwoTableau.matrix 0 j *
        ∫ x, (H_star 0 x) ^ 2 * (step.ξ j : Lp ℝ 2 μ) x * (oneDG : Lp ℝ 2 μ) x ∂μ) =
      ((1 / 2 : ℝ) * ∑ j : Fin 2, gaussLegendreTwoTableau.matrix 0 j *
        ∫ x, H_star 0 x * H_star j x * (step.ξ j : Lp ℝ 2 μ) x *
          (oneDG : Lp ℝ 2 μ) x ∂μ) := by
    linarith
  have hj0 :
      ∫ x, (H_star 0 x) ^ 2 * (step.ξ 0 : Lp ℝ 2 μ) x * (oneDG : Lp ℝ 2 μ) x ∂μ =
      ∫ x, H_star 0 x * H_star 0 x * (step.ξ 0 : Lp ℝ 2 μ) x * (oneDG : Lp ℝ 2 μ) x ∂μ := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_); ring
  have hj1_rhs :
      ∫ x, H_star 0 x * H_star 1 x * (step.ξ 1 : Lp ℝ 2 μ) x * (oneDG : Lp ℝ 2 μ) x ∂μ = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hH1_ae] with x hx
    simp [hx]
  have hj1_lhs :
      ∫ x, (H_star 0 x) ^ 2 * (step.ξ 1 : Lp ℝ 2 μ) x * (oneDG : Lp ℝ 2 μ) x ∂μ =
      c₀ ^ 2 * ⟪(step.ξ 1 : Lp ℝ 2 μ), (oneDG : Lp ℝ 2 μ)⟫_ℝ := by
    rw [L2.inner_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hH0_ae] with x hx
    simp only [RCLike.inner_apply, conj_trivial]
    rw [hx]
    ring
  rw [Fin.sum_univ_two, Fin.sum_univ_two, hj0, hj1_rhs, hj1_lhs] at hdiff
  have ha01_ne : gaussLegendreTwoTableau.matrix 0 1 ≠ 0 := by
    rw [gaussLegendreTwoTableau_matrix_zero_one]
    intro h0
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hprod : (1 / 2 : ℝ) * (gaussLegendreTwoTableau.matrix 0 1 *
      (c₀ ^ 2 * ⟪(step.ξ 1 : Lp ℝ 2 μ), (oneDG : Lp ℝ 2 μ)⟫_ℝ)) = 0 := by linarith
  rcases mul_eq_zero.mp hprod with hhalf | hrest
  · norm_num at hhalf
  · rcases mul_eq_zero.mp hrest with h1 | hrest2
    · exact (ha01_ne h1).elim
    · rcases mul_eq_zero.mp hrest2 with h2 | h3
      · exact ((pow_ne_zero 2 hc₀_ne) h2).elim
      · exact h3

private lemma gaussLegendreTwo_stage_eqs
    {Vh : Submodule ℝ (Lp ℝ 2 μ)} [FiniteDimensional ℝ Vh]
    (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ)
    {H_star : Fin 2 → α → ℝ} (hH : ∀ i : Fin 2, MemLp (H_star i) (∞ : ℝ≥0∞) μ)
    {c₀ : ℝ} (hH0_ae : H_star 0 =ᵐ[μ] fun _ ↦ c₀) (hH1_ae : H_star 1 =ᵐ[μ] fun _ ↦ (0 : ℝ))
    {L : Vh →ₗ[ℝ] Vh} (hL_eq : dgDiscreteOp G = L) (ξ : Fin 2 → Vh) :
    leqrkStageOp gaussLegendreTwoTableau G 1 hH ξ 0 =
        ξ 0 + (1 / 4 : ℝ) • (L (L (ξ 0)) + ((1 / 2 : ℝ) * c₀ ^ 2) • ξ 0) +
          gaussLegendreTwoTableau.matrix 0 1 • L (L (ξ 1)) ∧
      leqrkStageOp gaussLegendreTwoTableau G 1 hH ξ 1 =
        ξ 1 + gaussLegendreTwoTableau.matrix 1 0 • L (L (ξ 0)) + (1 / 4 : ℝ) • L (L (ξ 1)) := by
  let : CompleteSpace Vh := FiniteDimensional.completeSpace ℝ Vh
  have hP_smul0 : ∀ (f : Lp ℝ 2 μ),
      Vh.orthogonalProjectionOnto (lpSmulTop (hH 0) (lpSmulTop (hH 0) f)) =
        c₀ ^ 2 • Vh.orthogonalProjectionOnto f := fun f ↦ by
    have h1 : lpSmulTop (hH 0) f = c₀ • f := lpSmulTop_ae_const_left (hH 0) hH0_ae f
    have h2 : lpSmulTop (hH 0) (lpSmulTop (hH 0) f) = c₀ ^ 2 • f := by
      rw [h1, map_smul, h1, smul_smul, ← sq]
    rw [h2, map_smul]
  have hP_smul01 : ∀ (f : Lp ℝ 2 μ),
      Vh.orthogonalProjectionOnto (lpSmulTop (hH 0) (lpSmulTop (hH 1) f)) = 0 := fun f ↦ by
    rw [lpSmulTop_eq_zero_of_ae_zero' (hH 1) hH1_ae f, map_zero, map_zero]
  have hP_smul1 : ∀ (j : Fin 2) (f : Lp ℝ 2 μ),
      Vh.orthogonalProjectionOnto (lpSmulTop (hH 1) (lpSmulTop (hH j) f)) = 0 := fun j f ↦ by
    rw [lpSmulTop_eq_zero_of_ae_zero' (hH 1) hH1_ae (lpSmulTop (hH j) f), map_zero]
  constructor
  · rw [leqrkStageOp_apply]; dsimp only
    have ht0 : gaussLegendreTwoTableau.matrix 0 0 •
        (L (L (ξ 0)) + (1 / 2 : ℝ) • Vh.orthogonalProjectionOnto
          (lpSmulTop (hH 0) (lpSmulTop (hH 0) (ξ 0 : Lp ℝ 2 μ)))) =
        (1 / 4 : ℝ) • (L (L (ξ 0)) + ((1 / 2 : ℝ) * c₀ ^ 2) • ξ 0) := by
      rw [gaussLegendreTwoTableau_matrix_zero_zero]; refine congrArg (_ • ·) ?_
      rw [hP_smul0, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, smul_smul]
    have ht1 : gaussLegendreTwoTableau.matrix 0 1 •
        (L (L (ξ 1)) + (1 / 2 : ℝ) • Vh.orthogonalProjectionOnto
          (lpSmulTop (hH 0) (lpSmulTop (hH 1) (ξ 1 : Lp ℝ 2 μ)))) =
        gaussLegendreTwoTableau.matrix 0 1 • L (L (ξ 1)) := by
      refine congrArg (_ • ·) ?_; rw [hP_smul01, smul_zero, add_zero]
    rw [hL_eq, Fin.sum_univ_two, ht0, ht1, one_smul, ← add_assoc]
  · rw [leqrkStageOp_apply]; dsimp only
    have hs0 : gaussLegendreTwoTableau.matrix 1 0 •
        (L (L (ξ 0)) + (1 / 2 : ℝ) • Vh.orthogonalProjectionOnto
          (lpSmulTop (hH 1) (lpSmulTop (hH 0) (ξ 0 : Lp ℝ 2 μ)))) =
        gaussLegendreTwoTableau.matrix 1 0 • L (L (ξ 0)) := by
      refine congrArg (_ • ·) ?_; rw [hP_smul1 0, smul_zero, add_zero]
    have hs1 : gaussLegendreTwoTableau.matrix 1 1 •
        (L (L (ξ 1)) + (1 / 2 : ℝ) • Vh.orthogonalProjectionOnto
          (lpSmulTop (hH 1) (lpSmulTop (hH 1) (ξ 1 : Lp ℝ 2 μ)))) =
        (1 / 4 : ℝ) • L (L (ξ 1)) := by
      rw [gaussLegendreTwoTableau_matrix_one_one]; refine congrArg (_ • ·) ?_
      rw [hP_smul1 1, smul_zero, add_zero]
    rw [hL_eq, Fin.sum_univ_two, hs0, hs1, one_smul, ← add_assoc]

private lemma gaussLegendreTwo_stage_span_oneDG
    {Vh : Submodule ℝ (Lp ℝ 2 μ)} [FiniteDimensional ℝ Vh]
    (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (hG_symm : ∀ w v : Vh, G w v = G v w)
    {H_star : Fin 2 → α → ℝ} (hH : ∀ i : Fin 2, MemLp (H_star i) (∞ : ℝ≥0∞) μ)
    {c₀ : ℝ} (hH0_ae : H_star 0 =ᵐ[μ] fun _ ↦ c₀) (hH1_ae : H_star 1 =ᵐ[μ] fun _ ↦ (0 : ℝ))
    (oneDG : Vh) {L : Vh →ₗ[ℝ] Vh} (hL_eq : dgDiscreteOp G = L)
    (hL2_one : L (L oneDG) = oneDG)
    {step : LEQRKDGStageStep Vh 2}
    (hstep : IsLEQRKDGStep gaussLegendreTwoTableau G 1 hH oneDG 0 step) :
    (step.ξ 0 + (1 / 4 : ℝ) • (L (L (step.ξ 0)) + ((1 / 2 : ℝ) * c₀ ^ 2) • step.ξ 0) +
        gaussLegendreTwoTableau.matrix 0 1 • L (L (step.ξ 1)) = -oneDG) ∧
      (step.ξ 1 + gaussLegendreTwoTableau.matrix 1 0 • L (L (step.ξ 0)) +
        (1 / 4 : ℝ) • L (L (step.ξ 1)) = -oneDG) ∧
      ∃ α₀ α₁ : ℝ, step.ξ 0 = α₀ • oneDG ∧ step.ξ 1 = α₁ • oneDG := by
  let : CompleteSpace Vh := FiniteDimensional.completeSpace ℝ Vh
  have hdata := eq_stageStepOfStages_of_isLEQRKDGStep hstep
  have hlin := (leqrkStageOp_apply_sub_rhs_iff gaussLegendreTwoTableau
    G 1 hH oneDG 0 step.ξ).mp (hdata ▸ hstep)
  have hst_xi := gaussLegendreTwo_stage_eqs G hH hH0_ae hH1_ae hL_eq step.ξ
  have h0eq :
      step.ξ 0 + (1 / 4 : ℝ) • (L (L (step.ξ 0)) + ((1 / 2 : ℝ) * c₀ ^ 2) • step.ξ 0) +
        gaussLegendreTwoTableau.matrix 0 1 • L (L (step.ξ 1)) = -oneDG := by
    have h0' := congrFun hlin 0
    have hrhs : -(dgDiscreteOp G (dgDiscreteOp G oneDG) + Vh.orthogonalProjectionOnto
        (lpSmulTop (hH 0) ((0 : Vh) : Lp ℝ 2 μ))) = -oneDG := by
      rw [Submodule.coe_zero, map_zero, map_zero, add_zero, hL_eq, hL2_one]
    exact hst_xi.1.symm.trans (h0'.trans hrhs)
  have h1_simple :
      step.ξ 1 + gaussLegendreTwoTableau.matrix 1 0 • L (L (step.ξ 0)) +
        (1 / 4 : ℝ) • L (L (step.ξ 1)) = -oneDG := by
    have h1' := congrFun hlin 1
    have hrhs : -(dgDiscreteOp G (dgDiscreteOp G oneDG) + Vh.orthogonalProjectionOnto
        (lpSmulTop (hH 1) ((0 : Vh) : Lp ℝ 2 μ))) = -oneDG := by
      rw [Submodule.coe_zero, map_zero, map_zero, add_zero, hL_eq, hL2_one]
    exact hst_xi.2.symm.trans (h1'.trans hrhs)
  refine ⟨h0eq, h1_simple, ?_⟩
  let κ : ℝ := c₀ ^ 2
  have hκ_nn : 0 ≤ κ := sq_nonneg _
  let c0 : ℝ := (1 + (1 / 4 : ℝ) + (1 / 8 : ℝ) * κ)
  let c1 : ℝ := gaussLegendreTwoTableau.matrix 0 1
  let c2 : ℝ := gaussLegendreTwoTableau.matrix 1 0
  let c3 : ℝ := 5 / 4
  let det_sys : ℝ := c0 * c3 - c1 * c2
  have h_sys_pos : 0 < det_sys := by
    have hc12 : c1 * c2 = -1 / 48 := by
      dsimp only [c1, c2]
      rw [gaussLegendreTwoTableau_matrix_zero_one, gaussLegendreTwoTableau_matrix_one_zero]
      have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith
    dsimp only [det_sys, c0, c3]; nlinarith [hκ_nn]
  let α₀ : ℝ := (-c3 + c1) / det_sys
  let α₁ : ℝ := (c2 - c0) / det_sys
  obtain ⟨δ₀, hδ₀_def⟩ : ∃ d : Vh, step.ξ 0 - α₀ • oneDG = d := ⟨_, rfl⟩
  obtain ⟨δ₁, hδ₁_def⟩ : ∃ d : Vh, step.ξ 1 - α₁ • oneDG = d := ⟨_, rfl⟩
  have h_diff0 :
      δ₀ + (1 / 4 : ℝ) • (L (L δ₀) + ((1 / 2 : ℝ) * κ) • δ₀) + c1 • L (L δ₁) = 0 := by
    rw [← hδ₀_def, ← hδ₁_def, map_sub, map_sub, map_sub, map_sub, map_smul, map_smul, map_smul,
      map_smul, hL2_one]
    have hcoeff0 : α₀ * c0 + α₁ * c1 = -1 := by
      dsimp only [α₀, α₁]; field_simp [h_sys_pos.ne']; ring
    have hstep0 :
        (step.ξ 0 - α₀ • oneDG) +
            (1 / 4 : ℝ) • ((L (L (step.ξ 0)) - α₀ • oneDG) +
              ((1 / 2 : ℝ) * κ) • (step.ξ 0 - α₀ • oneDG)) +
            c1 • (L (L (step.ξ 1)) - α₁ • oneDG) =
          (step.ξ 0 + (1 / 4 : ℝ) • (L (L (step.ξ 0)) + ((1 / 2 : ℝ) * κ) • step.ξ 0) +
            c1 • L (L (step.ξ 1)) + oneDG) - (α₀ * c0 + α₁ * c1 + 1) • oneDG := by
      dsimp only [c0]; module
    rw [hstep0, h0eq, hcoeff0, neg_add_cancel, show (-1 + 1 : ℝ) = 0 by ring, zero_smul, sub_zero]
  have h_diff1 : δ₁ + c2 • L (L δ₀) + (1 / 4 : ℝ) • L (L δ₁) = 0 := by
    rw [← hδ₀_def, ← hδ₁_def, map_sub, map_sub, map_sub, map_sub, map_smul, map_smul, map_smul,
      map_smul, hL2_one]
    have hcoeff1 : α₀ * c2 + α₁ * c3 = -1 := by
      dsimp only [α₀, α₁]; field_simp [h_sys_pos.ne']; ring
    have hstep1 :
        (step.ξ 1 - α₁ • oneDG) + c2 • (L (L (step.ξ 0)) - α₀ • oneDG) +
            (1 / 4 : ℝ) • (L (L (step.ξ 1)) - α₁ • oneDG) =
          (step.ξ 1 + c2 • L (L (step.ξ 0)) + (1 / 4 : ℝ) • L (L (step.ξ 1)) + oneDG) -
            (α₀ * c2 + α₁ * c3 + 1) • oneDG := by
      dsimp only [c3]; module
    rw [hstep1, h1_simple, hcoeff1, neg_add_cancel, show (-1 + 1 : ℝ) = 0 by ring, zero_smul,
      sub_zero]
  obtain ⟨δ, hδ0_at, hδ1_at⟩ : ∃ δ : Fin 2 → Vh, δ 0 = δ₀ ∧ δ 1 = δ₁ := ⟨![δ₀, δ₁], rfl, rfl⟩
  have hst_δ := gaussLegendreTwo_stage_eqs G hH hH0_ae hH1_ae hL_eq δ
  have hlinδ0 : leqrkStageOp gaussLegendreTwoTableau G 1 hH δ 0 = 0 := by
    rw [hst_δ.1, hδ0_at, hδ1_at]; exact h_diff0
  have hlinδ1 : leqrkStageOp gaussLegendreTwoTableau G 1 hH δ 1 = 0 := by
    rw [hst_δ.2, hδ0_at, hδ1_at]; exact h_diff1
  have hlinδ : leqrkStageOp gaussLegendreTwoTableau G 1 hH δ = 0 := by
    funext i; rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
    · exact hlinδ0
    · exact hlinδ1
  have hinj := injective_leqrkStageOp gaussLegendreTwoTableau
    gaussLegendreTwoTableau_isAlgebraicallyStable gaussLegendreTwoTableau_weights_pos
    G hG_symm one_pos hH
  have hδ0' : δ = 0 := hinj (hlinδ.trans (map_zero _).symm)
  exact ⟨α₀, α₁, sub_eq_zero.mp (hδ₀_def.trans (hδ0_at.symm.trans (congrFun hδ0' 0))),
    sub_eq_zero.mp (hδ₁_def.trans (hδ1_at.symm.trans (congrFun hδ0' 1)))⟩

private theorem gaussLegendreTwo_not_diag_abstract
    {Vh : Submodule ℝ (Lp ℝ 2 μ)} [FiniteDimensional ℝ Vh]
    (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (hG_symm : ∀ w v : Vh, G w v = G v w)
    {H_star : Fin 2 → α → ℝ} (hH : ∀ i : Fin 2, MemLp (H_star i) (∞ : ℝ≥0∞) μ)
    {c₀ : ℝ} (hc₀_ne : c₀ ≠ 0)
    (hH0_ae : H_star 0 =ᵐ[μ] fun _ ↦ c₀) (hH1_ae : H_star 1 =ᵐ[μ] fun _ ↦ (0 : ℝ))
    (oneDG : Vh) (h_one_ne_zero : oneDG ≠ 0)
    (hL2_one : dgDiscreteOp G (dgDiscreteOp G oneDG) = oneDG)
    {step : LEQRKDGStageStep Vh 2}
    (hstep : IsLEQRKDGStep gaussLegendreTwoTableau G 1 hH oneDG 0 step) :
    ¬ (∀ φ : Vh,
        ⟪(step.ξ 0 : Lp ℝ 2 μ), (φ : Lp ℝ 2 μ)⟫_ℝ +
          (1 / 2 : ℝ) * ∑ j : Fin 2, gaussLegendreTwoTableau.matrix 0 j *
            (∫ x, (H_star 0 x) ^ 2 * (step.ξ j : Lp ℝ 2 μ) x * (φ : Lp ℝ 2 μ) x ∂μ) +
          G (step.qTilde 0) φ =
        -⟪lpSmulTop (hH 0) ((0 : Vh) : Lp ℝ 2 μ), (φ : Lp ℝ 2 μ)⟫_ℝ) := by
  intro hdiag
  have hinner_zero := gaussLegendreTwo_inner_zero_of_diag G hH hc₀_ne hH0_ae hH1_ae
    oneDG hstep hdiag
  obtain ⟨L, hL_eq⟩ : ∃ L : Vh →ₗ[ℝ] Vh, dgDiscreteOp G = L := ⟨dgDiscreteOp G, rfl⟩
  rw [hL_eq] at hL2_one
  obtain ⟨h0eq, h1_simple, α₀, α₁, hξ0_sm, hξ1_sm⟩ :=
    gaussLegendreTwo_stage_span_oneDG G hG_symm hH hH0_ae hH1_ae oneDG hL_eq hL2_one hstep
  let κ : ℝ := c₀ ^ 2
  have h_one_ne : (oneDG : Lp ℝ 2 μ) ≠ 0 := fun h0 ↦ h_one_ne_zero (Subtype.ext h0)
  have hα₁_zero : α₁ = 0 := by
    rw [hξ1_sm, SetLike.val_smul, real_inner_smul_left, real_inner_self_eq_norm_sq] at hinner_zero
    rcases mul_eq_zero.mp hinner_zero with h | h
    · exact h
    · exact ((sq_pos_of_pos (norm_pos_iff.mpr h_one_ne)).ne' h).elim
  have h_ξ1_zero : step.ξ 1 = 0 := by rw [hξ1_sm, hα₁_zero, zero_smul]
  have hL2_0 : L (L (step.ξ 0)) = α₀ • oneDG := by
    rw [hξ0_sm, map_smul, map_smul, hL2_one]
  have h_eq_c : (gaussLegendreTwoTableau.matrix 1 0 * α₀) • oneDG = -oneDG := by
    have h1s := h1_simple
    have ht : (1 / 4 : ℝ) • L (L (step.ξ 1)) = 0 := by
      rw [h_ξ1_zero, map_zero, map_zero, smul_zero]
    rw [ht, h_ξ1_zero, zero_add, add_zero, hL2_0, smul_smul] at h1s
    exact h1s
  have hα₀_val : gaussLegendreTwoTableau.matrix 1 0 * α₀ = -1 := by
    have hsub : (gaussLegendreTwoTableau.matrix 1 0 * α₀ + 1) • oneDG = 0 := by
      rw [add_smul, one_smul, h_eq_c, neg_add_cancel]
    exact add_eq_zero_iff_eq_neg.mp ((smul_eq_zero.mp hsub).resolve_right h_one_ne_zero)
  have h_eq_c0 : (α₀ * (1 + gaussLegendreTwoTableau.matrix 0 0 *
      (1 + (1 / 2 : ℝ) * c₀ ^ 2))) • oneDG = -oneDG := by
    have h0s : step.ξ 0 + (1 / 4 : ℝ) • (L (L (step.ξ 0)) + ((1 / 2 : ℝ) * κ) • step.ξ 0) =
        -oneDG := by
      have ht : gaussLegendreTwoTableau.matrix 0 1 • L (L (step.ξ 1)) = 0 := by
        rw [h_ξ1_zero, map_zero, map_zero, smul_zero]
      have h0s' := h0eq
      rw [ht, add_zero (step.ξ 0 + _)] at h0s'
      exact h0s'
    rw [hL2_0, hξ0_sm] at h0s
    rw [gaussLegendreTwoTableau_matrix_zero_zero]
    convert h0s using 1
    dsimp only [κ]
    module
  have hα₀_val0 : α₀ * (1 + gaussLegendreTwoTableau.matrix 0 0 *
       (1 + (1 / 2 : ℝ) * c₀ ^ 2)) = -1 := by
    have hsub : (α₀ * (1 + gaussLegendreTwoTableau.matrix 0 0 *
        (1 + (1 / 2 : ℝ) * c₀ ^ 2)) + 1) • oneDG = 0 := by
      rw [add_smul, one_smul, h_eq_c0, neg_add_cancel]
    exact add_eq_zero_iff_eq_neg.mp ((smul_eq_zero.mp hsub).resolve_right h_one_ne_zero)
  have hcross : gaussLegendreTwoTableau.matrix 1 0 =
      1 + gaussLegendreTwoTableau.matrix 0 0 * (1 + (1 / 2 : ℝ) * c₀ ^ 2) := by
    have hα₀_ne : α₀ ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hα₀_val; norm_num at hα₀_val
    exact mul_left_cancel₀ hα₀_ne (by linarith : α₀ * gaussLegendreTwoTableau.matrix 1 0 =
      α₀ * (1 + gaussLegendreTwoTableau.matrix 0 0 * (1 + (1 / 2 : ℝ) * c₀ ^ 2)))
  rw [gaussLegendreTwoTableau_matrix_one_zero, gaussLegendreTwoTableau_matrix_zero_zero] at hcross
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h_sqrt_lt : Real.sqrt 3 < 6 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hc₀_nn : 0 ≤ c₀ ^ 2 := sq_nonneg c₀
  nlinarith

private theorem gaussLegendreTwo_not_diag_of_mesh {d : ℕ} [NeZero d]
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) :
    let Phi := swiftHohenbergPotential 0.025 0
    let u_star : Fin 2 → dgSubmodule hmesh 1 :=
      ![dgConst hmesh 1 1, dgConst hmesh 1 0]
    let H_star : Fin 2 → Euc[d] → ℝ := fun i x ↦
      ieqAuxFactor Phi 1000 ((u_star i : Lp ℝ 2 (volume.restrict Ω)) x)
    let hH : ∀ i : Fin 2, MemLp (H_star i) (∞ : ℝ≥0∞) (volume.restrict Ω) :=
      fun i ↦ memLp_top_ieqAuxFactor_dgSubmodule hmesh 1
        (contDiff_swiftHohenbergPotential 0.025 0) swiftHohenberg_benchmark_shift_pos (u_star i)
    let u_n : dgSubmodule hmesh 1 := dgConst hmesh 1 1
    let step := leqrkDGStep gaussLegendreTwoTableau gaussLegendreTwoTableau_isAlgebraicallyStable
      gaussLegendreTwoTableau_weights_pos (dgBilinearFormNeumann hmesh 1 1)
      (dgBilinearFormNeumann_symm hmesh 1 1) one_pos hH u_n 0
    ¬ (∀ φ : dgSubmodule hmesh 1,
        ⟪(step.ξ 0 : Lp ℝ 2 (volume.restrict Ω)), (φ : Lp ℝ 2 (volume.restrict Ω))⟫_ℝ +
          (1 / 2 : ℝ) * ∑ j : Fin 2, gaussLegendreTwoTableau.matrix 0 j *
            (∫ x, (H_star 0 x) ^ 2 *
                (step.ξ j : Lp ℝ 2 (volume.restrict Ω)) x *
              (φ : Lp ℝ 2 (volume.restrict Ω)) x ∂(volume.restrict Ω)) +
          dgBilinearFormNeumann hmesh 1 1 (step.qTilde 0) φ =
        -⟪lpSmulTop (hH 0) ((0 : dgSubmodule hmesh 1) : Lp ℝ 2 (volume.restrict Ω)),
          (φ : Lp ℝ 2 (volume.restrict Ω))⟫_ℝ) := by
  intro Phi u_star H_star hH u_n step
  let C₀ : ℝ := 1000
  let hpos := swiftHohenberg_benchmark_shift_pos
  have hH0_ae : H_star 0 =ᵐ[volume.restrict Ω] fun _ ↦ ieqAuxFactor Phi C₀ 1 :=
    ae_eq_ieqAuxFactor_dgConst hmesh 1 Phi C₀ 1
  have hH1_ae : H_star 1 =ᵐ[volume.restrict Ω] fun _ ↦ (0 : ℝ) := by
    filter_upwards [ae_eq_ieqAuxFactor_dgConst hmesh 1 Phi C₀ 0] with x hx
    change ieqAuxFactor Phi C₀ ((dgConst hmesh 1 0 : Lp ℝ 2 (volume.restrict Ω)) x) = 0
    rw [hx, ieqAuxFactor_def]
    dsimp only [Phi]
    rw [deriv_swiftHohenbergPotential]
    ring_nf
  have hH1_ne : ieqAuxFactor Phi C₀ 1 ≠ 0 := by
    rw [ieqAuxFactor_def]
    dsimp only [Phi]
    rw [deriv_swiftHohenbergPotential]
    have hden : Real.sqrt (swiftHohenbergPotential 0.025 0 1 + C₀) ≠ 0 :=
      (Real.sqrt_pos.mpr (hpos 1)).ne'
    have hnum : -(0.025 : ℝ) * 1 - 0 * 1 ^ 2 + 1 ^ 3 ≠ 0 := by norm_num
    exact div_ne_zero hnum hden
  have hL2_one : dgDiscreteOp (dgBilinearFormNeumann hmesh 1 1)
      (dgDiscreteOp (dgBilinearFormNeumann hmesh 1 1) u_n) = u_n := by
    dsimp only [u_n]
    rw [dgDiscreteOp_neumann_one_dgConst, map_neg, dgDiscreteOp_neumann_one_dgConst, neg_neg]
  exact gaussLegendreTwo_not_diag_abstract (dgBilinearFormNeumann hmesh 1 1)
    (dgBilinearFormNeumann_symm hmesh 1 1) hH hH1_ne hH0_ae hH1_ae
    u_n (dgConst_ne_zero hmesh 1 one_ne_zero) hL2_one
    (isLEQRKDGStep_leqrkDGStep gaussLegendreTwoTableau gaussLegendreTwoTableau_isAlgebraicallyStable
      gaussLegendreTwoTableau_weights_pos (dgBilinearFormNeumann hmesh 1 1)
      (dgBilinearFormNeumann_symm hmesh 1 1) one_pos hH u_n 0)

/-- **Cross-stage counterexample**: on the concrete 2D conforming mesh `uniformTriMesh 2` (`k = 1`,
`a = 1`, Neumann), Swift–Hohenberg potential `Phi = swiftHohenbergPotential 0.025 0` with
`C₀ = 1000`, `τ = 1`, and `gaussLegendreTwoTableau` ($s = 2$, $a_{01} = \frac{1}{4} -
\frac{\sqrt{3}}{6} \ne 0$), taking stage extrapolations `u_star = ![1, 0]` (`H(1) ≠ 0`, `H(0) = 0`),
`u_n = 1`, `U_nh = 0`, the unique LEQRK-DG solution satisfies `ξ_1 ≠ 0` and fails the
diagonal-squared closed equation with `H(u_{0h}^{n,*})^2 * ξ_{1h}` at stage `i = 0`. -/
theorem gaussLegendreTwo_leqrkDGStep_not_diag_closedSystem :
    let hmesh := FiniteElement.isConformingMesh_uniformTriMesh 2 (by norm_num)
    let Phi := swiftHohenbergPotential 0.025 0
    let u_star : Fin 2 → dgSubmodule hmesh 1 :=
      ![dgConst hmesh 1 1, dgConst hmesh 1 0]
    let H_star : Fin 2 → Euc[2] → ℝ := fun i x ↦
      ieqAuxFactor Phi 1000
        ((u_star i : Lp ℝ 2 (volume.restrict FiniteElement.TaylorHood.unitSquareOpen)) x)
    let hH : ∀ i : Fin 2, MemLp (H_star i) (∞ : ℝ≥0∞)
        (volume.restrict FiniteElement.TaylorHood.unitSquareOpen) :=
      fun i ↦ memLp_top_ieqAuxFactor_dgSubmodule hmesh 1
        (contDiff_swiftHohenbergPotential 0.025 0) swiftHohenberg_benchmark_shift_pos (u_star i)
    let u_n : dgSubmodule hmesh 1 := dgConst hmesh 1 1
    let step := leqrkDGStep gaussLegendreTwoTableau gaussLegendreTwoTableau_isAlgebraicallyStable
      gaussLegendreTwoTableau_weights_pos (dgBilinearFormNeumann hmesh 1 1)
      (dgBilinearFormNeumann_symm hmesh 1 1) one_pos hH u_n 0
    ¬ (∀ φ : dgSubmodule hmesh 1,
        ⟪(step.ξ 0 : Lp ℝ 2 (volume.restrict FiniteElement.TaylorHood.unitSquareOpen)),
            (φ : Lp ℝ 2 (volume.restrict FiniteElement.TaylorHood.unitSquareOpen))⟫_ℝ +
          (1 / 2 : ℝ) * ∑ j : Fin 2, gaussLegendreTwoTableau.matrix 0 j *
            (∫ x, (H_star 0 x) ^ 2 *
                (step.ξ j : Lp ℝ 2 (volume.restrict FiniteElement.TaylorHood.unitSquareOpen)) x *
              (φ : Lp ℝ 2 (volume.restrict FiniteElement.TaylorHood.unitSquareOpen)) x
              ∂(volume.restrict FiniteElement.TaylorHood.unitSquareOpen)) +
          dgBilinearFormNeumann hmesh 1 1 (step.qTilde 0) φ =
        -⟪lpSmulTop (hH 0) ((0 : dgSubmodule hmesh 1) :
            Lp ℝ 2 (volume.restrict FiniteElement.TaylorHood.unitSquareOpen)),
          (φ : Lp ℝ 2 (volume.restrict FiniteElement.TaylorHood.unitSquareOpen))⟫_ℝ) :=
  gaussLegendreTwo_not_diag_of_mesh (FiniteElement.isConformingMesh_uniformTriMesh 2 (by norm_num))

end Remark32

/-! ### 4. Remark 3.4: Reductions to First- and Second-Order Single-Stage IEQ-DG Schemes -/

section Remark34

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **Backward Euler reduction**: for `backwardEulerTableau` ($s = 1, A = [1],
b = [1], c = [1]$) and $\tau \ne 0$, the LEQRK-DG scheme is equivalent to the first-order IEQ-DG
scheme with $\tilde{u}_{1h} = u_h^{n+1}$, $\tilde{q}_{1h} = q_h^{n+1}$, $\tilde{U}_1 = U^{n+1} =
U_h^n + \frac{1}{2} H_0(u_h^{n+1} - u_h^n)$, $U_h^{n+1} = \Pi U^{n+1}$, and
$\langle \frac{u_h^{n+1} - u_h^n}{\tau}, \phi \rangle = -G(q_h^{n+1}, \phi) -
\langle H_0 U^{n+1}, \phi \rangle$. -/
theorem isLEQRKDGStep_backwardEuler_iff
    {Vh : Submodule ℝ (Lp ℝ 2 μ)} [FiniteDimensional ℝ Vh]
    (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) {τ : ℝ} (hτ : τ ≠ 0)
    {H_star : Fin 1 → α → ℝ} (hH : ∀ i : Fin 1, MemLp (H_star i) (∞ : ℝ≥0∞) μ)
    (u_n U_nh : Vh) (step : LEQRKDGStageStep Vh 1) :
    let : Vh.HasOrthogonalProjection :=
      let : CompleteSpace Vh := FiniteDimensional.completeSpace ℝ Vh
      inferInstance
    IsLEQRKDGStep backwardEulerTableau G τ hH u_n U_nh step ↔
      step.uNext = u_n + τ • step.ξ 0 ∧
      step.uTilde 0 = step.uNext ∧
      step.qTilde 0 = step.qNext ∧
      step.qNext = dgDiscreteOp G step.uNext ∧
      step.l 0 = (1 / 2 : ℝ) • lpSmulTop (hH 0) (step.ξ 0 : Lp ℝ 2 μ) ∧
      step.auxTilde 0 = step.auxRawNext ∧
      step.auxRawNext = (U_nh : Lp ℝ 2 μ) +
        (1 / 2 : ℝ) • lpSmulTop (hH 0) ((step.uNext : Lp ℝ 2 μ) - (u_n : Lp ℝ 2 μ)) ∧
      step.auxNext = Vh.orthogonalProjectionOnto step.auxRawNext ∧
      (∀ φ : Vh,
        ⟪τ⁻¹ • ((step.uNext : Lp ℝ 2 μ) - (u_n : Lp ℝ 2 μ)), (φ : Lp ℝ 2 μ)⟫_ℝ =
          -G step.qNext φ - ⟪lpSmulTop (hH 0) step.auxRawNext, (φ : Lp ℝ 2 μ)⟫_ℝ) := by
  let : Vh.HasOrthogonalProjection :=
    let : CompleteSpace Vh := FiniteDimensional.completeSpace ℝ Vh
    inferInstance
  constructor
  · intro hstep
    obtain ⟨hu_next, hq_next, hU_raw, hU_next, h37a, h37b, h37c, h38a, h38b⟩ := hstep
    have hu_n1 : step.uNext = u_n + τ • step.ξ 0 := by
      simpa using hu_next
    have hu_t : step.uTilde 0 = step.uNext := by
      simpa [hu_n1] using h38a 0
    have hq_t : step.qTilde 0 = step.qNext := by
      rw [hq_next]
      exact (eq_dgDiscreteOp_iff G).mpr fun ψ ↦ by rw [h37b 0 ψ, hu_t]
    have hU_raw1 : step.auxRawNext = (U_nh : Lp ℝ 2 μ) + τ • step.l 0 := by
      simpa using hU_raw
    have hU_t : step.auxTilde 0 = step.auxRawNext := by
      simpa [hU_raw1] using h38b 0
    have hU_raw_eq : step.auxRawNext = (U_nh : Lp ℝ 2 μ) +
        (1 / 2 : ℝ) • lpSmulTop (hH 0) ((step.uNext : Lp ℝ 2 μ) - (u_n : Lp ℝ 2 μ)) := by
      have hdiff : ((step.uNext : Lp ℝ 2 μ) - (u_n : Lp ℝ 2 μ)) = τ • (step.ξ 0 : Lp ℝ 2 μ) := by
        rw [hu_n1, Submodule.coe_add, SetLike.val_smul]
        abel
      rw [hU_raw1, h37c 0, hdiff, map_smul, smul_comm (1 / 2 : ℝ) τ]
    have h_diff_u :
        τ⁻¹ • ((step.uNext : Lp ℝ 2 μ) - (u_n : Lp ℝ 2 μ)) = (step.ξ 0 : Lp ℝ 2 μ) := by
      rw [hu_n1, Submodule.coe_add, SetLike.val_smul, add_sub_cancel_left, smul_smul,
        inv_mul_cancel₀ hτ, one_smul]
    refine ⟨hu_n1, hu_t, hq_t, hq_next, h37c 0, hU_t, hU_raw_eq, hU_next, fun φ ↦ ?_⟩
    rw [h_diff_u, ← hq_t, ← hU_t]
    exact h37a 0 φ
  · rintro ⟨hu_n1, hu_t, hq_t, hq_next, hl0, hU_t, hU_raw_eq, hU_next, hvar⟩
    have hu_next :
        step.uNext = u_n + τ • ∑ i : Fin 1, backwardEulerTableau.weights i • step.ξ i := by
      simpa using hu_n1
    have hU_raw1 : step.auxRawNext = (U_nh : Lp ℝ 2 μ) + τ • step.l 0 := by
      have hdiff : ((step.uNext : Lp ℝ 2 μ) - (u_n : Lp ℝ 2 μ)) = τ • (step.ξ 0 : Lp ℝ 2 μ) := by
        rw [hu_n1, Submodule.coe_add, SetLike.val_smul]
        abel
      rw [hU_raw_eq, hl0, hdiff, map_smul, smul_comm τ (1 / 2 : ℝ)]
    have hU_raw : step.auxRawNext = (U_nh : Lp ℝ 2 μ) +
        τ • ∑ i : Fin 1, backwardEulerTableau.weights i • step.l i := by
      simpa using hU_raw1
    have h_diff_u :
        τ⁻¹ • ((step.uNext : Lp ℝ 2 μ) - (u_n : Lp ℝ 2 μ)) = (step.ξ 0 : Lp ℝ 2 μ) := by
      rw [hu_n1, Submodule.coe_add, SetLike.val_smul, add_sub_cancel_left, smul_smul,
        inv_mul_cancel₀ hτ, one_smul]
    refine ⟨hu_next, hq_next, hU_raw, hU_next, fun i φ ↦ ?_, fun i ψ ↦ ?_, fun i ↦ ?_,
      fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [Fin.eq_zero i, ← h_diff_u, hq_t, hU_t]
      exact hvar φ
    · rw [Fin.eq_zero i, hq_t, hq_next, inner_dgDiscreteOp_left, hu_t]
    · rw [Fin.eq_zero i]
      exact hl0
    · rw [Fin.eq_zero i]
      simpa [hu_n1] using hu_t
    · rw [Fin.eq_zero i]
      simpa [hU_raw1] using hU_t

/-- **Implicit Midpoint reduction**: for `implicitMidpointTableau` ($s = 1, A = [1/2],
b = [1], c = [1/2]$) and $\tau \ne 0$, the LEQRK-DG scheme is equivalent to the second-order
Crank–Nicolson IEQ-DG scheme with $\tilde{u}_{1h} = \frac{1}{2}(u_h^{n+1} + u_h^n)$,
$\tilde{q}_{1h} = \frac{1}{2}(q_h^{n+1} + q_h^n)$, $\tilde{U}_1 = \frac{1}{2}(U^{n+1} + U_h^n)$,
$U^{n+1} = U_h^n + \frac{1}{2} H_0(u_h^{n+1} - u_h^n)$, $U_h^{n+1} = \Pi U^{n+1}$, and
$\langle \frac{u_h^{n+1} - u_h^n}{\tau}, \phi \rangle =
-G(\frac{q_h^{n+1} + q_h^n}{2}, \phi) - \langle H_0 \frac{U^{n+1} + U_h^n}{2}, \phi \rangle$. -/
theorem isLEQRKDGStep_implicitMidpoint_iff
    {Vh : Submodule ℝ (Lp ℝ 2 μ)} [FiniteDimensional ℝ Vh]
    (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) {τ : ℝ} (hτ : τ ≠ 0)
    {H_star : Fin 1 → α → ℝ} (hH : ∀ i : Fin 1, MemLp (H_star i) (∞ : ℝ≥0∞) μ)
    (u_n q_n U_nh : Vh) (hq_n : q_n = dgDiscreteOp G u_n)
    (step : LEQRKDGStageStep Vh 1) :
    let : Vh.HasOrthogonalProjection :=
      let : CompleteSpace Vh := FiniteDimensional.completeSpace ℝ Vh
      inferInstance
    IsLEQRKDGStep implicitMidpointTableau G τ hH u_n U_nh step ↔
      step.uNext = u_n + τ • step.ξ 0 ∧
      step.uTilde 0 = (1 / 2 : ℝ) • (step.uNext + u_n) ∧
      step.qTilde 0 = (1 / 2 : ℝ) • (step.qNext + q_n) ∧
      step.qNext = dgDiscreteOp G step.uNext ∧
      step.l 0 = (1 / 2 : ℝ) • lpSmulTop (hH 0) (step.ξ 0 : Lp ℝ 2 μ) ∧
      step.auxTilde 0 = (1 / 2 : ℝ) • (step.auxRawNext + (U_nh : Lp ℝ 2 μ)) ∧
      step.auxRawNext = (U_nh : Lp ℝ 2 μ) +
        (1 / 2 : ℝ) • lpSmulTop (hH 0) ((step.uNext : Lp ℝ 2 μ) - (u_n : Lp ℝ 2 μ)) ∧
      step.auxNext = Vh.orthogonalProjectionOnto step.auxRawNext ∧
      (∀ φ : Vh,
        ⟪τ⁻¹ • ((step.uNext : Lp ℝ 2 μ) - (u_n : Lp ℝ 2 μ)), (φ : Lp ℝ 2 μ)⟫_ℝ =
          -G ((1 / 2 : ℝ) • (step.qNext + q_n)) φ -
            ⟪lpSmulTop (hH 0) ((1 / 2 : ℝ) • (step.auxRawNext + (U_nh : Lp ℝ 2 μ))),
              (φ : Lp ℝ 2 μ)⟫_ℝ) := by
  let : Vh.HasOrthogonalProjection :=
    let : CompleteSpace Vh := FiniteDimensional.completeSpace ℝ Vh
    inferInstance
  constructor
  · intro hstep
    obtain ⟨hu_next, hq_next, hU_raw, hU_next, h37a, h37b, h37c, h38a, h38b⟩ := hstep
    have hu_n1 : step.uNext = u_n + τ • step.ξ 0 := by simpa using hu_next
    have hu_t : step.uTilde 0 = (1 / 2 : ℝ) • (step.uNext + u_n) := by
      have h0 := h38a 0
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
        implicitMidpointTableau_matrix_apply, Finset.sum_singleton] at h0
      rw [h0, hu_n1]
      module
    have hq_t : step.qTilde 0 = (1 / 2 : ℝ) • (step.qNext + q_n) := by
      have hqt : step.qTilde 0 = dgDiscreteOp G ((1 / 2 : ℝ) • (step.uNext + u_n)) :=
        (eq_dgDiscreteOp_iff G).mpr fun ψ ↦ by rw [h37b 0 ψ, hu_t]
      rw [hqt, map_smul, map_add, ← hq_next, ← hq_n]
    have hU_raw1 : step.auxRawNext = (U_nh : Lp ℝ 2 μ) + τ • step.l 0 := by simpa using hU_raw
    have hU_t : step.auxTilde 0 = (1 / 2 : ℝ) • (step.auxRawNext + (U_nh : Lp ℝ 2 μ)) := by
      have h0 := h38b 0
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
        implicitMidpointTableau_matrix_apply, Finset.sum_singleton] at h0
      rw [h0, hU_raw1]
      module
    have hU_raw_eq : step.auxRawNext = (U_nh : Lp ℝ 2 μ) +
        (1 / 2 : ℝ) • lpSmulTop (hH 0) ((step.uNext : Lp ℝ 2 μ) - (u_n : Lp ℝ 2 μ)) := by
      have hdiff : ((step.uNext : Lp ℝ 2 μ) - (u_n : Lp ℝ 2 μ)) = τ • (step.ξ 0 : Lp ℝ 2 μ) := by
        rw [hu_n1, Submodule.coe_add, SetLike.val_smul]
        abel
      rw [hU_raw1, h37c 0, hdiff, map_smul, smul_comm (1 / 2 : ℝ) τ]
    have h_diff_u :
        τ⁻¹ • ((step.uNext : Lp ℝ 2 μ) - (u_n : Lp ℝ 2 μ)) = (step.ξ 0 : Lp ℝ 2 μ) := by
      rw [hu_n1, Submodule.coe_add, SetLike.val_smul, add_sub_cancel_left, smul_smul,
        inv_mul_cancel₀ hτ, one_smul]
    refine ⟨hu_n1, hu_t, hq_t, hq_next, h37c 0, hU_t, hU_raw_eq, hU_next, fun φ ↦ ?_⟩
    rw [h_diff_u, ← hq_t, ← hU_t]
    exact h37a 0 φ
  · rintro ⟨hu_n1, hu_t, hq_t, hq_next, hl0, hU_t, hU_raw_eq, hU_next, hvar⟩
    have hu_next :
        step.uNext = u_n + τ • ∑ i : Fin 1, implicitMidpointTableau.weights i • step.ξ i := by
      simpa using hu_n1
    have hU_raw1 : step.auxRawNext = (U_nh : Lp ℝ 2 μ) + τ • step.l 0 := by
      have hdiff : ((step.uNext : Lp ℝ 2 μ) - (u_n : Lp ℝ 2 μ)) = τ • (step.ξ 0 : Lp ℝ 2 μ) := by
        rw [hu_n1, Submodule.coe_add, SetLike.val_smul]
        abel
      rw [hU_raw_eq, hl0, hdiff, map_smul, smul_comm τ (1 / 2 : ℝ)]
    have hU_raw : step.auxRawNext = (U_nh : Lp ℝ 2 μ) +
        τ • ∑ i : Fin 1, implicitMidpointTableau.weights i • step.l i := by
      simpa using hU_raw1
    have h_diff_u :
        τ⁻¹ • ((step.uNext : Lp ℝ 2 μ) - (u_n : Lp ℝ 2 μ)) = (step.ξ 0 : Lp ℝ 2 μ) := by
      rw [hu_n1, Submodule.coe_add, SetLike.val_smul, add_sub_cancel_left, smul_smul,
        inv_mul_cancel₀ hτ, one_smul]
    refine ⟨hu_next, hq_next, hU_raw, hU_next, fun i φ ↦ ?_, fun i ψ ↦ ?_, fun i ↦ ?_,
      fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [Fin.eq_zero i, ← h_diff_u, hq_t, hU_t]
      exact hvar φ
    · rw [Fin.eq_zero i, hq_t, hq_next, hq_n, ← map_add, ← map_smul, inner_dgDiscreteOp_left,
        hu_t]
    · rw [Fin.eq_zero i]
      exact hl0
    · rw [Fin.eq_zero i, hu_t, hu_n1]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
        implicitMidpointTableau_matrix_apply, Finset.sum_singleton]
      module
    · rw [Fin.eq_zero i, hU_t, hU_raw1]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
        implicitMidpointTableau_matrix_apply, Finset.sum_singleton]
      module

end Remark34

/-! ### 5. Erratum 3 Witness: Shift Equality Threshold -/

section Erratum3Counterexample

/-- **Erratum 3 counterexample**: at the equality threshold
$C_0 = b = -\mathrm{swiftHohenbergLowerBound}\;\varepsilon\;g$ ($\varepsilon > 0$, $g \ge 0$),
the shifted potential $\Phi(u_+) + C_0$ vanishes at the positive well minimum $u_+$, so strict
positivity $\Phi(w) + C_0 > 0$ fails and $\sqrt{\Phi(u_+) + C_0} = 0$, showing why $C_0 > b$ is
required rather than $C_0 \ge b$. -/
theorem swiftHohenberg_critical_shift_vanishes {ε g : ℝ} (hε : 0 < ε) (hg : 0 ≤ g) :
    let C₀ := -swiftHohenbergLowerBound ε g
    swiftHohenbergPotential ε g (swiftHohenbergWellPlus ε g) + C₀ = 0 ∧
      ¬ (0 < swiftHohenbergPotential ε g (swiftHohenbergWellPlus ε g) + C₀) ∧
      Real.sqrt (swiftHohenbergPotential ε g (swiftHohenbergWellPlus ε g) + C₀) = 0 := by
  intro C₀
  have heq : swiftHohenbergPotential ε g (swiftHohenbergWellPlus ε g) + C₀ = 0 := by
    dsimp only [C₀]
    rw [swiftHohenbergLowerBound_eq_wellPlus hε hg]
    ring
  refine ⟨heq, ?_, ?_⟩
  · rw [heq]; exact lt_irrefl 0
  · rw [heq, Real.sqrt_zero]

end Erratum3Counterexample

end Papers.arxiv_2101_00152

end
