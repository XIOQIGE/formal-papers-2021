module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Diffenderfer, William W. Hager,
   "NPASA: An algorithm for nonlinear programming -- Motivation and Global Convergence",
   arXiv:2107.07479, https://arxiv.org/abs/2107.07479. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_07479.PhaseOne

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Nonmonotone Gradient Projection and Local PASA Error for NPASA

Level-set regularity conditions, active-face local PASA error estimator, and Nonmonotone Gradient
Projection Algorithm (NGPA) global convergence theory from Section 4.2
(`arXiv:2107.07479v1`, `\label{subsec:gs-mod-pasa}`) of Diffenderfer and Hager, proved under
standard Lean axioms:

1. **Level sets & `(G1)`–`(G2)`**: `NLProblem.levelSetS`, `NLProblem.searchDirSetD`,
   `NLProblem.enlargedLevelSetS`, `NLProblem.HasBoundG1`, `NLProblem.HasLipschitzGradG2`,
   `NLProblem.hasBoundG1_and_hasLipschitzGradG2_of_isCompact`, and
   `levelSetS_empty_outside_omega_counterexample`.
2. **PASA local error `e_PASA`**: `NLProblem.activeNullspace`, `NLProblem.pasaLocalError`,
   `NLProblem.activeFaceDir`, `NLProblem.pasaLocalError_eq_zero_iff`, and comparison with
   `P.errorMult0` on stationary active faces.
3. **NGPA global convergence**: `NGPATrace`, `NGPATrace.ofInitial`, step-length lower bound,
   level-set invariance, and the nonmonotone window argument proving `liminf E_{m,0} = 0`.

## Main declarations

- **Level sets & `(G1)`–`(G2)`**: `NLProblem.levelSetS`, `NLProblem.searchDirSetD`,
  `NLProblem.enlargedLevelSetS`, `NLProblem.HasBoundG1`, `NLProblem.HasLipschitzGradG2`,
  `NLProblem.augLagrangian_contDiffAt_of_contDiffAt`,
  `NLProblem.exists_lipschitzOnWith_grad_augLagrangian`,
  `NLProblem.hasBoundG1_and_hasLipschitzGradG2_of_isCompact`,
  `levelSetS_empty_outside_omega_counterexample`.
- **Local PASA error**: `NLProblem.activeNullspace`, `NLProblem.pasaLocalError`,
  `NLProblem.activeFaceDir`, `NLProblem.inner_grad_activeFaceDir`,
  `NLProblem.pasaLocalError_eq_zero_iff`, `NLProblem.errorMult0_le_pasaLocalError_mul_norm_sub`,
  `NLProblem.pasaProj_eq_self_iff_one`.
- **NGPA**: `ngpaRefVal`, `ngpaBacktrackExp`, `ngpa_armijo_step_exists`,
  `not_bddBelow_of_nonmonotone_decrease`, `NGPATrace`, `NGPATrace.ofInitial`,
  `NGPATrace.armijo_step_lower_bound`, `NGPATrace.liminf_errorMult0_eq_zero`.

## Source correspondence

- `\label{def:level-set-S}`, `\label{prob:aug-lag-intro}`: `NLProblem.levelSetS`,
  `NLProblem.searchDirSetD`, `NLProblem.enlargedLevelSetS`, `NLProblem.HasBoundG1`,
  `NLProblem.HasLipschitzGradG2`.
- `\label{def:e-PASA}`, `\label{eq:aug-lag-mod.8}`: `NLProblem.activeNullspace`,
  `NLProblem.pasaLocalError`, `NLProblem.pasaLocalError_eq_zero_iff`,
  `NLProblem.errorMult0_le_pasaLocalError_mul_norm_sub`.
- `\label{thm:ngpa-conv}`, `\label{eq:gpa-conv.1}`–`\label{eq:gpa-conv.9}`:
  `NGPATrace`, `NGPATrace.armijo_step_lower_bound`, `NGPATrace.liminf_errorMult0_eq_zero`.

## Convention notes

`u₀ ∈ P.omega` makes the initial projection onto `Ω` explicit; see
`levelSetS_empty_outside_omega_counterexample`.
-/

@[expose] public section

open Filter Matrix Set
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff NNReal

noncomputable section

namespace Papers.arxiv_2107_07479

/-! ### 1. Level Set `S`, Search Directions `D`, and Assumptions `(G1)`–`(G2)` -/

namespace NLProblem

variable {n ℓ m : ℕ}

/-- Augmented Lagrangian level set `S(u, ν, q) := {x ∈ P.omega | L_q(x, ν) ≤ L_q(u, ν)}`. -/
def levelSetS (P : NLProblem n ℓ m) (u : EuclideanSpace ℝ (Fin n))
    (ν : EuclideanSpace ℝ (Fin ℓ)) (q : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ P.omega | P.augLagrangian q x ν ≤ P.augLagrangian q u ν}

theorem levelSetS_def (P : NLProblem n ℓ m) (u : EuclideanSpace ℝ (Fin n))
    (ν : EuclideanSpace ℝ (Fin ℓ)) (q : ℝ) :
    P.levelSetS u ν q = {x ∈ P.omega | P.augLagrangian q x ν ≤ P.augLagrangian q u ν} := rfl

@[simp, grind =] theorem mem_levelSetS_iff (P : NLProblem n ℓ m) (u x : EuclideanSpace ℝ (Fin n))
    (ν : EuclideanSpace ℝ (Fin ℓ)) (q : ℝ) :
    x ∈ P.levelSetS u ν q ↔ x ∈ P.omega ∧ P.augLagrangian q x ν ≤ P.augLagrangian q u ν := Iff.rfl

/-- Any feasible point `u ∈ P.omega` belongs to its own augmented-Lagrangian level set. -/
theorem self_mem_levelSetS (P : NLProblem n ℓ m) {u : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ P.omega) (ν : EuclideanSpace ℝ (Fin ℓ)) (q : ℝ) : u ∈ P.levelSetS u ν q :=
  ⟨hu, le_rfl⟩

/-- Search directions generated by projected gradient steps `y(x, α) - x` from
`x ∈ levelSetS u ν q` for `α ∈ [αMin, αMax]`. -/
def searchDirSetD (P : NLProblem n ℓ m) (hne : P.omega.Nonempty) (u : EuclideanSpace ℝ (Fin n))
    (ν : EuclideanSpace ℝ (Fin ℓ)) (q αMin αMax : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {d | ∃ x ∈ P.levelSetS u ν q, ∃ α ∈ Icc αMin αMax, d = P.pasaProj hne q ν x α - x}

theorem searchDirSetD_def (P : NLProblem n ℓ m) (hne : P.omega.Nonempty)
    (u : EuclideanSpace ℝ (Fin n)) (ν : EuclideanSpace ℝ (Fin ℓ)) (q αMin αMax : ℝ) :
    P.searchDirSetD hne u ν q αMin αMax =
      {d | ∃ x ∈ P.levelSetS u ν q, ∃ α ∈ Icc αMin αMax, d = P.pasaProj hne q ν x α - x} := rfl

@[simp, grind =] theorem mem_searchDirSetD_iff (P : NLProblem n ℓ m) (hne : P.omega.Nonempty)
    (u d : EuclideanSpace ℝ (Fin n)) (ν : EuclideanSpace ℝ (Fin ℓ)) (q αMin αMax : ℝ) :
    d ∈ P.searchDirSetD hne u ν q αMin αMax ↔
      ∃ x ∈ P.levelSetS u ν q, ∃ α ∈ Icc αMin αMax, d = P.pasaProj hne q ν x α - x := Iff.rfl

/-- Enlarged level set `S̄(u, ν, q, dMax) := {y ∈ P.omega | ∃ x ∈ S(u, ν, q), ‖y - x‖ ≤ dMax}`. -/
def enlargedLevelSetS (P : NLProblem n ℓ m) (u : EuclideanSpace ℝ (Fin n))
    (ν : EuclideanSpace ℝ (Fin ℓ)) (q dMax : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y ∈ P.omega | ∃ x ∈ P.levelSetS u ν q, ‖y - x‖ ≤ dMax}

theorem enlargedLevelSetS_def (P : NLProblem n ℓ m) (u : EuclideanSpace ℝ (Fin n))
    (ν : EuclideanSpace ℝ (Fin ℓ)) (q dMax : ℝ) :
    P.enlargedLevelSetS u ν q dMax =
      {y ∈ P.omega | ∃ x ∈ P.levelSetS u ν q, ‖y - x‖ ≤ dMax} := rfl

@[simp, grind =] theorem mem_enlargedLevelSetS_iff (P : NLProblem n ℓ m)
    (u y : EuclideanSpace ℝ (Fin n)) (ν : EuclideanSpace ℝ (Fin ℓ)) (q dMax : ℝ) :
    y ∈ P.enlargedLevelSetS u ν q dMax ↔
      y ∈ P.omega ∧ ∃ x ∈ P.levelSetS u ν q, ‖y - x‖ ≤ dMax := Iff.rfl

/-- Whenever `0 ≤ dMax`, `levelSetS u ν q` is contained in `enlargedLevelSetS u ν q dMax`. -/
theorem levelSetS_subset_enlargedLevelSetS (P : NLProblem n ℓ m) (u : EuclideanSpace ℝ (Fin n))
    (ν : EuclideanSpace ℝ (Fin ℓ)) (q : ℝ) {dMax : ℝ} (hd : 0 ≤ dMax) :
    P.levelSetS u ν q ⊆ P.enlargedLevelSetS u ν q dMax :=
  fun x hx ↦ ⟨hx.1, x, hx, by simpa using hd⟩

/-- Assumption `(G1)`: `L_q(·, ν)` is bounded below on `S(u, ν, q)` and the projected-gradient
search directions in `D(u, ν, q, αMin, αMax)` are uniformly bounded by `dMax ≥ 0`. -/
def HasBoundG1 (P : NLProblem n ℓ m) (hne : P.omega.Nonempty) (u : EuclideanSpace ℝ (Fin n))
    (ν : EuclideanSpace ℝ (Fin ℓ)) (q αMin αMax Lmin dMax : ℝ) : Prop :=
  0 ≤ dMax ∧ (∀ x ∈ P.levelSetS u ν q, Lmin ≤ P.augLagrangian q x ν) ∧
    (∀ d ∈ P.searchDirSetD hne u ν q αMin αMax, ‖d‖ ≤ dMax)

theorem hasBoundG1_def (P : NLProblem n ℓ m) (hne : P.omega.Nonempty)
    (u : EuclideanSpace ℝ (Fin n)) (ν : EuclideanSpace ℝ (Fin ℓ)) (q αMin αMax Lmin dMax : ℝ) :
    P.HasBoundG1 hne u ν q αMin αMax Lmin dMax =
      (0 ≤ dMax ∧ (∀ x ∈ P.levelSetS u ν q, Lmin ≤ P.augLagrangian q x ν) ∧
        (∀ d ∈ P.searchDirSetD hne u ν q αMin αMax, ‖d‖ ≤ dMax)) := rfl

@[simp, grind =] theorem hasBoundG1_iff (P : NLProblem n ℓ m) (hne : P.omega.Nonempty)
    (u : EuclideanSpace ℝ (Fin n)) (ν : EuclideanSpace ℝ (Fin ℓ)) (q αMin αMax Lmin dMax : ℝ) :
    P.HasBoundG1 hne u ν q αMin αMax Lmin dMax ↔
      0 ≤ dMax ∧ (∀ x ∈ P.levelSetS u ν q, Lmin ≤ P.augLagrangian q x ν) ∧
        (∀ d ∈ P.searchDirSetD hne u ν q αMin αMax, ‖d‖ ≤ dMax) := Iff.rfl

/-- Assumption `(G2)`: `∇_x L_q(·, ν)` is `κ`-Lipschitz on the enlarged level set
`enlargedLevelSetS u ν q dMax`, with differentiability of `f` and `h` on that set. -/
def HasLipschitzGradG2 (P : NLProblem n ℓ m) (u : EuclideanSpace ℝ (Fin n))
    (ν : EuclideanSpace ℝ (Fin ℓ)) (q dMax κ : ℝ) : Prop :=
  0 < κ ∧
    (∀ x ∈ P.enlargedLevelSetS u ν q dMax, DifferentiableAt ℝ P.f x ∧ DifferentiableAt ℝ P.h x) ∧
    (∀ x ∈ P.enlargedLevelSetS u ν q dMax, ∀ y ∈ P.enlargedLevelSetS u ν q dMax,
      ‖∇ (fun z ↦ P.augLagrangian q z ν) x - ∇ (fun z ↦ P.augLagrangian q z ν) y‖ ≤ κ * ‖x - y‖)

theorem hasLipschitzGradG2_def (P : NLProblem n ℓ m) (u : EuclideanSpace ℝ (Fin n))
    (ν : EuclideanSpace ℝ (Fin ℓ)) (q dMax κ : ℝ) :
    P.HasLipschitzGradG2 u ν q dMax κ =
      (0 < κ ∧
        (∀ x ∈ P.enlargedLevelSetS u ν q dMax,
          DifferentiableAt ℝ P.f x ∧ DifferentiableAt ℝ P.h x) ∧
        (∀ x ∈ P.enlargedLevelSetS u ν q dMax, ∀ y ∈ P.enlargedLevelSetS u ν q dMax,
          ‖∇ (fun z ↦ P.augLagrangian q z ν) x - ∇ (fun z ↦ P.augLagrangian q z ν) y‖ ≤
            κ * ‖x - y‖)) := rfl

@[simp, grind =] theorem hasLipschitzGradG2_iff (P : NLProblem n ℓ m)
    (u : EuclideanSpace ℝ (Fin n)) (ν : EuclideanSpace ℝ (Fin ℓ)) (q dMax κ : ℝ) :
    P.HasLipschitzGradG2 u ν q dMax κ ↔
      0 < κ ∧
        (∀ x ∈ P.enlargedLevelSetS u ν q dMax,
          DifferentiableAt ℝ P.f x ∧ DifferentiableAt ℝ P.h x) ∧
        (∀ x ∈ P.enlargedLevelSetS u ν q dMax, ∀ y ∈ P.enlargedLevelSetS u ν q dMax,
          ‖∇ (fun z ↦ P.augLagrangian q z ν) x - ∇ (fun z ↦ P.augLagrangian q z ν) y‖ ≤
            κ * ‖x - y‖) := Iff.rfl

/-- Pointwise $C^k$ regularity of `z ↦ P.augLagrangian q z ν` from $C^k$ regularity of `P.f`
and `P.h`. -/
theorem augLagrangian_contDiffAt_of_contDiffAt (P : NLProblem n ℓ m) {k : WithTop ℕ∞}
    {q : ℝ} {ν : EuclideanSpace ℝ (Fin ℓ)} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ k P.f x) (hh : ContDiffAt ℝ k P.h x) :
    ContDiffAt ℝ k (fun z ↦ P.augLagrangian q z ν) x := by
  have heq : (fun z ↦ P.augLagrangian q z ν) =
      fun z ↦ P.f z + ⟪ν, P.h z⟫_ℝ + q * ‖P.h z‖ ^ 2 := funext fun z ↦ P.augLagrangian_apply q z ν
  rw [heq]
  have hlin : ContDiffAt ℝ k (fun z ↦ ⟪ν, P.h z⟫_ℝ) x :=
    ((innerSL ℝ ν).contDiff.contDiffAt).comp x hh
  have hsq : ContDiff ℝ k (fun v : EuclideanSpace ℝ (Fin ℓ) ↦ ‖v‖ ^ 2) := by
    have heq_sum : (fun v : EuclideanSpace ℝ (Fin ℓ) ↦ ‖v‖ ^ 2) = fun v ↦ ∑ i : Fin ℓ, (v i) ^ 2 :=
      funext fun v ↦ (EuclideanSpace.norm_sq_eq v).trans
        (Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs])
    rw [heq_sum]
    exact ContDiff.sum fun i _ ↦ ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).pow 2
  exact (hf.add hlin).add (contDiffAt_const.mul (hsq.contDiffAt.comp x hh))

/-- On a nonempty compact polyhedron `P.omega`, $C^2$ regularity of `f` and `h` yields a
global Lipschitz constant `K` for `∇_x L_q(·, ν)` on `P.omega`. -/
theorem exists_lipschitzOnWith_grad_augLagrangian (P : NLProblem n ℓ m)
    (hne : P.omega.Nonempty) (hcomp : IsCompact P.omega)
    (ν : EuclideanSpace ℝ (Fin ℓ)) (q : ℝ)
    (hf : ∀ z ∈ P.omega, ContDiffAt ℝ 2 P.f z) (hh : ∀ z ∈ P.omega, ContDiffAt ℝ 2 P.h z) :
    ∃ K : ℝ≥0, LipschitzOnWith K (∇ (fun z ↦ P.augLagrangian q z ν)) P.omega := by
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := ∇ (fun z ↦ P.augLagrangian q z ν)
  have hg_c1 : ∀ z ∈ P.omega, ContDiffAt ℝ 1 g z := fun z hz ↦ by
    have hfd : ContDiffAt ℝ 1 (fderiv ℝ (fun w ↦ P.augLagrangian q w ν)) z :=
      (P.augLagrangian_contDiffAt_of_contDiffAt (hf z hz) (hh z hz)).fderiv_right (m := 1) le_rfl
    exact (InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin n))).symm.contDiff.contDiffAt.comp z hfd
  have hcont : ContinuousOn (fun z ↦ ‖fderiv ℝ g z‖₊) P.omega := fun z hz ↦
    (((hg_c1 z hz).fderiv_right (m := 0) le_rfl).continuousAt.nnNorm).continuousWithinAt
  obtain ⟨z₀, -, hz₀⟩ := hcomp.exists_isMaxOn hne hcont
  exact ⟨‖fderiv ℝ g z₀‖₊, P.convex_omega.lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
    (fun z hz ↦ (hg_c1 z hz).differentiableAt (by norm_num)) (fun _ hz ↦ hz₀ hz)⟩

/-- **Compactness + $C^2$ sufficiency for `(G1)` and `(G2)`**: whenever `P.omega` is compact and
`f, h` are $C^2$ on `P.omega`, `(G1)` and `(G2)` hold simultaneously at every `(u, ν, q)` and step
interval `[αMin, αMax]`. -/
theorem hasBoundG1_and_hasLipschitzGradG2_of_isCompact (P : NLProblem n ℓ m)
    (hne : P.omega.Nonempty) (hcomp : IsCompact P.omega) (u : EuclideanSpace ℝ (Fin n))
    (ν : EuclideanSpace ℝ (Fin ℓ)) (q αMin αMax : ℝ)
    (hf : ∀ z ∈ P.omega, ContDiffAt ℝ 2 P.f z) (hh : ∀ z ∈ P.omega, ContDiffAt ℝ 2 P.h z) :
    ∃ Lmin dMax κ : ℝ,
      P.HasBoundG1 hne u ν q αMin αMax Lmin dMax ∧ P.HasLipschitzGradG2 u ν q dMax κ := by
  have haug_cont : ContinuousOn (fun w ↦ P.augLagrangian q w ν) P.omega := fun z hz ↦
    (P.augLagrangian_contDiffAt_of_contDiffAt (hf z hz) (hh z hz)).continuousAt.continuousWithinAt
  obtain ⟨w, -, hw⟩ := hcomp.exists_isMinOn hne haug_cont
  obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall 0
  have hR_nn : 0 ≤ R := by
    obtain ⟨x₀, hx₀⟩ := hne
    exact (norm_nonneg x₀).trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx₀)
  have hD_bdd : ∀ d ∈ P.searchDirSetD hne u ν q αMin αMax, ‖d‖ ≤ 2 * R := by
    rintro d ⟨x, hx, α, -, rfl⟩
    have hx_b := hR hx.1; have hy_b := hR (P.pasaProj_mem_omega hne q ν x α)
    rw [Metric.mem_closedBall, dist_zero_right] at hx_b hy_b
    linarith [norm_sub_le (P.pasaProj hne q ν x α) x]
  obtain ⟨K, hK⟩ := P.exists_lipschitzOnWith_grad_augLagrangian hne hcomp ν q hf hh
  refine ⟨P.augLagrangian q w ν, 2 * R, max (K : ℝ) 1,
    ⟨by positivity, fun x hx ↦ hw hx.1, hD_bdd⟩, by positivity, ?_, ?_⟩
  · exact fun x hx ↦ ⟨(hf x hx.1).differentiableAt (by norm_num),
      (hh x hx.1).differentiableAt (by norm_num)⟩
  · intro x hx y hy
    have hdist := hK.dist_le_mul x hx.1 y hy.1
    rw [dist_eq_norm, dist_eq_norm] at hdist
    exact hdist.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

end NLProblem

/-- **Outside-`Ω` level-set discrepancy counterexample**: for a concrete compact-polyhedral
smooth NLP (`Ω = [0, 1] ⊆ ℝ`) and `u₀ = -1 ∉ Ω`, `P.levelSetS u₀ ν 0 = ∅`. Thus
`u₀ ∉ P.levelSetS u₀ ν 0`, showing why `u₀ ∈ P.omega` (matching the initial projection onto `Ω`)
is required for `(G1)`–`(G2)` to apply non-vacuously to projected-gradient iterates. -/
theorem levelSetS_empty_outside_omega_counterexample :
    ∃ (P : NLProblem 1 1 2) (u₀ : EuclideanSpace ℝ (Fin 1))
      (ν : EuclideanSpace ℝ (Fin 1)) (q : ℝ),
      P.omega.Nonempty ∧ IsCompact P.omega ∧
      ContDiff ℝ ⊤ P.f ∧ ContDiff ℝ ⊤ P.h ∧
      u₀ ∉ P.omega ∧ P.levelSetS u₀ ν q = ∅ ∧ u₀ ∉ P.levelSetS u₀ ν q := by
  let P : NLProblem 1 1 2 :=
    { f := fun x ↦ x 0, h := fun x ↦ WithLp.toLp 2 ![x 0]
      A := Matrix.of ![![(1 : ℝ)], ![(-1 : ℝ)]], b := WithLp.toLp 2 ![(1 : ℝ), (0 : ℝ)] }
  let u₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(-1 : ℝ)]
  let ν : EuclideanSpace ℝ (Fin 1) := 0
  have hω_iff : ∀ x : EuclideanSpace ℝ (Fin 1), x ∈ P.omega ↔ 0 ≤ x 0 ∧ x 0 ≤ 1 := fun x ↦ by
    rw [P.mem_omega_iff, Fin.forall_fin_two]
    have hr0 : P.r x 0 = x 0 - 1 := by simp [NLProblem.r_apply, P, Matrix.mulVec, dotProduct]
    have hr1 : P.r x 1 = -x 0 := by simp [NLProblem.r_apply, P, Matrix.mulVec, dotProduct]
    rw [hr0, hr1]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hne : P.omega.Nonempty := ⟨0, (hω_iff 0).2 ⟨le_rfl, zero_le_one⟩⟩
  have hcomp : IsCompact P.omega := by
    have hsub : P.omega ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := fun x hx ↦ by
      obtain ⟨h0, h1⟩ := (hω_iff x).1 hx
      rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_one,
        Real.norm_eq_abs, sq_abs, Real.sqrt_sq (by linarith)]
      linarith
    exact Metric.isCompact_of_isClosed_isBounded P.isClosed_omega
      (Metric.isBounded_closedBall.subset hsub)
  have hf : ContDiff ℝ ⊤ P.f := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  have hh : ContDiff ℝ ⊤ P.h := by
    let e : (Fin 1 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).toContinuousLinearEquiv.symm
    have heq : P.h = fun x ↦ e (fun _ ↦ x 0) := by ext x i; fin_cases i; rfl
    rw [heq]; exact e.contDiff.comp
      (contDiff_pi.2 fun _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff)
  have hu₀_not : u₀ ∉ P.omega := by rw [hω_iff]; simp [u₀]
  have hS_empty : P.levelSetS u₀ ν 0 = ∅ := by
    ext x; simp only [NLProblem.mem_levelSetS_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hx; have hx0 := ((hω_iff x).1 hx).1
    rw [P.augLagrangian_apply, P.augLagrangian_apply]; dsimp [ν, P]
    simp only [inner_zero_left, add_zero, zero_mul]
    have hu_val : u₀ 0 = -1 := rfl; linarith
  exact ⟨P, u₀, ν, 0, hne, hcomp, hf, hh, hu₀_not, hS_empty, by simp [hS_empty]⟩

/-! ### 2. PASA Local Error Estimator `e_PASA(x)` and Active-Face Geometry -/

namespace NLProblem

variable {n ℓ m : ℕ}

/-- Active inequality nullspace `N(A_{A(x)}) := {z | ∀ i ∈ P.activeSet x, ⟪P.row i, z⟫_ℝ = 0}`
at `x`. -/
def activeNullspace (P : NLProblem n ℓ m) (x : EuclideanSpace ℝ (Fin n)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) where
  carrier := {z | ∀ i ∈ P.activeSet x, ⟪P.row i, z⟫_ℝ = 0}
  zero_mem' := fun _ _ ↦ inner_zero_right _
  add_mem' := fun hz₁ hz₂ i hi ↦ by rw [inner_add_right, hz₁ i hi, hz₂ i hi, add_zero]
  smul_mem' := fun c z hz i hi ↦ by rw [inner_smul_right, hz i hi, mul_zero]

theorem activeNullspace_def (P : NLProblem n ℓ m) (x : EuclideanSpace ℝ (Fin n)) :
    (P.activeNullspace x : Set (EuclideanSpace ℝ (Fin n))) =
      {z | ∀ i ∈ P.activeSet x, ⟪P.row i, z⟫_ℝ = 0} := rfl

@[simp, grind =] theorem mem_activeNullspace_iff (P : NLProblem n ℓ m)
    {x z : EuclideanSpace ℝ (Fin n)} :
    z ∈ P.activeNullspace x ↔ ∀ i ∈ P.activeSet x, ⟪P.row i, z⟫_ℝ = 0 := Iff.rfl

/-- Local PASA error estimator `e_PASA(x) := ‖g^A(x)‖`, the Euclidean norm of the orthogonal
projection of `∇_x L_q(x, barLam)` onto `N(A_{A(x)})`. -/
def pasaLocalError (P : NLProblem n ℓ m) (q : ℝ) (barLam : EuclideanSpace ℝ (Fin ℓ))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖(P.activeNullspace x).starProjection (∇ (fun z ↦ P.augLagrangian q z barLam) x)‖

theorem pasaLocalError_def (P : NLProblem n ℓ m) (q : ℝ) (barLam : EuclideanSpace ℝ (Fin ℓ))
    (x : EuclideanSpace ℝ (Fin n)) :
    P.pasaLocalError q barLam x =
      ‖(P.activeNullspace x).starProjection (∇ (fun z ↦ P.augLagrangian q z barLam) x)‖ := rfl

/-- Nonnegativity `0 ≤ e_PASA(x)`. -/
theorem pasaLocalError_nonneg (P : NLProblem n ℓ m) (q : ℝ) (barLam : EuclideanSpace ℝ (Fin ℓ))
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ P.pasaLocalError q barLam x :=
  norm_nonneg _

/-- Orthogonal-projection contraction bound `e_PASA(x) ≤ ‖∇_x L_q(x, barLam)‖`. -/
theorem pasaLocalError_le_norm_grad (P : NLProblem n ℓ m) (q : ℝ)
    (barLam : EuclideanSpace ℝ (Fin ℓ)) (x : EuclideanSpace ℝ (Fin n)) :
    P.pasaLocalError q barLam x ≤ ‖∇ (fun z ↦ P.augLagrangian q z barLam) x‖ :=
  (P.activeNullspace x).norm_starProjection_apply_le _

/-- Active-face negative projected gradient direction
`d := -(activeNullspace x).starProjection (∇_x L_q(x, barLam))`. -/
def activeFaceDir (P : NLProblem n ℓ m) (q : ℝ) (barLam : EuclideanSpace ℝ (Fin ℓ))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  -((P.activeNullspace x).starProjection (∇ (fun z ↦ P.augLagrangian q z barLam) x))

theorem activeFaceDir_def (P : NLProblem n ℓ m) (q : ℝ) (barLam : EuclideanSpace ℝ (Fin ℓ))
    (x : EuclideanSpace ℝ (Fin n)) :
    P.activeFaceDir q barLam x =
      -((P.activeNullspace x).starProjection (∇ (fun z ↦ P.augLagrangian q z barLam) x)) := rfl

/-- The active-face search direction belongs to `P.activeNullspace x`. -/
theorem activeFaceDir_mem_activeNullspace (P : NLProblem n ℓ m) (q : ℝ)
    (barLam : EuclideanSpace ℝ (Fin ℓ)) (x : EuclideanSpace ℝ (Fin n)) :
    P.activeFaceDir q barLam x ∈ P.activeNullspace x :=
  (P.activeNullspace x).neg_mem ((P.activeNullspace x).starProjection_apply_mem _)

/-- Norm identity `‖activeFaceDir q barLam x‖ = e_PASA(x)`. -/
@[simp] theorem norm_activeFaceDir (P : NLProblem n ℓ m) (q : ℝ)
    (barLam : EuclideanSpace ℝ (Fin ℓ)) (x : EuclideanSpace ℝ (Fin n)) :
    ‖P.activeFaceDir q barLam x‖ = P.pasaLocalError q barLam x := by
  rw [activeFaceDir_def, pasaLocalError_def, norm_neg]

/-- Exact directional derivative identity on the active face:
`⟪∇_x L_q(x, barLam), activeFaceDir q barLam x⟫_ℝ = -e_PASA(x)^2`. -/
theorem inner_grad_activeFaceDir (P : NLProblem n ℓ m) (q : ℝ)
    (barLam : EuclideanSpace ℝ (Fin ℓ)) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪∇ (fun z ↦ P.augLagrangian q z barLam) x, P.activeFaceDir q barLam x⟫_ℝ =
      -(P.pasaLocalError q barLam x) ^ 2 := by
  let g := ∇ (fun z ↦ P.augLagrangian q z barLam) x
  let p := (P.activeNullspace x).starProjection g
  have hp_orth : ⟪g - p, p⟫_ℝ = 0 :=
    (P.activeNullspace x).starProjection_inner_eq_zero g p
      ((P.activeNullspace x).starProjection_apply_mem g)
  have hgp : ⟪g, p⟫_ℝ = ‖p‖ ^ 2 := by
    rwa [inner_sub_left, real_inner_self_eq_norm_sq, sub_eq_zero] at hp_orth
  rw [activeFaceDir_def, inner_neg_right, pasaLocalError_def]
  change -⟪g, p⟫_ℝ = -‖p‖ ^ 2
  rw [hgp]

/-- Active-face stationarity characterization: `e_PASA(x) = 0` iff `∇_x L_q(x, barLam)` is
orthogonal to `P.activeNullspace x`. -/
theorem pasaLocalError_eq_zero_iff (P : NLProblem n ℓ m) (q : ℝ)
    (barLam : EuclideanSpace ℝ (Fin ℓ)) (x : EuclideanSpace ℝ (Fin n)) :
    P.pasaLocalError q barLam x = 0 ↔
      ∀ d ∈ P.activeNullspace x, ⟪∇ (fun z ↦ P.augLagrangian q z barLam) x, d⟫_ℝ = 0 := by
  rw [pasaLocalError_def, norm_eq_zero, (P.activeNullspace x).starProjection_apply_eq_zero_iff,
    Submodule.mem_orthogonal]
  exact ⟨fun h d hd ↦ real_inner_comm d _ ▸ h d hd, fun h d hd ↦ real_inner_comm _ d ▸ h d hd⟩

/-- On the active face, `E_{m,0}(x, barLam + 2 q h(x), μ(x, 1)) ≤ e_PASA(x) * ‖y(x, 1) - x‖`
whenever `P.activeSet x ⊆ P.activeSet (P.pasaProj hne q barLam x 1)`. -/
theorem errorMult0_le_pasaLocalError_mul_norm_sub (P : NLProblem n ℓ m) (hne : P.omega.Nonempty)
    (q : ℝ) (barLam : EuclideanSpace ℝ (Fin ℓ)) {x : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ P.f x) (hh : DifferentiableAt ℝ P.h x)
    (hsub : P.activeSet x ⊆ P.activeSet (P.pasaProj hne q barLam x 1)) :
    P.errorMult0 x (barLam + (2 * q) • P.h x) (P.pasaMultiplier hne q barLam x 1) ≤
      P.pasaLocalError q barLam x * ‖P.pasaProj hne q barLam x 1 - x‖ := by
  let g := ∇ (fun z ↦ P.augLagrangian q z barLam) x
  let y := P.pasaProj hne q barLam x 1
  let p := (P.activeNullspace x).starProjection g
  have hmem : x - y ∈ P.activeNullspace x := fun i hi ↦ by
    have hrx := P.mem_activeSet_iff.1 hi
    have hry := P.mem_activeSet_iff.1 (hsub hi)
    rw [inner_sub_right]
    linarith [P.r_apply_eq_inner x i, P.r_apply_eq_inner y i]
  have horth : ⟪g - p, x - y⟫_ℝ = 0 :=
    (P.activeNullspace x).starProjection_inner_eq_zero g (x - y) hmem
  have heq : ⟪g, x - y⟫_ℝ = ⟪p, x - y⟫_ℝ := by rwa [inner_sub_left, sub_eq_zero] at horth
  rw [P.errorMult0_pasaMultiplier_one_eq hne q barLam hf hh, ← inner_neg_right,
    show -(y - x) = x - y by abel, heq, pasaLocalError_def, norm_sub_rev]
  exact real_inner_le_norm p (x - y)

/-- Stationarity equivalence between arbitrary positive step sizes `α > 0` and unit step `α = 1`
at any point `x`. -/
theorem pasaProj_eq_self_iff_one (P : NLProblem n ℓ m) (hne : P.omega.Nonempty) (q : ℝ)
    (barLam : EuclideanSpace ℝ (Fin ℓ)) (x : EuclideanSpace ℝ (Fin n)) {α : ℝ} (hα : 0 < α) :
    P.pasaProj hne q barLam x α = x ↔ P.pasaProj hne q barLam x 1 = x := by
  have haux : ∀ {a b : ℝ}, 0 < a → 0 < b → P.pasaProj hne q barLam x a = x →
      P.pasaProj hne q barLam x b = x := fun {a b} ha hb h ↦ by
    rcases le_or_gt a b with hle | hgt
    · have hp5 := P.norm_pasaProj_sub_div_anti hne q barLam x ha hle
      rw [h, sub_self, norm_zero, zero_div] at hp5
      have hdiv0 := le_antisymm hp5 (div_nonneg (norm_nonneg _) hb.le)
      exact sub_eq_zero.1 (norm_eq_zero.1 ((div_eq_zero_iff.1 hdiv0).resolve_right hb.ne'))
    · have hp4 := P.norm_pasaProj_sub_mono hne q barLam x hb hgt.le
      rw [h, sub_self, norm_zero] at hp4
      exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm hp4 (norm_nonneg _)))
  exact ⟨haux hα zero_lt_one, haux zero_lt_one hα⟩

end NLProblem

/-! ### 3. Nonmonotone Gradient Projection Algorithm (NGPA) -/

/-- Accepted-step lower bound `min 1 (η * c) ≤ η ^ backtrackArmijoExp φ η δ D` when Armijo holds
on `(0, min 1 c]` for `c > 0` and `0 < η < 1`. -/
theorem min_one_mul_le_pow_backtrackArmijoExp_of_min_one {φ : ℝ → ℝ} {η δ D c : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (hc : 0 < c)
    (harm : ∀ α ∈ Ioc 0 (min 1 c), φ α ≤ φ 0 + δ * α * D) :
    (∃ ℓ : ℕ, φ (η ^ ℓ) ≤ φ 0 + δ * η ^ ℓ * D) ∧
      min 1 (η * c) ≤ η ^ Optimization.backtrackArmijoExp φ η δ D := by
  obtain ⟨hex, hlb⟩ :=
    Optimization.min_one_mul_le_pow_backtrackArmijoExp hη0 hη1 (lt_min zero_lt_one hc) harm
  refine ⟨hex, ?_⟩
  rcases le_or_gt 1 c with h1c | hc1
  · have h1_mem : (1 : ℝ) ∈ Ioc 0 (min 1 c) := ⟨zero_lt_one, le_min le_rfl h1c⟩
    have hj0 : Optimization.backtrackArmijoExp φ η δ D = 0 :=
      Optimization.backtrackArmijoExp_eq_zero (by simpa using harm 1 h1_mem)
    rw [hj0, pow_zero]
    exact min_le_left _ _
  · rwa [min_eq_right hc1.le] at hlb

/-- Any nonnegative real sequence visiting `(−∞, τ)` frequently for every `τ > 0` is cobounded for
`liminf` and has `Filter.liminf u atTop = 0`. -/
theorem liminf_eq_zero_of_nonneg_of_frequently_lt {u : ℕ → ℝ}
    (hu_nn : ∀ i, 0 ≤ u i) (hfreq : ∀ ⦃τ : ℝ⦄, 0 < τ → ∃ᶠ i in atTop, u i < τ) :
    Filter.liminf u atTop = 0 := by
  rw [Filter.liminf_eq]
  refine IsGreatest.csSup_eq ⟨Eventually.of_forall hu_nn, fun a ha ↦ ?_⟩
  by_contra hpos
  push Not at hpos
  obtain ⟨i, hlt, hle⟩ := ((hfreq hpos).and_eventually ha).exists
  linarith

/-- Nonmonotone reference value `F_i^r = max_{0 ≤ j < min (i + 1) M} F(u_{i - j})` over the
memory window `[max 0 (i + 1 - M), i]` for `M ≥ 1`. -/
def ngpaRefVal {E : Type*} (F : E → ℝ) (u : ℕ → E) (M i : ℕ) (hM : 1 ≤ M) : ℝ :=
  (Finset.range (min (i + 1) M)).sup'
    (Finset.nonempty_range_iff.2 (lt_min (Nat.succ_pos i) hM).ne')
    fun j ↦ F (u (i - j))

theorem ngpaRefVal_def {E : Type*} (F : E → ℝ) (u : ℕ → E) (M i : ℕ) (hM : 1 ≤ M) :
    ngpaRefVal F u M i hM =
      (Finset.range (min (i + 1) M)).sup'
        (Finset.nonempty_range_iff.2 (lt_min (Nat.succ_pos i) hM).ne')
        fun j ↦ F (u (i - j)) := rfl

/-- For unit memory `M = 1`, the nonmonotone reference value equals `F (u i)`. -/
@[simp] theorem ngpaRefVal_one {E : Type*} (F : E → ℝ) (u : ℕ → E) (i : ℕ) :
    ngpaRefVal F u 1 i le_rfl = F (u i) := by
  simp [ngpaRefVal_def]

/-- Pointwise bound `F (u i) ≤ ngpaRefVal F u M i hM`. -/
theorem le_ngpaRefVal_self {E : Type*} (F : E → ℝ) (u : ℕ → E) (M i : ℕ) (hM : 1 ≤ M) :
    F (u i) ≤ ngpaRefVal F u M i hM := by
  have hmem : 0 ∈ Finset.range (min (i + 1) M) := Finset.mem_range.2 (lt_min (Nat.succ_pos i) hM)
  simpa only [Nat.sub_zero, ngpaRefVal_def] using Finset.le_sup' (f := fun j ↦ F (u (i - j))) hmem

/-- Attainment of `ngpaRefVal F u M i hM` at some window index `k ≤ i` with `i < k + M`. -/
theorem ngpaRefVal_mem_range {E : Type*} (F : E → ℝ) (u : ℕ → E) (M i : ℕ) (hM : 1 ≤ M) :
    ∃ k ≤ i, i < k + M ∧ ngpaRefVal F u M i hM = F (u k) := by
  obtain ⟨j, hj, hsup⟩ := Finset.exists_mem_eq_sup'
    (Finset.nonempty_range_iff.2 (lt_min (Nat.succ_pos i) hM).ne') (fun j ↦ F (u (i - j)))
  have hj' : j < i + 1 ∧ j < M := lt_min_iff.1 (Finset.mem_range.1 hj)
  exact ⟨i - j, Nat.sub_le i j, by omega, by rw [ngpaRefVal_def, hsup]⟩

/-- Upper bound on `ngpaRefVal` from a uniform bound on `[0, i]`. -/
theorem ngpaRefVal_le_of_window {E : Type*} {F : E → ℝ} {u : ℕ → E} {M i : ℕ} {hM : 1 ≤ M}
    {C : ℝ} (hC : ∀ k ≤ i, F (u k) ≤ C) : ngpaRefVal F u M i hM ≤ C := by
  rw [ngpaRefVal_def]
  exact Finset.sup'_le _ _ fun j _ ↦ hC (i - j) (Nat.sub_le i j)

/-- Nonmonotone Armijo line-search objective returning `Fref` at `s = 0` and `F (x + s • d)` for
`s ≠ 0`. -/
def ngpaLineObj {E : Type*} [Add E] [SMul ℝ E] (F : E → ℝ) (x d : E) (Fref s : ℝ) : ℝ := by
  classical
  exact if s = 0 then Fref else F (x + s • d)

@[simp] theorem ngpaLineObj_zero {E : Type*} [Add E] [SMul ℝ E]
    (F : E → ℝ) (x d : E) (Fref : ℝ) :
    ngpaLineObj F x d Fref 0 = Fref := by
  classical simp [ngpaLineObj]

theorem ngpaLineObj_of_ne_zero {E : Type*} [Add E] [SMul ℝ E]
    (F : E → ℝ) (x d : E) (Fref : ℝ) {s : ℝ} (hs : s ≠ 0) :
    ngpaLineObj F x d Fref s = F (x + s • d) := by
  classical simp [ngpaLineObj, hs]

/-- Concrete nonmonotone Armijo backtracking exponent for NGPA at iterate `i`. -/
def ngpaBacktrackExp {n ℓ m : ℕ} (P : NLProblem n ℓ m) (hne : P.omega.Nonempty)
    (ν : EuclideanSpace ℝ (Fin ℓ)) (q : ℝ) (u : ℕ → EuclideanSpace ℝ (Fin n))
    (M : ℕ) (hM : 1 ≤ M) (η δ α : ℝ) (i : ℕ) : ℕ :=
  let F : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ P.augLagrangian q z ν
  let Fref := ngpaRefVal F u M i hM
  let d := P.pasaProj hne q ν (u i) α - u i
  Optimization.backtrackArmijoExp (ngpaLineObj F (u i) d Fref) η δ ⟪∇ F (u i), d⟫_ℝ

theorem ngpaBacktrackExp_def {n ℓ m : ℕ} (P : NLProblem n ℓ m) (hne : P.omega.Nonempty)
    (ν : EuclideanSpace ℝ (Fin ℓ)) (q : ℝ) (u : ℕ → EuclideanSpace ℝ (Fin n))
    (M : ℕ) (hM : 1 ≤ M) (η δ α : ℝ) (i : ℕ) :
    ngpaBacktrackExp P hne ν q u M hM η δ α i =
      Optimization.backtrackArmijoExp
        (ngpaLineObj (fun z ↦ P.augLagrangian q z ν) (u i) (P.pasaProj hne q ν (u i) α - u i)
          (ngpaRefVal (fun z ↦ P.augLagrangian q z ν) u M i hM))
        η δ ⟪∇ (fun z ↦ P.augLagrangian q z ν) (u i), P.pasaProj hne q ν (u i) α - u i⟫_ℝ := rfl

/-- Acceptance inequality for `ngpaBacktrackExp` whenever `0 < η` and a valid Armijo exponent
exists. -/
theorem ngpaBacktrackExp_spec {n ℓ m : ℕ} (P : NLProblem n ℓ m) (hne : P.omega.Nonempty)
    (ν : EuclideanSpace ℝ (Fin ℓ)) (q : ℝ) (u : ℕ → EuclideanSpace ℝ (Fin n))
    (M : ℕ) (hM : 1 ≤ M) {η : ℝ} (hη0 : 0 < η) (δ α : ℝ) (i : ℕ)
    (hex : ∃ j : ℕ,
      P.augLagrangian q (u i + η ^ j • (P.pasaProj hne q ν (u i) α - u i)) ν ≤
        ngpaRefVal (fun z ↦ P.augLagrangian q z ν) u M i hM +
          δ * η ^ j *
            ⟪∇ (fun z ↦ P.augLagrangian q z ν) (u i),
              P.pasaProj hne q ν (u i) α - u i⟫_ℝ) :
    let F : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ P.augLagrangian q z ν
    let j := ngpaBacktrackExp P hne ν q u M hM η δ α i
    F (u i + η ^ j • (P.pasaProj hne q ν (u i) α - u i)) ≤
      ngpaRefVal F u M i hM +
        δ * η ^ j * ⟪∇ F (u i), P.pasaProj hne q ν (u i) α - u i⟫_ℝ := by
  intro F j
  let Fref := ngpaRefVal F u M i hM
  let d := P.pasaProj hne q ν (u i) α - u i
  let D := ⟪∇ F (u i), d⟫_ℝ
  let φ : ℝ → ℝ := ngpaLineObj F (u i) d Fref
  have hex' : ∃ ℓ : ℕ, φ (η ^ ℓ) ≤ φ 0 + δ * η ^ ℓ * D := by
    obtain ⟨ℓ, hℓ⟩ := hex
    refine ⟨ℓ, ?_⟩
    dsimp only [φ]
    rw [ngpaLineObj_of_ne_zero _ _ _ _ (pow_ne_zero ℓ hη0.ne'), ngpaLineObj_zero]
    exact hℓ
  have hspec : φ (η ^ j) ≤ φ 0 + δ * η ^ j * D := Optimization.backtrackArmijoExp_spec hex'
  dsimp only [φ] at hspec
  rwa [ngpaLineObj_of_ne_zero _ _ _ _ (pow_ne_zero j hη0.ne'), ngpaLineObj_zero] at hspec

/-- Step-length lower bound and Armijo acceptance for a single NGPA iteration under `(G1)` + `(G2)`
when `u i ∈ P.levelSetS u0 ν q` and `F_i^r ≤ F(u0)`. -/
theorem ngpa_armijo_step_exists {n ℓ m : ℕ} {P : NLProblem n ℓ m} (hne : P.omega.Nonempty)
    {u0 : EuclideanSpace ℝ (Fin n)} {u : ℕ → EuclideanSpace ℝ (Fin n)}
    {ν : EuclideanSpace ℝ (Fin ℓ)} {q αMin αMax Lmin dMax κ : ℝ}
    {M : ℕ} {hM : 1 ≤ M} {η δ α : ℝ} {i : ℕ}
    (hG1 : P.HasBoundG1 hne u0 ν q αMin αMax Lmin dMax)
    (hG2 : P.HasLipschitzGradG2 u0 ν q dMax κ)
    (huS : u i ∈ P.levelSetS u0 ν q)
    (hFref_le : ngpaRefVal (fun z ↦ P.augLagrangian q z ν) u M i hM ≤ P.augLagrangian q u0 ν)
    (hαMin : 0 < αMin) (hα : α ∈ Icc αMin αMax) (hη0 : 0 < η) (hη1 : η < 1) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hstat : P.pasaProj hne q ν (u i) α ≠ u i) :
    let F : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ P.augLagrangian q z ν
    let y := P.pasaProj hne q ν (u i) α
    let d := y - u i
    let D := ⟪∇ F (u i), d⟫_ℝ
    let j := ngpaBacktrackExp P hne ν q u M hM η δ α i
    let s := η ^ j
    D < 0 ∧
      min 1 (2 * η * (1 - δ) / (κ * αMax)) ≤ s ∧
      F (u i + s • d) ≤ ngpaRefVal F u M i hM + δ * s * D ∧
      u i + s • d ∈ P.levelSetS u0 ν q := by
  intro F y d D j s
  have hκ_pos : 0 < κ := hG2.1
  have hα_pos : 0 < α := hαMin.trans_le hα.1
  have hαMax_pos : 0 < αMax := hα_pos.trans_le hα.2
  have hd_le : ‖d‖ ≤ dMax := hG1.2.2 d ⟨u i, huS, α, hα, rfl⟩
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.2 (sub_ne_zero.2 hstat)
  have hp6 : ‖d‖ ^ 2 / α ≤ -D := P.norm_pasaProj_sub_sq_div_le hne q ν huS.1 hα_pos
  have hD_neg : D < 0 := by linarith [div_pos (sq_pos_of_pos hd_pos) hα_pos]
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, u i + t • d ∈ P.enlargedLevelSetS u0 ν q dMax := fun t ht ↦ by
    have hconv_mem : u i + t • d ∈ P.omega := by
      have heq : u i + t • d = (1 - t) • u i + t • y := by
        dsimp only [d]; rw [smul_sub, sub_smul, one_smul]; abel
      rw [heq]
      exact P.convex_omega huS.1 (P.pasaProj_mem_omega hne q ν (u i) α) (sub_nonneg.2 ht.2) ht.1
        (sub_add_cancel _ _)
    refine ⟨hconv_mem, u i, huS, ?_⟩
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg d)).trans (by simpa using hd_le)
  have hquad : ∀ t ∈ Icc (0 : ℝ) 1,
      F (u i + t • d) ≤ F (u i) + t * D + (κ / 2) * t ^ 2 * ‖d‖ ^ 2 := fun t ht ↦
    Optimization.descent_lemma_of_gradient_lipschitzOn_segment ht.1
      (fun r hr ↦ hseg r ⟨hr.1, hr.2.trans ht.2⟩)
      (fun z hz ↦ (P.hasGradientAt_augLagrangian q ν
        (hG2.2.1 z hz).1 (hG2.2.1 z hz).2).differentiableAt)
      hG2.2.2
  let Fref := ngpaRefVal F u M i hM
  let φ : ℝ → ℝ := ngpaLineObj F (u i) d Fref
  let c : ℝ := 2 * (1 - δ) / (κ * αMax)
  have hc_pos : 0 < c := div_pos (mul_pos two_pos (sub_pos.2 hδ1)) (mul_pos hκ_pos hαMax_pos)
  have harm_mono : ∀ t ∈ Ioc (0 : ℝ) (min 1 c), F (u i + t • d) ≤ F (u i) + δ * t * D := by
    intro t ht
    have ht1 : t ≤ 1 := ht.2.trans (min_le_left _ _)
    have ht_div : t ≤ 2 * (1 - δ) / (κ * αMax) := ht.2.trans (min_le_right _ _)
    have h1 : κ * t * ‖d‖ ^ 2 ≤ 2 * (1 - δ) * (-D) := by
      have hκα : κ * t ≤ 2 * (1 - δ) / αMax := by
        have hmul := mul_le_mul_of_nonneg_left ht_div hκ_pos.le
        have hrew : κ * (2 * (1 - δ) / (κ * αMax)) = 2 * (1 - δ) / αMax := by
          field_simp [hκ_pos.ne', hαMax_pos.ne']
        linarith
      have hα_neg : ‖d‖ ^ 2 ≤ αMax * (-D) := by
        have h1' : ‖d‖ ^ 2 ≤ α * (-D) := by linarith [(div_le_iff₀ hα_pos).1 hp6]
        exact h1'.trans (mul_le_mul_of_nonneg_right hα.2 (neg_nonneg.2 hD_neg.le))
      have hmul2 : (κ * t) * ‖d‖ ^ 2 ≤ (2 * (1 - δ) / αMax) * (αMax * (-D)) :=
        mul_le_mul hκα hα_neg (sq_nonneg _) (by positivity)
      have hrew2 : (2 * (1 - δ) / αMax) * (αMax * (-D)) = 2 * (1 - δ) * (-D) := by
        field_simp [hαMax_pos.ne']
      linarith
    have hq := hquad t ⟨ht.1.le, ht1⟩
    nlinarith [mul_le_mul_of_nonneg_left h1 ht.1.le]
  have harm_on : ∀ t ∈ Ioc (0 : ℝ) (min 1 c), φ t ≤ φ 0 + δ * t * D := fun t ht ↦ by
    dsimp only [φ]
    rw [ngpaLineObj_of_ne_zero _ _ _ _ ht.1.ne', ngpaLineObj_zero]
    linarith [harm_mono t ht, le_ngpaRefVal_self F u M i hM]
  obtain ⟨hex_φ, hs_lb⟩ := min_one_mul_le_pow_backtrackArmijoExp_of_min_one hη0 hη1 hc_pos harm_on
  have hex : ∃ ℓ : ℕ, F (u i + η ^ ℓ • d) ≤ Fref + δ * η ^ ℓ * D := by
    obtain ⟨ℓ, hℓ⟩ := hex_φ
    refine ⟨ℓ, ?_⟩
    dsimp only [φ] at hℓ
    rwa [ngpaLineObj_of_ne_zero _ _ _ _ (pow_ne_zero ℓ hη0.ne'), ngpaLineObj_zero] at hℓ
  have hs_arm : F (u i + s • d) ≤ Fref + δ * s * D :=
    ngpaBacktrackExp_spec P hne ν q u M hM hη0 δ α i hex
  have hs_nonneg : 0 ≤ s := pow_nonneg hη0.le _
  have hs_le1 : s ≤ 1 := pow_le_one₀ hη0.le hη1.le
  have hmem_omega : u i + s • d ∈ P.omega := (hseg s ⟨hs_nonneg, hs_le1⟩).1
  have hdec_nonpos : δ * s * D ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hδ0.le hs_nonneg) hD_neg.le
  have hFref_le' : Fref ≤ F u0 := hFref_le
  have hmem_next : u i + s • d ∈ P.levelSetS u0 ν q := ⟨hmem_omega, by dsimp [F] at *; linarith⟩
  have hlb_eq : min 1 (η * c) = min 1 (2 * η * (1 - δ) / (κ * αMax)) := by
    dsimp only [c]; congr 1; ring
  exact ⟨hD_neg, hlb_eq ▸ hs_lb, hs_arm, hmem_next⟩

/-- **Grippo–Lampariello–Lucidi / Hager–Zhang nonmonotone window contradiction**:
if a sequence `val : ℕ → ℝ` satisfies `val (i + 1) ≤ max_{0 ≤ j < min (i+1) M} val (i - j) - ε`
for all `i ≥ i₀` with `M ≥ 1` and `ε > 0`, then `val` cannot be bounded below. -/
theorem not_bddBelow_of_nonmonotone_decrease {val : ℕ → ℝ} {M i₀ : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (hε : 0 < ε)
    (hdec : ∀ i, i₀ ≤ i → val (i + 1) ≤ ngpaRefVal (fun x : ℝ ↦ x) val M i hM - ε)
    (hlb : ∃ Lmin : ℝ, ∀ i, Lmin ≤ val i) : False := by
  obtain ⟨Lmin, hLmin⟩ := hlb
  let Fref := fun i ↦ ngpaRefVal (fun x : ℝ ↦ x) val M i hM
  have hFref_step : ∀ i, i₀ ≤ i → Fref (i + 1) ≤ Fref i := fun i hi ↦ by
    dsimp only [Fref, ngpaRefVal]
    refine Finset.sup'_le _ _ fun j hj ↦ ?_
    rw [Finset.mem_range, lt_min_iff] at hj
    rcases j with _ | j'
    · have h1 := hdec i hi
      dsimp only [ngpaRefVal] at h1
      simpa using h1.trans (sub_le_self _ hε.le)
    · have hj' : j' < min (i + 1) M := by omega
      rw [show i + 1 - (j' + 1) = i - j' by omega]
      exact Finset.le_sup' (f := fun k ↦ val (i - k)) (Finset.mem_range.2 hj')
  have hFref_mono : ∀ a b, i₀ ≤ a → a ≤ b → Fref b ≤ Fref a := fun a b ha hab ↦ by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction t with
    | zero => simp
    | succ t ih => exact (hFref_step (a + t) (by omega)).trans (ih (by omega))
  have hFref_drop : ∀ k, i₀ ≤ k → Fref (k + M) ≤ Fref k - ε := fun k hk ↦ by
    dsimp only [Fref, ngpaRefVal]
    refine Finset.sup'_le _ _ fun j hj ↦ ?_
    rw [Finset.mem_range, lt_min_iff] at hj
    let s : ℕ := k + M - j - 1
    have hks : k ≤ s := by omega
    rw [show k + M - j = s + 1 by omega]
    exact (hdec s (hk.trans hks)).trans (sub_le_sub_right (hFref_mono k s hk hks) ε)
  have hiter : ∀ t : ℕ, Fref (i₀ + t * M) ≤ Fref i₀ - (t : ℝ) * ε := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [show i₀ + (t + 1) * M = (i₀ + t * M) + M by ring]
      have hdrop := hFref_drop (i₀ + t * M) (Nat.le_add_right _ _)
      have hcast : ((t + 1 : ℕ) : ℝ) * ε = (t : ℝ) * ε + ε := by push_cast; ring
      linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((Fref i₀ - Lmin) / ε)
  have hN_mul : Fref i₀ - Lmin < (N : ℝ) * ε := (div_lt_iff₀ hε).1 hN
  have hlow : Lmin ≤ Fref (i₀ + N * M) :=
    (hLmin (i₀ + N * M)).trans (le_ngpaRefVal_self (fun x : ℝ ↦ x) val M (i₀ + N * M) hM)
  linarith [hiter N]

/-- Algorithmic trace of the **Nonmonotone Gradient Projection Algorithm (NGPA)** applied to
`min_{x ∈ P.omega} L_q(x, ν)` starting from `u 0 ∈ P.omega`, with memory `M ≥ 1`, Armijo shrinkage
`η ∈ (0, 1)`, sufficient decrease `δ ∈ (0, 1)`, and spectral steps `α i ∈ [αMin, αMax]`. -/
structure NGPATrace {n ℓ m : ℕ} (P : NLProblem n ℓ m) (hne : P.omega.Nonempty)
    (ν : EuclideanSpace ℝ (Fin ℓ)) (q : ℝ) where
  /-- Primal iterate sequence `u_i ∈ ℝ^n`. -/
  u : ℕ → EuclideanSpace ℝ (Fin n)
  /-- Spectral gradient-projection step parameters `α_i`. -/
  α : ℕ → ℝ
  /-- Nonmonotone Armijo lookback window length `M`. -/
  M : ℕ
  /-- Lower bound on spectral step parameters. -/
  αMin : ℝ
  /-- Upper bound on spectral step parameters. -/
  αMax : ℝ
  /-- Geometric backtracking contraction factor `η ∈ (0, 1)`. -/
  η : ℝ
  /-- Armijo sufficient-decrease parameter `δ ∈ (0, 1)`. -/
  δ : ℝ
  /-- Positive window size `1 ≤ M`. -/
  hM : 1 ≤ M
  /-- Strict positivity `0 < αMin`. -/
  hαMin : 0 < αMin
  /-- Spectral safeguarding `α_i ∈ [αMin, αMax]`. -/
  hα_mem : ∀ i, α i ∈ Icc αMin αMax
  /-- Strict positivity `0 < η`. -/
  hη0 : 0 < η
  /-- Strict contraction `η < 1`. -/
  hη1 : η < 1
  /-- Strict positivity `0 < δ`. -/
  hδ0 : 0 < δ
  /-- Strict upper bound `δ < 1`. -/
  hδ1 : δ < 1
  /-- Initial polyhedral feasibility `u_0 ∈ P.omega`. -/
  hu0 : u 0 ∈ P.omega
  /-- Nonmonotone Armijo gradient-projection update law. -/
  hstep : ∀ i,
    u (i + 1) =
      u i + (η ^ ngpaBacktrackExp P hne ν q u M hM η δ (α i) i) •
        (P.pasaProj hne q ν (u i) (α i) - u i)

namespace NGPATrace

variable {n ℓ m : ℕ} {P : NLProblem n ℓ m} {hne : P.omega.Nonempty}
  {ν : EuclideanSpace ℝ (Fin ℓ)} {q : ℝ}

/-- Canonical execution trace of NGPA for any lookback window `M ≥ 1` starting from `u₀ ∈ P.omega`
with safeguarded spectral steps `α_i ∈ [αMin, αMax]`, `η ∈ (0, 1)`, and `δ ∈ (0, 1)`. -/
def ofInitial (P : NLProblem n ℓ m) (hne : P.omega.Nonempty) (ν : EuclideanSpace ℝ (Fin ℓ))
    (q : ℝ) (u₀ : EuclideanSpace ℝ (Fin n)) (hu₀ : u₀ ∈ P.omega) (M : ℕ) (hM : 1 ≤ M)
    (α : ℕ → ℝ) {αMin αMax η δ : ℝ} (hαMin : 0 < αMin) (hα_mem : ∀ i, α i ∈ Icc αMin αMax)
    (hη0 : 0 < η) (hη1 : η < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) : NGPATrace P hne ν q :=
  let stepHist (k : ℕ) (prev : ℕ → EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n) :=
    Function.update prev (k + 1)
      (prev k + (η ^ ngpaBacktrackExp P hne ν q prev M hM η δ (α k) k) •
        (P.pasaProj hne q ν (prev k) (α k) - prev k))
  let uHist : ℕ → ℕ → EuclideanSpace ℝ (Fin n) := fun i ↦ Nat.rec (fun _ ↦ u₀) stepHist i
  let u : ℕ → EuclideanSpace ℝ (Fin n) := fun i ↦ uHist i i
  have hhist : ∀ i k, k ≤ i → uHist i k = u k := fun i ↦ by
    induction i with
    | zero => intro k hk; rw [Nat.le_zero.1 hk]
    | succ i ih =>
      intro k hk; rcases Nat.le_succ_iff.1 hk with hle | rfl
      · change stepHist i (uHist i) k = u k
        dsimp only [stepHist]; rw [Function.update_of_ne (by omega)]; exact ih k hle
      · rfl
  { u := u, α := α, M := M, αMin := αMin, αMax := αMax, η := η, δ := δ,
    hM := hM, hαMin := hαMin, hα_mem := hα_mem, hη0 := hη0, hη1 := hη1,
    hδ0 := hδ0, hδ1 := hδ1, hu0 := hu₀,
    hstep := fun i ↦ by
      have href : ngpaRefVal (fun z ↦ P.augLagrangian q z ν) (uHist i) M i hM =
          ngpaRefVal (fun z ↦ P.augLagrangian q z ν) u M i hM := by
        rw [ngpaRefVal_def, ngpaRefVal_def]
        exact Finset.sup'_congr _ rfl fun j _ ↦ by rw [hhist i (i - j) (Nat.sub_le i j)]
      have hexp : ngpaBacktrackExp P hne ν q (uHist i) M hM η δ (α i) i =
          ngpaBacktrackExp P hne ν q u M hM η δ (α i) i := by
        rw [ngpaBacktrackExp_def, ngpaBacktrackExp_def, hhist i i le_rfl, href]
      change stepHist i (uHist i) (i + 1) = _
      dsimp only [stepHist]; rw [Function.update_self, hhist i i le_rfl, hexp] }

@[simp] theorem ofInitial_u_zero (P : NLProblem n ℓ m) (hne : P.omega.Nonempty)
    (ν : EuclideanSpace ℝ (Fin ℓ)) (q : ℝ) (u₀ : EuclideanSpace ℝ (Fin n)) (hu₀ : u₀ ∈ P.omega)
    (M : ℕ) (hM : 1 ≤ M) (α : ℕ → ℝ) {αMin αMax η δ : ℝ} (hαMin : 0 < αMin)
    (hα_mem : ∀ i, α i ∈ Icc αMin αMax) (hη0 : 0 < η) (hη1 : η < 1) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) :
    (ofInitial P hne ν q u₀ hu₀ M hM α hαMin hα_mem hη0 hη1 hδ0 hδ1).u 0 = u₀ := rfl

/-- Level-set invariance `T.u i ∈ P.levelSetS (T.u 0) ν q` along an NGPA trace. -/
theorem mem_levelSetS (T : NGPATrace P hne ν q) {Lmin dMax κ : ℝ}
    (hG1 : P.HasBoundG1 hne (T.u 0) ν q T.αMin T.αMax Lmin dMax)
    (hG2 : P.HasLipschitzGradG2 (T.u 0) ν q dMax κ) (i : ℕ) :
    T.u i ∈ P.levelSetS (T.u 0) ν q := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases i with _ | m
    · exact P.self_mem_levelSetS T.hu0 ν q
    · have hm : ∀ k ≤ m, T.u k ∈ P.levelSetS (T.u 0) ν q := fun k hk ↦ ih k (Nat.lt_succ_of_le hk)
      have hFref : ngpaRefVal (fun z ↦ P.augLagrangian q z ν) T.u T.M m T.hM ≤
          P.augLagrangian q (T.u 0) ν := ngpaRefVal_le_of_window fun k hk ↦ (hm k hk).2
      by_cases hfix : P.pasaProj hne q ν (T.u m) (T.α m) = T.u m
      · rw [T.hstep m, hfix, sub_self, smul_zero, add_zero]; exact hm m le_rfl
      · rw [T.hstep m]
        exact (ngpa_armijo_step_exists hne hG1 hG2 (hm m le_rfl) hFref T.hαMin (T.hα_mem m)
          T.hη0 T.hη1 T.hδ0 T.hδ1 hfix).2.2.2

/-- Every NGPA iterate remains in the initial level set `P.levelSetS (T.u 0) ν q` (and hence in
`P.omega`) and satisfies the Armijo step-length lower bound and nonmonotone decrease inequality
under `(G1)` + `(G2)`. -/
theorem mem_levelSetS_and_armijo_bound (T : NGPATrace P hne ν q) {Lmin dMax κ : ℝ}
    (hG1 : P.HasBoundG1 hne (T.u 0) ν q T.αMin T.αMax Lmin dMax)
    (hG2 : P.HasLipschitzGradG2 (T.u 0) ν q dMax κ) (i : ℕ) :
    (∀ k ≤ i, T.u k ∈ P.levelSetS (T.u 0) ν q) ∧
      ((P.pasaProj hne q ν (T.u i) (T.α i) = T.u i ∧ T.u (i + 1) = T.u i) ∨
        (P.pasaProj hne q ν (T.u i) (T.α i) ≠ T.u i ∧
          min 1 (2 * T.η * (1 - T.δ) / (κ * T.αMax)) ≤
            T.η ^ ngpaBacktrackExp P hne ν q T.u T.M T.hM T.η T.δ (T.α i) i ∧
          P.augLagrangian q (T.u (i + 1)) ν ≤
            ngpaRefVal (fun z ↦ P.augLagrangian q z ν) T.u T.M i T.hM +
              T.δ * T.η ^ ngpaBacktrackExp P hne ν q T.u T.M T.hM T.η T.δ (T.α i) i *
                ⟪∇ (fun z ↦ P.augLagrangian q z ν) (T.u i),
                  P.pasaProj hne q ν (T.u i) (T.α i) - T.u i⟫_ℝ ∧
          T.u (i + 1) ∈ P.levelSetS (T.u 0) ν q)) := by
  have hm : ∀ k ≤ i, T.u k ∈ P.levelSetS (T.u 0) ν q := fun k _ ↦ T.mem_levelSetS hG1 hG2 k
  refine ⟨hm, ?_⟩
  by_cases hfix : P.pasaProj hne q ν (T.u i) (T.α i) = T.u i
  · exact Or.inl ⟨hfix, by rw [T.hstep i, hfix, sub_self, smul_zero, add_zero]⟩
  · have hFref : ngpaRefVal (fun z ↦ P.augLagrangian q z ν) T.u T.M i T.hM ≤
        P.augLagrangian q (T.u 0) ν := ngpaRefVal_le_of_window fun k hk ↦ (hm k hk).2
    obtain ⟨_, hs_lb, harm, hmem⟩ := ngpa_armijo_step_exists hne hG1 hG2
      (hm i le_rfl) hFref T.hαMin (T.hα_mem i) T.hη0 T.hη1 T.hδ0 T.hδ1 hfix
    exact Or.inr ⟨hfix, hs_lb, by rw [T.hstep i]; exact harm, by rw [T.hstep i]; exact hmem⟩

/-- Polyhedral feasibility `T.u i ∈ P.omega` along an NGPA trace. -/
theorem mem_omega (T : NGPATrace P hne ν q) {Lmin dMax κ : ℝ}
    (hG1 : P.HasBoundG1 hne (T.u 0) ν q T.αMin T.αMax Lmin dMax)
    (hG2 : P.HasLipschitzGradG2 (T.u 0) ν q dMax κ) (i : ℕ) :
    T.u i ∈ P.omega := (T.mem_levelSetS hG1 hG2 i).1

/-- Explicit accepted-step lower bound and nonmonotone Armijo decrease at non-stationary NGPA
iterates. -/
theorem armijo_step_lower_bound (T : NGPATrace P hne ν q) {Lmin dMax κ : ℝ}
    (hG1 : P.HasBoundG1 hne (T.u 0) ν q T.αMin T.αMax Lmin dMax)
    (hG2 : P.HasLipschitzGradG2 (T.u 0) ν q dMax κ) {i : ℕ}
    (hfix : P.pasaProj hne q ν (T.u i) (T.α i) ≠ T.u i) :
    min 1 (2 * T.η * (1 - T.δ) / (κ * T.αMax)) ≤
      T.η ^ ngpaBacktrackExp P hne ν q T.u T.M T.hM T.η T.δ (T.α i) i ∧
    P.augLagrangian q (T.u (i + 1)) ν ≤
      ngpaRefVal (fun z ↦ P.augLagrangian q z ν) T.u T.M i T.hM +
        T.δ * T.η ^ ngpaBacktrackExp P hne ν q T.u T.M T.hM T.η T.δ (T.α i) i *
          ⟪∇ (fun z ↦ P.augLagrangian q z ν) (T.u i),
            P.pasaProj hne q ν (T.u i) (T.α i) - T.u i⟫_ℝ := by
  rcases (T.mem_levelSetS_and_armijo_bound hG1 hG2 i).2 with ⟨h0, _⟩ | ⟨_, hlb, harm, _⟩
  · exact absurd h0 hfix
  · exact ⟨hlb, harm⟩

/-- Under `(G1)` and `(G2)`, for every `τ > 0` the NGPA multiplier error estimator
`E_{m,0}(u_i, ν + 2 q h(u_i), μ(u_i, 1))` falls strictly below `τ` infinitely often. -/
theorem frequently_errorMult0_lt (T : NGPATrace P hne ν q) {Lmin dMax κ : ℝ}
    (hG1 : P.HasBoundG1 hne (T.u 0) ν q T.αMin T.αMax Lmin dMax)
    (hG2 : P.HasLipschitzGradG2 (T.u 0) ν q dMax κ) {τ : ℝ} (hτ_pos : 0 < τ) :
    ∃ᶠ i in atTop, P.errorMult0 (T.u i) (ν + (2 * q) • P.h (T.u i))
      (P.pasaMultiplier hne q ν (T.u i) 1) < τ := by
  let em : ℕ → ℝ := fun i ↦
    P.errorMult0 (T.u i) (ν + (2 * q) • P.h (T.u i)) (P.pasaMultiplier hne q ν (T.u i) 1)
  by_contra hnot_freq
  rw [Filter.not_frequently] at hnot_freq; simp only [not_lt] at hnot_freq
  obtain ⟨i₀, hi₀⟩ := Filter.eventually_atTop.1 hnot_freq
  let c : ℝ := min 1 (2 * T.η * (1 - T.δ) / (κ * T.αMax))
  have hα_pos : ∀ i, 0 < T.α i := fun i ↦ T.hαMin.trans_le (T.hα_mem i).1
  have hαMax_pos : 0 < T.αMax := (hα_pos 0).trans_le (T.hα_mem 0).2
  have hc_pos : 0 < c := lt_min zero_lt_one
    (div_pos (mul_pos (mul_pos two_pos T.hη0) (sub_pos.2 T.hδ1)) (mul_pos hG2.1 hαMax_pos))
  let ε : ℝ := T.δ * c * (min 1 T.αMin * τ)
  have hε_pos : 0 < ε :=
    mul_pos (mul_pos T.hδ0 hc_pos) (mul_pos (lt_min zero_lt_one T.hαMin) hτ_pos)
  have hdec : ∀ i, i₀ ≤ i → P.augLagrangian q (T.u (i + 1)) ν ≤
      ngpaRefVal (fun x : ℝ ↦ x) (fun k ↦ P.augLagrangian q (T.u k) ν) T.M i T.hM - ε := by
    intro i hi
    have hem_ge : τ ≤ em i := hi₀ i hi
    have hmem_i : T.u i ∈ P.levelSetS (T.u 0) ν q := T.mem_levelSetS hG1 hG2 i
    have hdiff_i := hG2.2.1 (T.u i)
      (P.levelSetS_subset_enlargedLevelSetS (T.u 0) ν q hG1.1 hmem_i)
    have hne_proj : P.pasaProj hne q ν (T.u i) (T.α i) ≠ T.u i := fun hfix ↦ by
      rw [P.pasaProj_eq_self_iff_one hne q ν (T.u i) (hα_pos i),
        ← P.errorMult0_pasaMultiplier_one_eq_zero_iff hne q ν hmem_i.1 hdiff_i.1 hdiff_i.2] at hfix
      linarith
    obtain ⟨hs_lb, harm⟩ := T.armijo_step_lower_bound hG1 hG2 hne_proj
    have hdescent := P.min_one_mul_errorMult0_le_neg_inner hne q ν hmem_i.1 T.hαMin
      (T.hα_mem i).1 hdiff_i.1 hdiff_i.2
    have hdesc_neg : ⟪∇ (fun z ↦ P.augLagrangian q z ν) (T.u i),
        P.pasaProj hne q ν (T.u i) (T.α i) - T.u i⟫_ℝ ≤ -(min 1 T.αMin * τ) := by
      linarith [mul_le_mul_of_nonneg_left hem_ge (le_min zero_le_one T.hαMin.le)]
    let j := ngpaBacktrackExp P hne ν q T.u T.M T.hM T.η T.δ (T.α i) i
    have hs_nn : 0 ≤ T.η ^ j := pow_nonneg T.hη0.le j
    have h1 := mul_le_mul_of_nonneg_left hdesc_neg (mul_nonneg T.hδ0.le hs_nn)
    have h2 : T.δ * c * (min 1 T.αMin * τ) ≤ T.δ * T.η ^ j * (min 1 T.αMin * τ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs_lb T.hδ0.le)
        (mul_nonneg (le_min zero_le_one T.hαMin.le) hτ_pos.le)
    have href_eq : ngpaRefVal (fun z ↦ P.augLagrangian q z ν) T.u T.M i T.hM =
        ngpaRefVal (fun x : ℝ ↦ x) (fun k ↦ P.augLagrangian q (T.u k) ν) T.M i T.hM := rfl
    rw [href_eq] at harm; dsimp only [ε]; linarith
  exact not_bddBelow_of_nonmonotone_decrease T.hM hε_pos hdec
    ⟨Lmin, fun i ↦ hG1.2.1 (T.u i) (T.mem_levelSetS hG1 hG2 i)⟩

/-- **Global convergence of NGPA**: under `(G1)` and `(G2)` at `(u₀, ν, q)` with `u₀ ∈ P.omega`,
NGPA satisfies `liminf_{i → ∞} E_{m,0}(u_i, ν + 2 q h(u_i), μ(u_i, 1)) = 0`, and either reaches a
stationary iterate (`E_{m,0} = 0`) at a finite index or maintains `0 < E_{m,0}` at all iterates
while `liminf E_{m,0} = 0`. -/
theorem liminf_errorMult0_eq_zero (T : NGPATrace P hne ν q) {Lmin dMax κ : ℝ}
    (hG1 : P.HasBoundG1 hne (T.u 0) ν q T.αMin T.αMax Lmin dMax)
    (hG2 : P.HasLipschitzGradG2 (T.u 0) ν q dMax κ) :
    Filter.liminf (fun i ↦
      P.errorMult0 (T.u i) (ν + (2 * q) • P.h (T.u i))
        (P.pasaMultiplier hne q ν (T.u i) 1)) atTop = 0 ∧
    ((∃ i, P.errorMult0 (T.u i) (ν + (2 * q) • P.h (T.u i))
        (P.pasaMultiplier hne q ν (T.u i) 1) = 0) ∨
      ∀ i, 0 < P.errorMult0 (T.u i) (ν + (2 * q) • P.h (T.u i))
        (P.pasaMultiplier hne q ν (T.u i) 1)) := by
  let em : ℕ → ℝ := fun i ↦
    P.errorMult0 (T.u i) (ν + (2 * q) • P.h (T.u i)) (P.pasaMultiplier hne q ν (T.u i) 1)
  have hem_nn : ∀ i, 0 ≤ em i := fun i ↦
    P.errorMult0_nonneg (P.pasaMultiplier_one_mem_domainD0 hne q ν _ (T.mem_omega hG1 hG2 i))
  refine ⟨liminf_eq_zero_of_nonneg_of_frequently_lt hem_nn fun _ hτ ↦
    T.frequently_errorMult0_lt hG1 hG2 hτ, ?_⟩
  by_cases hex : ∃ i, em i = 0
  · exact Or.inl hex
  · push Not at hex
    exact Or.inr fun i ↦ lt_of_le_of_ne (hem_nn i) (Ne.symm (hex i))

end NGPATrace

end Papers.arxiv_2107_07479
