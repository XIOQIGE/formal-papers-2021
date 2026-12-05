module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dang Quang A, Pham Huy Dien, Dang Quang
   Long, "Numerical solution of a nonlinear functional integro-differential equation",
   arXiv:2111.12826, https://arxiv.org/abs/2111.12826. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
- Title: Numerical solution of a nonlinear functional integro-differential equation
- Authors: Dang Quang A, Pham Huy Dien, Dang Quang Long
- Source: arXiv:2111.12826 (arXiv:2111.12826v1), https://arxiv.org/abs/2111.12826
- Copyright: Copyright © 2021 Dang Quang A, Pham Huy Dien, Dang Quang Long
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- Disclaimer: Provided without warranties of any kind (see CC BY 4.0, Section 5).
- Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
- Non-endorsement: Nothing herein implies endorsement by the original authors or licensor.
-/

public import Papers.arxiv_2111_12826.QuadratureRegularity

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Continuous and Discrete Iterative Methods and Convergence Analysis

Continuous successive approximations, discrete compound-trapezoidal iterative schemes (for both
homogeneous and non-homogeneous Navier boundary conditions), `C²` / `C⁶` regularity along the
continuous iterates, second-order `O(h²)` discretization error on the grid, and total error
estimates, formalized under standard Lean axioms for `arXiv:2111.12826v1`.

## Main declarations

* `Papers.arxiv_2111_12826.contIterPsi`, `Papers.arxiv_2111_12826.contIterU`,
  `Papers.arxiv_2111_12826.contIterY`, `Papers.arxiv_2111_12826.contIterV`,
  `Papers.arxiv_2111_12826.contIterZ`: continuous iteration `\eqref{iter1c}`–`\eqref{iter3c}`.
* `Papers.arxiv_2111_12826.iterFactorP`, `Papers.arxiv_2111_12826.iterInitDiffD`,
  `Papers.arxiv_2111_12826.contIter_convergence`: geometric convergence rate
  `‖u_m - u‖ ≤ M₀ p_m d` (Theorem 3).
* `Papers.arxiv_2111_12826.proposition1_contIter_smoothness`: regularity `ψ_m ∈ C²[0, 1]`,
  `u_m ∈ C⁶[0, 1]`, and `y_m, v_m, z_m ∈ C²[0, 1]` along the continuous iterates
  (Proposition 1).
* `Papers.arxiv_2111_12826.discIterPsi`, `Papers.arxiv_2111_12826.discIterU`,
  `Papers.arxiv_2111_12826.discIterY`, `Papers.arxiv_2111_12826.discIterV`,
  `Papers.arxiv_2111_12826.discIterZ`: discrete iteration `\eqref{iter1d}`–`\eqref{iter3d}`.
* `Papers.arxiv_2111_12826.discIterInhomPsi`, `Papers.arxiv_2111_12826.discIterInhomU`,
  `Papers.arxiv_2111_12826.discIterInhomY`, `Papers.arxiv_2111_12826.discIterInhomV`,
  `Papers.arxiv_2111_12826.discIterInhomZ`: non-homogeneous discrete iteration `\eqref{iter2da}`
  (Remark 1).
* `Papers.arxiv_2111_12826.proposition3_discrete_error`: `O(h²)` grid error bounds
  `‖Ψ_m - ψ_m‖ = O(h²)`, `‖U_m - u_m‖ = O(h²)`, `‖Y_m - y_m‖ = O(h²)`, `‖V_m - v_m‖ = O(h²)`,
  `‖Z_m - z_m‖ = O(h²)` (Proposition 3).
* `Papers.arxiv_2111_12826.theorem4_total_discrete_error`: total error estimate
  `‖U_m - u‖ ≤ M₀ p_m d + O(h²)` (Theorem 4).

## Source correspondence

* `ADL2Archive.tex`, Section 3:
  * `\eqref{iter1c}`–`\eqref{iter3c}` (lines 288–305): `contIterPsi`, `contIterU`, `contIterY`,
    `contIterV`, `contIterZ`.
  * `\eqref{eq:pd}` & Theorem 3 (`\label{thm3}`, lines 308–321): `iterFactorP`, `iterInitDiffD`,
    `abs_contIterPsi_sub_fixedPoint_le`, `contIter_convergence`.
  * `\eqref{iter1d}`–`\eqref{iter3d}` (lines 328–352): `discIterPsi`, `discIterU`, `discIterY`,
    `discIterV`, `discIterZ`.
  * Remark 1 (`\label{iter2da}`, lines 354–381): `discIterInhomPsi`, `discIterInhomU`,
    `discIterInhomY`, `discIterInhomV`, `discIterInhomZ`.
  * Proposition 1 (`\label{prop1}`, lines 387–390): `proposition1_contIter_smoothness`.
  * Proposition 3 (`\label{prop3}`, `\eqref{eq:prop3a}`, `\eqref{eq:prop3b}`, lines 414–476):
    `proposition3_discrete_error`.
  * Theorem 4 (`\label{thm4}`, `\eqref{eqthm4}`, lines 479–492): `theorem4_total_discrete_error`.

## Formalization Notes

* None.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_12826

open MeasureTheory Set Filter Topology
open scoped ContDiff BigOperators

/-! ### Part 1: Continuous iterative method (`\eqref{iter1c}`–`\eqref{iter3c}`) and Theorem 3 -/

/-- Continuous iterative sequence `ψ_m` defined by `ψ_0(x) = f(x, 0, 0, 0, 0)` and
`ψ_{m+1}(x) = (A ψ_m)(x)`. -/
def contIterPsi (f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (k₀ k₁ : ℝ × ℝ → ℝ) (φ : ℝ → ℝ) :
    ℕ → ℝ → ℝ
  | 0, x => f (x, 0, 0, 0, 0)
  | m + 1, x => fideOperator f k₀ k₁ φ (contIterPsi f k₀ k₁ φ m) x

@[simp, grind =] theorem contIterPsi_zero (f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (k₀ k₁ : ℝ × ℝ → ℝ)
    (φ : ℝ → ℝ) (x : ℝ) :
    contIterPsi f k₀ k₁ φ 0 x = f (x, 0, 0, 0, 0) := by rfl

@[simp, grind =] theorem contIterPsi_succ (f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (k₀ k₁ : ℝ × ℝ → ℝ)
    (φ : ℝ → ℝ) (m : ℕ) (x : ℝ) :
    contIterPsi f k₀ k₁ φ (m + 1) x =
      fideOperator f k₀ k₁ φ (contIterPsi f k₀ k₁ φ m) x := by rfl

/-- Continuous iterate `u_m(x) = ∫_0^1 G(x, t) ψ_m(t) dt`. -/
def contIterU (f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (k₀ k₁ : ℝ × ℝ → ℝ) (φ : ℝ → ℝ)
    (m : ℕ) (x : ℝ) : ℝ :=
  navierGreenOp (contIterPsi f k₀ k₁ φ m) x

theorem contIterU_def (f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (k₀ k₁ : ℝ × ℝ → ℝ) (φ : ℝ → ℝ)
    (m : ℕ) (x : ℝ) :
    contIterU f k₀ k₁ φ m x = navierGreenOp (contIterPsi f k₀ k₁ φ m) x := by rfl

/-- Continuous iterate `y_m(x) = u_m(φ(x)) = ∫_0^1 G(φ(x), t) ψ_m(t) dt`. -/
def contIterY (f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (k₀ k₁ : ℝ × ℝ → ℝ) (φ : ℝ → ℝ)
    (m : ℕ) (x : ℝ) : ℝ :=
  navierGreenOp (contIterPsi f k₀ k₁ φ m) (φ x)

theorem contIterY_def (f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (k₀ k₁ : ℝ × ℝ → ℝ) (φ : ℝ → ℝ)
    (m : ℕ) (x : ℝ) :
    contIterY f k₀ k₁ φ m x = navierGreenOp (contIterPsi f k₀ k₁ φ m) (φ x) := by rfl

theorem contIterY_eq_contIterU_comp (f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (k₀ k₁ : ℝ × ℝ → ℝ)
    (φ : ℝ → ℝ) (m : ℕ) (x : ℝ) :
    contIterY f k₀ k₁ φ m x = contIterU f k₀ k₁ φ m (φ x) := by rfl

/-- Continuous iterate `v_m(x) = ∫_0^1 k_0(x, t) u_m(t) dt`. -/
def contIterV (f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (k₀ k₁ : ℝ × ℝ → ℝ) (φ : ℝ → ℝ)
    (m : ℕ) (x : ℝ) : ℝ :=
  fredholmOp k₀ (contIterU f k₀ k₁ φ m) x

theorem contIterV_def (f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (k₀ k₁ : ℝ × ℝ → ℝ) (φ : ℝ → ℝ)
    (m : ℕ) (x : ℝ) :
    contIterV f k₀ k₁ φ m x = fredholmOp k₀ (contIterU f k₀ k₁ φ m) x := by rfl

/-- Continuous iterate `z_m(x) = ∫_0^1 k_1(x, t) y_m(t) dt`. -/
def contIterZ (f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (k₀ k₁ : ℝ × ℝ → ℝ) (φ : ℝ → ℝ)
    (m : ℕ) (x : ℝ) : ℝ :=
  functionalFredholmOp k₁ φ (contIterU f k₀ k₁ φ m) x

theorem contIterZ_def (f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (k₀ k₁ : ℝ × ℝ → ℝ) (φ : ℝ → ℝ)
    (m : ℕ) (x : ℝ) :
    contIterZ f k₀ k₁ φ m x = functionalFredholmOp k₁ φ (contIterU f k₀ k₁ φ m) x := by rfl

theorem contIterZ_eq_fredholmOp_contIterY (f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (k₀ k₁ : ℝ × ℝ → ℝ)
    (φ : ℝ → ℝ) (m : ℕ) (x : ℝ) :
    contIterZ f k₀ k₁ φ m x = fredholmOp k₁ (contIterY f k₀ k₁ φ m) x := by
  rw [contIterZ_def, functionalFredholmOp_eq_fredholmOp_comp]
  rfl

theorem contIterPsi_succ_eq_f (f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (k₀ k₁ : ℝ × ℝ → ℝ)
    (φ : ℝ → ℝ) (m : ℕ) (x : ℝ) :
    contIterPsi f k₀ k₁ φ (m + 1) x =
      f (x, contIterU f k₀ k₁ φ m x, contIterY f k₀ k₁ φ m x,
        contIterV f k₀ k₁ φ m x, contIterZ f k₀ k₁ φ m x) := by
  rw [contIterPsi_succ, fideOperator_def, fideRHS_def]
  rfl

/-- Geometric progression factor `p_m = q^m / (1 - q)` (`\eqref{eq:pd}`). -/
def iterFactorP (q : ℝ) (m : ℕ) : ℝ :=
  q ^ m / (1 - q)

theorem iterFactorP_def (q : ℝ) (m : ℕ) :
    iterFactorP q m = q ^ m / (1 - q) := by rfl

theorem iterFactorP_nonneg {q : ℝ} (hq_nn : 0 ≤ q) (hq_lt : q < 1) (m : ℕ) :
    0 ≤ iterFactorP q m :=
  div_nonneg (pow_nonneg hq_nn m) (sub_pos.mpr hq_lt).le

/-- Initial residual norm `d = ‖ψ_1 - ψ_0‖_{C[0, 1]}` (`\eqref{eq:pd}`). -/
def iterInitDiffD (f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (k₀ k₁ : ℝ × ℝ → ℝ) (φ : ℝ → ℝ) : ℝ :=
  sSup ((fun x ↦ |contIterPsi f k₀ k₁ φ 1 x - contIterPsi f k₀ k₁ φ 0 x|) '' Icc 0 1)

theorem iterInitDiffD_def (f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (k₀ k₁ : ℝ × ℝ → ℝ) (φ : ℝ → ℝ) :
    iterInitDiffD f k₀ k₁ φ =
      sSup ((fun x ↦ |contIterPsi f k₀ k₁ φ 1 x - contIterPsi f k₀ k₁ φ 0 x|) '' Icc 0 1) := by
  rfl

/-- Invariance of the ball `B[0, M]` in `C([0, 1])` along the continuous iterates `ψ_m`. -/
theorem contIterPsi_continuousOn_and_bound
    {f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {k₀ k₁ : ℝ × ℝ → ℝ} {φ : ℝ → ℝ} {M : ℝ}
    (hk₀ : ContinuousOn k₀ (Icc 0 1 ×ˢ Icc 0 1))
    (hk₁ : ContinuousOn k₁ (Icc 0 1 ×ˢ Icc 0 1))
    (hφ_cont : ContinuousOn φ (Icc 0 1)) (hφ_maps : MapsTo φ (Icc 0 1) (Icc 0 1))
    (hM : 0 ≤ M)
    (hf_cont : ContinuousOn f (domainDM k₀ k₁ M))
    (hf_bound : ∀ p ∈ domainDM k₀ k₁ M, |f p| ≤ M) (m : ℕ) :
    ContinuousOn (contIterPsi f k₀ k₁ φ m) (Icc 0 1) ∧
      ∀ x ∈ Icc 0 1, |contIterPsi f k₀ k₁ φ m x| ≤ M := by
  induction m with
  | zero =>
    refine ⟨?_, ?_⟩
    · have h0_map :
          ContinuousOn (fun x : ℝ ↦ (x, (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ))) (Icc 0 1) :=
        continuousOn_id.prodMk (continuousOn_const.prodMk
          (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_const)))
      exact hf_cont.comp h0_map fun x hx ↦ zero_mem_domainDM hM hx
    · intro x hx
      exact hf_bound _ (zero_mem_domainDM hM hx)
  | succ m ih =>
    exact ⟨continuousOn_fideOperator_of_bound hk₀ hk₁ hφ_cont hφ_maps hf_cont ih.1 ih.2,
      fun _ hx ↦ abs_fideOperator_le_of_bound hk₀ hk₁ hφ_cont hφ_maps hf_bound ih.1 ih.2 hx⟩

theorem iterInitDiffD_nonneg
    {f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {k₀ k₁ : ℝ × ℝ → ℝ} {φ : ℝ → ℝ} :
    0 ≤ iterInitDiffD f k₀ k₁ φ := by
  rw [iterInitDiffD_def]
  by_cases hbdd : BddAbove
      ((fun x ↦ |contIterPsi f k₀ k₁ φ 1 x - contIterPsi f k₀ k₁ φ 0 x|) '' Icc 0 1)
  · exact (abs_nonneg _).trans (le_csSup hbdd ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  · rw [Real.sSup_of_not_bddAbove hbdd]

theorem abs_contIterPsi_one_sub_zero_le_iterInitDiffD
    {f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {k₀ k₁ : ℝ × ℝ → ℝ} {φ : ℝ → ℝ} {M : ℝ}
    (hk₀ : ContinuousOn k₀ (Icc 0 1 ×ˢ Icc 0 1))
    (hk₁ : ContinuousOn k₁ (Icc 0 1 ×ˢ Icc 0 1))
    (hφ_cont : ContinuousOn φ (Icc 0 1)) (hφ_maps : MapsTo φ (Icc 0 1) (Icc 0 1))
    (hM : 0 ≤ M)
    (hf_cont : ContinuousOn f (domainDM k₀ k₁ M))
    (hf_bound : ∀ p ∈ domainDM k₀ k₁ M, |f p| ≤ M)
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    |contIterPsi f k₀ k₁ φ 1 x - contIterPsi f k₀ k₁ φ 0 x| ≤ iterInitDiffD f k₀ k₁ φ := by
  have h0 := (contIterPsi_continuousOn_and_bound hk₀ hk₁ hφ_cont hφ_maps hM hf_cont hf_bound 0).1
  have h1 := (contIterPsi_continuousOn_and_bound hk₀ hk₁ hφ_cont hφ_maps hM hf_cont hf_bound 1).1
  have hbdd := isCompact_Icc.bddAbove_image (h1.sub h0).abs
  exact le_csSup hbdd ⟨x, hx, rfl⟩

/-- Geometric contraction of consecutive differences `|ψ_{m+1}(x) - ψ_m(x)| ≤ q^m d`. -/
theorem abs_contIterPsi_succ_sub_le
    {f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {k₀ k₁ : ℝ × ℝ → ℝ} {φ : ℝ → ℝ}
    {M L₀ L₁ L₂ L₃ : ℝ}
    (hk₀ : ContinuousOn k₀ (Icc 0 1 ×ˢ Icc 0 1))
    (hk₁ : ContinuousOn k₁ (Icc 0 1 ×ˢ Icc 0 1))
    (hφ_cont : ContinuousOn φ (Icc 0 1)) (hφ_maps : MapsTo φ (Icc 0 1) (Icc 0 1))
    (hM : 0 ≤ M)
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hL₃ : 0 ≤ L₃)
    (hf_cont : ContinuousOn f (domainDM k₀ k₁ M))
    (hf_bound : ∀ p ∈ domainDM k₀ k₁ M, |f p| ≤ M)
    (hf_lip : ∀ x u₁ y₁ v₁ z₁ u₂ y₂ v₂ z₂,
      (x, u₁, y₁, v₁, z₁) ∈ domainDM k₀ k₁ M → (x, u₂, y₂, v₂, z₂) ∈ domainDM k₀ k₁ M →
      |f (x, u₂, y₂, v₂, z₂) - f (x, u₁, y₁, v₁, z₁)| ≤
        L₀ * |u₂ - u₁| + L₁ * |y₂ - y₁| + L₂ * |v₂ - v₁| + L₃ * |z₂ - z₁|)
    (m : ℕ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    |contIterPsi f k₀ k₁ φ (m + 1) x - contIterPsi f k₀ k₁ φ m x| ≤
      ((L₀ + L₁ + L₂ * kernelMaxNorm k₀ + L₃ * kernelMaxNorm k₁) * navierGreenMaxNorm) ^ m *
        iterInitDiffD f k₀ k₁ φ := by
  let q : ℝ := (L₀ + L₁ + L₂ * kernelMaxNorm k₀ + L₃ * kernelMaxNorm k₁) * navierGreenMaxNorm
  induction m generalizing x with
  | zero =>
    rw [pow_zero, one_mul]
    exact abs_contIterPsi_one_sub_zero_le_iterInitDiffD
      hk₀ hk₁ hφ_cont hφ_maps hM hf_cont hf_bound hx
  | succ m ih =>
    have hm := contIterPsi_continuousOn_and_bound hk₀ hk₁ hφ_cont hφ_maps hM hf_cont hf_bound m
    have hm1 :=
      contIterPsi_continuousOn_and_bound hk₀ hk₁ hφ_cont hφ_maps hM hf_cont hf_bound (m + 1)
    have hstep := abs_fideOperator_sub_le hk₀ hk₁ hφ_cont hφ_maps hL₀ hL₁ hL₂ hL₃ hf_lip
      hm.1 hm.2 hm1.1 hm1.2 (fun s hs ↦ ih hs) hx
    calc |contIterPsi f k₀ k₁ φ (m + 2) x - contIterPsi f k₀ k₁ φ (m + 1) x|
        ≤ q * (q ^ m * iterInitDiffD f k₀ k₁ φ) := hstep
      _ = q ^ (m + 1) * iterInitDiffD f k₀ k₁ φ := by rw [pow_succ']; ring

/-- A priori error bound `\eqref{eq:pd}` for the continuous iterates `ψ_m` against the fixed
point `ψ` of `fideOperator f k₀ k₁ φ` in `B[0, M]`: `|ψ_m(x) - ψ(x)| ≤ p_m d`. -/
theorem abs_contIterPsi_sub_fixedPoint_le
    {f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {k₀ k₁ : ℝ × ℝ → ℝ} {φ ψ : ℝ → ℝ}
    {M L₀ L₁ L₂ L₃ : ℝ}
    (hk₀ : ContinuousOn k₀ (Icc 0 1 ×ˢ Icc 0 1))
    (hk₁ : ContinuousOn k₁ (Icc 0 1 ×ˢ Icc 0 1))
    (hφ_cont : ContinuousOn φ (Icc 0 1)) (hφ_maps : MapsTo φ (Icc 0 1) (Icc 0 1))
    (hM : 0 ≤ M)
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hL₃ : 0 ≤ L₃)
    (hf_cont : ContinuousOn f (domainDM k₀ k₁ M))
    (hf_bound : ∀ p ∈ domainDM k₀ k₁ M, |f p| ≤ M)
    (hf_lip : ∀ x u₁ y₁ v₁ z₁ u₂ y₂ v₂ z₂,
      (x, u₁, y₁, v₁, z₁) ∈ domainDM k₀ k₁ M → (x, u₂, y₂, v₂, z₂) ∈ domainDM k₀ k₁ M →
      |f (x, u₂, y₂, v₂, z₂) - f (x, u₁, y₁, v₁, z₁)| ≤
        L₀ * |u₂ - u₁| + L₁ * |y₂ - y₁| + L₂ * |v₂ - v₁| + L₃ * |z₂ - z₁|)
    (hq : (L₀ + L₁ + L₂ * kernelMaxNorm k₀ + L₃ * kernelMaxNorm k₁) *
      navierGreenMaxNorm < 1)
    (hψ_cont : ContinuousOn ψ (Icc 0 1)) (hψ_bound : ∀ x ∈ Icc 0 1, |ψ x| ≤ M)
    (hψ_fp : EqOn (fideOperator f k₀ k₁ φ ψ) ψ (Icc 0 1))
    (m : ℕ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    |contIterPsi f k₀ k₁ φ m x - ψ x| ≤
      iterFactorP
        ((L₀ + L₁ + L₂ * kernelMaxNorm k₀ + L₃ * kernelMaxNorm k₁) * navierGreenMaxNorm) m *
        iterInitDiffD f k₀ k₁ φ := by
  let q : ℝ := (L₀ + L₁ + L₂ * kernelMaxNorm k₀ + L₃ * kernelMaxNorm k₁) * navierGreenMaxNorm
  have hm₀ : 0 ≤ navierGreenMaxNorm := navierGreenMaxNorm_pos.le
  have hk₀_nn : 0 ≤ kernelMaxNorm k₀ := kernelMaxNorm_nonneg k₀
  have hk₁_nn : 0 ≤ kernelMaxNorm k₁ := kernelMaxNorm_nonneg k₁
  have hq_nn : 0 ≤ q := by dsimp only [q]; positivity
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq
  have htail : ∀ k : ℕ, ∀ y ∈ Icc (0 : ℝ) 1,
      |contIterPsi f k₀ k₁ φ k y - ψ y| ≤ q ^ k * (2 * M) := by
    intro k
    induction k with
    | zero =>
      intro y hy
      rw [pow_zero, one_mul]
      have h0_bound :=
        (contIterPsi_continuousOn_and_bound hk₀ hk₁ hφ_cont hφ_maps hM hf_cont hf_bound 0).2 y hy
      calc |contIterPsi f k₀ k₁ φ 0 y - ψ y|
          ≤ |contIterPsi f k₀ k₁ φ 0 y| + |ψ y| := abs_sub _ _
        _ ≤ M + M := add_le_add h0_bound (hψ_bound y hy)
        _ = 2 * M := by ring
    | succ k ih =>
      intro y hy
      have hk_in :=
        contIterPsi_continuousOn_and_bound hk₀ hk₁ hφ_cont hφ_maps hM hf_cont hf_bound k
      have hstep := abs_fideOperator_sub_le hk₀ hk₁ hφ_cont hφ_maps hL₀ hL₁ hL₂ hL₃ hf_lip
        hψ_cont hψ_bound hk_in.1 hk_in.2 ih hy
      rw [hψ_fp hy] at hstep
      calc |contIterPsi f k₀ k₁ φ (k + 1) y - ψ y|
          ≤ q * (q ^ k * (2 * M)) := hstep
        _ = q ^ (k + 1) * (2 * M) := by rw [pow_succ']; ring
  have hfinite : ∀ k : ℕ,
      |contIterPsi f k₀ k₁ φ m x - ψ x| ≤
        iterFactorP q m * iterInitDiffD f k₀ k₁ φ + q ^ (m + k) * (2 * M) := by
    intro k
    have htele : contIterPsi f k₀ k₁ φ (m + k) x - contIterPsi f k₀ k₁ φ m x =
        ∑ r ∈ Finset.range k,
          (contIterPsi f k₀ k₁ φ (m + r + 1) x - contIterPsi f k₀ k₁ φ (m + r) x) := by
      induction k with
      | zero => simp
      | succ r ih =>
        rw [Finset.sum_range_succ, ← ih, ← Nat.add_assoc]
        ring
    have hsum_le :
        |contIterPsi f k₀ k₁ φ (m + k) x - contIterPsi f k₀ k₁ φ m x| ≤
          iterFactorP q m * iterInitDiffD f k₀ k₁ φ := by
      rw [htele]
      calc |∑ r ∈ Finset.range k,
              (contIterPsi f k₀ k₁ φ (m + r + 1) x - contIterPsi f k₀ k₁ φ (m + r) x)|
          ≤ ∑ r ∈ Finset.range k,
              |contIterPsi f k₀ k₁ φ (m + r + 1) x - contIterPsi f k₀ k₁ φ (m + r) x| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r ∈ Finset.range k, q ^ (m + r) * iterInitDiffD f k₀ k₁ φ :=
            Finset.sum_le_sum fun r _ ↦
              abs_contIterPsi_succ_sub_le hk₀ hk₁ hφ_cont hφ_maps hM hL₀ hL₁ hL₂ hL₃
                hf_cont hf_bound hf_lip (m + r) hx
        _ = (q ^ m * iterInitDiffD f k₀ k₁ φ) * ∑ r ∈ Finset.range k, q ^ r := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [pow_add]
            ring
        _ ≤ (q ^ m * iterInitDiffD f k₀ k₁ φ) * (1 / (1 - q)) := by
            refine mul_le_mul_of_nonneg_left ?_
              (mul_nonneg (pow_nonneg hq_nn m) iterInitDiffD_nonneg)
            have hgeom : (∑ r ∈ Finset.range k, q ^ r) * (1 - q) = 1 - q ^ k := by
              rw [mul_comm]
              exact mul_neg_geom_sum q k
            have h1qk : 1 - q ^ k ≤ 1 := sub_le_self 1 (pow_nonneg hq_nn k)
            rw [le_div_iff₀ h1q_pos]
            linarith
        _ = iterFactorP q m * iterInitDiffD f k₀ k₁ φ := by
            dsimp only [iterFactorP]; ring
    calc |contIterPsi f k₀ k₁ φ m x - ψ x|
        = |(contIterPsi f k₀ k₁ φ (m + k) x - ψ x) -
            (contIterPsi f k₀ k₁ φ (m + k) x - contIterPsi f k₀ k₁ φ m x)| := by ring_nf
      _ ≤ |contIterPsi f k₀ k₁ φ (m + k) x - ψ x| +
            |contIterPsi f k₀ k₁ φ (m + k) x - contIterPsi f k₀ k₁ φ m x| := abs_sub _ _
      _ ≤ q ^ (m + k) * (2 * M) + iterFactorP q m * iterInitDiffD f k₀ k₁ φ :=
            add_le_add (htail (m + k) x hx) hsum_le
      _ = iterFactorP q m * iterInitDiffD f k₀ k₁ φ + q ^ (m + k) * (2 * M) := add_comm _ _
  have htends :
      Tendsto (fun k : ℕ ↦ iterFactorP q m * iterInitDiffD f k₀ k₁ φ + q ^ (m + k) * (2 * M))
        atTop (𝓝 (iterFactorP q m * iterInitDiffD f k₀ k₁ φ)) := by
    have hshift : Tendsto (fun k : ℕ ↦ m + k) atTop atTop := by
      simpa [Nat.add_comm] using tendsto_add_atTop_nat m
    have hpow : Tendsto (fun k : ℕ ↦ q ^ (m + k)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq).comp hshift
    simpa using tendsto_const_nhds.add (hpow.mul tendsto_const_nhds)
  exact ge_of_tendsto' htends hfinite

/-- **Theorem 3**: under the hypotheses of Theorem 1, the continuous iterative
method `\eqref{iter1c}`–`\eqref{iter3c}` converges to the unique bounded classical solution `u`
with the geometric error estimate `|u_m(x) - u(x)| ≤ M₀ p_m d` for all `x ∈ [0, 1]`. -/
theorem contIter_convergence
    {f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {k₀ k₁ : ℝ × ℝ → ℝ} {φ u : ℝ → ℝ}
    {M L₀ L₁ L₂ L₃ : ℝ}
    (hk₀ : ContinuousOn k₀ (Icc 0 1 ×ˢ Icc 0 1))
    (hk₁ : ContinuousOn k₁ (Icc 0 1 ×ˢ Icc 0 1))
    (hφ_cont : ContinuousOn φ (Icc 0 1)) (hφ_maps : MapsTo φ (Icc 0 1) (Icc 0 1))
    (hM : 0 < M)
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hL₃ : 0 ≤ L₃)
    (hf_cont : ContinuousOn f (domainDM k₀ k₁ M))
    (hf_bound : ∀ p ∈ domainDM k₀ k₁ M, |f p| ≤ M)
    (hf_lip : ∀ x u₁ y₁ v₁ z₁ u₂ y₂ v₂ z₂,
      (x, u₁, y₁, v₁, z₁) ∈ domainDM k₀ k₁ M → (x, u₂, y₂, v₂, z₂) ∈ domainDM k₀ k₁ M →
      |f (x, u₂, y₂, v₂, z₂) - f (x, u₁, y₁, v₁, z₁)| ≤
        L₀ * |u₂ - u₁| + L₁ * |y₂ - y₁| + L₂ * |v₂ - v₁| + L₃ * |z₂ - z₁|)
    (hq : (L₀ + L₁ + L₂ * kernelMaxNorm k₀ + L₃ * kernelMaxNorm k₁) *
      navierGreenMaxNorm < 1)
    (hu_sol : IsFIDESolution f k₀ k₁ φ u)
    (hu_bound : ∀ x ∈ Icc 0 1, |u x| ≤ navierGreenMaxNorm * M)
    (m : ℕ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    |contIterU f k₀ k₁ φ m x - u x| ≤
      navierGreenMaxNorm *
        iterFactorP
          ((L₀ + L₁ + L₂ * kernelMaxNorm k₀ + L₃ * kernelMaxNorm k₁) * navierGreenMaxNorm) m *
        iterInitDiffD f k₀ k₁ φ := by
  obtain ⟨ψ, hψ_cont, hψ_bound, hψ_fp, _⟩ :=
    exists_unique_fixedPoint_fideOperator hk₀ hk₁ hφ_cont hφ_maps hM hL₀ hL₁ hL₂ hL₃
      hf_cont hf_bound hf_lip hq
  obtain ⟨_, hu_eq⟩ :=
    eqOn_navierGreenOp_of_isFIDESolution_of_fixedPoint hk₀ hk₁ hφ_cont hφ_maps hL₀ hL₁ hL₂ hL₃
      hf_bound hf_lip hq hψ_cont hψ_bound hψ_fp hu_sol hu_bound
  have hm_in :=
    contIterPsi_continuousOn_and_bound hk₀ hk₁ hφ_cont hφ_maps hM.le hf_cont hf_bound m
  rw [contIterU_def, hu_eq hx, ← navierGreenOp_sub hm_in.1 hψ_cont x]
  calc |navierGreenOp (contIterPsi f k₀ k₁ φ m - ψ) x|
      ≤ navierGreenMaxNorm *
          (iterFactorP
            ((L₀ + L₁ + L₂ * kernelMaxNorm k₀ + L₃ * kernelMaxNorm k₁) * navierGreenMaxNorm) m *
            iterInitDiffD f k₀ k₁ φ) :=
        abs_navierGreenOp_le (hm_in.1.sub hψ_cont)
          (fun _ hs ↦ abs_contIterPsi_sub_fixedPoint_le hk₀ hk₁ hφ_cont hφ_maps hM.le
            hL₀ hL₁ hL₂ hL₃ hf_cont hf_bound hf_lip hq hψ_cont hψ_bound hψ_fp m hs) hx
    _ = navierGreenMaxNorm *
          iterFactorP
            ((L₀ + L₁ + L₂ * kernelMaxNorm k₀ + L₃ * kernelMaxNorm k₁) * navierGreenMaxNorm) m *
          iterInitDiffD f k₀ k₁ φ := by ring

/-! ### Part 2: Smoothness along the continuous iterates (Proposition 1) -/

/-- **Proposition 1**: if `f` is `C²` on an open neighborhood `U` of `𝒟_M`,
`k₀, k₁ ∈ C²([0, 1]²)`, `φ ∈ C²([0, 1])` maps `[0, 1]` into `[0, 1]`, and `|f| ≤ M` on `𝒟_M`,
then for every `m ≥ 0`, `ψ_m ∈ C²[0, 1]`, `u_m ∈ C⁶[0, 1]`, and `y_m, v_m, z_m ∈ C²[0, 1]`. -/
theorem proposition1_contIter_smoothness
    {f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {k₀ k₁ : ℝ × ℝ → ℝ} {φ : ℝ → ℝ}
    {M : ℝ} {U : Set (ℝ × ℝ × ℝ × ℝ × ℝ)}
    (hk₀ : ContDiffOn ℝ 2 k₀ (Icc 0 1 ×ˢ Icc 0 1))
    (hk₁ : ContDiffOn ℝ 2 k₁ (Icc 0 1 ×ˢ Icc 0 1))
    (hφ_cd : ContDiffOn ℝ 2 φ (Icc 0 1)) (hφ_maps : MapsTo φ (Icc 0 1) (Icc 0 1))
    (hM : 0 ≤ M)
    (hU_sub : domainDM k₀ k₁ M ⊆ U) (hf_cd : ContDiffOn ℝ 2 f U)
    (hf_bound : ∀ p ∈ domainDM k₀ k₁ M, |f p| ≤ M) (m : ℕ) :
    ContDiffOn ℝ 2 (contIterPsi f k₀ k₁ φ m) (Icc 0 1) ∧
      ContDiffOn ℝ 6 (contIterU f k₀ k₁ φ m) (Icc 0 1) ∧
      ContDiffOn ℝ 2 (contIterY f k₀ k₁ φ m) (Icc 0 1) ∧
      ContDiffOn ℝ 2 (contIterV f k₀ k₁ φ m) (Icc 0 1) ∧
      ContDiffOn ℝ 2 (contIterZ f k₀ k₁ φ m) (Icc 0 1) := by
  have hpsi_cd : ∀ n : ℕ, ContDiffOn ℝ 2 (contIterPsi f k₀ k₁ φ n) (Icc 0 1) := by
    intro n
    induction n with
    | zero =>
      have h0_map :
          ContDiffOn ℝ 2 (fun x : ℝ ↦ (x, (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ))) (Icc 0 1) :=
        contDiffOn_id.prodMk (contDiffOn_const.prodMk
          (contDiffOn_const.prodMk (contDiffOn_const.prodMk contDiffOn_const)))
      exact hf_cd.comp h0_map fun x hx ↦ hU_sub (zero_mem_domainDM hM hx)
    | succ n ih =>
      have hn_bound := (contIterPsi_continuousOn_and_bound hk₀.continuousOn hk₁.continuousOn
        hφ_cd.continuousOn hφ_maps hM (hf_cd.continuousOn.mono hU_sub) hf_bound n).2
      exact contDiffOn_two_fideOperator hk₀ hk₁ hφ_cd hφ_maps hU_sub hf_cd ih.continuousOn hn_bound
  have hpm := hpsi_cd m
  have hum : ContDiffOn ℝ 6 (contIterU f k₀ k₁ φ m) (Icc 0 1) :=
    contDiffOn_six_navierGreenOp hpm
  have hum2 : ContDiffOn ℝ 2 (contIterU f k₀ k₁ φ m) (Icc 0 1) :=
    hum.of_le (by norm_num)
  refine ⟨hpm, hum, hum2.comp hφ_cd hφ_maps,
    contDiffOn_two_fredholmOp hk₀ hum2.continuousOn,
    contDiffOn_two_functionalFredholmOp hk₁ hφ_cd.continuousOn hφ_maps hum2.continuousOn⟩

/-! ### Part 3: Discrete iterative method (`\eqref{iter1d}`–`\eqref{iter3d}`) and Remark 1 -/

/-- Discrete approximation `U` on `bar{ω}_h` from grid values `Ψ`:
`U(x_i) = ∑_{j=0}^N h ρ_j G(x_i, x_j) Ψ(x_j)`. -/
def discIterUOfPsi (N : ℕ) (Ψ : Fin (N + 1) → ℝ) (i : Fin (N + 1)) : ℝ :=
  trapQuad N (fun j ↦ navierGreen (gridNode N i) (gridNode N j) * Ψ j)

theorem discIterUOfPsi_def (N : ℕ) (Ψ : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    discIterUOfPsi N Ψ i =
      trapQuad N (fun j ↦ navierGreen (gridNode N i) (gridNode N j) * Ψ j) := by rfl

/-- Discrete approximation `Y` on `bar{ω}_h` from grid values `Ψ`:
`Y(x_i) = ∑_{j=0}^N h ρ_j G(φ(x_i), x_j) Ψ(x_j)`. -/
def discIterYOfPsi (φ : ℝ → ℝ) (N : ℕ) (Ψ : Fin (N + 1) → ℝ) (i : Fin (N + 1)) : ℝ :=
  trapQuad N (fun j ↦ navierGreen (φ (gridNode N i)) (gridNode N j) * Ψ j)

theorem discIterYOfPsi_def (φ : ℝ → ℝ) (N : ℕ) (Ψ : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    discIterYOfPsi φ N Ψ i =
      trapQuad N (fun j ↦ navierGreen (φ (gridNode N i)) (gridNode N j) * Ψ j) := by rfl

/-- Discrete approximation `V` on `bar{ω}_h` from grid values `U`:
`V(x_i) = ∑_{j=0}^N h ρ_j k_0(x_i, x_j) U(x_j)`. -/
def discIterVOfU (k₀ : ℝ × ℝ → ℝ) (N : ℕ) (U : Fin (N + 1) → ℝ) (i : Fin (N + 1)) : ℝ :=
  trapQuad N (fun j ↦ k₀ (gridNode N i, gridNode N j) * U j)

theorem discIterVOfU_def (k₀ : ℝ × ℝ → ℝ) (N : ℕ) (U : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    discIterVOfU k₀ N U i =
      trapQuad N (fun j ↦ k₀ (gridNode N i, gridNode N j) * U j) := by rfl

/-- Discrete approximation `Z` on `bar{ω}_h` from grid values `Y`:
`Z(x_i) = ∑_{j=0}^N h ρ_j k_1(x_i, x_j) Y(x_j)`. -/
def discIterZOfY (k₁ : ℝ × ℝ → ℝ) (N : ℕ) (Y : Fin (N + 1) → ℝ) (i : Fin (N + 1)) : ℝ :=
  trapQuad N (fun j ↦ k₁ (gridNode N i, gridNode N j) * Y j)

theorem discIterZOfY_def (k₁ : ℝ × ℝ → ℝ) (N : ℕ) (Y : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    discIterZOfY k₁ N Y i =
      trapQuad N (fun j ↦ k₁ (gridNode N i, gridNode N j) * Y j) := by rfl

/-- Discrete iterative sequence `Ψ_m(x_i)` defined by `\eqref{iter1d}`–`\eqref{iter3d}`. -/
def discIterPsi (f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (k₀ k₁ : ℝ × ℝ → ℝ) (φ : ℝ → ℝ) (N : ℕ) :
    ℕ → Fin (N + 1) → ℝ
  | 0, i => f (gridNode N i, 0, 0, 0, 0)
  | m + 1, i =>
    let Ψ := discIterPsi f k₀ k₁ φ N m
    let U := discIterUOfPsi N Ψ
    let Y := discIterYOfPsi φ N Ψ
    let V := discIterVOfU k₀ N U
    let Z := discIterZOfY k₁ N Y
    f (gridNode N i, U i, Y i, V i, Z i)

@[simp, grind =] theorem discIterPsi_zero (f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (k₀ k₁ : ℝ × ℝ → ℝ)
    (φ : ℝ → ℝ) (N : ℕ) (i : Fin (N + 1)) :
    discIterPsi f k₀ k₁ φ N 0 i = f (gridNode N i, 0, 0, 0, 0) := by rfl

/-- Discrete iterate `U_m(x_i)` (`\eqref{iter2d}`). -/
def discIterU (f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (k₀ k₁ : ℝ × ℝ → ℝ) (φ : ℝ → ℝ)
    (N m : ℕ) (i : Fin (N + 1)) : ℝ :=
  discIterUOfPsi N (discIterPsi f k₀ k₁ φ N m) i

/-- Discrete iterate `Y_m(x_i)` (`\eqref{iter2d}`). -/
def discIterY (f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (k₀ k₁ : ℝ × ℝ → ℝ) (φ : ℝ → ℝ)
    (N m : ℕ) (i : Fin (N + 1)) : ℝ :=
  discIterYOfPsi φ N (discIterPsi f k₀ k₁ φ N m) i

/-- Discrete iterate `V_m(x_i)` (`\eqref{iter2d}`). -/
def discIterV (f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (k₀ k₁ : ℝ × ℝ → ℝ) (φ : ℝ → ℝ)
    (N m : ℕ) (i : Fin (N + 1)) : ℝ :=
  discIterVOfU k₀ N (discIterU f k₀ k₁ φ N m) i

/-- Discrete iterate `Z_m(x_i)` (`\eqref{iter2d}`). -/
def discIterZ (f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (k₀ k₁ : ℝ × ℝ → ℝ) (φ : ℝ → ℝ)
    (N m : ℕ) (i : Fin (N + 1)) : ℝ :=
  discIterZOfY k₁ N (discIterY f k₀ k₁ φ N m) i

@[simp, grind =] theorem discIterPsi_succ (f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (k₀ k₁ : ℝ × ℝ → ℝ)
    (φ : ℝ → ℝ) (N m : ℕ) (i : Fin (N + 1)) :
    discIterPsi f k₀ k₁ φ N (m + 1) i =
      f (gridNode N i, discIterU f k₀ k₁ φ N m i, discIterY f k₀ k₁ φ N m i,
        discIterV f k₀ k₁ φ N m i, discIterZ f k₀ k₁ φ N m i) := by rfl

/-! #### Remark 1: Non-homogeneous Navier boundary conditions -/

/-- Non-homogeneous discrete approximation `U(x_i) = ∑_{j=0}^N h ρ_j G(x_i, x_j) Ψ(x_j) + p(x_i)`
from Remark 1 (`\eqref{iter2da}`). -/
def discIterInhomUOfPsi (c₁ c₂ c₃ c₄ : ℝ) (N : ℕ) (Ψ : Fin (N + 1) → ℝ)
    (i : Fin (N + 1)) : ℝ :=
  discIterUOfPsi N Ψ i + navierBoundaryPoly c₁ c₂ c₃ c₄ (gridNode N i)

/-- Non-homogeneous discrete approximation
`Y(x_i) = ∑_{j=0}^N h ρ_j G(φ(x_i), x_j) Ψ(x_j) + p(φ(x_i))` from Remark 1 (`\eqref{iter2da}`). -/
def discIterInhomYOfPsi (c₁ c₂ c₃ c₄ : ℝ) (φ : ℝ → ℝ) (N : ℕ) (Ψ : Fin (N + 1) → ℝ)
    (i : Fin (N + 1)) : ℝ :=
  discIterYOfPsi φ N Ψ i + navierBoundaryPoly c₁ c₂ c₃ c₄ (φ (gridNode N i))

/-- Non-homogeneous discrete iterative sequence `Ψ_m(x_i)` from Remark 1 (`\eqref{iter2da}`). -/
def discIterInhomPsi (c₁ c₂ c₃ c₄ : ℝ) (f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (k₀ k₁ : ℝ × ℝ → ℝ) (φ : ℝ → ℝ) (N : ℕ) : ℕ → Fin (N + 1) → ℝ
  | 0, i => f (gridNode N i, 0, 0, 0, 0)
  | m + 1, i =>
    let Ψ := discIterInhomPsi c₁ c₂ c₃ c₄ f k₀ k₁ φ N m
    let U := discIterInhomUOfPsi c₁ c₂ c₃ c₄ N Ψ
    let Y := discIterInhomYOfPsi c₁ c₂ c₃ c₄ φ N Ψ
    let V := discIterVOfU k₀ N U
    let Z := discIterZOfY k₁ N Y
    f (gridNode N i, U i, Y i, V i, Z i)

/-- Non-homogeneous discrete iterate `U_m(x_i)` (`\eqref{iter2da}`). -/
def discIterInhomU (c₁ c₂ c₃ c₄ : ℝ) (f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (k₀ k₁ : ℝ × ℝ → ℝ) (φ : ℝ → ℝ) (N m : ℕ) (i : Fin (N + 1)) : ℝ :=
  discIterInhomUOfPsi c₁ c₂ c₃ c₄ N (discIterInhomPsi c₁ c₂ c₃ c₄ f k₀ k₁ φ N m) i

/-- Non-homogeneous discrete iterate `Y_m(x_i)` (`\eqref{iter2da}`). -/
def discIterInhomY (c₁ c₂ c₃ c₄ : ℝ) (f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (k₀ k₁ : ℝ × ℝ → ℝ) (φ : ℝ → ℝ) (N m : ℕ) (i : Fin (N + 1)) : ℝ :=
  discIterInhomYOfPsi c₁ c₂ c₃ c₄ φ N (discIterInhomPsi c₁ c₂ c₃ c₄ f k₀ k₁ φ N m) i

/-- Non-homogeneous discrete iterate `V_m(x_i)` (`\eqref{iter2da}`). -/
def discIterInhomV (c₁ c₂ c₃ c₄ : ℝ) (f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (k₀ k₁ : ℝ × ℝ → ℝ) (φ : ℝ → ℝ) (N m : ℕ) (i : Fin (N + 1)) : ℝ :=
  discIterVOfU k₀ N (discIterInhomU c₁ c₂ c₃ c₄ f k₀ k₁ φ N m) i

/-- Non-homogeneous discrete iterate `Z_m(x_i)` (`\eqref{iter2da}`). -/
def discIterInhomZ (c₁ c₂ c₃ c₄ : ℝ) (f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (k₀ k₁ : ℝ × ℝ → ℝ) (φ : ℝ → ℝ) (N m : ℕ) (i : Fin (N + 1)) : ℝ :=
  discIterZOfY k₁ N (discIterInhomY c₁ c₂ c₃ c₄ f k₀ k₁ φ N m) i

/-- When `c₁ = c₂ = c₃ = c₄ = 0`, the Remark 1 scheme `\eqref{iter2da}` reduces identically to
the homogeneous scheme `\eqref{iter1d}`–`\eqref{iter3d}`. -/
@[simp] theorem discIterInhomPsi_zero_bc (f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (k₀ k₁ : ℝ × ℝ → ℝ) (φ : ℝ → ℝ) (N m : ℕ) (i : Fin (N + 1)) :
    discIterInhomPsi 0 0 0 0 f k₀ k₁ φ N m i = discIterPsi f k₀ k₁ φ N m i := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
    have hp0 : ∀ x : ℝ, navierBoundaryPoly 0 0 0 0 x = 0 := fun x ↦ by
      rw [navierBoundaryPoly_def]; ring
    have hpsi_eq : discIterInhomPsi 0 0 0 0 f k₀ k₁ φ N m = discIterPsi f k₀ k₁ φ N m :=
      funext ih
    have hu_eq : discIterInhomUOfPsi 0 0 0 0 N (discIterInhomPsi 0 0 0 0 f k₀ k₁ φ N m) =
        discIterUOfPsi N (discIterPsi f k₀ k₁ φ N m) := by
      ext j
      rw [discIterInhomUOfPsi, hp0, add_zero, hpsi_eq]
    have hy_eq : discIterInhomYOfPsi 0 0 0 0 φ N (discIterInhomPsi 0 0 0 0 f k₀ k₁ φ N m) =
        discIterYOfPsi φ N (discIterPsi f k₀ k₁ φ N m) := by
      ext j
      rw [discIterInhomYOfPsi, hp0, add_zero, hpsi_eq]
    dsimp only [discIterInhomPsi, discIterPsi]
    rw [hu_eq, hy_eq]

/-! ### Part 4: Discretization error `O(h²)` (Proposition 3) and total error (Theorem 4) -/

private def clampSym (B a : ℝ) : ℝ := max (-B) (min B a)

private lemma abs_clampSym_le {B a : ℝ} (hB : 0 ≤ B) : |clampSym B a| ≤ B := by
  dsimp only [clampSym]
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma abs_sub_clampSym_le {B e a : ℝ} (hB : 0 ≤ B) (he : 0 ≤ e) (ha : |a| ≤ B + e) :
    |a - clampSym B a| ≤ e := by
  rw [abs_le] at ha
  dsimp only [clampSym]
  rcases lt_or_ge a (-B) with hlt | hge
  · have hmin : min B a = a := min_eq_right (by linarith)
    have hmax : max (-B) a = -B := max_eq_left hlt.le
    rw [hmin, hmax, abs_of_nonpos (by linarith)]
    linarith
  · have hmin : min B a = min B a := rfl
    rcases le_or_gt a B with hle | hgt
    · rw [min_eq_right hle, max_eq_right hge, sub_self, abs_zero]
      exact he
    · rw [min_eq_left hgt.le, max_eq_right (by linarith), abs_of_pos (by linarith)]
      linarith

private lemma exists_enlarged_domainDM_lipschitz
    {f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {k₀ k₁ : ℝ × ℝ → ℝ}
    {M : ℝ} {U : Set (ℝ × ℝ × ℝ × ℝ × ℝ)}
    (hM : 0 ≤ M) (hU_open : IsOpen U) (hU_sub : domainDM k₀ k₁ M ⊆ U)
    (hf_cd : ContDiffOn ℝ 2 f U) :
    ∃ δ L : ℝ, 0 < δ ∧ 0 ≤ L ∧
      domainDM k₀ k₁ (M + δ) ⊆ U ∧
      ∀ x u₁ y₁ v₁ z₁ u₂ y₂ v₂ z₂,
        (x, u₁, y₁, v₁, z₁) ∈ domainDM k₀ k₁ (M + δ) →
        (x, u₂, y₂, v₂, z₂) ∈ domainDM k₀ k₁ (M + δ) →
        |f (x, u₂, y₂, v₂, z₂) - f (x, u₁, y₁, v₁, z₁)| ≤
          L * (|u₂ - u₁| + |y₂ - y₁| + |v₂ - v₁| + |z₂ - z₁|) := by
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    (isCompact_domainDM k₀ k₁ M).exists_thickening_subset_open hU_open hU_sub
  let scale : ℝ := max navierGreenMaxNorm
    (max (navierGreenMaxNorm * kernelMaxNorm k₀) (navierGreenMaxNorm * kernelMaxNorm k₁))
  have hm₀ : 0 ≤ navierGreenMaxNorm := navierGreenMaxNorm_pos.le
  have hk₀_nn : 0 ≤ kernelMaxNorm k₀ := kernelMaxNorm_nonneg k₀
  have hk₁_nn : 0 ≤ kernelMaxNorm k₁ := kernelMaxNorm_nonneg k₁
  have hscale_nn : 0 ≤ scale := by dsimp only [scale]; positivity
  let δ : ℝ := r / (2 * (scale + 1))
  have hδ_pos : 0 < δ := div_pos hr_pos (by positivity)
  have hD'_sub : domainDM k₀ k₁ (M + δ) ⊆ U := by
    intro ⟨x, u, y, v, z⟩ hp
    rcases mem_domainDM_iff.mp hp with ⟨hx, hu, hy, hv, hz⟩
    let B_u : ℝ := navierGreenMaxNorm * M
    let B_v : ℝ := navierGreenMaxNorm * kernelMaxNorm k₀ * M
    let B_z : ℝ := navierGreenMaxNorm * kernelMaxNorm k₁ * M
    have hBu : 0 ≤ B_u := by dsimp only [B_u]; positivity
    have hBv : 0 ≤ B_v := by dsimp only [B_v]; positivity
    have hBz : 0 ≤ B_z := by dsimp only [B_z]; positivity
    let p₀ : ℝ × ℝ × ℝ × ℝ × ℝ :=
      (x, clampSym B_u u, clampSym B_u y, clampSym B_v v, clampSym B_z z)
    have hp₀_mem : p₀ ∈ domainDM k₀ k₁ M := by
      rw [mem_domainDM_iff]
      exact ⟨hx, abs_clampSym_le hBu, abs_clampSym_le hBu,
        abs_clampSym_le hBv, abs_clampSym_le hBz⟩
    have hdu : |u - clampSym B_u u| ≤ scale * δ := by
      have hu' : |u| ≤ B_u + navierGreenMaxNorm * δ := hu.trans_eq (by dsimp only [B_u]; ring)
      exact (abs_sub_clampSym_le hBu (by positivity) hu').trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ_pos.le)
    have hdy : |y - clampSym B_u y| ≤ scale * δ := by
      have hy' : |y| ≤ B_u + navierGreenMaxNorm * δ := hy.trans_eq (by dsimp only [B_u]; ring)
      exact (abs_sub_clampSym_le hBu (by positivity) hy').trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ_pos.le)
    have hdv : |v - clampSym B_v v| ≤ scale * δ := by
      have hv' : |v| ≤ B_v + (navierGreenMaxNorm * kernelMaxNorm k₀) * δ :=
        hv.trans_eq (by dsimp only [B_v]; ring)
      exact (abs_sub_clampSym_le hBv (by positivity) hv').trans
        (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hδ_pos.le)
    have hdz : |z - clampSym B_z z| ≤ scale * δ := by
      have hz' : |z| ≤ B_z + (navierGreenMaxNorm * kernelMaxNorm k₁) * δ :=
        hz.trans_eq (by dsimp only [B_z]; ring)
      exact (abs_sub_clampSym_le hBz (by positivity) hz').trans
        (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hδ_pos.le)
    have hdist_lt : dist (x, u, y, v, z) p₀ < r := by
      rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
      simp only [p₀, Real.dist_eq, sub_self, abs_zero]
      have hmax_le : max (0 : ℝ) (max |u - clampSym B_u u|
          (max |y - clampSym B_u y| (max |v - clampSym B_v v| |z - clampSym B_z z|))) ≤
          scale * δ :=
        max_le (by positivity) (max_le hdu (max_le hdy (max_le hdv hdz)))
      have hscaled_lt : scale * δ < r := by
        dsimp only [δ]
        rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
        nlinarith
      exact hmax_le.trans_lt hscaled_lt
    exact hr_sub (Metric.mem_thickening_iff.mpr ⟨p₀, hp₀_mem, hdist_lt⟩)
  have hf1 : ContDiffOn ℝ 1 f U := hf_cd.of_le (by norm_num)
  have hfd_cont : ContinuousOn (fderivWithin ℝ f U) U :=
    hf1.continuousOn_fderivWithin hU_open.uniqueDiffOn le_rfl
  obtain ⟨L₀', hL₀'⟩ :=
    (isCompact_domainDM k₀ k₁ (M + δ)).bddAbove_image (hfd_cont.norm.mono hD'_sub)
  let L : ℝ := max L₀' 0
  have hL_nn : 0 ≤ L := le_max_right _ _
  refine ⟨δ, L, hδ_pos, hL_nn, hD'_sub, fun x u₁ y₁ v₁ z₁ u₂ y₂ v₂ z₂ hp₁ hp₂ ↦ ?_⟩
  have hmv := (convex_domainDM k₀ k₁ (M + δ)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := f) (f' := fderivWithin ℝ f U) (C := L)
    (fun p hp ↦ (hf1.differentiableOn one_ne_zero p (hD'_sub hp)).hasFDerivWithinAt.mono hD'_sub)
    (fun p hp ↦ (hL₀' ⟨p, hp, rfl⟩).trans (le_max_left _ _))
    hp₁ hp₂
  rw [Real.norm_eq_abs] at hmv
  have hnorm_le : ‖(x, u₂, y₂, v₂, z₂) - (x, u₁, y₁, v₁, z₁)‖ ≤
      |u₂ - u₁| + |y₂ - y₁| + |v₂ - v₁| + |z₂ - z₁| := by
    rw [Prod.norm_def, Prod.norm_def, Prod.norm_def, Prod.norm_def]
    simp only [Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero, Real.norm_eq_abs]
    have h0 : (0 : ℝ) ≤ |u₂ - u₁| := abs_nonneg _
    have h1 : (0 : ℝ) ≤ |y₂ - y₁| := abs_nonneg _
    have h2 : (0 : ℝ) ≤ |v₂ - v₁| := abs_nonneg _
    have h3 : (0 : ℝ) ≤ |z₂ - z₁| := abs_nonneg _
    exact max_le (by linarith) (max_le (by linarith) (max_le (by linarith) (max_le (by linarith)
      (by linarith))))
  exact hmv.trans (mul_le_mul_of_nonneg_left hnorm_le hL_nn)

private lemma exists_nat_mul_inv_sq_le {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ {N : ℕ}, N₀ ≤ N → C * (1 / (N : ℝ)) ^ 2 ≤ ε := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (Real.sqrt (C / ε) + 1)
  refine ⟨max N₀ 1, le_max_right _ _, fun {N} hN ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hN1)
  have hN_gt : Real.sqrt (C / ε) < (N : ℝ) := by
    have : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr ((le_max_left _ _).trans hN)
    linarith [Real.sqrt_nonneg (C / ε)]
  have hsq : C / ε ≤ (N : ℝ) ^ 2 := by
    calc C / ε = Real.sqrt (C / ε) ^ 2 := (Real.sq_sqrt (div_nonneg hC hε.le)).symm
      _ ≤ (N : ℝ) ^ 2 := by
          refine sq_le_sq.mpr ?_
          rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hN_pos]
          exact hN_gt.le
  rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (sq_pos_of_pos hN_pos)]
  rw [div_le_iff₀ hε] at hsq
  linarith

private lemma kernel_eq_zero_of_kernelMaxNorm_eq_zero {k : ℝ × ℝ → ℝ}
    (hk : ContinuousOn k (Icc 0 1 ×ˢ Icc 0 1)) (hK : kernelMaxNorm k = 0)
    {x t : ℝ} (hx : x ∈ Icc 0 1) (ht : t ∈ Icc 0 1) : k (x, t) = 0 := by
  have hint_le : (∫ s in (0 : ℝ)..1, |k (x, s)|) ≤ 0 :=
    (integral_abs_le_kernelMaxNorm hk hx).trans_eq hK
  have hint_nonneg : 0 ≤ ∫ s in (0 : ℝ)..1, |k (x, s)| :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _
  have hint_eq : (∫ s in (0 : ℝ)..1, |k (x, s)|) = 0 := le_antisymm hint_le hint_nonneg
  have hslice_cont : ContinuousOn (fun s ↦ |k (x, s)|) (Icc 0 1) :=
    (hk.comp (continuousOn_const.prodMk continuousOn_id) fun _ hs ↦ ⟨hx, hs⟩).abs
  by_contra hne
  have hpos : 0 < |k (x, t)| := abs_pos.mpr hne
  obtain ⟨η, hη_pos, hη⟩ :=
    Metric.continuousOn_iff.mp hslice_cont t ht (|k (x, t)| / 2) (half_pos hpos)
  let δ : ℝ := min (η / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hη_pos) (by norm_num)
  let a : ℝ := max 0 (t - δ)
  let b : ℝ := min 1 (t + δ)
  have ha0 : 0 ≤ a := le_max_left _ _
  have hb1 : b ≤ 1 := min_le_left _ _
  have hab : a < b := by
    rcases ht with ⟨ht0, ht1⟩
    have hδ_half : δ ≤ 1 / 2 := min_le_right _ _
    dsimp only [a, b]
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hint_ab_ge : (|k (x, t)| / 2) * (b - a) ≤ ∫ s in a..b, |k (x, s)| := by
    have hconst : (∫ _ in a..b, (|k (x, t)| / 2)) = (|k (x, t)| / 2) * (b - a) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    rw [← hconst]
    refine intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
      ((hslice_cont.mono (Icc_subset_Icc ha0 hb1)).mono
        (uIcc_of_le hab.le).subset).intervalIntegrable
      fun s hs ↦ ?_
    have hs_mem : s ∈ Icc (0 : ℝ) 1 := Icc_subset_Icc ha0 hb1 hs
    have hdist : dist s t < η := by
      rw [Real.dist_eq, abs_lt]
      have ha_le : t - δ ≤ s := (le_max_right _ _).trans hs.1
      have hb_ge : s ≤ t + δ := hs.2.trans (min_le_right _ _)
      have hδ_eta : δ ≤ η / 2 := min_le_left _ _
      constructor <;> linarith
    have hclose := hη s hs_mem hdist
    rw [Real.dist_eq, abs_lt] at hclose
    linarith
  have hint_split : (∫ s in (0 : ℝ)..1, |k (x, s)|) =
      (∫ s in (0 : ℝ)..a, |k (x, s)|) +
        (∫ s in a..b, |k (x, s)|) + (∫ s in b..1, |k (x, s)|) := by
    have h0a : IntervalIntegrable (fun s ↦ |k (x, s)|) volume 0 a :=
      ((hslice_cont.mono (Icc_subset_Icc le_rfl (hab.le.trans hb1))).mono
        (uIcc_of_le ha0).subset).intervalIntegrable
    have hab_int : IntervalIntegrable (fun s ↦ |k (x, s)|) volume a b :=
      ((hslice_cont.mono (Icc_subset_Icc ha0 hb1)).mono
        (uIcc_of_le hab.le).subset).intervalIntegrable
    have hb1_int : IntervalIntegrable (fun s ↦ |k (x, s)|) volume b 1 :=
      ((hslice_cont.mono (Icc_subset_Icc (ha0.trans hab.le) le_rfl)).mono
        (uIcc_of_le hb1).subset).intervalIntegrable
    have h0b : IntervalIntegrable (fun s ↦ |k (x, s)|) volume 0 b := h0a.trans hab_int
    rw [intervalIntegral.integral_add_adjacent_intervals h0a hab_int,
      intervalIntegral.integral_add_adjacent_intervals h0b hb1_int]
  have h0a_nn : 0 ≤ ∫ s in (0 : ℝ)..a, |k (x, s)| :=
    intervalIntegral.integral_nonneg ha0 fun _ _ ↦ abs_nonneg _
  have hb1_nn : 0 ≤ ∫ s in b..1, |k (x, s)| :=
    intervalIntegral.integral_nonneg hb1 fun _ _ ↦ abs_nonneg _
  have hpos_prod : 0 < (|k (x, t)| / 2) * (b - a) := mul_pos (half_pos hpos) (sub_pos.mpr hab)
  linarith

private lemma discrete_stage_error_step
    {f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {k₀ k₁ : ℝ × ℝ → ℝ} {φ : ℝ → ℝ}
    {M δ C_Ψ : ℝ} {N₁ : ℕ}
    (hk₀ : ContDiffOn ℝ 2 k₀ (Icc 0 1 ×ˢ Icc 0 1))
    (hk₁ : ContDiffOn ℝ 2 k₁ (Icc 0 1 ×ˢ Icc 0 1))
    (hφ_cd : ContDiffOn ℝ 2 φ (Icc 0 1)) (hφ_maps : MapsTo φ (Icc 0 1) (Icc 0 1))
    (hM : 0 ≤ M) (hδ : 0 < δ)
    (hf_cont : ContinuousOn f (domainDM k₀ k₁ M))
    (hf_bound : ∀ p ∈ domainDM k₀ k₁ M, |f p| ≤ M)
    (hN₁ : 1 ≤ N₁) (hC_Ψ : 0 ≤ C_Ψ)
    {m : ℕ}
    (hpsi_cd : ContDiffOn ℝ 2 (contIterPsi f k₀ k₁ φ m) (Icc 0 1))
    (hu_cd : ContDiffOn ℝ 2 (contIterU f k₀ k₁ φ m) (Icc 0 1))
    (hy_cd : ContDiffOn ℝ 2 (contIterY f k₀ k₁ φ m) (Icc 0 1))
    (hΨ_err : ∀ {N : ℕ}, N₁ ≤ N → ∀ i : Fin (N + 1),
      |discIterPsi f k₀ k₁ φ N m i - contIterPsi f k₀ k₁ φ m (gridNode N i)| ≤
        C_Ψ * (1 / (N : ℝ)) ^ 2) :
    ∃ N₀ : ℕ, N₁ ≤ N₀ ∧ ∃ C_U C_Y C_V C_Z : ℝ,
      0 ≤ C_U ∧ 0 ≤ C_Y ∧ 0 ≤ C_V ∧ 0 ≤ C_Z ∧
      ∀ {N : ℕ}, N₀ ≤ N → ∀ i : Fin (N + 1),
        (gridNode N i, discIterU f k₀ k₁ φ N m i, discIterY f k₀ k₁ φ N m i,
          discIterV f k₀ k₁ φ N m i, discIterZ f k₀ k₁ φ N m i) ∈ domainDM k₀ k₁ (M + δ) ∧
        |discIterU f k₀ k₁ φ N m i - contIterU f k₀ k₁ φ m (gridNode N i)| ≤
          C_U * (1 / (N : ℝ)) ^ 2 ∧
        |discIterY f k₀ k₁ φ N m i - contIterY f k₀ k₁ φ m (gridNode N i)| ≤
          C_Y * (1 / (N : ℝ)) ^ 2 ∧
        |discIterV f k₀ k₁ φ N m i - contIterV f k₀ k₁ φ m (gridNode N i)| ≤
          C_V * (1 / (N : ℝ)) ^ 2 ∧
        |discIterZ f k₀ k₁ φ N m i - contIterZ f k₀ k₁ φ m (gridNode N i)| ≤
          C_Z * (1 / (N : ℝ)) ^ 2 := by
  obtain ⟨C_qG, hCqG, hqG⟩ := proposition2_trapQuad_error hpsi_cd hφ_maps
  obtain ⟨C_qV, hCqV, hqV⟩ := abs_fredholmOp_sub_trapQuad_le hk₀ hu_cd
  obtain ⟨C_qZ, hCqZ, hqZ⟩ := abs_fredholmOp_sub_trapQuad_le hk₁ hy_cd
  have hSq_comp : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨K₀_sup, hK₀_sup⟩ := hSq_comp.bddAbove_image hk₀.continuousOn.abs
  obtain ⟨K₁_sup, hK₁_sup⟩ := hSq_comp.bddAbove_image hk₁.continuousOn.abs
  let B₀ : ℝ := max K₀_sup 0
  let B₁ : ℝ := max K₁_sup 0
  have hB₀ : 0 ≤ B₀ := le_max_right _ _
  have hB₁ : 0 ≤ B₁ := le_max_right _ _
  let C_U : ℝ := C_qG + C_Ψ
  let C_Y : ℝ := C_qG + C_Ψ
  let C_V : ℝ := C_qV + B₀ * C_U
  let C_Z : ℝ := C_qZ + B₁ * C_Y
  have hCU : 0 ≤ C_U := by dsimp only [C_U]; positivity
  have hCY : 0 ≤ C_Y := by dsimp only [C_Y]; positivity
  have hCV : 0 ≤ C_V := by dsimp only [C_V]; positivity
  have hCZ : 0 ≤ C_Z := by dsimp only [C_Z]; positivity
  have hU_step : ∀ {N : ℕ}, N₁ ≤ N → ∀ i : Fin (N + 1),
      |discIterU f k₀ k₁ φ N m i - contIterU f k₀ k₁ φ m (gridNode N i)| ≤
        C_U * (1 / (N : ℝ)) ^ 2 := by
    intro N hN i
    have hN1 : 1 ≤ N := hN₁.trans hN
    have hxi : gridNode N i ∈ Icc (0 : ℝ) 1 := gridNode_mem_Icc hN1 i
    let Utilde : ℝ :=
      trapQuad N (fun j ↦ navierGreen (gridNode N i) (gridNode N j) *
        contIterPsi f k₀ k₁ φ m (gridNode N j))
    have h1 : |discIterU f k₀ k₁ φ N m i - Utilde| ≤ C_Ψ * (1 / (N : ℝ)) ^ 2 := by
      refine abs_trapQuad_sub_le hN1 fun j ↦ ?_
      have hxj : gridNode N j ∈ Icc (0 : ℝ) 1 := gridNode_mem_Icc hN1 j
      have hsub : navierGreen (gridNode N i) (gridNode N j) * discIterPsi f k₀ k₁ φ N m j -
          navierGreen (gridNode N i) (gridNode N j) * contIterPsi f k₀ k₁ φ m (gridNode N j) =
          navierGreen (gridNode N i) (gridNode N j) *
            (discIterPsi f k₀ k₁ φ N m j - contIterPsi f k₀ k₁ φ m (gridNode N j)) := by ring
      rw [hsub, abs_mul]
      have hg_le1 : |navierGreen (gridNode N i) (gridNode N j)| ≤ 1 :=
        (abs_navierGreen_le hxi hxj).trans (by norm_num)
      exact (mul_le_mul hg_le1 (hΨ_err hN j) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have h2 : |Utilde - contIterU f k₀ k₁ φ m (gridNode N i)| ≤ C_qG * (1 / (N : ℝ)) ^ 2 := by
      rw [abs_sub_comm]; exact (hqG hN1 i).1
    calc |discIterU f k₀ k₁ φ N m i - contIterU f k₀ k₁ φ m (gridNode N i)|
        ≤ |discIterU f k₀ k₁ φ N m i - Utilde| +
            |Utilde - contIterU f k₀ k₁ φ m (gridNode N i)| := abs_sub_le _ _ _
      _ ≤ C_Ψ * (1 / (N : ℝ)) ^ 2 + C_qG * (1 / (N : ℝ)) ^ 2 := add_le_add h1 h2
      _ = C_U * (1 / (N : ℝ)) ^ 2 := by dsimp only [C_U]; ring
  have hY_step : ∀ {N : ℕ}, N₁ ≤ N → ∀ i : Fin (N + 1),
      |discIterY f k₀ k₁ φ N m i - contIterY f k₀ k₁ φ m (gridNode N i)| ≤
        C_Y * (1 / (N : ℝ)) ^ 2 := by
    intro N hN i
    have hN1 : 1 ≤ N := hN₁.trans hN
    have hxi : gridNode N i ∈ Icc (0 : ℝ) 1 := gridNode_mem_Icc hN1 i
    let Ytilde : ℝ :=
      trapQuad N (fun j ↦ navierGreen (φ (gridNode N i)) (gridNode N j) *
        contIterPsi f k₀ k₁ φ m (gridNode N j))
    have h1 : |discIterY f k₀ k₁ φ N m i - Ytilde| ≤ C_Ψ * (1 / (N : ℝ)) ^ 2 := by
      refine abs_trapQuad_sub_le hN1 fun j ↦ ?_
      have hxj : gridNode N j ∈ Icc (0 : ℝ) 1 := gridNode_mem_Icc hN1 j
      have hsub : navierGreen (φ (gridNode N i)) (gridNode N j) * discIterPsi f k₀ k₁ φ N m j -
          navierGreen (φ (gridNode N i)) (gridNode N j) * contIterPsi f k₀ k₁ φ m (gridNode N j) =
          navierGreen (φ (gridNode N i)) (gridNode N j) *
            (discIterPsi f k₀ k₁ φ N m j - contIterPsi f k₀ k₁ φ m (gridNode N j)) := by ring
      rw [hsub, abs_mul]
      have hg_le1 : |navierGreen (φ (gridNode N i)) (gridNode N j)| ≤ 1 :=
        (abs_navierGreen_le (hφ_maps hxi) hxj).trans (by norm_num)
      exact (mul_le_mul hg_le1 (hΨ_err hN j) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have h2 : |Ytilde - contIterY f k₀ k₁ φ m (gridNode N i)| ≤ C_qG * (1 / (N : ℝ)) ^ 2 := by
      rw [abs_sub_comm]; exact (hqG hN1 i).2
    calc |discIterY f k₀ k₁ φ N m i - contIterY f k₀ k₁ φ m (gridNode N i)|
        ≤ |discIterY f k₀ k₁ φ N m i - Ytilde| +
            |Ytilde - contIterY f k₀ k₁ φ m (gridNode N i)| := abs_sub_le _ _ _
      _ ≤ C_Ψ * (1 / (N : ℝ)) ^ 2 + C_qG * (1 / (N : ℝ)) ^ 2 := add_le_add h1 h2
      _ = C_Y * (1 / (N : ℝ)) ^ 2 := by dsimp only [C_Y]; ring
  have hV_step : ∀ {N : ℕ}, N₁ ≤ N → ∀ i : Fin (N + 1),
      |discIterV f k₀ k₁ φ N m i - contIterV f k₀ k₁ φ m (gridNode N i)| ≤
        C_V * (1 / (N : ℝ)) ^ 2 := by
    intro N hN i
    have hN1 : 1 ≤ N := hN₁.trans hN
    have hxi : gridNode N i ∈ Icc (0 : ℝ) 1 := gridNode_mem_Icc hN1 i
    let Vtilde : ℝ :=
      trapQuad N (fun j ↦ k₀ (gridNode N i, gridNode N j) * contIterU f k₀ k₁ φ m (gridNode N j))
    have hV1 : |discIterV f k₀ k₁ φ N m i - Vtilde| ≤ (B₀ * C_U) * (1 / (N : ℝ)) ^ 2 := by
      refine abs_trapQuad_sub_le hN1 fun j ↦ ?_
      have hxj : gridNode N j ∈ Icc (0 : ℝ) 1 := gridNode_mem_Icc hN1 j
      have hsub : k₀ (gridNode N i, gridNode N j) * discIterU f k₀ k₁ φ N m j -
          k₀ (gridNode N i, gridNode N j) * contIterU f k₀ k₁ φ m (gridNode N j) =
          k₀ (gridNode N i, gridNode N j) *
            (discIterU f k₀ k₁ φ N m j - contIterU f k₀ k₁ φ m (gridNode N j)) := by ring
      rw [hsub, abs_mul]
      have hk0_le : |k₀ (gridNode N i, gridNode N j)| ≤ B₀ :=
        (hK₀_sup ⟨(gridNode N i, gridNode N j), ⟨hxi, hxj⟩, rfl⟩).trans (le_max_left _ _)
      exact (mul_le_mul hk0_le (hU_step hN j) (abs_nonneg _) hB₀).trans_eq (by ring)
    have hV2 : |Vtilde - contIterV f k₀ k₁ φ m (gridNode N i)| ≤ C_qV * (1 / (N : ℝ)) ^ 2 := by
      rw [abs_sub_comm]; exact hqV hN1 hxi
    calc |discIterV f k₀ k₁ φ N m i - contIterV f k₀ k₁ φ m (gridNode N i)|
        ≤ |discIterV f k₀ k₁ φ N m i - Vtilde| +
            |Vtilde - contIterV f k₀ k₁ φ m (gridNode N i)| := abs_sub_le _ _ _
      _ ≤ (B₀ * C_U) * (1 / (N : ℝ)) ^ 2 + C_qV * (1 / (N : ℝ)) ^ 2 := add_le_add hV1 hV2
      _ = C_V * (1 / (N : ℝ)) ^ 2 := by dsimp only [C_V]; ring
  have hZ_step : ∀ {N : ℕ}, N₁ ≤ N → ∀ i : Fin (N + 1),
      |discIterZ f k₀ k₁ φ N m i - contIterZ f k₀ k₁ φ m (gridNode N i)| ≤
        C_Z * (1 / (N : ℝ)) ^ 2 := by
    intro N hN i
    have hN1 : 1 ≤ N := hN₁.trans hN
    have hxi : gridNode N i ∈ Icc (0 : ℝ) 1 := gridNode_mem_Icc hN1 i
    let Ztilde : ℝ :=
      trapQuad N (fun j ↦ k₁ (gridNode N i, gridNode N j) * contIterY f k₀ k₁ φ m (gridNode N j))
    have hZ1 : |discIterZ f k₀ k₁ φ N m i - Ztilde| ≤ (B₁ * C_Y) * (1 / (N : ℝ)) ^ 2 := by
      refine abs_trapQuad_sub_le hN1 fun j ↦ ?_
      have hxj : gridNode N j ∈ Icc (0 : ℝ) 1 := gridNode_mem_Icc hN1 j
      have hsub : k₁ (gridNode N i, gridNode N j) * discIterY f k₀ k₁ φ N m j -
          k₁ (gridNode N i, gridNode N j) * contIterY f k₀ k₁ φ m (gridNode N j) =
          k₁ (gridNode N i, gridNode N j) *
            (discIterY f k₀ k₁ φ N m j - contIterY f k₀ k₁ φ m (gridNode N j)) := by ring
      rw [hsub, abs_mul]
      have hk1_le : |k₁ (gridNode N i, gridNode N j)| ≤ B₁ :=
        (hK₁_sup ⟨(gridNode N i, gridNode N j), ⟨hxi, hxj⟩, rfl⟩).trans (le_max_left _ _)
      exact (mul_le_mul hk1_le (hY_step hN j) (abs_nonneg _) hB₁).trans_eq (by ring)
    have hZ2 : |Ztilde - contIterZ f k₀ k₁ φ m (gridNode N i)| ≤ C_qZ * (1 / (N : ℝ)) ^ 2 := by
      rw [abs_sub_comm, contIterZ_eq_fredholmOp_contIterY]
      exact hqZ hN1 hxi
    calc |discIterZ f k₀ k₁ φ N m i - contIterZ f k₀ k₁ φ m (gridNode N i)|
        ≤ |discIterZ f k₀ k₁ φ N m i - Ztilde| +
            |Ztilde - contIterZ f k₀ k₁ φ m (gridNode N i)| := abs_sub_le _ _ _
      _ ≤ (B₁ * C_Y) * (1 / (N : ℝ)) ^ 2 + C_qZ * (1 / (N : ℝ)) ^ 2 := add_le_add hZ1 hZ2
      _ = C_Z * (1 / (N : ℝ)) ^ 2 := by dsimp only [C_Z]; ring
  have hm₀_pos : 0 < navierGreenMaxNorm := navierGreenMaxNorm_pos
  have hk₀_nn : 0 ≤ kernelMaxNorm k₀ := kernelMaxNorm_nonneg k₀
  have hk₁_nn : 0 ≤ kernelMaxNorm k₁ := kernelMaxNorm_nonneg k₁
  obtain ⟨N_U, _, hNU⟩ := exists_nat_mul_inv_sq_le hCU (mul_pos hm₀_pos hδ)
  obtain ⟨N_Y, _, hNY⟩ := exists_nat_mul_inv_sq_le hCY (mul_pos hm₀_pos hδ)
  obtain ⟨N_V, hNV_bound⟩ : ∃ N_V : ℕ, ∀ {N : ℕ}, N₁ ≤ N → N_V ≤ N → ∀ i : Fin (N + 1),
      |discIterV f k₀ k₁ φ N m i| ≤ navierGreenMaxNorm * kernelMaxNorm k₀ * (M + δ) := by
    rcases eq_or_lt_of_le hk₀_nn with hK0_zero | hK0_pos
    · refine ⟨1, fun {N} hN _ i ↦ ?_⟩
      have hxi : gridNode N i ∈ Icc (0 : ℝ) 1 := gridNode_mem_Icc (hN₁.trans hN) i
      have hk₀_eq0 : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, k₀ p = 0 := fun p hp ↦
        kernel_eq_zero_of_kernelMaxNorm_eq_zero hk₀.continuousOn hK0_zero.symm hp.1 hp.2
      have hV0 : discIterV f k₀ k₁ φ N m i = 0 := by
        rw [discIterV, discIterVOfU, trapQuad_def]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [hk₀_eq0 _ ⟨hxi, gridNode_mem_Icc (hN₁.trans hN) j⟩]
        ring
      rw [hV0, abs_zero, ← hK0_zero, mul_zero, zero_mul]
    · obtain ⟨N_V, _, hNV⟩ :=
        exists_nat_mul_inv_sq_le hCV (mul_pos (mul_pos hm₀_pos hK0_pos) hδ)
      refine ⟨N_V, fun {N} hN hNV_le i ↦ ?_⟩
      have hxi : gridNode N i ∈ Icc (0 : ℝ) 1 := gridNode_mem_Icc (hN₁.trans hN) i
      have hpsi_in := contIterPsi_continuousOn_and_bound hk₀.continuousOn hk₁.continuousOn
        hφ_cd.continuousOn hφ_maps hM hf_cont hf_bound m
      have hu_bound : ∀ t ∈ Icc (0 : ℝ) 1, |contIterU f k₀ k₁ φ m t| ≤ navierGreenMaxNorm * M :=
        fun t ht ↦ abs_navierGreenOp_le hpsi_in.1 hpsi_in.2 ht
      have hv_bound : |contIterV f k₀ k₁ φ m (gridNode N i)| ≤
          kernelMaxNorm k₀ * (navierGreenMaxNorm * M) :=
        abs_fredholmOp_le hk₀.continuousOn (continuousOn_navierGreenOp hpsi_in.1) hu_bound hxi
      calc |discIterV f k₀ k₁ φ N m i|
          ≤ |discIterV f k₀ k₁ φ N m i - contIterV f k₀ k₁ φ m (gridNode N i)| +
              |contIterV f k₀ k₁ φ m (gridNode N i)| := by
            simpa using abs_sub_le (discIterV f k₀ k₁ φ N m i)
              (contIterV f k₀ k₁ φ m (gridNode N i)) (0 : ℝ)
        _ ≤ C_V * (1 / (N : ℝ)) ^ 2 + kernelMaxNorm k₀ * (navierGreenMaxNorm * M) :=
            add_le_add (hV_step hN i) hv_bound
        _ ≤ navierGreenMaxNorm * kernelMaxNorm k₀ * δ +
              kernelMaxNorm k₀ * (navierGreenMaxNorm * M) :=
            add_le_add (hNV hNV_le) le_rfl
        _ = navierGreenMaxNorm * kernelMaxNorm k₀ * (M + δ) := by ring
  obtain ⟨N_Z, hNZ_bound⟩ : ∃ N_Z : ℕ, ∀ {N : ℕ}, N₁ ≤ N → N_Z ≤ N → ∀ i : Fin (N + 1),
      |discIterZ f k₀ k₁ φ N m i| ≤ navierGreenMaxNorm * kernelMaxNorm k₁ * (M + δ) := by
    rcases eq_or_lt_of_le hk₁_nn with hK1_zero | hK1_pos
    · refine ⟨1, fun {N} hN _ i ↦ ?_⟩
      have hxi : gridNode N i ∈ Icc (0 : ℝ) 1 := gridNode_mem_Icc (hN₁.trans hN) i
      have hk₁_eq0 : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, k₁ p = 0 := fun p hp ↦
        kernel_eq_zero_of_kernelMaxNorm_eq_zero hk₁.continuousOn hK1_zero.symm hp.1 hp.2
      have hZ0 : discIterZ f k₀ k₁ φ N m i = 0 := by
        rw [discIterZ, discIterZOfY, trapQuad_def]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [hk₁_eq0 _ ⟨hxi, gridNode_mem_Icc (hN₁.trans hN) j⟩]
        ring
      rw [hZ0, abs_zero, ← hK1_zero, mul_zero, zero_mul]
    · obtain ⟨N_Z, _, hNZ⟩ :=
        exists_nat_mul_inv_sq_le hCZ (mul_pos (mul_pos hm₀_pos hK1_pos) hδ)
      refine ⟨N_Z, fun {N} hN hNZ_le i ↦ ?_⟩
      have hxi : gridNode N i ∈ Icc (0 : ℝ) 1 := gridNode_mem_Icc (hN₁.trans hN) i
      have hpsi_in := contIterPsi_continuousOn_and_bound hk₀.continuousOn hk₁.continuousOn
        hφ_cd.continuousOn hφ_maps hM hf_cont hf_bound m
      have hy_bound : ∀ t ∈ Icc (0 : ℝ) 1, |contIterY f k₀ k₁ φ m t| ≤ navierGreenMaxNorm * M :=
        fun t ht ↦ abs_navierGreenOp_le hpsi_in.1 hpsi_in.2 (hφ_maps ht)
      have hz_bound : |contIterZ f k₀ k₁ φ m (gridNode N i)| ≤
          kernelMaxNorm k₁ * (navierGreenMaxNorm * M) := by
        rw [contIterZ_eq_fredholmOp_contIterY]
        exact abs_fredholmOp_le hk₁.continuousOn
          ((continuousOn_navierGreenOp hpsi_in.1).comp hφ_cd.continuousOn hφ_maps) hy_bound hxi
      calc |discIterZ f k₀ k₁ φ N m i|
          ≤ |discIterZ f k₀ k₁ φ N m i - contIterZ f k₀ k₁ φ m (gridNode N i)| +
              |contIterZ f k₀ k₁ φ m (gridNode N i)| := by
            simpa using abs_sub_le (discIterZ f k₀ k₁ φ N m i)
              (contIterZ f k₀ k₁ φ m (gridNode N i)) (0 : ℝ)
        _ ≤ C_Z * (1 / (N : ℝ)) ^ 2 + kernelMaxNorm k₁ * (navierGreenMaxNorm * M) :=
            add_le_add (hZ_step hN i) hz_bound
        _ ≤ navierGreenMaxNorm * kernelMaxNorm k₁ * δ +
              kernelMaxNorm k₁ * (navierGreenMaxNorm * M) :=
            add_le_add (hNZ hNZ_le) le_rfl
        _ = navierGreenMaxNorm * kernelMaxNorm k₁ * (M + δ) := by ring
  let N₀ : ℕ := max N₁ (max (max N_U N_Y) (max N_V N_Z))
  refine ⟨N₀, le_max_left _ _, C_U, C_Y, C_V, C_Z, hCU, hCY, hCV, hCZ, fun {N} hN i ↦ ?_⟩
  have hN_N₁ : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN1 : 1 ≤ N := hN₁.trans hN_N₁
  have hN_NU : N_U ≤ N :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hN
  have hN_NY : N_Y ≤ N :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hN
  have hN_NV : N_V ≤ N :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN
  have hN_NZ : N_Z ≤ N :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN
  have hxi : gridNode N i ∈ Icc (0 : ℝ) 1 := gridNode_mem_Icc hN1 i
  have hpsi_in := contIterPsi_continuousOn_and_bound hk₀.continuousOn hk₁.continuousOn
    hφ_cd.continuousOn hφ_maps hM hf_cont hf_bound m
  have hU_mem : |discIterU f k₀ k₁ φ N m i| ≤ navierGreenMaxNorm * (M + δ) := by
    calc |discIterU f k₀ k₁ φ N m i|
        ≤ |discIterU f k₀ k₁ φ N m i - contIterU f k₀ k₁ φ m (gridNode N i)| +
            |contIterU f k₀ k₁ φ m (gridNode N i)| := by
          simpa using abs_sub_le (discIterU f k₀ k₁ φ N m i)
            (contIterU f k₀ k₁ φ m (gridNode N i)) (0 : ℝ)
      _ ≤ C_U * (1 / (N : ℝ)) ^ 2 + navierGreenMaxNorm * M :=
          add_le_add (hU_step hN_N₁ i) (abs_navierGreenOp_le hpsi_in.1 hpsi_in.2 hxi)
      _ ≤ navierGreenMaxNorm * δ + navierGreenMaxNorm * M := add_le_add (hNU hN_NU) le_rfl
      _ = navierGreenMaxNorm * (M + δ) := by ring
  have hY_mem : |discIterY f k₀ k₁ φ N m i| ≤ navierGreenMaxNorm * (M + δ) := by
    calc |discIterY f k₀ k₁ φ N m i|
        ≤ |discIterY f k₀ k₁ φ N m i - contIterY f k₀ k₁ φ m (gridNode N i)| +
            |contIterY f k₀ k₁ φ m (gridNode N i)| := by
          simpa using abs_sub_le (discIterY f k₀ k₁ φ N m i)
            (contIterY f k₀ k₁ φ m (gridNode N i)) (0 : ℝ)
      _ ≤ C_Y * (1 / (N : ℝ)) ^ 2 + navierGreenMaxNorm * M :=
          add_le_add (hY_step hN_N₁ i) (abs_navierGreenOp_le hpsi_in.1 hpsi_in.2 (hφ_maps hxi))
      _ ≤ navierGreenMaxNorm * δ + navierGreenMaxNorm * M := add_le_add (hNY hN_NY) le_rfl
      _ = navierGreenMaxNorm * (M + δ) := by ring
  refine ⟨?_, hU_step hN_N₁ i, hY_step hN_N₁ i, hV_step hN_N₁ i, hZ_step hN_N₁ i⟩
  rw [mem_domainDM_iff]
  exact ⟨hxi, hU_mem, hY_mem, hNV_bound hN_N₁ hN_NV i, hNZ_bound hN_N₁ hN_NZ i⟩

/-- **Proposition 3 (`\label{prop3}`, `\eqref{eq:prop3a}`, `\eqref{eq:prop3b}`)**: under the
assumptions of Proposition 1 (`\label{prop1}`, with `U` an open neighborhood of `𝒟_M`), for every
step `m ≥ 0` the grid errors `‖Ψ_m - ψ_m‖_{bar{ω}_h}`, `‖U_m - u_m‖_{bar{ω}_h}`,
`‖Y_m - y_m‖_{bar{ω}_h}`, `‖V_m - v_m‖_{bar{ω}_h}`, and `‖Z_m - z_m‖_{bar{ω}_h}` are `O(h²)`. -/
theorem proposition3_discrete_error
    {f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {k₀ k₁ : ℝ × ℝ → ℝ} {φ : ℝ → ℝ}
    {M : ℝ} {U : Set (ℝ × ℝ × ℝ × ℝ × ℝ)}
    (hk₀ : ContDiffOn ℝ 2 k₀ (Icc 0 1 ×ˢ Icc 0 1))
    (hk₁ : ContDiffOn ℝ 2 k₁ (Icc 0 1 ×ˢ Icc 0 1))
    (hφ_cd : ContDiffOn ℝ 2 φ (Icc 0 1)) (hφ_maps : MapsTo φ (Icc 0 1) (Icc 0 1))
    (hM : 0 ≤ M) (hU_open : IsOpen U) (hU_sub : domainDM k₀ k₁ M ⊆ U)
    (hf_cd : ContDiffOn ℝ 2 f U) (hf_bound : ∀ p ∈ domainDM k₀ k₁ M, |f p| ≤ M) (m : ℕ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∃ C_Ψ C_U C_Y C_V C_Z : ℝ,
      0 ≤ C_Ψ ∧ 0 ≤ C_U ∧ 0 ≤ C_Y ∧ 0 ≤ C_V ∧ 0 ≤ C_Z ∧
      ∀ {N : ℕ}, N₀ ≤ N → ∀ i : Fin (N + 1),
        |discIterPsi f k₀ k₁ φ N m i - contIterPsi f k₀ k₁ φ m (gridNode N i)| ≤
          C_Ψ * (1 / (N : ℝ)) ^ 2 ∧
        |discIterU f k₀ k₁ φ N m i - contIterU f k₀ k₁ φ m (gridNode N i)| ≤
          C_U * (1 / (N : ℝ)) ^ 2 ∧
        |discIterY f k₀ k₁ φ N m i - contIterY f k₀ k₁ φ m (gridNode N i)| ≤
          C_Y * (1 / (N : ℝ)) ^ 2 ∧
        |discIterV f k₀ k₁ φ N m i - contIterV f k₀ k₁ φ m (gridNode N i)| ≤
          C_V * (1 / (N : ℝ)) ^ 2 ∧
        |discIterZ f k₀ k₁ φ N m i - contIterZ f k₀ k₁ φ m (gridNode N i)| ≤
          C_Z * (1 / (N : ℝ)) ^ 2 := by
  obtain ⟨δ, L, hδ, hL, hD'_sub, hLip⟩ :=
    exists_enlarged_domainDM_lipschitz hM hU_open hU_sub hf_cd
  have hsmooth : ∀ n : ℕ,
      ContDiffOn ℝ 2 (contIterPsi f k₀ k₁ φ n) (Icc 0 1) ∧
      ContDiffOn ℝ 2 (contIterU f k₀ k₁ φ n) (Icc 0 1) ∧
      ContDiffOn ℝ 2 (contIterY f k₀ k₁ φ n) (Icc 0 1) := by
    intro n
    have h1 := proposition1_contIter_smoothness hk₀ hk₁ hφ_cd hφ_maps hM hU_sub hf_cd hf_bound n
    exact ⟨h1.1, h1.2.1.of_le (by norm_num), h1.2.2.1⟩
  have hf_cont : ContinuousOn f (domainDM k₀ k₁ M) := hf_cd.continuousOn.mono hU_sub
  induction m with
  | zero =>
    obtain ⟨N₀, hN₀, C_U, C_Y, C_V, C_Z, hCU, hCY, hCV, hCZ, hstep⟩ :=
      discrete_stage_error_step hk₀ hk₁ hφ_cd hφ_maps hM hδ hf_cont hf_bound
        le_rfl le_rfl (hsmooth 0).1 (hsmooth 0).2.1 (hsmooth 0).2.2
        (fun _ i ↦ by simp [discIterPsi_zero, contIterPsi_zero])
    refine ⟨N₀, hN₀, 0, C_U, C_Y, C_V, C_Z, le_rfl, hCU, hCY, hCV, hCZ, fun {N} hN i ↦ ?_⟩
    obtain ⟨_, hU, hY, hV, hZ⟩ := hstep hN i
    exact ⟨by simp [discIterPsi_zero, contIterPsi_zero], hU, hY, hV, hZ⟩
  | succ m ih =>
    obtain ⟨N_m, hNm, C_Ψm, C_Um, C_Ym, C_Vm, C_Zm, hCΨm, _, _, _, _, hIH⟩ := ih
    obtain ⟨N_step, hNstep, C_U', C_Y', C_V', C_Z', hCU', hCY', hCV', hCZ', hstep_m⟩ :=
      discrete_stage_error_step hk₀ hk₁ hφ_cd hφ_maps hM hδ hf_cont hf_bound
        hNm hCΨm (hsmooth m).1 (hsmooth m).2.1 (hsmooth m).2.2
        (fun {N} hN i ↦ (hIH hN i).1)
    have hNstep1 : 1 ≤ N_step := hNm.trans hNstep
    let C_Ψ1 : ℝ := L * (C_U' + C_Y' + C_V' + C_Z')
    have hCΨ1 : 0 ≤ C_Ψ1 := by dsimp only [C_Ψ1]; positivity
    have hΨ1_err : ∀ {N : ℕ}, N_step ≤ N → ∀ i : Fin (N + 1),
        |discIterPsi f k₀ k₁ φ N (m + 1) i - contIterPsi f k₀ k₁ φ (m + 1) (gridNode N i)| ≤
          C_Ψ1 * (1 / (N : ℝ)) ^ 2 := by
      intro N hN i
      have hN1 : 1 ≤ N := hNstep1.trans hN
      have hxi : gridNode N i ∈ Icc (0 : ℝ) 1 := gridNode_mem_Icc hN1 i
      obtain ⟨hdisc_mem, hU, hY, hV, hZ⟩ := hstep_m hN i
      have hpsi_in := contIterPsi_continuousOn_and_bound hk₀.continuousOn hk₁.continuousOn
        hφ_cd.continuousOn hφ_maps hM hf_cont hf_bound m
      have hcont_mem : (gridNode N i, contIterU f k₀ k₁ φ m (gridNode N i),
          contIterY f k₀ k₁ φ m (gridNode N i), contIterV f k₀ k₁ φ m (gridNode N i),
          contIterZ f k₀ k₁ φ m (gridNode N i)) ∈ domainDM k₀ k₁ (M + δ) := by
        rw [mem_domainDM_iff]
        have hm₀ : 0 ≤ navierGreenMaxNorm := navierGreenMaxNorm_pos.le
        have hk₀_nn : 0 ≤ kernelMaxNorm k₀ := kernelMaxNorm_nonneg k₀
        have hk₁_nn : 0 ≤ kernelMaxNorm k₁ := kernelMaxNorm_nonneg k₁
        refine ⟨hxi, ?_, ?_, ?_, ?_⟩
        · exact (abs_navierGreenOp_le hpsi_in.1 hpsi_in.2 hxi).trans
            (mul_le_mul_of_nonneg_left (by linarith) hm₀)
        · exact (abs_navierGreenOp_le hpsi_in.1 hpsi_in.2 (hφ_maps hxi)).trans
            (mul_le_mul_of_nonneg_left (by linarith) hm₀)
        · refine (abs_fredholmOp_le hk₀.continuousOn (continuousOn_navierGreenOp hpsi_in.1)
            (fun t ht ↦ abs_navierGreenOp_le hpsi_in.1 hpsi_in.2 ht) hxi).trans ?_
          calc kernelMaxNorm k₀ * (navierGreenMaxNorm * M)
              = navierGreenMaxNorm * kernelMaxNorm k₀ * M := by ring
            _ ≤ navierGreenMaxNorm * kernelMaxNorm k₀ * (M + δ) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        · rw [contIterZ_eq_fredholmOp_contIterY]
          refine (abs_fredholmOp_le hk₁.continuousOn
            ((continuousOn_navierGreenOp hpsi_in.1).comp hφ_cd.continuousOn hφ_maps)
            (fun t ht ↦ abs_navierGreenOp_le hpsi_in.1 hpsi_in.2 (hφ_maps ht)) hxi).trans ?_
          calc kernelMaxNorm k₁ * (navierGreenMaxNorm * M)
              = navierGreenMaxNorm * kernelMaxNorm k₁ * M := by ring
            _ ≤ navierGreenMaxNorm * kernelMaxNorm k₁ * (M + δ) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      rw [discIterPsi_succ, contIterPsi_succ_eq_f]
      calc |f (gridNode N i, discIterU f k₀ k₁ φ N m i, discIterY f k₀ k₁ φ N m i,
              discIterV f k₀ k₁ φ N m i, discIterZ f k₀ k₁ φ N m i) -
            f (gridNode N i, contIterU f k₀ k₁ φ m (gridNode N i),
              contIterY f k₀ k₁ φ m (gridNode N i), contIterV f k₀ k₁ φ m (gridNode N i),
              contIterZ f k₀ k₁ φ m (gridNode N i))|
          ≤ L * (|discIterU f k₀ k₁ φ N m i - contIterU f k₀ k₁ φ m (gridNode N i)| +
              |discIterY f k₀ k₁ φ N m i - contIterY f k₀ k₁ φ m (gridNode N i)| +
              |discIterV f k₀ k₁ φ N m i - contIterV f k₀ k₁ φ m (gridNode N i)| +
              |discIterZ f k₀ k₁ φ N m i - contIterZ f k₀ k₁ φ m (gridNode N i)|) :=
            hLip _ _ _ _ _ _ _ _ _ hcont_mem hdisc_mem
        _ ≤ L * (C_U' * (1 / (N : ℝ)) ^ 2 + C_Y' * (1 / (N : ℝ)) ^ 2 +
              C_V' * (1 / (N : ℝ)) ^ 2 + C_Z' * (1 / (N : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left
              (add_le_add (add_le_add (add_le_add hU hY) hV) hZ) hL
        _ = C_Ψ1 * (1 / (N : ℝ)) ^ 2 := by dsimp only [C_Ψ1]; ring
    obtain ⟨N₁, hN₁, C_U1, C_Y1, C_V1, C_Z1, hCU1, hCY1, hCV1, hCZ1, hstep_m1⟩ :=
      discrete_stage_error_step hk₀ hk₁ hφ_cd hφ_maps hM hδ hf_cont hf_bound
        hNstep1 hCΨ1 (hsmooth (m + 1)).1 (hsmooth (m + 1)).2.1 (hsmooth (m + 1)).2.2 hΨ1_err
    refine ⟨N₁, hNstep1.trans hN₁, C_Ψ1, C_U1, C_Y1, C_V1, C_Z1, hCΨ1, hCU1, hCY1, hCV1, hCZ1,
      fun {N} hN i ↦ ?_⟩
    obtain ⟨_, hU1, hY1, hV1, hZ1⟩ := hstep_m1 hN i
    exact ⟨hΨ1_err (hN₁.trans hN) i, hU1, hY1, hV1, hZ1⟩

/-- **Theorem 4 (`\label{thm4}`, `\eqref{eqthm4}`)**: under the combined hypotheses of Theorem 1
and Proposition 1 (`\label{prop1}`, with `U` an open neighborhood of `𝒟_M`),
the total error between the discrete iterative approximation `U_m` on `\bar{ω}_h` and the exact
solution `u` satisfies `‖U_m - u‖_{bar{ω}_h} ≤ M₀ p_m d + O(h²)`. -/
theorem theorem4_total_discrete_error
    {f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {k₀ k₁ : ℝ × ℝ → ℝ} {φ u : ℝ → ℝ}
    {M L₀ L₁ L₂ L₃ : ℝ} {U : Set (ℝ × ℝ × ℝ × ℝ × ℝ)}
    (hk₀ : ContDiffOn ℝ 2 k₀ (Icc 0 1 ×ˢ Icc 0 1))
    (hk₁ : ContDiffOn ℝ 2 k₁ (Icc 0 1 ×ˢ Icc 0 1))
    (hφ_cd : ContDiffOn ℝ 2 φ (Icc 0 1)) (hφ_maps : MapsTo φ (Icc 0 1) (Icc 0 1))
    (hM : 0 < M)
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hL₃ : 0 ≤ L₃)
    (hU_open : IsOpen U) (hU_sub : domainDM k₀ k₁ M ⊆ U)
    (hf_cd : ContDiffOn ℝ 2 f U)
    (hf_bound : ∀ p ∈ domainDM k₀ k₁ M, |f p| ≤ M)
    (hf_lip : ∀ x u₁ y₁ v₁ z₁ u₂ y₂ v₂ z₂,
      (x, u₁, y₁, v₁, z₁) ∈ domainDM k₀ k₁ M → (x, u₂, y₂, v₂, z₂) ∈ domainDM k₀ k₁ M →
      |f (x, u₂, y₂, v₂, z₂) - f (x, u₁, y₁, v₁, z₁)| ≤
        L₀ * |u₂ - u₁| + L₁ * |y₂ - y₁| + L₂ * |v₂ - v₁| + L₃ * |z₂ - z₁|)
    (hq : (L₀ + L₁ + L₂ * kernelMaxNorm k₀ + L₃ * kernelMaxNorm k₁) *
      navierGreenMaxNorm < 1)
    (hu_sol : IsFIDESolution f k₀ k₁ φ u)
    (hu_bound : ∀ x ∈ Icc 0 1, |u x| ≤ navierGreenMaxNorm * M) (m : ℕ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ {N : ℕ}, N₀ ≤ N → ∀ i : Fin (N + 1),
        |discIterU f k₀ k₁ φ N m i - u (gridNode N i)| ≤
          navierGreenMaxNorm *
            iterFactorP
              ((L₀ + L₁ + L₂ * kernelMaxNorm k₀ + L₃ * kernelMaxNorm k₁) * navierGreenMaxNorm) m *
            iterInitDiffD f k₀ k₁ φ +
          C * (1 / (N : ℝ)) ^ 2 := by
  obtain ⟨N₀, hN₀, _, C_U, _, _, _, _, hCU, _, _, _, hdisc⟩ :=
    proposition3_discrete_error hk₀ hk₁ hφ_cd hφ_maps hM.le hU_open hU_sub hf_cd hf_bound m
  refine ⟨N₀, hN₀, C_U, hCU, fun {N} hN i ↦ ?_⟩
  have hN1 : 1 ≤ N := hN₀.trans hN
  have hxi : gridNode N i ∈ Icc (0 : ℝ) 1 := gridNode_mem_Icc hN1 i
  have hcont := contIter_convergence hk₀.continuousOn hk₁.continuousOn hφ_cd.continuousOn
    hφ_maps hM hL₀ hL₁ hL₂ hL₃ (hf_cd.continuousOn.mono hU_sub) hf_bound hf_lip hq
    hu_sol hu_bound m hxi
  calc |discIterU f k₀ k₁ φ N m i - u (gridNode N i)|
      ≤ |discIterU f k₀ k₁ φ N m i - contIterU f k₀ k₁ φ m (gridNode N i)| +
          |contIterU f k₀ k₁ φ m (gridNode N i) - u (gridNode N i)| := abs_sub_le _ _ _
    _ ≤ C_U * (1 / (N : ℝ)) ^ 2 +
          navierGreenMaxNorm *
            iterFactorP
              ((L₀ + L₁ + L₂ * kernelMaxNorm k₀ + L₃ * kernelMaxNorm k₁) * navierGreenMaxNorm) m *
            iterInitDiffD f k₀ k₁ φ :=
        add_le_add (hdisc hN i).2.1 hcont
    _ = navierGreenMaxNorm *
          iterFactorP
            ((L₀ + L₁ + L₂ * kernelMaxNorm k₀ + L₃ * kernelMaxNorm k₁) * navierGreenMaxNorm) m *
          iterInitDiffD f k₀ k₁ φ +
        C_U * (1 / (N : ℝ)) ^ 2 := add_comm _ _

end Papers.arxiv_2111_12826

end
